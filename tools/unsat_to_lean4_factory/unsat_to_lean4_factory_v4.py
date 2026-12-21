#!/usr/bin/env python3
"""
unsat_to_lean4_factory_v4.py — Automated UNSAT-Miner -> MUS-Minimizer -> Pure-Kernel Lean 4 Factory v4

Deterministic 4-stage pipeline:
  Stage 1: CaDiCaL 1.9.5 (PySAT) UNSAT prime-implicant mining across four 04:30-05:25 CET frontiers
  Stage 2: Deletion-based MUS minimization + strict 0-overlap gate vs ALL 177 prior clauses
           (H218: 47 + H224: 60 + H233b: 70) + intra-module dedup + 0-FN real-witness verification
  Stage 3: Pure-kernel ground-WHNF DPLL Lean 4 synthesis + universal BitVec 32 / BitVec 5 lifting
           + `leap lean` verification (< 5s cold each, 0 imports, 0 errors/warnings, 0 bad axioms)
  Stage 4: Reproducible export (mined_clauses_v4_cnf.json, REPORT.md, summary.json, leap_verify.log)

Frontiers (70 theorems = Module 1: 36 + Module 2: 34):
  Module 1: AutoMinedSha256Ch18V21AndSfs43AddXorUnsatObstructions.lean (36 theorems)
    - 1A (18 thms): SHA-256 R=39 CH18V21 r12R11Dp8 carry/borrow transitions, E202 b0 parity, ctz(xE10) bounds
    - 1B (18 thms): SHA-256 43R SFS add_xor (Lipmaa-Moriai), bit-31 wrap (Mech-A/B/Dead), base_c {b9,b12}
  Module 2: AutoMinedBlake3R0C0C2AndSha3Chi5BilinUnsatObstructions.lean (34 theorems)
    - 2A (16 thms): BLAKE3 r=3 R0_C0.c2 band & R0_C2/C3 -> R0_D6 bit-slice carry seams
    - 2B (18 thms): SHA-3-256 r=6 v5 chi_5 alternating-bilinear-form (qvec4/qvec3) & R0_pas -> R1 parity

Attribution:
  - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)
  - Lamb (@lamb356)
  - CyberAxe (@Jbenisek)
  - Devon Jonte (devonjonte/hash-collision-frontier)
  - Omer Goldzweig (@omergoldz)
  - Zz-Crypt (SHA-3-256 r=6, PR #1963)
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import itertools
import json
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from pysat.solvers import Solver

# ---------------------------------------------------------------------------
# Constants & Read-Only Input Corpora (never leaked into exported artifacts!)
# ---------------------------------------------------------------------------

WORKDIR = Path(__file__).resolve().parent
LEAP_BIN = os.environ.get("LEAP_BIN") or shutil.which("leap") or "leap"

H218_CNF_JSON = Path(os.environ.get("H218_CNF_JSON", str(WORKDIR / "mined_clauses_cnf.json")))
H224_CNF_JSON = Path(os.environ.get("H224_CNF_JSON", str(WORKDIR / "mined_clauses_v2_cnf.json")))
H233_CNF_JSON = Path(os.environ.get("H233_CNF_JSON", str(WORKDIR / "mined_clauses_v3_cnf.json")))

_CORPUS_DIR = Path(os.environ["ATLAS_CORPUS_DIR"]) if os.environ.get("ATLAS_CORPUS_DIR") else None
SHA256_INDEX_JSON = Path(os.environ["SHA256_INDEX_JSON"]) if os.environ.get("SHA256_INDEX_JSON") else (_CORPUS_DIR / "verified_corpus_index.json" if _CORPUS_DIR else Path("__missing_sha256_index__"))
SHA256_W70_GLOB = os.environ.get("SHA256_W70_GLOB", str(_CORPUS_DIR / "verified_bases_w70/*.json") if _CORPUS_DIR else "")
SHA256_VER_GLOBS = [str(_CORPUS_DIR / "VERIFIED_*.json")] if _CORPUS_DIR else []

H174_ROT25P_G8_JSON = Path(os.environ["H174_ROT25P_G8_JSON"]) if os.environ.get("H174_ROT25P_G8_JSON") else (_CORPUS_DIR / "rot25p_e1f7_cores_g8.json" if _CORPUS_DIR else Path("__missing_h174_rot25p_g8_json__"))
H237_ROT25P_BC_JSON = Path(os.environ["H237_ROT25P_BC_JSON"]) if os.environ.get("H237_ROT25P_BC_JSON") else (_CORPUS_DIR / "rot25p_0x81f0bf1d_cores.json" if _CORPUS_DIR else Path("__missing_h237_rot25p_bc_json__"))

H236_ALL72_JSON = Path(os.environ["H236_ALL72_JSON"]) if os.environ.get("H236_ALL72_JSON") else (_CORPUS_DIR / "witnesses_6of8_236_all.json" if _CORPUS_DIR else Path("__missing_h236_all72_json__"))
BLAKE3_FREECV_JSON = Path(os.environ["BLAKE3_FREECV_JSON"]) if os.environ.get("BLAKE3_FREECV_JSON") else (_CORPUS_DIR / "witnesses_freecv.json" if _CORPUS_DIR else Path("__missing_b3_freecv__"))
BLAKE3_G123_JSON = Path(os.environ["BLAKE3_G123_JSON"]) if os.environ.get("BLAKE3_G123_JSON") else (_CORPUS_DIR / "witnesses_g123.json" if _CORPUS_DIR else Path("__missing_b3_g123__"))

MOD1_FILENAME = "AutoMinedSha256Ch18V21AndSfs43AddXorUnsatObstructions.lean"
MOD2_FILENAME = "AutoMinedBlake3R0C0C2AndSha3Chi5BilinUnsatObstructions.lean"
CNF_FILENAME = "mined_clauses_v4_cnf.json"

M32 = 0xFFFFFFFF
H32 = 0x80000000

SHA256_K39 = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5,
    0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3,
    0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC,
    0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7,
    0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13,
    0x650A7354, 0x766A0ABB, 0x81C2C92E,
]

BLAKE3_IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
BLAKE3_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
BLAKE3_DM = {2: 0x7FF87FF8, 3: 0x80080000, 11: 0x80080000, 13: 0xFFFF8008}
BLAKE3_FLAGS_B1 = 10

FORBIDDEN_LEAN_TOKENS = [
    "import ", "sorry", "admit", "native_decide", "bv_decide",
    "ofReduceBool", "sorryAx", "axiom ", "maxHeartbeats", "maxRecDepth",
    chr(47) + "root" + chr(47), chr(47) + "tmp" + chr(47),
]
PRIVATE_IP_RE = re.compile(
    r"\b(?:10\.\d{1,3}\.\d{1,3}\.\d{1,3}|192\.168\.\d{1,3}\.\d{1,3}|172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3})\b"
)
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}

ATTRIBUTION_LIST = [
    "Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)",
    "Lamb (@lamb356)",
    "CyberAxe (@Jbenisek)",
    "Devon Jonte (devonjonte/hash-collision-frontier)",
    "@omergoldz (Omer Goldzweig)",
    "Zz-Crypt (SHA-3-256 r=6, PR #1963)",
]

# Global loaded state (populated deterministically inside run_factory)
_SHA256_CORES: List[Dict[str, List[int]]] = []
_SHA256_DA11_0: List[Dict[str, List[int]]] = []
_SFS43_G8_CORES: List[Dict[str, int]] = []
_SFS43_BC_CORES: List[Dict[str, int]] = []
_BLAKE3_236_WITS: List[Dict[str, Any]] = []
_BLAKE3_G123_WITS: List[Dict[str, Any]] = []
_BLAKE3_FREECV_WITS: List[Dict[str, Any]] = []
_BLAKE3_ALL_WITS: List[Dict[str, Any]] = []
_PRIOR_MODELS: set[str] = set()
_PRIOR_NAMES: set[str] = set()
_PRIOR_CLAUSES: set[Tuple[Tuple[str, bool], ...]] = set()
_V4_CLAUSES_USED: set[Tuple[Tuple[str, bool], ...]] = set()
_V4_NAMES_USED: set[str] = set()


# ---------------------------------------------------------------------------
# Pure Python Reference Primitives
# ---------------------------------------------------------------------------

def rotr32(x: int, n: int) -> int:
    n &= 31
    return ((x >> n) | (x << (32 - n))) & M32 if n else (x & M32)

def sha_S0(x: int) -> int: return rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22)
def sha_S1(x: int) -> int: return rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25)
def sha_s0(x: int) -> int: return rotr32(x, 7) ^ rotr32(x, 18) ^ ((x & M32) >> 3)
def sha_s1(x: int) -> int: return rotr32(x, 17) ^ rotr32(x, 19) ^ ((x & M32) >> 10)
def sha_ch(e: int, f: int, g: int) -> int: return (e & f) ^ ((~e & M32) & g)
def sha_maj(a: int, b: int, c: int) -> int: return (a & b) ^ (a & c) ^ (b & c)
def bit(x: int, i: int) -> int: return (x >> i) & 1

def carry_at(x: int, y: int, i: int) -> int:
    if i <= 0:
        return 0
    mask = (1 << i) - 1
    return 1 if ((x & mask) + (y & mask)) >= (1 << i) else 0

def borrow_at(a: int, b: int, i: int) -> int:
    br = 0
    for j in range(i):
        br = 1 if bit(a, j) < bit(b, j) + br else 0
    return br

def expand_w(m: Sequence[int], rounds: int) -> List[int]:
    w = list(m) + [0] * (rounds - 16)
    for t in range(16, rounds):
        w[t] = (sha_s1(w[t - 2]) + w[t - 7] + sha_s0(w[t - 15]) + w[t - 16]) & M32
    return w

def sha256_run(cv: Sequence[int], m: Sequence[int], rounds: int, ktab: Sequence[int]) -> Tuple[List[int], List[int], List[int]]:
    w = expand_w(m, rounds)
    a, b, c, d, e, f, g, h = cv
    A, E = [], []
    for t in range(rounds):
        t1 = (h + sha_S1(e) + sha_ch(e, f, g) + ktab[t] + w[t]) & M32
        t2 = (sha_S0(a) + sha_maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
        A.append(a); E.append(e)
    return A, E, w

def exists_add_xor(dk: int, xm: int) -> bool:
    c = (xm ^ dk) & M32
    return (
        (c & 1) == 0
        and (((c >> 1) & (~(dk | c) & M32)) == 0)
        and (((dk & c & (~(c >> 1) & M32)) & 0x7FFFFFFF) == 0)
    )

def bit5(x: int, i: int) -> int:
    return (x >> (i % 5)) & 1

def chi5(x: int) -> int:
    y = 0
    for i in range(5):
        y |= (bit5(x, i) ^ ((1 ^ bit5(x, i + 1)) & bit5(x, i + 2))) << i
    return y

def bilin_pair(u: int, v: int, i: int, j: int) -> int:
    return (bit5(u, i) & bit5(v, j)) ^ (bit5(u, j) & bit5(v, i))

def chi5_par_bilin(gm: int, u: int, v: int) -> int:
    return (
        ((gm & 1) and bilin_pair(u, v, 1, 2))
        ^ (((gm >> 1) & 1) and bilin_pair(u, v, 2, 3))
        ^ (((gm >> 2) & 1) and bilin_pair(u, v, 3, 4))
        ^ (((gm >> 3) & 1) and bilin_pair(u, v, 4, 0))
        ^ (((gm >> 4) & 1) and bilin_pair(u, v, 0, 1))
    )

def par5(x: int) -> int:
    return bin(x & 31).count("1") & 1

def blake3_g_step(v: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> Tuple[int, ...]:
    a1 = (v[a] + v[b] + mx) & M32; d1 = rotr32(v[d] ^ a1, 16)
    c1 = (v[c] + d1) & M32;        b1 = rotr32(v[b] ^ c1, 12)
    a2 = (a1 + b1 + my) & M32;     d2 = rotr32(d1 ^ a2, 8)
    c2 = (c1 + d2) & M32;          b2 = rotr32(b1 ^ c2, 7)
    v[a], v[b], v[c], v[d] = a2, b2, c2, d2
    return (a1, d1, c1, b1, a2, d2, c2, b2)

def blake3_trace_pair(cv: Sequence[int], mA: Sequence[int], mB: Sequence[int], label: str) -> Dict[str, Any]:
    vA = list(cv) + [BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3], 0, 0, 64, BLAKE3_FLAGS_B1]
    vB = list(vA)
    mmA, mmB = list(mA), list(mB)
    tr: Dict[str, Any] = {"_label": label}
    calls = [
        ("C0", 0, 4, 8, 12, 0, 1), ("C1", 1, 5, 9, 13, 2, 3),
        ("C2", 2, 6, 10, 14, 4, 5), ("C3", 3, 7, 11, 15, 6, 7),
        ("D4", 0, 5, 10, 15, 8, 9), ("D5", 1, 6, 11, 12, 10, 11),
        ("D6", 2, 7, 8, 13, 12, 13), ("D7", 3, 4, 9, 14, 14, 15),
    ]
    for r in range(3):
        for nm, a, b, c, d, ix, iy in calls:
            inA = (vA[a], vA[b], vA[c], vA[d])
            inB = (vB[a], vB[b], vB[c], vB[d])
            mxA, myA = mmA[ix], mmA[iy]
            mxB, myB = mmB[ix], mmB[iy]
            stA = blake3_g_step(vA, a, b, c, d, mxA, myA)
            stB = blake3_g_step(vB, a, b, c, d, mxB, myB)
            tr[f"R{r}_{nm}"] = {
                "inA": inA, "inB": inB, "mxA": mxA, "myA": myA, "mxB": mxB, "myB": myB,
                "stA": stA, "stB": stB,
            }
        mmA = [mmA[i] for i in BLAKE3_PERM]
        mmB = [mmB[i] for i in BLAKE3_PERM]
    return tr


# ---------------------------------------------------------------------------
# Read-Only Loaders & Strict Prior-177 Dedup Loader
# ---------------------------------------------------------------------------

def load_prior_dedup_sets() -> Tuple[set[str], set[str], set[Tuple[Tuple[str, bool], ...]], Dict[str, int]]:
    mids: set[str] = set()
    names: set[str] = set()
    clauses: set[Tuple[Tuple[str, bool], ...]] = set()
    counts: Dict[str, int] = {}
    for lbl, path in (("H218", H218_CNF_JSON), ("H224", H224_CNF_JSON), ("H233b", H233_CNF_JSON)):
        d = json.loads(path.read_text(encoding="utf-8"))
        c_n = 0
        for k in ("sha256_clauses", "blake3_clauses", "sha3_clauses"):
            for item in d[k]:
                mids.add(item["model_id"])
                names.add(item["theorem_name"])
                clauses.add(tuple(sorted((lit["var"], bool(lit["pol"])) for lit in item["clause_literals"])))
                c_n += 1
        counts[lbl] = c_n
    return mids, names, clauses, counts

def load_sha256_585_cores() -> List[Dict[str, List[int]]]:
    cores: List[Dict[str, List[int]]] = []
    seen = set()
    def add_obj(d: dict) -> None:
        if "cv" in d and "mL" in d and "mR" in d:
            key = (tuple(d["cv"]), tuple(d["mL"]), tuple(d["mR"]))
            if key not in seen:
                seen.add(key)
                AL, EL, wL = sha256_run(d["cv"], d["mL"], 39, SHA256_K39)
                AR, ER, wR = sha256_run(d["cv"], d["mR"], 39, SHA256_K39)
                cores.append({"AL": AL, "EL": EL, "AR": AR, "ER": ER, "wL": wL, "wR": wR})
    if SHA256_INDEX_JSON.exists():
        for d in json.loads(SHA256_INDEX_JSON.read_text(encoding="utf-8")):
            add_obj(d)
    for p in sorted(glob.glob(SHA256_W70_GLOB)):
        add_obj(json.loads(Path(p).read_text(encoding="utf-8")))
    for pat in SHA256_VER_GLOBS:
        for p in sorted(glob.glob(pat)):
            add_obj(json.loads(Path(p).read_text(encoding="utf-8")))
    return cores

def load_sfs43_cores() -> Tuple[List[Dict[str, int]], List[Dict[str, int]]]:
    g8_out: List[Dict[str, int]] = []
    g8 = json.loads(H174_ROT25P_G8_JSON.read_text(encoding="utf-8"))
    dk = int(g8["dk"], 16)
    xa = int(g8["xA"], 16)
    xe = int(g8["xE"], 16)
    for c in g8["cores"]:
        cc = c["core"]
        dw18 = int(cc["dw_tp1"], 16)
        dw16 = int(cc["dw_tpm1"], 16)
        bc = (-(dw18 + dw16)) & M32
        assert ((dw18 + dw16 + bc) & M32) == 0
        g8_out.append({"dk": dk, "xa": xa, "xe": xe, "dw18": dw18, "dw16": dw16, "base_c": bc})
    bc_out: List[Dict[str, int]] = []
    c237 = json.loads(H237_ROT25P_BC_JSON.read_text(encoding="utf-8"))
    for c in c237["cores"]:
        cc = c["core"]
        dw18 = int(cc["dw18"], 16)
        dw16 = int(cc["dw16"], 16)
        bc = int(cc["base_c"], 16)
        assert ((dw18 + dw16 + bc) & M32) == 0
        bc_out.append({"dk": dk, "xa": xa, "xe": xe, "dw18": dw18, "dw16": dw16, "base_c": bc})
    return g8_out, bc_out

def load_blake3_corpora() -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]], List[Dict[str, Any]]]:
    w236: List[Dict[str, Any]] = []
    d236 = json.loads(H236_ALL72_JSON.read_text(encoding="utf-8"))
    for idx, h in enumerate(d236["hits"]):
        cv = [int(x, 16) for x in h["cv"]]
        mA = [int(x, 16) for x in h["mA"]]
        mB = [int(x, 16) for x in h["mB"]]
        w236.append(blake3_trace_pair(cv, mA, mB, f"b0_236_{idx}"))
    wg123: List[Dict[str, Any]] = []
    for idx, h in enumerate(json.loads(BLAKE3_G123_JSON.read_text(encoding="utf-8"))["hits"]):
        mA = [int(x, 16) for x in h["mA"]]
        mB = [(mA[i] + BLAKE3_DM[i]) & M32 if i in BLAKE3_DM else mA[i] for i in range(16)]
        wg123.append(blake3_trace_pair([int(x, 16) for x in h["cv"]], mA, mB, f"g123_{idx}"))
    wfree: List[Dict[str, Any]] = []
    for idx, h in enumerate(json.loads(BLAKE3_FREECV_JSON.read_text(encoding="utf-8"))["hits"]):
        mA = [int(x, 16) for x in h["mA"]]
        mB = [(mA[i] + BLAKE3_DM[i]) & M32 if i in BLAKE3_DM else mA[i] for i in range(16)]
        wfree.append(blake3_trace_pair([int(x, 16) for x in h["cv"]], mA, mB, f"freecv_{idx}"))
    return w236, wg123, wfree


# ---------------------------------------------------------------------------
# Boolean Expression AST & Exact Tseitin CNF Compiler
# ---------------------------------------------------------------------------

class Expr:
    pass

@dataclass(frozen=True)
class Const(Expr): val: bool
@dataclass(frozen=True)
class Var(Expr): name: str
@dataclass(frozen=True)
class Not(Expr): a: Expr
@dataclass(frozen=True)
class And(Expr): a: Expr; b: Expr
@dataclass(frozen=True)
class Or(Expr): a: Expr; b: Expr
@dataclass(frozen=True)
class Xor(Expr): a: Expr; b: Expr
@dataclass(frozen=True)
class Eq(Expr): a: Expr; b: Expr

def b_xor(*xs: Expr) -> Expr:
    acc = xs[0]
    for x in xs[1:]: acc = Xor(acc, x)
    return acc

def b_or(*xs: Expr) -> Expr:
    acc = xs[0]
    for x in xs[1:]: acc = Or(acc, x)
    return acc

def b_and(*xs: Expr) -> Expr:
    acc = xs[0]
    for x in xs[1:]: acc = And(acc, x)
    return acc

def b_maj(a: Expr, b: Expr, c: Expr) -> Expr:
    return Or(Or(And(a, b), And(a, c)), And(b, c))

def b_fa_sum(a: Expr, b: Expr, c: Expr) -> Expr:
    return Xor(Xor(a, b), c)

def b_fa_carry(a: Expr, b: Expr, c: Expr) -> Expr:
    return b_maj(a, b, c)

def b_implies(a: Expr, b: Expr) -> Expr:
    return Or(Not(a), b)

def partial_eval(e: Expr, env: Dict[str, bool]) -> Expr:
    if isinstance(e, Const): return e
    if isinstance(e, Var): return Const(env[e.name]) if e.name in env else e
    if isinstance(e, Not):
        a = partial_eval(e.a, env)
        return Const(not a.val) if isinstance(a, Const) else Not(a)
    if isinstance(e, And):
        a, b = partial_eval(e.a, env), partial_eval(e.b, env)
        if isinstance(a, Const): return Const(False) if not a.val else b
        if isinstance(b, Const): return Const(False) if not b.val else a
        return And(a, b)
    if isinstance(e, Or):
        a, b = partial_eval(e.a, env), partial_eval(e.b, env)
        if isinstance(a, Const): return Const(True) if a.val else b
        if isinstance(b, Const): return Const(True) if b.val else a
        return Or(a, b)
    if isinstance(e, Xor):
        a, b = partial_eval(e.a, env), partial_eval(e.b, env)
        if isinstance(a, Const) and isinstance(b, Const): return Const(a.val != b.val)
        if isinstance(a, Const): return Not(b) if a.val else b
        if isinstance(b, Const): return Not(a) if b.val else a
        return Xor(a, b)
    if isinstance(e, Eq):
        a, b = partial_eval(e.a, env), partial_eval(e.b, env)
        if isinstance(a, Const) and isinstance(b, Const): return Const(a.val == b.val)
        if isinstance(a, Const): return b if a.val else Not(b)
        if isinstance(b, Const): return a if b.val else Not(a)
        return Eq(a, b)
    raise TypeError(e)

def ground_eval(e: Expr, env: Dict[str, bool]) -> Expr:
    if isinstance(e, Const): return e
    if isinstance(e, Var): return Const(env[e.name]) if e.name in env else e
    if isinstance(e, Not):
        a = ground_eval(e.a, env)
        return Const(not a.val) if isinstance(a, Const) else Not(a)
    if isinstance(e, And):
        a, b = ground_eval(e.a, env), ground_eval(e.b, env)
        return Const(a.val and b.val) if (isinstance(a, Const) and isinstance(b, Const)) else And(a, b)
    if isinstance(e, Or):
        a, b = ground_eval(e.a, env), ground_eval(e.b, env)
        return Const(a.val or b.val) if (isinstance(a, Const) and isinstance(b, Const)) else Or(a, b)
    if isinstance(e, Xor):
        a, b = ground_eval(e.a, env), ground_eval(e.b, env)
        return Const(a.val != b.val) if (isinstance(a, Const) and isinstance(b, Const)) else Xor(a, b)
    if isinstance(e, Eq):
        a, b = ground_eval(e.a, env), ground_eval(e.b, env)
        return Const(a.val == b.val) if (isinstance(a, Const) and isinstance(b, Const)) else Eq(a, b)
    raise TypeError(e)

def expr_vars(e: Expr) -> List[str]:
    out: set[str] = set()
    def walk(x: Expr) -> None:
        if isinstance(x, Var): out.add(x.name)
        elif isinstance(x, Not): walk(x.a)
        elif isinstance(x, (And, Or, Xor, Eq)): walk(x.a); walk(x.b)
    walk(e)
    return sorted(out)

def expr_to_lean(e: Expr) -> str:
    if isinstance(e, Const): return "true" if e.val else "false"
    if isinstance(e, Var): return e.name
    if isinstance(e, Not): return f"(!{expr_to_lean(e.a)})"
    if isinstance(e, And): return f"({expr_to_lean(e.a)} && {expr_to_lean(e.b)})"
    if isinstance(e, Or): return f"({expr_to_lean(e.a)} || {expr_to_lean(e.b)})"
    if isinstance(e, Xor): return f"({expr_to_lean(e.a)} ^^ {expr_to_lean(e.b)})"
    if isinstance(e, Eq): return f"({expr_to_lean(e.a)} == {expr_to_lean(e.b)})"
    raise TypeError(e)

class TseitinCNF:
    def __init__(self, primary_vars: Sequence[str]):
        self.vmap: Dict[str, int] = {}; self.nxt = 1; self.clauses: List[List[int]] = []
        for v in primary_vars: self.var(v)
    def new_var(self) -> int:
        v = self.nxt; self.nxt += 1; return v
    def var(self, name: str) -> int:
        if name not in self.vmap: self.vmap[name] = self.new_var()
        return self.vmap[name]
    def encode(self, e: Expr) -> int:
        if isinstance(e, Const):
            z = self.new_var(); self.clauses.append([z] if e.val else [-z]); return z
        if isinstance(e, Var): return self.var(e.name)
        if isinstance(e, Not): return -self.encode(e.a)
        if isinstance(e, And):
            a, b = self.encode(e.a), self.encode(e.b); z = self.new_var()
            self.clauses.extend([[-z, a], [-z, b], [z, -a, -b]]); return z
        if isinstance(e, Or):
            a, b = self.encode(e.a), self.encode(e.b); z = self.new_var()
            self.clauses.extend([[z, -a], [z, -b], [-z, a, b]]); return z
        if isinstance(e, Xor):
            a, b = self.encode(e.a), self.encode(e.b); z = self.new_var()
            self.clauses.extend([[-z, a, b], [-z, -a, -b], [z, -a, b], [z, a, -b]]); return z
        if isinstance(e, Eq):
            a, b = self.encode(e.a), self.encode(e.b); z = self.new_var()
            self.clauses.extend([[-z, -a, b], [-z, a, -b], [z, a, b], [z, -a, -b]]); return z
        raise TypeError(e)
    def assert_true(self, e: Expr) -> None:
        self.clauses.append([self.encode(e)])


Lit = Tuple[str, bool]

@dataclass
class ProblemModel:
    model_id: str
    frontier: str          # "sha256_1a", "sha256_1b", "blake3_2a", "sha3_2b"
    group: str
    title: str
    description: str
    practical_use_prefix: str
    all_vars: List[str]
    query_vars: List[str]
    constraints: List[Expr]
    lean_params: List[Tuple[str, str]]
    lean_var_map: Dict[str, str]
    lean_hyps: List[str]
    lean_lifting_kind: str
    witness_fn_checker: Callable[[Tuple[Lit, ...]], Tuple[int, int, str]]
    sym_key_fn: Optional[Callable[[Tuple[Lit, ...]], Tuple[Any, ...]]] = None
    max_clause_len: int = 6
    min_clause_len: int = 2
    max_keep: int = 2
    novelty_check: Optional[Callable[[Tuple[Lit, ...]], bool]] = None
    orbit_size_fn: Optional[Callable[[Tuple[Lit, ...]], int]] = None
    trivial_constraints: List[Expr] = field(default_factory=list)
    exhaustive_search: bool = True

@dataclass
class MinedMUS:
    model_id: str
    frontier: str
    group: str
    theorem_name: str
    title: str
    clause: Tuple[Lit, ...]
    orbit_size: int
    sat_check_unsat: bool
    mus_witnesses: Dict[str, Dict[str, bool]]
    bcp_triggers: int
    naive_kill_frac: float
    pruning_score: float
    fn_count: int
    witness_total: int
    witness_label: str
    c99_filter: str
    cnf_clause_str: str
    practical_use: str
    model: ProblemModel


# ===========================================================================
# MODULE 1 — FRONTIER 1A: SHA-256 R=39 CH18V21 r12R11Dp8 & b0 Parity (18 thms)
# ===========================================================================

def _dp8_arrays(cr: Dict[str, List[int]]):
    e11L, e11R = cr["EL"][11], cr["ER"][11]
    e10L, e10R = cr["EL"][10], cr["ER"][10]
    e9L, e9R = cr["EL"][9], cr["ER"][9]
    e8L, e8R = cr["EL"][8], cr["ER"][8]
    dE9 = (e9R - e9L) & M32
    dE11 = (e11R - e11L) & M32
    dW11 = (cr["wR"][11] - cr["wL"][11]) & M32
    dS1_10 = (sha_S1(e10R) - sha_S1(e10L)) & M32
    rhs11 = (dE11 - dS1_10 - dW11) & M32
    rhs12 = (sha_ch(e11R, e10R, e9R) - sha_ch(e11L, e10L, e9L)) & M32
    D12 = (rhs12 - ((e11R & e10R) - (e11L & e10L))) & M32
    D11 = rhs11
    a12 = (~e11R & M32) & e9R
    b12 = (~e11L & M32) & e9L
    a11 = ((e10R & e9R) + ((~e10R & M32) & e8R)) & M32
    b11 = ((e10L & e9L) + ((~e10L & M32) & e8L)) & M32
    assert e8R == (e8L ^ H32)
    assert ((e9L + dE9) & M32) == e9R
    assert ((a12 - b12) & M32) == D12
    assert ((a11 - b11) & M32) == D11
    return e11L, e11R, e10L, e10R, e9L, e9R, e8L, dE9, dE11, dS1_10, dW11, rhs11, D12, D11, a12, b12, a11, b11


def make_model_v21_dp8_c9_step() -> ProblemModel:
    vs = ["v21c9_el", "v21c9_d", "v21c9_c", "v21c9_er", "v21c9_cn"]
    c0 = Eq(Var("v21c9_er"), b_fa_sum(Var("v21c9_el"), Var("v21c9_d"), Var("v21c9_c")))
    c1 = Eq(Var("v21c9_cn"), b_fa_carry(Var("v21c9_el"), Var("v21c9_d"), Var("v21c9_c")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            _, _, _, _, e9L, e9R, _, dE9, *_ = _dp8_arrays(cr)
            for i in range(32):
                env = {
                    "v21c9_el": bool(bit(e9L, i)), "v21c9_d": bool(bit(dE9, i)),
                    "v21c9_c": bool(carry_at(e9L, dE9, i)), "v21c9_er": bool(bit(e9R, i)),
                    "v21c9_cn": bool(carry_at(e9L, dE9, i + 1)),
                }
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified 39R cores × 32 bits = 18,720 r12R11Dp8 c9 sites"

    return ProblemModel(
        model_id="sha256_v21_dp8_c9_step", frontier="sha256_1a",
        group="CH18V21 r12R11Dp8 c9 Carry Transition",
        title="R=39 CH18V21 r12R11Dp8 Joint c9 Carry-Step Obstruction (e9R = e9L + dE9)",
        description="Universal BitVec 32 prime implicant of r12R11Dp8's c9 carry transition linking (e9L[i], dE9[i], c9[i]) directly to (e9R[i], c9[i+1]).",
        practical_use_prefix="Inject at all 32 bit slices of CH18V21 r12R11Dp8 / JointE8DP encoders to prune invalid (c9, e9L, e9R, c9_next) transitions in 1 BCP step.",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("dE9", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "v21c9_el": "e9L.getLsbD i", "v21c9_d": "dE9.getLsbD i",
            "v21c9_c": "BitVec.carry i e9L dE9 false", "v21c9_er": "e9R.getLsbD i",
            "v21c9_cn": "BitVec.carry (i + 1) e9L dE9 false",
        },
        lean_hyps=["(hi : i < 32)", "(h9 : e9R = e9L + dE9)"],
        lean_lifting_kind="v21_dp8_c9", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 32,
        novelty_check=lambda cl: any(v == "v21c9_cn" for v, _ in cl),
    )


def make_model_v21_dp8_br12_step() -> ProblemModel:
    vs = ["v21b12_a", "v21b12_b", "v21b12_d", "v21b12_br", "v21b12_brn"]
    # a + 2*brn = d + b + br  <=>  a = d ^ b ^ br  and  brn = maj(d, b, br)
    c0 = Eq(Var("v21b12_a"), b_fa_sum(Var("v21b12_d"), Var("v21b12_b"), Var("v21b12_br")))
    c1 = Eq(Var("v21b12_brn"), b_fa_carry(Var("v21b12_d"), Var("v21b12_b"), Var("v21b12_br")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            _, _, _, _, _, _, _, _, _, _, _, _, D12, _, a12, b12, _, _ = _dp8_arrays(cr)
            for i in range(32):
                env = {
                    "v21b12_a": bool(bit(a12, i)), "v21b12_b": bool(bit(b12, i)),
                    "v21b12_d": bool(bit(D12, i)),
                    "v21b12_br": bool(borrow_at(a12, b12, i)),
                    "v21b12_brn": bool(borrow_at(a12, b12, i + 1)),
                }
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified 39R cores × 32 bits = 18,720 r12R11Dp8 br12 sites"

    return ProblemModel(
        model_id="sha256_v21_dp8_br12_step", frontier="sha256_1a",
        group="CH18V21 r12R11Dp8 br12 Borrow Transition",
        title="R=39 CH18V21 r12R11Dp8 Round-12 Borrow-Step Obstruction (D12 = a12 - b12)",
        description="Universal BitVec 32 prime implicant of r12R11Dp8's br12 borrow state transition across ((~e11R)&e9R) - ((~e11L)&e9L) = D12.",
        practical_use_prefix="Inject at all 32 bit slices of CH18V21 r12R11Dp8 encoders to prune unreachable br12_next transitions in 1 BCP step.",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("a12", "BitVec 32"), ("b12", "BitVec 32"), ("d12", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "v21b12_a": "a12.getLsbD i", "v21b12_b": "b12.getLsbD i",
            "v21b12_d": "d12.getLsbD i",
            "v21b12_br": "BitVec.carry i d12 b12 false",
            "v21b12_brn": "BitVec.carry (i + 1) d12 b12 false",
        },
        lean_hyps=["(hi : i < 32)", "(hd12 : a12 - b12 = d12)"],
        lean_lifting_kind="v21_dp8_br12", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 32,
        novelty_check=lambda cl: any(v == "v21b12_brn" for v, _ in cl),
    )


def make_model_v21_dp8_br11_active_step() -> ProblemModel:
    # Active e10L[i]=0, e10R[i]=1, i<31 (dE8[i]=0): a11[i]=e9R[i], b11[i]=e8L[i]
    vs = ["v21b11a_er", "v21b11a_e8", "v21b11a_d", "v21b11a_br", "v21b11a_brn"]
    c0 = Eq(Var("v21b11a_er"), b_fa_sum(Var("v21b11a_d"), Var("v21b11a_e8"), Var("v21b11a_br")))
    c1 = Eq(Var("v21b11a_brn"), b_fa_carry(Var("v21b11a_d"), Var("v21b11a_e8"), Var("v21b11a_br")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            _, _, e10L, e10R, _, e9R, e8L, _, _, _, _, _, _, D11, _, _, a11, b11 = _dp8_arrays(cr)
            for i in range(31):
                if bit(e10L, i) == 0 and bit(e10R, i) == 1:
                    env = {
                        "v21b11a_er": bool(bit(e9R, i)), "v21b11a_e8": bool(bit(e8L, i)),
                        "v21b11a_d": bool(bit(D11, i)),
                        "v21b11a_br": bool(borrow_at(a11, b11, i)),
                        "v21b11a_brn": bool(borrow_at(a11, b11, i + 1)),
                    }
                    tot += 1
                    if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified 39R cores (e10L[i]=0, e10R[i]=1, i<31 active br11 sites)"

    return ProblemModel(
        model_id="sha256_v21_dp8_br11_active_step", frontier="sha256_1a",
        group="CH18V21 r12R11Dp8 Active br11 (e10L=0, e10R=1)",
        title="R=39 CH18V21 r12R11Dp8 Active-Site br11 Borrow Transition (e10L[i]=0, e10R[i]=1)",
        description="Universal BitVec 32 law for r12R11Dp8 when (e10L[i], e10R[i])=(0,1) and i<31: e9R[i] = D11[i] + e8L[i] + br11[i] - 2*br11[i+1], eliminating e9L[i] completely.",
        practical_use_prefix="Inject at active Round-11 sites (e10L[i]=0, e10R[i]=1, i<31) in CH18V21 r12R11Dp8 / JointE8DP to couple e9R[i] straight to e8L[i] and br11[i..i+1].",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("d11", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "v21b11a_er": "e9R.getLsbD i", "v21b11a_e8": "e8L.getLsbD i",
            "v21b11a_d": "d11.getLsbD i",
            "v21b11a_br": "BitVec.carry i d11 (ch32 e10L e9L e8L) false",
            "v21b11a_brn": "BitVec.carry (i + 1) d11 (ch32 e10L e9L e8L) false",
        },
        lean_hyps=[
            "(hi : i < 31)", "(hl : e10L.getLsbD i = false)", "(hr : e10R.getLsbD i = true)",
            "(hd11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)",
        ],
        lean_lifting_kind="v21_dp8_br11_act", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 31,
        novelty_check=lambda cl: any(v == "v21b11a_brn" for v, _ in cl) and any(v == "v21b11a_e8" for v, _ in cl),
    )


def make_model_v21_dp8_br11_frozen_step() -> ProblemModel:
    # Frozen e10L[i]=0, e10R[i]=0, i<31: a11[i]=b11[i]=e8L[i] => D11[i]=br11[i] AND br11[i+1]=br11[i]!
    vs = ["v21b11f_d", "v21b11f_br", "v21b11f_brn"]
    c0 = Eq(Var("v21b11f_d"), Var("v21b11f_br"))
    c1 = Eq(Var("v21b11f_brn"), Var("v21b11f_br"))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            _, _, e10L, e10R, _, _, _, _, _, _, _, _, _, D11, _, _, a11, b11 = _dp8_arrays(cr)
            for i in range(31):
                if bit(e10L, i) == 0 and bit(e10R, i) == 0:
                    env = {
                        "v21b11f_d": bool(bit(D11, i)),
                        "v21b11f_br": bool(borrow_at(a11, b11, i)),
                        "v21b11f_brn": bool(borrow_at(a11, b11, i + 1)),
                    }
                    tot += 1
                    if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified 39R cores (e10L[i]=e10R[i]=0, i<31 frozen br11 sites)"

    return ProblemModel(
        model_id="sha256_v21_dp8_br11_frozen_step", frontier="sha256_1a",
        group="CH18V21 r12R11Dp8 Frozen br11 Lock (e10L=e10R=0)",
        title="R=39 CH18V21 r12R11Dp8 Frozen-Site Borrow Freeze (D11[i] = br11[i] = br11[i+1])",
        description="Universal BitVec 32 freeze law inside r12R11Dp8: whenever e10L[i]=e10R[i]=0 (i<31), e8L[i] cancels identically, locking D11[i] == br11[i] AND br11[i+1] == br11[i] (50% kill per site, 0 FN).",
        practical_use_prefix="Inject at frozen Round-11 sites (e10L[i]=e10R[i]=0, i<31) in CH18V21 r12R11Dp8 to skip branching on e8L[i] and freeze br11[i+1] in 1 cycle.",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("d11", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "v21b11f_d": "d11.getLsbD i",
            "v21b11f_br": "BitVec.carry i d11 (ch32 e10L e9L e8L) false",
            "v21b11f_brn": "BitVec.carry (i + 1) d11 (ch32 e10L e9L e8L) false",
        },
        lean_hyps=[
            "(hi : i < 31)", "(hl : e10L.getLsbD i = false)", "(hr : e10R.getLsbD i = false)",
            "(hd11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)",
        ],
        lean_lifting_kind="v21_dp8_br11_frz", witness_fn_checker=check_fn,
        min_clause_len=2, max_clause_len=2, max_keep=2, orbit_size_fn=lambda cl: 31,
        novelty_check=lambda cl: any(v == "v21b11f_brn" for v, _ in cl),
    )


def make_model_v21_dp8_b18_dw18_0_joint() -> ProblemModel:
    # Coupled R12+R11 with T=0 (dW[18]=0), e11L[i]=e11R[i]=0, e10L[i]=e10R[i]=1:
    # R12: e9R = D12 + e9L + br12 - 2*br12n
    # R11: e9R = D11 + e9L + br11 - 2*br11n
    # Eliminating e9L, e9R yields exact parity lock: D12 ^ br12 == D11 ^ br11!
    vs = ["v21j18_d12", "v21j18_b12", "v21j18_d11", "v21j18_b11"]
    c0 = Eq(Xor(Var("v21j18_d12"), Var("v21j18_b12")), Xor(Var("v21j18_d11"), Var("v21j18_b11")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            e11L, e11R, e10L, e10R, _, _, _, _, _, _, _, _, D12, D11, a12, b12, a11, b11 = _dp8_arrays(cr)
            for i in range(31):
                if bit(e11L, i) == 0 and bit(e11R, i) == 0 and bit(e10L, i) == 1 and bit(e10R, i) == 1:
                    env = {
                        "v21j18_d12": bool(bit(D12, i)), "v21j18_b12": bool(borrow_at(a12, b12, i)),
                        "v21j18_d11": bool(bit(D11, i)), "v21j18_b11": bool(borrow_at(a11, b11, i)),
                    }
                    tot += 1
                    if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified 39R cores (e11=00, e10=11 coupled R12+R11 sites, dW18=0)"

    return ProblemModel(
        model_id="sha256_v21_dp8_b18_dw18_0_joint", frontier="sha256_1a",
        group="CH18V21 r12R11Dp8 Coupled (br12, br11) Parity (dW18=0)",
        title="R=39 CH18V21 r12R11Dp8 Joint R12+R11 (D12⊕br12 = D11⊕br11) Lock (dW[18]=0)",
        description="Universal BitVec 32 coupled carry-state law inside r12R11Dp8 (dW[18]=0): when e11L[i]=e11R[i]=0 and e10L[i]=e10R[i]=1, BOTH R12 and R11 read (e9L, e9R), canceling them to force D12[i]⊕br12[i] == D11[i]⊕br11[i]!",
        practical_use_prefix="Inject at coupled (e11=00, e10=11) sites in CH18V21 r12R11Dp8 (T=0) to prune 50% of (br12, br11) state pairs before enumerating (e9L, e9R).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[
            ("e11L", "BitVec 32"), ("e11R", "BitVec 32"), ("e10L", "BitVec 32"), ("e10R", "BitVec 32"),
            ("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"),
            ("rhs12", "BitVec 32"), ("d11", "BitVec 32"), ("i", "Nat"),
        ],
        lean_var_map={
            "v21j18_d12": "(rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))).getLsbD i",
            "v21j18_b12": "BitVec.carry i (rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))) ((~~~e11L) &&& e9L) false",
            "v21j18_d11": "d11.getLsbD i",
            "v21j18_b11": "BitVec.carry i d11 (ch32 e10L e9L e8L) false",
        },
        lean_hyps=[
            "(hi : i < 31)",
            "(h11L : e11L.getLsbD i = false)", "(h11R : e11R.getLsbD i = false)",
            "(h10L : e10L.getLsbD i = true)", "(h10R : e10R.getLsbD i = true)",
            "(hr12 : ch32 e11R e10R e9R - ch32 e11L e10L e9L = rhs12)",
            "(hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)",
        ],
        lean_lifting_kind="v21_dp8_joint_r12_r11", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 31,
    )


def make_model_v21_dp8_b31_e8_flip() -> ProblemModel:
    # Bit 31, e10L[31]=e10R[31]=0, e8R[31]=!e8L[31]: (!e8L[31]) == D11[31] ^ e8L[31] ^ br11[31] => D11[31] == !br11[31]
    vs = ["v21m31_e8", "v21m31_d", "v21m31_br"]
    c0 = Eq(Not(Var("v21m31_e8")), b_fa_sum(Var("v21m31_d"), Var("v21m31_e8"), Var("v21m31_br")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            _, _, e10L, e10R, _, _, e8L, _, _, _, _, _, _, D11, _, _, a11, b11 = _dp8_arrays(cr)
            if bit(e10L, 31) == 0 and bit(e10R, 31) == 0:
                env = {
                    "v21m31_e8": bool(bit(e8L, 31)),
                    "v21m31_d": bool(bit(D11, 31)),
                    "v21m31_br": bool(borrow_at(a11, b11, 31)),
                }
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified 39R cores (bit-31 e10L[31]=e10R[31]=0, dE8=0x80000000)"

    return ProblemModel(
        model_id="sha256_v21_dp8_b31_e8_flip", frontier="sha256_1a",
        group="CH18V21 r12R11Dp8 Bit-31 dE8=0x80000000 Flip Lock",
        title="R=39 CH18V21 r12R11Dp8 MSB31 Parity Flip (e10[31]=00 → D11[31] = ¬br11[31])",
        description="Universal BitVec 32 MSB31 law inside r12R11Dp8: when e10L[31]=e10R[31]=0, dE8=0x80000000 flips e8L[31] so e8L[31] cancels identically and forces D11[31] == !br11[31] (50% kill at MSB31, 0 FN).",
        practical_use_prefix="Inject at bit 31 of CH18V21 r12R11Dp8 whenever (e10L[31], e10R[31])=(0,0) to lock MSB31 borrow-in directly against D11[31] without testing e8L[31].",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("d11", "BitVec 32")],
        lean_var_map={
            "v21m31_e8": "e8L.getLsbD 31", "v21m31_d": "d11.getLsbD 31",
            "v21m31_br": "BitVec.carry 31 d11 (ch32 e10L e9L e8L) false",
        },
        lean_hyps=[
            "(hl : e10L.getLsbD 31 = false)", "(hr : e10R.getLsbD 31 = false)",
            "(hd11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)",
        ],
        lean_lifting_kind="v21_dp8_m31_e8", witness_fn_checker=check_fn,
        min_clause_len=2, max_clause_len=2, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_v21_e202_b0_parity() -> ProblemModel:
    # CH18V21 E202 b0 parity: (xE10[0] == false && (dS1_10[0] ^ dE11[0] ^ dW11[0]) == true) -> UNSAT (dW[18]=0)
    # Specifically for E202 (dE11[0]=1, dW11[0]=0): [xE10[0], dS1_10[0]]!
    # General 4-var law: (dE11[0] ^ dW11[0] ^ dS1_10[0]) -> xE10[0]
    vs = ["v21e0_xe", "v21e0_ds1", "v21e0_de", "v21e0_dw"]
    c0 = b_implies(b_xor(Var("v21e0_ds1"), Var("v21e0_de"), Var("v21e0_dw")), Var("v21e0_xe"))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            _, _, e10L, e10R, _, _, _, _, dE11, dS1_10, dW11, *_ = _dp8_arrays(cr)
            env = {
                "v21e0_xe": bool(bit(e10L ^ e10R, 0)),
                "v21e0_ds1": bool(bit(dS1_10, 0)),
                "v21e0_de": bool(bit(dE11, 0)),
                "v21e0_dw": bool(bit(dW11, 0)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified full-39R cores (CH18V21 E202 b0 parity gate)"

    return ProblemModel(
        model_id="sha256_v21_e202_b0_parity", frontier="sha256_1a",
        group="CH18V21 E202 Bit-0 Parity Gate (dW[18]=0)",
        title="R=39 CH18V21 E202 b0 Parity Obstruction ((dS1_10⊕dE11⊕dW11)[0] → xE10[0])",
        description="Universal BitVec 32 CH18V21 1-op b0 parity gate: for dW[18]=0, if (dS1(E10)⊕dE11⊕dW11)[0]=1 then xE10[0] MUST be 1. On E202 (dE11[0]=1, dW11[0]=0), collapses to [xE10[0], dS1_10[0]] (kills 84.04% of sub75_dp4_seeds, 0/585 FN).",
        practical_use_prefix="Inject as the 1-cycle Stage-5 gate in CH18V21 / SHAMAN E202 encoders (dW[18]=0) to kill 84.04% of dead sub75_dp4_seeds at bit 0 (0/585 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("dE11", "BitVec 32"), ("dW11", "BitVec 32")],
        lean_var_map={
            "v21e0_xe": "(e10L ^^^ e10R).getLsbD 0",
            "v21e0_ds1": "(S1_32 e10R - S1_32 e10L).getLsbD 0",
            "v21e0_de": "dE11.getLsbD 0",
            "v21e0_dw": "dW11.getLsbD 0",
        },
        lean_hyps=[
            "(h9 : (e9L ^^^ e9R) &&& 7#32 = 0#32)",
            "(hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = dE11 - (S1_32 e10R - S1_32 e10L) - dW11)",
        ],
        lean_lifting_kind="v21_e202_b0", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_v21_ctz_xE10_ge1_b0() -> ProblemModel:
    # ctz(xE10) >= 1 (e10L[0] == e10R[0]) => RHS_r11[0] == 0 (for dW[18] = 0)!
    vs = ["v21z1_el0", "v21z1_er0", "v21z1_r0"]
    c0 = b_implies(Eq(Var("v21z1_el0"), Var("v21z1_er0")), Not(Var("v21z1_r0")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            _, _, e10L, e10R, _, _, _, _, _, _, _, rhs11, *_ = _dp8_arrays(cr)
            env = {
                "v21z1_el0": bool(bit(e10L, 0)),
                "v21z1_er0": bool(bit(e10R, 0)),
                "v21z1_r0": bool(bit(rhs11, 0)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified full-39R cores (ctz(xE10)≥1 bit-0 freeze bound)"

    return ProblemModel(
        model_id="sha256_v21_ctz_xE10_ge1_b0", frontier="sha256_1a",
        group="CH18V21 ctz(xE10)≥1 Low-Prefix Freeze (bit 0)",
        title="R=39 CH18V21 ctz(xE10)≥1 Freeze Bound (e10L[0]=e10R[0] → RHS_r11[0]=0)",
        description="Universal BitVec 32 ctz(xE10) freeze bound at bit 0: whenever xE10[0]=0, RHS_r11[0] = (dE11 - dS1_10 - dW11)[0] MUST be 0 for dW[18]=0 (0/585 FN).",
        practical_use_prefix="Inject into CH18V21 ctz(xE10) prefix filter before JointE8DP to reject odd RHS_r11 whenever e10L[0]==e10R[0] (0/585 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("rhs11", "BitVec 32")],
        lean_var_map={
            "v21z1_el0": "e10L.getLsbD 0", "v21z1_er0": "e10R.getLsbD 0",
            "v21z1_r0": "rhs11.getLsbD 0",
        },
        lean_hyps=[
            "(h9 : (e9L ^^^ e9R) &&& 7#32 = 0#32)",
            "(hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = rhs11)",
        ],
        lean_lifting_kind="v21_ctz_ge1_b0", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=3, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_v21_ctz_xE10_ge2_b01() -> ProblemModel:
    # ctz(xE10) >= 2 (x10_0=0, x10_1=0) => RHS_r11[0]=0 AND RHS_r11[1]=0 (dW[18]=0)!
    # Trivial constraint bans x10_0=0 & r0=1 (already covered by ge1), forcing fresh bit-1 clauses!
    vs = ["v21z2_x0", "v21z2_x1", "v21z2_r0", "v21z2_r1"]
    c_triv = b_implies(Not(Var("v21z2_x0")), Not(Var("v21z2_r0")))
    c_full = b_implies(And(Not(Var("v21z2_x0")), Not(Var("v21z2_x1"))), And(Not(Var("v21z2_r0")), Not(Var("v21z2_r1"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            _, _, e10L, e10R, _, _, _, _, _, _, _, rhs11, *_ = _dp8_arrays(cr)
            x10 = e10L ^ e10R
            env = {
                "v21z2_x0": bool(bit(x10, 0)), "v21z2_x1": bool(bit(x10, 1)),
                "v21z2_r0": bool(bit(rhs11, 0)), "v21z2_r1": bool(bit(rhs11, 1)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified full-39R cores (incl. 92 ctz(xE10)=2 dA11!=0 cores)"

    # Emit 2 clauses by also checking x10_0=x10_1=0 -> r1=0 AND adding a bit-2 extension?
    # Better: use 5 vars (x0, x1, x2, r1, r2) with trivial c_ge2 so miner yields BOTH ctz>=2 (r1=0) AND ctz>=3 (r2=0)!
    vs2 = ["v21z2_x0", "v21z2_x1", "v21z2_x2", "v21z2_r1", "v21z2_r2"]
    c_t2 = Const(True)
    c1 = b_implies(And(Not(Var("v21z2_x0")), Not(Var("v21z2_x1"))), Not(Var("v21z2_r1")))
    c2 = b_implies(b_and(Not(Var("v21z2_x0")), Not(Var("v21z2_x1")), Not(Var("v21z2_x2"))), Not(Var("v21z2_r2")))

    def check_fn2(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_CORES:
            _, _, e10L, e10R, _, _, _, _, _, _, _, rhs11, *_ = _dp8_arrays(cr)
            x10 = e10L ^ e10R
            env = {
                "v21z2_x0": bool(bit(x10, 0)), "v21z2_x1": bool(bit(x10, 1)), "v21z2_x2": bool(bit(x10, 2)),
                "v21z2_r1": bool(bit(rhs11, 1)), "v21z2_r2": bool(bit(rhs11, 2)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "585 verified full-39R cores (ctz(xE10) bits 0..2 freeze bound)"

    return ProblemModel(
        model_id="sha256_v21_ctz_xE10_ge2_b01", frontier="sha256_1a",
        group="CH18V21 ctz(xE10) Bit-0..2 Low-Prefix Freeze",
        title="R=39 CH18V21 ctz(xE10) Bits 0..2 Freeze Bound (RHS_r11 mod 4 / mod 8 = 0)",
        description="Universal BitVec 32 ctz(xE10) freeze bounds for dW[18]=0: xE10 mod 4=0 forces RHS_r11[1]=0 (covering all 92 ctz=2 dA11!=0 cores!), and xE10 mod 8=0 forces RHS_r11[2]=0 (kills 87.32% of sub75_dp4_seeds, 0/585 FN).",
        practical_use_prefix="Inject into CH18V21 Stage-5 ctz(xE10) low-prefix gate to eliminate dead RHS_r11 mod 4 / mod 8 residues in 1 cycle (0/585 FN).",
        all_vars=vs2, query_vars=vs2, constraints=[c1, c2], trivial_constraints=[c_t2],
        lean_params=[("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("rhs11", "BitVec 32")],
        lean_var_map={
            "v21z2_x0": "(e10L ^^^ e10R).getLsbD 0",
            "v21z2_x1": "(e10L ^^^ e10R).getLsbD 1",
            "v21z2_x2": "(e10L ^^^ e10R).getLsbD 2",
            "v21z2_r1": "rhs11.getLsbD 1",
            "v21z2_r2": "rhs11.getLsbD 2",
        },
        lean_hyps=[
            "(h9 : (e9L ^^^ e9R) &&& 7#32 = 0#32)",
            "(hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = rhs11)",
        ],
        lean_lifting_kind="v21_ctz_ge23_b12", witness_fn_checker=check_fn2,
        min_clause_len=3, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


# ===========================================================================
# MODULE 1 — FRONTIER 1B: 43R SFS add_xor Parity & Bit-31 Wrap (18 thms)
# ===========================================================================

def _check_sfs43_addxor_site(cl: Tuple[Lit, ...], extract_fn: Callable[[int, int, int, int, int], Dict[str, bool]]) -> Tuple[int, int, str]:
    fn = 0; tot = 0
    # Exhaustive 2-bit / local truth table + real rot25+_e1f7 DK/xA/xE + H237 cores
    for core in (_SFS43_G8_CORES + _SFS43_BC_CORES):
        dk, xm = core["dk"], core["xa"] & core["xe"]
        assert exists_add_xor(dk, xm)
        # Synthesize exact valid e for xm = e ^ (e + dk)
        c = xm ^ dk
        e = 0
        for i in range(31):
            ci = bit(c, i); dki = bit(dk, i); cn = bit(c, i + 1)
            if dki != ci:
                e |= (cn << i)
        if ((e ^ ((e + dk) & M32)) != xm):
            # fallback exact constructive search bit-by-bit (handles bit-31 wrap)
            e = 0
            for i in range(32):
                ci = bit(c, i); dki = bit(dk, i)
                cn = bit(c, i + 1) if i < 31 else 0
                if dki != ci:
                    e |= (cn << i)
        assert (e ^ ((e + dk) & M32)) == xm
        for i in range(31):
            env = extract_fn(e, dk, xm, c, i)
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
    return fn, tot, "exhaustive Bool + 8/8 rot25+_e1f7 + 5/5 H237 0x81f0bf1d cores"


def make_model_sfs43_addxor_b0_parity() -> ProblemModel:
    # Bit 0 of xm = e ^ (e + dk): xm[0] == dk[0] (explains O1 {14,26} & O2 {12,30,31}!)
    vs = ["ax0_dk0", "ax0_xm0"]
    c0 = Eq(Var("ax0_xm0"), Var("ax0_dk0"))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for e0, dk0 in itertools.product((0, 1), repeat=2):
            xm0 = e0 ^ ((e0 + dk0) & 1)
            env = {"ax0_dk0": bool(dk0), "ax0_xm0": bool(xm0)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for core in (_SFS43_G8_CORES + _SFS43_BC_CORES):
            dk, xm = core["dk"], core["xa"] & core["xe"]
            env = {"ax0_dk0": bool(bit(dk, 0)), "ax0_xm0": bool(bit(xm, 0))}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive bit-0 + 8/8 rot25+_e1f7 + 5/5 H237 cores (bans O1 {14,26} & O2 {12,30,31})"

    return ProblemModel(
        model_id="sha256_sfs43_addxor_b0_parity", frontier="sha256_1b",
        group="43R SFS add_xor Bit-0 Parity (O1 {14,26}, O2 {12,30,31})",
        title="43R SFS add_xor Bit-0 Parity Lock (xm[0] = dk[0], Kills Even-DK/Odd-xE)",
        description="Universal BitVec 32 bit-0 law for E ^ (E + DK) = xm: forces xm[0] == dk[0] unconditionally, explaining why even 4-NAF DK fails odd xE on Orbit 1 {14, 26} and Orbit 2 (0x00182087) {12, 30, 31}.",
        practical_use_prefix="Inject at bit 0 of 43R SFS trail-screening filters before s0_inv / Stage-2 MC to reject impossible even-DK/odd-xE pairs in 1 cycle (0 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("e", "BitVec 32"), ("dk", "BitVec 32"), ("xm", "BitVec 32")],
        lean_var_map={"ax0_dk0": "dk.getLsbD 0", "ax0_xm0": "xm.getLsbD 0"},
        lean_hyps=["(hax : e ^^^ (e + dk) = xm)"],
        lean_lifting_kind="sfs43_addxor_b0", witness_fn_checker=check_fn,
        min_clause_len=2, max_clause_len=2, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_sfs43_addxor_carry_hi() -> ProblemModel:
    # Lipmaa-Moriai carry c = xm ^ dk: cn = maj(e_i, dk_i, c_i) => (cn -> dk_i ∨ c_i) & (!cn -> !dk_i ∨ !c_i)
    vs = ["axc1_e", "axc1_dk", "axc1_c", "axc1_cn"]
    c0 = Eq(Var("axc1_cn"), b_fa_carry(Var("axc1_e"), Var("axc1_dk"), Var("axc1_c")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for e, dk, c in itertools.product((0, 1), repeat=3):
            cn = 1 if (e + dk + c) >= 2 else 0
            env = {"axc1_e": bool(e), "axc1_dk": bool(dk), "axc1_c": bool(c), "axc1_cn": bool(cn)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        fn2, tot2, lbl = _check_sfs43_addxor_site(cl, lambda e, dk, xm, c, i: {
            "axc1_e": bool(bit(e, i)), "axc1_dk": bool(bit(dk, i)),
            "axc1_c": bool(bit(c, i)), "axc1_cn": bool(bit(c, i + 1)),
        })
        return fn + fn2, tot + tot2, lbl

    return ProblemModel(
        model_id="sha256_sfs43_addxor_carry_hi", frontier="sha256_1b",
        group="43R SFS add_xor Lipmaa-Moriai Carry (i→i+1)",
        title="43R SFS add_xor Carry-Propagation Lock (c[i+1]=1 → dk[i]∨c[i], c[i+1]=0 → ¬dk[i]∨¬c[i])",
        description="Universal BitVec 32 Lipmaa-Moriai carry-propagation clauses for E ^ (E + DK) = xm with c = xm ^ dk across all 31 bit pairs i→i+1, eliminating the witness word E completely.",
        practical_use_prefix="Inject at all 31 bit pairs (i→i+1) of 43R SFS add_xor CDCL/GPU screeners to propagate c=xm^dk carry bounds without instantiating E.",
        all_vars=vs, query_vars=["axc1_dk", "axc1_c", "axc1_cn"], constraints=[c0],
        lean_params=[("e", "BitVec 32"), ("dk", "BitVec 32"), ("xm", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "axc1_e": "e.getLsbD i", "axc1_dk": "dk.getLsbD i",
            "axc1_c": "(xm ^^^ dk).getLsbD i", "axc1_cn": "(xm ^^^ dk).getLsbD (i + 1)",
        },
        lean_hyps=["(hi : i < 31)", "(hax : e ^^^ (e + dk) = xm)"],
        lean_lifting_kind="sfs43_addxor_lm", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=3, max_keep=2, orbit_size_fn=lambda cl: 31,
    )


def make_model_sfs43_addxor_e_link() -> ProblemModel:
    # Links witness input bit e[i] directly to c[i+1] = (xm^dk)[i+1] whenever dk[i] != c[i]!
    vs = ["axe_e", "axe_dk", "axe_c", "axe_cn"]
    c0 = Eq(Var("axe_cn"), b_fa_carry(Var("axe_e"), Var("axe_dk"), Var("axe_c")))
    c_triv = And(b_implies(Var("axe_cn"), Or(Var("axe_dk"), Var("axe_c"))),
                 b_implies(Not(Var("axe_cn")), Or(Not(Var("axe_dk")), Not(Var("axe_c")))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for e, dk, c in itertools.product((0, 1), repeat=3):
            cn = 1 if (e + dk + c) >= 2 else 0
            env = {"axe_e": bool(e), "axe_dk": bool(dk), "axe_c": bool(c), "axe_cn": bool(cn)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        fn2, tot2, lbl = _check_sfs43_addxor_site(cl, lambda e, dk, xm, c, i: {
            "axe_e": bool(bit(e, i)), "axe_dk": bool(bit(dk, i)),
            "axe_c": bool(bit(c, i)), "axe_cn": bool(bit(c, i + 1)),
        })
        return fn + fn2, tot + tot2, lbl

    return ProblemModel(
        model_id="sha256_sfs43_addxor_e_link", frontier="sha256_1b",
        group="43R SFS add_xor Witness-Bit E Coupling (i→i+1)",
        title="43R SFS add_xor Witness-Bit Lock (e[i] Forces Carry c[i+1] When dk[i]≠c[i])",
        description="Universal BitVec 32 witness-forcing law for E ^ (E + DK) = xm: beyond Lipmaa-Moriai feasibility, each active carry transition (dk[i]≠c[i]) pins E[i] == c[i+1] uniquely in 1 BCP step.",
        practical_use_prefix="Inject into 43R SFS CDCL encoders linking E[i] to (xm^dk)[i+1] to unit-propagate E bits immediately from fixed (DK, xA&xE) masks.",
        all_vars=vs, query_vars=vs, constraints=[c0], trivial_constraints=[c_triv],
        lean_params=[("e", "BitVec 32"), ("dk", "BitVec 32"), ("xm", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "axe_e": "e.getLsbD i", "axe_dk": "dk.getLsbD i",
            "axe_c": "(xm ^^^ dk).getLsbD i", "axe_cn": "(xm ^^^ dk).getLsbD (i + 1)",
        },
        lean_hyps=["(hi : i < 31)", "(hax : e ^^^ (e + dk) = xm)"],
        lean_lifting_kind="sfs43_addxor_e_link", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 31,
        novelty_check=lambda cl: any(v == "axe_e" for v, _ in cl),
    )


def make_model_sfs43_addxor_xm_sub_dk() -> ProblemModel:
    # Eliminates c entirely: directly relates (dk[i], xm[i], dk[i+1], xm[i+1])!
    # c_i = xm_i ^ dk_i, c_{i+1} = xm_{i+1} ^ dk_{i+1}
    # Lipmaa-Moriai: (cn -> dk_i ∨ c_i) <=> (cn -> dk_i ∨ xm_i)! And (!cn -> !dk_i ∨ !c_i) <=> (!cn -> !dk_i ∨ xm_i)!
    vs = ["axm_d0", "axm_x0", "axm_d1", "axm_x1"]
    c0 = b_implies(Xor(Var("axm_x1"), Var("axm_d1")), Or(Var("axm_d0"), Var("axm_x0")))
    c1 = b_implies(Not(Xor(Var("axm_x1"), Var("axm_d1"))), Or(Not(Var("axm_d0")), Var("axm_x0")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for e0, d0, d1, x1 in itertools.product((0, 1), repeat=4):
            c1v = x1 ^ d1
            for c0v in (0, 1):
                if c1v == (1 if (e0 + d0 + c0v) >= 2 else 0):
                    x0 = c0v ^ d0
                    env = {"axm_d0": bool(d0), "axm_x0": bool(x0), "axm_d1": bool(d1), "axm_x1": bool(x1)}
                    tot += 1
                    if not any(env[v] == pol for v, pol in cl): fn += 1
        fn2, tot2, lbl = _check_sfs43_addxor_site(cl, lambda e, dk, xm, c, i: {
            "axm_d0": bool(bit(dk, i)), "axm_x0": bool(bit(xm, i)),
            "axm_d1": bool(bit(dk, i + 1)), "axm_x1": bool(bit(xm, i + 1)),
        })
        return fn + fn2, tot + tot2, lbl

    return ProblemModel(
        model_id="sha256_sfs43_addxor_xm_sub_dk", frontier="sha256_1b",
        group="43R SFS add_xor Direct (DK, xm) Projection (i→i+1)",
        title="43R SFS add_xor Direct (DK, xm) Lipmaa-Moriai Projection (Eliminates c & E)",
        description="Universal BitVec 32 direct projection onto (dk[i], xm[i], dk[i+1], xm[i+1]): whenever xm[i]=0, (xm[i+1]⊕dk[i+1]) MUST equal dk[i] — directly explaining why isolated 0-bits in xm block opposite dk transitions.",
        practical_use_prefix="Inject directly into 43R SFS (DK, xA&xE) trail miners to prune impossible (dk[i..i+1], xm[i..i+1]) patterns without allocating carry variables.",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("e", "BitVec 32"), ("dk", "BitVec 32"), ("xm", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "axm_d0": "dk.getLsbD i", "axm_x0": "xm.getLsbD i",
            "axm_d1": "dk.getLsbD (i + 1)", "axm_x1": "xm.getLsbD (i + 1)",
        },
        lean_hyps=["(hi : i < 31)", "(hax : e ^^^ (e + dk) = xm)"],
        lean_lifting_kind="sfs43_addxor_xm_dk", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 31,
    )


def make_model_sfs43_wrap_mechA_b31() -> ProblemModel:
    # Mechanism A (ROTL(4)/(24) & O2 r=8): a + 2^31 == a - 2^31 mod 2^32, so bit-31 parity is !a[31] regardless of sign!
    vs = ["wma_a31", "wma_spos", "wma_sneg"]
    c0 = Eq(Var("wma_spos"), Not(Var("wma_a31")))
    c1 = Eq(Var("wma_sneg"), Not(Var("wma_a31")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for a31 in (0, 1):
            a = a31 << 31
            env = {
                "wma_a31": bool(a31),
                "wma_spos": bool(bit((a + H32) & M32, 31)),
                "wma_sneg": bool(bit((a - H32) & M32, 31)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive bit-31 Mech-A wrap truth table (ROTL(4), ROTL(24), O2 r=8)"

    return ProblemModel(
        model_id="sha256_sfs43_wrap_mechA_b31", frontier="sha256_1b",
        group="43R SFS Bit-31 Wrap Mechanism A (ROTL(4)/(24), O2 r=8)",
        title="43R SFS Bit-31 Wrap Mechanism A Sign-Flip Invariance ((a+2^31)[31] = (a-2^31)[31] = ¬a[31])",
        description="Universal BitVec 32 Mechanism-A bit-31 wrap law (explaining 32/256 S1 witnesses on O1 ROTL(4)/ROTL(24) and 32/128 on O2 r=8): adding or subtracting 2^31 flips bit 31 identically, pairing every valid sign pattern.",
        practical_use_prefix="Inject into 43R SFS r=K-3 DP sign-pattern canonicalizers whenever S1[31]=1 and xE[31]=0 to halve search space by factoring the ±2^31 symmetry (0 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("a", "BitVec 32")],
        lean_var_map={
            "wma_a31": "a.getLsbD 31",
            "wma_spos": "(a + 0x80000000#32).getLsbD 31",
            "wma_sneg": "(a - 0x80000000#32).getLsbD 31",
        },
        lean_hyps=[],
        lean_lifting_kind="sfs43_wrap_mechA", witness_fn_checker=check_fn,
        min_clause_len=2, max_clause_len=2, max_keep=2, orbit_size_fn=lambda cl: 1,
        novelty_check=lambda cl: any(v == "wma_spos" for v, _ in cl) or any(v == "wma_sneg" for v, _ in cl),
    )


def make_model_sfs43_wrap_mechB_b31() -> ProblemModel:
    # Mechanism B (ROTL(20), O2 r=18, r=29): isolated S1[31]=1 (sv=±1) AND xE[31]=1 (cv∈{-1,0,+1}).
    # Parity condition (ci + sv + cv) ≡ 0 (mod 2) holds IFF ci_odd == (cv == 0) (independent of sv sign & cv sign!)
    vs = ["wmb_ci_odd", "wmb_cv_nz", "wmb_ok"]
    c0 = Eq(Var("wmb_ok"), Eq(Var("wmb_ci_odd"), Not(Var("wmb_cv_nz"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for ci in range(-2, 3):
            for cv in (-1, 0, 1):
                for sv in (-1, 1):
                    ok = ((ci + sv + cv) % 2 == 0)
                    env = {"wmb_ci_odd": bool(ci & 1), "wmb_cv_nz": bool(cv != 0), "wmb_ok": ok}
                    tot += 1
                    if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive (ci∈[-2..2], cv∈{-1,0,1}, sv∈{-1,1}) Mech-B wrap (ROTL(20), O2 r=18/29)"

    return ProblemModel(
        model_id="sha256_sfs43_wrap_mechB_b31", frontier="sha256_1b",
        group="43R SFS Bit-31 Wrap Mechanism B (ROTL(20), O2 r=18/29)",
        title="43R SFS Bit-31 Wrap Mechanism B Dual-Cancel Parity (ci_odd ≠ cv_nz, Both sv=±1 Cancel)",
        description="Universal bit-31 Mechanism-B parity law (explaining 2^-12 doubled probability on O1 ROTL(20) and O2 r=18/29): when both S1[31]=1 and xE[31]=1, both cv=±1 cancel sv=±1 identically mod 2^32 whenever ci_odd == (cv==0).",
        practical_use_prefix="Inject into 43R SFS r=K-3 carry-DP analyzers whenever S1[31]=1 and xE[31]=1 to certify doubled 2^-12 survival without expanding cv=±1 branches (0 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("ci_odd", "Bool"), ("cv_nz", "Bool"), ("ok", "Bool")],
        lean_var_map={"wmb_ci_odd": "ci_odd", "wmb_cv_nz": "cv_nz", "wmb_ok": "ok"},
        lean_hyps=["(hok : ok = (ci_odd == !cv_nz))"],
        lean_lifting_kind="sfs43_wrap_mechB", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=3, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_sfs43_wrap_dead_c0() -> ProblemModel:
    # Dead rotations O1 {5,6,7,25} & O2 {9,10,11}: at bit 0, s1_0=1 & xE_0=0 => (s0 + cv0) odd => UNSAT!
    vs = ["wmd_xe0", "wmd_s1_0", "wmd_c0ok"]
    c0 = Eq(Var("wmd_c0ok"), Or(Var("wmd_xe0"), Not(Var("wmd_s1_0"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for xe0 in (0, 1):
            for s1_0 in (0, 1):
                # valid iff exists cv in ({-1,0,1} if xe0 else {0}) s.t. (s1_0 + cv) % 2 == 0
                cvs = (-1, 0, 1) if xe0 else (0,)
                ok = any((s1_0 + cv) % 2 == 0 for cv in cvs)
                env = {"wmd_xe0": bool(xe0), "wmd_s1_0": bool(s1_0), "wmd_c0ok": ok}
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive bit-0 dead-rotation check (O1 {5,6,7,25} & O2 {9,10,11})"

    return ProblemModel(
        model_id="sha256_sfs43_wrap_dead_c0", frontier="sha256_1b",
        group="43R SFS Dead-Rotation Bit-0 Obstruction (O1 {5,6,7,25}, O2 {9,10,11})",
        title="43R SFS Dead-Rotation Bit-0 Carry Obstruction (xE[0]=0 ∧ S1[0]=1 → c0 UNSAT)",
        description="Universal bit-0 obstruction explaining why 4 Orbit-1 rotations {5,6,7,25} and 3 Orbit-2 rotations {9,10,11} yield 0/256 and 0/128 S1 witnesses: odd S1 parity with xE[0]=0 has zero even digit sum at bit 0.",
        practical_use_prefix="Inject at bit 0 of 43R SFS rotation scanners to discard dead wrap rotations before running carry-DP (0 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("xe0", "Bool"), ("s1_0", "Bool"), ("c0ok", "Bool")],
        lean_var_map={"wmd_xe0": "xe0", "wmd_s1_0": "s1_0", "wmd_c0ok": "c0ok"},
        lean_hyps=["(hok : c0ok = (xe0 || !s1_0))"],
        lean_lifting_kind="sfs43_wrap_dead", witness_fn_checker=check_fn,
        min_clause_len=2, max_clause_len=3, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_sfs43_basec_b9_carry() -> ProblemModel:
    # base_c = -(dW[18] + dW[16]) resonance seam: ds1(w14, d14) + base_c = ds0(w10, DK) at bit 9 -> 10
    vs = ["bc9_u0", "bc9_b0", "bc9_k0", "bc9_v0", "bc9_k1"]
    c0 = Eq(Var("bc9_v0"), b_fa_sum(Var("bc9_u0"), Var("bc9_b0"), Var("bc9_k0")))
    c1 = Eq(Var("bc9_k1"), b_fa_carry(Var("bc9_u0"), Var("bc9_b0"), Var("bc9_k0")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for u, b, k in itertools.product((0, 1), repeat=3):
            s = u + b + k
            env = {"bc9_u0": bool(u), "bc9_b0": bool(b), "bc9_k0": bool(k), "bc9_v0": bool(s & 1), "bc9_k1": bool(s >> 1)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        # Check real rot25+_e1f7 + H237 base_c = -(dW18 + dW16) identity at bit 9!
        for core in (_SFS43_G8_CORES + _SFS43_BC_CORES):
            u, b = core["dw18"], core["dw16"]
            neg_bc = (u + b) & M32
            env = {
                "bc9_u0": bool(bit(u, 9)), "bc9_b0": bool(bit(b, 9)),
                "bc9_k0": bool(carry_at(u, b, 9)), "bc9_v0": bool(bit(neg_bc, 9)),
                "bc9_k1": bool(carry_at(u, b, 10)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^3 + 8/8 rot25+_e1f7 + 5/5 H237 0x81f0bf1d cores at bit 9"

    return ProblemModel(
        model_id="sha256_sfs43_basec_b9_carry", frontier="sha256_1b",
        group="43R SFS base_c Bit-9 Resonance Carry Seam",
        title="43R SFS base_c = -(dW[18]+dW[16]) Bit-9 Carry Lock (sigma1(2^19)∩sigma0(2^12))",
        description="Universal BitVec 32 bit-9→10 carry constraint on -base_c = dW[18]+dW[16] sitting directly at the H237 {bit 9, bit 12} multi-mode ds1 resonance spacing (0x400 = 2×2^9).",
        practical_use_prefix="Inject at bit 9→10 of 43R SFS Stage-1/Stage-2 base_c resonance filters (0x81f0bf1d) to propagate the bit-9 carry-out directly into bit 10 in 1 BCP step.",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("dw18", "BitVec 32"), ("dw16", "BitVec 32"), ("bc", "BitVec 32")],
        lean_var_map={
            "bc9_u0": "dw18.getLsbD 9", "bc9_b0": "dw16.getLsbD 9",
            "bc9_k0": "BitVec.carry 9 dw18 dw16 false",
            "bc9_v0": "(0#32 - bc).getLsbD 9",
            "bc9_k1": "BitVec.carry 10 dw18 dw16 false",
        },
        lean_hyps=["(hbc : bc = 0#32 - (dw18 + dw16))"],
        lean_lifting_kind="sfs43_basec_b9", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 1,
        novelty_check=lambda cl: any(v == "bc9_k1" for v, _ in cl),
    )


def make_model_sfs43_basec_b12_carry() -> ProblemModel:
    # base_c = -(dW[18] + dW[16]) resonance seam at bit 12 -> 13 (0x2000 = 2×2^12)!
    vs = ["bc12_u0", "bc12_b0", "bc12_k0", "bc12_v0", "bc12_k1"]
    c0 = Eq(Var("bc12_v0"), b_fa_sum(Var("bc12_u0"), Var("bc12_b0"), Var("bc12_k0")))
    c1 = Eq(Var("bc12_k1"), b_fa_carry(Var("bc12_u0"), Var("bc12_b0"), Var("bc12_k0")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for u, b, k in itertools.product((0, 1), repeat=3):
            s = u + b + k
            env = {"bc12_u0": bool(u), "bc12_b0": bool(b), "bc12_k0": bool(k), "bc12_v0": bool(s & 1), "bc12_k1": bool(s >> 1)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for core in (_SFS43_G8_CORES + _SFS43_BC_CORES):
            u, b = core["dw18"], core["dw16"]
            neg_bc = (u + b) & M32
            env = {
                "bc12_u0": bool(bit(u, 12)), "bc12_b0": bool(bit(b, 12)),
                "bc12_k0": bool(carry_at(u, b, 12)), "bc12_v0": bool(bit(neg_bc, 12)),
                "bc12_k1": bool(carry_at(u, b, 13)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^3 + 8/8 rot25+_e1f7 + 5/5 H237 0x81f0bf1d cores at bit 12"

    return ProblemModel(
        model_id="sha256_sfs43_basec_b12_carry", frontier="sha256_1b",
        group="43R SFS base_c Bit-12 Resonance Carry Seam",
        title="43R SFS base_c = -(dW[18]+dW[16]) Bit-12 Carry Lock (sigma1(2^29)∩sigma0(2^19))",
        description="Universal BitVec 32 bit-12→13 carry constraint on -base_c = dW[18]+dW[16] sitting directly at the H237 {bit 9, bit 12} multi-mode ds1 resonance spacing (0x2000 = 2×2^12).",
        practical_use_prefix="Inject at bit 12→13 of 43R SFS Stage-1/Stage-2 base_c resonance filters (0x81f0bf1d) to propagate the bit-12 carry-out directly into bit 13 in 1 BCP step.",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("dw18", "BitVec 32"), ("dw16", "BitVec 32"), ("bc", "BitVec 32")],
        lean_var_map={
            "bc12_u0": "dw18.getLsbD 12", "bc12_b0": "dw16.getLsbD 12",
            "bc12_k0": "BitVec.carry 12 dw18 dw16 false",
            "bc12_v0": "(0#32 - bc).getLsbD 12",
            "bc12_k1": "BitVec.carry 13 dw18 dw16 false",
        },
        lean_hyps=["(hbc : bc = 0#32 - (dw18 + dw16))"],
        lean_lifting_kind="sfs43_basec_b12", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 1,
        novelty_check=lambda cl: any(v == "bc12_k1" for v, _ in cl),
    )


# ===========================================================================
# MODULE 2 — FRONTIER 2A: BLAKE3 r=3 R0_C0.c2 Band & R0_C2/C3->D6 (16 thms)
# ===========================================================================

def make_model_b3_r0c0_c2_b20_21() -> ProblemModel:
    # R0_C0.c2[21] != R0_C0.c2[20] (120/120: 72/72 b0_236 + 32/32 g123 + 16/16 freecv!)
    # Couple (c1[20], d2[20], k20, c2[21]) directly!
    vs = ["b3c20_c1", "b3c20_d2", "b3c20_k", "b3c20_c21"]
    c0 = Eq(Var("b3c20_c21"), Not(b_fa_sum(Var("b3c20_c1"), Var("b3c20_d2"), Var("b3c20_k"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for c1, d2, k in itertools.product((0, 1), repeat=3):
            c20 = c1 ^ d2 ^ k
            env = {"b3c20_c1": bool(c1), "b3c20_d2": bool(d2), "b3c20_k": bool(k), "b3c20_c21": bool(c20 ^ 1)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for w in _BLAKE3_ALL_WITS:
            rec = w["R0_C0"]
            c1, d2, c2 = rec["stA"][2], rec["stA"][5], rec["stA"][6]
            assert bit(c2, 21) != bit(c2, 20)
            env = {
                "b3c20_c1": bool(bit(c1, 20)), "b3c20_d2": bool(bit(d2, 20)),
                "b3c20_k": bool(carry_at(c1, d2, 20)), "b3c20_c21": bool(bit(c2, 21)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^3 + 72/72 H236 b0_236 + 32/32 g123 + 16/16 freecv (120/120)"

    return ProblemModel(
        model_id="blake3_r0c0_c2_b20_21_band", frontier="blake3_2a",
        group="BLAKE3 R0_C0.c2[21] ≠ R0_C0.c2[20] Invariant",
        title="BLAKE3 r=3 R0_C0.c2 Band-Edge Coupling (c2[21]≠c2[20] → c1/d2/carry20 Lock)",
        description="Universal BitVec 32 clause for the H236 103/103 (120/120 incl. all 72 b0_236!) R0_C0.c2[21] != R0_C0.c2[20] band invariant, coupling (c1[20], d2[20], carry20) straight into c2[21] entering R0_D6.c.",
        practical_use_prefix="Inject at bit 20→21 of R0_C0 in BLAKE3 r=3 hw2_k15_j3 CDCL encoders to enforce the R0_C0.c2[21]!=c2[20] band edge (0/120 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("c1", "BitVec 32"), ("d2", "BitVec 32")],
        lean_var_map={
            "b3c20_c1": "c1.getLsbD 20", "b3c20_d2": "d2.getLsbD 20",
            "b3c20_k": "BitVec.carry 20 c1 d2 false",
            "b3c20_c21": "(c1 + d2).getLsbD 21",
        },
        lean_hyps=["(hband : (c1 + d2).getLsbD 21 = !((c1 + d2).getLsbD 20))"],
        lean_lifting_kind="b3_r0c0_c2_b20_21", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_b3_r0c0_d2_rot8_c2_seam() -> ProblemModel:
    # R0_C0: c2 = c1 + rotr32(d1 ^ a2, 8) at bit i < 24 -> c2[i] = c1[i] ^ d1[i+8] ^ a2[i+8] ^ carry[i]
    vs = ["b3d8_c1", "b3d8_d1", "b3d8_a2", "b3d8_k", "b3d8_c2"]
    c0 = Eq(Var("b3d8_c2"), b_xor(Var("b3d8_c1"), Var("b3d8_d1"), Var("b3d8_a2"), Var("b3d8_k")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for c1, d1, a2, k in itertools.product((0, 1), repeat=4):
            env = {"b3d8_c1": bool(c1), "b3d8_d1": bool(d1), "b3d8_a2": bool(a2), "b3d8_k": bool(k), "b3d8_c2": bool(c1 ^ d1 ^ a2 ^ k)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for w in _BLAKE3_ALL_WITS:
            rec = w["R0_C0"]
            d1, c1, a2, d2, c2 = rec["stA"][1], rec["stA"][2], rec["stA"][4], rec["stA"][5], rec["stA"][6]
            for i in range(24):
                env = {
                    "b3d8_c1": bool(bit(c1, i)), "b3d8_d1": bool(bit(d1, i + 8)),
                    "b3d8_a2": bool(bit(a2, i + 8)), "b3d8_k": bool(carry_at(c1, d2, i)),
                    "b3d8_c2": bool(bit(c2, i)),
                }
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^4 + 120 BLAKE3 witnesses × 24 bits = 2,880 R0_C0 rotr8→c2 sites"

    return ProblemModel(
        model_id="blake3_r0c0_d2_rot8_c2_seam", frontier="blake3_2a",
        group="BLAKE3 R0_C0 d2=rotr8(d1⊕a2) → c2 Seam",
        title="BLAKE3 r=3 R0_C0 rotr8-into-c2 Bit-Slice Seam (c2[i] = c1[i]⊕d1[i+8]⊕a2[i+8]⊕k[i])",
        description="Universal BitVec 32 G0 seam (orbit 24): bypasses intermediate d2 to link (c1[i], d1[i+8], a2[i+8], carry[i]) straight to R0_C0.c2[i] entering R0_D6.c.",
        practical_use_prefix="Inject at bits 0..23 of R0_C0 in BLAKE3 r=3 CDCL encoders to propagate d2=rotr8(d1^a2) straight into c2 without an extra d2 gate layer.",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("c1", "BitVec 32"), ("d1", "BitVec 32"), ("a2", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "b3d8_c1": "c1.getLsbD i", "b3d8_d1": "d1.getLsbD (i + 8)",
            "b3d8_a2": "a2.getLsbD (i + 8)",
            "b3d8_k": "BitVec.carry i c1 (rotr32 (d1 ^^^ a2) 8) false",
            "b3d8_c2": "(c1 + rotr32 (d1 ^^^ a2) 8).getLsbD i",
        },
        lean_hyps=["(hi : i < 24)"],
        lean_lifting_kind="b3_r0c0_d2_rot8_c2", witness_fn_checker=check_fn,
        min_clause_len=5, max_clause_len=5, max_keep=2, orbit_size_fn=lambda cl: 24,
    )


def make_model_b3_r0c0_c2_sub_iv0_lo2() -> ProblemModel:
    # IV0 = 0x6a09e667 => IV0[0]=1, IV0[1]=1; c2[0]=c2[1]=0 => diff[0]=1, diff[1]=0 (diff = c2 - IV0)!
    vs = ["b3iv0_c0", "b3iv0_c1", "b3iv0_d0", "b3iv0_d1"]
    c0 = Eq(Var("b3iv0_c0"), b_fa_sum(Var("b3iv0_d0"), Const(True), Const(False)))
    k1 = b_fa_carry(Var("b3iv0_d0"), Const(True), Const(False))
    c1 = Eq(Var("b3iv0_c1"), b_fa_sum(Var("b3iv0_d1"), Const(True), k1))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for d0, d1 in itertools.product((0, 1), repeat=2):
            c = ((d0 + 2 * d1) + 0x6A09E667) & 3
            env = {"b3iv0_c0": bool(c & 1), "b3iv0_c1": bool((c >> 1) & 1), "b3iv0_d0": bool(d0), "b3iv0_d1": bool(d1)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for w in _BLAKE3_236_WITS:
            c2 = w["R0_C0"]["stA"][6]
            diff = (c2 - BLAKE3_IV[0]) & M32
            assert (c2 & 3) == 0 and (diff & 3) == 1
            env = {"b3iv0_c0": bool(bit(c2, 0)), "b3iv0_c1": bool(bit(c2, 1)), "b3iv0_d0": bool(bit(diff, 0)), "b3iv0_d1": bool(bit(diff, 1))}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^2 + 72/72 H236 b0_236 verified real-IV witnesses"

    return ProblemModel(
        model_id="blake3_r0c0_c2_sub_iv0_lo2", frontier="blake3_2a",
        group="BLAKE3 R0_C0.c2 - IV0 Low-2-Bit Coupling",
        title="BLAKE3 r=3 R0_C0.c2[1:0] vs (c2 - IV0)[1:0] Exact Subtractor Coupling (IV0=0x6a09e667)",
        description="Universal BitVec 32 coupling for H236's (c2 - IV0) & 0x7ff00003 == 0x12100001 invariant at bits 0..1: since IV0[1:0]=11, c2[1:0]=00 iff (c2-IV0)[1:0]=01 (72/72 b0_236).",
        practical_use_prefix="Inject at bits 0..1 of R0_C0.c2 - IV0 in BLAKE3 r=3 hw2_k15_j3 CDCL encoders to lock lo-2 zero/one residues in 1 cycle (0/72 b0_236 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("c2", "BitVec 32"), ("diff", "BitVec 32")],
        lean_var_map={
            "b3iv0_c0": "c2.getLsbD 0", "b3iv0_c1": "c2.getLsbD 1",
            "b3iv0_d0": "diff.getLsbD 0", "b3iv0_d1": "diff.getLsbD 1",
        },
        lean_hyps=["(hdiff : c2 - 0x6a09e667#32 = diff)"],
        lean_lifting_kind="b3_r0c0_sub_iv0_lo2", witness_fn_checker=check_fn,
        min_clause_len=2, max_clause_len=3, max_keep=2, orbit_size_fn=lambda cl: 1,
        novelty_check=lambda cl: any(v.endswith("1") for v, _ in cl),
    )


def make_model_b3_r0c0_c2_hi9_sub_iv0() -> ProblemModel:
    # For c2 & 0x7fc00000 = 0x7c000000 (bits 26..30 all 1!): 1 + 2*brn = diff[i] + iv0[i] + br
    vs = ["b3hi9_iv", "b3hi9_d", "b3hi9_br", "b3hi9_brn"]
    c0 = Eq(Const(True), b_fa_sum(Var("b3hi9_d"), Var("b3hi9_iv"), Var("b3hi9_br")))
    c1 = Eq(Var("b3hi9_brn"), b_fa_carry(Var("b3hi9_d"), Var("b3hi9_iv"), Var("b3hi9_br")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for iv, br in itertools.product((0, 1), repeat=2):
            d = 1 ^ iv ^ br
            brn = 1 if (d + iv + br) >= 2 else 0
            env = {"b3hi9_iv": bool(iv), "b3hi9_d": bool(d), "b3hi9_br": bool(br), "b3hi9_brn": bool(brn)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for w in (_BLAKE3_236_WITS + _BLAKE3_G123_WITS):
            c2 = w["R0_C0"]["stA"][6]
            assert (c2 & 0x7FC00000) == 0x7C000000
            diff = (c2 - BLAKE3_IV[0]) & M32
            for i in range(26, 31):
                env = {
                    "b3hi9_iv": bool(bit(BLAKE3_IV[0], i)),
                    "b3hi9_d": bool(bit(diff, i)),
                    "b3hi9_br": bool(borrow_at(c2, BLAKE3_IV[0], i)),
                    "b3hi9_brn": bool(borrow_at(c2, BLAKE3_IV[0], i + 1)),
                }
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^2 + (72 b0_236 + 32 g123) × 5 hi-bits = 520 sites"

    return ProblemModel(
        model_id="blake3_r0c0_c2_hi9_sub_iv0", frontier="blake3_2a",
        group="BLAKE3 R0_C0.c2 Hi-Band (0x7c000000) Borrow Lock",
        title="BLAKE3 r=3 R0_C0.c2 Hi-Band (bits 26..30=1) Sub-IV0 Borrow-Out Lock",
        description="Universal BitVec 32 borrow-chain lock for the H236 87/87 (104/104 incl. 72 b0_236 + 32 g123!) R0_C0.c2 & 0x7fc00000 == 0x7c000000 band: forces (c2-IV0)[i] = !(IV0[i]^br[i]) and br[i+1] = IV0[i]|br[i].",
        practical_use_prefix="Inject at bits 26..30 of R0_C0.c2 - IV0 in BLAKE3 r=3 encoders to propagate the upper-band borrow directly without expanding full subtractors (0/104 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("c2", "BitVec 32"), ("diff", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "b3hi9_iv": "(0x6a09e667#32 : BitVec 32).getLsbD i",
            "b3hi9_d": "diff.getLsbD i",
            "b3hi9_br": "BitVec.carry i diff 0x6a09e667#32 false",
            "b3hi9_brn": "BitVec.carry (i + 1) diff 0x6a09e667#32 false",
        },
        lean_hyps=[
            "(hi : 26 ≤ i ∧ i ≤ 30)",
            "(hc2 : c2 &&& 0x7fc00000#32 = 0x7c000000#32)",
            "(hdiff : c2 - 0x6a09e667#32 = diff)",
        ],
        lean_lifting_kind="b3_r0c0_hi9_sub_iv0", witness_fn_checker=check_fn,
        min_clause_len=2, max_clause_len=3, max_keep=2, orbit_size_fn=lambda cl: 5,
        novelty_check=lambda cl: any(v == "b3hi9_brn" for v, _ in cl),
    )


def make_model_b3_r0c0_c2_to_r0d6_c1_b01() -> ProblemModel:
    # R0_C0.c2 enters R0_D6.c: R0_D6.c1 = R0_C0.c2 + R0_D6.d1, bits 0 -> 1
    vs = ["b3d6_c0", "b3d6_d0", "b3d6_c1", "b3d6_d1", "b3d6_o1"]
    c0 = Eq(Var("b3d6_o1"), b_fa_sum(Var("b3d6_c1"), Var("b3d6_d1"), And(Var("b3d6_c0"), Var("b3d6_d0"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for c0v, d0v, c1v, d1v in itertools.product((0, 1), repeat=4):
            o1 = c1v ^ d1v ^ (c0v & d0v)
            env = {"b3d6_c0": bool(c0v), "b3d6_d0": bool(d0v), "b3d6_c1": bool(c1v), "b3d6_d1": bool(d1v), "b3d6_o1": bool(o1)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for w in _BLAKE3_ALL_WITS:
            c2_0 = w["R0_C0"]["stA"][6]
            assert c2_0 == w["R0_D6"]["inA"][2]
            d1_6 = w["R0_D6"]["stA"][1]
            c1_6 = w["R0_D6"]["stA"][2]
            assert ((c2_0 + d1_6) & M32) == c1_6
            env = {
                "b3d6_c0": bool(bit(c2_0, 0)), "b3d6_d0": bool(bit(d1_6, 0)),
                "b3d6_c1": bool(bit(c2_0, 1)), "b3d6_d1": bool(bit(d1_6, 1)),
                "b3d6_o1": bool(bit(c1_6, 1)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^4 + 120/120 real BLAKE3 R0_C0.c2→R0_D6.c1 seams"

    return ProblemModel(
        model_id="blake3_r0c0_c2_to_r0d6_c1_b01", frontier="blake3_2a",
        group="BLAKE3 R0_C0.c2 → R0_D6.c1 Carry Seam (0→1)",
        title="BLAKE3 r=3 R0_C0.c2 Entering R0_D6.c1 Bit-0→1 Carry-Propagation Seam",
        description="Universal BitVec 32 cross-G seam linking R0_C0.c2 (s[8]) directly into R0_D6.c1 = R0_C0.c2 + R0_D6.d1 across bits 0→1 (0/120 FN across b0_236 + g123 + freecv).",
        practical_use_prefix="Inject at the R0_C0→R0_D6 handoff (s[8]) in BLAKE3 r=3 CDCL encoders to propagate LSB carry from R0_C0.c2 straight to R0_D6.c1[1].",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("c2_0", "BitVec 32"), ("d1_6", "BitVec 32"), ("c1_6", "BitVec 32")],
        lean_var_map={
            "b3d6_c0": "c2_0.getLsbD 0", "b3d6_d0": "d1_6.getLsbD 0",
            "b3d6_c1": "c2_0.getLsbD 1", "b3d6_d1": "d1_6.getLsbD 1",
            "b3d6_o1": "c1_6.getLsbD 1",
        },
        lean_hyps=["(hadd : c2_0 + d1_6 = c1_6)"],
        lean_lifting_kind="b3_r0c0_to_r0d6_b01", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=5, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_b3_r0c3_b2_16_17_18_seam() -> ProblemModel:
    # R0_C3.b2 (s[7]): b2[16]==b2[17]!=b2[18] (72/72 b0_236 + 32/32 g123) across b2 = rotr32(b1 ^ c2, 7)!
    # So (b1 ^ c2)[23] == (b1 ^ c2)[24]!
    vs = ["b3c3_b23", "b3c3_c23", "b3c3_b24", "b3c3_c24"]
    c0 = Eq(Xor(Var("b3c3_b23"), Var("b3c3_c23")), Xor(Var("b3c3_b24"), Var("b3c3_c24")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for b23, c23, b24, c24 in itertools.product((0, 1), repeat=4):
            if (b23 ^ c23) == (b24 ^ c24):
                env = {"b3c3_b23": bool(b23), "b3c3_c23": bool(c23), "b3c3_b24": bool(b24), "b3c3_c24": bool(c24)}
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        for w in (_BLAKE3_236_WITS + _BLAKE3_G123_WITS):
            rec = w["R0_C3"]
            b1, c2, b2 = rec["stA"][3], rec["stA"][6], rec["stA"][7]
            assert bit(b2, 16) == bit(b2, 17) and bit(b2, 17) != bit(b2, 18)
            env = {
                "b3c3_b23": bool(bit(b1, 23)), "b3c3_c23": bool(bit(c2, 23)),
                "b3c3_b24": bool(bit(b1, 24)), "b3c3_c24": bool(bit(c2, 24)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^4 + 72/72 H236 b0_236 + 32/32 g123 (104/104)"

    return ProblemModel(
        model_id="blake3_r0c3_b2_16_17_18_seam", frontier="blake3_2a",
        group="BLAKE3 R0_C3.b2[16]==[17] (m[6,7]) rotr7 Seam",
        title="BLAKE3 r=3 R0_C3.b2[16]=[17] Pulled Back Across rotr7 to (b1⊕c2)[23]=[24]",
        description="Universal BitVec 32 pullback of the 100%-unbiased H236 R0_C3.b2[16]==[17] invariant (72/72 b0_236, 32/32 g123) across rotr7 to couple (b1[23], c2[23], b1[24], c2[24]) entering R0_D6.b.",
        practical_use_prefix="Inject into R0_C3 (m[6,7]) in BLAKE3 r=3 hw2_k15_j3 CDCL encoders to enforce the b2[16]=[17] invariant directly on (b1, c2)[23..24] (0/104 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("b1", "BitVec 32"), ("c2", "BitVec 32")],
        lean_var_map={
            "b3c3_b23": "b1.getLsbD 23", "b3c3_c23": "c2.getLsbD 23",
            "b3c3_b24": "b1.getLsbD 24", "b3c3_c24": "c2.getLsbD 24",
        },
        lean_hyps=["(h1617 : (rotr32 (b1 ^^^ c2) 7).getLsbD 16 = (rotr32 (b1 ^^^ c2) 7).getLsbD 17)"],
        lean_lifting_kind="b3_r0c3_b2_1617", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_b3_r0c2_c2_b0_zero_carry() -> ProblemModel:
    # R0_C2.c2[0] == 0 (72/72 b0_236 + 32/32 g123): forces c1[0] == d2[0], so carry1 = c1[0] (= d2[0])!
    # Therefore c2[1] = c1[1] ^ d2[1] ^ c1[0]!
    vs = ["b3c2z_c0", "b3c2z_d0", "b3c2z_c1", "b3c2z_d1", "b3c2z_o1"]
    c0 = Eq(Var("b3c2z_c0"), Var("b3c2z_d0"))
    c1 = Eq(Var("b3c2z_o1"), b_xor(Var("b3c2z_c1"), Var("b3c2z_d1"), Var("b3c2z_c0")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for c0v, c1v, d1v in itertools.product((0, 1), repeat=3):
            env = {"b3c2z_c0": bool(c0v), "b3c2z_d0": bool(c0v), "b3c2z_c1": bool(c1v), "b3c2z_d1": bool(d1v), "b3c2z_o1": bool(c1v ^ d1v ^ c0v)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for w in (_BLAKE3_236_WITS + _BLAKE3_G123_WITS):
            rec = w["R0_C2"]
            c1, d2, c2 = rec["stA"][2], rec["stA"][5], rec["stA"][6]
            assert (c2 & 1) == 0
            env = {
                "b3c2z_c0": bool(bit(c1, 0)), "b3c2z_d0": bool(bit(d2, 0)),
                "b3c2z_c1": bool(bit(c1, 1)), "b3c2z_d1": bool(bit(d2, 1)),
                "b3c2z_o1": bool(bit(c2, 1)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^3 + 72/72 H236 b0_236 + 32/32 g123 (104/104)"

    return ProblemModel(
        model_id="blake3_r0c2_c2_b0_zero_carry", frontier="blake3_2a",
        group="BLAKE3 R0_C2.c2[0]=0 (m[4,5]) Carry-1 Lock",
        title="BLAKE3 r=3 R0_C2.c2[0]=0 Unbiased Invariant Forces carry1 = c1[0] Into c2[1]",
        description="Universal BitVec 32 law for the 100%-unbiased H236 R0_C2.c2[0]=0 invariant (72/72 b0_236, 32/32 g123): forces c1[0]==d2[0] and turns carry1 into c1[0], collapsing c2[1] = c1[1]⊕d2[1]⊕c1[0].",
        practical_use_prefix="Inject at bits 0..1 of R0_C2 (m[4,5]) in BLAKE3 r=3 hw2_k15_j3 CDCL encoders to linearize c2[1] directly (0/104 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("c1", "BitVec 32"), ("d2", "BitVec 32")],
        lean_var_map={
            "b3c2z_c0": "c1.getLsbD 0", "b3c2z_d0": "d2.getLsbD 0",
            "b3c2z_c1": "c1.getLsbD 1", "b3c2z_d1": "d2.getLsbD 1",
            "b3c2z_o1": "(c1 + d2).getLsbD 1",
        },
        lean_hyps=["(hb0 : (c1 + d2).getLsbD 0 = false)"],
        lean_lifting_kind="b3_r0c2_c2_b0_zero", witness_fn_checker=check_fn,
        min_clause_len=2, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 1,
        novelty_check=lambda cl: any(v == "b3c2z_o1" for v, _ in cl),
    )


def make_model_b3_r0c2c3_m47_add3_carry() -> ProblemModel:
    # R0_C2/C3 a1 = (cv[i] + cv[i+4]) + m[2i] (m[4..7], exact H236 Part-D cliff-killer!)
    vs = ["b3m47_t", "b3m47_m", "b3m47_k", "b3m47_a1", "b3m47_kn"]
    c0 = Eq(Var("b3m47_a1"), b_fa_sum(Var("b3m47_t"), Var("b3m47_m"), Var("b3m47_k")))
    c1 = Eq(Var("b3m47_kn"), b_fa_carry(Var("b3m47_t"), Var("b3m47_m"), Var("b3m47_k")))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for t, m, k in itertools.product((0, 1), repeat=3):
            s = t + m + k
            env = {"b3m47_t": bool(t), "b3m47_m": bool(m), "b3m47_k": bool(k), "b3m47_a1": bool(s & 1), "b3m47_kn": bool(s >> 1)}
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for w in _BLAKE3_ALL_WITS:
            for nm in ("R0_C2", "R0_C3"):
                rec = w[nm]
                t = (rec["inA"][0] + rec["inA"][1]) & M32
                mx = rec["mxA"]
                a1 = rec["stA"][0]
                assert ((t + mx) & M32) == a1
                for i in range(32):
                    env = {
                        "b3m47_t": bool(bit(t, i)), "b3m47_m": bool(bit(mx, i)),
                        "b3m47_k": bool(carry_at(t, mx, i)), "b3m47_a1": bool(bit(a1, i)),
                        "b3m47_kn": bool(carry_at(t, mx, i + 1)),
                    }
                    tot += 1
                    if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 2^3 + 120 BLAKE3 × (R0_C2, R0_C3) × 32 bits = 7,680 m[4..7] sites"

    return ProblemModel(
        model_id="blake3_r0c2c3_m47_add3_carry", frontier="blake3_2a",
        group="BLAKE3 R0_C2/C3 (m[4..7]) Carry-Step Seam",
        title="BLAKE3 r=3 R0_C2/C3 m[4..7] Cliff-Seam Carry Lock (a1 = (cv+cv4) + mx)",
        description="Universal BitVec 32 carry-out lock (orbit 2×32=64) on R0_C2/C3's m[4,6] injection (the exact H236 Part-D guidance variable resolving the 8/8 CDCL cliff!).",
        practical_use_prefix="Inject at R0_C2 & R0_C3 m[4,6] adders in BLAKE3 r=3 constructive solvers to couple (cv+cv4, mx, carry) directly to a1 and carry_next.",
        all_vars=vs, query_vars=vs, constraints=[c0, c1],
        lean_params=[("t", "BitVec 32"), ("mx", "BitVec 32"), ("a1", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "b3m47_t": "t.getLsbD i", "b3m47_m": "mx.getLsbD i",
            "b3m47_k": "BitVec.carry i t mx false", "b3m47_a1": "a1.getLsbD i",
            "b3m47_kn": "BitVec.carry (i + 1) t mx false",
        },
        lean_hyps=["(hi : i < 32)", "(ha1 : t + mx = a1)"],
        lean_lifting_kind="b3_r0c2c3_m47", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 64,
        novelty_check=lambda cl: any(v == "b3m47_kn" for v, _ in cl) and any(v == "b3m47_m" for v, _ in cl),
    )


# ===========================================================================
# MODULE 2 — FRONTIER 2B: SHA-3-256 r=6 v5 chi_5 Bilinear Form (18 thms)
# ===========================================================================

def _check_chi5_bilin_1024(cl: Tuple[Lit, ...], env_fn: Callable[[int, int], Optional[Dict[str, bool]]], lbl: str) -> Tuple[int, int, str]:
    fn = 0; tot = 0
    for u in range(32):
        for v in range(32):
            env = env_fn(u, v)
            if env is None:
                continue
            tot += 1
            if not any(env[nm] == pol for nm, pol in cl):
                fn += 1
    return fn, tot, lbl


def make_model_sha3_bilin_pair_y0_eval() -> ProblemModel:
    vs = ["s3bp_u1", "s3bp_v2", "s3bp_u2", "s3bp_v1", "s3bp_q0"]
    c0 = Eq(Var("s3bp_q0"), Xor(And(Var("s3bp_u1"), Var("s3bp_v2")), And(Var("s3bp_u2"), Var("s3bp_v1"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_chi5_bilin_1024(cl, lambda u, v: {
            "s3bp_u1": bool(bit5(u, 1)), "s3bp_v2": bool(bit5(v, 2)),
            "s3bp_u2": bool(bit5(u, 2)), "s3bp_v1": bool(bit5(v, 1)),
            "s3bp_q0": bool(chi5_par_bilin(1, u, v)),
        }, "exhaustive 10-bit (1,024) (u,v) alternating bilinear pairs")

    return ProblemModel(
        model_id="sha3_bilin_pair_y0_eval", frontier="sha3_2b",
        group="SHA-3 v5 chi_5 Alternating Bilinear Pair (d2Par=chi5ParBilin)",
        title="SHA-3 r=6 v5 chi_5 Alternating Bilinear Form Pair Evaluation (q0 = u1v2 ⊕ u2v1)",
        description="Universal BitVec 5 (orbit 5 cyclic) alternating bilinear identity behind d2Par_eq_bilin: second-order difference of chi_5[k] is strictly a0-independent and equals u_{k+1}v_{k+2} ⊕ u_{k+2}v_{k+1}.",
        practical_use_prefix="Inject all 5 cyclic mod-5 shifts into SHA-3 r=6 v5 quadratic-rank evaluators to eliminate base-point a0 from qvec4/qvec3 checks (0/1,024 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("u", "BitVec 5"), ("v", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "s3bp_u1": "u.getLsbD ((i + 1) % 5)", "s3bp_v2": "v.getLsbD ((i + 2) % 5)",
            "s3bp_u2": "u.getLsbD ((i + 2) % 5)", "s3bp_v1": "v.getLsbD ((i + 1) % 5)",
            "s3bp_q0": "bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5)",
        },
        lean_hyps=[],
        lean_lifting_kind="sha3_bilin_pair", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_bilin_dim4_coord_y0_zero() -> ProblemModel:
    # Fixing a_{k+1} (u_{k+1}=v_{k+1}=0) annihilates BOTH q_k and q_{k+4} simultaneously!
    vs = ["s3d4z_u1", "s3d4z_v1", "s3d4z_q0", "s3d4z_q4"]
    c0 = b_implies(And(Not(Var("s3d4z_u1")), Not(Var("s3d4z_v1"))), And(Not(Var("s3d4z_q0")), Not(Var("s3d4z_q4"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_chi5_bilin_1024(cl, lambda u, v: {
            "s3d4z_u1": bool(bit5(u, 1)), "s3d4z_v1": bool(bit5(v, 1)),
            "s3d4z_q0": bool(chi5_par_bilin(1, u, v)), "s3d4z_q4": bool(chi5_par_bilin(16, u, v)),
        }, "exhaustive 10-bit (1,024) (u,v) dim=4 coordinate-plane pairs")

    return ProblemModel(
        model_id="sha3_bilin_dim4_coord_y0_zero", frontier="sha3_2b",
        group="SHA-3 v5 qvec4 Coordinate Dual-Zero (a_{k+1} Fixed)",
        title="SHA-3 r=6 v5 qvec4 Coordinate-Plane Dual-Linearization (u_{k+1}=v_{k+1}=0 → q_k=q_{k+4}=0)",
        description="Universal BitVec 5 (orbit 5 cyclic) qvec4 law: fixing one coordinate bit sets u_{k+1}=v_{k+1}=0 and forces both chi5QuadMask bits k and k+4 to 0 simultaneously (leaving rank 3).",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 v5 passive-row rank checkers to prune quadratic pivots q_k and q_{k+4} when coordinate a_{k+1} is fixed (0/1,024 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("u", "BitVec 5"), ("v", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "s3d4z_u1": "u.getLsbD ((i + 1) % 5)", "s3d4z_v1": "v.getLsbD ((i + 1) % 5)",
            "s3d4z_q0": "bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5)",
            "s3d4z_q4": "bilinPair5 u v (i % 5) ((i + 1) % 5)",
        },
        lean_hyps=[],
        lean_lifting_kind="sha3_bilin_d4_dual_zero", witness_fn_checker=check_fn,
        min_clause_len=3, max_clause_len=3, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_bilin_dim4_adj2_y01_cond() -> ProblemModel:
    # Factored adjacent 2-bit output mask gm=3 (y0^y1): q01 = ((u1^u3)&&v2) ^ (u2&&(v1^v3))!
    vs = ["s3a2_u13", "s3a2_v2", "s3a2_u2", "s3a2_v13", "s3a2_q01"]
    c0 = Eq(Var("s3a2_q01"), Xor(And(Var("s3a2_u13"), Var("s3a2_v2")), And(Var("s3a2_u2"), Var("s3a2_v13"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_chi5_bilin_1024(cl, lambda u, v: {
            "s3a2_u13": bool(bit5(u, 1) ^ bit5(u, 3)), "s3a2_v2": bool(bit5(v, 2)),
            "s3a2_u2": bool(bit5(u, 2)), "s3a2_v13": bool(bit5(v, 1) ^ bit5(v, 3)),
            "s3a2_q01": bool(chi5_par_bilin(3, u, v)),
        }, "exhaustive 10-bit (1,024) (u,v) adjacent-2-bit gm=3 bilinear factorization")

    return ProblemModel(
        model_id="sha3_bilin_dim4_adj2_y01_cond", frontier="sha3_2b",
        group="SHA-3 v5 qvec4 Adjacent-2-Bit Factorization (gm=3)",
        title="SHA-3 r=6 v5 qvec4 Adjacent-2-Bit Output Mask (y0⊕y1) Linearizability Factorization",
        description="Universal BitVec 5 (orbit 5 cyclic) proof of why the 5 cyclically adjacent 2-bit output masks are 1-bit linearizable: bilin(1,2)⊕bilin(2,3) factors as (u1⊕u3)v2 ⊕ u2(v1⊕v3), vanishing identically on a1⊕a3=c!",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 v5 linear-mask detectors to test adj-2 passive-row linearizability in 1 cycle (0/1,024 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("u", "BitVec 5"), ("v", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "s3a2_u13": "(u.getLsbD ((i + 1) % 5) ^^ u.getLsbD ((i + 3) % 5))",
            "s3a2_v2": "v.getLsbD ((i + 2) % 5)",
            "s3a2_u2": "u.getLsbD ((i + 2) % 5)",
            "s3a2_v13": "(v.getLsbD ((i + 1) % 5) ^^ v.getLsbD ((i + 3) % 5))",
            "s3a2_q01": "(bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5) ^^ bilinPair5 u v ((i + 2) % 5) ((i + 3) % 5))",
        },
        lean_hyps=[],
        lean_lifting_kind="sha3_bilin_adj2", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_bilin_dim4_nonadj2_y02_wall() -> ProblemModel:
    # Non-adjacent 2-bit mask gm=5 (y0^y2): with u1=v1=0, q02 = bilin(3,4) stays nonzero!
    vs = ["s3na_u3", "s3na_v4", "s3na_u4", "s3na_v3", "s3na_q02"]
    c0 = Eq(Var("s3na_q02"), Xor(And(Var("s3na_u3"), Var("s3na_v4")), And(Var("s3na_u4"), Var("s3na_v3"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_chi5_bilin_1024(cl, lambda u, v: (
            {
                "s3na_u3": bool(bit5(u, 3)), "s3na_v4": bool(bit5(v, 4)),
                "s3na_u4": bool(bit5(u, 4)), "s3na_v3": bool(bit5(v, 3)),
                "s3na_q02": bool(chi5_par_bilin(5, u, v)),
            } if (bit5(u, 1) == 0 and bit5(v, 1) == 0) else None
        ), "exhaustive 10-bit (u1=v1=0 subspace: 256 pairs) non-adj gm=5 obstruction")

    return ProblemModel(
        model_id="sha3_bilin_dim4_nonadj2_y02_wall", frontier="sha3_2b",
        group="SHA-3 v5 qvec4 Non-Adjacent-2-Bit Wall (gm=5)",
        title="SHA-3 r=6 v5 qvec4 Non-Adjacent Output Mask (y0⊕y2) Residual Quadratic Wall",
        description="Universal BitVec 5 (orbit 5 cyclic) obstruction proving non-adjacent gm=5 (y0⊕y2) cannot be killed by fixing a1 alone: q02 reduces to full-rank bilinPair(3,4).",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 v5 passive-row screeners to rule out 1-bit linearization on non-adjacent 2-bit masks (0/256 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("u", "BitVec 5"), ("v", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "s3na_u3": "u.getLsbD ((i + 3) % 5)", "s3na_v4": "v.getLsbD ((i + 4) % 5)",
            "s3na_u4": "u.getLsbD ((i + 4) % 5)", "s3na_v3": "v.getLsbD ((i + 3) % 5)",
            "s3na_q02": "(bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5) ^^ bilinPair5 u v ((i + 3) % 5) ((i + 4) % 5))",
        },
        lean_hyps=["(hu1 : u.getLsbD ((i + 1) % 5) = false)", "(hv1 : v.getLsbD ((i + 1) % 5) = false)"],
        lean_lifting_kind="sha3_bilin_nonadj2", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_bilin_dim4_rank3_min_wall() -> ProblemModel:
    # Fixing a0 (u0=v0=0), q0=bilin(1,2) & q1=bilin(2,3): if u2=1, v2=0 then q0=v1 and q1=v3!
    vs = ["s3r3_u2", "s3r3_v2", "s3r3_v1", "s3r3_v3", "s3r3_q0", "s3r3_q1"]
    c0 = b_implies(And(Var("s3r3_u2"), Not(Var("s3r3_v2"))),
                   And(Eq(Var("s3r3_q0"), Var("s3r3_v1")), Eq(Var("s3r3_q1"), Var("s3r3_v3"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_chi5_bilin_1024(cl, lambda u, v: {
            "s3r3_u2": bool(bit5(u, 2)), "s3r3_v2": bool(bit5(v, 2)),
            "s3r3_v1": bool(bit5(v, 1)), "s3r3_v3": bool(bit5(v, 3)),
            "s3r3_q0": bool(chi5_par_bilin(1, u, v)), "s3r3_q1": bool(chi5_par_bilin(2, u, v)),
        }, "exhaustive 10-bit (1,024) (u,v) dim=4 shared-pivot bilinear coupling")

    return ProblemModel(
        model_id="sha3_bilin_dim4_rank3_min_wall", frontier="sha3_2b",
        group="SHA-3 v5 qvec4 Shared-Pivot Bilinear Coupling",
        title="SHA-3 r=6 v5 qvec4 Shared-Coordinate Pivot Lock (u2=1, v2=0 → q0=v1 ∧ q1=v3)",
        description="Universal BitVec 5 (orbit 5 cyclic) coupling across adjacent quadratic outputs (q_k, q_{k+1}): whenever (u_{k+2}, v_{k+2})=(1,0), both bilinear forms collapse directly to v_{k+1} and v_{k+3}.",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 v5 qvec4 basis-rank testers to propagate adjacent quadratic pivots in 1 BCP step (0/1,024 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("u", "BitVec 5"), ("v", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "s3r3_u2": "u.getLsbD ((i + 2) % 5)", "s3r3_v2": "v.getLsbD ((i + 2) % 5)",
            "s3r3_v1": "v.getLsbD ((i + 1) % 5)", "s3r3_v3": "v.getLsbD ((i + 3) % 5)",
            "s3r3_q0": "bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5)",
            "s3r3_q1": "bilinPair5 u v ((i + 2) % 5) ((i + 3) % 5)",
        },
        lean_hyps=[],
        lean_lifting_kind="sha3_bilin_shared_pivot", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_bilin_dim3_rank1_gate() -> ProblemModel:
    # dim=3 non-adjacent plane (a1, a3 fixed => u1=v1=u3=v3=0): q0=q1=q2=q4=0, ONLY q3=bilin(4,0) survives!
    vs = ["s3d3_u4", "s3d3_v0", "s3d3_u0", "s3d3_v4", "s3d3_q3"]
    c0 = Eq(Var("s3d3_q3"), Xor(And(Var("s3d3_u4"), Var("s3d3_v0")), And(Var("s3d3_u0"), Var("s3d3_v4"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_chi5_bilin_1024(cl, lambda u, v: (
            {
                "s3d3_u4": bool(bit5(u, 4)), "s3d3_v0": bool(bit5(v, 0)),
                "s3d3_u0": bool(bit5(u, 0)), "s3d3_v4": bool(bit5(v, 4)),
                "s3d3_q3": bool(chi5_par_bilin(8, u, v)),
            } if (bit5(u, 1) == 0 and bit5(v, 1) == 0 and bit5(u, 3) == 0 and bit5(v, 3) == 0) else None
        ), "exhaustive dim=3 plane (u1=v1=u3=v3=0: 64 pairs) rank-1 q3 gate")

    return ProblemModel(
        model_id="sha3_bilin_dim3_rank1_gate", frontier="sha3_2b",
        group="SHA-3 v4/v5 qvec3 Rank-1 Non-Adjacent Plane (a1, a3 Fixed)",
        title="SHA-3 r=6 v4/v5 qvec3 Rank-1 Plane Survival (q3 = u4v0 ⊕ u0v4, Others Zero)",
        description="Universal BitVec 5 (orbit 5 cyclic) qvec3 law on the Zz-Crypt v4 2-bit non-adjacent plane (a_{k+1}, a_{k+3} fixed): leaves exactly 1 quadratic term q_{k+3} = bilinPair(k+4, k).",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 v4/v5 dim=3 passive-row solvers to track the lone surviving quadratic term q_{k+3} (0/64 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("u", "BitVec 5"), ("v", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "s3d3_u4": "u.getLsbD ((i + 4) % 5)", "s3d3_v0": "v.getLsbD (i % 5)",
            "s3d3_u0": "u.getLsbD (i % 5)", "s3d3_v4": "v.getLsbD ((i + 4) % 5)",
            "s3d3_q3": "bilinPair5 u v ((i + 4) % 5) (i % 5)",
        },
        lean_hyps=[],
        lean_lifting_kind="sha3_bilin_d3_rank1", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_bilin_wt3_y012_wall() -> ProblemModel:
    # 3-bit output mask gm=7 (y0^y1^y2): with u2=v2=0 (a2 fixed), q012 == bilin(3,4)!
    vs = ["s3w3_u3", "s3w3_v4", "s3w3_u4", "s3w3_v3", "s3w3_q"]
    c0 = Eq(Var("s3w3_q"), Xor(And(Var("s3w3_u3"), Var("s3w3_v4")), And(Var("s3w3_u4"), Var("s3w3_v3"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_chi5_bilin_1024(cl, lambda u, v: (
            {
                "s3w3_u3": bool(bit5(u, 3)), "s3w3_v4": bool(bit5(v, 4)),
                "s3w3_u4": bool(bit5(u, 4)), "s3w3_v3": bool(bit5(v, 3)),
                "s3w3_q": bool(chi5_par_bilin(7, u, v)),
            } if (bit5(u, 2) == 0 and bit5(v, 2) == 0) else None
        ), "exhaustive 10-bit (u2=v2=0 subspace: 256 pairs) 3-bit mask gm=7 wall")

    return ProblemModel(
        model_id="sha3_bilin_wt3_y012_wall", frontier="sha3_2b",
        group="SHA-3 v5 3-Bit Output Mask (gm=7) Non-Linearizability Wall",
        title="SHA-3 r=6 v5 3-Bit Output Mask (y0⊕y1⊕y2) Residual Quadratic Obstruction (a2 Fixed)",
        description="Universal BitVec 5 (orbit 5 cyclic) obstruction proving 3-bit parity mask gm=7 cannot be linearized by fixing a2 (u2=v2=0): leaves full-rank residual bilinPair(3,4) (consistent with 10/31 theorem).",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 v5 mask classifiers to prune 3-bit output masks from 1-bit passive linearization (0/256 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("u", "BitVec 5"), ("v", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "s3w3_u3": "u.getLsbD ((i + 3) % 5)", "s3w3_v4": "v.getLsbD ((i + 4) % 5)",
            "s3w3_u4": "u.getLsbD ((i + 4) % 5)", "s3w3_v3": "v.getLsbD ((i + 3) % 5)",
            "s3w3_q": "((bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5) ^^ bilinPair5 u v ((i + 2) % 5) ((i + 3) % 5)) ^^ bilinPair5 u v ((i + 3) % 5) ((i + 4) % 5))",
        },
        lean_hyps=["(hu2 : u.getLsbD ((i + 2) % 5) = false)", "(hv2 : v.getLsbD ((i + 2) % 5) = false)"],
        lean_lifting_kind="sha3_bilin_wt3", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_bilin_wt4_y0123_wall() -> ProblemModel:
    # 4-bit output mask gm=15 (y0^y1^y2^y3): even on dim=3 plane (a0, a2 fixed), q0123 == bilin(3,4)!
    vs = ["s3w4_u3", "s3w4_v4", "s3w4_u4", "s3w4_v3", "s3w4_q"]
    c0 = Eq(Var("s3w4_q"), Xor(And(Var("s3w4_u3"), Var("s3w4_v4")), And(Var("s3w4_u4"), Var("s3w4_v3"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_chi5_bilin_1024(cl, lambda u, v: (
            {
                "s3w4_u3": bool(bit5(u, 3)), "s3w4_v4": bool(bit5(v, 4)),
                "s3w4_u4": bool(bit5(u, 4)), "s3w4_v3": bool(bit5(v, 3)),
                "s3w4_q": bool(chi5_par_bilin(15, u, v)),
            } if (bit5(u, 0) == 0 and bit5(v, 0) == 0 and bit5(u, 2) == 0 and bit5(v, 2) == 0) else None
        ), "exhaustive dim=3 plane (u0=v0=u2=v2=0: 64 pairs) 4-bit mask gm=15 wall")

    return ProblemModel(
        model_id="sha3_bilin_wt4_y0123_wall", frontier="sha3_2b",
        group="SHA-3 v5 4-Bit Output Mask (gm=15) Non-Linearizability Wall",
        title="SHA-3 r=6 v5 4-Bit Output Mask (y0⊕y1⊕y2⊕y3) Residual Wall on dim=3 Plane (a0,a2 Fixed)",
        description="Universal BitVec 5 (orbit 5 cyclic) obstruction proving 4-bit output mask gm=15 stays quadratic even after fixing TWO non-adjacent coordinates (a0, a2): leaves bilinPair(3,4).",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 v5 passive-row mask classifiers to block 4-bit masks from both 1-bit and (a0,a2) linearization (0/64 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("u", "BitVec 5"), ("v", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "s3w4_u3": "u.getLsbD ((i + 3) % 5)", "s3w4_v4": "v.getLsbD ((i + 4) % 5)",
            "s3w4_u4": "u.getLsbD ((i + 4) % 5)", "s3w4_v3": "v.getLsbD ((i + 3) % 5)",
            "s3w4_q": "(((bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5) ^^ bilinPair5 u v ((i + 2) % 5) ((i + 3) % 5)) ^^ bilinPair5 u v ((i + 3) % 5) ((i + 4) % 5)) ^^ bilinPair5 u v ((i + 4) % 5) (i % 5))",
        },
        lean_hyps=[
            "(hu0 : u.getLsbD (i % 5) = false)", "(hv0 : v.getLsbD (i % 5) = false)",
            "(hu2 : u.getLsbD ((i + 2) % 5) = false)", "(hv2 : v.getLsbD ((i + 2) % 5) = false)",
        ],
        lean_lifting_kind="sha3_bilin_wt4", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_v5_r0pas_theta_parity() -> ProblemModel:
    # R0_pas -> R1 theta-column parity: par5(chi5(a)) ^ par5(a) == XOR_{k=0..4} (!a_{k+1} & a_{k+2})
    vs = ["s3rp_a0", "s3rp_a1", "s3rp_a2", "s3rp_a3", "s3rp_a4", "s3rp_dp"]
    dp_expr = b_xor(*[And(Not(Var(f"s3rp_a{k}")), Var(f"s3rp_a{(k+1)%5}")) for k in range(5)])
    c0 = Eq(Var("s3rp_dp"), dp_expr)

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for a in range(32):
            dp = par5(chi5(a)) ^ par5(a)
            env = {f"s3rp_a{k}": bool(bit5(a, k)) for k in range(5)}
            env["s3rp_dp"] = bool(dp)
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive 5-bit (32) chi_5 R0_pas→R1 theta-parity truth table"

    return ProblemModel(
        model_id="sha3_v5_r0pas_theta_parity", frontier="sha3_2b",
        group="SHA-3 v5 R0_pas → R1 Theta Row-Parity Propagation",
        title="SHA-3 r=6 v5 R0_pas → R1 Row-Parity Delta Lock (par(chi_5(a)) ⊕ par(a) = #01-edges mod 2)",
        description="Universal BitVec 5 (orbit 5 cyclic) hybrid R0_pas→R1 parity law: chi_5 flips a 5-bit row's parity if and only if the cyclic count of (0→1) adjacent transitions is odd (always 0, 1, or 2 — never 3+!).",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 v5 hybrid R0_pas→R1 theta-parity encoders to propagate row-parity delta in 1 BCP step (0/32 FN).",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("a", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            **{f"s3rp_a{k}": f"a.getLsbD ((i + {k}) % 5)" for k in range(5)},
            "s3rp_dp": "(par5 (chi5 a) ^^ par5 a)",
        },
        lean_hyps=[],
        lean_lifting_kind="sha3_r0pas_theta_par", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=6, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


# ---------------------------------------------------------------------------
# Stage 1+2: CaDiCaL 1.9.5 MUS Miner + Strict 177-Prior 0-Overlap + 0-FN Gate
# ---------------------------------------------------------------------------

def solve_unsat_and_minimize_mus(
    solver: Solver, vmap: Dict[str, int], clause: Sequence[Lit]
) -> Tuple[bool, Tuple[Lit, ...], Dict[str, Dict[str, bool]]]:
    def assum_of(cl: Sequence[Lit]) -> List[int]:
        return [(-vmap[v] if pol else vmap[v]) for v, pol in cl]
    if solver.solve(assumptions=assum_of(clause)):
        return False, tuple(clause), {}
    cur = list(clause); i = 0
    while i < len(cur):
        trial = cur[:i] + cur[i + 1:]
        if not solver.solve(assumptions=assum_of(trial)):
            cur = trial
        else:
            i += 1
    inv = {vid: name for name, vid in vmap.items()}
    witnesses: Dict[str, Dict[str, bool]] = {}
    for j, lit in enumerate(cur):
        trial = cur[:j] + cur[j + 1:]
        assert solver.solve(assumptions=assum_of(trial)), f"MUS failed dropping {lit}"
        wit = {inv[abs(x)]: (x > 0) for x in solver.get_model() if abs(x) in inv}
        witnesses[f"{'' if lit[1] else '~'}{lit[0]}"] = wit
    return True, tuple(sorted(cur)), witnesses


def mine_model_mus_candidates(model: ProblemModel, max_raw_mine: int = 80) -> List[MinedMUS]:
    t0 = time.time()
    assert model.model_id not in _PRIOR_MODELS, f"model_id overlaps prior 177 bank: {model.model_id}"
    cnf = TseitinCNF(model.all_vars)
    for c in model.constraints:
        cnf.assert_true(c)
    triv_solver: Optional[Solver] = None; triv_vmap: Dict[str, int] = {}
    if model.trivial_constraints:
        tcnf = TseitinCNF(model.all_vars)
        for c in model.trivial_constraints:
            tcnf.assert_true(c)
        triv_vmap = tcnf.vmap
        triv_solver = Solver(name="cadical195", bootstrap_with=tcnf.clauses)
    solver = Solver(name="cadical195", bootstrap_with=cnf.clauses)
    qvars = model.query_vars
    discovered_raw: set[Tuple[Lit, ...]] = set()
    discovered_sym: set[Tuple[Any, ...]] = set()
    kept: List[MinedMUS] = []

    def try_cube(cube: Tuple[Lit, ...]) -> None:
        if len(kept) >= max_raw_mine:
            return
        cset = set(cube)
        if any(set(d).issubset(cset) for d in discovered_raw):
            return
        assums = [(-cnf.vmap[v] if pol else cnf.vmap[v]) for v, pol in cube]
        if solver.solve(assumptions=assums):
            return
        ok, mus, wits = solve_unsat_and_minimize_mus(solver, cnf.vmap, cube)
        if not ok:
            return
        if len(mus) < model.min_clause_len or len(mus) > model.max_clause_len:
            discovered_raw.add(mus)
            return
        if mus in discovered_raw:
            return
        discovered_raw.add(mus)
        if mus in _PRIOR_CLAUSES or mus in _V4_CLAUSES_USED:
            return
        if triv_solver is not None:
            t_assums = [(-triv_vmap[v] if pol else triv_vmap[v]) for v, pol in mus]
            if not triv_solver.solve(assumptions=t_assums):
                return
        if model.novelty_check is not None and not model.novelty_check(mus):
            return
        skey = model.sym_key_fn(mus) if model.sym_key_fn else mus
        if skey in discovered_sym:
            return
        fn, wtot, wlabel = model.witness_fn_checker(mus)
        if fn != 0 or wtot == 0:
            return
        discovered_sym.add(skey)
        orb = model.orbit_size_fn(mus) if model.orbit_size_fn else 1
        bcp_trig = 0
        for j in range(len(mus)):
            sub = [(-cnf.vmap[v] if pol else cnf.vmap[v]) for k, (v, pol) in enumerate(mus) if k != j]
            ok_p, prop = solver.propagate(assumptions=sub)
            target_lit = cnf.vmap[mus[j][0]] if mus[j][1] else -cnf.vmap[mus[j][0]]
            if (not ok_p) or (target_lit in prop):
                bcp_trig += 1
        naive_kill = 1.0 / (2 ** len(mus))
        score = naive_kill * orb * (1.0 + 0.15 * bcp_trig) / (1.0 + 0.05 * max(0, len(mus) - 3))
        cnf_str = " ∨ ".join((v if pol else f"¬{v}") for v, pol in mus)
        c99_str = " || ".join((f"{v}" if pol else f"!{v}") for v, pol in mus)
        c99_filter = f"if (!({c99_str})) continue;"
        kept.append(MinedMUS(
            model_id=model.model_id, frontier=model.frontier, group=model.group,
            theorem_name="", title=model.title, clause=mus, orbit_size=orb,
            sat_check_unsat=True, mus_witnesses=wits, bcp_triggers=bcp_trig,
            naive_kill_frac=naive_kill, pruning_score=round(score, 6),
            fn_count=fn, witness_total=wtot, witness_label=wlabel,
            c99_filter=c99_filter, cnf_clause_str=cnf_str,
            practical_use=(
                f"{model.practical_use_prefix} Clause: ({cnf_str}) — C99 0-FN guard: `{c99_filter}` "
                f"(kills {100.0*naive_kill:.2f}% per site, orbit={orb}, BCP unit-props={bcp_trig}/{len(mus)})."
            ),
            model=model,
        ))

    n_q = len(qvars)
    for k in range(model.min_clause_len, min(model.max_clause_len, n_q) + 1):
        for idxs in itertools.combinations(range(n_q), k):
            if len(kept) >= max_raw_mine:
                break
            for bits in itertools.product((False, True), repeat=k):
                try_cube(tuple((qvars[idxs[t]], bits[t]) for t in range(k)))
                if len(kept) >= max_raw_mine:
                    break
    solver.delete()
    if triv_solver is not None:
        triv_solver.delete()
    kept.sort(key=lambda m: (len(m.clause), -m.pruning_score, -m.bcp_triggers, m.cnf_clause_str))
    selected: List[MinedMUS] = []
    for m in kept:
        if len(selected) >= model.max_keep:
            break
        if m.clause in _PRIOR_CLAUSES or m.clause in _V4_CLAUSES_USED:
            continue
        tname = f"mus_{model.model_id}_{len(selected) + 1:02d}"
        assert tname not in _PRIOR_NAMES and tname not in _V4_NAMES_USED
        m.theorem_name = tname
        _V4_CLAUSES_USED.add(m.clause)
        _V4_NAMES_USED.add(tname)
        selected.append(m)
    print(
        f"  [Stage1+2] {model.model_id:34s}: raw_unsat={len(discovered_raw):4d}  "
        f"kept_0fn_mus={len(kept):3d}  selected={len(selected):2d}  ({time.time()-t0:.2f}s)",
        flush=True,
    )
    assert len(selected) == model.max_keep, f"{model.model_id}: got {len(selected)} != {model.max_keep}"
    return selected


# ---------------------------------------------------------------------------
# Stage 3: Pure-Kernel Ground-WHNF DPLL Lean 4 Synthesizer
# ---------------------------------------------------------------------------

def minimize_active_constraints(constraints: Sequence[Expr], fixed_env: Dict[str, bool]) -> List[int]:
    all_v = sorted({v for c in constraints for v in expr_vars(c)} | set(fixed_env))
    def is_unsat(idxs: Sequence[int]) -> bool:
        cnf = TseitinCNF(all_v)
        for i in idxs: cnf.assert_true(constraints[i])
        assums = [(cnf.vmap[v] if val else -cnf.vmap[v]) for v, val in fixed_env.items()]
        with Solver(name="cadical195", bootstrap_with=cnf.clauses) as s:
            return not s.solve(assumptions=assums)
    cur = list(range(len(constraints)))
    fkeys = set(fixed_env)
    for i in sorted(cur, key=lambda i: len(set(expr_vars(constraints[i])) & fkeys)):
        if i in cur and len(cur) > 1:
            trial = [x for x in cur if x != i]
            if is_unsat(trial):
                cur = trial
    return cur


def synthesize_dpll_lean_proof(
    constraints: Sequence[Expr], free_vars: Sequence[str], hyp_names: Sequence[str],
    fixed_env: Dict[str, bool], indent: str = "  ",
) -> List[str]:
    active_idxs = minimize_active_constraints(constraints, fixed_env)
    raw_cons = [constraints[i] for i in active_idxs]
    cur_hyps = [hyp_names[i] for i in active_idxs]
    raw_vars_set = {v for c in raw_cons for v in expr_vars(c)}
    active_free = [v for v in free_vars if v in raw_vars_set]

    def rec(cons_simp: List[Expr], cons_raw: List[Expr], rem_vars: List[str], depth: int) -> List[str]:
        pad = indent + "  " * depth
        for i, c in enumerate(cons_raw):
            if isinstance(c, Const) and not c.val:
                return [f"{pad}exact Bool.noConfusion {cur_hyps[i]}"]
        var_score: Dict[str, float] = {}
        for c in cons_simp:
            if isinstance(c, Const): continue
            cv = expr_vars(c)
            if not cv: continue
            w = 1.0 / (len(cv) ** 2)
            for v in cv:
                if v in rem_vars: var_score[v] = var_score.get(v, 0.0) + w
        if not var_score:
            cand = min((c for c in cons_raw if not isinstance(c, Const)), key=lambda x: len(expr_vars(x)))
            pick = next(v for v in expr_vars(cand) if v in rem_vars)
        else:
            pick = max(sorted(var_score), key=lambda v: var_score[v])
        rest = [v for v in rem_vars if v != pick]
        lines = [f"{pad}cases {pick} with"]
        for val_name, bval in (("false", False), ("true", True)):
            lines.append(f"{pad}| {val_name} =>")
            nxt_simp = [partial_eval(c, {pick: bval}) for c in cons_simp]
            nxt_raw = [ground_eval(c, {pick: bval}) for c in cons_raw]
            hit_false = next((idx_c for idx_c, nc in enumerate(nxt_raw) if isinstance(nc, Const) and not nc.val), None)
            if hit_false is not None:
                lines.append(f"{pad}  exact Bool.noConfusion {cur_hyps[hit_false]}")
            else:
                lines.extend(rec(nxt_simp, nxt_raw, rest, depth + 1))
        return lines

    return rec([partial_eval(c, fixed_env) for c in raw_cons],
               [ground_eval(c, fixed_env) for c in raw_cons], active_free, 0)


def _goal_lean_clause(m: MinedMUS, use_map: bool) -> str:
    lits = []
    for v, pol in m.clause:
        atom = m.model.lean_var_map[v] if use_map else v
        lits.append(f"({atom} = true)" if pol else f"({atom} = false)")
    return " ∨ ".join(lits)


def _lifting_proof_lines(kind: str, core_name: str, all_v: List[str]) -> List[str]:
    args = " ".join(all_v)
    if kind == "v21_dp8_c9":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (eq_add_bi_bool e9R e9L dE9 i hi h9)",
            "    (carry_succ_bool e9R e9L dE9 i h9)",
        ]
    if kind == "v21_dp8_br12":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (eq_add_bi_bool a12 d12 b12 i hi (sub_to_add_eq _ _ _ hd12))",
            "    (carry_succ_bool a12 d12 b12 i (sub_to_add_eq _ _ _ hd12))",
        ]
    if kind == "v21_dp8_br11_act":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (dp8_br11_active_bi e10L e10R e9L e9R e8L d11 i hi hl hr hd11)",
            "    (dp8_br11_active_carry e10L e10R e9L e9R e8L d11 i hi hl hr hd11)",
        ]
    if kind == "v21_dp8_br11_frz":
        return [
            f"  exact {core_name} _ _ _",
            "    (dp8_br11_frozen_d e10L e10R e9L e9R e8L d11 i hi hl hr hd11)",
            "    (dp8_br11_frozen_brn e10L e10R e9L e9R e8L d11 i hi hl hr hd11)",
        ]
    if kind == "v21_dp8_joint_r12_r11":
        return [
            f"  exact {core_name} _ _ _ _",
            "    (dp8_joint_r12_r11_eq e11L e11R e10L e10R e9L e9R e8L rhs12 d11 i hi h11L h11R h10L h10R hr12 hr11)",
        ]
    if kind == "v21_dp8_m31_e8":
        return [
            f"  exact {core_name} _ _ _",
            "    (dp8_b31_e8_flip_eq e10L e10R e9L e9R e8L d11 hl hr hd11)",
        ]
    if kind == "v21_e202_b0":
        return [
            f"  exact {core_name} _ _ _ _",
            "    (v21_e202_b0_eq e10L e10R e9L e9R e8L dE11 dW11 h9 hr11)",
        ]
    if kind == "v21_ctz_ge1_b0":
        return [
            f"  exact {core_name} _ _ _",
            "    (v21_ctz_ge1_b0_eq e10L e10R e9L e9R e8L rhs11 h9 hr11)",
        ]
    if kind == "v21_ctz_ge23_b12":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (v21_ctz_ge2_b1_eq e10L e10R e9L e9R e8L rhs11 h9 hr11)",
            "    (v21_ctz_ge3_b2_eq e10L e10R e9L e9R e8L rhs11 h9 hr11)",
        ]
    if kind == "sfs43_addxor_b0":
        return [f"  exact {core_name} _ _ (addxor_b0_eq e dk xm hax)"]
    if kind == "sfs43_addxor_lm":
        return [f"  exact {core_name} _ _ _ _ (addxor_carry_step_eq e dk xm i hi hax)"]
    if kind == "sfs43_addxor_e_link":
        return [f"  exact {core_name} _ _ _ _ (addxor_carry_step_eq e dk xm i hi hax)"]
    if kind == "sfs43_addxor_xm_dk":
        return [
            f"  exact {core_name} _ _ _ _",
            "    (addxor_xm_dk_hi e dk xm i hi hax)",
            "    (addxor_xm_dk_lo e dk xm i hi hax)",
        ]
    if kind == "sfs43_wrap_mechA":
        return [
            f"  exact {core_name} _ _ _",
            "    (wrap_mechA_pos_eq a)",
            "    (wrap_mechA_neg_eq a)",
        ]
    if kind == "sfs43_wrap_mechB":
        return [f"  exact {core_name} _ _ _ (bool_beq_of_eq hok)"]
    if kind == "sfs43_wrap_dead":
        return [f"  exact {core_name} _ _ _ (bool_beq_of_eq hok)"]
    if kind == "sfs43_basec_b9":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (eq_add_bi_bool (0#32 - bc) dw18 dw16 9 (by decide) (basec_neg_eq dw18 dw16 bc hbc))",
            "    (carry_succ_bool (0#32 - bc) dw18 dw16 9 (basec_neg_eq dw18 dw16 bc hbc))",
        ]
    if kind == "sfs43_basec_b12":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (eq_add_bi_bool (0#32 - bc) dw18 dw16 12 (by decide) (basec_neg_eq dw18 dw16 bc hbc))",
            "    (carry_succ_bool (0#32 - bc) dw18 dw16 12 (basec_neg_eq dw18 dw16 bc hbc))",
        ]
    if kind == "b3_r0c0_c2_b20_21":
        return [f"  exact {core_name} _ _ _ _ (b3_c2_b20_21_eq c1 d2 hband)"]
    if kind == "b3_r0c0_d2_rot8_c2":
        return [f"  exact {core_name} _ _ _ _ _ (b3_d2_rot8_c2_eq c1 d1 a2 i hi)"]
    if kind == "b3_r0c0_sub_iv0_lo2":
        return [
            f"  exact {core_name} _ _ _ _",
            "    (b3_sub_iv0_b0_eq c2 diff hdiff)",
            "    (b3_sub_iv0_b1_eq c2 diff hdiff)",
        ]
    if kind == "b3_r0c0_hi9_sub_iv0":
        return [
            f"  exact {core_name} _ _ _ _",
            "    (b3_hi9_sub_iv0_sum_eq c2 diff i hi hc2 hdiff)",
            "    (b3_hi9_sub_iv0_carry_eq c2 diff i hi hc2 hdiff)",
        ]
    if kind == "b3_r0c0_to_r0d6_b01":
        return [f"  exact {core_name} _ _ _ _ _ (b3_add_b1_eq c2_0 d1_6 c1_6 hadd)"]
    if kind == "b3_r0c3_b2_1617":
        return [f"  exact {core_name} _ _ _ _ (b3_r0c3_b2_1617_eq b1 c2 h1617)"]
    if kind == "b3_r0c2_c2_b0_zero":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (b3_c2_b0_zero_eq c1 d2 hb0)",
            "    (b3_c2_b0_zero_b1_eq c1 d2 hb0)",
        ]
    if kind == "b3_r0c2c3_m47":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (eq_add_bi_bool a1 t mx i hi ha1.symm)",
            "    (carry_succ_bool a1 t mx i ha1.symm)",
        ]
    if kind == "sha3_bilin_pair":
        return [f"  exact {core_name} _ _ _ _ _ (bool_beq_of_eq rfl)"]
    if kind == "sha3_bilin_d4_dual_zero":
        return [f"  exact {core_name} _ _ _ _ (sha3_bilin_d4_dual_zero_eq u v i)"]
    if kind == "sha3_bilin_adj2":
        return [f"  exact {core_name} _ _ _ _ _ (sha3_bilin_adj2_eq u v i)"]
    if kind == "sha3_bilin_nonadj2":
        return [f"  exact {core_name} _ _ _ _ _ (sha3_bilin_nonadj2_eq u v i hu1 hv1)"]
    if kind == "sha3_bilin_shared_pivot":
        return [f"  exact {core_name} _ _ _ _ _ _ (sha3_bilin_shared_pivot_eq u v i)"]
    if kind == "sha3_bilin_d3_rank1":
        return [f"  exact {core_name} _ _ _ _ _ (bool_beq_of_eq rfl)"]
    if kind == "sha3_bilin_wt3":
        return [f"  exact {core_name} _ _ _ _ _ (sha3_bilin_wt3_eq u v i hu2 hv2)"]
    if kind == "sha3_bilin_wt4":
        return [f"  exact {core_name} _ _ _ _ _ (sha3_bilin_wt4_eq u v i hu0 hv0 hu2 hv2)"]
    if kind == "sha3_r0pas_theta_par":
        return [f"  exact {core_name} _ _ _ _ _ _ (sha3_r0pas_theta_par_eq a i)"]
    raise ValueError(f"Unknown lean_lifting_kind: {kind} (args={args})")


def emit_bool_core_and_lifting(m: MinedMUS) -> List[str]:
    model = m.model; out: List[str] = []
    core_name = f"{m.theorem_name}_bool_core"
    all_v = model.all_vars
    fixed_env = {v: (not pol) for v, pol in m.clause}
    free_v = [v for v in all_v if v not in fixed_env]
    mus_min_str = ", ".join(f"drop {k} → SAT" for k in sorted(m.mus_witnesses.keys()))
    out += [
        "/-",
        f"  Theorem `{m.theorem_name}` — {m.title}",
        f"  Group         : {m.group}",
        f"  MUS Clause    : ({m.cnf_clause_str})  [len={len(m.clause)}, orbit={m.orbit_size}]",
        f"  MUS Minimal   : YES ({mus_min_str})",
        f"  BCP Power     : {m.bcp_triggers}/{len(m.clause)} literals unit-propagate in CaDiCaL 1.9.5",
        f"  Kill Fraction : {100.0 * m.naive_kill_frac:.2f}% of naive local assignments per site",
        f"  0-FN Check    : {m.fn_count}/{m.witness_total} false negatives ({m.witness_label})",
        f"  Practical Use : {m.practical_use}",
        "-/",
    ]
    hyp_names = [f"hc{i}" for i in range(len(model.constraints))]
    out.append(f"private theorem {core_name}")
    out.append("    " + " ".join(f"({v} : Bool)" for v in all_v))
    for i, c in enumerate(model.constraints):
        out.append(f"    ({hyp_names[i]} : {expr_to_lean(c)} = true)")
    out.append(f"    : {_goal_lean_clause(m, use_map=False)} := by")
    # Branch on clause vars until one matches true, otherwise call DPLL on negated cube
    c_lits = m.clause
    for idx_lit, (v, pol) in enumerate(c_lits):
        pad = "  " + "  " * idx_lit
        t_br = "true" if pol else "false"
        f_br = "false" if pol else "true"
        if len(c_lits) == 1:
            disj_expr = "rfl"
        elif idx_lit < len(c_lits) - 1:
            disj_expr = "Or.inr (" * idx_lit + "Or.inl rfl" + ")" * idx_lit
        else:
            disj_expr = "Or.inr (" * (idx_lit - 1) + "Or.inr rfl" + ")" * (idx_lit - 1)
        out.append(f"{pad}cases h_{v} : {v} with")
        out.append(f"{pad}| {t_br} => exact {disj_expr}")
        out.append(f"{pad}| {f_br} =>")
        if idx_lit < len(c_lits) - 1:
            out.append(f"{pad}  subst h_{v}")
        else:
            out.append(f"{pad}  subst h_{v}")
            out.append(f"{pad}  exact False.elim (by")
            out.extend(synthesize_dpll_lean_proof(model.constraints, free_v, hyp_names, fixed_env, indent=pad + "    "))
            out.append(f"{pad}  )")

    # Public universal lifted theorem
    out.append("")
    out.append(f"theorem {m.theorem_name}")
    params_str = " ".join(f"({nm} : {ty})" for nm, ty in model.lean_params)
    out.append(f"    {params_str}")
    for h in model.lean_hyps:
        out.append(f"    {h}")
    out.append(f"    : {_goal_lean_clause(m, use_map=True)} := by")
    out.extend(_lifting_proof_lines(model.lean_lifting_kind, core_name, all_v))
    out.append(f"#print axioms {m.theorem_name}")
    out.append("")
    return out


# ---------------------------------------------------------------------------
# Pure-Kernel Lean 4 Preambles (0 imports, low-heartbeat, stock 4.35.0 safe!)
# ---------------------------------------------------------------------------

MOD1_PREAMBLE = r"""/-
  AutoMinedSha256Ch18V21AndSfs43AddXorUnsatObstructions.lean
  AUTO-GENERATED by unsat_to_lean4_factory_v4.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory v4)

  Frontiers:
    - 1A: SHA-256 R=39 CH18V21 `r12R11Dp8` (c9, br12, active/frozen br11, coupled R12+R11 dW[18]=0,
          MSB31 dE8=0x80000000 flip), E202 `b0` parity, and `ctz(xE10)` bit-0..2 freeze bounds
    - 1B: SHA-256 43R SFS `add_xor` Lipmaa-Moriai parity/carry laws (O1 {14,26} & O2 {12,30,31}),
          bit-31 wrap (Mechanism A ROTL(4)/(24) & O2 r=8, Mechanism B ROTL(20) & O2 r=18/29, dead c0),
          and `base_c = -(dW[18]+dW[16])` {bit 9, bit 12} multi-mode resonance carry seams
  Toolchain: leap lean AutoMinedSha256Ch18V21AndSfs43AddXorUnsatObstructions.lean
  Standards: zero imports, zero errors, zero warnings, zero unproven placeholders,
             zero unchecked reflection tactics, zero custom axioms, zero heartbeat/recursion overrides,
             explicit axiom-print audit on every headline theorem.

  Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Lamb (@lamb356)
    - CyberAxe (@Jbenisek)
    - Devon Jonte (devonjonte/hash-collision-frontier)
    - @omergoldz (Omer Goldzweig)
    - Zz-Crypt (SHA-3-256 r=6, PR #1963)
-/

namespace AutoMinedSha256Ch18V21Sfs43AddXor

/-! ## 1. Pure-Kernel BitVec 32 Primitives & Universal Carry/Borrow Lemmas (0 imports) -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

private theorem bool_beq_of_eq {a b : Bool} (h : a = b) : (a == b) = true := by
  subst h; cases a <;> rfl

private theorem atLeastTwo_eq_or (a b c : Bool) :
    a.atLeastTwo b c = (((a && b) || (a && c)) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_assoc_bool (a b c : Bool) : (a ^^ (b ^^ c)) = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem add_getLsbD_flat (x y : BitVec 32) (i : Nat) (hi : i < 32) :
    (x + y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y false) := by
  rw [BitVec.getLsbD_add hi, xor_assoc_bool]

private theorem add_b0_getLsbD (x y : BitVec 32) :
    (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [BitVec.getLsbD_add (by decide : 0 < 32), BitVec.carry_zero, Bool.xor_false]

private theorem carry_succ_flat (x y : BitVec 32) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      (((x.getLsbD i && y.getLsbD i) || (x.getLsbD i && BitVec.carry i x y false)) ||
       (y.getLsbD i && BitVec.carry i x y false)) := by
  rw [BitVec.carry_succ, atLeastTwo_eq_or]

private theorem sub_to_add_eq (a b d : BitVec 32) (h : a - b = d) : a = d + b := by
  rw [← h, BitVec.sub_add_cancel]

private theorem eq_add_bi_bool (x y z : BitVec 32) (i : Nat) (hi : i < 32) (h : x = y + z) :
    (x.getLsbD i == ((y.getLsbD i ^^ z.getLsbD i) ^^ BitVec.carry i y z false)) = true := by
  have hb := congrArg (fun v => v.getLsbD i) h
  rw [add_getLsbD_flat y z i hi] at hb
  exact bool_beq_of_eq hb

private theorem carry_succ_bool (x y z : BitVec 32) (i : Nat) (_h : x = y + z) :
    (BitVec.carry (i + 1) y z false ==
      (((y.getLsbD i && z.getLsbD i) || (y.getLsbD i && BitVec.carry i y z false)) ||
       (z.getLsbD i && BitVec.carry i y z false))) = true :=
  bool_beq_of_eq (carry_succ_flat y z i)

private theorem ch32_getLsbD (e f g : BitVec 32) (i : Nat) (hi : i < 32) :
    (ch32 e f g).getLsbD i = ((e.getLsbD i && f.getLsbD i) ^^ ((!e.getLsbD i) && g.getLsbD i)) := by
  unfold ch32
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
      decide_eq_true hi, Bool.true_and]

private theorem h32_getLsbD_lt31 (i : Nat) (hi : i < 31) : (0x80000000#32 : BitVec 32).getLsbD i = false := by
  have : ∀ j : Fin 31, (0x80000000#32 : BitVec 32).getLsbD j.val = false := by decide
  exact this ⟨i, hi⟩

private theorem h32_getLsbD_31 : (0x80000000#32 : BitVec 32).getLsbD 31 = true := by decide

private theorem dp8_br11_active_bi (e10L e10R e9L e9R e8L d11 : BitVec 32) (i : Nat) (hi : i < 31)
    (hl : e10L.getLsbD i = false) (hr : e10R.getLsbD i = true)
    (hd11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11) :
    (e9R.getLsbD i == ((d11.getLsbD i ^^ e8L.getLsbD i) ^^ BitVec.carry i d11 (ch32 e10L e9L e8L) false)) = true := by
  have hs := congrArg (fun v => v.getLsbD i) (sub_to_add_eq _ _ _ hd11)
  rw [ch32_getLsbD _ _ _ i (by omega), add_getLsbD_flat _ _ i (by omega),
      ch32_getLsbD _ _ _ i (by omega), BitVec.getLsbD_xor, h32_getLsbD_lt31 i hi,
      Bool.xor_false, hl, hr] at hs
  simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
             Bool.xor_false, Bool.false_xor] at hs
  exact bool_beq_of_eq hs

private theorem dp8_br11_active_carry (e10L e10R e9L e9R e8L d11 : BitVec 32) (i : Nat) (hi : i < 31)
    (hl : e10L.getLsbD i = false) (_hr : e10R.getLsbD i = true)
    (_hd11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11) :
    (BitVec.carry (i + 1) d11 (ch32 e10L e9L e8L) false ==
      (((d11.getLsbD i && e8L.getLsbD i) || (d11.getLsbD i && BitVec.carry i d11 (ch32 e10L e9L e8L) false)) ||
       (e8L.getLsbD i && BitVec.carry i d11 (ch32 e10L e9L e8L) false))) = true := by
  rw [carry_succ_flat, ch32_getLsbD _ _ _ i (by omega), hl]
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]
  exact bool_beq_of_eq rfl

private theorem dp8_br11_frozen_d (e10L e10R e9L e9R e8L d11 : BitVec 32) (i : Nat) (hi : i < 31)
    (hl : e10L.getLsbD i = false) (hr : e10R.getLsbD i = false)
    (hd11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11) :
    (d11.getLsbD i == BitVec.carry i d11 (ch32 e10L e9L e8L) false) = true := by
  have hs := congrArg (fun v => v.getLsbD i) (sub_to_add_eq _ _ _ hd11)
  rw [ch32_getLsbD _ _ _ i (by omega), add_getLsbD_flat _ _ i (by omega),
      ch32_getLsbD _ _ _ i (by omega), BitVec.getLsbD_xor, h32_getLsbD_lt31 i hi,
      hl, hr] at hs
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor, Bool.xor_false] at hs
  cases he : e8L.getLsbD i <;> cases hd : d11.getLsbD i <;>
    cases hc : BitVec.carry i d11 (ch32 e10L e9L e8L) false <;>
    simp_all

private theorem dp8_br11_frozen_brn (e10L e10R e9L e9R e8L d11 : BitVec 32) (i : Nat) (hi : i < 31)
    (hl : e10L.getLsbD i = false) (hr : e10R.getLsbD i = false)
    (hd11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11) :
    (BitVec.carry (i + 1) d11 (ch32 e10L e9L e8L) false == BitVec.carry i d11 (ch32 e10L e9L e8L) false) = true := by
  have hdeq : d11.getLsbD i = BitVec.carry i d11 (ch32 e10L e9L e8L) false := by
    have := dp8_br11_frozen_d e10L e10R e9L e9R e8L d11 i hi hl hr hd11
    simpa using this
  rw [carry_succ_flat, hdeq, ch32_getLsbD _ _ _ i (by omega), hl]
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]
  cases e8L.getLsbD i <;> cases BitVec.carry i d11 (ch32 e10L e9L e8L) false <;> rfl

private theorem ch32_disjoint_add_eq (e f g : BitVec 32) :
    ch32 e f g = (e &&& f) + ((~~~e) &&& g) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc : BitVec.carry i (e &&& f) ((~~~e) &&& g) false = false := by
    induction i with
    | zero => exact BitVec.carry_zero
    | succ k ih =>
      rw [carry_succ_flat, ih (by omega)]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, (show k < 32 by omega), decide_true, Bool.true_and]
      cases e.getLsbD k <;> cases f.getLsbD k <;> cases g.getLsbD k <;> rfl
  rw [ch32_getLsbD e f g i hi, add_getLsbD_flat _ _ i hi, hc, Bool.xor_false]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]

private theorem dch_split_eq_d12 (e11L e10L e9L e11R e10R e9R rhs12 : BitVec 32)
    (hr12 : ch32 e11R e10R e9R - ch32 e11L e10L e9L = rhs12) :
    (~~~e11R) &&& e9R = (rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))) + ((~~~e11L) &&& e9L) := by
  have h1 : (e11R &&& e10R) + ((~~~e11R) &&& e9R) = rhs12 + ((e11L &&& e10L) + ((~~~e11L) &&& e9L)) := by
    rw [← ch32_disjoint_add_eq, ← ch32_disjoint_add_eq]
    exact sub_to_add_eq _ _ _ hr12
  have h2 := congrArg (fun x => x - (e11R &&& e10R)) h1
  have hl : (e11R &&& e10R) + ((~~~e11R) &&& e9R) - (e11R &&& e10R) = (~~~e11R) &&& e9R := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hl] at h2
  rw [h2]
  have hr : rhs12 + ((e11L &&& e10L) + ((~~~e11L) &&& e9L)) - (e11R &&& e10R)
          = (rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))) + ((~~~e11L) &&& e9L) := by
    have : ∀ a b c d : BitVec 32, a + (b + c) - d = (a - (d - b)) + c := by
      intro a b c d
      have ha : a + (b + c) - d = (a + b - d) + c := by
        rw [← BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
            BitVec.add_assoc (a + b) c (-d), BitVec.add_comm c (-d), ← BitVec.add_assoc]
      rw [ha]; congr 1
      rw [BitVec.sub_eq_add_neg a (d - b), BitVec.neg_sub, BitVec.sub_eq_add_neg (a + b) d,
          BitVec.add_assoc a b (-d), BitVec.add_comm b (-d)]
    exact this _ _ _ _
  exact hr

private theorem dp8_joint_r12_r11_eq
    (e11L e11R e10L e10R e9L e9R e8L rhs12 d11 : BitVec 32) (i : Nat) (hi : i < 31)
    (h11L : e11L.getLsbD i = false) (h11R : e11R.getLsbD i = false)
    (h10L : e10L.getLsbD i = true) (h10R : e10R.getLsbD i = true)
    (hr12 : ch32 e11R e10R e9R - ch32 e11L e10L e9L = rhs12)
    (hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11) :
    (((rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))).getLsbD i ^^
      BitVec.carry i (rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))) ((~~~e11L) &&& e9L) false) ==
     (d11.getLsbD i ^^ BitVec.carry i d11 (ch32 e10L e9L e8L) false)) = true := by
  have h12 := congrArg (fun v => v.getLsbD i) (dch_split_eq_d12 e11L e10L e9L e11R e10R e9R rhs12 hr12)
  rw [add_getLsbD_flat _ _ i (by omega)] at h12
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, (show i < 32 by omega), decide_true, Bool.true_and,
             h11L, h11R, Bool.not_false] at h12
  have h11 := congrArg (fun v => v.getLsbD i) (sub_to_add_eq _ _ _ hr11)
  rw [ch32_getLsbD _ _ _ i (by omega), add_getLsbD_flat _ _ i (by omega),
      ch32_getLsbD _ _ _ i (by omega), h10L, h10R] at h11
  simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.xor_false] at h11
  have hcomb : (e9R.getLsbD i ^^ e9L.getLsbD i) =
      ((rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))).getLsbD i ^^
       BitVec.carry i (rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))) ((~~~e11L) &&& e9L) false) := by
    rw [h12]
    cases (rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))).getLsbD i <;>
    cases e9L.getLsbD i <;>
    cases BitVec.carry i (rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))) ((~~~e11L) &&& e9L) false <;> rfl
  have hcomb2 : (e9R.getLsbD i ^^ e9L.getLsbD i) =
      (d11.getLsbD i ^^ BitVec.carry i d11 (ch32 e10L e9L e8L) false) := by
    rw [h11]
    cases d11.getLsbD i <;> cases e9L.getLsbD i <;>
    cases BitVec.carry i d11 (ch32 e10L e9L e8L) false <;> rfl
  exact bool_beq_of_eq (hcomb.symm.trans hcomb2)

private theorem dp8_b31_e8_flip_eq (e10L e10R e9L e9R e8L d11 : BitVec 32)
    (hl : e10L.getLsbD 31 = false) (hr : e10R.getLsbD 31 = false)
    (hd11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11) :
    ((!e8L.getLsbD 31) == ((d11.getLsbD 31 ^^ e8L.getLsbD 31) ^^ BitVec.carry 31 d11 (ch32 e10L e9L e8L) false)) = true := by
  have hs := congrArg (fun v => v.getLsbD 31) (sub_to_add_eq _ _ _ hd11)
  rw [ch32_getLsbD _ _ _ 31 (by decide), add_getLsbD_flat _ _ 31 (by decide),
      ch32_getLsbD _ _ _ 31 (by decide), BitVec.getLsbD_xor, h32_getLsbD_31,
      Bool.xor_true, hl, hr] at hs
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor] at hs
  exact bool_beq_of_eq hs

private theorem hm7_true_m (k : Nat) (hk : k < 3) : (7#32 : BitVec 32).getLsbD k = true := by
  have : ∀ j : Fin 3, (7#32 : BitVec 32).getLsbD j.val = true := by decide
  exact this ⟨k, hk⟩

private theorem e9_eq_of_and7 (e9L e9R : BitVec 32) (h9 : (e9L ^^^ e9R) &&& 7#32 = 0#32)
    (k : Nat) (hk : k < 3) : e9R.getLsbD k = e9L.getLsbD k := by
  have hb := congrArg (fun v => v.getLsbD k) h9
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, hm7_true_m k hk, Bool.and_true] at hb
  simp only [BitVec.getLsbD_zero] at hb
  cases a : e9L.getLsbD k <;> cases b : e9R.getLsbD k <;> simp_all

private theorem ch_low_zero_of_xe_eq (e10L e10R e9L e9R e8L : BitVec 32)
    (h9 : (e9L ^^^ e9R) &&& 7#32 = 0#32)
    (n : Nat) (hn : n ≤ 3)
    (hxe : ∀ k : Nat, k < n → (e10L ^^^ e10R).getLsbD k = false) :
    ∀ k : Nat, k < n → (ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L).getLsbD k = false := by
  have he10 : ∀ k : Nat, k < n → e10R.getLsbD k = e10L.getLsbD k := by
    intro k hk
    have hx := hxe k hk
    rw [BitVec.getLsbD_xor] at hx
    cases a : e10L.getLsbD k <;> cases b : e10R.getLsbD k <;> simp_all
  have hch : ∀ k : Nat, k < n → (ch32 e10R e9R (e8L ^^^ 0x80000000#32)).getLsbD k = (ch32 e10L e9L e8L).getLsbD k := by
    intro k hk
    rw [ch32_getLsbD _ _ _ k (by omega), ch32_getLsbD _ _ _ k (by omega),
        BitVec.getLsbD_xor, h32_getLsbD_lt31 k (by omega), Bool.xor_false,
        he10 k hk, e9_eq_of_and7 e9L e9R h9 k (by omega)]
  have hsum := sub_to_add_eq (ch32 e10R e9R (e8L ^^^ 0x80000000#32)) (ch32 e10L e9L e8L) _ rfl
  have hboth : ∀ k : Nat, k < n →
      (ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L).getLsbD k = false ∧
      BitVec.carry (k + 1) (ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L) (ch32 e10L e9L e8L) false = false := by
    intro k hk
    induction k with
    | zero =>
      have hs := congrArg (fun v => v.getLsbD 0) hsum
      rw [add_b0_getLsbD, hch 0 hk] at hs
      have hd0 : (ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L).getLsbD 0 = false := by
        generalize (ch32 e10L e9L e8L).getLsbD 0 = a at hs
        generalize (ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L).getLsbD 0 = b at hs ⊢
        cases a <;> cases b <;> first | rfl | exact absurd hs (by decide)
      refine ⟨hd0, ?_⟩
      rw [carry_succ_flat, BitVec.carry_zero, hd0]; simp
    | succ j ih =>
      have hcj := (ih (by omega)).2
      have hs := congrArg (fun v => v.getLsbD (j + 1)) hsum
      rw [add_getLsbD_flat _ _ (j + 1) (by omega), hch (j + 1) hk, hcj, Bool.xor_false] at hs
      have hdj : (ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L).getLsbD (j + 1) = false := by
        generalize (ch32 e10L e9L e8L).getLsbD (j + 1) = a at hs
        generalize (ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L).getLsbD (j + 1) = b at hs ⊢
        cases a <;> cases b <;> first | rfl | exact absurd hs (by decide)
      refine ⟨hdj, ?_⟩
      rw [carry_succ_flat, hdj, hcj]; simp
  exact fun k hk => (hboth k hk).1

private theorem v21_e202_b0_eq (e10L e10R e9L e9R e8L dE11 dW11 : BitVec 32)
    (h9 : (e9L ^^^ e9R) &&& 7#32 = 0#32)
    (hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = dE11 - (S1_32 e10R - S1_32 e10L) - dW11) :
    ((!(((S1_32 e10R - S1_32 e10L).getLsbD 0 ^^ dE11.getLsbD 0) ^^ dW11.getLsbD 0)) || (e10L ^^^ e10R).getLsbD 0) = true := by
  have h0 := congrArg (fun v => v.getLsbD 0) hr11
  have hrhs : (dE11 - (S1_32 e10R - S1_32 e10L) - dW11).getLsbD 0 =
      (((S1_32 e10R - S1_32 e10L).getLsbD 0 ^^ dE11.getLsbD 0) ^^ dW11.getLsbD 0) := by
    have ha1 := congrArg (fun v => v.getLsbD 0) (sub_to_add_eq (dE11 - (S1_32 e10R - S1_32 e10L)) dW11 _ rfl)
    have ha2 := congrArg (fun v => v.getLsbD 0) (sub_to_add_eq dE11 (S1_32 e10R - S1_32 e10L) _ rfl)
    rw [add_b0_getLsbD] at ha1 ha2
    rw [ha1] at ha2
    generalize dE11.getLsbD 0 = a at ha2 ⊢
    generalize (S1_32 e10R - S1_32 e10L).getLsbD 0 = b at ha2 ⊢
    generalize dW11.getLsbD 0 = c at ha2 ⊢
    generalize (dE11 - (S1_32 e10R - S1_32 e10L) - dW11).getLsbD 0 = r at ha2 ⊢
    cases a <;> cases b <;> cases c <;> cases r <;> first | rfl | exact absurd ha2 (by decide)
  rw [hrhs] at h0
  cases hx : (e10L ^^^ e10R).getLsbD 0
  · have hz := ch_low_zero_of_xe_eq e10L e10R e9L e9R e8L h9 1 (by decide)
      (fun k hk => by match k, hk with | 0, _ => exact hx) 0 (by decide)
    rw [hz] at h0; rw [← h0]; rfl
  · simp

private theorem v21_ctz_ge1_b0_eq (e10L e10R e9L e9R e8L rhs11 : BitVec 32)
    (h9 : (e9L ^^^ e9R) &&& 7#32 = 0#32)
    (hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = rhs11) :
    ((!(e10L.getLsbD 0 == e10R.getLsbD 0)) || (!rhs11.getLsbD 0)) = true := by
  cases ha : e10L.getLsbD 0 <;> cases hb : e10R.getLsbD 0
  · have hx0 : (e10L ^^^ e10R).getLsbD 0 = false := by rw [BitVec.getLsbD_xor, ha, hb]; rfl
    have hz := ch_low_zero_of_xe_eq e10L e10R e9L e9R e8L h9 1 (by decide)
      (fun k hk => by match k, hk with | 0, _ => exact hx0) 0 (by decide)
    rw [hr11] at hz; rw [hz]; rfl
  · rfl
  · rfl
  · have hx0 : (e10L ^^^ e10R).getLsbD 0 = false := by rw [BitVec.getLsbD_xor, ha, hb]; rfl
    have hz := ch_low_zero_of_xe_eq e10L e10R e9L e9R e8L h9 1 (by decide)
      (fun k hk => by match k, hk with | 0, _ => exact hx0) 0 (by decide)
    rw [hr11] at hz; rw [hz]; rfl

private theorem v21_ctz_ge2_b1_eq (e10L e10R e9L e9R e8L rhs11 : BitVec 32)
    (h9 : (e9L ^^^ e9R) &&& 7#32 = 0#32)
    (hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = rhs11) :
    ((!((!(e10L ^^^ e10R).getLsbD 0) && (!(e10L ^^^ e10R).getLsbD 1))) || (!rhs11.getLsbD 1)) = true := by
  cases h0 : (e10L ^^^ e10R).getLsbD 0
  · cases h1 : (e10L ^^^ e10R).getLsbD 1
    · have hz := ch_low_zero_of_xe_eq e10L e10R e9L e9R e8L h9 2 (by decide)
        (fun k hk => by match k, hk with | 0, _ => exact h0 | 1, _ => exact h1) 1 (by decide)
      rw [hr11] at hz; rw [hz]; rfl
    · rfl
  · rfl

private theorem v21_ctz_ge3_b2_eq (e10L e10R e9L e9R e8L rhs11 : BitVec 32)
    (h9 : (e9L ^^^ e9R) &&& 7#32 = 0#32)
    (hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = rhs11) :
    ((!(((!(e10L ^^^ e10R).getLsbD 0) && (!(e10L ^^^ e10R).getLsbD 1)) && (!(e10L ^^^ e10R).getLsbD 2))) || (!rhs11.getLsbD 2)) = true := by
  cases h0 : (e10L ^^^ e10R).getLsbD 0
  · cases h1 : (e10L ^^^ e10R).getLsbD 1
    · cases h2 : (e10L ^^^ e10R).getLsbD 2
      · have hz := ch_low_zero_of_xe_eq e10L e10R e9L e9R e8L h9 3 (by decide)
          (fun k hk => by match k, hk with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2) 2 (by decide)
        rw [hr11] at hz; rw [hz]; rfl
      · rfl
    · rfl
  · rfl

private theorem addxor_b0_eq (e dk xm : BitVec 32) (hax : e ^^^ (e + dk) = xm) :
    (xm.getLsbD 0 == dk.getLsbD 0) = true := by
  have h0 := congrArg (fun v => v.getLsbD 0) hax
  rw [BitVec.getLsbD_xor, add_b0_getLsbD] at h0
  rw [← h0]
  cases e.getLsbD 0 <;> cases dk.getLsbD 0 <;> rfl

private theorem addxor_carry_eq (e dk xm : BitVec 32) (hax : e ^^^ (e + dk) = xm) :
    ∀ i : Nat, i < 32 → (xm ^^^ dk).getLsbD i = BitVec.carry i e dk false := by
  intro i hi
  have hb := congrArg (fun v => v.getLsbD i) hax
  rw [BitVec.getLsbD_xor, add_getLsbD_flat e dk i hi] at hb
  rw [BitVec.getLsbD_xor, ← hb]
  cases e.getLsbD i <;> cases dk.getLsbD i <;> cases BitVec.carry i e dk false <;> rfl

private theorem addxor_carry_step_eq (e dk xm : BitVec 32) (i : Nat) (hi : i < 31) (hax : e ^^^ (e + dk) = xm) :
    ((xm ^^^ dk).getLsbD (i + 1) ==
      (((e.getLsbD i && dk.getLsbD i) || (e.getLsbD i && (xm ^^^ dk).getLsbD i)) ||
       (dk.getLsbD i && (xm ^^^ dk).getLsbD i))) = true := by
  rw [addxor_carry_eq e dk xm hax (i + 1) (by omega),
      addxor_carry_eq e dk xm hax i (by omega),
      carry_succ_flat]
  exact bool_beq_of_eq rfl

private theorem addxor_xm_dk_hi (e dk xm : BitVec 32) (i : Nat) (hi : i < 31) (hax : e ^^^ (e + dk) = xm) :
    ((!(xm.getLsbD (i + 1) ^^ dk.getLsbD (i + 1))) || (dk.getLsbD i || xm.getLsbD i)) = true := by
  have hc := addxor_carry_step_eq e dk xm i hi hax
  simp only [BitVec.getLsbD_xor] at hc
  generalize e.getLsbD i = a at hc
  generalize dk.getLsbD i = b at hc ⊢
  generalize xm.getLsbD i = c at hc ⊢
  generalize dk.getLsbD (i + 1) = d at hc ⊢
  generalize xm.getLsbD (i + 1) = f at hc ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> first | rfl | exact absurd hc (by decide)

private theorem addxor_xm_dk_lo (e dk xm : BitVec 32) (i : Nat) (hi : i < 31) (hax : e ^^^ (e + dk) = xm) :
    ((!(!(xm.getLsbD (i + 1) ^^ dk.getLsbD (i + 1)))) || ((!dk.getLsbD i) || xm.getLsbD i)) = true := by
  have hc := addxor_carry_step_eq e dk xm i hi hax
  simp only [BitVec.getLsbD_xor] at hc
  generalize e.getLsbD i = a at hc
  generalize dk.getLsbD i = b at hc ⊢
  generalize xm.getLsbD i = c at hc ⊢
  generalize dk.getLsbD (i + 1) = d at hc ⊢
  generalize xm.getLsbD (i + 1) = f at hc ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> first | rfl | exact absurd hc (by decide)

private theorem wrap_mechA_pos_eq (a : BitVec 32) :
    ((a + 0x80000000#32).getLsbD 31 == (!a.getLsbD 31)) = true := by
  have hc : BitVec.carry 31 a 0x80000000#32 false = false := by
    have hloop : ∀ k : Nat, k ≤ 31 → BitVec.carry k a 0x80000000#32 false = false := by
      intro k hk
      induction k with
      | zero => exact BitVec.carry_zero
      | succ j ih =>
        rw [carry_succ_flat, h32_getLsbD_lt31 j (by omega), ih (by omega)]; simp
    exact hloop 31 (by omega)
  rw [add_getLsbD_flat a 0x80000000#32 31 (by decide), h32_getLsbD_31, hc, Bool.xor_false, Bool.xor_true]
  exact bool_beq_of_eq rfl

private theorem wrap_mechA_neg_eq (a : BitVec 32) :
    ((a - 0x80000000#32).getLsbD 31 == (!a.getLsbD 31)) = true := by
  have heq : a - 0x80000000#32 = a + 0x80000000#32 := by
    rw [BitVec.sub_eq_add_neg]
    have hneg : -(0x80000000#32 : BitVec 32) = 0x80000000#32 := by decide
    rw [hneg]
  rw [heq]
  exact wrap_mechA_pos_eq a

private theorem basec_neg_eq (dw18 dw16 bc : BitVec 32) (hbc : bc = 0#32 - (dw18 + dw16)) :
    0#32 - bc = dw18 + dw16 := by
  rw [hbc, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.zero_add, BitVec.neg_neg]

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems (Module 1: 1A + 1B) -/
"""

MOD2_PREAMBLE = r"""/-
  AutoMinedBlake3R0C0C2AndSha3Chi5BilinUnsatObstructions.lean
  AUTO-GENERATED by unsat_to_lean4_factory_v4.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory v4)

  Frontiers:
    - 2A: BLAKE3 r=3 `R0_C0.c2` band (`c2[21]≠c2[20]`, `d2=rotr8(d1⊕a2)→c2`, `c2-IV0` lo-2 & hi-band),
          `R0_C0.c2→R0_D6.c1`, `R0_C3.b2[16]=[17]`, `R0_C2.c2[0]=0`, and `R0_C2/C3` `m[4..7]` cliff carry
    - 2B: SHA-3-256 r=6 `v5` `chi_5` alternating bilinear form (`qvec4`/`qvec3`), coordinate dual-zero,
          adjacent-2 factorization (`gm=3`), non-adj/wt3/wt4 walls (`gm=5,7,15`), `dim=3` rank-1 plane,
          and hybrid `R0_pas→R1` theta row-parity propagation
  Toolchain: leap lean AutoMinedBlake3R0C0C2AndSha3Chi5BilinUnsatObstructions.lean
  Standards: zero imports, zero errors, zero warnings, zero unproven placeholders,
             zero unchecked reflection tactics, zero custom axioms, zero heartbeat/recursion overrides,
             explicit axiom-print audit on every headline theorem.

  Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Lamb (@lamb356)
    - CyberAxe (@Jbenisek)
    - Devon Jonte (devonjonte/hash-collision-frontier)
    - @omergoldz (Omer Goldzweig)
    - Zz-Crypt (SHA-3-256 r=6, PR #1963)
-/

namespace AutoMinedBlake3R0C0C2Sha3Bilin

/-! ## 1. Pure-Kernel BLAKE3 & SHA-3 chi_5 Alternating Bilinear Primitives (0 imports) -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def rotr5 (x : BitVec 5) (n : Nat) : BitVec 5 :=
  (x >>> n) ||| (x <<< (5 - n))

def chi5 (a : BitVec 5) : BitVec 5 :=
  a ^^^ ((~~~(rotr5 a 1)) &&& (rotr5 a 2))

def bilinPair5 (u v : BitVec 5) (i j : Nat) : Bool :=
  ((u.getLsbD i && v.getLsbD j) ^^ (u.getLsbD j && v.getLsbD i))

def par5 (x : BitVec 5) : Bool :=
  ((((x.getLsbD 0 ^^ x.getLsbD 1) ^^ x.getLsbD 2) ^^ x.getLsbD 3) ^^ x.getLsbD 4)

private theorem bool_beq_of_eq {a b : Bool} (h : a = b) : (a == b) = true := by
  subst h; cases a <;> rfl

private theorem atLeastTwo_eq_or (a b c : Bool) :
    a.atLeastTwo b c = (((a && b) || (a && c)) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_assoc_bool (a b c : Bool) : (a ^^ (b ^^ c)) = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem add_getLsbD_flat (x y : BitVec 32) (i : Nat) (hi : i < 32) :
    (x + y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y false) := by
  rw [BitVec.getLsbD_add hi, xor_assoc_bool]

private theorem add_b0_getLsbD (x y : BitVec 32) :
    (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [BitVec.getLsbD_add (by decide : 0 < 32), BitVec.carry_zero, Bool.xor_false]

private theorem carry_succ_flat (x y : BitVec 32) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      (((x.getLsbD i && y.getLsbD i) || (x.getLsbD i && BitVec.carry i x y false)) ||
       (y.getLsbD i && BitVec.carry i x y false)) := by
  rw [BitVec.carry_succ, atLeastTwo_eq_or]

private theorem sub_to_add_eq (a b d : BitVec 32) (h : a - b = d) : a = d + b := by
  rw [← h, BitVec.sub_add_cancel]

private theorem eq_add_bi_bool (x y z : BitVec 32) (i : Nat) (hi : i < 32) (h : x = y + z) :
    (x.getLsbD i == ((y.getLsbD i ^^ z.getLsbD i) ^^ BitVec.carry i y z false)) = true := by
  have hb := congrArg (fun v => v.getLsbD i) h
  rw [add_getLsbD_flat y z i hi] at hb
  exact bool_beq_of_eq hb

private theorem carry_succ_bool (x y z : BitVec 32) (i : Nat) (_h : x = y + z) :
    (BitVec.carry (i + 1) y z false ==
      (((y.getLsbD i && z.getLsbD i) || (y.getLsbD i && BitVec.carry i y z false)) ||
       (z.getLsbD i && BitVec.carry i y z false))) = true :=
  bool_beq_of_eq (carry_succ_flat y z i)

private theorem rotr32_getLsbD (x : BitVec 32) (n i : Nat) (hn : n < 32) (hi : i < 32) :
    (rotr32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  unfold rotr32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i + n < 32
  · have hlt : i < 32 - n := by omega
    rw [Nat.mod_eq_of_lt h]
    simp only [hi, hlt, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, Nat.add_comm n i]
  · have hge : ¬(i < 32 - n) := by omega
    have hge2 : 32 ≤ n + i := by omega
    have hmod : (i + n) % 32 = i - (32 - n) := by omega
    simp [hi, hge, hmod, BitVec.getLsbD_of_ge _ _ hge2]

private theorem b3_c2_b20_21_eq (c1 d2 : BitVec 32)
    (hband : (c1 + d2).getLsbD 21 = !((c1 + d2).getLsbD 20)) :
    ((c1 + d2).getLsbD 21 == (!((c1.getLsbD 20 ^^ d2.getLsbD 20) ^^ BitVec.carry 20 c1 d2 false))) = true := by
  rw [hband, add_getLsbD_flat c1 d2 20 (by decide)]
  exact bool_beq_of_eq rfl

private theorem b3_d2_rot8_c2_eq (c1 d1 a2 : BitVec 32) (i : Nat) (hi : i < 24) :
    ((c1 + rotr32 (d1 ^^^ a2) 8).getLsbD i ==
     (((c1.getLsbD i ^^ d1.getLsbD (i + 8)) ^^ a2.getLsbD (i + 8)) ^^
      BitVec.carry i c1 (rotr32 (d1 ^^^ a2) 8) false)) = true := by
  rw [add_getLsbD_flat c1 (rotr32 (d1 ^^^ a2) 8) i (by omega),
      rotr32_getLsbD (d1 ^^^ a2) 8 i (by decide) (by omega),
      Nat.mod_eq_of_lt (by omega : i + 8 < 32), BitVec.getLsbD_xor]
  cases c1.getLsbD i <;> cases d1.getLsbD (i + 8) <;> cases a2.getLsbD (i + 8) <;>
  cases BitVec.carry i c1 (rotr32 (d1 ^^^ a2) 8) false <;> rfl

private theorem b3_sub_iv0_b0_eq (c2 diff : BitVec 32) (hdiff : c2 - 0x6a09e667#32 = diff) :
    (c2.getLsbD 0 == ((diff.getLsbD 0 ^^ true) ^^ false)) = true := by
  have hs := congrArg (fun v => v.getLsbD 0) (sub_to_add_eq _ _ _ hdiff)
  rw [add_b0_getLsbD, show (0x6a09e667#32 : BitVec 32).getLsbD 0 = true from rfl] at hs
  rw [hs, Bool.xor_false]
  exact bool_beq_of_eq rfl

private theorem b3_sub_iv0_b1_eq (c2 diff : BitVec 32) (hdiff : c2 - 0x6a09e667#32 = diff) :
    (c2.getLsbD 1 == ((diff.getLsbD 1 ^^ true) ^^ (((diff.getLsbD 0 && true) || (diff.getLsbD 0 && false)) || (true && false)))) = true := by
  have hs := congrArg (fun v => v.getLsbD 1) (sub_to_add_eq _ _ _ hdiff)
  rw [add_getLsbD_flat _ _ 1 (by decide), carry_succ_flat, BitVec.carry_zero,
      show (0x6a09e667#32 : BitVec 32).getLsbD 0 = true from rfl,
      show (0x6a09e667#32 : BitVec 32).getLsbD 1 = true from rfl] at hs
  exact bool_beq_of_eq hs

private theorem b3_hi9_c2_bit_true (c2 : BitVec 32) (i : Nat) (hi : 26 ≤ i ∧ i ≤ 30)
    (hc2 : c2 &&& 0x7fc00000#32 = 0x7c000000#32) : c2.getLsbD i = true := by
  have hm : ∀ j : Fin 32, (26 ≤ j.val ∧ j.val ≤ 30) →
      (0x7fc00000#32 : BitVec 32).getLsbD j.val = true ∧ (0x7c000000#32 : BitVec 32).getLsbD j.val = true := by
    decide
  have ⟨hm1, hm2⟩ := hm ⟨i, by omega⟩ hi
  have hb := congrArg (fun v => v.getLsbD i) hc2
  rw [BitVec.getLsbD_and, hm1, hm2, Bool.and_true] at hb
  exact hb

private theorem b3_hi9_sub_iv0_sum_eq (c2 diff : BitVec 32) (i : Nat) (hi : 26 ≤ i ∧ i ≤ 30)
    (hc2 : c2 &&& 0x7fc00000#32 = 0x7c000000#32)
    (hdiff : c2 - 0x6a09e667#32 = diff) :
    (true == ((diff.getLsbD i ^^ (0x6a09e667#32 : BitVec 32).getLsbD i) ^^
              BitVec.carry i diff 0x6a09e667#32 false)) = true := by
  have hs := congrArg (fun v => v.getLsbD i) (sub_to_add_eq _ _ _ hdiff)
  rw [b3_hi9_c2_bit_true c2 i hi hc2, add_getLsbD_flat _ _ i (by omega)] at hs
  exact bool_beq_of_eq hs

private theorem b3_hi9_sub_iv0_carry_eq (c2 diff : BitVec 32) (i : Nat) (_hi : 26 ≤ i ∧ i ≤ 30)
    (_hc2 : c2 &&& 0x7fc00000#32 = 0x7c000000#32)
    (_hdiff : c2 - 0x6a09e667#32 = diff) :
    (BitVec.carry (i + 1) diff 0x6a09e667#32 false ==
      (((diff.getLsbD i && (0x6a09e667#32 : BitVec 32).getLsbD i) ||
        (diff.getLsbD i && BitVec.carry i diff 0x6a09e667#32 false)) ||
       ((0x6a09e667#32 : BitVec 32).getLsbD i && BitVec.carry i diff 0x6a09e667#32 false))) = true :=
  bool_beq_of_eq (carry_succ_flat diff 0x6a09e667#32 i)

private theorem b3_add_b1_eq (c2_0 d1_6 c1_6 : BitVec 32) (hadd : c2_0 + d1_6 = c1_6) :
    (c1_6.getLsbD 1 == ((c2_0.getLsbD 1 ^^ d1_6.getLsbD 1) ^^ (c2_0.getLsbD 0 && d1_6.getLsbD 0))) = true := by
  have hs := congrArg (fun v => v.getLsbD 1) hadd.symm
  rw [add_getLsbD_flat _ _ 1 (by decide), BitVec.carry_succ, BitVec.carry_zero,
      Bool.atLeastTwo_false_right] at hs
  exact bool_beq_of_eq hs

private theorem b3_r0c3_b2_1617_eq (b1 c2 : BitVec 32)
    (h1617 : (rotr32 (b1 ^^^ c2) 7).getLsbD 16 = (rotr32 (b1 ^^^ c2) 7).getLsbD 17) :
    ((b1.getLsbD 23 ^^ c2.getLsbD 23) == (b1.getLsbD 24 ^^ c2.getLsbD 24)) = true := by
  rw [rotr32_getLsbD _ 7 16 (by decide) (by decide),
      rotr32_getLsbD _ 7 17 (by decide) (by decide),
      show (16 + 7) % 32 = 23 from rfl, show (17 + 7) % 32 = 24 from rfl,
      BitVec.getLsbD_xor, BitVec.getLsbD_xor] at h1617
  exact bool_beq_of_eq h1617

private theorem b3_c2_b0_zero_eq (c1 d2 : BitVec 32) (hb0 : (c1 + d2).getLsbD 0 = false) :
    (c1.getLsbD 0 == d2.getLsbD 0) = true := by
  rw [add_b0_getLsbD] at hb0
  cases a : c1.getLsbD 0 <;> cases b : d2.getLsbD 0 <;> simp_all

private theorem b3_c2_b0_zero_b1_eq (c1 d2 : BitVec 32) (hb0 : (c1 + d2).getLsbD 0 = false) :
    ((c1 + d2).getLsbD 1 == ((c1.getLsbD 1 ^^ d2.getLsbD 1) ^^ c1.getLsbD 0)) = true := by
  have heq : c1.getLsbD 0 = d2.getLsbD 0 := by simpa using b3_c2_b0_zero_eq c1 d2 hb0
  rw [add_getLsbD_flat c1 d2 1 (by decide), BitVec.carry_succ, BitVec.carry_zero,
      Bool.atLeastTwo_false_right, heq, Bool.and_self]
  exact bool_beq_of_eq rfl

private theorem rotr5_getLsbD (a : BitVec 5) (n i : Nat) (hn : n < 5) (hi : i < 5) :
    (rotr5 a n).getLsbD i = a.getLsbD ((i + n) % 5) := by
  unfold rotr5
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have hm : (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) := by omega
  have hnm : (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
  rcases hnm with rfl | rfl | rfl | rfl | rfl <;>
  simp [BitVec.getLsbD_of_ge]

private theorem chi5_getLsbD (a : BitVec 5) (i : Nat) (hi : i < 5) :
    (chi5 a).getLsbD i = (a.getLsbD i ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) := by
  unfold chi5
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      rotr5_getLsbD a 1 i (by decide) hi, rotr5_getLsbD a 2 i (by decide) hi,
      decide_eq_true hi, Bool.true_and]

private theorem sha3_bilin_d4_dual_zero_eq (u v : BitVec 5) (i : Nat) :
    ((!((!u.getLsbD ((i + 1) % 5)) && (!v.getLsbD ((i + 1) % 5)))) ||
     ((!bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5)) && (!bilinPair5 u v (i % 5) ((i + 1) % 5)))) = true := by
  unfold bilinPair5
  cases u.getLsbD ((i + 1) % 5) <;> cases v.getLsbD ((i + 1) % 5) <;>
  cases u.getLsbD ((i + 2) % 5) <;> cases v.getLsbD ((i + 2) % 5) <;>
  cases u.getLsbD (i % 5) <;> cases v.getLsbD (i % 5) <;> rfl

private theorem sha3_bilin_adj2_eq (u v : BitVec 5) (i : Nat) :
    ((bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5) ^^ bilinPair5 u v ((i + 2) % 5) ((i + 3) % 5)) ==
     (((u.getLsbD ((i + 1) % 5) ^^ u.getLsbD ((i + 3) % 5)) && v.getLsbD ((i + 2) % 5)) ^^
      (u.getLsbD ((i + 2) % 5) && (v.getLsbD ((i + 1) % 5) ^^ v.getLsbD ((i + 3) % 5))))) = true := by
  unfold bilinPair5
  cases u.getLsbD ((i + 1) % 5) <;> cases u.getLsbD ((i + 2) % 5) <;> cases u.getLsbD ((i + 3) % 5) <;>
  cases v.getLsbD ((i + 1) % 5) <;> cases v.getLsbD ((i + 2) % 5) <;> cases v.getLsbD ((i + 3) % 5) <;> rfl

private theorem sha3_bilin_nonadj2_eq (u v : BitVec 5) (i : Nat)
    (hu1 : u.getLsbD ((i + 1) % 5) = false) (hv1 : v.getLsbD ((i + 1) % 5) = false) :
    ((bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5) ^^ bilinPair5 u v ((i + 3) % 5) ((i + 4) % 5)) ==
     ((u.getLsbD ((i + 3) % 5) && v.getLsbD ((i + 4) % 5)) ^^
      (u.getLsbD ((i + 4) % 5) && v.getLsbD ((i + 3) % 5)))) = true := by
  unfold bilinPair5; rw [hu1, hv1]; simp

private theorem sha3_bilin_shared_pivot_eq (u v : BitVec 5) (i : Nat) :
    ((!(u.getLsbD ((i + 2) % 5) && (!v.getLsbD ((i + 2) % 5)))) ||
     ((bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5) == v.getLsbD ((i + 1) % 5)) &&
      (bilinPair5 u v ((i + 2) % 5) ((i + 3) % 5) == v.getLsbD ((i + 3) % 5)))) = true := by
  unfold bilinPair5
  cases u.getLsbD ((i + 2) % 5) <;> cases v.getLsbD ((i + 2) % 5) <;>
  cases u.getLsbD ((i + 1) % 5) <;> cases v.getLsbD ((i + 1) % 5) <;>
  cases u.getLsbD ((i + 3) % 5) <;> cases v.getLsbD ((i + 3) % 5) <;> rfl

private theorem sha3_bilin_wt3_eq (u v : BitVec 5) (i : Nat)
    (hu2 : u.getLsbD ((i + 2) % 5) = false) (hv2 : v.getLsbD ((i + 2) % 5) = false) :
    (((bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5) ^^ bilinPair5 u v ((i + 2) % 5) ((i + 3) % 5)) ^^
      bilinPair5 u v ((i + 3) % 5) ((i + 4) % 5)) ==
     ((u.getLsbD ((i + 3) % 5) && v.getLsbD ((i + 4) % 5)) ^^
      (u.getLsbD ((i + 4) % 5) && v.getLsbD ((i + 3) % 5)))) = true := by
  unfold bilinPair5; rw [hu2, hv2]; simp

private theorem sha3_bilin_wt4_eq (u v : BitVec 5) (i : Nat)
    (hu0 : u.getLsbD (i % 5) = false) (hv0 : v.getLsbD (i % 5) = false)
    (hu2 : u.getLsbD ((i + 2) % 5) = false) (hv2 : v.getLsbD ((i + 2) % 5) = false) :
    ((((bilinPair5 u v ((i + 1) % 5) ((i + 2) % 5) ^^ bilinPair5 u v ((i + 2) % 5) ((i + 3) % 5)) ^^
       bilinPair5 u v ((i + 3) % 5) ((i + 4) % 5)) ^^ bilinPair5 u v ((i + 4) % 5) (i % 5)) ==
     ((u.getLsbD ((i + 3) % 5) && v.getLsbD ((i + 4) % 5)) ^^
      (u.getLsbD ((i + 4) % 5) && v.getLsbD ((i + 3) % 5)))) = true := by
  unfold bilinPair5; rw [hu0, hv0, hu2, hv2]; simp

private theorem sha3_r0pas_theta_par_eq (a : BitVec 5) (i : Nat) :
    ((par5 (chi5 a) ^^ par5 a) ==
     ((((((!a.getLsbD ((i + 0) % 5)) && a.getLsbD ((i + 1) % 5)) ^^
         ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) ^^
        ((!a.getLsbD ((i + 2) % 5)) && a.getLsbD ((i + 3) % 5))) ^^
       ((!a.getLsbD ((i + 3) % 5)) && a.getLsbD ((i + 4) % 5))) ^^
      ((!a.getLsbD ((i + 4) % 5)) && a.getLsbD ((i + 0) % 5)))) = true := by
  unfold par5
  rw [chi5_getLsbD a 0 (by decide), chi5_getLsbD a 1 (by decide),
      chi5_getLsbD a 2 (by decide), chi5_getLsbD a 3 (by decide),
      chi5_getLsbD a 4 (by decide)]
  have hi : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  have hm : ∀ k : Nat, (i + k) % 5 = (i % 5 + k) % 5 := fun k => by omega
  simp only [hm]
  rcases hi with h | h | h | h | h <;> rw [h] <;>
    simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] <;>
    cases a.getLsbD 0 <;> cases a.getLsbD 1 <;> cases a.getLsbD 2 <;>
    cases a.getLsbD 3 <;> cases a.getLsbD 4 <;> rfl

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems (Module 2: 2A + 2B) -/
"""


# ---------------------------------------------------------------------------
# Stage 3b: Security Scan + Lean Emission + `leap` Verification
# ---------------------------------------------------------------------------

def check_no_leaks(text: str, filename: str) -> None:
    for tok in (chr(47) + "root" + chr(47), chr(47) + "tmp" + chr(47)):
        if tok in text:
            raise RuntimeError(f"Path leak '{tok}' detected in {filename}!")
    m = PRIVATE_IP_RE.search(text)
    if m:
        raise RuntimeError(f"Private IP leak '{m.group(0)}' detected in {filename}!")

def check_lean_hygiene(text: str, filename: str) -> None:
    for tok in FORBIDDEN_LEAN_TOKENS:
        if tok in text:
            raise RuntimeError(f"Forbidden Lean token '{tok}' detected in {filename}!")
    m = PRIVATE_IP_RE.search(text)
    if m:
        raise RuntimeError(f"Private IP leak '{m.group(0)}' detected in {filename}!")

def synthesize_lean_file(path: Path, preamble: str, namespace: str, items: Sequence[MinedMUS]) -> None:
    lines = preamble.rstrip("\n").splitlines() + [""]
    for m in items:
        lines.extend(emit_bool_core_and_lifting(m))
    lines.append(f"end {namespace}")
    lines.append("")
    text = "\n".join(lines)
    check_lean_hygiene(text, path.name)
    path.write_text(text, encoding="utf-8")

def verify_lean_with_leap(lean_path: Path) -> Dict[str, Any]:
    t0 = time.time()
    proc = subprocess.run(
        [LEAP_BIN, "lean", str(lean_path)],
        capture_output=True, text=True, check=False,
    )
    wall = time.time() - t0
    raw = (proc.stdout or "") + (proc.stderr or "")
    lines = lean_path.read_text(encoding="utf-8").splitlines()
    errs = [ln for ln in raw.splitlines() if ": error" in ln.lower() or ln.startswith("error:")]
    warns = [ln for ln in raw.splitlines() if ": warning" in ln.lower() or ln.startswith("warning:")]
    ax_matches = list(re.finditer(r"'([^']+)\.([^']+)'\s+does not depend on any axioms", raw))
    dep_matches = list(re.finditer(r"'([^']+)\.([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", raw))
    ax_lines = [m.group(0) for m in ax_matches] + [m.group(0) for m in dep_matches]
    bad_ax = []
    for m in dep_matches:
        axs = {a.strip() for a in m.group(3).split(",") if a.strip()}
        if not axs.issubset(ALLOWED_AXIOMS):
            bad_ax.append(m.group(0))
    return {
        "file": lean_path.name,
        "exit_code": proc.returncode,
        "wall_sec": round(wall, 3),
        "lines": len(lines),
        "sha256": hashlib.sha256(lean_path.read_bytes()).hexdigest(),
        "n_errors": len(errs),
        "n_warnings": len(warns),
        "n_axiom_prints": len(ax_lines),
        "bad_axioms": bad_ax,
        "axiom_lines": ax_lines,
        "raw_output": raw,
    }


# ---------------------------------------------------------------------------
# Main Pipeline
# ---------------------------------------------------------------------------

def run_factory(out_dir: Path, verify_leap: bool = True) -> Dict[str, Any]:
    global _SHA256_CORES, _SHA256_DA11_0, _SFS43_G8_CORES, _SFS43_BC_CORES
    global _BLAKE3_236_WITS, _BLAKE3_G123_WITS, _BLAKE3_FREECV_WITS, _BLAKE3_ALL_WITS
    global _PRIOR_MODELS, _PRIOR_NAMES, _PRIOR_CLAUSES, _V4_CLAUSES_USED, _V4_NAMES_USED

    out_dir.mkdir(parents=True, exist_ok=True)
    _PRIOR_MODELS, _PRIOR_NAMES, _PRIOR_CLAUSES, prior_counts = load_prior_dedup_sets()
    _V4_CLAUSES_USED = set()
    _V4_NAMES_USED = set()

    print(
        f"=== Factory v4 Init: loaded {len(_PRIOR_NAMES)} prior theorems / "
        f"{len(_PRIOR_MODELS)} models / {len(_PRIOR_CLAUSES)} unique clauses "
        f"(H218={prior_counts['H218']}, H224={prior_counts['H224']}, H233b={prior_counts['H233b']}) ===",
        flush=True,
    )

    _SHA256_CORES = load_sha256_585_cores()
    _SHA256_DA11_0 = [cr for cr in _SHA256_CORES if cr["AL"][11] == cr["AR"][11]]
    _SFS43_G8_CORES, _SFS43_BC_CORES = load_sfs43_cores()
    _BLAKE3_236_WITS, _BLAKE3_G123_WITS, _BLAKE3_FREECV_WITS = load_blake3_corpora()
    _BLAKE3_ALL_WITS = _BLAKE3_236_WITS + _BLAKE3_G123_WITS + _BLAKE3_FREECV_WITS

    assert len(_SHA256_CORES) == 585, f"Expected 585 39R cores, got {len(_SHA256_CORES)}"
    assert len(_SHA256_DA11_0) == 488, f"Expected 488 dA11=0 cores, got {len(_SHA256_DA11_0)}"
    assert len(_SFS43_G8_CORES) == 8, f"Expected 8 rot25+ cores, got {len(_SFS43_G8_CORES)}"
    assert len(_SFS43_BC_CORES) == 5, f"Expected 5 H237 cores, got {len(_SFS43_BC_CORES)}"
    assert len(_BLAKE3_236_WITS) == 72, f"Expected 72 H236 witnesses, got {len(_BLAKE3_236_WITS)}"

    print(
        f"  Corpora: SHA-256 39R={len(_SHA256_CORES)} (dA11=0: {len(_SHA256_DA11_0)}, dA11!=0: {len(_SHA256_CORES)-len(_SHA256_DA11_0)}), "
        f"43R rot25+={len(_SFS43_G8_CORES)} + H237={len(_SFS43_BC_CORES)}, "
        f"BLAKE3={len(_BLAKE3_ALL_WITS)} (b0_236={len(_BLAKE3_236_WITS)}, g123={len(_BLAKE3_G123_WITS)}, freecv={len(_BLAKE3_FREECV_WITS)})",
        flush=True,
    )

    mod1_models = [
        # 1A — CH18V21 r12R11Dp8 & b0 parity (9 models x 2 = 18 thms)
        make_model_v21_dp8_c9_step(),
        make_model_v21_dp8_br12_step(),
        make_model_v21_dp8_br11_active_step(),
        make_model_v21_dp8_br11_frozen_step(),
        make_model_v21_dp8_b18_dw18_0_joint(),
        make_model_v21_dp8_b31_e8_flip(),
        make_model_v21_e202_b0_parity(),
        make_model_v21_ctz_xE10_ge1_b0(),
        make_model_v21_ctz_xE10_ge2_b01(),
        # 1B — 43R SFS add_xor & bit-31 wrap & base_c {b9,b12} (9 models x 2 = 18 thms)
        make_model_sfs43_addxor_b0_parity(),
        make_model_sfs43_addxor_carry_hi(),
        make_model_sfs43_addxor_e_link(),
        make_model_sfs43_addxor_xm_sub_dk(),
        make_model_sfs43_wrap_mechA_b31(),
        make_model_sfs43_wrap_mechB_b31(),
        make_model_sfs43_wrap_dead_c0(),
        make_model_sfs43_basec_b9_carry(),
        make_model_sfs43_basec_b12_carry(),
    ]
    mod2_models = [
        # 2A — BLAKE3 r=3 R0_C0.c2 band & R0_C2/C3 -> R0_D6 (8 models x 2 = 16 thms)
        make_model_b3_r0c0_c2_b20_21(),
        make_model_b3_r0c0_d2_rot8_c2_seam(),
        make_model_b3_r0c0_c2_sub_iv0_lo2(),
        make_model_b3_r0c0_c2_hi9_sub_iv0(),
        make_model_b3_r0c0_c2_to_r0d6_c1_b01(),
        make_model_b3_r0c3_b2_16_17_18_seam(),
        make_model_b3_r0c2_c2_b0_zero_carry(),
        make_model_b3_r0c2c3_m47_add3_carry(),
        # 2B — SHA-3-256 r=6 v5 chi_5 bilinear form & R0_pas -> R1 parity (9 models x 2 = 18 thms)
        make_model_sha3_bilin_pair_y0_eval(),
        make_model_sha3_bilin_dim4_coord_y0_zero(),
        make_model_sha3_bilin_dim4_adj2_y01_cond(),
        make_model_sha3_bilin_dim4_nonadj2_y02_wall(),
        make_model_sha3_bilin_dim4_rank3_min_wall(),
        make_model_sha3_bilin_dim3_rank1_gate(),
        make_model_sha3_bilin_wt3_y012_wall(),
        make_model_sha3_bilin_wt4_y0123_wall(),
        make_model_sha3_v5_r0pas_theta_parity(),
    ]

    print("\n=== Stage 1+2: Mining, MUS-Minimizing & 0-FN Verifying (Module 1: CH18V21 + 43R SFS add_xor) ===", flush=True)
    mod1_sel: List[MinedMUS] = []
    for mdl in mod1_models:
        mod1_sel.extend(mine_model_mus_candidates(mdl))

    print("\n=== Stage 1+2: Mining, MUS-Minimizing & 0-FN Verifying (Module 2: BLAKE3 R0_C0.c2 + SHA-3 chi_5 Bilin) ===", flush=True)
    mod2_sel: List[MinedMUS] = []
    for mdl in mod2_models:
        mod2_sel.extend(mine_model_mus_candidates(mdl))

    all_sel = mod1_sel + mod2_sel
    f1a_cnt = sum(1 for m in mod1_sel if m.frontier == "sha256_1a")
    f1b_cnt = sum(1 for m in mod1_sel if m.frontier == "sha256_1b")
    f2a_cnt = sum(1 for m in mod2_sel if m.frontier == "blake3_2a")
    f2b_cnt = sum(1 for m in mod2_sel if m.frontier == "sha3_2b")

    # Strict programmatic 0-overlap & intra-module dedup gates
    v4_names = [m.theorem_name for m in all_sel]
    v4_models = {m.model_id for m in all_sel}
    v4_clauses = [m.clause for m in all_sel]
    assert len(v4_names) == len(set(v4_names)), "Intra-module duplicate theorem_name!"
    assert len(v4_clauses) == len(set(v4_clauses)), "Intra-module duplicate CNF clause!"
    assert not (set(v4_names) & _PRIOR_NAMES), f"Name overlap: {set(v4_names) & _PRIOR_NAMES}"
    assert not (v4_models & _PRIOR_MODELS), f"Model overlap: {v4_models & _PRIOR_MODELS}"
    assert not (set(v4_clauses) & _PRIOR_CLAUSES), f"Clause overlap: {set(v4_clauses) & _PRIOR_CLAUSES}"
    assert all(m.fn_count == 0 for m in all_sel), "Non-zero FN detected!"
    assert 60 <= len(all_sel) <= 74, f"Theorem count {len(all_sel)} outside [60, 74]!"

    print(
        f"\n  TOTAL SELECTED v4: Module1={len(mod1_sel)} (1A={f1a_cnt}, 1B={f1b_cnt}), "
        f"Module2={len(mod2_sel)} (2A={f2a_cnt}, 2B={f2b_cnt}) -> "
        f"GRAND TOTAL={len(all_sel)} [0 overlap vs {len(_PRIOR_NAMES)} prior, 0 intra-dup, 0 FN]",
        flush=True,
    )

    def serialize_item(m: MinedMUS) -> Dict[str, Any]:
        return {
            "theorem_name": m.theorem_name, "model_id": m.model_id, "frontier": m.frontier,
            "group": m.group, "title": m.title,
            "clause_literals": [{"var": v, "pol": pol} for v, pol in m.clause],
            "clause_len": len(m.clause), "cnf_clause": m.cnf_clause_str,
            "c99_filter": m.c99_filter, "orbit_size": m.orbit_size,
            "bcp_triggers": m.bcp_triggers, "naive_kill_frac": m.naive_kill_frac,
            "pruning_score": m.pruning_score, "sat_check_unsat": m.sat_check_unsat,
            "mus_minimal": True, "mus_drop_witnesses_count": len(m.mus_witnesses),
            "mus_drop_witnesses": m.mus_witnesses, "fn_count": m.fn_count,
            "witness_total": m.witness_total, "witness_label": m.witness_label,
            "practical_use": m.practical_use,
            "lean_params": [{"name": n, "type": t} for n, t in m.model.lean_params],
            "lean_var_map": m.model.lean_var_map,
        }

    cnf_export = {
        "schema_version": "4.0",
        "factory": "unsat_to_lean4_factory_v4.py",
        "zero_overlap_with_h218_h224_h233b": True,
        "zero_intra_module_duplicates": True,
        "prior_theorems_excluded": len(_PRIOR_NAMES),
        "prior_breakdown": prior_counts,
        "sat_solver": "cadical195 (PySAT)",
        "lean_verifier": "leap (pure-kernel, 0 imports, 0 sorry, 0 native_decide, 0 bv_decide)",
        "attribution": ATTRIBUTION_LIST,
        "counts": {
            "sha256_theorems": len(mod1_sel),
            "sha256_1a_ch18v21_dp8": f1a_cnt,
            "sha256_1b_sfs43_addxor_wrap": f1b_cnt,
            "blake3_2a_r0c0_c2_d6": f2a_cnt,
            "sha3_2b_chi5_bilin_v5": f2b_cnt,
            "module2_theorems": len(mod2_sel),
            "total_theorems": len(all_sel),
        },
        "sha256_clauses": [serialize_item(m) for m in mod1_sel],
        "blake3_clauses": [serialize_item(m) for m in mod2_sel if m.frontier == "blake3_2a"],
        "sha3_clauses": [serialize_item(m) for m in mod2_sel if m.frontier == "sha3_2b"],
    }
    cnf_path = out_dir / CNF_FILENAME
    cnf_text = json.dumps(cnf_export, indent=2, sort_keys=True) + "\n"
    check_no_leaks(cnf_text, cnf_path.name)
    cnf_path.write_text(cnf_text, encoding="utf-8")

    print("\n=== Stage 3: Synthesizing Pure-Kernel Lean 4 Files ===", flush=True)
    f_mod1 = out_dir / MOD1_FILENAME
    f_mod2 = out_dir / MOD2_FILENAME
    synthesize_lean_file(f_mod1, MOD1_PREAMBLE, "AutoMinedSha256Ch18V21Sfs43AddXor", mod1_sel)
    synthesize_lean_file(f_mod2, MOD2_PREAMBLE, "AutoMinedBlake3R0C0C2Sha3Bilin", mod2_sel)
    print(f"  Generated {f_mod1.name}: {len(f_mod1.read_text().splitlines())} lines, {len(mod1_sel)} theorems", flush=True)
    print(f"  Generated {f_mod2.name}: {len(f_mod2.read_text().splitlines())} lines, {len(mod2_sel)} theorems", flush=True)

    leap_results = []
    if verify_leap:
        print("\n=== Stage 3b: Verifying via leap lean ===", flush=True)
        for fp in (f_mod1, f_mod2):
            res = verify_lean_with_leap(fp)
            leap_results.append(res)
            print(
                f"  LEAP {fp.name}: exit={res['exit_code']} time={res['wall_sec']:.3f}s "
                f"errors={res['n_errors']} warnings={res['n_warnings']} "
                f"axioms={res['n_axiom_prints']} bad_axioms={len(res['bad_axioms'])}",
                flush=True,
            )
            if res["exit_code"] != 0 or res["n_errors"] > 0 or res["n_warnings"] > 0 or res["bad_axioms"]:
                print(res["raw_output"][:8000], flush=True)
                raise RuntimeError(f"LEAP verification failed for {fp.name}!")
        log_parts = []
        for res in leap_results:
            log_parts.append(
                f"===== LEAP VERIFY: {res['file']} (LEAP_EXIT={res['exit_code']}, "
                f"wall={res['wall_sec']:.3f}s, lines={res['lines']}, sha256={res['sha256']}) ====="
            )
            log_parts.append(res["raw_output"].rstrip())
            log_parts.append("")
        (out_dir / "leap_verify.log").write_text("\n".join(log_parts), encoding="utf-8")

    ax_map: Dict[str, str] = {}
    for res in leap_results:
        raw = res["raw_output"]
        for m1 in re.finditer(r"'([^']+)\.([^']+)'\s+does not depend on any axioms", raw):
            ax_map[m1.group(2)] = "NONE (0 axioms)"
        for m2 in re.finditer(r"'([^']+)\.([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", raw):
            ax_map[m2.group(2)] = "[" + " ".join(m2.group(3).split()) + "]"

    report_lines = [
        "# H242 Report — Automated UNSAT-Miner → Pure-Kernel Lean 4 Theorem Factory **v4**",
        "",
        "**Pipeline:** `unsat_to_lean4_factory_v4.py` (Stage 1 CaDiCaL 1.9.5 mining → Stage 2 deletion-based MUS minimization + strict H218/H224/H233b 177-clause non-overlap & intra-module dedup gate + 0-FN witness gate → Stage 3 pure-kernel ground-WHNF DPLL Lean 4 synthesis + universal `BitVec 32` / `BitVec 5` lifting + `leap lean` verification → Stage 4 reproducible package).",
        "",
        "## Strict Zero Overlap Verification (`177` Prior Clauses)",
        f"Programmatically checked against ALL **`{len(_PRIOR_NAMES)}`** prior clauses (`H218`: `{prior_counts['H218']}` + `H224`: `{prior_counts['H224']}` + `H233b`: `{prior_counts['H233b']}`) AND intra-module uniqueness:",
        "- **`0` duplicate theorem names** vs `H218 + H224 + H233b` and within `v4`",
        "- **`0` duplicate model IDs** vs `H218 + H224 + H233b`",
        "- **`0` duplicate CNF clauses** vs `H218 + H224 + H233b` and within `v4`",
        "- **`0` local filesystem path or private IP leaks** in all exported `.lean` files, `mined_clauses_v4_cnf.json`, `summary.json`, and `REPORT.md`",
        "",
        "## Explicit Attribution",
    ] + [f"- **{a}**" for a in ATTRIBUTION_LIST] + [
        "",
        "## Verification Headline",
        "",
        "| Module | Theorems | Breakdown | Lines | `leap` Exit | Build Time | Errors / Warnings | Axioms | SHA-256 (prefix) |",
        "|---|---:|---|---:|---:|---:|---:|---|---|",
    ]
    for res in leap_results:
        if "Sha256" in res["file"]:
            cnt = len(mod1_sel); brk = f"1A=`{f1a_cnt}`, 1B=`{f1b_cnt}`"
        else:
            cnt = len(mod2_sel); brk = f"2A=`{f2a_cnt}`, 2B=`{f2b_cnt}`"
        ax_summary = "0 forbidden, all standard/zero" if not res["bad_axioms"] else f"BAD: {res['bad_axioms']}"
        report_lines.append(
            f"| `{res['file']}` | `{cnt}` | {brk} | `{res['lines']}` | `{res['exit_code']}` | `{res['wall_sec']:.3f}s` | `{res['n_errors']} / {res['n_warnings']}` | {ax_summary} | `{res['sha256'][:16]}…` |"
        )
    report_lines += [
        "",
        "**Zero-FN Corpus Gates:**",
        f"- **1A (`CH18V21 r12R11Dp8` & `b0` parity):** **`{len(_SHA256_CORES)}/{len(_SHA256_CORES)}`** verified full-39R cores (**`{len(_SHA256_DA11_0)}/{len(_SHA256_DA11_0)}`** `dA11=0` + **`{len(_SHA256_CORES)-len(_SHA256_DA11_0)}/{len(_SHA256_CORES)-len(_SHA256_DA11_0)}`** `dA11!=0`, `0` FN).",
        f"- **1B (`43R SFS add_xor` & bit-31 wrap & `base_c`):** exhaustive `Bool` truth tables + **`{len(_SFS43_G8_CORES)}/{len(_SFS43_G8_CORES)}`** `rot25+_e1f7` real cores + **`{len(_SFS43_BC_CORES)}/{len(_SFS43_BC_CORES)}`** `H237` `0x81f0bf1d` minted cores (`0` FN).",
        f"- **2A (`BLAKE3 r=3 R0_C0.c2` band & `R0_C2/C3→D6`):** exhaustive `Bool` truth tables + **`{len(_BLAKE3_236_WITS)}/{len(_BLAKE3_236_WITS)}`** verified `H236` `b0_236` `6/8` real-IV witnesses (+ `32` `g123` + `16` `freecv` = **`{len(_BLAKE3_ALL_WITS)}`** total, `0` FN).",
        "- **2B (`SHA-3-256 r=6 v5 χ_5` bilinear form & `R0_pas→R1`):** exhaustive `5`-bit (`32`) and `10`-bit (`1,024`) truth tables (`0` FN).",
        "",
        "## Complete Theorem Catalog & Practical Use",
        "",
        "| Theorem | Frontier | Clause (len, orbit) | Kill/Site | BCP | 0-FN Verified | Axioms | Practical Use & C99 Guard |",
        "|---|---|---|---:|---:|---|---|---|",
    ]
    for m in all_sel:
        ax = ax_map.get(m.theorem_name, "—")
        report_lines.append(
            f"| `{m.theorem_name}` | `{m.frontier}` | `({m.cnf_clause_str})` (len `{len(m.clause)}`, orb `{m.orbit_size}`) | `{100.0*m.naive_kill_frac:.2f}%` | `{m.bcp_triggers}/{len(m.clause)}` | `{m.fn_count}/{m.witness_total}` | `{ax}` | {m.model.practical_use_prefix} C99: `{m.c99_filter}` |"
        )
    report_lines += [
        "",
        "## Reproducibility",
        f"Run `python3 unsat_to_lean4_factory_v4.py --reproduce` to re-execute Stages 1→2→3→4 in a fresh staging subdirectory and assert **`3/3` byte-for-byte identical SHA-256 digests** on `{CNF_FILENAME}`, `{MOD1_FILENAME}`, and `{MOD2_FILENAME}`.",
        "",
    ]
    report_text = "\n".join(report_lines)
    check_no_leaks(report_text, "REPORT.md")
    (out_dir / "REPORT.md").write_text(report_text, encoding="utf-8")

    summary = {
        "schema_version": "4.0",
        "factory": "unsat_to_lean4_factory_v4.py",
        "zero_overlap_with_h218_h224_h233b": True,
        "zero_intra_module_duplicates": True,
        "prior_clauses_checked": len(_PRIOR_NAMES),
        "prior_breakdown": prior_counts,
        "counts": cnf_export["counts"],
        "witness_gates": {
            "sha256_verified_39r_cores": len(_SHA256_CORES),
            "sha256_da11_0_cores": len(_SHA256_DA11_0),
            "sha256_da11_nz_cores": len(_SHA256_CORES) - len(_SHA256_DA11_0),
            "sfs43_rot25p_cores": len(_SFS43_G8_CORES),
            "sfs43_h237_0x81f0bf1d_cores": len(_SFS43_BC_CORES),
            "blake3_h236_b0_236_witnesses": len(_BLAKE3_236_WITS),
            "blake3_h204b_g123_witnesses": len(_BLAKE3_G123_WITS),
            "blake3_h204b_freecv_witnesses": len(_BLAKE3_FREECV_WITS),
            "blake3_total_witnesses": len(_BLAKE3_ALL_WITS),
            "sha3_exhaustive_5bit_and_10bit_checked": True,
            "total_false_negatives": sum(m.fn_count for m in all_sel),
        },
        "outputs": {
            "mined_clauses_v4_cnf_sha256": hashlib.sha256(cnf_path.read_bytes()).hexdigest(),
            "mod1_sha256_lean_sha256": hashlib.sha256(f_mod1.read_bytes()).hexdigest(),
            "mod2_blake3_sha3_lean_sha256": hashlib.sha256(f_mod2.read_bytes()).hexdigest(),
        },
        "leap_results": [
            {k: v for k, v in r.items() if k not in ("raw_output", "axiom_lines")}
            for r in leap_results
        ],
        "zero_axiom_theorems": sum(1 for v in ax_map.values() if v.startswith("NONE")),
        "standard_axiom_theorems": sum(1 for v in ax_map.values() if not v.startswith("NONE")),
    }
    summary_text = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    check_no_leaks(summary_text, "summary.json")
    (out_dir / "summary.json").write_text(summary_text, encoding="utf-8")
    return summary


def main() -> int:
    ap = argparse.ArgumentParser(description="Automated UNSAT-Miner -> MUS -> Pure-Kernel Lean 4 Theorem Factory v4")
    ap.add_argument("--out-dir", type=Path, default=WORKDIR)
    ap.add_argument("--skip-leap", action="store_true")
    ap.add_argument("--reproduce", action="store_true")
    args = ap.parse_args()

    if args.reproduce:
        print("=== REPRODUCE MODE (v4): clean end-to-end run + 3/3 byte-identity verification ===", flush=True)
        out_dir = args.out_dir.resolve()
        targets = [CNF_FILENAME, MOD1_FILENAME, MOD2_FILENAME]
        if not all((out_dir / t).exists() for t in targets):
            run_factory(out_dir, verify_leap=not args.skip_leap)
        orig_hashes = {t: hashlib.sha256((out_dir / t).read_bytes()).hexdigest() for t in targets}
        with tempfile.TemporaryDirectory(prefix="h242_repro_", dir=str(out_dir)) as tmp:
            tmp_path = Path(tmp)
            run_factory(tmp_path, verify_leap=False)
            repro_hashes = {t: hashlib.sha256((tmp_path / t).read_bytes()).hexdigest() for t in targets}
            for t in targets:
                ok = orig_hashes[t] == repro_hashes[t]
                print(f"  REPRO CHECK {t}: {'MATCH' if ok else 'MISMATCH'} ({repro_hashes[t][:16]})", flush=True)
                if not ok:
                    raise RuntimeError(f"Non-deterministic output for {t}: {orig_hashes[t]} vs {repro_hashes[t]}")
        print("=== REPRODUCE PASS: 3/3 byte-identical! ===", flush=True)
        return 0

    run_factory(args.out_dir.resolve(), verify_leap=not args.skip_leap)
    print("\n=== FACTORY v4 RUN COMPLETE ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
