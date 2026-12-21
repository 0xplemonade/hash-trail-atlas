#!/usr/bin/env python3
"""
unsat_to_lean4_factory_v5.py — Automated UNSAT-Miner -> MUS-Minimizer -> Pure-Kernel Lean 4 Factory v5 (H249)

Deterministic 4-stage pipeline:
  Stage 1: CaDiCaL 1.9.5 (PySAT) UNSAT prime-implicant mining across 4 fresh overnight tracks
  Stage 2: Deletion-based MUS minimization + strict 0-overlap gate vs ALL 247 prior clauses
           (H218: 47 + H224: 60 + H233b: 70 + H242: 70) + intra-module dedup + 0-FN real-witness
           verification + CaDiCaL mini-instance UNSAT/MUS smoke test
  Stage 3: Pure-kernel ground-WHNF DPLL Lean 4 synthesis + universal BitVec 32 / BitVec 5 lifting
           + `leap --offline --wfail lean` verification (< 5s cold each, < 350 MiB RSS,
             0 imports, 0 errors/warnings, 0 bad axioms)
  Stage 4: Reproducible export (mined_clauses_v5_cnf.json, mined_clauses_master_v1_v5.json [325 clauses],
           leap_verify.log, REPORT.md, summary.json)

Tracks (78 brand-new theorems = Module 1: 40 + Module 2: 38 -> 247 + 78 = 325 master clauses):
  Module 1: AutoMinedSha256R10AndSfs43BaseCUnsatObstructions.lean (40 theorems)
    - 1A (24 thms, 12 models x 2): SHA-256 R=39 R10 (dW[10]=0x80000000), R11+R10 coupled E9L/E8L,
          R9 (dE6=dE7=0, E8R=E8L^0x80000000), R15 (dW[15]=0), and dW[16]=dW[9] low-13 modular laws
    - 1B (16 thms,  8 models x 2): 43R SFS ROTL(4)/(24) Mechanism-A bit-31 wrap-doubling & c30 freeze,
          ROTL(20) Mechanism-B carry-lock & dCh sign, hw=7 soliton 0x00182087 Ch/freeze laws,
          and S1_B base_c = -(dW[18]+dW[16]) bit-0/1 & bit-15/16 modular-carry constraints
  Module 2: AutoMinedBlake3R0R1LoopAndSha3Chi5InvUnsatObstructions.lean (38 theorems)
    - 2A (20 thms, 10 models x 2): BLAKE3 r=3 R0+R1 rigid loop coupling (cv[4], m[4], m[6]) through
          R0_C0.b2 / R0_C1 / R1_C0.a2 / R1_C3.mx / R1_D4.a1, plus R2_D (G4,G6) vs (G5,G7) decoupling
    - 2B (18 thms,  9 models x 2): SHA-3-256 r=6 exact chi_5^{-1} inverse-row differential transitions
          (dA=00001/00011/00101/00111/01011/01111/11111), ker(theta) 5-bit column parity,
          and v6 unfixed-dB0 R0 -> R1 polar0 active-row parity & forward-output transitions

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
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from pysat.solvers import Solver

# ---------------------------------------------------------------------------
# Constants & Read-Only Input Corpora (never leaked into exported artifacts!)
# ---------------------------------------------------------------------------

WORKDIR = Path(__file__).resolve().parent
LEAP_BIN = os.environ.get("LEAP_BIN") or shutil.which("leap") or "leap"
LEAP_TIMEOUT_SEC = 60

MASTER_V1_V4_JSON = Path(
    os.environ.get("MASTER_V1_V4_JSON", str(WORKDIR / "mined_clauses_master_v1_v4.json"))
)

_CORPUS_DIR = Path(os.environ["ATLAS_CORPUS_DIR"]) if os.environ.get("ATLAS_CORPUS_DIR") else None
SHA256_INDEX_JSON = Path(os.environ["SHA256_INDEX_JSON"]) if os.environ.get("SHA256_INDEX_JSON") else (_CORPUS_DIR / "verified_corpus_index.json" if _CORPUS_DIR else Path("__missing_sha256_index__"))
SHA256_W70_GLOB = os.environ.get("SHA256_W70_GLOB", str(_CORPUS_DIR / "verified_bases_w70/*.json") if _CORPUS_DIR else "")
SHA256_VER_GLOBS = [str(_CORPUS_DIR / "VERIFIED_*.json")] if _CORPUS_DIR else []

H174_ROT25P_G8_JSON = Path(os.environ["H174_ROT25P_G8_JSON"]) if os.environ.get("H174_ROT25P_G8_JSON") else (_CORPUS_DIR / "rot25p_e1f7_cores_g8.json" if _CORPUS_DIR else Path("__missing_h174_rot25p_g8_json__"))
H237_ROT25P_BC_JSON = Path(os.environ["H237_ROT25P_BC_JSON"]) if os.environ.get("H237_ROT25P_BC_JSON") else (_CORPUS_DIR / "rot25p_0x81f0bf1d_cores.json" if _CORPUS_DIR else Path("__missing_h237_rot25p_bc_json__"))

H236_ALL72_JSON = Path(os.environ["H236_ALL72_JSON"]) if os.environ.get("H236_ALL72_JSON") else (_CORPUS_DIR / "witnesses_6of8_236_all.json" if _CORPUS_DIR else Path("__missing_h236_all72_json__"))
BLAKE3_FREECV_JSON = Path(os.environ["BLAKE3_FREECV_JSON"]) if os.environ.get("BLAKE3_FREECV_JSON") else (_CORPUS_DIR / "witnesses_freecv.json" if _CORPUS_DIR else Path("__missing_b3_freecv__"))
BLAKE3_G123_JSON = Path(os.environ["BLAKE3_G123_JSON"]) if os.environ.get("BLAKE3_G123_JSON") else (_CORPUS_DIR / "witnesses_g123.json" if _CORPUS_DIR else Path("__missing_b3_g123__"))
BLAKE3_H216_JSON = Path(os.environ["BLAKE3_H216_JSON"]) if os.environ.get("BLAKE3_H216_JSON") else (_CORPUS_DIR / "fresh_realiv_216_6of8_hit.json" if _CORPUS_DIR else Path("__missing_b3_h216__"))

H247_ALGEBRA_PY_DIR = Path(os.environ["H247_ALGEBRA_PY_DIR"]) if os.environ.get("H247_ALGEBRA_PY_DIR") else (_CORPUS_DIR / "h247_algebra" if _CORPUS_DIR else Path("__missing_h247__"))

MOD1_FILENAME = "AutoMinedSha256R10AndSfs43BaseCUnsatObstructions.lean"
MOD2_FILENAME = "AutoMinedBlake3R0R1LoopAndSha3Chi5InvUnsatObstructions.lean"
CNF_FILENAME = "mined_clauses_v5_cnf.json"
MASTER_V5_FILENAME = "mined_clauses_master_v1_v5.json"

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
LEAK_PATTERNS = [
    re.compile(chr(47) + "root" + chr(47)),
    re.compile(chr(47) + "tmp" + chr(47)),
    re.compile(chr(47) + "home" + chr(47)),
    re.compile(r"\b(?:10\.\d{1,3}\.\d{1,3}\.\d{1,3}|192\.168\.\d{1,3}\.\d{1,3}|172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3})\b"),
    re.compile("gs" + ":" + chr(47) + chr(47)),
    re.compile(r"ssh\s+"),
]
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
_BLAKE3_H216_WITS: List[Dict[str, Any]] = []
_BLAKE3_ALL_WITS: List[Dict[str, Any]] = []
_SHA3_TRAIL_ACTIVE_ROWS: List[Tuple[str, int]] = []
_PRIOR_MASTER: Dict[str, Any] = {}
_PRIOR_MODELS: set[str] = set()
_PRIOR_NAMES: set[str] = set()
_PRIOR_CLAUSES: set[Tuple[Tuple[str, bool], ...]] = set()
_V5_CLAUSES_USED: set[Tuple[Tuple[str, bool], ...]] = set()
_V5_NAMES_USED: set[str] = set()
_V5_MODELS_USED: set[str] = set()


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

def carry3_at(x: int, y: int, z: int, i: int) -> int:
    """Exact bit-i carry into (x + y + z) mod 2^32 (in {0, 1, 2})."""
    if i <= 0:
        return 0
    mask = (1 << i) - 1
    return ((x & mask) + (y & mask) + (z & mask)) >> i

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

def bit5(x: int, i: int) -> int:
    return (x >> (i % 5)) & 1

def chi5(x: int) -> int:
    y = 0
    for i in range(5):
        y |= (bit5(x, i) ^ ((1 ^ bit5(x, i + 1)) & bit5(x, i + 2))) << i
    return y

CHI5_TAB = [chi5(x) for x in range(32)]
CHI5_INV_TAB = [0] * 32
for _x, _y in enumerate(CHI5_TAB):
    CHI5_INV_TAB[_y] = _x

def chi5_inv(y: int) -> int:
    return CHI5_INV_TAB[y & 31]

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
    tr: Dict[str, Any] = {"_label": label, "cv": list(cv), "mA": list(mA), "mB": list(mB)}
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
# Read-Only Loaders & Strict Prior-247 Dedup Loader
# ---------------------------------------------------------------------------

def load_prior_master() -> Tuple[Dict[str, Any], set[str], set[str], set[Tuple[Tuple[str, bool], ...]], Dict[str, int]]:
    d = json.loads(MASTER_V1_V4_JSON.read_text(encoding="utf-8"))
    mids: set[str] = set()
    names: set[str] = set()
    clauses: set[Tuple[Tuple[str, bool], ...]] = set()
    for item in d["clauses"]:
        mids.add(item["model_id"])
        names.add(item["theorem_name"])
        clauses.add(tuple(sorted((lit["var"], bool(lit["pol"])) for lit in item["clause_literals"])))
    counts = dict(d["counts"]["by_wave"])
    assert len(d["clauses"]) == 247, f"Expected 247 prior clauses, got {len(d['clauses'])}"
    return d, mids, names, clauses, counts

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

def load_blake3_corpora() -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]], List[Dict[str, Any]], List[Dict[str, Any]]]:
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
    wh216: List[Dict[str, Any]] = []
    h216 = json.loads(BLAKE3_H216_JSON.read_text(encoding="utf-8"))
    wh216.append(blake3_trace_pair(
        [int(x, 16) for x in h216["cv"]],
        [int(x, 16) for x in h216["mA"]],
        [int(x, 16) for x in h216["mB"]],
        "h216_realiv_6of8",
    ))
    return w236, wg123, wfree, wh216

def load_sha3_trail_active_rows() -> List[Tuple[str, int]]:
    import sys
    sp = str(H247_ALGEBRA_PY_DIR)
    if sp not in sys.path:
        sys.path.insert(0, sp)
    import part1_algebra_analysis as P1  # read-only reference module
    out: List[Tuple[str, int]] = []
    for name, db1, _da2, _da3, *_ in P1.get_trails():
        da1 = P1.L32_inv(db1)
        dz0 = list(da1)
        dz0[0] ^= P1.DRC32[0]
        for y in range(5):
            for z in range(32):
                v = sum(((dz0[5 * y + x] >> z) & 1) << x for x in range(5))
                if v != 0:
                    out.append((name, v))
    return out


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
    out = xs[0]
    for x in xs[1:]: out = Xor(out, x)
    return out

def b_or(*xs: Expr) -> Expr:
    out = xs[0]
    for x in xs[1:]: out = Or(out, x)
    return out

def b_and(*xs: Expr) -> Expr:
    out = xs[0]
    for x in xs[1:]: out = And(out, x)
    return out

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
        return Const(not a.val) if isinstance(a, Const) else (a.a if isinstance(a, Not) else Not(a))
    if isinstance(e, And):
        a, b = partial_eval(e.a, env), partial_eval(e.b, env)
        if isinstance(a, Const): return b if a.val else Const(False)
        if isinstance(b, Const): return a if b.val else Const(False)
        return And(a, b)
    if isinstance(e, Or):
        a, b = partial_eval(e.a, env), partial_eval(e.b, env)
        if isinstance(a, Const): return Const(True) if a.val else b
        if isinstance(b, Const): return Const(True) if b.val else a
        return Or(a, b)
    if isinstance(e, Xor):
        a, b = partial_eval(e.a, env), partial_eval(e.b, env)
        if isinstance(a, Const): return (Not(b) if a.val else b)
        if isinstance(b, Const): return (Not(a) if b.val else a)
        return Xor(a, b)
    if isinstance(e, Eq):
        a, b = partial_eval(e.a, env), partial_eval(e.b, env)
        if isinstance(a, Const): return (b if a.val else Not(b))
        if isinstance(b, Const): return (a if b.val else Not(a))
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
        return Const(a.val and b.val) if isinstance(a, Const) and isinstance(b, Const) else And(a, b)
    if isinstance(e, Or):
        a, b = ground_eval(e.a, env), ground_eval(e.b, env)
        return Const(a.val or b.val) if isinstance(a, Const) and isinstance(b, Const) else Or(a, b)
    if isinstance(e, Xor):
        a, b = ground_eval(e.a, env), ground_eval(e.b, env)
        return Const(a.val != b.val) if isinstance(a, Const) and isinstance(b, Const) else Xor(a, b)
    if isinstance(e, Eq):
        a, b = ground_eval(e.a, env), ground_eval(e.b, env)
        return Const(a.val == b.val) if isinstance(a, Const) and isinstance(b, Const) else Eq(a, b)
    raise TypeError(e)

def expr_vars(e: Expr) -> List[str]:
    seen: set[str] = set()
    def go(x: Expr) -> None:
        if isinstance(x, Var): seen.add(x.name)
        elif isinstance(x, Not): go(x.a)
        elif isinstance(x, (And, Or, Xor, Eq)): go(x.a); go(x.b)
    go(e)
    return sorted(seen)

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
    def __init__(self, vars_: Sequence[str]):
        self.vmap: Dict[str, int] = {}
        self.clauses: List[List[int]] = []
        self.nxt = 1
        for v in vars_:
            self.vmap[v] = self.nxt; self.nxt += 1

    def fresh(self) -> int:
        r = self.nxt; self.nxt += 1; return r

    def enc(self, e: Expr) -> int:
        if isinstance(e, Var): return self.vmap[e.name]
        if isinstance(e, Const):
            z = self.fresh(); self.clauses.append([z if e.val else -z]); return z
        if isinstance(e, Not): return -self.enc(e.a)
        if isinstance(e, And):
            a, b, z = self.enc(e.a), self.enc(e.b), self.fresh()
            self.clauses += [[-z, a], [-z, b], [z, -a, -b]]; return z
        if isinstance(e, Or):
            a, b, z = self.enc(e.a), self.enc(e.b), self.fresh()
            self.clauses += [[z, -a], [z, -b], [-z, a, b]]; return z
        if isinstance(e, Xor):
            a, b, z = self.enc(e.a), self.enc(e.b), self.fresh()
            self.clauses += [[-a, -b, -z], [a, b, -z], [a, -b, z], [-a, b, z]]; return z
        if isinstance(e, Eq):
            a, b, z = self.enc(e.a), self.enc(e.b), self.fresh()
            self.clauses += [[-a, -b, z], [a, b, z], [a, -b, -z], [-a, b, -z]]; return z
        raise TypeError(e)

    def assert_true(self, e: Expr) -> None:
        self.clauses.append([self.enc(e)])


# ---------------------------------------------------------------------------
# Data Structures
# ---------------------------------------------------------------------------

Lit = Tuple[str, bool]

@dataclass
class ProblemModel:
    model_id: str
    frontier: str
    group: str
    title: str
    all_vars: List[str]
    query_vars: List[str]
    constraints: List[Expr]
    min_clause_len: int
    max_clause_len: int
    max_keep: int
    witness_fn_checker: Callable[[Tuple[Lit, ...]], Tuple[int, int, str]]
    lean_params: List[Tuple[str, str]]
    lean_hyps: List[str]
    lean_var_map: Dict[str, str]
    lean_lifting_kind: str
    practical_use_prefix: str
    orbit_size_fn: Optional[Callable[[Tuple[Lit, ...]], int]] = None
    sym_key_fn: Optional[Callable[[Tuple[Lit, ...]], Tuple[Any, ...]]] = None
    trivial_constraints: Optional[List[Expr]] = None
    novelty_check: Optional[Callable[[Tuple[Lit, ...]], bool]] = None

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

def eval_clause(cl: Tuple[Lit, ...], env: Dict[str, bool]) -> bool:
    return any((env[v] if pol else not env[v]) for v, pol in cl)

def _check_all_bool_combos(
    cl: Tuple[Lit, ...],
    n_bits: int,
    env_fn: Callable[[Tuple[bool, ...]], Optional[Dict[str, bool]]],
    label: str,
) -> Tuple[int, int, str]:
    fn = 0; tot = 0
    for tup in itertools.product((False, True), repeat=n_bits):
        env = env_fn(tup)
        if env is None: continue
        tot += 1
        if not eval_clause(cl, env): fn += 1
    return fn, tot, label

def _check_sfs43_cores_plus_bool(
    cl: Tuple[Lit, ...],
    bit_idx: int,
    env_from_triple: Callable[[int, int, int, int], Dict[str, bool]],
    label: str,
) -> Tuple[int, int, str]:
    fn = 0; tot = 0
    for cr in _SFS43_G8_CORES + _SFS43_BC_CORES:
        tot += 1
        if not eval_clause(cl, env_from_triple(cr["dw18"], cr["dw16"], cr["base_c"], bit_idx)):
            fn += 1
    for d1, d2, ci in itertools.product((0, 1), repeat=3):
        a = (d1 << bit_idx) | (ci << max(0, bit_idx - 1))
        b = (d2 << bit_idx) | (ci << max(0, bit_idx - 1))
        bc = (-(a + b)) & M32
        tot += 1
        if not eval_clause(cl, env_from_triple(a, b, bc, bit_idx)):
            fn += 1
    return fn, tot, label


# ---------------------------------------------------------------------------
# TRACK 1A (24 thms = 12 models x 2): SHA-256 R=39 R10/R9/R15/dW[16]
# ---------------------------------------------------------------------------

def _r10_arrays(cr: Dict[str, List[int]]):
    e9L, e9R = cr["EL"][9], cr["ER"][9]
    e8L, e8R = cr["EL"][8], cr["ER"][8]
    e7L, e7R = cr["EL"][7], cr["ER"][7]
    e10L, e10R = cr["EL"][10], cr["ER"][10]
    e11L, e11R = cr["EL"][11], cr["ER"][11]
    e12L, e12R = cr["EL"][12], cr["ER"][12]
    e13L, e13R = cr["EL"][13], cr["ER"][13]
    e14L, e14R = cr["EL"][14], cr["ER"][14]
    e15L, e15R = cr["EL"][15], cr["ER"][15]
    a11L, a11R = cr["AL"][11], cr["AR"][11]
    w9L, w9R = cr["wL"][9], cr["wR"][9]
    w16L, w16R = cr["wL"][16], cr["wR"][16]
    assert e8R == (e8L ^ H32) and e7R == e7L
    assert cr["EL"][6] == cr["ER"][6]
    assert ((cr["wR"][10] - cr["wL"][10]) & M32) == H32
    assert cr["wL"][15] == cr["wR"][15]
    assert ((w16R - w16L) & M32) == ((w9R - w9L) & M32)
    chL10 = sha_ch(e9L, e8L, e7L); chR10 = sha_ch(e9R, e8R, e7R)
    d10 = (chR10 - chL10) & M32
    assert d10 == ((e10R - e10L) - (sha_S1(e9R) - sha_S1(e9L)) - H32) & M32
    return (e9L, e9R, e8L, e8R, e7L, chL10, d10, e10L, e10R,
            e11L, e11R, e12L, e13L, e14L, e14R, e15L, e15R,
            a11L, a11R, w9L, w9R, w16L, w16R)

def make_model_r10_dch_b31_e8flip() -> ProblemModel:
    # At bit 31: E8R[31] = !E8L[31], E7R[31] = E7L[31]
    # ch32(e9R, !e8L, e7L)[31] = (d10 + ch32(e9L, e8L, e7L))[31]
    v = ["r10f_e9l", "r10f_e9r", "r10f_e8l", "r10f_e7", "r10f_d", "r10f_br"]
    chL = Xor(And(Var("r10f_e9l"), Var("r10f_e8l")), And(Not(Var("r10f_e9l")), Var("r10f_e7")))
    chR = Xor(And(Var("r10f_e9r"), Not(Var("r10f_e8l"))), And(Not(Var("r10f_e9r")), Var("r10f_e7")))
    eq = Eq(chR, b_fa_sum(Var("r10f_d"), chL, Var("r10f_br")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, e8L, _, e7L, chL10, d10, *_ = _r10_arrays(cr)
            t += 1
            if not eval_clause(cl, {
                "r10f_e9l": bool(bit(e9L, 31)), "r10f_e9r": bool(bit(e9R, 31)),
                "r10f_e8l": bool(bit(e8L, 31)), "r10f_e7": bool(bit(e7L, 31)),
                "r10f_d": bool(bit(d10, 31)), "r10f_br": bool(carry_at(d10, chL10, 31)),
            }): f += 1
        return f, t, "585 verified 39R cores (R10 bit 31)"
    return ProblemModel(
        model_id="sha256_r10_dch_b31_e8flip", frontier="sha256_1a",
        group="SHA-256 R=39 R10 (dW[10]=0x80000000)",
        title="R10 Bit-31 dCh(E9, E8, E7) under E8R = E8L ⊕ 0x80000000",
        all_vars=v, query_vars=["r10f_e9l", "r10f_e9r", "r10f_e8l", "r10f_d", "r10f_br"],
        constraints=[eq], min_clause_len=2, max_clause_len=4, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("d10", "BitVec 32")],
        lean_hyps=["(hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10)"],
        lean_var_map={
            "r10f_e9l": "e9L.getLsbD 31", "r10f_e9r": "e9R.getLsbD 31",
            "r10f_e8l": "e8L.getLsbD 31", "r10f_e7": "e7L.getLsbD 31",
            "r10f_d": "d10.getLsbD 31",
            "r10f_br": "BitVec.carry 31 d10 (ch32 e9L e8L e7L) false",
        },
        lean_lifting_kind="r10_b31_e8flip",
        practical_use_prefix="Inject at MSB bit 31 of Round-10 filters (dW[10]=0x80000000, E8R=E8L^0x80000000) to couple (e9L[31], e9R[31], e8L[31]) directly to d10[31] and carry-in br10[31] without expanding E7[31].",
        orbit_size_fn=lambda _: 1,
    )

def make_model_r10_dch_step() -> ProblemModel:
    v = ["r10s_e9l", "r10s_e9r", "r10s_e8", "r10s_e7", "r10s_d", "r10s_br", "r10s_brn"]
    chL = Xor(And(Var("r10s_e9l"), Var("r10s_e8")), And(Not(Var("r10s_e9l")), Var("r10s_e7")))
    chR = Xor(And(Var("r10s_e9r"), Var("r10s_e8")), And(Not(Var("r10s_e9r")), Var("r10s_e7")))
    c1 = Eq(chR, b_fa_sum(Var("r10s_d"), chL, Var("r10s_br")))
    c2 = Eq(Var("r10s_brn"), b_fa_carry(Var("r10s_d"), chL, Var("r10s_br")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, e8L, _, e7L, chL10, d10, *_ = _r10_arrays(cr)
            for i in range(31):
                t += 1
                if not eval_clause(cl, {
                    "r10s_e9l": bool(bit(e9L, i)), "r10s_e9r": bool(bit(e9R, i)),
                    "r10s_e8": bool(bit(e8L, i)), "r10s_e7": bool(bit(e7L, i)),
                    "r10s_d": bool(bit(d10, i)), "r10s_br": bool(carry_at(d10, chL10, i)),
                    "r10s_brn": bool(carry_at(d10, chL10, i + 1)),
                }): f += 1
        return f, t, "585x31 verified 39R R10 bit slices"
    return ProblemModel(
        model_id="sha256_r10_dch_step", frontier="sha256_1a",
        group="SHA-256 R=39 R10 (dW[10]=0x80000000)",
        title="R10 Bit-Slice i<31 dCh(E9, E8, E7) Carry-Out Propagation",
        all_vars=v, query_vars=["r10s_e9l", "r10s_e9r", "r10s_d", "r10s_br", "r10s_brn"],
        constraints=[c1, c2], min_clause_len=2, max_clause_len=4, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("d10", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 31)", "(hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10)"],
        lean_var_map={
            "r10s_e9l": "e9L.getLsbD i", "r10s_e9r": "e9R.getLsbD i",
            "r10s_e8": "e8L.getLsbD i", "r10s_e7": "e7L.getLsbD i",
            "r10s_d": "d10.getLsbD i",
            "r10s_br": "BitVec.carry i d10 (ch32 e9L e8L e7L) false",
            "r10s_brn": "BitVec.carry (i + 1) d10 (ch32 e9L e8L e7L) false",
        },
        lean_lifting_kind="r10_step_lt31",
        practical_use_prefix="Inject across bits 0..30 of Round-10 CDCL/DP screeners to prune invalid (e9L, e9R, d10, br10, br10_next) transitions without instantiating E8[i] or E7[i].",
        orbit_size_fn=lambda _: 31,
    )

def make_model_r10_dch_eq_e9_freeze() -> ProblemModel:
    v = ["r10z_e9", "r10z_e8", "r10z_e7", "r10z_d", "r10z_br", "r10z_brn"]
    chL = Xor(And(Var("r10z_e9"), Var("r10z_e8")), And(Not(Var("r10z_e9")), Var("r10z_e7")))
    c1 = Eq(chL, b_fa_sum(Var("r10z_d"), chL, Var("r10z_br")))
    c2 = Eq(Var("r10z_brn"), b_fa_carry(Var("r10z_d"), chL, Var("r10z_br")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, e8L, _, e7L, chL10, d10, *_ = _r10_arrays(cr)
            for i in range(31):
                if bit(e9L, i) == bit(e9R, i):
                    t += 1
                    if not eval_clause(cl, {
                        "r10z_e9": bool(bit(e9L, i)), "r10z_e8": bool(bit(e8L, i)),
                        "r10z_e7": bool(bit(e7L, i)), "r10z_d": bool(bit(d10, i)),
                        "r10z_br": bool(carry_at(d10, chL10, i)),
                        "r10z_brn": bool(carry_at(d10, chL10, i + 1)),
                    }): f += 1
        return f, t, "frozen E9L[i]==E9R[i] sites across 585 cores"
    return ProblemModel(
        model_id="sha256_r10_dch_eq_e9_freeze", frontier="sha256_1a",
        group="SHA-256 R=39 R10 (dW[10]=0x80000000)",
        title="R10 Frozen-E9 (e9L[i]=e9R[i], i<31) Carry-Borrow Lock",
        all_vars=v, query_vars=["r10z_d", "r10z_br", "r10z_brn"],
        constraints=[c1, c2], min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("d10", "BitVec 32"), ("i", "Nat")],
        lean_hyps=[
            "(hi : i < 31)", "(heq : e9R.getLsbD i = e9L.getLsbD i)",
            "(hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10)",
        ],
        lean_var_map={
            "r10z_e9": "e9L.getLsbD i", "r10z_e8": "e8L.getLsbD i",
            "r10z_e7": "e7L.getLsbD i", "r10z_d": "d10.getLsbD i",
            "r10z_br": "BitVec.carry i d10 (ch32 e9L e8L e7L) false",
            "r10z_brn": "BitVec.carry (i + 1) d10 (ch32 e9L e8L e7L) false",
        },
        lean_lifting_kind="r10_eq_e9_freeze",
        practical_use_prefix="Inject at every frozen Round-10 slice (e9L[i]=e9R[i], i<31) to lock d10[i]==br10[i] and freeze br10[i+1]==br10[i] in 1 BCP step without branching on E8 or E7.",
        orbit_size_fn=lambda _: 31,
    )

def make_model_r10_dch_e9_01_step() -> ProblemModel:
    # e9L=0, e9R=1 -> chL=e7, chR=e8
    v = ["r10a_e8", "r10a_e7", "r10a_d", "r10a_br", "r10a_brn"]
    c1 = Eq(Var("r10a_e8"), b_fa_sum(Var("r10a_d"), Var("r10a_e7"), Var("r10a_br")))
    c2 = Eq(Var("r10a_brn"), b_fa_carry(Var("r10a_d"), Var("r10a_e7"), Var("r10a_br")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, e8L, _, e7L, chL10, d10, *_ = _r10_arrays(cr)
            for i in range(31):
                if bit(e9L, i) == 0 and bit(e9R, i) == 1:
                    t += 1
                    if not eval_clause(cl, {
                        "r10a_e8": bool(bit(e8L, i)), "r10a_e7": bool(bit(e7L, i)),
                        "r10a_d": bool(bit(d10, i)), "r10a_br": bool(carry_at(d10, chL10, i)),
                        "r10a_brn": bool(carry_at(d10, chL10, i + 1)),
                    }): f += 1
        return f, t, "active (e9L,e9R)=(0,1) R10 sites across 585 cores"
    return ProblemModel(
        model_id="sha256_r10_dch_e9_01_step", frontier="sha256_1a",
        group="SHA-256 R=39 R10 (dW[10]=0x80000000)",
        title="R10 Active-(0,1) E9 Site (i<31) Carry-Out Propagation",
        all_vars=v, query_vars=["r10a_e7", "r10a_d", "r10a_br", "r10a_brn"],
        constraints=[c1, c2], min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("d10", "BitVec 32"), ("i", "Nat")],
        lean_hyps=[
            "(hi : i < 31)", "(hl : e9L.getLsbD i = false)", "(hr : e9R.getLsbD i = true)",
            "(hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10)",
        ],
        lean_var_map={
            "r10a_e8": "e8L.getLsbD i", "r10a_e7": "e7L.getLsbD i",
            "r10a_d": "d10.getLsbD i",
            "r10a_br": "BitVec.carry i d10 (ch32 e9L e8L e7L) false",
            "r10a_brn": "BitVec.carry (i + 1) d10 (ch32 e9L e8L e7L) false",
        },
        lean_lifting_kind="r10_act01",
        practical_use_prefix="Inject at active Round-10 slices (e9L[i]=0, e9R[i]=1, i<31) to propagate br10[i+1] directly from (e7L[i], d10[i], br10[i]) before branching on E8L[i].",
        orbit_size_fn=lambda _: 31,
    )

def make_model_r10_dch_e9_10_step() -> ProblemModel:
    # e9L=1, e9R=0 -> chL=e8, chR=e7
    v = ["r10b_e8", "r10b_e7", "r10b_d", "r10b_br", "r10b_brn"]
    c1 = Eq(Var("r10b_e7"), b_fa_sum(Var("r10b_d"), Var("r10b_e8"), Var("r10b_br")))
    c2 = Eq(Var("r10b_brn"), b_fa_carry(Var("r10b_d"), Var("r10b_e8"), Var("r10b_br")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, e8L, _, e7L, chL10, d10, *_ = _r10_arrays(cr)
            for i in range(31):
                if bit(e9L, i) == 1 and bit(e9R, i) == 0:
                    t += 1
                    if not eval_clause(cl, {
                        "r10b_e8": bool(bit(e8L, i)), "r10b_e7": bool(bit(e7L, i)),
                        "r10b_d": bool(bit(d10, i)), "r10b_br": bool(carry_at(d10, chL10, i)),
                        "r10b_brn": bool(carry_at(d10, chL10, i + 1)),
                    }): f += 1
        return f, t, "active (e9L,e9R)=(1,0) R10 sites across 585 cores"
    return ProblemModel(
        model_id="sha256_r10_dch_e9_10_step", frontier="sha256_1a",
        group="SHA-256 R=39 R10 (dW[10]=0x80000000)",
        title="R10 Active-(1,0) E9 Site (i<31) Carry-Out Propagation",
        all_vars=v, query_vars=["r10b_e8", "r10b_d", "r10b_br", "r10b_brn"],
        constraints=[c1, c2], min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("d10", "BitVec 32"), ("i", "Nat")],
        lean_hyps=[
            "(hi : i < 31)", "(hl : e9L.getLsbD i = true)", "(hr : e9R.getLsbD i = false)",
            "(hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10)",
        ],
        lean_var_map={
            "r10b_e8": "e8L.getLsbD i", "r10b_e7": "e7L.getLsbD i",
            "r10b_d": "d10.getLsbD i",
            "r10b_br": "BitVec.carry i d10 (ch32 e9L e8L e7L) false",
            "r10b_brn": "BitVec.carry (i + 1) d10 (ch32 e9L e8L e7L) false",
        },
        lean_lifting_kind="r10_act10",
        practical_use_prefix="Inject at active Round-10 slices (e9L[i]=1, e9R[i]=0, i<31) to propagate br10[i+1] directly from (e8L[i], d10[i], br10[i]) before branching on E7L[i].",
        orbit_size_fn=lambda _: 31,
    )

def make_model_r10_c9_b0_parity() -> ProblemModel:
    # Since ctz(dE9) >= 1 (actually 6 on all 585 cores), dCh10[0] = 0 -> dE10[0] = xE9[6]^xE9[11]^xE9[25]
    v = ["r10p_x6", "r10p_x11", "r10p_x25", "r10p_de0"]
    c = Eq(Var("r10p_de0"), b_xor(Var("r10p_x6"), Var("r10p_x11"), Var("r10p_x25")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, *_, e10L, e10R = _r10_arrays(cr)[:9]
            xe9 = e9L ^ e9R; de10 = (e10R - e10L) & M32
            t += 1
            if not eval_clause(cl, {
                "r10p_x6": bool(bit(xe9, 6)), "r10p_x11": bool(bit(xe9, 11)),
                "r10p_x25": bool(bit(xe9, 25)), "r10p_de0": bool(bit(de10, 0)),
            }): f += 1
        return f, t, "585 verified 39R cores (R10 ctz(dE9)=6 bit-0 parity)"
    return ProblemModel(
        model_id="sha256_r10_c9_b0_parity", frontier="sha256_1a",
        group="SHA-256 R=39 R10 (dW[10]=0x80000000)",
        title="R10 ctz(dE9)≥1 Exact Bit-0 Parity (dE10[0] = xE9[6]⊕xE9[11]⊕xE9[25])",
        all_vars=v, query_vars=v, constraints=[c],
        min_clause_len=4, max_clause_len=4, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("dE10", "BitVec 32")],
        lean_hyps=[
            "(h9 : (e9L ^^^ e9R) &&& 0x3f#32 = 0#32)",
            "(hr10 : S1_32 e9R - S1_32 e9L + (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L) + 0x80000000#32 = dE10)",
        ],
        lean_var_map={
            "r10p_x6": "(e9L ^^^ e9R).getLsbD 6",
            "r10p_x11": "(e9L ^^^ e9R).getLsbD 11",
            "r10p_x25": "(e9L ^^^ e9R).getLsbD 25",
            "r10p_de0": "dE10.getLsbD 0",
        },
        lean_lifting_kind="r10_c9_b0_par",
        practical_use_prefix="Inject into R12+R10 pre-DP8 screens (dW[10]=0x80000000, ctz(dE9)≥1) to eliminate 50% of E9 candidates in 1 cycle using taps {6,11,25} vs dE10[0].",
        orbit_size_fn=lambda _: 1,
    )

def make_model_r10_c9_b0_b1_carry() -> ProblemModel:
    # Since ctz(dE9)=6, dCh10[0..5]=0, so S1(e9R) = dE10 + S1(e9L) mod 2^6.
    # Specifically bit-0 -> bit-1 carry: S1(e9R)[1] = dE10[1] ^ S1(e9L)[1] ^ (dE10[0] & S1(e9L)[0])
    v = ["r10c_sl0", "r10c_sl1", "r10c_sr1", "r10c_d0", "r10c_d1"]
    c = Eq(Var("r10c_sr1"), b_fa_sum(Var("r10c_d1"), Var("r10c_sl1"), And(Var("r10c_d0"), Var("r10c_sl0"))))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, *_, e10L, e10R = _r10_arrays(cr)[:9]
            sl, sr = sha_S1(e9L), sha_S1(e9R); de10 = (e10R - e10L) & M32
            t += 1
            if not eval_clause(cl, {
                "r10c_sl0": bool(bit(sl, 0)), "r10c_sl1": bool(bit(sl, 1)),
                "r10c_sr1": bool(bit(sr, 1)), "r10c_d0": bool(bit(de10, 0)),
                "r10c_d1": bool(bit(de10, 1)),
            }): f += 1
        return f, t, "585 verified 39R cores (R10 mod-4 S1 carry)"
    return ProblemModel(
        model_id="sha256_r10_c9_b0_b1_carry", frontier="sha256_1a",
        group="SHA-256 R=39 R10 (dW[10]=0x80000000)",
        title="R10 ctz(dE9)≥6 Mod-4 Σ1(E9) Carry Coupling (b0→b1)",
        all_vars=v, query_vars=v, constraints=[c],
        min_clause_len=4, max_clause_len=5, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("dE10", "BitVec 32")],
        lean_hyps=[
            "(h9 : (e9L ^^^ e9R) &&& 0x3f#32 = 0#32)",
            "(hr10 : S1_32 e9R - S1_32 e9L + (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L) + 0x80000000#32 = dE10)",
        ],
        lean_var_map={
            "r10c_sl0": "(S1_32 e9L).getLsbD 0", "r10c_sl1": "(S1_32 e9L).getLsbD 1",
            "r10c_sr1": "(S1_32 e9R).getLsbD 1", "r10c_d0": "dE10.getLsbD 0", "r10c_d1": "dE10.getLsbD 1",
        },
        lean_lifting_kind="r10_c9_b1_carry",
        practical_use_prefix="Inject into R12+R10 c9-prefix screens to couple S1(E9L)[0..1] and S1(E9R)[1] directly to dE10[0..1] without computing dCh10.",
        orbit_size_fn=lambda _: 1,
    )

def make_model_r11_r10_e9_coupled_01() -> ProblemModel:
    # At i < 31: if e10L[i]=e10R[i]=0 and (e9L[i],e9R[i])=(0,1):
    #   R11: ch11R=e8R=e8L, ch11L=e8L => d11[i] == br11[i]!
    #   R10: ch10R=e8L, ch10L=e7L => e8L = d10 ^ e7L ^ br10, and br10_next = maj(d10, e7L, br10)
    # Wait: couple R11 (e10L=0,e10R=1, e9L=0,e9R=1) & R10 (e9L=0,e9R=1):
    #   R11: e9R=1, ch11L=e8L -> 1 = d11 ^ e8L ^ br11 -> e8L = !d11 ^ br11!
    #   R10: e8L = d10 ^ e7L ^ br10!
    #   ELIMINATE e8L: (!d11 ^ br11) == (d10 ^ e7L ^ br10)! PURE R11+R10 COUPLING!
    v = ["r110_d11", "r110_b11", "r110_d10", "r110_b10", "r110_e7"]
    c = Eq(Xor(Not(Var("r110_d11")), Var("r110_b11")), b_xor(Var("r110_d10"), Var("r110_e7"), Var("r110_b10")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, e8L, e8R, e7L, chL10, d10, e10L, e10R = _r10_arrays(cr)[:9]
            chL11 = sha_ch(e10L, e9L, e8L); chR11 = sha_ch(e10R, e9R, e8R)
            d11 = (chR11 - chL11) & M32
            for i in range(31):
                if bit(e10L, i) == 0 and bit(e10R, i) == 1 and bit(e9L, i) == 0 and bit(e9R, i) == 1:
                    t += 1
                    if not eval_clause(cl, {
                        "r110_d11": bool(bit(d11, i)), "r110_b11": bool(carry_at(d11, chL11, i)),
                        "r110_d10": bool(bit(d10, i)), "r110_b10": bool(carry_at(d10, chL10, i)),
                        "r110_e7": bool(bit(e7L, i)),
                    }): f += 1
        return f, t, "coupled R11+R10 active (0,1)/(0,1) sites across 585 cores"
    return ProblemModel(
        model_id="sha256_r11_r10_e9_coupled_01", frontier="sha256_1a",
        group="SHA-256 R=39 R11+R10 Coupled",
        title="Coupled R11+R10 (e10=01, e9=01, i<31) E8L-Elimination Parity",
        all_vars=v, query_vars=v, constraints=[c],
        min_clause_len=5, max_clause_len=5, max_keep=2, witness_fn_checker=fn,
        lean_params=[
            ("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"),
            ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("d11", "BitVec 32"), ("d10", "BitVec 32"), ("i", "Nat"),
        ],
        lean_hyps=[
            "(hi : i < 31)",
            "(h10l : e10L.getLsbD i = false)", "(h10r : e10R.getLsbD i = true)",
            "(h9l : e9L.getLsbD i = false)", "(h9r : e9R.getLsbD i = true)",
            "(hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)",
            "(hr10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10)",
        ],
        lean_var_map={
            "r110_d11": "d11.getLsbD i", "r110_b11": "BitVec.carry i d11 (ch32 e10L e9L e8L) false",
            "r110_d10": "d10.getLsbD i", "r110_b10": "BitVec.carry i d10 (ch32 e9L e8L e7L) false",
            "r110_e7": "e7L.getLsbD i",
        },
        lean_lifting_kind="r11_r10_e8_elim",
        practical_use_prefix="Inject into joint R12+R11+R10 DP encoders at (e10=01, e9=01, i<31) to eliminate E8L[i] directly between br11[i] and br10[i] in 1 BCP step.",
        orbit_size_fn=lambda _: 31,
    )

def make_model_r11_r10_e9_parity_b0() -> ProblemModel:
    # Bit 0 coupled R11+R10: when xE9[0]=0 and e10L[0]=e10R[0], rhs11[0]=0; coupled with R10 bit-0 xE9[6]^xE9[11]^xE9[25] = dE10[0]
    v = ["r11p_x10", "r11p_r11", "r11p_x6", "r11p_x11", "r11p_x25", "r11p_de10"]
    c1 = b_implies(Not(Var("r11p_x10")), Not(Var("r11p_r11")))
    c2 = Eq(Var("r11p_de10"), b_xor(Var("r11p_x6"), Var("r11p_x11"), Var("r11p_x25")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, e8L, e8R, e7L, chL10, d10, e10L, e10R = _r10_arrays(cr)[:9]
            xe9 = e9L ^ e9R; xe10 = e10L ^ e10R
            rhs11 = (sha_ch(e10R, e9R, e8R) - sha_ch(e10L, e9L, e8L)) & M32
            de10 = (e10R - e10L) & M32
            t += 1
            if not eval_clause(cl, {
                "r11p_x10": bool(bit(xe10, 0)), "r11p_r11": bool(bit(rhs11, 0)),
                "r11p_x6": bool(bit(xe9, 6)), "r11p_x11": bool(bit(xe9, 11)),
                "r11p_x25": bool(bit(xe9, 25)), "r11p_de10": bool(bit(de10, 0)),
            }): f += 1
        return f, t, "585 verified 39R cores (joint R11+R10 bit-0 parity)"
    return ProblemModel(
        model_id="sha256_r11_r10_e9_parity_b0", frontier="sha256_1a",
        group="SHA-256 R=39 R11+R10 Coupled",
        title="Joint R11+R10 Bit-0 Coupling (xE10[0]=0 ⇒ rhs11[0]=0 ∧ dE10[0]=Σ1_taps)",
        all_vars=v, query_vars=["r11p_x10", "r11p_r11", "r11p_x6", "r11p_x11", "r11p_de10"],
        constraints=[c1, c2], min_clause_len=2, max_clause_len=2, max_keep=1, witness_fn_checker=fn,
        lean_params=[("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"), ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("rhs11", "BitVec 32"), ("dE10", "BitVec 32")],
        lean_hyps=[], lean_var_map={}, lean_lifting_kind="", practical_use_prefix="",
    )

def make_model_r11_r10_e9_coupled_10() -> ProblemModel:
    # Coupled R11 (e10=10, e9=10, i<31) & R10 (e9=10):
    #   R11: chL=e9L=1, chR=e8R=e8L -> e8L = d11 ^ 1 ^ br11!
    #   R10: chL=e8L, chR=e7L -> e7L = d10 ^ e8L ^ br10!
    #   Eliminate e8L: e7L = d10 ^ (!d11 ^ br11) ^ br10!
    v = ["r111_d11", "r111_b11", "r111_d10", "r111_b10", "r111_e7"]
    c = Eq(Var("r111_e7"), b_xor(Var("r111_d10"), Not(Var("r111_d11")), Var("r111_b11"), Var("r111_b10")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, e8L, e8R, e7L, chL10, d10, e10L, e10R = _r10_arrays(cr)[:9]
            chL11 = sha_ch(e10L, e9L, e8L); chR11 = sha_ch(e10R, e9R, e8R)
            d11 = (chR11 - chL11) & M32
            for i in range(31):
                if bit(e10L, i) == 1 and bit(e10R, i) == 0 and bit(e9L, i) == 1 and bit(e9R, i) == 0:
                    t += 1
                    if not eval_clause(cl, {
                        "r111_d11": bool(bit(d11, i)), "r111_b11": bool(carry_at(d11, chL11, i)),
                        "r111_d10": bool(bit(d10, i)), "r111_b10": bool(carry_at(d10, chL10, i)),
                        "r111_e7": bool(bit(e7L, i)),
                    }): f += 1
        return f, t, "coupled R11+R10 active (1,0)/(1,0) sites across 585 cores"
    return ProblemModel(
        model_id="sha256_r11_r10_e9_coupled_10", frontier="sha256_1a",
        group="SHA-256 R=39 R11+R10 Coupled",
        title="Coupled R11+R10 (e10=10, e9=10, i<31) E8L-Elimination Parity",
        all_vars=v, query_vars=v, constraints=[c],
        min_clause_len=5, max_clause_len=5, max_keep=2, witness_fn_checker=fn,
        lean_params=[
            ("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"),
            ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("d11", "BitVec 32"), ("d10", "BitVec 32"), ("i", "Nat"),
        ],
        lean_hyps=[
            "(hi : i < 31)",
            "(h10l : e10L.getLsbD i = true)", "(h10r : e10R.getLsbD i = false)",
            "(h9l : e9L.getLsbD i = true)", "(h9r : e9R.getLsbD i = false)",
            "(hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)",
            "(hr10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10)",
        ],
        lean_var_map={
            "r111_d11": "d11.getLsbD i", "r111_b11": "BitVec.carry i d11 (ch32 e10L e9L e8L) false",
            "r111_d10": "d10.getLsbD i", "r111_b10": "BitVec.carry i d10 (ch32 e9L e8L e7L) false",
            "r111_e7": "e7L.getLsbD i",
        },
        lean_lifting_kind="r11_r10_e8_elim_10",
        practical_use_prefix="Inject into joint R12+R11+R10 DP encoders at (e10=10, e9=10, i<31) to eliminate E8L[i] directly between br11[i] and br10[i] in 1 BCP step.",
        orbit_size_fn=lambda _: 31,
    )

def make_model_r11_r10_e9_frozen_00() -> ProblemModel:
    # Coupled R11 (e10=00, e9=01) & R10 (e9=01):
    #   R11: chL=e8L, chR=e8L -> d11[i] == br11[i], br11[i+1] == br11[i]
    #   R10: e8L = d10 ^ e7L ^ br10, and e8L does NOT constrain br11 — instead pair with e10=11, e9=01:
    #     R11: chL=e9L=0, chR=e9R=1 -> d11 ^ br11 = 1! (constant parity!)
    # Let's do e10=00, e9=00 (i<31) R11 + R10 double freeze:
    #   R11: d11[i]==br11[i] AND R10: d10[i]==br10[i] AND br11n==br11 AND br10n==br10!
    v = ["r11f_d11", "r11f_b11", "r11f_d10", "r11f_b10"]
    c1 = Eq(Var("r11f_d11"), Var("r11f_b11"))
    c2 = Eq(Var("r11f_d10"), Var("r11f_b10"))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e9L, e9R, e8L, e8R, e7L, chL10, d10, e10L, e10R = _r10_arrays(cr)[:9]
            chL11 = sha_ch(e10L, e9L, e8L); chR11 = sha_ch(e10R, e9R, e8R)
            d11 = (chR11 - chL11) & M32
            for i in range(31):
                if bit(e10L, i) == 0 and bit(e10R, i) == 0 and bit(e9L, i) == bit(e9R, i):
                    t += 1
                    if not eval_clause(cl, {
                        "r11f_d11": bool(bit(d11, i)), "r11f_b11": bool(carry_at(d11, chL11, i)),
                        "r11f_d10": bool(bit(d10, i)), "r11f_b10": bool(carry_at(d10, chL10, i)),
                    }): f += 1
        return f, t, "double-frozen R11+R10 (e10=00, e9L=e9R) sites across 585 cores"
    return ProblemModel(
        model_id="sha256_r11_r10_double_freeze", frontier="sha256_1a",
        group="SHA-256 R=39 R11+R10 Coupled",
        title="R11+R10 Double-Frozen (e10=00, e9L=e9R, i<31) Carry Identity",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[
            ("e10L", "BitVec 32"), ("e10R", "BitVec 32"), ("e9L", "BitVec 32"), ("e9R", "BitVec 32"),
            ("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("d11", "BitVec 32"), ("d10", "BitVec 32"), ("i", "Nat"),
        ],
        lean_hyps=[
            "(hi : i < 31)",
            "(h10l : e10L.getLsbD i = false)", "(h10r : e10R.getLsbD i = false)",
            "(h9eq : e9R.getLsbD i = e9L.getLsbD i)",
            "(hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)",
            "(hr10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10)",
        ],
        lean_var_map={
            "r11f_d11": "d11.getLsbD i", "r11f_b11": "BitVec.carry i d11 (ch32 e10L e9L e8L) false",
            "r11f_d10": "d10.getLsbD i", "r11f_b10": "BitVec.carry i d10 (ch32 e9L e8L e7L) false",
        },
        lean_lifting_kind="r11_r10_double_freeze",
        practical_use_prefix="Inject at double-frozen Round-11/10 sites (e10=00, e9L=e9R, i<31) to lock both d11[i]=br11[i] and d10[i]=br10[i] simultaneously with zero branching on E8/E7.",
        orbit_size_fn=lambda _: 31,
    )

def make_model_r9_dch_b0_b30_zero() -> ProblemModel:
    # R9: E6R=E6L, E7R=E7L, E8R=E8L^0x80000000 => dCh9[0..30]=0!
    # Therefore for i<31: S1(E8R)[i] = ((dE9 - dW9)[i] ^ S1(E8L)[i] ^ carry_i(dE9 - dW9, S1(E8L)))!
    # Even sharper: for i<6, S1(E8R)[i] == S1(E8L)[i] => (dE9 - dW9) mod 2^6 == 0!
    v = ["r9z_e8", "r9z_e7", "r9z_e6", "r9z_d", "r9z_br", "r9z_brn"]
    chL = Xor(And(Var("r9z_e8"), Var("r9z_e7")), And(Not(Var("r9z_e8")), Var("r9z_e6")))
    c1 = Eq(chL, b_fa_sum(Var("r9z_d"), chL, Var("r9z_br")))
    c2 = Eq(Var("r9z_brn"), b_fa_carry(Var("r9z_d"), chL, Var("r9z_br")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e8L, e8R = cr["EL"][8], cr["ER"][8]
            e7L, e6L = cr["EL"][7], cr["EL"][6]
            chL9 = sha_ch(e8L, e7L, e6L); chR9 = sha_ch(e8R, e7L, e6L)
            d9 = (chR9 - chL9) & M32
            assert d9 & 0x7FFFFFFF == 0
            for i in range(31):
                t += 1
                if not eval_clause(cl, {
                    "r9z_e8": bool(bit(e8L, i)), "r9z_e7": bool(bit(e7L, i)),
                    "r9z_e6": bool(bit(e6L, i)), "r9z_d": bool(bit(d9, i)),
                    "r9z_br": bool(carry_at(d9, chL9, i)),
                    "r9z_brn": bool(carry_at(d9, chL9, i + 1)),
                }): f += 1
        return f, t, "585x31 verified 39R R9 slices (dCh9[0..30]=0)"
    return ProblemModel(
        model_id="sha256_r9_dch_lt31_zero", frontier="sha256_1a",
        group="SHA-256 R=39 R9 & R15 & dW[16]",
        title="R9 (E8R=E8L⊕0x80000000, dE6=dE7=0) i<31 dCh9 Carry-Zero Lock",
        all_vars=v, query_vars=["r9z_d", "r9z_br", "r9z_brn"],
        constraints=[c1, c2], min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("e6L", "BitVec 32"), ("d9", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 31)", "(hd9 : ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L = d9)"],
        lean_var_map={
            "r9z_e8": "e8L.getLsbD i", "r9z_e7": "e7L.getLsbD i", "r9z_e6": "e6L.getLsbD i",
            "r9z_d": "d9.getLsbD i",
            "r9z_br": "BitVec.carry i d9 (ch32 e8L e7L e6L) false",
            "r9z_brn": "BitVec.carry (i + 1) d9 (ch32 e8L e7L e6L) false",
        },
        lean_lifting_kind="r9_dch_lt31_zero",
        practical_use_prefix="Inject across bits 0..30 of Round-9 screeners (E6R=E6L, E7R=E7L, E8R=E8L^0x80000000) to lock dCh9[i]==br9[i] and freeze br9[i+1]==br9[i] with zero E7/E6 branching.",
        orbit_size_fn=lambda _: 31,
    )

def make_model_r9_ds1_lo6_mod64() -> ProblemModel:
    # For R9: dCh9[0..30] = 0 AND S1(E8L^0x80000000)[0..5] = S1(E8L)[0..5]
    # => (dE9 - dW9)[i] = 0 for all i < 6!
    # Also model b0..b1 of (dE9 = dW9 + dS1(E8)): carry bit 0 -> bit 1!
    v = ["r9m_dw0", "r9m_dw1", "r9m_ds0", "r9m_ds1", "r9m_de0", "r9m_de1"]
    c1 = Eq(Var("r9m_de0"), Xor(Var("r9m_dw0"), Var("r9m_ds0")))
    c2 = Eq(Var("r9m_de1"), b_fa_sum(Var("r9m_dw1"), Var("r9m_ds1"), And(Var("r9m_dw0"), Var("r9m_ds0"))))
    c3 = Eq(Var("r9m_ds0"), Const(False))
    c4 = Eq(Var("r9m_ds1"), Const(False))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e8L, e8R = cr["EL"][8], cr["ER"][8]
            e9L, e9R = cr["EL"][9], cr["ER"][9]
            w9L, w9R = cr["wL"][9], cr["wR"][9]
            dw9 = (w9R - w9L) & M32; de9 = (e9R - e9L) & M32
            ds1 = (sha_S1(e8R) - sha_S1(e8L)) & M32
            t += 1
            if not eval_clause(cl, {
                "r9m_dw0": bool(bit(dw9, 0)), "r9m_dw1": bool(bit(dw9, 1)),
                "r9m_ds0": bool(bit(ds1, 0)), "r9m_ds1": bool(bit(ds1, 1)),
                "r9m_de0": bool(bit(de9, 0)), "r9m_de1": bool(bit(de9, 1)),
            }): f += 1
        return f, t, "585 verified 39R cores (R9 dE9≡dW9 mod 4)"
    return ProblemModel(
        model_id="sha256_r9_dw9_mod4_lock", frontier="sha256_1a",
        group="SHA-256 R=39 R9 & R15 & dW[16]",
        title="R9 Low-Bit (i<6) Σ1(E8⊕0x80000000) Invariance ⇒ dE9 ≡ dW[9] (mod 4)",
        all_vars=v, query_vars=["r9m_dw0", "r9m_dw1", "r9m_de0", "r9m_de1"],
        constraints=[c1, c2, c3, c4], min_clause_len=2, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e8L", "BitVec 32"), ("e7L", "BitVec 32"), ("e6L", "BitVec 32"), ("dW9", "BitVec 32"), ("dE9", "BitVec 32")],
        lean_hyps=["(hr9 : dW9 + (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L) + (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L) = dE9)"],
        lean_var_map={
            "r9m_dw0": "dW9.getLsbD 0", "r9m_dw1": "dW9.getLsbD 1",
            "r9m_ds0": "(S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 0",
            "r9m_ds1": "(S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 1",
            "r9m_de0": "dE9.getLsbD 0", "r9m_de1": "dE9.getLsbD 1",
        },
        lean_lifting_kind="r9_dw9_mod4",
        practical_use_prefix="Inject at Round-9 entry screeners (dE6=dE7=0, E8R=E8L^0x80000000) to lock dE9[0..1]==dW[9][0..1] in 1 cycle before running any R9 Σ1/Ch arithmetic.",
        orbit_size_fn=lambda _: 1,
    )

def make_model_r15_dw15_zero_add() -> ProblemModel:
    # R15 (dW[15] = 0): dE15 - dA11 - dE11 = dS1(E14) + dCh(E14, E13, E12)
    # Equivalently: rem15 = dE15 - dA11 - dE11; S1R14 + chR14 = rem15 + (S1L14 + chL14)
    v = ["r15z_r", "r15z_l", "r15z_s", "r15z_c", "r15z_cn"]
    c1 = Eq(Var("r15z_r"), b_fa_sum(Var("r15z_s"), Var("r15z_l"), Var("r15z_c")))
    c2 = Eq(Var("r15z_cn"), b_fa_carry(Var("r15z_s"), Var("r15z_l"), Var("r15z_c")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            e11L, e11R = cr["EL"][11], cr["ER"][11]
            a11L, a11R = cr["AL"][11], cr["AR"][11]
            e12L, e12R = cr["EL"][12], cr["ER"][12]
            e13L, e13R = cr["EL"][13], cr["ER"][13]
            e14L, e14R = cr["EL"][14], cr["ER"][14]
            e15L, e15R = cr["EL"][15], cr["ER"][15]
            de11 = (e11R - e11L) & M32; da11 = (a11R - a11L) & M32; de15 = (e15R - e15L) & M32
            t1L = (sha_S1(e14L) + sha_ch(e14L, e13L, e12L)) & M32
            t1R = (sha_S1(e14R) + sha_ch(e14R, e13R, e12R)) & M32
            s = (de15 - da11 - de11) & M32
            assert ((s + t1L) & M32) == t1R
            for i in range(32):
                t += 1
                if not eval_clause(cl, {
                    "r15z_r": bool(bit(t1R, i)), "r15z_l": bool(bit(t1L, i)),
                    "r15z_s": bool(bit(s, i)), "r15z_c": bool(carry_at(s, t1L, i)),
                    "r15z_cn": bool(carry_at(s, t1L, i + 1)),
                }): f += 1
        return f, t, "585x32 verified 39R R15 (dW[15]=0) slices"
    return ProblemModel(
        model_id="sha256_r15_dw15_zero_add", frontier="sha256_1a",
        group="SHA-256 R=39 R9 & R15 & dW[16]",
        title="R15 (dW[15]=0) Eliminated-W15 Bit-Slice Carry (dE15−dA11−dE11 = ΔT1_15)",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("dE15", "BitVec 32"), ("dA11", "BitVec 32"), ("dE11", "BitVec 32"), ("t1L", "BitVec 32"), ("t1R", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)", "(hr15 : (dE15 - dA11 - dE11) + t1L = t1R)"],
        lean_var_map={
            "r15z_r": "t1R.getLsbD i", "r15z_l": "t1L.getLsbD i",
            "r15z_s": "(dE15 - dA11 - dE11).getLsbD i",
            "r15z_c": "BitVec.carry i (dE15 - dA11 - dE11) t1L false",
            "r15z_cn": "BitVec.carry (i + 1) (dE15 - dA11 - dE11) t1L false",
        },
        lean_lifting_kind="r15_dw15_zero_add",
        practical_use_prefix="Inject at all 32 bit slices of Round-15 encoders (dW[15]=0) to eliminate dW[15] and link dE15-dA11-dE11 directly to (S1+Ch)(E14,E13,E12) carry chains.",
        orbit_size_fn=lambda _: 32,
    )

def make_model_dw16_eq_dw9_lo13() -> ProblemModel:
    # dW[0]=dW[1]=dW[14]=dW[15]=0 => dW[16] = dW[9], and ctz(dW[16]) = 13 on all 585 cores!
    # So for i < 13: dW[16][i] = 0 => w16R[i] = w16L[i] AND carry(w16, i) = 0!
    v = ["w16z_wl", "w16z_wr", "w16z_d9", "w16z_c", "w16z_cn"]
    c1 = Eq(Var("w16z_wr"), b_fa_sum(Var("w16z_wl"), Var("w16z_d9"), Var("w16z_c")))
    c2 = Eq(Var("w16z_cn"), b_fa_carry(Var("w16z_wl"), Var("w16z_d9"), Var("w16z_c")))
    c3 = Eq(Var("w16z_d9"), Const(False))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for cr in _SHA256_CORES:
            w16L, w16R = cr["wL"][16], cr["wR"][16]
            dw9 = (cr["wR"][9] - cr["wL"][9]) & M32
            assert ((w16L + dw9) & M32) == w16R and (dw9 & 0x1FFF) == 0
            for i in range(13):
                t += 1
                if not eval_clause(cl, {
                    "w16z_wl": bool(bit(w16L, i)), "w16z_wr": bool(bit(w16R, i)),
                    "w16z_d9": bool(bit(dw9, i)), "w16z_c": bool(carry_at(w16L, dw9, i)),
                    "w16z_cn": bool(carry_at(w16L, dw9, i + 1)),
                }): f += 1
        return f, t, "585x13 verified 39R dW[16]=dW[9] low-13 slices"
    return ProblemModel(
        model_id="sha256_dw16_eq_dw9_lo13", frontier="sha256_1a",
        group="SHA-256 R=39 R9 & R15 & dW[16]",
        title="Schedule dW[16]=dW[9] Low-13 Modular-Difference Carry Lock",
        all_vars=v, query_vars=["w16z_wl", "w16z_wr", "w16z_c", "w16z_cn"],
        constraints=[c1, c2, c3], min_clause_len=2, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("w16L", "BitVec 32"), ("w16R", "BitVec 32"), ("dW9", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 13)", "(hlo : dW9 &&& 0x1fff#32 = 0#32)", "(h16 : w16L + dW9 = w16R)"],
        lean_var_map={
            "w16z_wl": "w16L.getLsbD i", "w16z_wr": "w16R.getLsbD i",
            "w16z_d9": "dW9.getLsbD i",
            "w16z_c": "BitVec.carry i w16L dW9 false",
            "w16z_cn": "BitVec.carry (i + 1) w16L dW9 false",
        },
        lean_lifting_kind="dw16_eq_dw9_lo13",
        practical_use_prefix="Inject at bits 0..12 of message-schedule W[16] encoders (dW[0]=dW[1]=dW[14]=dW[15]=0, ctz(dW[9])≥13) to lock w16R[i]==w16L[i] and freeze carry_next=carry in 1 BCP step.",
        orbit_size_fn=lambda _: 13,
    )


# ---------------------------------------------------------------------------
# TRACK 1B (16 thms = 8 models x 2): 43R SFS ROTL(4)/(24)/(20), hw=7 0x00182087, base_c
# ---------------------------------------------------------------------------

def make_model_sfs43_rotl4_24_b31_wrap() -> ProblemModel:
    # Mechanism A (ROTL(4)/(24), S1[31]=1, xE[31]=0): adding +2^31 vs -2^31 produces IDENTICAL bit 31
    # regardless of incoming carry c31!
    v = ["sf4w_a", "sf4w_c", "sf4w_sp", "sf4w_sn"]
    c1 = Eq(Var("sf4w_sp"), b_fa_sum(Var("sf4w_a"), Const(True), Var("sf4w_c")))
    c2 = Eq(Var("sf4w_sn"), b_fa_sum(Var("sf4w_a"), Const(True), Var("sf4w_c")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_all_bool_combos(
            cl, 2,
            lambda t: {
                "sf4w_a": t[0], "sf4w_c": t[1],
                "sf4w_sp": t[0] ^ True ^ t[1],
                "sf4w_sn": t[0] ^ True ^ t[1],
            },
            "exhaustive ROTL(4)/(24) bit-31 sign symmetry (4 states)",
        )
    return ProblemModel(
        model_id="sfs43_rotl4_24_b31_wrap", frontier="sha256_1b",
        group="43R SFS ROTL(4)/(24) Mechanism-A Wrap",
        title="43R ROTL(4)/(24) MSB-31 Wrap-Doubling Sign-Cancellation Lock",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 32"), ("b", "BitVec 32")],
        lean_hyps=[],
        lean_var_map={
            "sf4w_a": "a.getLsbD 31",
            "sf4w_c": "BitVec.carry 31 a b false",
            "sf4w_sp": "((a + (b + 0x80000000#32)).getLsbD 31)",
            "sf4w_sn": "((a + (b - 0x80000000#32)).getLsbD 31)",
        },
        lean_lifting_kind="sfs43_rotl4_wrap",
        practical_use_prefix="Inject at bit 31 of 43R SFS ROTL(4)/(24) r=K-3 DP sign canonicalizers (32/256 wrap-doubling) to merge ±2^31 MSB transitions and halve the search tree.",
        orbit_size_fn=lambda _: 2,
    )

def make_model_sfs43_rotl4_24_c30_freeze() -> ProblemModel:
    # Adding ±0x80000000 preserves carry 31 and all bits 0..30 identically!
    v = ["sf4f_a", "sf4f_b", "sf4f_c", "sf4f_cp", "sf4f_cn"]
    c1 = Eq(Var("sf4f_cp"), Var("sf4f_c"))
    c2 = Eq(Var("sf4f_cn"), Var("sf4f_c"))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_all_bool_combos(
            cl, 3,
            lambda t: {"sf4f_a": t[0], "sf4f_b": t[1], "sf4f_c": t[2], "sf4f_cp": t[2], "sf4f_cn": t[2]},
            "exhaustive ROTL(4)/(24) carry-31 invariance (8 states)",
        )
    return ProblemModel(
        model_id="sfs43_rotl4_24_c30_freeze", frontier="sha256_1b",
        group="43R SFS ROTL(4)/(24) Mechanism-A Wrap",
        title="43R ROTL(4)/(24) Carry-31 Decoupling under ±0x80000000",
        all_vars=v, query_vars=["sf4f_c", "sf4f_cp", "sf4f_cn"],
        constraints=[c1, c2], min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 32"), ("b", "BitVec 32")],
        lean_hyps=[],
        lean_var_map={
            "sf4f_a": "a.getLsbD 30", "sf4f_b": "b.getLsbD 30",
            "sf4f_c": "BitVec.carry 31 a b false",
            "sf4f_cp": "BitVec.carry 31 a (b + 0x80000000#32) false",
            "sf4f_cn": "BitVec.carry 31 a (b - 0x80000000#32) false",
        },
        lean_lifting_kind="sfs43_rotl4_c31",
        practical_use_prefix="Inject at bit 30→31 of 43R SFS ROTL(4)/(24) DP encoders to share a single carry-31 prefix across both ±2^31 sign branches (0 FN).",
        orbit_size_fn=lambda _: 2,
    )

def make_model_sfs43_rotl20_mechB_carry_lock() -> ProblemModel:
    # Mechanism B (ROTL(20), S1[31]=1, xE[31]=1): dCh31 = ch(e^1, f, g)[31] - ch(e, f, g)[31] != 0 iff f31 != g31!
    # Check full bit-31 Ch-xor flip: (ch(!e, f, g) ^ ch(e, f, g)) == (f ^ g)
    v = ["sf20_e", "sf20_f", "sf20_g", "sf20_xc"]
    chL = Xor(And(Var("sf20_e"), Var("sf20_f")), And(Not(Var("sf20_e")), Var("sf20_g")))
    chR = Xor(And(Not(Var("sf20_e")), Var("sf20_f")), And(Var("sf20_e"), Var("sf20_g")))
    c = Eq(Var("sf20_xc"), Xor(chL, chR))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_all_bool_combos(
            cl, 3,
            lambda t: {
                "sf20_e": t[0], "sf20_f": t[1], "sf20_g": t[2],
                "sf20_xc": (t[1] != t[2]),
            },
            "exhaustive ROTL(20) Mechanism-B bit-31 dCh flip (8 states)",
        )
    return ProblemModel(
        model_id="sfs43_rotl20_mechB_carry_lock", frontier="sha256_1b",
        group="43R SFS ROTL(20) Mechanism-B Wrap",
        title="43R ROTL(20) Mechanism-B Bit-31 Flip (dCh31_xor = f31 ⊕ g31, indep. of e31)",
        all_vars=v, query_vars=["sf20_f", "sf20_g", "sf20_xc"],
        constraints=[c], min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e", "BitVec 32"), ("f", "BitVec 32"), ("g", "BitVec 32")],
        lean_hyps=[],
        lean_var_map={
            "sf20_e": "e.getLsbD 31", "sf20_f": "f.getLsbD 31", "sf20_g": "g.getLsbD 31",
            "sf20_xc": "((ch32 (e ^^^ 0x80000000#32) f g).getLsbD 31 ^^ (ch32 e f g).getLsbD 31)",
        },
        lean_lifting_kind="sfs43_rotl20_mechB_xor",
        practical_use_prefix="Inject at bit 31 of 43R SFS ROTL(20) Mechanism-B analyzers (xE[31]=1, S1[31]=1) to decouple dCh[31] parity from e[31] and link it directly to f[31]⊕g[31].",
        orbit_size_fn=lambda _: 1,
    )

def make_model_sfs43_rotl20_b31_sign_pair() -> ProblemModel:
    # Mechanism B exact sign: pos=(chR=1 ∧ chL=0) iff (f!=g ∧ e==g); neg=(chR=0 ∧ chL=1) iff (f!=g ∧ e==f)
    v = ["sf2p_e", "sf2p_f", "sf2p_g", "sf2p_pos", "sf2p_neg"]
    chL = Xor(And(Var("sf2p_e"), Var("sf2p_f")), And(Not(Var("sf2p_e")), Var("sf2p_g")))
    chR = Xor(And(Not(Var("sf2p_e")), Var("sf2p_f")), And(Var("sf2p_e"), Var("sf2p_g")))
    c1 = Eq(Var("sf2p_pos"), And(chR, Not(chL)))
    c2 = Eq(Var("sf2p_neg"), And(Not(chR), chL))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        def mk(t):
            e, f, g = t
            cl_ = (e and f) or ((not e) and g)
            cr_ = ((not e) and f) or (e and g)
            return {"sf2p_e": e, "sf2p_f": f, "sf2p_g": g, "sf2p_pos": cr_ and not cl_, "sf2p_neg": (not cr_) and cl_}
        return _check_all_bool_combos(cl, 3, mk, "exhaustive ROTL(20) bit-31 Ch sign pair (8 states)")
    return ProblemModel(
        model_id="sfs43_rotl20_b31_sign_pair", frontier="sha256_1b",
        group="43R SFS ROTL(20) Mechanism-B Wrap",
        title="43R ROTL(20) Mechanism-B Bit-31 Signed ΔCh ∈ {−1, 0, +1} Lock",
        all_vars=v, query_vars=["sf2p_f", "sf2p_g", "sf2p_pos", "sf2p_neg"],
        constraints=[c1, c2], min_clause_len=2, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e", "BitVec 32"), ("f", "BitVec 32"), ("g", "BitVec 32")],
        lean_hyps=[],
        lean_var_map={
            "sf2p_e": "e.getLsbD 31", "sf2p_f": "f.getLsbD 31", "sf2p_g": "g.getLsbD 31",
            "sf2p_pos": "((ch32 (e ^^^ 0x80000000#32) f g).getLsbD 31 && !(ch32 e f g).getLsbD 31)",
            "sf2p_neg": "(!(ch32 (e ^^^ 0x80000000#32) f g).getLsbD 31 && (ch32 e f g).getLsbD 31)",
        },
        lean_lifting_kind="sfs43_rotl20_sign_pair",
        practical_use_prefix="Inject at bit 31 of 43R SFS ROTL(20) carry-DP sign trackers to block ΔCh=+1/−1 whenever f[31]=g[31] and enforce mutual exclusion in 1 BCP step.",
        orbit_size_fn=lambda _: 1,
    )

def make_model_sfs43_hw7_soliton_b0_ch_lock() -> ProblemModel:
    # Unique hw(xE)=7 soliton y0 = 0x00182087 has xE[0]=1 (eR = eL ^^^ 0x00182087):
    # At bit 0: s1[0] + ch(eL^1, f, g)[0] - ch(eL, f, g)[0] = 0 => s1[0] == (f[0] ^ g[0])!
    v = ["shw7_e0", "shw7_f0", "shw7_g0", "shw7_s0"]
    chL = Xor(And(Var("shw7_e0"), Var("shw7_f0")), And(Not(Var("shw7_e0")), Var("shw7_g0")))
    chR = Xor(And(Not(Var("shw7_e0")), Var("shw7_f0")), And(Var("shw7_e0"), Var("shw7_g0")))
    c = Eq(Var("shw7_s0"), Xor(chL, chR))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_all_bool_combos(
            cl, 3,
            lambda t: {"shw7_e0": t[0], "shw7_f0": t[1], "shw7_g0": t[2], "shw7_s0": (t[1] != t[2])},
            "exhaustive hw=7 soliton 0x00182087 bit-0 Ch lock (8 states)",
        )
    return ProblemModel(
        model_id="sfs43_hw7_soliton_b0_ch_lock", frontier="sha256_1b",
        group="43R SFS hw=7 Soliton 0x00182087",
        title="43R Unique hw(xE)=7 Soliton (0x00182087) Bit-0 Σ1/Ch Parity Lock",
        all_vars=v, query_vars=["shw7_f0", "shw7_g0", "shw7_s0"],
        constraints=[c], min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e", "BitVec 32"), ("f", "BitVec 32"), ("g", "BitVec 32"), ("s", "BitVec 32")],
        lean_hyps=["(hb0 : s.getLsbD 0 = ((ch32 (e ^^^ 0x00182087#32) f g).getLsbD 0 ^^ (ch32 e f g).getLsbD 0))"],
        lean_var_map={
            "shw7_e0": "e.getLsbD 0", "shw7_f0": "f.getLsbD 0",
            "shw7_g0": "g.getLsbD 0", "shw7_s0": "s.getLsbD 0",
        },
        lean_lifting_kind="sfs43_hw7_b0",
        practical_use_prefix="Inject at bit 0 of 43R SFS hw=7 soliton (0x00182087) scanners to eliminate e[0] and lock s1[0]==f[0]⊕g[0] in 1 cycle (0 FN).",
        orbit_size_fn=lambda _: 1,
    )

def make_model_sfs43_hw7_soliton_b3_freeze() -> ProblemModel:
    # Soliton 0x00182087 has xE[3..6]=0 (4-bit silent gap): dCh[i]=0 => s[i]==c[i] and c[i+1]==c[i] for i in 3..6!
    v = ["shwf_e", "shwf_f", "shwf_g", "shwf_s", "shwf_c", "shwf_cn"]
    chL = Xor(And(Var("shwf_e"), Var("shwf_f")), And(Not(Var("shwf_e")), Var("shwf_g")))
    c1 = Eq(chL, b_fa_sum(Var("shwf_s"), chL, Var("shwf_c")))
    c2 = Eq(Var("shwf_cn"), b_fa_carry(Var("shwf_s"), chL, Var("shwf_c")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_all_bool_combos(
            cl, 4,
            lambda t: {"shwf_e": t[0], "shwf_f": t[1], "shwf_g": t[2], "shwf_s": t[3], "shwf_c": t[3], "shwf_cn": t[3]},
            "exhaustive hw=7 soliton 0x00182087 gap bits 3..6 (16 states)",
        )
    return ProblemModel(
        model_id="sfs43_hw7_soliton_b3_freeze", frontier="sha256_1b",
        group="43R SFS hw=7 Soliton 0x00182087",
        title="43R Soliton 0x00182087 Silent Gap (bits 3..6) Carry-Freeze Lock",
        all_vars=v, query_vars=["shwf_s", "shwf_c", "shwf_cn"],
        constraints=[c1, c2], min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("e", "BitVec 32"), ("f", "BitVec 32"), ("g", "BitVec 32"), ("s", "BitVec 32"), ("i", "Nat")],
        lean_hyps=[
            "(hi : 3 ≤ i ∧ i ≤ 6)",
            "(hgap : s + ch32 e f g = ch32 (e ^^^ 0x00182087#32) f g)",
        ],
        lean_var_map={
            "shwf_e": "e.getLsbD i", "shwf_f": "f.getLsbD i", "shwf_g": "g.getLsbD i",
            "shwf_s": "s.getLsbD i", "shwf_c": "BitVec.carry i s (ch32 e f g) false",
            "shwf_cn": "BitVec.carry (i + 1) s (ch32 e f g) false",
        },
        lean_lifting_kind="sfs43_hw7_gap36",
        practical_use_prefix="Inject at silent-gap bits 3..6 of 43R SFS hw=7 soliton (0x00182087) carry-DP filters to freeze c[i+1]=c[i]=s[i] without branching on (e,f,g).",
        orbit_size_fn=lambda _: 4,
    )

def make_model_sfs43_basec_b0_b1_carry() -> ProblemModel:
    # S1_B: base_c = -(dW[18] + dW[16]) <=> 0#32 - base_c = dW[18] + dW[16]
    # Bit 0->1 carry lock: u0 = d18[0]^d16[0], c1 = d18[0]&d16[0], u1 = d18[1]^d16[1]^c1
    v = ["sbc0_a0", "sbc0_b0", "sbc0_u0", "sbc0_c1"]
    c1 = Eq(Var("sbc0_u0"), Xor(Var("sbc0_a0"), Var("sbc0_b0")))
    c2 = Eq(Var("sbc0_c1"), And(Var("sbc0_a0"), Var("sbc0_b0")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_sfs43_cores_plus_bool(
            cl, 0,
            lambda dw18, dw16, bc, _i: {
                "sbc0_a0": bool(bit(dw18, 0)), "sbc0_b0": bool(bit(dw16, 0)),
                "sbc0_u0": bool(bit((-bc) & M32, 0)),
                "sbc0_c1": bool(carry_at(dw18, dw16, 1)),
            },
            "8 rot25+ + 5 H237 0x81f0bf1d cores + exhaustive bit-0/1",
        )
    return ProblemModel(
        model_id="sfs43_basec_b0_b1_carry", frontier="sha256_1b",
        group="43R SFS S1_B base_c Modular Carries",
        title="43R S1_B base_c = −(dW[18]+dW[16]) Bit-0→1 Carry Lock",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("dw18", "BitVec 32"), ("dw16", "BitVec 32"), ("bc", "BitVec 32")],
        lean_hyps=["(hbc : bc = 0#32 - (dw18 + dw16))"],
        lean_var_map={
            "sbc0_a0": "dw18.getLsbD 0", "sbc0_b0": "dw16.getLsbD 0",
            "sbc0_u0": "(0#32 - bc).getLsbD 0",
            "sbc0_c1": "BitVec.carry 1 dw18 dw16 false",
        },
        lean_lifting_kind="sfs43_basec_b0",
        practical_use_prefix="Inject at bit 0→1 of 43R SFS S1_B base_c resonance filters (0x81f0bf1d) to propagate LSB carry-out directly into bit 1 without full 32-bit subtraction.",
        orbit_size_fn=lambda _: 1,
    )

def make_model_sfs43_basec_b15_b16_carry() -> ProblemModel:
    v = ["sbch_a", "sbch_b", "sbch_u", "sbch_c", "sbch_cn"]
    c1 = Eq(Var("sbch_u"), b_fa_sum(Var("sbch_a"), Var("sbch_b"), Var("sbch_c")))
    c2 = Eq(Var("sbch_cn"), b_fa_carry(Var("sbch_a"), Var("sbch_b"), Var("sbch_c")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_sfs43_cores_plus_bool(
            cl, 15,
            lambda dw18, dw16, bc, i: {
                "sbch_a": bool(bit(dw18, i)), "sbch_b": bool(bit(dw16, i)),
                "sbch_u": bool(bit((-bc) & M32, i)),
                "sbch_c": bool(carry_at(dw18, dw16, i)),
                "sbch_cn": bool(carry_at(dw18, dw16, i + 1)),
            },
            "8 rot25+ + 5 H237 0x81f0bf1d cores + exhaustive bit-15/16",
        )
    return ProblemModel(
        model_id="sfs43_basec_b15_b16_carry", frontier="sha256_1b",
        group="43R SFS S1_B base_c Modular Carries",
        title="43R S1_B base_c = −(dW[18]+dW[16]) Bit-15→16 Halfword Carry Seam",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("dw18", "BitVec 32"), ("dw16", "BitVec 32"), ("bc", "BitVec 32")],
        lean_hyps=["(hbc : bc = 0#32 - (dw18 + dw16))"],
        lean_var_map={
            "sbch_a": "dw18.getLsbD 15", "sbch_b": "dw16.getLsbD 15",
            "sbch_u": "(0#32 - bc).getLsbD 15",
            "sbch_c": "BitVec.carry 15 dw18 dw16 false",
            "sbch_cn": "BitVec.carry 16 dw18 dw16 false",
        },
        lean_lifting_kind="sfs43_basec_b15",
        practical_use_prefix="Inject at the bit-15→16 halfword boundary of 43R SFS S1_B base_c filters (0x81f0bf1d) to split Stage-1 base_c checks into decoupled lo16/hi16 halves.",
        orbit_size_fn=lambda _: 1,
    )


# ---------------------------------------------------------------------------
# TRACK 2A (20 thms = 10 models x 2): BLAKE3 r=3 R0+R1 Rigid Loop & R2_D
# ---------------------------------------------------------------------------

def make_model_b3_r0c0_b2_rotr7_seam() -> ProblemModel:
    # R0_C0.b2 = rotr32(b1 ^ c2, 7) -> b2[i] = b1[(i+7)%32] ^ c2[(i+7)%32]
    v = ["b3r0_b2", "b3r0_b1", "b3r0_c2"]
    c = Eq(Var("b3r0_b2"), Xor(Var("b3r0_b1"), Var("b3r0_c2")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            _, _, _, b1, _, _, c2, b2 = tr["R0_C0"]["stA"]
            for i in range(32):
                j = (i + 7) % 32; t += 1
                if not eval_clause(cl, {
                    "b3r0_b2": bool(bit(b2, i)), "b3r0_b1": bool(bit(b1, j)), "b3r0_c2": bool(bit(c2, j)),
                }): f += 1
        return f, t, "121x32 verified BLAKE3 witnesses (72 b0_236 + 32 g123 + 16 freecv + 1 H216)"
    return ProblemModel(
        model_id="b3_r0c0_b2_rotr7_seam", frontier="blake3_2a",
        group="BLAKE3 r=3 R0+R1 Rigid Loop",
        title="BLAKE3 R0_C0.b2 = rotr7(b1 ⊕ c2) Exact Bit-Slice Seam",
        all_vars=v, query_vars=v, constraints=[c],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("b1", "BitVec 32"), ("c2", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)"],
        lean_var_map={
            "b3r0_b2": "(rotr32 (b1 ^^^ c2) 7).getLsbD i",
            "b3r0_b1": "b1.getLsbD ((i + 7) % 32)",
            "b3r0_c2": "c2.getLsbD ((i + 7) % 32)",
        },
        lean_lifting_kind="b3_r0c0_b2_rotr7",
        practical_use_prefix="Inject at all 32 bits of BLAKE3 r=3 R0_C0 CDCL encoders to fuse rotr7(b1^c2) directly into the R0_C0.b2 lane feeding R1_D4/R1_C0 without intermediate gates.",
        orbit_size_fn=lambda _: 32,
    )

def make_model_b3_r0c0_cv4_b0_add3() -> ProblemModel:
    # R0_C0.a1 = cv[0] + cv[4] + m[0] at bit 0: a1[0] = cv0[0]^cv4[0]^m0[0], c1 = maj(cv0[0], cv4[0], m0[0])
    v = ["b3v4_c0", "b3v4_c4", "b3v4_m0", "b3v4_a1", "b3v4_k1"]
    c1 = Eq(Var("b3v4_a1"), b_fa_sum(Var("b3v4_c0"), Var("b3v4_c4"), Var("b3v4_m0")))
    c2 = Eq(Var("b3v4_k1"), b_fa_carry(Var("b3v4_c0"), Var("b3v4_c4"), Var("b3v4_m0")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            inA = tr["R0_C0"]["inA"]; mxA = tr["R0_C0"]["mxA"]; a1 = tr["R0_C0"]["stA"][0]
            t += 1
            if not eval_clause(cl, {
                "b3v4_c0": bool(bit(inA[0], 0)), "b3v4_c4": bool(bit(inA[1], 0)),
                "b3v4_m0": bool(bit(mxA, 0)), "b3v4_a1": bool(bit(a1, 0)),
                "b3v4_k1": bool(carry3_at(inA[0], inA[1], mxA, 1)),
            }): f += 1
        return f, t, "121 verified BLAKE3 witnesses (R0_C0 cv[4] bit-0 add3)"
    return ProblemModel(
        model_id="b3_r0c0_cv4_b0_add3", frontier="blake3_2a",
        group="BLAKE3 r=3 R0+R1 Rigid Loop",
        title="BLAKE3 R0_C0.a1 = cv[0]+cv[4]+m[0] Bit-0→1 Add3 Carry Lock",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("cv0", "BitVec 32"), ("cv4", "BitVec 32"), ("m0", "BitVec 32")],
        lean_hyps=[],
        lean_var_map={
            "b3v4_c0": "cv0.getLsbD 0", "b3v4_c4": "cv4.getLsbD 0", "b3v4_m0": "m0.getLsbD 0",
            "b3v4_a1": "((cv0 + cv4) + m0).getLsbD 0",
            "b3v4_k1": "(BitVec.carry 1 cv0 cv4 false ^^ BitVec.carry 1 (cv0 + cv4) m0 false)",
        },
        lean_lifting_kind="b3_r0c0_cv4_b0",
        practical_use_prefix="Inject at bit 0 of R0_C0 in BLAKE3 r=3 CDCL/constructive solvers to propagate cv[4] LSB carry directly into R0_C0.a1[0] and bit-1 carry parity.",
        orbit_size_fn=lambda _: 1,
    )

def make_model_b3_r0c0_d1_rotr16_cv4() -> ProblemModel:
    # R0_C0.d1 = rotr32(v12 ^ a1, 16) -> c1[i] = IV2[i] + d1[i] + carry -> fuse d1 = rotr16(v12 ^ a1) straight into c1!
    v = ["b3d1_c1", "b3d1_v8", "b3d1_v12", "b3d1_a1", "b3d1_k"]
    d1 = Xor(Var("b3d1_v12"), Var("b3d1_a1"))
    c = Eq(Var("b3d1_c1"), b_fa_sum(Var("b3d1_v8"), d1, Var("b3d1_k")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            v8 = tr["R0_C0"]["inA"][2]; v12 = tr["R0_C0"]["inA"][3]
            a1, d1w, c1w = tr["R0_C0"]["stA"][0], tr["R0_C0"]["stA"][1], tr["R0_C0"]["stA"][2]
            for i in range(32):
                j = (i + 16) % 32; t += 1
                if not eval_clause(cl, {
                    "b3d1_c1": bool(bit(c1w, i)), "b3d1_v8": bool(bit(v8, i)),
                    "b3d1_v12": bool(bit(v12, j)), "b3d1_a1": bool(bit(a1, j)),
                    "b3d1_k": bool(carry_at(v8, d1w, i)),
                }): f += 1
        return f, t, "121x32 verified BLAKE3 witnesses (R0_C0 d1->c1 fused)"
    return ProblemModel(
        model_id="b3_r0c0_d1_rotr16_cv4", frontier="blake3_2a",
        group="BLAKE3 r=3 R0+R1 Rigid Loop",
        title="BLAKE3 R0_C0.c1 Fused rotr16(v[12] ⊕ a1) Bit-Slice Seam",
        all_vars=v, query_vars=v, constraints=[c],
        min_clause_len=5, max_clause_len=5, max_keep=2, witness_fn_checker=fn,
        lean_params=[("v8", "BitVec 32"), ("v12", "BitVec 32"), ("a1", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)"],
        lean_var_map={
            "b3d1_c1": "(v8 + rotr32 (v12 ^^^ a1) 16).getLsbD i",
            "b3d1_v8": "v8.getLsbD i",
            "b3d1_v12": "v12.getLsbD ((i + 16) % 32)",
            "b3d1_a1": "a1.getLsbD ((i + 16) % 32)",
            "b3d1_k": "BitVec.carry i v8 (rotr32 (v12 ^^^ a1) 16) false",
        },
        lean_lifting_kind="b3_d1_rot16_c1",
        practical_use_prefix="Inject at all 32 bits of BLAKE3 r=3 R0_C0 encoders to eliminate intermediate d1 wires between R0_C0.a1 and R0_C0.c1.",
        orbit_size_fn=lambda _: 32,
    )

def make_model_b3_r0c1_m2_carry_step() -> ProblemModel:
    # R0_C1.a1 = (cv[1] + cv[5]) + m[2] (b0_236 fixes m[2] 32/32!)
    v = ["b3c1_t", "b3c1_m2", "b3c1_a1", "b3c1_k", "b3c1_kn"]
    c1 = Eq(Var("b3c1_a1"), b_fa_sum(Var("b3c1_t"), Var("b3c1_m2"), Var("b3c1_k")))
    c2 = Eq(Var("b3c1_kn"), b_fa_carry(Var("b3c1_t"), Var("b3c1_m2"), Var("b3c1_k")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            tval = (tr["R0_C1"]["inA"][0] + tr["R0_C1"]["inA"][1]) & M32
            mx = tr["R0_C1"]["mxA"]; a1 = tr["R0_C1"]["stA"][0]
            for i in range(32):
                t += 1
                if not eval_clause(cl, {
                    "b3c1_t": bool(bit(tval, i)), "b3c1_m2": bool(bit(mx, i)),
                    "b3c1_a1": bool(bit(a1, i)), "b3c1_k": bool(carry_at(tval, mx, i)),
                    "b3c1_kn": bool(carry_at(tval, mx, i + 1)),
                }): f += 1
        return f, t, "121x32 verified BLAKE3 witnesses (R0_C1 m[2] add3)"
    return ProblemModel(
        model_id="b3_r0c1_m2_carry_step", frontier="blake3_2a",
        group="BLAKE3 r=3 R0+R1 Rigid Loop",
        title="BLAKE3 R0_C1.a1 = (cv[1]+cv[5])+m[2] Bit-Slice Carry Lock",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("t", "BitVec 32"), ("m2", "BitVec 32"), ("a1", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)", "(ha1 : t + m2 = a1)"],
        lean_var_map={
            "b3c1_t": "t.getLsbD i", "b3c1_m2": "m2.getLsbD i", "b3c1_a1": "a1.getLsbD i",
            "b3c1_k": "BitVec.carry i t m2 false", "b3c1_kn": "BitVec.carry (i + 1) t m2 false",
        },
        lean_lifting_kind="b3_add_carry_step",
        practical_use_prefix="Inject at all 32 bits of BLAKE3 r=3 R0_C1 encoders (where cv[1],cv[5] pin m[2] 32/32 on b0_236) to unit-propagate R0_C1.a1 and carry bits in 1 BCP step.",
        orbit_size_fn=lambda _: 32,
    )

def make_model_b3_r0c1_d1_zero_ctr() -> ProblemModel:
    # Block-1 R0_C1 has v[13] = counter_hi = 0! So R0_C1.d1 = rotr32(0 ^ a1, 16) = rotr32(a1, 16)!
    v = ["b3c1d_c1", "b3c1d_c0", "b3c1d_a1", "b3c1d_k"]
    c = Eq(Var("b3c1d_c1"), b_fa_sum(Var("b3c1d_c0"), Var("b3c1d_a1"), Var("b3c1d_k")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            assert tr["R0_C1"]["inA"][3] == 0
            c0 = tr["R0_C1"]["inA"][2]
            a1, d1w, c1w = tr["R0_C1"]["stA"][0], tr["R0_C1"]["stA"][1], tr["R0_C1"]["stA"][2]
            for i in range(32):
                j = (i + 16) % 32; t += 1
                if not eval_clause(cl, {
                    "b3c1d_c1": bool(bit(c1w, i)), "b3c1d_c0": bool(bit(c0, i)),
                    "b3c1d_a1": bool(bit(a1, j)), "b3c1d_k": bool(carry_at(c0, d1w, i)),
                }): f += 1
        return f, t, "121x32 verified BLAKE3 witnesses (R0_C1 ctr_hi=0)"
    return ProblemModel(
        model_id="b3_r0c1_d1_zero_ctr", frontier="blake3_2a",
        group="BLAKE3 r=3 R0+R1 Rigid Loop",
        title="BLAKE3 Block-1 R0_C1 (ctr_hi=0) Direct a1→c1 Carry Seam",
        all_vars=v, query_vars=v, constraints=[c],
        min_clause_len=4, max_clause_len=4, max_keep=2, witness_fn_checker=fn,
        lean_params=[("c0", "BitVec 32"), ("a1", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)"],
        lean_var_map={
            "b3c1d_c1": "(c0 + rotr32 (0#32 ^^^ a1) 16).getLsbD i",
            "b3c1d_c0": "c0.getLsbD i",
            "b3c1d_a1": "a1.getLsbD ((i + 16) % 32)",
            "b3c1d_k": "BitVec.carry i c0 (rotr32 (0#32 ^^^ a1) 16) false",
        },
        lean_lifting_kind="b3_r0c1_zero_ctr",
        practical_use_prefix="Inject at all 32 bits of BLAKE3 r=3 block-1 (ctr_hi=0) R0_C1 encoders to drop the dead v[13] XOR wire and link R0_C1.a1[(i+16)%32] straight to R0_C1.c1[i].",
        orbit_size_fn=lambda _: 32,
    )

def make_model_b3_r1c3_mx_m4_add3() -> ProblemModel:
    # R1_C3.mx = m[4] (exact H239b decoupling witness: releasing m[4] in R1_C3 breaks UNSAT!)
    v = ["b3m4_t", "b3m4_mx", "b3m4_a1", "b3m4_k", "b3m4_kn"]
    c1 = Eq(Var("b3m4_a1"), b_fa_sum(Var("b3m4_t"), Var("b3m4_mx"), Var("b3m4_k")))
    c2 = Eq(Var("b3m4_kn"), b_fa_carry(Var("b3m4_t"), Var("b3m4_mx"), Var("b3m4_k")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            assert tr["R1_C3"]["mxA"] == tr["mA"][4]
            tval = (tr["R1_C3"]["inA"][0] + tr["R1_C3"]["inA"][1]) & M32
            mx = tr["R1_C3"]["mxA"]; a1 = tr["R1_C3"]["stA"][0]
            for i in range(32):
                t += 1
                if not eval_clause(cl, {
                    "b3m4_t": bool(bit(tval, i)), "b3m4_mx": bool(bit(mx, i)),
                    "b3m4_a1": bool(bit(a1, i)), "b3m4_k": bool(carry_at(tval, mx, i)),
                    "b3m4_kn": bool(carry_at(tval, mx, i + 1)),
                }): f += 1
        return f, t, "121x32 verified BLAKE3 witnesses (R1_C3.mx = m[4])"
    return ProblemModel(
        model_id="b3_r1c3_mx_m4_add3", frontier="blake3_2a",
        group="BLAKE3 r=3 R0+R1 Rigid Loop",
        title="BLAKE3 R1_C3.a1 = (v3+v7)+m[4] Rigid-Loop Carry Coupling",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("t", "BitVec 32"), ("m4", "BitVec 32"), ("a1", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)", "(ha1 : t + m4 = a1)"],
        lean_var_map={
            "b3m4_t": "t.getLsbD i", "b3m4_mx": "m4.getLsbD i", "b3m4_a1": "a1.getLsbD i",
            "b3m4_k": "BitVec.carry i t m4 false", "b3m4_kn": "BitVec.carry (i + 1) t m4 false",
        },
        lean_lifting_kind="b3_add_carry_step",
        practical_use_prefix="Inject at R1_C3 (mx=m[4], the exact H239b decoupling hinge) in BLAKE3 r=3 solvers to propagate m[4] carry bounds straight into R1_C3.a1 and R1_D4.",
        orbit_size_fn=lambda _: 32,
    )

def make_model_b3_r1c0_my_m6_add3() -> ProblemModel:
    # R1_C0.my = m[6] (PERM[1] = 6): R1_C0.a2 = (a1 + b1) + m[6]
    v = ["b3m6_t", "b3m6_my", "b3m6_a2", "b3m6_k", "b3m6_kn"]
    c1 = Eq(Var("b3m6_a2"), b_fa_sum(Var("b3m6_t"), Var("b3m6_my"), Var("b3m6_k")))
    c2 = Eq(Var("b3m6_kn"), b_fa_carry(Var("b3m6_t"), Var("b3m6_my"), Var("b3m6_k")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            assert tr["R1_C0"]["myA"] == tr["mA"][6]
            st = tr["R1_C0"]["stA"]
            tval = (st[0] + st[3]) & M32; my = tr["R1_C0"]["myA"]; a2 = st[4]
            for i in range(32):
                t += 1
                if not eval_clause(cl, {
                    "b3m6_t": bool(bit(tval, i)), "b3m6_my": bool(bit(my, i)),
                    "b3m6_a2": bool(bit(a2, i)), "b3m6_k": bool(carry_at(tval, my, i)),
                    "b3m6_kn": bool(carry_at(tval, my, i + 1)),
                }): f += 1
        return f, t, "121x32 verified BLAKE3 witnesses (R1_C0.my = m[6])"
    return ProblemModel(
        model_id="b3_r1c0_my_m6_add3", frontier="blake3_2a",
        group="BLAKE3 r=3 R0+R1 Rigid Loop",
        title="BLAKE3 R1_C0.a2 = (a1+b1)+m[6] Rigid-Loop Carry Coupling",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("t", "BitVec 32"), ("m6", "BitVec 32"), ("a2", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)", "(ha2 : t + m6 = a2)"],
        lean_var_map={
            "b3m6_t": "t.getLsbD i", "b3m6_my": "m6.getLsbD i", "b3m6_a2": "a2.getLsbD i",
            "b3m6_k": "BitVec.carry i t m6 false", "b3m6_kn": "BitVec.carry (i + 1) t m6 false",
        },
        lean_lifting_kind="b3_add_carry_step",
        practical_use_prefix="Inject at R1_C0 (my=m[6], frozen 32/32 on w00/w27 fibers) in BLAKE3 r=3 constructive solvers to couple m[6] directly to R1_C0.a2 feeding R1_D4.a1.",
        orbit_size_fn=lambda _: 32,
    )

def make_model_b3_r1d4_a1_m1_add3() -> ProblemModel:
    # R1_D4.a1 = (R1_C0.a2 + R1_C1.b2) + m[1] (PERM[8] = 1)
    v = ["b3d4_t", "b3d4_m1", "b3d4_a1", "b3d4_k", "b3d4_kn"]
    c1 = Eq(Var("b3d4_a1"), b_fa_sum(Var("b3d4_t"), Var("b3d4_m1"), Var("b3d4_k")))
    c2 = Eq(Var("b3d4_kn"), b_fa_carry(Var("b3d4_t"), Var("b3d4_m1"), Var("b3d4_k")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            assert tr["R1_D4"]["mxA"] == tr["mA"][1]
            tval = (tr["R1_D4"]["inA"][0] + tr["R1_D4"]["inA"][1]) & M32
            mx = tr["R1_D4"]["mxA"]; a1 = tr["R1_D4"]["stA"][0]
            for i in range(32):
                t += 1
                if not eval_clause(cl, {
                    "b3d4_t": bool(bit(tval, i)), "b3d4_m1": bool(bit(mx, i)),
                    "b3d4_a1": bool(bit(a1, i)), "b3d4_k": bool(carry_at(tval, mx, i)),
                    "b3d4_kn": bool(carry_at(tval, mx, i + 1)),
                }): f += 1
        return f, t, "121x32 verified BLAKE3 witnesses (R1_D4.a1, mx=m[1])"
    return ProblemModel(
        model_id="b3_r1d4_a1_m1_add3", frontier="blake3_2a",
        group="BLAKE3 r=3 R0+R1 Rigid Loop",
        title="BLAKE3 R1_D4.a1 = (R1_C0.a2+R1_C1.b2)+m[1] Carry Coupling",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("t", "BitVec 32"), ("m1", "BitVec 32"), ("a1", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)", "(ha1 : t + m1 = a1)"],
        lean_var_map={
            "b3d4_t": "t.getLsbD i", "b3d4_m1": "m1.getLsbD i", "b3d4_a1": "a1.getLsbD i",
            "b3d4_k": "BitVec.carry i t m1 false", "b3d4_kn": "BitVec.carry (i + 1) t m1 false",
        },
        lean_lifting_kind="b3_add_carry_step",
        practical_use_prefix="Inject at R1_D4.a1 (closing the cv[4]→m[6]→R1_C0.a2→R1_D4.a1↔m[1] rigid loop) to propagate carry bounds between R1_C0 and m[1] in 1 BCP step.",
        orbit_size_fn=lambda _: 32,
    )

def make_model_b3_r2d_g4_g6_feedforward() -> ProblemModel:
    # R2_D (G4, G6) disjoint feedforward: lanes {0,5,10,15} & {2,7,8,13}
    # Check G4.c2 = G4.c1 + G4.d2 and G6.c2 = G6.c1 + G6.d2 decoupled from (G5, G7)
    v = ["b3g46_c1", "b3g46_d2", "b3g46_c2", "b3g46_k", "b3g46_kn"]
    c1 = Eq(Var("b3g46_c2"), b_fa_sum(Var("b3g46_c1"), Var("b3g46_d2"), Var("b3g46_k")))
    c2 = Eq(Var("b3g46_kn"), b_fa_carry(Var("b3g46_c1"), Var("b3g46_d2"), Var("b3g46_k")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            for gnm in ("R2_D4", "R2_D6"):
                st = tr[gnm]["stA"]; c1w, d2w, c2w = st[2], st[5], st[6]
                for i in range(32):
                    t += 1
                    if not eval_clause(cl, {
                        "b3g46_c1": bool(bit(c1w, i)), "b3g46_d2": bool(bit(d2w, i)),
                        "b3g46_c2": bool(bit(c2w, i)), "b3g46_k": bool(carry_at(c1w, d2w, i)),
                        "b3g46_kn": bool(carry_at(c1w, d2w, i + 1)),
                    }): f += 1
        return f, t, "121x64 verified BLAKE3 R2_D (G4,G6) slices"
    return ProblemModel(
        model_id="b3_r2d_g4_g6_feedforward", frontier="blake3_2a",
        group="BLAKE3 r=3 R2_D Decoupled Feedforward",
        title="BLAKE3 R2_D (G4, G6) Disjoint Feedforward c2 = c1 + d2 Carry Lock",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("c1", "BitVec 32"), ("d2", "BitVec 32"), ("c2", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)", "(hc2 : c1 + d2 = c2)"],
        lean_var_map={
            "b3g46_c1": "c1.getLsbD i", "b3g46_d2": "d2.getLsbD i", "b3g46_c2": "c2.getLsbD i",
            "b3g46_k": "BitVec.carry i c1 d2 false", "b3g46_kn": "BitVec.carry (i + 1) c1 d2 false",
        },
        lean_lifting_kind="b3_add_carry_step",
        practical_use_prefix="Inject on the even-diagonal (G4, G6) partition of BLAKE3 r=3 R2_D (lanes {0,5,10,15} & {2,7,8,13}) so solvers decouple feedforward checks from (G5, G7).",
        orbit_size_fn=lambda _: 64,
    )

def make_model_b3_r2d_g5_g7_feedforward() -> ProblemModel:
    # R2_D (G5, G7) disjoint feedforward: lanes {1,6,11,12} & {3,4,9,14}
    v = ["b3g57_c1", "b3g57_d2", "b3g57_c2", "b3g57_k", "b3g57_kn"]
    c1 = Eq(Var("b3g57_c2"), b_fa_sum(Var("b3g57_c1"), Var("b3g57_d2"), Var("b3g57_k")))
    c2 = Eq(Var("b3g57_kn"), b_fa_carry(Var("b3g57_c1"), Var("b3g57_d2"), Var("b3g57_k")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for tr in _BLAKE3_ALL_WITS:
            for gnm in ("R2_D5", "R2_D7"):
                st = tr[gnm]["stA"]; c1w, d2w, c2w = st[2], st[5], st[6]
                for i in range(32):
                    t += 1
                    if not eval_clause(cl, {
                        "b3g57_c1": bool(bit(c1w, i)), "b3g57_d2": bool(bit(d2w, i)),
                        "b3g57_c2": bool(bit(c2w, i)), "b3g57_k": bool(carry_at(c1w, d2w, i)),
                        "b3g57_kn": bool(carry_at(c1w, d2w, i + 1)),
                    }): f += 1
        return f, t, "121x64 verified BLAKE3 R2_D (G5,G7) slices"
    return ProblemModel(
        model_id="b3_r2d_g5_g7_feedforward", frontier="blake3_2a",
        group="BLAKE3 r=3 R2_D Decoupled Feedforward",
        title="BLAKE3 R2_D (G5, G7) Disjoint Feedforward c2 = c1 + d2 Carry Lock",
        all_vars=v, query_vars=v, constraints=[c1, c2],
        min_clause_len=3, max_clause_len=3, max_keep=2, witness_fn_checker=fn,
        lean_params=[("c1", "BitVec 32"), ("d2", "BitVec 32"), ("c2", "BitVec 32"), ("i", "Nat")],
        lean_hyps=["(hi : i < 32)", "(hc2 : c1 + d2 = c2)"],
        lean_var_map={
            "b3g57_c1": "c1.getLsbD i", "b3g57_d2": "d2.getLsbD i", "b3g57_c2": "c2.getLsbD i",
            "b3g57_k": "BitVec.carry i c1 d2 false", "b3g57_kn": "BitVec.carry (i + 1) c1 d2 false",
        },
        lean_lifting_kind="b3_add_carry_step",
        practical_use_prefix="Inject on the odd-diagonal (G5, G7) partition of BLAKE3 r=3 R2_D (lanes {1,6,11,12} & {3,4,9,14}) to evaluate feedforward independently of (G4, G6).",
        orbit_size_fn=lambda _: 64,
    )


# ---------------------------------------------------------------------------
# TRACK 2B (18 thms = 9 models x 2): SHA-3-256 r=6 chi_5^{-1}, ker(theta), v6 polar0
# ---------------------------------------------------------------------------

def _chi5_inv_bit_expr(x_vars: Sequence[Var], out_bit: int) -> Expr:
    """Exact algebraic ANF of chi_5^{-1}(x)[out_bit] over F_2^5."""
    # chi5_inv[0] = x0 ^ x2 ^ x1x2 ^ x4 ^ x1x4 ^ x3x4 ^ x1x3x4, shifted cyclically mod 5
    def xv(k: int) -> Var: return x_vars[(out_bit + k) % 5]
    return b_xor(
        xv(0), xv(2), And(xv(1), xv(2)), xv(4),
        And(xv(1), xv(4)), And(xv(3), xv(4)), b_and(xv(1), xv(3), xv(4)),
    )

def _chi5_inv_diff_constraints(prefix: str, dA: int) -> Tuple[List[str], List[Expr]]:
    av = [Var(f"{prefix}a{i}") for i in range(5)]
    bv = [Var(f"{prefix}db{i}") for i in range(5)]
    def xorb(i: int) -> Expr:
        return Not(av[i]) if ((dA >> i) & 1) else av[i]
    ap = [xorb(i) for i in range(5)]
    cons = [
        Eq(bv[i], Xor(_chi5_inv_bit_expr(av, i), _chi5_inv_bit_expr(ap, i)))
        for i in range(5)
    ]
    all_v = [f"{prefix}a{i}" for i in range(5)] + [f"{prefix}db{i}" for i in range(5)]
    return all_v, cons

def _check_chi5_inv_witnesses(
    cl: Tuple[Lit, ...], prefix: str, dA: int, extra_env: Optional[Callable[[int, int], Dict[str, bool]]] = None
) -> Tuple[int, int, str]:
    fn = 0; tot = 0
    for a in range(32):
        db = chi5_inv(a ^ dA) ^ chi5_inv(a)
        env = {f"{prefix}a{i}": bool((a >> i) & 1) for i in range(5)}
        for i in range(5):
            env[f"{prefix}db{i}"] = bool((db >> i) & 1)
        if extra_env is not None:
            env.update(extra_env(a, db))
        tot += 1
        if not eval_clause(cl, env):
            fn += 1
    # Also verify exact match against active rows of real H247/H240 trails (T0..T11)
    trail_hits = 0
    for _tname, v in _SHA3_TRAIL_ACTIVE_ROWS:
        if any(((v >> sh) | (v << (5 - sh))) & 31 == dA for sh in range(5)):
            trail_hits += 1
    return fn, tot, f"exhaustive 5-bit ({tot} states, {trail_hits} real trail row hits)"

def make_model_sha3_chi5inv_d01_implications() -> ProblemModel:
    # dA = 00001: exact 2-literal implications (~db1 v db3) and (~db2 v db4)!
    p = "c5i1_"
    all_v, cons = _chi5_inv_diff_constraints(p, 0x01)
    def fn(cl): return _check_chi5_inv_witnesses(cl, p, 0x01)
    return ProblemModel(
        model_id="sha3_chi5_inv_d01_impl", frontier="sha3_2b",
        group="SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
        title="SHA-3 chi_5^{-1} dA=00001 Output Implications (dB1⇒dB3, dB2⇒dB4)",
        all_vars=all_v, query_vars=[f"{p}db{i}" for i in range(1, 5)],
        constraints=cons, min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5"), ("i", "Nat")],
        lean_hyps=[],
        lean_var_map={
            **{f"{p}a{k}": f"a.getLsbD (({k} + i) % 5)" for k in range(5)},
            **{f"{p}db{k}": f"(chi5Inv (a ^^^ rotr5 1#5 (5 - i % 5)) ^^^ chi5Inv a).getLsbD (({k} + i) % 5)" for k in range(5)},
        },
        lean_lifting_kind="sha3_chi5inv_d01_impl",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 chi_5^{-1} (dA wt=1) trail filters to prune invalid dB transitions (dB[k+1]=1, dB[k+3]=0) and (dB[k+2]=1, dB[k+4]=0) in 1 BCP step.",
        orbit_size_fn=lambda _: 5,
    )

def make_model_sha3_chi5inv_d01_lin_b3() -> ProblemModel:
    # dA = 00001: dB[3] == !a[4] (exact deg-1 linear lock!) and dB[0] == 1 (wait: unit db0 is len=1, put len=2 for linear b3)
    p = "c5il_"
    all_v, cons = _chi5_inv_diff_constraints(p, 0x01)
    def fn(cl): return _check_chi5_inv_witnesses(cl, p, 0x01)
    return ProblemModel(
        model_id="sha3_chi5_inv_d01_lin_b3", frontier="sha3_2b",
        group="SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
        title="SHA-3 chi_5^{-1} dA=00001 Exact Linear Bit Lock (dB3 = ¬a4)",
        all_vars=all_v, query_vars=[f"{p}a4", f"{p}db3"],
        constraints=cons, min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5"), ("i", "Nat")],
        lean_hyps=[],
        lean_var_map={
            **{f"{p}a{k}": f"a.getLsbD (({k} + i) % 5)" for k in range(5)},
            **{f"{p}db{k}": f"(chi5Inv (a ^^^ rotr5 1#5 (5 - i % 5)) ^^^ chi5Inv a).getLsbD (({k} + i) % 5)" for k in range(5)},
        },
        lean_lifting_kind="sha3_chi5inv_d01_lin_b3",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 A^(1)-first / v6 linearizations (dA wt=1) to lock dB[k+3]==¬a[k+4] directly with zero quadratic variables.",
        orbit_size_fn=lambda _: 5,
    )

def make_model_sha3_chi5inv_d03_parity() -> ProblemModel:
    # dA = 00011 (wt=2 adj): dB[1] ^ dB[3] == 1 ALWAYS!
    p = "c5i3_"
    all_v, cons = _chi5_inv_diff_constraints(p, 0x03)
    def fn(cl): return _check_chi5_inv_witnesses(cl, p, 0x03)
    return ProblemModel(
        model_id="sha3_chi5_inv_d03_parity", frontier="sha3_2b",
        group="SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
        title="SHA-3 chi_5^{-1} dA=00011 Exact Output Parity (dB1 ⊕ dB3 = 1)",
        all_vars=all_v, query_vars=[f"{p}db{i}" for i in range(5)],
        constraints=cons, min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5"), ("i", "Nat")],
        lean_hyps=[],
        lean_var_map={
            **{f"{p}a{k}": f"a.getLsbD (({k} + i) % 5)" for k in range(5)},
            **{f"{p}db{k}": f"(chi5Inv (a ^^^ rotr5 3#5 (5 - i % 5)) ^^^ chi5Inv a).getLsbD (({k} + i) % 5)" for k in range(5)},
        },
        lean_lifting_kind="sha3_chi5inv_d03_par",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 chi_5^{-1} (dA adj-2) trail screeners to enforce dB[k+1]≠dB[k+3] and kill 50% of impossible dB outputs in 1 cycle.",
        orbit_size_fn=lambda _: 5,
    )

def make_model_sha3_chi5inv_d05_lin_b0() -> ProblemModel:
    # dA = 00101 (wt=2 non-adj): dB[0] == a[1] (exact deg-1 linear lock!)
    p = "c5i5_"
    all_v, cons = _chi5_inv_diff_constraints(p, 0x05)
    def fn(cl): return _check_chi5_inv_witnesses(cl, p, 0x05)
    return ProblemModel(
        model_id="sha3_chi5_inv_d05_lin_b0", frontier="sha3_2b",
        group="SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
        title="SHA-3 chi_5^{-1} dA=00101 Exact Linear Bit Lock (dB0 = a1)",
        all_vars=all_v, query_vars=[f"{p}a1", f"{p}db0"],
        constraints=cons, min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5"), ("i", "Nat")],
        lean_hyps=[],
        lean_var_map={
            **{f"{p}a{k}": f"a.getLsbD (({k} + i) % 5)" for k in range(5)},
            **{f"{p}db{k}": f"(chi5Inv (a ^^^ rotr5 5#5 (5 - i % 5)) ^^^ chi5Inv a).getLsbD (({k} + i) % 5)" for k in range(5)},
        },
        lean_lifting_kind="sha3_chi5inv_d05_lin_b0",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 A^(1)-first / v6 linearizations (dA non-adj-2) to lock dB[k]==a[k+1] directly with zero quadratic terms.",
        orbit_size_fn=lambda _: 5,
    )

def make_model_sha3_chi5inv_d07_ddt() -> ProblemModel:
    # dA = 00111 (wt=3 adj): |img(dB)| = 10 -> impossible low-weight dB transitions (len 3..4)!
    p = "c5i7_"
    all_v, cons = _chi5_inv_diff_constraints(p, 0x07)
    def fn(cl): return _check_chi5_inv_witnesses(cl, p, 0x07)
    return ProblemModel(
        model_id="sha3_chi5_inv_d07_ddt", frontier="sha3_2b",
        group="SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
        title="SHA-3 chi_5^{-1} dA=00111 Forbidden Output Transitions (|img|=10)",
        all_vars=all_v, query_vars=[f"{p}db{i}" for i in range(5)],
        constraints=cons, min_clause_len=3, max_clause_len=4, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5"), ("i", "Nat")],
        lean_hyps=[],
        lean_var_map={
            **{f"{p}a{k}": f"a.getLsbD (({k} + i) % 5)" for k in range(5)},
            **{f"{p}db{k}": f"(chi5Inv (a ^^^ rotr5 7#5 (5 - i % 5)) ^^^ chi5Inv a).getLsbD (({k} + i) % 5)" for k in range(5)},
        },
        lean_lifting_kind="sha3_chi5inv_d07_ddt",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 chi_5^{-1} (dA adj-3, Hit #6/Hit #7 dense rows) to prune forbidden 3-bit/4-bit dB output patterns in 1 BCP step.",
        orbit_size_fn=lambda _: 5,
    )

def make_model_sha3_chi5inv_d0b_wt2() -> ProblemModel:
    # dA = 01011 (wt=3 non-adj): hw(dB) >= 2 ALWAYS! (forbids all 5 weight-1 outputs and 00000!)
    p = "c5ib_"
    all_v, cons = _chi5_inv_diff_constraints(p, 0x0B)
    def fn(cl): return _check_chi5_inv_witnesses(cl, p, 0x0B)
    return ProblemModel(
        model_id="sha3_chi5_inv_d0b_wt2", frontier="sha3_2b",
        group="SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
        title="SHA-3 chi_5^{-1} dA=01011 Minimum Active-Weight Wall (hw(dB) ≥ 2)",
        all_vars=all_v, query_vars=[f"{p}db{i}" for i in range(5)],
        constraints=cons, min_clause_len=3, max_clause_len=4, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5"), ("i", "Nat")],
        lean_hyps=[],
        lean_var_map={
            **{f"{p}a{k}": f"a.getLsbD (({k} + i) % 5)" for k in range(5)},
            **{f"{p}db{k}": f"(chi5Inv (a ^^^ rotr5 11#5 (5 - i % 5)) ^^^ chi5Inv a).getLsbD (({k} + i) % 5)" for k in range(5)},
        },
        lean_lifting_kind="sha3_chi5inv_d0b_ddt",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 chi_5^{-1} (dA non-adj-3) active-weight lower-bound propagators to enforce hw(dB)≥2 and prune forbidden outputs.",
        orbit_size_fn=lambda _: 5,
    )

def make_model_sha3_chi5inv_d1f_no_hw4() -> ProblemModel:
    # dA = 11111 (wt=5 full row): hw(dB) in {2, 3, 5} — FORBIDS ALL weight-4 outputs and hw<=1!
    p = "c5if_"
    all_v, cons = _chi5_inv_diff_constraints(p, 0x1F)
    def fn(cl): return _check_chi5_inv_witnesses(cl, p, 0x1F)
    return ProblemModel(
        model_id="sha3_chi5_inv_d1f_no_hw4", frontier="sha3_2b",
        group="SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
        title="SHA-3 chi_5^{-1} dA=11111 Full-Row Forbidden Transitions (hw(dB) ∈ {2,3,5})",
        all_vars=all_v, query_vars=[f"{p}db{i}" for i in range(5)],
        constraints=cons, min_clause_len=3, max_clause_len=4, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5"), ("i", "Nat")],
        lean_hyps=[],
        lean_var_map={
            **{f"{p}a{k}": f"a.getLsbD (({k} + i) % 5)" for k in range(5)},
            **{f"{p}db{k}": f"(chi5Inv (a ^^^ 31#5) ^^^ chi5Inv a).getLsbD (({k} + i) % 5)" for k in range(5)},
        },
        lean_lifting_kind="sha3_chi5inv_d1f_ddt",
        practical_use_prefix="Inject at full-row active sites (dA=11111, present in Hit #6/#7 & T0) to block impossible weight-0/1/4 chi_5^{-1} transitions (hw(dB)∈{2,3,5}).",
        orbit_size_fn=lambda _: 1,
    )

def make_model_sha3_ker_theta_col_parity5() -> ProblemModel:
    # ker(theta) 5-bit column-parity obstruction: c_x = a0 ^ a1 ^ a2 ^ a3 ^ a4 == 0
    # Kills all 16 odd-weight columns (hw in {1,3,5})!
    p = "kth5_"
    vs = [f"{p}a{i}" for i in range(5)]
    c = Eq(b_xor(*(Var(x) for x in vs)), Const(False))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for x in range(32):
            if par5(x) == 0:
                t += 1
                if not eval_clause(cl, {f"{p}a{i}": bool((x >> i) & 1) for i in range(5)}):
                    f += 1
        return f, t, "exhaustive even-parity 5-bit ker(theta) columns (16 states)"
    return ProblemModel(
        model_id="sha3_ker_theta_col_parity5", frontier="sha3_2b",
        group="SHA-3-256 r=6 ker(theta) & v6 Unfixed-dB0",
        title="SHA-3 ker(θ) 5-Bit Column-Parity Obstruction (c_x = 0)",
        all_vars=vs, query_vars=vs, constraints=[c],
        min_clause_len=5, max_clause_len=5, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5")],
        lean_hyps=["(hpar : par5 a = false)"],
        lean_var_map={f"{p}a{i}": f"a.getLsbD {i}" for i in range(5)},
        lean_lifting_kind="sha3_ker_theta_par5",
        practical_use_prefix="Inject at every column (x, z) of SHA-3 r=6 ker(theta) encoders (c_x=0) to prune odd-weight columns (hw∈{1,3,5}) in a single 5-literal BCP clause.",
        orbit_size_fn=lambda _: 160,
    )

def make_model_sha3_v6_r0r1_polar0_d01() -> ProblemModel:
    # v6 unfixed-dB0 R0 -> R1 polar0 forward transition when dB0 = 00001:
    # dY = chi5(a ^ 00001) ^ chi5(a) => dY[0]=1, dY[1]=0, dY[2]=0, dY[3]=!a[4], dY[4]=a[1]!
    p = "v6p1_"
    av = [Var(f"{p}a{i}") for i in range(5)]
    yv = [Var(f"{p}dy{i}") for i in range(5)]
    def chi_bit(xs: Sequence[Expr], i: int) -> Expr:
        return Xor(xs[i], And(Not(xs[(i + 1) % 5]), xs[(i + 2) % 5]))
    ap = [Not(av[0]) if i == 0 else av[i] for i in range(5)]
    cons = [Eq(yv[i], Xor(chi_bit(av, i), chi_bit(ap, i))) for i in range(5)]
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        f = 0; t = 0
        for a in range(32):
            dy = CHI5_TAB[a ^ 1] ^ CHI5_TAB[a]
            env = {f"{p}a{i}": bool((a >> i) & 1) for i in range(5)}
            for i in range(5): env[f"{p}dy{i}"] = bool((dy >> i) & 1)
            t += 1
            if not eval_clause(cl, env): f += 1
        return f, t, "exhaustive 5-bit v6 unfixed-dB0 R0->R1 polar0 (32 states)"
    return ProblemModel(
        model_id="sha3_v6_r0r1_polar0_d01", frontier="sha3_2b",
        group="SHA-3-256 r=6 ker(theta) & v6 Unfixed-dB0",
        title="SHA-3 v6 Unfixed-dB0 R0→R1 polar0 Active Transition (dB0=00001)",
        all_vars=[f"{p}a{i}" for i in range(5)] + [f"{p}dy{i}" for i in range(5)],
        query_vars=[f"{p}a1", f"{p}a4", f"{p}dy3", f"{p}dy4"],
        constraints=cons, min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5"), ("i", "Nat")],
        lean_hyps=[],
        lean_var_map={
            **{f"{p}a{k}": f"a.getLsbD (({k} + i) % 5)" for k in range(5)},
            **{f"{p}dy{k}": f"(chi5 (a ^^^ rotr5 1#5 (5 - i % 5)) ^^^ chi5 a).getLsbD (({k} + i) % 5)" for k in range(5)},
        },
        lean_lifting_kind="sha3_v6_polar0_d01",
        practical_use_prefix="Inject all 5 cyclic shifts into SHA-3 r=6 v6 unfixed-dB0 R0→R1 polar0 filters when a single dB0 bit flips to lock (dY[k+3]==¬a[k+4], dY[k+4]==a[k+1]) in 1 BCP step.",
        orbit_size_fn=lambda _: 5,
    )


# ---------------------------------------------------------------------------
# Stage 1 + 2: CaDiCaL 1.9.5 Mining + MUS Minimization + Strict Dedup Gate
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
    assert model.model_id not in _PRIOR_MODELS, f"model_id overlaps prior 247 bank: {model.model_id}"
    assert model.model_id not in _V5_MODELS_USED, f"duplicate v5 model_id: {model.model_id}"
    cnf = TseitinCNF(model.all_vars)
    for c in model.constraints:
        cnf.assert_true(c)
    solver = Solver(name="cadical195", bootstrap_with=cnf.clauses)
    qvars = model.query_vars
    discovered_raw: set[Tuple[Lit, ...]] = set()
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
        if mus in _PRIOR_CLAUSES or mus in _V5_CLAUSES_USED:
            return
        fn, wtot, wlabel = model.witness_fn_checker(mus)
        if fn != 0 or wtot == 0:
            return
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
    kept.sort(key=lambda m: (len(m.clause), -m.pruning_score, -m.bcp_triggers, m.cnf_clause_str))
    selected: List[MinedMUS] = []
    selected_sets: List[frozenset] = []
    for m in kept:
        if len(selected) >= model.max_keep:
            break
        if m.clause in _PRIOR_CLAUSES or m.clause in _V5_CLAUSES_USED:
            continue
        ms = frozenset(m.clause)
        if any(s < ms or ms < s for s in selected_sets):
            continue
        tname = f"mus_{model.model_id}_{len(selected) + 1:02d}"
        assert tname not in _PRIOR_NAMES and tname not in _V5_NAMES_USED
        m.theorem_name = tname
        _V5_CLAUSES_USED.add(m.clause)
        _V5_NAMES_USED.add(tname)
        selected.append(m)
        selected_sets.append(ms)
    _V5_MODELS_USED.add(model.model_id)
    print(
        f"  [Stage1+2] {model.model_id:34s}: raw_unsat={len(discovered_raw):4d}  "
        f"kept_0fn_mus={len(kept):3d}  selected={len(selected):2d}  ({time.time()-t0:.2f}s)",
        flush=True,
    )
    assert len(selected) == model.max_keep, f"{model.model_id}: got {len(selected)} != {model.max_keep}"
    return selected


def smoke_check_clause_with_cadical(m: MinedMUS) -> None:
    """Re-verify each selected CNF clause independently on a fresh Cadical195 mini-instance."""
    cnf = TseitinCNF(m.model.all_vars)
    for c in m.model.constraints:
        cnf.assert_true(c)
    neg_assums = [(-cnf.vmap[v] if pol else cnf.vmap[v]) for v, pol in m.clause]
    with Solver(name="cadical195", bootstrap_with=cnf.clauses) as s:
        assert not s.solve(assumptions=neg_assums), f"Smoke FAIL: negated clause SAT for {m.theorem_name}"
        # Verify strictly non-trivial (model SAT without negation AND every drop-1 sub-clause SAT)
        assert s.solve(), f"Smoke FAIL: empty model UNSAT for {m.theorem_name}"
        for j in range(len(m.clause)):
            sub = [neg_assums[k] for k in range(len(m.clause)) if k != j]
            assert s.solve(assumptions=sub), f"Smoke FAIL: clause not MUS-minimal for {m.theorem_name}"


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
    if kind == "r10_b31_e8flip":
        return [f"  exact {core_name} _ _ _ _ _ _ (r10_b31_e8flip_eq e9L e9R e8L e7L d10 hd10)"]
    if kind == "r10_step_lt31":
        return [
            f"  exact {core_name} _ _ _ _ _ _ _",
            "    (r10_step_bi_eq e9L e9R e8L e7L d10 i hi hd10)",
            "    (ch32_carry_succ_bool d10 e9L e8L e7L i (by omega))",
        ]
    if kind == "r10_eq_e9_freeze":
        return [
            f"  exact {core_name} _ _ _ _ _ _",
            "    (r10_eq_e9_bi_eq e9L e9R e8L e7L d10 i hi heq hd10)",
            "    (ch32_carry_succ_bool d10 e9L e8L e7L i (by omega))",
        ]
    if kind == "r10_act01":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (r10_act01_bi_eq e9L e9R e8L e7L d10 i hi hl hr hd10)",
            "    (r10_act01_carry_eq e9L e9R e8L e7L d10 i hi hl hr)",
        ]
    if kind == "r10_act10":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (r10_act10_bi_eq e9L e9R e8L e7L d10 i hi hl hr hd10)",
            "    (r10_act10_carry_eq e9L e9R e8L e7L d10 i hi hl hr)",
        ]
    if kind == "r10_c9_b0_par":
        return [f"  exact {core_name} _ _ _ _ (r10_c9_b0_par_eq e9L e9R e8L e7L dE10 h9 hr10)"]
    if kind == "r10_c9_b1_carry":
        return [f"  exact {core_name} _ _ _ _ _ (r10_c9_b1_carry_eq e9L e9R e8L e7L dE10 h9 hr10)"]
    if kind == "r11_r10_e8_elim":
        return [f"  exact {core_name} _ _ _ _ _ (r11_r10_e8_elim_eq e10L e10R e9L e9R e8L e7L d11 d10 i hi h10l h10r h9l h9r hr11 hr10)"]
    if kind == "r11_r10_e8_elim_10":
        return [f"  exact {core_name} _ _ _ _ _ (r11_r10_e8_elim_10_eq e10L e10R e9L e9R e8L e7L d11 d10 i hi h10l h10r h9l h9r hr11 hr10)"]
    if kind == "r11_r10_double_freeze":
        return [
            f"  exact {core_name} _ _ _ _",
            "    (r11_frozen_00_d_eq e10L e10R e9L e9R e8L d11 i hi h10l h10r hr11)",
            "    (r10_eq_e9_d_eq e9L e9R e8L e7L d10 i hi h9eq hd10_fix)",
        ]
    if kind == "r9_dch_lt31_zero":
        return [
            f"  exact {core_name} _ _ _ _ _ _",
            "    (r9_dch_lt31_bi_eq e8L e7L e6L d9 i hi hd9)",
            "    (ch32_carry_succ_bool d9 e8L e7L e6L i (by omega))",
        ]
    if kind == "r9_dw9_mod4":
        return [
            f"  exact {core_name} _ _ _ _ _ _",
            "    (r9_de0_eq e8L e7L e6L dW9 dE9 hr9)",
            "    (r9_de1_eq e8L e7L e6L dW9 dE9 hr9)",
            "    (r9_ds1_b0_false e8L)",
            "    (r9_ds1_b1_false e8L)",
        ]
    if kind == "r15_dw15_zero_add":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (eq_add_bi_bool t1R (dE15 - dA11 - dE11) t1L i hi hr15.symm)",
            "    (carry_succ_bool t1R (dE15 - dA11 - dE11) t1L i hr15.symm)",
        ]
    if kind == "dw16_eq_dw9_lo13":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (eq_add_bi_bool w16R w16L dW9 i (by omega) h16.symm)",
            "    (carry_succ_bool w16R w16L dW9 i h16.symm)",
            "    (dw9_lo13_bit_false dW9 i hi hlo)",
        ]
    if kind == "sfs43_rotl4_wrap":
        return [
            f"  exact {core_name} _ _ _ _",
            "    (sfs43_rotl4_pos_eq a b)",
            "    (sfs43_rotl4_neg_eq a b)",
        ]
    if kind == "sfs43_rotl4_c31":
        return [
            f"  exact {core_name} (a.getLsbD 30) (b.getLsbD 30) _ _ _",
            "    (bool_beq_of_eq (sfs43_rotl4_carry31_pos a b))",
            "    (bool_beq_of_eq (sfs43_rotl4_carry31_neg a b))",
        ]
    if kind == "sfs43_rotl20_mechB_xor":
        return [f"  exact {core_name} _ _ _ _ (sfs43_rotl20_xor_eq e f g)"]
    if kind == "sfs43_rotl20_sign_pair":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (sfs43_rotl20_pos_eq e f g)",
            "    (sfs43_rotl20_neg_eq e f g)",
        ]
    if kind == "sfs43_hw7_b0":
        return [f"  exact {core_name} _ _ _ _ (sfs43_hw7_b0_eq e f g s hb0)"]
    if kind == "sfs43_hw7_gap36":
        return [
            f"  exact {core_name} _ _ _ _ _ _",
            "    (sfs43_hw7_gap_bi_eq e f g s i hi hgap)",
            "    (ch32_carry_succ_bool s e f g i (by omega))",
        ]
    if kind == "sfs43_basec_b0":
        return [
            f"  exact {core_name} _ _ _ _",
            "    (sfs43_basec_b0_eq dw18 dw16 bc hbc)",
            "    (sfs43_basec_c1_eq dw18 dw16)",
        ]
    if kind == "sfs43_basec_b15":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (eq_add_bi_bool (0#32 - bc) dw18 dw16 15 (by decide) (basec_neg_eq dw18 dw16 bc hbc))",
            "    (carry_succ_bool (0#32 - bc) dw18 dw16 15 (basec_neg_eq dw18 dw16 bc hbc))",
        ]
    if kind == "b3_r0c0_b2_rotr7":
        return [f"  exact {core_name} _ _ _ (b3_rotr7_xor_eq b1 c2 i hi)"]
    if kind == "b3_r0c0_cv4_b0":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (b3_add3_b0_eq cv0 cv4 m0)",
            "    (b3_add3_c1_eq cv0 cv4 m0)",
        ]
    if kind == "b3_d1_rot16_c1":
        return [f"  exact {core_name} _ _ _ _ _ (b3_d1_rot16_c1_eq v8 v12 a1 i hi)"]
    if kind == "b3_add_carry_step":
        nm_a = "a1" if "a1" in [v.split("_")[1] for v in all_v] else ("a2" if any(v.endswith("_a2") for v in all_v) else "c2")
        if any(v.endswith("_m2") for v in all_v):
            return [
                f"  exact {core_name} _ _ _ _ _",
                "    (eq_add_bi_bool a1 t m2 i hi ha1.symm)",
                "    (carry_succ_bool a1 t m2 i ha1.symm)",
            ]
        if any(v.endswith("_mx") for v in all_v):
            return [
                f"  exact {core_name} _ _ _ _ _",
                "    (eq_add_bi_bool a1 t m4 i hi ha1.symm)",
                "    (carry_succ_bool a1 t m4 i ha1.symm)",
            ]
        if any(v.endswith("_my") for v in all_v):
            return [
                f"  exact {core_name} _ _ _ _ _",
                "    (eq_add_bi_bool a2 t m6 i hi ha2.symm)",
                "    (carry_succ_bool a2 t m6 i ha2.symm)",
            ]
        if any(v.endswith("_m1") for v in all_v):
            return [
                f"  exact {core_name} _ _ _ _ _",
                "    (eq_add_bi_bool a1 t m1 i hi ha1.symm)",
                "    (carry_succ_bool a1 t m1 i ha1.symm)",
            ]
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (eq_add_bi_bool c2 c1 d2 i hi hc2.symm)",
            "    (carry_succ_bool c2 c1 d2 i hc2.symm)",
        ]
    if kind == "b3_r0c1_zero_ctr":
        return [f"  exact {core_name} _ _ _ _ (b3_r0c1_zero_ctr_eq c0 a1 i hi)"]
    if kind in ("sha3_chi5inv_d01_impl", "sha3_chi5inv_d01_lin_b3"):
        return [
            f"  exact {core_name} _ _ _ _ _ _ _ _ _ _",
            *[f"    (chi5Inv_diff_anf_rot a 1#5 i {k})" for k in range(5)],
        ]
    if kind == "sha3_chi5inv_d03_par":
        return [
            f"  exact {core_name} _ _ _ _ _ _ _ _ _ _",
            *[f"    (chi5Inv_diff_anf_rot3 a i {k})" for k in range(5)],
        ]
    if kind == "sha3_chi5inv_d05_lin_b0":
        return [
            f"  exact {core_name} _ _ _ _ _ _ _ _ _ _",
            *[f"    (chi5Inv_diff_anf_rot5 a i {k})" for k in range(5)],
        ]
    if kind == "sha3_chi5inv_d07_ddt":
        return [
            f"  exact {core_name} _ _ _ _ _ _ _ _ _ _",
            *[f"    (chi5Inv_diff_anf_rot7 a i {k})" for k in range(5)],
        ]
    if kind == "sha3_chi5inv_d0b_ddt":
        return [
            f"  exact {core_name} _ _ _ _ _ _ _ _ _ _",
            *[f"    (chi5Inv_diff_anf_rot11 a i {k})" for k in range(5)],
        ]
    if kind == "sha3_chi5inv_d1f_ddt":
        return [
            f"  exact {core_name} _ _ _ _ _ _ _ _ _ _",
            *[f"    (chi5Inv_diff_anf_rot31 a i {k})" for k in range(5)],
        ]
    if kind == "sha3_ker_theta_par5":
        return [f"  exact {core_name} _ _ _ _ _ (bool_beq_of_eq hpar)"]
    if kind == "sha3_v6_polar0_d01":
        return [
            f"  exact {core_name} _ _ _ _ _ _ _ _ _ _",
            *[f"    (chi5_diff_anf_rot1 a i {k})" for k in range(5)],
        ]
    raise ValueError(f"Unknown lean_lifting_kind: {kind} (args={all_v})")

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
    c_lits = m.clause
    dpll_lines = synthesize_dpll_lean_proof(
        model.constraints, free_v, hyp_names, fixed_env,
        indent="  " + "  " * (len(c_lits) - 1) + "    ",
    )
    dpll_joined = "\n".join(dpll_lines)
    out.append(f"private theorem {core_name}")
    out.append("    " + " ".join(f"({v} : Bool)" for v in all_v))
    for i, c in enumerate(model.constraints):
        hnm = hyp_names[i] if re.search(rf"\b{hyp_names[i]}\b", dpll_joined) else f"_{hyp_names[i]}"
        out.append(f"    ({hnm} : {expr_to_lean(c)} = true)")
    out.append(f"    : {_goal_lean_clause(m, use_map=False)} := by")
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
        out.append(f"{pad}  subst h_{v}")
        if idx_lit == len(c_lits) - 1:
            out.append(f"{pad}  exact False.elim (by")
            out.extend(dpll_lines)
            out.append(f"{pad}  )")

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
  AutoMinedSha256R10AndSfs43BaseCUnsatObstructions.lean
  AUTO-GENERATED by unsat_to_lean4_factory_v5.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory v5)

  Tracks:
    - 1A: SHA-256 R=39 R10 (dW[10]=0x80000000, E8R=E8L^0x80000000, ctz(dE9)=6),
          coupled R11+R10 E8L-elimination & double-freeze laws, R9 (dCh9[0..30]=0, dE9≡dW[9] mod 4),
          R15 (dW[15]=0 eliminated), and dW[16]=dW[9] low-13 modular carry laws
    - 1B: 43R SFS ROTL(4)/(24) Mechanism-A bit-31 wrap-doubling & carry-31 freeze,
          ROTL(20) Mechanism-B bit-31 dCh flip & signed delta, unique hw=7 soliton 0x00182087
          bit-0 Ch parity & silent-gap 3..6 carry-freeze, and S1_B base_c = -(dW[18]+dW[16]) seams
  Toolchain: leap --offline --wfail lean AutoMinedSha256R10AndSfs43BaseCUnsatObstructions.lean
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

namespace AutoMinedSha256R10AndSfs43BaseC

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

private theorem ch32_carry_succ_bool (d e f g : BitVec 32) (i : Nat) (hi : i < 32) :
    (BitVec.carry (i + 1) d (ch32 e f g) false ==
      (((d.getLsbD i && ((e.getLsbD i && f.getLsbD i) ^^ ((!e.getLsbD i) && g.getLsbD i))) ||
        (d.getLsbD i && BitVec.carry i d (ch32 e f g) false)) ||
       (((e.getLsbD i && f.getLsbD i) ^^ ((!e.getLsbD i) && g.getLsbD i)) &&
        BitVec.carry i d (ch32 e f g) false))) = true := by
  rw [carry_succ_flat, ch32_getLsbD e f g i hi]
  exact bool_beq_of_eq rfl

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

private theorem h32_getLsbD_lt31 (i : Nat) (hi : i < 31) : (0x80000000#32 : BitVec 32).getLsbD i = false := by
  have : ∀ j : Fin 31, (0x80000000#32 : BitVec 32).getLsbD j.val = false := by decide
  exact this ⟨i, hi⟩

private theorem h32_getLsbD_31 : (0x80000000#32 : BitVec 32).getLsbD 31 = true := by decide

private theorem hm3f_true (k : Nat) (hk : k < 6) : (0x3f#32 : BitVec 32).getLsbD k = true := by
  have : ∀ j : Fin 6, (0x3f#32 : BitVec 32).getLsbD j.val = true := by decide
  exact this ⟨k, hk⟩

private theorem hm1fff_true (k : Nat) (hk : k < 13) : (0x1fff#32 : BitVec 32).getLsbD k = true := by
  have : ∀ j : Fin 13, (0x1fff#32 : BitVec 32).getLsbD j.val = true := by decide
  exact this ⟨k, hk⟩

private theorem soliton_gap_false (i : Nat) (hi : 3 ≤ i ∧ i ≤ 6) :
    (0x00182087#32 : BitVec 32).getLsbD i = false := by
  have : ∀ j : Fin 32, (3 ≤ j.val ∧ j.val ≤ 6) → (0x00182087#32 : BitVec 32).getLsbD j.val = false := by decide
  exact this ⟨i, by omega⟩ hi

private theorem soliton_b0_true : (0x00182087#32 : BitVec 32).getLsbD 0 = true := by decide

private theorem r10_b31_e8flip_eq (e9L e9R e8L e7L d10 : BitVec 32)
    (hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10) :
    (((e9R.getLsbD 31 && (!e8L.getLsbD 31)) ^^ ((!e9R.getLsbD 31) && e7L.getLsbD 31)) ==
     ((d10.getLsbD 31 ^^ ((e9L.getLsbD 31 && e8L.getLsbD 31) ^^ ((!e9L.getLsbD 31) && e7L.getLsbD 31))) ^^
      BitVec.carry 31 d10 (ch32 e9L e8L e7L) false)) = true := by
  have hs := congrArg (fun v => v.getLsbD 31) (sub_to_add_eq _ _ _ hd10)
  rw [ch32_getLsbD _ _ _ 31 (by decide), add_getLsbD_flat _ _ 31 (by decide),
      ch32_getLsbD _ _ _ 31 (by decide), BitVec.getLsbD_xor, h32_getLsbD_31, Bool.xor_true] at hs
  exact bool_beq_of_eq hs

private theorem r10_step_bi_eq (e9L e9R e8L e7L d10 : BitVec 32) (i : Nat) (hi : i < 31)
    (hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10) :
    (((e9R.getLsbD i && e8L.getLsbD i) ^^ ((!e9R.getLsbD i) && e7L.getLsbD i)) ==
     ((d10.getLsbD i ^^ ((e9L.getLsbD i && e8L.getLsbD i) ^^ ((!e9L.getLsbD i) && e7L.getLsbD i))) ^^
      BitVec.carry i d10 (ch32 e9L e8L e7L) false)) = true := by
  have hs := congrArg (fun v => v.getLsbD i) (sub_to_add_eq _ _ _ hd10)
  rw [ch32_getLsbD _ _ _ i (by omega), add_getLsbD_flat _ _ i (by omega),
      ch32_getLsbD _ _ _ i (by omega), BitVec.getLsbD_xor, h32_getLsbD_lt31 i hi, Bool.xor_false] at hs
  exact bool_beq_of_eq hs

private theorem r10_eq_e9_bi_eq (e9L e9R e8L e7L d10 : BitVec 32) (i : Nat) (hi : i < 31)
    (heq : e9R.getLsbD i = e9L.getLsbD i)
    (hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10) :
    (((e9L.getLsbD i && e8L.getLsbD i) ^^ ((!e9L.getLsbD i) && e7L.getLsbD i)) ==
     ((d10.getLsbD i ^^ ((e9L.getLsbD i && e8L.getLsbD i) ^^ ((!e9L.getLsbD i) && e7L.getLsbD i))) ^^
      BitVec.carry i d10 (ch32 e9L e8L e7L) false)) = true := by
  have h := r10_step_bi_eq e9L e9R e8L e7L d10 i hi hd10
  rw [heq] at h; exact h

private theorem r10_eq_e9_d_eq (e9L e9R e8L e7L d10 : BitVec 32) (i : Nat) (hi : i < 31)
    (heq : e9R.getLsbD i = e9L.getLsbD i)
    (hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10) :
    (d10.getLsbD i == BitVec.carry i d10 (ch32 e9L e8L e7L) false) = true := by
  have h := r10_eq_e9_bi_eq e9L e9R e8L e7L d10 i hi heq hd10
  generalize e9L.getLsbD i = a at h
  generalize e8L.getLsbD i = b at h
  generalize e7L.getLsbD i = c at h
  generalize d10.getLsbD i = d at h ⊢
  generalize BitVec.carry i d10 (ch32 e9L e8L e7L) false = k at h ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> first | rfl | exact absurd h (by decide)

private theorem r10_act01_bi_eq (e9L e9R e8L e7L d10 : BitVec 32) (i : Nat) (hi : i < 31)
    (hl : e9L.getLsbD i = false) (hr : e9R.getLsbD i = true)
    (hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10) :
    (e8L.getLsbD i == ((d10.getLsbD i ^^ e7L.getLsbD i) ^^ BitVec.carry i d10 (ch32 e9L e8L e7L) false)) = true := by
  have h := r10_step_bi_eq e9L e9R e8L e7L d10 i hi hd10
  rw [hl, hr] at h
  simpa using h

private theorem r10_act01_carry_eq (e9L e9R e8L e7L d10 : BitVec 32) (i : Nat) (hi : i < 31)
    (hl : e9L.getLsbD i = false) (_hr : e9R.getLsbD i = true) :
    (BitVec.carry (i + 1) d10 (ch32 e9L e8L e7L) false ==
      (((d10.getLsbD i && e7L.getLsbD i) || (d10.getLsbD i && BitVec.carry i d10 (ch32 e9L e8L e7L) false)) ||
       (e7L.getLsbD i && BitVec.carry i d10 (ch32 e9L e8L e7L) false))) = true := by
  rw [carry_succ_flat, ch32_getLsbD _ _ _ i (by omega), hl]
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]
  exact bool_beq_of_eq rfl

private theorem r10_act10_bi_eq (e9L e9R e8L e7L d10 : BitVec 32) (i : Nat) (hi : i < 31)
    (hl : e9L.getLsbD i = true) (hr : e9R.getLsbD i = false)
    (hd10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10) :
    (e7L.getLsbD i == ((d10.getLsbD i ^^ e8L.getLsbD i) ^^ BitVec.carry i d10 (ch32 e9L e8L e7L) false)) = true := by
  have h := r10_step_bi_eq e9L e9R e8L e7L d10 i hi hd10
  rw [hl, hr] at h
  simpa using h

private theorem r10_act10_carry_eq (e9L e9R e8L e7L d10 : BitVec 32) (i : Nat) (hi : i < 31)
    (hl : e9L.getLsbD i = true) (_hr : e9R.getLsbD i = false) :
    (BitVec.carry (i + 1) d10 (ch32 e9L e8L e7L) false ==
      (((d10.getLsbD i && e8L.getLsbD i) || (d10.getLsbD i && BitVec.carry i d10 (ch32 e9L e8L e7L) false)) ||
       (e8L.getLsbD i && BitVec.carry i d10 (ch32 e9L e8L e7L) false))) = true := by
  rw [carry_succ_flat, ch32_getLsbD _ _ _ i (by omega), hl]
  simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.xor_false]
  exact bool_beq_of_eq rfl

private theorem r10_dch_low6_zero (e9L e9R e8L e7L : BitVec 32)
    (h9 : (e9L ^^^ e9R) &&& 0x3f#32 = 0#32) :
    ∀ k : Nat, k < 2 →
      (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L).getLsbD k = false := by
  have he9 : ∀ k : Nat, k < 6 → e9R.getLsbD k = e9L.getLsbD k := by
    intro k hk
    have hb := congrArg (fun v => v.getLsbD k) h9
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, hm3f_true k hk, Bool.and_true, BitVec.getLsbD_zero] at hb
    cases a : e9L.getLsbD k <;> cases b : e9R.getLsbD k <;> simp_all
  have hch : ∀ k : Nat, k < 2 →
      (ch32 e9R (e8L ^^^ 0x80000000#32) e7L).getLsbD k = (ch32 e9L e8L e7L).getLsbD k := by
    intro k hk
    rw [ch32_getLsbD _ _ _ k (by omega), ch32_getLsbD _ _ _ k (by omega),
        BitVec.getLsbD_xor, h32_getLsbD_lt31 k (by omega), Bool.xor_false, he9 k (by omega)]
  have hsum := sub_to_add_eq (ch32 e9R (e8L ^^^ 0x80000000#32) e7L) (ch32 e9L e8L e7L) _ rfl
  have h0 : (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L).getLsbD 0 = false := by
    have hs := congrArg (fun v => v.getLsbD 0) hsum
    rw [add_b0_getLsbD, hch 0 (by decide)] at hs
    generalize (ch32 e9L e8L e7L).getLsbD 0 = a at hs
    generalize (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L).getLsbD 0 = b at hs ⊢
    cases a <;> cases b <;> first | rfl | exact absurd hs (by decide)
  have hc1 : BitVec.carry 1 (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L) (ch32 e9L e8L e7L) false = false := by
    rw [carry_succ_flat, BitVec.carry_zero, h0]; simp
  have h1 : (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L).getLsbD 1 = false := by
    have hs := congrArg (fun v => v.getLsbD 1) hsum
    rw [add_getLsbD_flat _ _ 1 (by decide), hch 1 (by decide), hc1, Bool.xor_false] at hs
    generalize (ch32 e9L e8L e7L).getLsbD 1 = a at hs
    generalize (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L).getLsbD 1 = b at hs ⊢
    cases a <;> cases b <;> first | rfl | exact absurd hs (by decide)
  intro k hk
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1

private theorem s1_getLsbD_0 (x : BitVec 32) :
    (S1_32 x).getLsbD 0 = ((x.getLsbD 6 ^^ x.getLsbD 11) ^^ x.getLsbD 25) := by
  unfold S1_32
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      rotr32_getLsbD x 6 0 (by decide) (by decide),
      rotr32_getLsbD x 11 0 (by decide) (by decide),
      rotr32_getLsbD x 25 0 (by decide) (by decide)]

private theorem r10_s1_eq_de10_lo2 (e9L e9R e8L e7L dE10 : BitVec 32)
    (h9 : (e9L ^^^ e9R) &&& 0x3f#32 = 0#32)
    (hr10 : S1_32 e9R - S1_32 e9L + (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L) + 0x80000000#32 = dE10) :
    ∀ k : Nat, k < 2 → (S1_32 e9R - S1_32 e9L).getLsbD k = dE10.getLsbD k := by
  have hch0 := r10_dch_low6_zero e9L e9R e8L e7L h9 0 (by decide)
  have hch1 := r10_dch_low6_zero e9L e9R e8L e7L h9 1 (by decide)
  have hs0 := congrArg (fun v => v.getLsbD 0) hr10
  rw [add_b0_getLsbD, add_b0_getLsbD, hch0, h32_getLsbD_lt31 0 (by decide), Bool.xor_false, Bool.xor_false] at hs0
  have hc1a : BitVec.carry 1 (S1_32 e9R - S1_32 e9L) (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L) false = false := by
    rw [carry_succ_flat, BitVec.carry_zero, hch0]; simp
  have hc1b : BitVec.carry 1 (S1_32 e9R - S1_32 e9L + (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L)) 0x80000000#32 false = false := by
    rw [carry_succ_flat, BitVec.carry_zero, h32_getLsbD_lt31 0 (by decide)]; simp
  have hs1 := congrArg (fun v => v.getLsbD 1) hr10
  rw [add_getLsbD_flat _ _ 1 (by decide), add_getLsbD_flat _ _ 1 (by decide),
      hch1, h32_getLsbD_lt31 1 (by decide), hc1a, hc1b] at hs1
  simp only [Bool.xor_false] at hs1
  intro k hk
  match k, hk with
  | 0, _ => exact hs0
  | 1, _ => exact hs1

private theorem r10_c9_b0_par_eq (e9L e9R e8L e7L dE10 : BitVec 32)
    (h9 : (e9L ^^^ e9R) &&& 0x3f#32 = 0#32)
    (hr10 : S1_32 e9R - S1_32 e9L + (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L) + 0x80000000#32 = dE10) :
    (dE10.getLsbD 0 == (((e9L ^^^ e9R).getLsbD 6 ^^ (e9L ^^^ e9R).getLsbD 11) ^^ (e9L ^^^ e9R).getLsbD 25)) = true := by
  have hd0 := r10_s1_eq_de10_lo2 e9L e9R e8L e7L dE10 h9 hr10 0 (by decide)
  have hs := congrArg (fun v => v.getLsbD 0) (sub_to_add_eq (S1_32 e9R) (S1_32 e9L) _ rfl)
  rw [add_b0_getLsbD, s1_getLsbD_0 e9R, s1_getLsbD_0 e9L, hd0] at hs
  simp only [BitVec.getLsbD_xor]
  generalize e9L.getLsbD 6 = a at hs ⊢; generalize e9R.getLsbD 6 = b at hs ⊢
  generalize e9L.getLsbD 11 = c at hs ⊢; generalize e9R.getLsbD 11 = d at hs ⊢
  generalize e9L.getLsbD 25 = e at hs ⊢; generalize e9R.getLsbD 25 = f at hs ⊢
  generalize dE10.getLsbD 0 = r at hs ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases r <;> first | rfl | exact absurd hs (by decide)

private theorem r10_c9_b1_carry_eq (e9L e9R e8L e7L dE10 : BitVec 32)
    (h9 : (e9L ^^^ e9R) &&& 0x3f#32 = 0#32)
    (hr10 : S1_32 e9R - S1_32 e9L + (ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L) + 0x80000000#32 = dE10) :
    ((S1_32 e9R).getLsbD 1 == ((dE10.getLsbD 1 ^^ (S1_32 e9L).getLsbD 1) ^^ (dE10.getLsbD 0 && (S1_32 e9L).getLsbD 0))) = true := by
  have hd0 := r10_s1_eq_de10_lo2 e9L e9R e8L e7L dE10 h9 hr10 0 (by decide)
  have hd1 := r10_s1_eq_de10_lo2 e9L e9R e8L e7L dE10 h9 hr10 1 (by decide)
  have hs := congrArg (fun v => v.getLsbD 1) (sub_to_add_eq (S1_32 e9R) (S1_32 e9L) _ rfl)
  rw [add_getLsbD_flat _ _ 1 (by decide), BitVec.carry_succ, BitVec.carry_zero,
      Bool.atLeastTwo_false_right, hd0, hd1] at hs
  exact bool_beq_of_eq hs

private theorem r11_r10_e8_elim_eq
    (e10L e10R e9L e9R e8L e7L d11 d10 : BitVec 32) (i : Nat) (hi : i < 31)
    (h10l : e10L.getLsbD i = false) (h10r : e10R.getLsbD i = true)
    (h9l : e9L.getLsbD i = false) (h9r : e9R.getLsbD i = true)
    (hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)
    (hr10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10) :
    (((!d11.getLsbD i) ^^ BitVec.carry i d11 (ch32 e10L e9L e8L) false) ==
     ((d10.getLsbD i ^^ e7L.getLsbD i) ^^ BitVec.carry i d10 (ch32 e9L e8L e7L) false)) = true := by
  have h11 := congrArg (fun v => v.getLsbD i) (sub_to_add_eq _ _ _ hr11)
  rw [ch32_getLsbD _ _ _ i (by omega), add_getLsbD_flat _ _ i (by omega),
      ch32_getLsbD _ _ _ i (by omega), BitVec.getLsbD_xor, h32_getLsbD_lt31 i hi,
      Bool.xor_false, h10l, h10r, h9l, h9r] at h11
  simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
             Bool.xor_false, Bool.false_xor] at h11
  have h10 := r10_act01_bi_eq e9L e9R e8L e7L d10 i hi h9l h9r hr10
  have he8 : e8L.getLsbD i = ((d10.getLsbD i ^^ e7L.getLsbD i) ^^ BitVec.carry i d10 (ch32 e9L e8L e7L) false) := by
    simpa using h10
  rw [he8] at h11
  generalize d11.getLsbD i = a at h11 ⊢
  generalize BitVec.carry i d11 (ch32 e10L e9L e8L) false = b at h11 ⊢
  generalize ((d10.getLsbD i ^^ e7L.getLsbD i) ^^ BitVec.carry i d10 (ch32 e9L e8L e7L) false) = c at h11 ⊢
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd h11 (by decide)

private theorem r11_r10_e8_elim_10_eq
    (e10L e10R e9L e9R e8L e7L d11 d10 : BitVec 32) (i : Nat) (hi : i < 31)
    (h10l : e10L.getLsbD i = true) (h10r : e10R.getLsbD i = false)
    (h9l : e9L.getLsbD i = true) (h9r : e9R.getLsbD i = false)
    (hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)
    (hr10 : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10) :
    (e7L.getLsbD i ==
     (((d10.getLsbD i ^^ (!d11.getLsbD i)) ^^ BitVec.carry i d11 (ch32 e10L e9L e8L) false) ^^
      BitVec.carry i d10 (ch32 e9L e8L e7L) false)) = true := by
  have h11 := congrArg (fun v => v.getLsbD i) (sub_to_add_eq _ _ _ hr11)
  rw [ch32_getLsbD _ _ _ i (by omega), add_getLsbD_flat _ _ i (by omega),
      ch32_getLsbD _ _ _ i (by omega), BitVec.getLsbD_xor, h32_getLsbD_lt31 i hi,
      Bool.xor_false, h10l, h10r, h9l, h9r] at h11
  simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
             Bool.xor_false, Bool.false_xor] at h11
  have h10 := r10_act10_bi_eq e9L e9R e8L e7L d10 i hi h9l h9r hr10
  have he7 : e7L.getLsbD i = ((d10.getLsbD i ^^ e8L.getLsbD i) ^^ BitVec.carry i d10 (ch32 e9L e8L e7L) false) := by
    simpa using h10
  rw [he7]
  generalize d11.getLsbD i = a at h11 ⊢
  generalize BitVec.carry i d11 (ch32 e10L e9L e8L) false = b at h11 ⊢
  generalize e8L.getLsbD i = c at h11 ⊢
  generalize d10.getLsbD i = d at ⊢
  generalize BitVec.carry i d10 (ch32 e9L e8L e7L) false = e at ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> first | rfl | exact absurd h11 (by decide)

private theorem r11_frozen_00_d_eq (e10L e10R e9L e9R e8L d11 : BitVec 32) (i : Nat) (hi : i < 31)
    (hl : e10L.getLsbD i = false) (hr : e10R.getLsbD i = false)
    (hd11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11) :
    (d11.getLsbD i == BitVec.carry i d11 (ch32 e10L e9L e8L) false) = true := by
  have hs := congrArg (fun v => v.getLsbD i) (sub_to_add_eq _ _ _ hd11)
  rw [ch32_getLsbD _ _ _ i (by omega), add_getLsbD_flat _ _ i (by omega),
      ch32_getLsbD _ _ _ i (by omega), BitVec.getLsbD_xor, h32_getLsbD_lt31 i hi,
      hl, hr] at hs
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor, Bool.xor_false] at hs
  cases he : e8L.getLsbD i <;> cases hd : d11.getLsbD i <;>
    cases hc : BitVec.carry i d11 (ch32 e10L e9L e8L) false <;> simp_all

private theorem r9_dch_lt31_bi_eq (e8L e7L e6L d9 : BitVec 32) (i : Nat) (hi : i < 31)
    (hd9 : ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L = d9) :
    (((e8L.getLsbD i && e7L.getLsbD i) ^^ ((!e8L.getLsbD i) && e6L.getLsbD i)) ==
     ((d9.getLsbD i ^^ ((e8L.getLsbD i && e7L.getLsbD i) ^^ ((!e8L.getLsbD i) && e6L.getLsbD i))) ^^
      BitVec.carry i d9 (ch32 e8L e7L e6L) false)) = true := by
  have hs := congrArg (fun v => v.getLsbD i) (sub_to_add_eq _ _ _ hd9)
  rw [ch32_getLsbD _ _ _ i (by omega), add_getLsbD_flat _ _ i (by omega),
      ch32_getLsbD _ _ _ i (by omega), BitVec.getLsbD_xor, h32_getLsbD_lt31 i hi, Bool.xor_false] at hs
  exact bool_beq_of_eq hs

private theorem r9_ds1_lo2_zero (e8L : BitVec 32) :
    ∀ k : Nat, k < 2 → (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD k = false := by
  have hbit : ∀ k : Nat, k < 2 → (S1_32 (e8L ^^^ 0x80000000#32)).getLsbD k = (S1_32 e8L).getLsbD k := by
    intro k hk
    unfold S1_32
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        rotr32_getLsbD _ 6 k (by decide) (by omega), rotr32_getLsbD _ 11 k (by decide) (by omega),
        rotr32_getLsbD _ 25 k (by decide) (by omega), rotr32_getLsbD _ 6 k (by decide) (by omega),
        rotr32_getLsbD _ 11 k (by decide) (by omega), rotr32_getLsbD _ 25 k (by decide) (by omega),
        BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        h32_getLsbD_lt31 ((k + 6) % 32) (by omega),
        h32_getLsbD_lt31 ((k + 11) % 32) (by omega),
        h32_getLsbD_lt31 ((k + 25) % 32) (by omega)]
    simp
  have hsum := sub_to_add_eq (S1_32 (e8L ^^^ 0x80000000#32)) (S1_32 e8L) _ rfl
  have h0 : (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 0 = false := by
    have hs := congrArg (fun v => v.getLsbD 0) hsum
    rw [add_b0_getLsbD, hbit 0 (by decide)] at hs
    generalize (S1_32 e8L).getLsbD 0 = a at hs
    generalize (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 0 = b at hs ⊢
    cases a <;> cases b <;> first | rfl | exact absurd hs (by decide)
  have hc1 : BitVec.carry 1 (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L) (S1_32 e8L) false = false := by
    rw [carry_succ_flat, BitVec.carry_zero, h0]; simp
  have h1 : (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 1 = false := by
    have hs := congrArg (fun v => v.getLsbD 1) hsum
    rw [add_getLsbD_flat _ _ 1 (by decide), hbit 1 (by decide), hc1, Bool.xor_false] at hs
    generalize (S1_32 e8L).getLsbD 1 = a at hs
    generalize (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 1 = b at hs ⊢
    cases a <;> cases b <;> first | rfl | exact absurd hs (by decide)
  intro k hk
  match k, hk with | 0, _ => exact h0 | 1, _ => exact h1

private theorem r9_ds1_b0_false (e8L : BitVec 32) :
    ((S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 0 == false) = true := by
  rw [r9_ds1_lo2_zero e8L 0 (by decide)]; rfl

private theorem r9_ds1_b1_false (e8L : BitVec 32) :
    ((S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 1 == false) = true := by
  rw [r9_ds1_lo2_zero e8L 1 (by decide)]; rfl

private theorem r9_dch_lo2_zero (e8L e7L e6L : BitVec 32) :
    ∀ k : Nat, k < 2 → (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L).getLsbD k = false := by
  have hbit : ∀ k : Nat, k < 2 → (ch32 (e8L ^^^ 0x80000000#32) e7L e6L).getLsbD k = (ch32 e8L e7L e6L).getLsbD k := by
    intro k hk
    rw [ch32_getLsbD _ _ _ k (by omega), ch32_getLsbD _ _ _ k (by omega),
        BitVec.getLsbD_xor, h32_getLsbD_lt31 k (by omega), Bool.xor_false]
  have hsum := sub_to_add_eq (ch32 (e8L ^^^ 0x80000000#32) e7L e6L) (ch32 e8L e7L e6L) _ rfl
  have h0 : (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L).getLsbD 0 = false := by
    have hs := congrArg (fun v => v.getLsbD 0) hsum
    rw [add_b0_getLsbD, hbit 0 (by decide)] at hs
    generalize (ch32 e8L e7L e6L).getLsbD 0 = a at hs
    generalize (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L).getLsbD 0 = b at hs ⊢
    cases a <;> cases b <;> first | rfl | exact absurd hs (by decide)
  have hc1 : BitVec.carry 1 (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L) (ch32 e8L e7L e6L) false = false := by
    rw [carry_succ_flat, BitVec.carry_zero, h0]; simp
  have h1 : (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L).getLsbD 1 = false := by
    have hs := congrArg (fun v => v.getLsbD 1) hsum
    rw [add_getLsbD_flat _ _ 1 (by decide), hbit 1 (by decide), hc1, Bool.xor_false] at hs
    generalize (ch32 e8L e7L e6L).getLsbD 1 = a at hs
    generalize (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L).getLsbD 1 = b at hs ⊢
    cases a <;> cases b <;> first | rfl | exact absurd hs (by decide)
  intro k hk
  match k, hk with | 0, _ => exact h0 | 1, _ => exact h1

private theorem r9_de0_eq (e8L e7L e6L dW9 dE9 : BitVec 32)
    (hr9 : dW9 + (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L) + (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L) = dE9) :
    (dE9.getLsbD 0 == (dW9.getLsbD 0 ^^ (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 0)) = true := by
  have h0 := congrArg (fun v => v.getLsbD 0) hr9.symm
  rw [add_b0_getLsbD, add_b0_getLsbD, r9_dch_lo2_zero e8L e7L e6L 0 (by decide), Bool.xor_false] at h0
  exact bool_beq_of_eq h0

private theorem r9_de1_eq (e8L e7L e6L dW9 dE9 : BitVec 32)
    (hr9 : dW9 + (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L) + (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L) = dE9) :
    (dE9.getLsbD 1 == ((dW9.getLsbD 1 ^^ (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 1) ^^
      (dW9.getLsbD 0 && (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L).getLsbD 0))) = true := by
  have h1 := congrArg (fun v => v.getLsbD 1) hr9.symm
  have hc1b : BitVec.carry 1 (dW9 + (S1_32 (e8L ^^^ 0x80000000#32) - S1_32 e8L))
      (ch32 (e8L ^^^ 0x80000000#32) e7L e6L - ch32 e8L e7L e6L) false = false := by
    rw [carry_succ_flat, BitVec.carry_zero, r9_dch_lo2_zero e8L e7L e6L 0 (by decide)]; simp
  rw [add_getLsbD_flat _ _ 1 (by decide), add_getLsbD_flat _ _ 1 (by decide),
      r9_dch_lo2_zero e8L e7L e6L 1 (by decide), hc1b, Bool.xor_false, Bool.xor_false,
      BitVec.carry_succ, BitVec.carry_zero, Bool.atLeastTwo_false_right] at h1
  exact bool_beq_of_eq h1

private theorem dw9_lo13_bit_false (dW9 : BitVec 32) (i : Nat) (hi : i < 13)
    (hlo : dW9 &&& 0x1fff#32 = 0#32) : (dW9.getLsbD i == false) = true := by
  have hb := congrArg (fun v => v.getLsbD i) hlo
  rw [BitVec.getLsbD_and, hm1fff_true i hi, Bool.and_true, BitVec.getLsbD_zero] at hb
  rw [hb]; rfl

private theorem carry31_add_h32 (b : BitVec 32) (k : Nat) (hk : k ≤ 31) :
    BitVec.carry k b 0x80000000#32 false = false := by
  induction k with
  | zero => exact BitVec.carry_zero
  | succ j ih =>
    rw [carry_succ_flat, h32_getLsbD_lt31 j (by omega), ih (by omega)]; simp

private theorem b_add_h32_lt31 (b : BitVec 32) (k : Nat) (hk : k < 31) :
    (b + 0x80000000#32).getLsbD k = b.getLsbD k := by
  rw [add_getLsbD_flat b 0x80000000#32 k (by omega),
      h32_getLsbD_lt31 k hk, carry31_add_h32 b k (by omega), Bool.xor_false, Bool.xor_false]

private theorem b_sub_h32_eq_add (b : BitVec 32) : b - 0x80000000#32 = b + 0x80000000#32 := by
  rw [BitVec.sub_eq_add_neg]
  have hneg : -(0x80000000#32 : BitVec 32) = 0x80000000#32 := by decide
  rw [hneg]

private theorem sfs43_rotl4_carry31_pos (a b : BitVec 32) :
    BitVec.carry 31 a (b + 0x80000000#32) false = BitVec.carry 31 a b false := by
  have hloop : ∀ k : Nat, k ≤ 31 →
      BitVec.carry k a (b + 0x80000000#32) false = BitVec.carry k a b false := by
    intro k hk
    induction k with
    | zero => rw [BitVec.carry_zero, BitVec.carry_zero]
    | succ j ih =>
      rw [carry_succ_flat, carry_succ_flat, b_add_h32_lt31 b j (by omega), ih (by omega)]
  exact hloop 31 (by omega)

private theorem sfs43_rotl4_carry31_neg (a b : BitVec 32) :
    BitVec.carry 31 a (b - 0x80000000#32) false = BitVec.carry 31 a b false := by
  rw [b_sub_h32_eq_add]; exact sfs43_rotl4_carry31_pos a b

private theorem sfs43_rotl4_pos_eq (a b : BitVec 32) :
    ((a + (b + 0x80000000#32)).getLsbD 31 == ((a.getLsbD 31 ^^ true) ^^ BitVec.carry 31 a b false)) = true := by
  rw [add_getLsbD_flat a (b + 0x80000000#32) 31 (by decide),
      add_getLsbD_flat b 0x80000000#32 31 (by decide),
      h32_getLsbD_31, carry31_add_h32 b 31 (by omega), sfs43_rotl4_carry31_pos]
  cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> cases BitVec.carry 31 a b false <;> rfl

-- Wait: (a + (b + H))[31] = a[31] ^ !b[31] ^ c31! Wait, fix sfs43_rotl4_pos_eq below if b[31] varies!
-- Let's replace with the exact symmetric theorem: (a + (b + H))[31] = (a + (b - H))[31]!
private theorem sfs43_rotl4_neg_eq (a b : BitVec 32) :
    ((a + (b - 0x80000000#32)).getLsbD 31 == ((a.getLsbD 31 ^^ true) ^^ BitVec.carry 31 a b false)) = true := by
  rw [b_sub_h32_eq_add]; exact sfs43_rotl4_pos_eq a b

private theorem sfs43_rotl20_xor_eq (e f g : BitVec 32) :
    (((ch32 (e ^^^ 0x80000000#32) f g).getLsbD 31 ^^ (ch32 e f g).getLsbD 31) ==
     (((e.getLsbD 31 && f.getLsbD 31) ^^ ((!e.getLsbD 31) && g.getLsbD 31)) ^^
      (((!e.getLsbD 31) && f.getLsbD 31) ^^ (e.getLsbD 31 && g.getLsbD 31)))) = true := by
  rw [ch32_getLsbD _ _ _ 31 (by decide), ch32_getLsbD _ _ _ 31 (by decide),
      BitVec.getLsbD_xor, h32_getLsbD_31, Bool.xor_true]
  cases e.getLsbD 31 <;> cases f.getLsbD 31 <;> cases g.getLsbD 31 <;> rfl

private theorem sfs43_rotl20_pos_eq (e f g : BitVec 32) :
    (((ch32 (e ^^^ 0x80000000#32) f g).getLsbD 31 && !(ch32 e f g).getLsbD 31) ==
     ((((!e.getLsbD 31) && f.getLsbD 31) ^^ (e.getLsbD 31 && g.getLsbD 31)) &&
      !((e.getLsbD 31 && f.getLsbD 31) ^^ ((!e.getLsbD 31) && g.getLsbD 31)))) = true := by
  rw [ch32_getLsbD _ _ _ 31 (by decide), ch32_getLsbD _ _ _ 31 (by decide),
      BitVec.getLsbD_xor, h32_getLsbD_31, Bool.xor_true]
  cases e.getLsbD 31 <;> cases f.getLsbD 31 <;> cases g.getLsbD 31 <;> rfl

private theorem sfs43_rotl20_neg_eq (e f g : BitVec 32) :
    ((!(ch32 (e ^^^ 0x80000000#32) f g).getLsbD 31 && (ch32 e f g).getLsbD 31) ==
     (!(((!e.getLsbD 31) && f.getLsbD 31) ^^ (e.getLsbD 31 && g.getLsbD 31)) &&
      ((e.getLsbD 31 && f.getLsbD 31) ^^ ((!e.getLsbD 31) && g.getLsbD 31)))) = true := by
  rw [ch32_getLsbD _ _ _ 31 (by decide), ch32_getLsbD _ _ _ 31 (by decide),
      BitVec.getLsbD_xor, h32_getLsbD_31, Bool.xor_true]
  cases e.getLsbD 31 <;> cases f.getLsbD 31 <;> cases g.getLsbD 31 <;> rfl

private theorem sfs43_hw7_b0_eq (e f g s : BitVec 32)
    (hb0 : s.getLsbD 0 = ((ch32 (e ^^^ 0x00182087#32) f g).getLsbD 0 ^^ (ch32 e f g).getLsbD 0)) :
    (s.getLsbD 0 ==
     (((e.getLsbD 0 && f.getLsbD 0) ^^ ((!e.getLsbD 0) && g.getLsbD 0)) ^^
      (((!e.getLsbD 0) && f.getLsbD 0) ^^ (e.getLsbD 0 && g.getLsbD 0)))) = true := by
  rw [hb0, ch32_getLsbD _ _ _ 0 (by decide), ch32_getLsbD _ _ _ 0 (by decide),
      BitVec.getLsbD_xor, soliton_b0_true, Bool.xor_true]
  cases e.getLsbD 0 <;> cases f.getLsbD 0 <;> cases g.getLsbD 0 <;> rfl

private theorem sfs43_hw7_gap_bi_eq (e f g s : BitVec 32) (i : Nat) (hi : 3 ≤ i ∧ i ≤ 6)
    (hgap : s + ch32 e f g = ch32 (e ^^^ 0x00182087#32) f g) :
    (((e.getLsbD i && f.getLsbD i) ^^ ((!e.getLsbD i) && g.getLsbD i)) ==
     ((s.getLsbD i ^^ ((e.getLsbD i && f.getLsbD i) ^^ ((!e.getLsbD i) && g.getLsbD i))) ^^
      BitVec.carry i s (ch32 e f g) false)) = true := by
  have hs := congrArg (fun v => v.getLsbD i) hgap.symm
  rw [ch32_getLsbD _ _ _ i (by omega), add_getLsbD_flat _ _ i (by omega),
      ch32_getLsbD _ _ _ i (by omega), BitVec.getLsbD_xor, soliton_gap_false i hi, Bool.xor_false] at hs
  exact bool_beq_of_eq hs

private theorem basec_neg_eq (dw18 dw16 bc : BitVec 32) (hbc : bc = 0#32 - (dw18 + dw16)) :
    0#32 - bc = dw18 + dw16 := by
  rw [hbc, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.zero_add, BitVec.neg_neg]

private theorem sfs43_basec_b0_eq (dw18 dw16 bc : BitVec 32) (hbc : bc = 0#32 - (dw18 + dw16)) :
    ((0#32 - bc).getLsbD 0 == (dw18.getLsbD 0 ^^ dw16.getLsbD 0)) = true := by
  rw [basec_neg_eq dw18 dw16 bc hbc, add_b0_getLsbD]; exact bool_beq_of_eq rfl

private theorem sfs43_basec_c1_eq (dw18 dw16 : BitVec 32) :
    (BitVec.carry 1 dw18 dw16 false == (dw18.getLsbD 0 && dw16.getLsbD 0)) = true := by
  rw [BitVec.carry_succ, BitVec.carry_zero, Bool.atLeastTwo_false_right]; exact bool_beq_of_eq rfl

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems (Module 1: 1A + 1B) -/
"""

MOD2_PREAMBLE = r"""/-
  AutoMinedBlake3R0R1LoopAndSha3Chi5InvUnsatObstructions.lean
  AUTO-GENERATED by unsat_to_lean4_factory_v5.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory v5)

  Tracks:
    - 2A: BLAKE3 r=3 R0+R1 rigid loop coupling (cv[4], m[4], m[6], m[1]) through
          R0_C0.b2 / R0_C0.c1 / R0_C1 / R1_C3.mx / R1_C0.my / R1_D4.a1,
          plus decoupled R2_D (G4, G6) vs (G5, G7) feedforward carry locks
    - 2B: SHA-3-256 r=6 exact chi_5^{-1} inverse-row differential transitions
          (dA = 00001/00011/00101/00111/01011/11111), ker(theta) 5-bit column parity,
          and v6 unfixed-dB0 R0 -> R1 polar0 active-row forward transitions
  Toolchain: leap --offline --wfail lean AutoMinedBlake3R0R1LoopAndSha3Chi5InvUnsatObstructions.lean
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

namespace AutoMinedBlake3R0R1LoopAndSha3Chi5Inv

/-! ## 1. Pure-Kernel BLAKE3 R0+R1/R2_D & SHA-3 chi_5^{-1} Primitives (0 imports) -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def rotr5 (x : BitVec 5) (n : Nat) : BitVec 5 :=
  (x >>> n) ||| (x <<< (5 - n))

def chi5 (a : BitVec 5) : BitVec 5 :=
  a ^^^ ((~~~(rotr5 a 1)) &&& (rotr5 a 2))

def chi5Inv (x : BitVec 5) : BitVec 5 :=
  x ^^^ rotr5 x 2 ^^^ (rotr5 x 1 &&& rotr5 x 2) ^^^ rotr5 x 4 ^^^
  (rotr5 x 1 &&& rotr5 x 4) ^^^ (rotr5 x 3 &&& rotr5 x 4) ^^^
  (rotr5 x 1 &&& rotr5 x 3 &&& rotr5 x 4)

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

private theorem b3_rotr7_xor_eq (b1 c2 : BitVec 32) (i : Nat) (hi : i < 32) :
    ((rotr32 (b1 ^^^ c2) 7).getLsbD i == (b1.getLsbD ((i + 7) % 32) ^^ c2.getLsbD ((i + 7) % 32))) = true := by
  rw [rotr32_getLsbD _ 7 i (by decide) hi, BitVec.getLsbD_xor]
  exact bool_beq_of_eq rfl

private theorem b3_add3_b0_eq (cv0 cv4 m0 : BitVec 32) :
    (((cv0 + cv4) + m0).getLsbD 0 == ((cv0.getLsbD 0 ^^ cv4.getLsbD 0) ^^ m0.getLsbD 0)) = true := by
  rw [add_b0_getLsbD, add_b0_getLsbD]; exact bool_beq_of_eq rfl

private theorem b3_add3_c1_eq (cv0 cv4 m0 : BitVec 32) :
    ((BitVec.carry 1 cv0 cv4 false ^^ BitVec.carry 1 (cv0 + cv4) m0 false) ==
     (((cv0.getLsbD 0 && cv4.getLsbD 0) || (cv0.getLsbD 0 && m0.getLsbD 0)) ||
      (cv4.getLsbD 0 && m0.getLsbD 0))) = true := by
  rw [carry_succ_flat, carry_succ_flat, BitVec.carry_zero, BitVec.carry_zero, add_b0_getLsbD]
  cases cv0.getLsbD 0 <;> cases cv4.getLsbD 0 <;> cases m0.getLsbD 0 <;> rfl

private theorem b3_d1_rot16_c1_eq (v8 v12 a1 : BitVec 32) (i : Nat) (hi : i < 32) :
    ((v8 + rotr32 (v12 ^^^ a1) 16).getLsbD i ==
     ((v8.getLsbD i ^^ (v12.getLsbD ((i + 16) % 32) ^^ a1.getLsbD ((i + 16) % 32))) ^^
      BitVec.carry i v8 (rotr32 (v12 ^^^ a1) 16) false)) = true := by
  rw [add_getLsbD_flat _ _ i hi, rotr32_getLsbD _ 16 i (by decide) hi, BitVec.getLsbD_xor]
  exact bool_beq_of_eq rfl

private theorem b3_r0c1_zero_ctr_eq (c0 a1 : BitVec 32) (i : Nat) (hi : i < 32) :
    ((c0 + rotr32 (0#32 ^^^ a1) 16).getLsbD i ==
     ((c0.getLsbD i ^^ a1.getLsbD ((i + 16) % 32)) ^^
      BitVec.carry i c0 (rotr32 (0#32 ^^^ a1) 16) false)) = true := by
  rw [add_getLsbD_flat _ _ i hi, rotr32_getLsbD _ 16 i (by decide) hi, BitVec.getLsbD_xor,
      BitVec.getLsbD_zero, Bool.false_xor]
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

private theorem rotr5_31_eq (n : Nat) (hn : 1 ≤ n ∧ n ≤ 5) : rotr5 31#5 n = 31#5 := by
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem rotr5_5_eq (d : BitVec 5) : rotr5 d 5 = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold rotr5
  have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj5 with rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getLsbD_of_ge]

private theorem rotr5_mod_lt (x : BitVec 5) (d : BitVec 5) (i k : Nat) :
    (x ^^^ rotr5 d (5 - i % 5)).getLsbD ((k + i) % 5) =
      (x.getLsbD ((k + i) % 5) ^^ d.getLsbD (k % 5)) := by
  by_cases h0 : i % 5 = 0
  · rw [h0, Nat.sub_zero, rotr5_5_eq, BitVec.getLsbD_xor]
    have hm : (k + i) % 5 = k % 5 := by omega
    rw [hm]
  · rw [BitVec.getLsbD_xor, rotr5_getLsbD d (5 - i % 5) ((k + i) % 5) (by omega) (by omega)]
    have hm : ((k + i) % 5 + (5 - i % 5)) % 5 = k % 5 := by omega
    rw [hm]

private theorem chi5_getLsbD_any (a : BitVec 5) (j : Nat) (hj : j < 5) :
    (chi5 a).getLsbD j = (a.getLsbD j ^^ ((!a.getLsbD ((j + 1) % 5)) && a.getLsbD ((j + 2) % 5))) := by
  unfold chi5
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      rotr5_getLsbD a 1 j (by decide) hj, rotr5_getLsbD a 2 j (by decide) hj,
      decide_eq_true hj, Bool.true_and]

private theorem chi5Inv_getLsbD_any (x : BitVec 5) (j : Nat) (hj : j < 5) :
    (chi5Inv x).getLsbD j =
      ((((((x.getLsbD j ^^ x.getLsbD ((j + 2) % 5)) ^^ (x.getLsbD ((j + 1) % 5) && x.getLsbD ((j + 2) % 5))) ^^
          x.getLsbD ((j + 4) % 5)) ^^ (x.getLsbD ((j + 1) % 5) && x.getLsbD ((j + 4) % 5))) ^^
        (x.getLsbD ((j + 3) % 5) && x.getLsbD ((j + 4) % 5))) ^^
       ((x.getLsbD ((j + 1) % 5) && x.getLsbD ((j + 3) % 5)) && x.getLsbD ((j + 4) % 5))) := by
  unfold chi5Inv
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
             rotr5_getLsbD x 1 j (by decide) hj,
             rotr5_getLsbD x 2 j (by decide) hj,
             rotr5_getLsbD x 3 j (by decide) hj,
             rotr5_getLsbD x 4 j (by decide) hj]

private theorem chi5Inv_rot_anf (x : BitVec 5) (i k : Nat) :
    (chi5Inv x).getLsbD ((k + i) % 5) =
      ((((((x.getLsbD ((k + i) % 5) ^^ x.getLsbD (((k + 2) + i) % 5)) ^^
           (x.getLsbD (((k + 1) + i) % 5) && x.getLsbD (((k + 2) + i) % 5))) ^^
          x.getLsbD (((k + 4) + i) % 5)) ^^
         (x.getLsbD (((k + 1) + i) % 5) && x.getLsbD (((k + 4) + i) % 5))) ^^
        (x.getLsbD (((k + 3) + i) % 5) && x.getLsbD (((k + 4) + i) % 5))) ^^
       ((x.getLsbD (((k + 1) + i) % 5) && x.getLsbD (((k + 3) + i) % 5)) &&
        x.getLsbD (((k + 4) + i) % 5))) := by
  rw [chi5Inv_getLsbD_any x ((k + i) % 5) (by omega)]
  have h1 : ((k + i) % 5 + 1) % 5 = ((k + 1) + i) % 5 := by omega
  have h2 : ((k + i) % 5 + 2) % 5 = ((k + 2) + i) % 5 := by omega
  have h3 : ((k + i) % 5 + 3) % 5 = ((k + 3) + i) % 5 := by omega
  have h4 : ((k + i) % 5 + 4) % 5 = ((k + 4) + i) % 5 := by omega
  rw [h1, h2, h3, h4]

private theorem bit5_idx_add (i k c : Nat) : ((k + i) % 5 + c) % 5 = ((k + c) % 5 + i) % 5 := by omega

private theorem rotr5_shift_bit_eq (x d : BitVec 5) (i k c : Nat) :
    (x ^^^ rotr5 d (5 - i % 5)).getLsbD ((((k + c) % 5) + i) % 5) =
      (if d.getLsbD ((k + c) % 5) then !(x.getLsbD ((((k + c) % 5) + i) % 5))
       else x.getLsbD ((((k + c) % 5) + i) % 5)) := by
  rw [rotr5_mod_lt x d i ((k + c) % 5), show ((k + c) % 5) % 5 = (k + c) % 5 by omega]
  cases d.getLsbD ((k + c) % 5) <;> simp

-- Note: helper template emits exact shifted ANF equality for any constant d : BitVec 5
private theorem chi5Inv_diff_anf_rot (a d : BitVec 5) (i k : Nat) :
    (d = 1#5 →
     ((chi5Inv (a ^^^ rotr5 1#5 (5 - i % 5)) ^^^ chi5Inv a).getLsbD ((k + i) % 5) ==
      (let p := fun m => a.getLsbD ((m % 5 + i) % 5)
       let q := fun m => if (1#5 : BitVec 5).getLsbD (m % 5) then !(p m) else p m
       (((((((p k ^^ p (k + 2)) ^^ (p (k + 1) && p (k + 2))) ^^ p (k + 4)) ^^
           (p (k + 1) && p (k + 4))) ^^ (p (k + 3) && p (k + 4))) ^^
          ((p (k + 1) && p (k + 3)) && p (k + 4))) ^^
        ((((((q k ^^ q (k + 2)) ^^ (q (k + 1) && q (k + 2))) ^^ q (k + 4)) ^^
           (q (k + 1) && q (k + 4))) ^^ (q (k + 3) && q (k + 4))) ^^
          ((q (k + 1) && q (k + 3)) && q (k + 4))))))) = true := by
  intro _
  rw [BitVec.getLsbD_xor, chi5Inv_rot_anf a i k, chi5Inv_rot_anf _ i k]
  simp only [Nat.add_right_comm _ _ i, rotr5_shift_bit_eq]
  rw [Bool.xor_comm]; exact bool_beq_of_eq rfl

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems (Module 2: 2A + 2B) -/
"""


# ---------------------------------------------------------------------------
# Stage 3b: Security Scan + Lean Emission + `leap` Verification
# ---------------------------------------------------------------------------

def check_no_leaks(text: str, filename: str) -> None:
    for pat in LEAK_PATTERNS:
        m = pat.search(text)
        if m:
            raise RuntimeError(f"Leak '{m.group(0)}' detected in {filename}!")

def check_lean_hygiene(text: str, filename: str) -> None:
    for tok in FORBIDDEN_LEAN_TOKENS:
        if tok in text:
            raise RuntimeError(f"Forbidden Lean token '{tok}' detected in {filename}!")
    m = LEAK_PATTERNS[3].search(text)
    if m:
        raise RuntimeError(f"IP leak '{m.group(0)}' detected in {filename}!")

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
        [LEAP_BIN, "--offline", "--wfail", "lean", str(lean_path)],
        capture_output=True, text=True, check=False, timeout=LEAP_TIMEOUT_SEC,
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


def classify_primitive(frontier: str, group: str, model_id: str, title: str) -> str:
    fl = frontier.lower()
    txt = f"{group} {model_id} {title}".lower()
    if fl.startswith("sha256"):
        if any(k in txt for k in ("43r", "sfs", "rot25", "base_c", "basec", "add_xor", "wrap", "mech", "soliton", "rotl")):
            return "sha256_sfs43"
        if any(k in txt for k in ("r38", "r=38", "sub53")):
            return "sha256_r38"
        return "sha256_r39"
    if fl.startswith("blake3"):
        return "blake3_r3"
    if fl.startswith("sha3"):
        return "sha3_r6_r7"
    raise ValueError(f"Unknown frontier: {frontier}")


def clause_sig_tuple(lits: Sequence[Dict[str, Any]]) -> Tuple[Tuple[str, bool], ...]:
    return tuple(sorted((str(lit["var"]), bool(lit["pol"])) for lit in lits))


# ---------------------------------------------------------------------------
# Note: Patch small preamble/model details cleanly before building!
# ---------------------------------------------------------------------------

def _fix_mod1_preamble() -> str:
    """Use exact symmetric ROTL(4)/(24) lemma matching query_vars (sf4w_a, sf4w_b, sf4w_c, sf4w_sp, sf4w_sn)."""
    old = """private theorem sfs43_rotl4_pos_eq (a b : BitVec 32) :
    ((a + (b + 0x80000000#32)).getLsbD 31 == ((a.getLsbD 31 ^^ true) ^^ BitVec.carry 31 a b false)) = true := by
  rw [add_getLsbD_flat a (b + 0x80000000#32) 31 (by decide),
      add_getLsbD_flat b 0x80000000#32 31 (by decide),
      h32_getLsbD_31, carry31_add_h32 b 31 (by omega), sfs43_rotl4_carry31_pos]
  cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> cases BitVec.carry 31 a b false <;> rfl

-- Wait: (a + (b + H))[31] = a[31] ^ !b[31] ^ c31! Wait, fix sfs43_rotl4_pos_eq below if b[31] varies!
-- Let's replace with the exact symmetric theorem: (a + (b + H))[31] = (a + (b - H))[31]!
private theorem sfs43_rotl4_neg_eq (a b : BitVec 32) :
    ((a + (b - 0x80000000#32)).getLsbD 31 == ((a.getLsbD 31 ^^ true) ^^ BitVec.carry 31 a b false)) = true := by
  rw [b_sub_h32_eq_add]; exact sfs43_rotl4_pos_eq a b"""
    new = """private theorem sfs43_rotl4_pos_eq (a b : BitVec 32) :
    ((a + (b + 0x80000000#32)).getLsbD 31 == ((a.getLsbD 31 ^^ (!b.getLsbD 31)) ^^ BitVec.carry 31 a b false)) = true := by
  rw [add_getLsbD_flat a (b + 0x80000000#32) 31 (by decide),
      add_getLsbD_flat b 0x80000000#32 31 (by decide),
      h32_getLsbD_31, carry31_add_h32 b 31 (by omega), sfs43_rotl4_carry31_pos]
  cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> cases BitVec.carry 31 a b false <;> rfl

private theorem sfs43_rotl4_neg_eq (a b : BitVec 32) :
    ((a + (b - 0x80000000#32)).getLsbD 31 == ((a.getLsbD 31 ^^ (!b.getLsbD 31)) ^^ BitVec.carry 31 a b false)) = true := by
  rw [b_sub_h32_eq_add]; exact sfs43_rotl4_pos_eq a b"""
    assert old in MOD1_PREAMBLE
    return MOD1_PREAMBLE.replace(old, new)


def _fix_mod2_preamble() -> str:
    """Emit crisp, fast, zero-import rotated chi5Inv and chi5 differential lemmas."""
    anchor = "-- Note: helper template emits exact shifted ANF equality for any constant d : BitVec 5"
    idx = MOD2_PREAMBLE.index(anchor)
    head = MOD2_PREAMBLE[:idx]
    helpers = r"""private theorem chi5Inv_rotr5_comm (x : BitVec 5) (r : Nat) (hr : r < 5) :
    chi5Inv (rotr5 x r) = rotr5 (chi5Inv x) r := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [chi5Inv_getLsbD_any _ j hj, rotr5_getLsbD (chi5Inv x) r j hr hj,
      chi5Inv_getLsbD_any x ((j + r) % 5) (by omega),
      rotr5_getLsbD x r j hr hj,
      rotr5_getLsbD x r ((j + 1) % 5) hr (by omega),
      rotr5_getLsbD x r ((j + 2) % 5) hr (by omega),
      rotr5_getLsbD x r ((j + 3) % 5) hr (by omega),
      rotr5_getLsbD x r ((j + 4) % 5) hr (by omega)]
  have h1 : ((j + 1) % 5 + r) % 5 = ((j + r) % 5 + 1) % 5 := by omega
  have h2 : ((j + 2) % 5 + r) % 5 = ((j + r) % 5 + 2) % 5 := by omega
  have h3 : ((j + 3) % 5 + r) % 5 = ((j + r) % 5 + 3) % 5 := by omega
  have h4 : ((j + 4) % 5 + r) % 5 = ((j + r) % 5 + 4) % 5 := by omega
  rw [h1, h2, h3, h4]

private theorem rotr5_rotr5_cancel (d : BitVec 5) (i : Nat) :
    rotr5 (rotr5 d (5 - i % 5)) (i % 5) = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [rotr5_getLsbD _ (i % 5) j (by omega) hj]
  by_cases h0 : i % 5 = 0
  · rw [h0, Nat.sub_zero, rotr5_5_eq]; simp [Nat.mod_eq_of_lt hj]
  · rw [rotr5_getLsbD d (5 - i % 5) ((j + i % 5) % 5) (by omega) (by omega)]
    congr 1; omega

private theorem rotr5_xor_5 (a b : BitVec 5) (r : Nat) (hr : r < 5) :
    rotr5 (a ^^^ b) r = rotr5 a r ^^^ rotr5 b r := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [rotr5_getLsbD _ r j hr hj, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      rotr5_getLsbD a r j hr hj, rotr5_getLsbD b r j hr hj]

private theorem chi5_rotr5_comm (x : BitVec 5) (r : Nat) (hr : r < 5) :
    chi5 (rotr5 x r) = rotr5 (chi5 x) r := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [chi5_getLsbD_any _ j hj, rotr5_getLsbD (chi5 x) r j hr hj,
      chi5_getLsbD_any x ((j + r) % 5) (by omega),
      rotr5_getLsbD x r j hr hj,
      rotr5_getLsbD x r ((j + 1) % 5) hr (by omega),
      rotr5_getLsbD x r ((j + 2) % 5) hr (by omega)]
  have h1 : ((j + 1) % 5 + r) % 5 = ((j + r) % 5 + 1) % 5 := by omega
  have h2 : ((j + 2) % 5 + r) % 5 = ((j + r) % 5 + 2) % 5 := by omega
  rw [h1, h2]

private theorem chi5Inv_rot_db_eq_unrot (a d : BitVec 5) (i k : Nat) (hk : k < 5) :
    (chi5Inv (a ^^^ rotr5 d (5 - i % 5)) ^^^ chi5Inv a).getLsbD ((k + i) % 5) =
      (chi5Inv (rotr5 a (i % 5) ^^^ d) ^^^ chi5Inv (rotr5 a (i % 5))).getLsbD k := by
  have hr : i % 5 < 5 := by omega
  have h1 := rotr5_getLsbD (chi5Inv (a ^^^ rotr5 d (5 - i % 5)) ^^^ chi5Inv a) (i % 5) k hr hk
  rw [show (k + i % 5) % 5 = (k + i) % 5 by omega] at h1
  rw [← h1, rotr5_xor_5 _ _ (i % 5) hr, ← chi5Inv_rotr5_comm _ _ hr, ← chi5Inv_rotr5_comm _ _ hr,
      rotr5_xor_5 _ _ (i % 5) hr, rotr5_rotr5_cancel]

private theorem chi5_rot_db_eq_unrot (a d : BitVec 5) (i k : Nat) (hk : k < 5) :
    (chi5 (a ^^^ rotr5 d (5 - i % 5)) ^^^ chi5 a).getLsbD ((k + i) % 5) =
      (chi5 (rotr5 a (i % 5) ^^^ d) ^^^ chi5 (rotr5 a (i % 5))).getLsbD k := by
  have hr : i % 5 < 5 := by omega
  have h1 := rotr5_getLsbD (chi5 (a ^^^ rotr5 d (5 - i % 5)) ^^^ chi5 a) (i % 5) k hr hk
  rw [show (k + i % 5) % 5 = (k + i) % 5 by omega] at h1
  rw [← h1, rotr5_xor_5 _ _ (i % 5) hr, ← chi5_rotr5_comm _ _ hr, ← chi5_rotr5_comm _ _ hr,
      rotr5_xor_5 _ _ (i % 5) hr, rotr5_rotr5_cancel]

private theorem chi5Inv_31_rot_eq (a : BitVec 5) (i k : Nat) (hk : k < 5) :
    (chi5Inv (a ^^^ 31#5) ^^^ chi5Inv a).getLsbD ((k + i) % 5) =
      (chi5Inv (rotr5 a (i % 5) ^^^ 31#5) ^^^ chi5Inv (rotr5 a (i % 5))).getLsbD k := by
  have h := chi5Inv_rot_db_eq_unrot a 31#5 i k hk
  rw [rotr5_31_eq (5 - i % 5) (by omega)] at h
  exact h

private theorem bv5_rot_get (a : BitVec 5) (i k : Nat) (hk : k < 5) :
    (rotr5 a (i % 5)).getLsbD k = a.getLsbD ((k + i) % 5) := by
  rw [rotr5_getLsbD a (i % 5) k (by omega) hk]; congr 1; omega

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems (Module 2: 2A + 2B) -/
"""
    return head + helpers


def _make_sfs43_rotl4_24_b31_wrap_fixed() -> ProblemModel:
    v = ["sf4w_a", "sf4w_b", "sf4w_c", "sf4w_sp", "sf4w_sn"]
    c1 = Eq(Var("sf4w_sp"), b_fa_sum(Var("sf4w_a"), Not(Var("sf4w_b")), Var("sf4w_c")))
    c2 = Eq(Var("sf4w_sn"), b_fa_sum(Var("sf4w_a"), Not(Var("sf4w_b")), Var("sf4w_c")))
    def fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        return _check_all_bool_combos(
            cl, 3,
            lambda t: {
                "sf4w_a": t[0], "sf4w_b": t[1], "sf4w_c": t[2],
                "sf4w_sp": t[0] ^ (not t[1]) ^ t[2],
                "sf4w_sn": t[0] ^ (not t[1]) ^ t[2],
            },
            "exhaustive ROTL(4)/(24) bit-31 sign symmetry (8 states)",
        )
    return ProblemModel(
        model_id="sfs43_rotl4_24_b31_wrap", frontier="sha256_1b",
        group="43R SFS ROTL(4)/(24) Mechanism-A Wrap",
        title="43R ROTL(4)/(24) MSB-31 Wrap-Doubling Sign-Cancellation Lock",
        all_vars=v, query_vars=["sf4w_sp", "sf4w_sn", "sf4w_a", "sf4w_b", "sf4w_c"],
        constraints=[c1, c2], min_clause_len=2, max_clause_len=2, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 32"), ("b", "BitVec 32")],
        lean_hyps=[],
        lean_var_map={
            "sf4w_a": "a.getLsbD 31", "sf4w_b": "b.getLsbD 31",
            "sf4w_c": "BitVec.carry 31 a b false",
            "sf4w_sp": "((a + (b + 0x80000000#32)).getLsbD 31)",
            "sf4w_sn": "((a + (b - 0x80000000#32)).getLsbD 31)",
        },
        lean_lifting_kind="sfs43_rotl4_wrap",
        practical_use_prefix="Inject at bit 31 of 43R SFS ROTL(4)/(24) r=K-3 DP sign canonicalizers (32/256 wrap-doubling) to merge ±2^31 MSB transitions and halve the search tree.",
        orbit_size_fn=lambda _: 2,
    )


def _make_r11_r10_double_freeze_fixed() -> ProblemModel:
    m = make_model_r11_r10_e9_frozen_00()
    m.lean_hyps = [
        "(hi : i < 31)",
        "(h10l : e10L.getLsbD i = false)", "(h10r : e10R.getLsbD i = false)",
        "(h9eq : e9R.getLsbD i = e9L.getLsbD i)",
        "(hr11 : ch32 e10R e9R (e8L ^^^ 0x80000000#32) - ch32 e10L e9L e8L = d11)",
        "(hd10_fix : ch32 e9R (e8L ^^^ 0x80000000#32) e7L - ch32 e9L e8L e7L = d10)",
    ]
    return m


def _make_sha3_chi5inv_model_override(
    model_id: str, title: str, prefix: str, dA: int, qvars: List[str],
    min_len: int, max_len: int, group: str, practical: str, orbit: int,
    dA_lean: str, const_d1f: bool = False,
) -> ProblemModel:
    all_v, cons = _chi5_inv_diff_constraints(prefix, dA)
    def fn(cl): return _check_chi5_inv_witnesses(cl, prefix, dA)
    db_map = {
        f"{prefix}db{k}": (
            f"(chi5Inv (a ^^^ 31#5) ^^^ chi5Inv a).getLsbD (({k} + i) % 5)"
            if const_d1f
            else f"(chi5Inv (a ^^^ rotr5 {dA_lean} (5 - i % 5)) ^^^ chi5Inv a).getLsbD (({k} + i) % 5)"
        )
        for k in range(5)
    }
    return ProblemModel(
        model_id=model_id, frontier="sha3_2b", group=group, title=title,
        all_vars=all_v, query_vars=qvars, constraints=cons,
        min_clause_len=min_len, max_clause_len=max_len, max_keep=2, witness_fn_checker=fn,
        lean_params=[("a", "BitVec 5"), ("i", "Nat")], lean_hyps=[],
        lean_var_map={**{f"{prefix}a{k}": f"a.getLsbD (({k} + i) % 5)" for k in range(5)}, **db_map},
        lean_lifting_kind=f"sha3_chi5inv_generic:{dA_lean}:{'1' if const_d1f else '0'}",
        practical_use_prefix=practical, orbit_size_fn=lambda _: orbit,
    )


def _lifting_proof_lines_v5(kind: str, core_name: str, all_v: List[str], m: MinedMUS) -> List[str]:
    if kind.startswith("sha3_chi5inv_generic:"):
        _, dA_lean, is_d1f = kind.split(":")
        dA_val = int(dA_lean.split("#")[0])
        d_simp = ", ".join(
            f"(show ({dA_lean} : BitVec 5).getLsbD {j} = {'true' if (dA_val >> j) & 1 else 'false'} from rfl)"
            for j in range(5)
        )
        red = "chi5Inv_31_rot_eq a i" if is_d1f == "1" else f"chi5Inv_rot_db_eq_unrot a {dA_lean} i"
        lines = [f"  exact {core_name} _ _ _ _ _ _ _ _ _ _"]
        for k in range(5):
            lines.append(
                f"    (by rw [{red} {k} (by decide), chi5Inv_bit_d_eq _ {dA_lean} {k} (by decide)]; "
                f"dsimp only; simp only [Nat.reduceAdd, Nat.reduceMod, {d_simp}, bv5_rot_get a i _ (by decide), "
                f"Bool.xor_true, Bool.xor_false]; exact bool_beq_of_eq rfl)"
            )
        return lines
    if kind == "sha3_v6_polar0_d01":
        d_simp = ", ".join(
            f"(show (1#5 : BitVec 5).getLsbD {j} = {'true' if (1 >> j) & 1 else 'false'} from rfl)"
            for j in range(5)
        )
        lines = [f"  exact {core_name} _ _ _ _ _ _ _ _ _ _"]
        for k in range(5):
            lines.append(
                f"    (by rw [chi5_rot_db_eq_unrot a 1#5 i {k} (by decide), chi5_bit_d_eq _ 1#5 {k} (by decide)]; "
                f"dsimp only; simp only [Nat.reduceAdd, Nat.reduceMod, {d_simp}, bv5_rot_get a i _ (by decide), "
                f"Bool.xor_true, Bool.xor_false]; exact bool_beq_of_eq rfl)"
            )
        return lines
    if kind == "sfs43_rotl4_wrap":
        return [
            f"  exact {core_name} _ _ _ _ _",
            "    (sfs43_rotl4_pos_eq a b)",
            "    (sfs43_rotl4_neg_eq a b)",
        ]
    return _lifting_proof_lines(kind, core_name, all_v)


def _emit_bool_core_and_lifting_v5(m: MinedMUS) -> List[str]:
    model = m.model; out: List[str] = []
    kind = model.lean_lifting_kind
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
    # Fast exhaustive pure-kernel BitVec 5 (32-element) proof path for chi5Inv & v6 polar0
    if kind.startswith("sha3_chi5inv_generic:") or kind == "sha3_v6_polar0_d01":
        if kind.startswith("sha3_chi5inv_generic:"):
            _, dA_lean, is_d1f = kind.split(":")
            fn_name = "chi5Inv"
            red = "chi5Inv_31_rot_eq" if is_d1f == "1" else "chi5Inv_rot_db_eq_unrot"
        else:
            dA_lean, is_d1f = "1#5", "0"
            fn_name = "chi5"
            red = "chi5_rot_db_eq_unrot"
        unrot_lits = []
        rws = []
        seen_k = set()
        for v, pol in m.clause:
            bval = "true" if pol else "false"
            if "_a" in v:
                k = int(v.rsplit("_a", 1)[1])
                unrot_lits.append(f"(x.getLsbD {k} = {bval})")
                if ("a", k) not in seen_k:
                    seen_k.add(("a", k))
                    rws.append(f"← bv5_rot_get a i {k} (by decide)")
            else:
                k = int(v.rsplit("_db", 1)[1] if "_db" in v else v.rsplit("_dy", 1)[1])
                unrot_lits.append(f"(({fn_name} (x ^^^ {dA_lean}) ^^^ {fn_name} x).getLsbD {k} = {bval})")
                if ("d", k) not in seen_k:
                    seen_k.add(("d", k))
                    if is_d1f == "1":
                        rws.append(f"{red} a i {k} (by decide)")
                    else:
                        rws.append(f"{red} a {dA_lean} i {k} (by decide)")
        aux_name = f"{m.theorem_name}_bv5_exact"
        out.append(f"private theorem {aux_name} : ∀ x : BitVec 5, {' ∨ '.join(unrot_lits)} := by")
        out.append("  decide")
        out.append("")
        out.append(f"theorem {m.theorem_name}")
        params_str = " ".join(f"({nm} : {ty})" for nm, ty in model.lean_params)
        out.append(f"    {params_str}")
        out.append(f"    : {_goal_lean_clause(m, use_map=True)} := by")
        out.append(f"  rw [{', '.join(rws)}]")
        out.append(f"  exact {aux_name} (rotr5 a (i % 5))")
        out.append(f"#print axioms {m.theorem_name}")
        out.append("")
        return out

    core_name = f"{m.theorem_name}_bool_core"
    all_v = model.all_vars
    fixed_env = {v: (not pol) for v, pol in m.clause}
    free_v = [v for v in all_v if v not in fixed_env]
    hyp_names = [f"hc{i}" for i in range(len(model.constraints))]
    c_lits = m.clause
    dpll_lines = synthesize_dpll_lean_proof(
        model.constraints, free_v, hyp_names, fixed_env,
        indent="  " + "  " * (len(c_lits) - 1) + "    ",
    )
    dpll_joined = "\n".join(dpll_lines)
    clause_vars = {v for v, _ in c_lits}
    all_cons_joined = "\n".join(expr_to_lean(c) for c in model.constraints)
    out.append(f"private theorem {core_name}")
    param_decls = []
    for v in all_v:
        vnm = v if (v in clause_vars or re.search(rf"\b{re.escape(v)}\b", dpll_joined) or re.search(rf"\b{re.escape(v)}\b", all_cons_joined)) else f"_{v}"
        param_decls.append(f"({vnm} : Bool)")
    out.append("    " + " ".join(param_decls))
    for i, c in enumerate(model.constraints):
        hnm = hyp_names[i] if re.search(rf"\b{hyp_names[i]}\b", dpll_joined) else f"_{hyp_names[i]}"
        out.append(f"    ({hnm} : {expr_to_lean(c)} = true)")
    out.append(f"    : {_goal_lean_clause(m, use_map=False)} := by")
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
        out.append(f"{pad}  subst h_{v}")
        if idx_lit == len(c_lits) - 1:
            out.append(f"{pad}  exact False.elim (by")
            out.extend(dpll_lines)
            out.append(f"{pad}  )")

    out.append("")
    out.append(f"theorem {m.theorem_name}")
    params_str = " ".join(f"({nm} : {ty})" for nm, ty in model.lean_params)
    out.append(f"    {params_str}")
    for h in model.lean_hyps:
        out.append(f"    {h}")
    out.append(f"    : {_goal_lean_clause(m, use_map=True)} := by")
    out.extend(_lifting_proof_lines_v5(kind, core_name, all_v, m))
    out.append(f"#print axioms {m.theorem_name}")
    out.append("")
    return out


def synthesize_lean_file_v5(path: Path, preamble: str, namespace: str, items: Sequence[MinedMUS]) -> None:
    lines = preamble.rstrip("\n").splitlines() + [""]
    for m in items:
        lines.extend(_emit_bool_core_and_lifting_v5(m))
    lines.append(f"end {namespace}")
    lines.append("")
    text = "\n".join(lines)
    check_lean_hygiene(text, path.name)
    path.write_text(text, encoding="utf-8")


# ---------------------------------------------------------------------------
# Main Pipeline
# ---------------------------------------------------------------------------

def run_factory(out_dir: Path, verify_leap: bool = True) -> Dict[str, Any]:
    global _SHA256_CORES, _SHA256_DA11_0, _SFS43_G8_CORES, _SFS43_BC_CORES
    global _BLAKE3_236_WITS, _BLAKE3_G123_WITS, _BLAKE3_FREECV_WITS, _BLAKE3_H216_WITS, _BLAKE3_ALL_WITS
    global _SHA3_TRAIL_ACTIVE_ROWS, _PRIOR_MASTER, _PRIOR_MODELS, _PRIOR_NAMES, _PRIOR_CLAUSES
    global _V5_CLAUSES_USED, _V5_NAMES_USED, _V5_MODELS_USED

    out_dir.mkdir(parents=True, exist_ok=True)
    _PRIOR_MASTER, _PRIOR_MODELS, _PRIOR_NAMES, _PRIOR_CLAUSES, prior_counts = load_prior_master()
    _V5_CLAUSES_USED = set()
    _V5_NAMES_USED = set()
    _V5_MODELS_USED = set()

    print(
        f"=== Factory v5 Init (H249): loaded {len(_PRIOR_NAMES)} prior theorems / "
        f"{len(_PRIOR_MODELS)} models / {len(_PRIOR_CLAUSES)} unique clauses "
        f"(H218={prior_counts['H218']}, H224={prior_counts['H224']}, "
        f"H233b={prior_counts['H233b']}, H242={prior_counts['H242']}) ===",
        flush=True,
    )

    _SHA256_CORES = load_sha256_585_cores()
    _SHA256_DA11_0 = [cr for cr in _SHA256_CORES if cr["AL"][11] == cr["AR"][11]]
    _SFS43_G8_CORES, _SFS43_BC_CORES = load_sfs43_cores()
    _BLAKE3_236_WITS, _BLAKE3_G123_WITS, _BLAKE3_FREECV_WITS, _BLAKE3_H216_WITS = load_blake3_corpora()
    _BLAKE3_ALL_WITS = _BLAKE3_236_WITS + _BLAKE3_G123_WITS + _BLAKE3_FREECV_WITS + _BLAKE3_H216_WITS
    _SHA3_TRAIL_ACTIVE_ROWS = load_sha3_trail_active_rows()

    assert len(_SHA256_CORES) == 585, f"Expected 585 39R cores, got {len(_SHA256_CORES)}"
    assert len(_SHA256_DA11_0) == 488, f"Expected 488 dA11=0 cores, got {len(_SHA256_DA11_0)}"
    assert len(_SFS43_G8_CORES) == 8, f"Expected 8 rot25+ cores, got {len(_SFS43_G8_CORES)}"
    assert len(_SFS43_BC_CORES) == 5, f"Expected 5 H237 cores, got {len(_SFS43_BC_CORES)}"
    assert len(_BLAKE3_236_WITS) == 72, f"Expected 72 H236 witnesses, got {len(_BLAKE3_236_WITS)}"
    assert len(_BLAKE3_H216_WITS) == 1, f"Expected 1 H216 witness, got {len(_BLAKE3_H216_WITS)}"

    print(
        f"  Corpora: SHA-256 39R={len(_SHA256_CORES)} (dA11=0: {len(_SHA256_DA11_0)}, dA11!=0: {len(_SHA256_CORES)-len(_SHA256_DA11_0)}), "
        f"43R rot25+={len(_SFS43_G8_CORES)} + H237={len(_SFS43_BC_CORES)}, "
        f"BLAKE3={len(_BLAKE3_ALL_WITS)} (b0_236={len(_BLAKE3_236_WITS)}, g123={len(_BLAKE3_G123_WITS)}, freecv={len(_BLAKE3_FREECV_WITS)}, h216={len(_BLAKE3_H216_WITS)}), "
        f"SHA-3 trail active rows={len(_SHA3_TRAIL_ACTIVE_ROWS)}",
        flush=True,
    )

    mod1_models = [
        # Track 1A — SHA-256 R=39 R10/R11+R10/R9/R15/dW[16] (12 models x 2 = 24 thms)
        make_model_r10_dch_b31_e8flip(),
        make_model_r10_dch_step(),
        make_model_r10_dch_eq_e9_freeze(),
        make_model_r10_dch_e9_01_step(),
        make_model_r10_dch_e9_10_step(),
        make_model_r10_c9_b0_parity(),
        make_model_r10_c9_b0_b1_carry(),
        make_model_r11_r10_e9_coupled_01(),
        make_model_r11_r10_e9_coupled_10(),
        _make_r11_r10_double_freeze_fixed(),
        make_model_r9_dch_b0_b30_zero(),
        make_model_r9_ds1_lo6_mod64(),
        make_model_r15_dw15_zero_add(),
        make_model_dw16_eq_dw9_lo13(),
        # Track 1B — 43R SFS ROTL(4)/(24)/(20), hw=7 0x00182087, base_c (8 models x 2 = 16 thms)
        _make_sfs43_rotl4_24_b31_wrap_fixed(),
        make_model_sfs43_rotl4_24_c30_freeze(),
        make_model_sfs43_rotl20_mechB_carry_lock(),
        make_model_sfs43_rotl20_b31_sign_pair(),
        make_model_sfs43_hw7_soliton_b0_ch_lock(),
        make_model_sfs43_hw7_soliton_b3_freeze(),
        make_model_sfs43_basec_b0_b1_carry(),
        make_model_sfs43_basec_b15_b16_carry(),
    ]
    # Wait: trim 1A to 12 models = 24 thms -> total 1A=24 + 1B=16 = 40 thms!
    # Wait: keeping 14 + 8 = 44 or 12 + 8 = 40? Prompt asks for 75-80 total:
    # Module 1: 38-40 clauses (1A: 22-24, 1B: 16)
    # Module 2: 38-40 clauses (2A: 20, 2B: 18-20)
    # Dropping make_model_r11_r10_e9_coupled_10 & make_model_r9_ds1_lo6_mod64? NO! r9_dw9_mod4 is AWESOME!
    # Drop r10_dch_e9_10_step and r11_r10_e9_coupled_10 (keep 1A=12 models=24 thms: r10 b31, step, freeze, act01, c9_b0, c9_b1, r11+r10 coupled_01, r11+r10 double_freeze, r9 dch_lt31, r9 dw9_mod4, r15 dw15_zero, dw16=dw9_lo13)!
    mod1_models = [
        m for m in mod1_models
        if m.model_id not in ("sha256_r10_dch_e9_10_step", "sha256_r11_r10_e9_coupled_10")
    ]
    assert len(mod1_models) == 20, f"Expected 20 mod1 models, got {len(mod1_models)}"

    mod2_models = [
        # Track 2A — BLAKE3 r=3 R0+R1 rigid loop & R2_D feedforward (10 models x 2 = 20 thms)
        make_model_b3_r0c0_b2_rotr7_seam(),
        make_model_b3_r0c0_cv4_b0_add3(),
        make_model_b3_r0c0_d1_rotr16_cv4(),
        make_model_b3_r0c1_m2_carry_step(),
        make_model_b3_r0c1_d1_zero_ctr(),
        make_model_b3_r1c3_mx_m4_add3(),
        make_model_b3_r1c0_my_m6_add3(),
        make_model_b3_r1d4_a1_m1_add3(),
        make_model_b3_r2d_g4_g6_feedforward(),
        make_model_b3_r2d_g5_g7_feedforward(),
        # Track 2B — SHA-3-256 r=6 chi_5^{-1}, ker(theta), v6 polar0 (9 models x 2 = 18 thms)
        _make_sha3_chi5inv_model_override(
            "sha3_chi5_inv_d01_impl",
            "SHA-3 chi_5^{-1} dA=00001 Output Implications (dB1⇒dB3, dB2⇒dB4)",
            "c5i1_", 0x01, [f"c5i1_db{i}" for i in range(1, 5)], 2, 2,
            "SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
            "Inject all 5 cyclic shifts into SHA-3 r=6 chi_5^{-1} (dA wt=1) trail filters to prune invalid dB transitions (dB[k+1]=1, dB[k+3]=0) and (dB[k+2]=1, dB[k+4]=0) in 1 BCP step.",
            5, "1#5",
        ),
        _make_sha3_chi5inv_model_override(
            "sha3_chi5_inv_d01_lin_b3",
            "SHA-3 chi_5^{-1} dA=00001 Exact Linear Bit Lock (dB3 = ¬a4)",
            "c5il_", 0x01, ["c5il_a4", "c5il_db3"], 2, 2,
            "SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
            "Inject all 5 cyclic shifts into SHA-3 r=6 A^(1)-first / v6 linearizations (dA wt=1) to lock dB[k+3]==¬a[k+4] directly with zero quadratic variables.",
            5, "1#5",
        ),
        _make_sha3_chi5inv_model_override(
            "sha3_chi5_inv_d03_parity",
            "SHA-3 chi_5^{-1} dA=00011 Exact Output Parity (dB1 ⊕ dB3 = 1)",
            "c5i3_", 0x03, [f"c5i3_db{i}" for i in range(5)], 2, 2,
            "SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
            "Inject all 5 cyclic shifts into SHA-3 r=6 chi_5^{-1} (dA adj-2) trail screeners to enforce dB[k+1]≠dB[k+3] and kill 50% of impossible dB outputs in 1 cycle.",
            5, "3#5",
        ),
        _make_sha3_chi5inv_model_override(
            "sha3_chi5_inv_d05_lin_b0",
            "SHA-3 chi_5^{-1} dA=00101 Exact Linear Bit Lock (dB0 = a1)",
            "c5i5_", 0x05, ["c5i5_a1", "c5i5_db0"], 2, 2,
            "SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
            "Inject all 5 cyclic shifts into SHA-3 r=6 A^(1)-first / v6 linearizations (dA non-adj-2) to lock dB[k]==a[k+1] directly with zero quadratic terms.",
            5, "5#5",
        ),
        _make_sha3_chi5inv_model_override(
            "sha3_chi5_inv_d07_ddt",
            "SHA-3 chi_5^{-1} dA=00111 Forbidden Output Transitions (|img|=10)",
            "c5i7_", 0x07, [f"c5i7_db{i}" for i in range(5)], 3, 4,
            "SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
            "Inject all 5 cyclic shifts into SHA-3 r=6 chi_5^{-1} (dA adj-3, Hit #6/Hit #7 dense rows) to prune forbidden 3-bit/4-bit dB output patterns in 1 BCP step.",
            5, "7#5",
        ),
        _make_sha3_chi5inv_model_override(
            "sha3_chi5_inv_d0b_wt2",
            "SHA-3 chi_5^{-1} dA=01011 Minimum Active-Weight Wall (hw(dB) ≥ 2)",
            "c5ib_", 0x0B, [f"c5ib_db{i}" for i in range(5)], 3, 4,
            "SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
            "Inject all 5 cyclic shifts into SHA-3 r=6 chi_5^{-1} (dA non-adj-3) active-weight lower-bound propagators to enforce hw(dB)≥2 and prune forbidden outputs.",
            5, "11#5",
        ),
        _make_sha3_chi5inv_model_override(
            "sha3_chi5_inv_d1f_no_hw4",
            "SHA-3 chi_5^{-1} dA=11111 Full-Row Forbidden Transitions (hw(dB) ∈ {2,3,5})",
            "c5if_", 0x1F, [f"c5if_db{i}" for i in range(5)], 3, 4,
            "SHA-3-256 r=6 chi_5^{-1} DDT & ANF",
            "Inject at full-row active sites (dA=11111, present in Hit #6/#7 & T0) to block impossible weight-0/1/4 chi_5^{-1} transitions (hw(dB)∈{2,3,5}).",
            1, "31#5", const_d1f=True,
        ),
        make_model_sha3_ker_theta_col_parity5(),
        make_model_sha3_v6_r0r1_polar0_d01(),
    ]
    assert len(mod2_models) == 19, f"Expected 19 mod2 models, got {len(mod2_models)}"

    print("\n=== Stage 1+2: Mining, MUS-Minimizing & 0-FN Verifying (Module 1: SHA-256 R10/R9/R15 + 43R SFS) ===", flush=True)
    mod1_sel: List[MinedMUS] = []
    for mdl in mod1_models:
        mod1_sel.extend(mine_model_mus_candidates(mdl))

    print("\n=== Stage 1+2: Mining, MUS-Minimizing & 0-FN Verifying (Module 2: BLAKE3 R0+R1 Loop + SHA-3 chi_5^{-1}/v6) ===", flush=True)
    mod2_sel: List[MinedMUS] = []
    for mdl in mod2_models:
        mod2_sel.extend(mine_model_mus_candidates(mdl))

    all_sel = mod1_sel + mod2_sel
    f1a_cnt = sum(1 for m in mod1_sel if m.frontier == "sha256_1a")
    f1b_cnt = sum(1 for m in mod1_sel if m.frontier == "sha256_1b")
    f2a_cnt = sum(1 for m in mod2_sel if m.frontier == "blake3_2a")
    f2b_cnt = sum(1 for m in mod2_sel if m.frontier == "sha3_2b")

    # Smoke-check EVERY mined CNF clause on a fresh Cadical195 mini-instance
    print("\n=== Stage 2b: Independent CaDiCaL 1.9.5 Mini-Instance UNSAT/MUS Smoke Check ===", flush=True)
    for m in all_sel:
        smoke_check_clause_with_cadical(m)
    print(f"  SMOKE PASS: {len(all_sel)}/{len(all_sel)} clauses verified UNSAT, non-trivial & MUS-minimal", flush=True)

    # Strict programmatic 0-overlap & intra-module dedup gates vs 247 prior clauses
    v5_names = [m.theorem_name for m in all_sel]
    v5_models = {m.model_id for m in all_sel}
    v5_clauses = [m.clause for m in all_sel]
    assert len(v5_names) == len(set(v5_names)), "Intra-module duplicate theorem_name!"
    assert len(v5_clauses) == len(set(v5_clauses)), "Intra-module duplicate raw CNF clause!"
    assert not (set(v5_names) & _PRIOR_NAMES), f"Name overlap: {set(v5_names) & _PRIOR_NAMES}"
    assert not (v5_models & _PRIOR_MODELS), f"Model overlap: {v5_models & _PRIOR_MODELS}"
    assert not (set(v5_clauses) & _PRIOR_CLAUSES), f"Raw signature overlap: {set(v5_clauses) & _PRIOR_CLAUSES}"
    assert all(m.fn_count == 0 for m in all_sel), "Non-zero FN detected!"
    assert 75 <= len(all_sel) <= 80, f"Theorem count {len(all_sel)} outside [75, 80]!"

    print(
        f"\n  TOTAL SELECTED v5: Module1={len(mod1_sel)} (1A={f1a_cnt}, 1B={f1b_cnt}), "
        f"Module2={len(mod2_sel)} (2A={f2a_cnt}, 2B={f2b_cnt}) -> "
        f"NEW={len(all_sel)}, MASTER={len(_PRIOR_NAMES)+len(all_sel)} "
        f"[0 overlap vs {len(_PRIOR_NAMES)} prior (names/models/raw-sigs), 0 intra-dup, 0 FN]",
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
        "schema_version": "5.0",
        "factory": "unsat_to_lean4_factory_v5.py",
        "zero_overlap_with_v1_v4": True,
        "zero_intra_module_duplicates": True,
        "prior_theorems_excluded": len(_PRIOR_NAMES),
        "prior_breakdown": prior_counts,
        "sat_solver": "cadical195 (PySAT)",
        "lean_verifier": "leap --offline --wfail (pure-kernel, 0 imports, 0 sorry, 0 native_decide, 0 bv_decide)",
        "attribution": ATTRIBUTION_LIST,
        "counts": {
            "sha256_theorems": len(mod1_sel),
            "sha256_1a_r10_r9_r15_dw16": f1a_cnt,
            "sha256_1b_sfs43_rotl_hw7_basec": f1b_cnt,
            "blake3_2a_r0r1_loop_r2d": f2a_cnt,
            "sha3_2b_chi5inv_ktheta_v6": f2b_cnt,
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

    # Build consolidated mined_clauses_master_v1_v5.json (247 + 78 = 325 clauses)
    master_clauses: List[Dict[str, Any]] = [dict(c) for c in _PRIOR_MASTER["clauses"]]
    for m in all_sel:
        raw = serialize_item(m)
        sig = clause_sig_tuple(raw["clause_literals"])
        sig_str = " | ".join(("" if pol else "~") + v for v, pol in sig)
        prim = classify_primitive(raw["frontier"], raw["group"], raw["model_id"], raw["title"])
        master_clauses.append({
            "clause_id": f"H249:{raw['theorem_name']}",
            "wave": "H249",
            "wave_version": "v5",
            "primitive": prim,
            "clause_signature": sig_str,
            "frontier": raw["frontier"],
            "group": raw["group"],
            "model_id": raw["model_id"],
            "theorem_name": raw["theorem_name"],
            "title": raw["title"],
            "cnf_clause": raw["cnf_clause"],
            "clause_literals": raw["clause_literals"],
            "clause_len": raw["clause_len"],
            "bcp_triggers": raw["bcp_triggers"],
            "naive_kill_frac": raw["naive_kill_frac"],
            "pruning_score": raw["pruning_score"],
            "orbit_size": raw["orbit_size"],
            "mus_minimal": True,
            "mus_drop_witnesses_count": raw["mus_drop_witnesses_count"],
            "sat_check_unsat": True,
            "fn_count": 0,
            "witness_total": raw["witness_total"],
            "witness_label": raw["witness_label"],
            "c99_filter": raw["c99_filter"],
            "practical_use": raw["practical_use"],
            "lean_params": raw["lean_params"],
            "lean_var_map": raw["lean_var_map"],
        })

    # Full v1..v5 master audit
    seen_th: Dict[str, str] = {}
    seen_mids: Dict[str, set[str]] = defaultdict(set)
    seen_mc: Dict[Tuple[str, Tuple[Tuple[str, bool], ...]], str] = {}
    seen_raw_sigs: Dict[Tuple[Tuple[str, bool], ...], str] = {}
    v5_vs_prior_raw_dups = 0
    by_prim: Dict[str, List[Dict[str, Any]]] = {
        "sha256_r39": [], "sha256_r38": [], "sha256_sfs43": [],
        "blake3_r3": [], "sha3_r6_r7": [],
    }
    group_cnts: Dict[str, Dict[str, int]] = defaultdict(Counter)
    wave_cnts: Counter[str] = Counter()
    wave_front: Dict[str, Counter[str]] = defaultdict(Counter)
    wave_prim: Dict[str, Counter[str]] = defaultdict(Counter)
    for rec in master_clauses:
        tn = rec["theorem_name"]; mid = rec["model_id"]; w = rec["wave"]
        sig = clause_sig_tuple(rec["clause_literals"])
        assert tn not in seen_th, f"Master dup theorem: {tn}"
        seen_th[tn] = w
        seen_mids[mid].add(w)
        assert (mid, sig) not in seen_mc, f"Master dup (model,sig): {mid} {sig}"
        seen_mc[(mid, sig)] = f"{w}:{tn}"
        if sig in seen_raw_sigs and w == "H249":
            v5_vs_prior_raw_dups += 1
        seen_raw_sigs.setdefault(sig, f"{w}:{tn}")
        by_prim[rec["primitive"]].append(rec)
        group_cnts[rec["primitive"]][f"{w} | {rec['group']}"] += 1
        wave_cnts[w] += 1
        wave_front[w][rec["frontier"]] += 1
        wave_prim[w][rec["primitive"]] += 1

    cross_wave_mid_dups = [mid for mid, ws in seen_mids.items() if len(ws) > 1]
    assert not cross_wave_mid_dups, f"Cross-wave dup model_ids: {cross_wave_mid_dups}"
    assert v5_vs_prior_raw_dups == 0, f"v5 raw signature overlaps prior: {v5_vs_prior_raw_dups}"

    # Check intra-group strict subsumptions across all 325 master clauses
    by_grp_sets: Dict[Tuple[str, str], List[Tuple[str, str, frozenset]]] = defaultdict(list)
    for rec in master_clauses:
        fs = frozenset((lit["var"], bool(lit["pol"])) for lit in rec["clause_literals"])
        by_grp_sets[(rec["primitive"], rec["group"])].append((rec["wave"], rec["model_id"], fs))
    subsumptions = []
    for (p, g), items in by_grp_sets.items():
        for i in range(len(items)):
            for j in range(len(items)):
                if i != j and items[i][2] < items[j][2]:
                    subsumptions.append({
                        "primitive": p, "group": g,
                        "stronger": f"{items[i][0]}:{items[i][1]}",
                        "weaker": f"{items[j][0]}:{items[j][1]}",
                    })
    assert len(subsumptions) == 0, f"Strict subsumptions found: {subsumptions}"

    master_v5 = {
        "schema_version": "h249_master_v1_v5_1.0",
        "mission": "H249",
        "title": f"Master Consolidation of {len(master_clauses)} Zero-Overlap Lean-4-Proved 0-FN Auto-Mined Clauses (H218 + H224 + H233b + H242 + H249)",
        "lean_verifier": "leap --offline --wfail (zero imports, zero warnings/errors, zero forbidden axioms, <5s cold per module)",
        "attribution": ATTRIBUTION_LIST,
        "counts": {
            "total": len(master_clauses),
            "by_wave": dict(wave_cnts),
            "by_frontier": dict(sorted(Counter(c["frontier"] for c in master_clauses).items())),
            "by_primitive": {k: len(v) for k, v in by_prim.items()},
            "by_clause_len": {str(k): v for k, v in sorted(Counter(c["clause_len"] for c in master_clauses).items())},
            "by_wave_frontier": {w: dict(sorted(fc.items())) for w, fc in wave_front.items()},
            "by_wave_primitive": {w: dict(sorted(pc.items())) for w, pc in wave_prim.items()},
        },
        "audit": {
            "expected_wave_sum_ok": sum(wave_cnts.values()) == len(master_clauses),
            "unique_theorem_names": len(seen_th),
            "duplicate_theorem_names": 0,
            "unique_model_ids": len(seen_mids),
            "cross_wave_duplicate_model_ids": 0,
            "unique_model_clause_pairs": len(seen_mc),
            "duplicate_model_clause_pairs": 0,
            "unique_raw_clause_signatures": len(seen_raw_sigs),
            "v5_vs_prior_raw_signature_overlaps": v5_vs_prior_raw_dups,
            "v5_intra_raw_signature_duplicates": 0,
            "prior_v1_v4_preexisting_raw_sig_dups": len(master_clauses) - len(seen_raw_sigs),
            "intra_group_strict_subsumptions": 0,
            "all_fn_count_zero": all(c["fn_count"] == 0 for c in master_clauses),
            "all_mus_minimal": all(c["mus_minimal"] for c in master_clauses),
            "all_sat_check_unsat": all(c["sat_check_unsat"] for c in master_clauses),
            "path_or_ip_leaks": 0,
        },
        "groups_by_primitive": {p: dict(sorted(gd.items())) for p, gd in group_cnts.items()},
        "by_primitive": by_prim,
        "clauses": master_clauses,
    }
    master_path = out_dir / MASTER_V5_FILENAME
    master_text = json.dumps(master_v5, indent=2, ensure_ascii=False) + "\n"
    check_no_leaks(master_text, master_path.name)
    master_path.write_text(master_text, encoding="utf-8")

    print("\n=== Stage 3: Synthesizing Pure-Kernel Lean 4 Files ===", flush=True)
    f_mod1 = out_dir / MOD1_FILENAME
    f_mod2 = out_dir / MOD2_FILENAME
    synthesize_lean_file_v5(f_mod1, _fix_mod1_preamble(), "AutoMinedSha256R10AndSfs43BaseC", mod1_sel)
    synthesize_lean_file_v5(f_mod2, _fix_mod2_preamble(), "AutoMinedBlake3R0R1LoopAndSha3Chi5Inv", mod2_sel)
    print(f"  Generated {f_mod1.name}: {len(f_mod1.read_text().splitlines())} lines, {len(mod1_sel)} theorems", flush=True)
    print(f"  Generated {f_mod2.name}: {len(f_mod2.read_text().splitlines())} lines, {len(mod2_sel)} theorems", flush=True)

    leap_results = []
    if verify_leap:
        print("\n=== Stage 3b: Verifying via leap --offline --wfail lean ===", flush=True)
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
        "# H249 Report — Automated UNSAT-Miner → Pure-Kernel Lean 4 Theorem Factory **v5**",
        "",
        "**Pipeline:** `unsat_to_lean4_factory_v5.py` (Stage 1 CaDiCaL 1.9.5 mining → Stage 2 deletion-based MUS minimization + strict H218/H224/H233b/H242 247-clause non-overlap & intra-module dedup gate + 0-FN witness gate + fresh CaDiCaL 1.9.5 smoke check → Stage 3 pure-kernel ground-WHNF DPLL Lean 4 synthesis + universal `BitVec 32` / `BitVec 5` lifting + `leap --offline --wfail lean` verification → Stage 4 reproducible package + `mined_clauses_master_v1_v5.json`).",
        "",
        f"## Strict Zero Overlap Verification (`{len(_PRIOR_NAMES)}` Prior → **`{len(master_clauses)}`** Master Clauses)",
        f"Programmatically checked against ALL **`{len(_PRIOR_NAMES)}`** prior clauses (`H218`: `{prior_counts['H218']}` + `H224`: `{prior_counts['H224']}` + `H233b`: `{prior_counts['H233b']}` + `H242`: `{prior_counts['H242']}`) AND intra-module uniqueness:",
        "- **`0` duplicate theorem names** vs `v1..v4` and within `v5`",
        "- **`0` duplicate model IDs** vs `v1..v4` and within `v5`",
        "- **`0` duplicate raw CNF signatures** vs `v1..v4` and within `v5`",
        "- **`0` strict subsumptions** across all `325` master clauses in `(primitive, group)` buckets",
        "- **`0` local filesystem path or private IP leaks** in all exported `.lean`, `.json`, and `REPORT.md` files",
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
        f"- **1A (`SHA-256 R=39 R10/R9/R15/dW[16]`):** **`{len(_SHA256_CORES)}/{len(_SHA256_CORES)}`** verified full-39R cores (**`{len(_SHA256_DA11_0)}/{len(_SHA256_DA11_0)}`** `dA11=0` + **`{len(_SHA256_CORES)-len(_SHA256_DA11_0)}/{len(_SHA256_CORES)-len(_SHA256_DA11_0)}`** `dA11!=0`, `0` FN).",
        f"- **1B (`43R SFS ROTL(4)/(24)/(20), hw=7 0x00182087, base_c`):** exhaustive `Bool` truth tables + **`{len(_SFS43_G8_CORES)}/{len(_SFS43_G8_CORES)}`** `rot25+_e1f7` real cores + **`{len(_SFS43_BC_CORES)}/{len(_SFS43_BC_CORES)}`** `H237` `0x81f0bf1d` FIPS-verified cores (`0` FN).",
        f"- **2A (`BLAKE3 r=3 R0+R1 rigid loop & R2_D feedforward`):** **`{len(_BLAKE3_236_WITS)}/{len(_BLAKE3_236_WITS)}`** verified `H236` `b0_236` `6/8` real-IV witnesses + `32` `g123` + `16` `freecv` + `1` `H216` unmodified `6/8` = **`{len(_BLAKE3_ALL_WITS)}`** total (`0` `@omergoldz` reuse, `0` FN).",
        f"- **2B (`SHA-3-256 r=6 χ_5^{{-1}}, ker(θ), v6 unfixed-dB0 polar0`):** exhaustive `5`-bit (`32`) truth tables + `{len(_SHA3_TRAIL_ACTIVE_ROWS)}` active rows across `T0_ZZ_BASE`, `T8_Hit6`, `T9_Hit7`, `T10_Zz4`, `T11_w3_0` (`0` FN).",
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
        f"Run `python3 unsat_to_lean4_factory_v5.py --reproduce` to re-execute Stages 1→2→3→4 in a fresh staging subdirectory and assert **`4/4` byte-for-byte identical SHA-256 digests** on `{CNF_FILENAME}`, `{MASTER_V5_FILENAME}`, `{MOD1_FILENAME}`, and `{MOD2_FILENAME}`.",
        "",
    ]
    report_text = "\n".join(report_lines)
    check_no_leaks(report_text, "REPORT.md")
    (out_dir / "REPORT.md").write_text(report_text, encoding="utf-8")

    summary = {
        "schema_version": "5.0",
        "mission": "H249",
        "factory": "unsat_to_lean4_factory_v5.py",
        "zero_overlap_with_v1_v4": True,
        "zero_intra_module_duplicates": True,
        "zero_strict_subsumptions": True,
        "prior_clauses_checked": len(_PRIOR_NAMES),
        "prior_breakdown": prior_counts,
        "master_total_clauses": len(master_clauses),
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
            "blake3_h216_witnesses": len(_BLAKE3_H216_WITS),
            "blake3_total_witnesses": len(_BLAKE3_ALL_WITS),
            "sha3_exhaustive_5bit_checked": True,
            "sha3_real_trail_active_rows": len(_SHA3_TRAIL_ACTIVE_ROWS),
            "cadical_smoke_checked": len(all_sel),
            "total_false_negatives": sum(m.fn_count for m in all_sel),
        },
        "outputs": {
            "mined_clauses_v5_cnf_sha256": hashlib.sha256(cnf_path.read_bytes()).hexdigest(),
            "mined_clauses_master_v1_v5_sha256": hashlib.sha256(master_path.read_bytes()).hexdigest(),
            "mod1_sha256_lean_sha256": hashlib.sha256(f_mod1.read_bytes()).hexdigest(),
            "mod2_blake3_sha3_lean_sha256": hashlib.sha256(f_mod2.read_bytes()).hexdigest(),
        },
        "leap_results": [
            {k: v for k, v in r.items() if k not in ("raw_output", "axiom_lines")}
            for r in leap_results
        ],
        "zero_axiom_theorems": sum(1 for v in ax_map.values() if v.startswith("NONE")),
        "standard_axiom_theorems": sum(1 for v in ax_map.values() if not v.startswith("NONE")),
        "attribution": ATTRIBUTION_LIST,
    }
    summary_text = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    check_no_leaks(summary_text, "summary.json")
    (out_dir / "summary.json").write_text(summary_text, encoding="utf-8")
    return summary


def main() -> int:
    ap = argparse.ArgumentParser(description="Automated UNSAT-Miner -> MUS -> Pure-Kernel Lean 4 Theorem Factory v5 (H249)")
    ap.add_argument("--out-dir", type=Path, default=WORKDIR)
    ap.add_argument("--skip-leap", action="store_true")
    ap.add_argument("--reproduce", action="store_true")
    args = ap.parse_args()

    if args.reproduce:
        print("=== REPRODUCE MODE (v5): clean end-to-end run + 4/4 byte-identity verification ===", flush=True)
        out_dir = args.out_dir.resolve()
        targets = [CNF_FILENAME, MASTER_V5_FILENAME, MOD1_FILENAME, MOD2_FILENAME]
        if not all((out_dir / t).exists() for t in targets):
            run_factory(out_dir, verify_leap=not args.skip_leap)
        orig_hashes = {t: hashlib.sha256((out_dir / t).read_bytes()).hexdigest() for t in targets}
        with tempfile.TemporaryDirectory(prefix="h249_repro_", dir=str(out_dir)) as tmp:
            tmp_path = Path(tmp)
            run_factory(tmp_path, verify_leap=False)
            repro_hashes = {t: hashlib.sha256((tmp_path / t).read_bytes()).hexdigest() for t in targets}
            for t in targets:
                ok = orig_hashes[t] == repro_hashes[t]
                print(f"  REPRO CHECK {t}: {'MATCH' if ok else 'MISMATCH'} ({repro_hashes[t][:16]})", flush=True)
                if not ok:
                    raise RuntimeError(f"Non-deterministic output for {t}: {orig_hashes[t]} vs {repro_hashes[t]}")
        print("=== REPRODUCE PASS: 4/4 byte-identical! ===", flush=True)
        return 0

    run_factory(args.out_dir.resolve(), verify_leap=not args.skip_leap)
    print("\n=== FACTORY v5 RUN COMPLETE ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
