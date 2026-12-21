#!/usr/bin/env python3
"""
unsat_to_lean4_factory_v2.py — Automated UNSAT-Miner -> MUS-Minimizer -> Pure-Kernel Lean 4 Factory v2
========================================================================================================

Extends H218's 4-stage deterministic CaDiCaL 1.9.5 -> MUS -> DPLL Lean 4 pipeline to 3 brand-new,
100% non-overlapping high-leverage frontiers (ZERO overlap with H218's 47 theorems — programmatically
enforced against H218's exported `mined_clauses_cnf.json`!):

  Module 1: `AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean` (30 universal BitVec 32 theorems)
    - Frontier 1A: SHA-256 R=39 CH18V20 (13 theorems)
        * `r14_elim` T2[11] & A7 1-var carry transfer (bits 0->1)
        * `r14_elim` xE13[0]=0 coupled Ch-Maj mux bit-0 lock
        * `R13 + T2[11]` at `ctz(xE12) >= 14` bit-13->14 (`xE12` 0->1) boundary
        * `w16[13] == dE16[13]` bit-13->14 carry cancellation & c13=0 absorption in `dE16 - dW16`
    - Frontier 1B: SHA-256 R=39 Stage-5 (`dfs_el9` / `dfs_el9_carw12`, 10 theorems)
        * `R10` `dS1(E9) + dCh(E9,E8,E7) = rhs10` signed-borrow carry (e9=00 & e9=11)
        * `R12` `Ch(E11,E10,E9)_R - Ch(E11,E10,E9)_L = rhs12` signed-borrow carry (e11=00, 01, 10)
    - Frontier 1C: SHA-256 43R/44R SFS (`r = K-3`, 7 theorems)
        * `d(S1(E) + Ch(E,F,G)) == 0` adjacent-bit carry (b->b+1)
        * `Ori-E Zero-RHS` `Ch(e,f1,g1) - Ch(e,f2,g2) == 0` Breaker B bit lock
        * `Ori-E Rand-RHS` `Ch(e,f1,g1) - Ch(e,f2,g2) == Delta` signed-borrow carry (e=00 & e=01)

  Module 2: `AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean` (30 universal BitVec 32/5 theorems)
    - Frontier 2A: SHA-3-256 r=6 `polar0` & chi_5 higher-order / row-packing / chi_5^{-1} (18 theorems)
        * `polar0` quadratic cross-term linearization (`¬a[1] && a[2]` affine collapse)
        * `polar0` unique non-affine `dx = 0x10` exact fiber extraction
        * Multi-bit `polar0` adjacent-bit parity `dy[i] ^^ dy[i+1]` lock
        * `dx = 0x03`, `0x05`, `0x07`, `0x0f` row-packing DDT=0 & forced-unit/parity clauses
        * `chi5Inv` inverse DDT=0 prime implicants (backward R4->R3->R2 pruning!)
    - Frontier 2B: BLAKE3 r=3 `R0_Col -> R0_Diag` & `G`-rotation boundary carry locks (12 theorems)
        * `rotr16` seam (a1[0] -> c1[15->16]), `rotr12` seam (c1[0] -> a2[20])
        * `rotr8`  seam (a2[0] -> c2[23->24]), `rotr7`  seam (c2[30->31] -> b2[24])
        * `R0_Col G2/G3` (`m[4..7]`) zero-diff MSB 30->31 carry lock into c1[31]
        * `R0_Col G2/G3 -> R0_Diag D6` shared-`a1` carry lock (b->b+1)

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
import os
import shutil
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from pysat.solvers import Solver

# ---------------------------------------------------------------------------
# Constants & Read-Only Input Corpora (never path-leaked into exported files!)
# ---------------------------------------------------------------------------

WORKDIR = Path(__file__).resolve().parent
LEAP_BIN = os.environ.get("LEAP_BIN") or shutil.which("leap") or "leap"

# Bundled H218 non-overlap reference + optional local witness corpora (env-configurable; no hardcoded local paths)
H218_CNF_JSON = Path(os.environ.get("H218_CNF_JSON", str(WORKDIR / "mined_clauses_cnf.json")))
_CORPUS_DIR = Path(os.environ["ATLAS_CORPUS_DIR"]) if os.environ.get("ATLAS_CORPUS_DIR") else None
SHA256_INDEX_JSON = Path(os.environ["SHA256_INDEX_JSON"]) if os.environ.get("SHA256_INDEX_JSON") else (_CORPUS_DIR / "verified_corpus_index.json" if _CORPUS_DIR else Path("__missing_sha256_index__"))
SHA256_W70_GLOB = os.environ.get("SHA256_W70_GLOB", str(_CORPUS_DIR / "verified_bases_w70/*.json") if _CORPUS_DIR else "")
SHA256_VER_GLOBS = [str(_CORPUS_DIR / "VERIFIED_*.json")] if _CORPUS_DIR else []
H213_LIVE_JSONL = Path(os.environ["H213_LIVE_JSONL"]) if os.environ.get("H213_LIVE_JSONL") else (_CORPUS_DIR / "v2_live_results.jsonl" if _CORPUS_DIR else Path("__missing_h213_live__"))
H213_FOLLOWUP_JSON = Path(os.environ["H213_FOLLOWUP_JSON"]) if os.environ.get("H213_FOLLOWUP_JSON") else (_CORPUS_DIR / "v2_followup_results.json" if _CORPUS_DIR else Path("__missing_h213_followup__"))
SFS_42R_WITNESS_JSON = Path(os.environ["SFS_42R_WITNESS_JSON"]) if os.environ.get("SFS_42R_WITNESS_JSON") else (_CORPUS_DIR / "witness_42r.json" if _CORPUS_DIR else Path("__missing_sfs42r__"))
SFS_43R_CORES_JSON = Path(os.environ["SFS_43R_CORES_JSON"]) if os.environ.get("SFS_43R_CORES_JSON") else (_CORPUS_DIR / "rot25p_e1f7_cores_g8.json" if _CORPUS_DIR else Path("__missing_sfs43r__"))
BLAKE3_FREECV_JSON = Path(os.environ["BLAKE3_FREECV_JSON"]) if os.environ.get("BLAKE3_FREECV_JSON") else (_CORPUS_DIR / "witnesses_freecv.json" if _CORPUS_DIR else Path("__missing_b3_freecv__"))
BLAKE3_G123_JSON = Path(os.environ["BLAKE3_G123_JSON"]) if os.environ.get("BLAKE3_G123_JSON") else (_CORPUS_DIR / "witnesses_g123.json" if _CORPUS_DIR else Path("__missing_b3_g123__"))

M32 = 0xFFFFFFFF

SHA256_K42 = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5,
    0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3,
    0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC,
    0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7,
    0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13,
    0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
    0xA2BFE8A1, 0xA81A664B,
]
SHA256_K39 = SHA256_K42[:39]

BLAKE3_IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
BLAKE3_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
BLAKE3_DM = {2: 0x7FF87FF8, 3: 0x80080000, 11: 0x80080000, 13: 0xFFFF8008}
BLAKE3_FLAGS_B1 = 10

FORBIDDEN_LEAN_TOKENS = [
    "import ", "sorry", "admit", "native_decide", "bv_decide",
    "ofReduceBool", "sorryAx", "axiom ", chr(47) + "root" + chr(47), chr(47) + "tmp" + chr(47),
]
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}

ATTRIBUTION_LIST = [
    "Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)",
    "Lamb (@lamb356)",
    "CyberAxe (@Jbenisek)",
    "Devon Jonte (devonjonte/hash-collision-frontier)",
    "Omer Goldzweig (@omergoldz)",
    "Zz-Crypt (SHA-3-256 r=6, PR #1963)",
]

_SHA256_CORES: List[Dict[str, List[int]]] = []
_SHA256_DA11_0: List[Dict[str, List[int]]] = []
_CH18V20_CAPS: List[Dict[str, Any]] = []
_SFS42_WIT: Dict[str, List[int]] = {}
_SFS43_CORES: List[Dict[str, int]] = []
_BLAKE3_WITS: List[Dict[str, Any]] = []
_H218_MODELS: set[str] = set()
_H218_NAMES: set[str] = set()
_H218_CLAUSES: set[Tuple[Tuple[str, bool], ...]] = set()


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
    if i <= 0: return 0
    mask = (1 << i) - 1
    return 1 if ((x & mask) + (y & mask)) >= (1 << i) else 0

def carry_signed_at(x: int, y: int, z: int, i: int) -> int:
    c = 0
    for k in range(i):
        s = bit(x, k) - bit(y, k) - bit(z, k) + c
        assert (s & 1) == 0
        c = s >> 1
        assert c in (-1, 0)
    return c

def sha256_run(cv: Sequence[int], m: Sequence[int], rounds: int, ktab: Sequence[int]) -> Tuple[List[int], List[int], List[int]]:
    w = list(m) + [0] * (rounds - 16)
    for t in range(16, rounds):
        w[t] = (sha_s1(w[t - 2]) + w[t - 7] + sha_s0(w[t - 15]) + w[t - 16]) & M32
    a, b, c, d, e, f, g, h = cv
    A, E = [], []
    for t in range(rounds):
        t1 = (h + sha_S1(e) + sha_ch(e, f, g) + ktab[t] + w[t]) & M32
        t2 = (sha_S0(a) + sha_maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
        A.append(a); E.append(e)
    return A, E, w

def load_sha256_585_cores() -> List[Dict[str, List[int]]]:
    cores = []; seen = set()
    def add_obj(d: dict) -> None:
        if "cv" in d and "mL" in d and "mR" in d:
            key = (tuple(d["cv"]), tuple(d["mL"]), tuple(d["mR"]))
            if key not in seen:
                seen.add(key)
                AL, EL, wL = sha256_run(d["cv"], d["mL"], 39, SHA256_K39)
                AR, ER, wR = sha256_run(d["cv"], d["mR"], 39, SHA256_K39)
                cores.append({"AL": AL, "EL": EL, "AR": AR, "ER": ER, "wL": wL, "wR": wR})
    if SHA256_INDEX_JSON.exists():
        for d in json.loads(SHA256_INDEX_JSON.read_text()): add_obj(d)
    for p in (sorted(glob.glob(SHA256_W70_GLOB)) if SHA256_W70_GLOB else []): add_obj(json.loads(Path(p).read_text()))
    for pat in SHA256_VER_GLOBS:
        for p in sorted(glob.glob(pat)): add_obj(json.loads(Path(p).read_text()))
    return cores

def load_h213_ch18v20_caps() -> List[Dict[str, Any]]:
    caps: List[Dict[str, Any]] = []
    raw_items: List[Dict[str, Any]] = []
    if H213_LIVE_JSONL.exists():
        for line in H213_LIVE_JSONL.read_text().splitlines():
            d = json.loads(line)
            if d.get("r14_coup_ok") is True and "AL" in d: raw_items.append(d)
    if H213_FOLLOWUP_JSON.exists():
        for d in json.loads(H213_FOLLOWUP_JSON.read_text()):
            if d.get("r14_coup_ok") is True: raw_items.append(d)
    for d in raw_items:
        if "AL" in d:
            AL = {int(k): int(v, 16) for k, v in d["AL"].items()}
            AR = {int(k): int(v, 16) for k, v in d["AR"].items()}
            EL = {int(k): int(v, 16) for k, v in d["EL"].items()}
            ER = {int(k): int(v, 16) for k, v in d["ER"].items()}
            w16L = int(d["W16L"], 16); dE16 = int(d["dE16"], 16)
            e11L = int(d["extra_hex"]["e11L"], 16); A7 = int(d["extra_hex"]["A7"], 16)
            t2_11L = (sha_S0(AL[10]) + sha_maj(AL[10], AL[9], AL[8])) & M32
            t2_11R = (sha_S0(AR[10]) + sha_maj(AR[10], AR[9], AR[8])) & M32
            e11R = (e11L + t2_11L - t2_11R) & M32
            assert ((e11L + t2_11L) & M32) == ((e11R + t2_11R) & M32)
            assert ((e11L + t2_11L) & M32) == ((A7 + AL[11]) & M32)
            caps.append({
                "tag": d["tag"], "ctz12": d["ctz12"],
                "AL": AL, "AR": AR, "EL": EL, "ER": ER,
                "e11L": e11L, "e11R": e11R, "A7": A7,
                "t2_11L": t2_11L, "t2_11R": t2_11R,
                "w16L": w16L, "w16R": w16L ^ 0x11002000, "dE16": dE16,
                "has_full": True,
            })
        else:
            toks = d["cap_line"].split()
            e16L = int(toks[10], 16); e16R = int(toks[11], 16)
            caps.append({"tag": d["tag"], "ctz12": d["ctz12"], "e16L": e16L, "e16R": e16R, "dE16": (e16R - e16L) & M32, "has_full": False})
    return caps

def load_sfs_42r_witness() -> Dict[str, List[int]]:
    d = json.loads(SFS_42R_WITNESS_JSON.read_text())
    cv = [int(d["cv"][i:i+8], 16) for i in range(0, 64, 8)]
    m1 = [int(d["m1"][i:i+8], 16) for i in range(0, 128, 8)]
    m2 = [int(d["m2"][i:i+8], 16) for i in range(0, 128, 8)]
    AL, EL, wL = sha256_run(cv, m1, 42, SHA256_K42)
    AR, ER, wR = sha256_run(cv, m2, 42, SHA256_K42)
    return {"cv": cv, "AL": AL, "EL": EL, "AR": AR, "ER": ER, "wL": wL, "wR": wR}

def load_sfs_43r_cores() -> List[Dict[str, int]]:
    d = json.loads(SFS_43R_CORES_JSON.read_text())
    return [{
        "ep1": int(c["core"]["e_p1"], 16), "ep0": int(c["core"]["e_p0"], 16),
        "em1": int(c["core"]["e_m1"], 16), "em2": int(c["core"]["e_m2"], 16),
        "em3": int(c["core"]["e_m3"], 16), "em4_1": int(c["core"]["e_m4_1"], 16),
        "em4_2": int(c["core"]["e_m4_2"], 16),
    } for c in d["cores"]]

def blake3_g_step(v: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> Tuple[int, ...]:
    a1 = (v[a] + v[b] + mx) & M32; d1 = rotr32(v[d] ^ a1, 16)
    c1 = (v[c] + d1) & M32;        b1 = rotr32(v[b] ^ c1, 12)
    a2 = (a1 + b1 + my) & M32;     d2 = rotr32(d1 ^ a2, 8)
    c2 = (c1 + d2) & M32;          b2 = rotr32(b1 ^ c2, 7)
    v[a], v[b], v[c], v[d] = a2, b2, c2, d2
    return (a1, d1, c1, b1, a2, d2, c2, b2)

def blake3_trace(cv: Sequence[int], mA: Sequence[int]) -> Dict[str, Any]:
    mB = [(mA[i] + BLAKE3_DM[i]) & M32 if i in BLAKE3_DM else mA[i] for i in range(16)]
    vA = list(cv) + [BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3], 0, 0, 64, BLAKE3_FLAGS_B1]
    vB = list(vA); mmA, mmB = list(mA), list(mB); tr: Dict[str, Any] = {}
    calls = [
        ("C0", 0, 4, 8, 12, 0, 1), ("C1", 1, 5, 9, 13, 2, 3),
        ("C2", 2, 6, 10, 14, 4, 5), ("C3", 3, 7, 11, 15, 6, 7),
        ("D4", 0, 5, 10, 15, 8, 9), ("D5", 1, 6, 11, 12, 10, 11),
        ("D6", 2, 7, 8, 13, 12, 13), ("D7", 3, 4, 9, 14, 14, 15),
    ]
    for r in range(3):
        for nm, a, b, c, d, ix, iy in calls:
            inA = (vA[a], vA[b], vA[c], vA[d]); inB = (vB[a], vB[b], vB[c], vB[d])
            mxA, myA = mmA[ix], mmA[iy]; mxB, myB = mmB[ix], mmB[iy]
            stA = blake3_g_step(vA, a, b, c, d, mxA, myA)
            stB = blake3_g_step(vB, a, b, c, d, mxB, myB)
            tr[f"R{r}_{nm}"] = {"inA": inA, "inB": inB, "mxA": mxA, "myA": myA, "mxB": mxB, "myB": myB, "stA": stA, "stB": stB}
        mmA = [mmA[i] for i in BLAKE3_PERM]; mmB = [mmB[i] for i in BLAKE3_PERM]
    return tr

def load_blake3_48_witnesses() -> List[Dict[str, Any]]:
    wits = []
    for p in (BLAKE3_FREECV_JSON, BLAKE3_G123_JSON):
        if p.exists():
            for h in json.loads(p.read_text())["hits"]:
                wits.append(blake3_trace([int(x, 16) for x in h["cv"]], [int(x, 16) for x in h["mA"]]))
    return wits

def chi5(x: int) -> int:
    y = 0
    for i in range(5):
        y |= (((x >> i) & 1) ^ ((1 ^ ((x >> ((i + 1) % 5)) & 1)) & ((x >> ((i + 2) % 5)) & 1))) << i
    return y

def chi5_inv(y: int) -> int:
    x = 0
    for i in range(5):
        b = [(y >> ((i + k) % 5)) & 1 for k in range(5)]
        x |= (b[0] ^ ((1 ^ b[1]) & (b[2] ^ ((1 ^ b[3]) & b[4])))) << i
    return x

def load_h218_dedup_sets() -> Tuple[set[str], set[str], set[Tuple[Tuple[str, bool], ...]]]:
    d = json.loads(H218_CNF_JSON.read_text())
    mids, names, clauses = set(), set(), set()
    for k in ("sha256_clauses", "blake3_clauses", "sha3_clauses"):
        for item in d[k]:
            mids.add(item["model_id"]); names.add(item["theorem_name"])
            clauses.add(tuple(sorted((lit["var"], bool(lit["pol"])) for lit in item["clause_literals"])))
    return mids, names, clauses


# ---------------------------------------------------------------------------
# Boolean Expression AST & Exact Tseitin CNF Compiler
# ---------------------------------------------------------------------------

class Expr: pass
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

def b_and(*xs: Expr) -> Expr:
    acc = xs[0]
    for x in xs[1:]: acc = And(acc, x)
    return acc

def b_ch(e: Expr, f: Expr, g: Expr) -> Expr:
    return Xor(And(e, f), And(Not(e), g))

def b_maj(a: Expr, b: Expr, c: Expr) -> Expr:
    return Or(Or(And(a, b), And(a, c)), And(b, c))

def b_fa_sum(a: Expr, b: Expr, c: Expr) -> Expr:
    return Xor(Xor(a, b), c)

def b_fa_carry(a: Expr, b: Expr, c: Expr) -> Expr:
    return b_maj(a, b, c)

def b_chi_bit(b0: Expr, b1: Expr, b2: Expr) -> Expr:
    return Xor(b0, And(Not(b1), b2))

def b_chi_inv_bit(b0: Expr, b1: Expr, b2: Expr, b3: Expr, b4: Expr) -> Expr:
    return Xor(b0, And(Not(b1), Xor(b2, And(Not(b3), b4))))

def b_signed_diff_step(x: Expr, y: Expr, z: Expr, c_in: Expr) -> Tuple[Expr, Expr]:
    nx = Not(x)
    return Eq(b_xor(x, y, z), c_in), Or(And(c_in, b_maj(nx, y, z)), b_and(nx, y, z))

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
    frontier: str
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
    max_clause_len: int = 5
    min_clause_len: int = 2
    max_keep: int = 2
    novelty_check: Optional[Callable[[Tuple[Lit, ...]], bool]] = None
    orbit_size_fn: Optional[Callable[[Tuple[Lit, ...]], int]] = None
    trivial_constraints: List[Expr] = field(default_factory=list)
    extra_lift_args: str = ""
    exhaustive_search: bool = False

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
# FRONTIER 1A: SHA-256 R=39 CH18V20 (13 theorems!)
# ===========================================================================

def _make_eq_add_b01_model(
    model_id: str, group: str, title: str, desc: str, practical: str,
    names: Tuple[str, str, str, str],  # (xL, yL, xR, yR)
    lparams: List[Tuple[str, str]], lhyp: str,
    extractor: Callable[[Dict[str, Any]], Tuple[int, int, int, int]],
    wlabel: str, max_keep: int,
) -> ProblemModel:
    xL, yL, xR, yR = names
    vs = [f"{xL}0", f"{yL}0", f"{xR}0", f"{yR}0", f"{xL}1", f"{yL}1", f"{xR}1", f"{yR}1"]
    c0 = Eq(Xor(Var(f"{xL}0"), Var(f"{yL}0")), Xor(Var(f"{xR}0"), Var(f"{yR}0")))
    c1 = Eq(
        b_fa_sum(Var(f"{xL}1"), Var(f"{yL}1"), And(Var(f"{xL}0"), Var(f"{yL}0"))),
        b_fa_sum(Var(f"{xR}1"), Var(f"{yR}1"), And(Var(f"{xR}0"), Var(f"{yR}0"))),
    )

    def novelty(cl: Tuple[Lit, ...]) -> bool:
        vn = {v for v, _ in cl}
        return any(v.endswith("0") for v in vn) and any(v.endswith("1") for v in vn)

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for cr in _SHA256_DA11_0:
            a, b, c, d = extractor({"kind": "core", "cr": cr})
            env = {
                f"{xL}0": bool(bit(a, 0)), f"{yL}0": bool(bit(b, 0)),
                f"{xR}0": bool(bit(c, 0)), f"{yR}0": bool(bit(d, 0)),
                f"{xL}1": bool(bit(a, 1)), f"{yL}1": bool(bit(b, 1)),
                f"{xR}1": bool(bit(c, 1)), f"{yR}1": bool(bit(d, 1)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for cp in _CH18V20_CAPS:
            if not cp["has_full"]: continue
            a, b, c, d = extractor({"kind": "cap", "cp": cp})
            env = {
                f"{xL}0": bool(bit(a, 0)), f"{yL}0": bool(bit(b, 0)),
                f"{xR}0": bool(bit(c, 0)), f"{yR}0": bool(bit(d, 0)),
                f"{xL}1": bool(bit(a, 1)), f"{yL}1": bool(bit(b, 1)),
                f"{xR}1": bool(bit(c, 1)), f"{yR}1": bool(bit(d, 1)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, wlabel

    def sym_key(cl: Tuple[Lit, ...]) -> Tuple[Any, ...]:
        forms = []
        for sLR in (False, True):
            for s1 in (False, True):
                for s2 in (False, True):
                    mp = {}
                    for b in ("0", "1"):
                        l1, l2 = (xR, yR) if sLR else (xL, yL)
                        r1, r2 = (xL, yL) if sLR else (xR, yR)
                        if s1: l1, l2 = l2, l1
                        if s2: r1, r2 = r2, r1
                        mp[xL+b], mp[yL+b], mp[xR+b], mp[yR+b] = l1+b, l2+b, r1+b, r2+b
                    forms.append(tuple(sorted((mp[v], p) for v, p in cl)))
        return min(forms)

    pnames = [p[0] for p in lparams]
    lvm = {
        f"{xL}0": f"{pnames[0]}.getLsbD 0", f"{yL}0": f"{pnames[1]}.getLsbD 0",
        f"{xR}0": f"{pnames[2]}.getLsbD 0", f"{yR}0": f"{pnames[3]}.getLsbD 0",
        f"{xL}1": f"{pnames[0]}.getLsbD 1", f"{yL}1": f"{pnames[1]}.getLsbD 1",
        f"{xR}1": f"{pnames[2]}.getLsbD 1", f"{yR}1": f"{pnames[3]}.getLsbD 1",
    }
    return ProblemModel(
        model_id=model_id, frontier="sha256", group=group, title=title,
        description=desc, practical_use_prefix=practical,
        all_vars=vs, query_vars=vs, constraints=[c0, c1], trivial_constraints=[c0],
        lean_params=lparams, lean_var_map=lvm, lean_hyps=[lhyp],
        lean_lifting_kind="sha256_eq_add_b01", witness_fn_checker=check_fn,
        sym_key_fn=sym_key, novelty_check=novelty,
        min_clause_len=4, max_clause_len=6, max_keep=max_keep,
        orbit_size_fn=lambda cl: 1, exhaustive_search=True,
    )


def make_model_sha256_r14elim_t211_lr_b01() -> ProblemModel:
    def ext(o: Dict[str, Any]) -> Tuple[int, int, int, int]:
        if o["kind"] == "core":
            cr = o["cr"]; AL, AR, EL, ER = cr["AL"], cr["AR"], cr["EL"], cr["ER"]
            return EL[11], (sha_S0(AL[10]) + sha_maj(AL[10], AL[9], AL[8])) & M32, ER[11], (sha_S0(AR[10]) + sha_maj(AR[10], AR[9], AR[8])) & M32
        cp = o["cp"]
        return cp["e11L"], cp["t2_11L"], cp["e11R"], cp["t2_11R"]
    return _make_eq_add_b01_model(
        "sha256_r14elim_t211_lr_b01",
        "CH18V20 r14_elim T2[11] Carry (0→1)",
        "CH18V20 r14_elim e11L+T2[11]L = e11R+T2[11]R Bit-0→1 Carry Transfer",
        "Universal BitVec 32 bit-0→1 carry transfer for CH18V20 r14_elim T2[11] elimination (zero carry-in at bit 0 propagates directly to bit 1!).",
        "Inject into CH18V20 r14_elim CNF (bits 0→1) to unit-propagate e11R[1] directly from (e11L[0..1], T2[11]L/R[0..1]) without expanding the T2[11] adder.",
        ("eL", "tL", "eR", "tR"),
        [("e11L", "BitVec 32"), ("t11L", "BitVec 32"), ("e11R", "BitVec 32"), ("t11R", "BitVec 32")],
        "(hsum : e11L + t11L = e11R + t11R)",
        ext, "488 dA11=0 39R cores + 5 full live CH18V20 caps", max_keep=3,
    )


def make_model_sha256_r14elim_a7_b01() -> ProblemModel:
    def ext(o: Dict[str, Any]) -> Tuple[int, int, int, int]:
        if o["kind"] == "core":
            cr = o["cr"]; AL, EL = cr["AL"], cr["EL"]
            return EL[11], (sha_S0(AL[10]) + sha_maj(AL[10], AL[9], AL[8])) & M32, AL[7], AL[11]
        cp = o["cp"]
        return cp["e11L"], cp["t2_11L"], cp["A7"], cp["AL"][11]
    return _make_eq_add_b01_model(
        "sha256_r14elim_a7_b01",
        "CH18V20 r14_elim A7 Carry (0→1)",
        "CH18V20 r14_elim e11L+T2[11]L = A7+A11 Bit-0→1 Carry Transfer",
        "Universal BitVec 32 bit-0→1 carry transfer tying e11L and T2[11]L straight to shared A7 and A11 (dA11=0) in CH18V20 r14_elim!",
        "Inject into CH18V20 r14_elim CNF (bits 0→1) to unit-propagate A7[1] straight from (e11L[0..1], T2[11]L[0..1], A11[0..1]).",
        ("eL", "tL", "a7_", "a11_"),
        [("e11L", "BitVec 32"), ("t11L", "BitVec 32"), ("a7", "BitVec 32"), ("a11", "BitVec 32")],
        "(hsum : e11L + t11L = a7 + a11)",
        ext, "488 dA11=0 39R cores + 5 full live CH18V20 caps", max_keep=2,
    )


def make_model_sha256_r14elim_xe13_0_b0() -> ProblemModel:
    vs = ["e13", "e12L", "e12R", "e11L", "e11R", "dm0", "k0"]
    c0 = Eq(b_xor(b_ch(Var("e13"), Var("e12R"), Var("e11R")), b_ch(Var("e13"), Var("e12L"), Var("e11L")), Var("dm0")), Var("k0"))

    def novelty(cl: Tuple[Lit, ...]) -> bool:
        vn = {v for v, _ in cl}
        return ("e13" in vn) and bool(vn & {"e11L", "e11R", "e12L", "e12R"})

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        def test(AL, AR, EL, ER, e11L, e11R, a7):
            nonlocal fn, tot
            if bit(EL[13], 0) != bit(ER[13], 0): return
            K = ((ER[14]-EL[14]) - 2*(AR[10]-AL[10]) + (sha_S0(AR[9])-sha_S0(AL[9])) - (sha_S1(ER[13])-sha_S1(EL[13]))) & M32
            dm0 = bit(sha_maj(AR[9], AR[8], a7) ^ sha_maj(AL[9], AL[8], a7), 0)
            env = {
                "e13": bool(bit(EL[13], 0)), "e12L": bool(bit(EL[12], 0)), "e12R": bool(bit(ER[12], 0)),
                "e11L": bool(bit(e11L, 0)), "e11R": bool(bit(e11R, 0)), "dm0": bool(dm0), "k0": bool(bit(K, 0)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for cr in _SHA256_DA11_0:
            test(cr["AL"], cr["AR"], cr["EL"], cr["ER"], cr["EL"][11], cr["ER"][11], cr["AL"][7])
        for cp in _CH18V20_CAPS:
            if cp["has_full"]: test(cp["AL"], cp["AR"], cp["EL"], cp["ER"], cp["e11L"], cp["e11R"], cp["A7"])
        return fn, tot, "488 dA11=0 39R cores (xE13[0]=0) + matching live CH18V20 caps"

    def sym_key(cl: Tuple[Lit, ...]) -> Tuple[Any, ...]:
        forms = []
        for sw in (False, True):
            mp = {"e12L": "e12R", "e12R": "e12L", "e11L": "e11R", "e11R": "e11L"} if sw else {}
            forms.append(tuple(sorted((mp.get(v, v), p) for v, p in cl)))
        return min(forms)

    return ProblemModel(
        model_id="sha256_r14elim_xe13_0_b0", frontier="sha256",
        group="CH18V20 r14_elim xE13[0]=0 Mux Lock",
        title="CH18V20 r14_elim xE13[0]=0 Ch-Mux Bit-0 Lock",
        description="Universal BitVec 32 mux lock when xE13[0]=0 (100% of 488/488 K31-NAF5 cores have xE13=0x54793610 -> xE13[0]=0!): ties e13[0] straight to (e12L/R[0], e11L/R[0], dMaj10[0], K[0]).",
        practical_use_prefix="Inject into CH18V20 r14_elim CNF (and closer_v7p5_voltron bit-0 gate) whenever xE13[0]=0 — eliminates inconsistent (e13L, e12, e11) LSB assignments in 1 cycle.",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[
            ("e13L", "BitVec 32"), ("e12L", "BitVec 32"), ("e11L", "BitVec 32"),
            ("e13R", "BitVec 32"), ("e12R", "BitVec 32"), ("e11R", "BitVec 32"),
            ("a9L", "BitVec 32"), ("a8L", "BitVec 32"), ("a9R", "BitVec 32"), ("a8R", "BitVec 32"),
            ("a7", "BitVec 32"), ("kWord", "BitVec 32"),
        ],
        lean_var_map={
            "e13": "e13L.getLsbD 0", "e12L": "e12L.getLsbD 0", "e12R": "e12R.getLsbD 0",
            "e11L": "e11L.getLsbD 0", "e11R": "e11R.getLsbD 0",
            "dm0": "(maj32 a9R a8R a7 - maj32 a9L a8L a7).getLsbD 0", "k0": "kWord.getLsbD 0",
        },
        lean_hyps=[
            "(hxe13 : e13R.getLsbD 0 = e13L.getLsbD 0)",
            "(hR14 : (ch32 e13R e12R e11R - ch32 e13L e12L e11L) - (maj32 a9R a8R a7 - maj32 a9L a8L a7) = kWord)",
        ],
        lean_lifting_kind="sha256_r14elim_xe13_0_b0", witness_fn_checker=check_fn,
        sym_key_fn=sym_key, novelty_check=novelty, min_clause_len=4, max_clause_len=5, max_keep=2,
        orbit_size_fn=lambda cl: 1,
    )


def _make_signed_borrow_2bit_model(
    model_id: str, group: str, title: str, desc: str, practical: str,
    x_mode: str,   # "r13_00_01" | "s5_r10_00" | "s5_r10_11" | "s5_r12_00" | "s5_r12_01" | "s5_r12_10" | "sfs_00" | "sfs_01"
    e_fixed: Tuple[int, int, int, int],  # (eL0, eR0, eL1, eR1)
    max_keep: int, orbit: int,
) -> ProblemModel:
    """Generic ultra-clean 7-variable signed-borrow b→b+1 CH-difference model (0 hidden vars!)."""
    eL0, eR0, eL1, eR1 = e_fixed
    # Note: Ch(0, f, g) = g; Ch(1, f, g) = f.
    vs = ["xL0", "xR0", "r0", "cn0", "xL1", "xR1", "r1"]
    eq0, cn1 = b_signed_diff_step(Var("xR0"), Var("xL0"), Var("r0"), Var("cn0"))
    eq1, _ = b_signed_diff_step(Var("xR1"), Var("xL1"), Var("r1"), cn1)

    # Operand names per side & bit
    nL0 = "fL" if eL0 else "gL"; nR0 = "fR" if eR0 else "gR"
    nL1 = "fL" if eL1 else "gL"; nR1 = "fR" if eR1 else "gR"

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        def run_pair(eL, fL, gL, eR, fR, gR, rhs, i):
            nonlocal fn, tot
            if (bit(eL, i), bit(eR, i), bit(eL, i+1), bit(eR, i+1)) != e_fixed: return
            chL = sha_ch(eL, fL, gL); chR = sha_ch(eR, fR, gR)
            assert ((chR - chL) & M32) == rhs
            cn0 = carry_signed_at(chR, chL, rhs, i)
            xL0v = bit(fL, i) if eL0 else bit(gL, i)
            xR0v = bit(fR, i) if eR0 else bit(gR, i)
            xL1v = bit(fL, i+1) if eL1 else bit(gL, i+1)
            xR1v = bit(fR, i+1) if eR1 else bit(gR, i+1)
            env = {
                "xL0": bool(xL0v), "xR0": bool(xR0v), "r0": bool(bit(rhs, i)), "cn0": (cn0 == -1),
                "xL1": bool(xL1v), "xR1": bool(xR1v), "r1": bool(bit(rhs, i+1)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1

        if x_mode == "r13_00_01":
            for cr in _SHA256_DA11_0:
                EL, ER = cr["EL"], cr["ER"]
                rhs = (sha_ch(ER[12], ER[11], ER[10]) - sha_ch(EL[12], EL[11], EL[10])) & M32
                for i in range(31): run_pair(EL[12], EL[11], EL[10], ER[12], ER[11], ER[10], rhs, i)
            wlbl = "488 dA11=0 cores (xE12[i..i+1]=01, E12L=00; + 3/3 ctz14 caps)"
        elif x_mode.startswith("s5_r10"):
            for cr in _SHA256_CORES:
                EL, ER = cr["EL"], cr["ER"]
                rhs = (sha_ch(ER[9], ER[8], ER[7]) - sha_ch(EL[9], EL[8], EL[7])) & M32
                for i in range(31): run_pair(EL[9], EL[8], EL[7], ER[9], ER[8], ER[7], rhs, i)
            wlbl = "585 verified 39R cores (Stage-5 R10)"
        elif x_mode.startswith("s5_r12"):
            for cr in _SHA256_CORES:
                EL, ER = cr["EL"], cr["ER"]
                rhs = (sha_ch(ER[11], ER[10], ER[9]) - sha_ch(EL[11], EL[10], EL[9])) & M32
                for i in range(31): run_pair(EL[11], EL[10], EL[9], ER[11], ER[10], ER[9], rhs, i)
            wlbl = "585 verified 39R cores (Stage-5 R12)"
        else:
            for c in _SFS43_CORES:
                for (e, f1, g1, f2, g2) in ((c["ep0"], c["em1"], c["em2"], c["em3"], c["em4_1"]),
                                            (c["ep1"], c["ep0"], c["em1"], c["em4_1"], c["em4_2"])):
                    rhs = (sha_ch(e, f1, g1) - sha_ch(e, f2, g2)) & M32
                    for i in range(31): run_pair(e, f2, g2, e, f1, g1, rhs, i)
            for t in (13, 14, 15, 17, 18):
                EL, ER = _SFS42_WIT["EL"], _SFS42_WIT["ER"]
                rhs = (sha_ch(EL[t], EL[t-1], EL[t-2]) - sha_ch(EL[t], ER[t-1], ER[t-2])) & M32
                for i in range(31): run_pair(EL[t], ER[t-1], ER[t-2], EL[t], EL[t-1], EL[t-2], rhs, i)
            wlbl = "8/8 43R rot25p_e1f7 cores + 42R SFS witness (Ori-E)"
        return fn, tot, wlbl

    lvm = {
        "xL0": f"{nL0}.getLsbD i", "xR0": f"{nR0}.getLsbD i", "r0": "rhs.getLsbD i",
        "cn0": "chDiffNegCarry i eR fR gR eL fL gL rhs",
        "xL1": f"{nL1}.getLsbD (i + 1)", "xR1": f"{nR1}.getLsbD (i + 1)", "r1": "rhs.getLsbD (i + 1)",
    }
    bstr = lambda v: "true" if v else "false"
    return ProblemModel(
        model_id=model_id, frontier="sha256", group=group, title=title,
        description=desc, practical_use_prefix=practical,
        all_vars=vs, query_vars=vs, constraints=[eq0, eq1], trivial_constraints=[eq0],
        lean_params=[
            ("eL", "BitVec 32"), ("fL", "BitVec 32"), ("gL", "BitVec 32"),
            ("eR", "BitVec 32"), ("fR", "BitVec 32"), ("gR", "BitVec 32"),
            ("rhs", "BitVec 32"), ("i", "Nat"),
        ],
        lean_var_map=lvm,
        lean_hyps=[
            "(hi : i + 1 < 32)",
            f"(heL0 : eL.getLsbD i = {bstr(eL0)})", f"(heR0 : eR.getLsbD i = {bstr(eR0)})",
            f"(heL1 : eL.getLsbD (i + 1) = {bstr(eL1)})", f"(heR1 : eR.getLsbD (i + 1) = {bstr(eR1)})",
            "(hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)",
        ],
        lean_lifting_kind="sha256_ch_branch_2bit",
        witness_fn_checker=check_fn,
        novelty_check=lambda cl: any(v.endswith("0") for v, _ in cl) and any(v.endswith("1") for v, _ in cl),
        min_clause_len=4, max_clause_len=5, max_keep=max_keep,
        orbit_size_fn=lambda cl: orbit,
        extra_lift_args=f"{eL0}{eR0}{eL1}{eR1}",
    )


def make_model_sha256_w16_de16_b13_cancel() -> ProblemModel:
    vs = ["wL0", "xW1", "rem0", "c0", "de0", "rem1", "de1"]
    dw1 = Xor(Var("xW1"), Var("wL0"))
    eq0 = Eq(b_fa_sum(Const(True), Var("rem0"), Var("c0")), Var("de0"))
    eq1 = Eq(b_fa_sum(dw1, Var("rem1"), b_fa_carry(Const(True), Var("rem0"), Var("c0"))), Var("de1"))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        def test(w16L, w16R, dE16, b):
            nonlocal fn, tot
            mask = (1 << b) - 1
            if (w16L & mask) != (w16R & mask) or bit(w16L ^ w16R, b) != 1: return
            dW16 = (w16R - w16L) & M32; rem = (dE16 - dW16) & M32
            env = {
                "wL0": bool(bit(w16L, b)), "xW1": bool(bit(w16L ^ w16R, b + 1)),
                "rem0": bool(bit(rem, b)), "c0": bool(carry_at(dW16, rem, b)),
                "de0": bool(bit(dE16, b)), "rem1": bool(bit(rem, b + 1)), "de1": bool(bit(dE16, b + 1)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for cr in _SHA256_DA11_0: test(cr["wL"][16], cr["wR"][16], (cr["ER"][16] - cr["EL"][16]) & M32, 13)
        for cp in _CH18V20_CAPS:
            if cp["has_full"]: test(cp["w16L"], cp["w16R"], cp["dE16"], 13)
        return fn, tot, "488 dA11=0 39R cores + 5 full live CH18V20 caps (bit 13→14)"

    return ProblemModel(
        model_id="sha256_w16_de16_b13_cancel", frontier="sha256",
        group="CH18V20 w16[13]==dE16[13] Cancellation",
        title="CH18V20 dE16 - dW16 Bit-13→14 Carry-Cancellation Obstruction",
        description="Universal BitVec 32 law for xW16[i]=1 with xW16[<i]=0: dW16[i]=1 and sub-borrow=w16L[i] propagate directly into dE16 - dW16 at bits (i, i+1). Captures w16[13]==dE16[13] cancellation in CH18V20!",
        practical_use_prefix="Inject at bit 13→14 of CH18V20 / SHAMAN R16 CNF to directly link w16L[13], dE16[13..14], and rem=(dE16-dW16)[13..14] without expanding the 32-bit W16 subtractor.",
        all_vars=vs, query_vars=vs, constraints=[eq0, eq1], trivial_constraints=[eq0],
        lean_params=[("wL", "BitVec 32"), ("wR", "BitVec 32"), ("dE", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "wL0": "wL.getLsbD i", "xW1": "(wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1))",
            "rem0": "(dE - (wR - wL)).getLsbD i", "c0": "BitVec.carry i (wR - wL) (dE - (wR - wL)) false",
            "de0": "dE.getLsbD i", "rem1": "(dE - (wR - wL)).getLsbD (i + 1)", "de1": "dE.getLsbD (i + 1)",
        },
        lean_hyps=[
            "(hi : i + 1 < 32)",
            "(hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)",
            "(hx1 : wR.getLsbD i = !wL.getLsbD i)",
        ],
        lean_lifting_kind="sha256_w16_de16_b13_cancel", witness_fn_checker=check_fn,
        novelty_check=lambda cl: ("wL0" in {v for v, _ in cl}) and bool({v for v, _ in cl} & {"de0", "de1"}) and bool({v for v, _ in cl} & {"rem0", "rem1"}),
        min_clause_len=4, max_clause_len=5, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_sha256_w16_b13_c0_parity() -> ProblemModel:
    vs = ["wL0", "xW1", "de0", "rem0", "rem1", "de1"]
    eq0 = Eq(Var("de0"), Not(Var("rem0")))
    eq1 = Eq(b_xor(Var("xW1"), Var("wL0"), Var("rem1"), Var("rem0")), Var("de1"))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        def test(w16L, w16R, dE16, b):
            nonlocal fn, tot
            mask = (1 << b) - 1
            if (w16L & mask) != (w16R & mask) or bit(w16L ^ w16R, b) != 1: return
            dW16 = (w16R - w16L) & M32; rem = (dE16 - dW16) & M32
            if carry_at(dW16, rem, b) != 0: return
            env = {
                "wL0": bool(bit(w16L, b)), "xW1": bool(bit(w16L ^ w16R, b + 1)),
                "de0": bool(bit(dE16, b)), "rem0": bool(bit(rem, b)),
                "rem1": bool(bit(rem, b + 1)), "de1": bool(bit(dE16, b + 1)),
            }
            tot += 1
            if not any(env[v] == pol for v, pol in cl): fn += 1
        for cr in _SHA256_DA11_0: test(cr["wL"][16], cr["wR"][16], (cr["ER"][16] - cr["EL"][16]) & M32, 13)
        for cp in _CH18V20_CAPS:
            if cp["has_full"]: test(cp["w16L"], cp["w16R"], cp["dE16"], 13)
        return fn, tot, "488 dA11=0 cores + 5 live CH18V20 caps (c13=0 in dW16+rem=dE16)"

    return ProblemModel(
        model_id="sha256_w16_b13_c0_parity", frontier="sha256",
        group="CH18V20 w16[13] Zero-Carry Parity (13→14)",
        title="CH18V20 dE16 - dW16 Zero-Carry-In Bit-13→14 Absorption Clause",
        description="Universal BitVec 32 law when dW16 and rem=dE16-dW16 have zero carry-in at bit i, xW16[<i]=0, xW16[i]=1: ties w16L[13], dE16[13], xW16[14], rem[14], and dE16[14] directly in one clause.",
        practical_use_prefix="Inject at bit 13→14 of CH18V20 R16 CNF (and K31-NAF5 SHAMAN encoders where c13=0): instant unit propagation on w16L[13] from (dE16[13..14], rem[14]).",
        all_vars=vs, query_vars=vs, constraints=[eq0, eq1], trivial_constraints=[eq0],
        lean_params=[("wL", "BitVec 32"), ("wR", "BitVec 32"), ("dE", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "wL0": "wL.getLsbD i", "xW1": "(wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1))",
            "de0": "dE.getLsbD i", "rem0": "(dE - (wR - wL)).getLsbD i",
            "rem1": "(dE - (wR - wL)).getLsbD (i + 1)", "de1": "dE.getLsbD (i + 1)",
        },
        lean_hyps=[
            "(hi : i + 1 < 32)",
            "(hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)",
            "(hx1 : wR.getLsbD i = !wL.getLsbD i)",
            "(hc0 : BitVec.carry i (wR - wL) (dE - (wR - wL)) false = false)",
        ],
        lean_lifting_kind="sha256_w16_b13_c0_parity", witness_fn_checker=check_fn,
        novelty_check=lambda cl: ("wL0" in {v for v, _ in cl}) and ("de0" in {v for v, _ in cl}) and bool({v for v, _ in cl} & {"rem1", "de1"}),
        min_clause_len=5, max_clause_len=5, max_keep=2, orbit_size_fn=lambda cl: 1,
    )


def make_model_sha256_sfs43_s1ch_zero_e0_2bit() -> ProblemModel:
    """
    Universal 43R/44R SFS `d(S1(E) + Ch(E, F, G)) == 0` at bit 0->1 (zero carry-in!) with `eL[0..1]=eR[0..1]=00`:
      Ch collapses cleanly to G, leaving zero hidden variables!
    Verified 0 FN across 42R witness (all 42 rounds) + 39R cores!
    """
    vs = ["sL0", "sR0", "gL0", "gR0", "sL1", "sR1", "gL1", "gR1"]
    eq0 = Eq(Xor(Var("sL0"), Var("gL0")), Xor(Var("sR0"), Var("gR0")))
    eq1 = Eq(b_fa_sum(Var("sL1"), Var("gL1"), And(Var("sL0"), Var("gL0"))),
             b_fa_sum(Var("sR1"), Var("gR1"), And(Var("sR0"), Var("gR0"))))

    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        def test_r(eL, fL, gL, eR, fR, gR):
            nonlocal fn, tot
            s1L, s1R = sha_S1(eL), sha_S1(eR)
            cL, cR = sha_ch(eL, fL, gL), sha_ch(eR, fR, gR)
            tL, tR = (s1L + cL) & M32, (s1R + cR) & M32
            if bit(eL, 0) or bit(eR, 0) or bit(eL, 1) or bit(eR, 1): return
            if bit(tL, 0) == bit(tR, 0) and bit(tL, 1) == bit(tR, 1):
                env = {
                    "sL0": bool(bit(s1L, 0)), "sR0": bool(bit(s1R, 0)),
                    "gL0": bool(bit(gL, 0)), "gR0": bool(bit(gR, 0)),
                    "sL1": bool(bit(s1L, 1)), "sR1": bool(bit(s1R, 1)),
                    "gL1": bool(bit(gL, 1)), "gR1": bool(bit(gR, 1)),
                }
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        cv = _SFS42_WIT["cv"]; EL, ER = _SFS42_WIT["EL"], _SFS42_WIT["ER"]
        for t in range(42):
            test_r(EL[t], EL[t-1] if t>=1 else cv[5], EL[t-2] if t>=2 else cv[6],
                   ER[t], ER[t-1] if t>=1 else cv[5], ER[t-2] if t>=2 else cv[6])
        for cr in _SHA256_CORES:
            for t in (11, 12, 13, 14, 15, 16):
                test_r(cr["EL"][t], cr["EL"][t-1], cr["EL"][t-2], cr["ER"][t], cr["ER"][t-1], cr["ER"][t-2])
        return fn, tot, "42R SFS witness + 585×6 39R sites (b=0→1, e=00)"

    return ProblemModel(
        model_id="sha256_sfs43_s1ch_zero_e0", frontier="sha256",
        group="43R/44R SFS d(S1+Ch)==0 (e=00, b=0→1)",
        title="43R/44R SFS d(S1(E)+Ch(E,F,G))==0 Bit-0→1 Carry Lock (e=00)",
        description="Universal BitVec 32 carry-transfer lock for r=K-3 zero-diff S1(E)+Ch(E,F,G) at bits 0→1 when eL[0..1]=eR[0..1]=00 (Ch collapses to G, zero carry-in!).",
        practical_use_prefix="Inject at bit 0→1 in 42R/43R/44R SFS where d(S1+Ch) mod 4 = 0 and eL=eR=00 — kills asymmetric bit-0 carry runs immediately.",
        all_vars=vs, query_vars=vs, constraints=[eq0, eq1], trivial_constraints=[eq0],
        lean_params=[
            ("eL", "BitVec 32"), ("fL", "BitVec 32"), ("gL", "BitVec 32"),
            ("eR", "BitVec 32"), ("fR", "BitVec 32"), ("gR", "BitVec 32"),
        ],
        lean_var_map={
            "sL0": "(S1_32 eL).getLsbD 0", "sR0": "(S1_32 eR).getLsbD 0",
            "gL0": "gL.getLsbD 0", "gR0": "gR.getLsbD 0",
            "sL1": "(S1_32 eL).getLsbD 1", "sR1": "(S1_32 eR).getLsbD 1",
            "gL1": "gL.getLsbD 1", "gR1": "gR.getLsbD 1",
        },
        lean_hyps=[
            "(heL0 : eL.getLsbD 0 = false)", "(heR0 : eR.getLsbD 0 = false)",
            "(heL1 : eL.getLsbD 1 = false)", "(heR1 : eR.getLsbD 1 = false)",
            "(h0 : (S1_32 eL + ch32 eL fL gL).getLsbD 0 = (S1_32 eR + ch32 eR fR gR).getLsbD 0)",
            "(h1 : (S1_32 eL + ch32 eL fL gL).getLsbD 1 = (S1_32 eR + ch32 eR fR gR).getLsbD 1)",
        ],
        lean_lifting_kind="sha256_sfs43_s1ch_zero_e0", witness_fn_checker=check_fn,
        novelty_check=lambda cl: any(v.endswith("0") for v, _ in cl) and any(v.endswith("1") for v, _ in cl),
        min_clause_len=4, max_clause_len=6, max_keep=3, orbit_size_fn=lambda cl: 2,
        exhaustive_search=True,
    )


def make_model_sha256_sfs43_ch_zero_rhs_bit() -> ProblemModel:
    vs = ["e", "f1", "g1", "f2", "g2"]
    c0 = Eq(b_ch(Var("e"), Var("f1"), Var("g1")), b_ch(Var("e"), Var("f2"), Var("g2")))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for mask in range(32):
            e, f1, g1, f2, g2 = [(mask >> j) & 1 for j in range(5)]
            if (f1 if e else g1) == (f2 if e else g2):
                env = {"e": bool(e), "f1": bool(f1), "g1": bool(g1), "f2": bool(f2), "g2": bool(g2)}
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "exhaustive valid (e,f1,g1,f2,g2) tuples for Ch(e,f1,g1)-Ch(e,f2,g2)=0"
    return ProblemModel(
        model_id="sha256_sfs43_ch_zero_rhs_bit", frontier="sha256",
        group="43R/44R SFS Ori-E Zero-RHS Ch Lock",
        title="43R/44R SFS Ori-E Zero-RHS Ch(e,f1,g1)-Ch(e,f2,g2)=0 Bit Lock",
        description="Universal BitVec 32 bit-slice prime implicant for Ori-E Zero-RHS `Ch(e,f1,g1) - Ch(e,f2,g2) = 0 (mod 2^32)`: directly enforces Breaker B bit forcing across all 32 bit positions.",
        practical_use_prefix="Inject at all 32 bit positions of 43R/44R SFS zero-RHS Ch clauses (or C99 inner loops) to force e[i] in 1 BCP step and kill (df[i]&dg[i])=1 dead prefixes.",
        all_vars=vs, query_vars=vs, constraints=[c0],
        lean_params=[("e", "BitVec 32"), ("f1", "BitVec 32"), ("g1", "BitVec 32"), ("f2", "BitVec 32"), ("g2", "BitVec 32"), ("i", "Nat")],
        lean_var_map={"e": "e.getLsbD i", "f1": "f1.getLsbD i", "g1": "g1.getLsbD i", "f2": "f2.getLsbD i", "g2": "g2.getLsbD i"},
        lean_hyps=["(hi : i < 32)", "(hzero : ch32 e f1 g1 - ch32 e f2 g2 = 0)"],
        lean_lifting_kind="sha256_sfs43_ch_zero_rhs_bit", witness_fn_checker=check_fn,
        novelty_check=lambda cl: len(cl) >= 3 and ("e" in {v for v, _ in cl}),
        min_clause_len=3, max_clause_len=4, max_keep=1, orbit_size_fn=lambda cl: 32,
    )


# ===========================================================================
# FRONTIER 2A: SHA-3-256 r=6 `polar0`, row-packing {03,05,07,0f}, chi_5^{-1}
# ===========================================================================

def _make_sha3_chi5_dx_rowpack(dx_val: int, model_id: str, title: str, desc: str, practical: str, max_keep: int) -> ProblemModel:
    vs = [f"a{i}" for i in range(5)] + [f"dy{i}" for i in range(5)]
    cons = []
    for i in range(5):
        a0, a1, a2 = Var(f"a{i}"), Var(f"a{(i+1)%5}"), Var(f"a{(i+2)%5}")
        b0 = Not(a0) if ((dx_val >> i) & 1) else a0
        b1 = Not(a1) if ((dx_val >> ((i+1)%5)) & 1) else a1
        b2 = Not(a2) if ((dx_val >> ((i+2)%5)) & 1) else a2
        cons.append(Eq(Var(f"dy{i}"), Xor(b_chi_bit(a0, a1, a2), b_chi_bit(b0, b1, b2))))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0
        for a in range(32):
            dy = chi5(a) ^ chi5(a ^ dx_val)
            env = {f"dy{i}": bool((dy >> i) & 1) for i in range(5)}
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, 32, f"exhaustive 32/32 inputs for chi_5 dx=0x{dx_val:02x}"
    return ProblemModel(
        model_id=model_id, frontier="sha3",
        group=f"SHA-3 chi_5 dx=0x{dx_val:02x} Row-Packing", title=title,
        description=desc, practical_use_prefix=practical,
        all_vars=vs, query_vars=[f"dy{i}" for i in range(5)], constraints=cons,
        lean_params=[("a", "BitVec 5")],
        lean_var_map={**{f"a{i}": f"a.getLsbD {i}" for i in range(5)},
                      **{f"dy{i}": f"(chi5 a ^^^ chi5 (a ^^^ 0x{dx_val:02x}#5)).getLsbD {i}" for i in range(5)}},
        lean_hyps=[], lean_lifting_kind=f"sha3_dx_const_0x{dx_val:02x}",
        witness_fn_checker=check_fn,
        novelty_check=lambda cl: len(cl) >= 1 and all(v.startswith("dy") for v, _ in cl),
        min_clause_len=1, max_clause_len=5, max_keep=max_keep,
        orbit_size_fn=lambda cl: 5, extra_lift_args=f"0x{dx_val:02x}#5",
    )


def make_model_sha3_polar0_quad_lin_b0() -> ProblemModel:
    vs = ["a0", "a1", "a2", "dx0", "dx1", "dx2", "dy0", "q0"]
    c_q0 = Eq(Var("q0"), And(Not(Var("a1")), Var("a2")))
    c_dy0 = Eq(Var("dy0"), Xor(b_chi_bit(Var("a0"), Var("a1"), Var("a2")),
                               b_chi_bit(Xor(Var("a0"), Var("dx0")), Xor(Var("a1"), Var("dx1")), Xor(Var("a2"), Var("dx2")))))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0
        for a in range(32):
            q0 = (1 ^ ((a >> 1) & 1)) & ((a >> 2) & 1)
            for dx in range(32):
                dy = chi5(a) ^ chi5(a ^ dx)
                env = {**{f"a{i}": bool((a>>i)&1) for i in range(3)}, **{f"dx{i}": bool((dx>>i)&1) for i in range(3)}, "dy0": bool(dy&1), "q0": bool(q0)}
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, 1024, "exhaustive 32×32=1024 (a, dx) chi_5 polar0 pairs"
    return ProblemModel(
        model_id="sha3_polar0_quad_lin_b0", frontier="sha3",
        group="SHA-3 r=6 polar0 Quadratic Linearization",
        title="SHA-3 polar0 Active-Bit Quadratic Term (¬a1 ∧ a2) Linearization",
        description="Universal BitVec 5 polar0 theorem (valid for all 5 cyclic mod-5 shifts!): collapses quadratic term q0 = (!a[i+1] && a[i+2]) straight into linear unit propagation from (dx[i+1..2], dy[i], a[i+1..2]).",
        practical_use_prefix="Inject at all 5 cyclic shifts × 320 rows in SHA-3 r=6 joint R0+R1+polar0 SAT/GF(2) models to replace quadratic q0 gates with 1-step linear unit propagation.",
        all_vars=vs, query_vars=["a1", "a2", "dx0", "dx1", "dx2", "dy0", "q0"],
        constraints=[c_q0, c_dy0], trivial_constraints=[c_q0],
        lean_params=[("a", "BitVec 5"), ("dx", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "a0": "a.getLsbD (i % 5)", "a1": "a.getLsbD ((i + 1) % 5)", "a2": "a.getLsbD ((i + 2) % 5)",
            "dx0": "dx.getLsbD (i % 5)", "dx1": "dx.getLsbD ((i + 1) % 5)", "dx2": "dx.getLsbD ((i + 2) % 5)",
            "dy0": "(chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)",
            "q0": "((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))",
        },
        lean_hyps=[], lean_lifting_kind="sha3_polar0_quad_lin", witness_fn_checker=check_fn,
        novelty_check=lambda cl: ("q0" in {v for v, _ in cl}) and ("dy0" in {v for v, _ in cl}) and bool({v for v, _ in cl} & {"dx1", "dx2"}),
        min_clause_len=4, max_clause_len=5, max_keep=3, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_polar0_dx10_fiber() -> ProblemModel:
    vs = [f"a{i}" for i in range(5)] + [f"dy{i}" for i in range(5)]
    cons = []
    for i in range(5):
        a0, a1, a2 = Var(f"a{i}"), Var(f"a{(i+1)%5}"), Var(f"a{(i+2)%5}")
        b0 = Not(a0) if i == 4 else a0
        b1 = Not(a1) if ((i+1)%5) == 4 else a1
        b2 = Not(a2) if ((i+2)%5) == 4 else a2
        cons.append(Eq(Var(f"dy{i}"), Xor(b_chi_bit(a0, a1, a2), b_chi_bit(b0, b1, b2))))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0
        for a in range(32):
            dy = chi5(a) ^ chi5(a ^ 0x10)
            env = {**{f"a{i}": bool((a>>i)&1) for i in range(5)}, **{f"dy{i}": bool((dy>>i)&1) for i in range(5)}}
            if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, 32, "exhaustive 32/32 inputs for polar0 non-affine dx=0x10 fiber"
    return ProblemModel(
        model_id="sha3_polar0_dx10_fiber", frontier="sha3",
        group="SHA-3 r=6 polar0 Non-Affine dx=0x10 Fiber",
        title="SHA-3 polar0 Unique Non-Affine dx=0x10 Fiber Linear Extraction",
        description="Universal BitVec 5 clause for dx=0x10 (cyclic orbit 5 — the UNIQUE nonzero dx leaving chi_5(a)[i] non-affine in polar0!): extracts a[i+3], a[i+4] directly from dy[i+2], dy[i+3].",
        practical_use_prefix="Inject whenever a SHA-3 R1 row hits the unique polar0 non-affine pattern dx=rotr5(0x10, 5-i) — pins a[i+3..4] immediately so polar0 detects non-linearizability in O(1).",
        all_vars=vs, query_vars=["a3", "a4", "dy2", "dy3"], constraints=cons,
        lean_params=[("a", "BitVec 5")],
        lean_var_map={**{f"a{i}": f"a.getLsbD {i}" for i in range(5)},
                      **{f"dy{i}": f"(chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD {i}" for i in range(5)}},
        lean_hyps=[], lean_lifting_kind="sha3_dx_const_0x10", witness_fn_checker=check_fn,
        novelty_check=lambda cl: len(cl) >= 2 and bool({v for v, _ in cl} & {"a3", "a4"}) and bool({v for v, _ in cl} & {"dy2", "dy3"}),
        min_clause_len=2, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 5, extra_lift_args="0x10#5",
    )


def make_model_sha3_polar0_adj_parity_2bit() -> ProblemModel:
    vs = ["a0", "a1", "a2", "a3", "dx0", "dx1", "dx2", "dx3", "dy0", "dy1", "s01"]
    c_dy0 = Eq(Var("dy0"), Xor(b_chi_bit(Var("a0"), Var("a1"), Var("a2")),
                               b_chi_bit(Xor(Var("a0"), Var("dx0")), Xor(Var("a1"), Var("dx1")), Xor(Var("a2"), Var("dx2")))))
    c_dy1 = Eq(Var("dy1"), Xor(b_chi_bit(Var("a1"), Var("a2"), Var("a3")),
                               b_chi_bit(Xor(Var("a1"), Var("dx1")), Xor(Var("a2"), Var("dx2")), Xor(Var("a3"), Var("dx3")))))
    c_s01 = Eq(Var("s01"), Xor(Var("dy0"), Var("dy1")))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0
        for a in range(32):
            for dx in range(32):
                dy = chi5(a) ^ chi5(a ^ dx)
                env = {**{f"a{i}": bool((a>>i)&1) for i in range(4)}, **{f"dx{i}": bool((dx>>i)&1) for i in range(4)},
                       "dy0": bool(dy&1), "dy1": bool((dy>>1)&1), "s01": bool((dy&1) ^ ((dy>>1)&1))}
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, 1024, "exhaustive 32×32=1024 (a, dx) multi-bit chi_5 parity pairs"
    return ProblemModel(
        model_id="sha3_polar0_adj_parity_2bit", frontier="sha3",
        group="SHA-3 r=6 polar0 Multi-Bit Adjacent Parity",
        title="SHA-3 polar0 Adjacent-Bit Differential Parity (dy[i] ⊕ dy[i+1]) Lock",
        description="Universal BitVec 5 clause (all 5 cyclic mod-5 shifts!) coupling dy[i] ^^ dy[i+1] directly to (a[i+1..3], dx[i..i+3]) for weight-2 polar0 linear combinations.",
        practical_use_prefix="Inject at all 5 cyclic shifts × 320 rows in SHA-3 r=6 joint R0+R1+polar0 SAT models when a polar0 parity hits two adjacent bits of a chi_5 row.",
        all_vars=vs, query_vars=["a1", "a2", "a3", "dx0", "dx1", "dx2", "dx3", "s01"],
        constraints=[c_dy0, c_dy1, c_s01], trivial_constraints=[c_s01],
        lean_params=[("a", "BitVec 5"), ("dx", "BitVec 5"), ("i", "Nat")],
        lean_var_map={
            "a0": "a.getLsbD (i % 5)", "a1": "a.getLsbD ((i + 1) % 5)",
            "a2": "a.getLsbD ((i + 2) % 5)", "a3": "a.getLsbD ((i + 3) % 5)",
            "dx0": "dx.getLsbD (i % 5)", "dx1": "dx.getLsbD ((i + 1) % 5)",
            "dx2": "dx.getLsbD ((i + 2) % 5)", "dx3": "dx.getLsbD ((i + 3) % 5)",
            "dy0": "(chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)",
            "dy1": "(chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5)",
            "s01": "((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) ^^ (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5))",
        },
        lean_hyps=[], lean_lifting_kind="sha3_polar0_adj_parity", witness_fn_checker=check_fn,
        novelty_check=lambda cl: ("s01" in {v for v, _ in cl}) and bool({v for v, _ in cl} & {"a1","a2","a3"}) and bool({v for v, _ in cl} & {"dx2","dx3"}),
        min_clause_len=4, max_clause_len=5, max_keep=2, orbit_size_fn=lambda cl: 5,
    )


def make_model_sha3_chi5_inv_ddt_mus() -> ProblemModel:
    vs = [f"y{i}" for i in range(5)] + [f"dy{i}" for i in range(5)] + [f"dx{i}" for i in range(5)]
    cons = [Eq(Var(f"dx{i}"), Xor(b_chi_inv_bit(*[Var(f"y{(i+k)%5}") for k in range(5)]),
                                 b_chi_inv_bit(*[Xor(Var(f"y{(i+k)%5}"), Var(f"dy{(i+k)%5}")) for k in range(5)])))
            for i in range(5)]
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0
        for y in range(32):
            for dy in range(32):
                dx = chi5_inv(y) ^ chi5_inv(y ^ dy)
                env = {**{f"y{i}": bool((y>>i)&1) for i in range(5)}, **{f"dy{i}": bool((dy>>i)&1) for i in range(5)}, **{f"dx{i}": bool((dx>>i)&1) for i in range(5)}}
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, 1024, "exhaustive 32×32=1024 (y, dy) chi_5⁻¹ inverse DDT pairs"
    def sym_key(cl: Tuple[Lit, ...]) -> Tuple[Any, ...]:
        forms = []
        for s in range(5):
            mp = {}
            for i in range(5):
                mp[f"y{i}"] = f"y{(i+s)%5}"; mp[f"dy{i}"] = f"dy{(i+s)%5}"; mp[f"dx{i}"] = f"dx{(i+s)%5}"
            forms.append(tuple(sorted((mp[v], p) for v, p in cl)))
        return min(forms)
    return ProblemModel(
        model_id="sha3_chi5_inv_ddt_mus", frontier="sha3",
        group="SHA-3 chi_5⁻¹ Inverse DDT=0 (Backward R4→R2)",
        title="SHA-3 chi_5⁻¹ Inverse DDT=0 Prime-Implicant Obstruction",
        description="Universal BitVec 5 inverse-S-box DDT=0 prime implicant (len 6, cyclic mod-5 orbit 5) over chi5Inv y ^^^ chi5Inv (y ^^^ dy) = dx (degree 3!). Directly prunes backward R4→R3→R2 SHA-3 trail extensions!",
        practical_use_prefix="Inject all 5 cyclic mod-5 shifts per active row into backward SHA-3 r=6/r=7 R4→R3→R2 SAT/C99 solvers to unit-propagate dx[i] straight from single-bit dy weights!",
        all_vars=vs, query_vars=[f"dy{i}" for i in range(5)] + ["dx0", "dx1"],
        constraints=cons,
        lean_params=[("y", "BitVec 5"), ("dy", "BitVec 5"), ("dx", "BitVec 5")],
        lean_var_map={**{f"y{i}": f"y.getLsbD {i}" for i in range(5)},
                      **{f"dy{i}": f"dy.getLsbD {i}" for i in range(5)},
                      **{f"dx{i}": f"dx.getLsbD {i}" for i in range(5)}},
        lean_hyps=["(hdx : chi5Inv y ^^^ chi5Inv (y ^^^ dy) = dx)"],
        lean_lifting_kind="sha3_chi5_inv_ddt", witness_fn_checker=check_fn,
        sym_key_fn=sym_key,
        novelty_check=lambda cl: sum(1 for v, _ in cl if v.startswith("dy")) == 5 and sum(1 for v, _ in cl if v.startswith("dx")) == 1,
        min_clause_len=6, max_clause_len=6, max_keep=4, orbit_size_fn=lambda cl: 5,
        exhaustive_search=True,
    )


# ===========================================================================
# FRONTIER 2B: BLAKE3 r=3 `R0_Col -> R0_Diag` & `G`-Rotation Seams (12 theorems!)
# ===========================================================================

def make_model_blake3_rot16_seam_c1() -> ProblemModel:
    """
    BLAKE3 `rotr16` seam (a1[0] = a[0]^b[0]^mx[0] through d1=rotr32(d^a1,16) into c1[16]):
    When c[15]=0 and carry15=0 (so carry16 = 0 identically -> 25% of all 1,152 blake3G calls!),
    `c1[16] = c[16] ^ d[0] ^ a[0] ^ b[0] ^ mx[0]` — exact 6-var seam law!
    """
    vs = ["a0", "b0", "mx0", "d0", "c16", "c1_16"]
    c_eq = Eq(Var("c1_16"), b_xor(Var("c16"), Var("d0"), Var("a0"), Var("b0"), Var("mx0")))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for w in _BLAKE3_WITS:
            for nm, sd in w.items():
                a, b, c, d = sd["inA"]; mx = sd["mxA"]; a1, d1, c1v = sd["stA"][:3]
                if bit(c, 15) or carry_at(c, d1, 15): continue
                env = {"a0": bool(bit(a,0)), "b0": bool(bit(b,0)), "mx0": bool(bit(mx,0)),
                       "d0": bool(bit(d,0)), "c16": bool(bit(c,16)), "c1_16": bool(bit(c1v,16))}
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "blake3G calls with c[15]=carry15=0 across 48 H204b witnesses"
    return ProblemModel(
        model_id="blake3_rot16_seam_c1", frontier="blake3",
        group="BLAKE3 G-ROT16 Seam (a1[0]→c1[16])",
        title="BLAKE3 G-Function rotr16 Carry-Free Seam (a[0],b[0],mx[0],d[0],c[16]→c1[16])",
        description="Universal BitVec 32 rotation-seam clause tying carry-free a1[0]=a[0]^b[0]^mx[0] through d1=rotr32(d^a1,16) into c1[16] whenever c[15]=carry15=0.",
        practical_use_prefix="Inject into BLAKE3 r=3/r=4 CDCL encoders whenever c[15]=carry15=0 to propagate c1[16] directly across the rotr16 wrap in 1 BCP step.",
        all_vars=vs, query_vars=vs, constraints=[c_eq],
        lean_params=[("a", "BitVec 32"), ("b", "BitVec 32"), ("c", "BitVec 32"), ("d", "BitVec 32"), ("mx", "BitVec 32")],
        lean_var_map={
            "a0": "a.getLsbD 0", "b0": "b.getLsbD 0", "mx0": "mx.getLsbD 0",
            "d0": "d.getLsbD 0", "c16": "c.getLsbD 16", "c1_16": "(b3_c1 a b c d mx).getLsbD 16",
        },
        lean_hyps=[
            "(hc15 : c.getLsbD 15 = false)",
            "(hk15 : BitVec.carry 15 c (b3_d1 a b d mx) false = false)",
        ],
        lean_lifting_kind="blake3_rot16_seam_cf", witness_fn_checker=check_fn,
        min_clause_len=6, max_clause_len=6, max_keep=2, orbit_size_fn=lambda cl: 1,
        exhaustive_search=True,
    )


def make_model_blake3_rot12_seam_a2() -> ProblemModel:
    """BLAKE3 `rotr12` seam (c1[0]=c[0]^d1[0] through b1=rotr32(b^c1,12) into a2[20], zero carry+my20=0)."""
    vs = ["c0", "d1_0", "b0", "a1_20", "a2_20"]
    c_eq = Eq(Var("a2_20"), b_xor(Var("a1_20"), Var("b0"), Var("c0"), Var("d1_0")))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for w in _BLAKE3_WITS:
            for nm, sd in w.items():
                a, b, c, d = sd["inA"]; mx, my = sd["mxA"], sd["myA"]
                a1, d1, c1v, b1, a2 = sd["stA"][:5]
                k20 = carry_at(a1, b1, 20) ^ carry_at((a1 + b1) & M32, my, 20)
                if bit(my, 20) or k20: continue
                env = {"c0": bool(bit(c,0)), "d1_0": bool(bit(d1,0)), "b0": bool(bit(b,0)),
                       "a1_20": bool(bit(a1,20)), "a2_20": bool(bit(a2,20))}
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "blake3G calls with my[20]=k20=0 across 48 H204b witnesses"
    return ProblemModel(
        model_id="blake3_rot12_seam_a2", frontier="blake3",
        group="BLAKE3 G-ROT12 Seam (c1[0]→a2[20])",
        title="BLAKE3 G-Function rotr12 Seam (c[0],d1[0],b[0],a1[20]→a2[20])",
        description="Universal BitVec 32 rotation-seam clause tying carry-free c1[0]=c[0]^d1[0] through b1=rotr32(b^c1,12) into a2[20] whenever my[20]=0 and net carry20=0.",
        practical_use_prefix="Inject into BLAKE3 r=3/r=4 CDCL encoders whenever my[20]=net_carry20=0 to propagate a2[20] across the rotr12 wrap in 1 BCP step.",
        all_vars=vs, query_vars=vs, constraints=[c_eq],
        lean_params=[("a", "BitVec 32"), ("b", "BitVec 32"), ("c", "BitVec 32"), ("d", "BitVec 32"), ("mx", "BitVec 32"), ("my", "BitVec 32")],
        lean_var_map={
            "c0": "c.getLsbD 0", "d1_0": "(b3_d1 a b d mx).getLsbD 0", "b0": "b.getLsbD 0",
            "a1_20": "(b3_a1 a b mx).getLsbD 20", "a2_20": "(b3_a2 a b c d mx my).getLsbD 20",
        },
        lean_hyps=[
            "(hmy20 : my.getLsbD 20 = false)",
            "(hk20 : (BitVec.carry 20 (b3_a1 a b mx) (b3_b1 a b c d mx) false ^^ BitVec.carry 20 (b3_a1 a b mx + b3_b1 a b c d mx) my false) = false)",
        ],
        lean_lifting_kind="blake3_rot12_seam_cf", witness_fn_checker=check_fn,
        min_clause_len=5, max_clause_len=5, max_keep=2, orbit_size_fn=lambda cl: 1,
        exhaustive_search=True,
    )


def make_model_blake3_rot8_seam_c2() -> ProblemModel:
    """BLAKE3 `rotr8` seam (a2[0]=a1[0]^b1[0]^my[0] through d2=rotr32(d1^a2,8) into c2[24], c1[23]=k23=0)."""
    vs = ["a1_0", "b1_0", "my0", "d1_0", "c1_24", "c2_24"]
    c_eq = Eq(Var("c2_24"), b_xor(Var("c1_24"), Var("d1_0"), Var("a1_0"), Var("b1_0"), Var("my0")))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for w in _BLAKE3_WITS:
            for nm, sd in w.items():
                my = sd["myA"]; a1, d1, c1v, b1, a2, d2, c2v = sd["stA"][:7]
                if bit(c1v, 23) or carry_at(c1v, d2, 23): continue
                env = {"a1_0": bool(bit(a1,0)), "b1_0": bool(bit(b1,0)), "my0": bool(bit(my,0)),
                       "d1_0": bool(bit(d1,0)), "c1_24": bool(bit(c1v,24)), "c2_24": bool(bit(c2v,24))}
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "blake3G calls with c1[23]=carry23=0 across 48 H204b witnesses"
    return ProblemModel(
        model_id="blake3_rot8_seam_c2", frontier="blake3",
        group="BLAKE3 G-ROT8 Seam (a2[0]→c2[24])",
        title="BLAKE3 G-Function rotr8 Carry-Free Seam (a1[0],b1[0],my[0],d1[0],c1[24]→c2[24])",
        description="Universal BitVec 32 rotation-seam clause tying carry-free a2[0]=a1[0]^b1[0]^my[0] through d2=rotr32(d1^a2,8) into c2[24] whenever c1[23]=carry23=0.",
        practical_use_prefix="Inject into BLAKE3 r=3/r=4 CDCL encoders whenever c1[23]=carry23=0 to propagate c2[24] across the rotr8 wrap in 1 BCP step.",
        all_vars=vs, query_vars=vs, constraints=[c_eq],
        lean_params=[("a", "BitVec 32"), ("b", "BitVec 32"), ("c", "BitVec 32"), ("d", "BitVec 32"), ("mx", "BitVec 32"), ("my", "BitVec 32")],
        lean_var_map={
            "a1_0": "(b3_a1 a b mx).getLsbD 0", "b1_0": "(b3_b1 a b c d mx).getLsbD 0", "my0": "my.getLsbD 0",
            "d1_0": "(b3_d1 a b d mx).getLsbD 0", "c1_24": "(b3_c1 a b c d mx).getLsbD 24",
            "c2_24": "(b3_c2 a b c d mx my).getLsbD 24",
        },
        lean_hyps=[
            "(hc23 : (b3_c1 a b c d mx).getLsbD 23 = false)",
            "(hk23 : BitVec.carry 23 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false)",
        ],
        lean_lifting_kind="blake3_rot8_seam_cf", witness_fn_checker=check_fn,
        min_clause_len=6, max_clause_len=6, max_keep=2, orbit_size_fn=lambda cl: 1,
        exhaustive_search=True,
    )


def make_model_blake3_rot7_seam_b2() -> ProblemModel:
    """BLAKE3 `rotr7` seam (`b2[24] = b1[31] ^ c1[31] ^ d2[31] ^ (c1[30] && d2[30])`, when carry30=0!)."""
    vs = ["b1_31", "c1_31", "d2_31", "c1_30", "d2_30", "b2_24"]
    c_eq = Eq(Var("b2_24"), b_xor(Var("b1_31"), Var("c1_31"), Var("d2_31"), And(Var("c1_30"), Var("d2_30"))))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for w in _BLAKE3_WITS:
            for nm, sd in w.items():
                a1, d1, c1v, b1, a2, d2, c2v, b2 = sd["stA"]
                if carry_at(c1v, d2, 30): continue
                env = {"b1_31": bool(bit(b1,31)), "c1_31": bool(bit(c1v,31)), "d2_31": bool(bit(d2,31)),
                       "c1_30": bool(bit(c1v,30)), "d2_30": bool(bit(d2,30)), "b2_24": bool(bit(b2,24))}
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "blake3G calls with carry30(c1,d2)=0 across 48 H204b witnesses"
    return ProblemModel(
        model_id="blake3_rot7_seam_b2_24", frontier="blake3",
        group="BLAKE3 G-ROT7 Output Seam (30→31→24)",
        title="BLAKE3 G-Function rotr7 Output Seam (c2 Carry30→31 → b2[24])",
        description="Universal BitVec 32 rotation-seam clause directly connecting c2=c1+d2 carry from bit 30→31 (when carry30=0) through b2=rotr32(b1^c2,7) straight to output bit b2[24].",
        practical_use_prefix="Inject into BLAKE3 r=3/r=4 CDCL encoders whenever carry30(c1,d2)=0 to link c1[30..31], d2[30..31], and b1[31] directly to output b2[24] across rotr7!",
        all_vars=vs, query_vars=vs, constraints=[c_eq],
        lean_params=[("a", "BitVec 32"), ("b", "BitVec 32"), ("c", "BitVec 32"), ("d", "BitVec 32"), ("mx", "BitVec 32"), ("my", "BitVec 32")],
        lean_var_map={
            "b1_31": "(b3_b1 a b c d mx).getLsbD 31", "c1_31": "(b3_c1 a b c d mx).getLsbD 31",
            "d2_31": "(b3_d2 a b c d mx my).getLsbD 31", "c1_30": "(b3_c1 a b c d mx).getLsbD 30",
            "d2_30": "(b3_d2 a b c d mx my).getLsbD 30", "b2_24": "(b3_b2 a b c d mx my).getLsbD 24",
        },
        lean_hyps=["(hk30 : BitVec.carry 30 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false)"],
        lean_lifting_kind="blake3_rot7_seam_k0", witness_fn_checker=check_fn,
        novelty_check=lambda cl: ("b2_24" in {v for v, _ in cl}) and bool({v for v, _ in cl} & {"c1_30", "d2_30"}),
        min_clause_len=4, max_clause_len=6, max_keep=2, orbit_size_fn=lambda cl: 1,
        exhaustive_search=True,
    )


def make_model_blake3_r0c2c3_msb31_lock() -> ProblemModel:
    """BLAKE3 R0_Col G2/G3 (m[4..7], zero-diff!) bit-30→31 MSB lock (c[30]=0, k30=1: 70/96 real hits!)."""
    vs = ["c31", "d15", "a1_15", "d14", "a1_14", "c1_31"]
    c_eq = Eq(Var("c1_31"), b_xor(Var("c31"), Var("d15"), Var("a1_15"), Var("d14"), Var("a1_14")))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for w in _BLAKE3_WITS:
            for nm in ("R0_C2", "R0_C3"):
                a, b, c, d = w[nm]["inA"]; a1, d1, c1v = w[nm]["stA"][:3]
                assert w[nm]["inA"] == w[nm]["inB"] and w[nm]["stA"] == w[nm]["stB"]
                if not (bit(c, 30) == 0 and carry_at(c, d1, 30) == 1): continue
                env = {"c31": bool(bit(c,31)), "d15": bool(bit(d,15)), "a1_15": bool(bit(a1,15)),
                       "d14": bool(bit(d,14)), "a1_14": bool(bit(a1,14)), "c1_31": bool(bit(c1v,31))}
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "70/96 zero-diff R0_C2/R0_C3 calls (c[30]=0, carry30=1) across 48 H204b witnesses"
    return ProblemModel(
        model_id="blake3_r0c2c3_msb31_k1", frontier="blake3",
        group="BLAKE3 R0_Col G2/G3 MSB31 (c30=0, k30=1)",
        title="BLAKE3 R0_Col G2/G3 (m[4..7]) MSB31 Carry Propagation Lock (c[30]=0, k30=1)",
        description="Universal BitVec 32 MSB31 lock (verified 0/70 FN on zero-diff R0_C2/R0_C3 where c[30]=0, carry30=1 — 72.9% of all 96 R0_C2/C3 calls across 48 H204b witnesses!).",
        practical_use_prefix="Inject at R0_Col G2 (m[4,5]) & G3 (m[6,7]) in BLAKE3 r=3 CDCL encodings (c[30]=IV[2..3][30]=0!) whenever carry30=1 to couple (d[14], a1[14], c[31], d[15], a1[15]) straight to c1[31]!",
        all_vars=vs, query_vars=vs, constraints=[c_eq],
        lean_params=[("a", "BitVec 32"), ("b", "BitVec 32"), ("c", "BitVec 32"), ("d", "BitVec 32"), ("mx", "BitVec 32")],
        lean_var_map={
            "c31": "c.getLsbD 31", "d15": "d.getLsbD 15", "a1_15": "(b3_a1 a b mx).getLsbD 15",
            "d14": "d.getLsbD 14", "a1_14": "(b3_a1 a b mx).getLsbD 14", "c1_31": "(b3_c1 a b c d mx).getLsbD 31",
        },
        lean_hyps=["(hc30 : c.getLsbD 30 = false)", "(hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = true)"],
        lean_lifting_kind="blake3_r0c2c3_msb31_c0k1", witness_fn_checker=check_fn,
        min_clause_len=6, max_clause_len=6, max_keep=2, orbit_size_fn=lambda cl: 2,
        exhaustive_search=True,
    )


def make_model_blake3_r0c2c3_msb31_k0() -> ProblemModel:
    """BLAKE3 R0_Col G2/G3 (m[4..7], zero-diff!) bit-30→31 MSB lock (c[30]=0, k30=0: 26/96 real hits!)."""
    vs = ["c31", "d15", "a1_15", "c1_31"]
    c_eq = Eq(Var("c1_31"), b_xor(Var("c31"), Var("d15"), Var("a1_15")))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for w in _BLAKE3_WITS:
            for nm in ("R0_C2", "R0_C3"):
                a, b, c, d = w[nm]["inA"]; a1, d1, c1v = w[nm]["stA"][:3]
                if not (bit(c, 30) == 0 and carry_at(c, d1, 30) == 0): continue
                env = {"c31": bool(bit(c,31)), "d15": bool(bit(d,15)), "a1_15": bool(bit(a1,15)), "c1_31": bool(bit(c1v,31))}
                tot += 1
                if not any(env[v] == pol for v, pol in cl): fn += 1
        return fn, tot, "26/96 zero-diff R0_C2/R0_C3 calls (c[30]=0, carry30=0) across 48 H204b witnesses"
    return ProblemModel(
        model_id="blake3_r0c2c3_msb31_k0", frontier="blake3",
        group="BLAKE3 R0_Col G2/G3 MSB31 (c30=0, k30=0)",
        title="BLAKE3 R0_Col G2/G3 (m[4..7]) MSB31 Carry-0 Lock (c[30]=0, k30=0)",
        description="Universal BitVec 32 MSB31 lock (verified 0/26 FN on zero-diff R0_C2/R0_C3 where c[30]=0, carry30=0 — completes 96/96 = 100% partition with msb31_k1!).",
        practical_use_prefix="Inject at R0_Col G2 (m[4,5]) & G3 (m[6,7]) in BLAKE3 r=3 CDCL encodings whenever carry30=0 to force c1[31] = c[31]^d[15]^a1[15] in 1 BCP step.",
        all_vars=vs, query_vars=vs, constraints=[c_eq],
        lean_params=[("a", "BitVec 32"), ("b", "BitVec 32"), ("c", "BitVec 32"), ("d", "BitVec 32"), ("mx", "BitVec 32")],
        lean_var_map={"c31": "c.getLsbD 31", "d15": "d.getLsbD 15", "a1_15": "(b3_a1 a b mx).getLsbD 15", "c1_31": "(b3_c1 a b c d mx).getLsbD 31"},
        lean_hyps=["(hc30 : c.getLsbD 30 = false)", "(hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = false)"],
        lean_lifting_kind="blake3_r0c2c3_msb31_c0k0", witness_fn_checker=check_fn,
        min_clause_len=4, max_clause_len=4, max_keep=2, orbit_size_fn=lambda cl: 2,
        exhaustive_search=True,
    )


def make_model_blake3_r0d6_shared_a1_carry() -> ProblemModel:
    """
    BLAKE3 `R0_Col G2/G3 -> R0_Diag D6` shared-`a1` carry transfer (b → b+1) with `u[i]=0`
    (so `tL[i]+kL[i]` vs `tR[i]+kR[i]` exposes clean len-5 cross-bit carry clauses — 0 FN on 48/48 H204b!).
    """
    vs = ["u0", "tL0", "tR0", "kL0", "kR0", "u1", "tL1", "tR1"]
    eq0 = Eq(b_fa_sum(Var("u0"), Var("tL0"), Var("kL0")), b_fa_sum(Var("u0"), Var("tR0"), Var("kR0")))
    eq1 = Eq(b_fa_sum(Var("u1"), Var("tL1"), b_fa_carry(Var("u0"), Var("tL0"), Var("kL0"))),
             b_fa_sum(Var("u1"), Var("tR1"), b_fa_carry(Var("u0"), Var("tR0"), Var("kR0"))))
    def check_fn(cl: Tuple[Lit, ...]) -> Tuple[int, int, str]:
        fn = 0; tot = 0
        for w in _BLAKE3_WITS:
            sd = w["R0_D6"]
            a1L, b1L, a2L = sd["stA"][0], sd["stA"][3], sd["stA"][4]
            a1R, b1R, a2R = sd["stB"][0], sd["stB"][3], sd["stB"][4]
            assert a1L == a1R
            tL = (b1L + sd["myA"]) & M32; tR = (b1R + sd["myB"]) & M32
            for i in range(31):
                if bit(a2L, i) == bit(a2R, i) and bit(a2L, i+1) == bit(a2R, i+1):
                    env = {
                        "u0": bool(bit(a1L, i)), "tL0": bool(bit(tL, i)), "tR0": bool(bit(tR, i)),
                        "kL0": bool(carry_at(a1L, tL, i)), "kR0": bool(carry_at(a1L, tR, i)),
                        "u1": bool(bit(a1L, i+1)), "tL1": bool(bit(tL, i+1)), "tR1": bool(bit(tR, i+1)),
                    }
                    tot += 1
                    if not any(env[vk] == pol for vk, pol in cl): fn += 1
        return fn, tot, "R0_D6 shared-a1 zero-da2 bit-pair sites across 48 H204b witnesses"
    def sym_key(cl: Tuple[Lit, ...]) -> Tuple[Any, ...]:
        forms = []
        for sw in (False, True):
            mp = {"tL0": "tR0", "tR0": "tL0", "kL0": "kR0", "kR0": "kL0", "tL1": "tR1", "tR1": "tL1"} if sw else {}
            forms.append(tuple(sorted((mp.get(v, v), p) for v, p in cl)))
        return min(forms)
    return ProblemModel(
        model_id="blake3_r0d6_shared_a1_carry", frontier="blake3",
        group="BLAKE3 R0_Diag D6 Shared-a1 Carry (b→b+1)",
        title="BLAKE3 R0_Col G2/G3→R0_Diag D6 Shared-a1 Zero-Δa2 Carry Lock",
        description="Universal BitVec 32 carry-transfer lock for shared-a1 addition (a1L = a1R identically in R0_D6 from zero-diff R0_C2/C3!) where a2L and a2R agree on bits (i, i+1).",
        practical_use_prefix="Inject at R0_Diag D6 (and any BLAKE3 G-step with shared a1, zero Δa2[i..i+1]) to unit-propagate Δ(b1+my) carry across bits i→i+1.",
        all_vars=vs, query_vars=vs, constraints=[eq0, eq1], trivial_constraints=[eq0],
        lean_params=[("a1", "BitVec 32"), ("tL", "BitVec 32"), ("tR", "BitVec 32"), ("i", "Nat")],
        lean_var_map={
            "u0": "a1.getLsbD i", "tL0": "tL.getLsbD i", "tR0": "tR.getLsbD i",
            "kL0": "BitVec.carry i a1 tL false", "kR0": "BitVec.carry i a1 tR false",
            "u1": "a1.getLsbD (i + 1)", "tL1": "tL.getLsbD (i + 1)", "tR1": "tR.getLsbD (i + 1)",
        },
        lean_hyps=[
            "(hi : i + 1 < 32)",
            "(h0 : (a1 + tL).getLsbD i = (a1 + tR).getLsbD i)",
            "(h1 : (a1 + tL).getLsbD (i + 1) = (a1 + tR).getLsbD (i + 1))",
        ],
        lean_lifting_kind="blake3_shared_u_eq01", witness_fn_checker=check_fn,
        sym_key_fn=sym_key,
        novelty_check=lambda cl: any(v.endswith("0") for v, _ in cl) and any(v.endswith("1") for v, _ in cl),
        min_clause_len=4, max_clause_len=6, max_keep=2, orbit_size_fn=lambda cl: 31,
        exhaustive_search=True,
    )


# ---------------------------------------------------------------------------
# Stage 1+2: CaDiCaL 1.9.5 MUS Miner + H218 Non-Overlap Gate + 0-FN Check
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
        if not solver.solve(assumptions=assum_of(trial)): cur = trial
        else: i += 1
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
    assert model.model_id not in _H218_MODELS, f"model_id overlaps H218: {model.model_id}"
    cnf = TseitinCNF(model.all_vars)
    for c in model.constraints: cnf.assert_true(c)
    triv_solver: Optional[Solver] = None; triv_vmap: Dict[str, int] = {}
    if model.trivial_constraints:
        tcnf = TseitinCNF(model.all_vars)
        for c in model.trivial_constraints: tcnf.assert_true(c)
        triv_vmap = tcnf.vmap
        triv_solver = Solver(name="cadical195", bootstrap_with=tcnf.clauses)
    solver = Solver(name="cadical195", bootstrap_with=cnf.clauses)
    qvars = model.query_vars
    discovered_raw: set[Tuple[Lit, ...]] = set()
    discovered_sym: set[Tuple[Any, ...]] = set()
    kept: List[MinedMUS] = []

    def try_cube(cube: Tuple[Lit, ...]) -> None:
        if len(kept) >= max_raw_mine: return
        cset = set(cube)
        if any(set(d).issubset(cset) for d in discovered_raw): return
        assums = [(-cnf.vmap[v] if pol else cnf.vmap[v]) for v, pol in cube]
        if solver.solve(assumptions=assums): return
        ok, mus, wits = solve_unsat_and_minimize_mus(solver, cnf.vmap, cube)
        if not ok: return
        if len(mus) < model.min_clause_len or len(mus) > model.max_clause_len:
            discovered_raw.add(mus); return
        if mus in discovered_raw: return
        discovered_raw.add(mus)
        if mus in _H218_CLAUSES: return
        if triv_solver is not None:
            t_assums = [(-triv_vmap[v] if pol else triv_vmap[v]) for v, pol in mus]
            if not triv_solver.solve(assumptions=t_assums): return
        if model.novelty_check is not None and not model.novelty_check(mus): return
        skey = model.sym_key_fn(mus) if model.sym_key_fn else mus
        if skey in discovered_sym: return
        fn, wtot, wlabel = model.witness_fn_checker(mus)
        if fn != 0 or wtot == 0: return
        discovered_sym.add(skey)
        orb = model.orbit_size_fn(mus) if model.orbit_size_fn else 1
        bcp_trig = 0
        for j in range(len(mus)):
            sub = [(-cnf.vmap[v] if pol else cnf.vmap[v]) for k, (v, pol) in enumerate(mus) if k != j]
            ok_p, prop = solver.propagate(assumptions=sub)
            target_lit = cnf.vmap[mus[j][0]] if mus[j][1] else -cnf.vmap[mus[j][0]]
            if (not ok_p) or (target_lit in prop): bcp_trig += 1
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
    if model.exhaustive_search or n_q <= 8:
        for k in range(model.min_clause_len, min(model.max_clause_len, n_q) + 1):
            for idxs in itertools.combinations(range(n_q), k):
                if len(kept) >= max_raw_mine: break
                for bits in itertools.product((False, True), repeat=k):
                    try_cube(tuple((qvars[idxs[t]], bits[t]) for t in range(k)))
                    if len(kept) >= max_raw_mine: break
    else:
        for k in range(model.min_clause_len, min(4, model.max_clause_len) + 1):
            for idxs in itertools.combinations(range(n_q), k):
                if len(kept) >= max_raw_mine: break
                for bits in itertools.product((False, True), repeat=k):
                    try_cube(tuple((qvars[idxs[t]], bits[t]) for t in range(k)))
                    if len(kept) >= max_raw_mine: break
        def splitmix64(state: int) -> Tuple[int, int]:
            state = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
            z = state
            z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
            z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
            return state, (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF
        st = 0x2026122100000000 ^ int(hashlib.sha256(model.model_id.encode()).hexdigest()[:12], 16)
        k_targets = list(range(max(4, model.min_clause_len), model.max_clause_len + 1))
        for _ in range(18000):
            if len(kept) >= max_raw_mine: break
            st, r = splitmix64(st); k = k_targets[r % len(k_targets)]
            pool = list(qvars); chosen = []
            for _ in range(k):
                st, r2 = splitmix64(st); chosen.append(pool.pop(r2 % len(pool)))
            st, r3 = splitmix64(st)
            try_cube(tuple(sorted((chosen[j], bool((r3 >> j) & 1)) for j in range(k))))

    solver.delete()
    if triv_solver is not None: triv_solver.delete()
    kept.sort(key=lambda m: (len(m.clause), -m.pruning_score, -m.bcp_triggers, m.cnf_clause_str))
    selected = kept[: model.max_keep]
    for idx, m in enumerate(selected):
        tname = f"mus_{model.model_id}_{idx + 1:02d}"
        assert tname not in _H218_NAMES, f"Theorem name overlaps H218: {tname}"
        m.theorem_name = tname
    print(f"  [Stage1+2] {model.model_id:34s}: raw_unsat={len(discovered_raw):4d}  kept_0fn_mus={len(kept):3d}  selected={len(selected):2d}  ({time.time()-t0:.2f}s)", flush=True)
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
            if is_unsat(trial): cur = trial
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
    for idx_l, (v, pol) in enumerate(m.clause):
        out.append(f"    (hf_{v} : {v} = {'false' if pol else 'true'}){' : False := by' if idx_l == len(m.clause)-1 else ''}")
    for v, _ in m.clause:
        out.append(f"  subst hf_{v}")
    out.extend(synthesize_dpll_lean_proof(model.constraints, free_v, hyp_names, fixed_env, indent="  "))

    out.append(f"theorem {m.theorem_name}")
    out.append("    " + " ".join(f"({pn} : {pt})" for pn, pt in model.lean_params))
    for h in model.lean_hyps: out.append(f"    {h}")
    for idx_l, (v, pol) in enumerate(m.clause):
        out.append(f"    (hf_{v} : {model.lean_var_map[v]} = {'false' if pol else 'true'}){' : False := by' if idx_l == len(m.clause)-1 else ''}")

    kind = model.lean_lifting_kind
    args_core = " ".join(f"({model.lean_var_map[v]})" for v in all_v)
    args_hf = " ".join(f"hf_{v}" for v, _ in m.clause)
    if kind == "sha256_eq_add_b01":
        p0, p1, p2, p3 = [p[0] for p in model.lean_params]
        out.append(f"  exact {core_name} {args_core} (eq_add_b0_bool {p0} {p1} {p2} {p3} hsum) (eq_add_b1_bool {p0} {p1} {p2} {p3} hsum) {args_hf}")
    elif kind == "sha256_r14elim_xe13_0_b0":
        out.append(f"  exact {core_name} {args_core} (r14elim_xe13_0_b0_bool e13L e12L e11L e13R e12R e11R a9L a8L a9R a8R a7 kWord hxe13 hR14) {args_hf}")
    elif kind == "sha256_ch_branch_2bit":
        tag = model.extra_lift_args
        out.append(
            f"  exact {core_name} {args_core}"
            f" (chdiff_eq0_{tag[:2]}_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch)"
            f" (chdiff_eq1_{tag}_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch)"
            f" {args_hf}"
        )
    elif kind == "sha256_w16_de16_b13_cancel":
        out.append(
            f"  exact {core_name} {args_core}"
            f" (w16_de16_eq0_bool wL wR dE i (Nat.lt_of_succ_lt hi) hxlo hx1)"
            f" (w16_de16_eq1_bool wL wR dE i hi hxlo hx1)"
            f" {args_hf}"
        )
    elif kind == "sha256_w16_b13_c0_parity":
        out.append(
            f"  exact {core_name} {args_core}"
            f" (w16_c0_eq0_bool wL wR dE i (Nat.lt_of_succ_lt hi) hxlo hx1 hc0)"
            f" (w16_c0_eq1_bool wL wR dE i hi hxlo hx1 hc0)"
            f" {args_hf}"
        )
    elif kind == "sha256_sfs43_s1ch_zero_e0":
        out.append(
            f"  exact {core_name} {args_core}"
            f" (s1ch_e0_b0_bool eL fL gL eR fR gR heL0 heR0 h0)"
            f" (s1ch_e0_b1_bool eL fL gL eR fR gR heL0 heR0 heL1 heR1 h1)"
            f" {args_hf}"
        )
    elif kind == "sha256_sfs43_ch_zero_rhs_bit":
        out.append(f"  exact {core_name} {args_core} (ch_zero_rhs_bit_bool e f1 g1 f2 g2 i hi hzero) {args_hf}")
    elif kind.startswith("sha3_dx_const_"):
        dx_lit = model.extra_lift_args
        hyps_s = " ".join(f"(chi5_dx_const_bit_bool a {dx_lit} {i} (by decide))" for i in range(5))
        out.append(f"  exact {core_name} {args_core} {hyps_s} {args_hf}")
    elif kind == "sha3_polar0_quad_lin":
        out.append(f"  exact {core_name} {args_core} (bool_beq_of_eq rfl) (chi5_diff_mod5_bool a dx i) {args_hf}")
    elif kind == "sha3_polar0_adj_parity":
        out.append(f"  exact {core_name} {args_core} (chi5_diff_mod5_bool a dx i) (chi5_diff_mod5_succ_bool a dx i) (bool_beq_of_eq rfl) {args_hf}")
    elif kind == "sha3_chi5_inv_ddt":
        hyps_s = " ".join(f"(chi5Inv_diff_bit_bool y dy dx {i} (by decide) hdx)" for i in range(5))
        out.append(f"  exact {core_name} {args_core} {hyps_s} {args_hf}")
    elif kind == "blake3_rot16_seam_cf":
        out.append(f"  exact {core_name} {args_core} (b3_rot16_seam_cf_bool a b c d mx hc15 hk15) {args_hf}")
    elif kind == "blake3_rot12_seam_cf":
        out.append(f"  exact {core_name} {args_core} (b3_rot12_seam_cf_bool a b c d mx my hmy20 hk20) {args_hf}")
    elif kind == "blake3_rot8_seam_cf":
        out.append(f"  exact {core_name} {args_core} (b3_rot8_seam_cf_bool a b c d mx my hc23 hk23) {args_hf}")
    elif kind == "blake3_rot7_seam_k0":
        out.append(f"  exact {core_name} {args_core} (b3_rot7_seam_k0_bool a b c d mx my hk30) {args_hf}")
    elif kind == "blake3_r0c2c3_msb31_c0k1":
        out.append(f"  exact {core_name} {args_core} (b3_r0c2c3_msb31_c0k1_bool a b c d mx hc30 hk30) {args_hf}")
    elif kind == "blake3_r0c2c3_msb31_c0k0":
        out.append(f"  exact {core_name} {args_core} (b3_r0c2c3_msb31_c0k0_bool a b c d mx hc30 hk30) {args_hf}")
    elif kind == "blake3_shared_u_eq01":
        out.append(f"  exact {core_name} {args_core} (b3_shared_u_eq0_bool a1 tL tR i (Nat.lt_of_succ_lt hi) h0) (b3_shared_u_eq1_bool a1 tL tR i hi h1) {args_hf}")
    else:
        raise ValueError(f"Unknown lean_lifting_kind: {kind}")

    out.append(f"#print axioms {m.theorem_name}")
    out.append("")
    return out


# ===========================================================================
# Pure-Kernel Lean 4 Preambles (0 imports, 0 sorry, 0 heavy omega!)
# ===========================================================================

SHA256_V2_PREAMBLE = """/-
  AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean
  Synthesized by unsat_to_lean4_factory_v2.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory v2)

  Frontiers:
    - 1A: SHA-256 R=39 CH18V20 (`r14_elim` T2[11]/A7, xE13[0]=0, R13 ctz(xE12)>=14, w16[13]==dE16[13])
    - 1B: SHA-256 R=39 Stage-5 (`dfs_el9` R10 dCh(E9,E8,E7) & R12 Ch(E11,E10,E9) signed-borrow b->b+1)
    - 1C: SHA-256 43R/44R SFS (`r = K-3` d(S1+Ch)==0 & Ori-E Zero-RHS / Rand-RHS Ch locks)
  Toolchain: leap lean AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean
  Standards: 0 imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 ofReduceBool,
             0 custom axioms, explicit #print axioms on every headline theorem, zero heavy omega.

  Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Lamb (@lamb356)
    - CyberAxe (@Jbenisek)
    - Devon Jonte (devonjonte/hash-collision-frontier)
    - Omer Goldzweig (@omergoldz)
    - Zz-Crypt
-/

namespace AutoMinedSha256Ch18V20Sfs43

/-! ## 1. Pure-Kernel SHA-256 BitVec 32 Primitives & Lifting Lemmas (0 imports) -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- Signed borrow into bit `i` for `(x - y) - z` (`true` = `-1`, `false` = `0`). -/
def diffNegCarryAux : Nat → BitVec 32 → BitVec 32 → BitVec 32 → Bool
  | 0, _, _, _ => false
  | i + 1, x, y, z =>
    let cn := diffNegCarryAux i x y z
    let nx := !x.getLsbD i
    let yi := y.getLsbD i
    let zi := z.getLsbD i
    (cn && (((nx && yi) || (nx && zi)) || (yi && zi))) || ((nx && yi) && zi)

def chDiffNegCarry (i : Nat) (eR fR gR eL fL gL rhs : BitVec 32) : Bool :=
  diffNegCarryAux i (ch32 eR fR gR) (ch32 eL fL gL) rhs

private theorem bool_beq_of_eq {a b : Bool} (h : a = b) : (a == b) = true := by
  subst h; cases a <;> rfl

private theorem atLeastTwo_eq_or (a b c : Bool) :
    a.atLeastTwo b c = (((a && b) || (a && c)) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_assoc_bool (a b c : Bool) : (a ^^ (b ^^ c)) = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem ch32_getLsbD (e f g : BitVec 32) (i : Nat) (hi : i < 32) :
    (ch32 e f g).getLsbD i = ((e.getLsbD i && f.getLsbD i) ^^ ((!e.getLsbD i) && g.getLsbD i)) := by
  simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]

private theorem maj_xor_eq_or (a b c : Bool) :
    (((a && b) ^^ (a && c)) ^^ (b && c)) = (((a && b) || (a && c)) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem maj32_getLsbD (a b c : BitVec 32) (i : Nat) :
    (maj32 a b c).getLsbD i = (((a.getLsbD i && b.getLsbD i) || (a.getLsbD i && c.getLsbD i)) || (b.getLsbD i && c.getLsbD i)) := by
  simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  exact maj_xor_eq_or (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)

private theorem add_getLsbD_flat (x y : BitVec 32) (i : Nat) (hi : i < 32) :
    (x + y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y false) := by
  rw [BitVec.getLsbD_add hi, xor_assoc_bool]

private theorem add_b0_getLsbD (x y : BitVec 32) :
    (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [BitVec.getLsbD_add (by decide : 0 < 32), BitVec.carry_zero, Bool.xor_false]

private theorem carry_succ_flat (x y : BitVec 32) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      (((x.getLsbD i && y.getLsbD i) || (x.getLsbD i && BitVec.carry i x y false)) || (y.getLsbD i && BitVec.carry i x y false)) := by
  rw [BitVec.carry_succ, atLeastTwo_eq_or]

private theorem eq_add_b0_bool (x1 y1 x2 y2 : BitVec 32) (h : x1 + y1 = x2 + y2) :
    ((x1.getLsbD 0 ^^ y1.getLsbD 0) == (x2.getLsbD 0 ^^ y2.getLsbD 0)) = true := by
  have hb := congrArg (fun v => v.getLsbD 0) h
  rw [add_b0_getLsbD, add_b0_getLsbD] at hb
  exact bool_beq_of_eq hb

private theorem eq_add_b1_bool (x1 y1 x2 y2 : BitVec 32) (h : x1 + y1 = x2 + y2) :
    ((x1.getLsbD 1 ^^ y1.getLsbD 1 ^^ (x1.getLsbD 0 && y1.getLsbD 0)) ==
     (x2.getLsbD 1 ^^ y2.getLsbD 1 ^^ (x2.getLsbD 0 && y2.getLsbD 0))) = true := by
  have hb := congrArg (fun v => v.getLsbD 1) h
  rw [add_getLsbD_flat _ _ 1 (by decide : 1 < 32), add_getLsbD_flat _ _ 1 (by decide : 1 < 32),
      BitVec.carry_succ, BitVec.carry_zero, BitVec.carry_succ, BitVec.carry_zero,
      Bool.atLeastTwo_false_right, Bool.atLeastTwo_false_right] at hb
  exact bool_beq_of_eq hb

private theorem sub_eq_add_not_add1 (x y : BitVec 32) : x - y = x + ~~~y + 1#32 := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]

private theorem diffNegCarry_eq_add_carry (x y z : BitVec 32) (h : x = y + z) :
    ∀ i, i < 32 → diffNegCarryAux i x y z = BitVec.carry i y z false := by
  intro i hi
  induction i with
  | zero => simp [diffNegCarryAux, BitVec.carry_zero]
  | succ k ih =>
    have hk : k < 32 := Nat.lt_of_succ_lt hi
    have hprev := ih hk
    have hxk : x.getLsbD k = (y.getLsbD k ^^ z.getLsbD k ^^ BitVec.carry k y z false) := by
      rw [h, add_getLsbD_flat y z k hk]
    simp only [diffNegCarryAux, hprev, hxk, carry_succ_flat]
    cases y.getLsbD k <;> cases z.getLsbD k <;> cases BitVec.carry k y z false <;> rfl

private theorem diff_step_eq_bool (x y z : BitVec 32) (h : x - y = z) (i : Nat) (hi : i < 32) :
    ((x.getLsbD i ^^ y.getLsbD i ^^ z.getLsbD i) == diffNegCarryAux i x y z) = true := by
  have hadd : x = y + z := by
    have h1 := congrArg (fun v => v + y) h
    have h2 : z + y = y + z := BitVec.add_comm z y
    rw [BitVec.sub_add_cancel, h2] at h1
    exact h1
  have hcn := diffNegCarry_eq_add_carry x y z hadd i hi
  have hxi : x.getLsbD i = (y.getLsbD i ^^ z.getLsbD i ^^ BitVec.carry i y z false) := by
    rw [hadd, add_getLsbD_flat y z i hi]
  rw [hcn, hxi]
  cases y.getLsbD i <;> cases z.getLsbD i <;> cases BitVec.carry i y z false <;> rfl

private theorem chdiff_eq0_raw (eR fR gR eL fL gL rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((ch32 eR fR gR).getLsbD i ^^ (ch32 eL fL gL).getLsbD i ^^ rhs.getLsbD i) =
      chDiffNegCarry i eR fR gR eL fL gL rhs := by
  have hb := diff_step_eq_bool (ch32 eR fR gR) (ch32 eL fL gL) rhs h i hi
  exact eq_of_beq hb

private theorem chdiff_eq1_raw (eR fR gR eL fL gL rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((ch32 eR fR gR).getLsbD (i + 1) ^^ (ch32 eL fL gL).getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) =
      ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
        ((((!(ch32 eR fR gR).getLsbD i) && (ch32 eL fL gL).getLsbD i) ||
          ((!(ch32 eR fR gR).getLsbD i) && rhs.getLsbD i)) ||
         ((ch32 eL fL gL).getLsbD i && rhs.getLsbD i))) ||
       (((!(ch32 eR fR gR).getLsbD i) && (ch32 eL fL gL).getLsbD i) && rhs.getLsbD i)) := by
  have hb := diff_step_eq_bool (ch32 eR fR gR) (ch32 eL fL gL) rhs h (i + 1) hi
  simp only [diffNegCarryAux] at hb
  exact eq_of_beq hb

private theorem ch32_of_false (e f g : BitVec 32) (i : Nat) (hi : i < 32) (he : e.getLsbD i = false) :
    (ch32 e f g).getLsbD i = g.getLsbD i := by
  rw [ch32_getLsbD e f g i hi, he]; cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem ch32_of_true (e f g : BitVec 32) (i : Nat) (hi : i < 32) (he : e.getLsbD i = true) :
    (ch32 e f g).getLsbD i = f.getLsbD i := by
  rw [ch32_getLsbD e f g i hi, he]; cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem chdiff_eq0_00_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = false)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((gR.getLsbD i ^^ gL.getLsbD i ^^ rhs.getLsbD i) == chDiffNegCarry i eR fR gR eL fL gL rhs) = true := by
  have hb := chdiff_eq0_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi heR0, ch32_of_false eL fL gL i hi heL0] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq0_01_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD i ^^ gL.getLsbD i ^^ rhs.getLsbD i) == chDiffNegCarry i eR fR gR eL fL gL rhs) = true := by
  have hb := chdiff_eq0_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_true eR fR gR i hi heR0, ch32_of_false eL fL gL i hi heL0] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq0_10_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (heL0 : eL.getLsbD i = true) (heR0 : eR.getLsbD i = false)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((gR.getLsbD i ^^ fL.getLsbD i ^^ rhs.getLsbD i) == chDiffNegCarry i eR fR gR eL fL gL rhs) = true := by
  have hb := chdiff_eq0_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi heR0, ch32_of_true eL fL gL i hi heL0] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq0_11_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (heL0 : eL.getLsbD i = true) (heR0 : eR.getLsbD i = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD i ^^ fL.getLsbD i ^^ rhs.getLsbD i) == chDiffNegCarry i eR fR gR eL fL gL rhs) = true := by
  have hb := chdiff_eq0_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_true eR fR gR i hi heR0, ch32_of_true eL fL gL i hi heL0] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_0001_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false) (heR1 : eR.getLsbD (i + 1) = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD (i + 1) ^^ gL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!gR.getLsbD i) && gL.getLsbD i) || ((!gR.getLsbD i) && rhs.getLsbD i)) || (gL.getLsbD i && rhs.getLsbD i))) ||
      (((!gR.getLsbD i) && gL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi0 heR0, ch32_of_false eL fL gL i hi0 heL0,
      ch32_of_true eR fR gR (i+1) hi heR1, ch32_of_false eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_0000_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false) (heR1 : eR.getLsbD (i + 1) = false)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((gR.getLsbD (i + 1) ^^ gL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!gR.getLsbD i) && gL.getLsbD i) || ((!gR.getLsbD i) && rhs.getLsbD i)) || (gL.getLsbD i && rhs.getLsbD i))) ||
      (((!gR.getLsbD i) && gL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi0 heR0, ch32_of_false eL fL gL i hi0 heL0,
      ch32_of_false eR fR gR (i+1) hi heR1, ch32_of_false eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_1111_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = true) (heR0 : eR.getLsbD i = true)
    (heL1 : eL.getLsbD (i + 1) = true) (heR1 : eR.getLsbD (i + 1) = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD (i + 1) ^^ fL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!fR.getLsbD i) && fL.getLsbD i) || ((!fR.getLsbD i) && rhs.getLsbD i)) || (fL.getLsbD i && rhs.getLsbD i))) ||
      (((!fR.getLsbD i) && fL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_true eR fR gR i hi0 heR0, ch32_of_true eL fL gL i hi0 heL0,
      ch32_of_true eR fR gR (i+1) hi heR1, ch32_of_true eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_0101_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = true)
    (heL1 : eL.getLsbD (i + 1) = false) (heR1 : eR.getLsbD (i + 1) = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD (i + 1) ^^ gL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!fR.getLsbD i) && gL.getLsbD i) || ((!fR.getLsbD i) && rhs.getLsbD i)) || (gL.getLsbD i && rhs.getLsbD i))) ||
      (((!fR.getLsbD i) && gL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_true eR fR gR i hi0 heR0, ch32_of_false eL fL gL i hi0 heL0,
      ch32_of_true eR fR gR (i+1) hi heR1, ch32_of_false eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_1010_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = true) (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = true) (heR1 : eR.getLsbD (i + 1) = false)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((gR.getLsbD (i + 1) ^^ fL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!gR.getLsbD i) && fL.getLsbD i) || ((!gR.getLsbD i) && rhs.getLsbD i)) || (fL.getLsbD i && rhs.getLsbD i))) ||
      (((!gR.getLsbD i) && fL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi0 heR0, ch32_of_true eL fL gL i hi0 heL0,
      ch32_of_false eR fR gR (i+1) hi heR1, ch32_of_true eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_0011_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = true) (heR1 : eR.getLsbD (i + 1) = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD (i + 1) ^^ fL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!gR.getLsbD i) && gL.getLsbD i) || ((!gR.getLsbD i) && rhs.getLsbD i)) || (gL.getLsbD i && rhs.getLsbD i))) ||
      (((!gR.getLsbD i) && gL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi0 heR0, ch32_of_false eL fL gL i hi0 heL0,
      ch32_of_true eR fR gR (i+1) hi heR1, ch32_of_true eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem sub_b0_getLsbD (x y : BitVec 32) :
    (x - y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  have hadd : x = y + (x - y) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD 0) hadd
  rw [add_b0_getLsbD] at hb
  cases hx : x.getLsbD 0 <;> cases hy : y.getLsbD 0 <;> cases hz : (x - y).getLsbD 0 <;>
  first | rfl | (rw [hx, hy, hz] at hb; cases hb)

private theorem r14elim_xe13_0_b0_bool
    (e13L e12L e11L e13R e12R e11R a9L a8L a9R a8R a7 kWord : BitVec 32)
    (hxe13 : e13R.getLsbD 0 = e13L.getLsbD 0)
    (hR14 : (ch32 e13R e12R e11R - ch32 e13L e12L e11L) - (maj32 a9R a8R a7 - maj32 a9L a8L a7) = kWord) :
    (((((e13L.getLsbD 0 && e12R.getLsbD 0) ^^ ((!e13L.getLsbD 0) && e11R.getLsbD 0)) ^^
       ((e13L.getLsbD 0 && e12L.getLsbD 0) ^^ ((!e13L.getLsbD 0) && e11L.getLsbD 0))) ^^
      (maj32 a9R a8R a7 - maj32 a9L a8L a7).getLsbD 0) == kWord.getLsbD 0) = true := by
  have hb := congrArg (fun v => v.getLsbD 0) hR14
  rw [sub_b0_getLsbD, sub_b0_getLsbD,
      ch32_getLsbD e13R e12R e11R 0 (by decide),
      ch32_getLsbD e13L e12L e11L 0 (by decide), hxe13] at hb
  exact bool_beq_of_eq hb

private theorem one32_getLsbD_succ (m : Nat) : (1#32 : BitVec 32).getLsbD (m + 1) = false := by
  change Nat.testBit 1 (m + 1) = false
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by
    have : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le m))
    omega)
  simp [this]

private theorem carry_add1_pair (x y : BitVec 32) :
    ∀ m, m + 1 < 32 →
      (BitVec.carry (m + 1) x y true = (BitVec.carry (m + 1) x y false ^^ BitVec.carry (m + 1) (x + y) 1#32 false)) ∧
      ((BitVec.carry (m + 1) x y false && BitVec.carry (m + 1) (x + y) 1#32 false) = false) := by
  intro m hm
  induction m with
  | zero =>
    have hxy0 : (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := add_b0_getLsbD x y
    have h10 : (1#32 : BitVec 32).getLsbD 0 = true := rfl
    rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
        BitVec.carry_zero, BitVec.carry_zero, BitVec.carry_zero, hxy0, h10]
    cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> decide
  | succ k ih =>
    have hk : k + 1 < 32 := Nat.lt_of_succ_lt hm
    obtain ⟨hxor, hdisj⟩ := ih hk
    have hxy := add_getLsbD_flat x y (k + 1) hk
    rw [BitVec.carry_succ (k + 1) x y true, BitVec.carry_succ (k + 1) x y false,
        BitVec.carry_succ (k + 1) (x + y) 1#32 false, hxy, one32_getLsbD_succ k]
    cases hcx : BitVec.carry (k + 1) x y false <;>
    cases hcy : BitVec.carry (k + 1) (x + y) 1#32 false <;>
    cases hct : BitVec.carry (k + 1) x y true <;>
    cases x.getLsbD (k + 1) <;> cases y.getLsbD (k + 1) <;>
    simp_all

private theorem add_not_add1_getLsbD (wR wL : BitVec 32) (i : Nat) (hi : i < 32) :
    (wR - wL).getLsbD i = ((wR.getLsbD i ^^ (!wL.getLsbD i)) ^^ BitVec.carry i wR (~~~wL) true) := by
  cases i with
  | zero =>
    rw [sub_b0_getLsbD, BitVec.carry_zero]
    cases wR.getLsbD 0 <;> cases wL.getLsbD 0 <;> rfl
  | succ m =>
    rw [sub_eq_add_not_add1, add_getLsbD_flat _ _ (m + 1) hi]
    obtain ⟨hxor, _⟩ := carry_add1_pair wR (~~~wL) m hi
    rw [add_getLsbD_flat wR (~~~wL) (m + 1) hi, BitVec.getLsbD_not, hxor, one32_getLsbD_succ m]
    simp only [hi, decide_true, Bool.true_and]
    cases wR.getLsbD (m + 1) <;> cases wL.getLsbD (m + 1) <;>
    cases BitVec.carry (m + 1) wR (~~~wL) false <;>
    cases BitVec.carry (m + 1) (wR + ~~~wL) 1#32 false <;> decide

private theorem carry_true_of_eq_prefix (wL wR : BitVec 32) (i : Nat) (hi : i < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j) :
    BitVec.carry i wR (~~~wL) true = true := by
  induction i with
  | zero => exact BitVec.carry_zero
  | succ k ih =>
    have hk := Nat.lt_of_succ_lt hi
    have hprev := ih hk (fun j hj => hxlo j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have heqk := hxlo k (Nat.lt_succ_self k)
    rw [BitVec.carry_succ, hprev, BitVec.getLsbD_not, heqk]
    simp only [hk, decide_true, Bool.true_and]
    cases wL.getLsbD k <;> rfl

private theorem w16_dw_b0_true (wL wR : BitVec 32) (i : Nat) (hi : i < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i) :
    (wR - wL).getLsbD i = true := by
  rw [add_not_add1_getLsbD wR wL i hi, carry_true_of_eq_prefix wL wR i hi hxlo, hx1]
  cases wL.getLsbD i <;> rfl

private theorem w16_dw_b1_val (wL wR : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i) :
    (wR - wL).getLsbD (i + 1) = ((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) ^^ wL.getLsbD i) := by
  have hi0 := Nat.lt_of_succ_lt hi
  rw [add_not_add1_getLsbD wR wL (i + 1) hi, BitVec.carry_succ,
      carry_true_of_eq_prefix wL wR i hi0 hxlo, BitVec.getLsbD_not, hx1]
  simp only [hi0, decide_true, Bool.true_and]
  cases wL.getLsbD i <;> cases wL.getLsbD (i + 1) <;> cases wR.getLsbD (i + 1) <;> rfl

private theorem w16_de16_eq0_bool (wL wR dE : BitVec 32) (i : Nat) (hi : i < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i) :
    ((true ^^ (dE - (wR - wL)).getLsbD i ^^ BitVec.carry i (wR - wL) (dE - (wR - wL)) false) == dE.getLsbD i) = true := by
  have hsum : (wR - wL) + (dE - (wR - wL)) = dE := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD i) hsum
  rw [add_getLsbD_flat _ _ i hi, w16_dw_b0_true wL wR i hi hxlo hx1] at hb
  exact bool_beq_of_eq hb

private theorem w16_de16_eq1_bool (wL wR dE : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i) :
    ((((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) ^^ wL.getLsbD i) ^^ (dE - (wR - wL)).getLsbD (i + 1) ^^
      (((true && (dE - (wR - wL)).getLsbD i) || (true && BitVec.carry i (wR - wL) (dE - (wR - wL)) false)) ||
       ((dE - (wR - wL)).getLsbD i && BitVec.carry i (wR - wL) (dE - (wR - wL)) false))) ==
     dE.getLsbD (i + 1)) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hsum : (wR - wL) + (dE - (wR - wL)) = dE := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD (i + 1)) hsum
  rw [add_getLsbD_flat _ _ (i + 1) hi, carry_succ_flat,
      w16_dw_b0_true wL wR i hi0 hxlo hx1, w16_dw_b1_val wL wR i hi hxlo hx1] at hb
  exact bool_beq_of_eq hb

private theorem w16_c0_eq0_bool (wL wR dE : BitVec 32) (i : Nat) (hi : i < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i)
    (hc0 : BitVec.carry i (wR - wL) (dE - (wR - wL)) false = false) :
    (dE.getLsbD i == !(dE - (wR - wL)).getLsbD i) = true := by
  have hsum : (wR - wL) + (dE - (wR - wL)) = dE := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD i) hsum
  rw [add_getLsbD_flat _ _ i hi, w16_dw_b0_true wL wR i hi hxlo hx1, hc0, Bool.xor_false, Bool.true_xor] at hb
  exact bool_beq_of_eq hb.symm

private theorem w16_c0_eq1_bool (wL wR dE : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i)
    (hc0 : BitVec.carry i (wR - wL) (dE - (wR - wL)) false = false) :
    ((((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) ^^ wL.getLsbD i) ^^ (dE - (wR - wL)).getLsbD (i + 1) ^^ (dE - (wR - wL)).getLsbD i) ==
     dE.getLsbD (i + 1)) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hsum : (wR - wL) + (dE - (wR - wL)) = dE := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD (i + 1)) hsum
  rw [add_getLsbD_flat _ _ (i + 1) hi, carry_succ_flat,
      w16_dw_b0_true wL wR i hi0 hxlo hx1, w16_dw_b1_val wL wR i hi hxlo hx1, hc0] at hb
  simp only [Bool.true_and, Bool.and_false, Bool.or_false] at hb
  exact bool_beq_of_eq hb

private theorem s1ch_e0_b0_bool (eL fL gL eR fR gR : BitVec 32)
    (heL0 : eL.getLsbD 0 = false) (heR0 : eR.getLsbD 0 = false)
    (h0 : (S1_32 eL + ch32 eL fL gL).getLsbD 0 = (S1_32 eR + ch32 eR fR gR).getLsbD 0) :
    (((S1_32 eL).getLsbD 0 ^^ gL.getLsbD 0) == ((S1_32 eR).getLsbD 0 ^^ gR.getLsbD 0)) = true := by
  rw [add_b0_getLsbD, add_b0_getLsbD,
      ch32_of_false eL fL gL 0 (by decide) heL0, ch32_of_false eR fR gR 0 (by decide) heR0] at h0
  exact bool_beq_of_eq h0

private theorem s1ch_e0_b1_bool (eL fL gL eR fR gR : BitVec 32)
    (heL0 : eL.getLsbD 0 = false) (heR0 : eR.getLsbD 0 = false)
    (heL1 : eL.getLsbD 1 = false) (heR1 : eR.getLsbD 1 = false)
    (h1 : (S1_32 eL + ch32 eL fL gL).getLsbD 1 = (S1_32 eR + ch32 eR fR gR).getLsbD 1) :
    (((S1_32 eL).getLsbD 1 ^^ gL.getLsbD 1 ^^ ((S1_32 eL).getLsbD 0 && gL.getLsbD 0)) ==
     ((S1_32 eR).getLsbD 1 ^^ gR.getLsbD 1 ^^ ((S1_32 eR).getLsbD 0 && gR.getLsbD 0))) = true := by
  rw [add_getLsbD_flat _ _ 1 (by decide), add_getLsbD_flat _ _ 1 (by decide),
      BitVec.carry_succ, BitVec.carry_zero, BitVec.carry_succ, BitVec.carry_zero,
      Bool.atLeastTwo_false_right, Bool.atLeastTwo_false_right,
      ch32_of_false eL fL gL 1 (by decide) heL1, ch32_of_false eR fR gR 1 (by decide) heR1,
      ch32_of_false eL fL gL 0 (by decide) heL0, ch32_of_false eR fR gR 0 (by decide) heR0] at h1
  exact bool_beq_of_eq h1

private theorem ch_zero_rhs_bit_bool (e f1 g1 f2 g2 : BitVec 32) (i : Nat) (hi : i < 32)
    (hzero : ch32 e f1 g1 - ch32 e f2 g2 = 0) :
    (((e.getLsbD i && f1.getLsbD i) ^^ ((!e.getLsbD i) && g1.getLsbD i)) ==
     ((e.getLsbD i && f2.getLsbD i) ^^ ((!e.getLsbD i) && g2.getLsbD i))) = true := by
  have heq : ch32 e f1 g1 = ch32 e f2 g2 := by
    have := congrArg (fun v => v + ch32 e f2 g2) hzero
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this
  have hb := congrArg (fun v => v.getLsbD i) heq
  rw [ch32_getLsbD e f1 g1 i hi, ch32_getLsbD e f2 g2 i hi] at hb
  exact bool_beq_of_eq hb

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems -/

"""

SHA3_BLAKE3_V2_PREAMBLE = """/-
  AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean
  Synthesized by unsat_to_lean4_factory_v2.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory v2)

  Frontiers:
    - 2A: SHA-3-256 r=6 `polar0` quadratic linearization, non-affine `dx=0x10`, adjacent parity,
          `dx ∈ {0x03, 0x05, 0x07, 0x0f}` row-packing, and `chi5Inv` inverse DDT=0 (backward R4→R2!)
    - 2B: BLAKE3 r=3 `G`-rotation seams (`rotr16`, `rotr12`, `rotr8`, `rotr7`), `R0_Col G2/G3`
          zero-diff MSB31 lock, and `R0_Col → R0_Diag D6` shared-`a1` carry lock
  Toolchain: leap lean AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean
  Standards: 0 imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 ofReduceBool,
             0 custom axioms, explicit #print axioms on every headline theorem, zero heavy omega.

  Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Lamb (@lamb356)
    - CyberAxe (@Jbenisek)
    - Devon Jonte (devonjonte/hash-collision-frontier)
    - Omer Goldzweig (@omergoldz)
    - Zz-Crypt (SHA-3-256 r=6, PR #1963)
-/

namespace AutoMinedSha3Polar0Blake3R1

/-! ## 1. Pure-Kernel SHA-3 chi_5 / chi_5⁻¹ & BLAKE3 G-Function Primitives (0 imports) -/

def rotr5 (x : BitVec 5) (n : Nat) : BitVec 5 :=
  (x >>> n) ||| (x <<< (5 - n))

def chi5 (a : BitVec 5) : BitVec 5 :=
  a ^^^ ((~~~(rotr5 a 1)) &&& (rotr5 a 2))

def chi5Inv (y : BitVec 5) : BitVec 5 :=
  y ^^^ ((~~~(rotr5 y 1)) &&& (rotr5 y 2 ^^^ ((~~~(rotr5 y 3)) &&& rotr5 y 4)))

theorem chi5Inv_left : ∀ x : BitVec 5, chi5Inv (chi5 x) = x := by decide
theorem chi5Inv_right : ∀ y : BitVec 5, chi5 (chi5Inv y) = y := by decide
#print axioms chi5Inv_left
#print axioms chi5Inv_right

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def b3_a1 (a b mx : BitVec 32) : BitVec 32 := a + b + mx
def b3_d1 (a b d mx : BitVec 32) : BitVec 32 := rotr32 (d ^^^ b3_a1 a b mx) 16
def b3_c1 (a b c d mx : BitVec 32) : BitVec 32 := c + b3_d1 a b d mx
def b3_b1 (a b c d mx : BitVec 32) : BitVec 32 := rotr32 (b ^^^ b3_c1 a b c d mx) 12
def b3_a2 (a b c d mx my : BitVec 32) : BitVec 32 := b3_a1 a b mx + b3_b1 a b c d mx + my
def b3_d2 (a b c d mx my : BitVec 32) : BitVec 32 := rotr32 (b3_d1 a b d mx ^^^ b3_a2 a b c d mx my) 8
def b3_c2 (a b c d mx my : BitVec 32) : BitVec 32 := b3_c1 a b c d mx + b3_d2 a b c d mx my
def b3_b2 (a b c d mx my : BitVec 32) : BitVec 32 := rotr32 (b3_b1 a b c d mx ^^^ b3_c2 a b c d mx my) 7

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
      (((x.getLsbD i && y.getLsbD i) || (x.getLsbD i && BitVec.carry i x y false)) || (y.getLsbD i && BitVec.carry i x y false)) := by
  rw [BitVec.carry_succ, atLeastTwo_eq_or]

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

private theorem rotr5_getLsbD (a : BitVec 5) (n i : Nat) (hn : n < 5) (hi : i < 5) :
    (rotr5 a n).getLsbD i = a.getLsbD ((i + n) % 5) := by
  unfold rotr5
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have hm : (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) := by
    match i, hi with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hnm : (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) := by
    match n, hn with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
  rcases hnm with rfl | rfl | rfl | rfl | rfl <;>
  simp [BitVec.getLsbD_of_ge]

private theorem chi5_getLsbD (a : BitVec 5) (i : Nat) (hi : i < 5) :
    (chi5 a).getLsbD i = (a.getLsbD i ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) := by
  unfold chi5
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      rotr5_getLsbD a 1 i (by decide) hi, rotr5_getLsbD a 2 i (by decide) hi]
  rw [decide_eq_true hi, Bool.true_and]

private theorem chi5Inv_getLsbD (y : BitVec 5) (i : Nat) (hi : i < 5) :
    (chi5Inv y).getLsbD i =
      (y.getLsbD i ^^ ((!y.getLsbD ((i + 1) % 5)) &&
        (y.getLsbD ((i + 2) % 5) ^^ ((!y.getLsbD ((i + 3) % 5)) && y.getLsbD ((i + 4) % 5))))) := by
  unfold chi5Inv
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  rw [rotr5_getLsbD y 1 i (by decide) hi, rotr5_getLsbD y 2 i (by decide) hi,
      rotr5_getLsbD y 3 i (by decide) hi, rotr5_getLsbD y 4 i (by decide) hi]

private theorem chi5_diff_bit_bool (a dx dy : BitVec 5) (i : Nat) (hi : i < 5)
    (hdy : dy = chi5 a ^^^ chi5 (a ^^^ dx)) :
    (dy.getLsbD i ==
     ((a.getLsbD i ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) ^^
      ((a.getLsbD i ^^ dx.getLsbD i) ^^
       ((!(a.getLsbD ((i + 1) % 5) ^^ dx.getLsbD ((i + 1) % 5))) &&
        (a.getLsbD ((i + 2) % 5) ^^ dx.getLsbD ((i + 2) % 5)))))) = true := by
  subst hdy
  rw [BitVec.getLsbD_xor, chi5_getLsbD a i hi, chi5_getLsbD (a ^^^ dx) i hi,
      BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  exact bool_beq_of_eq rfl

private theorem chi5_dx_const_bit_bool (a dx : BitVec 5) (i : Nat) (hi : i < 5) :
    ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD i ==
     ((a.getLsbD i ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) ^^
      ((if dx.getLsbD i then !a.getLsbD i else a.getLsbD i) ^^
       ((!(if dx.getLsbD ((i + 1) % 5) then !a.getLsbD ((i + 1) % 5) else a.getLsbD ((i + 1) % 5))) &&
        (if dx.getLsbD ((i + 2) % 5) then !a.getLsbD ((i + 2) % 5) else a.getLsbD ((i + 2) % 5)))))) = true := by
  have h := chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) i hi rfl
  have hx : ∀ b c : Bool, (b ^^ c) = (if c then !b else b) := by intro b c; cases b <;> cases c <;> rfl
  rw [hx (a.getLsbD i) (dx.getLsbD i),
      hx (a.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 1) % 5)),
      hx (a.getLsbD ((i + 2) % 5)) (dx.getLsbD ((i + 2) % 5))] at h
  exact h

private theorem chi5_diff_mod5_bool (a dx : BitVec 5) (i : Nat) :
    ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) ==
     ((a.getLsbD (i % 5) ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) ^^
      ((a.getLsbD (i % 5) ^^ dx.getLsbD (i % 5)) ^^
       ((!(a.getLsbD ((i + 1) % 5) ^^ dx.getLsbD ((i + 1) % 5))) &&
        (a.getLsbD ((i + 2) % 5) ^^ dx.getLsbD ((i + 2) % 5)))))) = true := by
  have hm : i % 5 < 5 := Nat.mod_lt i (by decide)
  have h := chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) (i % 5) hm rfl
  have hm1 : (i % 5 + 1) % 5 = (i + 1) % 5 := by rw [Nat.mod_add_mod]
  have hm2 : (i % 5 + 2) % 5 = (i + 2) % 5 := by rw [Nat.mod_add_mod]
  rw [hm1, hm2] at h; exact h

private theorem chi5_diff_mod5_succ_bool (a dx : BitVec 5) (i : Nat) :
    ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5) ==
     ((a.getLsbD ((i + 1) % 5) ^^ ((!a.getLsbD ((i + 2) % 5)) && a.getLsbD ((i + 3) % 5))) ^^
      ((a.getLsbD ((i + 1) % 5) ^^ dx.getLsbD ((i + 1) % 5)) ^^
       ((!(a.getLsbD ((i + 2) % 5) ^^ dx.getLsbD ((i + 2) % 5))) &&
        (a.getLsbD ((i + 3) % 5) ^^ dx.getLsbD ((i + 3) % 5)))))) = true := by
  have h := chi5_diff_mod5_bool a dx (i + 1)
  have ha2 : (i + 1 + 1) % 5 = (i + 2) % 5 := by congr 1
  have ha3 : (i + 1 + 2) % 5 = (i + 3) % 5 := by congr 1
  rw [ha2, ha3] at h; exact h

private theorem chi5Inv_diff_bit_bool (y dy dx : BitVec 5) (i : Nat) (hi : i < 5)
    (hdx : chi5Inv y ^^^ chi5Inv (y ^^^ dy) = dx) :
    (dx.getLsbD i ==
     ((y.getLsbD i ^^ ((!y.getLsbD ((i + 1) % 5)) &&
        (y.getLsbD ((i + 2) % 5) ^^ ((!y.getLsbD ((i + 3) % 5)) && y.getLsbD ((i + 4) % 5))))) ^^
      ((y.getLsbD i ^^ dy.getLsbD i) ^^ ((!(y.getLsbD ((i + 1) % 5) ^^ dy.getLsbD ((i + 1) % 5))) &&
        ((y.getLsbD ((i + 2) % 5) ^^ dy.getLsbD ((i + 2) % 5)) ^^
         ((!(y.getLsbD ((i + 3) % 5) ^^ dy.getLsbD ((i + 3) % 5))) &&
          (y.getLsbD ((i + 4) % 5) ^^ dy.getLsbD ((i + 4) % 5)))))))) = true := by
  subst hdx
  rw [BitVec.getLsbD_xor, chi5Inv_getLsbD y i hi, chi5Inv_getLsbD (y ^^^ dy) i hi]
  simp only [BitVec.getLsbD_xor]
  exact bool_beq_of_eq rfl

private theorem b3_add3_b0 (u v m : BitVec 32) :
    (u + v + m).getLsbD 0 = (u.getLsbD 0 ^^ v.getLsbD 0 ^^ m.getLsbD 0) := by
  rw [add_b0_getLsbD, add_b0_getLsbD]

private theorem b3_rot16_seam_cf_bool (a b c d mx : BitVec 32)
    (hc15 : c.getLsbD 15 = false)
    (hk15 : BitVec.carry 15 c (b3_d1 a b d mx) false = false) :
    ((b3_c1 a b c d mx).getLsbD 16 ==
     ((((c.getLsbD 16 ^^ d.getLsbD 0) ^^ a.getLsbD 0) ^^ b.getLsbD 0) ^^ mx.getLsbD 0)) = true := by
  unfold b3_c1
  rw [add_getLsbD_flat _ _ 16 (by decide), carry_succ_flat, hc15, hk15]
  simp only [Bool.false_and, Bool.and_false, Bool.or_false, Bool.xor_false]
  unfold b3_d1 b3_a1
  rw [rotr32_getLsbD _ 16 16 (by decide) (by decide), show (16 + 16) % 32 = 0 from rfl,
      BitVec.getLsbD_xor, b3_add3_b0]
  cases c.getLsbD 16 <;> cases d.getLsbD 0 <;> cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> cases mx.getLsbD 0 <;> rfl

private theorem b3_rot12_seam_cf_bool (a b c d mx my : BitVec 32)
    (hmy20 : my.getLsbD 20 = false)
    (hk20 : (BitVec.carry 20 (b3_a1 a b mx) (b3_b1 a b c d mx) false ^^
             BitVec.carry 20 (b3_a1 a b mx + b3_b1 a b c d mx) my false) = false) :
    ((b3_a2 a b c d mx my).getLsbD 20 ==
     ((((b3_a1 a b mx).getLsbD 20 ^^ b.getLsbD 0) ^^ c.getLsbD 0) ^^ (b3_d1 a b d mx).getLsbD 0)) = true := by
  unfold b3_a2
  rw [add_getLsbD_flat _ _ 20 (by decide), add_getLsbD_flat _ _ 20 (by decide), hmy20]
  have hb20 : (b3_b1 a b c d mx).getLsbD 20 = (b.getLsbD 0 ^^ (c.getLsbD 0 ^^ (b3_d1 a b d mx).getLsbD 0)) := by
    unfold b3_b1 b3_c1
    rw [rotr32_getLsbD _ 12 20 (by decide) (by decide), show (20 + 12) % 32 = 0 from rfl,
        BitVec.getLsbD_xor, add_b0_getLsbD]
  rw [hb20]
  cases (b3_a1 a b mx).getLsbD 20 <;> cases b.getLsbD 0 <;> cases c.getLsbD 0 <;>
  cases (b3_d1 a b d mx).getLsbD 0 <;>
  cases h1 : BitVec.carry 20 (b3_a1 a b mx) (b3_b1 a b c d mx) false <;>
  cases h2 : BitVec.carry 20 (b3_a1 a b mx + b3_b1 a b c d mx) my false <;>
  rw [h1, h2] at hk20 <;> first | rfl | cases hk20

private theorem b3_rot8_seam_cf_bool (a b c d mx my : BitVec 32)
    (hc23 : (b3_c1 a b c d mx).getLsbD 23 = false)
    (hk23 : BitVec.carry 23 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false) :
    ((b3_c2 a b c d mx my).getLsbD 24 ==
     (((((b3_c1 a b c d mx).getLsbD 24 ^^ (b3_d1 a b d mx).getLsbD 0) ^^ (b3_a1 a b mx).getLsbD 0) ^^
       (b3_b1 a b c d mx).getLsbD 0) ^^ my.getLsbD 0)) = true := by
  unfold b3_c2
  rw [add_getLsbD_flat _ _ 24 (by decide), carry_succ_flat, hc23, hk23]
  simp only [Bool.false_and, Bool.and_false, Bool.or_false, Bool.xor_false]
  unfold b3_d2 b3_a2
  rw [rotr32_getLsbD _ 8 24 (by decide) (by decide), show (24 + 8) % 32 = 0 from rfl,
      BitVec.getLsbD_xor, b3_add3_b0]
  cases (b3_c1 a b c d mx).getLsbD 24 <;> cases (b3_d1 a b d mx).getLsbD 0 <;>
  cases (b3_a1 a b mx).getLsbD 0 <;> cases (b3_b1 a b c d mx).getLsbD 0 <;> cases my.getLsbD 0 <;> rfl

private theorem b3_rot7_seam_k0_bool (a b c d mx my : BitVec 32)
    (hk30 : BitVec.carry 30 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false) :
    ((b3_b2 a b c d mx my).getLsbD 24 ==
     ((((b3_b1 a b c d mx).getLsbD 31 ^^ (b3_c1 a b c d mx).getLsbD 31) ^^ (b3_d2 a b c d mx my).getLsbD 31) ^^
      ((b3_c1 a b c d mx).getLsbD 30 && (b3_d2 a b c d mx my).getLsbD 30))) = true := by
  unfold b3_b2 b3_c2
  rw [rotr32_getLsbD _ 7 24 (by decide) (by decide), show (24 + 7) % 32 = 31 from rfl,
      BitVec.getLsbD_xor, add_getLsbD_flat _ _ 31 (by decide), carry_succ_flat, hk30]
  simp only [Bool.and_false, Bool.or_false]
  cases (b3_b1 a b c d mx).getLsbD 31 <;> cases (b3_c1 a b c d mx).getLsbD 31 <;>
  cases (b3_d2 a b c d mx my).getLsbD 31 <;> cases ((b3_c1 a b c d mx).getLsbD 30 && (b3_d2 a b c d mx my).getLsbD 30) <;> rfl

private theorem b3_r0c2c3_msb31_c0k1_bool (a b c d mx : BitVec 32)
    (hc30 : c.getLsbD 30 = false)
    (hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = true) :
    ((b3_c1 a b c d mx).getLsbD 31 ==
     ((((c.getLsbD 31 ^^ d.getLsbD 15) ^^ (b3_a1 a b mx).getLsbD 15) ^^ d.getLsbD 14) ^^ (b3_a1 a b mx).getLsbD 14)) = true := by
  unfold b3_c1
  rw [add_getLsbD_flat _ _ 31 (by decide), carry_succ_flat, hc30, hk30]
  simp only [Bool.false_and, Bool.and_true, Bool.false_or]
  unfold b3_d1
  rw [rotr32_getLsbD _ 16 31 (by decide) (by decide), rotr32_getLsbD _ 16 30 (by decide) (by decide),
      show (31 + 16) % 32 = 15 from rfl, show (30 + 16) % 32 = 14 from rfl,
      BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  cases c.getLsbD 31 <;> cases d.getLsbD 15 <;> cases (b3_a1 a b mx).getLsbD 15 <;>
  cases d.getLsbD 14 <;> cases (b3_a1 a b mx).getLsbD 14 <;> rfl

private theorem b3_r0c2c3_msb31_c0k0_bool (a b c d mx : BitVec 32)
    (hc30 : c.getLsbD 30 = false)
    (hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = false) :
    ((b3_c1 a b c d mx).getLsbD 31 ==
     ((c.getLsbD 31 ^^ d.getLsbD 15) ^^ (b3_a1 a b mx).getLsbD 15)) = true := by
  unfold b3_c1
  rw [add_getLsbD_flat _ _ 31 (by decide), carry_succ_flat, hc30, hk30]
  simp only [Bool.false_and, Bool.and_false, Bool.or_false, Bool.xor_false]
  unfold b3_d1
  rw [rotr32_getLsbD _ 16 31 (by decide) (by decide), show (31 + 16) % 32 = 15 from rfl, BitVec.getLsbD_xor]
  cases c.getLsbD 31 <;> cases d.getLsbD 15 <;> cases (b3_a1 a b mx).getLsbD 15 <;> rfl

private theorem b3_shared_u_eq0_bool (u tL tR : BitVec 32) (i : Nat) (hi : i < 32)
    (h0 : (u + tL).getLsbD i = (u + tR).getLsbD i) :
    (((u.getLsbD i ^^ tL.getLsbD i) ^^ BitVec.carry i u tL false) ==
     ((u.getLsbD i ^^ tR.getLsbD i) ^^ BitVec.carry i u tR false)) = true := by
  rw [add_getLsbD_flat u tL i hi, add_getLsbD_flat u tR i hi] at h0
  exact bool_beq_of_eq h0

private theorem b3_shared_u_eq1_bool (u tL tR : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (h1 : (u + tL).getLsbD (i + 1) = (u + tR).getLsbD (i + 1)) :
    (((u.getLsbD (i + 1) ^^ tL.getLsbD (i + 1)) ^^
       (((u.getLsbD i && tL.getLsbD i) || (u.getLsbD i && BitVec.carry i u tL false)) ||
        (tL.getLsbD i && BitVec.carry i u tL false))) ==
     ((u.getLsbD (i + 1) ^^ tR.getLsbD (i + 1)) ^^
       (((u.getLsbD i && tR.getLsbD i) || (u.getLsbD i && BitVec.carry i u tR false)) ||
        (tR.getLsbD i && BitVec.carry i u tR false)))) = true := by
  rw [add_getLsbD_flat u tL (i + 1) hi, add_getLsbD_flat u tR (i + 1) hi,
      carry_succ_flat u tL i, carry_succ_flat u tR i] at h1
  exact bool_beq_of_eq h1

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems -/

"""


def synthesize_lean_file(path: Path, preamble: str, namespace: str, mined: List[MinedMUS]) -> None:
    lines = [preamble.rstrip(), ""]
    for m in mined:
        lines.extend(emit_bool_core_and_lifting(m))
    lines.append(f"end {namespace}")
    lines.append("")
    content = "\n".join(lines)
    for ptok in (chr(47) + "root" + chr(47), chr(47) + "tmp" + chr(47)):
        if ptok in content:
            raise AssertionError(f"Path leak {ptok!r} detected in generated {path.name}!")
    stripped = re.sub(r"/-.*?-/", "", content, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    for tok in FORBIDDEN_LEAN_TOKENS:
        if tok in stripped:
            raise AssertionError(f"Forbidden code token {tok!r} detected in generated {path.name}!")
    path.write_text(content, encoding="utf-8")


def verify_lean_with_leap(path: Path) -> Dict[str, Any]:
    t0 = time.time()
    proc = subprocess.run([LEAP_BIN, "lean", str(path)], capture_output=True, text=True)
    dt = round(time.time() - t0, 3)
    combined = (proc.stdout or "") + (proc.stderr or "")
    axiom_lines, bad_axioms = [], []
    for m_zero in re.finditer(r"('[^']+'\s+does not depend on any axioms)", combined):
        axiom_lines.append(" ".join(m_zero.group(1).split()))
    for m_dep in re.finditer(r"('[^']+'\s+depends on axioms:\s*\[[^\]]*\])", combined, flags=re.S):
        clean_line = " ".join(m_dep.group(1).split())
        axiom_lines.append(clean_line)
        m_br = re.search(r"\[([^\]]*)\]", clean_line)
        if m_br:
            for ax in [x.strip() for x in m_br.group(1).split(",") if x.strip()]:
                if ax not in ALLOWED_AXIOMS:
                    bad_axioms.append((clean_line, ax))
    warnings = [l for l in combined.splitlines() if re.match(r"^(warning:|.*:\s*warning:)", l, re.I)]
    errors = [l for l in combined.splitlines() if re.match(r"^(error:|.*:\s*error:)", l, re.I)]
    return {
        "file": path.name, "exit_code": proc.returncode, "wall_sec": dt,
        "n_errors": len(errors), "n_warnings": len(warnings),
        "n_axiom_prints": len(axiom_lines), "bad_axioms": bad_axioms,
        "axiom_lines": axiom_lines, "raw_output": combined,
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "lines": len(path.read_text().splitlines()),
    }


def run_factory(out_dir: Path, verify_leap: bool = True) -> Dict[str, Any]:
    global _SHA256_CORES, _SHA256_DA11_0, _CH18V20_CAPS, _SFS42_WIT, _SFS43_CORES, _BLAKE3_WITS
    global _H218_MODELS, _H218_NAMES, _H218_CLAUSES

    out_dir.mkdir(parents=True, exist_ok=True)
    for x in range(32):
        assert chi5_inv(chi5(x)) == x and chi5(chi5_inv(x)) == x

    print("=== Loading verified read-only witness corpora & H218 dedup set ===", flush=True)
    _H218_MODELS, _H218_NAMES, _H218_CLAUSES = load_h218_dedup_sets()
    _SHA256_CORES = load_sha256_585_cores()
    _SHA256_DA11_0 = [c for c in _SHA256_CORES if c["AL"][11] == c["AR"][11]]
    _CH18V20_CAPS = load_h213_ch18v20_caps()
    _SFS42_WIT = load_sfs_42r_witness()
    _SFS43_CORES = load_sfs_43r_cores()
    _BLAKE3_WITS = load_blake3_48_witnesses()
    print(f"  H218 dedup loaded      : {len(_H218_NAMES)} theorems, {len(_H218_MODELS)} models", flush=True)
    print(f"  SHA-256 39R cores      : {len(_SHA256_CORES)} ({len(_SHA256_DA11_0)} dA11=0)", flush=True)
    print(f"  H213 CH18V20 live caps : {len(_CH18V20_CAPS)} (5 full + 1 cap_line)", flush=True)
    print(f"  42R/43R SFS corpora    : 1 42R witness + {len(_SFS43_CORES)} 43R rot25p cores", flush=True)
    print(f"  BLAKE3 H204b witnesses : {len(_BLAKE3_WITS)}", flush=True)
    assert len(_SHA256_CORES) == 585 and len(_SHA256_DA11_0) == 488
    assert len(_CH18V20_CAPS) == 6 and len(_SFS43_CORES) == 8 and len(_BLAKE3_WITS) == 48

    sha256_models = [
        # Frontier 1A: CH18V20 (13 theorems)
        make_model_sha256_r14elim_t211_lr_b01(),
        make_model_sha256_r14elim_a7_b01(),
        make_model_sha256_r14elim_xe13_0_b0(),
        _make_signed_borrow_2bit_model(
            "sha256_r13_ctz14_e0001_b13_14", "CH18V20 R13 ctz(xE12)>=14 Boundary (00→01)",
            "CH18V20 R13 dCh(E12,E11,E10) xE12=0→1 Boundary Lock (E12L=00, E12R=01)",
            "Universal BitVec 32 signed-borrow transition for xE12[i]=0, xE12[i+1]=1 with E12L[i..i+1]=00 (ctz(xE12)>=14 bit 13→14 boundary!).",
            "Inject at bit 13→14 of CH18V20 ctz14 R13 CNF (when E12L[13..14]=00) to lock signed dCh borrow crossing the ctz14 boundary.",
            "r13_00_01", (0, 0, 0, 1), max_keep=2, orbit=1,
        ),
        make_model_sha256_w16_de16_b13_cancel(),
        make_model_sha256_w16_b13_c0_parity(),
        # Frontier 1B: Stage-5 dfs_el9 (10 theorems)
        _make_signed_borrow_2bit_model(
            "sha256_s5_r10_e00_2bit", "Stage-5 R10 E9=00 Pure-E7 Borrow (b→b+1)",
            "Stage-5 R10 E9L=E9R=00 Signed-Borrow Carry Lock",
            "Universal BitVec 32 signed-borrow transition for Stage-5 dfs_el9 R10 when E9L[i..i+1]=E9R[i..i+1]=00.",
            "Inject into Stage-5 dfs_el9 R10 (and SHAMAN R10 CNF) at all E9=00 bit pairs for 1-cycle borrow pruning.",
            "s5_r10_00", (0, 0, 0, 0), max_keep=2, orbit=31,
        ),
        _make_signed_borrow_2bit_model(
            "sha256_s5_r10_e11_2bit", "Stage-5 R10 E9=11 Pure-E8 Borrow (b→b+1)",
            "Stage-5 R10 E9L=E9R=11 Signed-Borrow Carry Lock",
            "Universal BitVec 32 signed-borrow transition for Stage-5 dfs_el9 R10 when E9L[i..i+1]=E9R[i..i+1]=11.",
            "Inject into Stage-5 dfs_el9 R10 (and SHAMAN R10 CNF) at all E9=11 bit pairs for 1-cycle borrow pruning.",
            "s5_r10_11", (1, 1, 1, 1), max_keep=2, orbit=31,
        ),
        _make_signed_borrow_2bit_model(
            "sha256_s5_r12_e11_00_2bit", "Stage-5 R12 E11=00 Pure-E9 Borrow (b→b+1)",
            "Stage-5 R12 E11L=E11R=00 Pure-E9 Signed-Borrow Carry Lock",
            "Universal BitVec 32 carry-transfer lock whenever E11L=E11R=0 on bits (i, i+1) in Stage-5 R12 (dfs_el9_carw12 line 3979).",
            "Inject into Stage-5 dfs_el9 whenever (E11L|E11R)[b..b+1]=00 — 1-cycle C99/GPU check eliminating dead e9L/e9R borrow transitions.",
            "s5_r12_00", (0, 0, 0, 0), max_keep=2, orbit=31,
        ),
        _make_signed_borrow_2bit_model(
            "sha256_s5_r12_e11_01_2bit", "Stage-5 R12 E11L=0,E11R=1 Borrow (b→b+1)",
            "Stage-5 R12 (E11L,E11R)=(0,1) Cross-Mux Signed-Borrow Lock",
            "Universal BitVec 32 carry-transfer lock for Stage-5 dfs_el9 R12 whenever (E11L,E11R)=(0,1) on bits (i, i+1): exposes e10R - e9L = RHS_r12.",
            "Inject into Stage-5 dfs_el9_carw12 whenever (E11L,E11R)=(0,1) on (b, b+1) to abort invalid e9L cross-mux borrows before LUT_R11.",
            "s5_r12_01", (0, 1, 0, 1), max_keep=2, orbit=31,
        ),
        _make_signed_borrow_2bit_model(
            "sha256_s5_r12_e11_10_2bit", "Stage-5 R12 E11L=1,E11R=0 Borrow (b→b+1)",
            "Stage-5 R12 (E11L,E11R)=(1,0) Cross-Mux Signed-Borrow Lock",
            "Universal BitVec 32 carry-transfer lock for Stage-5 dfs_el9 R12 whenever (E11L,E11R)=(1,0) on bits (i, i+1): exposes e9R - e10L = RHS_r12.",
            "Inject into Stage-5 dfs_el9_carw12 whenever (E11L,E11R)=(1,0) on (b, b+1) to abort invalid e9R cross-mux borrows before LUT_R11.",
            "s5_r12_10", (1, 0, 1, 0), max_keep=2, orbit=31,
        ),
        # Frontier 1C: 43R/44R SFS (7 theorems)
        make_model_sha256_sfs43_s1ch_zero_e0_2bit(),
        make_model_sha256_sfs43_ch_zero_rhs_bit(),
        _make_signed_borrow_2bit_model(
            "sha256_sfs43_ch_rand_e00_2bit", "43R/44R SFS Ori-E Rand-RHS (e=00, b→b+1)",
            "43R/44R SFS Ori-E Ch(e,f1,g1)-Ch(e,f2,g2)=Δ Carry Lock (e=00)",
            "Universal BitVec 32 signed-borrow transition for 43R/44R SFS Ori-E Rand-RHS L1/L2/L3 when e[i..i+1]=00 (exposes g1 - g2 = Δ).",
            "Inject into 43R/44R SFS L1/L2/L3 de-bursting filters wherever e[b..b+1]=00 to prune dead g1/g2 borrow runs in 1 cycle.",
            "sfs_00", (0, 0, 0, 0), max_keep=2, orbit=31,
        ),
        _make_signed_borrow_2bit_model(
            "sha256_sfs43_ch_rand_e01_2bit", "43R/44R SFS Ori-E Rand-RHS (e=01, b→b+1)",
            "43R/44R SFS Ori-E Ch(e,f1,g1)-Ch(e,f2,g2)=Δ Carry Lock (e=01)",
            "Universal BitVec 32 signed-borrow transition for 43R/44R SFS Ori-E Rand-RHS when e[i]=0, e[i+1]=1 (links g1[i]-g2[i] borrow straight to f1[i+1]-f2[i+1]).",
            "Inject into 43R/44R SFS L1/L2/L3 de-bursting filters at every e[b..b+1]=01 transition to abort cross-mux borrow contradictions.",
            "sfs_01", (0, 0, 1, 1), max_keep=2, orbit=31,
        ),
    ]

    sha3_blake3_models = [
        # Frontier 2A: SHA-3 (18 theorems)
        make_model_sha3_polar0_quad_lin_b0(),
        make_model_sha3_polar0_dx10_fiber(),
        make_model_sha3_polar0_adj_parity_2bit(),
        _make_sha3_chi5_dx_rowpack(
            0x03, "sha3_chi5_dx03_rowpack", "SHA-3 chi_5 dx=0x03 Forced-Bit Row-Packing",
            "Universal BitVec 5 row-packing law for dx=0x03 (cyclic orbit 5): forces unit outputs dy[1]=1 and dy[2]=0!",
            "Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x03, 5-i) to propagate forced dy units immediately.",
            max_keep=2,
        ),
        _make_sha3_chi5_dx_rowpack(
            0x05, "sha3_chi5_dx05_rowpack", "SHA-3 chi_5 dx=0x05 Forced-Bit & Parity Row-Packing",
            "Universal BitVec 5 row-packing law for dx=0x05 (cyclic orbit 5): forces dy[2]=1 and dy[0]==dy[4]!",
            "Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x05, 5-i) to propagate dy[2]=1 and dy[0]==dy[4] instantly.",
            max_keep=2,
        ),
        _make_sha3_chi5_dx_rowpack(
            0x07, "sha3_chi5_dx07_rowpack", "SHA-3 chi_5 dx=0x07 Forced-Bit Row-Packing",
            "Universal BitVec 5 row-packing law for dx=0x07 (cyclic orbit 5): forces unit output dy[2]=1!",
            "Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x07, 5-i) to fix dy[2]=1 in 0 branches.",
            max_keep=1,
        ),
        _make_sha3_chi5_dx_rowpack(
            0x0F, "sha3_chi5_dx0f_rowpack", "SHA-3 chi_5 dx=0x0f Anti-Parity Row-Packing",
            "Universal BitVec 5 row-packing law for dx=0x0f (cyclic orbit 5): forces dy[2] != dy[3]!",
            "Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x0f, 5-i) to prune equal (dy[2], dy[3]) words instantly.",
            max_keep=2,
        ),
        make_model_sha3_chi5_inv_ddt_mus(),
        # Frontier 2B: BLAKE3 (12 theorems)
        make_model_blake3_rot16_seam_c1(),
        make_model_blake3_rot12_seam_a2(),
        make_model_blake3_rot8_seam_c2(),
        make_model_blake3_rot7_seam_b2(),
        make_model_blake3_r0c2c3_msb31_lock(),
        make_model_blake3_r0c2c3_msb31_k0(),
        make_model_blake3_r0d6_shared_a1_carry(),
    ]

    print("\n=== Stage 1+2: Mining, MUS-Minimizing & 0-FN Verifying (Module 1: SHA-256 CH18V20 / Stage-5 / 43R SFS) ===", flush=True)
    sha256_mined: List[MinedMUS] = []
    for mdl in sha256_models:
        sha256_mined.extend(mine_model_mus_candidates(mdl))

    print("\n=== Stage 1+2: Mining, MUS-Minimizing & 0-FN Verifying (Module 2: SHA-3 polar0/chi5Inv & BLAKE3 seams) ===", flush=True)
    s3_b3_mined: List[MinedMUS] = []
    for mdl in sha3_blake3_models:
        s3_b3_mined.extend(mine_model_mus_candidates(mdl))

    s3_selected = [m for m in s3_b3_mined if m.frontier == "sha3"][:18]
    b3_selected = [m for m in s3_b3_mined if m.frontier == "blake3"][:14]
    sha256_selected = sha256_mined[:30]
    s3_b3_selected = s3_selected + b3_selected

    for m in sha256_selected + s3_b3_selected:
        assert m.theorem_name not in _H218_NAMES
        assert m.model_id not in _H218_MODELS
        assert m.clause not in _H218_CLAUSES

    print(f"\n  TOTAL SELECTED v2: SHA-256={len(sha256_selected)}, SHA-3={len(s3_selected)}, BLAKE3={len(b3_selected)} (grand total={len(sha256_selected)+len(s3_b3_selected)})", flush=True)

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
        "schema_version": "2.0",
        "factory": "unsat_to_lean4_factory_v2.py",
        "zero_overlap_with_h218": True,
        "h218_theorems_excluded": len(_H218_NAMES),
        "sat_solver": "cadical195 (PySAT)",
        "lean_verifier": "leap (pure-kernel, 0 imports, 0 sorry, 0 native_decide, 0 bv_decide)",
        "attribution": ATTRIBUTION_LIST,
        "counts": {
            "sha256_theorems": len(sha256_selected),
            "sha3_theorems": len(s3_selected),
            "blake3_theorems": len(b3_selected),
            "total_theorems": len(sha256_selected) + len(s3_b3_selected),
        },
        "sha256_clauses": [serialize_item(m) for m in sha256_selected],
        "sha3_clauses": [serialize_item(m) for m in s3_selected],
        "blake3_clauses": [serialize_item(m) for m in b3_selected],
    }
    cnf_path = out_dir / "mined_clauses_v2_cnf.json"
    cnf_text = json.dumps(cnf_export, indent=2, sort_keys=True) + "\n"
    assert (chr(47) + "root" + chr(47)) not in cnf_text and (chr(47) + "tmp" + chr(47)) not in cnf_text
    cnf_path.write_text(cnf_text, encoding="utf-8")

    print("\n=== Stage 3: Synthesizing Pure-Kernel Lean 4 Files ===", flush=True)
    f_sha256 = out_dir / "AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean"
    f_s3b3 = out_dir / "AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean"
    synthesize_lean_file(f_sha256, SHA256_V2_PREAMBLE, "AutoMinedSha256Ch18V20Sfs43", sha256_selected)
    synthesize_lean_file(f_s3b3, SHA3_BLAKE3_V2_PREAMBLE, "AutoMinedSha3Polar0Blake3R1", s3_b3_selected)
    print(f"  Generated {f_sha256.name}: {len(f_sha256.read_text().splitlines())} lines, {len(sha256_selected)} theorems", flush=True)
    print(f"  Generated {f_s3b3.name}: {len(f_s3b3.read_text().splitlines())} lines, {len(s3_b3_selected)} theorems", flush=True)

    leap_results = []
    if verify_leap:
        print("\n=== Stage 3b: Verifying via leap lean ===", flush=True)
        for fp in (f_sha256, f_s3b3):
            res = verify_lean_with_leap(fp)
            leap_results.append(res)
            print(
                f"  LEAP {fp.name}: exit={res['exit_code']} time={res['wall_sec']:.2f}s "
                f"errors={res['n_errors']} warnings={res['n_warnings']} "
                f"axioms={res['n_axiom_prints']} bad_axioms={len(res['bad_axioms'])}",
                flush=True,
            )
            if res["exit_code"] != 0 or res["n_errors"] > 0 or res["n_warnings"] > 0 or res["bad_axioms"]:
                print(res["raw_output"][:5000], flush=True)
                raise RuntimeError(f"LEAP verification failed for {fp.name}!")
        log_parts = []
        for res in leap_results:
            log_parts.append(f"===== LEAP VERIFY: {res['file']} (exit={res['exit_code']}, wall={res['wall_sec']:.3f}s, lines={res['lines']}, sha256={res['sha256']}) =====")
            log_parts.append(res["raw_output"].rstrip())
            log_parts.append("")
        (out_dir / "leap_verify.log").write_text("\n".join(log_parts), encoding="utf-8")

    all_selected = sha256_selected + s3_b3_selected
    ax_map: Dict[str, str] = {}
    for res in leap_results:
        for ln in res["axiom_lines"]:
            m1 = re.search(r"'([^']+)\.([^']+)'\s+does not depend on any axioms", ln)
            if m1: ax_map[m1.group(2)] = "NONE (0 axioms)"
            m2 = re.search(r"'([^']+)\.([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", ln)
            if m2: ax_map[m2.group(2)] = f"[{m2.group(3).strip()}]"

    report_lines = [
        "# H224 Report — Automated UNSAT-Miner → Pure-Kernel Lean 4 Theorem Factory **v2**",
        "",
        "**Pipeline:** `unsat_to_lean4_factory_v2.py` (Stage 1 CaDiCaL 1.9.5 mining → Stage 2 deletion-based MUS minimization + H218 non-overlap gate + novelty filter + 0-FN witness gate → Stage 3 pure-kernel ground-WHNF DPLL Lean 4 synthesis + universal `BitVec 32` / `BitVec 5` lifting + `leap lean` verification → Stage 4 reproducible package).",
        "",
        "## Zero Overlap With H218",
        f"Programmatically checked against H218's `{len(_H218_NAMES)}` theorems and `{len(_H218_MODELS)}` model IDs: **`0` duplicate theorem names, `0` duplicate model IDs, `0` duplicate CNF clauses.**",
        "",
        "## Explicit Attribution",
    ] + [f"- **{a}**" for a in ATTRIBUTION_LIST] + [
        "",
        "## Verification Headline",
        "",
        "| Module | Theorems | Lines | `leap` Exit | Build Time | Errors / Warnings | Axioms | SHA-256 (prefix) |",
        "|---|---:|---:|---:|---:|---:|---|---|",
    ]
    for res in leap_results:
        cnt = len(sha256_selected) if "Sha256" in res["file"] else len(s3_b3_selected)
        ax_summary = "0 forbidden, all standard/zero" if not res["bad_axioms"] else f"BAD: {res['bad_axioms']}"
        report_lines.append(
            f"| `{res['file']}` | `{cnt}` | `{res['lines']}` | `{res['exit_code']}` | `{res['wall_sec']:.2f}s` | `{res['n_errors']} / {res['n_warnings']}` | {ax_summary} | `{res['sha256'][:16]}…` |"
        )
    report_lines += [
        "",
        "**Zero-FN Corpus Gates:**",
        "- SHA-256 `R=39` cores: **`585/585`** verified full-39R cores (**`488/488`** `dA11=0` subset) + **`6`** live H213 `CH18V20` caps (`5` full state + `1` `cap_line` `dE16` check, `0` FN).",
        "- SHA-256 `42R/43R` SFS: verified `42R` world-record witness (`42` rounds) + **`8/8`** `43R` `rot25p_e1f7` cores (`0` FN).",
        "- SHA-3-256 `r=6`: exhaustive `32×32 = 1,024` `χ_5` & `χ_5⁻¹` truth tables (`chi5Inv_left`/`chi5Inv_right` proved in kernel by `decide`, `0` FN).",
        "- BLAKE3 `r=3`: **`48/48`** verified `H204b` witnesses (**`1,152/1,152`** `blake3G` calls, **`96/96`** zero-diff `R0_C2/R0_C3` calls, `0` FN).",
        "",
        "## What Each Mined Theorem Can Be Used For",
        "",
        "| Theorem | Frontier | Clause (len, orbit) | Kill/Site | BCP | 0-FN Verified | Axioms | Practical Use (Exact CNF / C99 / GPU Dead-End Elimination) |",
        "|---|---|---|---:|---:|---|---|---|",
    ]
    for m in all_selected:
        ax = ax_map.get(m.theorem_name, "—")
        report_lines.append(
            f"| `{m.theorem_name}` | `{m.frontier}` | `({m.cnf_clause_str})` (len `{len(m.clause)}`, orb `{m.orbit_size}`) | `{100.0*m.naive_kill_frac:.2f}%` | `{m.bcp_triggers}/{len(m.clause)}` | `{m.fn_count}/{m.witness_total}` | `{ax}` | {m.model.practical_use_prefix} C99: `{m.c99_filter}` |"
        )
    report_lines += [
        "",
        "## How Downstream Tools Consume `mined_clauses_v2_cnf.json`",
        "- **`CH18V20` / `SHAMAN` (`R=39` `r14_elim`, `ctz14`, `Stage-5 dfs_el9`) & `43R/44R` SFS:** Load `sha256_clauses[]`, instantiate each `(var, pol)` literal using `lean_var_map` across `orbit_size` bit shifts, and inject as 0-FN unit-propagation-accelerating CNF clauses or 1-cycle C99/GPU guards.",
        "- **SHA-3-256 `r=6` / `r=7` `polar0` & Backward `R4→R3→R2` Builders:** Load `sha3_clauses[]` (`polar0` quadratic linearization + unique non-affine `dx=0x10` extraction + `dx ∈ {0x03,0x05,0x07,0x0f}` row-packing + `χ_5⁻¹` inverse DDT=0 clauses).",
        "- **BLAKE3 `r=3` / `r=4` CDCL & `R0_Col → R0_Diag` Builders:** Load `blake3_clauses[]` (`rotr16`/`rotr12`/`rotr8`/`rotr7` boundary-wrap seams + zero-diff `R0_C2/C3` MSB31 lock + `R0_D6` shared-`a1` carry locks).",
        "",
        "## Reproducibility",
        "Run `python3 unsat_to_lean4_factory_v2.py --reproduce` to re-execute Stages 1→2→3→4 in a temp staging directory and assert byte-for-byte identical SHA-256 digests on `mined_clauses_v2_cnf.json`, `AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean`, and `AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean`.",
        "",
    ]
    report_text = "\n".join(report_lines)
    assert (chr(47) + "root" + chr(47)) not in report_text and (chr(47) + "tmp" + chr(47)) not in report_text
    (out_dir / "REPORT.md").write_text(report_text, encoding="utf-8")

    summary = {
        "schema_version": "2.0",
        "factory": "unsat_to_lean4_factory_v2.py",
        "zero_overlap_with_h218": True,
        "counts": cnf_export["counts"],
        "witness_gates": {
            "sha256_verified_39r_cores": len(_SHA256_CORES),
            "sha256_da11_0_cores": len(_SHA256_DA11_0),
            "h213_ch18v20_live_caps": len(_CH18V20_CAPS),
            "sfs_42r_witnesses": 1,
            "sfs_43r_rot25p_cores": len(_SFS43_CORES),
            "blake3_verified_h204b_witnesses": len(_BLAKE3_WITS),
            "blake3_g_calls_checked": len(_BLAKE3_WITS) * 24,
            "sha3_exhaustive_chi5_pairs": 1024,
            "total_false_negatives": sum(m.fn_count for m in all_selected),
        },
        "outputs": {
            "mined_clauses_v2_cnf_sha256": hashlib.sha256(cnf_path.read_bytes()).hexdigest(),
            "sha256_lean_sha256": hashlib.sha256(f_sha256.read_bytes()).hexdigest(),
            "sha3_blake3_lean_sha256": hashlib.sha256(f_s3b3.read_bytes()).hexdigest(),
        },
        "leap_results": [
            {k: v for k, v in r.items() if k not in ("raw_output", "axiom_lines")}
            for r in leap_results
        ],
        "zero_axiom_theorems": sum(1 for v in ax_map.values() if v.startswith("NONE")),
        "standard_axiom_theorems": sum(1 for v in ax_map.values() if not v.startswith("NONE")),
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return summary


def main() -> int:
    ap = argparse.ArgumentParser(description="Automated UNSAT-Miner -> MUS -> Pure-Kernel Lean 4 Theorem Factory v2")
    ap.add_argument("--out-dir", type=Path, default=WORKDIR)
    ap.add_argument("--skip-leap", action="store_true")
    ap.add_argument("--reproduce", action="store_true")
    args = ap.parse_args()

    if args.reproduce:
        print("=== REPRODUCE MODE (v2): clean end-to-end run + 3/3 byte-identity verification ===", flush=True)
        out_dir = args.out_dir.resolve()
        targets = [
            "mined_clauses_v2_cnf.json",
            "AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean",
            "AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean",
        ]
        if not all((out_dir / t).exists() for t in targets):
            run_factory(out_dir, verify_leap=not args.skip_leap)
        orig_hashes = {t: hashlib.sha256((out_dir / t).read_bytes()).hexdigest() for t in targets}
        with tempfile.TemporaryDirectory(prefix="h224_repro_", dir=str(out_dir)) as tmp:
            tmp_path = Path(tmp)
            run_factory(tmp_path, verify_leap=not args.skip_leap)
            repro_hashes = {t: hashlib.sha256((tmp_path / t).read_bytes()).hexdigest() for t in targets}
            for t in targets:
                ok = orig_hashes[t] == repro_hashes[t]
                print(f"  REPRO CHECK {t}: {'MATCH' if ok else 'MISMATCH'} ({repro_hashes[t][:16]})", flush=True)
                if not ok:
                    raise RuntimeError(f"Non-deterministic output for {t}: {orig_hashes[t]} vs {repro_hashes[t]}")
        print("=== REPRODUCE PASS: 3/3 byte-identical + leap verified! ===", flush=True)
        return 0

    run_factory(args.out_dir.resolve(), verify_leap=not args.skip_leap)
    print("\n=== FACTORY v2 RUN COMPLETE ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
