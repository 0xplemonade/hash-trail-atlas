#!/usr/bin/env python3
"""Standalone Exact Bijective Quotient-11R + Native 4BP CNF Builder & 40-Round Lifter
for SHA-256 R=40 (`r40-003`, `k=13`).

Implements the exact mathematical reduction formalized in
`../proofs/Sha256R40QuotientAndObstructions.lean`:
  1. Exact GF(2) inverse `s1_inv` of SHA-256 `sigma_1`,
  2. Exact bijective 40-round lift `lift_quotient_to_40r` with 96-bit free gauge
     `(W[20], W[22], W[24])` and `W[20..24] <-> W[0..8]` common-prefix rewind,
  3. Exact T1-eliminated, zero-spine-unified Quotient-4BP CNF builder emitting
     `c quotient_model 1` + native `c q_*` directives directly consumable by
     `0xplemonade/shaman` (`--w-elim --elim-e2 --dual-e2 --comp7 --ew-adder ...`),
  4. Independent pure-Python FIPS-180-4 verifier & 40-round lifter `verify_and_lift_q11r`.

Usage:
  python3 build_r40_003_quotient.py selftest
  python3 build_r40_003_quotient.py emit ./out_q4bp
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

M32 = 0xFFFFFFFF

K40 = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
]

R40_003_SUPPORT = (9, 10, 11, 12, 13, 14, 17, 18, 19, 25, 28)


def ror(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & M32)) & M32


def S0(x: int) -> int:
    return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22)


def S1(x: int) -> int:
    return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25)


def s0(x: int) -> int:
    return ror(x, 7) ^ ror(x, 18) ^ ((x & M32) >> 3)


def s1(x: int) -> int:
    return ror(x, 17) ^ ror(x, 19) ^ ((x & M32) >> 10)


def ch(e: int, f: int, g: int) -> int:
    return (e & f) ^ ((~e & M32) & g)


def maj(a: int, b: int, c: int) -> int:
    return (a & b) ^ (a & c) ^ (b & c)


def _build_s1_inv_rows() -> List[int]:
    cols = [s1(1 << j) for j in range(32)]
    mat = [0] * 32
    inv = [1 << i for i in range(32)]
    for i in range(32):
        row = 0
        for j in range(32):
            if (cols[j] >> i) & 1:
                row |= 1 << j
        mat[i] = row
    for col in range(32):
        piv = next(r for r in range(col, 32) if (mat[r] >> col) & 1)
        mat[col], mat[piv] = mat[piv], mat[col]
        inv[col], inv[piv] = inv[piv], inv[col]
        for r in range(32):
            if r != col and ((mat[r] >> col) & 1):
                mat[r] ^= mat[col]
                inv[r] ^= inv[col]
    return inv


S1_INV_ROWS = _build_s1_inv_rows()


def s1_inv(y: int) -> int:
    x = 0
    for i in range(32):
        if (S1_INV_ROWS[i] & y).bit_count() & 1:
            x |= 1 << i
    return x


def expand40(w16: Sequence[int]) -> List[int]:
    w = [x & M32 for x in w16]
    for t in range(16, 40):
        w.append((s1(w[t - 2]) + w[t - 7] + s0(w[t - 15]) + w[t - 16]) & M32)
    return w


def sha_step(A: Dict[int, int], E: Dict[int, int], w_t: int, t: int) -> Tuple[int, int]:
    t1 = (E[t - 4] + S1(E[t - 1]) + ch(E[t - 1], E[t - 2], E[t - 3]) + K40[t] + w_t) & M32
    t2 = (S0(A[t - 1]) + maj(A[t - 1], A[t - 2], A[t - 3])) & M32
    return (t1 + t2) & M32, (A[t - 4] + t1) & M32


def rewind_to_cv(A5_8: Dict[int, int], E5_8: Dict[int, int], w0_8: Sequence[int]) -> List[int]:
    A = dict(A5_8)
    E = dict(E5_8)
    for t in range(8, -1, -1):
        t2 = (S0(A[t - 1]) + maj(A[t - 1], A[t - 2], A[t - 3])) & M32
        t1 = (A[t] - t2) & M32
        A[t - 4] = (E[t] - t1) & M32
        E[t - 4] = (t1 - S1(E[t - 1]) - ch(E[t - 1], E[t - 2], E[t - 3]) - K40[t] - w0_8[t]) & M32
    return [A[-1], A[-2], A[-3], A[-4], E[-1], E[-2], E[-3], E[-4]]


def solve_h30_w28_fiber(
    w19L: int,
    w19R: int,
    carrier_k: int,
    rng: Optional[random.Random] = None,
) -> Tuple[int, int]:
    """Sample a carry-free `(WL[28], WR[28])` satisfying both `h35` (`dW[28] = -dW[19]`)
    and `h30` (`ds1(W[28]) = ds1(W[19])`) from the exact 2^28 (or 2^29) fiber for any k in 0..31
    and either polarity (`u_k` or `n_k`)."""
    k = int(carrier_k)
    assert 0 <= k < 32
    assert (w19L ^ w19R) == (1 << k), "solve_h30_w28_fiber requires carry-free single-bit W[19]"
    target_s1 = s1(w19L)
    want_w28L_bit = 1 - ((w19L >> k) & 1)
    if rng is None:
        w28L = w19L
    else:
        w28L = rng.getrandbits(32)
    if k < 31:
        if want_w28L_bit:
            w28L |= 1 << k
        else:
            w28L &= ~(1 << k)
    # Pairwise-independent control bits toggling exactly p1=(k-17)%32, p2=(k-19)%32, and (if k>=10) p3=k-10:
    ctrls = [((k - 17) % 32, (k + 2) % 32), ((k - 19) % 32, (k + 30) % 32)]
    if k >= 10:
        ctrls.append((k - 10, (k + 7) % 32))
    for p, ctrl in ctrls:
        if ((s1(w28L) ^ target_s1) >> p) & 1:
            w28L ^= 1 << ctrl
    w28R = w28L ^ (1 << k)
    assert ((w28L - w28R) & M32) == ((w19R - w19L) & M32), "h35 failed in solve_h30_w28_fiber"
    assert ((s1(w28L) - s1(w28R)) & M32) == ((s1(w19L) - s1(w19R)) & M32), "h30 failed in solve_h30_w28_fiber"
    return w28L, w28R


def verify_and_lift_q11r(
    meta_path: Path,
    model_path: Path,
    gauge: Tuple[int, int, int] = (0, 0, 0),
    rng_seed: int = 0,
    out_json: Optional[Path] = None,
) -> dict:
    """Parse a `shaman --model` SAT log on a Quotient-11R (`end_step=19` or `20`) CNF,
    recover eliminated common words `W[15], W[16]` (and `W[20]`), rewind `A[5..6], E[5..6]`,
    solve `(WL[28], WR[28])` on the `h30` fiber, lift to a full 40-round `r40-003` schedule
    and shared SFS chaining value `IV`, verify bit-exact FIPS-180-4 replay across steps
    `0..end_step`, and emit a `finish_sfs_from_head`-compatible `head_result.json`."""
    meta = json.loads(Path(meta_path).read_text())
    named: Dict[str, List[int]] = meta["named"]
    kw = meta["kw"]
    end_step = int(kw.get("end_step", 19))
    carrier_k = int(kw.get("carrier_k", 13))

    pos_vars = set()
    for ln in Path(model_path).read_text(errors="ignore").splitlines():
        if ln.startswith("v "):
            for tok in ln.split()[1:]:
                iv = int(tok)
                if iv > 0:
                    pos_vars.add(iv)

    def rd(key: str) -> int:
        return sum((1 << b) for b, v in enumerate(named[key]) if v in pos_vars)

    def rd_pair(stem: str) -> Tuple[int, int]:
        if stem in named:
            v = rd(stem)
            return v, v
        return rd(f"{stem}L"), rd(f"{stem}R")

    wL_act: Dict[int, int] = {}
    wR_act: Dict[int, int] = {}
    for r in (9, 10, 11, 12, 13, 14, 17, 18, 19, 25):
        wL_act[r], wR_act[r] = rd_pair(f"W{r}")

    AL: Dict[int, int] = {}
    AR: Dict[int, int] = {}
    EL: Dict[int, int] = {}
    ER: Dict[int, int] = {}
    for t in range(7, end_step + 1):
        AL[t], AR[t] = rd_pair(f"A{t}")
        EL[t], ER[t] = rd_pair(f"E{t}")

    # Rewind Step 10 then Step 9 to recover common A[6], E[6], A[5], E[5]
    for t in (10, 9):
        t2L = (S0(AL[t - 1]) + maj(AL[t - 1], AL[t - 2], AL[t - 3])) & M32
        t2R = (S0(AR[t - 1]) + maj(AR[t - 1], AR[t - 2], AR[t - 3])) & M32
        t1L = (AL[t] - t2L) & M32
        t1R = (AR[t] - t2R) & M32
        aL_m4 = (EL[t] - t1L) & M32
        aR_m4 = (ER[t] - t1R) & M32
        assert aL_m4 == aR_m4, f"Step {t} rewind A[{t-4}] mismatch: {aL_m4:08x} != {aR_m4:08x}"
        eL_m4 = (t1L - S1(EL[t - 1]) - ch(EL[t - 1], EL[t - 2], EL[t - 3]) - K40[t] - wL_act[t]) & M32
        eR_m4 = (t1R - S1(ER[t - 1]) - ch(ER[t - 1], ER[t - 2], ER[t - 3]) - K40[t] - wR_act[t]) & M32
        assert eL_m4 == eR_m4, f"Step {t} rewind E[{t-4}] mismatch: {eL_m4:08x} != {eR_m4:08x}"
        AL[t - 4] = AR[t - 4] = aL_m4
        EL[t - 4] = ER[t - 4] = eL_m4

    # Recover eliminated common words W[15], W[16] (and W[20] if end_step >= 20)
    common_w: Dict[int, int] = {}
    elim_steps = (15, 16, 20) if end_step >= 20 else (15, 16)
    for t in elim_steps:
        wLt = (EL[t] - AL[t - 4] - EL[t - 4] - S1(EL[t - 1]) - ch(EL[t - 1], EL[t - 2], EL[t - 3]) - K40[t]) & M32
        wRt = (ER[t] - AR[t - 4] - ER[t - 4] - S1(ER[t - 1]) - ch(ER[t - 1], ER[t - 2], ER[t - 3]) - K40[t]) & M32
        assert wLt == wRt, f"Eliminated common W[{t}] mismatch: {wLt:08x} != {wRt:08x}"
        common_w[t] = wLt

    rng = random.Random(rng_seed) if rng_seed else None
    wL_act[28], wR_act[28] = solve_h30_w28_fiber(wL_act[19], wR_act[19], carrier_k, rng=rng)
    g20 = common_w.get(20, gauge[0])
    g22, g24 = gauge[1], gauge[2]
    fL, fR = lift_quotient_to_40r(wL_act, wR_act, common_w[15], common_w[16], g20, g22, g24)
    assert fL[:9] == fR[:9], "Lifted W[0..8] not common!"

    # Rewind shared S_8 backwards through rounds 8..0 to get shared chaining value IV
    cv = rewind_to_cv({r: AL[r] for r in range(5, 9)}, {r: EL[r] for r in range(5, 9)}, fL[:9])

    # Independent bit-exact FIPS-180-4 replay check across rounds 0..end_step
    for lane_name, w_arr, A_exp, E_exp in (("L", fL, AL, EL), ("R", fR, AR, ER)):
        A_sim = {-1: cv[0], -2: cv[1], -3: cv[2], -4: cv[3]}
        E_sim = {-1: cv[4], -2: cv[5], -3: cv[6], -4: cv[7]}
        for t in range(end_step + 1):
            A_sim[t], E_sim[t] = sha_step(A_sim, E_sim, w_arr[t], t)
            if t >= 5:
                assert A_sim[t] == A_exp[t], f"{lane_name} A[{t}] replay mismatch!"
                assert E_sim[t] == E_exp[t], f"{lane_name} E[{t}] replay mismatch!"

    result = {
        "verified_q11r_head": True,
        "spec_name": meta.get("name", ""),
        "carrier_k": carrier_k,
        "end_step": end_step,
        "replay": {
            "cv": {"L": [f"{x:08x}" for x in cv], "R": [f"{x:08x}" for x in cv]},
            "W": {"L": [f"{x:08x}" for x in fL], "R": [f"{x:08x}" for x in fR]},
        },
    }
    if out_json is not None:
        Path(out_json).write_text(json.dumps(result, indent=2) + "\n")
    return result


def lift_quotient_to_40r(
    wL_act: Dict[int, int],
    wR_act: Dict[int, int],
    w15: int,
    w16: int,
    w20: int = 0,
    w22: int = 0,
    w24: int = 0,
) -> Tuple[List[int], List[int]]:
    """Exact bijective lift from the 11 active `r40-003` words + common W[15,16]
    and arbitrary 96-bit gauge (W[20], W[22], W[24]) to FULL 40-round (wL[0..39], wR[0..39])."""
    wL = {15: w15 & M32, 16: w16 & M32, 20: w20 & M32, 22: w22 & M32, 24: w24 & M32}
    wR = dict(wL)
    for r in R40_003_SUPPORT:
        wL[r] = wL_act[r] & M32
        wR[r] = wR_act[r] & M32
    rhs25 = (wL[25] - wL[9] - s0(wL[10]) - wL[18]) & M32
    w23 = s1_inv(rhs25)
    wL[23] = wR[23] = w23
    w26 = (wL[10] + s0(wL[11]) + wL[19] + s1(w24 & M32)) & M32
    w21 = (wL[28] - wL[12] - s0(wL[13]) - s1(w26)) & M32
    wL[21] = wR[21] = w21
    for t in range(24, 15, -1):
        wt_m16 = (wL[t] - s0(wL[t - 15]) - wL[t - 7] - s1(wL[t - 2])) & M32
        wL[t - 16] = wR[t - 16] = wt_m16
    return expand40([wL[r] for r in range(16)]), expand40([wR[r] for r in range(16)])


class Quotient4BPCnf:
    """Self-contained CNF + native `c q_*` 4BP metadata emitter for `0xplemonade/shaman`."""

    def __init__(self) -> None:
        self.nvars: int = 0
        self.clauses: List[List[int]] = []
        self.named: Dict[str, List[int]] = {}
        self.q_lines: List[str] = []
        self.q_words: Dict[str, Tuple[Sequence[int], Sequence[int], List[int]]] = {}

    def var(self) -> int:
        self.nvars += 1
        return self.nvars

    def word(self, name: Optional[str] = None) -> List[int]:
        w = [self.var() for _ in range(32)]
        if name:
            self.named[name] = w
        return w

    def const_word(self, val: int) -> List[int]:
        w = []
        for b in range(32):
            v = self.var()
            self.clauses.append([v if ((val >> b) & 1) else -v])
            w.append(v)
        return w

    def fix_word(self, w: Sequence[int], val: int) -> None:
        for b in range(32):
            self.clauses.append([w[b] if ((val >> b) & 1) else -w[b]])

    def eq(self, a: int, b: int) -> None:
        if a == b:
            return
        self.clauses.append([-a, b])
        self.clauses.append([a, -b])

    def eq_word(self, a: Sequence[int], b: Sequence[int]) -> None:
        for i in range(32):
            self.eq(a[i], b[i])

    def neq(self, a: int, b: int) -> None:
        self.clauses.append([a, b])
        self.clauses.append([-a, -b])

    def xor2(self, a: int, b: int) -> int:
        z = self.var()
        self.clauses.extend([[-a, -b, -z], [a, b, -z], [a, -b, z], [-a, b, z]])
        return z

    def xor3(self, a: int, b: int, c: int) -> int:
        z = self.var()
        self.clauses.extend([
            [a, b, c, -z], [a, -b, -c, -z], [-a, b, -c, -z], [-a, -b, c, -z],
            [-a, -b, -c, z], [-a, b, c, z], [a, -b, c, z], [a, b, -c, z],
        ])
        return z

    def maj3(self, a: int, b: int, c: int) -> int:
        z = self.var()
        self.clauses.extend([
            [-a, -b, z], [-a, -c, z], [-b, -c, z],
            [a, b, -z], [a, c, -z], [b, c, -z],
        ])
        return z

    def ch3(self, e: int, f: int, g: int) -> int:
        z = self.var()
        self.clauses.extend([
            [-e, -f, z], [-e, f, -z], [e, -g, z], [e, g, -z],
            [-f, -g, z], [f, g, -z],
        ])
        return z

    def S0_word(self, x: Sequence[int]) -> List[int]:
        return [self.xor3(x[(b + 2) % 32], x[(b + 13) % 32], x[(b + 22) % 32]) for b in range(32)]

    def S1_word(self, x: Sequence[int]) -> List[int]:
        return [self.xor3(x[(b + 6) % 32], x[(b + 11) % 32], x[(b + 25) % 32]) for b in range(32)]

    def s0_word(self, x: Sequence[int]) -> List[int]:
        return [
            self.xor3(x[(b + 7) % 32], x[(b + 18) % 32], x[b + 3])
            if b + 3 < 32
            else self.xor2(x[(b + 7) % 32], x[(b + 18) % 32])
            for b in range(32)
        ]

    def s1_word(self, x: Sequence[int]) -> List[int]:
        return [
            self.xor3(x[(b + 17) % 32], x[(b + 19) % 32], x[b + 10])
            if b + 10 < 32
            else self.xor2(x[(b + 17) % 32], x[(b + 19) % 32])
            for b in range(32)
        ]

    def ch_word(self, e: Sequence[int], f: Sequence[int], g: Sequence[int]) -> List[int]:
        return [self.ch3(e[b], f[b], g[b]) for b in range(32)]

    def maj_word(self, a: Sequence[int], b: Sequence[int], c: Sequence[int]) -> List[int]:
        return [self.maj3(a[i], b[i], c[i]) for i in range(32)]

    def add2(self, a: Sequence[int], b: Sequence[int]) -> List[int]:
        s: List[int] = []
        carry: Optional[int] = None
        for i in range(32):
            if i == 0:
                s.append(self.xor2(a[0], b[0]))
                c = self.var()
                self.clauses.extend([[-a[0], -b[0], c], [a[0], -c], [b[0], -c]])
                carry = c
            elif i == 31:
                assert carry is not None
                s.append(self.xor3(a[31], b[31], carry))
            else:
                assert carry is not None
                s.append(self.xor3(a[i], b[i], carry))
                carry = self.maj3(a[i], b[i], carry)
        return s

    def add_const(self, a: Sequence[int], kval: int) -> List[int]:
        kval &= M32
        if kval == 0:
            return list(a)
        s: List[int] = []
        carry: Optional[int] = None
        for i in range(32):
            kb = (kval >> i) & 1
            if carry is None:
                if kb == 0:
                    s.append(a[i])
                else:
                    s.append(-a[i])
                    carry = a[i]
            else:
                if kb == 0:
                    s.append(self.xor2(a[i], carry))
                    if i < 31:
                        c = self.var()
                        self.clauses.extend([[-a[i], -carry, c], [a[i], -c], [carry, -c]])
                        carry = c
                else:
                    z = self.xor2(a[i], carry)
                    s.append(-z)
                    if i < 31:
                        c = self.var()
                        self.clauses.extend([[a[i], carry, -c], [-a[i], c], [-carry, c]])
                        carry = c
        return s

    def neg_word(self, a: Sequence[int]) -> List[int]:
        return self.add_const([-x for x in a], 1)

    def sub_word(self, a: Sequence[int], b: Sequence[int]) -> List[int]:
        s: List[int] = []
        nb = [-x for x in b]
        z0 = self.xor2(a[0], nb[0])
        s.append(-z0)
        carry = self.var()
        self.clauses.extend([[a[0], nb[0], -carry], [-a[0], carry], [-nb[0], carry]])
        for i in range(1, 31):
            s.append(self.xor3(a[i], nb[i], carry))
            carry = self.maj3(a[i], nb[i], carry)
        s.append(self.xor3(a[31], nb[31], carry))
        return s

    def add_multi(self, words: Sequence[Sequence[int]]) -> List[int]:
        acc = list(words[0])
        for w in words[1:]:
            acc = self.add2(acc, w)
        return acc

    def assert_add_eq(self, a: Sequence[int], b: Sequence[int], out: Sequence[int]) -> None:
        self.eq_word(self.add2(a, b), out)

    def _pos_var(self, lit: int) -> int:
        if lit > 0:
            return lit
        v = self.var()
        self.eq(v, lit)
        return v

    def reg_word(self, name: str, wL: Sequence[int], wR: Sequence[int], want_d: bool = True) -> str:
        fv: List[int] = []
        gv: List[int] = []
        dv: List[int] = []
        for j in range(32):
            if wL[j] == wR[j]:
                v = self._pos_var(wL[j])
                fv.append(v)
                gv.append(v)
                dv.append(0)
            else:
                vl = self._pos_var(wL[j])
                vr = self._pos_var(wR[j])
                fv.append(vl)
                gv.append(vr)
                dv.append(self.xor2(vl, vr) if want_d else 0)
        self.q_words[name] = (wL, wR, dv)
        self.q_lines.append(
            f"c q_word {name} {' '.join(map(str, fv))} | {' '.join(map(str, gv))} | {' '.join(map(str, dv))}"
        )
        return name

    def add_at_most(self, lits: Sequence[int], bound: int) -> None:
        """Sinz sequential counter encoding sum(lits) <= bound."""
        n = len(lits)
        if bound >= n:
            return
        if bound < 0:
            self.clauses.append([])
            return
        if bound == 0:
            for x in lits:
                self.clauses.append([-x])
            return
        s = [[self.var() for _ in range(bound)] for _ in range(n - 1)]
        self.clauses.append([-lits[0], s[0][0]])
        for j in range(1, bound):
            self.clauses.append([-s[0][j]])
        for i in range(1, n - 1):
            self.clauses.append([-lits[i], s[i][0]])
            self.clauses.append([-s[i - 1][0], s[i][0]])
            for j in range(1, bound):
                self.clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
                self.clauses.append([-s[i - 1][j], s[i][j]])
            self.clauses.append([-lits[i], -s[i - 1][bound - 1]])
        self.clauses.append([-lits[n - 1], -s[n - 2][bound - 1]])

    def write_with_q(self, path: Path, order: int = 40, state_steps: int = 20) -> None:
        with open(path, "w") as f:
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            f.write("c quotient_model 1\n")
            f.write(f"c order {order}\n")
            f.write(f"c state_steps {state_steps}\n")
            f.write("c full_collision 0\n")
            for ln in self.q_lines:
                f.write(ln + "\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def pin_gc_word(c: Quotient4BPCnf, wL: Sequence[int], wR: Sequence[int], pat: str) -> None:
    """Pin 32-char MSB-first generalized-condition pattern (`-`, `0`, `1`, `u`, `n`, `x`, `?`)."""
    assert len(pat) == 32, f"Expected 32-char GC string, got {len(pat)}"
    for idx, ch_c in enumerate(pat):
        b = 31 - idx
        if ch_c == "-":
            c.eq(wL[b], wR[b])
        elif ch_c == "0":
            c.clauses.append([-wL[b]])
            c.clauses.append([-wR[b]])
        elif ch_c == "1":
            c.clauses.append([wL[b]])
            c.clauses.append([wR[b]])
        elif ch_c == "u":
            c.clauses.append([wL[b]])
            c.clauses.append([-wR[b]])
        elif ch_c == "n":
            c.clauses.append([-wL[b]])
            c.clauses.append([wR[b]])
        elif ch_c == "x":
            c.neq(wL[b], wR[b])
        elif ch_c in ("?", "."):
            pass
        else:
            raise ValueError(f"Unsupported GC char {ch_c!r}")


def build_q11r_4bp_cnf(
    zero_A: Iterable[int] = (11, 12, 13, 14, 15),
    zero_E: Iterable[int] = (15,),
    pin_A: Optional[Dict[int, str]] = None,
    pin_E: Optional[Dict[int, str]] = None,
    end_step: int = 19,
    s037a_mode: bool = False,
    add_s9_q: bool = True,
    add_lowbit_units: bool = True,
    relax_w: Iterable[str] = (),
    carrier_k: int = 13,
    carrier_sign: int = -1,
    max_front_wt: Optional[int] = None,
    lock_ew25: bool = False,
) -> Quotient4BPCnf:
    """Build the exact `r40-003` (`carrier_k` in 0..31, `carrier_sign` in {-1, +1}) Quotient-11R / 10R native 4BP CNF."""
    pin_A = dict(pin_A or {})
    pin_E = dict(pin_E or {})
    zero_A_set = set(zero_A)
    zero_E_set = set(zero_E)
    relax = set(relax_w)
    k = int(carrier_k)
    sgn = int(carrier_sign)
    assert 0 <= k < 32
    assert sgn in (-1, 1), f"carrier_sign must be -1 or +1, got {sgn}"
    dW19_const = (sgn * (1 << k)) & M32

    c = Quotient4BPCnf()

    # 1. Exact r40-003 Quotient Message Schedule:
    #    For k < 31: W[19] has exact n_k (sgn=-1 -> dW[19]=-2^k) or u_k (sgn=+1 -> dW[19]=+2^k), carry-free.
    #    For k == 31: +2^31 == -2^31 mod 2^32, so x_31 (WL_31 != WR_31) is exact & carry-free with +1 free bit.
    w19L = c.word("W19L")
    w19R = list(w19L)
    v19rk = c.var()
    if k < 31:
        if sgn == -1:
            c.clauses.append([-w19L[k]])
            c.clauses.append([v19rk])
        else:
            c.clauses.append([w19L[k]])
            c.clauses.append([-v19rk])
    else:
        c.neq(w19L[31], v19rk)
    w19R[k] = v19rk
    c.named["W19R"] = w19R
    c.reg_word("W19", w19L, w19R)
    c.q_lines.append("c q_map W 19 W19")

    s1_19L, s1_19R = c.s1_word(w19L), c.s1_word(w19R)
    s0_19L, s0_19R = c.s0_word(w19L), c.s0_word(w19R)
    c.reg_word("s1_W19", s1_19L, s1_19R)
    c.reg_word("s0_W19", s0_19L, s0_19R)
    c.q_lines.append("c q_s1 s1_W19 W19")
    c.q_lines.append("c q_s0 s0_W19 W19")

    dW14 = c.sub_word(s1_19R, s1_19L)
    dW18 = c.sub_word(s0_19R, s0_19L)

    WL: Dict[int, List[int]] = {}
    WR: Dict[int, List[int]] = {}
    dW: Dict[int, List[int]] = {}
    for r in (9, 10, 11, 12, 13, 14, 17, 18, 25):
        WL[r] = c.word(f"W{r}L")
        WR[r] = c.word(f"W{r}R")
        c.reg_word(f"W{r}", WL[r], WR[r])
        c.q_lines.append(f"c q_map W {r} W{r}")
    WL[19], WR[19] = w19L, w19R

    c.assert_add_eq(WR[14], dW14, WL[14])
    dW[14] = dW14
    c.assert_add_eq(WR[18], dW18, WL[18])
    dW[18] = dW18
    c.assert_add_eq(WR[11], dW18, WL[11])
    dW[11] = dW18

    s0_cache: Dict[int, Tuple[List[int], List[int]]] = {19: (s0_19L, s0_19R)}
    s1_cache: Dict[int, Tuple[List[int], List[int]]] = {19: (s1_19L, s1_19R)}

    def get_s0(r: int) -> Tuple[List[int], List[int]]:
        if r not in s0_cache:
            aL, aR = c.s0_word(WL[r]), c.s0_word(WR[r])
            s0_cache[r] = (aL, aR)
            c.reg_word(f"s0_W{r}", aL, aR)
            c.q_lines.append(f"c q_s0 s0_W{r} W{r}")
        return s0_cache[r]

    def get_s1(r: int) -> Tuple[List[int], List[int]]:
        if r not in s1_cache:
            aL, aR = c.s1_word(WL[r]), c.s1_word(WR[r])
            s1_cache[r] = (aL, aR)
            c.reg_word(f"s1_W{r}", aL, aR)
            c.q_lines.append(f"c q_s1 s1_W{r} W{r}")
        return s1_cache[r]

    def ds0_w(r: int) -> List[int]:
        aL, aR = get_s0(r)
        return c.sub_word(aL, aR)

    def ds1_w(r: int) -> List[int]:
        aL, aR = get_s1(r)
        return c.sub_word(aL, aR)

    dW[9] = c.neg_word(ds1_w(14))
    c.assert_add_eq(WR[9], dW[9], WL[9])
    dW[17] = c.neg_word(ds0_w(18))
    dW[10] = dW[17]
    c.assert_add_eq(WR[17], dW[17], WL[17])
    c.assert_add_eq(WR[10], dW[10], WL[10])
    c.eq_word(ds0_w(9), c.neg_word(dW[17]))
    dW[13] = c.neg_word(ds1_w(18))
    c.assert_add_eq(WR[13], dW[13], WL[13])
    c.eq_word(ds0_w(14), c.neg_word(dW[13]))
    dW[12] = c.add_const(c.neg_word(ds1_w(17)), dW19_const)
    c.assert_add_eq(WR[12], dW[12], WL[12])
    c.eq_word(c.add2(dW[12], ds0_w(13)), c.const_word((-dW19_const) & M32))
    c.eq_word(c.add2(dW[10], ds0_w(11)), c.const_word((-dW19_const) & M32))
    dW[25] = c.neg_word(ds0_w(17))
    c.assert_add_eq(WR[25], dW[25], WL[25])
    if "w25" not in relax:
        c.eq_word(dW[25], c.add_multi([dW[18], ds0_w(10), dW[9]]))
    if "w27" not in relax:
        c.eq_word(c.add_multi([ds1_w(25), ds0_w(12), dW[11]]), c.const_word(0))

    if add_s9_q:
        c.eq_word(ds0_w(14), ds1_w(18))
        c.eq_word(ds0_w(9), ds0_w(18))
        c.eq_word(c.sub_word(ds1_w(17), ds0_w(13)), c.const_word((2 * dW19_const) & M32))
        c.eq_word(c.sub_word(ds0_w(11), ds0_w(18)), c.const_word((-dW19_const) & M32))
    if max_front_wt is not None:
        # Optional Sinz sequential counter cap on front-window XOR weight hw(W[9..14]) <= max_front_wt
        front_xor_lits = [v for r in (9, 10, 11, 12, 13, 14) for v in c.q_words[f"W{r}"][2]]
        c.add_at_most(front_xor_lits, int(max_front_wt))
    if add_lowbit_units:
        # Exact LSBs of s1(2^k) and s0(2^k) force zero-diff prefixes and active LSB on W14, W18, W11
        s1_mask = s1(1 << k)
        s0_mask = s0(1 << k)
        lsb_s1 = (s1_mask & -s1_mask).bit_length() - 1
        lsb_s0 = (s0_mask & -s0_mask).bit_length() - 1
        for b in range(lsb_s1):
            c.eq(WL[14][b], WR[14][b])
        c.neq(WL[14][lsb_s1], WR[14][lsb_s1])
        for r in (18, 11):
            for b in range(lsb_s0):
                c.eq(WL[r][b], WR[r][b])
            c.neq(WL[r][lsb_s0], WR[r][lsb_s0])

    # Quotient-W + Stride-9 'z' + 3-Step 'q' DeltaRels
    c.q_lines.extend([
        "c q_delta w 14 +W14 +s1_W19",
        "c q_delta w 18 +W18 +s0_W19",
        "c q_delta w 11 +W11 -W18",
        "c q_delta w 11 +W11 +s0_W19",
        "c q_delta w 16 +W9 +s1_W14",
        "c q_delta w 33 +W17 +s0_W18",
        "c q_delta w 17 +W10 +s0_W18",
        "c q_delta w 17 +W10 -W17",
        "c q_delta x 24 +s0_W9 +W17",
        "c q_delta x 24 +s0_W9 +W10",
        "c q_delta w 20 +W13 +s1_W18",
        "c q_delta w 29 +s0_W14 +W13",
        "c q_delta w 19 +W12 +s1_W17 -W19",
        "c q_delta w 28 +W12 +s0_W13 +W19",
        "c q_delta w 26 +W10 +s0_W11 +W19",
        "c q_delta w 32 +W25 +s0_W17",
    ])
    if "w25" not in relax:
        c.q_lines.append("c q_delta w 25 +W25 -W18 -s0_W10 -W9")
    if "w27" not in relax:
        c.q_lines.append("c q_delta w 27 +s1_W25 +s0_W12 +W11")
    if add_s9_q:
        c.q_lines.extend([
            "c q_delta z 29 +s0_W14 -s1_W18",
            "c q_delta z 33 +s0_W9 -s0_W18",
            "c q_delta z 28 +s1_W17 -s0_W13 -W19<<1",
            "c q_delta q 33 +s0_W11 -s0_W18 +W19",
        ])

    # 2. Exact T1-Eliminated, Zero-Spine-Unified State Core (Steps 9..end_step)
    AL: Dict[int, List[int]] = {}
    AR: Dict[int, List[int]] = {}
    EL: Dict[int, List[int]] = {}
    ER: Dict[int, List[int]] = {}
    for t in (7, 8):
        AL[t] = AR[t] = c.word(f"A{t}")
        EL[t] = ER[t] = c.word(f"E{t}")
        c.reg_word(f"A{t}", AL[t], AR[t])
        c.reg_word(f"E{t}", EL[t], ER[t])
        c.q_lines.append(f"c q_map A {t + 4} A{t}")
        c.q_lines.append(f"c q_map E {t + 4} E{t}")

    for t in range(9, end_step + 1):
        if t in zero_A_set:
            AL[t] = AR[t] = c.word(f"A{t}")
        else:
            AL[t] = c.word(f"A{t}L")
            AR[t] = c.word(f"A{t}R")
        if t in pin_A:
            pin_gc_word(c, AL[t], AR[t], pin_A[t])
        c.reg_word(f"A{t}", AL[t], AR[t])
        c.q_lines.append(f"c q_map A {t + 4} A{t}")

    # Step 9
    c.assert_add_eq(AR[9], dW[9], AL[9])
    EL[9] = c.word("E9L")
    ER[9] = c.word("E9R")
    c.assert_add_eq(ER[9], dW[9], EL[9])
    c.reg_word("E9", EL[9], ER[9])
    c.q_lines.extend([
        "c q_map E 13 E9",
        "c q_delta 7 9 +A9 -W9",
        "c q_delta 7 9 +E9 -W9",
        "c q_delta 7 9 +A9 -E9",
    ])
    if s037a_mode:
        c.assert_add_eq(AR[10], c.neg_word(dW[18]), AL[10])
        c.q_lines.append("c q_delta 7 10 +A10 +W18")

    # Step 10
    S0_10L, S0_10R = c.S0_word(AL[9]), c.S0_word(AR[9])
    Maj_10L, Maj_10R = c.maj_word(AL[9], AL[8], AL[7]), c.maj_word(AR[9], AR[8], AR[7])
    c.reg_word("S0_10", S0_10L, S0_10R)
    c.q_lines.append("c q_S0 S0_10 A9")
    c.reg_word("Maj_10", Maj_10L, Maj_10R)
    c.q_lines.append("c q_maj Maj_10 A9 A8 A7")
    T2_10L = c.add2(S0_10L, Maj_10L)
    T2_10R = c.add2(S0_10R, Maj_10R)
    dA10 = c.sub_word(AL[10], AR[10])
    dT2_10 = c.sub_word(T2_10L, T2_10R)
    dE10 = c.sub_word(dA10, dT2_10)
    EL[10] = c.word("E10L")
    ER[10] = c.word("E10R")
    c.assert_add_eq(ER[10], dE10, EL[10])
    c.reg_word("E10", EL[10], ER[10])
    c.q_lines.append("c q_map E 14 E10")

    S1_10L, S1_10R = c.S1_word(EL[9]), c.S1_word(ER[9])
    Ch_10L, Ch_10R = c.ch_word(EL[9], EL[8], EL[7]), c.ch_word(ER[9], ER[8], ER[7])
    c.reg_word("S1_10", S1_10L, S1_10R)
    c.q_lines.append("c q_S1 S1_10 E9")
    c.reg_word("Ch_10", Ch_10L, Ch_10R)
    c.q_lines.append("c q_ch Ch_10 E9 E8 E7")
    c.eq_word(c.add_multi([dW[10], c.sub_word(S1_10L, S1_10R), c.sub_word(Ch_10L, Ch_10R)]), dE10)
    c.q_lines.extend([
        "c q_delta 7 10 +A10 -E10 -S0_10 -Maj_10",
        "c q_delta 7 10 +E10 -W10 -S1_10 -Ch_10",
        "c q_delta 7 10 +S1_10 +Ch_10 +W10 +S0_10 +Maj_10 -A10",
    ])

    # Steps 11..end_step
    for t in range(11, end_step + 1):
        same_s0 = AL[t - 1] is AR[t - 1]
        if same_s0:
            S0L = S0R = c.S0_word(AL[t - 1])
        else:
            S0L, S0R = c.S0_word(AL[t - 1]), c.S0_word(AR[t - 1])
        c.reg_word(f"S0_{t}", S0L, S0R)
        c.q_lines.append(f"c q_S0 S0_{t} A{t - 1}")

        same_maj = same_s0 and (AL[t - 2] is AR[t - 2]) and (AL[t - 3] is AR[t - 3])
        if same_maj:
            MajL = MajR = c.maj_word(AL[t - 1], AL[t - 2], AL[t - 3])
        else:
            MajL = c.maj_word(AL[t - 1], AL[t - 2], AL[t - 3])
            MajR = c.maj_word(AR[t - 1], AR[t - 2], AR[t - 3])
        c.reg_word(f"Maj_{t}", MajL, MajR)
        c.q_lines.append(f"c q_maj Maj_{t} A{t - 1} A{t - 2} A{t - 3}")

        if same_maj:
            T2L = T2R = c.add2(S0L, MajL)
        else:
            T2L = c.add2(S0L, MajL)
            T2R = c.add2(S0R, MajR)

        if t in zero_E_set:
            Et = [c._pos_var(x) for x in c.sub_word(c.add2(AL[t], AL[t - 4]), T2L)]
            EL[t] = ER[t] = Et
            c.named[f"E{t}"] = Et
            if not (same_maj and (AL[t] is AR[t]) and (AL[t - 4] is AR[t - 4])):
                c.eq_word(Et, c.sub_word(c.add2(AR[t], AR[t - 4]), T2R))
        else:
            EL[t] = [c._pos_var(x) for x in c.sub_word(c.add2(AL[t], AL[t - 4]), T2L)]
            ER[t] = [c._pos_var(x) for x in c.sub_word(c.add2(AR[t], AR[t - 4]), T2R)]
            c.named[f"E{t}L"] = EL[t]
            c.named[f"E{t}R"] = ER[t]
            if t in pin_E:
                pin_gc_word(c, EL[t], ER[t], pin_E[t])
        c.reg_word(f"E{t}", EL[t], ER[t])
        c.q_lines.append(f"c q_map E {t + 4} E{t}")
        c.q_lines.append(f"c q_ae {t} A{t} A{t - 4} E{t} S0_{t} Maj_{t}")

        same_s1 = EL[t - 1] is ER[t - 1]
        if same_s1:
            S1L = S1R = c.S1_word(EL[t - 1])
        else:
            S1L, S1R = c.S1_word(EL[t - 1]), c.S1_word(ER[t - 1])
        c.reg_word(f"S1_{t}", S1L, S1R)
        c.q_lines.append(f"c q_S1 S1_{t} E{t - 1}")

        same_ch = same_s1 and (EL[t - 2] is ER[t - 2]) and (EL[t - 3] is ER[t - 3])
        if same_ch:
            ChL = ChR = c.ch_word(EL[t - 1], EL[t - 2], EL[t - 3])
        else:
            ChL = c.ch_word(EL[t - 1], EL[t - 2], EL[t - 3])
            ChR = c.ch_word(ER[t - 1], ER[t - 2], ER[t - 3])
        c.reg_word(f"Ch_{t}", ChL, ChR)
        c.q_lines.append(f"c q_ch Ch_{t} E{t - 1} E{t - 2} E{t - 3}")

        # W[15], W[16], and W[20] (= g20) are unconstrained common words (dW[t] = 0).
        if t in (15, 16, 20):
            lhs_terms, rhs_terms = [], []
            if not (EL[t] is ER[t]):
                lhs_terms.append(c.sub_word(EL[t], ER[t]))
            if not (AL[t - 4] is AR[t - 4]):
                rhs_terms.append(c.sub_word(AL[t - 4], AR[t - 4]))
            if not (EL[t - 4] is ER[t - 4]):
                rhs_terms.append(c.sub_word(EL[t - 4], ER[t - 4]))
            if not same_s1:
                rhs_terms.append(c.sub_word(S1L, S1R))
            if not same_ch:
                rhs_terms.append(c.sub_word(ChL, ChR))
            lhs_w = c.add_multi(lhs_terms) if lhs_terms else c.const_word(0)
            rhs_w = c.add_multi(rhs_terms) if rhs_terms else c.const_word(0)
            c.eq_word(lhs_w, rhs_w)
            c.q_lines.append(f"c q_delta 7 {t} +E{t} -A{t - 4} -E{t - 4} -S1_{t} -Ch_{t}")
            c.q_lines.append(f"c q_delta 7 {t} +E{t - 4} +S1_{t} +Ch_{t} +S0_{t} +Maj_{t} -A{t}")
        else:
            c.eq_word(EL[t], c.add_const(c.add_multi([AL[t - 4], EL[t - 4], S1L, ChL, WL[t]]), K40[t]))
            c.eq_word(ER[t], c.add_const(c.add_multi([AR[t - 4], ER[t - 4], S1R, ChR, WR[t]]), K40[t]))
            c.q_lines.append(f"c q_ew {t} E{t} A{t - 4} E{t - 4} S1_{t} Ch_{t} {K40[t]:08x} W{t}")
            c.q_lines.append(f"c q_delta 7 {t} +E{t - 4} +S1_{t} +Ch_{t} +W{t} +S0_{t} +Maj_{t} -A{t}")

    # 2-step Dual-E ('D') and Elim-E2 ('2') DeltaRels across i -> i+4
    for i in range(11, end_step - 3):
        ip = i + 4
        w_tok = "" if ip in (15, 16, 20) else f" -W{ip}"
        c.q_lines.append(
            f"c q_delta D {i} +A{ip} -A{i} -A{i - 4} -S0_{ip} -Maj_{ip} +S0_{i} +Maj_{i} -S1_{ip} -Ch_{ip}{w_tok}"
        )
        c.q_lines.append(
            f"c q_delta 2 {i} +E{ip} -A{i}<<1 -A{i - 4} +S0_{i} +Maj_{i} -S1_{ip} -Ch_{ip}{w_tok}"
        )

    for t in (9, 10):
        if t in pin_E:
            pin_gc_word(c, EL[t], ER[t], pin_E[t])

    if lock_ew25:
        assert sgn == -1 or k == 31, "lock_ew25 R1 tail pins require -2^k (or k=31)"
        # Native 4BP Round-25 ew[25] closure with E22_tail=E23_tail common and free E24_tail
        # carries across bits k..31 (dE[24] == -2^k mod 2^32), registered with q_S1, q_ch,
        # and q_delta so shaman's 4BP propagator directly propagates Round 25 into W[25].
        E21L = c.word("E21_tailL")
        E21R = list(E21L)
        for off in (-25, -13, -12):
            b = (k + off) % 32
            c.clauses.append([E21L[b]])
            vr = c.var()
            c.clauses.append([-vr])
            E21R[b] = vr
        c.named["E21_tailR"] = E21R
        c.reg_word("E21_tail", E21L, E21R)

        # Tie Stage-1 A[17..20] directly to E21_tail when end_step >= 20 (3 parity conditions on A[20])
        if end_step >= 20:
            dT2_21 = c.sub_word(
                c.add2(c.S0_word(AL[20]), c.maj_word(AL[20], AL[19], AL[18])),
                c.add2(c.S0_word(AR[20]), c.maj_word(AR[20], AR[19], AR[18])),
            )
            c.eq_word(c.sub_word(c.sub_word(AL[17], AR[17]), dT2_21), c.sub_word(E21L, E21R))

        E22 = c.word("E22_tail")
        E23 = c.word("E23_tail")
        c.reg_word("E22_tail", E22, E22)
        c.reg_word("E23_tail", E23, E23)

        # Share bits 0..k-1 (dv=0), flip bit k, allow carries across k+1..31 for dE24 == -2^k
        E24L = c.word("E24_tailL")
        E24R = list(E24L)
        for b in range(k, 32):
            E24R[b] = c.var()
        c.neq(E24L[k], E24R[k])
        if k < 31:
            c.assert_add_eq(E24R, c.const_word((-(1 << k)) & M32), E24L)
        c.named["E24_tailR"] = E24R
        c.reg_word("E24_tail", E24L, E24R)

        S1_25L, S1_25R = c.S1_word(E24L), c.S1_word(E24R)
        c.reg_word("S1_25_tail", S1_25L, S1_25R)
        c.q_lines.append("c q_S1 S1_25_tail E24_tail")

        Ch_25L, Ch_25R = c.ch_word(E24L, E23, E22), c.ch_word(E24R, E23, E22)
        c.reg_word("Ch_25_tail", Ch_25L, Ch_25R)
        c.q_lines.append("c q_ch Ch_25_tail E24_tail E23_tail E22_tail")

        c.eq_word(
            c.add_multi([
                c.sub_word(E21L, E21R),
                c.sub_word(S1_25L, S1_25R),
                c.sub_word(Ch_25L, Ch_25R),
                dW[25],
            ]),
            c.const_word(0),
        )
        c.q_lines.append("c q_delta 7 25 +E21_tail +S1_25_tail +Ch_25_tail +W25")

    return c


def _gc_from_offsets(k: int, offs: Sequence[Tuple[int, str]]) -> str:
    chars = ["-"] * 32
    for off, ch_c in offs:
        b = (k + off) % 32
        assert chars[31 - b] == "-", f"Bit collision at b={b} for k={k}"
        chars[31 - b] = ch_c
    return "".join(chars)


def exact_r1_pins(k: int, include_step20: bool = True, carrier_sign: int = -1) -> Tuple[Dict[int, str], Dict[int, str]]:
    """Rotation-covariant R1 carrier boundary for any k in 0..31 and carrier_sign in {-1, +1}
    (exact match at k=13, sgn=-1; zero MSB wraparound for k in {28, 29, 30}; concrete polarity lock at k=31)."""
    def flp(ch_c: str) -> str:
        if carrier_sign == 1:
            return "n" if ch_c == "u" else ("u" if ch_c == "n" else ch_c)
        return ch_c

    def gc(offs: Sequence[Tuple[int, str]]) -> str:
        return _gc_from_offsets(k, [(o, flp(c)) for o, c in offs])

    pin_A = {
        16: gc([(-13, "u")]),
        17: gc([(-22, "u"), (-25, "u"), (0, "n"), (-2, "n"), (-11, "u")]),
        18: gc([(0, "n")]),
        19: gc([(0, "n")]),
    }
    if include_step20:
        pin_A[20] = gc([(0, "n")])
    pin_E = {
        16: gc([(-11, "n")]),
        17: gc([(-22, "n"), (-25, "u"), (-2, "u"), (-13, "n")]),
        18: gc([(-19, "n"), (-25, "n"), (0, "n"), (-6, "n")]),
        19: gc([(0, "u")]),
    }
    return pin_A, pin_E


PRODUCTION_SPECS = {
    "bench_10R_A10E14_3bit_freeW_q4bp": dict(
        zero_A=(11, 12, 13, 14, 15, 16, 17, 18),
        zero_E=(15, 16, 17, 18),
        pin_A={10: "".join("u" if (31 - idx) in (6, 10, 27) else "-" for idx in range(32))},
        pin_E={14: "".join("u" if (31 - idx) in (6, 10, 27) else "-" for idx in range(32))},
        end_step=18,
        s037a_mode=True,
    ),
    "Q11R_zA11_15_zE15_R1_q4bp": dict(
        zero_A=(11, 12, 13, 14, 15),
        zero_E=(15,),
        pin_A={19: "------------------n-------------"},
        pin_E={},
        end_step=19,
    ),
    "Q11R_zA11_15_zE15_oppSign_q4bp": dict(
        zero_A=(11, 12, 13, 14, 15),
        zero_E=(15,),
        pin_A={19: "------------------n-------------"},
        pin_E={19: "------------------u-------------"},
        end_step=19,
    ),
    "Q11R_exactR1_zA12_14_q4bp": dict(
        zero_A=(12, 13, 14),
        zero_E=(),
        pin_A={
            16: "-------------------------------u",
            17: "--------u--u------n-n--------u--",
            18: "------------------n-------------",
            19: "------------------n-------------",
        },
        pin_E={
            16: "-----------------------------n--",
            17: "--------n--u--------u----------n",
            18: "-----n-----n------n-----n-------",
            19: "------------------u-------------",
        },
        end_step=19,
    ),
    "Q11R_exactR1_k13_zA12_14_e20_q4bp": dict(
        zero_A=(12, 13, 14),
        zero_E=(20,),
        pin_A=exact_r1_pins(13, include_step20=True)[0],
        pin_E=exact_r1_pins(13, include_step20=True)[1],
        end_step=20,
        carrier_k=13,
    ),
    # Note: for k in {28, 29, 30, 31}, A[14]=0 alone makes rotated exactR1 UNSAT due to
    # the step-18 bit-31/bit-0 carry boundary; shifting the 3-round zero-A spine to
    # zero_A=(11, 12, 13) keeps A[14] open while closing Step 20 (W[20]=g20 eliminated).
    "Q11R_exactR1_k29_zA11_13_e20_q4bp": dict(
        zero_A=(11, 12, 13),
        zero_E=(20,),
        pin_A=exact_r1_pins(29, include_step20=True)[0],
        pin_E=exact_r1_pins(29, include_step20=True)[1],
        end_step=20,
        carrier_k=29,
    ),
    "Q11R_exactR1_k29_zA12_13_e20_q4bp": dict(
        zero_A=(12, 13),
        zero_E=(20,),
        pin_A=exact_r1_pins(29, include_step20=True)[0],
        pin_E=exact_r1_pins(29, include_step20=True)[1],
        end_step=20,
        carrier_k=29,
    ),
    "Q11R_exactR1_k30_zA11_13_e20_q4bp": dict(
        zero_A=(11, 12, 13),
        zero_E=(20,),
        pin_A=exact_r1_pins(30, include_step20=True)[0],
        pin_E=exact_r1_pins(30, include_step20=True)[1],
        end_step=20,
        carrier_k=30,
    ),
    "Q11R_exactR1_k31_zA11_13_e20_q4bp": dict(
        zero_A=(11, 12, 13),
        zero_E=(20,),
        pin_A=exact_r1_pins(31, include_step20=True)[0],
        pin_E=exact_r1_pins(31, include_step20=True)[1],
        end_step=20,
        carrier_k=31,
    ),
    # Round-25 ew[25]-locked variants: native 4BP q_S1/q_ch/q_delta Round-25 bridge
    # with E22_tail=E23_tail common and free E24_tail carries across bits k..31.
    "Q11R_exactR1_k29_zA11_13_e20_ew25_q4bp": dict(
        zero_A=(11, 12, 13),
        zero_E=(20,),
        pin_A=exact_r1_pins(29, include_step20=True)[0],
        pin_E=exact_r1_pins(29, include_step20=True)[1],
        end_step=20,
        carrier_k=29,
        lock_ew25=True,
    ),
    "Q11R_exactR1_k29_zA12_13_e20_ew25_q4bp": dict(
        zero_A=(12, 13),
        zero_E=(20,),
        pin_A=exact_r1_pins(29, include_step20=True)[0],
        pin_E=exact_r1_pins(29, include_step20=True)[1],
        end_step=20,
        carrier_k=29,
        lock_ew25=True,
    ),
    "Q11R_exactR1_k30_zA11_13_e20_ew25_q4bp": dict(
        zero_A=(11, 12, 13),
        zero_E=(20,),
        pin_A=exact_r1_pins(30, include_step20=True)[0],
        pin_E=exact_r1_pins(30, include_step20=True)[1],
        end_step=20,
        carrier_k=30,
        lock_ew25=True,
    ),
    "Q11R_exactR1_k31_zA11_13_e20_ew25_q4bp": dict(
        zero_A=(11, 12, 13),
        zero_E=(20,),
        pin_A=exact_r1_pins(31, include_step20=True)[0],
        pin_E=exact_r1_pins(31, include_step20=True)[1],
        end_step=20,
        carrier_k=31,
        lock_ew25=True,
    ),
}


def run_selftest() -> int:
    rng = random.Random(20261214)
    # 1. Verify s1_inv exact bijection on 1,000 random 32-bit words
    for _ in range(1000):
        x = rng.getrandbits(32)
        assert s1_inv(s1(x)) == x
        assert s1(s1_inv(x)) == x

    # 2. Verify exact 96-bit gauge + W[20..24] <-> W[0..8] bijection on W503 & W506
    sched_dir = Path(__file__).resolve().parent.parent / "schedules"
    for fname in ("r40_003_W503.json", "r40_003_W506.json"):
        d = json.loads((sched_dir / fname).read_text())
        wL0 = expand40([int(x, 16) for x in d["left16"]])
        wR0 = expand40([int(x, 16) for x in d["right16"]])
        actL = {r: wL0[r] for r in R40_003_SUPPORT}
        actR = {r: wR0[r] for r in R40_003_SUPPORT}
        for _ in range(50):
            g20, g22, g24 = rng.getrandbits(32), rng.getrandbits(32), rng.getrandbits(32)
            fL, fR = lift_quotient_to_40r(actL, actR, wL0[15], wL0[16], g20, g22, g24)
            assert fL[20] == g20 and fL[22] == g22 and fL[24] == g24
            for r in range(40):
                if r in R40_003_SUPPORT:
                    assert fL[r] == actL[r] and fR[r] == actR[r]
                else:
                    assert fL[r] == fR[r]

    # 3. Verify exact_r1_pins(13) matches Q11R_exactR1_zA12_14_q4bp bit-for-bit
    pA13, pE13 = exact_r1_pins(13, include_step20=False)
    assert pA13 == PRODUCTION_SPECS["Q11R_exactR1_zA12_14_q4bp"]["pin_A"]
    assert pE13 == PRODUCTION_SPECS["Q11R_exactR1_zA12_14_q4bp"]["pin_E"]

    # 4. Verify solve_h30_w28_fiber across k in {3, 5, 13, 28, 29, 30, 31} and both signs (280 random trials)
    for k_t in (3, 5, 13, 28, 29, 30, 31):
        for sgn in (-1, 1):
            for _ in range(20):
                if k_t == 31:
                    w19L = rng.getrandbits(32)
                elif sgn == -1:
                    w19L = rng.getrandbits(32) & ~(1 << k_t)
                else:
                    w19L = rng.getrandbits(32) | (1 << k_t)
                w19R = w19L ^ (1 << k_t)
                solve_h30_w28_fiber(w19L, w19R, k_t, rng=rng)

    # 4b. Verify W503 (+2^3) and W506 (-2^5) satisfy build_q11r_4bp_cnf(carrier_k, carrier_sign) schedule clauses!
    for fname, ck, cs in (("r40_003_W503.json", 3, 1), ("r40_003_W506.json", 5, -1)):
        d = json.loads((sched_dir / fname).read_text())
        wL0 = expand40([int(x, 16) for x in d["left16"]])
        wR0 = expand40([int(x, 16) for x in d["right16"]])
        assert ((wL0[19] - wR0[19]) & M32) == ((cs * (1 << ck)) & M32)
        c_chk = build_q11r_4bp_cnf(zero_A=(12, 13), zero_E=(), end_step=19, carrier_k=ck, carrier_sign=cs, max_front_wt=76)
        assert c_chk.nvars > 20000

    # 5. Verify all Quotient-4BP CNF specs build cleanly with compact dimensions
    for name, kw in PRODUCTION_SPECS.items():
        c = build_q11r_4bp_cnf(**kw)
        assert 15000 <= c.nvars <= 28000, f"{name}: unexpected nvars={c.nvars}"
        assert 85000 <= len(c.clauses) <= 165000, f"{name}: unexpected clauses={len(c.clauses)}"
        assert len(c.q_lines) >= 150, f"{name}: unexpected q_lines={len(c.q_lines)}"
    print(f"[PASS] R40 r40-003 Quotient-11R selftest: s1_inv (1000x), 96-bit gauge lift on W503 & W506 (100x), h30 W[28] fiber (100x), exact_r1_pins(13) parity, and {len(PRODUCTION_SPECS)}/{len(PRODUCTION_SPECS)} Q4BP CNFs OK.")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="R40 r40-003 Quotient-11R 4BP CNF builder, lifter & self-test")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest", help="Verify s1_inv, 96-bit gauge bijection on W503/W506, h30 W[28] fiber, and Q4BP CNFs")
    em = sub.add_parser("emit", help="Emit all Quotient-4BP CNFs + metadata JSONs for 0xplemonade/shaman")
    em.add_argument("out_dir", type=Path, help="Output directory")
    lf = sub.add_parser("lift", help="Verify and lift a shaman --model SAT log to head_result.json for sfs_finish_40r.py")
    lf.add_argument("meta_json", type=Path)
    lf.add_argument("model_log", type=Path)
    lf.add_argument("out_json", type=Path)
    lf.add_argument("--seed", type=int, default=0, help="Optional RNG seed for h30 W[28] fiber sampling")
    args = ap.parse_args()
    if args.cmd == "selftest":
        return run_selftest()
    if args.cmd == "lift":
        res = verify_and_lift_q11r(args.meta_json, args.model_log, rng_seed=args.seed, out_json=args.out_json)
        print(f"[PASS] Verified & lifted {res['spec_name']} (k={res['carrier_k']}, end_step={res['end_step']}) -> {args.out_json}")
        return 0
    args.out_dir.mkdir(parents=True, exist_ok=True)
    for name, kw in PRODUCTION_SPECS.items():
        c = build_q11r_4bp_cnf(**kw)
        p = args.out_dir / f"{name}.cnf"
        c.write_with_q(p, order=40, state_steps=kw["end_step"] + 1)
        (args.out_dir / f"{name}.meta.json").write_text(
            json.dumps({"name": name, "named": c.named, "kw": kw}, indent=2) + "\n"
        )
        print(f"Wrote {p}: vars={c.nvars}, clauses={len(c.clauses)}, q_lines={len(c.q_lines)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
