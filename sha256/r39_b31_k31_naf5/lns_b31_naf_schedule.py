#!/usr/bin/env python3
"""Zero-Cliff Signed-NAF + GF(2) Large-Neighborhood-Search (LNS) Engine for R=39 b=31 (`K_31-NAF5`).

Why LNS inside the concrete `9/9` (`dS_7 == 0`) manifold?
  Cold-starting CDCL on `Steps 8..17` must simultaneously cross the 4-round feedback identity
  `Bridge(10 <-> 14)`:
      dCh(E13, E12, E11) - dMaj(A9, A8, E11 + C_7) == dE14 - dS1(E13) + dS0(A9) (mod 2^32).
  In contrast, our concrete `9/9` `CORE_31-NAF5` partial witnesses already lie *inside* the
  satisfying manifold of all three cross-lane bridges (`9<->13`, `10<->14`, `11<->15`).
  Unpinning 14..24-bit column windows or round slices while minimizing the zero-cliff unified
  signed-digit NAF + GF(2) schedule objective:

      Cost = NAF(dW19) + w12_zc3 + xm9_gf2 + NAF(dW18)

  (with `xW16 == M9`, Row 31 `dW31 == 0`, and Row 32 `dW32 == 0` hard-locked!) avoids 2's-complement
  sign-extension cliffs (`0xf4000000 = -2^28` has NAF cost 1, not 5 XOR bits) and drove total
  39-round schedule defects down from `31` to `7` (`core31_naf5_pairA_unaf07_xm9_hw118.json`,
  with all `21/21` GF(2) & zero-carry parities at `0`!) in sub-2-second hops on laptop CPU.

Every emitted LNS sub-CNF carries full native `0xplemonade/shaman` Quotient-4BP (`c quotient_model 1`)
metadata, so `--solver shaman`, `--solver kissat`, and `--solver cadical` all work out of the box!

Usage:
  python3 sha256/r39_b31_k31_naf5/lns_b31_naf_schedule.py selftest
  python3 sha256/r39_b31_k31_naf5/lns_b31_naf_schedule.py run --solver kissat --threads 8 --seconds 300 --out-dir ./b31_lns_out
"""
from __future__ import annotations

import argparse
import json
import random
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from build_r39_b31_naf5_q4bp import (  # noqa: E402
    D19,
    DA15_NAF5,
    DA16_NAF5,
    DE15_NAF5,
    DE16_NAF5,
    DE17_NAF5,
    DW9_PAIRA,
    FastQuotient4BPCnf,
    H,
    K256,
    M,
    M12,
    M9,
    S0,
    S1,
    XE15_NAF5,
    XE16_NAF5,
    XE17_NAF5,
    XM,
    Z,
    _eval_cnf_under_inputs,
    alias_dx,
    alias_x,
    ch,
    maj,
    s0,
    s1,
    validate_q4bp_metadata,
    verify_full39_b31_core,
)


def naf_digits_mod32(x: int) -> Tuple[int, int, int]:
    """Return `(weight, pos_mask, neg_mask)` minimizing `hw(P) + hw(N)` with `(P - N) == x (mod 2^32)`."""
    x &= M
    best_w = 99
    best_p = 0
    best_n = 0
    for val in (x, x - (1 << 32)):
        sign = 1 if val >= 0 else -1
        v = abs(val)
        digits: List[int] = []
        while v > 0:
            if v & 1:
                d = 2 - (v & 3)
                digits.append(d * sign)
                v = (v - d) >> 1
            else:
                digits.append(0)
                v >>= 1
        if len(digits) <= 33:
            pm = 0
            nm = 0
            for i, d in enumerate(digits[:32]):
                if d > 0:
                    pm |= 1 << i
                elif d < 0:
                    nm |= 1 << i
            assert ((pm - nm) & M) == x
            w = (pm | nm).bit_count()
            if w < best_w:
                best_w, best_p, best_n = w, pm, nm
    return best_w, best_p, best_n


def load_witness_json(path: Path) -> Tuple[Dict[int, int], Dict[int, int], Dict[int, int], Dict[int, int]]:
    d = json.loads(path.read_text())
    A = {int(k): int(v, 16) for k, v in d["A_L"].items() if 5 <= int(k) <= 17}
    B = {int(k): int(v, 16) for k, v in d["A_R"].items() if 5 <= int(k) <= 17}
    E = {int(k): int(v, 16) for k, v in d["E_L"].items() if 5 <= int(k) <= 17}
    F = {int(k): int(v, 16) for k, v in d["E_R"].items() if 5 <= int(k) <= 17}
    return A, B, E, F


def eval_unified_naf_cost(
    A: Dict[int, int],
    B: Dict[int, int],
    E: Dict[int, int],
    F: Dict[int, int],
    dw9: int = DW9_PAIRA,
    free_a1011: bool = False,
    modular_w12: bool = False,
) -> Tuple[int, Dict[str, object]]:
    """Evaluate exact zero-cliff unified signed-NAF + GF(2) 39-round schedule cost (`0` <=> full 39R core!)."""
    assert all(A[r] == B[r] and E[r] == F[r] for r in (5, 6, 7))
    assert (A[8] ^ B[8]) == H and (E[8] ^ F[8]) == H
    if free_a1011:
        assert A[17] == B[17]
    else:
        assert A[10] == B[10] and A[11] == B[11] and A[17] == B[17]
    assert ((A[17] ^ A[16]) >> 31) == 0 and ((B[17] ^ B[16]) >> 31) == 0
    assert ((F[17] - E[17]) & M) == DE17_NAF5 and (E[17] ^ F[17]) == XE17_NAF5

    W1: Dict[int, int] = {}
    W2: Dict[int, int] = {}
    for r in range(9, 18):
        t1L = (E[r] - A[r - 4]) & M
        assert ((t1L + S0(A[r - 1]) + maj(A[r - 1], A[r - 2], A[r - 3])) & M) == A[r]
        W1[r] = (t1L - E[r - 4] - S1(E[r - 1]) - ch(E[r - 1], E[r - 2], E[r - 3]) - K256[r]) & M
        t1R = (F[r] - B[r - 4]) & M
        assert ((t1R + S0(B[r - 1]) + maj(B[r - 1], B[r - 2], B[r - 3])) & M) == B[r]
        W2[r] = (t1R - F[r - 4] - S1(F[r - 1]) - ch(F[r - 1], F[r - 2], F[r - 3]) - K256[r]) & M

    dw = {r: (W2[r] - W1[r]) & M for r in range(9, 18)}
    assert dw[9] == dw9 and dw[16] == dw9 and dw[10] == H and dw[17] == H
    assert dw[13] == 0 and dw[14] == 0 and dw[15] == 0

    dT1_18 = ((F[14] - E[14]) + (S1(F[17]) - S1(E[17])) + (ch(F[17], F[16], F[15]) - ch(E[17], E[16], E[15]))) & M
    dT2_18 = (maj(B[17], B[16], B[15]) - maj(A[17], A[16], A[15])) & M
    assert ((dT1_18 + dT2_18) & M) == H and (((B[14] - A[14]) + dT1_18) & M) == 0

    w16_zc = int((W1[16] ^ W2[16]) != M9)
    dw31 = (s0(W2[16]) - s0(W1[16]) + Z) & M
    dw32 = (s0(W2[17]) - s0(W1[17]) + dw9) & M
    naf31, _, _ = naf_digits_mod32(dw31)
    naf32, _, _ = naf_digits_mod32(dw32)

    dw19 = (dw[12] + s1(W2[17]) - s1(W1[17])) & M
    naf19, p19, n19 = naf_digits_mod32(dw19)
    s1_17 = s1(W1[17])
    w12_zc3 = sum(int(((W1[12] >> b) & 1) != (1 - ((s1_17 >> b) & 1))) for b in (12, 14, 21))
    xm9_gf2 = ((s0(W1[12]) ^ s1(W1[16])) & XM).bit_count()
    d27_18 = ((s0(W2[12]) - s0(W1[12])) - (s1(W2[16]) - s1(W1[16]))) & M
    naf27_18, p27, n27 = naf_digits_mod32(d27_18)
    dw18 = (dw[11] + s1(W2[16]) - s1(W1[16])) & M
    naf18, p18, n18 = naf_digits_mod32(dw18)

    if modular_w12:
        tot = w16_zc + naf31 + naf32 + naf19 + naf27_18 + naf18
    else:
        tot = w16_zc + naf31 + naf32 + naf19 + w12_zc3 + xm9_gf2 + naf18
    if tot == 0:
        verify_full39_b31_core(A, B, E, F, dw9=dw9)
    return tot, {
        "w16_zc": w16_zc,
        "naf31": naf31,
        "naf32": naf32,
        "naf19": naf19,
        "w12_zc3": w12_zc3,
        "xm9_gf2": xm9_gf2,
        "naf27_18": naf27_18,
        "naf18": naf18,
        "dw19_hex": f"0x{dw19:08x}",
        "d27_18_hex": f"0x{d27_18:08x}",
        "dw18_hex": f"0x{dw18:08x}",
        "p19": p19,
        "n19": n19,
        "p27": p27,
        "n27": n27,
        "p18": p18,
        "n18": n18,
    }


def build_lns_q4bp_cnf(
    A0: Dict[int, int],
    B0: Dict[int, int],
    E0: Dict[int, int],
    F0: Dict[int, int],
    free_A: Dict[int, int],
    free_E: Dict[int, int],
    max_cost: int,
    lock_gf2_parities: bool = True,
    dw9: int = DW9_PAIRA,
    free_a1011: bool = False,
    modular_w12: bool = False,
    lock_dw19: bool = False,
) -> Tuple[FastQuotient4BPCnf, Dict[str, List[int]]]:
    """Build a Quotient-4BP (`c quotient_model 1`) LNS sub-CNF around `(A0, B0, E0, F0)`."""
    c = FastQuotient4BPCnf()
    A: Dict[int, List[int]] = {}
    B: Dict[int, List[int]] = {}
    E: Dict[int, List[int]] = {}
    F: Dict[int, List[int]] = {}

    eq_a_steps = (5, 6, 7, 17) if free_a1011 else (5, 6, 7, 10, 11, 17)
    indep_B = (9, 10, 11, 12, 13, 14) if free_a1011 else (9, 12, 13, 14)

    for r in range(5, 18):
        A[r] = c.vec()
        E[r] = c.vec()
        if r in eq_a_steps:
            B[r] = A[r]
        elif r == 8:
            B[r] = alias_x(A[8], H)
        elif r == 16:
            B[r] = alias_dx(c, A[16], DA16_NAF5, Z)
        elif r == 15:
            B[r] = c.add_const(A[15], DA15_NAF5)
        else:
            B[r] = c.vec()

        if r in (5, 6, 7):
            F[r] = E[r]
        elif r == 8:
            F[r] = alias_x(E[8], H)
        elif r == 15:
            F[r] = alias_dx(c, E[15], DE15_NAF5, XE15_NAF5)
        elif r == 16:
            F[r] = alias_dx(c, E[16], DE16_NAF5, XE16_NAF5)
        elif r == 17:
            F[r] = alias_dx(c, E[17], DE17_NAF5, XE17_NAF5)
        else:
            F[r] = c.vec()

        fmA = free_A.get(r, 0)
        fmE = free_E.get(r, 0)
        for b in range(32):
            if not ((fmA >> b) & 1):
                c.fix_bit(A[r][b], (A0[r] >> b) & 1)
                if r in indep_B:
                    c.fix_bit(B[r][b], (B0[r] >> b) & 1)
            if not ((fmE >> b) & 1):
                c.fix_bit(E[r][b], (E0[r] >> b) & 1)
                if r in (9, 10, 11, 12, 13, 14):
                    c.fix_bit(F[r][b], (F0[r] >> b) & 1)

    c.eq(A[17][31], A[16][31])
    for r in range(5, 18):
        c.reg_word(f"A{r}", A[r], B[r])
        c.reg_word(f"E{r}", E[r], F[r])
        c.q_lines.append(f"c q_map A {r + 4} A{r}")
        c.q_lines.append(f"c q_map E {r + 4} E{r}")

    S0A = {r: c.S0_vec(A[r]) for r in range(8, 18)}
    S0B: Dict[int, List[int]] = {}
    for r in range(8, 18):
        S0B[r] = S0A[r] if A[r] is B[r] else c.S0_vec(B[r])
        c.reg_word(f"S0_{r}", S0A[r], S0B[r])
        c.q_lines.append(f"c q_S0 S0_{r} A{r}")

    S1E = {r: c.S1_vec(E[r]) for r in range(8, 18)}
    S1F: Dict[int, List[int]] = {}
    for r in range(8, 18):
        S1F[r] = S1E[r] if E[r] is F[r] else c.S1_vec(F[r])
        c.reg_word(f"S1_{r}", S1E[r], S1F[r])
        c.q_lines.append(f"c q_S1 S1_{r} E{r}")

    mj18_L = c.maj_vec(A[17], A[16], A[15])
    mj18_R = c.maj_vec(B[17], B[16], B[15])
    ch18_L = c.ch_vec(E[17], E[16], E[15])
    ch18_R = c.ch_vec(F[17], F[16], F[15])
    c.reg_word("Maj_18", mj18_L, mj18_R)
    c.q_lines.append("c q_maj Maj_18 A17 A16 A15")
    c.reg_word("Ch_18", ch18_L, ch18_R)
    c.q_lines.append("c q_ch Ch_18 E17 E16 E15")
    c.add_signed_diff_eq([mj18_R, A[14]], [mj18_L, B[14]], H)
    c.add_signed_diff_eq([F[14], B[14], S1F[17], ch18_R], [E[14], A[14], S1E[17], ch18_L], 0)

    ChL: Dict[int, List[int]] = {}
    ChR: Dict[int, List[int]] = {}
    for r in range(9, 18):
        mjL = c.maj_vec(A[r - 1], A[r - 2], A[r - 3])
        mjR = c.maj_vec(B[r - 1], B[r - 2], B[r - 3])
        c.reg_word(f"Maj_{r}", mjL, mjR)
        c.q_lines.append(f"c q_maj Maj_{r} A{r - 1} A{r - 2} A{r - 3}")
        c.eq_vec(c.add2(A[r], A[r - 4]), c.add2(E[r], c.add2(S0A[r - 1], mjL)))
        c.add_signed_diff_eq([B[r], B[r - 4], E[r], S0A[r - 1], mjL], [A[r], A[r - 4], F[r], S0B[r - 1], mjR], 0)
        c.q_lines.append(f"c q_ae {r} A{r} A{r - 4} E{r} S0_{r - 1} Maj_{r}")

        ChL[r] = c.ch_vec(E[r - 1], E[r - 2], E[r - 3])
        ChR[r] = c.ch_vec(F[r - 1], F[r - 2], F[r - 3])
        c.reg_word(f"Ch_{r}", ChL[r], ChR[r])
        c.q_lines.append(f"c q_ch Ch_{r} E{r - 1} E{r - 2} E{r - 3}")

    c.reg_const("CDW9", 0, dw9)
    c.reg_const("CDWH", 0, H)
    c.reg_const("CNZ", 0, (-Z) & M)

    # Hard-lock W16 zero-carry + Row 31 (dW31 == 0) + Row 32 (dW32 == 0)
    W17_L = c.vec()
    W17_R = alias_x(W17_L, H)
    W16_L = c.vec()
    neg_dw9 = (-dw9) & M
    pos_w16 = ((dw9 + M9) & M) >> 1
    W16_R = list(W16_L)
    for b in (13, 24, 28):
        bit_is_pos = (pos_w16 >> b) & 1
        c.fix_bit(W16_L[b], 0 if bit_is_pos else 1)
        W16_R[b] = c.C1 if bit_is_pos else c.C0

    W12_L = c.vec()
    s0_16_L = c.s0_vec(W16_L)
    s1_16_L = c.s1_vec(W16_L)
    s1_16_R = alias_x(s1_16_L, XM)
    c.fix_bit(s0_16_L[27], 1)
    c.fix_bit(s0_16_L[25], 0)
    c.fix_bit(s0_16_L[17], 1)

    s0_17_L = c.s0_vec(W17_L)
    s1_17_L = c.s1_vec(W17_L)
    s1_17_R = alias_x(s1_17_L, M12)
    pos_s0_17 = ((neg_dw9 + M9) & M) >> 1
    for b in (13, 24, 28):
        c.fix_bit(s0_17_L[b], 0 if ((pos_s0_17 >> b) & 1) else 1)

    c.reg_word("W17", W17_L, W17_R)
    c.reg_word("W16", W16_L, W16_R)
    c.q_lines.extend(["c q_map W 17 W17", "c q_map W 16 W16"])

    s0_16_R = alias_x(s0_16_L, s0(M9))
    s0_17_R = alias_x(s0_17_L, s0(H))
    c.reg_word("s0_W16", s0_16_L, s0_16_R)
    c.reg_word("s1_W16", s1_16_L, s1_16_R)
    c.reg_word("s0_W17", s0_17_L, s0_17_R)
    c.reg_word("s1_W17", s1_17_L, s1_17_R)
    c.q_lines.extend([
        "c q_s0 s0_W16 W16",
        "c q_s1 s1_W16 W16",
        "c q_s0 s0_W17 W17",
        "c q_s1 s1_W17 W17",
        "c q_delta w 31 +s0_W16 -CNZ",
        "c q_delta w 32 +s0_W17 +CDW9",
    ])

    for r, WL_r, dwr, c_nm in [(17, W17_L, H, "CDWH"), (16, W16_L, dw9, "CDW9")]:
        c.eq_vec(E[r], c.add2(c.add2(A[r - 4], E[r - 4]), c.add2(S1E[r - 1], c.add2(ChL[r], c.add_const(WL_r, K256[r])))))
        c.add_signed_diff_eq([F[r], A[r - 4], E[r - 4], S1E[r - 1], ChL[r]], [E[r], B[r - 4], F[r - 4], S1F[r - 1], ChR[r]], dwr)
        c.q_lines.append(f"c q_ew {r} E{r} A{r - 4} E{r - 4} S1_{r - 1} Ch_{r} {K256[r]:08x} W{r}")
        c.q_lines.append(f"c q_delta E {r} +E{r} -A{r - 4} -E{r - 4} -S1_{r - 1} -Ch_{r} -{c_nm}")

    c.eq_vec(E[12], c.add2(c.add2(A[8], E[8]), c.add2(S1E[11], c.add2(ChL[12], c.add_const(W12_L, K256[12])))))
    for r, dwr, c_opt in [(15, 0, None), (14, 0, None), (13, 0, None), (10, H, "CDWH"), (9, dw9, "CDW9")]:
        c.add_signed_diff_eq([F[r], A[r - 4], E[r - 4], S1E[r - 1], ChL[r]], [E[r], B[r - 4], F[r - 4], S1F[r - 1], ChR[r]], dwr)
        if c_opt:
            c.q_lines.append(f"c q_delta E {r} +E{r} -A{r - 4} -E{r - 4} -S1_{r - 1} -Ch_{r} -{c_opt}")
        else:
            c.q_lines.append(f"c q_delta E {r} +E{r} -A{r - 4} -E{r - 4} -S1_{r - 1} -Ch_{r}")

    cost_lits: List[int] = []
    s0_12_L = c.s0_vec(W12_L)
    named: Dict[str, List[int]] = {}
    for r in range(5, 18):
        named[f"A{r}"] = A[r]
        named[f"B{r}"] = B[r]
        named[f"E{r}"] = E[r]
        named[f"F{r}"] = F[r]

    P18 = c.vec()
    N18 = c.vec()
    for i in range(32):
        c.cl.append([-P18[i], -N18[i]])
    c.add_signed_diff_eq([F[11], S1E[10], ChL[11], s1_16_R, N18],
                         [E[11], S1F[10], ChR[11], s1_16_L, P18], 0)

    if modular_w12:
        W12_R = c.vec()
        s0_12_R = c.s0_vec(W12_R)
        c.reg_word("W12", W12_L, W12_R)
        c.reg_word("s0_W12", s0_12_L, s0_12_R)
        c.q_lines.extend([
            "c q_map W 12 W12",
            "c q_s0 s0_W12 W12",
            f"c q_ew 12 E12 A8 E8 S1_11 Ch_12 {K256[12]:08x} W12",
            "c q_delta E 12 +E12 -A8 -E8 -S1_11 -Ch_12 -W12",
        ])
        c.add_signed_diff_eq([F[12], A[8], E[8], S1E[11], ChL[12], W12_L],
                             [E[12], B[8], F[8], S1F[11], ChR[12], W12_R], 0)
        if lock_dw19:
            c.add_signed_diff_eq([W12_R, s1_17_R], [W12_L, s1_17_L], 0)
            c.q_lines.append("c q_delta w 19 +W12 +s1_W17")
        else:
            P19 = c.vec()
            N19 = c.vec()
            for i in range(32):
                c.cl.append([-P19[i], -N19[i]])
            c.add_signed_diff_eq([W12_R, s1_17_R, N19], [W12_L, s1_17_L, P19], 0)
            cost_lits.extend(P19)
            cost_lits.extend(N19)
            named["P19"], named["N19"] = P19, N19

        P27 = c.vec()
        N27 = c.vec()
        for i in range(32):
            c.cl.append([-P27[i], -N27[i]])
        c.add_signed_diff_eq([s0_12_R, s1_16_L, N27], [s0_12_L, s1_16_R, P27], 0)
        cost_lits.extend(P27)
        cost_lits.extend(N27)
        named["W12_L"], named["W12_R"] = W12_L, W12_R
        named["P27"], named["N27"] = P27, N27
    else:
        if lock_gf2_parities:
            for b in (12, 14, 21):
                c.eq(W12_L[b], -s1_17_L[b])
            for b in range(32):
                if (XM >> b) & 1:
                    c.eq(s0_12_L[b], s1_16_L[b])
        else:
            for b in (12, 14, 21):
                cost_lits.append(c.xor2(W12_L[b], -s1_17_L[b]))
            for b in range(32):
                if (XM >> b) & 1:
                    cost_lits.append(c.xor2(s0_12_L[b], s1_16_L[b]))

        P19 = c.vec()
        N19 = c.vec()
        for i in range(32):
            c.cl.append([-P19[i], -N19[i]])
        c.add_signed_diff_eq([F[12], A[8], E[8], S1E[11], ChL[12], s1_17_R, N19],
                             [E[12], B[8], F[8], S1F[11], ChR[12], s1_17_L, P19], 0)
        cost_lits.extend(P19)
        cost_lits.extend(N19)
        named["P19"], named["N19"] = P19, N19

    cost_lits.extend(P18)
    cost_lits.extend(N18)
    c.at_most_k(cost_lits, max_cost)
    named["P18"], named["N18"] = P18, N18
    return c, named


def parse_dimacs_model(stdout: str, named: Dict[str, List[int]]) -> Dict[str, int]:
    true_vars = set()
    for ln in stdout.splitlines():
        if ln.startswith("v "):
            for tok in ln.split()[1:]:
                iv = int(tok)
                if iv > 0:
                    true_vars.add(iv)
    out: Dict[str, int] = {}
    for k, vec in named.items():
        val = 0
        for i, lit in enumerate(vec):
            bit = (lit in true_vars) if lit > 0 else ((-lit) not in true_vars)
            if bit:
                val |= 1 << i
        out[k] = val
    return out


def sample_neighborhood(rng: random.Random, mode: int, dw18: int, dw19: int) -> Tuple[Dict[int, int], Dict[int, int]]:
    hot = 0
    for b in range(32):
        if ((dw18 >> b) & 1) or ((dw19 >> b) & 1):
            for off in (-1, 0, 1, 6, 11, 25):
                hot |= 1 << ((b + off) & 31)
    free_A: Dict[int, int] = {}
    free_E: Dict[int, int] = {}
    if mode == 0:
        b0 = rng.randrange(32)
        width = rng.choice([14, 18, 22])
        mask = hot | sum(1 << ((b0 + k) & 31) for k in range(width))
        for r in range(5, 18):
            free_A[r] = mask
            free_E[r] = mask
    elif mode == 1:
        for r in range(5, 13):
            free_A[r] = M
            free_E[r] = M
        for r in (13, 14, 15, 16):
            pr = rng.uniform(0.45, 0.80)
            free_A[r] = hot | sum((1 << b) for b in range(32) if rng.random() < pr)
            free_E[r] = hot | sum((1 << b) for b in range(32) if rng.random() < pr)
        free_A[17] = sum((1 << b) for b in range(32) if rng.random() < 0.35)
        free_E[17] = sum((1 << b) for b in range(32) if rng.random() < 0.35)
    else:
        pr = rng.uniform(0.60, 0.85)
        for r in range(5, 18):
            free_A[r] = sum((1 << b) for b in range(32) if rng.random() < pr)
            free_E[r] = sum((1 << b) for b in range(32) if rng.random() < pr)
    return free_A, free_E


def selftest() -> int:
    assert naf_digits_mod32(0)[0] == 0
    assert naf_digits_mod32(0xFFC00000)[0] == 1  # -2^22
    assert naf_digits_mod32(0x802202C0)[0] == 6  # 2^31 + 2^21 + 2^17 + 2^9 + 2^8 - 2^6

    p_unaf7 = HERE / "partial_witnesses/core31_naf5_pairA_unaf07_xm9_hw118.json"
    A, B, E, F = load_witness_json(p_unaf7)
    cost, info = eval_unified_naf_cost(A, B, E, F)
    assert cost == 7
    assert info["w16_zc"] == 0 and info["naf31"] == 0 and info["naf32"] == 0
    assert info["w12_zc3"] == 0 and info["xm9_gf2"] == 0
    assert info["naf19"] == 1 and info["naf18"] == 6

    # Build a 16-bit column-slice Quotient-4BP LNS CNF around unaf07 and verify both `c q_*` and clause soundness!
    free_mask = {r: 0x00FFFF00 for r in range(5, 18)}
    c_lns, named = build_lns_q4bp_cnf(A, B, E, F, free_mask, free_mask, max_cost=7, lock_gf2_parities=True)
    validate_q4bp_metadata("lns_unaf07_q4bp", c_lns)

    init: Dict[int, bool] = {}
    for r in range(5, 18):
        for key, word_val in [(f"A{r}", A[r]), (f"B{r}", B[r]), (f"E{r}", E[r]), (f"F{r}", F[r])]:
            for b in range(32):
                lit = named[key][b]
                v = abs(lit)
                bitval = bool((word_val >> b) & 1)
                val = bitval if lit > 0 else (not bitval)
                if v not in (c_lns.C0, c_lns.C1):
                    assert init.get(v, val) == val
                    init[v] = val
    for key, mask_val in [("P19", int(info["p19"])), ("N19", int(info["n19"])), ("P18", int(info["p18"])), ("N18", int(info["n18"]))]:
        for b in range(32):
            lit = named[key][b]
            init[abs(lit)] = bool((mask_val >> b) & 1)
    _eval_cnf_under_inputs(c_lns, init)

    # Also verify free_A1011 + modular_W12 LNS mode (both unlocked and lock_dw19=True)
    cost_mod, info_mod = eval_unified_naf_cost(A, B, E, F, free_a1011=True, modular_w12=True)
    assert cost_mod == 10 and info_mod["naf19"] == 1 and info_mod["naf27_18"] == 3 and info_mod["naf18"] == 6
    c_mod, named_mod = build_lns_q4bp_cnf(
        A, B, E, F, free_mask, free_mask, max_cost=10, free_a1011=True, modular_w12=True, lock_dw19=False
    )
    validate_q4bp_metadata("lns_unaf07_freeA1011_modW12_q4bp", c_mod)
    c_mod_lk, _ = build_lns_q4bp_cnf(
        A, B, E, F, free_mask, free_mask, max_cost=9, free_a1011=True, modular_w12=True, lock_dw19=True
    )
    validate_q4bp_metadata("lns_freeA1011_modW12_lock19_q4bp", c_mod_lk)

    w12_l = (E[12] - A[8] - E[8] - S1(E[11]) - ch(E[11], E[10], E[9]) - K256[12]) & M
    w12_r = (F[12] - B[8] - F[8] - S1(F[11]) - ch(F[11], F[10], F[9]) - K256[12]) & M
    init_mod: Dict[int, bool] = {}
    for r in range(5, 18):
        for key, word_val in [(f"A{r}", A[r]), (f"B{r}", B[r]), (f"E{r}", E[r]), (f"F{r}", F[r])]:
            for b in range(32):
                lit = named_mod[key][b]
                v = abs(lit)
                bitval = bool((word_val >> b) & 1)
                val = bitval if lit > 0 else (not bitval)
                if v not in (c_mod.C0, c_mod.C1):
                    assert init_mod.get(v, val) == val
                    init_mod[v] = val
    for key, mask_val in [
        ("W12_L", w12_l), ("W12_R", w12_r),
        ("P19", int(info_mod["p19"])), ("N19", int(info_mod["n19"])),
        ("P27", int(info_mod["p27"])), ("N27", int(info_mod["n27"])),
        ("P18", int(info_mod["p18"])), ("N18", int(info_mod["n18"])),
    ]:
        for b in range(32):
            lit = named_mod[key][b]
            init_mod[abs(lit)] = bool((mask_val >> b) & 1)
    _eval_cnf_under_inputs(c_mod, init_mod)

    print(
        f"[PASS] R=39 b=31 signed-NAF Quotient-4BP LNS selftest: "
        f"unaf07 cost=7 (zc) / cost=10 (freeA1011+modW12), "
        f"LNS Q4BP=({c_lns.nv}/{c_mod_lk.nv} vars) 100% verified"
    )
    return 0


def cmd_run(
    seed_path: Path,
    solver_bin: str,
    threads: int,
    seconds: int,
    out_dir: Path,
    allow_uphill: bool,
    free_a1011: bool = False,
    modular_w12: bool = False,
    base_seed: int = 0,
) -> int:
    sbin = shutil.which(solver_bin) or solver_bin
    out_dir.mkdir(parents=True, exist_ok=True)
    A0, B0, E0, F0 = load_witness_json(seed_path)
    cost0, info0 = eval_unified_naf_cost(A0, B0, E0, F0, free_a1011=free_a1011, modular_w12=modular_w12)
    run_seed = base_seed if base_seed > 0 else random.SystemRandom().randrange(1, 100_000_000)
    print(
        f"Loaded {seed_path.name} (free_a1011={free_a1011}, modular_w12={modular_w12}, base_seed={run_seed}): "
        f"cost={cost0} ({info0})",
        flush=True,
    )

    lock = threading.Lock()
    stop_evt = threading.Event()
    state: Dict[str, object] = {
        "best": cost0,
        "cur": (cost0, info0, A0, B0, E0, F0),
        "tries": 0,
        "impr": 0,
        "last_t": time.time(),
    }
    deadline = time.time() + seconds
    solver_name = Path(sbin).name.lower()

    def worker(tid: int) -> None:
        rng = random.Random(run_seed + tid * 1009)
        it = 0
        with tempfile.TemporaryDirectory(prefix=f"b31_lns_t{tid}_") as td:
            td_p = Path(td)
            while not stop_evt.is_set() and time.time() < deadline:
                it += 1
                with lock:
                    ctot, cinfo, cA, cB, cE, cF = state["cur"]  # type: ignore[misc]
                    best_now = int(state["best"])  # type: ignore[arg-type]
                    stalled = (time.time() - float(state["last_t"])) > 20.0  # type: ignore[arg-type]
                uphill = 1 if (allow_uphill and stalled and rng.random() < 0.20) else (0 if (stalled and rng.random() < 0.35) else -1)
                target = max(0, int(ctot) + uphill)
                dw18_i = int(str(cinfo["dw18_hex"]), 16)
                dw19_i = int(str(cinfo["dw19_hex"]), 16) | int(str(cinfo.get("d27_18_hex", "0x0")), 16)
                fA, fE = sample_neighborhood(rng, (tid + it) % 3, dw18_i, dw19_i)
                if free_a1011:
                    fA[10] = M
                    fA[11] = M
                lock_gf2 = (int(cinfo["w12_zc3"]) == 0 and int(cinfo["xm9_gf2"]) == 0)
                lock_19 = modular_w12 and (int(cinfo["naf19"]) == 0)
                cnf_obj, named = build_lns_q4bp_cnf(
                    cA, cB, cE, cF, fA, fE, target,
                    lock_gf2_parities=lock_gf2,
                    free_a1011=free_a1011,
                    modular_w12=modular_w12,
                    lock_dw19=lock_19,
                )
                cp = td_p / f"step_{it}.cnf"
                vp = td_p / f"step_{it}.varmap.json"
                cnf_obj.write_q4bp(cp, vp, named)
                t_lim = rng.choice([6, 10, 15])
                seed_v = (run_seed % 1_000_000) + tid * 10000 + it
                if "shaman" in solver_name:
                    cmd = [
                        sbin,
                        "--model",
                        "--no-verify-model",
                        "--gauss",
                        "--set", "congruence=1",
                        "--carry-knife=5",
                        "--diff-phase",
                        "--set", "stabilizeonly=1",
                        "--set", "rephase=0",
                        "--keep=8",
                        f"--seed={seed_v}",
                        f"--time={t_lim}",
                        "-q",
                        str(cp),
                    ]
                elif "kissat" in solver_name:
                    cmd = [sbin, f"--time={t_lim}", f"--seed={seed_v}", "-q", str(cp)]
                else:
                    cmd = [sbin, "-t", str(t_lim), f"--seed={seed_v}", "-q", str(cp)]
                t0 = time.perf_counter()
                proc = subprocess.run(cmd, capture_output=True, text=True)
                dt = time.perf_counter() - t0
                if proc.returncode != 10 and "v " not in proc.stdout:
                    with lock:
                        state["tries"] = int(state["tries"]) + 1  # type: ignore[arg-type]
                    continue
                sol = parse_dimacs_model(proc.stdout, named)
                nA = {r: sol[f"A{r}"] for r in range(5, 18)}
                nB = {r: sol[f"B{r}"] for r in range(5, 18)}
                nE = {r: sol[f"E{r}"] for r in range(5, 18)}
                nF = {r: sol[f"F{r}"] for r in range(5, 18)}
                try:
                    ntot, ninfo = eval_unified_naf_cost(nA, nB, nE, nF, free_a1011=free_a1011, modular_w12=modular_w12)
                except AssertionError:
                    with lock:
                        state["tries"] = int(state["tries"]) + 1  # type: ignore[arg-type]
                    continue
                with lock:
                    state["tries"] = int(state["tries"]) + 1  # type: ignore[arg-type]
                    changed = any(nA[r] != cA[r] or nE[r] != cE[r] or nB[r] != cB[r] for r in range(8, 18))
                    if ntot < int(state["best"]):  # type: ignore[arg-type]
                        old = int(state["best"])  # type: ignore[arg-type]
                        state["best"] = ntot
                        state["impr"] = int(state["impr"]) + 1  # type: ignore[arg-type]
                        state["last_t"] = time.time()
                        state["cur"] = (ntot, ninfo, nA, nB, nE, nF)
                        hw = sum((nA[r] ^ nB[r]).bit_count() + (nE[r] ^ nF[r]).bit_count() for r in range(8, 18))
                        out_smt = out_dir / f"core31_unaf{ntot:02d}_hw{hw}_t{tid}_i{it}.core31.txt"
                        with open(out_smt, "w") as f:
                            for r in range(5, 18):
                                f.write(f"(A{r} #x{nA[r]:08x})\n")
                                if nB[r] != nA[r]:
                                    f.write(f"(B{r} #x{nB[r]:08x})\n")
                                f.write(f"(E{r} #x{nE[r]:08x})\n")
                                if nF[r] != nE[r]:
                                    f.write(f"(F{r} #x{nF[r]:08x})\n")
                        print(f"  *** [IMPROVED] cost {old} -> {ntot} ({dt:.2f}s, hw={hw}) {ninfo['dw19_hex']} / {ninfo['dw18_hex']} -> {out_smt}", flush=True)
                        if ntot == 0:
                            stop_evt.set()
                    elif uphill >= 0 and ntot <= best_now + max(0, uphill) and changed:
                        state["cur"] = (ntot, ninfo, nA, nB, nE, nF)

    with ThreadPoolExecutor(max_workers=max(1, threads)) as ex:
        for fut in [ex.submit(worker, tid) for tid in range(max(1, threads))]:
            fut.result()
    print(f"LNS finished: tries={state['tries']} improvements={state['impr']} best_cost={state['best']}", flush=True)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Zero-cliff signed-NAF + GF(2) Quotient-4BP LNS engine for R=39 b=31")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest")
    p_run = sub.add_parser("run")
    p_run.add_argument(
        "--seed-json",
        type=Path,
        default=HERE / "partial_witnesses/core31_naf5_pairA_unaf07_xm9_hw118.json",
    )
    p_run.add_argument("--solver", type=str, default="kissat", help="SAT solver binary (shaman >= 8ecb7db, kissat, or cadical)")
    p_run.add_argument("--threads", type=int, default=8)
    p_run.add_argument("--seconds", type=int, default=300)
    p_run.add_argument("--out-dir", type=Path, default=Path("./b31_lns_out"))
    p_run.add_argument("--allow-uphill", action="store_true", help="Allow +1 NAF simulated-annealing hops on plateau")
    p_run.add_argument("--free-a1011", action="store_true", help="Unlock A[10] != B[10] and A[11] != B[11] (+65b expected density)")
    p_run.add_argument("--modular-w12", action="store_true", help="Relax zero-carry W[12] to exact modular dW19 == dW27 == 0")
    p_run.add_argument("--base-seed", type=int, default=0, help="Base RNG seed (0 = fresh SystemRandom seed per machine/run)")
    args = ap.parse_args()
    if args.cmd == "selftest":
        return selftest()
    if args.cmd == "run":
        return cmd_run(
            args.seed_json, args.solver, args.threads, args.seconds, args.out_dir,
            args.allow_uphill, args.free_a1011, args.modular_w12, args.base_seed,
        )
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
