#!/usr/bin/env python3
"""Exact Single-Stage End-to-End 40-Round SHA-256 SFS Collision 4BP CNF Builder & Verifier
for a Fixed `r40-003` Schedule Core (e.g., `../schedules/r40_003_k29_f40.json`, `hw_xor(W[9..14]) = 40`).

Given ANY fixed 40-round `r40-003` schedule core (`support = {9,10,11,12,13,14,17,18,19,25,28}`):
  - ZERO two-lane schedule equations and ZERO `exactR1` state constraints (open `dE[21..24]`).
  - 4 common words projected out completely: `W[15], W[16], W[20], W[22]` (128 free bits, diff eqs only).
  - `W[23] = s1_inv(W_L[25] - W_L[18] - s0(W_L[10]) - W_L[9])` fixed common by the core.
  - 1 single-lane common-word chain tying `(W[24], W[26], W[21])` (32 more free bits via `g24 = W[24]`):
      W[26] = s1(W[24]) + c26,    W[21] = c21 - s1(W[26])
    giving `128 + 32 + 256 (S_8) = 416` free bits vs `256`-bit Round-28 collision (`+160` bits surplus,
    or `+64` bits under `zA=(11,12,13)` and `+96` bits under `zA=(12,13)`).
  - Exact tail collapse at Rounds 25..28 (`A[21..28] = 0`, `E[25..28] = 0`, `dA[20] = dE[24] = -dW[28]`).
  - Any SAT model lifts directly to an independently verified 40-round SHA-256 SFS collision:
      SHA256_40(IV_shared, M_L) == SHA256_40(IV_shared, M_R), M_L != M_R.

Usage:
  python3 build_r40_003_full40r.py selftest
  python3 build_r40_003_full40r.py emit ../schedules/r40_003_k29_f40.json ./out_r40_f40
  python3 build_r40_003_full40r.py lift ./out_r40_f40/R40_f40_full40r_zA11_13.meta.json solver.out witness.json
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_r40_003_quotient import (
    K40,
    M32,
    Quotient4BPCnf,
    R40_003_SUPPORT,
    S0,
    S1,
    ch,
    expand40,
    maj,
    rewind_to_cv,
    s0,
    s1,
    s1_inv,
    sha_step,
)

R40_COMMON_9_24 = (15, 16, 20, 21, 22, 23, 24)
R40_PROJECTED_FREE = (15, 16, 20, 22)
R40_FREE_GAUGE_5 = (15, 16, 20, 22, 24)


def sha256_40_full(iv: Sequence[int], m16: Sequence[int]) -> Tuple[List[int], Dict[int, int], Dict[int, int], List[int]]:
    """Independent pure-Python 40-step SHA-256 compression (with Davies-Meyer feed-forward)."""
    w = expand40(m16)
    A = {-1: iv[0], -2: iv[1], -3: iv[2], -4: iv[3]}
    E = {-1: iv[4], -2: iv[5], -3: iv[6], -4: iv[7]}
    for t in range(40):
        A[t], E[t] = sha_step(A, E, w[t], t)
    st = [A[39], A[38], A[37], A[36], E[39], E[38], E[37], E[36]]
    out = [(iv[i] + st[i]) & M32 for i in range(8)]
    return out, A, E, w


def r40_003_core_constants(wL: Sequence[int], wR: Sequence[int]) -> Tuple[int, int, int, int]:
    """Verify exact r40-003 support & return lane-invariant constants (w23_pin, c26, c27, c21)."""
    act = [t for t in range(40) if wL[t] != wR[t]]
    assert set(act).issubset(set(R40_003_SUPPORT)) and len(act) > 0, f"Not an r40-003 schedule: active={act}"
    c23L = (wL[25] - wL[18] - s0(wL[10]) - wL[9]) & M32
    c23R = (wR[25] - wR[18] - s0(wR[10]) - wR[9]) & M32
    assert c23L == c23R, "c23 not lane-invariant!"
    w23_pin = s1_inv(c23L)
    assert w23_pin == wL[23] == wR[23], "w23_pin mismatch!"

    c26L = (wL[19] + s0(wL[11]) + wL[10]) & M32
    c26R = (wR[19] + s0(wR[11]) + wR[10]) & M32
    assert c26L == c26R, "c26 not lane-invariant!"

    c27L = (s1(wL[25]) + s0(wL[12]) + wL[11]) & M32
    c27R = (s1(wR[25]) + s0(wR[12]) + wR[11]) & M32
    assert c27L == c27R, "c27 not lane-invariant!"

    c21L = (wL[28] - s0(wL[13]) - wL[12]) & M32
    c21R = (wR[28] - s0(wR[13]) - wR[12]) & M32
    assert c21L == c21R, "c21 not lane-invariant!"
    return w23_pin, c26L, c27L, c21L


def lift_r40_gauge5_40r(
    wL_act: Dict[int, int],
    wR_act: Dict[int, int],
    common: Optional[Dict[int, int]] = None,
) -> Tuple[List[int], List[int]]:
    """Exact bijective lift from 11 active r40-003 words + arbitrary 160-bit common gauge
    `(W[15], W[16], W[20], W[22], W[24])` to full 40-round `(wL[0..39], wR[0..39])`."""
    common = dict(common or {})
    wL = {r: (common.get(r, 0) & M32) for r in R40_FREE_GAUGE_5}
    wR = dict(wL)
    for r in R40_003_SUPPORT:
        wL[r] = wL_act[r] & M32
        wR[r] = wR_act[r] & M32
    wL[23] = wR[23] = s1_inv((wL[25] - wL[18] - s0(wL[10]) - wL[9]) & M32)
    c26 = (wL[19] + s0(wL[11]) + wL[10]) & M32
    c21 = (wL[28] - s0(wL[13]) - wL[12]) & M32
    w26 = (s1(wL[24]) + c26) & M32
    wL[21] = wR[21] = (c21 - s1(w26)) & M32
    for t in range(24, 15, -1):
        wL[t - 16] = wR[t - 16] = (wL[t] - s1(wL[t - 2]) - wL[t - 7] - s0(wL[t - 15])) & M32
    return expand40([wL[r] for r in range(16)]), expand40([wR[r] for r in range(16)])


def load_r40_schedule(path: Path) -> Tuple[List[int], List[int]]:
    d = json.loads(Path(path).read_text())
    if "W_L" in d and "W_R" in d:
        wL = [int(x, 16) for x in d["W_L"]]
        wR = [int(x, 16) for x in d["W_R"]]
    else:
        wL = expand40([int(x, 16) for x in d["left16"]])
        wR = expand40([int(x, 16) for x in d["right16"]])
    assert len(wL) == 40 and len(wR) == 40
    assert expand40(wL[:16]) == wL and expand40(wR[:16]) == wR
    return wL, wR


def build_r40_full40r_4bp_cnf(
    wL: Sequence[int],
    wR: Sequence[int],
    zero_A: Iterable[int] = (11, 12, 13),
    end_step: int = 28,
    zero_E: Iterable[int] = (),
    pin_a20_lo_zero: int = 0,
    unlock_w28: bool = False,
    add_k29_invariants: bool = False,
) -> Quotient4BPCnf:
    """Build the exact single-stage fixed-core r40-003 native 4BP CNF (no exactR1 pins).
    - `end_step == 28`: encodes the full 40-round SHA-256 SFS collision (Steps 9..28).
    - `11 <= end_step <= 24`: encodes a truncated front-window benchmark.
    - `zero_E`: optional steps `t` in `11..state_hi` where `E_L[t] == E_R[t]` is unified.
    - `pin_a20_lo_zero`: when `> 0` and `20 <= state_hi`, pins `A_L[20][b] == A_R[20][b]` for `0 <= b < pin_a20_lo_zero`.
    - `unlock_w28`: when True (full40 only), unlocks `W[28]` onto its exact `h30/h35` fiber
      (`dW[28] = wL[28] - wR[28]`, `ds1(W[28]) = ds1(W[19])`, `17 * 2^24 ~= 2^28.09` solutions)
      and dynamically links `W[21] = W[28]_L - s0(W[13]_L) - W[12]_L - s1(W[26])`.
    - `add_k29_invariants`: when True (k=29 `r40_003_k29_f40` with `18, 19 in zero_A` and `pin_a20_lo_zero == 29`),
      injects the 25 universally-proved forced constant bits on `dA[17]` (10 bits) and `dE[21]` (15 bits).
    """
    assert end_step == 28 or (11 <= end_step <= 24), f"Unsupported end_step={end_step}"
    w23_pin, c26, _c27, c21 = r40_003_core_constants(wL, wR)
    full40 = (end_step == 28)
    state_hi = 24 if full40 else end_step

    zero_A_set = set(zero_A)
    for z in zero_A_set:
        assert 9 <= z <= state_hi, f"Invalid zero_A index {z} for state_hi={state_hi}"
    if full40:
        zero_A_set.update((21, 22, 23, 24))
    zero_E_set = set(zero_E)
    for z in zero_E_set:
        assert 11 <= z <= state_hi, f"Invalid zero_E index {z} for state_hi={state_hi}"
    assert 0 <= pin_a20_lo_zero <= 32, f"Invalid pin_a20_lo_zero={pin_a20_lo_zero}"

    c = Quotient4BPCnf()

    WL: Dict[int, List[int]] = {}
    WR: Dict[int, List[int]] = {}
    dW: Dict[int, List[int]] = {}
    active_steps = [r for r in R40_003_SUPPORT if r <= (28 if full40 else end_step)]
    for t in active_steps:
        if t == 28 and unlock_w28 and full40:
            W28L, W28R = c.word("W28L"), c.word("W28R")
            dW28 = c.const_word((wL[28] - wR[28]) & M32)
            c.assert_add_eq(W28R, dW28, W28L)
            # Exact h30 condition: ds1(W[28]) == -dW[14] == ds1(W[19]) (exact 17 * 2^24 fiber!)
            c.eq_word(
                c.sub_word(c.s1_word(W28L), c.s1_word(W28R)),
                c.const_word((s1(wL[19]) - s1(wR[19])) & M32),
            )
            WL[28], WR[28], dW[28] = W28L, W28R, dW28
            c.reg_word("W28", W28L, W28R)
            c.q_lines.append("c q_map W 28 W28")
        else:
            WL[t] = c.const_word(wL[t])
            WR[t] = c.const_word(wR[t])
            dW[t] = c.const_word((wL[t] - wR[t]) & M32)
            c.reg_word(f"W{t}", WL[t], WR[t])
            c.q_lines.append(f"c q_map W {t} W{t}")

    if full40:
        # W[23] is fixed common by the core; W[24] -> W[26] -> W[21] is a 32-bit bijective chain;
        # when unlock_w28=True, W[21] links dynamically to W[28]_L on its exact h30/h35 fiber (+28.09 bits!).
        W23 = c.const_word(w23_pin)
        WL[23] = WR[23] = W23
        c.named["W23"] = W23
        c.reg_word("W23", W23, W23)
        c.q_lines.append("c q_map W 23 W23")

        W24 = c.word("W24")
        W26 = [c._pos_var(x) for x in c.add_const(c.s1_word(W24), c26)]
        if unlock_w28:
            c21_base = (-s0(wL[13]) - wL[12]) & M32
            W21 = [c._pos_var(x) for x in c.sub_word(c.add_const(WL[28], c21_base), c.s1_word(W26))]
        else:
            W21 = [c._pos_var(x) for x in c.sub_word(c.const_word(c21), c.s1_word(W26))]
        c.named["W26"] = W26
        c.named["W21"] = W21
        for t, wt in ((21, W21), (24, W24), (26, W26)):
            WL[t] = WR[t] = wt
            c.reg_word(f"W{t}", wt, wt)
            c.q_lines.append(f"c q_map W {t} W{t}")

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

    for t in range(9, state_hi + 1):
        if t in zero_A_set:
            AL[t] = AR[t] = c.word(f"A{t}")
        else:
            AL[t] = c.word(f"A{t}L")
            AR[t] = c.word(f"A{t}R")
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

    # Step 10
    S0_10L, S0_10R = c.S0_word(AL[9]), c.S0_word(AR[9])
    Maj_10L, Maj_10R = c.maj_word(AL[9], AL[8], AL[7]), c.maj_word(AR[9], AR[8], AR[7])
    c.reg_word("S0_10", S0_10L, S0_10R)
    c.q_lines.append("c q_S0 S0_10 A9")
    c.reg_word("Maj_10", Maj_10L, Maj_10R)
    c.q_lines.append("c q_maj Maj_10 A9 A8 A7")
    T2_10L = c.add2(S0_10L, Maj_10L)
    T2_10R = c.add2(S0_10R, Maj_10R)
    dE10 = c.sub_word(c.sub_word(AL[10], AR[10]), c.sub_word(T2_10L, T2_10R))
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

    # Steps 11..state_hi
    for t in range(11, state_hi + 1):
        same_s0 = AL[t - 1] is AR[t - 1]
        S0L = c.S0_word(AL[t - 1])
        S0R = S0L if same_s0 else c.S0_word(AR[t - 1])
        c.reg_word(f"S0_{t}", S0L, S0R)
        c.q_lines.append(f"c q_S0 S0_{t} A{t - 1}")

        same_maj = same_s0 and (AL[t - 2] is AR[t - 2]) and (AL[t - 3] is AR[t - 3])
        MajL = c.maj_word(AL[t - 1], AL[t - 2], AL[t - 3])
        MajR = MajL if same_maj else c.maj_word(AR[t - 1], AR[t - 2], AR[t - 3])
        c.reg_word(f"Maj_{t}", MajL, MajR)
        c.q_lines.append(f"c q_maj Maj_{t} A{t - 1} A{t - 2} A{t - 3}")

        T2L = c.add2(S0L, MajL)
        T2R = T2L if same_maj else c.add2(S0R, MajR)

        same_e = (AL[t] is AR[t]) and (AL[t - 4] is AR[t - 4]) and same_maj
        if same_e or (t in zero_E_set):
            EL[t] = [c._pos_var(x) for x in c.sub_word(c.add2(AL[t], AL[t - 4]), T2L)]
            ER[t] = EL[t]
            if not same_e:
                c.eq_word(EL[t], c.sub_word(c.add2(AR[t], AR[t - 4]), T2R))
        else:
            EL[t] = [c._pos_var(x) for x in c.sub_word(c.add2(AL[t], AL[t - 4]), T2L)]
            ER[t] = [c._pos_var(x) for x in c.sub_word(c.add2(AR[t], AR[t - 4]), T2R)]
        c.named[f"E{t}L"] = EL[t]
        c.named[f"E{t}R"] = ER[t]
        c.reg_word(f"E{t}", EL[t], ER[t])
        c.q_lines.append(f"c q_map E {t + 4} E{t}")
        c.q_lines.append(f"c q_ae {t} A{t} A{t - 4} E{t} S0_{t} Maj_{t}")

        same_s1 = EL[t - 1] is ER[t - 1]
        S1L = c.S1_word(EL[t - 1])
        S1R = S1L if same_s1 else c.S1_word(ER[t - 1])
        c.reg_word(f"S1_{t}", S1L, S1R)
        c.q_lines.append(f"c q_S1 S1_{t} E{t - 1}")

        same_ch = same_s1 and (EL[t - 2] is ER[t - 2]) and (EL[t - 3] is ER[t - 3])
        ChL = c.ch_word(EL[t - 1], EL[t - 2], EL[t - 3])
        ChR = ChL if same_ch else c.ch_word(ER[t - 1], ER[t - 2], ER[t - 3])
        c.reg_word(f"Ch_{t}", ChL, ChR)
        c.q_lines.append(f"c q_ch Ch_{t} E{t - 1} E{t - 2} E{t - 3}")

        if t not in WL:
            lhs_terms = [c.sub_word(EL[t], ER[t])]
            rhs_terms = []
            if not (AL[t - 4] is AR[t - 4]):
                rhs_terms.append(c.sub_word(AL[t - 4], AR[t - 4]))
            if not (EL[t - 4] is ER[t - 4]):
                rhs_terms.append(c.sub_word(EL[t - 4], ER[t - 4]))
            if not same_s1:
                rhs_terms.append(c.sub_word(S1L, S1R))
            if not same_ch:
                rhs_terms.append(c.sub_word(ChL, ChR))
            c.eq_word(c.add_multi(lhs_terms), c.add_multi(rhs_terms) if rhs_terms else c.const_word(0))
            c.q_lines.append(f"c q_delta 7 {t} +E{t} -A{t - 4} -E{t - 4} -S1_{t} -Ch_{t}")
            c.q_lines.append(f"c q_delta 7 {t} +E{t - 4} +S1_{t} +Ch_{t} +S0_{t} +Maj_{t} -A{t}")
        else:
            c.eq_word(EL[t], c.add_const(c.add_multi([AL[t - 4], EL[t - 4], S1L, ChL, WL[t]]), K40[t]))
            c.eq_word(ER[t], c.add_const(c.add_multi([AR[t - 4], ER[t - 4], S1R, ChR, WR[t]]), K40[t]))
            c.q_lines.append(f"c q_ew {t} E{t} A{t - 4} E{t - 4} S1_{t} Ch_{t} {K40[t]:08x} W{t}")
            if t in R40_003_SUPPORT:
                c.q_lines.append(f"c q_delta 7 {t} +E{t - 4} +S1_{t} +Ch_{t} +W{t} +S0_{t} +Maj_{t} -A{t}")
            else:
                c.q_lines.append(f"c q_delta 7 {t} +E{t} -A{t - 4} -E{t - 4} -S1_{t} -Ch_{t}")
                c.q_lines.append(f"c q_delta 7 {t} +E{t - 4} +S1_{t} +Ch_{t} +S0_{t} +Maj_{t} -A{t}")

    for i in range(11, state_hi - 3):
        ip = i + 4
        w_tok = f" -W{ip}" if ip in R40_003_SUPPORT else ""
        c.q_lines.append(f"c q_delta D {i} +A{ip} -A{i} -A{i - 4} -S0_{ip} -Maj_{ip} +S0_{i} +Maj_{i} -S1_{ip} -Ch_{ip}{w_tok}")
        c.q_lines.append(f"c q_delta 2 {i} +E{ip} -A{i}<<1 -A{i - 4} +S0_{i} +Maj_{i} -S1_{ip} -Ch_{ip}{w_tok}")

    if pin_a20_lo_zero > 0 and 20 <= state_hi and not (AL[20] is AR[20]):
        for b in range(pin_a20_lo_zero):
            c.eq(AL[20][b], AR[20][b])

    if full40:
        dW19_c = (wL[19] - wR[19]) & M32
        assert dW19_c == ((wR[28] - wL[28]) & M32)
        c.assert_add_eq(ER[24], c.const_word(dW19_c), EL[24])
        c.assert_add_eq(AR[20], c.const_word(dW19_c), AL[20])
        c.q_lines.extend([
            "c q_delta 7 28 +E24 +W28",
            "c q_delta 7 24 +A20 +W28",
            "c q_delta 7 24 +A20 -E24",
        ])

        # Round 25: E[25] common and value-pinned on both lanes
        S1_25L, S1_25R = c.S1_word(EL[24]), c.S1_word(ER[24])
        Ch_25L, Ch_25R = c.ch_word(EL[24], EL[23], EL[22]), c.ch_word(ER[24], ER[23], ER[22])
        c.reg_word("S1_25", S1_25L, S1_25R)
        c.q_lines.append("c q_S1 S1_25 E24")
        c.reg_word("Ch_25", Ch_25L, Ch_25R)
        c.q_lines.append("c q_ch Ch_25 E24 E23 E22")
        E25 = c.word("E25")
        EL[25] = ER[25] = E25
        c.reg_word("E25", E25, E25)
        c.q_lines.append("c q_map E 29 E25")
        c.eq_word(E25, c.add_const(c.add_multi([AL[21], EL[21], S1_25L, Ch_25L, WL[25]]), K40[25]))
        c.eq_word(E25, c.add_const(c.add_multi([AR[21], ER[21], S1_25R, Ch_25R, WR[25]]), K40[25]))
        c.q_lines.append(f"c q_ew 25 E25 A21 E21 S1_25 Ch_25 {K40[25]:08x} W25")
        c.q_lines.append("c q_delta 7 25 +E21 +S1_25 +Ch_25 +W25")

        # Round 26: E[26] common and value-pinned on both lanes (W[26] common => dW[26]==0)
        S1_26 = c.S1_word(E25)
        Ch_26L, Ch_26R = c.ch_word(E25, EL[24], EL[23]), c.ch_word(E25, ER[24], ER[23])
        c.reg_word("S1_26", S1_26, S1_26)
        c.q_lines.append("c q_S1 S1_26 E25")
        c.reg_word("Ch_26", Ch_26L, Ch_26R)
        c.q_lines.append("c q_ch Ch_26 E25 E24 E23")
        E26 = c.word("E26")
        EL[26] = ER[26] = E26
        c.reg_word("E26", E26, E26)
        c.q_lines.append("c q_map E 30 E26")
        c.eq_word(E26, c.add_const(c.add_multi([AL[22], EL[22], S1_26, Ch_26L, WL[26]]), K40[26]))
        c.eq_word(E26, c.add_const(c.add_multi([AR[22], ER[22], S1_26, Ch_26R, WR[26]]), K40[26]))
        c.q_lines.append(f"c q_ew 26 E26 A22 E22 S1_26 Ch_26 {K40[26]:08x} W26")
        c.q_lines.append("c q_delta 7 26 +E22 +Ch_26")

        # Round 27: exact difference closure dE[23] + dCh_27 == 0 (since W[27] is common => dW[27]==0)
        Ch_27L, Ch_27R = c.ch_word(E26, E25, EL[24]), c.ch_word(E26, E25, ER[24])
        c.reg_word("Ch_27", Ch_27L, Ch_27R)
        c.q_lines.append("c q_ch Ch_27 E26 E25 E24")
        c.eq_word(c.add2(c.sub_word(EL[23], ER[23]), c.sub_word(Ch_27L, Ch_27R)), c.const_word(0))
        c.q_lines.append("c q_delta 7 27 +E23 +Ch_27")

        # Universal k=29 r40_003_k29_f40 Z1819 mod-2^29 forced bit invariants (pure algebraic consequences!)
        if add_k29_invariants:
            assert ((wL[25] - wR[25]) & M32) == 0x1C1AEC65 and ((wL[19] - wR[19]) & M32) == 0xE0000000
            assert 18 in zero_A_set and 19 in zero_A_set and pin_a20_lo_zero == 29
            dA17 = c.sub_word(AL[17], AR[17])
            for b in range(32):
                if (0x0801E01F >> b) & 1:
                    c.clauses.append([dA17[b] if ((0x0800000B >> b) & 1) else -dA17[b]])
            dE21 = c.sub_word(EL[21], ER[21])
            for b in range(32):
                if (0x1807F81F >> b) & 1:
                    c.clauses.append([dE21[b] if ((0x0001100B >> b) & 1) else -dE21[b]])

    return c


def verify_and_lift_r40_full40r(meta_path: Path, model_path: Path, out_json: Optional[Path] = None) -> dict:
    """Lift a SAT model from `build_r40_full40r_4bp_cnf(..., end_step=28)` to a 100% independently
    verified 40-round SHA-256 Semi-Free-Start collision `(IV_shared, M_L, M_R)`."""
    meta = json.loads(Path(meta_path).read_text())
    named = meta["named"]
    wL_core = [int(x, 16) for x in meta["W_L"]]
    wR_core = [int(x, 16) for x in meta["W_R"]]

    pos_vars = set()
    for ln in Path(model_path).read_text(errors="ignore").splitlines():
        if ln.startswith("v "):
            for tok in ln.split()[1:]:
                iv = int(tok)
                if iv > 0:
                    pos_vars.add(iv)

    def rd(k: str) -> int:
        return sum((1 << b) for b, v in enumerate(named[k]) if v in pos_vars)

    def rd_pair(stem: str) -> Tuple[int, int]:
        if stem in named:
            v = rd(stem)
            return v, v
        return rd(f"{stem}L"), rd(f"{stem}R")

    AL, AR, EL, ER = {}, {}, {}, {}
    for t in range(7, 25):
        AL[t], AR[t] = rd_pair(f"A{t}")
        EL[t], ER[t] = rd_pair(f"E{t}")

    wL = {r: wL_core[r] for r in R40_003_SUPPORT}
    wR = {r: wR_core[r] for r in R40_003_SUPPORT}
    for t in R40_COMMON_9_24:
        wLt = (EL[t] - AL[t - 4] - EL[t - 4] - S1(EL[t - 1]) - ch(EL[t - 1], EL[t - 2], EL[t - 3]) - K40[t]) & M32
        wRt = (ER[t] - AR[t - 4] - ER[t - 4] - S1(ER[t - 1]) - ch(ER[t - 1], ER[t - 2], ER[t - 3]) - K40[t]) & M32
        assert wLt == wRt, f"Common W[{t}] mismatch: {wLt:08x} != {wRt:08x}"
        wL[t] = wR[t] = wLt

    for t in range(24, 15, -1):
        wt_m16 = (wL[t] - s1(wL[t - 2]) - wL[t - 7] - s0(wL[t - 15])) & M32
        wL[t - 16] = wR[t - 16] = wt_m16
    M_L = [wL[r] for r in range(16)]
    M_R = [wR[r] for r in range(16)]
    assert M_L != M_R

    for t in (10, 9):
        t2L = (S0(AL[t - 1]) + maj(AL[t - 1], AL[t - 2], AL[t - 3])) & M32
        t2R = (S0(AR[t - 1]) + maj(AR[t - 1], AR[t - 2], AR[t - 3])) & M32
        t1L, t1R = (AL[t] - t2L) & M32, (AR[t] - t2R) & M32
        aLm4, aRm4 = (EL[t] - t1L) & M32, (ER[t] - t1R) & M32
        eLm4 = (t1L - S1(EL[t - 1]) - ch(EL[t - 1], EL[t - 2], EL[t - 3]) - K40[t] - wL[t]) & M32
        eRm4 = (t1R - S1(ER[t - 1]) - ch(ER[t - 1], ER[t - 2], ER[t - 3]) - K40[t] - wR[t]) & M32
        assert aLm4 == aRm4 and eLm4 == eRm4
        AL[t - 4] = AR[t - 4] = aLm4
        EL[t - 4] = ER[t - 4] = eLm4

    iv_shared = rewind_to_cv({r: AL[r] for r in range(5, 9)}, {r: EL[r] for r in range(5, 9)}, M_L[:9])

    out_L, _, _, exp_L = sha256_40_full(iv_shared, M_L)
    out_R, _, _, exp_R = sha256_40_full(iv_shared, M_R)
    assert out_L == out_R, f"40-round SFS collision check FAILED! {out_L} != {out_R}"
    assert exp_L[29:40] == exp_R[29:40], "Quiet tail 29..39 mismatch!"

    res = {
        "verified_40r_sfs_collision": True,
        "family": "r40-003-full40r",
        "support": list(R40_003_SUPPORT),
        "IV_shared": [f"{x:08x}" for x in iv_shared],
        "M_L": [f"{x:08x}" for x in M_L],
        "M_R": [f"{x:08x}" for x in M_R],
        "output_40r": [f"{x:08x}" for x in out_L],
    }
    if out_json is not None:
        Path(out_json).write_text(json.dumps(res, indent=2) + "\n")
    return res


def run_selftest() -> int:
    rng = random.Random(20261215)
    sched_dir = Path(__file__).resolve().parent.parent / "schedules"
    checked = 0
    for fname in ("r40_003_k29_f40.json", "r40_003_W503.json", "r40_003_W506.json"):
        wL0, wR0 = load_r40_schedule(sched_dir / fname)
        r40_003_core_constants(wL0, wR0)
        actL = {r: wL0[r] for r in R40_003_SUPPORT}
        actR = {r: wR0[r] for r in R40_003_SUPPORT}
        for _ in range(40):
            g = {r: rng.getrandbits(32) for r in R40_FREE_GAUGE_5}
            fL, fR = lift_r40_gauge5_40r(actL, actR, g)
            for r in R40_FREE_GAUGE_5:
                assert fL[r] == fR[r] == g[r]
            for r in range(40):
                if r in R40_003_SUPPORT:
                    assert fL[r] == actL[r] and fR[r] == actR[r]
                else:
                    assert fL[r] == fR[r]
        dw19 = (wL0[19] - wR0[19]) & M32
        tz19 = (dw19 & -dw19).bit_length() - 1 if dw19 else 0
        is_k29_f40 = ((wL0[25] - wR0[25]) & M32) == 0x1C1AEC65 and dw19 == 0xE0000000
        # Verify unlocked W[28] h30/h35 fiber bijection: modifying W[28] along ds1(W[28]) == ds1(W[19])
        # and adjusting W[21] preserves all 40-round r40-003 message-schedule differences.
        dw28 = (wL0[28] - wR0[28]) & M32
        target_ds1 = (s1(wL0[19]) - s1(wR0[19])) & M32
        c21_base = (-s0(wL0[13]) - wL0[12]) & M32
        fiber_checked = 0
        for _ in range(2000):
            cand_w28L = rng.getrandbits(32)
            cand_w28R = (cand_w28L - dw28) & M32
            if ((s1(cand_w28L) - s1(cand_w28R)) & M32) != target_ds1:
                continue
            actL_u = dict(actL)
            actR_u = dict(actR)
            actL_u[28], actR_u[28] = cand_w28L, cand_w28R
            g = {r: rng.getrandbits(32) for r in R40_FREE_GAUGE_5}
            fL, fR = lift_r40_gauge5_40r(actL_u, actR_u, g)
            assert fL[28] == cand_w28L and fR[28] == cand_w28R
            assert fL[21] == fR[21] == ((cand_w28L + c21_base - s1(fL[26])) & M32)
            for r in range(40):
                if r in R40_003_SUPPORT:
                    assert ((fL[r] - fR[r]) & M32) == ((wL0[r] - wR0[r]) & M32)
                else:
                    assert fL[r] == fR[r]
            fiber_checked += 1
            if fiber_checked >= 5:
                break
        assert fiber_checked >= 1, f"{fname}: failed to sample unlocked W[28] fiber"
        for zA, zE, lo20, uw28, k29inv in [
            ((11, 12, 13), (), 0, False, False),
            ((12, 13), (), 0, True, False),
            ((11, 12, 13, 18, 19), (), tz19, True, is_k29_f40),
        ]:
            c = build_r40_full40r_4bp_cnf(
                wL0, wR0, zero_A=zA, end_step=28, zero_E=zE, pin_a20_lo_zero=max(0, lo20),
                unlock_w28=uw28, add_k29_invariants=k29inv,
            )
            assert 20000 <= c.nvars <= 31000, f"{fname} zA={zA}: nvars={c.nvars}"
            assert 115000 <= len(c.clauses) <= 190000, f"{fname} zA={zA}: clauses={len(c.clauses)}"
            assert len(c.q_lines) >= 240, f"{fname} zA={zA}: q_lines={len(c.q_lines)}"
            checked += 1
    print(f"[PASS] R40 r40-003 full40r selftest: 160-bit 5-word gauge + unlocked-W28 fiber & {checked}/{checked} end-to-end 4BP CNFs OK.")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Single-stage 40-round fixed-core r40-003 4BP CNF builder & lifter")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest", help="Verify 160-bit 5-word gauge bijection & end-to-end 4BP CNF build")
    em = sub.add_parser("emit", help="Emit single-stage full40r 4BP CNFs + metadata JSONs")
    em.add_argument("sched_json", type=Path)
    em.add_argument("out_dir", type=Path)
    em.add_argument("--prefix", default="R40_f40")
    lf = sub.add_parser("lift", help="Verify and lift a shaman --model SAT log to a 40-round SFS collision JSON")
    lf.add_argument("meta_json", type=Path)
    lf.add_argument("model_log", type=Path)
    lf.add_argument("out_json", type=Path)
    args = ap.parse_args()

    if args.cmd == "selftest":
        return run_selftest()
    if args.cmd == "lift":
        res = verify_and_lift_r40_full40r(args.meta_json, args.model_log, args.out_json)
        print(f"[PASS] VERIFIED 40-ROUND r40-003 SFS COLLISION -> {args.out_json} (out={res['output_40r'][0]}..{res['output_40r'][-1]})")
        return 0

    wL, wR = load_r40_schedule(args.sched_json)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    dw19 = (wL[19] - wR[19]) & M32
    tz19 = (dw19 & -dw19).bit_length() - 1 if dw19 else 0
    is_k29_f40 = ((wL[25] - wR[25]) & M32) == 0x1C1AEC65 and dw19 == 0xE0000000
    specs = [
        (f"{args.prefix}_full40r_zA11_13",       (11, 12, 13),         (), 0,    28, True,  False),
        (f"{args.prefix}_full40r_zA12_13",       (12, 13),             (), 0,    28, True,  False),
        (f"{args.prefix}_full40r_zA11_13_Z1819", (11, 12, 13, 18, 19), (), tz19, 28, True,  is_k29_f40),
        (f"{args.prefix}_full40r_zA12_13_Z1819", (12, 13, 18, 19),     (), tz19, 28, True,  is_k29_f40),
        (f"{args.prefix}_full40r_zA_none",       (),                   (), 0,    28, True,  False),
    ]
    for name, zA, zE, lo20, es, uw28, k29inv in specs:
        c = build_r40_full40r_4bp_cnf(
            wL, wR, zero_A=zA, end_step=es, zero_E=zE, pin_a20_lo_zero=lo20,
            unlock_w28=uw28, add_k29_invariants=k29inv,
        )
        p = args.out_dir / f"{name}.cnf"
        c.write_with_q(p, order=40, state_steps=es + 1)
        (args.out_dir / f"{name}.meta.json").write_text(json.dumps({
            "name": name,
            "schedule": str(args.sched_json.name),
            "zero_A": list(zA),
            "zero_E": list(zE),
            "pin_a20_lo_zero": lo20,
            "unlock_w28": uw28,
            "add_k29_invariants": k29inv,
            "end_step": es,
            "W_L": [f"{x:08x}" for x in wL],
            "W_R": [f"{x:08x}" for x in wR],
            "named": c.named,
        }, indent=2) + "\n")
        print(f"Wrote {p}: vars={c.nvars}, clauses={len(c.clauses)}, q_lines={len(c.q_lines)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
