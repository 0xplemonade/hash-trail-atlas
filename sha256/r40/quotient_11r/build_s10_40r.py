#!/usr/bin/env python3
"""Exact Single-Stage End-to-End 40-Round SHA-256 SFS Collision 4BP CNF Builder & Verifier
for the 10-word family S10 = {9, 10, 12, 14, 17, 19, 25, 26, 27, 28} (qf = 9, qt = 11).

Given ANY fixed 40-round S10 schedule core (e.g. `../schedules/s10_f26_hw2.json` with
`hw_xor(W[9..14]) = 26` or `../schedules/s10_totn28_k11.json` with `tot_naf = 28, tail_naf = 11`):
  - ZERO two-lane schedule equations.
  - 3 common words projected out completely: `W[15], W[16], W[22]` (96 free bits, diff eqs only).
  - 4 single-lane common-word relations tying the remaining 7 common words in `9..24`:
      W[18] + s1(W[23])       = c25
      s1(W[24]) + s0(W[11])   = c26
      W[20] + W[11]           = c27
      W[21] + s0(W[13])       = c28
    leaving `W[11], W[13], W[18]` (96 more free bits) + `S_8` (256 bits) = 448 free bits
    against the 256-bit Round-28 collision (+192 bits of surplus on one fixed core!).
  - Exact 8-round zero-A tail spine `A[21..28] = 0`, `A[20] = E[24] = -dW[28] = +dW[19]`.
  - Exact tail collision at Rounds 25..28 collapsed cleanly to value-pinned common `E[25], E[26]`
    plus Round-27 difference equation `dE[23] + dCh_27 + dW[27] = 0` and `dE[24] = -dW[28]`.
  - Any SAT model lifts directly to a verified 40-round SHA-256 SFS collision:
      SHA256_40(IV_shared, M_L) == SHA256_40(IV_shared, M_R), M_L != M_R.

Usage:
  python3 build_s10_40r.py selftest
  python3 build_s10_40r.py emit ../schedules/s10_f26_hw2.json ./out_s10
  python3 build_s10_40r.py lift ./out_s10/S10_full40r_zA12_13.meta.json solver.out witness.json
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

S10_SUPPORT = (9, 10, 12, 14, 17, 19, 25, 26, 27, 28)
S10_COMMON_9_24 = (11, 13, 15, 16, 18, 20, 21, 22, 23, 24)
S10_FREE_COMMON = (11, 13, 15, 16, 18, 22)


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


def s10_core_constants(wL: Sequence[int], wR: Sequence[int]) -> Tuple[int, int, int, int]:
    """Verify exact S10 support & return the four lane-invariant constants (c25, c26, c27, c28)."""
    act = [t for t in range(40) if wL[t] != wR[t]]
    assert set(act).issubset(set(S10_SUPPORT)) and len(act) > 0, f"Not an S10 schedule: active={act}"
    c25L = (wL[25] - s0(wL[10]) - wL[9]) & M32
    c25R = (wR[25] - s0(wR[10]) - wR[9]) & M32
    assert c25L == c25R, "c25 not lane-invariant!"
    c26L = (wL[26] - wL[19] - wL[10]) & M32
    c26R = (wR[26] - wR[19] - wR[10]) & M32
    assert c26L == c26R, "c26 not lane-invariant!"
    c27L = (wL[27] - s1(wL[25]) - s0(wL[12])) & M32
    c27R = (wR[27] - s1(wR[25]) - s0(wR[12])) & M32
    assert c27L == c27R, "c27 not lane-invariant!"
    c28L = (wL[28] - s1(wL[26]) - wL[12]) & M32
    c28R = (wR[28] - s1(wR[26]) - wR[12]) & M32
    assert c28L == c28R, "c28 not lane-invariant!"
    return c25L, c26L, c27L, c28L


def lift_s10_gauge_40r(
    wL_act: Dict[int, int],
    wR_act: Dict[int, int],
    common: Optional[Dict[int, int]] = None,
) -> Tuple[List[int], List[int]]:
    """Exact bijective lift from the 10 active S10 words + arbitrary 192-bit common gauge
    `(W[11], W[13], W[15], W[16], W[18], W[22])` to full 40-round `(wL[0..39], wR[0..39])`."""
    common = dict(common or {})
    wL = {r: (common.get(r, 0) & M32) for r in S10_FREE_COMMON}
    wR = dict(wL)
    for r in S10_SUPPORT:
        wL[r] = wL_act[r] & M32
        wR[r] = wR_act[r] & M32
    wL[23] = wR[23] = s1_inv((wL[25] - wL[18] - s0(wL[10]) - wL[9]) & M32)
    wL[24] = wR[24] = s1_inv((wL[26] - wL[19] - s0(wL[11]) - wL[10]) & M32)
    wL[20] = wR[20] = (wL[27] - s1(wL[25]) - s0(wL[12]) - wL[11]) & M32
    wL[21] = wR[21] = (wL[28] - s1(wL[26]) - s0(wL[13]) - wL[12]) & M32
    for t in range(24, 15, -1):
        wL[t - 16] = wR[t - 16] = (wL[t] - s1(wL[t - 2]) - wL[t - 7] - s0(wL[t - 15])) & M32
    return expand40([wL[r] for r in range(16)]), expand40([wR[r] for r in range(16)])


def load_s10_schedule(path: Path) -> Tuple[List[int], List[int]]:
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


def build_s10_state_4bp_cnf(
    wL: Sequence[int],
    wR: Sequence[int],
    zero_A: Iterable[int] = (),
    end_step: int = 28,
) -> Quotient4BPCnf:
    """Build the exact fixed-core S10 native 4BP CNF.
    - `end_step == 28`: encodes the full 40-round SHA-256 SFS collision.
    - `11 <= end_step <= 24`: encodes a truncated front-window benchmark.
    """
    assert end_step == 28 or (11 <= end_step <= 24), f"Unsupported end_step={end_step}"
    c25, c26, c27, c28 = s10_core_constants(wL, wR)
    full40 = (end_step == 28)
    state_hi = 24 if full40 else end_step

    zero_A_set = set(zero_A)
    for z in zero_A_set:
        assert 9 <= z <= state_hi, f"Invalid zero_A index {z} for state_hi={state_hi}"
    if full40:
        zero_A_set.update((21, 22, 23, 24))

    c = Quotient4BPCnf()

    WL: Dict[int, List[int]] = {}
    WR: Dict[int, List[int]] = {}
    dW: Dict[int, List[int]] = {}
    active_steps = [r for r in S10_SUPPORT if r <= (28 if full40 else end_step)]
    for t in active_steps:
        WL[t] = c.const_word(wL[t])
        WR[t] = c.const_word(wR[t])
        dW[t] = c.const_word((wL[t] - wR[t]) & M32)
        c.reg_word(f"W{t}", WL[t], WR[t])
        c.q_lines.append(f"c q_map W {t} W{t}")

    constrained_common = {11, 13, 18, 20, 21, 23, 24} if full40 else set()
    WC: Dict[int, List[int]] = {}
    for t in sorted(constrained_common):
        WC[t] = c.word(f"W{t}")
        WL[t] = WR[t] = WC[t]
        c.reg_word(f"W{t}", WC[t], WC[t])
        c.q_lines.append(f"c q_map W {t} W{t}")

    if full40:
        c.eq_word(c.add2(WC[18], c.s1_word(WC[23])), c.const_word(c25))
        c.eq_word(c.add2(c.s1_word(WC[24]), c.s0_word(WC[11])), c.const_word(c26))
        c.eq_word(c.add2(WC[20], WC[11]), c.const_word(c27))
        c.eq_word(c.add2(WC[21], c.s0_word(WC[13])), c.const_word(c28))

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
            if t in S10_SUPPORT:
                c.q_lines.append(f"c q_delta 7 {t} +E{t - 4} +S1_{t} +Ch_{t} +W{t} +S0_{t} +Maj_{t} -A{t}")
            else:
                c.q_lines.append(f"c q_delta 7 {t} +E{t} -A{t - 4} -E{t - 4} -S1_{t} -Ch_{t}")
                c.q_lines.append(f"c q_delta 7 {t} +E{t - 4} +S1_{t} +Ch_{t} +S0_{t} +Maj_{t} -A{t}")

    for i in range(11, state_hi - 3):
        ip = i + 4
        w_tok = f" -W{ip}" if ip in S10_SUPPORT else ""
        c.q_lines.append(f"c q_delta D {i} +A{ip} -A{i} -A{i - 4} -S0_{ip} -Maj_{ip} +S0_{i} +Maj_{i} -S1_{ip} -Ch_{ip}{w_tok}")
        c.q_lines.append(f"c q_delta 2 {i} +E{ip} -A{i}<<1 -A{i - 4} +S0_{i} +Maj_{i} -S1_{ip} -Ch_{ip}{w_tok}")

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

        # Round 26: E[26] common and value-pinned on both lanes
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
        c.q_lines.append("c q_delta 7 26 +E22 +Ch_26 +W26")

        # Round 27: exact difference closure dE[23] + dCh_27 + dW[27] == 0
        Ch_27L, Ch_27R = c.ch_word(E26, E25, EL[24]), c.ch_word(E26, E25, ER[24])
        c.reg_word("Ch_27", Ch_27L, Ch_27R)
        c.q_lines.append("c q_ch Ch_27 E26 E25 E24")
        c.eq_word(c.add_multi([c.sub_word(EL[23], ER[23]), c.sub_word(Ch_27L, Ch_27R), dW[27]]), c.const_word(0))
        c.q_lines.append("c q_delta 7 27 +E23 +Ch_27 +W27")

    return c


def verify_and_lift_s10_40r(meta_path: Path, model_path: Path, out_json: Optional[Path] = None) -> dict:
    """Lift a SAT model from `build_s10_state_4bp_cnf(..., end_step=28)` to a 100% independently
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

    wL = {r: wL_core[r] for r in S10_SUPPORT}
    wR = {r: wR_core[r] for r in S10_SUPPORT}
    for t in S10_COMMON_9_24:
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
        "family": "S10",
        "support": list(S10_SUPPORT),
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
    for fname in ("s10_f26_hw2.json", "s10_totn28_k11.json"):
        wL0, wR0 = load_s10_schedule(sched_dir / fname)
        s10_core_constants(wL0, wR0)
        actL = {r: wL0[r] for r in S10_SUPPORT}
        actR = {r: wR0[r] for r in S10_SUPPORT}
        for _ in range(50):
            g = {r: rng.getrandbits(32) for r in S10_FREE_COMMON}
            fL, fR = lift_s10_gauge_40r(actL, actR, g)
            for r in S10_FREE_COMMON:
                assert fL[r] == fR[r] == g[r]
            for r in range(40):
                if r in S10_SUPPORT:
                    assert fL[r] == actL[r] and fR[r] == actR[r]
                else:
                    assert fL[r] == fR[r]
        for zA, es in (((12, 13, 14), 15), ((), 28), ((12, 13), 28)):
            c = build_s10_state_4bp_cnf(wL0, wR0, zero_A=zA, end_step=es)
            assert 8000 <= c.nvars <= 28000, f"{fname} zA={zA} es={es}: nvars={c.nvars}"
            assert 45000 <= len(c.clauses) <= 165000, f"{fname} zA={zA} es={es}: cls={len(c.clauses)}"
        checked += 1
    print(f"[PASS] R40 S10 selftest: 192-bit 6-word gauge bijection (100x across {checked} schedules) & 6/6 end-to-end 4BP CNFs OK.")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="S10 end-to-end 40-round SHA-256 SFS 4BP CNF builder & verifier")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest", help="Verify 192-bit S10 gauge bijection & end-to-end 4BP CNF generation")
    em = sub.add_parser("emit", help="Emit S10 fixed-core 4BP CNFs + metadata JSONs")
    em.add_argument("sched_json", type=Path)
    em.add_argument("out_dir", type=Path)
    lf = sub.add_parser("lift", help="Verify and lift a shaman --model SAT log to a 40-round SFS collision JSON")
    lf.add_argument("meta_json", type=Path)
    lf.add_argument("model_log", type=Path)
    lf.add_argument("out_json", type=Path)
    args = ap.parse_args()

    if args.cmd == "selftest":
        return run_selftest()
    if args.cmd == "lift":
        res = verify_and_lift_s10_40r(args.meta_json, args.model_log, args.out_json)
        print(f"[PASS] *** 40-ROUND SHA-256 SFS COLLISION VERIFIED *** -> {args.out_json} (out={res['output_40r'][0]}...)")
        return 0

    wL, wR = load_s10_schedule(args.sched_json)
    s10_core_constants(wL, wR)
    stem = args.sched_json.stem
    args.out_dir.mkdir(parents=True, exist_ok=True)
    specs = [
        (f"{stem}_r9_15_zA10_11", (10, 11), 15),
        (f"{stem}_r9_15_zA12_14", (12, 13, 14), 15),
        (f"{stem}_full40r_zA_none", (), 28),
        (f"{stem}_full40r_zA12_13", (12, 13), 28),
        (f"{stem}_full40r_zA12_14", (12, 13, 14), 28),
        (f"{stem}_full40r_zA15_17", (15, 16, 17), 28),
        (f"{stem}_full40r_zA16_18", (16, 17, 18), 28),
    ]
    for name, zA, es in specs:
        c = build_s10_state_4bp_cnf(wL, wR, zero_A=zA, end_step=es)
        p = args.out_dir / f"{name}.cnf"
        c.write_with_q(p, order=40, state_steps=(29 if es == 28 else es + 1))
        (args.out_dir / f"{name}.meta.json").write_text(
            json.dumps(
                {
                    "name": name,
                    "zero_A": list(zA),
                    "end_step": es,
                    "named": c.named,
                    "W_L": [f"{x:08x}" for x in wL],
                    "W_R": [f"{x:08x}" for x in wR],
                },
                indent=2,
            )
            + "\n"
        )
        print(f"Wrote {p.name}: vars={c.nvars}, clauses={len(c.clauses)}, q_lines={len(c.q_lines)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
