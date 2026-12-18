#!/usr/bin/env python3
"""
Standalone Compact / Bridged Wave-14 Quotient-4BP CNF & GPU-DPLL Spec Builder for:
  1. K_31-CH18-V5 RK elim6w (W[11] + T26 stripped -> +4,000x core density, 2^-63.77 tail,
     free_A1011, free_dw9, 8-branch free_dw12, 8-sign free_s15, optional hw(xE9) <= 12)
  2. Track 1B S=24..28 Patched (Steps 19..21 exact, hflip=False, A17[25..26] free,
     bit-6 unlocked in xE17, hw(xE17) in [5,7], hw(xE9) <= 11, optional BC3 & E18[25]==0,
     free_dw9, modular_w12)
  3. Three Patched Non-H-Flip GPU-DPLL --s21 .spec files (Z0, Z1, and pinned 0x01064841)

All emitted CNFs:
  - Use unit-clause q_words for constants (zero c q_const L/R sign ambiguity across all shaman builds)
  - Include native Wave-12 QS annotations (c q_s0 / c q_s1 + w-elim q_deltas)
  - Include the 3 cross-4-round double-eliminated c q_delta 7 bridges (9<->13, 10<->14, 11<->15)
    for shaman@816f26e+ (--joint-delta / --gauss-stride2 / --share=10)
  - Emit lift_dc_pruned.py-compatible .meta.json files

Usage:
  python3 build_r39_ch18v5_and_w14_q4bp.py selftest
  python3 build_r39_ch18v5_and_w14_q4bp.py emit ./out_dir [--no-bridges] [--specs]
"""
from __future__ import annotations

import argparse
import json
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import build_r39_hflip_and_b29_q4bp as COMP  # noqa: E402

M = 0xFFFFFFFF
H = 1 << 31
Z0 = 0x06020000
Y0 = 0x00100040
DW12_BASE = 0xFFDFB000
XM = 0x14044AA8
BITS9 = (3, 5, 7, 9, 11, 14, 18, 26, 28)

CH18V5 = dict(
    E17=0x00084801,
    F17=0x01000000,
    E16=0x02085A01,
    F16=0x01100000,
    DA15=0x1FF40240,
    DE15=0xE0F45801,
)


def s0_word_compact(c: COMP.CompactQuotient4BPCnf, W: Sequence[int]) -> List[int]:
    out = []
    for b in range(32):
        taps = COMP.s0_bit_taps(b)
        if len(taps) == 3:
            out.append(c.xor3(W[taps[0]], W[taps[1]], W[taps[2]]))
        else:
            out.append(c.xor2(W[taps[0]], W[taps[1]]))
    return out


def s1_word_compact(c: COMP.CompactQuotient4BPCnf, W: Sequence[int]) -> List[int]:
    out = []
    for b in range(32):
        taps = COMP.s1_bit_taps(b)
        if len(taps) == 3:
            out.append(c.xor3(W[taps[0]], W[taps[1]], W[taps[2]]))
        else:
            out.append(c.xor2(W[taps[0]], W[taps[1]]))
    return out


def ensure_sigma_direct(c: COMP.CompactQuotient4BPCnf, kind: str, out_name: str, in_name: str) -> None:
    oL_pos, oR_pos, _ = c.q_pos_words[out_name]
    iL_pos, iR_pos, _ = c.q_pos_words[in_name]
    for s in (0, 1):
        in_p = iL_pos if s == 0 else iR_pos
        out_p = oL_pos if s == 0 else oR_pos
        if s == 1 and oL_pos == oR_pos and iL_pos == iR_pos:
            continue
        for j in range(32):
            taps = COMP.s0_bit_taps(j) if kind == "s0" else COMP.s1_bit_taps(j)
            if len(taps) == 3:
                c.assert_xor3_eq(in_p[taps[0]], in_p[taps[1]], in_p[taps[2]], out_p[j])
            else:
                c.assert_xor2_eq(in_p[taps[0]], in_p[taps[1]], out_p[j])


def make_pin_lr_pair(
    c: COMP.CompactQuotient4BPCnf, name: str, valL: int, valR: int, lock_common_mask: int = 0
) -> Tuple[List[int], List[int]]:
    WL: List[int] = []
    WR: List[int] = []
    for b in range(32):
        bl = (valL >> b) & 1
        br = (valR >> b) & 1
        if bl != br:
            WL.append(COMP.ONE if bl else COMP.ZERO)
            WR.append(COMP.ONE if br else COMP.ZERO)
        elif (lock_common_mask >> b) & 1:
            bit = COMP.ONE if bl else COMP.ZERO
            WL.append(bit)
            WR.append(bit)
        else:
            v = c.var()
            WL.append(v)
            WR.append(v)
    c.named[f"{name}L"] = WL
    c.named[f"{name}R"] = WR
    return WL, WR


def make_sparse_bit_word(bit_lits: Dict[int, int]) -> List[int]:
    w = [COMP.ZERO] * 32
    for b, lit in bit_lits.items():
        w[b] = lit
    return w


def reg_const_word(c: COMP.CompactQuotient4BPCnf, name: str, val_rl: int) -> None:
    """Register constant difference (R - L = val_rl) as a normal c q_word backed by unit-clause vars."""
    wL = [COMP.ZERO] * 32
    wR = [COMP.ONE if ((val_rl >> b) & 1) else COMP.ZERO for b in range(32)]
    c.reg_word(name, wL, wR)


def sum4_csa_compact(
    c: COMP.CompactQuotient4BPCnf,
    E: Sequence[int],
    negA: Sequence[int],
    S0v: Sequence[int],
    Majv: Sequence[int],
) -> List[int]:
    """Compute E - A + S0 + Maj (mod 2^32) via two 3:2 CSA layers + one 32-bit ripple adder."""
    s1 = [c.xor3(-negA[i], S0v[i], Majv[i]) for i in range(32)]
    c1 = [COMP.ONE] + [c.maj3(-negA[i], S0v[i], Majv[i]) for i in range(31)]
    s2 = [c.xor3(E[i], s1[i], c1[i]) for i in range(32)]
    c2 = [COMP.ZERO] + [c.maj3(E[i], s1[i], c1[i]) for i in range(31)]
    out = []
    carry = COMP.ZERO
    for i in range(32):
        out.append(c.xor3(s2[i], c2[i], carry))
        if i < 31:
            carry = c.maj3(s2[i], c2[i], carry)
    return out


def add_e18z_guards_exact(
    c: COMP.CompactQuotient4BPCnf,
    A14: Sequence[int],
    A15: Sequence[int],
    A16: Sequence[int],
    A17: Sequence[int],
    guard_bit25: bool = True,
) -> None:
    """Exact Step-18 carry-highway guards WITHOUT locking A17[25] or A17[26]:
      - Bit 17 (always, +5.40b): c18[16] == 0 and c18[17] == A17[17]
      - Bit 25 (optional, +0.52b): c18[24] == 0 and c18[25] == A17[25]
    where c18 = S0(A17) + maj(A17, A16, A15) - A14 (mod 2^26).
    """
    nb = 26 if guard_bit25 else 18
    s0_17 = c.S0_word(A17)[:nb]
    mj18 = [c.maj3(A17[i], A16[i], A15[i]) for i in range(nb)]
    neg_a14 = [-A14[i] for i in range(nb)]
    ps = []
    pc = [COMP.ONE]
    for i in range(nb):
        ps.append(c.xor3(s0_17[i], mj18[i], neg_a14[i]))
        if i < nb - 1:
            pc.append(c.maj3(s0_17[i], mj18[i], neg_a14[i]))
    carry = COMP.ZERO
    c18 = []
    for i in range(nb):
        c18.append(c.xor3(ps[i], pc[i], carry))
        if i < nb - 1:
            carry = c.maj3(ps[i], pc[i], carry)
    c.add_clause([-c18[16]])
    c.eq(c18[17], A17[17])
    if guard_bit25:
        c.add_clause([-c18[24]])
        c.eq(c18[25], A17[25])


def add_cap_max_vec(c: COMP.CompactQuotient4BPCnf, vec: Sequence[int], cap: Optional[int]) -> None:
    if cap is None:
        return
    ones = sum(1 for x in vec if x == COMP.ONE)
    vars_d = [x for x in vec if x not in (COMP.ZERO, COMP.ONE)]
    rem = cap - ones
    if rem < 0:
        c.clauses.append([])
    elif rem < len(vars_d):
        COMP.add_sinz_at_most_k(c, vars_d, rem)


def add_cap_min_vec(c: COMP.CompactQuotient4BPCnf, vec: Sequence[int], kmin: Optional[int]) -> None:
    if kmin is None or kmin <= 0:
        return
    ones = sum(1 for x in vec if x == COMP.ONE)
    vars_d = [x for x in vec if x not in (COMP.ZERO, COMP.ONE)]
    need = kmin - ones
    if need <= 0:
        return
    if need > len(vars_d):
        c.clauses.append([])
    else:
        COMP.add_sinz_at_most_k(c, [-x for x in vars_d], len(vars_d) - need)


def _parse_simple_qdelta(line: str) -> Optional[Tuple[str, int, List[Tuple[int, str]]]]:
    toks = line.split()
    if len(toks) < 6 or toks[0] != "c" or toks[1] != "q_delta":
        return None
    kind = toks[2]
    try:
        step = int(toks[3])
    except ValueError:
        return None
    terms: List[Tuple[int, str]] = []
    for tok in toks[4:]:
        if len(tok) < 2 or tok[0] not in ("+", "-") or "<<" in tok:
            return None
        sgn = 1 if tok[0] == "+" else -1
        terms.append((sgn, tok[1:]))
    return kind, step, terms


def derive_cross4_bridges(
    comments: Sequence[str],
    known_syms: set[str],
    pairs: Sequence[Tuple[int, int]] = ((9, 13), (10, 14), (11, 15)),
) -> List[str]:
    """Derive exact cross-4-round double-eliminated c q_delta 7 bridges (eliminating A[t-4] & E[t-4])
    by algebraic elimination of E[t-4] directly from verified c q_delta lines already in the CNF.
    """
    parsed: List[Tuple[str, int, List[Tuple[int, str]]]] = []
    for cm in comments:
        p = _parse_simple_qdelta(cm)
        if p is not None:
            parsed.append(p)
    existing = set(comments)
    bridges: List[str] = []
    for src, dst in pairs:
        e_sym = f"E{src}"
        a_src = f"A{src}"
        a_dst = f"A{dst}"
        e_dst = f"E{dst}"
        eq_e: Optional[List[Tuple[int, str]]] = None
        eq_a: Optional[List[Tuple[int, str]]] = None
        for kind, step, terms in parsed:
            syms = {s for _, s in terms}
            if step == src and e_sym in syms and a_src not in syms and a_dst not in syms and e_dst not in syms:
                if eq_e is None or len(terms) < len(eq_e):
                    eq_e = terms
            if kind == "7" and step == dst and a_dst in syms and e_sym in syms and a_src not in syms and e_dst not in syms:
                if eq_a is None or len(terms) < len(eq_a):
                    eq_a = terms
        if eq_e is None or eq_a is None:
            continue
        ce_in_e = dict((s, coeff) for coeff, s in eq_e)[e_sym]
        ce_in_a = dict((s, coeff) for coeff, s in eq_a)[e_sym]
        ca_in_a = dict((s, coeff) for coeff, s in eq_a)[a_dst]
        s_a = ca_in_a
        s_e = -(s_a * ce_in_a) * ce_in_e
        coeffs: Dict[str, int] = {}
        order: List[str] = [a_dst]
        for _, s in eq_e:
            if s != e_sym and s not in order:
                order.append(s)
        for _, s in eq_a:
            if s != e_sym and s not in order:
                order.append(s)
        for coeff, s in eq_a:
            coeffs[s] = coeffs.get(s, 0) + s_a * coeff
        for coeff, s in eq_e:
            coeffs[s] = coeffs.get(s, 0) + s_e * coeff
        if coeffs.get(e_sym, 0) != 0 or coeffs.get(a_dst, 0) != 1:
            continue
        out_terms: List[Tuple[int, str]] = []
        ok = True
        for s in order:
            coeff = coeffs.get(s, 0)
            if coeff == 0:
                continue
            if coeff not in (-1, 1) or s not in known_syms:
                ok = False
                break
            out_terms.append((coeff, s))
        if not ok or not (2 <= len(out_terms) <= 10):
            continue
        line = f"c q_delta 7 {dst} " + " ".join(f"{'+' if coeff > 0 else '-'}{s}" for coeff, s in out_terms)
        if line not in existing and line not in bridges:
            bridges.append(line)
    return bridges


def inject_cross4_bridges(cnf_path: Path) -> Tuple[int, int, int]:
    """Append the 3 exact cross-4-round double-eliminated c q_delta 7 bridges (9<->13, 10<->14, 11<->15)."""
    comments, nvars, clauses, _ = COMP.parse_cnf(cnf_path)
    known_syms: set[str] = set()
    for cm in comments:
        toks = cm.split()
        if len(toks) >= 3 and toks[0] == "c" and toks[1] in ("q_word", "q_const"):
            known_syms.add(toks[2])
    bridges = derive_cross4_bridges(comments, known_syms)
    if bridges:
        comments = list(comments) + bridges
        COMP.write_cnf(cnf_path, comments, nvars, clauses)
    return nvars, len(clauses), len(bridges)


def build_w14_t1b(
    name: str,
    out_dir: Path,
    hw_e17_min: int = 5,
    hw_e17_max: int = 7,
    hw_e16_cap: int = 6,
    hw_e15_cap: int = 6,
    r2m_cap: Optional[int] = 11,
    bc_cap: Optional[int] = 3,
    e18_bit25_guard: bool = True,
    lock_dw9: Optional[int] = None,
    modular_w12: bool = True,
    with_bridges: bool = True,
) -> Tuple[Path, Path, int, int, int]:
    """Patched Wave-14 Track 1B CNF (Steps 9..18 + exact Steps 19..21 + Wave-12 QS + 3 cross-4-round bridges)."""
    c = COMP.CompactQuotient4BPCnf()
    AL, AR, EL, ER, WL, WR = {}, {}, {}, {}, {}, {}
    dE_sym: Dict[int, List[int]] = {}
    dA18 = H
    dW24 = Z0
    Z_std = (-dW24) & M
    dA16_val = Z_std
    elim_w_steps = {10, 11, 13, 14, 15, 18}

    WL[16], WR[16] = COMP.make_compact_xor_flip_pair(c, "W16", (28, 24, 13))
    c.reg_word("W16", WL[16], WR[16])
    c.q_lines.append("c q_map W 16 W16")

    WL[17], WR[17] = COMP.make_compact_xor_flip_pair(c, "W17", (31,))
    c.reg_word("W17", WL[17], WR[17])
    c.q_lines.append("c q_map W 17 W17")

    if lock_dw9 is not None:
        found = None
        for b28 in (0, 1):
            for b24 in (0, 1):
                for b13 in (0, 1):
                    v = sum((-(1 << b) if sb else (1 << b)) for b, sb in ((28, b28), (24, b24), (13, b13))) & M
                    if v == (lock_dw9 & M):
                        found = {28: b28, 24: b24, 13: b13}
        if found is None:
            raise ValueError(f"Unsupported lock_dw9=0x{lock_dw9:08x}")
        for b, sb in found.items():
            c.add_clause([WL[16][b] if sb else -WL[16][b]])

    for b, rhs in ((27, 1), (25, 0), (17, 1)):
        c.add_xor_clauses([WL[16][t] for t in COMP.s0_bit_taps(b)], rhs)
    for b in (28, 24, 13):
        c.add_xor_clauses([WL[17][t] for t in COMP.s0_bit_taps(b)] + [WL[16][b]], 1)

    if modular_w12:
        WL[12], WR[12] = c.word("W12L"), c.word("W12R")
        c.reg_word("W12", WL[12], WR[12])
        c.q_lines.append("c q_map W 12 W12")
        s1_17L = s1_word_compact(c, WL[17])
        s1_17R = [(-s1_17L[j] if j in (12, 14, 21) else s1_17L[j]) for j in range(32)]
        c.eq_sum([WR[12], s1_17R], [WL[12], s1_17L])
        s0_12L = s0_word_compact(c, WL[12])
        s0_12R = s0_word_compact(c, WR[12])
        s1_16L = s1_word_compact(c, WL[16])
        s1_16R = [(-s1_16L[j] if j in COMP.BITS9 else s1_16L[j]) for j in range(32)]
        c.eq_sum([s0_12R, s1_16L], [s0_12L, s1_16R])
        dw11_neg = {j: -s1_16L[j] for j in COMP.BITS9}
    else:
        WL[12], WR[12] = COMP.make_compact_xor_flip_pair(c, "W12", (21, 14, 12))
        c.reg_word("W12", WL[12], WR[12])
        c.q_lines.append("c q_map W 12 W12")
        for b in (21, 14, 12):
            c.add_xor_clauses([WL[12][b]] + [WL[17][t] for t in COMP.s1_bit_taps(b)], 1)
        dw11_neg = {}
        for j in COMP.BITS9:
            t16 = [WL[16][t] for t in COMP.s1_bit_taps(j)]
            t12 = [WL[12][t] for t in COMP.s0_bit_taps(j)]
            p16 = c.xor3(t16[0], t16[1], t16[2]) if len(t16) == 3 else c.xor2(t16[0], t16[1])
            if len(t12) == 3:
                c.assert_xor3_eq(t12[0], t12[1], t12[2], p16)
            else:
                c.assert_xor2_eq(t12[0], t12[1], p16)
            dw11_neg[j] = -p16

    dW11L, dW11R = COMP.make_compact_parity_sign_word(c, "dW11_free", dw11_neg)
    dW9L, dW9R = COMP.make_compact_parity_sign_word(c, "dW9_free", {28: WL[16][28], 24: WL[16][24], 13: WL[16][13]})

    for r in (6, 7):
        AL[r] = AR[r] = c.word(f"A{r}")
        c.reg_word(f"A{r}", AL[r], AR[r])
        c.q_lines.append(f"c q_map A {r+4} A{r}")
        if r != 6:
            EL[r] = ER[r] = c.word(f"E{r}")
            c.reg_word(f"E{r}", EL[r], ER[r])
            c.q_lines.append(f"c q_map E {r+4} E{r}")

    AL[8], AR[8] = COMP.make_compact_xor_flip_pair(c, "A8", (31,))
    c.reg_word("A8", AL[8], AR[8])
    c.q_lines.append("c q_map A 12 A8")
    EL[8], ER[8] = COMP.make_compact_xor_flip_pair(c, "E8", (31,))
    c.reg_word("E8", EL[8], ER[8])
    c.q_lines.append("c q_map E 12 E8")

    s25_neg = c.xor3(EL[8][31], EL[8][4], EL[8][18])
    s20_neg = c.xor3(EL[8][26], EL[8][31], EL[8][13])
    s6_neg = c.xor3(EL[8][12], EL[8][17], EL[8][31])
    c31 = c.var()
    t29_neg = c.xor3(AL[8][31], AL[8][10], AL[8][19])
    t18_neg = c.xor3(AL[8][20], AL[8][31], AL[8][8])
    t9_neg = c.xor3(AL[8][11], AL[8][22], AL[8][31])
    m31 = c.xor2(AL[7][31], AL[6][31])

    EL[9] = c.word("E9L")
    ER[9] = list(EL[9][:6]) + [-EL[9][6]] + [c.var() for _ in range(7, 32)]
    AL[9] = c.word("A9L")
    AR[9] = list(AL[9][:6]) + [-AL[9][6]] + [c.var() for _ in range(7, 32)]
    c.reg_word("A9", AL[9], AR[9])
    c.q_lines.append("c q_map A 13 A9")
    dE_sym[9] = c.reg_word("E9", EL[9], ER[9])
    c.q_lines.append("c q_map E 13 E9")

    S1_8dL, S1_8dR = COMP.make_compact_parity_sign_word(c, "S1_8d", {25: s25_neg, 20: s20_neg, 6: s6_neg})
    Ch_8dL, Ch_8dR = COMP.make_compact_bit31_flag_word(c, "Ch_8d", c31)
    c.eq_sum([ER[9], S1_8dL, dW9L], [EL[9], S1_8dR, Ch_8dR, dW9R])
    S0_8dL, S0_8dR = COMP.make_compact_parity_sign_word(c, "S0_8d", {29: t29_neg, 18: t18_neg, 9: t9_neg})
    Mj_8dL, Mj_8dR = COMP.make_compact_bit31_flag_word(c, "Mj_8d", m31)
    c.eq_sum([AR[9], EL[9], S0_8dL], [AL[9], ER[9], S0_8dR, Mj_8dR])

    # Bit 6 UNLOCKED; only bit 20 forbidden in allow_e17
    allow_e17 = set(range(32)) - {20}
    for r in range(10, 18):
        if r == 17:
            AL[17] = AR[17] = c.word("A17")
        elif r == 16:
            AL[16], AR[16] = COMP.make_compact_dual_zc(c, "A16", hflip=False)
        else:
            AL[r] = c.word(f"A{r}L")
            AR[r] = c.word(f"A{r}R")
        c.reg_word(f"A{r}", AL[r], AR[r])
        c.q_lines.append(f"c q_map A {r+4} A{r}")

        if r == 17:
            EL[17] = c.word("E17L")
            ER[17] = [c.var() if b in allow_e17 else EL[17][b] for b in range(32)]
        else:
            EL[r] = c.word(f"E{r}L")
            ER[r] = c.word(f"E{r}R")
        dE_sym[r] = c.reg_word(f"E{r}", EL[r], ER[r])
        c.q_lines.append(f"c q_map E {r+4} E{r}")

    c.eq(AL[17][31], AL[16][31])
    add_e18z_guards_exact(c, AL[14], AL[15], AL[16], AL[17], guard_bit25=e18_bit25_guard)

    add_cap_max_vec(c, dE_sym[9], r2m_cap)
    if bc_cap is not None:
        maj9_bc = [c.maj3(AL[8][i], AL[7][i], AL[6][i]) for i in range(32)]
        A5_bc = sum4_csa_compact(c, EL[9], AL[9], c.S0_word(AL[8]), maj9_bc)
        maj8_bc = [c.maj3(AL[7][i], AL[6][i], A5_bc[i]) for i in range(32)]
        A4_bc = sum4_csa_compact(c, EL[8], AL[8], c.S0_word(AL[7]), maj8_bc)
        maj7_bc = [c.maj3(AL[6][i], A5_bc[i], A4_bc[i]) for i in range(32)]
        A3_0_bc = sum4_csa_compact(c, EL[7], AL[7], c.S0_word(AL[6]), maj7_bc)
        inv0 = [c.xor3(A4_bc[b], A3_0_bc[b], EL[8][b]) for b in range(32)]
        bad_const = [(-inv0[b] if b in BITS9 else c.and2(dE_sym[9][b], -inv0[b])) for b in range(32)]
        add_cap_max_vec(c, bad_const, bc_cap)

    add_cap_max_vec(c, dE_sym[15], hw_e15_cap)
    add_cap_max_vec(c, dE_sym[16], hw_e16_cap)
    add_cap_max_vec(c, dE_sym[17], hw_e17_max)
    add_cap_min_vec(c, dE_sym[17], hw_e17_min)

    for t in range(10, 19):
        MajL = c.maj_word(AL[t - 1], AL[t - 2], AL[t - 3])
        MajR = c.maj_word(AR[t - 1], AR[t - 2], AR[t - 3])
        c.reg_word(f"Maj_{t}", MajL, MajR)
        c.q_lines.append(f"c q_maj Maj_{t} A{t-1} A{t-2} A{t-3}")
        c.ensure_bitslice_direct("maj", f"Maj_{t}", (f"A{t-1}", f"A{t-2}", f"A{t-3}"))
        if t == 18:
            c.eq_sum([AR[14], MajL], [AL[14], MajR], rhs_const=dA18)
            Maj18L, Maj18R = MajL, MajR
        else:
            S0L = c.S0_word(AL[t - 1])
            S0R = c.S0_word(AR[t - 1])
            c.reg_word(f"S0_{t}", S0L, S0R)
            c.q_lines.append(f"c q_S0 S0_{t} A{t-1}")
            c.ensure_bitslice_direct("S0", f"S0_{t}", (f"A{t-1}",))
            c.eq_sum([AL[t], AL[t - 4]], [EL[t], S0L, MajL])
            c.eq_sum([AR[t], AR[t - 4]], [ER[t], S0R, MajR])
            c.q_lines.append(f"c q_ae {t} A{t} A{t-4} E{t} S0_{t} Maj_{t}")

        S1L = c.S1_word(EL[t - 1])
        S1R = c.S1_word(ER[t - 1])
        c.reg_word(f"S1_{t}", S1L, S1R)
        c.q_lines.append(f"c q_S1 S1_{t} E{t-1}")
        c.ensure_bitslice_direct("S1", f"S1_{t}", (f"E{t-1}",))
        ChL = c.ch_word(EL[t - 1], EL[t - 2], EL[t - 3])
        ChR = c.ch_word(ER[t - 1], ER[t - 2], ER[t - 3])
        c.reg_word(f"Ch_{t}", ChL, ChR)
        c.q_lines.append(f"c q_ch Ch_{t} E{t-1} E{t-2} E{t-3}")
        c.ensure_bitslice_direct("ch", f"Ch_{t}", (f"E{t-1}", f"E{t-2}", f"E{t-3}"))
        if t == 18:
            S1_18L, S1_18R, Ch18L, Ch18R = S1L, S1R, ChL, ChR

        if t in elim_w_steps:
            lhs = [S1L, ChL]
            rhs = [S1R, ChR]
            if t != 18:
                lhs.append(ER[t])
                rhs.append(EL[t])
            if t >= 12:
                lhs.extend([AL[t - 4], EL[t - 4]])
                rhs.extend([AR[t - 4], ER[t - 4]])
            if t == 11:
                lhs.append(dW11L)
                rhs.append(dW11R)
            c.eq_sum(lhs, rhs, rhs_const=(H if t == 10 else 0))
        else:
            c.eq_sum([EL[t]], [AL[t - 4], EL[t - 4], S1L, ChL, WL[t]], rhs_const=COMP.K40[t])
            c.eq_sum([ER[t]], [AR[t - 4], ER[t - 4], S1R, ChR, WR[t]], rhs_const=COMP.K40[t])
            c.q_lines.append(f"c q_ew {t} E{t} A{t-4} E{t-4} S1_{t} Ch_{t} {COMP.K40[t]:08x} W{t}")

    c.eq_sum([ER[14], S1_18R, Ch18R, Maj18R], [EL[14], S1_18L, Ch18L, Maj18L], rhs_const=dA18)

    reg_const_word(c, "C_dW8", H)
    reg_const_word(c, "C_dW10", H)
    reg_const_word(c, "C_dW17", H)
    reg_const_word(c, "C_dA18", dA18)
    reg_const_word(c, "C_Z", Z_std)
    reg_const_word(c, "C_dA16", dA16_val)
    c.q_lines.extend([
        "c q_delta w 9 +E9 -dW9_free -S1_8d -Ch_8d",
        "c q_delta w 9 +A9 -E9 -S0_8d -Mj_8d",
        "c q_delta w 16 +W16 -dW9_free",
        "c q_delta w 17 +W17 -C_dW17",
        "c q_delta w 16 +A16 -C_dA16",
    ])

    def sym_A(r: int) -> Optional[str]:
        if r < 8 or r == 17:
            return None
        if r == 8:
            return "C_dW8"
        if r == 16:
            return "C_dA16"
        if r == 18:
            return "C_dA18"
        return f"A{r}"

    def sym_E(r: int) -> Optional[str]:
        if r < 8 or r == 18:
            return None
        if r == 8:
            return "C_dW8"
        return f"E{r}"

    def sym_W(r: int) -> Optional[str]:
        if r == 10:
            return "C_dW10"
        if r == 11:
            return "dW11_free"
        if r == 12:
            return "W12"
        if r == 16:
            return "W16"
        if r == 17:
            return "C_dW17"
        return None

    def add_qd(kind: str, step: int, terms: Sequence[Tuple[str, Optional[str]]]) -> None:
        toks = [f"{sgn}{nam}" for sgn, nam in terms if nam is not None]
        if len(toks) >= 2:
            c.q_lines.append(f"c q_delta {kind} {step} " + " ".join(toks))

    for t in range(10, 19):
        has_s0 = (t - 1) != 17
        if t == 12:
            add_qd("7", t, [("+", sym_E(t)), ("-", f"S1_{t}"), ("-", f"Ch_{t}"), ("-", sym_W(t))])
        else:
            add_qd("7", t, [("+", sym_E(t)), ("-", sym_A(t - 4)), ("-", sym_E(t - 4)), ("-", f"S1_{t}"), ("-", f"Ch_{t}"), ("-", sym_W(t))])
        add_qd("7", t, [("+", sym_A(t)), ("+", sym_A(t - 4)), ("-", sym_E(t)), ("-", f"S0_{t}" if has_s0 else None), ("-", f"Maj_{t}")])
        add_qd("7", t, [("+", sym_E(t - 4)), ("+", f"S1_{t}"), ("+", f"Ch_{t}"), ("+", sym_W(t)), ("+", f"S0_{t}" if has_s0 else None), ("+", f"Maj_{t}"), ("-", sym_A(t))])
    for t in range(10, 15):
        sa_t = sym_A(t)
        add_qd("2", t, [("+", sym_E(t + 4)), ("-", f"{sa_t}<<1" if sa_t else None), ("-", sym_A(t - 4)), ("+", f"S0_{t}"), ("+", f"Maj_{t}"), ("-", sym_W(t + 4)), ("-", f"S1_{t+4}"), ("-", f"Ch_{t+4}")])
        add_qd("D", t, [("+", sym_A(t + 4)), ("-", sa_t), ("-", sym_A(t - 4)), ("-", f"S0_{t+4}" if (t + 4 != 18) else None), ("-", f"Maj_{t+4}"), ("+", f"S0_{t}"), ("+", f"Maj_{t}"), ("-", f"S1_{t+4}"), ("-", f"Ch_{t+4}"), ("-", sym_W(t + 4))])

    # Exact Steps 19..21 back-boundary
    E18s = c.word("E18_sel")
    c.reg_word("E18_sel", E18s, E18s)
    E19L, E19R = COMP.make_compact_xor_flip_pair(c, "E19_s", (6, 20))
    c.reg_word("E19_s", E19L, E19R)
    E20L, E20R = COMP.make_compact_dual_zc(c, "E20_s", hflip=False)
    c.reg_word("E20_s", E20L, E20R)
    c.q_lines.append("c q_delta w 20 +E20_s -C_Z")

    S1_20L, S1_20R = c.S1_word(E20L), c.S1_word(E20R)
    c.reg_word("S1_20s", S1_20L, S1_20R)
    c.q_lines.append("c q_S1 S1_20s E20_s")
    c.ensure_bitslice_direct("S1", "S1_20s", ("E20_s",))
    Ch21L, Ch21R = c.ch_word(E20L, E19L, E18s), c.ch_word(E20R, E19R, E18s)
    c.reg_word("Ch21s", Ch21L, Ch21R)
    c.q_lines.append("c q_ch Ch21s E20_s E19_s E18_sel")
    c.ensure_bitslice_direct("ch", "Ch21s", ("E20_s", "E19_s", "E18_sel"))
    c.eq_sum([ER[17], S1_20R, Ch21R], [EL[17], S1_20L, Ch21L])
    c.q_lines.append("c q_delta w 17 +E17 +S1_20s +Ch21s")

    S1_19L, S1_19R = c.S1_word(E19L), c.S1_word(E19R)
    c.reg_word("S1_19s", S1_19L, S1_19R)
    c.q_lines.append("c q_S1 S1_19s E19_s")
    c.ensure_bitslice_direct("S1", "S1_19s", ("E19_s",))
    Ch20L, Ch20R = c.ch_word(E19L, E18s, EL[17]), c.ch_word(E19R, E18s, ER[17])
    c.reg_word("Ch20s", Ch20L, Ch20R)
    c.q_lines.append("c q_ch Ch20s E19_s E18_sel E17")
    c.ensure_bitslice_direct("ch", "Ch20s", ("E19_s", "E18_sel", "E17"))
    c.eq_sum([ER[16], S1_19R, Ch20R], [EL[16], S1_19L, Ch20L])
    c.q_lines.append("c q_delta w 16 +E16 +S1_19s +Ch20s")

    s0_bits = {b: c.var() for b in (9, 18, 29)}
    S0dL, S0dR = COMP.make_compact_parity_sign_word(c, "S0d18", s0_bits)
    Ch19L, Ch19R = c.ch_word(E18s, EL[17], EL[16]), c.ch_word(E18s, ER[17], ER[16])
    c.reg_word("Ch19s", Ch19L, Ch19R)
    c.q_lines.append("c q_ch Ch19s E18_sel E17 E16")
    c.ensure_bitslice_direct("ch", "Ch19s", ("E18_sel", "E17", "E16"))
    c.eq_sum([AR[15], E19L, S0dL], [AL[15], E19R, S0dR])
    c.eq_sum([ER[15], Ch19R, S0dR], [EL[15], Ch19L, S0dL])
    c.q_lines.append("c q_delta w 15 +A15 -E19_s -S0d18")
    c.q_lines.append("c q_delta w 15 +E15 +Ch19s +S0d18")
    c.q_lines.append("c q_delta w 15 +A15 +E15 +Ch19s -E19_s")

    out_dir.mkdir(parents=True, exist_ok=True)
    raw_p = out_dir / f"{name}_raw.cnf"
    c.write_with_q(raw_p, order=39, state_steps=19)
    comments, nvars, clauses, _ = COMP.parse_cnf(raw_p)
    prop_u = COMP.extract_propositional_xor_units(clauses)
    final_cls = clauses + [(u,) for u in prop_u]
    cnf_p = out_dir / f"{name}.cnf"
    COMP.write_cnf(cnf_p, comments, nvars, final_cls)
    raw_p.unlink()
    nv, nc = COMP.inject_wave12_qs(cnf_p)
    nbr = 0
    if with_bridges:
        nv, nc, nbr = inject_cross4_bridges(cnf_p)

    vars_map: Dict[str, Dict[str, List[int]]] = {k: {} for k in ("AL", "AR", "EL", "ER", "WL", "WR")}
    for r in range(6, 18):
        aL_p, aR_p, _ = c.q_pos_words[f"A{r}"]
        vars_map["AL"][str(r)] = aL_p
        vars_map["AR"][str(r)] = aR_p
        if r >= 7:
            eL_p, eR_p, _ = c.q_pos_words[f"E{r}"]
            vars_map["EL"][str(r)] = eL_p
            vars_map["ER"][str(r)] = eR_p
    for r in (12, 16, 17):
        wL_p, wR_p, _ = c.q_pos_words[f"W{r}"]
        vars_map["WL"][str(r)] = wL_p
        vars_map["WR"][str(r)] = wR_p

    back_vars = {
        "E18_sel": c.q_pos_words["E18_sel"][0],
        "E19_sL": c.q_pos_words["E19_s"][0],
        "E19_sR": c.q_pos_words["E19_s"][1],
        "E20_sL": c.q_pos_words["E20_s"][0],
        "E20_sR": c.q_pos_words["E20_s"][1],
    }
    meta = {
        "target": name,
        "schedule": "W14_T1B_PATCHED_HW5_7_S21_NEGZ_MODW12",
        "s89elim": True,
        "elim6w": True,
        "free32k": True,
        "pos_z": False,
        "hflip": False,
        "c31_var": int(c._q_pos_var(c31)),
        "tail_log2": -69.5,
        "k": 31,
        "dA18": H,
        "dE18": 0,
        "dW24": Z0,
        "hw_e17_range": [hw_e17_min, hw_e17_max],
        "r2m_cap": r2m_cap,
        "bc_cap": bc_cap,
        "e18_bit17_zero": True,
        "e18_bit25_zero": e18_bit25_guard,
        "bit6_unlocked": True,
        "modular_w12": modular_w12,
        "cross4_bridges": nbr,
        "nvars": nv,
        "nclauses": nc,
        "vars": vars_map,
        "back_vars": back_vars,
    }
    meta_p = out_dir / f"{name}.meta.json"
    meta_p.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return cnf_p, meta_p, nv, nc, nbr


def build_w14_ch18v5_no_t26(
    name: str,
    out_dir: Path,
    r2m_cap: Optional[int] = None,
    relax_kshift: bool = True,
    start_step: int = 9,
    zero_A: Sequence[int] = (),
    dA13_val: Optional[int] = None,
    with_bridges: bool = True,
) -> Tuple[Path, Path, int, int, int]:
    """Patched Wave-14 K_31-CH18-V5 RK CNF with W[11] + T26_top16 STRIPPED (+4,000x density),
    3 cross-4-round bridges, and Dariia Porechna's (@dariolina) 4 verified density/guard catches:
      1. Free AL[17][17,25,26] (8x density).
      2. Dual-ZC A16 via make_compact_dual_zc (adds 0x0a020000 branch, 1.5x density).
      3. Unlock E17[6] (lock_common_mask=0x00100000, keeps E17[20]=0; 2x density at 0.00b Step-20 cost).
      4. 2-bit c18 bit-25 guard (c18[24]==0, c18[25]==A17[25]) under relax_kshift=True (0% dead cores,
         +6x net core space combined with 24x unlocks, median R18 ~2^-9.35 / ~2^-62.3 total tail).
    """
    c = COMP.CompactQuotient4BPCnf()
    AL, AR, EL, ER, WL, WR = {}, {}, {}, {}, {}, {}
    dE_sym: Dict[int, List[int]] = {}
    zero_A_set = set(zero_A)

    e17_v, f17_v = CH18V5["E17"], CH18V5["F17"]
    e16_v, f16_v = CH18V5["E16"], CH18V5["F16"]
    da15_v, de15_v = CH18V5["DA15"], CH18V5["DE15"]
    z_carrier = (-Z0) & M
    da16_val = (-Z0) & M

    AL[6] = AR[6] = c.word("A6")
    AL[7] = AR[7] = c.word("A7")
    EL[7] = ER[7] = c.word("E7")
    c.reg_word("A6", AL[6], AR[6])
    c.q_lines.append("c q_map A 10 A6")
    c.reg_word("A7", AL[7], AR[7])
    c.q_lines.append("c q_map A 11 A7")
    c.reg_word("E7", EL[7], ER[7])
    c.q_lines.append("c q_map E 11 E7")

    AL[8], AR[8] = COMP.make_compact_xor_flip_pair(c, "A8", (31,))
    EL[8], ER[8] = COMP.make_compact_xor_flip_pair(c, "E8", (31,))
    c.reg_word("A8", AL[8], AR[8])
    c.q_lines.append("c q_map A 12 A8")
    c.reg_word("E8", EL[8], ER[8])
    c.q_lines.append("c q_map E 12 E8")

    for r in range(9, 18):
        if r == 17:
            AL[17] = AR[17] = c.word("A17")
        elif r == 16:
            AL[16], AR[16] = COMP.make_compact_dual_zc(c, "A16", hflip=False)
        elif r in zero_A_set:
            AL[r] = AR[r] = c.word(f"A{r}")
        else:
            AL[r], AR[r] = c.word(f"A{r}L"), c.word(f"A{r}R")
        c.reg_word(f"A{r}", AL[r], AR[r])
        c.q_lines.append(f"c q_map A {r+4} A{r}")

    c.eq(AL[17][31], AL[16][31])
    if dA13_val is not None:
        c.eq_sum([AR[13]], [AL[13]], rhs_const=dA13_val & M)

    for r in range(9, 18):
        if r == 17:
            EL[17], ER[17] = make_pin_lr_pair(c, "E17", e17_v, f17_v, lock_common_mask=0x00100000)
        elif r == 16:
            EL[16], ER[16] = make_pin_lr_pair(c, "E16", e16_v, f16_v, lock_common_mask=0)
        else:
            EL[r], ER[r] = c.word(f"E{r}L"), c.word(f"E{r}R")
        dE_sym[r] = c.reg_word(f"E{r}", EL[r], ER[r])
        c.q_lines.append(f"c q_map E {r+4} E{r}")

    add_cap_max_vec(c, dE_sym[9], r2m_cap)

    WL[17], WR[17] = COMP.make_compact_xor_flip_pair(c, "W17", (31,))
    c.reg_word("W17", WL[17], WR[17])
    c.q_lines.append("c q_map W 17 W17")

    WL[16], WR[16] = COMP.make_compact_xor_flip_pair(c, "W16", (28, 24, 13))
    dW9L, dW9R = COMP.make_compact_parity_sign_word(c, "dW9_free", {28: WL[16][28], 24: WL[16][24], 13: WL[16][13]})
    c.reg_word("W16", WL[16], WR[16])
    c.q_lines.append("c q_map W 16 W16")

    WL[12], WR[12] = c.word("W12L"), c.word("W12R")
    c.reg_word("W12", WL[12], WR[12])
    c.q_lines.append("c q_map W 12 W12")

    s0_W16L, s0_W16R = s0_word_compact(c, WL[16]), s0_word_compact(c, WR[16])
    s1_W16L, s1_W16R = s1_word_compact(c, WL[16]), s1_word_compact(c, WR[16])
    s0_W17L, s0_W17R = s0_word_compact(c, WL[17]), s0_word_compact(c, WR[17])
    s1_W17L, s1_W17R = s1_word_compact(c, WL[17]), s1_word_compact(c, WR[17])
    s0_W12L, s0_W12R = s0_word_compact(c, WL[12]), s0_word_compact(c, WR[12])

    for kind, out_nm, in_nm, oL, oR in (
        ("s0", "s0_W16", "W16", s0_W16L, s0_W16R),
        ("s1", "s1_W16", "W16", s1_W16L, s1_W16R),
        ("s0", "s0_W17", "W17", s0_W17L, s0_W17R),
        ("s1", "s1_W17", "W17", s1_W17L, s1_W17R),
        ("s0", "s0_W12", "W12", s0_W12L, s0_W12R),
    ):
        c.reg_word(out_nm, oL, oR)
        c.q_lines.append(f"c q_{kind} {out_nm} {in_nm}")
        ensure_sigma_direct(c, kind, out_nm, in_nm)

    for b, val in ((27, 1), (25, 0), (17, 1)):
        c.add_clause([s0_W16L[b] if val else -s0_W16L[b]])
    for b in (13, 24, 28):
        c.eq(s0_W17L[b], -WL[16][b])
    U12 = make_sparse_bit_word({13: s1_W17L[12], 15: s1_W17L[14], 22: s1_W17L[21]})
    c.eq_sum([WR[12]], [WL[12], U12], rhs_const=DW12_BASE)
    c.eq_sum([s0_W12R, s1_W16L], [s0_W12L, s1_W16R])

    e6_msb = c.var()
    dch9_bit = c.xor2(EL[7][31], e6_msb)
    Ch9dL, Ch9dR = COMP.make_compact_bit31_flag_word(c, "Ch_9d", dch9_bit)
    dmaj9_bit = c.xor2(AL[7][31], AL[6][31])
    Mj9dL, Mj9dR = COMP.make_compact_bit31_flag_word(c, "Mj_9d", dmaj9_bit)
    if start_step <= 9:
        S0_9L, S0_9R = c.S0_word(AL[8]), c.S0_word(AR[8])
        S1_9L, S1_9R = c.S1_word(EL[8]), c.S1_word(ER[8])
        c.reg_word("S0_9", S0_9L, S0_9R)
        c.q_lines.append("c q_S0 S0_9 A8")
        c.ensure_bitslice_direct("S0", "S0_9", ("A8",))
        c.reg_word("S1_9", S1_9L, S1_9R)
        c.q_lines.append("c q_S1 S1_9 E8")
        c.ensure_bitslice_direct("S1", "S1_9", ("E8",))
        c.eq_sum([ER[9], S1_9L, dW9L], [EL[9], S1_9R, Ch9dR, dW9R])
        c.eq_sum([AR[9], EL[9], S0_9L], [AL[9], ER[9], S0_9R, Mj9dR])

    for t in range(max(10, start_step), 18):
        S0L, S0R = c.S0_word(AL[t - 1]), c.S0_word(AR[t - 1])
        c.reg_word(f"S0_{t}", S0L, S0R)
        c.q_lines.append(f"c q_S0 S0_{t} A{t-1}")
        c.ensure_bitslice_direct("S0", f"S0_{t}", (f"A{t-1}",))
        MajL = c.maj_word(AL[t - 1], AL[t - 2], AL[t - 3])
        MajR = c.maj_word(AR[t - 1], AR[t - 2], AR[t - 3])
        c.reg_word(f"Maj_{t}", MajL, MajR)
        c.q_lines.append(f"c q_maj Maj_{t} A{t-1} A{t-2} A{t-3}")
        c.ensure_bitslice_direct("maj", f"Maj_{t}", (f"A{t-1}", f"A{t-2}", f"A{t-3}"))
        c.eq_sum([AL[t], AL[t - 4]], [EL[t], S0L, MajL])
        c.eq_sum([AR[t], AR[t - 4]], [ER[t], S0R, MajR])
        c.q_lines.append(f"c q_ae {t} A{t} A{t-4} E{t} S0_{t} Maj_{t}")

        S1L, S1R = c.S1_word(EL[t - 1]), c.S1_word(ER[t - 1])
        c.reg_word(f"S1_{t}", S1L, S1R)
        c.q_lines.append(f"c q_S1 S1_{t} E{t-1}")
        c.ensure_bitslice_direct("S1", f"S1_{t}", (f"E{t-1}",))
        ChL = c.ch_word(EL[t - 1], EL[t - 2], EL[t - 3])
        ChR = c.ch_word(ER[t - 1], ER[t - 2], ER[t - 3])
        c.reg_word(f"Ch_{t}", ChL, ChR)
        c.q_lines.append(f"c q_ch Ch_{t} E{t-1} E{t-2} E{t-3}")
        c.ensure_bitslice_direct("ch", f"Ch_{t}", (f"E{t-1}", f"E{t-2}", f"E{t-3}"))

        if t == 10:
            c.eq_sum([ER[10], S1L, ChL], [EL[10], S1R, ChR], rhs_const=H)
        elif t == 11:
            c.eq_sum([ER[11], S1L, ChL, s1_W16R], [EL[11], S1R, ChR, s1_W16L])
        elif t in (12, 16, 17):
            c.eq_sum([EL[t]], [AL[t - 4], EL[t - 4], S1L, ChL, WL[t]], rhs_const=COMP.K40[t])
            c.eq_sum([ER[t]], [AR[t - 4], ER[t - 4], S1R, ChR, WR[t]], rhs_const=COMP.K40[t])
            c.q_lines.append(f"c q_ew {t} E{t} A{t-4} E{t-4} S1_{t} Ch_{t} {COMP.K40[t]:08x} W{t}")
        else:
            c.eq_sum([ER[t], AL[t - 4], EL[t - 4], S1L, ChL], [EL[t], AR[t - 4], ER[t - 4], S1R, ChR])

    b29, b18, b9 = c.var(), c.var(), c.var()
    U15 = make_sparse_bit_word({10: b9, 19: b18, 30: b29})
    c.eq_sum([AR[15], U15], [AL[15]], rhs_const=da15_v)
    c.eq_sum([ER[15]], [EL[15], U15], rhs_const=de15_v)

    S1_18L, S1_18R = c.S1_word(EL[17]), c.S1_word(ER[17])
    Ch_18L, Ch_18R = c.ch_word(EL[17], EL[16], EL[15]), c.ch_word(ER[17], ER[16], ER[15])
    c.reg_word("S1_18", S1_18L, S1_18R)
    c.q_lines.append("c q_S1 S1_18 E17")
    c.ensure_bitslice_direct("S1", "S1_18", ("E17",))
    c.reg_word("Ch_18", Ch_18L, Ch_18R)
    c.q_lines.append("c q_ch Ch_18 E17 E16 E15")
    c.ensure_bitslice_direct("ch", "Ch_18", ("E17", "E16", "E15"))

    S0_18 = c.S0_word(AL[17])
    Maj_18L = c.maj_word(AL[17], AL[16], AL[15])
    Maj_18R = c.maj_word(AR[17], AR[16], AR[15])
    c.reg_word("S0_18", S0_18, S0_18)
    c.q_lines.append("c q_S0 S0_18 A17")
    c.ensure_bitslice_direct("S0", "S0_18", ("A17",))
    c.reg_word("Maj_18", Maj_18L, Maj_18R)
    c.q_lines.append("c q_maj Maj_18 A17 A16 A15")
    c.ensure_bitslice_direct("maj", "Maj_18", ("A17", "A16", "A15"))

    c.eq_sum([AR[14], ER[14], S1_18R, Ch_18R], [AL[14], EL[14], S1_18L, Ch_18L])
    c.eq_sum([Maj_18R, AL[14]], [Maj_18L, AR[14]], rhs_const=H)
    c.eq_sum([ER[14], S1_18R, Ch_18R, Maj_18R], [EL[14], S1_18L, Ch_18L, Maj_18L], rhs_const=H)

    if not relax_kshift:
        cin = COMP.ZERO
        for b in range(26):
            sb = c.xor3(S0_18[b], Maj_18L[b], cin)
            c.eq(sb, AL[14][b])
            if b < 25:
                cin = c.maj3(S0_18[b], Maj_18L[b], cin)
    else:
        # Dariia Porechna (@dariolina) catch #4: 2-bit c18 bit-25 guard (c18[24]==0, c18[25]==A17[25])
        # where c18 = S0(A17) + Maj(A17,A16,A15) - A14 (mod 2^26). Eliminates the 1/32 P(R18)=0
        # dead-core cliff (c18[25]!=A17[25] with c18[21..24]=0 under Ch_19 E18[20]=E18[25]=0)
        # and lifts median R18 from ~2^-10.16 to ~2^-9.35 (~2^-62.3 total tail).
        neg_a14 = [-AL[14][i] for i in range(26)]
        ps = []
        pc = [COMP.ONE]
        for i in range(26):
            ps.append(c.xor3(S0_18[i], Maj_18L[i], neg_a14[i]))
            if i < 25:
                pc.append(c.maj3(S0_18[i], Maj_18L[i], neg_a14[i]))
        carry = COMP.ZERO
        c18_bits = []
        for i in range(26):
            c18_bits.append(c.xor3(ps[i], pc[i], carry))
            if i < 25:
                carry = c.maj3(ps[i], pc[i], carry)
        c.add_clause([-c18_bits[24]])
        c.eq(c18_bits[25], AL[17][25])

    reg_const_word(c, "C_H", H)
    reg_const_word(c, "C_ZCAR", z_carrier)
    reg_const_word(c, "C_DA16", da16_val)
    c.q_lines.extend([
        "c q_delta w 31 +s0_W16 -C_ZCAR",
        "c q_delta w 32 +s0_W17 +dW9_free",
        "c q_delta w 19 +s1_W17 +W12",
        "c q_delta w 18 +s1_W16 -s0_W12",
        "c q_delta w 16 +W16 -dW9_free",
        "c q_delta w 17 +W17 -C_H",
        "c q_delta w 16 +A16 -C_DA16",
        "c q_delta w 18 +A14 +E14 +S1_18 +Ch_18",
        "c q_delta w 18 +Maj_18 -A14 -C_H",
        "c q_delta w 18 +E14 +S1_18 +Ch_18 +Maj_18 -C_H",
    ])
    if start_step <= 9:
        c.q_lines.extend([
            "c q_delta w 9 +E9 -S1_9 -Ch_9d -dW9_free",
            "c q_delta w 9 +A9 -E9 -S0_9 -Mj_9d",
        ])
    if start_step <= 10:
        c.q_lines.append("c q_delta w 10 +E10 -S1_10 -Ch_10 -C_H")
    if start_step <= 11:
        c.q_lines.append("c q_delta w 11 +E11 -S1_11 -Ch_11 +s1_W16")

    def sym_A(r: int) -> Optional[str]:
        if r < 8 or r == 17:
            return None
        if r == 8:
            return "C_H"
        if r == 16:
            return "C_DA16"
        if r == 18:
            return "C_H"
        return f"A{r}"

    def sym_E(r: int) -> Optional[str]:
        if r < 8 or r == 18:
            return None
        if r == 8:
            return "C_H"
        return f"E{r}"

    def sym_W_signed(r: int) -> Optional[Tuple[str, str]]:
        if r == 10:
            return ("+", "C_H")
        if r == 11:
            return ("-", "s1_W16")
        if r == 12:
            return ("+", "W12")
        if r == 16:
            return ("+", "W16")
        if r == 17:
            return ("+", "C_H")
        return None

    def flip_sgn(s: str) -> str:
        return "-" if s == "+" else "+"

    def add_qd(kind: str, step: int, terms: Sequence[Tuple[Optional[str], Optional[str]]]) -> None:
        toks = [f"{sgn}{nam}" for sgn, nam in terms if sgn is not None and nam is not None]
        if len(toks) >= 2:
            c.q_lines.append(f"c q_delta {kind} {step} " + " ".join(toks))

    for t in range(max(10, start_step), 18):
        sw = sym_W_signed(t)
        neg_sw = (flip_sgn(sw[0]), sw[1]) if sw else (None, None)
        pos_sw = sw if sw else (None, None)
        if t == 12:
            add_qd("7", t, [("+", sym_E(t)), ("-", f"S1_{t}"), ("-", f"Ch_{t}"), neg_sw])
        else:
            add_qd("7", t, [("+", sym_E(t)), ("-", sym_A(t - 4)), ("-", sym_E(t - 4)), ("-", f"S1_{t}"), ("-", f"Ch_{t}"), neg_sw])
        add_qd("7", t, [("+", sym_A(t)), ("+", sym_A(t - 4)), ("-", sym_E(t)), ("-", f"S0_{t}"), ("-", f"Maj_{t}")])
        add_qd("7", t, [("+", sym_E(t - 4)), ("+", f"S1_{t}"), ("+", f"Ch_{t}"), pos_sw, ("+", f"S0_{t}"), ("+", f"Maj_{t}"), ("-", sym_A(t))])

    for i in range(max(10, start_step), 14):
        ip = i + 4
        sa_i = sym_A(i)
        sw = sym_W_signed(ip)
        neg_sw = (flip_sgn(sw[0]), sw[1]) if sw else (None, None)
        add_qd("2", i, [("+", sym_E(ip)), ("-", f"{sa_i}<<1" if sa_i else None), ("-", sym_A(i - 4)),
                        ("+", f"S0_{i}"), ("+", f"Maj_{i}"), neg_sw, ("-", f"S1_{ip}"), ("-", f"Ch_{ip}")])
        add_qd("D", i, [("+", sym_A(ip)), ("-", sa_i), ("-", sym_A(i - 4)), ("-", f"S0_{ip}"), ("-", f"Maj_{ip}"),
                        ("+", f"S0_{i}"), ("+", f"Maj_{i}"), ("-", f"S1_{ip}"), ("-", f"Ch_{ip}"), neg_sw])

    out_dir.mkdir(parents=True, exist_ok=True)
    raw_p = out_dir / f"{name}_raw.cnf"
    c.write_with_q(raw_p, order=39, state_steps=19)
    comments, nvars, clauses, _ = COMP.parse_cnf(raw_p)
    prop_u = COMP.extract_propositional_xor_units(clauses)
    final_cls = clauses + [(u,) for u in prop_u]
    cnf_p = out_dir / f"{name}.cnf"
    COMP.write_cnf(cnf_p, comments, nvars, final_cls)
    raw_p.unlink()
    nv, nc, nbr = nvars, len(final_cls), 0
    if with_bridges:
        nv, nc, nbr = inject_cross4_bridges(cnf_p)

    vars_map: Dict[str, Dict[str, List[int]]] = {k: {} for k in ("AL", "AR", "EL", "ER", "WL", "WR")}
    for r in range(6, 18):
        aL_p, aR_p, _ = c.q_pos_words[f"A{r}"]
        vars_map["AL"][str(r)] = aL_p
        vars_map["AR"][str(r)] = aR_p
        if r >= 7:
            eL_p, eR_p, _ = c.q_pos_words[f"E{r}"]
            vars_map["EL"][str(r)] = eL_p
            vars_map["ER"][str(r)] = eR_p
    for r in (12, 16, 17):
        wL_p, wR_p, _ = c.q_pos_words[f"W{r}"]
        vars_map["WL"][str(r)] = wL_p
        vars_map["WR"][str(r)] = wR_p

    meta = {
        "target": name,
        "schedule": "W14_CH18V5_RK_NOT26_ELIM6W",
        "s89elim": True,
        "elim6w": True,
        "free32k": True,
        "pos_z": False,
        "hflip": False,
        "c31_var": int(c._q_pos_var(dch9_bit)),
        "tail_log2": -62.30 if relax_kshift else -62.77,
        "k": 31,
        "dA18": H,
        "dE18": 0,
        "dW24": Z0,
        "r2m_cap": r2m_cap,
        "t26_locked": False,
        "relax_kshift": relax_kshift,
        "c18_bit25_guard": True,
        "e17_bit6_unlocked": True,
        "dual_zc_a16": True,
        "a17_free_17_25_26": True,
        "cross4_bridges": nbr,
        "nvars": nv,
        "nclauses": nc,
        "vars": vars_map,
        "back_vars": {},
    }
    meta_p = out_dir / f"{name}.meta.json"
    meta_p.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return cnf_p, meta_p, nv, nc, nbr


def _taps_mask(taps: Sequence[int]) -> int:
    m = 0
    for t in taps:
        m |= 1 << t
    return m


def _mask32_str(chars_lsb: Sequence[str]) -> str:
    if len(chars_lsb) != 32:
        raise ValueError("Expected 32 bit chars")
    return "".join(reversed(chars_lsb))


def build_gpu_spec(
    path: Path,
    title: str,
    dw9_rl: int,
    xe17_pin: Optional[int] = None,
    hw_e17_min: int = 5,
    hw_e17_max: int = 7,
    r2m_cap: int = 11,
) -> Path:
    """Build non-H-Flip Wave-13/14 S21_B31_NEGZ GPU-DPLL .spec (MDIF = L - R, u = +1, n = -1)."""
    dw9_lr = (-dw9_rl) & M
    w9_bits: Dict[int, int] = {}
    for b28 in (0, 1):
        for b24 in (0, 1):
            for b13 in (0, 1):
                v = sum(((1 << b) if sb else -(1 << b)) for b, sb in ((28, b28), (24, b24), (13, b13))) & M
                if v == dw9_lr:
                    w9_bits = {28: b28, 24: b24, 13: b13}
    if not w9_bits:
        raise ValueError(f"Unsupported dw9_rl=0x{dw9_rl:08x}")

    w9_chars = ["-"] * 32
    for b, sb in w9_bits.items():
        w9_chars[b] = "u" if sb else "n"
    w9_str = _mask32_str(w9_chars)
    w11_str = _mask32_str(["x" if ((XM >> b) & 1) else "-" for b in range(32)])
    if xe17_pin is not None:
        e17_str = _mask32_str(["x" if ((xe17_pin >> b) & 1) else "-" for b in range(32)])
    else:
        e17_str = _mask32_str(["-" if b == 20 else "?" for b in range(32)])
    a16_chars = ["-"] * 32
    for b in (25, 26, 27):
        a16_chars[b] = "?"
    a16_chars[17] = "u"
    a16_str = _mask32_str(a16_chars)

    weqs = [
        (16, 1 << 13, w9_bits[13]),
        (16, 1 << 24, w9_bits[24]),
        (16, 1 << 28, w9_bits[28]),
        (16, _taps_mask(COMP.s0_bit_taps(27)), 1),
        (16, _taps_mask(COMP.s0_bit_taps(25)), 0),
        (16, _taps_mask(COMP.s0_bit_taps(17)), 1),
        (17, _taps_mask(COMP.s0_bit_taps(28)), 1 - w9_bits[28]),
        (17, _taps_mask(COMP.s0_bit_taps(24)), 1 - w9_bits[24]),
        (17, _taps_mask(COMP.s0_bit_taps(13)), 1 - w9_bits[13]),
        (8, _taps_mask(COMP.s0_bit_taps(28)), 1 - w9_bits[28]),
        (8, _taps_mask(COMP.s0_bit_taps(24)), 1 - w9_bits[24]),
        (8, _taps_mask(COMP.s0_bit_taps(13)), 1 - w9_bits[13]),
        (10, _taps_mask(COMP.s0_bit_taps(28)), 1 - w9_bits[28]),
        (10, _taps_mask(COMP.s0_bit_taps(24)), 1 - w9_bits[24]),
        (10, _taps_mask(COMP.s0_bit_taps(13)), 1 - w9_bits[13]),
        (9, 1 << 13, w9_bits[13]),
        (9, 1 << 24, w9_bits[24]),
        (9, 1 << 28, w9_bits[28]),
        (9, _taps_mask(COMP.s0_bit_taps(27)), 0),
        (9, _taps_mask(COMP.s0_bit_taps(25)), 1),
        (9, _taps_mask(COMP.s0_bit_taps(17)), 0),
    ]

    lines = [
        f"# {title}",
        "LO 8",
        "HI 18",
        "S21 b31_negz",
        f"MAXHW E 9 {r2m_cap}",
        "MAXHW E 15 6",
        "MAXHW E 16 6",
    ]
    if xe17_pin is None:
        lines.append(f"MINHW E 17 {hw_e17_min}")
        lines.append(f"MAXHW E 17 {hw_e17_max}")
    lines.extend([
        "A  4: --------------------------------",
        "E  4: --------------------------------",
        "A  5: --------------------------------",
        "E  5: --------------------------------",
        "A  6: --------------------------------",
        "E  6: --------------------------------",
        "A  7: --------------------------------",
        "E  7: --------------------------------",
        "A  8: x-------------------------------",
        "E  8: x-------------------------------",
        "A  9: ?????????????????????????x------",
        "E  9: ?????????????????????????x------",
        "A 10: ????????????????????????????????",
        "E 10: ????????????????????????????????",
        "A 11: ????????????????????????????????",
        "E 11: ????????????????????????????????",
        "A 12: ????????????????????????????????",
        "E 12: ????????????????????????????????",
        "A 13: ????????????????????????????????",
        "E 13: ????????????????????????????????",
        "A 14: ????????????????????????????????",
        "E 14: ????????????????????????????????",
        "A 15: ?????????????????????????x------",
        "E 15: ????????????????????????????????",
        f"A 16: {a16_str}",
        "E 16: ????????????????????????????????",
        "A 17: --------------------------------",
        f"E 17: {e17_str}",
        "A 18: x-------------------------------",
        "E 18: --------------------------------",
        "W  8: x-------------------------------",
        f"W  9: {w9_str}",
        "W 10: x-------------------------------",
        f"W 11: {w11_str}",
        "W 12: ????????????????????????????????",
        "W 13: --------------------------------",
        "W 14: --------------------------------",
        "W 15: --------------------------------",
        f"W 16: {w9_str}",
        "W 17: x-------------------------------",
        "W 18: --------------------------------",
        "MDIF W 8 80000000",
        f"MDIF W 9 {dw9_lr:08x}",
        "MDIF W 10 80000000",
        f"MDIF W 16 {dw9_lr:08x}",
        "MDIF W 17 80000000",
        "MDIF A 8 80000000",
        "MDIF E 8 80000000",
        f"MDIF A 16 {Z0:08x}",
        "MDIF A 18 80000000",
    ])
    for widx, mask, rhs in weqs:
        lines.append(f"WEQ {widx} {mask:08x} {rhs}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def emit_all(out_dir: Path, with_bridges: bool = True, emit_specs: bool = False) -> List[Tuple[str, int, int, int]]:
    out_dir.mkdir(parents=True, exist_ok=True)
    results: List[Tuple[str, int, int, int]] = []
    specs = [
        ("w14_CH18V5_RK_noT26_QS", lambda: build_w14_ch18v5_no_t26("w14_CH18V5_RK_noT26_QS", out_dir, r2m_cap=None, with_bridges=with_bridges)),
        ("w14_CH18V5_RK_noT26_r2m12_QS", lambda: build_w14_ch18v5_no_t26("w14_CH18V5_RK_noT26_r2m12_QS", out_dir, r2m_cap=12, with_bridges=with_bridges)),
        ("w14_T1B_hw5_7_E18E25Z_r2m11_BC3_QS", lambda: build_w14_t1b("w14_T1B_hw5_7_E18E25Z_r2m11_BC3_QS", out_dir, r2m_cap=11, bc_cap=3, e18_bit25_guard=True, with_bridges=with_bridges)),
        ("w14_T1B_hw5_7_E18Z_r2m11_openBC_QS", lambda: build_w14_t1b("w14_T1B_hw5_7_E18Z_r2m11_openBC_QS", out_dir, r2m_cap=11, bc_cap=None, e18_bit25_guard=False, with_bridges=with_bridges)),
    ]
    for name, fn in specs:
        _, _, nv, nc, nbr = fn()
        results.append((name, nv, nc, nbr))
    if emit_specs:
        build_gpu_spec(out_dir / "b31_W13_S21_Z0_hw5_7_r2m11.spec", "Wave-14 S21 Z0 hw(E17) in [5,7] r2m<=11", 0xEF002000)
        build_gpu_spec(out_dir / "b31_W13_S21_Z1_hw5_7_r2m11.spec", "Wave-14 S21 Z1 hw(E17) in [5,7] r2m<=11", 0xF1002000)
        build_gpu_spec(out_dir / "b31_W13_S21_01064841_r2m11.spec", "Wave-14 S21 Z0 pinned xE17=0x01064841 r2m<=11", 0xEF002000, xe17_pin=0x01064841)
    return results


def selftest() -> None:
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        res = emit_all(td_p, with_bridges=True, emit_specs=True)
        for name, nv, nc, nbr in res:
            cnf_p = td_p / f"{name}.cnf"
            meta_p = td_p / f"{name}.meta.json"
            comments, p_nv, clauses, _ = COMP.parse_cnf(cnf_p)
            assert p_nv == nv and len(clauses) == nc
            assert nbr == 3, f"{name}: expected 3 cross-4-round bridges, got {nbr}"
            assert not any(cm.startswith("c q_const ") for cm in comments), f"{name}: unexpected c q_const"
            assert any(cm.startswith("c q_s0 ") for cm in comments), f"{name}: missing c q_s0"
            assert any(cm.startswith("c q_s1 ") for cm in comments), f"{name}: missing c q_s1"
            meta = json.loads(meta_p.read_text(encoding="utf-8"))
            assert meta["nvars"] == nv and meta["nclauses"] == nc and meta["cross4_bridges"] == 3
            assert sorted(meta["vars"]["WL"].keys()) == ["12", "16", "17"]
            print(f"  [OK] {name:36s}: vars={nv:6d} clauses={nc:7d} bridges={nbr}")
        for sp in ("b31_W13_S21_Z0_hw5_7_r2m11.spec", "b31_W13_S21_Z1_hw5_7_r2m11.spec", "b31_W13_S21_01064841_r2m11.spec"):
            txt = (td_p / sp).read_text(encoding="utf-8")
            assert "S21 b31_negz" in txt and "MAXHW E 9 11" in txt and "WEQ 9 " in txt
            print(f"  [OK] {sp}")
    print("[PASS] build_r39_ch18v5_and_w14_q4bp selftest: 4 bridged CNFs + 3 GPU .specs verified")


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit bridged Wave-14 CH18-V5 elim6w & Track-1B Quotient-4BP CNFs + GPU specs")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest")
    em = sub.add_parser("emit")
    em.add_argument("out_dir", type=Path)
    em.add_argument("--no-bridges", action="store_true")
    em.add_argument("--specs", action="store_true")
    args = ap.parse_args()
    if args.cmd == "selftest":
        selftest()
    else:
        for name, nv, nc, nbr in emit_all(args.out_dir, with_bridges=not args.no_bridges, emit_specs=args.specs):
            print(f"{name:36s}: vars={nv:6d} clauses={nc:7d} bridges={nbr}")


if __name__ == "__main__":
    main()
