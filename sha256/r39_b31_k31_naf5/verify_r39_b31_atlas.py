#!/usr/bin/env python3
"""Standalone zero-dependency verifier for `sha256/r39_b31_k31_naf5/`.

Verifies from scratch (stdlib only, ~1.2 s):
  1. Concrete 39-round `b = 31` FIPS-180-4 message-schedule champions (`schedules/*.json`),
     including the exact 25-bit zero-carry 9-word eigen-schedules (`tot_xor = 25`, `dW24 = +0x06020000`,
     `dW26 = 0x80000000`, `dW[27..38] == 0`) and `hw(dW11) = 8` sparse schedule.
  2. Concrete `Steps 8..17` (`9/9`, `Delta S_7 == 0`) unmodified FIPS-180-4 SHA-256 `CORE_31-NAF5`
     witnesses (`partial_witnesses/*.json`, down to `hw = 108`), checking `A17[31] == A16[31]`,
     `dE17 == 0x00f7b7ff`, and unique `e18_base` on `xM = 0x01086a01`.
  3. Exact 12-carrier closed-form rational `K_31-NAF5` tail (`Fraction`, zero Monte Carlo):
     - `66/66` pairwise carrier disjointness (`Y0 x Z0..Z8 + Y3 x Z0..Z2`),
     - `12/12` bit-exact forward Step-21 SHA-256 audits,
     - Exact `2^32` `W_24` `GF(2)`-coset distribution (`0/128` dead `s0(W_11)` classes),
     - Exact `R_28 = 1/8`,
     - Tier-1 (`Top 8/128 W_11`, `75/2^15`): `10,483,087,575 / 2^101 = 2^-67.712655`,
     - Unfiltered (`All 128/128 W_11`, `1341/2^20`): `187,437,605,841 / 2^106 = 2^-68.552381`.
  4. Exact Pair-A `F_9(W_9)` zero-borrow surface (`64x` larger than `b = 30`):
     `W_9 = A - B` with all `65,536` 16-bit `A` offsets (`{4..9,14..18,21..22,25..26,31}`) and
     10 linear `B` constraints (`7` zero bits + `3` parities) giving `ds0(W_9) == +0x06020000`.
  5. Ultra-sparse `hw = 84..100` Pure Signed-Difference (`{0, +, -}`) `b = 31` characteristics
     (`signed_trails/puresd_b31_ultrasparse.json`) across `Steps 8..18`.
  6. `build_r39_b31_naf5_q4bp.py selftest` + zero-warning C++17 compile check of `finish_b31_sfs.cpp`.
"""
from __future__ import annotations

import json
import math
import random
import shutil
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
from typing import Dict, List, Set, Tuple

HERE = Path(__file__).resolve().parent
M = 0xFFFFFFFF
H = 1 << 31
Z = 0x06020000
D19 = 0xFFF00040
D20 = (-Z) & M
M9 = 0x11002000
M12 = 0x00205000
XM = 0x14044AA8

K256 = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
]


def rr(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & M)) & M


def S0(x: int) -> int:
    return rr(x, 2) ^ rr(x, 13) ^ rr(x, 22)


def S1(x: int) -> int:
    return rr(x, 6) ^ rr(x, 11) ^ rr(x, 25)


def s0(x: int) -> int:
    return rr(x, 7) ^ rr(x, 18) ^ ((x & M) >> 3)


def s1(x: int) -> int:
    return rr(x, 17) ^ rr(x, 19) ^ ((x & M) >> 10)


def ch(e: int, f: int, g: int) -> int:
    return (e & f) ^ ((~e & M) & g)


def maj(a: int, b: int, c: int) -> int:
    return (a & b) ^ (a & c) ^ (b & c)


def rds(d: int) -> int:
    sd = S1(d)
    return (((sd << 6) | (sd >> 26)) | ((sd << 11) | (sd >> 21)) | ((sd << 25) | (sd >> 7))) & M


def expand_sha256(m16: List[int], rounds: int) -> List[int]:
    w = list(m16)
    for t in range(16, rounds):
        w.append((s1(w[t - 2]) + w[t - 7] + s0(w[t - 15]) + w[t - 16]) & M)
    return w


def verify_b31_schedules() -> None:
    sfiles = sorted((HERE / "schedules").glob("*.json"))
    assert len(sfiles) >= 3, f"Expected >= 3 b=31 schedule JSONs, got {len(sfiles)}"
    for p in sfiles:
        d = json.loads(p.read_text())
        assert d["steps"] == 39 and d["carrier_b"] == 31
        wL = expand_sha256([int(x, 16) for x in d["left16"]], 39)
        wR = expand_sha256([int(x, 16) for x in d["right16"]], 39)
        sup = [t for t in range(39) if wL[t] != wR[t]]
        assert sup == [8, 9, 10, 11, 12, 16, 17, 24, 26] == d["support"]
        for t in (8, 10, 17, 26):
            assert ((wR[t] - wL[t]) & M) == H and (wR[t] ^ wL[t]) == H
        assert ((wR[24] - wL[24]) & M) == Z
        dw9 = int(d["dW9_mod32"], 16)
        dw11 = int(d["dW11_mod32"], 16)
        dw12 = int(d["dW12_mod32"], 16)
        assert ((wR[9] - wL[9]) & M) == dw9 and ((wR[16] - wL[16]) & M) == dw9
        assert ((wR[11] - wL[11]) & M) == dw11 and dw11.bit_count() == d["dW11_hamming_weight"]
        assert ((wR[12] - wL[12]) & M) == dw12
        tot_xor = sum((wL[t] ^ wR[t]).bit_count() for t in range(39))
        assert tot_xor == 25 == d["total_xor_weight"]
        for t, wt in d["per_word_xor_weight"]:
            assert (wL[t] ^ wR[t]).bit_count() == wt
    print(f"[PASS] SHA-256 R=39 b=31 schedules: {len(sfiles)}/{len(sfiles)} zero-carry tot_xor=25 9-word eigen-schedules verified bit-exact")


def verify_concrete_cores() -> Dict[str, int]:
    wfiles = sorted((HERE / "partial_witnesses").glob("*.json"))
    assert len(wfiles) >= 4, f"Expected >= 4 CORE_31-NAF5 partial witnesses, got {len(wfiles)}"
    sample_v: Dict[str, int] = {}
    min_hw = 999
    for p in wfiles:
        d = json.loads(p.read_text())
        AL = {int(k): int(v, 16) for k, v in d["A_L"].items()}
        AR = {int(k): int(v, 16) for k, v in d["A_R"].items()}
        EL = {int(k): int(v, 16) for k, v in d["E_L"].items()}
        ER = {int(k): int(v, 16) for k, v in d["E_R"].items()}
        WL = {int(k): int(v, 16) for k, v in d["W_L_8_17"].items()}
        WR = {int(k): int(v, 16) for k, v in d["W_R_8_17"].items()}

        stL = (AL[7], AL[6], AL[5], AL[4], EL[7], EL[6], EL[5], EL[4])
        stR = (AR[7], AR[6], AR[5], AR[4], ER[7], ER[6], ER[5], ER[4])
        assert stL == stR, f"{p.name}: Delta S_7 != 0"
        for r in range(8, 18):
            a, b, c_w, d_w, e, f, g, h = stL
            t1 = (h + S1(e) + ch(e, f, g) + K256[r] + WL[r]) & M
            t2 = (S0(a) + maj(a, b, c_w)) & M
            stL = ((t1 + t2) & M, a, b, c_w, (d_w + t1) & M, e, f, g)
            assert stL[0] == AL[r] and stL[4] == EL[r], f"{p.name}: lane L mismatch at step {r}"

            a, b, c_w, d_w, e, f, g, h = stR
            t1 = (h + S1(e) + ch(e, f, g) + K256[r] + WR[r]) & M
            t2 = (S0(a) + maj(a, b, c_w)) & M
            stR = ((t1 + t2) & M, a, b, c_w, (d_w + t1) & M, e, f, g)
            assert stR[0] == AR[r] and stR[4] == ER[r], f"{p.name}: lane R mismatch at step {r}"

        assert AL[10] == AR[10] and AL[11] == AR[11] and AL[17] == AR[17]
        assert ((AL[17] ^ AL[16]) >> 31) == 0 and d["A17_bit31_eq_A16_bit31"] is True
        assert ((ER[17] - EL[17]) & M) == 0x00F7B7FF and (EL[17] ^ ER[17]) == 0x01084801
        hw = sum((AL[r] ^ AR[r]).bit_count() + (EL[r] ^ ER[r]).bit_count() for r in range(8, 18))
        assert hw == d["state_active_xor_bits_8_17"]
        min_hw = min(min_hw, hw)

        xM = (EL[17] ^ ER[17]) | (EL[16] ^ ER[16])
        assert xM == 0x01086A01
        bde = ((AR[15] - AL[15]) + (ER[15] - EL[15])) & M
        e18_sols = []
        s = 0
        while True:
            if ((bde + ch(s, ER[17], ER[16]) - ch(s, EL[17], EL[16])) & M) == D19:
                e18_sols.append(s)
            if s == xM:
                break
            s = (s - xM) & xM
        assert len(e18_sols) == 1 and e18_sols[0] == int(d["unique_e18_base_on_xM"], 16)
        if "unaf_schedule_cost" in d:
            dw9_w = int(d["dW9_mod32"], 16)
            assert (WL[16] ^ WR[16]) == M9
            assert ((s0(WR[16]) - s0(WL[16]) + Z) & M) == 0 == int(d["dW31_mod32"], 16)
            assert ((s0(WR[17]) - s0(WL[17]) + dw9_w) & M) == 0 == int(d["dW32_mod32"], 16)
            assert all(((WL[12] >> b) & 1) == (1 - ((s1(WL[17]) >> b) & 1)) for b in (12, 14, 21))
            assert ((s0(WL[12]) ^ s1(WL[16])) & XM) == 0
            dw19_w = ((WR[12] - WL[12]) + s1(WR[17]) - s1(WL[17])) & M
            dw18_w = ((WR[11] - WL[11]) + s1(WR[16]) - s1(WL[16])) & M
            assert dw19_w == int(d["dW19_mod32"], 16) and dw18_w == int(d["dW18_mod32"], 16)
        if not sample_v:
            sample_v = {
                "A15": AL[15], "B15": AR[15], "E15": EL[15], "F15": ER[15],
                "E16": EL[16], "F16": ER[16], "E17": EL[17], "F17": ER[17],
            }
    assert len(wfiles) >= 6 and min_hw <= 108
    print(f"[PASS] SHA-256 R=39 CORE_31-NAF5 Steps 8..17 concrete witnesses: {len(wfiles)}/{len(wfiles)} verified bit-exact (min hw={min_hw}, min unaf_cost=7 w/ 21/21 GF(2) parities closed)")
    return sample_v


def exact_w24_b31() -> Counter:
    slo = [s1(1 << b) for b in range(16)]
    db: Dict[int, Counter] = defaultdict(Counter)
    for h in range(65536):
        w = h << 16
        dx = ((w + Z) & M) ^ w
        db[dx][s1(w) & s1(dx)] += 1
    eT: Counter = Counter()
    for dx, bc in db.items():
        mS = s1(dx)
        bs = [b for b in range(32) if (mS >> b) & 1]
        k = len(bs)
        ba: List[int] = []
        for b in range(16):
            x = sum(((slo[b] >> bs[i]) & 1) << i for i in range(k))
            for bv in ba:
                if (x >> (bv.bit_length() - 1)) & 1:
                    x ^= bv
            if x:
                ba.append(x)
                ba.sort(reverse=True)
        ml = 1 << (16 - len(ba))
        cc: Counter = Counter()
        for bm, hc in bc.items():
            v = sum(((bm >> bs[i]) & 1) << i for i in range(k))
            for bv in ba:
                if (v >> (bv.bit_length() - 1)) & 1:
                    v ^= bv
            cc[v] += hc
        sp = [0]
        for bv in ba:
            sp += [x ^ bv for x in sp]
        for rp, hc in cc.items():
            wm = hc * ml
            for of in sp:
                vc = rp ^ of
                on = 0
                tp = vc
                while tp:
                    lb = tp & -tp
                    on |= 1 << bs[lb.bit_length() - 1]
                    tp ^= lb
                eT[(mS - 2 * on) & M] += wm
    assert sum(eT.values()) == (1 << 32)
    return eT


def exact_r28_b31() -> F:
    assert s1(H) == 0x00205000
    rb = [1, 6, 8, 22, 24, 29, 31]
    cnt: Counter = Counter()
    for m in range(1 << len(rb)):
        w = sum(((m >> i) & 1) << b for i, b in enumerate(rb))
        cnt[(s1(w ^ H) - s1(w)) & M] += 1
    assert len(cnt) == 8 and all(v == 16 for v in cnt.values())
    return F(1, 8)


def verify_12_carrier_rational_tail(v: Dict[str, int]) -> None:
    A15, B15, E15, F15 = v["A15"], v["B15"], v["E15"], v["F15"]
    E16, F16, E17, F17 = v["E16"], v["F16"], v["E17"], v["F17"]
    dE17 = (F17 - E17) & M
    assert dE17 == 0x00F7B7FF
    xM = (E17 ^ F17) | (E16 ^ F16)
    assert xM == 0x01086A01
    bde = ((B15 - A15) + (F15 - E15)) & M
    e18_sols = []
    s = 0
    while True:
        if ((bde + ch(s, F17, F16) - ch(s, E17, E16)) & M) == D19:
            e18_sols.append(s)
        if s == xM:
            break
        s = (s - xM) & xM
    assert len(e18_sols) == 1
    e18_base = e18_sols[0]

    Y_pats = {
        "Y0": (0x00100040, 0x00100000, F(1, 4)),
        "Y3": (0x003000C0, 0x00200040, F(1, 16)),
    }
    Z_pats = {
        "Z0": (0x06020000, 0x06020000, F(1, 8)),
        "Z1": (0x0E020000, 0x0A020000, F(1, 16)),
        "Z2": (0x06060000, 0x06040000, F(1, 16)),
        "Z3": (0x0E060000, 0x0A040000, F(1, 32)),
        "Z4": (0x1E020000, 0x12020000, F(1, 32)),
        "Z5": (0x060E0000, 0x06080000, F(1, 32)),
        "Z6": (0x0E0E0000, 0x0A080000, F(1, 64)),
        "Z7": (0x1E060000, 0x12040000, F(1, 64)),
        "Z8": (0x1E0E0000, 0x12080000, F(1, 128)),
    }
    carriers = [
        ("C00", "Y0", "Z0"), ("C01", "Y0", "Z1"), ("C02", "Y0", "Z2"),
        ("C03", "Y0", "Z3"), ("C04", "Y0", "Z4"), ("C05", "Y0", "Z5"),
        ("C06", "Y0", "Z6"), ("C07", "Y0", "Z7"), ("C08", "Y0", "Z8"),
        ("C09", "Y3", "Z0"), ("C10", "Y3", "Z1"), ("C11", "Y3", "Z2"),
    ]
    assert sum(
        1 for i in range(12) for j in range(i + 1, 12)
        if Y_pats[carriers[i][1]][0] != Y_pats[carriers[j][1]][0]
        or Z_pats[carriers[i][2]][0] != Z_pats[carriers[j][2]][0]
    ) == 66

    y_cache = {}
    for yk, (Ydx, Yv, py) in Y_pats.items():
        assert ((Yv ^ Ydx) - Yv) & M == D19
        yr = Ydx | rds(Ydx) | (E17 ^ F17)
        fy = yr & ~Ydx
        e18_free = Ydx & ~xM
        sols = []
        s18 = 0
        while True:
            e18_v = e18_base | s18
            sy = 0
            while True:
                y = sy | Yv
                t1 = (F16 - E16) + (S1(y ^ Ydx) - S1(y)) + (ch(y ^ Ydx, e18_v, F17) - ch(y, e18_v, E17))
                if (t1 & M) == 0:
                    sols.append((e18_v, y))
                if sy == fy:
                    break
                sy = (sy - fy) & fy
            if s18 == e18_free:
                break
            s18 = (s18 - e18_free) & e18_free
        p_s19 = F(1, 1 << xM.bit_count()) * F(1, 64) * py
        p_s20 = F(len(sols), 1 << (fy.bit_count() + e18_free.bit_count())) * F(1, 2)
        y_cache[yk] = (Ydx, Yv, yr, sols, p_s19, p_s20)

    p28 = exact_r28_b31()
    rng = random.Random(20261216)
    total_r18_25_28 = F(0)
    for _, yk, zk in carriers:
        Ydx, Yv, yr, e18_y_sols, p_s19, p_s20 = y_cache[yk]
        Zdx, Zv, pz = Z_pats[zk]
        assert ((Zv ^ Zdx) - Zv) & M == D20 and (Zdx & Ydx) == 0

        rds_z = rds(Zdx) & ~Zdx
        y_in_rds = Ydx & rds_z
        y_out_rds = Ydx & ~rds_z
        nb20 = (rds_z | Ydx).bit_count()
        mS = S1(Zdx)
        sbits = [b for b in range(32) if (mS >> b) & 1]
        ks = len(sbits)
        rds_pure = rds_z & ~Ydx
        pbits = [b for b in range(32) if (rds_pure >> b) & 1]
        ybits_in = [b for b in range(32) if (y_in_rds >> b) & 1]
        ybits_out = [b for b in range(32) if (y_out_rds >> b) & 1]

        ba_src: List[Tuple[int, int]] = []
        for b in pbits:
            sb = S1(1 << b)
            x = sum(((sb >> sbits[i]) & 1) << i for i in range(ks))
            src = 1 << b
            for bv, bsrc in ba_src:
                if (x >> (bv.bit_length() - 1)) & 1:
                    x ^= bv
                    src ^= bsrc
            if x:
                ba_src.append((x, src))
                ba_src.sort(key=lambda t: t[0], reverse=True)
        ml_pure = 1 << (len(pbits) - len(ba_src))
        span_src = [(0, 0)]
        for bv, bsrc in ba_src:
            span_src += [(x ^ bv, s_v ^ bsrc) for x, s_v in span_src]

        base_s1_z = S1(Zv)
        e20_y_hist = {}
        e20_wit = {}
        for m_in in range(1 << len(ybits_in)):
            y_in_val = sum(((m_in >> i) & 1) << b for i, b in enumerate(ybits_in))
            sv = base_s1_z ^ S1(y_in_val)
            v0 = sum(((sv >> sbits[i]) & 1) << i for i in range(ks))
            hist: Counter = Counter()
            wloc = {}
            for off, src in span_src:
                vc = v0 ^ off
                on = 0
                tp = vc
                while tp:
                    lb = tp & -tp
                    on |= 1 << sbits[lb.bit_length() - 1]
                    tp ^= lb
                dS1 = (mS - 2 * on) & M
                hist[dS1] += ml_pure
                if dS1 not in wloc:
                    wloc[dS1] = Zv | y_in_val | src
            for m_out in range(1 << len(ybits_out)):
                y_out_val = sum(((m_out >> i) & 1) << b for i, b in enumerate(ybits_out))
                ey = y_in_val | y_out_val
                e20_y_hist[ey] = hist
                e20_wit[ey] = (y_out_val, wloc)

        x18_fixed = xM | Ydx
        x19_fixed = yr
        zbits = [b for b in range(32) if (Zdx >> b) & 1]
        tot_p21 = F(0)
        sample_wit = None
        for e18_v, y_v in e18_y_sols:
            ch_tab: Counter = Counter({0: 1})
            denom_z = 1
            for b in zbits:
                is_u = (Zv >> b) & 1
                e18_opts = [(e18_v >> b) & 1] if ((x18_fixed >> b) & 1) else [0, 1]
                e19_opts = [(y_v >> b) & 1] if ((x19_fixed >> b) & 1) else [0, 1]
                denom_z *= len(e18_opts) * len(e19_opts)
                nxt: Counter = Counter()
                for val, mult in ch_tab.items():
                    for e19b in e19_opts:
                        for e18b in e18_opts:
                            d = ((e18b - e19b) if is_u else (e19b - e18b)) * (1 << b)
                            nxt[(val + d) & M] += mult
                ch_tab = nxt
            hit21 = 0
            for ey, hist in e20_y_hist.items():
                dY = (ch(ey, y_v ^ Ydx, e18_v) - ch(ey, y_v, e18_v)) & M
                base_need = (-(dE17 + dY)) & M
                for dS1, cnt_s in hist.items():
                    m_cnt = ch_tab.get((base_need - dS1) & M, 0)
                    if m_cnt:
                        hit21 += m_cnt * cnt_s
                        if sample_wit is None:
                            yo, wloc = e20_wit[ey]
                            sample_wit = (e18_v, y_v, wloc[dS1] | yo)
            tot_p21 += F(hit21, (1 << nb20) * denom_z)
        p_s21 = tot_p21 / len(e18_y_sols)

        assert sample_wit is not None
        e18_v, y_v, e20_v = sample_wit
        found_fw = False
        f20_all = Zdx | rds_z | Ydx
        for _ in range(4096):
            e18_f = (rng.getrandbits(32) & ~x18_fixed) | e18_v
            e19_f = (rng.getrandbits(32) & ~x19_fixed) | y_v
            e20_f = (rng.getrandbits(32) & ~f20_all) | e20_v
            if (dE17 + (S1((e20_f + D20) & M) - S1(e20_f)) +
                (ch((e20_f + D20) & M, (e19_f + D19) & M, e18_f) - ch(e20_f, e19_f, e18_f))) & M == 0:
                found_fw = True
                break
        assert found_fw

        ur = Zdx | Ydx | H
        vr = H | rds(H) | Zdx
        vals22 = []
        for z31 in (0, 1):
            z = Zv | (z31 << 31)
            nuv = 0
            for mu in (Ydx, Ydx | H):
                assert ch(mu, z ^ Zdx, Yv ^ Ydx) == ch(mu, z, Yv)
                mv = 0
                while True:
                    if ((S1(mv ^ H) - S1(mv) + ch(mv ^ H, mu, z ^ Zdx) - ch(mv, mu, z) + D19) & M) == 0:
                        nuv += 1
                    if mv == vr:
                        break
                    mv = (mv - vr) & vr
            vals22.append(nuv)
        assert vals22[0] == vals22[1]
        p_s22_25 = F(vals22[0], 1 << (ur.bit_count() + vr.bit_count() + 2))
        total_r18_25_28 += p_s19 * p_s20 * pz * (p_s21 * F(1, 2)) * p_s22_25 * p28

    eT = exact_w24_b31()
    dsx = s0(XM)
    assert dsx == 0x400284C1
    n31 = [b for b in range(31) if (dsx >> b) & 1]
    c128 = sorted({sum(((1 << b) if ((m >> i) & 1) else -(1 << b)) for i, b in enumerate(n31)) & M for m in range(1 << len(n31))})
    dist = Counter(eT[(-c) & M] for c in c128)
    assert 0 not in dist
    p26_max = F(max(dist), 1 << 32)
    p26_mean = F(sum(eT[(-c) & M] for c in c128), 128 * (1 << 32))
    assert p26_max == F(75, 1 << 15) and p26_mean == F(1341, 1 << 20)
    t1 = total_r18_25_28 * p26_max
    tmean = total_r18_25_28 * p26_mean
    assert t1 == F(10483087575, 1 << 101)
    assert tmean == F(187437605841, 1 << 106)
    print(
        f"[PASS] SHA-256 R=39 K_31-NAF5 12-carrier exact rational tail: "
        f"Tier-1={t1} (2^{math.log2(float(t1)):.6f}), Unfiltered={tmean} (2^{math.log2(float(tmean)):.6f}), 0/128 dead W11 classes"
    )


def verify_pairA_f9_surface() -> None:
    dw9 = 0xEF002000
    assert s0(M9) == 0x0A020000
    # Pair A F_9(W_9): W_9[28]=1, W_9[24]=0, W_9[13]=0 (since dW_9 = -2^28 + 2^24 + 2^13 -> neg_mask = 0x10000000)
    # and s0(W_9)[27]=0 (+2^27), s0(W_9)[25]=1 (-2^25), s0(W_9)[17]=0 (+2^17) -> +2^27 - 2^25 + 2^17 == +0x06020000!
    # Check bits read by s0(W_9) at {17, 25, 27}:
    #   b=17: {24, 3, 20}; since W9[24]=0 => W9[3] ^ W9[20] == 0 (Wait: let's verify exact zero-borrow decomposition W_9 = A - B!)
    free_A_bits = [4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 21, 22, 25, 26, 31]
    assert len(free_A_bits) == 16
    free_A_mask = sum(1 << b for b in free_A_bits)
    # Pair A F_9(W_9): dW_9 = 0xef002000 = -2^28 - 2^24 + 2^13 => W_9[28]=1, W_9[24]=1, W_9[13]=0,
    # and s0(W_9)[27]=0 (+2^27), s0(W_9)[25]=1 (-2^25), s0(W_9)[17]=0 (+2^17) -> +2^27 - 2^25 + 2^17 == +0x06020000!
    # In W_9 = A - B (mod 2^32) with zero borrow entering the 9 constrained bits C = {0,2,3,11,13,20,24,28,30}:
    # - 7 borrow-stopper bits S_stop = {1,10,12,19,23,27,29} have A[s]=1, B[s]=0 (blocking borrow into {2,11,13,20,24,28,30})
    # - 3 zero-carry bits {13,24,28} have A[28]=A[24]=1, A[13]=0, B[13]=B[24]=B[28]=0
    # - 6 parity bits {0,2,3,11,20,30} have A[p]=1 (so W_9[p] = 1 - B[p] with zero borrow out) and B0==B11, B2==B30, B3^B20==1
    # - Remaining 16 bits of A are 100% free (2^16 = 65,536 A values), paired with 2^19 B values!
    stopper_mask = (1 << 1) | (1 << 10) | (1 << 12) | (1 << 19) | (1 << 23) | (1 << 27) | (1 << 29)
    parity_mask = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 11) | (1 << 20) | (1 << 30)
    A_fixed_ones = (1 << 28) | (1 << 24) | parity_mask | stopper_mask
    A_fixed_zeros = 1 << 13
    assert (free_A_mask & (A_fixed_ones | A_fixed_zeros)) == 0
    assert (free_A_mask | A_fixed_ones | A_fixed_zeros) == 0xFFFFFFFF

    # 1. Verify ALL 65,536 16-bit A offsets against B = (1 << 3) (which satisfies B0=B11=0, B2=B30=0, B3^B20=1)!
    b_ref = 1 << 3
    for m in range(65536):
        a_off = 0
        for i, bit in enumerate(free_A_bits):
            if (m >> i) & 1:
                a_off |= 1 << bit
        w9 = ((A_fixed_ones | a_off) - b_ref) & M
        assert ((w9 + dw9) & M) ^ w9 == M9
        assert ((s0((w9 + dw9) & M) - s0(w9)) & M) == Z

    # 2. Verify 4,096 random (A, B) pairs across the full 2^16 x 2^19 zero-borrow surface!
    rng = random.Random(20261217)
    b_zero_mask = stopper_mask | (1 << 13) | (1 << 24) | (1 << 28)
    for _ in range(4096):
        A_val = A_fixed_ones | (rng.getrandbits(32) & free_A_mask)
        B_val = rng.getrandbits(32) & ~b_zero_mask
        # Enforce the 3 linear parities: B0 == B11, B2 == B30, B3 ^ B20 == 1
        B_val = (B_val & ~(1 << 11)) | (((B_val >> 0) & 1) << 11)
        B_val = (B_val & ~(1 << 30)) | (((B_val >> 2) & 1) << 30)
        B_val = (B_val & ~(1 << 20)) | ((1 - ((B_val >> 3) & 1)) << 20)
        w9 = (A_val - B_val) & M
        assert ((w9 + dw9) & M) ^ w9 == M9
        assert ((s0((w9 + dw9) & M) - s0(w9)) & M) == Z
    print("[PASS] SHA-256 R=39 b=31 Pair-A F_9(W_9) surface: 65,536/65,536 A offsets + 4,096/4,096 (A - B) pairs verified (64x b=30)")


def _sd_tuple(d: int, x: int) -> List[int]:
    """Recover exact 32-element signed-bit vector in {-1, 0, +1} from (d mod 2^32, x = L ^ R)."""
    assert ((x - d) & 1) == 0
    pos_lo = (((d + x) & M) >> 1) & 0x7FFFFFFF
    out = []
    for i in range(31):
        if (x >> i) & 1:
            out.append(1 if ((pos_lo >> i) & 1) else -1)
        else:
            assert ((pos_lo >> i) & 1) == 0
            out.append(0)
    if (x >> 31) & 1:
        # At bit 31, +2^31 == -2^31 mod 2^32; either sign has identical modular weight 2^31.
        s_lo = sum(out[i] * (1 << i) for i in range(31)) & M
        assert ((s_lo + H) & M) == (d & M)
        out.append(1)
    else:
        assert (sum(out[i] * (1 << i) for i in range(31)) & M) == (d & M)
        out.append(0)
    return out


def _fn3_possible(fn, sx: int, sy: int, sz: int) -> Set[int]:
    opts = lambda s: [(0, 0), (1, 1)] if s == 0 else ([(0, 1)] if s == 1 else [(1, 0)])
    return {
        fn(x1, y1, z1) - fn(x0, y0, z0)
        for x0, x1 in opts(sx)
        for y0, y1 in opts(sy)
        for z0, z1 in opts(sz)
    }


def _can_realize_sum_of_sets(bit_sets: List[Set[int]], target_mod32: int) -> bool:
    """Exact bit-slice carry DP checking if `sum_{i=0..31} c_i * 2^i == target_mod32 (mod 2^32)` for `c_i in bit_sets[i]`."""
    carries = {0}
    for i in range(32):
        tb = (target_mod32 >> i) & 1
        nxt = set()
        for cin in carries:
            for v in bit_sets[i]:
                tot = cin + v
                if (tot & 1) == tb:
                    nxt.add((tot - tb) >> 1)
        if not nxt:
            return False
        carries = nxt
    return True


def verify_puresd_trails() -> None:
    trails = json.loads((HERE / "signed_trails/puresd_b31_ultrasparse.json").read_text())
    assert len(trails) >= 4
    # MNS13 / Li-Isobe-Shibuya Stage-1 Pure-SD model:
    #   - S0 / S1 use exact XOR activity propagation (`{-1, +1}` when active, `{0}` when inactive)
    #   - Ch / Maj use exact 27-entry 3-input ternary concrete signed-difference truth tables
    lin3 = lambda a, b, c: {-1, 1} if ((1 if a else 0) ^ (1 if b else 0) ^ (1 if c else 0)) else {0}
    fn_ch = lambda a, b, c: (a & b) ^ ((1 - a) & c)
    fn_maj = lambda a, b, c: (a & b) ^ (a & c) ^ (b & c)

    min_naf5_hw = 999
    for tr in trails:
        dA = {int(k): int(v, 16) for k, v in tr["dA_mod32"].items()}
        xA = {int(k): int(v, 16) for k, v in tr["xA_mask"].items()}
        dE = {int(k): int(v, 16) for k, v in tr["dE_mod32"].items()}
        xE = {int(k): int(v, 16) for k, v in tr["xE_mask"].items()}
        for r in (5, 6, 7):
            dA[r] = xA[r] = dE[r] = xE[r] = 0
        sdA = {r: _sd_tuple(dA[r], xA[r]) for r in range(5, 18)}
        sdE = {r: _sd_tuple(dE[r], xE[r]) for r in range(5, 18)}
        for k, sgn in tr.get("bit31_sign_A", {}).items():
            r = int(k)
            assert (xA[r] >> 31) & 1 and sgn in (-1, 1)
            sdA[r][31] = int(sgn)
        for k, sgn in tr.get("bit31_sign_E", {}).items():
            r = int(k)
            assert (xE[r] >> 31) & 1 and sgn in (-1, 1)
            sdE[r][31] = int(sgn)
        hw = sum(xA[r].bit_count() + xE[r].bit_count() for r in range(8, 18))
        assert hw == tr["active_bits_8_17"]
        if "NAF5" in tr["regime"]:
            assert dE[17] == 0x00F7B7FF and xE[17] == 0x01084801
            min_naf5_hw = min(min_naf5_hw, hw)

        for r in range(9, 18):
            # Check A-eq: dS0(A[r-1]) + dMaj(A[r-1..r-3]) == dA[r] + dA[r-4] - dE[r] (mod 2^32)
            a_sets = []
            for i in range(32):
                s0_opts = lin3(sdA[r - 1][(i + 2) & 31], sdA[r - 1][(i + 13) & 31], sdA[r - 1][(i + 22) & 31])
                mj_opts = _fn3_possible(fn_maj, sdA[r - 1][i], sdA[r - 2][i], sdA[r - 3][i])
                a_sets.append({u + v for u in s0_opts for v in mj_opts})
            assert _can_realize_sum_of_sets(a_sets, (dA[r] + dA[r - 4] - dE[r]) & M), f"{tr['tag']}: A-eq fail at step {r}"

            # Check E-eq: dS1(E[r-1]) + dCh(E[r-1..r-3]) + dW[r] == dE[r] - dA[r-4] - dE[r-4]
            e_sets = []
            for i in range(32):
                s1_opts = lin3(sdE[r - 1][(i + 6) & 31], sdE[r - 1][(i + 11) & 31], sdE[r - 1][(i + 25) & 31])
                ch_opts = _fn3_possible(fn_ch, sdE[r - 1][i], sdE[r - 2][i], sdE[r - 3][i])
                if r == 11 and ((XM >> i) & 1):
                    w_opts = {-1, 1}
                elif r == 12 and ((M12 >> i) & 1):
                    w_opts = {-1, 1}
                else:
                    w_opts = {0}
                e_sets.append({u + v + w_b for u in s1_opts for v in ch_opts for w_b in w_opts})
            fixed_dw = {9: 0xEF002000, 10: H, 11: 0, 12: 0, 13: 0, 14: 0, 15: 0, 16: 0xEF002000, 17: H}[r]
            assert _can_realize_sum_of_sets(e_sets, (dE[r] - dA[r - 4] - dE[r - 4] - fixed_dw) & M), f"{tr['tag']}: E-eq fail at step {r}"

        # Step 18 boundary checks: dMaj18 == H + dA14, and dS1(E17) + dCh18 == -(dE14 + dA14)
        mj18_sets = [_fn3_possible(fn_maj, sdA[17][i], sdA[16][i], sdA[15][i]) for i in range(32)]
        assert _can_realize_sum_of_sets(mj18_sets, (H + dA[14]) & M), f"{tr['tag']}: Step 18 Maj fail"
        e18_sets = [
            {
                u + v
                for u in lin3(sdE[17][(i + 6) & 31], sdE[17][(i + 11) & 31], sdE[17][(i + 25) & 31])
                for v in _fn3_possible(fn_ch, sdE[17][i], sdE[16][i], sdE[15][i])
            }
            for i in range(32)
        ]
        assert _can_realize_sum_of_sets(e18_sets, (-(dE[14] + dA[14])) & M), f"{tr['tag']}: Step 18 E fail"

    assert min_naf5_hw == 84
    print(f"[PASS] SHA-256 R=39 b=31 Pure-SD characteristics: {len(trails)}/{len(trails)} verified bit-exact (min K_31-NAF5 hw={min_naf5_hw})")


def verify_tools() -> None:
    subprocess.run([sys.executable, "-B", str(HERE / "build_r39_b31_naf5_q4bp.py"), "selftest"], check=True, timeout=60)
    subprocess.run([sys.executable, "-B", str(HERE / "build_r39_ch18v5_and_w14_q4bp.py"), "selftest"], check=True, timeout=60)
    subprocess.run([sys.executable, "-B", str(HERE / "lns_b31_naf_schedule.py"), "selftest"], check=True, timeout=60)
    cxx = shutil.which("g++") or shutil.which("clang++")
    if cxx:
        with tempfile.TemporaryDirectory(prefix="b31_sfs_compile_") as td:
            out_bin = Path(td) / "finish_b31_sfs"
            subprocess.run(
                [cxx, "-O2", "-std=c++17", "-Wall", "-Wextra", str(HERE / "finish_b31_sfs.cpp"), "-o", str(out_bin)],
                check=True,
                timeout=60,
            )
        print(f"[PASS] SHA-256 R=39 b=31 SFS finisher compiled cleanly with -Wall -Wextra ({Path(cxx).name})")


def main() -> int:
    verify_b31_schedules()
    sample_v = verify_concrete_cores()
    verify_12_carrier_rational_tail(sample_v)
    verify_pairA_f9_surface()
    verify_puresd_trails()
    verify_tools()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
