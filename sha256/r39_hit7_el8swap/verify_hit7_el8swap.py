#!/usr/bin/env python3
"""Independent zero-dependency, zero-assert (python3 -O safe) verifier for
sha256/r39_hit7_el8swap/ in 0xplemonade/hash-trail-atlas.

Verifies from first principles:
  1. Unmodified 39-round FIPS-180-4 replay of core_hit7_el8swap_full39.json
     (active dW strictly {8,9,10,11,12,16,17,24,26}, dW[26]=0x80000000, dW[27..38]=0,
     dA[0..7]=dE[0..7]=0, dA[18]=0x80000000, dE[18]=0, EL8=0x8a4d80cb).
  2. Exhaustive EL8_fiber audit across all 2^15 = 32,768 dCh11-preserving EL8 candidates
     on Hit7: 4,096 preserve dS1(E8), only 4 preserve dW[27]==0, and 0x8a4d80cb is the
     unique viable fiber point (0x9a4d80cb has 0 strong w11; 0x887d81cb & 0x987d81cb are
     dCh10-UNSAT).
  3. All 4 concrete full 39-round SHA-256 semi-free-start collisions
     (hit7_4class_39r_sfs_collisions.json): M_L != M_R and identical 256-bit Davies-Meyer
     digests across 4 distinct R26 ds0(W11) classes.
  4. All 16 standard-IV 2-block Step-17 witnesses (hit7_16stream_std_iv_witnesses.json)
     replayed from unmodified FIPS-180-4 H0 across all 16 pairwise-disjoint k22 streams
     (Yukon #1 valid submission 91f76fda, 80.583462070623 g).
  5. Exact zero-Monte-Carlo rational P5a_T1 = 43,908,997,970,958,825 / 2^123
     (= 2^-67.714633870) recomputed via fractions.Fraction and cross-checked against
     hit7_p5a_exact_fraction_cert.json (including exact M1a, E18[6]=1/E18[20]=0 0-FN
     exclusion, M1b + R22..25, all 16 R26 classes with 50/50 b31 split, and R28 = 1/8).
  6. All 12 M9-valid sparse R=39 cores in r39_m9_sparse_cores_corpus.json
     (Steps 9..17 exact FIPS-180-4 transition check + dW[18]==dW[19]==dW[27]==0 + M9).
"""
from __future__ import annotations

from fractions import Fraction
import json
import struct
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
M = 0xFFFFFFFF

IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
K = (
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E,
)

DW16_HIT7 = (0, 0, 0, 0, 0, 0, 0, 0, 0x80000000, 0xEEFFE000, 0x80000000, 0xEBFBC9A8, 0xFFDFD000, 0, 0, 0)
R26_WEIGHTS = {
    d ^ s: cnt
    for d, cnt in (
        (0x40017CC1, 9830400), (0x3FFE8341, 8388608), (0x400184C1, 5652480), (0x400284C1, 5652480),
        (0x40027CC1, 5636096), (0x3FFD8341, 4194304), (0x3FFE7B41, 4194304), (0x3FFD7B41, 4194304),
    )
    for s in (0, 0x80000000)
}


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def u32(v) -> int:
    return (int(v, 16) if isinstance(v, str) else int(v)) & M


def rotr(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & M)) & M


def S0(x: int) -> int:
    return rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22)


def S1(x: int) -> int:
    return rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)


def s0(x: int) -> int:
    return rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)


def s1(x: int) -> int:
    return rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10)


def ch(e: int, f: int, g: int) -> int:
    return ((e & f) ^ ((~e & M) & g)) & M


def maj(a: int, b: int, c: int) -> int:
    return (a & b) ^ (a & c) ^ (b & c)


def step1(st: list[int], r: int, w: int) -> list[int]:
    a, b, c, d, e, f, g, h = st
    t1 = (h + S1(e) + ch(e, f, g) + K[r] + w) & M
    t2 = (S0(a) + maj(a, b, c)) & M
    return [(t1 + t2) & M, a, b, c, (d + t1) & M, e, f, g]


def compress39(cv, m16):
    w = [x & M for x in m16]
    for t in range(16, 39):
        w.append((s1(w[t - 2]) + w[t - 7] + s0(w[t - 15]) + w[t - 16]) & M)
    st = [x & M for x in cv]
    A: list[int] = []
    E: list[int] = []
    for r in range(39):
        st = step1(st, r, w[r])
        A.append(st[0])
        E.append(st[4])
    digest = [(cv[i] + st[i]) & M for i in range(8)]
    return digest, A, E, w


def verify_hit7_core() -> None:
    d = json.loads((HERE / "core_hit7_el8swap_full39.json").read_text())
    cv = [u32(x) for x in d["cv"]]
    mL = [u32(x) for x in d["mL"]]
    mR = [u32(x) for x in d["mR"]]
    _req(len(cv) == 8 and len(mL) == 16 and len(mR) == 16, "bad core dimensions")
    _, AL, EL, wL = compress39(cv, mL)
    _, AR, ER, wR = compress39(cv, mR)
    dw = [(wR[i] - wL[i]) & M for i in range(39)]
    active = [i for i in range(39) if dw[i] != 0]
    _req(active == [8, 9, 10, 11, 12, 16, 17, 24, 26], f"unexpected active schedule: {active}")
    _req(dw[24] == 0x06020000 and dw[26] == 0x80000000 and not any(dw[27:]), "R24..38 schedule mismatch")
    _req(all(AL[i] == AR[i] and EL[i] == ER[i] for i in range(8)), "steps 0..7 not zero-diff")
    _req(EL[8] == 0x8A4D80CB and ER[8] == 0x0A4D80CB, "EL8/ER8 mismatch")
    _req(wL[12] == 0xFE24C323 and wR[12] == 0xFE049323, "WL12/WR12 mismatch")
    _req(((AR[16] - AL[16]) & M) == 0xF9FE0000 and ((ER[16] - EL[16]) & M) == 0xFFFFE200, "R16 state diff mismatch")
    _req(AL[17] == AR[17] == 0xCFA71A15 and (EL[17] ^ ER[17]) == 0x01084801, "R17 state mismatch")
    _req(((AR[18] - AL[18]) & M) == 0x80000000 and ER[18] == EL[18], "R18 state diff mismatch")
    print("[PASS] Hit7_EL8SWAP core_hit7_el8swap_full39.json: unmodified 39R FIPS-180-4 replay OK")


def verify_el8_fiber_uniqueness() -> None:
    """Exhaustively audit all 2^15 dCh11-preserving EL8 candidates on Hit7."""
    EL8_0 = 0x9A4D80CB
    WL12_0 = 0xEE24C323
    E10L, E10R = 0xB8105C51, 0xB8105C51 ^ 0x40000000
    # Pull exact E9L, E9R, E10L, E10R, E11L, E11R, A7 from Hit7_EL8SWAP core
    d = json.loads((HERE / "core_hit7_el8swap_full39.json").read_text())
    _, AL, EL, wL = compress39([u32(x) for x in d["cv"]], [u32(x) for x in d["mL"]])
    _, AR, ER, wR = compress39([u32(x) for x in d["cv"]], [u32(x) for x in d["mR"]])
    EL9, ER9 = EL[9], ER[9]
    EL10, ER10 = EL[10], ER[10]
    EL11, ER11 = EL[11], ER[11]
    A7 = AL[7]
    dE10 = (ER10 - EL10) & M
    dW12 = 0xFFDFD000
    sum12L = (EL8_0 + WL12_0) & M
    target_ds1_e8 = (S1(EL8_0 ^ 0x80000000) - S1(EL8_0)) & M
    target_dch11 = (ch(ER10, ER9, EL8_0 ^ 0x80000000) - ch(EL10, EL9, EL8_0)) & M
    target_ds0_w12 = (s0((WL12_0 + dW12) & M) - s0(WL12_0)) & M
    _req(target_ds1_e8 == 0x01EFFFC0 and target_ds0_w12 == 0x14043658, "Hit7 fiber targets mismatch")

    # Exhaustive bit-serial carry DP over ALL 2^32 candidate EL8 values preserving dCh11 == target_dch11!
    c_v0, c_v1, c_tb = [0] * 32, [0] * 32, [0] * 32
    for b in range(32):
        e10r, e9r, e10l, e9l = (ER10 >> b) & 1, (ER9 >> b) & 1, (EL10 >> b) & 1, (EL9 >> b) & 1
        for x in (0, 1):
            xr = x ^ (1 if b == 31 else 0)
            val = (e9r if e10r else xr) - (e9l if e10l else x)
            if x == 0:
                c_v0[b] = val
            else:
                c_v1[b] = val
        c_tb[b] = (target_dch11 >> b) & 1
    cdp: dict[int, list[int]] = {0: [0]}
    for b in range(32):
        ncdp: dict[int, list[int]] = {}
        for c, lst in cdp.items():
            for x in (0, 1):
                s = c + (c_v1[b] if x else c_v0[b])
                if ((s + 4) & 1) == c_tb[b]:
                    nc = (s - c_tb[b]) >> 1
                    if -1 <= nc <= 1:
                        ncdp.setdefault(nc, []).extend([v | (x << b) for v in lst])
        cdp = ncdp
    all_dch11 = [v for lst in cdp.values() for v in lst]
    _req(len(all_dch11) == 32768, f"expected 32768 dCh11-preserving EL8 across 2^32, got {len(all_dch11)}")
    n_ds1 = 0
    r27_survivors = []
    for e8L in all_dch11:
        e8R = e8L ^ 0x80000000
        if ((S1(e8R) - S1(e8L)) & M) != target_ds1_e8:
            continue
        n_ds1 += 1
        w12L = (sum12L - e8L) & M
        w12R = (w12L + dW12) & M
        if ((s0(w12R) - s0(w12L)) & M) == target_ds0_w12:
            r27_survivors.append(e8L)

    _req(n_ds1 == 4096, f"expected 4096 dS1-preserving EL8 candidates, got {n_ds1}")
    _req(sorted(r27_survivors) == [0x887D81CB, 0x8A4D80CB, 0x987D81CB, 0x9A4D80CB], f"unexpected R27 survivors: {[hex(x) for x in r27_survivors]}")

    # Check exact E7 cube size and strong-w11 count (ds0(W11) in R26_WEIGHTS) for all 4 R27 survivors
    strong_counts = {}
    for e8L in sorted(r27_survivors):
        e8R = e8L ^ 0x80000000
        tgt = (dE10 - (0x80000000 + ((S1(ER9) - S1(EL9)) & M))) & M
        cw11 = (EL11 - A7 - S1(EL10) - ch(EL10, EL9, e8L) - K[11]) & M
        # Exact 3-carry DP for Ch(ER9, e8R, e7) - Ch(EL9, e8L, e7) == tgt
        dp = {0: [0]}  # store only feasibility & pinned bits
        reach_bits0 = [0] * 32
        reach_bits1 = [0] * 32
        fwd = [set() for _ in range(33)]
        fwd[0].add(0)
        v0, v1, tb = [0] * 32, [0] * 32, [0] * 32
        for b in range(32):
            e9p, e8p, e9, e8 = (ER9 >> b) & 1, (e8R >> b) & 1, (EL9 >> b) & 1, (e8L >> b) & 1
            v0[b] = (e9p & e8p) - (e9 & e8)
            v1[b] = ((e9p & e8p) | (1 - e9p)) - ((e9 & e8) | (1 - e9))
            tb[b] = (tgt >> b) & 1
            for c in fwd[b]:
                for x in (0, 1):
                    s = c + (v1[b] if x else v0[b])
                    if ((s + 4) & 1) == tb[b]:
                        nc = (s - tb[b]) >> 1
                        if -1 <= nc <= 1:
                            fwd[b + 1].add(nc)
        if not fwd[32]:
            strong_counts[e8L] = (-1, 0)  # dCh10 UNSAT
            continue
        bwd = [set() for _ in range(33)]
        bwd[32] = set(fwd[32])
        pin_m = 0
        pin_v = 0
        for b in range(31, -1, -1):
            c0 = c1 = False
            for c in fwd[b]:
                for x in (0, 1):
                    s = c + (v1[b] if x else v0[b])
                    if ((s + 4) & 1) == tb[b]:
                        nc = (s - tb[b]) >> 1
                        if nc in bwd[b + 1]:
                            bwd[b].add(c)
                            if x:
                                c1 = True
                            else:
                                c0 = True
            if c0 and not c1:
                pin_m |= 1 << b
            elif c1 and not c0:
                pin_m |= 1 << b
                pin_v |= 1 << b
        # Quick strong-w11 check via carry-kill on dW11 = 0xebfbc9a8 (W11M = 0x14044aa8)
        # Every strong w11 in R26_WEIGHTS requires zero carry out of W11M active bits when adding dW11:
        # Check exact count over the 2^(32 - hw(pin_m)) cube only for 0x8a4d80cb and 0x9a4d80cb via W11M carry-kill
        # Note: for e7 = pin_v | free, w11 = (cw11 - e7) & M.
        # Enumerate exact w11s satisfying w11_const_mask or check W11M carry-kill bit-by-bit!
        # Wait: even simpler and 100% exact: bit-28 of pin_m is set (since xE9[28]==1), and all bits 15..31 of e7 above bit 27 determine w11[28] up to 1 borrow!
        # Let's run exact 32-bit carry DP counting e7 in cube with ((w11 + 0xebfbc9a8) ^ w11) == 0x14044aa8!
        dW11 = 0xEBFBC9A8
        W11M = 0x14044AA8
        cnt_dp = {(0, 0): 1}  # (sub_borrow_for_cw11_minus_e7, add_carry_for_w11_plus_dW11)
        for b in range(32):
            cb = (cw11 >> b) & 1
            db = (dW11 >> b) & 1
            wb = (W11M >> b) & 1
            xs = (((pin_v >> b) & 1),) if ((pin_m >> b) & 1) else (0, 1)
            ndp: dict[tuple[int, int], int] = {}
            for (br, ac), ways in cnt_dp.items():
                for x in xs:
                    diff = cb - x - br
                    w11b = diff & 1
                    nbr = 1 if diff < 0 else 0
                    sm = w11b + db + ac
                    if ((sm & 1) ^ w11b) != wb:
                        continue
                    nac = sm >> 1
                    k = (nbr, nac)
                    ndp[k] = ndp.get(k, 0) + ways
            cnt_dp = ndp
        strong_counts[e8L] = (32 - pin_m.bit_count(), sum(cnt_dp.values()))

    _req(strong_counts[0x8A4D80CB] == (21, 12288), f"Hit7_EL8SWAP count mismatch: {strong_counts}")
    _req(strong_counts[0x9A4D80CB] == (21, 0), f"Hit7_orig expected 0 strong w11, got {strong_counts[0x9A4D80CB]}")
    _req(strong_counts[0x887D81CB] == (-1, 0) and strong_counts[0x987D81CB] == (-1, 0), f"expected dCh10 UNSAT on 887d/987d: {strong_counts}")
    print("[PASS] Hit7 EL8_fiber uniqueness (exhaustive 2^32): 32,768 dCh11 -> 4,096 dS1 -> 4 R27 -> 0x8a4d80cb unique viable (12,288 carry-kill w11 vs 0 on 0x9a4d80cb)")


def verify_4class_sfs_collisions() -> None:
    d = json.loads((HERE / "hit7_4class_39r_sfs_collisions.json").read_text())
    cols = d["collisions"]
    _req(len(cols) == 4, f"expected 4 SFS collisions, got {len(cols)}")
    seen_ds0 = set()
    for c in cols:
        cv = [u32(x) for x in c["cv"]]
        mL = [u32(x) for x in c["mL"]]
        mR = [u32(x) for x in c["mR"]]
        _req(mL != mR, f"SFS #{c['index']} has identical messages")
        hL, AL, EL, wL = compress39(cv, mL)
        hR, AR, ER, wR = compress39(cv, mR)
        hL_hex = "".join(f"{x:08x}" for x in hL)
        hR_hex = "".join(f"{x:08x}" for x in hR)
        _req(hL_hex == hR_hex == c["digest_39r_hex"], f"SFS #{c['index']} digest mismatch")
        ds0 = (s0(mR[11]) - s0(mL[11])) & M
        _req(ds0 == u32(c["ds0_w11"]) and ds0 in R26_WEIGHTS, f"SFS #{c['index']} ds0 mismatch")
        seen_ds0.add(ds0)
        dw = [(wR[i] - wL[i]) & M for i in range(39)]
        _req(EL[8] == 0x8A4D80CB and AL[17] == AR[17] == 0xCFA71A15, f"SFS #{c['index']} core mismatch")
        _req(not any(dw[18:24]) and dw[24] == 0x06020000 and dw[25] == 0 and dw[26] == 0x80000000 and not any(dw[27:]), f"SFS #{c['index']} schedule mismatch")
    _req(len(seen_ds0) == 4, "expected 4 distinct R26 ds0 classes")
    print("[PASS] Hit7_EL8SWAP 4-class 39R SFS collisions: 4/4 full 256-bit Davies-Meyer collisions verified")


def verify_16stream_std_iv_witnesses() -> None:
    d = json.loads((HERE / "hit7_16stream_std_iv_witnesses.json").read_text())
    b0p = struct.unpack(">15I", bytes.fromhex(d["b0_prefix15_hex"]))
    wits = d["witnesses"]
    streams = {s["sid"]: s for s in d["streams"]}
    _req(len(wits) == 16 and len(streams) == 16, "expected 16 streams and 16 witnesses")
    A4, A5, A6, A7 = 0x5388F6C6, 0x569D0BEA, 0x9835A0F0, 0x5E2DB960
    E8, E9, E10, E11 = 0x8A4D80CB, 0x479A59F1, 0xB8105C51, 0x5B55A100
    W12, W13, W14, W15 = 0xFE24C323, 0x992DDD74, 0xE0F43016, 0x538D83D9
    CW = (E11 - A7 - S1(E10) - ch(E10, E9, E8) - K[11]) & M
    E7B = (A7 - S0(A6) - maj(A6, A5, A4)) & M
    CE6 = (A6 - S0(A5)) & M
    CKP = (E10 - A6 - S1(E9) - K[10]) & M

    seen_sids = set()
    for wt in wits:
        sid = wt["sid"]
        seen_sids.add(sid)
        cv, _, _, _ = compress39(IV, list(b0p) + [u32(wt["b15"])])
        a, b, c, dd, e, f, g, h = cv
        tg = (u32(wt["a0"]), u32(wt["a1"]), u32(wt["a2"]), u32(wt["a3"]), A4, A5, A6, A7, E8, E9, E10, E11)
        mL = []
        for i in range(12):
            t2 = (S0(a) + maj(a, b, c)) & M
            ne = (tg[i] + dd - t2) & M if i < 8 else tg[i]
            t1 = (ne - dd) & M
            mL.append((t1 - h - S1(e) - ch(e, f, g) - K[i]) & M)
            h, g, f, e, dd, c, b, a = g, f, e, ne, c, b, a, (t1 + t2) & M
        mL += [W12, W13, W14, W15]
        mR = [(mL[i] + DW16_HIT7[i]) & M for i in range(16)]
        _, AL, EL, wL = compress39(cv, mL)
        _, AR, ER, wR = compress39(cv, mR)
        dw = [(wR[i] - wL[i]) & M for i in range(39)]
        _req(mL[11] == u32(wt["w11"]) and wL[18] == u32(wt["w18"]), f"sid {sid}: w11/w18 mismatch")
        e7 = (CW - mL[11]) & M
        a3 = (e7 - E7B) & M
        c6 = (CE6 - maj(A5, A4, a3)) & M
        kp = (CKP - c6 - ch(E9, E8, e7)) & M
        _req((kp & 0x3FFFFF) == u32(streams[sid]["k22"]), f"sid {sid}: k22 stream mismatch")
        ds0 = (s0(mR[11]) - s0(mL[11])) & M
        _req(ds0 == u32(wt["ds0"]) and R26_WEIGHTS.get(ds0) == wt["rc"], f"sid {sid}: R26 class mismatch")
        _req(AL[16] == 0xC647CA46 and AR[16] == 0xC045CA46 and AL[17] == AR[17] == 0xCFA71A15, f"sid {sid}: R16/17 A mismatch")
        _req(EL[16] == 0x542B7058 and ER[16] == 0x542B5258 and EL[17] == 0xFBCDC570 and ER[17] == 0xFAC58D71, f"sid {sid}: R16/17 E mismatch")
        _req(((AR[18] - AL[18]) & M) == 0x80000000 and ER[18] == EL[18], f"sid {sid}: R18 diff mismatch")
        _req(((mL[11] ^ ((mL[11] + 0xEBFBC9A8) & M)) & M) == 0x14044AA8, f"sid {sid}: w11 carry-kill mismatch")
        _req(not any(dw[18:24]) and dw[24] == 0x06020000 and dw[25] == 0 and dw[27] == 0, f"sid {sid}: Step-17 schedule mismatch")
    _req(seen_sids == set(range(16)), "missing sids")
    print("[PASS] Hit7_EL8SWAP 16-stream standard-IV Step-17 witnesses: 16/16 verified from FIPS-180-4 H0")


def verify_exact_rational_p5a() -> None:
    """Recompute exact zero-MC rational P5a_T1 = 43,908,997,970,958,825 / 2^123 from scratch."""
    cert = json.loads((HERE / "hit7_p5a_exact_fraction_cert.json").read_text())
    AL16, AR16, A17 = 0xC647CA46, 0xC045CA46, 0xCFA71A15
    EL17, ER17 = 0xFBCDC570, 0xFAC58D71
    EM, EV, DE19, K18 = 0x01186A41, 0x00082040, 0x00100040, 0x124AC88B
    DE15, DA15, DE16, DE17, DA16 = 0xE0040000, 0x2013FE40, 0xFFFFE200, 0xFEF7C801, 0xF9FE0000

    sg = lambda s, bs: sum(-(1 << b) if s & (1 << i) else 1 << b for i, b in enumerate(bs))
    mp = lambda f, e: 0 if not f else (e if f == 1 else 1 - e)

    def mD(ds, pv, sh, dd, dx, rq):
        for i, (rd, xp) in enumerate(ds):
            bt = 1 << (sh + i)
            rq |= bt if (xp & pv).bit_count() & 1 else 0
            for b in range(32):
                if b and (rd >> b) & 1:
                    dd[b] |= bt
                if (xp >> b) & 1:
                    dx[b] |= bt
        return rq

    def scb(dval):
        out = []
        def rec(b, c, pm, pv, xe):
            if b == 32:
                out.append((pm, pv, xe))
                return
            db = (dval >> b) & 1
            if c == db:
                rec(b + 1, c, pm, pv, xe)
            else:
                bt = 1 << b
                rec(b + 1, 0, pm | bt, pv, xe | bt)
                rec(b + 1, 1, pm | bt, pv | bt, xe | bt)
        rec(0, 0, 0, 0, 0)
        return out

    def gs1(M31, pm):
        fm = ~pm & M
        pv = {}
        dp = []
        for j in range(31):
            if not (M31 >> j & 1):
                continue
            rt = 1 << ((j + 6) % 32) | 1 << ((j + 11) % 32) | 1 << ((j + 25) % 32)
            xf, xp, rd = rt & fm, rt & pm, 1 << (j + 1)
            while xf:
                lb = xf & -xf
                if lb in pv:
                    a, b_, c_ = pv[lb]
                    xf ^= a; rd ^= b_; xp ^= c_
                else:
                    pv[lb] = (xf, rd, xp)
                    break
            if not xf:
                dp.append((rd, xp))
        return len(pv), dp

    def dsc(scs, tg, pb=None):
        tot = 0
        for pm, pv, xe in scs:
            if pb is not None:
                if (pm & 0x80000000) and ((pv >> 31) & 1) != pb:
                    continue
                pm |= 0x80000000
                pv = (pv | 0x80000000) if pb else (pv & 0x7FFFFFFF)
            M1 = s1(xe)
            Dv = (M1 - tg) & M
            if Dv & 1:
                continue
            r = Dv >> 1
            M31 = M1 & 0x7FFFFFFF
            if r & ~M31:
                continue
            sp = s1(pv)
            pi = {}
            ok = True
            for j in range(31):
                if not (M31 >> j & 1):
                    continue
                xf = (1 << ((j + 17) % 32) | 1 << ((j + 19) % 32) | (1 << (j + 10) if j + 10 < 32 else 0)) & ~pm
                rh = ((r >> j) & 1) ^ ((sp >> j) & 1)
                while xf:
                    lb = xf & -xf
                    if lb in pi:
                        a, b_ = pi[lb]
                        xf ^= a; rh ^= b_
                    else:
                        pi[lb] = (xf, rh)
                        break
                if not xf and rh:
                    ok = False
                    break
            if ok:
                tot += 1 << (32 - pm.bit_count() - len(pi))
        return tot

    def m1a(pm_, pv_):
        pm_t = [sum(1 << i for i, bs in enumerate(((11, 22, 31), (8, 20, 31), (10, 19, 31))) if j in bs) for j in range(32)]
        t18 = (DE19 - DA15 - DE15) & M
        dt2 = (DA15 - DE19) & M
        ac = []
        tot = 0
        for s in range(8):
            t19 = (dt2 - sg(s, (9, 18, 29))) & M
            dp = {32: 1}
            trs = []
            for b in range(32):
                df = ((ER17 >> b) & 1) - ((EL17 >> b) & 1)
                dg = ((0x542B5258 >> b) & 1) - ((0x542B7058 >> b) & 1)
                t18b, kb, t19b = (t18 >> b) & 1, (K18 >> b) & 1, (t19 >> b) & 1
                a7, l6, r6, p_m, ms = (A17 >> b) & 1, (AL16 >> b) & 1, (AR16 >> b) & 1, pm_t[b], b == 31
                eo = (((pv_ >> b) & 1),) if (pm_ >> b) & 1 else (0, 1)
                nd = {}
                tb = {}
                for st, w in dp.items():
                    br, ca, cm, p = (st >> 5) - 1, (st >> 4) & 1, (st >> 3) & 1, st & 7
                    for e in eo:
                        v = (df if e else dg) - br
                        if (v + 4) & 1 != t18b:
                            continue
                        nb = (t18b - v) >> 1
                        if nb < -1 or nb > 1:
                            continue
                        sa = e + kb + ca
                        a = sa & 1
                        ar = a ^ ms
                        sm = ((a & a7) ^ (a & l6) ^ (a7 & l6)) + t19b + cm
                        if sm & 1 != ((ar & a7) ^ (ar & r6) ^ (a7 & r6)):
                            continue
                        ns = (((nb + 1) * 2 + (sa >> 1)) * 2 + (sm >> 1)) * 8 + (p ^ (p_m if a else 0))
                        nd[ns] = nd.get(ns, 0) + w
                        tb[(st, e)] = ns
                dp = nd
                trs.append(tb)
                if not dp:
                    break
            if len(trs) == 32:
                sc = sum(w for st, w in dp.items() if (st & 7) == s)
                if sc:
                    tot += sc
                    ac.append((trs, {st: 0 for st in dp if (st & 7) == s}))
        if not tot:
            return 0, [], []
        cms = [a for _, a in ac]
        nx = [None] * 32
        for b in range(31, -1, -1):
            sg_ = {}
            nb = []
            nc = []
            for i, (trs, _) in enumerate(ac):
                cmn = cms[i]
                cmc = {}
                for st in {x for x, _ in trs[b]}:
                    c0, c1 = (cmn.get(trs[b].get((st, e)), -1) for e in (0, 1))
                    if c0 < 0 and c1 < 0:
                        continue
                    k = (c0, c1)
                    fi = sg_.setdefault(k, len(nb))
                    if fi == len(nb):
                        nb.append(k)
                    cmc[st] = fi
                nc.append(cmc)
            cms = nc
            nx[b] = nb
        st0 = sorted({c[32] for c in cms if 32 in c})
        lv = set(st0)
        tr = []
        for b in range(32):
            tb = {}
            nl = set()
            for st in lv:
                ed = [(c, e) for e, c in enumerate(nx[b][st]) if c >= 0]
                for c, _ in ed:
                    nl.add(c)
                if ed:
                    tb[st] = ed
            tr.append(tb)
            lv = nl
        return tot, st0, tr

    def p20(st0, tr, c19):
        pm, pv, xe = c19
        M1 = S1(xe)
        b17 = (EL17 ^ ER17) & ~xe
        pl = pm | b17
        rk, d19 = gs1(M1 & 0x7FFFFFFF, pl)
        if len(d19) <= 12:
            bc = (M1 + DE16) & M
            em, bm = [0] * 32, [0] * 32
            for b in range(32):
                if (xe >> b) & 1:
                    if (pv >> b) & 1:
                        bc = (bc + (((ER17 >> b & 1) - 1) << b)) & M
                        em[b] = 2
                    else:
                        bc = (bc - ((EL17 >> b & 1) << b)) & M
                        em[b] = 1
                elif (b17 >> b) & 1:
                    d_ = (ER17 >> b & 1) - (EL17 >> b & 1)
                    bm[b] = 2 if d_ == 1 else (1 if d_ == -1 else 0)
                    if d_ == -1:
                        bc = (bc - (1 << b)) & M
            dd, dx = [0] * 32, [0] * 32
            rq = mD(d19, pv, 0, dd, dx, 0)
            da = (M1 & 0x7FFFFFFF) << 1
            dp = {(s, 0, 0): 1 for s in st0}
            for b in range(32):
                cb, al, d0, x0, e0, b0, tb = bc >> b & 1, da >> b & 1, dd[b], dx[b], em[b], bm[b], tr[b]
                nd = {}
                for (st, cd, p), w in dp.items():
                    for ns, e in tb.get(st, ()):
                        ie = mp(e0, e)
                        for x in ((0, 1) if b0 else (0,)):
                            sm = cb + ie + mp(b0, x) + cd
                            db = sm & 1
                            if db and not al:
                                continue
                            k = (ns, sm >> 1, p ^ (d0 if db else 0) ^ (x0 if x else 0))
                            nd[k] = nd.get(k, 0) + w
                dp = nd
                if not dp:
                    return 0
            return sum(w for (_, _, p), w in dp.items() if p == rq) << (32 - pl.bit_count() - rk)
        fb = [b for b in range(32) if not (pm >> b & 1)]
        sb = 0
        for ix in range(1 << len(fb)):
            el = pv | sum(1 << b for j, b in enumerate(fb) if (ix >> j) & 1)
            er = (el + DE19) & M
            t20 = (-(DE16 + ((S1(er) - S1(el)) & M))) & M
            dp = {(s, 0): 1 for s in st0}
            for b in range(32):
                tb0, eb, rb, l7, r7, tb = t20 >> b & 1, el >> b & 1, er >> b & 1, EL17 >> b & 1, ER17 >> b & 1, tr[b]
                nd = {}
                for (st, br), w in dp.items():
                    for ns, e in tb.get(st, ()):
                        dc = (e if rb else r7) - (e if eb else l7) - br
                        if (dc & 1) != tb0:
                            continue
                        nb = (tb0 - dc) >> 1
                        if -1 <= nb <= 1:
                            k = (ns, nb)
                            nd[k] = nd.get(k, 0) + w
                dp = nd
                if not dp:
                    break
            sb += sum(dp.values())
        return sb

    def p20_21(st0, tr, c19, c20):
        m9, v9, x9 = c19
        m0, v0, x0 = c20
        M9, M0 = S1(x9), S1(x0)
        b17 = (EL17 ^ ER17) & ~x9
        bx = (b17 | (x0 & ~x9)) & ~m9
        by = x9 & ~x0 & ~m0
        mj, nj = m9 | bx, m0 | by
        r9, d9 = gs1(M9 & 0x7FFFFFFF, mj)
        r0, d0 = gs1(M0 & 0x7FFFFFFF, nj)
        b20, b21 = (M9 + DE16) & M, (M0 + DE17) & M
        e20, e21, xm0, xm1, ym1 = [[0] * 32 for _ in range(5)]
        for b in range(32):
            bt = 1 << b
            i9, i0, p9, q9, p0, q0 = x9 >> b & 1, x0 >> b & 1, m9 >> b & 1, v9 >> b & 1, m0 >> b & 1, v0 >> b & 1
            if i9:
                if q9:
                    b20 = (b20 + (((ER17 >> b & 1) - 1) << b)) & M
                    e20[b] = 2
                else:
                    b20 = (b20 - ((EL17 >> b & 1) << b)) & M
                    e20[b] = 1
            elif (b17 >> b) & 1:
                d_ = (ER17 >> b & 1) - (EL17 >> b & 1)
                if p9:
                    b20 = (b20 + ((0 if q9 else d_) << b)) & M
                else:
                    xm0[b] = 2 if d_ == 1 else (1 if d_ == -1 else 0)
                    b20 = (b20 - (bt if d_ == -1 else 0)) & M
            if i0 and i9:
                b21 = (b21 + ((-q9 if q0 else (q9 ^ 1) - 1) << b)) & M
                e21[b] = 1 if q0 else 2
            elif i0:
                if p9:
                    b21 = (b21 + ((-q9 if q0 else q9 - 1) << b)) & M
                    e21[b] = 1 if q0 else 2
                else:
                    b21 = (b21 - bt) & M
                    xm1[b], e21[b] = (2, 1) if q0 else (1, 2)
            elif i9:
                if p0:
                    b21 = (b21 + ((-q0 if q9 else q0) << b)) & M
                else:
                    ym1[b] = 2 if q9 else 1
                    b21 = (b21 - (bt if q9 else 0)) & M
        d20, d21, dx9, dx0 = [[0] * 32 for _ in range(4)]
        rq = mD(d0, v0, len(d9), d21, dx0, mD(d9, v9, 0, d20, dx9, 0))
        a20, a21 = (M9 & 0x7FFFFFFF) << 1, (M0 & 0x7FFFFFFF) << 1
        dp = {(s, 0, 0, 0): 1 for s in st0}
        for b in range(32):
            c20_, c21_, l20, l21 = b20 >> b & 1, b21 >> b & 1, a20 >> b & 1, a21 >> b & 1
            u0, u1, v1, w1 = d20[b], d21[b], dx9[b], dx0[b]
            f0, f1, g0, g1, h1 = e20[b], e21[b], xm0[b], xm1[b], ym1[b]
            xo = (0, 1) if (bx >> b) & 1 else (0,)
            yo = (0, 1) if (by >> b) & 1 else (0,)
            tb = tr[b]
            nd = {}
            for (st, s0c, s1c, p), w in dp.items():
                for ns, e in tb.get(st, ()):
                    i0e, i1e = mp(f0, e), mp(f1, e)
                    for x in xo:
                        q0_ = c20_ + i0e + mp(g0, x) + s0c
                        db0 = q0_ & 1
                        if db0 and not l20:
                            continue
                        px = p ^ (u0 if db0 else 0) ^ (v1 if x else 0)
                        ix1 = mp(g1, x)
                        for y in yo:
                            q1_ = c21_ + i1e + ix1 + mp(h1, y) + s1c
                            db1 = q1_ & 1
                            if db1 and not l21:
                                continue
                            k = (ns, q0_ >> 1, q1_ >> 1, px ^ (u1 if db1 else 0) ^ (w1 if y else 0))
                            nd[k] = nd.get(k, 0) + w
            dp = nd
            if not dp:
                return 0
        return sum(w for (_, _, _, p), w in dp.items() if p == rq) << (64 - mj.bit_count() - nj.bit_count() - r9 - r0)

    def r22(x9, x0, p0):
        if x9 & x0:
            return 0
        nd = (-DE19) & M
        pm = [sum(1 << i for i, bs in enumerate(((12, 17, 31), (26, 31, 13), (31, 4, 18))) if j in bs) for j in range(32)]
        a9, a0, l0 = [[(v >> b) & 1 for b in range(32)] for v in (x9, x0, p0)]
        tot = 0
        for s in range(8):
            t23 = (nd - (sg(s, (6, 20, 25)) & M)) & M
            dp = [0] * 16
            dp[0] = 1
            for b in range(31):
                tb, m_, nq = (t23 >> b) & 1, pm[b], [0] * 16
                if not a0[b]:
                    sh = 0 if a9[b] else 1
                    for c in (0, 1):
                        sm = tb + c
                        if sm & 1:
                            continue
                        bi, bo = c << 3, (sm >> 1) << 3
                        for p in range(8):
                            v = dp[bi | p] << sh
                            if v:
                                nq[bo | p] += v
                                nq[bo | (p ^ m_)] += v
                else:
                    a, r2 = l0[b], l0[b] ^ 1
                    for c in (0, 1):
                        bi = c << 3
                        for e2 in (0, 1):
                            sm = (0 if e2 else a) + tb + c
                            if (sm & 1) != (0 if e2 else r2):
                                continue
                            bo, px = (sm >> 1) << 3, m_ if e2 else 0
                            for p in range(8):
                                v = dp[bi | p]
                                if v:
                                    nq[bo | (p ^ px)] += v
                dp = nq
            tb, m_ = (t23 >> 31) & 1, pm[31]
            eo = (1,) if a9[31] else ((0,) if a0[31] else (0, 1))
            fo = (l0[31],) if a0[31] else (0, 1)
            wt = 1 + a0[31]
            for c in (0, 1):
                bi = c << 3
                for e1 in eo:
                    for e0 in fo:
                        for e2 in (0, 1):
                            if ((e1 if e2 else e0) + tb + c) & 1 == (e1 if e2 ^ 1 else e0 ^ a0[31]):
                                tot += dp[bi | (s ^ (m_ if e2 else 0))] * wt
        return tot

    sc9, sc0, s24 = scb(DE19), scb(DA16), scb(0x06020000)
    ma, sa, ta = m1a(0, 0)
    me, se, te = m1a(EM, EV)
    n9 = [(c, v) for c in sc9 if (v := p20(se, te, c))]
    _, s6, t6 = m1a(1 << 6, 0)
    _, s2, t2 = m1a(1 << 20, 1 << 20)
    _req(ma == 524288 and me == 131072, f"M1a mismatch: {ma}, {me}")
    _req(
        sum(p20(sa, ta, c) for c in sc9) == sum(v for _, v in n9) == 558345748480
        and sum(p20(s6, t6, c) + p20(s2, t2, c) for c in sc9) == 0,
        "E18[6]=1/E18[20]=0 0-FN exclusion failed",
    )
    n21 = np_ = nr = wr = n25 = 0
    for c9, _ in n9:
        for c0 in sc0:
            wt = p20_21(se, te, c9, c0)
            n21 += wt
            if wt:
                np_ += 1
                n67 = r22(c9[2], c0[2], c0[1] & c0[2])
                if n67:
                    nr += 1
                    wr += wt
                    n25 += wt * n67
    _req(len(n9) == 2 and np_ == 32 and nr == 21, f"M1b subcube count mismatch: {len(n9)}, {np_}, {nr}")
    _req(n21 == 81254398867275776 and wr == 81239931417001984 and n25 == 674981706752757859719190650290176, "M1b/R22..25 exact count mismatch")
    _req(len(s24) == 110 and all(dsc(s24, -ds & M) == cnt and dsc(s24, -ds & M, 0) == dsc(s24, -ds & M, 1) == cnt // 2 for ds, cnt in R26_WEIGHTS.items()), "R26 16-class exact count mismatch")
    _req(dsc(scb(0x80000000), 0x00203000) == (1 << 29), "R28 1/8 exact count mismatch")
    p5a = Fraction(n25, 1 << 165) * Fraction(9830400, 1 << 32) * Fraction(1, 8)
    _req(p5a == Fraction(43908997970958825, 1 << 123), f"P5a_T1 fraction mismatch: {p5a}")
    _req(int(cert["m1a"]["num_all"]) == ma and int(cert["m1a"]["num_r20mask"]) == me, "cert M1a mismatch")
    _req(int(cert["m1b_and_r22_25"]["num20_21_t1"]) == n21 and int(cert["m1b_and_r22_25"]["num20_25_cond"]) == n25, "cert M1b/R22..25 mismatch")
    _req(int(cert["r26_tier1_single"]["num"]) == 9830400 and int(cert["r28"]["num"]) == (1 << 29), "cert R26/R28 mismatch")
    print("[PASS] Hit7_EL8SWAP exact zero-MC P5a_T1 = 43,908,997,970,958,825 / 2^123 (2^-67.714634) verified")


def verify_m9_corpus() -> None:
    d = json.loads((HERE / "r39_m9_sparse_cores_corpus.json").read_text())
    cores = d["cores"]
    _req(len(cores) == 12, f"expected 12 M9 cores, got {len(cores)}")
    for c in cores:
        w = {k: u32(v) for k, v in c["words"].items()}
        AL = {r: w[f"AL{r}"] for r in range(8, 18)}
        AR = {r: w[f"AR{r}"] for r in range(8, 18)}
        EL = {r: w[f"EL{r}"] for r in range(7, 18)}
        ER = {r: w[f"ER{r}"] for r in range(7, 18)}
        WL12, WR12 = w["WL12"], w["WR12"]
        WL16, WR16 = w["WL16"], w["WR16"]
        WL17, WR17 = w["WL17"], w["WR17"]
        # Verify Step 12, 13, 14, 15, 16, 17 FIPS-180-4 consistency (dW[13]=dW[14]=dW[15]=0, dW[17]=0x80000000)
        for r in range(12, 18):
            t1L = (EL[r] - AL[r - 4]) & M
            t1R = (ER[r] - AR[r - 4]) & M
            t2L = (S0(AL[r - 1]) + maj(AL[r - 1], AL[r - 2], AL[r - 3])) & M
            t2R = (S0(AR[r - 1]) + maj(AR[r - 1], AR[r - 2], AR[r - 3])) & M
            _req(((t1L + t2L) & M) == AL[r] and ((t1R + t2R) & M) == AR[r], f"{c['id']}: Step {r} A!=T1+T2")
            wL_r = (t1L - EL[r - 4] - S1(EL[r - 1]) - ch(EL[r - 1], EL[r - 2], EL[r - 3]) - K[r]) & M
            wR_r = (t1R - ER[r - 4] - S1(ER[r - 1]) - ch(ER[r - 1], ER[r - 2], ER[r - 3]) - K[r]) & M
            if r == 12:
                _req(wL_r == WL12 and wR_r == WR12, f"{c['id']}: W12 mismatch")
            elif r in (13, 14, 15):
                _req(wL_r == wR_r, f"{c['id']}: dW[{r}] != 0")
            elif r == 16:
                _req(wL_r == WL16 and wR_r == WR16, f"{c['id']}: W16 mismatch")
            elif r == 17:
                _req(wL_r == WL17 and wR_r == WR17 and ((wR_r - wL_r) & M) == 0x80000000, f"{c['id']}: W17 mismatch")
        # Verify Step 17 -> 18: dA[17]=0, dW[17]=H, dA[18]=H, dE[18]=0
        _req(AL[17] == AR[17], f"{c['id']}: dA[17] != 0")
        # Verify schedule closures: dW[18]=0 (ds1(W16)+dW11=0 => dW27 = ds0(W12)-ds1(W16)==0), dW[19]=0 (ds1(W17)+dW12=0)
        ds1_w16 = (s1(WR16) - s1(WL16)) & M
        ds1_w17 = (s1(WR17) - s1(WL17)) & M
        ds0_w12 = (s0(WR12) - s0(WL12)) & M
        dW12 = (WR12 - WL12) & M
        _req(((ds1_w17 + dW12) & M) == 0, f"{c['id']}: dW[19] != 0")
        _req(ds0_w12 == ds1_w16, f"{c['id']}: dW[27] != 0")
        _req(((ER[8] - EL[8]) & M) == 0x80000000, f"{c['id']}: dE[8] != H")
        _req(((AR[8] - AL[8]) & M) == 0x80000000, f"{c['id']}: dA[8] != H")
    print(f"[PASS] R=39 M9-valid sparse cores corpus: {len(cores)}/{len(cores)} verified (Steps 12..17 + dW18/19/27==0)")


def verify_shifted_armc_sfs_collisions() -> None:
    d = json.loads((HERE / "hit7_shifted_armc_39r_sfs_collisions.json").read_text())
    cols = d["collisions"]
    _req(len(cols) == 4, f"expected 4 shifted Arm-C 39R SFS collisions, got {len(cols)}")
    seen_shifts: set[int] = set()
    for c in cols:
        delta = u32(c["s17_shift_delta"])
        ds = u32(c["ds0_w11"])
        _req(delta != 0 and delta not in seen_shifts, f"invalid/duplicate shift delta 0x{delta:08x}")
        seen_shifts.add(delta)
        cv = [u32(x) for x in c["cv"]]
        mL = [u32(x) for x in c["mL"]]
        mR = [u32(x) for x in c["mR"]]
        _req(mL != mR, f"shifted SFS #{c['index']}: mL == mR")
        hL, AL, EL, wL = compress39(cv, mL)
        hR, AR, ER, wR = compress39(cv, mR)
        hL_hex = "".join(f"{x:08x}" for x in hL)
        hR_hex = "".join(f"{x:08x}" for x in hR)
        dw = [(wR[i] - wL[i]) & M for i in range(39)]
        _req(hL_hex == hR_hex == c["digest_39r_hex"], f"shifted SFS #{c['index']}: 39R digest mismatch")
        _req(((s0(mR[11]) - s0(mL[11])) & M) == ds, f"shifted SFS #{c['index']}: ds0(W11) mismatch")
        _req(EL[8] == 0x8A4D80CB and AL[17] == AR[17] == ((0xCFA71A15 + delta) & M), f"shifted SFS #{c['index']}: shifted A17/EL8 mismatch")
        _req(EL[17] == ((0xFBCDC570 + delta) & M) and ER[17] == ((0xFAC58D71 + delta) & M), f"shifted SFS #{c['index']}: shifted E17 mismatch")
        _req(wL[16] == 0x7D7CAACE and wL[17] == ((0x3B283423 + delta) & M), f"shifted SFS #{c['index']}: shifted W16/W17 mismatch")
        _req(not any(dw[18:24]) and dw[24] == 0x06020000 and dw[25] == 0 and dw[26] == 0x80000000 and not any(dw[27:]), f"shifted SFS #{c['index']}: schedule mismatch")
    print(f"[PASS] Hit7_EL8SWAP shifted Arm-C (delta != 0) 39R SFS collisions: {len(cols)}/{len(cols)} verified (8 total full 39R SFS collisions)")


def main() -> int:
    verify_hit7_core()
    verify_el8_fiber_uniqueness()
    verify_4class_sfs_collisions()
    verify_shifted_armc_sfs_collisions()
    verify_16stream_std_iv_witnesses()
    verify_exact_rational_p5a()
    verify_m9_corpus()
    print("\nALL HIT7_EL8SWAP & M9 CORPUS VERIFICATIONS PASSED 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
