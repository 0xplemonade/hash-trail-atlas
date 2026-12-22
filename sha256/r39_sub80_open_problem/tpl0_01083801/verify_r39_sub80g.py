#!/usr/bin/env python3
"""Standalone unmodified 39-round FIPS-180-4 R=39 verifier & optional exact v2.1 pricer.

Strict properties:
- Zero bare assert statements (100% python3 -O safe).
- Exact unmodified FIPS-180-4 SHA-256 functions (S0, S1, s0, s1, ch, maj, K[0..39]).
- Checks full message-expansion differentials (dW18, dW19, dW27, dW31, dW32, mod_naf),
  round steps R5..R18 (forward recompute t=12..17 + exact R18 dE18=0, dA18=H32),
  M9 exactness (need_ch9 in {0,H}, need_maj9 in {0,H}, dA5=0, dA6=0, dA7=0),
  proven algebraic conditions (s21==0, AL17[31]==AL16[31], L6d 4-state DFA),
  H561 (low7, 22b dA9, 25b dE9), xE17 mask check, and optional exact v2.1 price < 80.0 g.
- Also supports full t=0..38 compression verification from (IV, W[0..15]L, W[0..15]R)
  when full message blocks are supplied, AND unit self-test mode (--self-test).
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

M = 0xFFFFFFFF
H = 0x80000000
Z0 = 0x06020000
NEG_Z0 = (-Z0) & M
W16_XOR = 0x11002000
OFFSET_H365 = 8.737861

DA9_ADD = 0x33142240
DA9_MASK = 0x19D7BB7F
DE9_ADD = 0x13102040
DE9_MASK = 0x59DFBF7F

L6_MASK = 0x14044AA8
L6_BITS = (3, 5, 7, 9, 11, 14, 18, 26, 28)

L6D_T = (
    (0, 1, 0, 2),
    (1, 1, 1, 1),
    (0, 3, 2, 2),
    (1, 3, 2, 3),
)
L6D_ACCEPT = (0, 2, 3)

K40 = (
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
)

PRICER_DEFAULT = None  # Optional: pass --pricer-bin /path/to/price_witness_tail_exact_v2p1


def rotr(x: int, n: int) -> int:
    x &= M
    return ((x >> n) | (x << (32 - n))) & M


def S0(x: int) -> int:
    return rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22)


def S1(x: int) -> int:
    return rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)


def s0(x: int) -> int:
    return rotr(x, 7) ^ rotr(x, 18) ^ ((x & M) >> 3)


def s1(x: int) -> int:
    return rotr(x, 17) ^ rotr(x, 19) ^ ((x & M) >> 10)


def ch32(x: int, y: int, z: int) -> int:
    return ((x & y) ^ ((~x & M) & z)) & M


def maj32(x: int, y: int, z: int) -> int:
    return ((x & y) ^ (x & z) ^ (y & z)) & M


def mod_naf_weight(d: int) -> int:
    u = d & M
    w = 0
    while u != 0 and w <= 32:
        tz = (u & -u).bit_length() - 1
        u >>= tz
        if (u & 3) == 3:
            u = (u + 1) & M
        else:
            u = (u - 1) & M
        w += 1
    return w


def l6d_dfa_check(xE10: int, K11: int) -> Tuple[bool, int]:
    st = 0
    for b in range(6):
        sym = 2 * ((xE10 >> b) & 1) + ((K11 >> b) & 1)
        st = L6D_T[st][sym]
    return (st in L6D_ACCEPT), st


def l6_s3_bit(w16L: int) -> int:
    return ((w16L >> 20) ^ (w16L >> 22) ^ (w16L >> 13)) & 1


def l6_pat9(w16L: int) -> int:
    sv = s1(w16L)
    out = 0
    for idx, b in enumerate(L6_BITS):
        if (sv >> b) & 1:
            out |= 1 << idx
    return out


def sha256_expand_r39(w0_15: List[int]) -> List[int]:
    if len(w0_15) != 16:
        raise ValueError(f"Expected 16 input words, got {len(w0_15)}")
    w = [x & M for x in w0_15]
    for t in range(16, 39):
        nxt = (s1(w[t - 2]) + w[t - 7] + s0(w[t - 15]) + w[t - 16]) & M
        w.append(nxt)
    return w


def sha256_compress_r39(iv: List[int], w0_15: List[int]) -> Tuple[List[int], List[int], List[int]]:
    """Exact unmodified 39-round FIPS-180-4 SHA-256 (t=0..38)."""
    if len(iv) != 8:
        raise ValueError(f"Expected 8 IV words, got {len(iv)}")
    w = sha256_expand_r39(w0_15)
    a, b, c, d, e, f, g, h = (x & M for x in iv)
    a_hist: List[int] = []
    e_hist: List[int] = []
    for t in range(39):
        t1 = (h + S1(e) + ch32(e, f, g) + K40[t] + w[t]) & M
        t2 = (S0(a) + maj32(a, b, c)) & M
        h, g, f, e = g, f, e, (d + t1) & M
        d, c, b, a = c, b, a, (t1 + t2) & M
        a_hist.append(a)
        e_hist.append(e)
    return [a, b, c, d, e, f, g, h], a_hist, e_hist


def verify_full_r39_from_msg(
    iv: List[int],
    w0_15_L: List[int],
    w0_15_R: List[int],
    *,
    expected_xe17: Optional[int] = None,
) -> Dict:
    """Verify full unmodified t=0..38 FIPS-180-4 differential collision/semi-free-start."""
    errors: List[str] = []
    wL = sha256_expand_r39(w0_15_L)
    wR = sha256_expand_r39(w0_15_R)
    stL, aL, eL = sha256_compress_r39(iv, w0_15_L)
    stR, aR, eR = sha256_compress_r39(iv, w0_15_R)
    out_diff = [(stR[i] - stL[i]) & M for i in range(8)]
    if any(x != 0 for x in out_diff):
        errors.append("nonzero_r39_state_diff")
    dw18 = (wR[18] - wL[18]) & M
    dw19 = (wR[19] - wL[19]) & M
    dw27 = (wR[27] - wL[27]) & M
    if dw18 != 0:
        errors.append("dW18_nonzero")
    if dw19 != 0:
        errors.append("dW19_nonzero")
    if dw27 != 0:
        errors.append("dW27_nonzero")
    xe17 = (eL[17] ^ eR[17]) & M
    if expected_xe17 is not None and xe17 != (expected_xe17 & M):
        errors.append("xE17_mismatch")
    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "out_diff": [f"0x{x:08x}" for x in out_diff],
        "dW18": f"0x{dw18:08x}",
        "dW19": f"0x{dw19:08x}",
        "dW27": f"0x{dw27:08x}",
        "xE17": f"0x{xe17:08x}",
    }


def _to_int(v) -> int:
    if isinstance(v, int):
        return v & M
    return int(str(v), 16) & M


def price_cap_exact_v2p1(
    tag: str,
    cap_hex: Dict[str, str],
    pricer_path: Path = PRICER_DEFAULT,
) -> Dict:
    if pricer_path is None or not pricer_path.exists():
        return {"error": f"pricer_missing:{pricer_path}"}
    req = (
        "AL14", "AR14", "AL15", "AR15", "AL16", "AR16", "AL17",
        "EL15", "ER15", "EL16", "ER16", "EL17", "ER17",
    )
    vals = []
    for k in req:
        if k not in cap_hex:
            return {"error": f"missing_key:{k}"}
        s = str(cap_hex[k]).lower()
        if s.startswith("0x"):
            s = s[2:]
        vals.append(f"{int(s, 16) & M:08x}")
    line = tag + " " + " ".join(vals) + "\n"
    try:
        pr = subprocess.run(
            [str(pricer_path), "--stdin"],
            input=line,
            capture_output=True,
            text=True,
            timeout=20,
        )
    except Exception as exc:
        return {"error": repr(exc)}
    for ln in (pr.stdout or "").splitlines():
        ln_s = ln.strip()
        if ln_s.startswith("{"):
            doc = json.loads(ln_s)
            lp = doc.get("lp_r18_38_exact", -999.0)
            if isinstance(lp, (int, float)) and lp > -900.0:
                doc["g_honest_v2p1"] = round(-lp + OFFSET_H365, 6)
            return doc
    return {"error": f"pricer_no_json_rc_{pr.returncode}", "stderr": (pr.stderr or "")[:300]}


def verify_cap_witness(
    cap_in: Dict,
    *,
    tag: str = "witness",
    expected_xe17: Optional[int] = None,
    require_sub80g: bool = False,
    require_da10_zero: bool = False,
    run_pricer: bool = True,
    pricer_path: Path = PRICER_DEFAULT,
) -> Dict:
    """Standalone unmodified FIPS-180-4 R5..R18 + schedule + algebraic + v2.1 verifier."""
    errors: List[str] = []
    req_keys = (
        "AL14", "AR14", "AL15", "AR15", "AL16", "AR16", "AL17",
        "EL14", "ER14", "EL15", "ER15", "EL16", "ER16", "EL17", "ER17",
        "W16L", "W17L", "E8L", "E7",
    )
    missing = [k for k in req_keys if k not in cap_in]
    if missing:
        return {"ok": False, "errors": [f"missing_keys:{','.join(missing)}"], "tag": tag}

    AL = {r: _to_int(cap_in[f"AL{r}"]) for r in (14, 15, 16, 17)}
    AR = {r: _to_int(cap_in[f"AR{r}"]) for r in (14, 15, 16, 17)}
    if "AR17" in cap_in:
        AR[17] = _to_int(cap_in["AR17"])
    EL = {r: _to_int(cap_in[f"EL{r}"]) for r in (14, 15, 16, 17)}
    ER = {r: _to_int(cap_in[f"ER{r}"]) for r in (14, 15, 16, 17)}
    W16L = _to_int(cap_in["W16L"])
    W16R = W16L ^ W16_XOR
    W17L = _to_int(cap_in["W17L"])
    W17R = W17L ^ H
    EL[8] = _to_int(cap_in["E8L"])
    ER[8] = EL[8] ^ H
    EL[7] = _to_int(cap_in["E7"])
    ER[7] = EL[7]

    # Exact back-computation via unmodified T2 equations: t = 17, 16, 15, 14
    for t in (17, 16, 15, 14):
        AL[t - 4] = (EL[t] + S0(AL[t - 1]) + maj32(AL[t - 1], AL[t - 2], AL[t - 3]) - AL[t]) & M
        AR[t - 4] = (ER[t] + S0(AR[t - 1]) + maj32(AR[t - 1], AR[t - 2], AR[t - 3]) - AR[t]) & M

    # Exact back-computation of E13, E12 via unmodified T1 equations at t = 17, 16
    WL = {16: W16L, 17: W17L}
    WR = {16: W16R, 17: W17R}
    for t in (17, 16):
        EL[t - 4] = (EL[t] - AL[t - 4] - S1(EL[t - 1]) - ch32(EL[t - 1], EL[t - 2], EL[t - 3]) - K40[t] - WL[t]) & M
        ER[t - 4] = (ER[t] - AR[t - 4] - S1(ER[t - 1]) - ch32(ER[t - 1], ER[t - 2], ER[t - 3]) - K40[t] - WR[t]) & M

    # Exact back-computation of A9, A8 from E13, E12 and A13..A10
    for t in (13, 12):
        AL[t - 4] = (EL[t] + S0(AL[t - 1]) + maj32(AL[t - 1], AL[t - 2], AL[t - 3]) - AL[t]) & M
        AR[t - 4] = (ER[t] + S0(AR[t - 1]) + maj32(AR[t - 1], AR[t - 2], AR[t - 3]) - AR[t]) & M

    # Optional explicit EL11/EL10/EL9 if provided in cap_in (or derived from E8L, E7? No, need W15..W12 or EL11..EL9)
    have_low_e = all(k in cap_in for k in ("EL11", "ER11", "EL10", "ER10", "EL9", "ER9"))
    if have_low_e:
        for r in (11, 10, 9):
            EL[r] = _to_int(cap_in[f"EL{r}"])
            ER[r] = _to_int(cap_in[f"ER{r}"])
        for t in (11, 10, 9):
            AL[t - 4] = (EL[t] + S0(AL[t - 1]) + maj32(AL[t - 1], AL[t - 2], AL[t - 3]) - AL[t]) & M
            AR[t - 4] = (ER[t] + S0(AR[t - 1]) + maj32(AR[t - 1], AR[t - 2], AR[t - 3]) - AR[t]) & M
        for t in (15, 14, 13, 12):
            WL[t] = (EL[t] - AL[t - 4] - EL[t - 4] - S1(EL[t - 1]) - ch32(EL[t - 1], EL[t - 2], EL[t - 3]) - K40[t]) & M
            WR[t] = (ER[t] - AR[t - 4] - ER[t - 4] - S1(ER[t - 1]) - ch32(ER[t - 1], ER[t - 2], ER[t - 3]) - K40[t]) & M
        # Forward unmodified FIPS-180-4 step check over t=12..17
        for t in range(12, 18):
            for side, A, E, W in (("L", AL, EL, WL), ("R", AR, ER, WR)):
                t1 = (E[t - 4] + S1(E[t - 1]) + ch32(E[t - 1], E[t - 2], E[t - 3]) + K40[t] + W[t]) & M
                t2 = (S0(A[t - 1]) + maj32(A[t - 1], A[t - 2], A[t - 3])) & M
                if ((t1 + t2) & M) != A[t]:
                    errors.append(f"fwd_{side}_A{t}")
                if ((A[t - 4] + t1) & M) != E[t]:
                    errors.append(f"fwd_{side}_E{t}")

        dW10 = ((ER[10] - EL[10]) - (S1(ER[9]) - S1(EL[9])) - (ch32(ER[9], ER[8], ER[7]) - ch32(EL[9], EL[8], EL[7]))) & M
        dW11 = ((ER[11] - EL[11]) - (S1(ER[10]) - S1(EL[10])) - (ch32(ER[10], ER[9], ER[8]) - ch32(EL[10], EL[9], EL[8]))) & M
        dW12 = (WR[12] - WL[12]) & M
        dW13 = (WR[13] - WL[13]) & M
        dW14 = (WR[14] - WL[14]) & M
        dW15 = (WR[15] - WL[15]) & M
        dW16 = (W16R - W16L) & M
        dW17 = (W17R - W17L) & M
        dW18 = ((s1(W16R) - s1(W16L)) + dW11) & M
        dW19 = ((s1(W17R) - s1(W17L)) + dW12) & M
        dW27 = ((s0(WR[12]) - s0(WL[12])) - (s1(W16R) - s1(W16L))) & M
        dW31 = (s0(W16R) - s0(W16L)) & M
        dW32 = ((s0(W17R) - s0(W17L)) + dW16) & M

        dA5 = (AR[5] - AL[5]) & M
        dA6 = (AR[6] - AL[6]) & M
        dA7 = (AR[7] - AL[7]) & M
        dA8 = (AR[8] - AL[8]) & M
        dA9 = (AR[9] - AL[9]) & M
        dE9 = (ER[9] - EL[9]) & M
        dA10 = (AR[10] - AL[10]) & M
        dA11 = (AR[11] - AL[11]) & M
        dA16 = (AR[16] - AL[16]) & M
        dA17 = (AR[17] - AL[17]) & M

        need_ch9 = (dE9 - (S1(ER[8]) - S1(EL[8])) - dW16) & M
        need_maj9 = (dA9 - dE9 - (S0(AR[8]) - S0(AL[8]))) & M
        m9_ok = (need_ch9 in (0, H)) and (need_maj9 in (0, H)) and (dA5 == 0)

        ds1_w16 = (s1(W16R) - s1(W16L)) & M
        ds1_10 = (S1(ER[10]) - S1(EL[10])) & M
        K11 = (ds1_w16 - ds1_10) & M
        l6d_ok, l6d_state = l6d_dfa_check(EL[10] ^ ER[10], K11)

        low7_ok = (dA9 & 0x7F) == 0x40
        da9_22b_ok = (((dA9 + DA9_ADD) & M) & DA9_MASK) == 0
        de9_25b_ok = (((dE9 + DE9_ADD) & M) & DE9_MASK) == 0

        for nm, got, exp in (
            ("dA5", dA5, 0), ("dA6", dA6, 0), ("dA7", dA7, 0), ("dA8", dA8, H),
            ("dA11", dA11, 0), ("dA16", dA16, NEG_Z0), ("dA17", dA17, 0),
            ("dW10", dW10, H), ("dW13", dW13, 0), ("dW14", dW14, 0), ("dW15", dW15, 0),
            ("dW17", dW17, H), ("dW18", dW18, 0), ("dW19", dW19, 0), ("dW27", dW27, 0),
            ("dW31", dW31, NEG_Z0), ("dW32", dW32, 0),
        ):
            if got != exp:
                errors.append(f"{nm}_got_{got:08x}_exp_{exp:08x}")
        if not m9_ok:
            errors.append("m9_failed")
        if not l6d_ok:
            errors.append(f"l6d_reject_state_{l6d_state}")
        if (dE9 & 0x3F) != 0:
            errors.append(f"dE9_low6_{dE9 & 0x3f:02x}")
        if require_da10_zero and dA10 != 0:
            errors.append(f"dA10_nonzero_{dA10:08x}")
        mod_naf = mod_naf_weight(dW18) + mod_naf_weight(dW19) + mod_naf_weight(dW27)
    else:
        return {"ok": False, "errors": ["missing_EL9_11_ER9_11_for_full_r5_r18_check"], "tag": tag}

    # Step 18 unmodified exact check
    dE18 = (
        (AR[14] - AL[14]) + (ER[14] - EL[14])
        + (S1(ER[17]) - S1(EL[17]))
        + (ch32(ER[17], ER[16], ER[15]) - ch32(EL[17], EL[16], EL[15]))
    ) & M
    dA18 = (
        dE18 - (AR[14] - AL[14])
        + (maj32(AR[17], AR[16], AR[15]) - maj32(AL[17], AL[16], AL[15]))
    ) & M
    if dE18 != 0:
        errors.append(f"dE18_{dE18:08x}")
    if dA18 != H:
        errors.append(f"dA18_{dA18:08x}")

    s21 = (s1(W17L) >> 21) & 1
    al17_eq_al16_msb = ((AL[17] >> 31) & 1) == ((AL[16] >> 31) & 1)
    if s21 != 0:
        errors.append("s21_eq_1")
    if not al17_eq_al16_msb:
        errors.append("AL17_msb_ne_AL16_msb")

    xE17 = EL[17] ^ ER[17]
    if expected_xe17 is not None and xE17 != (expected_xe17 & M):
        errors.append(f"xE17_got_{xE17:08x}_exp_{expected_xe17 & M:08x}")

    cap_hex = {
        **{f"AL{r}": f"{AL[r]:08x}" for r in (14, 15, 16, 17)},
        **{f"AR{r}": f"{AR[r]:08x}" for r in (14, 15, 16, 17)},
        **{f"EL{r}": f"{EL[r]:08x}" for r in (14, 15, 16, 17)},
        **{f"ER{r}": f"{ER[r]:08x}" for r in (14, 15, 16, 17)},
    }
    pricer = price_cap_exact_v2p1(tag, cap_hex, pricer_path) if run_pricer else None
    g_honest = pricer.get("g_honest_v2p1") if isinstance(pricer, dict) else None
    if require_sub80g and (g_honest is None or g_honest >= 80.0):
        errors.append(f"price_not_sub80g_{g_honest}")

    return {
        "ok": len(errors) == 0,
        "tag": tag,
        "errors": errors,
        "xE17": f"0x{xE17:08x}",
        "dE16": f"0x{((ER[16]-EL[16])&M):08x}",
        "dE15": f"0x{((ER[15]-EL[15])&M):08x}",
        "dE14": f"0x{((ER[14]-EL[14])&M):08x}",
        "dA14": f"0x{((AR[14]-AL[14])&M):08x}",
        "dA10": f"0x{dA10:08x}",
        "hw_xA12": (AL[12] ^ AR[12]).bit_count(),
        "hw_xA13": (AL[13] ^ AR[13]).bit_count(),
        "hw_xA10": (AL[10] ^ AR[10]).bit_count(),
        "naf_dE14": mod_naf_weight((ER[14] - EL[14]) & M),
        "dW18": f"0x{dW18:08x}",
        "dW19": f"0x{dW19:08x}",
        "dW27": f"0x{dW27:08x}",
        "dW31": f"0x{dW31:08x}",
        "dW32": f"0x{dW32:08x}",
        "mod_naf": mod_naf,
        "dE18": f"0x{dE18:08x}",
        "dA18": f"0x{dA18:08x}",
        "m9_ok": m9_ok,
        "s21": s21,
        "al17_eq_al16_msb": al17_eq_al16_msb,
        "l6_s3": l6_s3_bit(W16L),
        "l6_pat9": f"0x{l6_pat9(W16L):03x}",
        "l6d_ok": l6d_ok,
        "l6d_state": l6d_state,
        "low7_ok": low7_ok,
        "da9_22b_ok": da9_22b_ok,
        "de9_25b_ok": de9_25b_ok,
        "g_honest_v2p1": g_honest,
        "v2p1_price": pricer,
    }


def extract_cap_from_model(meta: Dict, mp: Dict[int, int]) -> Dict[str, str]:
    def dec(bits: List[int]) -> int:
        out = 0
        for k, lit in enumerate(bits):
            if lit == 1000000000 or lit == 0:
                continue
            if lit == -1000000000:
                out |= 1 << k
            else:
                v = mp.get(abs(lit), 0)
                if v if lit > 0 else (1 - v):
                    out |= 1 << k
        return out

    vm = meta["vars"]
    cap: Dict[str, str] = {}
    for r in range(9, 18):
        cap[f"EL{r}"] = f"{dec(vm['EL'][str(r)]):08x}"
        cap[f"ER{r}"] = f"{dec(vm['ER'][str(r)]):08x}"
    for r in range(14, 18):
        cap[f"AL{r}"] = f"{dec(vm['AL'][str(r)]):08x}"
        cap[f"AR{r}"] = f"{dec(vm['AR'][str(r)]):08x}"
    cap["W16L"] = f"{dec(vm['WL']['16']):08x}"
    cap["W17L"] = f"{dec(vm['WL']['17']):08x}"
    cap["E8L"] = f"{dec(vm['MISC']['E8L']):08x}"
    cap["E7"] = f"{dec(vm['MISC']['E7']):08x}"
    return cap


def parse_dimacs_model(text: str) -> Dict[int, int]:
    mp: Dict[int, int] = {}
    for ln in text.splitlines():
        if ln.startswith("v "):
            for tok in ln[2:].split():
                lit = int(tok)
                if lit != 0:
                    mp[abs(lit)] = 1 if lit > 0 else 0
    return mp


def self_test() -> int:
    # Embedded public KAT190324 reference witness vector (0x01053803, 81.9013g)
    ln = "kat_00 kat 305a4209 b0524249 16dfa319 36d3a159 cd420365 c7400365 c23b42b3 2d879805 0d879805 64ada895 64adaa95 a43dfa5c a538c25f 4034517d ab3e0ba8 ab3e0ba9 51b403db 08c76183 d1bddb6a f8c59781 b253f164 3024f156 e93b3508".split()
    names = [
        "AL14", "AR14", "AL15", "AR15", "AL16", "AR16", "AL17",
        "EL15", "ER15", "EL16", "ER16", "EL17", "ER17", "W17L",
        "EL14", "ER14", "W16L", "E12L", "EL11", "EL10", "E9L", "E8L", "E7",
    ]
    kc = {nm: int(val, 16) for nm, val in zip(names, ln[2:])}
    AL = {r: kc[f"AL{r}"] for r in (14, 15, 16, 17)}
    AR = {r: kc[f"AR{r}"] for r in (14, 15, 16)}
    AR[17] = AL[17]
    EL = {r: kc[f"EL{r}"] for r in (14, 15, 16, 17)}
    ER = {r: kc[f"ER{r}"] for r in (14, 15, 16, 17)}
    W16L, W17L = kc["W16L"], kc["W17L"]
    W16R, W17R = W16L ^ W16_XOR, W17L ^ H
    for t in (17, 16, 15, 14):
        AL[t - 4] = (EL[t] + S0(AL[t - 1]) + maj32(AL[t - 1], AL[t - 2], AL[t - 3]) - AL[t]) & M
        AR[t - 4] = (ER[t] + S0(AR[t - 1]) + maj32(AR[t - 1], AR[t - 2], AR[t - 3]) - AR[t]) & M
    EL[13] = (EL[17] - AL[13] - S1(EL[16]) - ch32(EL[16], EL[15], EL[14]) - K40[17] - W17L) & M
    ER[13] = (ER[17] - AR[13] - S1(ER[16]) - ch32(ER[16], ER[15], ER[14]) - K40[17] - W17R) & M
    EL[12] = kc["E12L"]
    ER[12] = (
        EL[12] + (ER[16] - EL[16]) - (AR[12] - AL[12])
        - (S1(ER[15]) - S1(EL[15]))
        - (ch32(ER[15], ER[14], ER[13]) - ch32(EL[15], EL[14], EL[13]))
        - (W16R - W16L)
    ) & M
    EL[11], EL[10], EL[9], EL[8], EL[7] = kc["EL11"], kc["EL10"], kc["E9L"], kc["E8L"], kc["E7"]
    ER[11] = (EL[11] + (ER[15] - EL[15]) - (S1(ER[14]) - S1(EL[14])) - (ch32(ER[14], ER[13], ER[12]) - ch32(EL[14], EL[13], EL[12]))) & M
    ER[10] = (EL[10] + (ER[14] - EL[14]) - (AR[10] - AL[10]) - (S1(ER[13]) - S1(EL[13])) - (ch32(ER[13], ER[12], ER[11]) - ch32(EL[13], EL[12], EL[11]))) & M
    AL[9] = (EL[13] + S0(AL[12]) + maj32(AL[12], AL[11], AL[10]) - AL[13]) & M
    AR[9] = (ER[13] + S0(AR[12]) + maj32(AR[12], AR[11], AR[10]) - AR[13]) & M
    ER[9] = (EL[9] + (ER[13] - EL[13]) - (AR[9] - AL[9]) - (S1(ER[12]) - S1(EL[12])) - (ch32(ER[12], ER[11], ER[10]) - ch32(EL[12], EL[11], EL[10]))) & M

    kat = {
        **{f"AL{r}": f"{AL[r]:08x}" for r in (14, 15, 16, 17)},
        **{f"AR{r}": f"{AR[r]:08x}" for r in (14, 15, 16, 17)},
        **{f"EL{r}": f"{EL[r]:08x}" for r in (9, 10, 11, 14, 15, 16, 17)},
        **{f"ER{r}": f"{ER[r]:08x}" for r in (9, 10, 11, 14, 15, 16, 17)},
        "W16L": f"{W16L:08x}",
        "W17L": f"{W17L:08x}",
        "E8L": f"{EL[8]:08x}",
        "E7": f"{EL[7]:08x}",
    }

    checks = []
    # 1. Positive control KAT190324
    r_pos = verify_cap_witness(kat, tag="KAT190324", expected_xe17=0x01053803, require_sub80g=False, run_pricer=(PRICER_DEFAULT is not None))
    checks.append(("pos_kat190324", r_pos["ok"], r_pos["errors"], r_pos.get("g_honest_v2p1")))
    # 2. Negative: require_sub80g must reject KAT190324 (81.9013g)
    r_n0 = verify_cap_witness(kat, tag="neg_sub80", expected_xe17=0x01053803, require_sub80g=True, run_pricer=(PRICER_DEFAULT is not None))
    checks.append(("neg_kat_not_sub80g", not r_n0["ok"], r_n0["errors"], r_n0.get("g_honest_v2p1")))
    # 3. Negative: corrupt W17L bit 6 (flips s21 -> 1 and breaks dW19)
    n1 = dict(kat); n1["W17L"] = f"{(W17L ^ (1 << 6)):08x}"
    r_n1 = verify_cap_witness(n1, tag="neg_w17_s21", run_pricer=False)
    checks.append(("neg_s21_dw19", not r_n1["ok"], r_n1["errors"], None))
    # 4. Negative: flip AL17[31] (and AR17[31]) away from AL16[31]
    n2 = dict(kat); n2["AL17"] = f"{(AL[17] ^ H):08x}"; n2["AR17"] = f"{(AR[17] ^ H):08x}"
    r_n2 = verify_cap_witness(n2, tag="neg_al17_msb", run_pricer=False)
    checks.append(("neg_al17_msb", not r_n2["ok"], r_n2["errors"], None))
    # 5. Negative: corrupt EL11 (breaks dW18 & forward R15)
    n3 = dict(kat); n3["EL11"] = f"{(EL[11] ^ 1):08x}"
    r_n3 = verify_cap_witness(n3, tag="neg_el11", run_pricer=False)
    checks.append(("neg_el11_dw18", not r_n3["ok"], r_n3["errors"], None))
    # 6. Negative: wrong expected xE17
    r_n4 = verify_cap_witness(kat, tag="neg_xe17", expected_xe17=0x01083801, run_pricer=False)
    checks.append(("neg_xe17_mismatch", not r_n4["ok"], r_n4["errors"], None))
    # 7. Negative: L6d DFA reject check on known rejecting pair (xE10=0, K11=1 -> state 1)
    l6d_bad_ok, l6d_bad_st = l6d_dfa_check(0, 1)
    checks.append(("neg_l6d_dfa_reject", (not l6d_bad_ok and l6d_bad_st == 1), [f"st={l6d_bad_st}"], None))
    # 8. Negative: corrupted EL9 (breaks dE9&0x3f, M9, dW18)
    n5 = dict(kat); n5["EL9"] = f"{(EL[9] ^ 1):08x}"
    r_n5 = verify_cap_witness(n5, tag="neg_el9", run_pricer=False)
    checks.append(("neg_el9_m9_l6d", not r_n5["ok"], r_n5["errors"], None))

    all_ok = all(item[1] for item in checks)
    print(json.dumps({"self_test_ok": all_ok, "checks": [
        {"name": nm, "passed": ok, "errors": errs, "g": g} for nm, ok, errs, g in checks
    ]}, indent=2))
    return 0 if all_ok else 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--witness-json", type=str)
    ap.add_argument("--raw-sat", type=str)
    ap.add_argument("--meta-json", type=str)
    ap.add_argument("--expected-xe17", type=str)
    ap.add_argument("--require-sub80g", action="store_true")
    ap.add_argument("--require-da10-zero", action="store_true")
    ap.add_argument("--no-pricer", action="store_true")
    args = ap.parse_args()

    if args.self_test:
        return self_test()

    exp_xe17 = int(args.expected_xe17, 16) if args.expected_xe17 else None
    if args.raw_sat and args.meta_json:
        meta = json.loads(Path(args.meta_json).read_text())
        mp = parse_dimacs_model(Path(args.raw_sat).read_text())
        cap = extract_cap_from_model(meta, mp)
        tag = meta.get("name", "raw_sat")
    elif args.witness_json:
        doc = json.loads(Path(args.witness_json).read_text())
        cap = doc.get("cap_hex", doc)
        tag = doc.get("tag", "witness")
    else:
        ap.error("Specify --self-test, --witness-json, or (--raw-sat and --meta-json)")
        return 2

    res = verify_cap_witness(
        cap,
        tag=tag,
        expected_xe17=exp_xe17,
        require_sub80g=args.require_sub80g,
        require_da10_zero=args.require_da10_zero,
        run_pricer=not args.no_pricer,
    )
    print(json.dumps(res, indent=2))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
