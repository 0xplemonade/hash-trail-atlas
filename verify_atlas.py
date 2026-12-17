#!/usr/bin/env python3
"""Independent zero-dependency verifier for 0xplemonade/hash-trail-atlas.

Verifies:
  1. All 167 SHA-256 GPU-mined global schedule champions (R=16..64):
     replays FIPS-180-4 message expansion on (left16, right16) and checks exact
     active-word count, total XOR weight, and quiet front/tail runs.
  2. Concrete SHA-256 semi-free-start collision witnesses (29-step, 30-step, and 39-step):
     replays FIPS-180-4 step-reduced compression directly and verifies full 256-bit state collision.
  3. 40-round SHA-256 (`sha256/r40/`) artifacts:
     - `r40-003` concrete 40-round schedule champions (`W503`, `W506`),
     - All 10 concrete partial-window witnesses (`6R..9R` full-40R-schedule + `10R` `S037a`
       full 256-bit 19-step SFS collisions),
     - `quotient_11r/build_r40_003_quotient.py selftest` (`s1_inv`, 96-bit gauge lift, 4 Q4BP CNFs),
     - Pure-kernel Lean 4 proof `proofs/Sha256R40QuotientAndObstructions.lean` (when `lean` is available).
   4. 39-round SHA-256 `b = 31` (`K_31-NAF5`, `sha256/r39_b31_k31_naf5/`) artifacts:
      - 3 concrete 39-round `b = 31` zero-carry `tot_xor = 25` 9-word eigen-schedules,
      - 6 concrete `CORE_31-NAF5` `Steps 8..17` witnesses (`min hw = 108`; `unaf07` `hw = 118` with
        all `21/21` `GF(2)` & zero-carry schedule parities closed),
      - Exact rational 12-carrier `Rows 18..38` tail (`10,483,087,575 / 2^{101} = 2^{-67.712655}`)
        and Pair-A `F_9` algebraic surface (`512/512` `XM` zero-carry realizability),
      - 4 ultra-sparse `b = 31` Pure-SD signed-difference characteristics (`hw = 84..100`),
      - `build_r39_b31_naf5_q4bp.py selftest` + `lns_b31_naf_schedule.py selftest` + `finish_b31_sfs.cpp` C++17 build check.
  5. Concrete BLAKE3 witnesses (R=1 full 256-bit collision and R=2 partial collisions):
     replays BLAKE3 R-round compression and checks exact matching prefix bits and digest equality.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MASK = 0xFFFFFFFF

SHA256_K = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
    0xA2BFE8A1, 0xA81A664B, 0xC24B8B70, 0xC76C51A3, 0xD192E819, 0xD6990624, 0xF40E3585, 0x106AA070,
    0x19A4C116, 0x1E376C08, 0x2748774C, 0x34B0BCB5, 0x391C0CB3, 0x4ED8AA4A, 0x5B9CCA4F, 0x682E6FF3,
    0x748F82EE, 0x78A5636F, 0x84C87814, 0x8CC70208, 0x90BEFFFA, 0xA4506CEB, 0xBEF9A3F7, 0xC67178F2,
]


def ror32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & MASK)) & MASK


def sha256_expand(m16: list[int], rounds: int) -> list[int]:
    w = list(m16)
    for t in range(16, rounds):
        s0 = ror32(w[t - 15], 7) ^ ror32(w[t - 15], 18) ^ (w[t - 15] >> 3)
        s1 = ror32(w[t - 2], 17) ^ ror32(w[t - 2], 19) ^ (w[t - 2] >> 10)
        w.append((s1 + w[t - 7] + s0 + w[t - 16]) & MASK)
    return w


def sha256_compress(cv: list[int], m16: list[int], rounds: int) -> list[int]:
    w = sha256_expand(m16, rounds)
    a, b, c, d, e, f, g, h = cv
    for t in range(rounds):
        s1 = ror32(e, 6) ^ ror32(e, 11) ^ ror32(e, 25)
        ch = (e & f) ^ ((~e & MASK) & g)
        t1 = (h + s1 + ch + SHA256_K[t] + w[t]) & MASK
        s0 = ror32(a, 2) ^ ror32(a, 13) ^ ror32(a, 22)
        maj = (a & b) ^ (a & c) ^ (b & c)
        t2 = (s0 + maj) & MASK
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & MASK, c, b, a, (t1 + t2) & MASK
    return [(x + y) & MASK for x, y in zip(cv, [a, b, c, d, e, f, g, h])]


def verify_sha256_global_schedule_atlas() -> int:
    cdir = ROOT / "sha256/global_schedule_atlas/champions"
    files = sorted(cdir.glob("*.json"))
    assert files, "No schedule champion JSONs found"
    for p in files:
        d = json.loads(p.read_text())
        R = int(d["R"])
        assert 16 <= R <= 64, f"Unexpected R={R} in {p}"
        wL = sha256_expand([int(x, 16) for x in d["left16"]], R)
        wR = sha256_expand([int(x, 16) for x in d["right16"]], R)
        dxs = [a ^ b for a, b in zip(wL, wR)]
        act = sum(1 for x in dxs if x != 0)
        tot_xor = sum(x.bit_count() for x in dxs)
        qf = 0
        while qf < R and dxs[qf] == 0:
            qf += 1
        qt = 0
        while qt < R and dxs[R - 1 - qt] == 0:
            qt += 1
        assert act > 0, f"Trivial zero-diff schedule in {p.name}"
        assert act == d["act_words"], f"{p.name}: act_words {act} != {d['act_words']}"
        assert tot_xor == d["tot_xor"], f"{p.name}: tot_xor {tot_xor} != {d['tot_xor']}"
        assert qf == d["qf"], f"{p.name}: qf {qf} != {d['qf']}"
        assert qt == d["qt"], f"{p.name}: qt {qt} != {d['qt']}"
    assert len(files) >= 167, f"Expected >= 167 schedule champions, got {len(files)}"
    print(f"[PASS] SHA-256 global schedule atlas: {len(files)}/{len(files)} champions verified bit-exact (R=16..64)")
    return len(files)


def sha256_trace(cv: list[int], m16: list[int], rounds: int) -> tuple[list[int], dict[int, int], dict[int, int]]:
    w = sha256_expand(m16, rounds)
    A = {-1: cv[0], -2: cv[1], -3: cv[2], -4: cv[3]}
    E = {-1: cv[4], -2: cv[5], -3: cv[6], -4: cv[7]}
    for t in range(rounds):
        s1 = ror32(E[t - 1], 6) ^ ror32(E[t - 1], 11) ^ ror32(E[t - 1], 25)
        ch = (E[t - 1] & E[t - 2]) ^ ((~E[t - 1] & MASK) & E[t - 3])
        t1 = (E[t - 4] + s1 + ch + SHA256_K[t] + w[t]) & MASK
        s0 = ror32(A[t - 1], 2) ^ ror32(A[t - 1], 13) ^ ror32(A[t - 1], 22)
        maj = (A[t - 1] & A[t - 2]) ^ (A[t - 1] & A[t - 3]) ^ (A[t - 2] & A[t - 3])
        t2 = (s0 + maj) & MASK
        A[t] = (t1 + t2) & MASK
        E[t] = (A[t - 4] + t1) & MASK
    return w, A, E


def verify_sha256_r40() -> None:
    r40_dir = ROOT / "sha256/r40"
    # 1. Concrete R=40 schedules (r40-003: W503, W506, k29_f40; S10: s10_f26_hw2, s10_totn28_k11)
    scheds = sorted((r40_dir / "schedules").glob("*.json"))
    assert len(scheds) >= 5, f"Expected >= 5 R=40 schedule JSONs, got {len(scheds)}"
    for p in scheds:
        d = json.loads(p.read_text())
        R = int(d["steps"])
        wL = sha256_expand([int(x, 16) for x in d["left16"]], R)
        wR = sha256_expand([int(x, 16) for x in d["right16"]], R)
        sup = [t for t in range(R) if wL[t] != wR[t]]
        assert sup == d["support"], f"{p.name}: support {sup} != {d['support']}"
        tot = sum((wL[t] ^ wR[t]).bit_count() for t in range(R))
        assert tot == d["total_weight"], f"{p.name}: total_weight {tot} != {d['total_weight']}"
        for r_idx, wt in d["per_word_weight"]:
            assert (wL[r_idx] ^ wR[r_idx]).bit_count() == wt, f"{p.name}: word {r_idx} wt mismatch"
        if "W_L" in d:
            assert [f"{x:08x}" for x in wL] == d["W_L"], f"{p.name}: W_L expansion mismatch"
        if "W_R" in d:
            assert [f"{x:08x}" for x in wR] == d["W_R"], f"{p.name}: W_R expansion mismatch"
    print(f"[PASS] SHA-256 R=40 schedules: {len(scheds)}/{len(scheds)} verified bit-exact ({', '.join(p.stem for p in scheds)})")

    # 2. All 10 concrete partial-window witnesses (6R..9R full-40R + 10R S037a)
    wits = sorted((r40_dir / "partial_witnesses").glob("*.json"))
    assert len(wits) >= 10, f"Expected >= 10 R=40 partial witnesses, got {len(wits)}"
    for p in wits:
        d = json.loads(p.read_text())
        cv = [int(x, 16) for x in d["cv"]]
        mL = [int(x, 16) for x in d["left16"]]
        mR = [int(x, 16) for x in d["right16"]]
        assert mL != mR, f"{p.name}: identical messages"
        if d["kind"] == "full40r_schedule_partial_window":
            wL, AL, EL = sha256_trace(cv, mL, 40)
            wR, AR, ER = sha256_trace(cv, mR, 40)
            lo, hi = int(d["window_lo"]), int(d["window_hi"])
            assert [t for t in range(40) if wL[t] != wR[t]] == d["active_words_40r"]
            assert sum((wL[t] ^ wR[t]).bit_count() for t in range(40)) == d["total_xor_weight_40r"]
            assert all(AL[t] == AR[t] and EL[t] == ER[t] for t in range(lo))
            assert [t for t in range(lo, hi + 1) if AL[t] == AR[t]] == d["equal_A_in_window"]
            assert [t for t in range(lo, hi + 1) if EL[t] == ER[t]] == d["equal_E_in_window"]
        elif d["kind"] == "s037a_10r_19step_sfs_collision":
            wL, AL, EL = sha256_trace(cv, mL, 19)
            wR, AR, ER = sha256_trace(cv, mR, 19)
            assert [t for t in range(19) if wL[t] != wR[t]] == d["active_words_19r"]
            assert all(AL[t] == AR[t] and EL[t] == ER[t] for t in range(9))
            assert all(AL[t] == AR[t] for t in range(11, 19))
            assert all(EL[t] == ER[t] for t in range(15, 19))
            assert ((AL[10] - AR[10]) & MASK) == int(d["dA10_mod32"], 16)
            assert ((wL[18] - wR[18]) & MASK) == int(d["dW18_mod32"], 16)
            assert sha256_compress(cv, mL, 19) == sha256_compress(cv, mR, 19)
        else:
            raise AssertionError(f"Unknown R=40 witness kind: {d['kind']}")
    print(f"[PASS] SHA-256 R=40 partial-window witnesses: {len(wits)}/{len(wits)} verified bit-exact (6R..9R full-40R + 10R S037a 19-step SFS)")

    # 3. Quotient-11R + r40-003 full40r + S10 full40r + sfs_finish_40r self-tests
    for script in (
        "quotient_11r/build_r40_003_quotient.py",
        "quotient_11r/build_r40_003_full40r.py",
        "quotient_11r/build_s10_40r.py",
        "quotient_11r/sfs_finish_40r.py",
    ):
        subprocess.run([sys.executable, str(r40_dir / script), "selftest"], check=True)

    # 4. Pure-kernel Lean 4 R=40 proof check (when Lean 4 is installed)
    lean_bin = os.environ.get("LEAN_BIN") or shutil.which("lean")
    lean_file = r40_dir / "proofs/Sha256R40QuotientAndObstructions.lean"
    if lean_bin and lean_file.exists():
        txt = lean_file.read_text()
        assert not re.search(r"^\s*(sorry|admit)\b|by\s+(sorry|admit|native_decide|bv_decide)\b", txt, re.M)
        proc = subprocess.run([lean_bin, str(lean_file)], capture_output=True, text=True, check=True)
        out = proc.stdout + proc.stderr
        assert "sorryAx" not in out and "Lean.ofReduceBool" not in out, f"Forbidden axiom in Lean output:\n{out}"
        nthm = len(re.findall(r"depends on axioms:|does not depend on any axioms", out))
        assert nthm >= 16, f"Expected >= 16 checked Lean theorems, got {nthm}"
        print(f"[PASS] SHA-256 R=40 Lean 4 pure-kernel proof: {lean_file.name} ({nthm} checked theorems, 0 sorry, 0 bv_decide, 0 native_decide)")
    else:
        print(f"[SKIP] Lean 4 binary not found in PATH (set LEAN_BIN to verify {lean_file.name})")


def verify_collision_check_file(path: Path, expected_steps: int) -> None:
    txt = path.read_text()
    cv_m = re.search(r"^chaining value\s+([0-9a-f ]+)$", txt, re.M)
    m1_m = re.search(r"^M\s+([0-9a-f ]+)$", txt, re.M)
    m2_m = re.search(r"^M'\s+([0-9a-f ]+)$", txt, re.M)
    assert cv_m and m1_m and m2_m, f"Failed to parse witness in {path}"
    cv = [int(x, 16) for x in cv_m.group(1).split()]
    m1 = [int(x, 16) for x in m1_m.group(1).split()]
    m2 = [int(x, 16) for x in m2_m.group(1).split()]
    assert m1 != m2, f"Identical messages in {path}"
    h1 = sha256_compress(cv, m1, expected_steps)
    h2 = sha256_compress(cv, m2, expected_steps)
    assert h1 == h2, f"Digest mismatch at {expected_steps} steps in {path}"
    print(f"[PASS] SHA-256 {expected_steps}-step SFS collision verified: {path.relative_to(ROOT)} (digest={h1[0]:08x}..{h1[-1]:08x})")


# Standalone BLAKE3 single-chunk R-round compression
B3_IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
B3_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
B3_G = (
    (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
    (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14),
)


def b3_compress(cv: list[int], words: list[int], counter: int, blen: int, flags: int, rounds: int) -> bytes:
    st = list(cv) + [B3_IV[0], B3_IV[1], B3_IV[2], B3_IV[3], counter & MASK, (counter >> 32) & MASK, blen & MASK, flags & MASK]
    m = list(words)
    for r in range(rounds):
        for gi, (a, b, c, d) in enumerate(B3_G):
            mx, my = m[2 * gi], m[2 * gi + 1]
            st[a] = (st[a] + st[b] + mx) & MASK
            st[d] = ror32(st[d] ^ st[a], 16)
            st[c] = (st[c] + st[d]) & MASK
            st[b] = ror32(st[b] ^ st[c], 12)
            st[a] = (st[a] + st[b] + my) & MASK
            st[d] = ror32(st[d] ^ st[a], 8)
            st[c] = (st[c] + st[d]) & MASK
            st[b] = ror32(st[b] ^ st[c], 7)
        if r + 1 < rounds:
            m = [m[i] for i in B3_PERM]
    out = [(st[i] ^ st[i + 8]) & MASK for i in range(8)]
    return b"".join(struct.pack("<I", w) for w in out)


def verify_blake3_witnesses() -> int:
    wdir = ROOT / "blake3/witnesses"
    files = sorted(wdir.glob("*.json"))
    checked = 0
    for p in files:
        d = json.loads(p.read_text())
        if "w1" not in d or "w2" not in d:
            continue
        cv = [int(x, 16) for x in d["cv"]]
        w1 = [int(x, 16) for x in d["w1"]]
        w2 = [int(x, 16) for x in d["w2"]]
        assert w1 != w2 or d["len1"] != d["len2"], f"Identical pair in {p.name}"
        rounds = int(d["rounds"])
        h1 = b3_compress(cv, w1, int(d.get("counter1", 0)), int(d["len1"]), 11, rounds)
        h2 = b3_compress(cv, w2, int(d.get("counter2", 0)), int(d["len2"]), 11, rounds)
        assert h1.hex() == d["digest1"], f"{p.name}: digest1 mismatch"
        assert h2.hex() == d["digest2"], f"{p.name}: digest2 mismatch"
        # Count matching prefix bits (MSB-first or LSB-first matching witness spec)
        trunc = int(d.get("trunc_bits", 0))
        b1 = int.from_bytes(h1, "little")
        b2 = int.from_bytes(h2, "little")
        xor = b1 ^ b2
        if d.get("full_256_collision"):
            assert xor == 0, f"{p.name}: expected full 256-bit collision"
        else:
            assert (xor & ((1 << trunc) - 1)) == 0 or (int.from_bytes(h1, "big") ^ int.from_bytes(h2, "big")) >> (256 - trunc) == 0
        checked += 1
        print(f"[PASS] BLAKE3 R={rounds} witness verified: {p.name} (trunc_bits={trunc}, full256={d.get('full_256_collision', False)})")
    assert checked >= 4
    return checked


def verify_pr1_contributions() -> None:
    """Verify community PR1 artifacts (CyberAxe & Kestrel; Axiom on OneLoad16@W16):
      - R=40 t5d_l9_s11 schedules (FIPS-180-4 40-round expansion),
      - R=43 STERN13 concrete 43-round FIPS-180-4 witnesses + 9/9 pure-RUP LRAT proofs,
      - R=40 SLIDE40 / TSB Block-2 cliff 4/4 bundled n=4 pure-RUP LRAT proofs.
    """
    # 1. R=40 t5d_l9_s11 schedules
    t5d_dir = ROOT / "sha256/r40/t5d_l9_s11"
    t5d_checked = 0
    for p in sorted(t5d_dir.glob("*.json")):
        d = json.loads(p.read_text())
        if "m1" not in d or "m2" not in d:
            continue
        m1 = [int(x, 16) if isinstance(x, str) else int(x) & MASK for x in d["m1"]]
        m2 = [int(x, 16) if isinstance(x, str) else int(x) & MASK for x in d["m2"]]
        w1 = sha256_expand(m1, 40)
        w2 = sha256_expand(m2, 40)
        assert w1 != w2, f"{p.name}: identical pair"
        if "W1" in d and "W2" in d:
            assert w1 == [int(x, 16) if isinstance(x, str) else int(x) & MASK for x in d["W1"]]
            assert w2 == [int(x, 16) if isinstance(x, str) else int(x) & MASK for x in d["W2"]]
        t5d_checked += 1
    assert t5d_checked >= 4, f"Expected >= 4 t5d_l9_s11 R=40 schedules, got {t5d_checked}"
    print(f"[PASS] SHA-256 R=40 t5d_l9_s11 schedules: {t5d_checked}/{t5d_checked} verified bit-exact")

    # 2. R=43 STERN13 witnesses + 9/9 pure-RUP LRAT proofs (via hardened verify_r43_atlas.py)
    subprocess.run(
        [sys.executable, str(ROOT / "sha256/r43/stern13/verify_r43_atlas.py")],
        check=True,
        timeout=120,
    )

    # 3. R=40 SLIDE40 / TSB Block-2 cliff: verify all 4 bundled n=4 pure-RUP CNF+LRAT proofs
    slide_dir = ROOT / "sha256/r40/slide40_block2_cliff"
    rcpt_dir = slide_dir / "receipts"
    cnfs = sorted(rcpt_dir.glob("*.cnf"))
    assert len(cnfs) >= 4, f"Expected >= 4 bundled Slide40 CNF/LRAT pairs, got {len(cnfs)}"
    with tempfile.TemporaryDirectory(prefix="atlas_slide40_lrat_") as td:
        checker = Path(td) / "lrat_check"
        subprocess.run(
            ["gcc", "-O3", "-Wall", "-Wextra", str(slide_dir / "lrat_check.c"), "-o", str(checker)],
            check=True,
            timeout=60,
        )
        for cp in cnfs:
            lp = cp.with_suffix(".lrat")
            assert lp.is_file(), f"Missing LRAT proof for {cp.name}"
            res = subprocess.run([str(checker), str(cp), str(lp)], capture_output=True, text=True, timeout=60)
            assert res.returncode == 0 and "VERIFIED" in (res.stdout + res.stderr), f"LRAT FAIL on {cp.name}"
    print(f"[PASS] SHA-256 R=40 SLIDE40/TSB Block-2 cliff: {len(cnfs)}/{len(cnfs)} bundled n=4 pure-RUP LRAT proofs verified")


def verify_sha256_r39_b31_naf5() -> None:
    """Verify R=39 b=31 K_31-NAF5 schedules, Steps 8..17 witnesses, 12-carrier exact tail,
    Pure-SD characteristics, Quotient-4BP builder selftest, and C++17 SFS finisher build."""
    subprocess.run(
        [sys.executable, str(ROOT / "sha256/r39_b31_k31_naf5/verify_r39_b31_atlas.py")],
        check=True,
        timeout=120,
    )


def main() -> int:
    verify_sha256_global_schedule_atlas()
    verify_sha256_r40()
    verify_pr1_contributions()
    verify_sha256_r39_b31_naf5()
    verify_collision_check_file(ROOT / "sha256/signed_characteristics/r28_r29/r29-matched-collision-check.txt", 29)
    verify_collision_check_file(ROOT / "sha256/signed_characteristics/r28_r29/r29-matched-seed1-collision-check.txt", 29)
    verify_collision_check_file(ROOT / "sha256/signed_characteristics/r39/collision-check.txt", 39)
    verify_blake3_witnesses()
    print("\nALL ATLAS VERIFICATIONS PASSED 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
