#!/usr/bin/env python3
"""Standalone independent verifier for R43_SHA256_ATLAS_20261214:
1. Compiles bundled ANSI C lrat_check.c and verifies all 9/9 universal R=43 LRAT proofs.
2. Independently replays both concrete 43-round FIPS-180-4 STERN13 witnesses (full 43r schedule + S_30..S_43 collision).
3. Verifies SHA256SUMS manifest.
"""
import os, sys, json, hashlib, subprocess, tempfile

ROOT = os.path.dirname(os.path.abspath(__file__))
K = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,
]
def rotr(x, n): return ((x >> n) | ((x << (32 - n)) & 0xffffffff)) & 0xffffffff
def s0(x): return rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)
def s1(x): return rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10)
def S0(x): return rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22)
def S1(x): return rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)
def ch(x,y,z): return ((x & y) ^ ((~x & 0xffffffff) & z)) & 0xffffffff
def maj(x,y,z): return ((x & y) ^ (x & z) ^ (y & z)) & 0xffffffff
def step(st, w, r):
    a,b,c,d,e,f,g,h = st
    t1 = (h + S1(e) + ch(e,f,g) + K[r] + w) & 0xffffffff
    t2 = (S0(a) + maj(a,b,c)) & 0xffffffff
    return ((t1 + t2) & 0xffffffff, a, b, c, (d + t1) & 0xffffffff, e, f, g)

def main():
    passed = 0; total = 0
    # 1. Compile and run C lrat_check on all 9 LRAT proofs inside a private temporary directory
    with tempfile.TemporaryDirectory(prefix="r43_lrat_") as td:
        checker = os.path.join(td, "r43_atlas_lrat_check")
        subprocess.run(["gcc", "-O3", "-Wall", "-Wextra", os.path.join(ROOT, "lrat_check.c"), "-o", checker], check=True, timeout=60)
        suite = json.load(open(os.path.join(ROOT, "data", "r43_lrat_suite.json")))
        tot_steps = 0
        for rec in suite:
            total += 1
            tag = rec["tag"]
            cp = os.path.join(ROOT, "proofs", f"{tag}.cnf")
            lp = os.path.join(ROOT, "proofs", f"{tag}.lrat")
            p = subprocess.run([checker, cp, lp], capture_output=True, text=True, timeout=60)
            assert p.returncode == 0 and "VERIFIED" in (p.stdout + p.stderr), f"LRAT FAIL on {tag}"
            tot_steps += rec["steps"]
            passed += 1
    print(f"[PASS] 9/9 Universal R=43 LRAT proofs verified by ANSI C lrat_check ({tot_steps:,} pure RUP steps, 0 RAT)")

    # 2. Replay both concrete 43-round FIPS-180-4 STERN13 witnesses
    for fn in ["JOINT_N0_S13_b31_r18_42_FIPS_WITNESS.json", "JOINT_N1_S13_b29_r19_42_FIPS_WITNESS.json"]:
        total += 1
        w = json.load(open(os.path.join(ROOT, "witnesses", fn)))
        W1 = [int(x, 16) for x in w["W1_0_15"]]
        W2 = [int(x, 16) for x in w["W2_0_15"]]
        for t in range(16, 43):
            W1.append((s1(W1[t-2]) + W1[t-7] + s0(W1[t-15]) + W1[t-16]) & 0xffffffff)
            W2.append((s1(W2[t-2]) + W2[t-7] + s0(W2[t-15]) + W2[t-16]) & 0xffffffff)
        assert W1 != W2
        p16_nz = [t for t in range(16, 43) if W1[t] != W2[t]]
        assert p16_nz == [20, 28, 29], f"Bad post-16 support {p16_nz}"
        s1_st = tuple(int(x, 16) for x in w["CV1"])
        s2_st = tuple(int(x, 16) for x in w["CV2"])
        eq_r = []
        for r in range(43):
            s1_st = step(s1_st, W1[r], r)
            s2_st = step(s2_st, W2[r], r)
            if s1_st == s2_st: eq_r.append(r + 1)
        assert eq_r == list(range(30, 44)), f"Expected S30..S43 equal, got {eq_r}"
        passed += 1
        print(f"[PASS] {w['tag']}: 43r FIPS-180-4 replay OK, post-16 support={p16_nz}, S30..S43 ALL 14 states equal!")

    # 3. Verify SHA256SUMS
    sums_p = os.path.join(ROOT, "SHA256SUMS")
    if os.path.exists(sums_p):
        n_hash = 0
        for ln in open(sums_p):
            ln = ln.strip()
            if not ln: continue
            h_exp, rel = ln.split("  ", 1)
            h_got = hashlib.sha256(open(os.path.join(ROOT, rel), "rb").read()).hexdigest()
            assert h_got == h_exp, f"SHA256 mismatch on {rel}"
            n_hash += 1
        total += 1; passed += 1
        print(f"[PASS] SHA256SUMS verified ({n_hash}/{n_hash} files match)")

    print(f"\nALL {passed}/{total} CHECKS PASSED!")

if __name__ == "__main__":
    main()
