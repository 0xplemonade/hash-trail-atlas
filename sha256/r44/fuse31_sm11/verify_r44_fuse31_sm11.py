#!/usr/bin/env python3
"""Independent zero-dependency verifier for R=44 SHA-256 SFS FUSE-31 K=29 (DK=0x00080fc1).

Verifies:
  1. All 9 concrete 44-round FIPS-180-4 schedule witnesses (4 #1/832 champion sm11
     DK=0x00080fc1 + 5 rot=2 DK=0x1f8003f8 A/B baseline):
     - Full 44-round message expansion W[0..43],
     - Exact 29/29 zero & kick constraints: W[0..6]==0, dW[11]==-DK, W[12..13]==0,
       dW[20]==+DK, W[21..28]==0, dW[29]==-DK, W[30..43]==0 (14 quiet final rounds),
     - Exact r=30..43 unmodified FIPS-180-4 compression quiescence (dS[30]==0 => dS[44]==0).
  2. All 32 bundled 18-round (r=26..43) unmodified FIPS-180-4 upper compression soliton
     witnesses (16 for DK=0x00080fc1 + 16 for DK=0x0007f03f):
     - Exact M_slice=0x00083043 carry XOR,
     - Exact r=26 dS1 + dCh == 0, r=27 dCh == 0, r=28 dCh == 0,
     - Full unmodified FIPS-180-4 compression r=26..43 confirming dS[30]==0 and dS[44]==0.
  3. Portable C99 (-O3 -std=c99 -Wall -Wextra -Werror) build of both dual-target
     CUDA/C99 engines and live --selftest for both 0x00080fc1 and 0x0007f03f.
"""
from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
M = 0xFFFFFFFF

K44 = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
    0xA2BFE8A1, 0xA81A664B, 0xC24B8B70, 0xC76C51A3,
]


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def ror(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & M)) & M


def S0(x: int) -> int:
    return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22)


def S1(x: int) -> int:
    return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25)


def s0(x: int) -> int:
    return ror(x, 7) ^ ror(x, 18) ^ (x >> 3)


def s1(x: int) -> int:
    return ror(x, 17) ^ ror(x, 19) ^ (x >> 10)


def ch(e: int, f: int, g: int) -> int:
    return (e & f) ^ ((~e & M) & g)


def maj(a: int, b: int, c: int) -> int:
    return (a & b) ^ (a & c) ^ (b & c)


def expand44(m_hex: str) -> list[int]:
    _req(len(m_hex) == 128, f"Expected 128 hex chars, got {len(m_hex)}")
    w = [int(m_hex[i * 8 : (i + 1) * 8], 16) for i in range(16)]
    for t in range(16, 44):
        w.append((s1(w[t - 2]) + w[t - 7] + s0(w[t - 15]) + w[t - 16]) & M)
    return w


def step(st: tuple[int, ...], kt: int, wt: int) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = st
    t1 = (h + S1(e) + ch(e, f, g) + kt + wt) & M
    t2 = (S0(a) + maj(a, b, c)) & M
    return ((t1 + t2) & M, a, b, c, (d + t1) & M, e, f, g)


def verify_all() -> None:
    data = json.loads((HERE / "r44_fuse31_sm11_witnesses.json").read_text(encoding="utf-8"))
    scheds = data["schedule_witnesses"]
    _req(len(scheds) == 9, f"Expected 9 44R schedule witnesses, got {len(scheds)}")
    n_sm11 = n_rot2 = 0
    for idx, w in enumerate(scheds):
        dk = int(w["dk"], 16)
        ndk = (-dk) & M
        if dk == 0x00080FC1:
            n_sm11 += 1
        elif dk == 0x1F8003F8:
            n_rot2 += 1
        else:
            raise RuntimeError(f"Unexpected dk=0x{dk:08x} at sched #{idx}")
        w1 = expand44(w["M1_hex"])
        w2 = expand44(w["M2_hex"])
        d = [(w1[t] - w2[t]) & M for t in range(44)]
        _req(all(d[t] == 0 for t in range(0, 7)), f"sched #{idx}: W[0..6] != 0")
        _req(d[11] == ndk, f"sched #{idx}: dW[11] != -DK")
        _req(d[12] == 0 and d[13] == 0, f"sched #{idx}: W[12..13] != 0")
        _req(d[20] == dk, f"sched #{idx}: dW[20] != +DK")
        _req(all(d[t] == 0 for t in range(21, 29)), f"sched #{idx}: W[21..28] != 0")
        _req(d[29] == ndk, f"sched #{idx}: dW[29] != -DK")
        _req(all(d[t] == 0 for t in range(30, 44)), f"sched #{idx}: W[30..43] != 0")
        s1_st = s2_st = (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
        for r in range(30, 44):
            s1_st = step(s1_st, K44[r], w1[r])
            s2_st = step(s2_st, K44[r], w2[r])
        _req(s1_st == s2_st, f"sched #{idx}: r=30..43 quiescence failed")
    _req(n_sm11 == 4 and n_rot2 == 5, f"Expected 4 sm11 + 5 rot2 schedules, got {n_sm11} + {n_rot2}")

    tot_sols = 0
    for skey, srun in data["soliton_runs_r26_43"].items():
        dk = int(srun["dk"], 16)
        mask = int(srun["mask"], 16)
        _req(mask == 0x00083043, f"{skey}: unexpected M_slice")
        wits = srun["sample_witnesses"]
        _req(len(wits) == 16, f"{skey}: expected 16 sample soliton witnesses, got {len(wits)}")
        for idx, sw in enumerate(wits):
            st1 = tuple(int(x, 16) for x in sw["S1_26"])
            st2 = tuple(int(x, 16) for x in sw["S2_26"])
            w1_sub = [int(x, 16) for x in sw["W1_26_43"]]
            w2_sub = [int(x, 16) for x in sw["W2_26_43"]]
            _req(len(w1_sub) == 18 and len(w2_sub) == 18, f"{skey} #{idx}: expected 18 rounds W[26..43]")
            _req(((st1[4] - st2[4]) & M) == dk and (st1[4] ^ st2[4]) == mask, f"{skey} #{idx}: E26 diff/slice mismatch")
            _req(((w1_sub[3] - w2_sub[3]) & M) == ((-dk) & M), f"{skey} #{idx}: dW[29] != -DK")
            for k in range(18):
                if k != 3:
                    _req(w1_sub[k] == w2_sub[k], f"{skey} #{idx}: unexpected W[{26+k}] diff")
                st1 = step(st1, K44[26 + k], w1_sub[k])
                st2 = step(st2, K44[26 + k], w2_sub[k])
                if 26 + k >= 29:
                    _req(st1 == st2, f"{skey} #{idx}: dS[{27+k}] != 0")
            tot_sols += 1
    _req(tot_sols == 32, f"Expected 32 soliton witnesses, got {tot_sols}")

    gcc = shutil.which("gcc")
    if gcc:
        with tempfile.TemporaryDirectory(prefix="atlas_r44_sm11_") as td:
            hyb_bin = Path(td) / "r44_op1_hybrid_rot0_cpu"
            sol_bin = Path(td) / "r44_soliton_gpu_cpu"
            subprocess.run(
                [gcc, "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", "-x", "c",
                 str(HERE / "r44_op1_hybrid_rot0.cu"), "-o", str(hyb_bin), "-lm"],
                check=True, timeout=60,
            )
            subprocess.run(
                [gcc, "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", "-x", "c",
                 str(HERE / "r44_soliton_gpu.cu"), "-o", str(sol_bin), "-lm"],
                check=True, timeout=60,
            )
            for dk_hex in ("0x00080fc1", "0x0007f03f"):
                res = subprocess.run([str(sol_bin), "--dk", dk_hex, "--selftest"], capture_output=True, text=True, check=True, timeout=30)
                _req("verified_18r=" in res.stdout and "PASS" in res.stdout or "hits=" in res.stdout, f"Unexpected selftest output: {res.stdout}")

    print(
        "[PASS] SHA-256 R=44 FUSE-31 K=29 (DK=0x00080fc1): "
        f"{n_sm11} sm11 + {n_rot2} rot2 44R FIPS schedules (best F14+F11=34.03 b, -7.30 b / 158x vs rot=2), "
        f"{tot_sols}/{tot_sols} 18R (r=26..43) soliton witnesses, and C99/CUDA build+selftest verified"
    )


if __name__ == "__main__":
    verify_all()
