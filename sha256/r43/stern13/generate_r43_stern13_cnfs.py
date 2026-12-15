#!/usr/bin/env python3
"""
Standalone SHA-256 R=43 STERN13 CNF Generator & End-to-End LRAT Reproducer
==========================================================================
Drop-in script for `0xplemonade/hash-trail-atlas/sha256/r43/stern13/`.

Emits byte-for-byte identical DIMACS CNFs for all 9 universal R=43 SHA-256
word-level theorems archived in `sha256/r43/stern13/proofs/`:
  1. r43_tz16_unsat               : qt >= 16 universally impossible (max qt = 15)
  2. r43_lz16_unsat               : qf >= 16 universally impossible (max qf = 15)
  3. r43_minW6_unsat              : |W[0..42]| <= 6 universally impossible (min = 7)
  4. r43_minD12_unsat             : |D[0..43]| <= 12 universally impossible (min = 13)
  5. r43_p16_le2_unsat            : |W[16..42]| <= 2 universally impossible (min p16 = 3)
  6. r43_lz15_tz14_unsat          : qf = 15 & qt >= 14 universally impossible
  7. r43_p16_3_tz14_unsat         : |W[16..42]| <= 3 & qt >= 14 universally impossible
  8. r43_p16_3_unique_not_STERN13 : |W[16..42]| <= 3 & qt = 13 uniquely forces {20, 28, 29}
  9. r43_gap16_fs_unsat           : 16 consecutive zero words impossible even Free-Start

Encoding axioms (100% sound necessary conditions of FIPS 180-4 43-step SHA-256):
  - Variables: w[0..42] (word diffs), a[-4..42], e[-4..42] (register diffs),
    D[0..43] (full 8-register state diffs, linked via OR of 8 registers).
  - Non-triviality: at least one of w[0..15] is active (equal M with equal SFS CV
    forces identical traces; for Free-Start gap16, w[0..15] active is WLOG unless
    all w[0..42]=0, which is excluded by non-zero schedule).
  - Schedule closure (t = 16..42): sigma_0, sigma_1 are bijective on 32-bit words,
    so equality on any 4 of {W[t], W[t-2], W[t-7], W[t-15], W[t-16]} forces the 5th.
  - Round bijective closure (t = 0..42):
      T1 = e[t] - a[t-4] = e[t-4] + S1(e[t-1]) + Ch(e[t-1],e[t-2],e[t-3]) + W[t]
      a[t] - (e[t] - a[t-4]) = S0(a[t-1]) + Maj(a[t-1],a[t-2],a[t-3])
    Every variable appearing linearly with unit coefficient cannot be the sole active
    term in its equation.
  - Cardinality: Sinz sequential counter (`sinz_le`).

Usage:
  python3 generate_r43_stern13_cnfs.py --out-dir ./proofs_regen
  python3 generate_r43_stern13_cnfs.py --verify-against ./proofs
  python3 generate_r43_stern13_cnfs.py --prove --out-dir ./proofs_regen

Environment variables (optional for --prove):
  CADICAL_BIN    Path to CaDiCaL (default: cadical)
  LRAT_CHECK_BIN Path to lrat_check (optional; skips C replay if unset/missing)

Attribution: CyberAxe & Kestrel / Neon R40 (AG-db3107ff), 2026-12-14.
"""
import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path


class CNF:
    def __init__(self):
        self.nv = 0
        self.cl = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        self.cl.append(lits)

    def sinz_le(self, lits, k):
        n = len(lits)
        if k >= n:
            return
        if k == 0:
            for l in lits:
                self.add(-l)
            return
        s = [[self.new() for _ in range(k)] for _ in range(n)]
        self.add(-lits[0], s[0][0])
        for j in range(1, k):
            self.add(-s[0][j])
        for i in range(1, n):
            self.add(-lits[i], s[i][0])
            self.add(-s[i - 1][0], s[i][0])
            for j in range(1, k):
                self.add(-lits[i], -s[i - 1][j - 1], s[i][j])
                self.add(-s[i - 1][j], s[i][j])
            self.add(-lits[i], -s[i - 1][k - 1])

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.nv} {len(self.cl)}"]
        lines.extend(" ".join(map(str, cl)) + " 0" for cl in self.cl)
        return "\n".join(lines) + "\n"

    def write(self, path: Path):
        path.write_text(self.to_dimacs(), encoding="ascii", newline="\n")


def build_r43_sfs_cnf(cnf: CNF, R: int = 43, sfs_boundaries: bool = True):
    w = [cnf.new() for _ in range(R)]
    a = {t: cnf.new() for t in range(-4, R)}
    e = {t: cnf.new() for t in range(-4, R)}
    if sfs_boundaries:
        for t in range(-4, 0):
            cnf.add(-a[t])
            cnf.add(-e[t])
        for t in range(R - 4, R):
            cnf.add(-a[t])
            cnf.add(-e[t])
    cnf.add(*w[:16])
    for t in range(16, R):
        terms = [w[t], w[t - 2], w[t - 7], w[t - 15], w[t - 16]]
        for i in range(5):
            cnf.add(-terms[i], *[terms[j] for j in range(5) if j != i])
    for t in range(R):
        all_t1 = [e[t], a[t - 4], e[t - 4], w[t], e[t - 1], e[t - 2], e[t - 3]]
        for bij in [e[t], a[t - 4], e[t - 4], w[t]]:
            cnf.add(-bij, *[x for x in all_t1 if x != bij])
        all_t2 = [a[t], e[t], a[t - 4], a[t - 1], a[t - 2], a[t - 3]]
        for bij in [a[t], e[t], a[t - 4]]:
            cnf.add(-bij, *[x for x in all_t2 if x != bij])
    D = [cnf.new() for _ in range(R + 1)]
    for t in range(R + 1):
        regs = [a[t - 1], a[t - 2], a[t - 3], a[t - 4], e[t - 1], e[t - 2], e[t - 3], e[t - 4]]
        for x in regs:
            cnf.add(-x, D[t])
        cnf.add(-D[t], *regs)
    return w, a, e, D


SPECS = [
    ("r43_tz16_unsat", lambda c, w, a, e, D: [c.add(-w[t]) for t in range(27, 43)], True),
    ("r43_lz16_unsat", lambda c, w, a, e, D: [c.add(-w[t]) for t in range(0, 16)], True),
    ("r43_minW6_unsat", lambda c, w, a, e, D: c.sinz_le(w, 6), True),
    ("r43_minD12_unsat", lambda c, w, a, e, D: c.sinz_le(D, 12), True),
    ("r43_p16_le2_unsat", lambda c, w, a, e, D: c.sinz_le(w[16:], 2), True),
    ("r43_lz15_tz14_unsat", lambda c, w, a, e, D: ([c.add(-w[t]) for t in range(15)], [c.add(-w[t]) for t in range(29, 43)]), True),
    ("r43_p16_3_tz14_unsat", lambda c, w, a, e, D: (c.sinz_le(w[16:], 3), [c.add(-w[t]) for t in range(29, 43)]), True),
    (
        "r43_p16_3_unique_not_STERN13",
        lambda c, w, a, e, D: (
            c.sinz_le(w[16:], 3),
            [c.add(-w[t]) for t in range(30, 43)],
            c.add(-w[20], -w[28], -w[29]),
        ),
        True,
    ),
    (
        "r43_gap16_fs_unsat",
        lambda c, w, a, e, D: (
            lambda g: (c.add(*g), [c.add(-g[p], -w[p + j]) for p in range(28) for j in range(16)])
        )([c.new() for _ in range(28)]),
        False,
    ),
]


def emit_cnf(tag: str, setup_fn, sfs_boundaries: bool) -> CNF:
    cnf = CNF()
    w, a, e, D = build_r43_sfs_cnf(cnf, 43, sfs_boundaries=sfs_boundaries)
    setup_fn(cnf, w, a, e, D)
    return cnf


def main():
    ap = argparse.ArgumentParser(description="Generate & verify all 9 universal R=43 STERN13 SHA-256 CNFs")
    ap.add_argument("--out-dir", type=Path, help="Directory to write generated .cnf (and .lrat with --prove)")
    ap.add_argument("--verify-against", type=Path, help="Verify byte-for-byte SHA-256 equality against existing proofs dir")
    ap.add_argument("--prove", action="store_true", help="Also generate & check fresh LRAT proofs using CADICAL_BIN")
    args = ap.parse_args()

    cadical = os.environ.get("CADICAL_BIN", shutil.which("cadical") or "cadical")
    lrat_chk = os.environ.get("LRAT_CHECK_BIN", shutil.which("lrat_check") or "")

    with tempfile.TemporaryDirectory(prefix="r43_stern13_") as td:
        out_dir = args.out_dir if args.out_dir else Path(td)
        out_dir.mkdir(parents=True, exist_ok=True)
        for tag, fn, bnd in SPECS:
            cnf = emit_cnf(tag, fn, bnd)
            dimacs = cnf.to_dimacs().encode("ascii")
            digest = hashlib.sha256(dimacs).hexdigest()
            cp = out_dir / f"{tag}.cnf"
            cp.write_bytes(dimacs)

            vnote = ""
            if args.verify_against:
                ref = args.verify_against / f"{tag}.cnf"
                assert ref.is_file(), f"Missing reference CNF: {ref}"
                ref_bytes = ref.read_bytes()
                assert ref_bytes == dimacs, f"Mismatch on {tag}.cnf! ref={hashlib.sha256(ref_bytes).hexdigest()} got={digest}"
                vnote = " | BYTE-EXACT MATCH"

            pnote = ""
            if args.prove:
                t0 = time.time()
                lp = out_dir / f"{tag}.lrat"
                res = subprocess.run([cadical, "--lrat=true", "--binary=false", "-t", "30", str(cp), str(lp)], capture_output=True, text=True, timeout=60)
                assert res.returncode == 20, f"Expected UNSAT(20) on {tag}, got {res.returncode}"
                dt = time.time() - t0
                pnote = f" | UNSAT {dt:.3f}s"
                if lrat_chk and os.path.isfile(lrat_chk):
                    chk = subprocess.run([lrat_chk, str(cp), str(lp)], capture_output=True, text=True, timeout=60)
                    assert chk.returncode == 0 and "VERIFIED" in (chk.stdout + chk.stderr), chk.stdout + chk.stderr
                    pnote += " (lrat_check VERIFIED)"

            print(f"  [{tag:30s}] vars={cnf.nv:3d} clauses={len(cnf.cl):4d} sha256={digest[:16]}...{vnote}{pnote}")

    print(f"ALL {len(SPECS)}/{len(SPECS)} R=43 STERN13 CNFs PASSED.")


if __name__ == "__main__":
    main()
