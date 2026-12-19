#!/usr/bin/env python3
"""
add_s17_ge_2k.py — Exact 0-FP |S17*| >= 2^k Post-Constrainer for SHA-256 b=31 Q4BP CNFs.

Implements Lamb's exact 23 pairwise bit-disjoint ker(s0m) ∩ ker(s1m) generators +
0-aux 8-clause C4 (dCh18 invariance) + C1..C5 exact conditions (rot_b=31, H=0x80000000):

  19 single bits: [0, 2, 4, 5, 7, 9, 11, 12, 13, 15, 17, 18, 19, 21, 23, 25, 26, 28, 30]
   4 tap pairs:   [(10, 27), (3, 14), (22, 29), (1, 24)]
  (All 23 supports are pairwise bit-disjoint and disjoint from {6, 20, 31}.)

For each generator v with indicator variable g_v (g_v = 1 =>):
  (C1) ∀ b ∈ supp(v): W17L[b] == A17L[b] and W17L[b] == E17L[b]
  (C2) ∀ b ∈ supp(v): E17L[b] == E17R[b]  (xE17[b] == 0)
  (C3) ∀ b ∈ supp(v): (A16L[b] ^ A16R[b]) == (A15L[b] ^ A15R[b])  (exact dMaj18 invariance)
  (C4) ∀ b ∈ supp(v): a + d == b + c for (a,b,c,d)=(E16L[j],E16R[j],E15L[j],E15R[j])
       encoded with 0 aux vars in 8 exact 4-lit clauses!
  (C5) ∀ k ∈ supp(S1(v)) with k != 31: S1(xE17)[k] == 0
       (XOR of xE17[t] over t ∈ {(k+6),(k+11),(k+25)} mod 32 with t ∉ supp(v) equals 0)
  Cardinality: sum(g_v) >= k_min  => unconditionally |S17*| >= 2^{k_min} (0 FP!).

Credits:
  - Lamb: exact 23 ker(s0m)∩ker(s1m) generator basis + 0-aux 8-clause C4 encoding & 39/39 proof.
  - Dariia Porechna (@dariolina, valid Yukon ef0e26f8-c821-488c-9326-8eaf0b223028): b=31 / Double-Claw framework.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

M32 = 0xFFFFFFFF

SINGLE_BITS: Tuple[int, ...] = (0, 2, 4, 5, 7, 9, 11, 12, 13, 15, 17, 18, 19, 21, 23, 25, 26, 28, 30)
TAP_PAIRS: Tuple[Tuple[int, int], ...] = ((10, 27), (3, 14), (22, 29), (1, 24))
GENERATORS: Tuple[Tuple[int, ...], ...] = tuple((b,) for b in SINGLE_BITS) + TAP_PAIRS


def rotr(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & M32


def S1(x: int) -> int:
    return rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)


def s0(x: int) -> int:
    return rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)


def s1(x: int) -> int:
    return rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10)


def verify_generator_basis() -> None:
    """Algebraically verify all 23 generators are pairwise disjoint, disjoint from {6,20,31},
    and lie strictly inside ker(s0m) ∩ ker(s1m) for H = 0x80000000!"""
    seen = set()
    H = 0x80000000
    eq_masks = [
        (1 << 16) | (1 << 20) | (1 << 31),  # s0[13]
        (1 << 10) | (1 << 27) | (1 << 31),  # s0[24]
        (1 << 3)  | (1 << 14) | (1 << 31),  # s0[28]
        (1 << 22) | (1 << 29) | (1 << 31),  # s1[12]
        (1 << 1)  | (1 << 24) | (1 << 31),  # s1[14]
        (1 << 6)  | (1 << 8)  | (1 << 31),  # s1[21]
    ]
    assert len(GENERATORS) == 23
    for supp in GENERATORS:
        mask = 0
        for b in supp:
            assert b not in (6, 20, 31), f"Forbidden bit {b} in generator {supp}"
            assert b not in seen, f"Duplicate bit {b}"
            seen.add(b)
            mask |= (1 << b)
        for em in eq_masks:
            assert bin(mask & em).count("1") % 2 == 0, f"Generator {supp} failed linear eq 0x{em:08x}"
        # Direct concrete check on random base W17 values (no carry when W17 & mask == 0):
        for base in (0x00000000, 0x12345678 & ~mask, 0xA5A5A5A5 & ~mask):
            d0_a = (s0(base ^ H) - s0(base)) & M32
            d0_b = (s0((base ^ mask) ^ H) - s0(base ^ mask)) & M32
            d1_a = (s1(base ^ H) - s1(base)) & M32
            d1_b = (s1((base ^ mask) ^ H) - s1(base ^ mask)) & M32
            assert d0_a == d0_b and d1_a == d1_b, f"Generator {supp} broke d(s0/s1)!"


def count_active_generators_on_concrete_core(
    W17L: int, A17L: int, E17L: int, E17R: int,
    A16L: int, A16R: int, A15L: int, A15R: int,
    E16L: int, E16R: int, E15L: int, E15R: int,
) -> List[Tuple[int, ...]]:
    """Evaluate exact (C1)..(C5) on a concrete verified core; return list of active generators."""
    xE17 = E17L ^ E17R
    s1_xE17 = S1(xE17)
    xA16 = A16L ^ A16R
    xA15 = A15L ^ A15R
    active = []
    for supp in GENERATORS:
        ok = True
        vmask = 0
        for b in supp:
            vmask |= (1 << b)
            w = (W17L >> b) & 1
            a17 = (A17L >> b) & 1
            e17l = (E17L >> b) & 1
            e17r = (E17R >> b) & 1
            if not (w == a17 and w == e17l and e17l == e17r):
                ok = False; break
            if ((xA16 >> b) & 1) != ((xA15 >> b) & 1):
                ok = False; break
            a, bb, c, d = (E16L >> b) & 1, (E16R >> b) & 1, (E15L >> b) & 1, (E15R >> b) & 1
            if (a + d) != (bb + c):
                ok = False; break
        if not ok:
            continue
        s1_v = S1(vmask)
        for k in range(31):  # k != 31!
            if (s1_v >> k) & 1:
                if (s1_xE17 >> k) & 1:
                    ok = False; break
        if ok:
            active.append(supp)
    return active


class CnfExtender:
    def __init__(self, nvars: int):
        self.nvars = nvars
        self.clauses: List[List[int]] = []

    def var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, cl: Sequence[int]) -> None:
        # Handle duplicate literals / tautologies cleanly
        s = set()
        out = []
        for l in cl:
            assert l != 0
            if -l in s:
                return  # tautology
            if l not in s:
                s.add(l)
                out.append(l)
        self.clauses.append(out)

    def add_xor2_var(self, a: int, b: int) -> int:
        if a == b:
            v = self.var()
            self.add([-v])
            return v
        if a == -b:
            v = self.var()
            self.add([v])
            return v
        v = self.var()
        self.add([-a, -b, -v])
        self.add([-a,  b,  v])
        self.add([ a, -b,  v])
        self.add([ a,  b, -v])
        return v

    def add_imp_eq(self, g: int, x: int, y: int) -> None:
        """g => (x == y)"""
        if x == y:
            return
        if x == -y:
            self.add([-g])
            return
        self.add([-g, -x,  y])
        self.add([-g,  x, -y])

    def add_imp_xor_zero(self, g: int, lits: List[int]) -> None:
        """g => (XOR(lits) == 0). Handles len 0..3 with 0 aux vars!"""
        # Cancel identical pairs (x ^ x = 0) and flip signs cleanly
        parity_flip = 0
        rem: Dict[int, int] = {}
        for l in lits:
            v = abs(l)
            if l < 0:
                parity_flip ^= 1
            if v in rem:
                del rem[v]
            else:
                rem[v] = v
        vs = list(rem.values())
        n = len(vs)
        if n == 0:
            if parity_flip == 1:
                self.add([-g])
            return
        # Forbid every assignment to vs with popcount % 2 != parity_flip when g=1:
        assert n <= 4, f"Unexpected XOR arity {n}"
        for mask in range(1 << n):
            if (bin(mask).count("1") & 1) != parity_flip:
                cl = [-g]
                for i, v in enumerate(vs):
                    cl.append(-v if ((mask >> i) & 1) else v)
                self.add(cl)

    def add_at_least_k(self, lits: List[int], k: int) -> None:
        """Enforce sum(lits) >= k using exact Sinz sequential counter on negated literals:
        sum(lits) >= k  <=>  sum(~lits) <= len(lits) - k!"""
        n = len(lits)
        assert 1 <= k <= n
        if k == 1:
            self.add(list(lits))
            return
        # Direct Sinz at-most-m on neg_lits where m = n - k, OR direct Sinz at-least-k DP (s[i][j] <=> sum_{<=i} lits >= j)
        # Note: direct at-least-k DP for small k (k=2..6, n=23) uses only ~n*k = 23*k vars and ~3*23*k clauses!
        # Let s[i][j] (0 <= i < n, 1 <= j <= k) mean: among lits[0..i], at least j are true.
        # Actually reverse implication (needed to force at-least-k) is:
        #   If s[i][j] = 1, then either s[i-1][j] = 1 OR (lits[i] = 1 AND s[i-1][j-1] = 1):
        #     [-s[i][j], s[i-1][j], lits[i]]
        #     [-s[i][j], s[i-1][j], s[i-1][j-1]]
        #   Base i=0: [-s[0][1], lits[0]] and for j>=2: [-s[0][j]]
        #   Target: [s[n-1][k]]!
        # Let's verify soundness (only 2 clauses per cell, ZERO false positives!):
        #   By induction on i: if s[i][j]=1, then at least j of lits[0..i] are 1!
        #   And completeness: setting s[i][j] = (sum_{<=i} lits >= j) satisfies ALL clauses!
        s = [[None] + [self.var() for _ in range(k)] for _ in range(n)]
        # i = 0
        self.add([-s[0][1], lits[0]])
        for j in range(2, k + 1):
            self.add([-s[0][j]])
        for i in range(1, n):
            # j = 1: s[i][1] => s[i-1][1] OR lits[i]
            self.add([-s[i][1], s[i - 1][1], lits[i]])
            for j in range(2, k + 1):
                self.add([-s[i][j], s[i - 1][j], lits[i]])
                self.add([-s[i][j], s[i - 1][j], s[i - 1][j - 1]])
        self.add([s[n - 1][k]])


def append_s17_ge_2k(in_cnf: Path, in_meta: Path, out_cnf: Path, out_meta: Path, k_min: int) -> Dict:
    verify_generator_basis()
    meta = json.loads(in_meta.read_text())
    vm = meta["vars"]
    WL17 = vm["WL"]["17"]
    AL17 = vm["AL"]["17"]
    EL17 = vm["EL"]["17"]
    ER17 = vm["ER"]["17"]
    AL16 = vm["AL"]["16"]
    AR16 = vm["AR"]["16"]
    AL15 = vm["AL"]["15"]
    AR15 = vm["AR"]["15"]
    EL16 = vm["EL"]["16"]
    ER16 = vm["ER"]["16"]
    EL15 = vm["EL"]["15"]
    ER15 = vm["ER"]["15"]

    lines = in_cnf.read_text().splitlines()
    hdr_idx = next(i for i, l in enumerate(lines) if l.startswith("p cnf "))
    toks = lines[hdr_idx].split()
    nv0, nc0 = int(toks[2]), int(toks[3])

    ext = CnfExtender(nv0)

    # Precompute xE17[t] = EL17[t] ^ ER17[t] for bits needed by C5 (only where EL17[t] != ER17[t])
    xE17_var: Dict[int, int] = {}
    def get_xE17(t: int) -> int:
        if t not in xE17_var:
            if EL17[t] == ER17[t]:
                xE17_var[t] = 0  # constant 0!
            elif EL17[t] == -ER17[t]:
                xE17_var[t] = -1  # constant 1!
            else:
                xE17_var[t] = ext.add_xor2_var(EL17[t], ER17[t])
        return xE17_var[t]

    g_vars: List[int] = []
    for supp in GENERATORS:
        g = ext.var()
        g_vars.append(g)
        vmask = 0
        for b in supp:
            vmask |= (1 << b)
            # (C1) W17L[b] == A17L[b] and W17L[b] == E17L[b]
            ext.add_imp_eq(g, WL17[b], AL17[b])
            ext.add_imp_eq(g, WL17[b], EL17[b])
            # (C2) E17L[b] == E17R[b] (xE17[b] == 0)
            ext.add_imp_eq(g, EL17[b], ER17[b])
            # (C3) (A16L[b] ^ A16R[b]) == (A15L[b] ^ A15R[b]) <=> A16L ^ A16R ^ A15L ^ A15R == 0
            ext.add_imp_xor_zero(g, [AL16[b], AR16[b], AL15[b], AR15[b]])
            # (C4) Lamb's exact 0-aux 8-clause 4-lit encoding of a + d == b + c
            a, bb, c, d = EL16[b], ER16[b], EL15[b], ER15[b]
            ext.add([-g, -a, -d,  bb])
            ext.add([-g, -a, -d,  c])
            ext.add([-g,  a,  d, -bb])
            ext.add([-g,  a,  d, -c])
            ext.add([-g, -bb, -c, a])
            ext.add([-g, -bb, -c, d])
            ext.add([-g,  bb,  c, -a])
            ext.add([-g,  bb,  c, -d])

        # (C5) ∀ k ∈ supp(S1(v)) with k != 31: XOR_{t in {(k+6),(k+11),(k+25)} mod 32 \ supp(v)} xE17[t] == 0
        s1_v = S1(vmask)
        supp_set = set(supp)
        for k in range(31):  # k != 31!
            if (s1_v >> k) & 1:
                taps = [((k + sh) & 31) for sh in (6, 11, 25) if ((k + sh) & 31) not in supp_set]
                lits_c5 = []
                const_par = 0
                for t in taps:
                    xv = get_xE17(t)
                    if xv == 0:
                        continue
                    elif xv == -1:
                        const_par ^= 1
                    else:
                        lits_c5.append(xv)
                if const_par == 1:
                    if not lits_c5:
                        ext.add([-g])
                    else:
                        lits_c5[0] = -lits_c5[0]
                        ext.add_imp_xor_zero(g, lits_c5)
                else:
                    ext.add_imp_xor_zero(g, lits_c5)

    ext.add_at_least_k(g_vars, k_min)

    nv_new = ext.nvars
    nc_new = nc0 + len(ext.clauses)
    out_lines = list(lines)
    out_lines[hdr_idx] = f"p cnf {nv_new} {nc_new}"
    for cl in ext.clauses:
        out_lines.append(" ".join(str(x) for x in cl) + " 0")
    out_cnf.write_text("\n".join(out_lines) + "\n", encoding="utf-8")

    meta_new = dict(meta)
    meta_new["target"] = out_cnf.stem
    meta_new["s17_ge_2k"] = {"k_min": k_min, "min_s17_fibers": 1 << k_min, "n_generators": 23, "g_vars": g_vars}
    meta_new["s17_credits"] = "Lamb (23 ker(s0m)∩ker(s1m) generators + 8-clause C4 dCh18) & Dariia Porechna (@dariolina)"
    meta_new["nvars"] = nv_new
    meta_new["nclauses"] = nc_new
    out_meta.write_text(json.dumps(meta_new, indent=2) + "\n", encoding="utf-8")
    return {
        "out_cnf": str(out_cnf),
        "k_min": k_min,
        "added_vars": nv_new - nv0,
        "added_clauses": len(ext.clauses),
        "nvars": nv_new,
        "nclauses": nc_new,
    }


def main():
    ap = argparse.ArgumentParser(description="Append Lamb's exact 0-FP |S17*| >= 2^k encoding to any b=31 Q4BP CNF.")
    ap.add_argument("--in-cnf", type=Path, required=True)
    ap.add_argument("--in-meta", type=Path, required=True)
    ap.add_argument("--out-cnf", type=Path, required=True)
    ap.add_argument("--out-meta", type=Path, required=True)
    ap.add_argument("--k-min", type=int, required=True)
    args = ap.parse_args()
    info = append_s17_ge_2k(args.in_cnf, args.in_meta, args.out_cnf, args.out_meta, args.k_min)
    print(json.dumps(info, indent=2))


if __name__ == "__main__":
    main()
