#!/usr/bin/env python3
"""Standalone Quotient-4BP (`c quotient_model 1`) + Bit-Cancelled FastCNF Builder
for 39-Round SHA-256 `b = 31` (`K_31-NAF5` & `K_31-ROTL1`) Sub-2^80 Collision Cores.

Emits compact T1-eliminated, zero-spine-unified (`base = 0x9`) DIMACS CNFs with
native `0xplemonade/shaman` Quotient-4BP metadata (`c q_word`, `c q_const`,
`c q_S0`, `c q_S1`, `c q_s0`, `c q_s1`, `c q_ch`, `c q_maj`, `c q_ae`, `c q_ew`,
`c q_delta`, `c q_map`) and bit-cancelled `DIFF-CANCEL` equations covering:
  - Steps 8..17 compression core from equal Step-7 state (`Delta S_7 == 0`),
  - Mandatory causal Step-18/19 boundary conditions (`A17[31] == A16[31]`,
    `dA18 == 2^31`, `dE18 == 0`, unique `e18_base` for `dE19 == 0xfff00040`),
  - Complete 39-round `b = 31` message-schedule closure (`support = {8,9,10,11,12,16,17,24,26}`,
    `dW[27..38] == 0`):
      * `xW16 == M9` (`0x11002000`, 3 bits) + `ds0(W16) == -Z` (`dW31 == 0`, 3 GF(2) bits),
      * `ds0(W17) == -dW9` (`dW32 == 0`, 3 GF(2) bits) + `dW12 == -ds1(W17)` (`dW19 == 0`),
      * `xW12 == M12` (`0x00205000`, 3 bits) + `(s0(W12) & XM) == (s1(W16) & XM)`
        (`XM = 0x14044aa8`, 9 GF(2) bits => `dW11 == -ds1(W16) == -ds0(W12)`, `dW18 == dW27 == 0`).

Usage:
  python3 build_r39_b31_naf5_q4bp.py selftest
  python3 build_r39_b31_naf5_q4bp.py emit ./q4bp_out
  python3 build_r39_b31_naf5_q4bp.py verify ./q4bp_out/naf5_a8_pairA_q4bp.varmap.json solver.out
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
M = 0xFFFFFFFF
H = 1 << 31
Z = 0x06020000
D19 = 0xFFF00040
M9 = 0x11002000
M12 = 0x00205000
XM = 0x14044AA8  # == s1(M9) == s0(M12), hw = 9

DW9_PAIRA = 0xEF002000
DW9_PAIRB = 0x0F002000

# Exact K_31-NAF5 Step 15..17 target differentials
DA15_NAF5 = 0x1FF3FE40
DA16_NAF5 = (-Z) & M        # 0xf9fe0000
DE15_NAF5 = 0xE0040000
XE15_NAF5 = 0x20040000
DE16_NAF5 = 0xFFFFE200
XE16_NAF5 = 0x00002200
DE17_NAF5 = 0x00F7B7FF
XE17_NAF5 = 0x01084801
FORBID_XE17 = 0x003022C0  # Y3 (0x003000c0) | XE16_NAF5 (0x00002200): 30/30 carry masks survive 100%

K256 = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
]


def rotr(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & M)) & M


def rotl1(x: int) -> int:
    return (((x << 1) & M) | ((x >> 31) & 1)) & M


def S0(x: int) -> int:
    return rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22)


def S1(x: int) -> int:
    return rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)


def s0(x: int) -> int:
    return rotr(x, 7) ^ rotr(x, 18) ^ ((x & M) >> 3)


def s1(x: int) -> int:
    return rotr(x, 17) ^ rotr(x, 19) ^ ((x & M) >> 10)


def ch(e: int, f: int, g: int) -> int:
    return (e & f) ^ ((~e & M) & g)


def maj(a: int, b: int, c: int) -> int:
    return (a & b) ^ (a & c) ^ (b & c)


class FastQuotient4BPCnf:
    """Memoized CNF builder with bit-cancelled DIFF-CANCEL adders and native `shaman` `c q_*` tags."""

    def __init__(self) -> None:
        self.nv = 0
        self.cl: List[List[int]] = []
        self.q_lines: List[str] = []
        self.q_words: Dict[str, Tuple[List[int], List[int], List[int]]] = {}
        self.C0 = self.var()
        self.C1 = self.var()
        self.cl.append([-self.C0])
        self.cl.append([self.C1])
        self._pos_cache: Dict[int, int] = {}
        self._ch_cache: Dict[Tuple[int, int, int], int] = {}
        self._mj_cache: Dict[Tuple[int, int, int], int] = {}
        self._x2_cache: Dict[Tuple[int, int], int] = {}
        self._x3_cache: Dict[Tuple[int, int, int], int] = {}
        self._pb_unified_vars: set[int] = set()
        self._pb_unified_proxy: Dict[int, int] = {}
        self._pb_active_vars: set[int] = set()
        self._pb_active_cache: Dict[Tuple[int, int], Tuple[int, int, int]] = {}

    def var(self) -> int:
        self.nv += 1
        return self.nv

    def vec(self, n: int = 32) -> List[int]:
        return [self.var() for _ in range(n)]

    def const(self, val: int) -> List[int]:
        return [self.C1 if ((val >> i) & 1) else self.C0 for i in range(32)]

    def pos_var(self, lit: int) -> int:
        if lit > 0:
            return lit
        if lit in self._pos_cache:
            return self._pos_cache[lit]
        v = self.var()
        self.eq(v, lit)
        self._pos_cache[lit] = v
        return v

    def eq(self, a: int, b: int) -> None:
        if a == b:
            return
        self.cl.append([-a, b])
        self.cl.append([a, -b])

    def eq_vec(self, A: Sequence[int], B: Sequence[int]) -> None:
        for a, b in zip(A, B):
            self.eq(a, b)

    def fix_bit(self, a: int, v: int) -> None:
        self.cl.append([a if v else -a])

    def xor2(self, a: int, b: int) -> int:
        if a == self.C0:
            return b
        if b == self.C0:
            return a
        if a == self.C1:
            return -b
        if b == self.C1:
            return -a
        if a == b:
            return self.C0
        if a == -b:
            return self.C1
        if a > b:
            a, b = b, a
        key = (a, b)
        if key in self._x2_cache:
            return self._x2_cache[key]
        z = self.var()
        self.cl.extend([[-a, -b, -z], [a, b, -z], [a, -b, z], [-a, b, z]])
        self._x2_cache[key] = z
        return z

    def xor3(self, a: int, b: int, c: int) -> int:
        if a == self.C0:
            return self.xor2(b, c)
        if b == self.C0:
            return self.xor2(a, c)
        if c == self.C0:
            return self.xor2(a, b)
        if a == self.C1:
            return -self.xor2(b, c)
        if b == self.C1:
            return -self.xor2(a, c)
        if c == self.C1:
            return -self.xor2(a, b)
        if a == b:
            return c
        if a == -b:
            return -c
        if a == c:
            return b
        if a == -c:
            return -b
        if b == c:
            return a
        if b == -c:
            return -a
        key = tuple(sorted((a, b, c)))
        if key in self._x3_cache:
            return self._x3_cache[key]  # type: ignore[index]
        z = self.var()
        self.cl.extend([
            [-a, -b, -c, z], [-a, b, c, z], [a, -b, c, z], [a, b, -c, z],
            [a, b, c, -z], [a, -b, -c, -z], [-a, b, -c, -z], [-a, -b, c, -z],
        ])
        self._x3_cache[key] = z  # type: ignore[index]
        return z

    def ch_bit(self, x: int, y: int, z: int) -> int:
        if x == self.C1:
            return y
        if x == self.C0:
            return z
        if y == z:
            return y
        key = (x, y, z)
        if key in self._ch_cache:
            return self._ch_cache[key]
        o = self.var()
        self.cl.extend([[-x, -y, o], [-x, y, -o], [x, -z, o], [x, z, -o], [-y, -z, o], [y, z, -o]])
        self._ch_cache[key] = o
        return o

    def maj_bit(self, x: int, y: int, z: int) -> int:
        if x == y:
            return x
        if x == z:
            return x
        if y == z:
            return y
        if x == -y:
            return z
        if x == -z:
            return y
        if y == -z:
            return x
        key = tuple(sorted((x, y, z)))
        if key in self._mj_cache:
            return self._mj_cache[key]  # type: ignore[index]
        o = self.var()
        self.cl.extend([[-x, -y, o], [-x, -z, o], [-y, -z, o], [x, y, -o], [x, z, -o], [y, z, -o]])
        self._mj_cache[key] = o  # type: ignore[index]
        return o

    def ch_vec(self, X: Sequence[int], Y: Sequence[int], Zv: Sequence[int]) -> List[int]:
        return [self.ch_bit(X[i], Y[i], Zv[i]) for i in range(32)]

    def maj_vec(self, X: Sequence[int], Y: Sequence[int], Zv: Sequence[int]) -> List[int]:
        return [self.maj_bit(X[i], Y[i], Zv[i]) for i in range(32)]

    def rotr_vec(self, X: Sequence[int], r: int) -> List[int]:
        return [X[(i + r) & 31] for i in range(32)]

    def shr_vec(self, X: Sequence[int], r: int) -> List[int]:
        return [X[i + r] if i + r < 32 else self.C0 for i in range(32)]

    def S0_vec(self, X: Sequence[int]) -> List[int]:
        r2, r13, r22 = self.rotr_vec(X, 2), self.rotr_vec(X, 13), self.rotr_vec(X, 22)
        return [self.xor3(r2[i], r13[i], r22[i]) for i in range(32)]

    def S1_vec(self, X: Sequence[int]) -> List[int]:
        r6, r11, r25 = self.rotr_vec(X, 6), self.rotr_vec(X, 11), self.rotr_vec(X, 25)
        return [self.xor3(r6[i], r11[i], r25[i]) for i in range(32)]

    def s0_vec(self, X: Sequence[int]) -> List[int]:
        r7, r18, sh3 = self.rotr_vec(X, 7), self.rotr_vec(X, 18), self.shr_vec(X, 3)
        return [self.xor3(r7[i], r18[i], sh3[i]) for i in range(32)]

    def s1_vec(self, X: Sequence[int]) -> List[int]:
        r17, r19, sh10 = self.rotr_vec(X, 17), self.rotr_vec(X, 19), self.shr_vec(X, 10)
        return [self.xor3(r17[i], r19[i], sh10[i]) for i in range(32)]

    def add2(self, A: Sequence[int], B: Sequence[int]) -> List[int]:
        S: List[int] = []
        c = self.C0
        for i in range(32):
            a, b = A[i], B[i]
            S.append(self.xor3(a, b, c))
            if i < 31:
                c = self.maj_bit(a, b, c)
        return S

    def add_const(self, A: Sequence[int], val: int) -> List[int]:
        return self.add2(A, self.const(val & M))

    def add_signed_diff_eq(self, pos_terms: Sequence[Sequence[int]], neg_terms: Sequence[Sequence[int]], rhs_const: int) -> None:
        pos_b = [[t[i] for t in pos_terms] for i in range(32)]
        neg_b = [[t[i] for t in neg_terms] for i in range(32)]
        for i in range(32):
            p = [x for x in pos_b[i] if x != self.C0]
            n = [x for x in neg_b[i] if x != self.C0]
            p2: List[int] = []
            for x in p:
                if x in n:
                    n.remove(x)
                else:
                    p2.append(x)
            pos_b[i] = p2
            neg_b[i] = n
        max_p = max((len(x) for x in pos_b), default=0)
        max_n = max((len(x) for x in neg_b), default=0)
        P_vecs = [[pos_b[i][k] if k < len(pos_b[i]) else self.C0 for i in range(32)] for k in range(max_p)]
        N_vecs = [[neg_b[i][k] if k < len(neg_b[i]) else self.C0 for i in range(32)] for k in range(max_n)]
        if (rhs_const & M) != 0:
            N_vecs.append(self.const(rhs_const & M))

        def sum_vecs(vs: List[List[int]]) -> List[int]:
            if not vs:
                return self.const(0)
            acc = vs[0]
            for v in vs[1:]:
                acc = self.add2(acc, v)
            return acc

        self.eq_vec(sum_vecs(P_vecs), sum_vecs(N_vecs))

    def at_most_k(self, lits: Sequence[int], k: int) -> None:
        """Sinz sequential counter encoding sum(lits) <= k."""
        const_ones = sum(1 for x in lits if x == self.C1 or x == -self.C0)
        rem = k - const_ones
        xs = [x for x in lits if x not in (self.C0, -self.C1, self.C1, -self.C0)]
        n = len(xs)
        if rem < 0:
            self.cl.append([])
            return
        if rem >= n:
            return
        if rem == 0:
            for x in xs:
                self.cl.append([-x])
            return
        s = [[self.var() for _ in range(rem)] for _ in range(n - 1)]
        self.cl.append([-xs[0], s[0][0]])
        for j in range(1, rem):
            self.cl.append([-s[0][j]])
        for i in range(1, n - 1):
            self.cl.append([-xs[i], s[i][0]])
            self.cl.append([-s[i - 1][0], s[i][0]])
            for j in range(1, rem):
                self.cl.append([-xs[i], -s[i - 1][j - 1], s[i][j]])
                self.cl.append([-s[i - 1][j], s[i][j]])
            self.cl.append([-xs[i], -s[i - 1][rem - 1]])
        self.cl.append([-xs[n - 1], -s[n - 2][rem - 1]])

    def at_least_k(self, lits: Sequence[int], k: int) -> None:
        """Sinz sequential counter encoding sum(lits) >= k."""
        if k <= 0:
            return
        self.at_most_k([-x for x in lits], len(lits) - k)

    def _const_bit(self, lit: int) -> Optional[int]:
        if lit == self.C0 or lit == -self.C1:
            return 0
        if lit == self.C1 or lit == -self.C0:
            return 1
        return None

    def _fresh_active_pb_var(self, lit: int) -> int:
        if (
            lit > 0
            and lit not in (self.C0, self.C1)
            and lit not in self._pb_unified_vars
            and lit not in self._pb_active_vars
        ):
            self._pb_active_vars.add(lit)
            return lit
        v = self.var()
        self.eq(v, lit)
        self._pb_active_vars.add(v)
        return v

    def reg_word(self, name: str, wL: Sequence[int], wR: Sequence[int]) -> str:
        fv, gv, dv = [], [], []
        for j in range(32):
            cl = self._const_bit(wL[j])
            cr = self._const_bit(wR[j])
            if cl is not None and cr is not None:
                mode = (cl << 1) | cr  # 0=(0,0), 1=(0,1)=n, 2=(1,0)=u, 3=(1,1)
                code = -(mode + 1)
                fv.append(code)
                gv.append(code)
                dv.append(0)
            elif wL[j] == wR[j]:
                v = self.pos_var(wL[j])
                if v in self._pb_active_vars or v in (self.C0, self.C1):
                    if v not in self._pb_unified_proxy:
                        vu = self.var()
                        self.eq(vu, v)
                        self._pb_unified_proxy[v] = vu
                        self._pb_unified_vars.add(vu)
                    v = self._pb_unified_proxy[v]
                else:
                    self._pb_unified_vars.add(v)
                fv.append(v)
                gv.append(v)
                dv.append(0)
            else:
                pair_key = (wL[j], wR[j])
                if pair_key in self._pb_active_cache:
                    vl, vr, vd = self._pb_active_cache[pair_key]
                else:
                    vl = self._fresh_active_pb_var(wL[j])
                    vr = self._fresh_active_pb_var(wR[j])
                    vd = self._fresh_active_pb_var(self.xor2(vl, vr))
                    self._pb_active_cache[pair_key] = (vl, vr, vd)
                fv.append(vl)
                gv.append(vr)
                dv.append(vd)
        self.q_words[name] = (fv, gv, dv)
        self.q_lines.append(
            f"c q_word {name} "
            + " ".join(map(str, fv)) + " | "
            + " ".join(map(str, gv)) + " | "
            + " ".join(map(str, dv))
        )
        return name

    def reg_const(self, name: str, valL: int, valR: int) -> str:
        self.q_lines.append(f"c q_const {name} {valL & M:08x} {valR & M:08x}")
        return name

    def _q_lane_lit(self, code: int, copy: int) -> int:
        # Constant codes: -1=(0,0), -2=(0,1)=n, -3=(1,0)=u, -4=(1,1)
        if code < 0:
            mode = -code - 1
            bit = (mode & 1) if copy == 1 else ((mode >> 1) & 1)
            return self.C1 if bit else self.C0
        return code

    def _emit_fn3_direct(self, fn: str, a: int, b: int, c_: int, out: int) -> None:
        # Emit direct 1-step CNF clauses relating (a, b, c_, out) so shaman's local model verifier passes!
        vals_in = (a, b, c_, out)
        # Resolve any C0/C1 constants cleanly so no trivial/tautological clauses are emitted.
        for mask in range(16):
            ba, bb, bc, bo = (mask >> 0) & 1, (mask >> 1) & 1, (mask >> 2) & 1, (mask >> 3) & 1
            if fn == "xor":
                ok = ((ba ^ bb ^ bc) == bo)
            elif fn == "ch":
                ok = (((ba & bb) ^ ((1 - ba) & bc)) == bo)
            elif fn == "maj":
                ok = (((ba & bb) ^ (ba & bc) ^ (bb & bc)) == bo)
            else:
                raise ValueError(f"Unknown fn3 {fn}")
            if ok:
                continue
            cl: List[int] = []
            taut = False
            for lit, bit in zip(vals_in, (ba, bb, bc, bo)):
                cb = self._const_bit(lit)
                if cb is not None:
                    if cb != bit:
                        taut = True
                        break
                else:
                    cl.append(-lit if bit else lit)
            if not taut:
                # Deduplicate & skip tautological x v -x
                uniq: List[int] = []
                for x in cl:
                    if -x in uniq:
                        taut = True
                        break
                    if x not in uniq:
                        uniq.append(x)
                if not taut:
                    self.cl.append(uniq)

    def ensure_direct_q_fn3_clauses(self) -> None:
        """Emit direct 1-step CNF clauses on q_word L/R lanes for every q_S0/q_S1/q_s0/q_s1/q_ch/q_maj directive."""
        for ln in self.q_lines:
            parts = ln.split()
            if len(parts) < 4:
                continue
            cmd = parts[1]
            if cmd in ("q_S0", "q_S1", "q_s0", "q_s1"):
                oL, oR, _ = self.q_words[parts[2]]
                iL, iR, _ = self.q_words[parts[3]]
                for j in range(32):
                    if cmd == "q_S0":
                        taps = ((j + 2) & 31, (j + 13) & 31, (j + 22) & 31)
                    elif cmd == "q_S1":
                        taps = ((j + 6) & 31, (j + 11) & 31, (j + 25) & 31)
                    elif cmd == "q_s0":
                        taps = ((j + 7) & 31, (j + 18) & 31, j + 3 if j + 3 < 32 else -1)
                    else:
                        taps = ((j + 17) & 31, (j + 19) & 31, j + 10 if j + 10 < 32 else -1)
                    for copy in (0, 1):
                        o_lane = oR if copy else oL
                        i_lane = iR if copy else iL
                        # Always emit when copy==1 differs from copy==0, OR if any variable is a proxy!
                        if copy == 1 and oR[j] == oL[j] and all(t < 0 or iR[t] == iL[t] for t in taps):
                            continue
                        la = self._q_lane_lit(i_lane[taps[0]], copy)
                        lb = self._q_lane_lit(i_lane[taps[1]], copy)
                        lc = self.C0 if taps[2] < 0 else self._q_lane_lit(i_lane[taps[2]], copy)
                        lo = self._q_lane_lit(o_lane[j], copy)
                        self._emit_fn3_direct("xor", la, lb, lc, lo)
            elif cmd in ("q_ch", "q_maj"):
                oL, oR, _ = self.q_words[parts[2]]
                aL, aR, _ = self.q_words[parts[3]]
                bL, bR, _ = self.q_words[parts[4]]
                cL, cR, _ = self.q_words[parts[5]]
                fn = "ch" if cmd == "q_ch" else "maj"
                for j in range(32):
                    for copy in (0, 1):
                        if copy == 1 and oR[j] == oL[j] and aR[j] == aL[j] and bR[j] == bL[j] and cR[j] == cL[j]:
                            continue
                        la = self._q_lane_lit(aR[j] if copy else aL[j], copy)
                        lb = self._q_lane_lit(bR[j] if copy else bL[j], copy)
                        lc = self._q_lane_lit(cR[j] if copy else cL[j], copy)
                        lo = self._q_lane_lit(oR[j] if copy else oL[j], copy)
                        self._emit_fn3_direct(fn, la, lb, lc, lo)

    def write_q4bp(self, cnf_path: Path, varmap_path: Path, named_vecs: Dict[str, Sequence[int]], order: int = 39, state_steps: int = 22) -> None:
        self.ensure_direct_q_fn3_clauses()
        with open(cnf_path, "w") as f:
            f.write(f"p cnf {self.nv} {len(self.cl)}\n")
            f.write("c quotient_model 1\n")
            f.write(f"c order {order}\n")
            f.write(f"c state_steps {state_steps}\n")
            f.write("c full_collision 0\n")
            for ln in self.q_lines:
                f.write(ln + "\n")
            for cl in self.cl:
                f.write((" ".join(map(str, cl)) + " 0\n") if cl else "0\n")
        varmap_path.write_text(json.dumps({k: list(v) for k, v in named_vecs.items()}, indent=2) + "\n")


def alias_dx(c: FastQuotient4BPCnf, X: Sequence[int], d: int, x: int) -> List[int]:
    """Pin active bits of X so `(X ^ x) - X == d (mod 2^32)` with zero extra variables."""
    Y = [-X[i] if ((x >> i) & 1) else X[i] for i in range(32)]
    diff = (x - d) & M
    assert (diff & 1) == 0, f"Parity mismatch in alias_dx: d=0x{d:08x}, x=0x{x:08x}"
    val_lo = diff >> 1
    for i in range(31):
        if (x >> i) & 1:
            c.fix_bit(X[i], (val_lo >> i) & 1)
    return Y


def alias_x(X: Sequence[int], x: int) -> List[int]:
    return [-X[i] if ((x >> i) & 1) else X[i] for i in range(32)]


def pin_zero_carry_bits(c: FastQuotient4BPCnf, W: Sequence[int], d_val: int, mask: int) -> List[int]:
    """Enforce `(W + d_val) mod 2^32 == W ^ mask` (zero-carry) and return `W' = W ^ mask`."""
    pos_mask = ((d_val + mask) & M) >> 1
    assert ((2 * pos_mask - mask) & M) == (d_val & M)
    neg_mask = mask ^ pos_mask
    for b in range(32):
        if (mask >> b) & 1:
            c.fix_bit(W[b], (neg_mask >> b) & 1)
    return alias_x(W, mask)


def build_b31_q4bp_cnf(
    regime: str = "NAF5_a8",
    dw9: int = DW9_PAIRA,
    enforce_schedule: bool = True,
    goldilocks_ref: Optional[Dict[str, Dict[str, str]]] = None,
    goldilocks_free_e14_mask: int = 0x0000FFFF,
    free_a1011: bool = False,
    modular_w12: bool = False,
    modular_back: bool = False,
    carry_e17_max_hw: Optional[int] = None,
    carry_e17_min_hw: int = 5,
) -> Tuple[FastQuotient4BPCnf, Dict[str, List[int]]]:
    """Build a T1-eliminated Quotient-4BP CNF for 39-round SHA-256 `b = 31` (`Steps 8..17` + 39-step schedule)."""
    c = FastQuotient4BPCnf()
    A: Dict[int, List[int]] = {}
    B: Dict[int, List[int]] = {}
    E: Dict[int, List[int]] = {}
    F: Dict[int, List[int]] = {}
    pinned_xA: Dict[int, int] = {}
    pinned_xE: Dict[int, int] = {}

    if regime == "NAF5_goldilocks":
        assert goldilocks_ref is not None, "NAF5_goldilocks requires goldilocks_ref witness dict"
        ref_AL = {int(k): int(v, 16) for k, v in goldilocks_ref["A_L"].items()}
        ref_AR = {int(k): int(v, 16) for k, v in goldilocks_ref["A_R"].items()}
        ref_EL = {int(k): int(v, 16) for k, v in goldilocks_ref["E_L"].items()}
        ref_ER = {int(k): int(v, 16) for k, v in goldilocks_ref["E_R"].items()}
        dE14_ref = (ref_ER[14] - ref_EL[14]) & M
        pin_a_from = 12 if free_a1011 else 11
        eq_a_gold = (5, 6, 7) if free_a1011 else (5, 6, 7, 10)
        for r in range(5, 18):
            if r >= pin_a_from:
                A[r] = c.const(ref_AL[r])
                B[r] = A[r] if ref_AL[r] == ref_AR[r] else c.const(ref_AR[r])
            else:
                A[r] = c.vec()
                if r in eq_a_gold:
                    B[r] = A[r]
                elif r == 8:
                    B[r] = alias_x(A[8], H)
                    pinned_xA[8] = H
                else:
                    B[r] = c.vec()
            if r >= 15:
                E[r] = c.const(ref_EL[r])
                F[r] = E[r] if ref_EL[r] == ref_ER[r] else c.const(ref_ER[r])
            elif r == 14:
                E[14] = c.vec()
                for b in range(32):
                    if not ((goldilocks_free_e14_mask >> b) & 1):
                        c.fix_bit(E[14][b], (ref_EL[14] >> b) & 1)
                F[14] = c.add_const(E[14], dE14_ref)
            else:
                E[r] = c.vec()
                if r in (5, 6, 7):
                    F[r] = E[r]
                elif r == 8:
                    F[r] = alias_x(E[8], H)
                    pinned_xE[8] = H
                else:
                    F[r] = c.vec()
    else:
        eq_a_steps = (5, 6, 7, 17) if free_a1011 else (5, 6, 7, 10, 11, 17)
        for r in range(5, 18):
            A[r] = c.vec()
            E[r] = c.vec()
            if r in eq_a_steps:
                B[r] = A[r]
            elif r == 8:
                B[r] = alias_x(A[8], H)
                pinned_xA[8] = H
            elif r == 16:
                if modular_back:
                    B[r] = c.add_const(A[16], DA16_NAF5)
                    for b in (18, 28, 29, 30, 31):
                        c.eq(B[16][b], A[16][b])
                else:
                    B[r] = alias_dx(c, A[16], DA16_NAF5, Z)
                    pinned_xA[16] = Z
            elif r == 15:
                B[r] = c.add_const(A[15], DA15_NAF5)
            elif r == 14:
                if regime == "NAF5_a8" and not modular_back:
                    B[r] = alias_x(A[14], H)
                    pinned_xA[14] = H
                else:
                    B[r] = c.vec()
            else:
                B[r] = c.vec()

            if r in (5, 6, 7):
                F[r] = E[r]
            elif r == 8:
                F[r] = alias_x(E[8], H)
                pinned_xE[8] = H
            elif r == 14:
                if regime == "NAF5_a8" and not modular_back:
                    F[r] = alias_x(E[14], 0x000000A8)
                    pinned_xE[14] = 0x000000A8
                else:
                    F[r] = c.vec()
            elif r == 15:
                if modular_back:
                    F[r] = c.add_const(E[15], DE15_NAF5)
                else:
                    F[r] = alias_dx(c, E[15], DE15_NAF5, XE15_NAF5)
                    pinned_xE[15] = XE15_NAF5
            elif r == 16:
                F[r] = alias_dx(c, E[16], DE16_NAF5, XE16_NAF5)
                pinned_xE[16] = XE16_NAF5
            elif r == 17:
                if carry_e17_max_hw is not None:
                    F[r] = c.add_const(E[17], DE17_NAF5)
                    for b in (6, 7, 9, 13, 20, 21):
                        c.eq(F[17][b], E[17][b])
                    xe17_lits = [c.xor2(E[17][i], F[17][i]) for i in range(32) if not ((FORBID_XE17 >> i) & 1)]
                    c.at_most_k(xe17_lits, carry_e17_max_hw)
                    if carry_e17_min_hw > 0:
                        c.at_least_k(xe17_lits, carry_e17_min_hw)
                else:
                    F[r] = alias_dx(c, E[17], DE17_NAF5, XE17_NAF5)
                    pinned_xE[17] = XE17_NAF5
            else:
                F[r] = c.vec()

    # Mandatory 1-bit causal Row-18 Maj invariant: A17[31] == A16[31]
    c.eq(A[17][31], A[16][31])

    # Register state words A[5..17], E[5..17] into Quotient-4BP model
    for r in range(5, 18):
        c.reg_word(f"A{r}", A[r], B[r])
        c.reg_word(f"E{r}", E[r], F[r])
        c.q_lines.append(f"c q_map A {r + 4} A{r}")
        c.q_lines.append(f"c q_map E {r + 4} E{r}")

    S0A = {r: c.S0_vec(A[r]) for r in range(8, 18)}
    S0B: Dict[int, List[int]] = {}
    for r in range(8, 18):
        if A[r] is B[r]:
            S0B[r] = S0A[r]
        elif r in pinned_xA:
            S0B[r] = alias_x(S0A[r], S0(pinned_xA[r]))
        else:
            S0B[r] = c.S0_vec(B[r])
        c.reg_word(f"S0_{r}", S0A[r], S0B[r])
        c.q_lines.append(f"c q_S0 S0_{r} A{r}")

    S1E = {r: c.S1_vec(E[r]) for r in range(8, 18)}
    S1F: Dict[int, List[int]] = {}
    for r in range(8, 18):
        if E[r] is F[r]:
            S1F[r] = S1E[r]
        elif r in pinned_xE:
            S1F[r] = alias_x(S1E[r], S1(pinned_xE[r]))
        else:
            S1F[r] = c.S1_vec(F[r])
        c.reg_word(f"S1_{r}", S1E[r], S1F[r])
        c.q_lines.append(f"c q_S1 S1_{r} E{r}")

    # Step 18 exact boundary equations: dA18 == H, dE18 == 0 (for dW18 == 0)
    mj18_L = c.maj_vec(A[17], A[16], A[15])
    mj18_R = c.maj_vec(B[17], B[16], B[15])
    ch18_L = c.ch_vec(E[17], E[16], E[15])
    ch18_R = c.ch_vec(F[17], F[16], F[15])
    c.reg_word("Maj_18", mj18_L, mj18_R)
    c.q_lines.append("c q_maj Maj_18 A17 A16 A15")
    c.reg_word("Ch_18", ch18_L, ch18_R)
    c.q_lines.append("c q_ch Ch_18 E17 E16 E15")
    c.add_signed_diff_eq([mj18_R, A[14]], [mj18_L, B[14]], H)
    c.add_signed_diff_eq([F[14], B[14], S1F[17], ch18_R], [E[14], A[14], S1E[17], ch18_L], 0)

    # Steps 9..17 A-equations + Quotient-4BP q_ae relations
    MajL: Dict[int, List[int]] = {}
    MajR: Dict[int, List[int]] = {}
    ChL: Dict[int, List[int]] = {}
    ChR: Dict[int, List[int]] = {}
    for r in range(9, 18):
        MajL[r] = c.maj_vec(A[r - 1], A[r - 2], A[r - 3])
        MajR[r] = c.maj_vec(B[r - 1], B[r - 2], B[r - 3])
        c.reg_word(f"Maj_{r}", MajL[r], MajR[r])
        c.q_lines.append(f"c q_maj Maj_{r} A{r - 1} A{r - 2} A{r - 3}")
        c.eq_vec(c.add2(A[r], A[r - 4]), c.add2(E[r], c.add2(S0A[r - 1], MajL[r])))
        c.add_signed_diff_eq([B[r], B[r - 4], E[r], S0A[r - 1], MajL[r]], [A[r], A[r - 4], F[r], S0B[r - 1], MajR[r]], 0)
        c.q_lines.append(f"c q_ae {r} A{r} A{r - 4} E{r} S0_{r - 1} Maj_{r}")

        ChL[r] = c.ch_vec(E[r - 1], E[r - 2], E[r - 3])
        ChR[r] = c.ch_vec(F[r - 1], F[r - 2], F[r - 3])
        c.reg_word(f"Ch_{r}", ChL[r], ChR[r])
        c.q_lines.append(f"c q_ch Ch_{r} E{r - 1} E{r - 2} E{r - 3}")

    c.reg_const("CDW9", 0, dw9)
    c.reg_const("CDWH", 0, H)
    c.reg_const("CNZ", 0, (-Z) & M)
    c.q_lines.extend([
        "c q_delta 7 18 +Maj_18 -A14 -CDWH",
        "c q_delta 7 18 +E14 +A14 +S1_17 +Ch_18",
    ])

    named: Dict[str, List[int]] = {}
    for r in range(5, 18):
        named[f"A{r}"] = A[r]
        named[f"B{r}"] = B[r]
        named[f"E{r}"] = E[r]
        named[f"F{r}"] = F[r]

    if enforce_schedule:
        W17_L = c.vec()
        W17_R = alias_x(W17_L, H)
        W16_L = c.vec()
        W16_R = pin_zero_carry_bits(c, W16_L, dw9, M9)
        W12_L = c.vec()

        s0_W16_L = c.s0_vec(W16_L)
        s1_W16_L = c.s1_vec(W16_L)
        s1_W16_R = alias_x(s1_W16_L, XM)

        s0_W17_L = c.s0_vec(W17_L)
        s1_W17_L = c.s1_vec(W17_L)
        s0_W12_L = c.s0_vec(W12_L)

        # 1. Row 31 (dW31 == 0): ds0(W16) == -Z == -0x06020000 (-2^27 + 2^25 - 2^17 on s0(M9)=0x0a020000)
        c.fix_bit(s0_W16_L[27], 1)
        c.fix_bit(s0_W16_L[25], 0)
        c.fix_bit(s0_W16_L[17], 1)

        # 2. Row 32 (dW32 == 0): ds0(W17) == -dW9 on s0(H) = 0x11002000 = 2^28 + 2^24 + 2^13
        neg_dw9 = (-dw9) & M
        pos_s0_17 = ((neg_dw9 + M9) & M) >> 1
        assert ((2 * pos_s0_17 - M9) & M) == neg_dw9
        for b in (13, 24, 28):
            c.fix_bit(s0_W17_L[b], 0 if ((pos_s0_17 >> b) & 1) else 1)

        s0_W16_R = alias_x(s0_W16_L, s0(M9))
        s0_W17_R = alias_x(s0_W17_L, s0(H))
        s1_W17_R = alias_x(s1_W17_L, M12)

        if modular_w12:
            # 3-4 (modular W12): Relax strict zero-carry xW12 == M12 to exact modular 39-round closure
            # (matching CORE_351, where W12 carries modularly while dW19 == 0 and dW27 == dW18 == 0):
            W12_R = c.vec()
            s0_W12_R = c.s0_vec(W12_R)
            c.add_signed_diff_eq([W12_R, s1_W17_R], [W12_L, s1_W17_L], 0)
            c.add_signed_diff_eq([s0_W12_R, s1_W16_L], [s0_W12_L, s1_W16_R], 0)
        else:
            # 3. Row 19 (dW19 == 0) + W12 zero-carry on M12 = 0x00205000:
            for b in (12, 14, 21):
                c.eq(W12_L[b], -s1_W17_L[b])
            W12_R = alias_x(W12_L, M12)
            # 4. Row 18 & Row 27 (dW18 == dW27 == 0): dW11 = -ds1(W16) = -ds0(W12) on XM = 0x14044aa8 (9 GF(2) bits)
            for b in range(32):
                if (XM >> b) & 1:
                    c.eq(s0_W12_L[b], s1_W16_L[b])
            s0_W12_R = alias_x(s0_W12_L, XM)

        c.reg_word("W17", W17_L, W17_R)
        c.reg_word("W16", W16_L, W16_R)
        c.reg_word("W12", W12_L, W12_R)
        c.q_lines.extend(["c q_map W 17 W17", "c q_map W 16 W16", "c q_map W 12 W12"])
        c.reg_word("s0_W16", s0_W16_L, s0_W16_R)
        c.reg_word("s1_W16", s1_W16_L, s1_W16_R)
        c.reg_word("s0_W17", s0_W17_L, s0_W17_R)
        c.reg_word("s1_W17", s1_W17_L, s1_W17_R)
        c.reg_word("s0_W12", s0_W12_L, s0_W12_R)
        c.q_lines.extend([
            "c q_s0 s0_W16 W16", "c q_s1 s1_W16 W16",
            "c q_s0 s0_W17 W17", "c q_s1 s1_W17 W17",
            "c q_s0 s0_W12 W12",
            "c q_delta w 31 +s0_W16 -CNZ",
            "c q_delta w 32 +s0_W17 +CDW9",
            "c q_delta w 19 +W12 +s1_W17",
            "c q_delta z 27 +s0_W12 -s1_W16",
        ])

        for r, WL_r, WR_r, dwr, c_nm in [(17, W17_L, W17_R, H, "CDWH"), (16, W16_L, W16_R, dw9, "CDW9")]:
            c.eq_vec(E[r], c.add2(c.add2(A[r - 4], E[r - 4]), c.add2(S1E[r - 1], c.add2(ChL[r], c.add_const(WL_r, K256[r])))))
            c.add_signed_diff_eq([F[r], A[r - 4], E[r - 4], S1E[r - 1], ChL[r]], [E[r], B[r - 4], F[r - 4], S1F[r - 1], ChR[r]], dwr)
            c.q_lines.append(f"c q_ew {r} E{r} A{r - 4} E{r - 4} S1_{r - 1} Ch_{r} {K256[r]:08x} W{r}")
            c.q_lines.append(f"c q_delta E {r} +E{r} -A{r - 4} -E{r - 4} -S1_{r - 1} -Ch_{r} -{c_nm}")

        c.eq_vec(E[12], c.add2(c.add2(A[8], E[8]), c.add2(S1E[11], c.add2(ChL[12], c.add_const(W12_L, K256[12])))))
        c.add_signed_diff_eq([F[12], A[8], E[8], S1E[11], ChL[12], W12_L], [E[12], B[8], F[8], S1F[11], ChR[12], W12_R], 0)
        c.q_lines.append(f"c q_ew 12 E12 A8 E8 S1_11 Ch_12 {K256[12]:08x} W12")
        c.q_lines.append("c q_delta E 12 +E12 -A8 -E8 -S1_11 -Ch_12 -W12")

        # Step 11: dE11 - dS1(E10) - dCh11 == dW11 == -ds1(W16)
        c.add_signed_diff_eq([F[11], S1E[10], ChL[11], s1_W16_R], [E[11], S1F[10], ChR[11], s1_W16_L], 0)
        c.q_lines.append("c q_delta E 11 +E11 -S1_10 -Ch_11 +s1_W16")

        for r, dwr, c_opt in [(15, 0, None), (14, 0, None), (13, 0, None), (10, H, "CDWH"), (9, dw9, "CDW9")]:
            c.add_signed_diff_eq([F[r], A[r - 4], E[r - 4], S1E[r - 1], ChL[r]], [E[r], B[r - 4], F[r - 4], S1F[r - 1], ChR[r]], dwr)
            if c_opt:
                c.q_lines.append(f"c q_delta E {r} +E{r} -A{r - 4} -E{r - 4} -S1_{r - 1} -Ch_{r} -{c_opt}")
            else:
                c.q_lines.append(f"c q_delta E {r} +E{r} -A{r - 4} -E{r - 4} -S1_{r - 1} -Ch_{r}")

        named["W17_L"], named["W16_L"], named["W12_L"] = W17_L, W16_L, W12_L
        named["W17_R"], named["W16_R"], named["W12_R"] = W17_R, W16_R, W12_R
    else:
        for r, dwr, c_opt in [(17, H, "CDWH"), (16, dw9, "CDW9"), (15, 0, None), (14, 0, None), (13, 0, None), (10, H, "CDWH"), (9, dw9, "CDW9")]:
            c.add_signed_diff_eq([F[r], A[r - 4], E[r - 4], S1E[r - 1], ChL[r]], [E[r], B[r - 4], F[r - 4], S1F[r - 1], ChR[r]], dwr)
            if c_opt:
                c.q_lines.append(f"c q_delta E {r} +E{r} -A{r - 4} -E{r - 4} -S1_{r - 1} -Ch_{r} -{c_opt}")
            else:
                c.q_lines.append(f"c q_delta E {r} +E{r} -A{r - 4} -E{r - 4} -S1_{r - 1} -Ch_{r}")

    return c, named


def verify_full39_b31_core(A: Dict[int, int], B: Dict[int, int], E: Dict[int, int], F: Dict[int, int], dw9: int = DW9_PAIRA) -> Tuple[Dict[int, int], Dict[int, int], int]:
    """Verify a concrete Steps 8..17 b=31 K_31-NAF5 core + all 39-round schedule closure conditions."""
    assert all(A[r] == B[r] and E[r] == F[r] for r in (5, 6, 7)), "Delta S_7 != 0"
    assert (A[8] ^ B[8]) == H and (E[8] ^ F[8]) == H, "Step 8 != (H, H)"
    assert A[17] == B[17], "A17 nonzero diff"
    assert ((A[17] ^ A[16]) >> 31) == 0 and ((B[17] ^ B[16]) >> 31) == 0, "Causal Row-18 requirement A17[31] == A16[31] == B16[31] violated"
    assert ((F[17] - E[17]) & M) == DE17_NAF5 and ((E[17] ^ F[17]) & FORBID_XE17) == 0, "Step 17 != K_31-NAF5 modular family"

    W1, W2 = {}, {}
    for r in range(9, 18):
        t1_L = (E[r] - A[r - 4]) & M
        t2_L = (S0(A[r - 1]) + maj(A[r - 1], A[r - 2], A[r - 3])) & M
        assert ((t1_L + t2_L) & M) == A[r], f"Lane L A-eq mismatch at step {r}"
        W1[r] = (t1_L - E[r - 4] - S1(E[r - 1]) - ch(E[r - 1], E[r - 2], E[r - 3]) - K256[r]) & M

        t1_R = (F[r] - B[r - 4]) & M
        t2_R = (S0(B[r - 1]) + maj(B[r - 1], B[r - 2], B[r - 3])) & M
        assert ((t1_R + t2_R) & M) == B[r], f"Lane R A-eq mismatch at step {r}"
        W2[r] = (t1_R - F[r - 4] - S1(F[r - 1]) - ch(F[r - 1], F[r - 2], F[r - 3]) - K256[r]) & M

    dw = {r: (W2[r] - W1[r]) & M for r in range(9, 18)}
    assert dw[9] == dw9 and dw[16] == dw9
    assert dw[10] == H and dw[17] == H
    assert dw[13] == 0 and dw[14] == 0 and dw[15] == 0
    assert (W1[16] ^ W2[16]) == M9, "W16 not zero-carry on M9"
    assert ((s0(W2[16]) - s0(W1[16]) + Z) & M) == 0, "Row 31 dW31 != 0"
    assert ((s0(W2[17]) - s0(W1[17]) + dw9) & M) == 0, "Row 32 dW32 != 0"
    assert ((dw[12] + s1(W2[17]) - s1(W1[17])) & M) == 0, "Row 19 dW19 != 0"
    assert ((dw[11] + s1(W2[16]) - s1(W1[16])) & M) == 0, "Row 18 dW18 != 0"
    assert ((dw[11] + s0(W2[12]) - s0(W1[12])) & M) == 0, "Row 27 dW27 != 0"

    dT1_18 = ((F[14] - E[14]) + (S1(F[17]) - S1(E[17])) + (ch(F[17], F[16], F[15]) - ch(E[17], E[16], E[15]))) & M
    dT2_18 = (maj(B[17], B[16], B[15]) - maj(A[17], A[16], A[15])) & M
    assert ((dT1_18 + dT2_18) & M) == H and (((B[14] - A[14]) + dT1_18) & M) == 0

    xM = (E[17] ^ F[17]) | (E[16] ^ F[16])
    bde = ((B[15] - A[15]) + (F[15] - E[15])) & M
    sols = []
    s = 0
    while True:
        if ((bde + ch(s, F[17], F[16]) - ch(s, E[17], E[16])) & M) == D19:
            sols.append(s)
        if s == xM:
            break
        s = (s - xM) & xM
    assert len(sols) >= 1, f"Expected valid e18_base on xM, got {len(sols)}"
    return W1, W2, sols[0]


def _eval_cnf_under_inputs(c: FastQuotient4BPCnf, init_assign: Dict[int, bool]) -> Dict[int, bool]:
    """Propagate unit/functional Tseitin definitions from root word assignments and assert 100% clause satisfaction."""
    assign = dict(init_assign)
    assign[c.C0] = False
    assign[c.C1] = True
    changed = True
    while changed:
        changed = False
        for cl in c.cl:
            sat = False
            unassigned = []
            for lit in cl:
                v = abs(lit)
                if v in assign:
                    val = assign[v] if lit > 0 else (not assign[v])
                    if val:
                        sat = True
                        break
                else:
                    unassigned.append(lit)
            if sat:
                continue
            assert unassigned, f"Clause falsified under witness: {cl}"
            if len(unassigned) == 1:
                u = unassigned[0]
                assign[abs(u)] = (u > 0)
                changed = True
    for v in range(1, c.nv + 1):
        if v not in assign:
            assign[v] = False
    for cl in c.cl:
        assert any((assign[abs(lit)] if lit > 0 else not assign[abs(lit)]) for lit in cl), f"Unsatisfied clause {cl}"
    return assign


def validate_q4bp_metadata(tag: str, inst: FastQuotient4BPCnf) -> None:
    """Validate `c q_*` directives and replicate `shaman` `src/model.cpp` `var_pb` uniqueness rules."""
    assert inst.nv > 5000 and len(inst.cl) > 20000
    words_seen: set[str] = set()
    unified_pb: Dict[int, int] = {}
    active_pb: Dict[Tuple[int, int], Tuple[int, int]] = {}
    pb_list: List[Tuple[int, int, int]] = []
    for ln in inst.q_lines:
        parts = ln.split()
        assert parts[0] == "c"
        cmd = parts[1]
        if cmd == "q_word":
            assert parts[35] == "|" and parts[68] == "|" and len(parts) == 101
            wnm = parts[2]
            words_seen.add(wnm)
            fv = [int(x) for x in parts[3:35]]
            gv = [int(x) for x in parts[36:68]]
            dv = [int(x) for x in parts[69:101]]
            for j in range(32):
                if fv[j] < 0:
                    assert fv[j] in (-1, -2, -3, -4) and gv[j] == fv[j] and dv[j] == 0
                elif fv[j] == gv[j]:
                    assert 1 <= fv[j] <= inst.nv and dv[j] == 0
                    if fv[j] not in unified_pb:
                        unified_pb[fv[j]] = len(pb_list)
                        pb_list.append((fv[j], 0, 0))
                else:
                    assert 1 <= fv[j] <= inst.nv and 1 <= gv[j] <= inst.nv and 1 <= dv[j] <= inst.nv
                    key = (fv[j], gv[j])
                    if key in active_pb:
                        assert active_pb[key][1] == dv[j]
                    else:
                        active_pb[key] = (len(pb_list), dv[j])
                        pb_list.append((fv[j], gv[j], dv[j]))
        elif cmd == "q_const":
            assert len(parts) == 5
            words_seen.add(parts[2])
        elif cmd in ("q_s0", "q_s1", "q_S0", "q_S1"):
            assert len(parts) == 4 and parts[2] in words_seen and parts[3] in words_seen
        elif cmd in ("q_ch", "q_maj"):
            assert len(parts) == 6 and all(w in words_seen for w in parts[2:6])
        elif cmd == "q_ae":
            assert len(parts) == 8 and all(w in words_seen for w in parts[3:8])
        elif cmd == "q_ew":
            assert len(parts) == 10 and all(parts[idx] in words_seen for idx in (3, 4, 5, 6, 7, 9))
        elif cmd == "q_delta":
            assert 5 <= len(parts) <= 13
            for tok in parts[4:]:
                wnm = tok.lstrip("+-")
                if wnm.endswith("<<1"):
                    wnm = wnm[:-3]
                assert wnm in words_seen, f"Unknown q_delta word {wnm} in {tag}"
        elif cmd == "q_map":
            assert len(parts) == 5 and parts[4] in words_seen
            arr, idx = parts[2], int(parts[3])
            if arr in ("A", "E"):
                assert 0 <= idx < 22 + 4
            elif arr == "W":
                assert 0 <= idx < 39
            else:
                raise AssertionError(f"Bad q_map target {arr}")
        else:
            raise AssertionError(f"Unknown q_* directive {cmd}")
    var_owner: Dict[int, int] = {}
    for pb_idx, (vf, vg, vd) in enumerate(pb_list):
        for v in (vf, vg, vd):
            if v == 0:
                continue
            assert 1 <= v <= inst.nv
            assert v not in var_owner, f"{tag}: variable {v} shared by PairBit {var_owner[v]} and {pb_idx}"
            var_owner[v] = pb_idx


def selftest() -> int:
    # 1. Verify Quotient-4BP emission & q_word / q_ae / q_ew / q_delta syntax across legacy and free_A1011 + modular-W12 regimes
    w_unaf7 = json.loads((HERE / "partial_witnesses/core31_naf5_pairA_unaf07_xm9_hw118.json").read_text())
    c_modback, _ = build_b31_q4bp_cnf(
        "NAF5_open14", DW9_PAIRA, enforce_schedule=True, free_a1011=True, modular_w12=True, modular_back=True
    )
    c_s16, _ = build_b31_q4bp_cnf(
        "NAF5_open14", DW9_PAIRA, enforce_schedule=True,
        free_a1011=True, modular_w12=True, modular_back=True, carry_e17_max_hw=8, carry_e17_min_hw=7,
    )
    c_full, _ = build_b31_q4bp_cnf("NAF5_a8", DW9_PAIRA, enforce_schedule=True)
    c_gold, _ = build_b31_q4bp_cnf(
        "NAF5_goldilocks", DW9_PAIRA, enforce_schedule=True,
        goldilocks_ref=w_unaf7, goldilocks_free_e14_mask=0x000FFFFF, free_a1011=True, modular_w12=True,
    )

    for tag, inst in [
        ("NAF5_freeA1011_modW12_modBack", c_modback),
        ("NAF5_freeA1011_modW12_s16plus", c_s16),
        ("NAF5_a8", c_full),
        ("NAF5_goldilocks_freeA1011_modW12", c_gold),
    ]:
        validate_q4bp_metadata(tag, inst)

    # 2. Verify 100% clause & Quotient-4BP soundness against our concrete 9/9 witness (`hw=108`) on the relaxed core CNF!
    w108 = json.loads((HERE / "partial_witnesses/core31_naf5_pairA_xm1_hw108.json").read_text())
    c_core, named_core = build_b31_q4bp_cnf(
        "NAF5_open14", DW9_PAIRA, enforce_schedule=False,
        free_a1011=True, modular_back=True, carry_e17_max_hw=8, carry_e17_min_hw=5,
    )
    validate_q4bp_metadata("NAF5_core_relaxed", c_core)
    init: Dict[int, bool] = {}
    for r in range(5, 18):
        al = int(w108["A_L"][str(r)], 16)
        ar = int(w108["A_R"][str(r)], 16)
        el = int(w108["E_L"][str(r)], 16)
        er = int(w108["E_R"][str(r)], 16)
        for b in range(32):
            for lit, bitval in [
                (named_core[f"A{r}"][b], (al >> b) & 1),
                (named_core[f"B{r}"][b], (ar >> b) & 1),
                (named_core[f"E{r}"][b], (el >> b) & 1),
                (named_core[f"F{r}"][b], (er >> b) & 1),
            ]:
                v = abs(lit)
                val = bool(bitval) if lit > 0 else (not bool(bitval))
                if v not in (c_core.C0, c_core.C1):
                    assert init.get(v, val) == val
                    init[v] = val
    _eval_cnf_under_inputs(c_core, init)
    print(
        f"[PASS] R=39 b=31 K_31-NAF5 Quotient-4BP selftest: "
        f"freeA1011_modW12_modBack=({c_modback.nv} vars, {len(c_modback.cl)} cls), "
        f"s16plus=({c_s16.nv} vars, {len(c_s16.cl)} cls), "
        f"Goldilocks_freeA1011=({c_gold.nv} vars, {len(c_gold.cl)} cls), "
        f"core witness hw=108 satisfied {len(c_core.cl)}/{len(c_core.cl)} clauses"
    )
    return 0


def cmd_emit(out_dir: Path) -> int:
    out_dir.mkdir(parents=True, exist_ok=True)
    w_unaf7 = json.loads((HERE / "partial_witnesses/core31_naf5_pairA_unaf07_xm9_hw118.json").read_text())
    w108 = json.loads((HERE / "partial_witnesses/core31_naf5_pairA_xm1_hw108.json").read_text())
    targets = [
        (
            "naf5_freeA1011_modW12_modBack_pairA_q4bp",
            build_b31_q4bp_cnf("NAF5_open14", DW9_PAIRA, True, free_a1011=True, modular_w12=True, modular_back=True),
        ),
        (
            "naf5_freeA1011_modW12_modBack_pairB_q4bp",
            build_b31_q4bp_cnf("NAF5_open14", DW9_PAIRB, True, free_a1011=True, modular_w12=True, modular_back=True),
        ),
        (
            "naf5_freeA1011_modW12_carryE17_pairA_q4bp",
            build_b31_q4bp_cnf(
                "NAF5_open14", DW9_PAIRA, True,
                free_a1011=True, modular_w12=True, modular_back=True, carry_e17_max_hw=8, carry_e17_min_hw=5,
            ),
        ),
        (
            "naf5_freeA1011_modW12_s16plus_pairA_q4bp",
            build_b31_q4bp_cnf(
                "NAF5_open14", DW9_PAIRA, True,
                free_a1011=True, modular_w12=True, modular_back=True, carry_e17_max_hw=8, carry_e17_min_hw=7,
            ),
        ),
        (
            "naf5_freeA1011_modW12_a8_pairA_q4bp",
            build_b31_q4bp_cnf("NAF5_a8", DW9_PAIRA, True, free_a1011=True, modular_w12=True),
        ),
        (
            "naf5_goldilocks_unaf07_freeA1011_modW12_k20lo_q4bp",
            build_b31_q4bp_cnf(
                "NAF5_goldilocks", DW9_PAIRA, True, w_unaf7, 0x000FFFFF, free_a1011=True, modular_w12=True
            ),
        ),
        ("naf5_a8_pairA_q4bp", build_b31_q4bp_cnf("NAF5_a8", DW9_PAIRA, True)),
        ("naf5_a8_pairB_q4bp", build_b31_q4bp_cnf("NAF5_a8", DW9_PAIRB, True)),
        ("naf5_goldilocks_unaf07_k16lo_q4bp", build_b31_q4bp_cnf("NAF5_goldilocks", DW9_PAIRA, True, w_unaf7, 0x0000FFFF)),
        ("naf5_goldilocks_unaf07_k20lo_q4bp", build_b31_q4bp_cnf("NAF5_goldilocks", DW9_PAIRA, True, w_unaf7, 0x000FFFFF)),
        ("naf5_goldilocks_hw108_k18lo_q4bp", build_b31_q4bp_cnf("NAF5_goldilocks", DW9_PAIRA, True, w108, 0x0003FFFF)),
    ]
    for name, (cnf_obj, named) in targets:
        cp = out_dir / f"{name}.cnf"
        vp = out_dir / f"{name}.varmap.json"
        cnf_obj.write_q4bp(cp, vp, named)
        print(f"Emitted {cp} ({cnf_obj.nv} vars, {len(cnf_obj.cl)} clauses, {len(cnf_obj.q_lines)} q_* lines)")
    return 0


def cmd_verify(varmap_path: Path, solver_out_path: Path, dw9: int) -> int:
    vmap = json.loads(varmap_path.read_text())
    txt = solver_out_path.read_text()
    true_vars = set()
    for ln in txt.splitlines():
        if ln.startswith("v "):
            for tok in ln.split()[1:]:
                lit = int(tok)
                if lit > 0:
                    true_vars.add(lit)
    assert true_vars, f"No 'v ...' model literals found in {solver_out_path}"

    def rd(vec: Sequence[int]) -> int:
        val = 0
        for i, lit in enumerate(vec):
            bit = (lit in true_vars) if lit > 0 else ((-lit) not in true_vars)
            if bit:
                val |= 1 << i
        return val

    A = {r: rd(vmap[f"A{r}"]) for r in range(5, 18)}
    B = {r: rd(vmap[f"B{r}"]) for r in range(5, 18)}
    E = {r: rd(vmap[f"E{r}"]) for r in range(5, 18)}
    F = {r: rd(vmap[f"F{r}"]) for r in range(5, 18)}
    W1, W2, e18b = verify_full39_b31_core(A, B, E, F, dw9=dw9)
    out_smt = solver_out_path.with_suffix(".core31.txt")
    with open(out_smt, "w") as f:
        for r in range(5, 18):
            f.write(f"(A{r} #x{A[r]:08x})\n")
            if B[r] != A[r]:
                f.write(f"(B{r} #x{B[r]:08x})\n")
            f.write(f"(E{r} #x{E[r]:08x})\n")
            if F[r] != E[r]:
                f.write(f"(F{r} #x{F[r]:08x})\n")
    print(f"[VERIFIED] Full 39-round b=31 K_31-NAF5 core! e18_base=0x{e18b:08x}, dW11=0x{(W2[11]-W1[11])&M:08x}, dW12=0x{(W2[12]-W1[12])&M:08x}")
    print(f"Wrote core file ready for finish_b31_sfs: {out_smt}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="R=39 b=31 K_31-NAF5 Quotient-4BP CNF builder & verifier")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest")
    p_emit = sub.add_parser("emit")
    p_emit.add_argument("out_dir", type=Path)
    p_ver = sub.add_parser("verify")
    p_ver.add_argument("varmap", type=Path)
    p_ver.add_argument("solver_out", type=Path)
    p_ver.add_argument("--dw9", type=lambda s: int(s, 0), default=DW9_PAIRA)
    args = ap.parse_args()
    if args.cmd == "selftest":
        return selftest()
    if args.cmd == "emit":
        return cmd_emit(args.out_dir)
    if args.cmd == "verify":
        return cmd_verify(args.varmap, args.solver_out, args.dw9)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
