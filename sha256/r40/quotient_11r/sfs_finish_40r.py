#!/usr/bin/env python3
"""Standalone 40-step SHA-256 Semi-Free-Start (SFS) Collision Finisher & Verifier.

Given ANY concrete 20-round SFS head solution (from pairspec/shaman on rounds=20, entry="free"):
  - Shared CV_head and message pair (L16_head, R16_head) with W[0..8], W[15], W[16] common
  - W[9..14, 17..19] matching an r40-003 schedule (e.g. k=28 or k=13)
  - State at step 19 (A[16..19], E[16..19]) matching a pinA19 carrier-entry pattern (A[19]=E[19]=0)

This tool:
  1. Keeps W[9..19] and steps 9..19 100% FIXED, and supports BOTH:
     - **Gauge-locked `(g20, g22, g24)` mode (`--gauge`, default for `r40-003`):**
       Uses the exact closed-form `W[21] <-> g24` double-`sigma_1^{-1}` bijection
       (`W[23] = s1_inv(c23)` pinned by core `C`, `g20 = W[20]` and `g22 = W[22]` sampled
       freely by the exact 3-carry DP, and `W[21]` sampled by 3-carry DP -> exact
       `W[26] = s1_inv(c21 - W[21])` and `W[24] = g24 = s1_inv(W[26] - c26)`), locking
       `W[25], W[28]` and the entire 11-round quiet tail `dW[27] = dW[29..39] = 0` with
       probability 1!
     - **Legacy unconstrained mode (`--free-w20-24`):** samples W[20..24] freely via 3-carry DP.
  2. Back-solves W[8], W[7], ..., W[0] bijectively from (W[9..24]) so W_L[0..8] == W_R[0..8]
     and W[9..19] remain 100% invariant.
  3. Rewinds the shared equal step-8 state S_8 backwards through rounds 8..0 using the new
     common W[8..0] to obtain a SINGLE SHARED chaining value IV' = cv_L == cv_R.
  4. Independently verifies in pure Python that M_L != M_R and
     SHA256_40(IV', M_L) == SHA256_40(IV', M_R) (all 256 output bits equal, including feed-forward).
"""
from __future__ import annotations

import argparse
import json
import random
import subprocess
import sys
import time
from pathlib import Path

M32 = 0xFFFFFFFF
K40 = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
]


def ror(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & M32


def s0(x: int) -> int:
    return ror(x, 7) ^ ror(x, 18) ^ (x >> 3)


def s1(x: int) -> int:
    return ror(x, 17) ^ ror(x, 19) ^ (x >> 10)


def _build_s1_inv_rows() -> list[int]:
    cols = [s1(1 << j) for j in range(32)]
    mat = [0] * 32
    inv = [1 << i for i in range(32)]
    for i in range(32):
        row = 0
        for j in range(32):
            if (cols[j] >> i) & 1:
                row |= 1 << j
        mat[i] = row
    for col in range(32):
        piv = next(r for r in range(col, 32) if (mat[r] >> col) & 1)
        mat[col], mat[piv] = mat[piv], mat[col]
        inv[col], inv[piv] = inv[piv], inv[col]
        for r in range(32):
            if r != col and ((mat[r] >> col) & 1):
                mat[r] ^= mat[col]
                inv[r] ^= inv[col]
    return inv


S1_INV_ROWS = _build_s1_inv_rows()


def s1_inv(y: int) -> int:
    x = 0
    for i in range(32):
        if (S1_INV_ROWS[i] & y).bit_count() & 1:
            x |= 1 << i
    return x


def r40_003_gauge_constants(wL: list[int]) -> tuple[int, int, int, int]:
    """Compute exact core constants (c21, c23, c26, w23_pinned) from a valid r40-003 schedule."""
    c23 = (wL[25] - wL[9] - s0(wL[10]) - wL[18]) & M32
    c26 = (wL[19] + s0(wL[11]) + wL[10]) & M32
    c21 = (wL[28] - s0(wL[13]) - wL[12]) & M32
    return c21, c23, c26, s1_inv(c23)


def w21_to_g24(w21: int, c21: int, c26: int) -> tuple[int, int]:
    """Exact closed-form bijection W[21] -> (W[26], g24=W[24]) locking W[28] onto core C."""
    w26 = s1_inv((c21 - w21) & M32)
    g24 = s1_inv((w26 - c26) & M32)
    return w26, g24


def S0(x: int) -> int:
    return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22)


def S1(x: int) -> int:
    return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25)


def ch(e: int, f: int, g: int) -> int:
    return (e & f) ^ ((~e & M32) & g)


def maj(a: int, b: int, c: int) -> int:
    return (a & b) ^ (a & c) ^ (b & c)


def expand40(m16: list[int]) -> list[int]:
    w = [x & M32 for x in m16]
    for t in range(16, 40):
        w.append((s1(w[t - 2]) + w[t - 7] + s0(w[t - 15]) + w[t - 16]) & M32)
    return w


def sha256_40(cv: list[int], m16: list[int]) -> tuple[list[int], list[int], list[int], list[int]]:
    w = expand40(m16)
    a, b, c, d, e, f, g, h = [x & M32 for x in cv]
    A = [d, c, b, a]
    E = [h, g, f, e]
    for r in range(40):
        t1 = (h + S1(e) + ch(e, f, g) + K40[r] + w[r]) & M32
        t2 = (S0(a) + maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
        A.append(a)
        E.append(e)
    st = [a, b, c, d, e, f, g, h]
    out = [(cv[i] + st[i]) & M32 for i in range(8)]
    return out, st, A, E


def rewind_to_cv(A_map: dict[int, int], E_map: dict[int, int], W_arr: list[int], from_step: int) -> list[int]:
    Ab, Eb = dict(A_map), dict(E_map)
    for t in range(from_step, -1, -1):
        t2 = (S0(Ab[t - 1]) + maj(Ab[t - 1], Ab[t - 2], Ab[t - 3])) & M32
        t1 = (Ab[t] - t2) & M32
        Ab[t - 4] = (Eb[t] - t1) & M32
        Eb[t - 4] = (t1 - S1(Eb[t - 1]) - ch(Eb[t - 1], Eb[t - 2], Eb[t - 3]) - K40[t] - W_arr[t]) & M32
    return [Ab[-1], Ab[-2], Ab[-3], Ab[-4], Eb[-1], Eb[-2], Eb[-3], Eb[-4]]


SFS_FINISH_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 K[40] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u
};

static inline u32 ror32(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 s0(u32 x) { return ror32(x, 7) ^ ror32(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror32(x, 17) ^ ror32(x, 19) ^ (x >> 10); }
static inline u32 S0(u32 x) { return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22); }
static inline u32 S1(u32 x) { return ror32(x, 6) ^ ror32(x, 11) ^ ror32(x, 25); }
static inline u32 ch(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 maj(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }
static inline unsigned maj3(unsigned a, unsigned b, unsigned c) { return (a & b) | (a & c) | (b & c); }

static u32 s1_inv_rows[32];
static void init_s1_inv_rows(void) {
    u32 mat[32], inv[32];
    for (int i = 0; i < 32; ++i) { mat[i] = 0; inv[i] = 1u << i; }
    for (int j = 0; j < 32; ++j) {
        u32 col = s1(1u << j);
        for (int i = 0; i < 32; ++i) if ((col >> i) & 1u) mat[i] |= (1u << j);
    }
    for (int col = 0; col < 32; ++col) {
        int piv = col;
        while (piv < 32 && !((mat[piv] >> col) & 1u)) ++piv;
        u32 tm = mat[col]; mat[col] = mat[piv]; mat[piv] = tm;
        u32 ti = inv[col]; inv[col] = inv[piv]; inv[piv] = ti;
        for (int r = 0; r < 32; ++r) {
            if (r != col && ((mat[r] >> col) & 1u)) { mat[r] ^= mat[col]; inv[r] ^= inv[col]; }
        }
    }
    for (int i = 0; i < 32; ++i) s1_inv_rows[i] = inv[i];
}
static inline u32 s1_inv(u32 y) {
    u32 x = 0;
    for (int i = 0; i < 32; ++i) {
        if (__builtin_parity(s1_inv_rows[i] & y)) x |= (1u << i);
    }
    return x;
}

static u64 rng_s[2] = {0x9e3779b97f4a7c15ULL, 0xd1b54a32d192ed03ULL};
static inline u64 r64(void) {
    u64 s1v = rng_s[0], s0v = rng_s[1];
    rng_s[0] = s0v;
    s1v ^= s1v << 23;
    rng_s[1] = s1v ^ s0v ^ (s1v >> 18) ^ (s0v >> 5);
    return rng_s[1] + s0v;
}
static inline double runit(void) { return (double)(r64() >> 11) * (1.0 / 9007199254740992.0); }

typedef struct { u32 fixed_mask, fixed_value, xor_mask, xor_value; } Cell;
typedef struct { u32 rx, cx, cy, de, da; } RowTerms;
typedef struct {
    u32 al[25], ar[25], el[25], er[25];
    u32 wl[25], wr[25];
} State;

static Cell cell_a[25], cell_e[25];

static Cell parse_cell(const char *s) {
    Cell c = {0, 0, 0, 0};
    for (int b = 0; b < 32; ++b) {
        char chv = s[31 - b];
        u32 bit = 1u << b;
        if (chv == 'u') { c.fixed_mask |= bit; c.fixed_value |= bit; c.xor_mask |= bit; c.xor_value |= bit; }
        else if (chv == 'n') { c.fixed_mask |= bit; c.xor_mask |= bit; c.xor_value |= bit; }
        else if (chv == '1') { c.fixed_mask |= bit; c.fixed_value |= bit; c.xor_mask |= bit; }
        else if (chv == '0') { c.fixed_mask |= bit; c.xor_mask |= bit; }
        else if (chv == 'x') { c.xor_mask |= bit; c.xor_value |= bit; }
        else if (chv == '-' || chv == '=') { c.xor_mask |= bit; }
        /* '?' leaves fixed_mask and xor_mask bit 0 (completely unconstrained) */
    }
    return c;
}

static inline int cell_holds(Cell c, u32 x, u32 y) {
    if ((((x ^ y) ^ c.xor_value) & c.xor_mask) != 0) return 0;
    if ((x & c.fixed_mask) != c.fixed_value) return 0;
    return 1;
}

static int addition_can_realize(Cell c, u32 d) {
    unsigned carries = 1;
    for (int bit = 0; bit < 32; ++bit) {
        unsigned next = 0, db = (d >> bit) & 1u;
        for (unsigned carry = 0; carry <= 1; ++carry) {
            if (!(carries & (1u << carry))) continue;
            for (unsigned xb = 0; xb <= 1; ++xb) {
                if (((c.fixed_mask >> bit) & 1u) && xb != ((c.fixed_value >> bit) & 1u)) continue;
                if (((c.xor_mask >> bit) & 1u) && (db ^ carry) != ((c.xor_value >> bit) & 1u)) continue;
                next |= 1u << maj3(xb, db, carry);
            }
        }
        carries = next;
        if (!carries) return 0;
    }
    return 1;
}

static RowTerms row_terms(const State *st, int r) {
    RowTerms t;
    u32 rxL = st->el[r-4] + S1(st->el[r-1]) + ch(st->el[r-1], st->el[r-2], st->el[r-3]) + K[r] + st->al[r-4];
    u32 rxR = st->er[r-4] + S1(st->er[r-1]) + ch(st->er[r-1], st->er[r-2], st->er[r-3]) + K[r] + st->ar[r-4];
    u32 t2L = S0(st->al[r-1]) + maj(st->al[r-1], st->al[r-2], st->al[r-3]);
    u32 t2R = S0(st->ar[r-1]) + maj(st->ar[r-1], st->ar[r-2], st->ar[r-3]);
    t.rx = rxL;
    t.cx = t2L - st->al[r-4];
    t.cy = t2R - st->ar[r-4];
    t.de = rxR - rxL;
    t.da = (rxR + t.cy) - (rxL + t.cx);
    return t;
}

static void dp_table(const RowTerms *c, int r, double f[33][8]) {
    Cell ce = cell_e[r], ca = cell_a[r];
    for (int s = 0; s < 8; ++s) f[32][s] = 1.0;
    for (int i = 31; i >= 0; --i) {
        unsigned de = (c->de >> i) & 1u, cx = (c->cx >> i) & 1u, da = (c->da >> i) & 1u;
        for (int s = 0; s < 8; ++s) {
            unsigned cee = s & 1u, cxa = (s >> 1) & 1u, cya = (s >> 2) & 1u;
            if (((ce.xor_mask >> i) & 1u) && (de ^ cee) != ((ce.xor_value >> i) & 1u)) { f[i][s] = 0.0; continue; }
            double tot = 0.0;
            for (unsigned xb = 0; xb <= 1; ++xb) {
                if (((ce.fixed_mask >> i) & 1u) && xb != ((ce.fixed_value >> i) & 1u)) continue;
                unsigned xa = xb ^ cx ^ cxa;
                if (((ca.fixed_mask >> i) & 1u) && xa != ((ca.fixed_value >> i) & 1u)) continue;
                if (((ca.xor_mask >> i) & 1u) && (da ^ cya) != ((ca.xor_value >> i) & 1u)) continue;
                unsigned ns = maj3(xb, de, cee) | (maj3(xb, cx, cxa) << 1) | (maj3(xa, da, cya) << 2);
                tot += f[i+1][ns];
            }
            f[i][s] = tot;
        }
    }
}

static u32 dp_sample(const RowTerms *c, int r, double f[33][8]) {
    Cell ce = cell_e[r], ca = cell_a[r];
    u32 x = 0; unsigned s = 0;
    for (int i = 0; i < 32; ++i) {
        unsigned de = (c->de >> i) & 1u, cx = (c->cx >> i) & 1u, da = (c->da >> i) & 1u;
        unsigned cee = s & 1u, cxa = (s >> 1) & 1u, cya = (s >> 2) & 1u;
        double w[2] = {0.0, 0.0}; unsigned ns_of[2] = {0, 0};
        for (unsigned xb = 0; xb <= 1; ++xb) {
            if (((ce.fixed_mask >> i) & 1u) && xb != ((ce.fixed_value >> i) & 1u)) continue;
            unsigned xa = xb ^ cx ^ cxa;
            if (((ca.fixed_mask >> i) & 1u) && xa != ((ca.fixed_value >> i) & 1u)) continue;
            if (((ce.xor_mask >> i) & 1u) && (de ^ cee) != ((ce.xor_value >> i) & 1u)) continue;
            if (((ca.xor_mask >> i) & 1u) && (da ^ cya) != ((ca.xor_value >> i) & 1u)) continue;
            ns_of[xb] = maj3(xb, de, cee) | (maj3(xb, cx, cxa) << 1) | (maj3(xa, da, cya) << 2);
            w[xb] = f[i+1][ns_of[xb]];
        }
        unsigned pick = (w[1] > 0.0 && runit() * (w[0] + w[1]) >= w[0]) ? 1u : 0u;
        if (w[pick] <= 0.0) pick ^= 1u;
        x |= pick << i;
        s = ns_of[pick];
    }
    return x;
}

static int test_free_run(const State *st) {
    u32 wl[40], wr[40];
    memcpy(wl, st->wl, 25 * sizeof(u32));
    memcpy(wr, st->wr, 25 * sizeof(u32));
    for (int r = 25; r < 40; ++r) {
        wl[r] = s1(wl[r-2]) + wl[r-7] + s0(wl[r-15]) + wl[r-16];
        wr[r] = s1(wr[r-2]) + wr[r-7] + s0(wr[r-15]) + wr[r-16];
    }
    u32 al[8] = {st->al[24], st->al[23], st->al[22], st->al[21], st->el[24], st->el[23], st->el[22], st->el[21]};
    u32 ar[8] = {st->ar[24], st->ar[23], st->ar[22], st->ar[21], st->er[24], st->er[23], st->er[22], st->er[21]};
    for (int r = 25; r < 40; ++r) {
        u32 tl1 = al[7] + S1(al[4]) + ch(al[4], al[5], al[6]) + K[r] + wl[r];
        u32 tl2 = S0(al[0]) + maj(al[0], al[1], al[2]);
        u32 tr1 = ar[7] + S1(ar[4]) + ch(ar[4], ar[5], ar[6]) + K[r] + wr[r];
        u32 tr2 = S0(ar[0]) + maj(ar[0], ar[1], ar[2]);
        u32 nl[8] = {tl1 + tl2, al[0], al[1], al[2], al[3] + tl1, al[4], al[5], al[6]};
        u32 nr[8] = {tr1 + tr2, ar[0], ar[1], ar[2], ar[3] + tr1, ar[4], ar[5], ar[6]};
        memcpy(al, nl, sizeof(al)); memcpy(ar, nr, sizeof(ar));
    }
    u32 diff = 0;
    for (int i = 0; i < 8; ++i) diff |= al[i] ^ ar[i];
    return diff == 0;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (strcmp(argv[1], "--selftest-cell") == 0) {
        Cell c_wild = parse_cell("?-------------------------------");
        Cell c_eq   = parse_cell("--------------------------------");
        Cell c_k29  = parse_cell("??x-----------------------------");
        if (!cell_holds(c_wild, 0x80000000u, 0u)) return 10;
        if (!cell_holds(c_wild, 0u, 0u)) return 11;
        if (cell_holds(c_wild, 1u, 0u)) return 12;
        if (!addition_can_realize(c_wild, 0x80000000u)) return 13;
        if (cell_holds(c_eq, 0x80000000u, 0u)) return 14;
        if (addition_can_realize(c_eq, 0x80000000u)) return 15;
        if (!cell_holds(c_k29, 0u, 0x20000000u)) return 16;          /* carry-free n_29 */
        if (!cell_holds(c_k29, 0x20000000u, 0x40000000u)) return 17; /* carried across bit 30 */
        if (cell_holds(c_k29, 0u, 0u)) return 18;                    /* bit 29 must differ */
        if (!addition_can_realize(c_k29, (u32)(-(1u << 29)))) return 19;
        printf("CELL_SELFTEST_OK\n");
        return 0;
    }
    init_s1_inv_rows();
    FILE *fp = fopen(argv[1], "r");
    if (!fp) return 2;
    State base; memset(&base, 0, sizeof(base));
    int gauge_mode = 0;
    u32 c21 = 0, c26 = 0, w23_pin = 0;
    char line[256];
    while (fgets(line, sizeof(line), fp)) {
        int r; u32 v1, v2, v3; char pat[64];
        if (sscanf(line, "gauge %x %x %x", &v1, &v2, &v3) == 3) {
            gauge_mode = 1; c21 = v1; c26 = v2; w23_pin = v3;
        }
        else if (sscanf(line, "w %d %x %x", &r, &v1, &v2) == 3) { base.wl[r] = v1; base.wr[r] = v2; }
        else if (sscanf(line, "a %d %x %x", &r, &v1, &v2) == 3) { base.al[r] = v1; base.ar[r] = v2; }
        else if (sscanf(line, "e %d %x %x", &r, &v1, &v2) == 3) { base.el[r] = v1; base.er[r] = v2; }
        else if (sscanf(line, "ca %d %32s", &r, pat) == 2) { cell_a[r] = parse_cell(pat); }
        else if (sscanf(line, "ce %d %32s", &r, pat) == 2) { cell_e[r] = parse_cell(pat); }
    }
    fclose(fp);
    if (argc >= 3) rng_s[0] ^= strtoull(argv[2], NULL, 0);

    enum { POOL_MAX = 4096 };
    State *cur = malloc(POOL_MAX * sizeof(State));
    State *nxt = malloc(POOL_MAX * sizeof(State));
    static double f[33][8];
    for (int round = 0; round < 50; ++round) {
        int ncur = 1; cur[0] = base;
        int ok = 1;
        if (gauge_mode) {
            // Exact (g20, g22, g24) gauge-locked finisher:
            //   r=20: sample loop-free g20=W[20] via 3-carry DP
            //   r=21: sample W[21] via 3-carry DP -> exact closed-form W[26]=s1_inv(c21-W[21]), W[24]=g24=s1_inv(W[26]-c26)
            //   r=22: sample loop-free g22=W[22] via 3-carry DP
            //   r=23: deterministic W[23]=w23_pin=s1_inv(c23) (exact core W[25], dW[27]==0 w.p. 1)
            //   r=24: deterministic W[24]=g24 (exact core W[28], dW[29..39]==0 w.p. 1) -> test_free_run!
            for (int r = 20; r <= 22; ++r) {
                int nnxt = 0;
                int draws = (r == 21) ? 32 : 256;
                for (int p = 0; p < ncur && nnxt < POOL_MAX; ++p) {
                    RowTerms c = row_terms(&cur[p], r);
                    dp_table(&c, r, f);
                    if (f[0][0] <= 0.0) continue;
                    for (int d = 0; d < draws && nnxt < POOL_MAX; ++d) {
                        u32 xe = dp_sample(&c, r, f);
                        State cand = cur[p];
                        cand.el[r] = xe; cand.er[r] = xe + c.de;
                        cand.al[r] = xe + c.cx; cand.ar[r] = cand.er[r] + c.cy;
                        cand.wl[r] = cand.wr[r] = xe - c.rx;
                        if (!cell_holds(cell_a[r], cand.al[r], cand.ar[r]) || !cell_holds(cell_e[r], cand.el[r], cand.er[r])) continue;
                        if (r == 21) {
                            u32 w26 = s1_inv(c21 - cand.wl[21]);
                            cand.wl[24] = cand.wr[24] = s1_inv(w26 - c26);
                        }
                        if (r < 22) {
                            RowTerms cnext = row_terms(&cand, r + 1);
                            if (!addition_can_realize(cell_a[r+1], cnext.da) || !addition_can_realize(cell_e[r+1], cnext.de)) continue;
                        } else {
                            // r == 22 done: evaluate deterministic W[23]=w23_pin and W[24]=g24 immediately!
                            RowTerms c23t = row_terms(&cand, 23);
                            u32 xe23 = c23t.rx + w23_pin;
                            cand.el[23] = xe23; cand.er[23] = xe23 + c23t.de;
                            cand.al[23] = xe23 + c23t.cx; cand.ar[23] = cand.er[23] + c23t.cy;
                            cand.wl[23] = cand.wr[23] = w23_pin;
                            if (!cell_holds(cell_a[23], cand.al[23], cand.ar[23]) || !cell_holds(cell_e[23], cand.el[23], cand.er[23])) continue;
                            RowTerms c24t = row_terms(&cand, 24);
                            u32 xe24 = c24t.rx + cand.wl[24];
                            cand.el[24] = xe24; cand.er[24] = xe24 + c24t.de;
                            cand.al[24] = xe24 + c24t.cx; cand.ar[24] = cand.er[24] + c24t.cy;
                            if (!cell_holds(cell_a[24], cand.al[24], cand.ar[24]) || !cell_holds(cell_e[24], cand.el[24], cand.er[24])) continue;
                            if (test_free_run(&cand)) {
                                printf("HIT %08x %08x %08x %08x %08x\n", cand.wl[20], cand.wl[21], cand.wl[22], cand.wl[23], cand.wl[24]);
                                free(cur); free(nxt);
                                return 0;
                            }
                            continue;
                        }
                        nxt[nnxt++] = cand;
                        if (nnxt >= POOL_MAX) break;
                    }
                }
                if (r < 22) {
                    if (nnxt == 0) { ok = 0; break; }
                    State *tmp = cur; cur = nxt; nxt = tmp; ncur = nnxt;
                }
            }
            continue;
        }
        for (int r = 20; r <= 23; ++r) {
            int nnxt = 0;
            int draws = (r == 21) ? 4096 : 256;
            for (int p = 0; p < ncur && nnxt < POOL_MAX; ++p) {
                RowTerms c = row_terms(&cur[p], r);
                dp_table(&c, r, f);
                if (f[0][0] <= 0.0) continue;
                for (int d = 0; d < draws && nnxt < POOL_MAX; ++d) {
                    u32 xe = dp_sample(&c, r, f);
                    State cand = cur[p];
                    cand.el[r] = xe; cand.er[r] = xe + c.de;
                    cand.al[r] = xe + c.cx; cand.ar[r] = cand.er[r] + c.cy;
                    cand.wl[r] = cand.wr[r] = xe - c.rx;
                    if (!cell_holds(cell_a[r], cand.al[r], cand.ar[r]) || !cell_holds(cell_e[r], cand.el[r], cand.er[r])) continue;
                    RowTerms cnext = row_terms(&cand, r + 1);
                    if (!addition_can_realize(cell_a[r+1], cnext.da) || !addition_can_realize(cell_e[r+1], cnext.de)) continue;
                    nxt[nnxt++] = cand;
                    if (nnxt >= POOL_MAX) break;
                }
            }
            if (nnxt == 0) { ok = 0; break; }
            State *tmp = cur; cur = nxt; nxt = tmp; ncur = nnxt;
        }
        if (!ok) continue;
        // Row 24 + free run 25..39!
        for (int p = 0; p < ncur; ++p) {
            RowTerms c = row_terms(&cur[p], 24);
            dp_table(&c, 24, f);
            if (f[0][0] <= 0.0) continue;
            for (int d = 0; d < 64; ++d) {
                u32 xe = dp_sample(&c, 24, f);
                State cand = cur[p];
                cand.el[24] = xe; cand.er[24] = xe + c.de;
                cand.al[24] = xe + c.cx; cand.ar[24] = cand.er[24] + c.cy;
                cand.wl[24] = cand.wr[24] = xe - c.rx;
                if (!cell_holds(cell_a[24], cand.al[24], cand.ar[24]) || !cell_holds(cell_e[24], cand.el[24], cand.er[24])) continue;
                if (test_free_run(&cand)) {
                    printf("HIT %08x %08x %08x %08x %08x\n", cand.wl[20], cand.wl[21], cand.wl[22], cand.wl[23], cand.wl[24]);
                    free(cur); free(nxt);
                    return 0;
                }
            }
        }
    }
    free(cur); free(nxt);
    return 1;
}
"""


def _gc_offsets(k: int, offs: list[tuple[int, str]]) -> str:
    chars = ["-"] * 32
    for off, ch_c in offs:
        chars[31 - ((k + off) % 32)] = ch_c
    return "".join(chars)


def r1_tail_pins_20_24(k: int) -> tuple[dict[int, str], dict[int, str]]:
    """Shared rotation-covariant Stage-2 (r=20..24) GC patterns for `exactR1(k)` + `lock_ew25`.

    Leaves `ce 24 = "?" * (32 - k) + "-" * k` so `sfs_finish.c`'s `xor_mask` accepts both
    carry-free `n_k` and multi-bit `E[24]` carry sheets across bits `k..31` (`dE[24] == -2^k`).
    """
    msb_ch = "x" if k == 31 else "n"
    z = "-" * 32
    pin_a = {20: _gc_offsets(k, [(0, msb_ch)]), 21: z, 22: z, 23: z, 24: z}
    pin_e = {
        20: z,
        21: _gc_offsets(k, [(-25, "u"), (-13, "u"), (-12, "u")]),
        22: z,
        23: z,
        24: "?" * (32 - k) + "-" * k,
    }
    return pin_a, pin_e


def finish_sfs_from_head(head_result_json: Path, pin_a_20_24: dict[int, str],
                         pin_e_20_24: dict[int, str], out_dir: Path,
                         gauge_locked: bool = True) -> dict | None:
    """Take a SATISFIABLE pairspec 20-round head result.json and produce a verified 40R SFS collision!

    When `gauge_locked=True` (default for `r40-003`), locks `W[23]=s1_inv(c23)` and uses the
    exact closed-form `W[21] -> (W[26], g24=W[24])` bijection so `W[25], W[28]` and the entire
    11-round quiet tail `dW[27]=dW[29..39]=0` hold with probability 1 across every trial.
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    bin_p = out_dir / "sfs_finish"
    src_p = out_dir / "sfs_finish.c"
    src_p.write_text(SFS_FINISH_C)
    subprocess.run(["gcc", "-O3", "-o", str(bin_p), str(src_p)], check=True)

    res = json.loads(head_result_json.read_text())
    rep = res["replay"]
    cv_head = [int(x, 16) for x in rep["cv"]["L"]]
    assert rep["cv"]["L"] == rep["cv"]["R"], "Head CV must be shared!"
    L16_h = [int(x, 16) for x in rep["W"]["L"][:16]]
    R16_h = [int(x, 16) for x in rep["W"]["R"][:16]]
    _, _, A_L, E_L = sha256_40(cv_head, L16_h)
    _, _, A_R, E_R = sha256_40(cv_head, R16_h)
    wL = expand40(L16_h)
    wR = expand40(R16_h)
    assert all(A_L[r + 4] == A_R[r + 4] and E_L[r + 4] == E_R[r + 4] for r in range(5, 9)), "S_8 not equal!"

    spec_lines = []
    if gauge_locked:
        c21, _c23, c26, w23_pin = r40_003_gauge_constants(wL)
        spec_lines.append(f"gauge {c21:08x} {c26:08x} {w23_pin:08x}")
    for r in range(9, 20):
        spec_lines.append(f"w {r} {wL[r]:08x} {wR[r]:08x}")
    for r in range(16, 20):
        spec_lines.append(f"a {r} {A_L[r+4]:08x} {A_R[r+4]:08x}")
        spec_lines.append(f"e {r} {E_L[r+4]:08x} {E_R[r+4]:08x}")
    for r in range(20, 25):
        spec_lines.append(f"ca {r} {pin_a_20_24[r].replace('=', '-')}")
        spec_lines.append(f"ce {r} {pin_e_20_24[r].replace('=', '-')}")
    sp = out_dir / "finish.spec"
    sp.write_text("\n".join(spec_lines) + "\n")

    t0 = time.monotonic()
    p = subprocess.run([str(bin_p), str(sp), "12345"], capture_output=True, text=True, check=False)
    if p.returncode != 0 or not p.stdout.startswith("HIT "):
        return None
    w20_24 = [int(x, 16) for x in p.stdout.strip().split()[1:6]]

    # Back-solve W[8..0] for both lanes independently and assert W_L[0..8] == W_R[0..8]!
    wLf = list(wL[:20]) + w20_24
    wRf = list(wR[:20]) + w20_24
    for w in (wLf, wRf):
        for t in range(8, -1, -1):
            w[t] = (w[t + 16] - s1(w[t + 14]) - w[t + 9] - s0(w[t + 1])) & M32
    assert wLf[:9] == wRf[:9], "W[0..8] bijection check failed!"
    M_L, M_R = wLf[:16], wRf[:16]
    assert M_L != M_R

    # Rewind shared S_8 backwards through rounds 8..0 using new common W[0..8] to get shared IV'!
    A8_map = {r: A_L[r + 4] for r in range(5, 9)}
    E8_map = {r: E_L[r + 4] for r in range(5, 9)}
    iv_shared = rewind_to_cv(A8_map, E8_map, M_L, from_step=8)

    # INDEPENDENT 40-ROUND PURE-PYTHON VERIFICATION!
    out_L, st_L, _, _ = sha256_40(iv_shared, M_L)
    out_R, st_R, _, _ = sha256_40(iv_shared, M_R)
    assert out_L == out_R and st_L == st_R, "40-round SFS collision verification FAILED!"
    return {
        "verified_40r_sfs_collision": True,
        "finish_sec": round(time.monotonic() - t0, 3),
        "IV_shared": [f"{x:08x}" for x in iv_shared],
        "M_L": [f"{x:08x}" for x in M_L],
        "M_R": [f"{x:08x}" for x in M_R],
        "output_40r": [f"{x:08x}" for x in out_L],
    }


def run_selftest() -> int:
    """Verify exact W[21] <-> (W[26], g24=W[24]) bijection + C compiler + W[23] pinning on W503 & W506."""
    import tempfile
    rng = random.Random(20261214)
    sched_dir = Path(__file__).resolve().parent.parent / "schedules"
    for fname in ("r40_003_W503.json", "r40_003_W506.json"):
        d = json.loads((sched_dir / fname).read_text())
        wL0 = expand40([int(x, 16) for x in d["left16"]])
        wR0 = expand40([int(x, 16) for x in d["right16"]])
        c21, _c23, c26, w23_pin = r40_003_gauge_constants(wL0)
        assert w23_pin == wL0[23] == wR0[23]
        for _ in range(50):
            g20 = rng.getrandbits(32)
            w21 = rng.getrandbits(32)
            g22 = rng.getrandbits(32)
            w26_exp, g24 = w21_to_g24(w21, c21, c26)
            wLf = list(wL0[:20]) + [g20, w21, g22, w23_pin, g24]
            wRf = list(wR0[:20]) + [g20, w21, g22, w23_pin, g24]
            for w in (wLf, wRf):
                for t in range(8, -1, -1):
                    w[t] = (w[t + 16] - s1(w[t + 14]) - w[t + 9] - s0(w[t + 1])) & M32
            assert wLf[:9] == wRf[:9], "W[0..8] rewind mismatch!"
            eL = expand40(wLf[:16])
            eR = expand40(wRf[:16])
            assert eL[25] == wL0[25] and eR[25] == wR0[25], "W[25] lock failed!"
            assert eL[26] == eR[26] == w26_exp, "W[26] lock failed!"
            assert eL[27] == eR[27], "dW[27]==0 lock failed!"
            assert eL[28] == wL0[28] and eR[28] == wR0[28], "W[28] lock failed!"
            assert eL[29:40] == eR[29:40], "11-round quiet tail dW[29..39]==0 lock failed!"
    with tempfile.TemporaryDirectory() as td:
        src_p = Path(td) / "sfs_finish.c"
        bin_p = Path(td) / "sfs_finish"
        src_p.write_text(SFS_FINISH_C)
        subprocess.run(["gcc", "-O3", "-Wall", "-Wextra", "-o", str(bin_p), str(src_p)], check=True)
        chk = subprocess.run([str(bin_p), "--selftest-cell"], capture_output=True, text=True, check=True)
        assert "CELL_SELFTEST_OK" in chk.stdout, chk.stdout
    print("[PASS] sfs_finish_40r selftest: W[21]<->g24 exact bijection on W503/W506 (100x) + C gauge engine & '?' xor_mask OK.")
    return 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="40-step SHA-256 SFS gauge-locked finisher")
    ap.add_argument("cmd", nargs="?", default="status", choices=["status", "selftest"])
    args = ap.parse_args()
    if args.cmd == "selftest":
        sys.exit(run_selftest())
    print("sfs_finish_40r helper loaded OK (run with `selftest` to verify gauge bijection & C compile).")
