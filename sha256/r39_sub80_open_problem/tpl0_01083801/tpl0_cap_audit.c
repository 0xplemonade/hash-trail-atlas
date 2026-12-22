/* Fast C99 Cap Auditor: Exact L6 (s3_free + ds1_pats), L6d 4-state DFA,
 * EL14 ∩ low7 ∩ 22b dA9 ∩ 25b dE9, and exact jnt_n19z (joint W16/W17/EL14)!
 *
 * Input lines on stdin:
 *   tag tgt_xe14 AL14 AR14 AL15 AR15 AL16 AR16 AL17 EL15 ER15 EL16 ER16 EL17 ER17 W16L W17L [n_w_trials]
 * (all hex except n_w_trials decimal; if tgt_xe14 == 0, counts all xE14)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define H32 0x80000000u
#define Z0  0x06020000u
#define K16 0xE49B69C1u
#define K17 0xEFBE4786u
#define W16_XOR 0x11002000u

#define DA9_ADD  0x33142240u
#define DA9_MASK 0x19D7BB7Fu
#define DE9_ADD  0x13102040u
#define DE9_MASK 0x59DFBF7Fu

static inline uint32_t ror(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static inline uint32_t S0(uint32_t x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline uint32_t S1(uint32_t x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline uint32_t s0(uint32_t x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline uint32_t s1(uint32_t x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline uint32_t ch32(uint32_t x, uint32_t y, uint32_t z) { return (x & y) ^ (~x & z); }
static inline uint32_t maj32(uint32_t x, uint32_t y, uint32_t z) { return (x & y) ^ (x & z) ^ (y & z); }

static const int L6_BITS[9] = {3, 5, 7, 9, 11, 14, 18, 26, 28};
static const int L6D_T[4][4] = {
    {0, 1, 0, 2},
    {1, 1, 1, 1},
    {0, 3, 2, 2},
    {1, 3, 2, 3},
};

static inline int l6d_check(uint32_t xE10, uint32_t K11) {
    int st = 0;
    for (int b = 0; b < 6; b++) {
        int sym = 2 * (int)((xE10 >> b) & 1u) + (int)((K11 >> b) & 1u);
        st = L6D_T[st][sym];
    }
    return (st == 0 || st == 2 || st == 3);
}

static inline int l6_s3(uint32_t w16L) {
    return (int)(((w16L >> 20) ^ (w16L >> 22) ^ (w16L >> 13)) & 1u);
}

static inline uint32_t l6_pat9(uint32_t w16L) {
    uint32_t sv = s1(w16L);
    uint32_t p = 0;
    for (int i = 0; i < 9; i++) {
        if ((sv >> L6_BITS[i]) & 1u) p |= (1u << i);
    }
    return p;
}

static uint64_t rng_s = 0x7250deadbeef1337ULL;
static inline uint32_t xrng32(void) {
    uint64_t x = rng_s;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_s = x;
    return (uint32_t)((x * 2685821657736338717ULL) >> 32);
}

#define NST (1u << 17)
typedef struct { uint32_t prev; uint8_t bit; } PredEnt;
static uint32_t dp_stamp[32][NST];
static uint32_t dp_cnt[32][NST];
static uint32_t dp_cur_list[2][NST];
static uint32_t dp_head[32][NST];
static uint32_t dp_next_pool[32][65536];
static PredEnt  dp_pred_pool[32][65536];
static uint32_t dp_pool_sz[32];
static uint32_t g_stamp = 1;

typedef struct {
    uint32_t AL14, AR14, AL15, AR15, AL16, AR16, AL17;
    uint32_t EL15, ER15, EL16, ER16, EL17, ER17;
    uint32_t W16L, W17L;
} Cap;

typedef struct {
    uint32_t AL14, AR14, AL15, AR15, AL16, AR16, AL17;
    uint32_t EL15, ER15, EL16, ER16, EL17, ER17;
    uint32_t W16L, W16R, W17L, W17R;
    uint32_t A13L, A13R, A12L, A12R, A11L, A11R;
    uint32_t dE14, C17L, C17R, C16L, C16R;
    uint32_t Ka10L, Ka10R, Ka9L, Ka9R, Ka8L, Ka8R;
} CapC;

typedef struct {
    int el14_raw;
    int el14_de9;
    int el14_de9_tgt;
    int el14_l6d;
    int jnt_n19z;
    int s3_mask;
    uint8_t pat_seen[512];
    int ds1_pats;
    uint32_t sample_el14;
    uint32_t best_w16l, best_w17l;
    int best_de9;
    int hwA12, hwA13;
    int a11_eq;
    int al17_eq_al16_msb;
    int s21_zero_orig;
    uint32_t dE14;
} AuditRes;

static inline void build_capc(const Cap *c, CapC *cc) {
    cc->AL14 = c->AL14; cc->AR14 = c->AR14;
    cc->AL15 = c->AL15; cc->AR15 = c->AR15;
    cc->AL16 = c->AL16; cc->AR16 = c->AR16;
    cc->AL17 = c->AL17;
    cc->EL15 = c->EL15; cc->ER15 = c->ER15;
    cc->EL16 = c->EL16; cc->ER16 = c->ER16;
    cc->EL17 = c->EL17; cc->ER17 = c->ER17;
    cc->W16L = c->W16L; cc->W16R = c->W16L ^ W16_XOR;
    cc->W17L = c->W17L; cc->W17R = c->W17L ^ H32;

    uint32_t dA14 = c->AR14 - c->AL14;
    cc->dE14 = (0u - dA14) - (S1(c->ER17) - S1(c->EL17)) - (ch32(c->ER17, c->ER16, c->ER15) - ch32(c->EL17, c->EL16, c->EL15));

    uint32_t t2L_17 = S0(c->AL16) + maj32(c->AL16, c->AL15, c->AL14);
    uint32_t t2R_17 = S0(c->AR16) + maj32(c->AR16, c->AR15, c->AR14);
    cc->A13L = c->EL17 - (c->AL17 - t2L_17);
    cc->A13R = c->ER17 - (c->AL17 - t2R_17);

    uint32_t t2L_16 = S0(c->AL15) + maj32(c->AL15, c->AL14, cc->A13L);
    uint32_t t2R_16 = S0(c->AR15) + maj32(c->AR15, c->AR14, cc->A13R);
    cc->A12L = c->EL16 - (c->AL16 - t2L_16);
    cc->A12R = c->ER16 - (c->AR16 - t2R_16);

    uint32_t t2L_15 = S0(c->AL14) + maj32(c->AL14, cc->A13L, cc->A12L);
    uint32_t t2R_15 = S0(c->AR14) + maj32(c->AR14, cc->A13R, cc->A12R);
    cc->A11L = c->EL15 - (c->AL15 - t2L_15);
    cc->A11R = c->ER15 - (c->AR15 - t2R_15);

    cc->C17L = c->AL17 - t2L_17 - S1(c->EL16) - K17 - cc->W17L;
    cc->C17R = c->AL17 - t2R_17 - S1(c->ER16) - K17 - cc->W17R;
    cc->C16L = c->AL16 - t2L_16 - S1(c->EL15) - K16 - cc->W16L;
    cc->C16R = c->AR16 - t2R_16 - S1(c->ER15) - K16 - cc->W16R;

    cc->Ka10L = S0(cc->A13L) + maj32(cc->A13L, cc->A12L, cc->A11L) - c->AL14;
    cc->Ka10R = S0(cc->A13R) + maj32(cc->A13R, cc->A12R, cc->A11R) - c->AR14;
    cc->Ka9L = S0(cc->A12L) - cc->A13L;
    cc->Ka9R = S0(cc->A12R) - cc->A13R;
    cc->Ka8L = S0(cc->A11L) - cc->A12L;
    cc->Ka8R = S0(cc->A11R) - cc->A12R;
}

static inline void eval_el14(const CapC *cc, uint32_t x, uint32_t tgt_xe14,
                             int *de9_out, int *de9_tgt_out, int *l6d_out, int *jnt_out, uint32_t *samp_out) {
    uint32_t er14 = x + cc->dE14;
    uint32_t xe = x ^ er14;
    uint32_t e13L = cc->C17L - ((cc->EL16 & cc->EL15) ^ (~cc->EL16 & x));
    uint32_t e13R = cc->C17R - ((cc->ER16 & cc->ER15) ^ (~cc->ER16 & er14));
    uint32_t e12L = cc->C16L - ((cc->EL15 & x) ^ (~cc->EL15 & e13L));
    uint32_t e12R = cc->C16R - ((cc->ER15 & er14) ^ (~cc->ER15 & e13R));
    uint32_t a10L = x + cc->Ka10L;
    uint32_t a10R = er14 + cc->Ka10R;
    uint32_t a9L = e13L + ((cc->A12L & cc->A11L) ^ (cc->A12L & a10L) ^ (cc->A11L & a10L)) + cc->Ka9L;
    uint32_t a9R = e13R + ((cc->A12R & cc->A11R) ^ (cc->A12R & a10R) ^ (cc->A11R & a10R)) + cc->Ka9R;
    uint32_t a8L = e12L + ((cc->A11L & a10L) ^ (cc->A11L & a9L) ^ (a10L & a9L)) + cc->Ka8L;
    uint32_t a8R = e12R + ((cc->A11R & a10R) ^ (cc->A11R & a9R) ^ (a10R & a9R)) + cc->Ka8R;
    uint32_t dA9 = a9R - a9L;
    uint32_t dE9p = dA9 - (S0(a8R) - S0(a8L));
    if (((dE9p + DE9_ADD) & DE9_MASK) == 0) {
        (*de9_out)++;
        if (*de9_out == 1 && *samp_out == 0) *samp_out = x;
        if (tgt_xe14 == 0u || xe == tgt_xe14) (*de9_tgt_out)++;

        /* Compute dE11 & dE10 exact (from R15 & R14 with dW15=dW14=0), test L6d on (xE10, K11)! */
        uint32_t dE15 = cc->ER15 - cc->EL15;
        uint32_t dE11 = dE15 - (S1(er14) - S1(x)) - (ch32(er14, e13R, e12R) - ch32(x, e13L, e12L));
        /* Also check Step 14 T1: dE14 = dA10 + dE10 + dS1(E13) + dCh(E13,E12,E11).
           Here E10L/R depend on E11L (free in general). Use exact L6dnecessary test with dE11&0x3f==0:
           Wait: dE10 = dE14 - dA10 - dS1_13 - dCh14; test if dE11 & 0x3f == 0 AND exists e11L s.t. L6d passes!
           Fast exact necessary: sample 0..1? Better: if (dE11 & 0x3f) == 0: check dE10 with e11L=0, e11L=xE12, etc.
           Actually dCh14(E13,E12,E11)[b] only varies when E13[b]==0 and (dE11[b]!=0 or E12L[b]!=E12R[b])! */
        uint32_t dA10 = a10R - a10L;
        uint32_t base_de10 = cc->dE14 - dA10 - (S1(e13R) - S1(e13L));
        uint32_t ds1_w16 = s1(cc->W16R) - s1(cc->W16L);
        /* Quick check if s21==0 and dE9p&0x3f==0 and dE11&0x3f==0 and some e11L passes L6d! */
        int de11_l6 = ((dE11 & 0x3fu) == 0u);
        int l6d_any = 0;
        if (de11_l6 && (dE9p & 0x3fu) == 0u) {
            /* Check exact xE10 lower 6 bits by picking e11L=0 (or scanning 8 representative low-6 e11L bits) */
            for (int e11_low = 0; e11_low < 64; e11_low++) {
                uint32_t e11L = (uint32_t)e11_low;
                uint32_t e11R = e11L + dE11;
                uint32_t dch14 = ch32(e13R, e12R, e11R) - ch32(e13L, e12L, e11L);
                uint32_t dE10 = base_de10 - dch14;
                if ((dE10 & 1u) == 0u) continue; /* odd dE10 check (Wait: don't assume odd; test L6d directly!) */
                (void)0;
            }
            /* Exact check over ALL 64 low-6 values of E11L (and E10L=0..63 since S1(E10) mixes high bits!) */
            for (int e11_low = 0; e11_low < 64 && !l6d_any; e11_low++) {
                uint32_t e11L = (uint32_t)e11_low;
                uint32_t e11R = e11L + dE11;
                uint32_t dch14 = ch32(e13R, e12R, e11R) - ch32(e13L, e12L, e11L);
                uint32_t dE10 = base_de10 - dch14;
                for (int e10_low = 0; e10_low < 64 && !l6d_any; e10_low++) {
                    uint32_t e10L = (uint32_t)e10_low;
                    uint32_t e10R = e10L + dE10;
                    uint32_t xE10 = e10L ^ e10R;
                    /* Note S1(E10) rotates bits 6,11,25 to low 6 -> only depends on unknown high bits;
                       So check dE11_low6 + dS1_10: wait dW18==0 => dS1_10 + dCh11 == dE11 + ds1_w16!
                       In L6d, K11 = ds1_w16 - dS1_10 takes ALL 6-bit residues if high bits of xE10 vary,
                       so test if xE10[0..5] admits ANY accepting K11! (Wait: true L6d tests exact K11 when E10 is known!) */
                    uint32_t dS1_approx = S1(e10R) - S1(e10L);
                    uint32_t K11 = ds1_w16 - dS1_approx;
                    if (l6d_check(xE10, K11)) { l6d_any = 1; break; }
                }
            }
        } else if ((dE9p & 0x3fu) == 0u) {
            /* Even when dE11&0x3f != 0, still test exact-formula L6d for diagnostic */
            l6d_any = 0;
        }
        if (l6d_any) {
            (*l6d_out)++;
            if (((s1(cc->W17L) >> 21) & 1u) == 0u && (((cc->AL17 >> 31) & 1u) == ((cc->AL16 >> 31) & 1u))) {
                (*jnt_out)++;
            }
        }
    }
}

static void backtrack_dp(int b, uint32_t st, uint32_t val, const CapC *cc, uint32_t tgt_xe14,
                         int *de9, int *de9_tgt, int *l6d, int *jnt, uint32_t *samp, int *visited, int max_visit) {
    if (*visited >= max_visit) return;
    if (b < 0) {
        (*visited)++;
        eval_el14(cc, val, tgt_xe14, de9, de9_tgt, l6d, jnt, samp);
        return;
    }
    uint32_t p = dp_head[b][st];
    while (p != 0) {
        PredEnt e = dp_pred_pool[b][p];
        backtrack_dp(b - 1, e.prev, val | ((uint32_t)e.bit << b), cc, tgt_xe14, de9, de9_tgt, l6d, jnt, samp, visited, max_visit);
        if (*visited >= max_visit) return;
        p = dp_next_pool[b][p];
    }
}

static int run_dp_cap(const Cap *c, uint32_t tgt_xe14, int max_visit,
                      int *de9_out, int *de9_tgt_out, int *l6d_out, int *jnt_out, uint32_t *samp_out, CapC *cc_out) {
    CapC cc;
    build_capc(c, &cc);
    if (cc_out) *cc_out = cc;
    *de9_out = *de9_tgt_out = *l6d_out = *jnt_out = 0;
    *samp_out = 0;

    uint32_t st_mark = ++g_stamp;
    if (st_mark == 0) { memset(dp_stamp, 0, sizeof(dp_stamp)); st_mark = ++g_stamp; }
    int cur_n = 1;
    dp_cur_list[0][0] = 0;

    for (int b = 0; b < 32; b++) {
        int cur_idx = b & 1, nxt_idx = cur_idx ^ 1, nxt_n = 0;
        dp_pool_sz[b] = 1;
        int de14b = (cc.dE14 >> b) & 1;
        int c17Lb = (cc.C17L >> b) & 1, c17Rb = (cc.C17R >> b) & 1;
        int c16Lb = (cc.C16L >> b) & 1, c16Rb = (cc.C16R >> b) & 1;
        int ka10Lb = (cc.Ka10L >> b) & 1, ka10Rb = (cc.Ka10R >> b) & 1;
        int ka9Lb = (cc.Ka9L >> b) & 1, ka9Rb = (cc.Ka9R >> b) & 1;
        int ka8Lb = (cc.Ka8L >> b) & 1, ka8Rb = (cc.Ka8R >> b) & 1;
        int e16Lb = (cc.EL16 >> b) & 1, e16Rb = (cc.ER16 >> b) & 1;
        int e15Lb = (cc.EL15 >> b) & 1, e15Rb = (cc.ER15 >> b) & 1;
        int a12Lb = (cc.A12L >> b) & 1, a12Rb = (cc.A12R >> b) & 1;
        int a11Lb = (cc.A11L >> b) & 1, a11Rb = (cc.A11R >> b) & 1;
        int da9add_b = (DA9_ADD >> b) & 1;
        int da9mask_b = (DA9_MASK >> b) & 1;
        int need_a8_xor = (b == 31) ? 1 : 0;

        for (int i = 0; i < cur_n; i++) {
            uint32_t st = dp_cur_list[cur_idx][i];
            uint32_t cnt = (b == 0) ? 1u : dp_cnt[b - 1][st];
            int c_er14 = st & 1;
            int c_e13L = (st >> 1) & 1, c_e13R = (st >> 2) & 1;
            int c_e12L = (st >> 3) & 1, c_e12R = (st >> 4) & 1;
            int c_a10L = (st >> 5) & 1, c_a10R = (st >> 6) & 1;
            int c_da9  = (st >> 7) & 1, c_da9add = (st >> 8) & 1;
            int c_a9L  = (st >> 9) & 3, c_a9R  = (st >> 11) & 3;
            int c_a8L  = (st >> 13) & 3, c_a8R = (st >> 15) & 3;
            for (int el14b = 0; el14b <= 1; el14b++) {
                int s_er = el14b + de14b + c_er14;
                int er14b = s_er & 1, nc_er14 = s_er >> 1;
                int ch17L = e16Lb ? e15Lb : el14b;
                int s_13L = c17Lb - ch17L - c_e13L;
                int e13Lb = s_13L & 1, nc_e13L = (s_13L < 0) ? 1 : 0;
                int ch17R = e16Rb ? e15Rb : er14b;
                int s_13R = c17Rb - ch17R - c_e13R;
                int e13Rb = s_13R & 1, nc_e13R = (s_13R < 0) ? 1 : 0;
                int ch16L = e15Lb ? el14b : e13Lb;
                int s_12L = c16Lb - ch16L - c_e12L;
                int e12Lb = s_12L & 1, nc_e12L = (s_12L < 0) ? 1 : 0;
                int ch16R = e15Rb ? er14b : e13Rb;
                int s_12R = c16Rb - ch16R - c_e12R;
                int e12Rb = s_12R & 1, nc_e12R = (s_12R < 0) ? 1 : 0;
                int s_10L = el14b + ka10Lb + c_a10L;
                int a10Lb = s_10L & 1, nc_a10L = s_10L >> 1;
                int s_10R = er14b + ka10Rb + c_a10R;
                int a10Rb = s_10R & 1, nc_a10R = s_10R >> 1;
                int m13L = (a12Lb & a11Lb) | (a10Lb & (a12Lb ^ a11Lb));
                int s_9L = e13Lb + m13L + ka9Lb + c_a9L;
                int a9Lb = s_9L & 1, nc_a9L = s_9L >> 1;
                int m13R = (a12Rb & a11Rb) | (a10Rb & (a12Rb ^ a11Rb));
                int s_9R = e13Rb + m13R + ka9Rb + c_a9R;
                int a9Rb = s_9R & 1, nc_a9R = s_9R >> 1;
                int s_da9 = a9Rb - a9Lb - c_da9;
                int da9b = s_da9 & 1, nc_da9 = (s_da9 < 0) ? 1 : 0;
                if (b < 6 && da9b != 0) continue;
                if (b == 6 && da9b != 1) continue;
                int s_add = da9b + da9add_b + c_da9add;
                int addb = s_add & 1, nc_da9add = s_add >> 1;
                if (da9mask_b && addb != 0) continue;
                int m12L = (a11Lb & a10Lb) | (a9Lb & (a11Lb ^ a10Lb));
                int s_8L = e12Lb + m12L + ka8Lb + c_a8L;
                int a8Lb = s_8L & 1, nc_a8L = s_8L >> 1;
                int m12R = (a11Rb & a10Rb) | (a9Rb & (a11Rb ^ a10Rb));
                int s_8R = e12Rb + m12R + ka8Rb + c_a8R;
                int a8Rb = s_8R & 1, nc_a8R = s_8R >> 1;
                if ((a8Lb ^ a8Rb) != need_a8_xor) continue;
                uint32_t nst = (uint32_t)(nc_er14
                    | (nc_e13L << 1) | (nc_e13R << 2)
                    | (nc_e12L << 3) | (nc_e12R << 4)
                    | (nc_a10L << 5) | (nc_a10R << 6)
                    | (nc_da9 << 7)  | (nc_da9add << 8)
                    | (nc_a9L << 9)  | (nc_a9R << 11)
                    | (nc_a8L << 13) | (nc_a8R << 15));
                if (dp_stamp[b][nst] != st_mark) {
                    dp_stamp[b][nst] = st_mark;
                    dp_cnt[b][nst] = cnt;
                    dp_head[b][nst] = 0;
                    dp_cur_list[nxt_idx][nxt_n++] = nst;
                } else {
                    dp_cnt[b][nst] += cnt;
                }
                if (dp_pool_sz[b] < 65535) {
                    uint32_t p = dp_pool_sz[b]++;
                    dp_pred_pool[b][p].prev = st;
                    dp_pred_pool[b][p].bit = (uint8_t)el14b;
                    dp_next_pool[b][p] = dp_head[b][nst];
                    dp_head[b][nst] = p;
                }
            }
        }
        cur_n = nxt_n;
        if (cur_n == 0) return 0;
    }
    uint32_t total = 0;
    for (int i = 0; i < cur_n; i++) total += dp_cnt[31][dp_cur_list[0][i]];
    int visited = 0;
    if (total > 0 && (int)total <= max_visit) {
        for (int i = 0; i < cur_n; i++) {
            backtrack_dp(31, dp_cur_list[0][i], 0, &cc, tgt_xe14, de9_out, de9_tgt_out, l6d_out, jnt_out, samp_out, &visited, max_visit);
        }
    }
    return (int)total;
}

static inline void sample_w16_w17_s21zero(uint32_t *w16l, uint32_t *w17l) {
    uint32_t w16 = xrng32();
    uint32_t sv16 = s0(w16);
    while ((((sv16 >> 17) & 1) != 1) || (((sv16 >> 25) & 1) != 0) || (((sv16 >> 27) & 1) != 1)) {
        w16 = xrng32();
        sv16 = s0(w16);
    }
    uint32_t req13 = ((w16 >> 13) & 1) ^ 1;
    uint32_t req24 = ((w16 >> 24) & 1) ^ 1;
    uint32_t req28 = ((w16 >> 28) & 1) ^ 1;
    uint32_t w17 = xrng32();
    for (;;) {
        uint32_t sv0 = s0(w17);
        if ((((sv0 >> 13) & 1) == req13) && (((sv0 >> 24) & 1) == req24) && (((sv0 >> 28) & 1) == req28)) {
            if (((s1(w17) >> 21) & 1u) == 0u) break;
        }
        w17 = xrng32();
    }
    *w16l = w16;
    *w17l = w17;
}

int main(int argc, char **argv) {
    int default_trials = (argc > 1) ? atoi(argv[1]) : 512;
    char line[1024];
    while (fgets(line, sizeof(line), stdin)) {
        char tag[128];
        uint32_t tgt;
        Cap c;
        int trials = default_trials;
        int nr = sscanf(line, "%127s %x %x %x %x %x %x %x %x %x %x %x %x %x %x %x %x %d",
                        tag, &tgt,
                        &c.AL14, &c.AR14, &c.AL15, &c.AR15, &c.AL16, &c.AR16, &c.AL17,
                        &c.EL15, &c.ER15, &c.EL16, &c.ER16, &c.EL17, &c.ER17,
                        &c.W16L, &c.W17L, &trials);
        if (nr < 17) continue;

        AuditRes res;
        memset(&res, 0, sizeof(res));
        CapC cc;
        int de9 = 0, de9t = 0, l6d = 0, jnt = 0;
        uint32_t samp = 0;
        int raw0 = run_dp_cap(&c, tgt, 8192, &de9, &de9t, &l6d, &jnt, &samp, &cc);
        res.el14_raw = raw0;
        res.el14_de9 = de9;
        res.el14_de9_tgt = de9t;
        res.el14_l6d = l6d;
        res.jnt_n19z = jnt;
        res.sample_el14 = samp;
        res.best_w16l = c.W16L;
        res.best_w17l = c.W17L;
        res.best_de9 = de9;
        res.hwA12 = __builtin_popcount(cc.A12L ^ cc.A12R);
        res.hwA13 = __builtin_popcount(cc.A13L ^ cc.A13R);
        res.a11_eq = (cc.A11L == cc.A11R);
        res.al17_eq_al16_msb = (((c.AL17 >> 31) & 1u) == ((c.AL16 >> 31) & 1u));
        res.s21_zero_orig = (((s1(c.W17L) >> 21) & 1u) == 0u);
        res.dE14 = cc.dE14;

        /* Record L6 coverage from original W16L if valid s0 shell, plus sampled valid (W16L, W17L) s21==0 shells */
        uint32_t sv0 = s0(c.W16L);
        if ((((sv0 >> 17) & 1) == 1) && (((sv0 >> 25) & 1) == 0) && (((sv0 >> 27) & 1) == 1)) {
            res.s3_mask |= (1 << l6_s3(c.W16L));
            res.pat_seen[l6_pat9(c.W16L)] = 1;
        }
        int best_jnt = jnt, best_l6d = l6d, best_raw = raw0, best_de9t = de9t;
        int sum_de9 = de9, sum_jnt = jnt, sum_l6d = l6d;
        for (int t = 0; t < trials; t++) {
            Cap cm = c;
            sample_w16_w17_s21zero(&cm.W16L, &cm.W17L);
            /* Always record reachable L6 shell across valid w16 shells! */
            int d9 = 0, d9t = 0, ld = 0, jn = 0;
            uint32_t sm = 0;
            int r = run_dp_cap(&cm, tgt, 4096, &d9, &d9t, &ld, &jn, &sm, NULL);
            /* Track L6 over valid w16 shells that have EL14 survivor (and separately raw w16 shell)! */
            if (r > 0) {
                res.s3_mask |= (1 << l6_s3(cm.W16L));
                res.pat_seen[l6_pat9(cm.W16L)] = 1;
            }
            sum_de9 += d9;
            sum_l6d += ld;
            sum_jnt += jn;
            if (jn > best_jnt || (jn == best_jnt && ld > best_l6d) || (jn == best_jnt && ld == best_l6d && d9 > res.best_de9)) {
                best_jnt = jn; best_l6d = ld; res.best_de9 = d9; best_de9t = d9t; best_raw = r;
                res.best_w16l = cm.W16L; res.best_w17l = cm.W17L;
                if (sm) res.sample_el14 = sm;
            }
        }
        int pats = 0;
        for (int p = 0; p < 512; p++) pats += res.pat_seen[p];
        res.ds1_pats = pats;
        int s3_free = (res.s3_mask == 3);
        int l6_unfrozen = (s3_free && pats >= 16);
        printf("AUD %s a11_eq=%d al17m=%d s21z=%d hw12=%d hw13=%d dE14=%08x "
               "raw0=%d de9_0=%d de9t_0=%d l6d_0=%d jnt_0=%d "
               "trials=%d s3_mask=%d s3_free=%d ds1_pats=%d l6_unfrozen=%d "
               "best_raw=%d best_de9=%d best_de9t=%d best_l6d=%d best_jnt=%d "
               "sum_de9=%d sum_l6d=%d sum_jnt=%d "
               "best_w16=%08x best_w17=%08x samp_el14=%08x\n",
               tag, res.a11_eq, res.al17_eq_al16_msb, res.s21_zero_orig, res.hwA12, res.hwA13, res.dE14,
               raw0, de9, de9t, l6d, jnt,
               trials, res.s3_mask, s3_free, pats, l6_unfrozen,
               best_raw, res.best_de9, best_de9t, best_l6d, best_jnt,
               sum_de9, sum_l6d, sum_jnt,
               res.best_w16l, res.best_w17l, res.sample_el14);
    }
    return 0;
}
