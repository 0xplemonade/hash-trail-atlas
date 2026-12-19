/* dp33_snake_scorer.c — Exact 32-bit DP33 6-Twin Snake Scorer for core_to_v82_dropin.py.
 * Mirrors pack_b31_v6.py::p2_dp33_py bit-identically and computes exact per-top2 (0..3) sums
 * across all candidate 6-Twin snakes in < 0.05s!
 * Credits: Dariia Porechna (@dariolina, Yukon ef0e26f8-c821-488c-9326-8eaf0b223028) & Lamb. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

typedef uint32_t u32;
typedef uint64_t u64;

static inline u64 p2_dp33(u32 a4, u32 a3, u32 c6, u32 e8, u32 e7, u32 fib, int c31) {
    int e6_want = (int)(((e7 >> 31) ^ (u32)c31) & 1u);
    u64 dp_next[4] = {1, 1, 1, 1};
    for (int b = 31; b >= 0; b--) {
        int ba4 = (int)((a4 >> b) & 1u), ba3 = (int)((a3 >> b) & 1u), bc6 = (int)((c6 >> b) & 1u);
        int be8 = (int)((e8 >> b) & 1u), be7 = (int)((e7 >> b) & 1u), bf = (int)((fib >> b) & 1u);
        int m0 = ba4 & ba3, m1 = ba4 | ba3;
        u64 dp_cur[4] = {0, 0, 0, 0};
        for (int ce = 0; ce < 2; ce++) {
            for (int br = 0; br < 2; br++) {
                u64 t = 0;
                for (int v = 0; v < 2; v++) {
                    int s6 = v + bc6 + ce;
                    if (b == 31 && (s6 & 1) != e6_want) continue;
                    int d = (v ? m1 : m0) - (be8 ? be7 : (s6 & 1)) - br;
                    if ((d & 1) == bf) {
                        t += dp_next[((s6 >> 1) << 1) | (d < 0 ? 1 : 0)];
                    }
                }
                dp_cur[(ce << 1) | br] = t;
            }
        }
        dp_next[0] = dp_cur[0]; dp_next[1] = dp_cur[1];
        dp_next[2] = dp_cur[2]; dp_next[3] = dp_cur[3];
    }
    return dp_next[0];
}

int main(void) {
    u32 a4, e8;
    int c31, n_items, n_cands;
    if (scanf("%u %u %d %d %d", &a4, &e8, &c31, &n_items, &n_cands) != 5) return 1;
    u32 *e7s = (u32 *)malloc((size_t)n_items * sizeof(u32));
    u32 *a3s = (u32 *)malloc((size_t)n_items * sizeof(u32));
    u32 *c6s = (u32 *)malloc((size_t)n_items * sizeof(u32));
    for (int i = 0; i < n_items; i++) {
        if (scanf("%u %u %u", &e7s[i], &a3s[i], &c6s[i]) != 3) return 2;
    }
    const u32 offs[6] = {0u, 0x00400000u, 0x00800000u, 0x00808000u, 0x00408000u, 0x00008000u};
    for (int ci = 0; ci < n_cands; ci++) {
        u32 t0;
        if (scanf("%u", &t0) != 1) return 3;
        u64 by_top2[4] = {0, 0, 0, 0};
        u64 per_tw[6] = {0, 0, 0, 0, 0, 0};
        for (int ti = 0; ti < 6; ti++) {
            u32 f30 = (t0 + offs[ti]) & 0x3fffffffu;
            u64 tw_tot = 0;
            for (int i = 0; i < n_items; i++) {
                u64 w0 = p2_dp33(a4, a3s[i], c6s[i], e8, e7s[i], f30, c31);
                u64 w1 = p2_dp33(a4, a3s[i], c6s[i], e8, e7s[i], f30 | 0x40000000u, c31);
                u64 w2 = p2_dp33(a4, a3s[i], c6s[i], e8, e7s[i], f30 | 0x80000000u, c31);
                u64 w3 = p2_dp33(a4, a3s[i], c6s[i], e8, e7s[i], f30 | 0xc0000000u, c31);
                by_top2[0] += w0; by_top2[1] += w1; by_top2[2] += w2; by_top2[3] += w3;
                tw_tot += w0 + w1 + w2 + w3;
            }
            per_tw[ti] = tw_tot;
        }
        printf("%u %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu\n",
               t0,
               (unsigned long long)by_top2[0], (unsigned long long)by_top2[1],
               (unsigned long long)by_top2[2], (unsigned long long)by_top2[3],
               (unsigned long long)per_tw[0], (unsigned long long)per_tw[1],
               (unsigned long long)per_tw[2], (unsigned long long)per_tw[3],
               (unsigned long long)per_tw[4], (unsigned long long)per_tw[5]);
    }
    free(e7s); free(a3s); free(c6s);
    return 0;
}
