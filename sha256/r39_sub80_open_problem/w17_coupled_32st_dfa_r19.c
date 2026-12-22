/*
 * w17_coupled_32st_dfa_r19.c -- Standalone CLI Driver & Self-Test for the
 * 32-State (uint32_t) & 256-State (uint32_t[8], 8/8 dW12 Cosets)
 * Coupled (T2_18 \cap Ch18 \cap xE17 \cap R19_MSB) W17 DFA for SHA-256 R=39.
 *
 * Build:
 *   gcc -std=c99 -O2 -march=x86-64 -Wall -Wextra -Wpedantic -Werror w17_coupled_32st_dfa_r19.c -o w17_coupled_32st_dfa_r19
 *   gcc -std=c99 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Wpedantic -Werror w17_coupled_32st_dfa_r19.c -o w17_coupled_32st_dfa_r19_san
 *
 * Usage:
 *   ./w17_coupled_32st_dfa_r19 --selftest
 *   ./w17_coupled_32st_dfa_r19 --sample-batch < caps_w14.txt   (outputs JSONL)
 *
 * Attribution:
 *   Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028),
 *   Lamb (@lamb356), Jeremy Benisek (CyberAxe, @Jbenisek), Devon Jonte (@devonjonte), @omergoldz.
 */
#define _POSIX_C_SOURCE 200809L
#include "w17_coupled_32st_dfa_r19.h"

#include <stdio.h>
#include <stdlib.h>

static int run_sample_one(const char *tag, const uint32_t ws[14], int require_ds1_exact,
                          uint64_t seed, int max_tries_per_coset) {
    uint32_t al14 = ws[0], ar14 = ws[1], al15 = ws[2], ar15 = ws[3];
    uint32_t al16 = ws[4], ar16 = ws[5], a17 = ws[6];
    uint32_t el15 = ws[7], er15 = ws[8], el16 = ws[9], er16 = ws[10];
    uint32_t el17 = ws[11], er17 = ws[12], w17L = ws[13];
    uint32_t dA14 = ar14 - al14;
    uint32_t dS1_orig = w17c_S1(er17) - w17c_S1(el17);
    uint32_t dCh_orig = w17c_ch32(er17, er16, er15) - w17c_ch32(el17, el16, el15);
    uint32_t dE14_orig = 0u - dA14 - dS1_orig - dCh_orig;

    W17CoupledParams p;
    w17c_build(&p, al14, ar14, al15, ar15, al16, ar16, a17,
               el15, er15, el16, er16, el17, er17, w17L, dE14_orig, 1, 1, 1);

    static uint64_t dp[33][8][32];
    uint32_t fwd[33][8];
    uint64_t cc[8];
    uint64_t tot = w17c_dfa256_count_and_fwd(&p, 32, fwd, cc, dp);

    uint64_t rng = seed ^ 0x361C05E7BEEFCAFEULL;
    printf("{\"tag\":\"%s\",\"orig_a17_eq_a16_msb\":%d,\"dE14_orig\":\"0x%08x\",\"dS1_orig\":\"0x%08x\",\"dfa_total\":%llu,\"coset_counts\":[",
           tag, (int)((a17 >> 31u) == (al16 >> 31u)), dE14_orig, dS1_orig, (unsigned long long)tot);
    for (int s = 0; s < 8; s++) printf("%s%llu", s ? "," : "", (unsigned long long)cc[s]);
    printf("],\"points\":[");
    int emitted = 0, alive_exact = 0, alive_dfa = 0;
    for (int s = 0; s < 8; s++) {
        if (!cc[s]) continue;
        alive_dfa++;
        uint32_t best_w = 0u;
        int got = 0, is_exact = 0, tries = 0;
        for (int t = 0; t < max_tries_per_coset; t++) {
            uint32_t cand = 0u;
            if (!w17c_sample_coset_uniform(&p, dp, s, &rng, &cand)) break;
            tries++;
            uint32_t dw = cand - w17L;
            uint32_t nA17 = a17 + dw, nEL17 = el17 + dw, nER17 = er17 + dw;
            if ((nA17 >> 31u) != (al16 >> 31u)) continue;
            if ((nEL17 ^ nER17) != (el17 ^ er17)) continue;
            int ex = ((w17c_S1(nER17) - w17c_S1(nEL17)) == dS1_orig);
            if (ex) { best_w = cand; got = 1; is_exact = 1; break; }
            if (!require_ds1_exact && !got) { best_w = cand; got = 1; is_exact = 0; }
        }
        if (got) {
            if (is_exact) alive_exact++;
            uint32_t dw = best_w - w17L;
            uint32_t nA17 = a17 + dw, nEL17 = el17 + dw, nER17 = er17 + dw;
            uint32_t dS1_eff = w17c_S1(nER17) - w17c_S1(nEL17);
            uint32_t dCh_eff = w17c_ch32(nER17, er16, er15) - w17c_ch32(nEL17, el16, el15);
            uint32_t dE14_eff = 0u - dA14 - dS1_eff - dCh_eff;
            int r19_ok = ((nA17 >> 31u) == (al16 >> 31u));
            int fips_dE18_ok = (((dA14 + dE14_eff + dS1_eff + dCh_eff) == 0u) &&
                                (((w17c_S0(nA17) + w17c_maj32(nA17, ar16, ar15)) -
                                  (w17c_S0(nA17) + w17c_maj32(nA17, al16, al15))) == (dA14 + W17C_H32)));
            printf("%s{\"coset\":%d,\"nA17\":\"%08x\",\"nEL17\":\"%08x\",\"nER17\":\"%08x\",\"nW17L\":\"%08x\",\"dw\":\"0x%08x\",\"ds1_exact\":%d,\"dE14_eff\":\"0x%08x\",\"r19_msb_ok\":%d,\"fips_18_ok\":%d,\"tries\":%d}",
                   emitted ? "," : "", s, nA17, nEL17, nER17, best_w, dw, is_exact, dE14_eff, r19_ok, fips_dE18_ok, tries);
            emitted++;
        }
    }
    printf("],\"alive_dfa\":%d,\"alive_exact_sampled\":%d}\n", alive_dfa, alive_exact);
    return 0;
}

static int run_selftest(void) {
    /* Public reference mod_naf=1 tuple on 0xc68c4653 */
    uint32_t al14=0xc68c4653u, ar14=0x428c4613u, el14=0x707df46du, er14=0x747df445u;
    uint32_t al15=0x8ccc63cdu, ar15=0xacc0620du, el15=0x7e68c2eau, er15=0x5e6cc2eau;
    uint32_t al16=0xc6cf7fb0u, ar16=0xc0cd7fb0u, el16=0x9ec865f3u, er16=0x9ec847f3u;
    uint32_t al17=0xc06c4bfeu, el17=0xb44e4ccbu, er17=0xb54604cau, w17L=0x4c8f8675u;
    uint32_t al13=0xac79932au, ar13=0xadf1b961u, el13=0x38cf1964u, er13=0x785d88b0u;
    uint32_t al12=0xb1957231u, ar12=0x05907277u, el12=0x16e7d1a2u, er12=0xcee2b3e8u;
    uint32_t w16L=0xbfe8c3c7u, w16R=0xaee8e3c7u;
    uint32_t dE14 = er14 - el14;

    int fails = 0;
    struct { int bf; int r19; const char *lbl; } modes[3] = {
        {1, 0, "unguarded_b31_free=1_r19=0"},
        {1, 1, "guarded_b31_free=1_r19=1"},
        {0, 1, "guarded_b31_free=0_r19=1"},
    };
    static uint64_t dp[33][8][32];
    for (int m = 0; m < 3; m++) {
        W17CoupledParams p;
        w17c_build(&p, al14, ar14, al15, ar15, al16, ar16, al17,
                   el15, er15, el16, er16, el17, er17, w17L, dE14,
                   modes[m].bf, 1, modes[m].r19);
        uint32_t fwd[33][8];
        uint64_t cc[8];
        uint64_t tot = w17c_dfa256_count_and_fwd(&p, 32, fwd, cc, dp);
        int alive = 0;
        for (int s = 0; s < 8; s++) if (cc[s]) alive++;

        uint32_t *buf = (uint32_t *)malloc((size_t)(tot + 1ULL) * sizeof(uint32_t));
        if (!buf) { fprintf(stderr, "OOM\n"); return 2; }
        uint64_t n_enum = w17c_dfa256_enum_coset(&p, fwd, -1, buf, tot + 1ULL);
        uint64_t exact_fips = 0ULL, ds1_match = 0ULL, x_ok = 0ULL, r19_ok = 0ULL;
        int orig_in_dfa = 0, orig_in_exact = 0;
        uint64_t exact_cc[8] = {0};
        for (uint64_t i = 0ULL; i < n_enum; i++) {
            uint32_t nw = buf[i];
            uint32_t dw = nw - w17L;
            uint32_t nA17 = al17 + dw;
            uint32_t neL = el17 + dw, neR = er17 + dw;
            if (nw == w17L) orig_in_dfa = 1;
            if ((neL ^ neR) == p.xE17) x_ok++;
            if ((nA17 >> 31u) == (al16 >> 31u)) r19_ok++;
            if ((w17c_S1(neR) - w17c_S1(neL)) == p.dS1_orig) ds1_match++;
            if (w17c_check_fips_16_17_18(&p, al14, ar14, al15, ar15, al16, ar16,
                                         el14, er14, el15, er15, el16, er16,
                                         el13, er13, al13, ar13, al12, ar12,
                                         el12, er12, w16L, w16R, nw, 1, modes[m].r19)) {
                exact_fips++;
                exact_cc[w17c_s1_coset(nw)]++;
                if (nw == w17L) orig_in_exact = 1;
            }
        }
        int exact_alive = 0;
        for (int s = 0; s < 8; s++) if (exact_cc[s]) exact_alive++;
        printf("[0xc68c4653 %s] dfa_paths=%llu enum=%llu alive=%d/8 xE17_ok=%llu r19_msb_ok=%llu ds1_match=%llu exact_fips=%llu exact_alive=%d/8\n",
               modes[m].lbl, (unsigned long long)tot, (unsigned long long)n_enum, alive,
               (unsigned long long)x_ok, (unsigned long long)r19_ok,
               (unsigned long long)ds1_match, (unsigned long long)exact_fips, exact_alive);
        if (n_enum != tot || !orig_in_dfa || !orig_in_exact || exact_fips != ds1_match || x_ok != tot) fails++;
        if (modes[m].r19 && r19_ok != tot) fails++;
        if (m == 0 && (tot != 65536ULL || r19_ok != 32768ULL)) fails++;
        if (m == 1 && (tot != 32768ULL || r19_ok != 32768ULL || alive != 8 || exact_alive != 4)) fails++;
        free(buf);
    }

    /* 16-bit brute-force parity check (32 random instances) */
    uint64_t rng = 0x361C00F1234567ULL;
    int bf_ok = 0;
    for (int t = 0; t < 32; t++) {
        uint32_t ra14L=(uint32_t)w17c_xs64(&rng), ra14R=(uint32_t)w17c_xs64(&rng);
        uint32_t ra15L=(uint32_t)w17c_xs64(&rng), ra15R=(uint32_t)w17c_xs64(&rng);
        uint32_t ra16L=(uint32_t)w17c_xs64(&rng), ra16R=(uint32_t)w17c_xs64(&rng);
        uint32_t re15L=(uint32_t)w17c_xs64(&rng), re15R=(uint32_t)w17c_xs64(&rng);
        uint32_t re16L=(uint32_t)w17c_xs64(&rng), re16R=(uint32_t)w17c_xs64(&rng);
        uint32_t rw17L=(uint32_t)w17c_xs64(&rng), ra17=(uint32_t)w17c_xs64(&rng);
        uint32_t re17L=(uint32_t)w17c_xs64(&rng), re17R = re17L ^ 0x01084801u;
        uint32_t rdE14 = 0u - (ra14R - ra14L) - (w17c_S1(re17R) - w17c_S1(re17L)) -
                         (w17c_ch32(re17R, re16R, re15R) - w17c_ch32(re17L, re16L, re15L));
        W17CoupledParams p;
        w17c_build(&p, ra14L, ra14R, ra15L, ra15R, ra16L, ra16R, ra17,
                   re15L, re15R, re16L, re16R, re17L, re17R, rw17L, rdE14, 1, 1, 1);
        uint64_t dfa_cnt = w17c_dfa256_count_and_fwd(&p, 16, NULL, NULL, NULL);
        uint64_t bf_cnt = 0ULL;
        const uint32_t M16 = 0xffffu;
        for (uint32_t w = 0u; w < 65536u; w++) {
            uint32_t na = (p.K_a + w) & M16;
            uint32_t neL = (p.K_eL + w) & M16;
            uint32_t neR = (p.K_eR + w) & M16;
            if (((neL ^ neR) & M16) != (p.xE17 & M16)) continue;
            if ((neL & p.xE17 & M16) != (p.e17L_orig & p.xE17 & M16)) continue;
            if ((neR & p.xE17 & M16) != (p.e17R_orig & p.xE17 & M16)) continue;
            uint32_t dm = (w17c_maj32(na, ra16R, ra15R) - w17c_maj32(na, ra16L, ra15L)) & M16;
            if (dm != (p.tgt_maj & M16)) continue;
            uint32_t dc = (w17c_ch32(neR, re16R, re15R) - w17c_ch32(neL, re16L, re15L)) & M16;
            if (dc != (p.tgt_ch & M16)) continue;
            bf_cnt++;
        }
        if (dfa_cnt == bf_cnt) bf_ok++;
    }
    printf("[16-bit brute-force parity (r19=1)] %d/32 exact match\n", bf_ok);
    if (bf_ok != 32) fails++;

    /* Uniform DP sampler check (512 samples across 8/8 cosets) */
    {
        W17CoupledParams p;
        w17c_build(&p, al14, ar14, al15, ar15, al16, ar16, al17,
                   el15, er15, el16, er16, el17, er17, w17L, dE14, 1, 1, 1);
        uint32_t fwd[33][8];
        uint64_t cc[8];
        w17c_dfa256_count_and_fwd(&p, 32, fwd, cc, dp);
        int s_ok = 0, s_tot = 0;
        uint64_t srng = 0x123456789ABCDEFULL;
        for (int s = 0; s < 8; s++) {
            if (!cc[s]) continue;
            for (int k = 0; k < 64; k++) {
                uint32_t nw = 0u;
                s_tot++;
                if (w17c_sample_coset_uniform(&p, dp, s, &srng, &nw)) {
                    uint32_t dw = nw - w17L;
                    if (w17c_s1_coset(nw) == s && (((al17 + dw) >> 31u) == (al16 >> 31u)) &&
                        (((el17 + dw) ^ (er17 + dw)) == p.xE17)) s_ok++;
                }
            }
        }
        printf("[uniform DP sampler test] %d/%d valid (coset + r19_msb + xE17)\n", s_ok, s_tot);
        if (s_ok != s_tot || s_tot != 512) fails++;
    }

    printf("[RESULT] %s (fails=%d)\n", fails == 0 ? "PASS" : "FAIL", fails);
    return fails ? 1 : 0;
}

int main(int argc, char **argv) {
    if (argc < 2 || strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    if (strcmp(argv[1], "--sample-batch") == 0) {
        char line[1024];
        while (fgets(line, sizeof(line), stdin)) {
            char tag[128];
            uint32_t ws[14];
            int req = 1, max_t = 4096;
            uint64_t seed = 361ULL;
            int n = sscanf(line, "%127s %x %x %x %x %x %x %x %x %x %x %x %x %x %x %d %llu %d",
                           tag, &ws[0], &ws[1], &ws[2], &ws[3], &ws[4], &ws[5], &ws[6],
                           &ws[7], &ws[8], &ws[9], &ws[10], &ws[11], &ws[12], &ws[13],
                           &req, (unsigned long long *)&seed, &max_t);
            if (n < 15) continue;
            run_sample_one(tag, ws, req, seed, max_t);
        }
        return 0;
    }
    fprintf(stderr, "Usage: %s --selftest | --sample-batch\n", argv[0]);
    return 2;
}
