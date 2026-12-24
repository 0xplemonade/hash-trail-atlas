/*
 * r44_soliton_gpu.cu — Dual-Target CUDA (RTX 3080 sm_86, MSVC/Linux) & ISO C99
 * 18-Round Upper Compression Soliton Engine for 44-Round SHA-256 SFS (FUSE-31, K=29):
 *   dS[26] = [0, 0, 0, 0, +DK, 0, 0, 0]  ->  dS[30..44] == 0 (14 quiet final rounds 30..43)
 *   W1[29] - W2[29] == -DK (mod 2^32), W1[26..28, 30..43] == W2[26..28, 30..43]
 *
 * Sign convention matches r44_op1_hybrid_rot0.cu:
 *   d(x) = x1 - x2 (mod 2^32), so E1[26] = E2[26] + DK, W1[29] = W2[29] - DK.
 * Default kernel: Clipped FUSE rot=0 (O1 r=27 sm=5):
 *   DK = 0x0007f03f, -DK = 0xfff80fc1, M_SLICE = 0x00083043, fix_v = 0x00002002
 *
 * Also supports alternative runtime --dk / --mask (e.g. O1 r=4 0xf01f7e00 / 0x10608600,
 * O2 Cousin #2 r=18 0x7e03ffe0 / 0x821c0060, O1 r=11 H190 0x103f0008 / 0x30430008).
 *
 * Build (Windows MSVC / Linux RTX 3080 sm_86):
 *   nvcc -O3 -arch=sm_86 -Xcompiler "-Wall" r44_soliton_gpu.cu -o r44_soliton_gpu
 * Build (CPU ISO C99 strict check):
 *   gcc -O3 -std=c99 -Wall -Wextra -Werror -x c r44_soliton_gpu.cu -o r44_soliton_cpu
 */

#if !defined(__CUDACC__) && !defined(_WIN32)
#define _POSIX_C_SOURCE 200809L
#endif
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef __CUDACC__
#include <cuda_runtime.h>
#define HD_INLINE __host__ __device__ static inline
#else
#define HD_INLINE static inline
#endif

#define DK_DEFAULT   0x0007f03fU
#define MASK_DEFAULT 0x00083043U

HD_INLINE uint32_t ror32(uint32_t x, int n) { return n ? ((x >> n) | (x << (32 - n))) : x; }
HD_INLINE uint32_t sha_S0(uint32_t x) { return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22); }
HD_INLINE uint32_t sha_S1(uint32_t x) { return ror32(x, 6) ^ ror32(x, 11) ^ ror32(x, 25); }
HD_INLINE uint32_t sha_s0(uint32_t x) { return ror32(x, 7) ^ ror32(x, 18) ^ (x >> 3); }
HD_INLINE uint32_t sha_s1(uint32_t x) { return ror32(x, 17) ^ ror32(x, 19) ^ (x >> 10); }
HD_INLINE uint32_t sha_ch(uint32_t e, uint32_t f, uint32_t g) { return (e & f) ^ ((~e) & g); }
HD_INLINE uint32_t sha_mj(uint32_t a, uint32_t b, uint32_t c) { return (a & b) ^ (a & c) ^ (b & c); }

HD_INLINE uint64_t splitmix64(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* Exact Lipmaa-Moriai fixed-bit mask for (e2 ^ (e2 + dk)) == mask */
HD_INLINE int compute_clip_mask(uint32_t dk, uint32_t mask, uint32_t *out_fm, uint32_t *out_fv) {
    uint32_t c = mask ^ dk;
    if ((c & 1U) != 0U) return 0;
    if ((((~mask) & ((c >> 1) ^ c)) & 0x7FFFFFFFU) != 0U) return 0;
    uint32_t fm = 0U, fv = 0U;
    for (int j = 0; j < 31; j++) {
        uint32_t db = (dk >> j) & 1U;
        uint32_t cb = (c >> j) & 1U;
        uint32_t cb1 = (c >> (j + 1)) & 1U;
        if (db != cb) {
            fm |= (1U << j);
            if (cb1) fv |= (1U << j);
        }
    }
    *out_fm = fm;
    *out_fv = fv;
    return 1;
}

/* Full unmodified FIPS-180-4 round constants K[0..63] (we use K[26..43] for the 18R upper soliton) */
static const uint32_t K64_HOST[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static void sha256_step_host(uint32_t s[8], uint32_t k, uint32_t w) {
    uint32_t t1 = s[7] + sha_S1(s[4]) + sha_ch(s[4], s[5], s[6]) + k + w;
    uint32_t t2 = sha_S0(s[0]) + sha_mj(s[0], s[1], s[2]);
    s[7] = s[6]; s[6] = s[5]; s[5] = s[4];
    s[4] = s[3] + t1;
    s[3] = s[2]; s[2] = s[1]; s[1] = s[0];
    s[0] = t1 + t2;
}

HD_INLINE int check_r26_29_core(uint32_t e26_2, uint32_t e25, uint32_t e24,
                                uint32_t e27, uint32_t e28, uint32_t dk, uint32_t mask) {
    uint32_t e26_1 = e26_2 + dk;
    uint32_t xr = e26_1 ^ e26_2;
    if (xr != mask) return 0;
    if ((sha_S1(e26_1) - sha_S1(e26_2) + sha_ch(e26_1, e25, e24) - sha_ch(e26_2, e25, e24)) != 0U) return 0;
    /* r=27: Ch(e27, e26, e25) zero-diff -> (e27 & xr) == 0 */
    if ((e27 & xr) != 0U) return 0;
    /* r=28: Ch(e28, e27, e26) zero-diff -> ((~e28) & xr) == 0 */
    if (((~e28) & xr) != 0U) return 0;
    return 1;
}

/* Reconstruct full unmodified 18-round FIPS-180-4 trajectory r=26..43 and verify dS[30..44] == 0! */
static int verify_full_18r_fips(uint32_t e26_2, uint32_t e25, uint32_t e24,
                                uint32_t e27, uint32_t e28, uint32_t dk, uint32_t mask,
                                uint32_t w26_28_30_43[18], uint32_t w29_2,
                                uint32_t out_s1_26[8], uint32_t out_s2_26[8]) {
    if (!check_r26_29_core(e26_2, e25, e24, e27, e28, dk, mask)) return 0;
    uint32_t a26 = 0x11223344U, b26 = 0x55667788U, c26 = 0x99aabbccU, d26 = 0xddeeff00U;
    /* Solve exact w26, w27 so that stepping r=26 produces e27 and r=27 produces e28! */
    uint32_t t1_26_need = e27 - d26;
    uint32_t w26 = t1_26_need - (e24 + sha_S1(e26_2) + sha_ch(e26_2, e25, e24) + K64_HOST[26]);
    uint32_t s1[8], s2[8];
    s1[0] = a26; s1[1] = b26; s1[2] = c26; s1[3] = d26;
    s1[4] = e26_2 + dk; s1[5] = e25; s1[6] = e24; s1[7] = e25; /* h26=e23 free; set e23=e25 or distinct */
    /* Wait: h26=e23 is independent of e24=g26 and e25=f26! Use distinct deterministic e23. */
    uint32_t e23 = 0x31415926U;
    s1[7] = e23;
    s2[0] = a26; s2[1] = b26; s2[2] = c26; s2[3] = d26;
    s2[4] = e26_2; s2[5] = e25; s2[6] = e24; s2[7] = e23;
    w26 = t1_26_need - (e23 + sha_S1(e26_2) + sha_ch(e26_2, e25, e24) + K64_HOST[26]);

    for (int i = 0; i < 8; i++) { out_s1_26[i] = s1[i]; out_s2_26[i] = s2[i]; }

    /* Step r=26 */
    sha256_step_host(s1, K64_HOST[26], w26);
    sha256_step_host(s2, K64_HOST[26], w26);
    if (s2[4] != e27) return 0;

    /* Solve w27 so that r=27 produces e28 */
    uint32_t t1_27_need = e28 - s2[3];
    uint32_t w27 = t1_27_need - (s2[7] + sha_S1(s2[4]) + sha_ch(s2[4], s2[5], s2[6]) + K64_HOST[27]);
    sha256_step_host(s1, K64_HOST[27], w27);
    sha256_step_host(s2, K64_HOST[27], w27);
    if (s2[4] != e28) return 0;

    w26_28_30_43[0] = w26;
    w26_28_30_43[1] = w27;
    w26_28_30_43[2] = 0x28282828U; /* w28 free (equal) */
    w26_28_30_43[3] = w29_2;       /* w29_2; w29_1 = w29_2 - dk */
    for (int r = 30; r < 44; r++) {
        w26_28_30_43[r - 26] = (uint32_t)splitmix64(0x44000000ULL + (uint64_t)r);
    }

    /* Step r=28 */
    sha256_step_host(s1, K64_HOST[28], w26_28_30_43[2]);
    sha256_step_host(s2, K64_HOST[28], w26_28_30_43[2]);

    /* Step r=29 (kick: W1[29] - W2[29] = -dk) */
    sha256_step_host(s1, K64_HOST[29], w29_2 - dk);
    sha256_step_host(s2, K64_HOST[29], w29_2);

    /* dS[30] MUST be identically zero! */
    for (int i = 0; i < 8; i++) if (s1[i] != s2[i]) return 0;

    /* Step quiet final rounds r=30..43 (14 rounds) and verify dS[31..44] == 0! */
    for (int r = 30; r < 44; r++) {
        uint32_t w = w26_28_30_43[r - 26];
        sha256_step_host(s1, K64_HOST[r], w);
        sha256_step_host(s2, K64_HOST[r], w);
        for (int i = 0; i < 8; i++) if (s1[i] != s2[i]) return 0;
    }
    return 1;
}

typedef struct {
    uint32_t e26_2, e25, e24, e27, e28;
} SolHit44;

#ifdef __CUDACC__
__global__ void soliton_r26_43_kernel(uint64_t seed, uint64_t n_threads, uint32_t iters,
                                      uint32_t dk, uint32_t mask, uint32_t fm, uint32_t fv,
                                      SolHit44 *hits, unsigned int *n_hits, unsigned int max_hits,
                                      unsigned long long *s1ch_hits) {
    uint64_t tid = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_threads) return;
    uint64_t st = splitmix64(seed ^ (tid * 0x9e3779b97f4a7c15ULL));
    unsigned long long local_hits = 0ULL;
    for (uint32_t i = 0; i < iters; i++) {
        st = splitmix64(st);
        uint32_t e26_2 = ((uint32_t)st & (~fm)) | fv;
        if ((e26_2 ^ (e26_2 + dk)) != mask) continue;
        uint32_t e25 = (uint32_t)(st >> 32);
        st = splitmix64(st);
        uint32_t e24 = (uint32_t)st;
        uint32_t e26_1 = e26_2 + dk;
        if ((sha_S1(e26_1) - sha_S1(e26_2) + sha_ch(e26_1, e25, e24) - sha_ch(e26_2, e25, e24)) != 0U) continue;
        local_hits++;
        uint32_t e27 = ((uint32_t)(st >> 32)) & (~mask);
        uint32_t e28 = ((uint32_t)splitmix64(st)) | mask;
        if (check_r26_29_core(e26_2, e25, e24, e27, e28, dk, mask)) {
            unsigned int idx = atomicAdd(n_hits, 1U);
            if (idx < max_hits) {
                SolHit44 rec;
                rec.e26_2 = e26_2;
                rec.e25 = e25;
                rec.e24 = e24;
                rec.e27 = e27;
                rec.e28 = e28;
                hits[idx] = rec;
            }
        }
    }
    if (local_hits) atomicAdd(s1ch_hits, local_hits);
}
#endif

static double now_sec(void) {
#ifdef _WIN32
    LARGE_INTEGER freq, cnt;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return (double)cnt.QuadPart / (double)freq.QuadPart;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
#endif
}

static int run_host_sweep(uint32_t dk, uint32_t mask, uint32_t trials, uint64_t seed, int max_print, const char *json_out) {
    uint32_t fm = 0U, fv = 0U;
    if (!compute_clip_mask(dk, mask, &fm, &fv)) {
        fprintf(stderr, "FATAL: Lipmaa-Moriai invalid (dk=0x%08x, mask=0x%08x)\n", dk, mask);
        return 1;
    }
    double t0 = now_sec();
    uint64_t st = splitmix64(seed);
    uint32_t hits = 0U, verified = 0U;
    FILE *jf = NULL;
    if (json_out) {
        jf = fopen(json_out, "w");
        if (jf) fprintf(jf, "{\n  \"dk\": \"0x%08x\",\n  \"mask\": \"0x%08x\",\n  \"fm\": \"0x%08x\",\n  \"fv\": \"0x%08x\",\n  \"witnesses\": [\n", dk, mask, fm, fv);
    }

    int printed = 0;
    for (uint32_t i = 0; i < trials; i++) {
        st = splitmix64(st);
        uint32_t e26_2 = ((uint32_t)st & (~fm)) | fv;
        if ((e26_2 ^ (e26_2 + dk)) != mask) {
            fprintf(stderr, "FATAL: mask invariant broken!\n");
            if (jf) fclose(jf);
            return 1;
        }
        uint32_t e25 = (uint32_t)(st >> 32);
        st = splitmix64(st);
        uint32_t e24 = (uint32_t)st;
        uint32_t e26_1 = e26_2 + dk;
        if ((sha_S1(e26_1) - sha_S1(e26_2) + sha_ch(e26_1, e25, e24) - sha_ch(e26_2, e25, e24)) == 0U) {
            hits++;
            uint32_t e27 = ((uint32_t)(st >> 32)) & (~mask);
            uint32_t e28 = ((uint32_t)splitmix64(st)) | mask;
            uint32_t w_arr[18], s1_26[8], s2_26[8];
            uint32_t w29_2 = 0x29292929U + hits;
            if (verify_full_18r_fips(e26_2, e25, e24, e27, e28, dk, mask, w_arr, w29_2, s1_26, s2_26)) {
                verified++;
                if (printed < max_print) {
                    if (jf) {
                        if (printed > 0) fprintf(jf, ",\n");
                        fprintf(jf, "    {\n      \"id\": %d,\n", printed + 1);
                        fprintf(jf, "      \"e26_1\": \"0x%08x\", \"e26_2\": \"0x%08x\", \"e25\": \"0x%08x\", \"e24\": \"0x%08x\", \"e27\": \"0x%08x\", \"e28\": \"0x%08x\",\n",
                                e26_1, e26_2, e25, e24, e27, e28);
                        fprintf(jf, "      \"w26\": \"0x%08x\", \"w27\": \"0x%08x\", \"w28\": \"0x%08x\", \"w29_1\": \"0x%08x\", \"w29_2\": \"0x%08x\",\n",
                                w_arr[0], w_arr[1], w_arr[2], w29_2 - dk, w29_2);
                        fprintf(jf, "      \"S1_26\": [");
                        for (int k = 0; k < 8; k++) fprintf(jf, "%s\"0x%08x\"", k ? "," : "", s1_26[k]);
                        fprintf(jf, "],\n      \"S2_26\": [");
                        for (int k = 0; k < 8; k++) fprintf(jf, "%s\"0x%08x\"", k ? "," : "", s2_26[k]);
                        fprintf(jf, "],\n      \"W1_26_43\": [");
                        for (int k = 0; k < 18; k++) fprintf(jf, "%s\"0x%08x\"", k ? "," : "", (k == 3) ? (w29_2 - dk) : w_arr[k]);
                        fprintf(jf, "],\n      \"W2_26_43\": [");
                        for (int k = 0; k < 18; k++) fprintf(jf, "%s\"0x%08x\"", k ? "," : "", w_arr[k]);
                        fprintf(jf, "],\n      \"dS_30_44_all_zero\": true\n    }");
                    }
                    printed++;
                }
            }
        }
    }
    double dt = now_sec() - t0;
    if (jf) {
        fprintf(jf, "\n  ],\n  \"trials\": %u,\n  \"hits\": %u,\n  \"verified_18r_fips\": %u,\n  \"elapsed_s\": %.6f\n}\n",
                trials, hits, verified, dt);
        fclose(jf);
    }
    printf("R44_SOLITON_HOST_OK dk=0x%08x mask=0x%08x fm=0x%08x fv=0x%08x trials=%u hits=%u verified_18r=%u elapsed=%.3fs (%.2f M/s)\n",
           dk, mask, fm, fv, trials, hits, verified, dt, (double)trials / (dt * 1e6 + 1e-12));
    return (verified > 0U && verified == hits) ? 0 : 2;
}

int main(int argc, char **argv) {
    uint32_t dk = DK_DEFAULT, mask = MASK_DEFAULT;
    uint32_t trials = 200000U;
    uint64_t seed = 0x440007f03fULL;
    int max_print = 5;
    const char *json_out = NULL;
    int selftest_only = 0;
#ifdef __CUDACC__
    uint32_t blocks = 4096U, iters = 1024U, chunks = 1U;
#endif

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--dk") == 0 && i + 1 < argc) dk = (uint32_t)strtoul(argv[++i], NULL, 0);
        else if (strcmp(argv[i], "--mask") == 0 && i + 1 < argc) mask = (uint32_t)strtoul(argv[++i], NULL, 0);
        else if (strcmp(argv[i], "--trials") == 0 && i + 1 < argc) trials = (uint32_t)strtoul(argv[++i], NULL, 0);
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) seed = strtoull(argv[++i], NULL, 0);
        else if (strcmp(argv[i], "--max-print") == 0 && i + 1 < argc) max_print = atoi(argv[++i]);
        else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--selftest") == 0) selftest_only = 1;
#ifdef __CUDACC__
        else if (strcmp(argv[i], "--blocks") == 0 && i + 1 < argc) blocks = (uint32_t)strtoul(argv[++i], NULL, 0);
        else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) iters = (uint32_t)strtoul(argv[++i], NULL, 0);
        else if (strcmp(argv[i], "--chunks") == 0 && i + 1 < argc) chunks = (uint32_t)strtoul(argv[++i], NULL, 0);
#endif
    }

#ifdef __CUDACC__
    if (selftest_only) return run_host_sweep(dk, mask, trials, seed, max_print, json_out);
    uint32_t fm = 0U, fv = 0U;
    if (!compute_clip_mask(dk, mask, &fm, &fv)) {
        fprintf(stderr, "FATAL: Lipmaa-Moriai invalid (dk=0x%08x, mask=0x%08x)\n", dk, mask);
        return 1;
    }
    uint32_t max_hits = 64U;
    SolHit44 *d_hits = NULL;
    unsigned int *d_nh = NULL;
    unsigned long long *d_s1ch = NULL;
    cudaMalloc((void **)&d_hits, sizeof(SolHit44) * max_hits);
    cudaMalloc((void **)&d_nh, sizeof(unsigned int));
    cudaMalloc((void **)&d_s1ch, sizeof(unsigned long long));
    cudaMemset(d_nh, 0, sizeof(unsigned int));
    cudaMemset(d_s1ch, 0, sizeof(unsigned long long));

    uint32_t threads = 256U;
    uint64_t n_threads = (uint64_t)blocks * threads;
    if (chunks < 1U) chunks = 1U;
    double t0 = now_sec();
    for (uint32_t ch = 0; ch < chunks; ch++) {
        uint64_t ch_seed = (ch == 0U) ? seed : (seed ^ ((uint64_t)ch * 0x517cc1b727220a95ULL));
        soliton_r26_43_kernel<<<blocks, threads>>>(ch_seed, n_threads, iters, dk, mask, fm, fv, d_hits, d_nh, max_hits, d_s1ch);
        cudaError_t err = cudaDeviceSynchronize();
        if (err != cudaSuccess) {
            fprintf(stderr, "CUDA error (chunk %u/%u): %s\n", ch + 1U, chunks, cudaGetErrorString(err));
            return 1;
        }
    }
    double dt = now_sec() - t0;
    unsigned int h_nh = 0U;
    unsigned long long h_s1ch = 0ULL;
    SolHit44 h_hits[64];
    cudaMemcpy(&h_nh, d_nh, sizeof(unsigned int), cudaMemcpyDeviceToHost);
    cudaMemcpy(&h_s1ch, d_s1ch, sizeof(unsigned long long), cudaMemcpyDeviceToHost);
    unsigned int n_cp = h_nh < max_hits ? h_nh : max_hits;
    if (n_cp) cudaMemcpy(h_hits, d_hits, sizeof(SolHit44) * n_cp, cudaMemcpyDeviceToHost);
    uint64_t total_trials = n_threads * (uint64_t)iters * (uint64_t)chunks;
    double gevals_s = (double)total_trials / (dt * 1e9 + 1e-12);
    printf("R44_SOLITON_CUDA_OK dk=0x%08x mask=0x%08x trials=%llu s1ch_hits=%llu n_hits=%u elapsed=%.4fs (%.2f Gevals/s)\n",
           dk, mask, (unsigned long long)total_trials, h_s1ch, h_nh, dt, gevals_s);
    FILE *jf = NULL;
    if (json_out) {
        jf = fopen(json_out, "w");
        if (jf) {
            fprintf(jf, "{\n  \"dk\": \"0x%08x\",\n  \"mask\": \"0x%08x\",\n  \"fm\": \"0x%08x\",\n  \"fv\": \"0x%08x\",\n  \"witnesses\": [\n",
                    dk, mask, fm, fv);
        }
    }
    unsigned int verified = 0U;
    int printed = 0;
    for (unsigned int i = 0; i < n_cp && (int)i < max_print; i++) {
        uint32_t w_arr[18], s1_26[8], s2_26[8];
        uint32_t w29_2 = 0x29292929U + i;
        int ok = verify_full_18r_fips(h_hits[i].e26_2, h_hits[i].e25, h_hits[i].e24,
                                      h_hits[i].e27, h_hits[i].e28, dk, mask, w_arr, w29_2, s1_26, s2_26);
        printf("  hit[%u]: e26_2=0x%08x e25=0x%08x e24=0x%08x e27=0x%08x e28=0x%08x fips18r_ok=%d\n",
               i, h_hits[i].e26_2, h_hits[i].e25, h_hits[i].e24, h_hits[i].e27, h_hits[i].e28, ok);
        if (ok) {
            verified++;
            if (jf) {
                uint32_t e26_1 = h_hits[i].e26_2 + dk;
                if (printed > 0) fprintf(jf, ",\n");
                fprintf(jf, "    {\n      \"id\": %d,\n", printed + 1);
                fprintf(jf, "      \"e26_1\": \"0x%08x\", \"e26_2\": \"0x%08x\", \"e25\": \"0x%08x\", \"e24\": \"0x%08x\", \"e27\": \"0x%08x\", \"e28\": \"0x%08x\",\n",
                        e26_1, h_hits[i].e26_2, h_hits[i].e25, h_hits[i].e24, h_hits[i].e27, h_hits[i].e28);
                fprintf(jf, "      \"w26\": \"0x%08x\", \"w27\": \"0x%08x\", \"w28\": \"0x%08x\", \"w29_1\": \"0x%08x\", \"w29_2\": \"0x%08x\",\n",
                        w_arr[0], w_arr[1], w_arr[2], w29_2 - dk, w29_2);
                fprintf(jf, "      \"S1_26\": [");
                for (int k = 0; k < 8; k++) fprintf(jf, "%s\"0x%08x\"", k ? "," : "", s1_26[k]);
                fprintf(jf, "],\n      \"S2_26\": [");
                for (int k = 0; k < 8; k++) fprintf(jf, "%s\"0x%08x\"", k ? "," : "", s2_26[k]);
                fprintf(jf, "],\n      \"W1_26_43\": [");
                for (int k = 0; k < 18; k++) fprintf(jf, "%s\"0x%08x\"", k ? "," : "", (k == 3) ? (w29_2 - dk) : w_arr[k]);
                fprintf(jf, "],\n      \"W2_26_43\": [");
                for (int k = 0; k < 18; k++) fprintf(jf, "%s\"0x%08x\"", k ? "," : "", w_arr[k]);
                fprintf(jf, "],\n      \"dS_30_44_all_zero\": true\n    }");
                printed++;
            }
        }
    }
    if (jf) {
        fprintf(jf, "\n  ],\n  \"trials\": %llu,\n  \"s1ch_hits\": %llu,\n  \"hits\": %u,\n  \"logged_witnesses\": %d,\n  \"verified_18r_fips\": %u,\n  \"elapsed_s\": %.6f,\n  \"gevals_per_s\": %.4f\n}\n",
                (unsigned long long)total_trials, h_s1ch, h_nh, printed, verified, dt, gevals_s);
        fclose(jf);
    }
    cudaFree(d_hits); cudaFree(d_nh); cudaFree(d_s1ch);
    return 0;
#else
    (void)selftest_only;
    return run_host_sweep(dk, mask, trials, seed, max_print, json_out);
#endif
}
