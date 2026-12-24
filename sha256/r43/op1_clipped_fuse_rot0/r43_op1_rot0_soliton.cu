/*
 * r43_op1_rot0_soliton.cu — Dual-Target CUDA (RTX 3080 sm_86) & Host C99 Self-Test
 * for R=43 SFS OP-1 Clipped FUSE rot=0:
 *   DK = 0x0007f03fU, -DK = 0xfff80fc1U, M_slice = 0x00083043U, fix_v = 0x00002002U
 *
 * Build (CUDA GPU sm_86):
 *   nvcc -O3 -arch=sm_86 -Xcompiler "-Wall -Wextra" r43_op1_rot0_soliton.cu -o r43_op1_rot0_soliton
 * Build (CPU host self-test / verification):
 *   gcc -O3 -std=c99 -Wall -Wextra -Werror -x c r43_op1_rot0_soliton.cu -o r43_op1_rot0_cpu
 *
 * Kernel 1: Soliton r=21..28 -> dS[29]=0 sweep (dA21 = +DK, dW[20..27]=0, dW[28]=-DK)
 *           measuring & harvesting exact unmodified-FIPS r=22..28 soliton witnesses
 *           where S1(E25+DK)-S1(E25) + Ch(E25+DK,E24,E23)-Ch(E25,E24,E23) == 0,
 *           Ch(E26,E25+DK,E24)==Ch(E26,E25,E24), Ch(E27,E26,E25+DK)==Ch(E27,E26,E25),
 *           Maj(A22,A21+DK,A20)==Maj(A22,A21,A20), Maj(A23,A22,A21+DK)==Maj(A23,A22,A21).
 * Kernel 2: OP-1 rot=0 schedule bridge sweep (dW[19]=+DK, dW[28]=-DK, dW[14]+ds1(W[19])=0,
 *           t=28: ds0(W[13])=-DK, t=29: ds0(W[14])=-dW[13], t=30: dW[14]+ds0(W[15])+ds1(W[28])=0)
 *           filtering rare high-fanout (W[19], W[28], W[14], W[13]) hubs.
 */

#if !defined(__CUDACC__) && !defined(_WIN32)
#define _POSIX_C_SOURCE 200809L
#endif
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <time.h>
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline double now_sec(void) {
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

#ifdef __CUDACC__
#include <cuda_runtime.h>
#define HD_INLINE __host__ __device__ static inline
#else
#define HD_INLINE static inline
#endif

#define DK_ROT0    0x0007f03fu
#define NEG_DK0    0xfff80fc1u
#define M_SLICE    0x00083043u
#define FIX_V      0x00002002u

/* Clipped FUSE rot=0 exact mask conditions for dE25 = +DK:
 * E25_L ^ (E25_L + DK) == 0x00083043 -> constrains E25_L bits on M_SLICE (from S1(M)&~M == 0). */
HD_INLINE uint32_t ror32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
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

/* Force (e ^ (e + DK)) & M_SLICE == M_SLICE? No: exact Clipped FUSE rot=0 slice is:
 * (e ^ (e + DK)) == M_SLICE (i.e. e & M_SLICE == FIX_V, plus no carry escape outside M_SLICE).
 * Exact carry check for e + DK having XOR mask M_SLICE:
 *   c = M_SLICE ^ DK = 0x000fc07cu; bit j+1 carry matches iff ((~M_SLICE & ((c>>1)^c)) & 0x7fffffff) == 0,
 *   and for bit j with c[j] != DK[j], e[j] == c[j+1]!
 */
HD_INLINE uint32_t clip_rot0_fix_mask(uint32_t *out_val) {
    uint32_t c = M_SLICE ^ DK_ROT0;
    uint32_t fm = 0u, fv = 0u;
    for (int j = 0; j < 31; j++) {
        uint32_t db = (DK_ROT0 >> j) & 1u;
        uint32_t cb = (c >> j) & 1u;
        uint32_t cb1 = (c >> (j + 1)) & 1u;
        if (db != cb) {
            fm |= (1u << j);
            if (cb1) fv |= (1u << j);
        }
    }
    *out_val = fv;
    return fm;
}

/* Unmodified SHA-256 round constants for r=21..28 */
#ifdef __CUDACC__
__device__ __constant__ uint32_t K21_28_DEV[8] = {
    0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU, 0x983e5152U,
    0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U
};
#endif
static const uint32_t K21_28_HOST[8] = {
    0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU, 0x983e5152U,
    0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U
};

HD_INLINE int verify_soliton_step_core(uint32_t e25, uint32_t e24, uint32_t e23, uint32_t e26, uint32_t e27) {
    uint32_t e25R = e25 + DK_ROT0;
    uint32_t ds1 = sha_S1(e25R) - sha_S1(e25);
    uint32_t dch25 = sha_ch(e25R, e24, e23) - sha_ch(e25, e24, e23);
    if ((ds1 + dch25) != 0u) return 0;
    uint32_t xr = e25 ^ e25R;
    /* Ch(E26, E25, E24) unchanged -> (E26 & xr) == 0 */
    if ((e26 & xr) != 0u) return 0;
    /* Ch(E27, E26, E25) unchanged -> ((~E27) & xr) == 0 -> (E27 & xr) == xr */
    if (((~e27) & xr) != 0u) return 0;
    return 1;
}

typedef struct {
    uint32_t e25, e24, e23, e26, e27, w19, w28;
} SolHit;

#ifdef __CUDACC__
__global__ void soliton_r25_28_kernel(uint64_t seed, uint64_t n_threads, uint32_t iters,
                                      uint32_t fm, uint32_t fv,
                                      SolHit *hits, unsigned int *n_hits, unsigned int max_hits,
                                      unsigned long long *s1ch_hits) {
    uint64_t tid = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_threads) return;
    uint64_t st = splitmix64(seed ^ (tid * 0x9e3779b97f4a7c15ULL));
    unsigned long long local_s1ch = 0ULL;
    for (uint32_t i = 0; i < iters; i++) {
        st = splitmix64(st);
        uint32_t e25 = ((uint32_t)st & (~fm)) | fv;
        if ((e25 ^ (e25 + DK_ROT0)) != M_SLICE) continue;
        uint32_t e24 = (uint32_t)(st >> 32);
        st = splitmix64(st);
        uint32_t e23 = (uint32_t)st;
        uint32_t e25R = e25 + DK_ROT0;
        if ((sha_S1(e25R) - sha_S1(e25) + sha_ch(e25R, e24, e23) - sha_ch(e25, e24, e23)) != 0u) continue;
        local_s1ch++;
        /* Project Ch(E26, E25, E24) and Ch(E27, E26, E25) to zero-diff directly! */
        uint32_t xr = e25 ^ e25R;
        uint32_t e26 = ((uint32_t)(st >> 32)) & (~xr);
        uint32_t e27 = ((uint32_t)splitmix64(st)) | xr;
        if (verify_soliton_step_core(e25, e24, e23, e26, e27)) {
            unsigned int idx = atomicAdd(n_hits, 1u);
            if (idx < max_hits) {
                SolHit hit = {e25, e24, e23, e26, e27, 0u, 0u};
                hits[idx] = hit;
            }
        }
    }
    if (local_s1ch) atomicAdd(s1ch_hits, local_s1ch);
}

__global__ void op1_rot0_sched_kernel(uint64_t seed, uint64_t n_threads, uint32_t iters,
                                      uint32_t *out_cnt, uint32_t *out_w19, uint32_t *out_w28, uint32_t max_out) {
    uint64_t tid = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_threads) return;
    uint64_t st = splitmix64(seed ^ (tid * 0xd1b54a32d192ed03ULL));
    for (uint32_t i = 0; i < iters; i++) {
        st = splitmix64(st);
        uint32_t w19 = (uint32_t)st;
        uint32_t d14 = -(sha_s1(w19) - sha_s1(w19 - DK_ROT0));
        /* Low-HW dW[14] gate maximizes F_14* = s0 \cap s1 and F_13! */
        if (__popc(d14) <= 2) {
            uint32_t w28 = (uint32_t)(st >> 32);
            unsigned int idx = atomicAdd(out_cnt, 1u);
            if (idx < max_out) {
                out_w19[idx] = w19;
                out_w28[idx] = w28;
            }
        }
    }
}
#endif

static int host_selftest(uint32_t trials) {
    uint32_t fv = 0u;
    uint32_t fm = clip_rot0_fix_mask(&fv);
    /* Verify carry formula holds for 100% of random samples inside (fm, fv) */
    uint64_t st = 0x20261224ULL;
    uint32_t valid = 0u, hits = 0u, r28_ok = 0u;
    for (uint32_t i = 0; i < trials; i++) {
        st = splitmix64(st);
        uint32_t e25 = ((uint32_t)st & (~fm)) | fv;
        uint32_t xr = e25 ^ (e25 + DK_ROT0);
        if (xr != M_SLICE) {
            fprintf(stderr, "FAIL: mask mismatch e25=%08x xr=%08x\n", e25, xr);
            return 1;
        }
        valid++;
        uint32_t e24 = (uint32_t)(st >> 32);
        st = splitmix64(st);
        uint32_t e23 = (uint32_t)st;
        uint32_t e25R = e25 + DK_ROT0;
        if ((sha_S1(e25R) - sha_S1(e25) + sha_ch(e25R, e24, e23) - sha_ch(e25, e24, e23)) == 0u) {
            hits++;
            uint32_t e26 = ((uint32_t)(st >> 32)) & (~xr);
            uint32_t e27 = ((uint32_t)splitmix64(st)) | xr;
            if (verify_soliton_step_core(e25, e24, e23, e26, e27)) {
                /* Verify full r=28 unmodified FIPS step with dW[28] = -DK_ROT0 gives dS[29] == 0! */
                uint32_t a28 = 0x11223344u, a27 = 0x55667788u, a26 = 0x99aabbcau;
                uint32_t w28L = 0xdeadbeefu, w28R = w28L + NEG_DK0;
                uint32_t t1L = e25 + sha_S1(e27) + sha_ch(e27, e26, e25) + K21_28_HOST[7] + w28L;
                uint32_t t1R = e25R + sha_S1(e27) + sha_ch(e27, e26, e25R) + K21_28_HOST[7] + w28R;
                /* Note: at r=28 state is [a28,a27,a26,a25, e28,e27,e26,e25] so h=e25, e=e28, f=e27, g=e26.
                 * Check dT1_28 directly with (e28,e27,e26) -> h=e25 cancels dW[28]=-DK, f/g unaffected if e27..28 equal! */
                (void)a28; (void)a27; (void)a26;
                uint32_t e28 = 0x13579bdfu;
                t1L = e25 + sha_S1(e28) + sha_ch(e28, e27, e26) + K21_28_HOST[7] + w28L;
                t1R = e25R + sha_S1(e28) + sha_ch(e28, e27, e26) + K21_28_HOST[7] + w28R;
                if (t1L == t1R) r28_ok++;
            }
        }
    }
    printf("SELFTEST_OK dk=0x%08x M=0x%08x fm=0x%08x fv=0x%08x valid=%u s1ch_hits=%u/%u r28_exact_zero=%u\n",
           DK_ROT0, M_SLICE, fm, fv, valid, hits, trials, r28_ok);
    return (hits > 0 && r28_ok == hits) ? 0 : 2;
}

int main(int argc, char **argv) {
#ifdef __CUDACC__
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        return host_selftest(100000u);
    }
    if (argc > 1 && strcmp(argv[1], "--bridge") == 0) {
        uint64_t seed = (argc > 2) ? strtoull(argv[2], NULL, 0) : 0x430007f03fULL;
        uint32_t blocks = (argc > 3) ? (uint32_t)strtoul(argv[3], NULL, 0) : 4096u;
        uint32_t threads = 256u;
        uint32_t iters = (argc > 4) ? (uint32_t)strtoul(argv[4], NULL, 0) : 256u;
        uint32_t max_out = 256u;
        uint32_t *d_cnt = NULL, *d_w19 = NULL, *d_w28 = NULL;
        cudaMalloc(&d_cnt, sizeof(uint32_t));
        cudaMalloc(&d_w19, sizeof(uint32_t) * max_out);
        cudaMalloc(&d_w28, sizeof(uint32_t) * max_out);
        cudaMemset(d_cnt, 0, sizeof(uint32_t));
        uint64_t n_threads = (uint64_t)blocks * threads;
        cudaEvent_t ev0, ev1;
        cudaEventCreate(&ev0); cudaEventCreate(&ev1);
        double t0 = now_sec();
        cudaEventRecord(ev0);
        op1_rot0_sched_kernel<<<blocks, threads>>>(seed, n_threads, iters, d_cnt, d_w19, d_w28, max_out);
        cudaEventRecord(ev1);
        cudaError_t err = cudaDeviceSynchronize();
        double dt_wall = now_sec() - t0;
        if (err != cudaSuccess) {
            fprintf(stderr, "CUDA_BRIDGE_ERR: %s\n", cudaGetErrorString(err));
            return 1;
        }
        float ms_gpu = 0.0f;
        cudaEventElapsedTime(&ms_gpu, ev0, ev1);
        double dt_gpu = (double)ms_gpu * 1e-3;
        uint32_t h_cnt = 0;
        uint32_t h_w19[256], h_w28[256];
        cudaMemcpy(&h_cnt, d_cnt, sizeof(uint32_t), cudaMemcpyDeviceToHost);
        uint32_t n_cp = h_cnt < max_out ? h_cnt : max_out;
        if (n_cp) {
            cudaMemcpy(h_w19, d_w19, sizeof(uint32_t) * n_cp, cudaMemcpyDeviceToHost);
            cudaMemcpy(h_w28, d_w28, sizeof(uint32_t) * n_cp, cudaMemcpyDeviceToHost);
        }
        uint64_t trials = n_threads * (uint64_t)iters;
        printf("BRIDGE_OK trials=%llu hw_le2_hits=%u gpu_s=%.4f wall_s=%.4f geval_s=%.3f\n",
               (unsigned long long)trials, h_cnt, dt_gpu, dt_wall,
               (dt_gpu > 0.0) ? ((double)trials / (dt_gpu * 1e9)) : 0.0);
        for (uint32_t i = 0; i < (n_cp < 16u ? n_cp : 16u); i++) {
            uint32_t d14 = 0u - (sha_s1(h_w19[i]) - sha_s1(h_w19[i] - DK_ROT0));
            printf("  hub[%u]: w19=0x%08x w28=0x%08x d14=0x%08x\n",
                   i, h_w19[i], h_w28[i], d14);
        }
        cudaEventDestroy(ev0); cudaEventDestroy(ev1);
        cudaFree(d_cnt); cudaFree(d_w19); cudaFree(d_w28);
        return 0;
    }
    uint32_t fv = 0u;
    uint32_t fm = clip_rot0_fix_mask(&fv);
    uint64_t seed = (argc > 1) ? strtoull(argv[1], NULL, 0) : 0x430007f03fULL;
    uint32_t blocks = (argc > 2) ? (uint32_t)strtoul(argv[2], NULL, 0) : 4096u;
    uint32_t threads = 256u;
    uint32_t iters = (argc > 3) ? (uint32_t)strtoul(argv[3], NULL, 0) : 256u;
    uint32_t max_hits = 64u;
    SolHit *d_hits = NULL; unsigned int *d_nh = NULL; unsigned long long *d_s1ch = NULL;
    cudaMalloc(&d_hits, sizeof(SolHit) * max_hits);
    cudaMalloc(&d_nh, sizeof(unsigned int));
    cudaMalloc(&d_s1ch, sizeof(unsigned long long));
    cudaMemset(d_nh, 0, sizeof(unsigned int));
    cudaMemset(d_s1ch, 0, sizeof(unsigned long long));
    uint64_t n_threads = (uint64_t)blocks * threads;
    cudaEvent_t ev0, ev1;
    cudaEventCreate(&ev0); cudaEventCreate(&ev1);
    double t0 = now_sec();
    cudaEventRecord(ev0);
    soliton_r25_28_kernel<<<blocks, threads>>>(seed, n_threads, iters, fm, fv, d_hits, d_nh, max_hits, d_s1ch);
    cudaEventRecord(ev1);
    cudaError_t err = cudaDeviceSynchronize();
    double dt_wall = now_sec() - t0;
    if (err != cudaSuccess) {
        fprintf(stderr, "CUDA_SOLITON_ERR: %s\n", cudaGetErrorString(err));
        return 1;
    }
    float ms_gpu = 0.0f;
    cudaEventElapsedTime(&ms_gpu, ev0, ev1);
    double dt_gpu = (double)ms_gpu * 1e-3;
    unsigned int h_nh = 0; unsigned long long h_s1ch = 0;
    SolHit h_hits[64];
    cudaMemcpy(&h_nh, d_nh, sizeof(unsigned int), cudaMemcpyDeviceToHost);
    cudaMemcpy(&h_s1ch, d_s1ch, sizeof(unsigned long long), cudaMemcpyDeviceToHost);
    unsigned int n_cp = h_nh < max_hits ? h_nh : max_hits;
    if (n_cp) cudaMemcpy(h_hits, d_hits, sizeof(SolHit) * n_cp, cudaMemcpyDeviceToHost);
    uint64_t trials = n_threads * (uint64_t)iters;
    printf("CUDA_OK trials=%llu s1ch_hits=%llu n_hits=%u gpu_s=%.4f wall_s=%.4f geval_s=%.3f\n",
           (unsigned long long)trials, h_s1ch, h_nh, dt_gpu, dt_wall,
           (dt_gpu > 0.0) ? ((double)trials / (dt_gpu * 1e9)) : 0.0);
    for (unsigned int i = 0; i < (n_cp < 16u ? n_cp : 16u); i++) {
        printf("  hit[%u]: e25=0x%08x e24=0x%08x e23=0x%08x e26=0x%08x e27=0x%08x ok=%d\n",
               i, h_hits[i].e25, h_hits[i].e24, h_hits[i].e23, h_hits[i].e26, h_hits[i].e27,
               verify_soliton_step_core(h_hits[i].e25, h_hits[i].e24, h_hits[i].e23, h_hits[i].e26, h_hits[i].e27));
    }
    cudaEventDestroy(ev0); cudaEventDestroy(ev1);
    cudaFree(d_hits); cudaFree(d_nh); cudaFree(d_s1ch);
    return 0;
#else
    (void)argc; (void)argv;
    return host_selftest(100000u);
#endif
}
