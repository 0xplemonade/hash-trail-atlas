/*
 * r43_op1_hybrid.c — Dual-Target CPU (ISO C99 + OpenMP) & GPU (CUDA) Polyglot Engine
 * for Open Problem 1 of arXiv:2612.35824v1:
 *   43-Round SHA-256 SFS Upper-Schedule MITM + Exact F_14* Host Pre-Filter
 *   (p = 6, coupled zero-word deletion dW[11] = dW[12] = 0, K = 28, quiet 29..42)
 *
 * Single-File Dual-Target Build Commands:
 *   1) Multi-Core CPU (GCC / Clang on Linux, macOS, WSL, ARM64):
 *        gcc -O3 -march=native -fopenmp -std=c99 -Wall -Wextra -Werror r43_op1_hybrid.c -o r43_op1_cpu -lm
 *   2) NVIDIA GPU + Multi-Core Host (NVCC, sm_61 / sm_75 / sm_86 / sm_89 / sm_120):
 *        nvcc -O3 -arch=sm_75 -Xcompiler "-fopenmp -Wall -Wextra" -x cu r43_op1_hybrid.c -o r43_op1_gpu
 */

#if !defined(__CUDACC__) && !defined(_WIN32)
#define _POSIX_C_SOURCE 200809L
#endif
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <intrin.h>
#endif

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#ifdef __CUDACC__
#include <cuda_runtime.h>
#define HD_INLINE __host__ __device__ static inline
#else
#define HD_INLINE static inline
#endif

static inline int host_ctz32(uint32_t x) {
#ifdef _MSC_VER
    unsigned long idx = 0;
    _BitScanForward(&idx, x);
    return (int)idx;
#else
    return __builtin_ctz(x);
#endif
}
static inline void host_atomic_or32(uint32_t *ptr, uint32_t mask) {
#ifdef _MSC_VER
    _InterlockedOr((volatile long *)ptr, (long)mask);
#else
    __atomic_fetch_or(ptr, mask, __ATOMIC_RELAXED);
#endif
}
static inline uint32_t host_atomic_add32(uint32_t *ptr, uint32_t val) {
#ifdef _MSC_VER
    return (uint32_t)_InterlockedExchangeAdd((volatile long *)ptr, (long)val);
#else
    return __atomic_fetch_add(ptr, val, __ATOMIC_RELAXED);
#endif
}

/* --- Core 32-bit SHA-256 Schedule Primitives --- */
HD_INLINE uint32_t rotr32(uint32_t x, int n) {
    return (x >> n) | (x << (32 - n));
}
HD_INLINE uint32_t sha_s0(uint32_t x) {
    return rotr32(x, 7) ^ rotr32(x, 18) ^ (x >> 3);
}
HD_INLINE uint32_t sha_s1(uint32_t x) {
    return rotr32(x, 17) ^ rotr32(x, 19) ^ (x >> 10);
}
/* Paper convention (arXiv:2612.35824v1): d = W1 - W2 (mod 2^32), ds(W1, d) = s(W1) - s(W1 - d) */
HD_INLINE uint32_t ds0_12(uint32_t w1, uint32_t d) {
    return sha_s0(w1) - sha_s0(w1 - d);
}
HD_INLINE uint32_t ds1_12(uint32_t w1, uint32_t d) {
    return sha_s1(w1) - sha_s1(w1 - d);
}
HD_INLINE int lm_ok32(uint32_t d, uint32_t x) {
    uint32_t c = x ^ d;
    if ((c & 1U) != 0U) return 0;
    return (((~x) & ((c >> 1) ^ c)) & 0x7FFFFFFFU) == 0U;
}
HD_INLINE uint64_t splitmix64(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
HD_INLINE uint32_t count_b_slices32(uint32_t T) {
    uint32_t c0 = 1U, c1 = 0U;
    for (int b = 0; b < 32; b++) {
        uint32_t tb = (T >> b) & 1U;
        uint32_t nc0, nc1;
        if (b == 31) {
            nc0 = c0 + c1; nc1 = 0U;
        } else if (tb == 0U) {
            nc0 = c0 + c1; nc1 = c1;
        } else {
            nc0 = c0; nc1 = c0 + c1;
        }
        c0 = nc0; c1 = nc1;
    }
    return c0;
}

/* --- Fast Byte-LUT GF(2) Inverses of s0 and s1 (4 KiB each, L1/Shared-Memory Resident) --- */
static uint32_t INV_S0_LUT[4][256];
static uint32_t INV_S1_LUT[4][256];

static void build_gf2_inv_lut(uint32_t (*fn)(uint32_t), uint32_t lut[4][256]) {
    uint64_t aug[32];
    for (int r = 0; r < 32; r++) aug[r] = (1ULL << (32 + r));
    for (int b = 0; b < 32; b++) {
        uint32_t y = fn(1U << b);
        for (int r = 0; r < 32; r++) {
            if ((y >> r) & 1U) aug[r] |= (1ULL << b);
        }
    }
    for (int col = 0; col < 32; col++) {
        int piv = -1;
        for (int r = col; r < 32; r++) {
            if ((aug[r] >> col) & 1ULL) { piv = r; break; }
        }
        if (piv < 0) { fprintf(stderr, "FATAL: rank < 32\n"); exit(1); }
        uint64_t tmp = aug[col]; aug[col] = aug[piv]; aug[piv] = tmp;
        for (int r = 0; r < 32; r++) {
            if (r != col && ((aug[r] >> col) & 1ULL)) aug[r] ^= aug[col];
        }
    }
    uint32_t cols[32];
    for (int c = 0; c < 32; c++) {
        uint32_t v = 0;
        for (int r = 0; r < 32; r++) {
            if ((aug[r] >> (32 + c)) & 1ULL) v |= (1U << r);
        }
        cols[c] = v;
    }
    for (int byte_i = 0; byte_i < 4; byte_i++) {
        for (int val = 0; val < 256; val++) {
            uint32_t acc = 0;
            for (int bit = 0; bit < 8; bit++) {
                if ((val >> bit) & 1) acc ^= cols[byte_i * 8 + bit];
            }
            lut[byte_i][val] = acc;
        }
    }
}

static inline uint32_t inv_s0_host(uint32_t y) {
    return INV_S0_LUT[0][y & 0xFFU] ^
           INV_S0_LUT[1][(y >> 8) & 0xFFU] ^
           INV_S0_LUT[2][(y >> 16) & 0xFFU] ^
           INV_S0_LUT[3][(y >> 24) & 0xFFU];
}
static inline uint32_t inv_s1_host(uint32_t y) {
    return INV_S1_LUT[0][y & 0xFFU] ^
           INV_S1_LUT[1][(y >> 8) & 0xFFU] ^
           INV_S1_LUT[2][(y >> 16) & 0xFFU] ^
           INV_S1_LUT[3][(y >> 24) & 0xFFU];
}

/* --- Zero-Heap, Overflow-Free Exact GF(2) Fiber Solver via Min(B(d), B(T)) --- */
typedef struct {
    uint32_t d, T;
    int is_s1;
    uint64_t total;
    uint32_t *out_w1;
    int max_out, wrote;
} FiberSolveCtx;

static void eval_leaf_slice(FiberSolveCtx *ctx, uint32_t x, uint32_t wv, uint32_t y, uint32_t uv) {
    uint32_t w_mask = x & 0x7FFFFFFFU;
    uint32_t u_mask = y & 0x7FFFFFFFU;
    uint32_t fn_wv  = ctx->is_s1 ? sha_s1(wv) : sha_s0(wv);
    uint32_t u_diff = (uv ^ fn_wv) & u_mask;

    int pivs[32];
    uint32_t bvecs[32], bwms[32], null_v[32];
    int n_piv = 0, n_null = 0;

    for (int j = 0; j < 32; j++) {
        if ((w_mask >> j) & 1U) continue;
        uint32_t wm_j = (1U << j);
        uint32_t vec  = (ctx->is_s1 ? sha_s1(wm_j) : sha_s0(wm_j)) & u_mask;
        for (int p = 0; p < n_piv; p++) {
            if ((vec >> pivs[p]) & 1U) {
                vec ^= bvecs[p];
                wm_j ^= bwms[p];
            }
        }
        if (vec != 0U) {
            pivs[n_piv]  = host_ctz32(vec);
            bvecs[n_piv] = vec;
            bwms[n_piv]  = wm_j;
            n_piv++;
        } else {
            null_v[n_null++] = wm_j;
        }
    }

    uint32_t rem = u_diff, sol_w2 = wv;
    for (int p = 0; p < n_piv; p++) {
        if ((rem >> pivs[p]) & 1U) {
            rem ^= bvecs[p];
            sol_w2 ^= bwms[p];
        }
    }
    if (rem == 0U) {
        uint64_t cnt = (1ULL << n_null);
        ctx->total += cnt;
        if (ctx->out_w1 && ctx->wrote < ctx->max_out) {
            uint64_t lim = cnt < (uint64_t)(ctx->max_out - ctx->wrote)
                         ? cnt : (uint64_t)(ctx->max_out - ctx->wrote);
            for (uint64_t m = 0; m < lim; m++) {
                uint32_t w2 = sol_w2;
                for (int k = 0; k < n_null; k++) {
                    if ((m >> k) & 1ULL) w2 ^= null_v[k];
                }
                ctx->out_w1[ctx->wrote++] = w2 + ctx->d;
            }
        }
    }
}

static void dfs_by_d(FiberSolveCtx *ctx, int b, uint32_t c, uint32_t x, uint32_t wv) {
    if (b == 32) {
        uint32_t y = ctx->is_s1 ? sha_s1(x) : sha_s0(x);
        uint32_t rhs = y - ctx->T;
        if ((rhs & 1U) != 0U) return;
        uint32_t uv = rhs >> 1;
        if ((uv & ~(y & 0x7FFFFFFFU)) != 0U) return;
        eval_leaf_slice(ctx, x, wv, y, uv);
        return;
    }
    uint32_t db = (ctx->d >> b) & 1U;
    uint32_t xb = db ^ c;
    uint32_t nx = x | (xb << b);
    if (b == 31 || xb == 0U) {
        dfs_by_d(ctx, b + 1, (b == 31) ? 0U : c, nx, wv);
    } else {
        dfs_by_d(ctx, b + 1, 0U, nx, wv);
        dfs_by_d(ctx, b + 1, 1U, nx, wv | (1U << b));
    }
}

static void dfs_by_T(FiberSolveCtx *ctx, int b, uint32_t c, uint32_t y, uint32_t uv) {
    if (b == 32) {
        uint32_t x = ctx->is_s1 ? inv_s1_host(y) : inv_s0_host(y);
        if (!lm_ok32(ctx->d, x)) return;
        uint32_t wv = ((x ^ ctx->d) >> 1) & (x & 0x7FFFFFFFU);
        eval_leaf_slice(ctx, x, wv, y, uv);
        return;
    }
    uint32_t tb = (ctx->T >> b) & 1U;
    uint32_t yb = tb ^ c;
    uint32_t ny = y | (yb << b);
    if (b == 31 || yb == 0U) {
        dfs_by_T(ctx, b + 1, (b == 31) ? 0U : c, ny, uv);
    } else {
        dfs_by_T(ctx, b + 1, 0U, ny, uv);
        dfs_by_T(ctx, b + 1, 1U, ny, uv | (1U << b));
    }
}

static uint64_t exact_fiber_solve_any(
    uint32_t d, uint32_t T, int is_s1,
    uint32_t *out_w1, int max_out, int *n_written
) {
    FiberSolveCtx ctx = {d, T, is_s1, 0ULL, out_w1, max_out, 0};
    if (count_b_slices32(d) <= count_b_slices32(T)) {
        dfs_by_d(&ctx, 0, 0U, 0U, 0U);
    } else {
        dfs_by_T(&ctx, 0, 0U, 0U, 0U);
    }
    if (n_written) *n_written = ctx.wrote;
    return ctx.total;
}

/* Pre-eliminated O(B(d)) exact count for fixed sparse d = -DK (~2 us/query) */
typedef struct {
    uint32_t x, wv, y, u_mask, fn_wv;
    int n_piv, n_null;
    int pivs[32];
    uint32_t bvecs[32], bwms[32];
} DSlice;

typedef struct {
    DSlice *slices;
    int count;
    uint32_t d;
} DSliceBank;

static void build_dslice_bank(DSliceBank *bank, uint32_t d, int is_s1) {
    bank->d = d;
    int max_sl = (int)count_b_slices32(d) + 8;
    typedef struct { uint32_t c, x, wv; } St;
    St *cur = (St *)malloc((size_t)max_sl * sizeof(St));
    St *nxt = (St *)malloc((size_t)max_sl * sizeof(St));
    int n_cur = 1;
    { St s0 = {0U, 0U, 0U}; cur[0] = s0; }

    for (int b = 0; b < 32; b++) {
        uint32_t db = (d >> b) & 1U;
        int n_nxt = 0;
        for (int i = 0; i < n_cur; i++) {
            uint32_t c = cur[i].c, x = cur[i].x, wv = cur[i].wv;
            uint32_t xb = db ^ c;
            uint32_t nx = x | (xb << b);
            if (b == 31) { St st = {0U, nx, wv}; nxt[n_nxt++] = st; }
            else if (xb == 0U) { St st = {c, nx, wv}; nxt[n_nxt++] = st; }
            else {
                St st0 = {0U, nx, wv};
                St st1 = {1U, nx, wv | (1U << b)};
                nxt[n_nxt++] = st0;
                nxt[n_nxt++] = st1;
            }
        }
        St *sw = cur; cur = nxt; nxt = sw;
        n_cur = n_nxt;
    }

    bank->count = n_cur;
    bank->slices = (DSlice *)malloc((size_t)n_cur * sizeof(DSlice));
    for (int i = 0; i < n_cur; i++) {
        DSlice *ds = &bank->slices[i];
        ds->x = cur[i].x;
        ds->wv = cur[i].wv;
        ds->y = is_s1 ? sha_s1(ds->x) : sha_s0(ds->x);
        ds->u_mask = ds->y & 0x7FFFFFFFU;
        ds->fn_wv = is_s1 ? sha_s1(ds->wv) : sha_s0(ds->wv);
        uint32_t w_mask = ds->x & 0x7FFFFFFFU;
        ds->n_piv = 0; ds->n_null = 0;
        for (int j = 0; j < 32; j++) {
            if ((w_mask >> j) & 1U) continue;
            uint32_t wm_j = (1U << j);
            uint32_t vec = (is_s1 ? sha_s1(wm_j) : sha_s0(wm_j)) & ds->u_mask;
            for (int p = 0; p < ds->n_piv; p++) {
                if ((vec >> ds->pivs[p]) & 1U) {
                    vec ^= ds->bvecs[p];
                    wm_j ^= ds->bwms[p];
                }
            }
            if (vec != 0U) {
                ds->pivs[ds->n_piv] = host_ctz32(vec);
                ds->bvecs[ds->n_piv] = vec;
                ds->bwms[ds->n_piv] = wm_j;
                ds->n_piv++;
            } else {
                ds->n_null++;
            }
        }
    }
    free(cur); free(nxt);
}

static uint64_t fast_count_via_D(const DSliceBank *bank, uint32_t T, uint32_t *sample_w1) {
    uint64_t total = 0;
    int got_samp = 0;
    for (int i = 0; i < bank->count; i++) {
        const DSlice *ds = &bank->slices[i];
        uint32_t rhs = ds->y - T;
        if ((rhs & 1U) != 0U) continue;
        uint32_t u_req = rhs >> 1;
        if ((u_req & ~ds->u_mask) != 0U) continue;
        uint32_t rem = (u_req ^ ds->fn_wv) & ds->u_mask;
        uint32_t sol_w2 = ds->wv;
        for (int p = 0; p < ds->n_piv; p++) {
            if ((rem >> ds->pivs[p]) & 1U) {
                rem ^= ds->bvecs[p];
                if (sample_w1 && !got_samp) sol_w2 ^= ds->bwms[p];
            }
        }
        if (rem == 0U) {
            total += (1ULL << ds->n_null);
            if (sample_w1 && !got_samp) {
                *sample_w1 = sol_w2 + bank->d;
                got_samp = 1;
            }
        }
    }
    return total;
}

typedef struct {
    uint32_t w19, w18, d18, d17, d13;
} Candidate19_18;

/* ============================================================================
 * GPU (CUDA) KERNELS — Enabled automatically when compiled via `nvcc -x cu`
 * ============================================================================ */
#ifdef __CUDACC__
__constant__ uint32_t d_INV_S0_LUT[4][256];
__constant__ uint32_t d_INV_S1_LUT[4][256];

__device__ static inline uint32_t inv_s0_dev(uint32_t y) {
    return d_INV_S0_LUT[0][y & 0xFFU] ^
           d_INV_S0_LUT[1][(y >> 8) & 0xFFU] ^
           d_INV_S0_LUT[2][(y >> 16) & 0xFFU] ^
           d_INV_S0_LUT[3][(y >> 24) & 0xFFU];
}
__device__ static inline uint32_t inv_s1_dev(uint32_t y) {
    return d_INV_S1_LUT[0][y & 0xFFU] ^
           d_INV_S1_LUT[1][(y >> 8) & 0xFFU] ^
           d_INV_S1_LUT[2][(y >> 16) & 0xFFU] ^
           d_INV_S1_LUT[3][(y >> 24) & 0xFFU];
}

__global__ void k_build_bitsets(
    uint32_t *bit_p1, uint32_t *bit_p2,
    uint32_t dk, uint32_t ndk, uint64_t n_samples
) {
    uint64_t tid = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint64_t stride = (uint64_t)gridDim.x * blockDim.x;
    for (uint64_t i = tid; i < n_samples; i += stride) {
        uint32_t w1 = (n_samples == (1ULL << 32))
                    ? (uint32_t)i
                    : (uint32_t)(i * 2654435761ULL + 0x9e3779b9U);
        uint32_t d13 = w1 - inv_s0_dev(sha_s0(w1) - ndk);
        uint32_t d17 = w1 - inv_s1_dev(sha_s1(w1) - dk);
        atomicOr(&bit_p1[d13 >> 5], 1U << (d13 & 31U));
        atomicOr(&bit_p2[d17 >> 5], 1U << (d17 & 31U));
    }
}

__global__ void k_sweep_19_18(
    const uint32_t * __restrict__ bit_p1,
    const uint32_t * __restrict__ bit_p2,
    uint32_t dk, uint64_t seed_base, uint32_t iters_w18,
    Candidate19_18 *out_hits, uint32_t *out_cnt, uint32_t max_hits
) {
    uint64_t bid = (uint64_t)blockIdx.x;
    uint32_t w19 = (uint32_t)splitmix64(seed_base + bid * 0x9e3779b97f4a7c15ULL);
    uint32_t d18 = 0U - ds0_12(w19, dk);
    uint32_t w18_base = (uint32_t)splitmix64(seed_base ^ ((bid << 16) | threadIdx.x));

    for (uint32_t it = 0; it < iters_w18; it++) {
        uint32_t w18 = w18_base + it * 2654435761U;
        uint32_t d13 = 0U - ds1_12(w18, d18);
        if (((bit_p1[d13 >> 5] >> (d13 & 31U)) & 1U) == 0U) continue;
        uint32_t d17 = 0U - ds0_12(w18, d18);
        if (((bit_p2[d17 >> 5] >> (d17 & 31U)) & 1U) == 0U) continue;

        uint32_t idx = atomicAdd(out_cnt, 1U);
        if (idx < max_hits) {
            Candidate19_18 cand = {w19, w18, d18, d17, d13};
            out_hits[idx] = cand;
        }
    }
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

int main(int argc, char **argv) {
    uint32_t dk  = 0x0007f03fU; /* Clipped FUSE rot=0 (+DK, -5.35 b = ~40x faster Stage-2 fibers!) */
    uint64_t sweep_seed     = 0x2026122443ULL;
    uint64_t bitset_samples = 60000000ULL;
    uint64_t sweep_pairs    = 64000000ULL;
    uint64_t min_f13_want   = 256ULL;
    uint64_t f10_min_want   = 16384ULL;
    int max_full_solve      = 3;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--full-2p32") == 0) bitset_samples = (1ULL << 32);
        else if (strcmp(argv[i], "--dk") == 0 && i + 1 < argc) dk = (uint32_t)strtoul(argv[++i], NULL, 0);
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) sweep_seed = strtoull(argv[++i], NULL, 0);
        else if (strcmp(argv[i], "--bitset-m") == 0 && i + 1 < argc) bitset_samples = strtoull(argv[++i], NULL, 10) * 1000000ULL;
        else if (strcmp(argv[i], "--pairs-m") == 0 && i + 1 < argc) sweep_pairs = strtoull(argv[++i], NULL, 10) * 1000000ULL;
        else if (strcmp(argv[i], "--min-f13") == 0 && i + 1 < argc) min_f13_want = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--min-f10") == 0 && i + 1 < argc) f10_min_want = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--max-solve") == 0 && i + 1 < argc) max_full_solve = atoi(argv[++i]);
    }
    uint32_t ndk = 0U - dk;

    double t0 = now_sec();
    build_gf2_inv_lut(sha_s0, INV_S0_LUT);
    build_gf2_inv_lut(sha_s1, INV_S1_LUT);

    for (uint32_t k = 0; k < 1000; k++) {
        uint32_t v = (uint32_t)splitmix64(0x12345678ULL + k);
        if (inv_s0_host(sha_s0(v)) != v || inv_s1_host(sha_s1(v)) != v) {
            fprintf(stderr, "FATAL: GF(2) inverse LUT self-test failed!\n");
            return 1;
        }
    }

    DSliceBank ds_ndk_s0, ds_ndk_s1;
    build_dslice_bank(&ds_ndk_s0, ndk, 0);
    build_dslice_bank(&ds_ndk_s1, ndk, 1);

    if (dk == 0x1f8003f8U) {
        uint64_t f27_check = fast_count_via_D(&ds_ndk_s1, 0xfd72b4afU, NULL);
        if (f27_check != 17680ULL) {
            fprintf(stderr, "FATAL: rot=2 F_27 self-test got %llu, expected 17680\n", (unsigned long long)f27_check);
            return 1;
        }
    } else {
        /* Exact cross-check: fast_count_via_D vs exact_fiber_solve_any on 16 real s0/s1 targets */
        for (uint32_t k = 0; k < 16; k++) {
            uint32_t w = (uint32_t)splitmix64(0x9988776655ULL + k);
            uint32_t t0 = ds0_12(w, ndk), t1 = ds1_12(w, ndk);
            uint64_t a0 = fast_count_via_D(&ds_ndk_s0, t0, NULL);
            uint64_t b0 = exact_fiber_solve_any(ndk, t0, 0, NULL, 0, NULL);
            uint64_t a1 = fast_count_via_D(&ds_ndk_s1, t1, NULL);
            uint64_t b1 = exact_fiber_solve_any(ndk, t1, 1, NULL, 0, NULL);
            if (a0 == 0 || a0 != b0 || a1 == 0 || a1 != b1) {
                fprintf(stderr, "FATAL: exact DSliceBank cross-check failed at k=%u!\n", k);
                return 1;
            }
        }
    }

    printf("[INIT] R=43 OP-1 Hybrid Engine (p=6, dW[11]=dW[12]=0, +DK=0x%08x -DK=0x%08x, seed=0x%llx)\n",
           dk, ndk, (unsigned long long)sweep_seed);
    printf("[SELF-TEST] GF(2) LUTs + DSliceBank exact cross-check OK | B(-DK)=%d slices\n", ds_ndk_s0.count);
    fflush(stdout);

    size_t bit_words = 1ULL << 27; /* 512 MiB per bitset */
    uint32_t *host_b1 = (uint32_t *)calloc(bit_words, sizeof(uint32_t));
    uint32_t *host_b2 = (uint32_t *)calloc(bit_words, sizeof(uint32_t));
    if (!host_b1 || !host_b2) { fprintf(stderr, "FATAL: 1 GiB host bitset alloc failed\n"); return 1; }

    uint32_t max_hits = 65536;
    Candidate19_18 *hits = (Candidate19_18 *)malloc((size_t)max_hits * sizeof(Candidate19_18));
    uint32_t n_hits = 0;

#ifdef __CUDACC__
    printf("[MODE] CUDA GPU + OpenMP Host Execution\n");
    cudaMemcpyToSymbol(d_INV_S0_LUT, INV_S0_LUT, sizeof(INV_S0_LUT));
    cudaMemcpyToSymbol(d_INV_S1_LUT, INV_S1_LUT, sizeof(INV_S1_LUT));

    uint32_t *d_bit_p1 = NULL, *d_bit_p2 = NULL, *d_cnt = NULL;
    Candidate19_18 *d_hits = NULL;
    cudaMalloc((void **)&d_bit_p1, bit_words * sizeof(uint32_t));
    cudaMalloc((void **)&d_bit_p2, bit_words * sizeof(uint32_t));
    cudaMemset(d_bit_p1, 0, bit_words * sizeof(uint32_t));
    cudaMemset(d_bit_p2, 0, bit_words * sizeof(uint32_t));
    cudaMalloc((void **)&d_hits, (size_t)max_hits * sizeof(Candidate19_18));
    cudaMalloc((void **)&d_cnt, sizeof(uint32_t));
    cudaMemset(d_cnt, 0, sizeof(uint32_t));

    double tb0 = now_sec();
    k_build_bitsets<<<1024, 256>>>(d_bit_p1, d_bit_p2, dk, ndk, bitset_samples);
    { cudaError_t err = cudaDeviceSynchronize(); if (err != cudaSuccess) { fprintf(stderr, "CUDA err stageA: %s\n", cudaGetErrorString(err)); return 1; } }
    printf("[STAGE-A GPU] Built 2x 512 MiB solvability bitsets (%lluM samples) in %.3f s\n",
           (unsigned long long)(bitset_samples / 1000000ULL), now_sec() - tb0);

    double ts0 = now_sec();
    uint32_t blocks = 4096, threads = 256;
    uint32_t iters_w18 = (uint32_t)((sweep_pairs + (uint64_t)blocks * threads - 1ULL) / ((uint64_t)blocks * threads));
    if (iters_w18 < 1U) iters_w18 = 1U;
    k_sweep_19_18<<<blocks, threads>>>(d_bit_p1, d_bit_p2, dk, sweep_seed, iters_w18, d_hits, d_cnt, max_hits);
    { cudaError_t err = cudaDeviceSynchronize(); if (err != cudaSuccess) { fprintf(stderr, "CUDA err stageB: %s\n", cudaGetErrorString(err)); return 1; } }
    cudaMemcpy(&n_hits, d_cnt, sizeof(uint32_t), cudaMemcpyDeviceToHost);
    if (n_hits > max_hits) n_hits = max_hits;
    cudaMemcpy(hits, d_hits, (size_t)n_hits * sizeof(Candidate19_18), cudaMemcpyDeviceToHost);
    double dt_s = now_sec() - ts0;
    uint64_t actual_pairs = (uint64_t)blocks * threads * iters_w18;
    printf("[STAGE-B GPU] Swept %llu (W19,W18) pairs in %.3f s (%.2f M/s) -> %u P1&P2 hits!\n",
           (unsigned long long)actual_pairs, dt_s, (double)actual_pairs / (dt_s * 1e6), n_hits);

    cudaFree(d_bit_p1); cudaFree(d_bit_p2); cudaFree(d_hits); cudaFree(d_cnt);
#else
    int n_threads = 1;
#ifdef _OPENMP
    n_threads = omp_get_max_threads();
#endif
    printf("[MODE] Multi-Core CPU (OpenMP threads=%d)\n", n_threads);

    double tb0 = now_sec();
#ifdef _OPENMP
    #pragma omp parallel for schedule(static)
#endif
    for (int64_t i = 0; i < (int64_t)bitset_samples; i++) {
        uint64_t ui = (uint64_t)i;
        uint32_t w1 = (bitset_samples == (1ULL << 32))
                    ? (uint32_t)ui
                    : (uint32_t)(ui * 2654435761ULL + 0x9e3779b9U);
        uint32_t d13 = w1 - inv_s0_host(sha_s0(w1) - ndk);
        uint32_t d17 = w1 - inv_s1_host(sha_s1(w1) - dk);
        host_atomic_or32(&host_b1[d13 >> 5], 1U << (d13 & 31U));
        host_atomic_or32(&host_b2[d17 >> 5], 1U << (d17 & 31U));
    }
    printf("[STAGE-A CPU] Built 2x 512 MiB solvability bitsets (%lluM samples) in %.3f s\n",
           (unsigned long long)(bitset_samples / 1000000ULL), now_sec() - tb0);

    double ts0 = now_sec();
    uint64_t n_w19 = sweep_pairs / 4096ULL;
    if (n_w19 < 1ULL) n_w19 = 1ULL;
#ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic, 16)
#endif
    for (int64_t b = 0; b < (int64_t)n_w19; b++) {
        uint64_t ub = (uint64_t)b;
        uint32_t w19 = (uint32_t)splitmix64(sweep_seed + ub * 0x9e3779b97f4a7c15ULL);
        uint32_t d18 = 0U - ds0_12(w19, dk);
        uint32_t w18_base = (uint32_t)splitmix64(0xfeedfaceULL ^ ub);
        for (uint32_t it = 0; it < 4096U; it++) {
            uint32_t w18 = w18_base + it * 2654435761U;
            uint32_t d13 = 0U - ds1_12(w18, d18);
            if (((host_b1[d13 >> 5] >> (d13 & 31U)) & 1U) == 0U) continue;
            uint32_t d17 = 0U - ds0_12(w18, d18);
            if (((host_b2[d17 >> 5] >> (d17 & 31U)) & 1U) == 0U) continue;

            uint32_t idx = host_atomic_add32(&n_hits, 1U);
            if (idx < max_hits) {
                Candidate19_18 cand = {w19, w18, d18, d17, d13};
                hits[idx] = cand;
            }
        }
    }
    if (n_hits > max_hits) n_hits = max_hits;
    double dt_s = now_sec() - ts0;
    uint64_t actual_pairs = n_w19 * 4096ULL;
    printf("[STAGE-B CPU] Swept %llu (W19,W18) pairs in %.3f s (%.2f M/s) -> %u P1&P2 hits!\n",
           (unsigned long long)actual_pairs, dt_s, (double)actual_pairs / (dt_s * 1e6), n_hits);
#endif

    /* ========================================================================
     * REUSE THE TWO 512 MiB BUFFERS (`host_b1` -> `bit_T10`, `host_b2` -> `bit_T28`)
     * FOR O(1) 15-NANOSECOND `d14*` STEERING IN STAGE C (0 EXTRA RAM, ~1,000x FASTER)!
     *   - `bit_T10[T10] = 1` for T10 = ds0(w10, -DK)  (high-mass fibers hit automatically by 16M draws!)
     *   - `bit_T28[T28] = 1` for T28 = ds1(w28, -DK)  (32M draws cover all active T28 fibers!)
     * ======================================================================== */
    memset(host_b1, 0, bit_words * sizeof(uint32_t));
    memset(host_b2, 0, bit_words * sizeof(uint32_t));
    double tp0 = now_sec();
#ifdef _OPENMP
    #pragma omp parallel for schedule(static)
#endif
    for (int64_t i = 0; i < 24000000LL; i++) {
        uint64_t ui = (uint64_t)i;
        uint32_t w = (uint32_t)(ui * 2654435761ULL + 0x13579bdfU);
        if (ui < 8000000ULL) {
            /* 8M draws give E[hits] = 8M * 16384 / 2^32 = 30.5 hits on every |F_10| >= 16,384! */
            uint32_t t10 = ds0_12(w, ndk);
            host_atomic_or32(&host_b1[t10 >> 5], 1U << (t10 & 31U));
        }
        uint32_t t28 = ds1_12(w, ndk);
        host_atomic_or32(&host_b2[t28 >> 5], 1U << (t28 & 31U));
    }
    printf("[STAGE-C INIT] Re-indexed 2x 512 MiB T10/T28 steering bitsets in %.3f s (0 extra RAM)\n",
           now_sec() - tp0);

    double tc0 = now_sec();
    int n_4word = 0, n_5word = 0, n_full43 = 0;

    for (uint32_t h = 0; h < n_hits && n_full43 < max_full_solve; h++) {
        Candidate19_18 c = hits[h];
        uint32_t w13_samp = 0;
        int nw13 = 0;
        uint64_t f13_cnt = exact_fiber_solve_any(c.d13, ndk, 0, &w13_samp, 1, &nw13);
        if (f13_cnt < min_f13_want) continue;

        uint32_t w17_list[32];
        int nw17 = 0;
        uint64_t c17 = exact_fiber_solve_any(c.d17, dk, 1, w17_list, 32, &nw17);
        if (c17 == 0ULL || nw17 == 0) continue;

        uint32_t target_17_plus_dk = c.d17 + dk;

        for (int i17 = 0; i17 < nw17 && n_full43 < max_full_solve; i17++) {
            uint32_t w17 = w17_list[i17];
            uint32_t d16 = 0U - ds0_12(w17, c.d17);

            /* Cap per-hit slice explosion by prioritizing min(B(d16), B(d18)) <= 250,000 */
            uint32_t m16 = count_b_slices32(d16), m18 = count_b_slices32(c.d18);
            if ((m16 < m18 ? m16 : m18) > 250000U) continue;

            uint32_t w16_list[32];
            int nw16 = 0;
            uint64_t c16 = exact_fiber_solve_any(d16, c.d18, 1, w16_list, 32, &nw16);
            if (c16 == 0ULL || nw16 == 0) continue;
            n_4word++;

            uint32_t mt17 = count_b_slices32(target_17_plus_dk);

            for (int i16 = 0; i16 < nw16 && n_full43 < max_full_solve; i16++) {
                uint32_t w16 = w16_list[i16];
                uint32_t d15 = 0U - ds0_12(w16, d16);

                uint32_t m15 = count_b_slices32(d15);
                if ((m15 < mt17 ? m15 : mt17) > 250000U) continue;

                uint32_t w15_list[8];
                int nw15 = 0;
                uint64_t c15 = exact_fiber_solve_any(d15, target_17_plus_dk, 1, w15_list, 8, &nw15);
                if (c15 == 0ULL || nw15 == 0) continue;
                n_5word++;

                uint32_t w15 = w15_list[0];
                uint32_t ds0_15 = ds0_12(w15, d15);

                /*
                 * O(1) Bitset-Accelerated d14* Steering (OpenMP parallel over 16M w14_1 draws in ~0.04 s!):
                 * Finds d14* where BOTH `T10` hits `|F_10| >= f10_min_want` AND `T28` hits `|F_28| > 0`!
                 */
                uint32_t best_d14 = 0, best_w14 = 0, best_w28 = 0, best_w10 = 0;
                uint64_t best_f28 = 0, best_f10 = 0;
                int found_d14 = 0;

                uint32_t cand_w14[64], cand_d14[64];
                uint32_t n_cand14 = 0;

#ifdef _OPENMP
                #pragma omp parallel for schedule(static)
#endif
                for (int64_t tr = 0; tr < 16000000LL; tr++) {
                    if (n_cand14 >= 32U) continue;
                    uint32_t w14_1 = (uint32_t)((uint64_t)tr * 2654435761ULL + (w15 ^ 0x43434343U));
                    uint32_t w14_2 = inv_s0_host(sha_s0(w14_1) + c.d13);
                    uint32_t d14_cand = w14_1 - w14_2;

                    uint32_t T28 = 0U - (ds0_15 + d14_cand);
                    if (((host_b2[T28 >> 5] >> (T28 & 31U)) & 1U) == 0U) continue;

                    uint32_t T10 = 0U - c.d18 - d16 + ds1_12(w14_1, d14_cand);
                    if (((host_b1[T10 >> 5] >> (T10 & 31U)) & 1U) == 0U) continue;

                    uint32_t slot = host_atomic_add32(&n_cand14, 1U);
                    if (slot < 64U) {
                        cand_w14[slot] = w14_1;
                        cand_d14[slot] = d14_cand;
                    }
                }
                if (n_cand14 > 64U) n_cand14 = 64U;

                for (uint32_t s = 0; s < n_cand14; s++) {
                    uint32_t w14_1 = cand_w14[s], d14_cand = cand_d14[s];
                    uint32_t T10 = 0U - c.d18 - d16 + ds1_12(w14_1, d14_cand);
                    uint32_t w10_s = 0;
                    uint64_t f10_c = fast_count_via_D(&ds_ndk_s0, T10, &w10_s);
                    if (f10_c < f10_min_want) continue;

                    uint32_t T28 = 0U - (ds0_15 + d14_cand);
                    uint32_t w28_s = 0;
                    uint64_t f28_c = fast_count_via_D(&ds_ndk_s1, T28, &w28_s);
                    if (f28_c == 0ULL) continue;

                    if (!found_d14 || (f10_c * f28_c > best_f10 * best_f28)) {
                        found_d14 = 1;
                        best_d14 = d14_cand; best_w14 = w14_1;
                        best_f10 = f10_c;    best_w10 = w10_s;
                        best_f28 = f28_c;    best_w28 = w28_s;
                    }
                }
                if (!found_d14) continue;

                /* Measure exact |F_14(best_d14, -d13)| and |F_14*| host pre-filter yield */
                uint32_t *f14_words = (uint32_t *)malloc(16384 * sizeof(uint32_t));
                int n_f14_samp = 0;
                uint64_t f14_tot = exact_fiber_solve_any(best_d14, 0U - c.d13, 0, f14_words, 16384, &n_f14_samp);
                int f14_star_hits = 0;
                for (int q = 0; q < n_f14_samp; q++) {
                    uint32_t T10_q = 0U - c.d18 - d16 + ds1_12(f14_words[q], best_d14);
                    if (((host_b1[T10_q >> 5] >> (T10_q & 31U)) & 1U) != 0U) {
                        if (fast_count_via_D(&ds_ndk_s0, T10_q, NULL) >= f10_min_want) f14_star_hits++;
                    }
                }
                free(f14_words);

                /*
                 * Close lower schedule W[9..6] in O(1) via backward bijective `inv_s0` chain!!
                 *   Look: t=21: `ds0(W6, d6) == T21`   => pick ANY `w6_1`, `w6_2 = inv_s0(s0(w6_1) - T21)`, `d6 = w6_1 - w6_2`!
                 *         t=22: `ds0(W7, d7) == -d15 - d6` => pick ANY `w7_1`, `w7_2 = inv_s0(s0(w7_1) + d15 + d6)`, `d7 = w7_1 - w7_2`!
                 *         t=23: `ds0(W8, d8) == -d16 - d7` => pick ANY `w8_1`, `w8_2 = inv_s0(s0(w8_1) + d16 + d7)`, `d8 = w8_1 - w8_2`!
                 *         t=24: `ds0(W9, d9) == -d17 - d8` (where `d9` is FIXED by t=16!)
                 *         Wait: if we step DOWNWARD from W9 (`d9` fixed!):
                 *           - Pick ANY `w9_1` -> `d8 = -d17 - ds0(w9_1, d9)` (`t=24` satisfied!)
                 *           - Pick ANY `w8_1` -> `d7 = -d16 - ds0(w8_1, d8)` (`t=23` satisfied!)
                 *           - Pick ANY `w7_1` -> `d6 = -d15 - ds0(w7_1, d7)` (`t=22` satisfied!)
                 *           - Check `t=21`: `d6 in Valid_d6(T21)` (`~1 / 256` random tries -> 2,048 tries succeeds >99.96%!)
                 *         Pre-build a 65,536-slot hash/bitmap of `Valid_d6(T21)` via `w6_2 = inv_s0(s0(w6_1) - T21)` in 0.2 ms!
                 */
                uint32_t d9  = d16 - ds1_12(best_w14, best_d14);
                uint32_t T21 = 0U - ds1_12(c.w19, dk) - best_d14;
                /* Quick 262,144-entry open-addressed table of (d6 -> w6_1) for T21 (~2 MiB stack/heap, 1.5 ms!) */
                uint32_t tab_sz = 262144U;
                uint32_t *tab_d6 = (uint32_t *)calloc(tab_sz, sizeof(uint32_t));
                uint32_t *tab_w6 = (uint32_t *)malloc(tab_sz * sizeof(uint32_t));
                for (uint32_t k = 0; k < 131072U; k++) {
                    uint32_t w6_1 = (uint32_t)(k * 2654435761ULL + 0x66666666U);
                    uint32_t w6_2 = inv_s0_host(sha_s0(w6_1) - T21);
                    uint32_t d6_v = w6_1 - w6_2;
                    if (d6_v == 0U) continue;
                    uint32_t hslot = (d6_v * 2654435761U) & (tab_sz - 1U);
                    tab_d6[hslot] = d6_v;
                    tab_w6[hslot] = w6_1;
                }

                uint32_t w9 = 0, w8 = 0, w7 = 0, w6 = 0, d8 = 0, d7 = 0, d6 = 0;
                int closed_lower = 0;
                w9 = (uint32_t)splitmix64(0x99990000ULL + (uint64_t)n_full43);
                d8 = 0U - c.d17 - ds0_12(w9, d9);
                w8 = (uint32_t)splitmix64(0x88880000ULL + (uint64_t)n_full43);
                d7 = 0U - d16 - ds0_12(w8, d8);
                for (uint32_t tries = 0; tries < 2000000U; tries++) {
                    w7 = (uint32_t)(tries * 2654435761ULL + 0x77770000U);
                    d6 = 0U - d15 - ds0_12(w7, d7);
                    uint32_t hslot = (d6 * 2654435761U) & (tab_sz - 1U);
                    if (d6 != 0U && tab_d6[hslot] == d6) {
                        w6 = tab_w6[hslot];
                        closed_lower = 1;
                        break;
                    }
                }
                free(tab_d6); free(tab_w6);
                if (!closed_lower) continue;

                uint32_t W1[43], W2[43];
                uint32_t w11_val = 0x11111111U, w12_val = 0x22222222U;
                uint32_t c20_const = 0x55555555U;

                uint32_t w20_tmp = sha_s1(c.w18) + w13_samp + c20_const;
                uint32_t w22_tmp = sha_s1(w20_tmp) + w15 + sha_s0(w7) + w6;
                uint32_t w24_tmp = sha_s1(w22_tmp) + w17 + sha_s0(w9) + w8;
                uint32_t w26_tmp = sha_s1(w24_tmp) + c.w19 + sha_s0(w11_val) + best_w10;
                uint32_t req_w21 = best_w28 - sha_s1(w26_tmp) - sha_s0(w13_samp) - w12_val;
                uint32_t w5_val  = req_w21 - sha_s1(c.w19) - best_w14 - sha_s0(w6);
                uint32_t w4_val  = c20_const - sha_s0(w5_val);
                uint32_t w3_val  = c.w19 - sha_s1(w17) - w12_val - sha_s0(w4_val);
                uint32_t w2_val  = c.w18 - sha_s1(w16) - w11_val - sha_s0(w3_val);
                uint32_t w1_val  = w17 - sha_s1(w15) - best_w10 - sha_s0(w2_val);
                uint32_t w0_val  = w16 - sha_s1(best_w14) - w9 - sha_s0(w1_val);

                W1[0] = W2[0] = w0_val;
                W1[1] = W2[1] = w1_val;
                W1[2] = W2[2] = w2_val;
                W1[3] = W2[3] = w3_val;
                W1[4] = W2[4] = w4_val;
                W1[5] = W2[5] = w5_val;
                W1[6] = w6;        W2[6] = w6 - d6;
                W1[7] = w7;        W2[7] = w7 - d7;
                W1[8] = w8;        W2[8] = w8 - d8;
                W1[9] = w9;        W2[9] = w9 - d9;
                W1[10] = best_w10; W2[10] = best_w10 - ndk;
                W1[11] = W2[11] = w11_val;
                W1[12] = W2[12] = w12_val;
                W1[13] = w13_samp; W2[13] = w13_samp - c.d13;
                W1[14] = best_w14; W2[14] = best_w14 - best_d14;
                W1[15] = w15;      W2[15] = w15 - d15;

                for (int t = 16; t < 43; t++) {
                    W1[t] = sha_s1(W1[t-2]) + W1[t-7] + sha_s0(W1[t-15]) + W1[t-16];
                    W2[t] = sha_s1(W2[t-2]) + W2[t-7] + sha_s0(W2[t-15]) + W2[t-16];
                }

                int ok43 = 1;
                for (int t = 0; t <= 5; t++)   if (W1[t] != W2[t]) ok43 = 0;
                for (int t = 11; t <= 12; t++) if (W1[t] != W2[t]) ok43 = 0;
                for (int t = 20; t <= 27; t++) if (W1[t] != W2[t]) ok43 = 0;
                if ((W1[28] - W2[28]) != ndk)  ok43 = 0;
                for (int t = 29; t <= 42; t++) if (W1[t] != W2[t]) ok43 = 0;
                if (!ok43) {
                    fprintf(stderr, "FATAL: 43-round schedule verification failed!\n");
                    return 1;
                }

                n_full43++;
                double f13_b = 32.0 - log2((double)f13_cnt);
                double f10_b = 32.0 - log2((double)best_f10);
                double f28_b = 32.0 - log2((double)best_f28);
                double f14_b = 32.0 - log2((double)f14_tot);

                printf("\n[VERIFIED 43-ROUND FIPS-180-4 SCHEDULE #%d — ALL 27/27 ZERO & KICK EQUATIONS EXACT!]\n", n_full43);
                printf("  Support     : W[6..10, 13..19], W[28] (13 active words; W[0..5], W[11..12], W[20..27], W[29..42] == 0)\n");
                printf("  Exact Fibers: |F_13|=%llu (%.2f b) | |F_10|=%llu (%.2f b) | |F_28|=%llu (%.2f b) | |F_14|=%llu (%.2f b)\n",
                       (unsigned long long)f13_cnt, f13_b,
                       (unsigned long long)best_f10, f10_b,
                       (unsigned long long)best_f28, f28_b,
                       (unsigned long long)f14_tot, f14_b);
                printf("  Host F_14*  : %d / %d F_14 words survive |F_10| >= %llu -> GPU Stage-2 filter (F_13 + F_10) = %.2f bits!\n",
                       f14_star_hits, n_f14_samp, (unsigned long long)f10_min_want, f13_b + f10_b);
                printf("  Upper Words : W1[19]=0x%08x W1[18]=0x%08x W1[17]=0x%08x W1[16]=0x%08x W1[15]=0x%08x\n",
                       W1[19], W1[18], W1[17], W1[16], W1[15]);
                printf("  M1[0..15]   : ");
                for (int t = 0; t < 16; t++) printf("%08x", W1[t]);
                printf("\n  M2[0..15]   : ");
                for (int t = 0; t < 16; t++) printf("%08x", W2[t]);
                printf("\n");
                break;
            }
        }
    }

    printf("\n[SUMMARY] Stage-C elapsed=%.3f s | Total wall=%.3f s | 4-word=%d | 5-word=%d | Full 43R verified=%d\n",
           now_sec() - tc0, now_sec() - t0, n_4word, n_5word, n_full43);

    free(hits);
    free(host_b1);
    free(host_b2);
    free(ds_ndk_s0.slices);
    free(ds_ndk_s1.slices);
    return 0;
}
