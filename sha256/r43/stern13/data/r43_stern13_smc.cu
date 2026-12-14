
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <cuda_runtime.h>

__device__ __constant__ uint32_t d_K[43] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u
};

__device__ __forceinline__ uint32_t rotr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
__device__ __forceinline__ uint32_t S0(uint32_t x) { return rotr(x,2) ^ rotr(x,13) ^ rotr(x,22); }
__device__ __forceinline__ uint32_t S1(uint32_t x) { return rotr(x,6) ^ rotr(x,11) ^ rotr(x,25); }
__device__ __forceinline__ uint32_t Ch(uint32_t x, uint32_t y, uint32_t z) { return (x & y) ^ ((~x) & z); }
__device__ __forceinline__ uint32_t Maj(uint32_t x, uint32_t y, uint32_t z) { return (x & y) ^ (x & z) ^ (y & z); }

__device__ __forceinline__ uint64_t splitmix64(uint64_t &x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

__device__ __forceinline__ void sha_step(uint32_t s[8], uint32_t w, int r) {
    uint32_t t1 = s[7] + S1(s[4]) + Ch(s[4], s[5], s[6]) + d_K[r] + w;
    uint32_t t2 = S0(s[0]) + Maj(s[0], s[1], s[2]);
    s[7] = s[6]; s[6] = s[5]; s[5] = s[4];
    s[4] = s[3] + t1;
    s[3] = s[2]; s[2] = s[1]; s[1] = s[0];
    s[0] = t1 + t2;
}

// Config for one window r_start -> r_end (checking S_{r_end} == S'_{r_end} when r_end==30, or target diff when r_end<30)
struct WinCfg {
    int r_start;
    int r_end;
    uint32_t in_fm[8]; // fixed mask on S_{r_start} (a,b,c,d,e,f,g,h = A[r-1..r-4], E[r-1..r-4])
    uint32_t in_fv[8]; // fixed value on S1_{r_start}
    uint32_t in_xm[8]; // XOR diff between S1 and S2 at r_start
    uint32_t w_fm[43];
    uint32_t w_fv[43];
    uint32_t w_xm[43];
    uint32_t w1_fixed[43]; // if use_fixed_w=1, use exact witness W1[r], W2[r]!
    uint32_t w2_fixed[43];
    int use_fixed_w;
    // Target state check at r_end (if r_end < 30): check (s1[i]^s2[i]) == tgt_xm[i] and (s1[i]&tgt_fm[i])==tgt_fv[i]
    uint32_t tgt_fm[8];
    uint32_t tgt_fv[8];
    uint32_t tgt_xm[8];
};

__global__ void smc_kernel(WinCfg cfg, uint64_t seed_base, uint64_t n_trials, unsigned long long *out_hits, unsigned long long *out_a_eq) {
    uint64_t tid = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint64_t stride = (uint64_t)gridDim.x * blockDim.x;
    uint64_t rng = seed_base ^ (tid * 0x9e3779b97f4a7c15ULL + 0x2545f4914f6cdd1dULL);
    unsigned long long local_hits = 0;
    unsigned long long local_aeq = 0;

    for (uint64_t it = tid; it < n_trials; it += stride) {
        uint32_t s1[8], s2[8];
        // Sample random S1 compliant with in_fm/in_fv and S2 = S1 ^ in_xm
        for (int i = 0; i < 8; i += 2) {
            uint64_t rv = splitmix64(rng);
            uint32_t r0 = (uint32_t)rv, r1 = (uint32_t)(rv >> 32);
            s1[i]   = (r0 & ~cfg.in_fm[i])   | (cfg.in_fv[i]   & cfg.in_fm[i]);
            s1[i+1] = (r1 & ~cfg.in_fm[i+1]) | (cfg.in_fv[i+1] & cfg.in_fm[i+1]);
            s2[i]   = s1[i]   ^ cfg.in_xm[i];
            s2[i+1] = s1[i+1] ^ cfg.in_xm[i+1];
        }
        int ok_a = 1;
        for (int r = cfg.r_start; r < cfg.r_end; ++r) {
            uint32_t w1, w2;
            if (cfg.use_fixed_w) {
                w1 = cfg.w1_fixed[r];
                w2 = cfg.w2_fixed[r];
            } else {
                uint32_t rw = (uint32_t)splitmix64(rng);
                w1 = (rw & ~cfg.w_fm[r]) | (cfg.w_fv[r] & cfg.w_fm[r]);
                w2 = w1 ^ cfg.w_xm[r];
            }
            sha_step(s1, w1, r);
            sha_step(s2, w2, r);
            if (cfg.r_end == 30 && r >= 22 && s1[0] != s2[0]) ok_a = 0;
        }
        if (cfg.r_end == 30) {
            if (ok_a) local_aeq++;
            uint32_t diff = 0;
            for (int i = 0; i < 8; ++i) diff |= (s1[i] ^ s2[i]);
            if (diff == 0) local_hits++;
        } else {
            int ok = 1;
            for (int i = 0; i < 8; ++i) {
                if ((s1[i] ^ s2[i]) != cfg.tgt_xm[i]) { ok = 0; break; }
                if ((s1[i] & cfg.tgt_fm[i]) != (cfg.tgt_fv[i] & cfg.tgt_fm[i])) { ok = 0; break; }
            }
            if (ok) local_hits++;
        }
    }
    if (local_hits) atomicAdd(out_hits, local_hits);
    if (local_aeq)  atomicAdd(out_a_eq, local_aeq);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s cfg.bin n_trials [seed]\n", argv[0]); return 1; }
    WinCfg cfg;
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(&cfg, sizeof(cfg), 1, f) != 1) { fprintf(stderr, "bad cfg\n"); return 2; }
    fclose(f);
    uint64_t n_trials = strtoull(argv[2], NULL, 10);
    uint64_t seed = (argc >= 4) ? strtoull(argv[3], NULL, 10) : 123456789ULL;

    unsigned long long *d_hits, *d_aeq, h_hits = 0, h_aeq = 0;
    cudaMalloc(&d_hits, sizeof(unsigned long long));
    cudaMalloc(&d_aeq, sizeof(unsigned long long));
    cudaMemset(d_hits, 0, sizeof(unsigned long long));
    cudaMemset(d_aeq, 0, sizeof(unsigned long long));

    int blocks = 1024, threads = 256;
    smc_kernel<<<blocks, threads>>>(cfg, seed, n_trials, d_hits, d_aeq);
    cudaError_t err = cudaDeviceSynchronize();
    if (err != cudaSuccess) { fprintf(stderr, "CUDA ERR: %s\n", cudaGetErrorString(err)); return 3; }
    cudaMemcpy(&h_hits, d_hits, sizeof(h_hits), cudaMemcpyDeviceToHost);
    cudaMemcpy(&h_aeq,  d_aeq,  sizeof(h_aeq),  cudaMemcpyDeviceToHost);
    printf("HITS=%llu AEQ=%llu TRIALS=%llu\n", h_hits, h_aeq, (unsigned long long)n_trials);
    cudaFree(d_hits); cudaFree(d_aeq);
    return 0;
}
