#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <cuda_runtime.h>

typedef uint32_t u32;
typedef uint64_t u64;

__device__ __constant__ u32 d_K[43] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u
};

__device__ __forceinline__ u32 rr(u32 x, int n){ return (x >> n) | (x << (32 - n)); }
__device__ __forceinline__ u32 S0(u32 x){ return rr(x,2)^rr(x,13)^rr(x,22); }
__device__ __forceinline__ u32 S1(u32 x){ return rr(x,6)^rr(x,11)^rr(x,25); }
__device__ __forceinline__ u32 Ch(u32 e,u32 f,u32 g){ return (e&f)^((~e)&g); }
__device__ __forceinline__ u32 Maj(u32 a,u32 b,u32 c){ return (a&b)^(a&c)^(b&c); }
__device__ __forceinline__ u64 sm64(u64 &s){
    u64 z = (s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
__device__ __forceinline__ void step(u32 s[8], u32 w, int r){
    u32 t1 = s[7] + S1(s[4]) + Ch(s[4],s[5],s[6]) + d_K[r] + w;
    u32 t2 = S0(s[0]) + Maj(s[0],s[1],s[2]);
    s[7]=s[6]; s[6]=s[5]; s[5]=s[4]; s[4]=s[3]+t1;
    s[3]=s[2]; s[2]=s[1]; s[1]=s[0]; s[0]=t1+t2;
}

__global__ void verify_kernel(u32 mode, u32 dW28, u32 dW29, u32 dW25, u64 N, u64 seed_base,
                              unsigned long long *out_all, unsigned long long *out_single) {
    u64 tid = (u64)blockIdx.x * blockDim.x + threadIdx.x;
    u64 stride = (u64)gridDim.x * blockDim.x;
    u64 rng = seed_base ^ (tid * 0x9e3779b97f4a7c15ULL + 0x2545f4914f6cdd1dULL);
    unsigned long long la = 0, ls = 0;

    if (mode == 1) {
        u32 dE24 = (u32)(0u - dW28);
        u32 dE25 = (u32)(0u - dW29);
        u32 single_e24_xv = dW28;
        u32 single_e25_xv = dW29;
        for (u64 i = tid; i < N; i += stride) {
            u32 sL[8], sR[8];
            u64 r0=sm64(rng), r1=sm64(rng), r2=sm64(rng), r3=sm64(rng);
            sL[0]=sR[0]=(u32)r0; sL[1]=sR[1]=(u32)(r0>>32);
            sL[2]=sR[2]=(u32)r1; sL[3]=sR[3]=(u32)(r1>>32);
            sL[4]=sR[4]=(u32)r2;
            sL[5]=(u32)(r2>>32); sR[5]=sL[5]-dE25;
            sL[6]=(u32)r3;       sR[6]=sL[6]-dE24;
            sL[7]=sR[7]=(u32)(r3>>32);
            int is_s = ((sL[6]^sR[6]) == single_e24_xv) && ((sL[5]^sR[5]) == single_e25_xv) && ((sL[5] & single_e25_xv) == 0u);
            for (int r = 27; r < 43; ++r) {
                u32 wL = (u32)sm64(rng);
                u32 wR = wL;
                if (r == 28) wR = wL - dW28;
                else if (r == 29) wR = wL - dW29;
                step(sL, wL, r);
                step(sR, wR, r);
            }
            u32 diff = 0;
            for (int j = 0; j < 8; ++j) diff |= sL[j] ^ sR[j];
            if (diff == 0) { la++; if (is_s) ls++; }
        }
    } else {
        u32 dE24 = (u32)(0u - dW28);
        u32 single_e24_xv = (dW28 & 0x80000000u) ? (0u - dW28) : dW28;
        for (u64 i = tid; i < N; i += stride) {
            u32 sL[8], sR[8];
            u64 r0=sm64(rng), r1=sm64(rng), r2=sm64(rng), r3=sm64(rng);
            sL[0]=sR[0]=(u32)r0; sL[1]=sR[1]=(u32)(r0>>32);
            sL[2]=sR[2]=(u32)r1; sL[3]=sR[3]=(u32)(r1>>32);
            sL[4]=(u32)r2;       sR[4]=sL[4]-dE24;
            sL[5]=sR[5]=(u32)(r2>>32);
            sL[6]=sR[6]=(u32)r3;
            sL[7]=sR[7]=(u32)(r3>>32);
            int is_s = ((sL[4]^sR[4]) == single_e24_xv);
            for (int r = 25; r < 40; ++r) {
                u32 wL = (u32)sm64(rng);
                u32 wR = wL;
                if (r == 25) wR = wL - dW25;
                else if (r == 28) wR = wL - dW28;
                step(sL, wL, r);
                step(sR, wR, r);
            }
            u32 diff = 0;
            for (int j = 0; j < 8; ++j) diff |= sL[j] ^ sR[j];
            if (diff == 0) { la++; if (is_s) ls++; }
        }
    }
    if (la) atomicAdd(out_all, la);
    if (ls) atomicAdd(out_single, ls);
}

static void run_case(const char *label, u32 mode, u32 dW28, u32 dW29, u32 dW25, u64 N, u64 seed) {
    unsigned long long *da, *ds, ha = 0, hs = 0;
    cudaMalloc(&da, sizeof(unsigned long long));
    cudaMalloc(&ds, sizeof(unsigned long long));
    cudaMemset(da, 0, sizeof(unsigned long long));
    cudaMemset(ds, 0, sizeof(unsigned long long));
    verify_kernel<<<1024, 256>>>(mode, dW28, dW29, dW25, N, seed, da, ds);
    cudaError_t err = cudaDeviceSynchronize();
    if (err != cudaSuccess) { fprintf(stderr, "CUDA ERR %s: %s\n", label, cudaGetErrorString(err)); exit(3); }
    cudaMemcpy(&ha, da, sizeof(ha), cudaMemcpyDeviceToHost);
    cudaMemcpy(&hs, ds, sizeof(hs), cudaMemcpyDeviceToHost);
    double mult = (hs > 0) ? ((double)ha / (double)hs) : 0.0;
    printf("GPU_CASE %s HITS_ALL=%llu HITS_SINGLE=%llu TRIALS=%llu MULT=%.6f\n",
           label, ha, hs, (unsigned long long)N, mult);
    fflush(stdout);
    cudaFree(da); cudaFree(ds);
}

int main(void) {
    const u64 N = 1000000000ULL; /* 1 BILLION trials per case = 4 BILLION total on RTX 5070! */
    run_case("R43_STERN13_N0_b31_r27_42", 1, 0x11002000u, 0x80000000u, 0x00000000u, N, 0x1111222233334444ULL);
    run_case("R43_STERN13_N1_b29_r27_42", 1, 0x04400800u, 0x20000000u, 0x00000000u, N, 0x5555666677778888ULL);
    run_case("r40_003_W503_r25_39",       2, 0xfffffff8u, 0x00000000u, 0xef7be008u, N, 0x9999aaaabbbbccccULL);
    run_case("r40_003_W506_r25_39",       2, 0x00000020u, 0x00000000u, 0xfdef7fe0u, N, 0xddddeeeeffff0001ULL);
    printf("CRAM_VERDICT_MODE=strict\nCRAM_VERDICT=DONE\n");
    return 0;
}
