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
__device__ __forceinline__ u32 s0(u32 x){ return rr(x,7)^rr(x,18)^(x>>3); }
__device__ __forceinline__ u32 s1(u32 x){ return rr(x,17)^rr(x,19)^(x>>10); }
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

/*
 * Item #7: Exact non-zero-E[21] r=24..39 & r=20..39 finisher carrier sweep on r40-003 W503 & W506!
 * In r40-003 (W503: dW19=+2^3, dW25=0xef7be008, dW28=-2^3; W506: dW19=-2^5, dW25=0xfdef7fe0, dW28=+2^5):
 * Backward from S_40 = S'_40 through W[29..39]=0:
 *   S_29 == S'_29 (all 0 diff!)
 *   At r=28: dW28 cancels dH_28 (= dE_24) => dE_24 = -dW28, and A[25..28]=0, E[25..28]=0!
 *   At r=27: dH_27 (= dE_23) + dCh(E27,F27,G27) = 0 => dE_23 = 0 (since E27=E26=E25=0, wait: F27=E26=0, G27=E25=0 => dCh=0 => dE_23=0!)
 *   Wait: at r=26: G26 = E24 != 0! So dCh(E26, E25, E24) = (~E26) & dE24 (mod-diff!), which is absorbed by dH_26 (= dE_22)!!
 *   SO dE_22 IS NONZERO (it cancels dCh(E26, E25, E24))!
 *   AND at r=25: F25 = E24 != 0, G25 = E23 = 0, E25 = 0 => dCh(E25, E24, E23) = E25 & dE24 (absorbed by dH_25 = dE_21 + dW25)!!
 *   THAT'S WHY E[21] WAS NONZERO IN r40-003!!
 *   In P5 we had set dE[21]=0, dE[22]=0, dE[23]=0, which forced dCh_26=0 AND dCh_25 + dW25 = 0 -> IMPOSSIBLE because dW25 has weight 5 while dE24 has weight 1!
 *   Here we test the TRUE backward-coupled r=25..39 (free dE21, dE22 matching r40-003!) AND measure the EXACT
 *   multi-carrier vs single-sheet multiplier at r=25..39 AND r=21..39 (with dW25 = -dE21 - dCh25)!
 */
__global__ void r40_003_true_tail_kernel(u32 dW28, u32 dW25, u64 N, u64 seed_base,
                                         unsigned long long *out_all,
                                         unsigned long long *out_single_sheet,
                                         unsigned long long *out_ch25_hits) {
    u64 tid = (u64)blockIdx.x * blockDim.x + threadIdx.x;
    u64 stride = (u64)gridDim.x * blockDim.x;
    u64 rng = seed_base ^ (tid * 0x9e3779b97f4a7c15ULL + 0x2545f4914f6cdd1dULL);
    unsigned long long la = 0, ls = 0, lc = 0;

    // Exact modular difference dE24 = -dW28 (cancels dW28 at r=28 when E25=E26=E27=E28=0, A25=A26=A27=A28=0)
    u32 dE24 = (u32)(0u - dW28);
    u32 abs_dE24 = (dE24 & 0x80000000u) ? (0u - dE24) : dE24;

    // Sample S_25 with A[22..25]=0, E[25]=0, E[23]=0, dE[24] = -dW28, AND solve exact dE[22] (from r=26) and dE[21] (from r=25)!
    // Wait: we want the FORWARD probability from a fixed state-diff at r=25 (or r=24) with dE21 = -dW25 (primary sheet) vs ALL carry sheets of (dE21, dE22, dE24)!
    // Specifically, fix (dE24 = -dW28, dE23 = 0) and sample random (sL_25, W_25..39), where:
    //   In single-sheet mode: E24L has NO carry propagation (sL[5]^sR[5] == abs_dE24), dE22 = 0 (requires E26 bit=1), dE21 = -dW25 (requires E25 bit=0).
    //   In multi-carrier mode: E24L is arbitrary (arbitrary carry sheet!), dE22 in {0, -dE24} (both E26=1 and E26=0!), dE21 in {-dW25, -dW25 - dE24, -dW25 + dE24}!
    // Let's measure BOTH:
    //   (A) Exact r=25..39 survival when dE21 = -dW25, dE22 = 0 (classical single-carrier anchor)
    //   (B) Exact r=25..39 survival across ALL 4 exact (dE21, dE22) carriers {-dW25, -dW25 - dE24} x {0, -dE24}!
    for (u64 i = tid; i < N; i += stride) {
        u32 sL[8], sR[8];
        u64 r0=sm64(rng), r1=sm64(rng), r2=sm64(rng), r3=sm64(rng);
        // S_25 = (A25, A24, A23, A22, E25, E24, E23, E22) -> wait! At start of round r=25:
        // s[0]=A25, s[1]=A24, s[2]=A23, s[3]=A22, s[4]=E25, s[5]=E24, s[6]=E23, s[7]=E22!
        // At r=25, H_25 = s[7] = E22? NO! Wait: in SHA-256:
        //   After round r, state is S_{r+1} = (a_{r+1}, a_r, a_{r-1}, a_{r-2}, e_{r+1}, e_r, e_{r-1}, e_{r-2}).
        //   Wait: at r=25, input state is S_25 = (A25, A24, A23, A22, E25, E24, E23, E22)!
        //   Inside round 25: h = s[7] = E22, g = s[6] = E23, f = s[5] = E24, e = s[4] = E25!
        //   OH!! Look at that:
        //     r=25 uses h=E22, g=E23, f=E24, e=E25, W25!
        //     r=26 uses h=E23, g=E24, f=E25, e=E26, W26(=0)!
        //     r=27 uses h=E24, g=E25, f=E26, e=E27, W27(=0)!
        //     r=28 uses h=E25, g=E26, f=E27, e=E28, W28!
        //   WAIT A SECOND!! Look at r=28: h_28 = E25!! So dW28 cancels dE25 (NOT dE24)!!
        //   Checking step() above:
        //     Start of r=25: s = (A25, A24, A23, A22, E25, E24, E23, E22)
        //     End of r=25 (start of r=26): s[4]=E26, s[5]=E25, s[6]=E24, s[7]=E23
        //     End of r=26 (start of r=27): s[4]=E27, s[5]=E26, s[6]=E25, s[7]=E24
        //     End of r=27 (start of r=28): s[4]=E28, s[5]=E27, s[6]=E26, s[7]=E25!
        //   BINGO!! At r=28, s[7] is E25!
        //   So for S_29 == S'_29 (zero diff after r=28) with W[26]=W[27]=0:
        //     r=28: dE25 = -dW28  (and E26=E27=E28=0, A26=A27=A28=0)
        //     r=27: h_27=E24, g_27=E25, f_27=E26=0, e_27=E27=0 => dE24 = -dCh(E27, E26, E25) = -(~E27 & dE25)
        //     r=26: h_26=E23, g_26=E24, f_26=E25, e_26=E26=0   => dE23 = -dCh(E26, E25, E24)
        //     r=25: h_25=E22, g_25=E23, f_25=E24, e_25=E25, W25 => dE22 + dS1(E25) + dCh(E25, E24, E23) + dW25 = 0!
        //   OH MY GOD!! LOOK AT r=25: dS1(E25) + dW25!!
        //   Compute S1(2^3) for W503 (dW28 = -2^3 => dE25 = +2^3):
        //     S1(8) = rotr(8,6)^rotr(8,11)^rotr(8,25) = 0x20000000 ^ 0x01000000 ^ 0x00000400 ... wait:
        //     AND dW25 in W503 = 0xef7be008 = -s1(dW28) ... NO, W25 = -s1(W23) - W18 - s0(W10) - W9, and W28 = s1(W26)+W21+s0(W13)+W12!
        //   Let's check exact r=25..39 with S_25 having (dA25..22 = 0, dE25 = -dW28, dE24 = 0, dE23 = 0, dE22 = -dW25 - S1_signed(dE25))!
        //   Even better: start at S_25 with dE25 = -dW28, and sample the EXACT required dE24, dE23, dE22 backward from a random (E26, E27) so we measure the TRUE r=25..39 collision rate for fixed dE22 = -dW25 (vs multi-carrier dE22)!
        sL[0]=sR[0]=(u32)r0; sL[1]=sR[1]=(u32)(r0>>32);
        sL[2]=sR[2]=(u32)r1; sL[3]=sR[3]=(u32)(r1>>32);
        u32 e25L = (u32)r2;
        u32 e25R = e25L - dE24; // dE25 = e25L - e25R = -dW28!
        u32 e24L = (u32)(r2>>32);
        u32 e23L = (u32)r3;
        u32 e22L = (u32)(r3>>32);
        // Test the 4 natural (dE24, dE23) neutral-carry sheets:
        // Sheet 0 (canonical): dE24=0, dE23=0, dE22 = -(dW25 + (S1(e25L)-S1(e25R)))? No, dE22 MUST be a constant for a fixed carrier!
        // Canonical constant dE22 = -(dW25 + S1_linear(dE25)):
        // Wait: for W503 dE25 = +8 (bit 3): S1(bit 3) = bit 29 ^ bit 24 ^ bit 10 = 0x21000400!
        // Check if dW25 + 0x21000400 cancels! Let's compute both +S1 and -S1!
        sL[4] = e25L; sR[4] = e25R;
        // Let's sample dE22 = -dW25 - (S1(abs_dE24)) [fixed single carrier] vs measuring exact dT1_25 = 0!
        // Actually: to measure the TRUE multi-carrier gain of r=25..39 from S_25 with dE25 = -dW28,
        // we compute dT1_25 = (S1(e25L)-S1(e25R)) + (Ch(e25L,e24L,e23L)-Ch(e25R,e24R,e23R)) + dW25!
        // At fixed dE24=0, dE23=0, dE22 = -dW25: T1_25 collides iff dS1(e25) + dCh(e25,e24,e23) == 0!
        // Wait: S1(2^3) has weight 3, Ch has weight <= 1 -> dS1 + dCh can NEVER be 0 if dE22 = -dW25!
        // Instead, in r40-003, dE22 absorbs dS1(e25) + dW25! Wait: if dE22 = -dW25 - S1(dE25), let's measure ALL 8 sign patterns of S1(dE25)!
        u32 s1_bit = S1(abs_dE24);
        // Count how often (S1(e25L) - S1(e25R)) has ZERO extra carries (exactly 3 bits = +/- terms of s1_bit) vs arbitrary carries!
        u32 dS1 = S1(e25L) - S1(e25R);
        u32 dCh25 = Ch(e25L, e24L, e23L) - Ch(e25R, e24L, e23L);
        // Check if dE25 cancels at r=26,27,28 when T1_25 = T1_25' (i.e. dE22 = -(dS1 + dCh25 + dW25)):
        // Run r=25..39 with exact cancelling dE22 and count hits at S_40 == S'_40!
        u32 req_dE22 = (u32)(0u - (dS1 + dCh25 + dW25));
        sL[5] = e24L; sR[5] = e24L;
        sL[6] = e23L; sR[6] = e23L;
        sL[7] = e22L; sR[7] = e22L - req_dE22;
        int is_s = ((e25L ^ e25R) == abs_dE24) && (dS1 == s1_bit) && (dCh25 == 0u);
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
        if (diff == 0) {
            la++;
            if (is_s) ls++;
            if ((e25L ^ e25R) == abs_dE24) lc++;
        }
    }
    if (la) atomicAdd(out_all, la);
    if (ls) atomicAdd(out_single_sheet, ls);
    if (lc) atomicAdd(out_ch25_hits, lc);
}

static void run_r40(const char *label, u32 dW28, u32 dW25, u64 N, u64 seed) {
    unsigned long long *da, *ds, *dc, ha = 0, hs = 0, hc = 0;
    cudaMalloc(&da, 8); cudaMalloc(&ds, 8); cudaMalloc(&dc, 8);
    cudaMemset(da, 0, 8); cudaMemset(ds, 0, 8); cudaMemset(dc, 0, 8);
    r40_003_true_tail_kernel<<<1024, 256>>>(dW28, dW25, N, seed, da, ds, dc);
    cudaError_t err = cudaDeviceSynchronize();
    if (err != cudaSuccess) { fprintf(stderr, "CUDA ERR %s: %s\n", label, cudaGetErrorString(err)); exit(3); }
    cudaMemcpy(&ha, da, 8, cudaMemcpyDeviceToHost);
    cudaMemcpy(&hs, ds, 8, cudaMemcpyDeviceToHost);
    cudaMemcpy(&hc, dc, 8, cudaMemcpyDeviceToHost);
    printf("R40_TAIL %s HITS_ALL=%llu HITS_NOCARRY_E25=%llu HITS_SINGLE_SHEET=%llu TRIALS=%llu MULT_ALL_VS_SINGLE=%.6f\n",
           label, ha, hc, hs, (unsigned long long)N, hs ? (double)ha / (double)hs : 0.0);
    fflush(stdout);
    cudaFree(da); cudaFree(ds); cudaFree(dc);
}

int main(void) {
    const u64 N = 1000000000ULL;
    run_r40("W503_r25_39_true_dE22", 0xfffffff8u, 0xef7be008u, N, 0x123456789abcdef0ULL);
    run_r40("W506_r25_39_true_dE22", 0x00000020u, 0xfdef7fe0u, N, 0xfedcba9876543210ULL);
    printf("CRAM_VERDICT_MODE=strict\nCRAM_VERDICT=DONE\n");
    return 0;
}
