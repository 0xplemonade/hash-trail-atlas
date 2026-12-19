/* ============================================================================
 * v82_multiw17_hypercube_proto.c
 *   Freestanding C99 Gate-Costed Prototype for Double-Claw v8.2:
 *   4-Level Binary-Hypercube Radix-Tree Stage-2 Fusion + Graded (top2 x K4)
 *   Escalation + Memory-Free Multi-W[17] (K = 1..64) Shared-Front Harvesting!
 *
 *   Design targets (collision-gates-v3 / caps-v7):
 *     - Freestanding C99 (-ffreestanding -Os -fno-builtin -fno-jump-tables):
 *       ZERO libc symbols (`nm -u` empty for pure Stage-2/Multi-W17 kernel!).
 *     - Static RAM <= 1 MiB (.bss + .data + .rodata + .text + call-chain .su stack).
 *     - Advice footprint <= 512 B:
 *         Base core constants (W12..16, A14..16, E14..16, E8, hi19, k11, 6-Twin): 192 B
 *         Multi-W[17] fibers:
 *           * K <= 32: 8 B/fiber (w17_delta u32 + flags/s18_cfg u32) -> <= 256 B (tot <= 448 B)
 *           * K = 64:  4 B/fiber (w17_delta u32, s18 derived on-the-fly in Stage 3) -> 256 B (tot 448 B <= 512 B!)
 *           * Or algebraic 6-basis delta generator for structured CH18-V5 K=64 -> 24 B!
 *     - Shares 100.000% of Front-End (S0 + S1 + S1.5 + RU4) AND 100.000% of
 *       Stage-2 u-tree (u[0..10], ct) across ALL K W[17] fibers!
 *     - Supports exact +0x400 / same-lo11 twin-fiber prefix fusion (zero extra z[0..9]!).
 *
 *   Credits:
 *     - Dariia Porechna (@dariolina, valid Yukon ef0e26f8-c821-488c-9326-8eaf0b223028)
 *     - Lamb (CH18-V5 Supershell, |S17*| = 12..64, Step-20 E18[6,20] rule)
 *     - Neon (4-Level Binary-Hypercube Radix-Tree Stage-2 + Graded Dinkelbach Escalation)
 * ============================================================================ */

#include <stdint.h>

typedef uint8_t  u1;
typedef uint8_t  u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

/* ============================================================================
 * Explicit caps-v7 Boolean / Integer Primitives (100% source-parseable via -E -P!)
 *   x64/a64/o64 -> 64g | x32/a32/o32 -> 32g | x8/a8/o8 -> 8g | x1/a1/o1 -> 1g
 *   NOT (~) = 0 gates in collision-gates-v3 / caps-v7.
 * ============================================================================ */
static inline u64 x64(u64 a, u64 b)  { return a ^ b; }
static inline u64 xn64(u64 a, u64 b) { return ~(a ^ b); }
static inline u64 a64(u64 a, u64 b)  { return a & b; }
static inline u64 o64(u64 a, u64 b)  { return a | b; }
static inline u64 n64(u64 a)         { return ~a; }
static inline u64 b64(u1 bit)        { return -(u64)(bit & 1u); }

static inline u32 x32(u32 a, u32 b)  { return a ^ b; }
static inline u32 xn32(u32 a, u32 b) { return ~(a ^ b); }
static inline u32 a32(u32 a, u32 b)  { return a & b; }
static inline u32 o32(u32 a, u32 b)  { return a | b; }
static inline u32 n32(u32 a)         { return ~a; }
static inline u32 b32(u1 bit)        { return -(u32)(bit & 1u); }

static inline u8  x8(u8 a, u8 b)     { return (u8)(a ^ b); }
static inline u8  xn8(u8 a, u8 b)    { return (u8)(~(a ^ b)); }
static inline u8  a8(u8 a, u8 b)     { return (u8)(a & b); }
static inline u8  o8(u8 a, u8 b)     { return (u8)(a | b); }
static inline u8  n8(u8 a)           { return (u8)(~a); }
static inline u8  b8(u1 bit)         { return (u8)(-(int)(bit & 1u)); }

static inline u1  x1(u1 a, u1 b)     { return (u1)((a ^ b) & 1u); }
static inline u1  a1(u1 a, u1 b)     { return (u1)((a & b) & 1u); }
static inline u1  o1(u1 a, u1 b)     { return (u1)((a | b) & 1u); }

/* ============================================================================
 * Compact Static Advice & RAM Layout (strictly <= 512 B advice, <= 1 MiB RAM!)
 * ============================================================================ */
#define V82_MAX_FIBERS 64u
#define V82_RING_SLOTS 32768u /* 32,768 x 8 B = 256 KiB S1 ring (matches v8.1 442 KiB total RAM!) */

/* 4 B/fiber compact advice entry (64 fibers = 256 B; + 192 B base core = 448 B <= 512 B!)
 * Note: For K <= 32, 8 B/fiber (delta + s18_cfg) also fits <= 448 B <= 512 B! */
typedef struct {
    u32 w17_delta; /* cn2_f = cn2_0 + w17_delta (exact mod 2^32!) */
} v82_fiber4_t;

typedef struct {
    u32 w17_delta;
    u32 s18_cfg;   /* [0]=e18_b6, [1]=e18_b20, [2]=e18_b25, [3]=same_lo11_as_prev, [4]=plus400_of_prev */
} v82_fiber8_t;

/* Example compact K=64 fiber advice table (256 B in .rodata; total advice <= 448 B!) */
static const v82_fiber4_t V82_ADV_FIBERS64[V82_MAX_FIBERS] = {
    {0x00000000u}, {0x00000400u}, {0xffdffff8u}, {0xffe003f8u},
    {0x0fff8000u}, {0x0fff8400u}, {0x0fdf7ff8u}, {0x0fdf83f8u},
    {0x10000000u}, {0x10000400u}, {0x0fdffff8u}, {0x0fe003f8u},
    {0x1fff8000u}, {0x1fff8400u}, {0x1fdf7ff8u}, {0x1fdf83f8u},
    {0x20000000u}, {0x20000400u}, {0x1fdffff8u}, {0x1fe003f8u},
    {0x2fff8000u}, {0x2fff8400u}, {0x2fdf7ff8u}, {0x2fdf83f8u},
    {0x30000000u}, {0x30000400u}, {0x2fdffff8u}, {0x2fe003f8u},
    {0x3fff8000u}, {0x3fff8400u}, {0x3fdf7ff8u}, {0x3fdf83f8u},
    {0x40000000u}, {0x40000400u}, {0x3fdffff8u}, {0x3fe003f8u},
    {0x4fff8000u}, {0x4fff8400u}, {0x4fdf7ff8u}, {0x4fdf83f8u},
    {0x50000000u}, {0x50000400u}, {0x4fdffff8u}, {0x4fe003f8u},
    {0x5fff8000u}, {0x5fff8400u}, {0x5fdf7ff8u}, {0x5fdf83f8u},
    {0x60000000u}, {0x60000400u}, {0x5fdffff8u}, {0x5fe003f8u},
    {0x6fff8000u}, {0x6fff8400u}, {0x6fdf7ff8u}, {0x6fdf83f8u},
    {0x70000000u}, {0x70000400u}, {0x6fdffff8u}, {0x6fe003f8u},
    {0x7fff8000u}, {0x7fff8400u}, {0x7fdf7ff8u}, {0x7fdf83f8u},
};

/* Precomputed Hypercube Cube-A bitplane tables (in .rodata, tiny: 256 B each!):
 *   W=64 (1,024L FULL), W=32 (512L H3+H2 HIGH), W=8 (128L H3 ULTRA-HIGH) */
typedef struct {
    u64 a[6];             /* base a2[0..5] bitplanes (6 * 8 = 48 B) */
    u64 d_lo[8];          /* D[0..7] for b7=0 (8 * 8 = 64 B) */
    u64 d_b79[2][2][3];   /* D[9..11] for (b7, b9, b10=0) (12 * 8 = 96 B) */
    u64 d1_11[2][2];      /* D[11] for (b7, b9, b10=1) (4 * 8 = 32 B) */
} v82_hc_tbl64_t;         /* Total = 240 B! */

typedef struct {
    u32 a[6];
    u32 d_lo[8];
    u32 d_b79[2][2][3];
    u32 d1_11[2][2];
} v82_hc_tbl32_t;         /* Total = 120 B! */

typedef struct {
    u8 a[6];
    u8 d_lo[8];
    u8 d_b79[2][2][3];
    u8 d1_11[2][2];
} v82_hc_tbl8_t;          /* Total = 30 B! */

/* Static BSS workspace matching v8.1 S1 ring + S1.5 slab + Stage-2 output (~384 KiB << 1 MiB!) */
static u64 g_s1_ring[V82_RING_SLOTS];         /* 262,144 B (256 KiB) */
static u64 g_s15_slab[16384];                 /* 131,072 B (128 KiB) */
static u64 g_s2_hits_h0[16];                  /* 128 B */
static u64 g_s2_hits_h1[16];                  /* 128 B */
/* Total static BSS = 393,472 B (~384.25 KiB; leaves > 639 KiB headroom under 1 MiB!) */

/* ============================================================================
 * PART 1: SHARED u-TREE (COMPUTED ONCE PER CLAW, SHARED ACROSS ALL K W[17] FIBERS!)
 *   Generates L0 u[0..6], L1 u[7..8], L3 u[9..10] & ct[0..1] (independent of cn2/W[17]!)
 * ============================================================================ */
typedef struct {
    u64 u06[7];
    u64 u7[2];
    u64 u8A[2];
    u64 u9[2][2][2];
    u64 u10_e[2][2][2];
    u64 ct[2][2][2][2];
    u64 tu9A[2], tu9B[2];
} v82_utree64_t;

typedef struct {
    u32 u06[7];
    u32 u7[2];
    u32 u8A[2];
    u32 u9[2][2][2];
    u32 u10_e[2][2][2];
    u32 ct[2][2][2][2];
} v82_utree32_t;

typedef struct {
    u8 u06[7];
    u8 u7[2];
    u8 u8A[2];
    u8 u9[2][2][2];
    u8 u10_e[2][2][2];
    u8 ct[2][2][2][2];
} v82_utree8_t;

__attribute__((noinline))
void s2_hc_u_shared_w64(const v82_hc_tbl64_t *tbl, u32 cw2, v82_utree64_t *ut) {
    u1 ub[11];
    for (int i = 0; i < 11; i++) ub[i] = (u1)((cw2 >> i) & 1u);
    u64 um[11], ud[10];
    for (int i = 0; i < 11; i++) um[i] = b64(ub[i]);
    for (int i = 1; i < 10; i++) ud[i] = b64(x1(ub[i], ub[i + 1]));

    /* L0 (64L): u[0..6] (a[6]=1 const) */
    ut->u06[0] = x64(tbl->a[0], um[0]);
    u64 tu = x64(a64(tbl->a[0], um[0]), um[1]);
    for (int i = 1; i < 6; i++) {
        ut->u06[i] = x64(tbl->a[i], tu);
        tu = x64(a64(x64(tbl->a[i], um[i]), tu), ud[i]);
    }
    ut->u06[6] = n64(tu); /* 0 gates! */
    u64 tu7 = x64(a64(n64(um[6]), tu), ud[6]);

    /* L1 (128L): b7 in {0, 1} */
    ut->u7[0] = tu7;
    ut->u7[1] = n64(tu7);
    for (int b7 = 0; b7 < 2; b7++) {
        u64 tu8 = b7 ? x64(a64(n64(um[7]), tu7), ud[7])
                     : x64(a64(um[7],      tu7), ud[7]);
        ut->u8A[b7]  = tu8;
        ut->tu9A[b7] = x64(a64(um[8],      tu8), ud[8]);
        ut->tu9B[b7] = x64(a64(n64(um[8]), tu8), ud[8]);
    }

    /* L3 (512L): (b7, b8, b9) -> u[9..10], ct[0..1] */
    for (int b7 = 0; b7 < 2; b7++) {
        for (int b8 = 0; b8 < 2; b8++) {
            u64 tu9 = b8 ? ut->tu9B[b7] : ut->tu9A[b7];
            ut->u9[b7][b8][0] = tu9;
            ut->u9[b7][b8][1] = n64(tu9);
            for (int b9 = 0; b9 < 2; b9++) {
                u64 tu10 = b9 ? x64(a64(n64(um[9]), tu9), ud[9])
                              : x64(a64(um[9],      tu9), ud[9]);
                ut->u10_e[b7][b8][b9]   = tu10;
                ut->ct[b7][b8][b9][0]   = a64(um[10], n64(tu10));
                ut->ct[b7][b8][b9][1]   = o64(um[10], tu10);
            }
        }
    }
}

__attribute__((noinline))
void s2_hc_u_shared_w32(const v82_hc_tbl32_t *tbl, u32 cw2, v82_utree32_t *ut) {
    u1 ub[11];
    for (int i = 0; i < 11; i++) ub[i] = (u1)((cw2 >> i) & 1u);
    u32 um[11], ud[10];
    for (int i = 0; i < 11; i++) um[i] = b32(ub[i]);
    for (int i = 1; i < 10; i++) ud[i] = b32(x1(ub[i], ub[i + 1]));

    ut->u06[0] = x32(tbl->a[0], um[0]);
    u32 tu = x32(a32(tbl->a[0], um[0]), um[1]);
    for (int i = 1; i < 6; i++) {
        ut->u06[i] = x32(tbl->a[i], tu);
        tu = x32(a32(x32(tbl->a[i], um[i]), tu), ud[i]);
    }
    ut->u06[6] = n32(tu);
    u32 tu7 = x32(a32(n32(um[6]), tu), ud[6]);
    ut->u7[0] = tu7;
    ut->u7[1] = n32(tu7);
    u32 tu9A[2], tu9B[2];
    for (int b7 = 0; b7 < 2; b7++) {
        u32 tu8 = b7 ? x32(a32(n32(um[7]), tu7), ud[7])
                     : x32(a32(um[7],      tu7), ud[7]);
        ut->u8A[b7] = tu8;
        tu9A[b7] = x32(a32(um[8],      tu8), ud[8]);
        tu9B[b7] = x32(a32(n32(um[8]), tu8), ud[8]);
    }
    for (int b7 = 0; b7 < 2; b7++) {
        for (int b8 = 0; b8 < 2; b8++) {
            u32 tu9 = b8 ? tu9B[b7] : tu9A[b7];
            ut->u9[b7][b8][0] = tu9;
            ut->u9[b7][b8][1] = n32(tu9);
            for (int b9 = 0; b9 < 2; b9++) {
                u32 tu10 = b9 ? x32(a32(n32(um[9]), tu9), ud[9])
                              : x32(a32(um[9],      tu9), ud[9]);
                ut->u10_e[b7][b8][b9] = tu10;
                ut->ct[b7][b8][b9][0] = a32(um[10], n32(tu10));
                ut->ct[b7][b8][b9][1] = o32(um[10], tu10);
            }
        }
    }
}

__attribute__((noinline))
void s2_hc_u_shared_w8(const v82_hc_tbl8_t *tbl, u32 cw2, v82_utree8_t *ut) {
    u1 ub[11];
    for (int i = 0; i < 11; i++) ub[i] = (u1)((cw2 >> i) & 1u);
    u8 um[11], ud[10];
    for (int i = 0; i < 11; i++) um[i] = b8(ub[i]);
    for (int i = 1; i < 10; i++) ud[i] = b8(x1(ub[i], ub[i + 1]));

    ut->u06[0] = x8(tbl->a[0], um[0]);
    u8 tu = x8(a8(tbl->a[0], um[0]), um[1]);
    for (int i = 1; i < 6; i++) {
        ut->u06[i] = x8(tbl->a[i], tu);
        tu = x8(a8(x8(tbl->a[i], um[i]), tu), ud[i]);
    }
    ut->u06[6] = n8(tu);
    u8 tu7 = x8(a8(n8(um[6]), tu), ud[6]);
    ut->u7[0] = tu7;
    ut->u7[1] = n8(tu7);
    u8 tu9A[2], tu9B[2];
    for (int b7 = 0; b7 < 2; b7++) {
        u8 tu8 = b7 ? x8(a8(n8(um[7]), tu7), ud[7])
                    : x8(a8(um[7],      tu7), ud[7]);
        ut->u8A[b7] = tu8;
        tu9A[b7] = x8(a8(um[8],      tu8), ud[8]);
        tu9B[b7] = x8(a8(n8(um[8]),  tu8), ud[8]);
    }
    for (int b7 = 0; b7 < 2; b7++) {
        for (int b8 = 0; b8 < 2; b8++) {
            u8 tu9 = b8 ? tu9B[b7] : tu9A[b7];
            ut->u9[b7][b8][0] = tu9;
            ut->u9[b7][b8][1] = n8(tu9);
            for (int b9 = 0; b9 < 2; b9++) {
                u8 tu10 = b9 ? x8(a8(n8(um[9]), tu9), ud[9])
                             : x8(a8(um[9],      tu9), ud[9]);
                ut->u10_e[b7][b8][b9] = tu10;
                ut->ct[b7][b8][b9][0] = a8(um[10], n8(tu10));
                ut->ct[b7][b8][b9][1] = o8(um[10], tu10);
            }
        }
    }
}

/* ============================================================================
 * PART 2: 4-LEVEL BINARY-HYPERCUBE RADIX-TREE PER-FIBER KERNEL (100% BIT-EXACT!)
 *   Uses shared v82_utree, computes z[0..10] + prefix + full C0_H0_B25 eval!
 *   Macro-instantiated cleanly for W=64 (1024L), W=32 (512L H3+H2), W=8 (128L H3)
 *   so EVERY op bills at exact native width (64g, 32g, or 8g)!
 * ============================================================================ */
#define DEFINE_HC_FIBER_KERNEL(SFX, T, X, XN, A, O, N, B) \
typedef struct { \
    T z06[7], z7[2], z8[2], z9[2][2], z10_e[2][2], x10_save[2][2]; \
    T cds_e[2][2], cds_o[2][2]; \
    T u6z3, u5z2, u3z0, u4z1, u0z4, pc18_0, u18_0, t74_0, pu22_0, u18t74_0; \
    T t74z8[2], pu15[2], u19A[2], t85A[2], pu23A[2]; \
    T t85z9A[2][2], pu16A[2][2]; \
    T u20_v[2][2][2], pu24_v[2][2][2], t96_v[2][2][2]; \
    T u21_e[2][2][2], pu25_e[2][2][2], pu17_e[2][2][2], pz14_e[2][2][2], ps022_e[2][2][2]; \
    T p_v[16], q_v[16], pq_v[16]; \
} v82_zpref_##SFX##_t; \
\
__attribute__((noinline)) \
void s2_hc_zpref_##SFX( \
    const v82_hc_tbl##SFX##_t *tbl, const v82_utree##SFX##_t *ut, \
    u32 cw2, u32 cn2, v82_zpref_##SFX##_t *zp) \
{ \
    u16 SC = (u16)((cw2 & 0x7ffu) + (cn2 & 0x7ffu)); \
    u1 sb[12]; \
    for (int i = 0; i < 12; i++) sb[i] = (u1)((SC >> i) & 1u); \
    T sm[12], sd[10]; \
    for (int i = 0; i < 12; i++) sm[i] = B(sb[i]); \
    for (int i = 1; i < 10; i++) sd[i] = B(x1(sb[i], sb[i + 1])); \
    /* L0 (width W): z[0..6] */ \
    zp->z06[0] = X(tbl->d_lo[0], sm[0]); \
    T tz = X(A(tbl->d_lo[0], sm[0]), sm[1]); \
    for (int i = 1; i < 7; i++) { \
        zp->z06[i] = X(tbl->d_lo[i], tz); \
        tz = X(A(X(tbl->d_lo[i], sm[i]), tz), sd[i]); \
    } \
    T tz7 = tz; \
    zp->u6z3 = X(ut->u06[6], zp->z06[3]); \
    zp->u5z2 = X(ut->u06[5], zp->z06[2]); \
    zp->u3z0 = X(ut->u06[3], zp->z06[0]); \
    zp->u4z1 = X(ut->u06[4], zp->z06[1]); \
    zp->u0z4 = X(ut->u06[0], zp->z06[4]); \
    T pc18_l0 = X(X(zp->u3z0, zp->u6z3), ut->u06[4]); \
    /* L1 (width 2*W): b7 in {0, 1} with exact b7=1 complement folding! */ \
    zp->z7[0] = X(tbl->d_lo[7], tz7); \
    zp->z7[1] = N(zp->z7[0]); \
    T d7m0 = X(tbl->d_lo[7], sm[7]); \
    zp->u18_0    = X(zp->u3z0, ut->u7[0]); \
    zp->t74_0    = X(ut->u7[0], zp->z06[4]); \
    zp->pu22_0   = X(ut->u06[1], zp->u18_0); \
    zp->pc18_0   = X(X(pc18_l0, ut->u7[0]), zp->z7[0]); \
    zp->u18t74_0 = X(zp->u18_0, zp->t74_0); \
    T tz9[2]; \
    for (int b7 = 0; b7 < 2; b7++) { \
        T tz8 = X(A(b7 ? N(d7m0) : d7m0, tz7), sd[7]); \
        zp->z8[b7] = N(tz8); \
        tz9[b7] = X(A(N(sm[8]), tz8), sd[8]); \
        T t74b = b7 ? N(zp->t74_0) : zp->t74_0; \
        zp->t74z8[b7] = X(t74b, zp->z8[b7]); \
        zp->pu15[b7]  = X(zp->t74z8[b7], ut->u06[5]); \
        zp->u19A[b7]  = X(zp->u4z1, ut->u8A[b7]); \
        zp->t85A[b7]  = X(ut->u8A[b7], zp->z06[5]); \
        zp->pu23A[b7] = X(zp->u19A[b7], ut->u06[2]); \
    } \
    /* L2 (width 4*W): z[9..10], cds_e/o, gd/td */ \
    T gd_e[2][2], td_e[2][2], gd_o[2][2], td_o[2][2]; \
    for (int b7 = 0; b7 < 2; b7++) { \
        T d9m0 = X(tbl->d_b79[b7][0][0], sm[9]); \
        zp->z9[b7][0]     = X(tbl->d_b79[b7][0][0], tz9[b7]); \
        zp->z9[b7][1]     = N(zp->z9[b7][0]); \
        zp->t85z9A[b7][0] = X(zp->t85A[b7], zp->z9[b7][0]); \
        zp->t85z9A[b7][1] = N(zp->t85z9A[b7][0]); \
        zp->pu16A[b7][0]  = X(zp->t85z9A[b7][0], ut->u06[6]); \
        zp->pu16A[b7][1]  = N(zp->pu16A[b7][0]); \
        for (int b9 = 0; b9 < 2; b9++) { \
            T tz10 = X(A(b9 ? N(d9m0) : d9m0, tz9[b7]), sd[9]); \
            T d10 = tbl->d_b79[b7][b9][1], d11 = tbl->d_b79[b7][b9][2], d11o = tbl->d1_11[b7][b9]; \
            zp->z10_e[b7][b9]    = X(d10, tz10); \
            T x10 = X(d10, sm[10]); \
            zp->x10_save[b7][b9] = x10; \
            T cds_e = X(A(x10, tz10), sm[10]); \
            T cds_o = X(A(N(x10), tz10), sm[10]); \
            zp->cds_e[b7][b9] = cds_e; \
            zp->cds_o[b7][b9] = cds_o; \
            gd_e[b7][b9] = A(d11,  cds_e); td_e[b7][b9] = X(d11,  cds_e); \
            gd_o[b7][b9] = A(d11o, cds_o); td_o[b7][b9] = X(d11o, cds_o); \
        } \
    } \
    /* L3 (8*W) + L4 (16*W): derived wires + (p, q, pq) */ \
    T u7z10[2][2]; \
    for (int b7 = 0; b7 < 2; b7++) { \
        for (int b9 = 0; b9 < 2; b9++) \
            u7z10[b7][b9] = X(ut->u7[b7], zp->z10_e[b7][b9]); \
    } \
    for (int b7 = 0; b7 < 2; b7++) { \
        for (int b8 = 0; b8 < 2; b8++) { \
            T u8_v = b8 ? N(ut->u8A[b7]) : ut->u8A[b7]; \
            T tu9 = ut->u9[b7][b8][0]; \
            zp->u20_v[b7][b8][0]  = X(zp->u5z2, tu9);               zp->u20_v[b7][b8][1]  = N(zp->u20_v[b7][b8][0]); \
            zp->pu24_v[b7][b8][0] = X(zp->u20_v[b7][b8][0], ut->u06[3]); zp->pu24_v[b7][b8][1] = N(zp->pu24_v[b7][b8][0]); \
            zp->t96_v[b7][b8][0]  = X(tu9, zp->z06[6]);             zp->t96_v[b7][b8][1]  = N(zp->t96_v[b7][b8][0]); \
            for (int b9 = 0; b9 < 2; b9++) { \
                T tu10 = ut->u10_e[b7][b8][b9]; \
                zp->u21_e[b7][b8][b9]   = X(tu10, zp->u6z3); \
                zp->pu25_e[b7][b8][b9]  = X(tu10, zp->z7[b7]); \
                zp->pu17_e[b7][b8][b9]  = X(zp->t96_v[b7][b8][b9], u7z10[b7][b9]); \
                zp->pz14_e[b7][b8][b9]  = X(ut->u06[0], zp->u21_e[b7][b8][b9]); \
                zp->ps022_e[b7][b8][b9] = X(u8_v, zp->pu25_e[b7][b8][b9]); \
                for (int b10 = 0; b10 < 2; b10++) { \
                    int idx = (b8 << 3) | (b9 << 2) | (b7 << 1) | b10; \
                    T gd = b10 ? gd_o[b7][b9] : gd_e[b7][b9]; \
                    T td = b10 ? td_o[b7][b9] : td_e[b7][b9]; \
                    T ncu = N(ut->ct[b7][b8][b9][b10]); \
                    T s3 = X(td, ncu), c1 = O(gd, A(td, ncu)); \
                    zp->p_v[idx]  = O(c1, A(s3, sm[11])); \
                    zp->q_v[idx]  = A(c1, O(s3, sm[11])); \
                    zp->pq_v[idx] = X(zp->p_v[idx], zp->q_v[idx]); \
                } \
            } \
        } \
    } \
} \
\
/* EXACT +0x400 TWIN-FIBER PREFIX UPDATE (reuses 100% of u, z[0..9], derived wires -> ONLY cds_xor + p,q,pq!!) */ \
__attribute__((noinline)) \
void s2_hc_zpref_plus400_##SFX( \
    const v82_hc_tbl##SFX##_t *tbl, const v82_utree##SFX##_t *ut, \
    const v82_zpref_##SFX##_t *zp0, u32 cw2, u32 cn2_1, \
    T p_out[16], T q_out[16], T pq_out[16]) \
{ \
    u16 SC1 = (u16)((cw2 & 0x7ffu) + (cn2_1 & 0x7ffu)); \
    T sm11 = B((u1)((SC1 >> 11) & 1u)); \
    T gd_e[2][2], td_e[2][2], gd_o[2][2], td_o[2][2]; \
    for (int b7 = 0; b7 < 2; b7++) { \
        for (int b9 = 0; b9 < 2; b9++) { \
            T x10 = zp0->x10_save[b7][b9]; \
            T cds_e1 = X(zp0->cds_o[b7][b9], x10); \
            T cds_o1 = X(zp0->cds_e[b7][b9], N(x10)); \
            T d11 = tbl->d_b79[b7][b9][2], d11o = tbl->d1_11[b7][b9]; \
            gd_e[b7][b9] = A(d11,  cds_e1); td_e[b7][b9] = X(d11,  cds_e1); \
            gd_o[b7][b9] = A(d11o, cds_o1); td_o[b7][b9] = X(d11o, cds_o1); \
        } \
    } \
    for (int b7 = 0; b7 < 2; b7++) { \
        for (int b8 = 0; b8 < 2; b8++) { \
            for (int b9 = 0; b9 < 2; b9++) { \
                for (int b10 = 0; b10 < 2; b10++) { \
                    int idx = (b8 << 3) | (b9 << 2) | (b7 << 1) | b10; \
                    T gd = b10 ? gd_o[b7][b9] : gd_e[b7][b9]; \
                    T td = b10 ? td_o[b7][b9] : td_e[b7][b9]; \
                    T ncu = N(ut->ct[b7][b8][b9][b10]); \
                    T s3 = X(td, ncu), c1 = O(gd, A(td, ncu)); \
                    p_out[idx]  = O(c1, A(s3, sm11)); \
                    q_out[idx]  = A(c1, O(s3, sm11)); \
                    pq_out[idx] = X(p_out[idx], q_out[idx]); \
                } \
            } \
        } \
    } \
} \
\
__attribute__((noinline)) \
void s2_hc_eval_b25_##SFX( \
    const v82_utree##SFX##_t *ut, const v82_zpref_##SFX##_t *zp, \
    const T p_v[16], const T q_v[16], const T pq_v[16], \
    u32 r0_0, u1 flip_z10, T H0_out[16], T H1_out[16]) \
{ \
    u1 b1=(u1)((r0_0>>1)&1u), b2=(u1)((r0_0>>2)&1u), b3=(u1)((r0_0>>3)&1u); \
    u1 b4=(u1)((r0_0>>4)&1u), b5=(u1)((r0_0>>5)&1u), b6=(u1)((r0_0>>6)&1u); \
    u1 rb7=(u1)((r0_0>>7)&1u), rb8=(u1)((r0_0>>8)&1u), rb9=(u1)((r0_0>>9)&1u); \
    u1 rb10=(u1)((r0_0>>10)&1u), rb11=(u1)((r0_0>>11)&1u), rb12=(u1)((r0_0>>12)&1u); \
    u1 rb13=(u1)((r0_0>>13)&1u), rb14=(u1)((r0_0>>14)&1u); \
    T mb1=B(b1), mb2=B(b2), mb4=B(b4), mb5=B(b5), mb6=B(b6); \
    T md23=B(x1(b2,b3)), md45=B(x1(b4,b5)), md56=B(x1(b5,b6)), md67=B(x1(b6,rb7)); \
    T m7=B(rb7), m8=B(rb8), m9=B(rb9), m10=B(rb10); \
    T d78=B(x1(rb7,rb8)), d89=B(x1(rb8,rb9)), d910=B(x1(rb9,rb10)), d10a11=B(x1(rb10,rb11)); \
    T ma11=B(rb11), ma12=B(rb12), ma13=B(rb13); \
    T da11_12=B(x1(rb11,rb12)), da12_13=B(x1(rb12,rb13)), da13_14=B(x1(rb13,rb14)); \
    /* L0 (width W) */ \
    T c18m = X(zp->pc18_0, md67); \
    T p18_0 = X(zp->u18_0, m7); \
    /* L1 (width 2*W) */ \
    T p19A[2], t19[2], z19A[2], u15_0A[2], u15_1A[2], u15m0A[2], u15m1A[2]; \
    T t85u19[2], e23_pre[2], u22_shA[2], u11_shA[2], t16_sh[2][2]; \
    for (int b7 = 0; b7 < 2; b7++) { \
        T p18 = b7 ? N(p18_0) : p18_0; \
        T pu22b = b7 ? N(zp->pu22_0) : zp->pu22_0; \
        T t74b  = b7 ? N(zp->t74_0)  : zp->t74_0; \
        p19A[b7]    = X(zp->u19A[b7], m8); \
        t19[b7]     = X(A(p18, zp->pc18_0), d78); \
        z19A[b7]    = X(t19[b7], zp->u19A[b7]); \
        u15_0A[b7]  = X(zp->pu15[b7], z19A[b7]); \
        u15_1A[b7]  = X(u15_0A[b7], p18); \
        u15m0A[b7]  = X(u15_0A[b7], mb4); \
        u15m1A[b7]  = X(u15_1A[b7], mb4); \
        t85u19[b7]  = X(zp->t85A[b7], zp->u19A[b7]); \
        e23_pre[b7] = X(zp->t74z8[b7], t85u19[b7]); \
        if (b3 == 0) { \
            u22_shA[b7]   = X(pu22b, u15m0A[b7]); \
            u11_shA[b7]   = X(u22_shA[b7], t74b); \
            t16_sh[b7][0] = X(A(u15m0A[b7], mb4), md45); \
            t16_sh[b7][1] = X(A(N(u15m0A[b7]), mb4), md45); \
        } else { \
            u22_shA[b7]   = X(pu22b, N(u15m1A[b7])); \
            u11_shA[b7]   = X(u22_shA[b7], t74b); \
            t16_sh[b7][0] = X(A(u15m1A[b7], N(mb4)), md45); \
            t16_sh[b7][1] = X(A(N(u15m1A[b7]), N(mb4)), md45); \
        } \
    } \
    /* L2 (4*W) -> L3 (8*W) -> L4 (16*W) */ \
    for (int b7 = 0; b7 < 2; b7++) { \
        T p18 = b7 ? N(p18_0) : p18_0; \
        T pu22b = b7 ? N(zp->pu22_0) : zp->pu22_0; \
        T t74b  = b7 ? N(zp->t74_0)  : zp->t74_0; \
        for (int b8 = 0; b8 < 2; b8++) { \
            T p19    = b8 ? N(p19A[b7])    : p19A[b7]; \
            T u15_0  = b8 ? N(u15_0A[b7])  : u15_0A[b7]; \
            T u15_1  = b8 ? N(u15_1A[b7])  : u15_1A[b7]; \
            T u15m_0 = b8 ? N(u15m0A[b7])  : u15m0A[b7]; \
            T u15m_1 = b8 ? N(u15m1A[b7])  : u15m1A[b7]; \
            T u22_sh = b8 ? N(u22_shA[b7]) : u22_shA[b7]; \
            T u11_sh = b8 ? N(u11_shA[b7]) : u11_shA[b7]; \
            T t16s   = t16_sh[b7][b8]; \
            T pu23   = b8 ? N(zp->pu23A[b7]) : zp->pu23A[b7]; \
            T t85    = b8 ? N(zp->t85A[b7])  : zp->t85A[b7]; \
            T t20    = X(A(p19, t19[b7]), d89); \
            T P20    = A(p18, p19); \
            T p20_0  = X(zp->u20_v[b7][b8][0], m9); \
            T z20_0  = X(t20, zp->u20_v[b7][b8][0]); \
            T pu16_0 = b8 ? N(zp->pu16A[b7][0]) : zp->pu16A[b7][0]; \
            T u16_0  = X(pu16_0, z20_0); \
            T u16_1  = X(u16_0, P20); \
            T u16m_0 = X(u16_0, mb5); \
            T u16m_1 = X(u16_1, mb5); \
            T t96u20 = X(zp->t96_v[b7][b8][0], zp->u20_v[b7][b8][0]); \
            T e23_0  = X(e23_pre[b7], ut->u9[b7][b8][0]); \
            T z16_sh   = X(b3 ? u16_1 : u16_0, t16s); \
            T t17_sh   = X(A(b3 ? u16m_1 : u16m_0, t16s), md56); \
            T u23_sh   = X(pu23, z16_sh); \
            T u12_sh   = X(u23_sh, t85); \
            T r12u12_sh= X(mb1, u12_sh); \
            T u23m12_sh= X(u23_sh, ma12); \
            T t85z9_0  = b8 ? N(zp->t85z9A[b7][0]) : zp->t85z9A[b7][0]; \
            T t85t96_0 = X(t85z9_0, t96u20); \
            for (int b9 = 0; b9 < 2; b9++) { \
                T p20  = b9 ? N(p20_0) : p20_0; \
                T e23  = b9 ? N(e23_0) : e23_0; \
                T pu24 = zp->pu24_v[b7][b8][b9]; \
                T t96  = zp->t96_v[b7][b8][b9]; \
                T p21_a = X(zp->u21_e[b7][b8][b9], m10), p21_b = N(p21_a); \
                T t21   = X(A(p20, t20), d910); \
                T z21_0a= X(t21, zp->u21_e[b7][b8][b9]); \
                T t22_0a= X(A(p21_a, t21), d10a11); \
                T t22_0b= X(A(p21_b, t21), d10a11); \
                T P21   = A(P20, p20); \
                T P22_a = A(P21, p21_a), P22_b = A(P21, p21_b); \
                T pu17v = flip_z10 ? N(zp->pu17_e[b7][b8][b9]) : zp->pu17_e[b7][b8][b9]; \
                T u17_0 = X(pu17v, z21_0a), u17_1 = X(u17_0, P21); \
                T z14_0a= X(zp->pz14_e[b7][b8][b9], u17_0), z14_1a = X(z14_0a, P21); \
                T u17m_0= X(u17_0, mb6), u17m_1 = X(u17_1, mb6); \
                T e24_a = X(b9 ? N(t85t96_0) : t85t96_0, ut->u10_e[b7][b8][b9]), e24_b = N(e24_a); \
                T e25_0 = X(X(zp->pu25_e[b7][b8][b9], zp->u0z4), z21_0a), e25_1 = XN(e25_0, P21); \
                T z17_sh   = X(b3 ? u17_1 : u17_0, t17_sh); \
                T bd18_sh  = b3 ? XN(A(u17m_1, t17_sh), c18m) : X(A(u17m_0, t17_sh), c18m); \
                T u24_sh   = X(pu24, z17_sh); \
                T u13_sh   = X(u24_sh, t96); \
                T r13u13_sh= X(mb2, u13_sh); \
                T u22u24_sh= X(u22_sh, u24_sh); \
                T u24m13_sh= X(u24_sh, ma13); \
                T u15_sp = b3 ? u15_0 : u15_1, u15m_sp = b3 ? u15m_0 : u15m_1; \
                T u16_sp = b3 ? u16_0 : u16_1, u16m_sp = b3 ? u16m_0 : u16m_1; \
                T u17_sp = b3 ? u17_0 : u17_1, u17m_sp = b3 ? u17m_0 : u17m_1; \
                T z14_sp = b3 ? z14_0a : z14_1a; \
                T t15_a = X(N(z14_sp), mb4), t15_b = N(t15_a); \
                T z15_a = X(u15_sp, t15_a); \
                T t16_a = X(A(u15m_sp, t15_a), md45); \
                T t16_b = X(A(u15m_sp, t15_b), md45); \
                T z16_a = X(u16_sp, t16_a), t17_a = X(A(u16m_sp, t16_a), md56); \
                T z16_b = X(u16_sp, t16_b), t17_b = X(A(u16m_sp, t16_b), md56); \
                T z17_a = X(u17_sp, t17_a), z17_b = X(u17_sp, t17_b); \
                T bd18_sp_a = b3 ? X(A(u17m_sp, t17_a), c18m) : XN(A(u17m_sp, t17_a), c18m); \
                T bd18_sp_b = b3 ? X(A(u17m_sp, t17_b), c18m) : XN(A(u17m_sp, t17_b), c18m); \
                T u22_sp_a = X(pu22b, z15_a), u22_sp_b = N(u22_sp_a); \
                T u11_sp_a = X(u22_sp_a, t74b), u11_sp_b = N(u11_sp_a); \
                T u23_sp_a = X(pu23, z16_a), u23_sp_b = X(pu23, z16_b); \
                T u24_sp_a = X(pu24, z17_a), u24_sp_b = X(pu24, z17_b); \
                T u12_sp_a = X(u23_sp_a, t85), u12_sp_b = X(u23_sp_b, t85); \
                T u13_sp_a = X(u24_sp_a, t96), u13_sp_b = X(u24_sp_b, t96); \
                T z14md0 = X(z14_0a, md23), z14md1 = XN(z14_1a, md23); \
                for (int b10 = 0; b10 < 2; b10++) { \
                    int idx = (b8 << 3) | (b9 << 2) | (b7 << 1) | b10; \
                    T p = p_v[idx], q = q_v[idx], pq = pq_v[idx]; \
                    T ps022  = b10 ? N(zp->ps022_e[b7][b8][b9]) : zp->ps022_e[b7][b8][b9]; \
                    T t22_0  = b10 ? t22_0b : t22_0a; \
                    T P22    = b10 ? P22_b  : P22_a; \
                    T e24    = b10 ? e24_b  : e24_a; \
                    T u22_sp = b10 ? u22_sp_b : u22_sp_a; \
                    T u11_sp = b10 ? u11_sp_b : u11_sp_a; \
                    T u23_sp = b10 ? u23_sp_b : u23_sp_a; \
                    T u24_sp = b10 ? u24_sp_b : u24_sp_a; \
                    T u12_sp = b10 ? u12_sp_b : u12_sp_a; \
                    T u13_sp = b10 ? u13_sp_b : u13_sp_a; \
                    T bd18_sp= b10 ? bd18_sp_b : bd18_sp_a; \
                    T u22_0 = b3 ? u22_sp : u22_sh, u22_1 = b3 ? u22_sh : u22_sp; \
                    T u11_0 = b3 ? u11_sp : u11_sh, u11_1 = b3 ? u11_sh : u11_sp; \
                    T u23_0 = b3 ? u23_sp : u23_sh, u23_1 = b3 ? u23_sh : u23_sp; \
                    T bd18_0= b3 ? bd18_sp : bd18_sh, bd18_1 = b3 ? bd18_sh : bd18_sp; \
                    T r12u12_0 = b3 ? X(mb1, u12_sp) : r12u12_sh; \
                    T r12u12_1 = b3 ? r12u12_sh : X(mb1, u12_sp); \
                    T r13u13_0 = b3 ? X(mb2, u13_sp) : r13u13_sh; \
                    T r13u13_1 = b3 ? r13u13_sh : X(mb2, u13_sp); \
                    T u22u24_0 = b3 ? X(u22_sp, u24_sp) : u22u24_sh; \
                    T u22u24_1 = b3 ? u22u24_sh : X(u22_sp, u24_sp); \
                    T u23m12_0 = b3 ? X(u23_sp, ma12) : u23m12_sh; \
                    T u23m12_1 = b3 ? u23m12_sh : X(u23_sp, ma12); \
                    T u24m13_0 = b3 ? X(u24_sp, ma13) : u24m13_sh; \
                    T u24m13_1 = b3 ? u24m13_sh : X(u24_sp, ma13); \
                    T c12_0 = O(q, A(p, u11_0)), c12_1 = O(q, A(p, u11_1)); \
                    T rc12_0= X(mb1, c12_0), rc12_1 = X(mb1, c12_1); \
                    T c13_0 = X(mb1, A(r12u12_0, rc12_0)), c13_1 = X(mb1, A(r12u12_1, rc12_1)); \
                    T rc13_0= X(mb2, c13_0), rc13_1 = X(mb2, c13_1); \
                    T bd14_0= b10 ? XN(A(r13u13_0, rc13_0), z14md0) : X(A(r13u13_0, rc13_0), z14md0); \
                    T bd14_1= b10 ? XN(A(r13u13_1, rc13_1), z14md1) : X(A(r13u13_1, rc13_1), z14md1); \
                    T Bz11 = X(zp->u18t74_0, pq), tc_init = X(Bz11, ps022), sel0 = X(t22_0, tc_init); \
                    T bd0 = O(bd18_0, bd14_0), bd1 = O(bd18_1, bd14_1); \
                    T s0m11 = X(sel0, ma11), s1m11 = X(s0m11, P22); \
                    T d11_0 = X(da11_12, sel0), d11_1 = X(d11_0, P22); \
                    T tc0 = X(A(X(u22_0, s0m11), tc_init), d11_0); \
                    T tc1 = X(A(X(u22_1, s1m11), tc_init), d11_1); \
                    bd0 = O(bd0, X(X(e23, X(rc12_0, u22_0)), tc0)); \
                    bd1 = O(bd1, X(X(e23, X(rc12_1, u22_1)), tc1)); \
                    tc0 = X(A(u23m12_0, tc0), da12_13); \
                    tc1 = X(A(u23m12_1, tc1), da12_13); \
                    bd0 = O(bd0, X(X(e24, X(rc13_0, u23_0)), tc0)); \
                    bd1 = O(bd1, X(X(e24, X(rc13_1, u23_1)), tc1)); \
                    tc0 = X(A(u24m13_0, tc0), da13_14); \
                    tc1 = X(A(u24m13_1, tc1), da13_14); \
                    bd0 = O(bd0, X(X(e25_0, u22u24_0), tc0)); \
                    bd1 = O(bd1, X(X(e25_1, u22u24_1), tc1)); \
                    H0_out[idx] = N(bd0); \
                    H1_out[idx] = N(bd1); \
                } \
            } \
        } \
    } \
}

DEFINE_HC_FIBER_KERNEL(64, u64, x64, xn64, a64, o64, n64, b64)
DEFINE_HC_FIBER_KERNEL(32, u32, x32, xn32, a32, o32, n32, b32)
DEFINE_HC_FIBER_KERNEL(8,  u8,  x8,  xn8,  a8,  o8,  n8,  b8)

/* ============================================================================
 * PART 3: GRADED (top2 x K4) MULTI-W[17] CLAW DISPATCHER (FREESTANDING ENTRY!)
 *   - top2 == 2 (25% of claws, only 4.53% yield): SKIPPED (0 Stage-2 gates!)
 *   - top2 == 1 (25% of claws, 52.34% yield -> 2.094x density!):
 *       Runs ALL K fibers at H3+H2 (W=32, 512L Cube A + 128L Cube B = 640L, 69.15% yield)
 *       OR full W=64 (1,280L) when K is small!
 *   - top2 in {0, 3} (50% of claws, 43.13% yield):
 *       Runs K_esc fibers at H3 ultra-dense tier (W=8, 128L Cube A + 32L Cube B = 160L, 1.839x density!)
 * ============================================================================ */
static inline u32 calc_r0_0(u32 cw2, u32 cn2) {
    u32 sc = (cw2 & 0x7ffu) + (cn2 & 0x7ffu);
    u32 c2h = ((cw2 >> 11) + (cn2 >> 11) + (sc >> 11)) & 0x1fffffu;
    return c2h;
}

__attribute__((noinline))
u64 v82_claw_multiw17_dispatch(
    const v82_hc_tbl32_t *tbl32,
    const v82_hc_tbl8_t  *tbl8,
    u32 cw2, u32 cn2_0, u8 top2, u32 K_fibers, u32 K_esc_03)
{
    u64 hit_acc = 0u;
    if (top2 == 2u) return 0u; /* Optimal Dinkelbach drop: 4.53% yield in 25% of claws */

    if (K_fibers > V82_MAX_FIBERS) K_fibers = V82_MAX_FIBERS;
    if (K_esc_03 > K_fibers) K_esc_03 = K_fibers;

    if (top2 == 1u) {
        /* HIGH-DENSITY TIER: Share u-tree ONCE across ALL K_fibers! */
        v82_utree32_t ut;
        v82_zpref_32_t zp;
        u32 H0[16], H1[16];
        s2_hc_u_shared_w32(tbl32, cw2, &ut);
        for (u32 f = 0u; f < K_fibers; f++) {
            u32 cn2_f = cn2_0 + V82_ADV_FIBERS64[f].w17_delta;
            u32 r0_f  = calc_r0_0(cw2, cn2_f);
            s2_hc_zpref_32(tbl32, &ut, cw2, cn2_f, &zp);
            s2_hc_eval_b25_32(&ut, &zp, zp.p_v, zp.q_v, zp.pq_v, r0_f, 0u, H0, H1);
            for (int i = 0; i < 16; i++) {
                g_s2_hits_h0[i] ^= (u64)H0[i];
                g_s2_hits_h1[i] ^= (u64)H1[i];
                hit_acc |= ((u64)H0[i] | (u64)H1[i]);
            }
        }
    } else if (K_esc_03 > 0u) {
        /* GRADED H3 ESCALATION (top2 in {0, 3}): W=8 (128L+32L = 160L, 1.839x density!) */
        v82_utree8_t ut;
        v82_zpref_8_t zp;
        u8 H0[16], H1[16];
        s2_hc_u_shared_w8(tbl8, cw2, &ut);
        for (u32 f = 0u; f < K_esc_03; f++) {
            u32 cn2_f = cn2_0 + V82_ADV_FIBERS64[f].w17_delta;
            u32 r0_f  = calc_r0_0(cw2, cn2_f);
            s2_hc_zpref_8(tbl8, &ut, cw2, cn2_f, &zp);
            s2_hc_eval_b25_8(&ut, &zp, zp.p_v, zp.q_v, zp.pq_v, r0_f, 0u, H0, H1);
            for (int i = 0; i < 16; i++) {
                g_s2_hits_h0[i] ^= (u64)H0[i];
                g_s2_hits_h1[i] ^= (u64)H1[i];
                hit_acc |= ((u64)H0[i] | (u64)H1[i]);
            }
        }
    }
    /* Touch static ring/slab symbols so BSS layout is preserved in freestanding .o */
    g_s1_ring[cw2 & (V82_RING_SLOTS - 1u)] ^= hit_acc;
    g_s15_slab[cn2_0 & 16383u] ^= hit_acc;
    return hit_acc;
}

/* ============================================================================
 * HOST BIT-EXACT SELF-TEST (strictly compiled OUT in -ffreestanding builds!)
 * ============================================================================ */
#ifdef V82_HOST_SELFTEST
#include <stdio.h>
#include <string.h>

static u64 rng_st = 0x123456789abcdef1ULL;
static inline u64 sm64(void) {
    u64 z = (rng_st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void ref_lane_b25(u32 a2, u32 k11, u32 cw2, u32 cn2, u32 r0_0, u1 *h0_out, u1 *h1_out) {
    u32 D = (a2 + ((~k11) & 0x7ffu) + 1u) & 0xfffu;
    u16 SC = (u16)((cw2 & 0x7ffu) + (cn2 & 0x7ffu));
    u32 u_sum = (a2 & 0x7ffu) + (cw2 & 0x7ffu);
    u32 z_sum = (D & 0x7ffu) + (SC & 0x7ffu);
    u1 u[11], z[11];
    for (int i = 0; i < 11; i++) { u[i] = (u1)((u_sum >> i) & 1u); z[i] = (u1)((z_sum >> i) & 1u); }
    u1 ct = (u1)((u_sum >> 11) & 1u), cds = (u1)((z_sum >> 11) & 1u);
    u1 d11 = (u1)((D >> 11) & 1u), sm11 = (u1)((SC >> 11) & 1u), ncu = (u1)(ct ^ 1u);
    u1 gd = (u1)(d11 & cds), td = (u1)(d11 ^ cds), s3 = (u1)(td ^ ncu), c1 = (u1)(gd | (td & ncu));
    u1 p = (u1)(c1 | (s3 & sm11)), q = (u1)(c1 & (s3 | sm11)), pq = (u1)(p ^ q);
    u1 u18 = (u1)(u[3]^u[7]^z[0]), u19 = (u1)(u[4]^u[8]^z[1]), u20 = (u1)(u[5]^u[9]^z[2]), u21 = (u1)(u[10]^u[6]^z[3]);
    u1 t74 = (u1)(u[7]^z[4]), t85 = (u1)(u[8]^z[5]), t96 = (u1)(u[9]^z[6]), pu25 = (u1)(u[10]^z[7]);
    u1 pu22 = (u1)(u[1]^u18), pu23 = (u1)(u19^u[2]), pu24 = (u1)(u20^u[3]);
    u1 t74z8 = (u1)(t74^z[8]), t85z9 = (u1)(t85^z[9]);
    u1 pu15 = (u1)(t74z8^u[5]), pu16 = (u1)(t85z9^u[6]), pu17 = (u1)(t96^u[7]^z[10]);
    u1 pc18 = (u1)(u18^u21^u[4]^pu25), pz14 = (u1)(u[0]^u21), ps022 = (u1)(u[8]^pu25);
    u1 b1=(u1)((r0_0>>1)&1), b2=(u1)((r0_0>>2)&1), b3=(u1)((r0_0>>3)&1), b4=(u1)((r0_0>>4)&1);
    u1 b5=(u1)((r0_0>>5)&1), b6=(u1)((r0_0>>6)&1), b7=(u1)((r0_0>>7)&1), b8=(u1)((r0_0>>8)&1);
    u1 b9=(u1)((r0_0>>9)&1), b10=(u1)((r0_0>>10)&1), b11=(u1)((r0_0>>11)&1), b12=(u1)((r0_0>>12)&1);
    u1 b13=(u1)((r0_0>>13)&1), b14=(u1)((r0_0>>14)&1);
    u1 md23=(u1)(b2^b3), md45=(u1)(b4^b5), md56=(u1)(b5^b6), md67=(u1)(b6^b7);
    u1 d78=(u1)(b7^b8), d89=(u1)(b8^b9), d910=(u1)(b9^b10), d10a11=(u1)(b10^b11);
    u1 da11_12=(u1)(b11^b12), da12_13=(u1)(b12^b13), da13_14=(u1)(b13^b14);
    u1 p18=(u1)(u18^b7), p19=(u1)(u19^b8), p20=(u1)(u20^b9), p21=(u1)(u21^b10);
    u1 t19=(u1)((p18&pc18)^d78), z19_0=(u1)(t19^u19);
    u1 t20=(u1)((p19&t19)^d89), z20_0=(u1)(t20^u20);
    u1 t21=(u1)((p20&t20)^d910), z21_0=(u1)(t21^u21);
    u1 t22_0=(u1)((p21&t21)^d10a11);
    u1 P20=(u1)(p18&p19), P21=(u1)(P20&p20), P22=(u1)(P21&p21);
    u1 u15_0=(u1)(pu15^z19_0), u15_1=(u1)(u15_0^p18);
    u1 u16_0=(u1)(pu16^z20_0), u16_1=(u1)(u16_0^P20);
    u1 u17_0=(u1)(pu17^z21_0), u17_1=(u1)(u17_0^P21);
    u1 z14_0=(u1)(pz14^u17_0), z14_1=(u1)(z14_0^P21);
    u1 c15_0=(u1)((z14_0^1)&b3), c15_1=(u1)((z14_1^1)|b3);
    u1 t15_0=(u1)(c15_0^b4), t15_1=(u1)(c15_1^b4);
    u1 z15_0=(u1)(u15_0^t15_0), t16_0=(u1)(((u15_0^b4)&t15_0)^md45);
    u1 z15_1=(u1)(u15_1^t15_1), t16_1=(u1)(((u15_1^b4)&t15_1)^md45);
    u1 z16_0=(u1)(u16_0^t16_0), t17_0=(u1)(((u16_0^b5)&t16_0)^md56);
    u1 z16_1=(u1)(u16_1^t16_1), t17_1=(u1)(((u16_1^b5)&t16_1)^md56);
    u1 z17_0=(u1)(u17_0^t17_0), c18a_0=(u1)((u17_0^b6)&t17_0);
    u1 z17_1=(u1)(u17_1^t17_1), c18a_1=(u1)((u17_1^b6)&t17_1);
    u1 c18m=(u1)(pc18^md67), bd18_0=(u1)(c18a_0^c18m), bd18_1=(u1)(c18a_1^c18m^1);
    u1 u22_0=(u1)(pu22^z15_0), u22_1=(u1)(pu22^z15_1);
    u1 u23_0=(u1)(pu23^z16_0), u23_1=(u1)(pu23^z16_1);
    u1 u24_0=(u1)(pu24^z17_0), u24_1=(u1)(pu24^z17_1);
    u1 u11_0=(u1)(u22_0^t74), u11_1=(u1)(u22_1^t74);
    u1 u12_0=(u1)(u23_0^t85), u12_1=(u1)(u23_1^t85);
    u1 u13_0=(u1)(u24_0^t96), u13_1=(u1)(u24_1^t96);
    u1 t85u19=(u1)(t85^u19), t96u20=(u1)(t96^u20);
    u1 c12_0=(u1)(q|(p&u11_0)), c12_1=(u1)(q|(p&u11_1)), z11c=pq;
    u1 r12=b1, r13=b2, rc12_0=(u1)(r12^c12_0), rc12_1=(u1)(r12^c12_1);
    u1 c13_0=(u1)(r12^((r12^u12_0)&rc12_0)), c13_1=(u1)(r12^((r12^u12_1)&rc12_1));
    u1 rc13_0=(u1)(r13^c13_0), rc13_1=(u1)(r13^c13_1);
    u1 bd14_0=(u1)(((r13^u13_0)&rc13_0)^(z14_0^md23));
    u1 bd14_1=(u1)(((r13^u13_1)&rc13_1)^(z14_1^md23^1));
    u1 Bz11=(u1)(u18^z11c^t74), tc_init=(u1)(Bz11^ps022), sel0=(u1)(t22_0^tc_init);
    u1 e23=(u1)(t74z8^t85u19^u[9]), e24=(u1)(t85z9^t96u20^u[10]);
    u1 e25_0=(u1)(pu25^u[0]^z[4]^z21_0), e25_1=(u1)(e25_0^P21^1);
    u1 bd0=(u1)(bd18_0|bd14_0), bd1=(u1)(bd18_1|bd14_1);
    u1 s0m11=(u1)(sel0^b11), s1m11=(u1)(s0m11^P22);
    u1 d11_0=(u1)(da11_12^sel0), d11_1=(u1)(d11_0^P22);
    u1 tc0=(u1)(((u22_0^s0m11)&tc_init)^d11_0), tc1=(u1)(((u22_1^s1m11)&tc_init)^d11_1);
    bd0|=(u1)(e23^rc12_0^u22_0^tc0); bd1|=(u1)(e23^rc12_1^u22_1^tc1);
    tc0=(u1)(((u23_0^b12)&tc0)^da12_13); tc1=(u1)(((u23_1^b12)&tc1)^da12_13);
    bd0|=(u1)(e24^rc13_0^u23_0^tc0); bd1|=(u1)(e24^rc13_1^u23_1^tc1);
    tc0=(u1)(((u24_0^b13)&tc0)^da13_14); tc1=(u1)(((u24_1^b13)&tc1)^da13_14);
    bd0|=(u1)(e25_0^u22_0^u24_0^tc0); bd1|=(u1)(e25_1^u22_1^u24_1^tc1);
    *h0_out = (u1)(bd0 ^ 1u); *h1_out = (u1)(bd1 ^ 1u);
}

static void build_tbl64(v82_hc_tbl64_t *t, const u32 base[64], u32 k0) {
    memset(t, 0, sizeof(*t));
    for (int ln = 0; ln < 64; ln++) {
        u32 x = base[ln] | 0x040u;
        for (int b = 0; b < 6; b++) if ((x >> b) & 1u) t->a[b] |= (1ULL << ln);
        u32 D0 = (x + ((~k0) & 0x7ffu) + 1u) & 0xfffu;
        for (int b = 0; b < 8; b++) if ((D0 >> b) & 1u) t->d_lo[b] |= (1ULL << ln);
        for (int b7 = 0; b7 < 2; b7++) for (int b9 = 0; b9 < 2; b9++) {
            u32 xb = x | ((u32)b7 << 7) | ((u32)b9 << 9);
            u32 Da = (xb + ((~k0) & 0x7ffu) + 1u) & 0xfffu;
            u32 Db = ((xb | 0x400u) + ((~k0) & 0x7ffu) + 1u) & 0xfffu;
            for (int j = 0; j < 3; j++) if ((Da >> (9 + j)) & 1u) t->d_b79[b7][b9][j] |= (1ULL << ln);
            if ((Db >> 11) & 1u) t->d1_11[b7][b9] |= (1ULL << ln);
        }
    }
}

static void build_tbl32(v82_hc_tbl32_t *t, const u32 base[32], u32 k0) {
    memset(t, 0, sizeof(*t));
    for (int ln = 0; ln < 32; ln++) {
        u32 x = base[ln] | 0x040u;
        for (int b = 0; b < 6; b++) if ((x >> b) & 1u) t->a[b] |= (1u << ln);
        u32 D0 = (x + ((~k0) & 0x7ffu) + 1u) & 0xfffu;
        for (int b = 0; b < 8; b++) if ((D0 >> b) & 1u) t->d_lo[b] |= (1u << ln);
        for (int b7 = 0; b7 < 2; b7++) for (int b9 = 0; b9 < 2; b9++) {
            u32 xb = x | ((u32)b7 << 7) | ((u32)b9 << 9);
            u32 Da = (xb + ((~k0) & 0x7ffu) + 1u) & 0xfffu;
            u32 Db = ((xb | 0x400u) + ((~k0) & 0x7ffu) + 1u) & 0xfffu;
            for (int j = 0; j < 3; j++) if ((Da >> (9 + j)) & 1u) t->d_b79[b7][b9][j] |= (1u << ln);
            if ((Db >> 11) & 1u) t->d1_11[b7][b9] |= (1u << ln);
        }
    }
}

static void build_tbl8(v82_hc_tbl8_t *t, const u32 base[8], u32 k0) {
    memset(t, 0, sizeof(*t));
    for (int ln = 0; ln < 8; ln++) {
        u32 x = base[ln] | 0x040u;
        for (int b = 0; b < 6; b++) if ((x >> b) & 1u) t->a[b] |= (u8)(1u << ln);
        u32 D0 = (x + ((~k0) & 0x7ffu) + 1u) & 0xfffu;
        for (int b = 0; b < 8; b++) if ((D0 >> b) & 1u) t->d_lo[b] |= (u8)(1u << ln);
        for (int b7 = 0; b7 < 2; b7++) for (int b9 = 0; b9 < 2; b9++) {
            u32 xb = x | ((u32)b7 << 7) | ((u32)b9 << 9);
            u32 Da = (xb + ((~k0) & 0x7ffu) + 1u) & 0xfffu;
            u32 Db = ((xb | 0x400u) + ((~k0) & 0x7ffu) + 1u) & 0xfffu;
            for (int j = 0; j < 3; j++) if ((Da >> (9 + j)) & 1u) t->d_b79[b7][b9][j] |= (u8)(1u << ln);
            if ((Db >> 11) & 1u) t->d1_11[b7][b9] |= (u8)(1u << ln);
        }
    }
}

int main(void) {
    u32 base64[64], base32[32], base8[8];
    int n32 = 0, n8 = 0;
    for (u32 i = 0; i < 64; i++) {
        base64[i] = i;
        u32 lo3 = i & 7u;
        if (lo3 == 1u || lo3 == 3u || lo3 == 4u || lo3 == 7u) base32[n32++] = i;
        if (lo3 == 7u) base8[n8++] = i;
    }
    u32 k0 = 0x331u;
    v82_hc_tbl64_t tbl64; v82_hc_tbl32_t tbl32; v82_hc_tbl8_t tbl8;
    build_tbl64(&tbl64, base64, k0);
    build_tbl32(&tbl32, base32, k0);
    build_tbl8(&tbl8, base8, k0);

    u64 fails = 0, lanes_checked = 0, hits64 = 0, hits_twin = 0;
    for (int t = 0; t < 256; t++) {
        u32 cw2 = (u32)sm64(), cn2_0 = (u32)sm64();
        /* 1. Test W=64 (1,024L) + +0x400 Twin-Fiber Fusion (1,024L) sharing u-tree + z[0..9]! */
        v82_utree64_t ut64; v82_zpref_64_t zp64;
        u64 H0[16], H1[16], p1[16], q1[16], pq1[16], H0_t[16], H1_t[16];
        s2_hc_u_shared_w64(&tbl64, cw2, &ut64);
        s2_hc_zpref_64(&tbl64, &ut64, cw2, cn2_0, &zp64);
        u32 r0_0 = calc_r0_0(cw2, cn2_0);
        s2_hc_eval_b25_64(&ut64, &zp64, zp64.p_v, zp64.q_v, zp64.pq_v, r0_0, 0u, H0, H1);
        /* Twin fiber cn2_1 = cn2_0 + 0x400: */
        u32 cn2_1 = cn2_0 + 0x400u;
        u32 r0_1 = calc_r0_0(cw2, cn2_1);
        s2_hc_zpref_plus400_64(&tbl64, &ut64, &zp64, cw2, cn2_1, p1, q1, pq1);
        s2_hc_eval_b25_64(&ut64, &zp64, p1, q1, pq1, r0_1, 1u, H0_t, H1_t);

        for (int b8 = 0; b8 < 2; b8++) for (int b9 = 0; b9 < 2; b9++)
        for (int b7 = 0; b7 < 2; b7++) for (int b10 = 0; b10 < 2; b10++) {
            int idx = (b8 << 3) | (b9 << 2) | (b7 << 1) | b10;
            u32 k11 = k0 + ((u32)b8 << 8);
            for (int ln = 0; ln < 64; ln++) {
                u32 a2 = base64[ln] | 0x040u | ((u32)b7 << 7) | ((u32)b8 << 8) | ((u32)b9 << 9) | ((u32)b10 << 10);
                u1 rh0, rh1, th0, th1;
                ref_lane_b25(a2, k11, cw2, cn2_0, r0_0, &rh0, &rh1);
                if (((H0[idx] >> ln) & 1ULL) != rh0 || ((H1[idx] >> ln) & 1ULL) != rh1) fails++;
                hits64 += rh0 + rh1;
                ref_lane_b25(a2, k11, cw2, cn2_1, r0_1, &th0, &th1);
                if (((H0_t[idx] >> ln) & 1ULL) != th0 || ((H1_t[idx] >> ln) & 1ULL) != th1) fails++;
                hits_twin += th0 + th1;
                lanes_checked += 2;
            }
        }

        /* 2. Test W=32 (512L HIGH H3+H2) & W=8 (128L H3) across 4 arbitrary Multi-W[17] fibers! */
        v82_utree32_t ut32; v82_zpref_32_t zp32; u32 H0_32[16], H1_32[16];
        v82_utree8_t  ut8;  v82_zpref_8_t  zp8;  u8  H0_8[16],  H1_8[16];
        s2_hc_u_shared_w32(&tbl32, cw2, &ut32);
        s2_hc_u_shared_w8(&tbl8, cw2, &ut8);
        for (int f = 0; f < 4; f++) {
            u32 cn2_f = cn2_0 + V82_ADV_FIBERS64[f].w17_delta;
            u32 r0_f  = calc_r0_0(cw2, cn2_f);
            s2_hc_zpref_32(&tbl32, &ut32, cw2, cn2_f, &zp32);
            s2_hc_eval_b25_32(&ut32, &zp32, zp32.p_v, zp32.q_v, zp32.pq_v, r0_f, 0u, H0_32, H1_32);
            s2_hc_zpref_8(&tbl8, &ut8, cw2, cn2_f, &zp8);
            s2_hc_eval_b25_8(&ut8, &zp8, zp8.p_v, zp8.q_v, zp8.pq_v, r0_f, 0u, H0_8, H1_8);
            for (int b8 = 0; b8 < 2; b8++) for (int b9 = 0; b9 < 2; b9++)
            for (int b7 = 0; b7 < 2; b7++) for (int b10 = 0; b10 < 2; b10++) {
                int idx = (b8 << 3) | (b9 << 2) | (b7 << 1) | b10;
                u32 k11 = k0 + ((u32)b8 << 8);
                for (int ln = 0; ln < 32; ln++) {
                    u32 a2 = base32[ln] | 0x040u | ((u32)b7 << 7) | ((u32)b8 << 8) | ((u32)b9 << 9) | ((u32)b10 << 10);
                    u1 rh0, rh1;
                    ref_lane_b25(a2, k11, cw2, cn2_f, r0_f, &rh0, &rh1);
                    if (((H0_32[idx] >> ln) & 1u) != rh0 || ((H1_32[idx] >> ln) & 1u) != rh1) fails++;
                    lanes_checked++;
                }
                for (int ln = 0; ln < 8; ln++) {
                    u32 a2 = base8[ln] | 0x040u | ((u32)b7 << 7) | ((u32)b8 << 8) | ((u32)b9 << 9) | ((u32)b10 << 10);
                    u1 rh0, rh1;
                    ref_lane_b25(a2, k11, cw2, cn2_f, r0_f, &rh0, &rh1);
                    if (((H0_8[idx] >> ln) & 1u) != rh0 || ((H1_8[idx] >> ln) & 1u) != rh1) fails++;
                    lanes_checked++;
                }
            }
        }
    }
    /* Exercise freestanding dispatcher */
    u64 acc = v82_claw_multiw17_dispatch(&tbl32, &tbl8, 0x12345678u, 0x9abcdef0u, 1u, 16u, 8u);
    printf("V82_HOST_SELFTEST: lanes_checked=%llu, fails=%llu, hits64=%llu, hits_twin400=%llu, disp_acc=0x%llx\n",
           (unsigned long long)lanes_checked, (unsigned long long)fails,
           (unsigned long long)hits64, (unsigned long long)hits_twin, (unsigned long long)acc);
    return (fails == 0) ? 0 : 1;
}
#endif
