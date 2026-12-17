// Standalone C++17 39-Step SHA-256 SFS Collision Witness Finisher for b=31 K_31-NAF5
//
// Given any full 39-round schedule-coupled Steps 8..17 CORE_31-NAF5 witness
// (e.g., produced by `build_r39_b31_naf5_q4bp.py verify`), deterministically samples
// Steps 18..26 on carrier C00 (Y0 + Z0), rewinds W[0..7] and Steps 0..7 to a common
// chaining value CV, and outputs independently verified 39-step FIPS-180-4 SHA-256
// semi-free-start collisions (distinct at 64 steps) in < 1 second.
//
// Compile:
//   g++ -O3 -std=c++17 -Wall -Wextra finish_b31_sfs.cpp -o finish_b31_sfs

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <map>
#include <regex>
#include <string>

using u32 = uint32_t;
using u64 = uint64_t;

static const u32 K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline u32 rotr(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22); }
static inline u32 S1(u32 x) { return rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25); }
static inline u32 s0(u32 x) { return rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10); }
static inline u32 ch(u32 x, u32 y, u32 z) { return (x & y) ^ ((~x) & z); }
static inline u32 maj(u32 x, u32 y, u32 z) { return (x & y) ^ (x & z) ^ (y & z); }

struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed) {}
    u32 next32() {
        u64 z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return static_cast<u32>(z ^ (z >> 31));
    }
};

static void compress_r(const u32 cv[8], const u32 m[16], int rounds, u32 out[8]) {
    u32 w[64];
    for (int i = 0; i < 16; i++) w[i] = m[i];
    for (int i = 16; i < rounds; i++) w[i] = s1(w[i - 2]) + w[i - 7] + s0(w[i - 15]) + w[i - 16];
    u32 a = cv[0], b = cv[1], c = cv[2], d = cv[3], e = cv[4], f = cv[5], g = cv[6], h = cv[7];
    for (int i = 0; i < rounds; i++) {
        u32 t1 = h + S1(e) + ch(e, f, g) + K[i] + w[i];
        u32 t2 = S0(a) + maj(a, b, c);
        h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    out[0] = cv[0] + a; out[1] = cv[1] + b; out[2] = cv[2] + c; out[3] = cv[3] + d;
    out[4] = cv[4] + e; out[5] = cv[5] + f; out[6] = cv[6] + g; out[7] = cv[7] + h;
}

static void bwd8(u32 a4, u32 a5, u32 a6, u32 a7, u32 e4, u32 e5, u32 e6, u32 e7, const u32 w[8], u32 cv[8]) {
    u32 a = a7, b = a6, c = a5, d = a4, e = e7, f = e6, g = e5, h = e4;
    for (int r = 7; r >= 0; r--) {
        u32 t2 = S0(b) + maj(b, c, d);
        u32 t1 = a - t2;
        u32 na = e - t1;
        u32 ne = t1 - S1(f) - ch(f, g, h) - K[r] - w[r];
        a = b; b = c; c = d; d = na; e = f; f = g; g = h; h = ne;
    }
    cv[0] = a; cv[1] = b; cv[2] = c; cv[3] = d; cv[4] = e; cv[5] = f; cv[6] = g; cv[7] = h;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <FULL39_CORE31.txt> [num_witnesses=12]\n", argv[0]);
        return 1;
    }
    int want = (argc >= 3) ? std::atoi(argv[2]) : 12;
    std::ifstream in(argv[1]);
    std::string txt((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    std::regex re(R"(\(([A-Z]\d+)\s+#x([0-9a-fA-F]{8})\))");
    std::map<std::string, u32> v;
    for (auto it = std::sregex_iterator(txt.begin(), txt.end(), re); it != std::sregex_iterator(); ++it) {
        v[(*it)[1].str()] = static_cast<u32>(std::stoul((*it)[2].str(), nullptr, 16));
    }
    u32 A[18], B[18], E[18], F[18];
    for (int r = 5; r <= 17; r++) {
        A[r] = v["A" + std::to_string(r)];
        E[r] = v["E" + std::to_string(r)];
        auto itB = v.find("B" + std::to_string(r));
        auto itF = v.find("F" + std::to_string(r));
        B[r] = (r >= 8 && itB != v.end()) ? itB->second : A[r];
        F[r] = (r >= 8 && itF != v.end()) ? itF->second : E[r];
    }
    A[4] = B[4] = E[8] - A[8] + S0(A[7]) + maj(A[7], A[6], A[5]);
    E[4] = F[4] = 0u;
    u32 W1[18] = {}, W2[18] = {}, dW[18] = {};
    for (int r = 8; r <= 17; r++) {
        W1[r] = E[r] - A[r - 4] - E[r - 4] - S1(E[r - 1]) - ch(E[r - 1], E[r - 2], E[r - 3]) - K[r];
        W2[r] = F[r] - B[r - 4] - F[r - 4] - S1(F[r - 1]) - ch(F[r - 1], F[r - 2], F[r - 3]) - K[r];
        dW[r] = W2[r] - W1[r];
    }
    const u32 H = 0x80000000u, Z = 0x06020000u, Y = 0x00100040u, d19 = 0xfff00040u;
    const u32 dW9 = dW[9], dW11 = dW[11], dW12 = dW[12];
    u32 nds0_12 = 0u - (s0(W2[12]) - s0(W1[12]));
    u32 nds1_16 = 0u - (s1(W2[16]) - s1(W1[16]));
    u32 nds1_17 = 0u - (s1(W2[17]) - s1(W1[17]));
    u32 ds0_16  = s0(W2[16]) - s0(W1[16]);
    u32 ds0_17  = s0(W2[17]) - s0(W1[17]);
    std::printf("Core loaded: dW9=%08x dW11=%08x (-ds0(W12)=%08x -ds1(W16)=%08x) dW12=%08x (-ds1(W17)=%08x)\n",
                dW9, dW11, nds0_12, nds1_16, dW12, nds1_17);
    if (dW11 != nds0_12 || dW11 != nds1_16 || dW12 != nds1_17 || (ds0_16 + Z) != 0u || (ds0_17 + dW9) != 0u) {
        std::fprintf(stderr, "ERROR: Core does not satisfy full 39-round W[18,19,27,31,32] schedule closure!\n");
        return 2;
    }

    u32 xM = (E[17] ^ F[17]) | (E[16] ^ F[16]);
    u32 bde = (B[15] - A[15]) + (F[15] - E[15]);
    u32 e18_base = 0u;
    bool got_e18b = false;
    u32 s = 0u;
    while (true) {
        if (bde + ch(s, F[17], F[16]) - ch(s, E[17], E[16]) == d19) {
            e18_base = s;
            got_e18b = true;
            break;
        }
        if (s == xM) break;
        s = (s - xM) & xM;
    }
    if (!got_e18b) {
        std::fprintf(stderr, "ERROR: no valid e18_base on xM\n");
        return 3;
    }

    u32 dCh10 = ch(F[9], F[8], E[7]) - ch(E[9], E[8], E[7]);
    u32 cw11 = E[11] - A[7] - S1(E[10]) - ch(E[10], E[9], E[8]) - K[11];
    const u32 XM = 0x14044aa8u;
    const bool dw11_on_xm = (((XM - dW11) & 1u) == 0u) && ((((XM - dW11) >> 1) & ~XM) == 0u);
    const u32 w11_zc = dw11_on_xm ? (((XM - dW11) >> 1) & XM) : (W1[11] & XM);

    Rng rng(0x31a5f00d20261216ULL);
    int found = 0;
    u64 tries = 0;

    while (found < want) {
        u32 w11 = W1[11], e7 = E[7];
        for (int t = 0; t < 100000; t++) {
            u32 cand = (rng.next32() & ~XM) | w11_zc;
            u32 ce7 = cw11 - cand;
            if ((ch(F[9], F[8], ce7) - ch(E[9], E[8], ce7)) == dCh10) {
                w11 = cand;
                e7 = ce7;
                break;
            }
        }
        u32 w10 = 0, e6 = 0;
        while (true) {
            u32 c = rng.next32();
            if ((s0(c + H) - s0(c)) != (0u - dW9)) continue;
            u32 ce6 = E[10] - A[6] - S1(E[9]) - ch(E[9], E[8], e7) - K[10] - c;
            if (((ce6 ^ e7) >> 31) != 0u) continue;
            w10 = c;
            e6 = ce6;
            break;
        }
        u32 w9 = 0, e5 = 0;
        while (true) {
            u32 c = rng.next32();
            if ((s0(c + dW9) - s0(c)) == Z) {
                w9 = c;
                e5 = E[9] - A[5] - S1(E[8]) - ch(E[8], e7, e6) - K[9] - w9;
                break;
            }
        }
        u32 e18 = 0, a18 = 0, w18 = 0;
        u32 c_a18 = (0u - A[14]) + S0(A[17]) + maj(A[17], A[16], A[15]);
        while (true) {
            u32 cand = (rng.next32() & ~xM) | e18_base;
            u32 ca18 = cand + c_a18;
            u32 dS0_18 = S0(ca18 ^ H) - S0(ca18);
            u32 dMj_18 = maj(ca18 ^ H, A[17], B[16]) - maj(ca18, A[17], A[16]);
            if ((d19 - (B[15] - A[15]) + dS0_18 + dMj_18) == 0u) {
                e18 = cand;
                a18 = ca18;
                w18 = e18 - A[14] - E[14] - S1(E[17]) - ch(E[17], E[16], E[15]) - K[18];
                break;
            }
        }
        u32 e19 = 0, a19 = 0, w19 = 0;
        u32 c_a19 = (0u - A[15]) + S0(a18) + maj(a18, A[17], A[16]);
        while (true) {
            u32 cand = (rng.next32() & ~Y) | 0x00100000u;
            u32 ca19 = cand + c_a19;
            if (((ca19 ^ A[17]) >> 31) != 0u) continue;
            if (((F[16] - E[16]) + (S1(cand ^ Y) - S1(cand)) + (ch(cand ^ Y, e18, F[17]) - ch(cand, e18, E[17]))) == 0u) {
                e19 = cand;
                a19 = ca19;
                w19 = e19 - A[15] - E[15] - S1(e18) - ch(e18, E[17], E[16]) - K[19];
                break;
            }
        }
        u32 e20 = 0, a20 = 0, w20 = 0;
        u32 c_a20 = (0u - A[16]) + S0(a19) + maj(a19, a18, A[17]);
        while (true) {
            u32 cand = rng.next32() | Z;
            u32 ca20 = cand + c_a20;
            if (((ca20 ^ a19) >> 31) != 0u) continue;
            if (((F[17] - E[17]) + (S1(cand - Z) - S1(cand)) + (ch(cand - Z, e19 ^ Y, e18) - ch(cand, e19, e18))) == 0u) {
                e20 = cand;
                a20 = ca20;
                w20 = e20 - A[16] - E[16] - S1(e19) - ch(e19, e18, E[17]) - K[20];
                break;
            }
        }
        u32 e21 = 0, w21 = 0;
        while (true) {
            u32 cand = rng.next32();
            if (ch(cand, e20 - Z, e19 ^ Y) == ch(cand, e20, e19)) {
                e21 = cand;
                w21 = e21 - A[17] - E[17] - S1(e20) - ch(e20, e19, e18) - K[21];
                break;
            }
        }
        u32 e22 = 0, w22 = 0;
        while (true) {
            u32 cand = rng.next32();
            if ((S1(cand ^ H) - S1(cand) + ch(cand ^ H, e21, e20 - Z) - ch(cand, e21, e20) + d19) == 0u) {
                e22 = cand;
                w22 = e22 - a18 - e18 - S1(e21) - ch(e21, e20, e19) - K[22];
                break;
            }
        }

        u32 target_ds1_w24 = 0u - (s0(w11 + dW11) - s0(w11));
        u32 w24_base = s1(w22) + W1[17] + s0(w9);
        for (int inner = 0; inner < 200000; inner++) {
            tries++;
            u32 w8 = rng.next32();
            if ((s0(w8 + H) - s0(w8)) != (0u - dW9)) continue;
            u32 w24 = w24_base + w8;
            if ((s1(w24 + Z) - s1(w24)) != target_ds1_w24) continue;

            u32 e23 = rng.next32() & 0x7fffffffu;
            u32 w23 = e23 - a19 - e19 - S1(e22) - ch(e22, e21, e20) - K[23];
            u32 e24 = a20 + e20 + S1(e23) + ch(e23, e22, e21) + K[24] + w24;
            if ((e24 >> 31) != 1u) continue;
            u32 w26 = s1(w24) + w19 + s0(w11) + w10;
            if ((s1(w26 ^ H) - s1(w26)) != (0u - dW12)) continue;

            u32 M1[16], M2[16];
            M1[8] = w8; M1[9] = w9; M1[10] = w10; M1[11] = w11;
            M1[12] = W1[12]; M1[13] = W1[13]; M1[14] = W1[14]; M1[15] = W1[15];
            M1[7] = w23 - s1(w21) - W1[16] - s0(M1[8]);
            M1[6] = w22 - s1(w20) - M1[15] - s0(M1[7]);
            M1[5] = w21 - s1(w19) - M1[14] - s0(M1[6]);
            M1[4] = w20 - s1(w18) - M1[13] - s0(M1[5]);
            M1[3] = w19 - s1(W1[17]) - M1[12] - s0(M1[4]);
            M1[2] = w18 - s1(W1[16]) - M1[11] - s0(M1[3]);
            M1[1] = W1[17] - s1(M1[15]) - M1[10] - s0(M1[2]);
            M1[0] = W1[16] - s1(M1[14]) - M1[9] - s0(M1[1]);
            for (int i = 0; i < 16; i++) M2[i] = M1[i];
            M2[8] += H; M2[9] += dW9; M2[10] += H; M2[11] += dW11; M2[12] += dW12;

            u32 e4 = E[8] - A[4] - S1(e7) - ch(e7, e6, e5) - K[8] - w8;
            u32 cv[8];
            bwd8(A[4], A[5], A[6], A[7], e4, e5, e6, e7, M1, cv);

            u32 h1[8], h2[8], f1[8], f2[8];
            compress_r(cv, M1, 39, h1);
            compress_r(cv, M2, 39, h2);
            if (std::memcmp(h1, h2, 32) == 0) {
                compress_r(cv, M1, 64, f1);
                compress_r(cv, M2, 64, f2);
                if (std::memcmp(f1, f2, 32) != 0) {
                    found++;
                    std::printf("WITNESS_%02d (tries=%llu):\n", found, static_cast<unsigned long long>(tries));
                    std::printf("chaining value");
                    for (int i = 0; i < 8; i++) std::printf(" %08x", cv[i]);
                    std::printf("\nM ");
                    for (int i = 0; i < 16; i++) std::printf(" %08x", M1[i]);
                    std::printf("\nM'");
                    for (int i = 0; i < 16; i++) std::printf(" %08x", M2[i]);
                    std::printf("\n39 steps: collision ");
                    for (int i = 0; i < 8; i++) std::printf(" %08x", h1[i]);
                    std::printf("\n\n");
                    break;
                }
            }
        }
    }
    std::printf("FOUND %d/%d VERIFIED 39-STEP SHA-256 SFS COLLISIONS (64-step distinct)!\n", found, want);
    return 0;
}
