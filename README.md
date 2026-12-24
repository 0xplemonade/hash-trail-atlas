# hash-trail-atlas

An open, independently verified atlas of **SHA-256**, **BLAKE3**, and **SHA-3 / Keccak** differential message schedules, signed-difference characteristics, paired-lane specs, **`128` standalone pure-kernel Lean 4 proof modules (`3,392` public theorems)**, reusable UNSAT-to-Lean4 theorem factories (`v1..v6`, `405` clauses), `54` drop-in C99 `0`-FN guards, and concrete step-reduced collision witnesses discovered with **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**.

*(Kept in a dedicated companion repository so `0xplemonade/shaman` stays lean and focused on the solver/propagator toolkit. Includes our complete `R = 16..64` GPU schedule atlas and open-sourced 40-round SHA-256 `r40-003` schedules, Quotient-11R builder, `0.06 s` Rounds `20..39` SFS finisher, verified `6R..10R` partial witnesses, `128` pure-kernel Lean 4 proof modules (`3,392` public theorems), the automated UNSAT-to-Lean4 clause-mining factory `v1..v6`, `lean4_0fn_guard_pack_v2.h`, and the `R=39` `< 80 g` open problem package + constructive DFAs in [`sha256/r39_sub80_open_problem/`](sha256/r39_sub80_open_problem/).)*

---

## What You Can Use These Proofs & Tools For — New: `R=43` SFS `Clipped FUSE rot=0` (`-7.33 b` / `160.6×`), `R=39` `Hit7_EL8SWAP` (`78.688 g` `#1` / `78.791 g` `#2`, 8 Full 39R SFS Collisions), Formal Unlock Laws & Constructive DFAs

In [`sha256/r43/op1_clipped_fuse_rot0/`](sha256/r43/op1_clipped_fuse_rot0/README.md) (43-round SHA-256 SFS OP-1 `Clipped FUSE rot=0` `DK = 0x0007f03f` cutting Stage-2 `F_13 + F_10` by `-7.33 b` / `160.6×` vs `rot=2`, `30` verified 43R FIPS schedules, `16` verified 18-round `r = 25..42` soliton compression witnesses, `20` `HW(d14)<=2` bridge hubs, and portable C99/CUDA engines), [`sha256/r39_hit7_el8swap/`](sha256/r39_hit7_el8swap/README.md) (our **`78.688262 g` valid `#1`** `H940` and **`78.791014 g` valid `#2`** `H939` 39-round SHA-256 core, **8 concrete full 39R SFS collisions** including 4 shifted `Arm-C` targets, 16-stream standard-IV Step-17 witnesses, exact zero-MC rational `P5a_T1 = 43,908,997,970,958,825 / 2^123` certificate, and 12 `M9`-valid sparse cores), [`sha256/r39_sub80_open_problem/`](sha256/r39_sub80_open_problem/), [`Sha256R39Sub80Laws.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39Sub80Laws.lean) (`22` pure-kernel theorems: Law `L1e`, Law `L6`, Law `L6d` soundness & exact `↔` completeness), and [`Sha256R39ModeCAndStep17Barriers.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39ModeCAndStep17Barriers.lean) (`16` pure-kernel theorems, `0` imports, `v4.35.0` verified):

| Artifact | Plain-English Use |
|---|---|
| [`sha256/r44/fuse31_sm11/`](sha256/r44/fuse31_sm11/README.md) | **44-round SHA-256 SFS `FUSE-31 K=29` `#1/832` champion `DK = 0x00080fc1`** (`-7.30 b` / `158×` Stage-2 fiber density vs `rot=2` on RTX 3080 at `6.25 Gevals/s`): `9` verified 44R FIPS-180-4 schedules (`4` `sm11` down to `F_14+F_11 = 34.03 b`, `14` quiet final rounds `W[30..43] == 0` + `5` `rot=2` baseline), `32` verified 18-round (`r = 26..43`, `dS[30..44] == 0`) soliton witnesses, and dual-target C99/CUDA engines (`verify_r44_fuse31_sm11.py`, `< 3 s`). |
| [`sha256/r43/op1_clipped_fuse_rot0/`](sha256/r43/op1_clipped_fuse_rot0/README.md) | **43-round SHA-256 SFS OP-1 `Clipped FUSE rot=0`** (`DK = 0x0007f03f`, `-7.33 b` / `160.6×` Stage-2 fiber speedup vs `rot=2` `0x1f8003f8` on RTX 3080 at `6.25 Gevals/s`): `30` verified 43R FIPS-180-4 schedules (`25` `rot=0` down to `F_13+F_10 = 34.20 b`, `SUM4 = 79.48 b` + `5` `rot=2` baseline), `16` verified 18-round (`r = 25..42`, `dS[29] == dS[43] == 0`) soliton witnesses, `20` `HW(d14) <= 2` bridge hubs, and dual-target C99/CUDA engines (`verify_r43_op1_rot0.py`, `< 3 s`). |
| [`sha256/r39_hit7_el8swap/`](sha256/r39_hit7_el8swap/README.md) | **`Hit7_EL8SWAP`** (`78.688262432833 g` valid `#1` `H940` `9ddc04aa` & `78.791013900683 g` valid `#2` `H939` `376af958`, `collision-gates-v3 <= 1 MiB`) full 39-round core, **8 concrete full 39R SFS collisions** (`4` base `R26` classes + `4` shifted `Arm-C` `delta != 0` targets), 16 standard-IV 2-block Step-17 witnesses covering all 16 pairwise-disjoint `k22` streams, exact zero-MC rational `P5a_T1 = 43,908,997,970,958,825 / 2^123` (`2^-67.714634`) certificate, exhaustive `2^32` `EL8_fiber` uniqueness audit, and 12 verified `M9`-valid sparse `R=39` cores (`verify_hit7_el8swap.py`, `< 3 s`, `python3 -O` safe). |
| [`Sha256R39Sub80Laws.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39Sub80Laws.lean) | Pure-kernel Lean `4.35.0` formalization (`22` public theorems, `0` imports, standard axioms only) of **Law `L1e`** (carry-absorption rescue shifting `(w17, a17, e17)` to flip `w17L[31]` while preserving `a17L[31]`, exact `↔` existence condition, and `s21 = σ1(W17L)[21]`), **Law `L6`** (`Δσ1(W16) mod 64 ∈ {0x18, 0x28}` governed solely by `W16L[20] ⊕ W16L[22] ⊕ W16L[13]`), and **Law `L6d`** (4-state zero-false-kill pre-sieve DFA soundness & exact `↔` completeness over all 4,096 6-bit `(x, K)` pairs). |
| [`sha256/r39_sub80_open_problem/tpl0_01083801/`](sha256/r39_sub80_open_problem/tpl0_01083801/README.md) | `Tpl#0` (`Z0_01083801`, `74.98–78.84 g`) sparse upper-differential spec, Step-19/20 wrap-carry fix, standalone C99 cap minter/auditor, `python3 -O`-safe 39-round verifier, `D15 = dA7 + dW15 == 0` soundness gate + `14` verified clean `< 77.5 g` caps in `r40-all3072-cnfs-v1`, and CaDiCaL 2.1 multi-core seed-diversification fix (`randecstable=1` + SplitMix32 `< 2e9`). |
| [`sha256/r39_sub80_open_problem/README.md`](sha256/r39_sub80_open_problem/README.md) | Complete unsolved `R=39` `< 80 g` (`mod_naf == 0`) problem statement: `-46 b` DoF ledger, Dual Symmetry Law (`37/37 + 132/132 + 15/15` Outside-In & `9/9` Inside-Out `UNSAT`), `KAT190324` `81.324 g` ceiling, `5` killed leaky escapes, and the 2 open escape doors (`UNPIN_17 + pin_w17_only` & joint two-sided search), with Keratoconus dual-wavefront plot. |
| [`Sha256R39ModeCAndStep17Barriers.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39ModeCAndStep17Barriers.lean) | Proves Mode-C quotient collapse (`A13, E13` invariance), opposite-sign Step-17 conservation vs. same-sign `T2_12`, exact `nw17L[31]` R19 MSB guard, bit-31 `s1[12,14,21]` flip, `EL15[2]` bit-2 masking, `0xC0` carry lockstep, `0x14044aa8` commutator, and `W16` bit-9 parity trap (`16` public theorems). |
| [`w17_coupled_32st_dfa_r19.{h,c}`](sha256/r39_sub80_open_problem/w17_coupled_32st_dfa_r19.c) | Portable ISO C99 (`0` AVX/AVX2) 32-state / 256-state coupled `(T2_18 ∩ Ch18 ∩ xE17 ∩ R19_MSB)` `W17` DFA eliminating the 50% R19 MSB leak (`65,536 → 32,768`, `8/8` cosets alive). |
| [`dp20_r12_r11_w16_m9_dfa.h`](sha256/r39_sub80_open_problem/dp20_r12_r11_w16_m9_dfa.h) | Portable ISO C99 header combining `2048`-state M9-safe `w16` DFA (`100%` `M9`, `30.7×` live lift), `20`-state `dp20` (`R12 ∩ R11_exact`) `E9L` sampler, `0.455 ns` `bad_c10_3bit` prefilter, and Track-A2 champion spec (`215×` `KAT32` cold-start lift). |
| [`sha256_r39_sub80_barriers_auditor.py`](sha256/r39_sub80_open_problem/sha256_r39_sub80_barriers_auditor.py) & [`sha256_r39_sub80_barriers_and_dfas.json`](sha256/r39_sub80_open_problem/sha256_r39_sub80_barriers_and_dfas.json) | Zero-dependency self-test (`--self-test`) verifying every law, reference tuple (`KAT190324` + `0xc68c4653`), 32-state `W17` DFA, and `0x14044aa8` rank-12 linear solver, plus machine-readable census & benchmark dataset. |

---

## Batch #4 — What You Can Use These Proofs For (Plain-English Guide: `34` New Modules, `+797` Public Theorems)

Batch #4 expands `hash-trail-atlas` from **`89` modules (`2,483` public theorems)** to **`123` standalone pure-kernel Lean 4 modules (`3,280` public theorems)** — every single module has **`0` imports**, **`0` `sorry`/`admit`/`native_decide`/`bv_decide`/`ofReduceBool`/`sorryAx`**, **`0` custom axioms**, zero `set_option maxHeartbeats` / `maxRecDepth` overrides, zero `2^31`/`2^32` div/mod `omega` hazards, and **`100%` 1-to-1 `#print axioms` coverage** verified by both `zksecurity/leap` and canonical stock Lean `4.35.0` CI.

### Headline Wins You Can Drop Straight Into Your Solver

| Capability / Artifact | Verified Result | Where to Use It |
|---|---|---|
| **`O(1)` `dw18ChTerm` affine inverter (`T = 0` & `mod_naf <= 1`)** ([`Sha256R39Dw18ModNaf1CarryAutomatonProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39Dw18ModNaf1CarryAutomatonProofs.lean)) | Collapses `dW[18]` preimage inversion from `~1.5–1.8 ms/row` forward `E8L` enumeration to **`1.24–3.44 ns/row`** (`T = 0`, **`514,126×–796,874×` speedup**) and **`7.99–8.84 ns/row`** (all `65` `mod_naf <= 1` targets, **`168,629×–221,171×` speedup**); joint `R10` `dCh10` pinning cuts an extra **`84.03%`** (`6.26×`) at `+1.14–1.64 ns` amortized! | Inside `closer_v7p8` / CUDA `v9` Stage-5 `dW[18]` filtering |
| **Register-only `s3_exact_128_u64x2` Stage-3 filter** ([`Sha256R39S3Exact128BitParallelProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39S3Exact128BitParallelProofs.lean)) | `0 B` LUT / `0 B` shared-mem 2-word `UInt64 × UInt64` exact match to the 128-state `USE_S3_R8_LUT` Moore automaton; eliminates **`93.10%–98.52%`** of `s3_32_gpu` false positives on real Stage-2 leaves (`100.00%` on `random_250k`, `0/585` core FN, `0/124` KAT FN). | Drop-in GPU / C99 Stage-3 filter replacing 18 KB LUTs |
| **`Z_NEW` 9-XOR-ZC, `m5_a17` Coset Invariance & `pmask11`** ([`Sha256R39Wave84ZNew9XorAndCosetInvarianceProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39Wave84ZNew9XorAndCosetInvarianceProofs.lean)) | Exact `512`-element bijection onto `ALL_512_DS0_W12_ZC`, `ds1(W17) mod 4096 = 0` coset invariance (**`87.52%`** `coset_kill` on `sub75`!), carried `W24` `R5` closure (`N18` doubling `131,072 → 262,144`), and `0`-FN `pmask11` restarts (`el11_lim=64`: `0/124 → 62/124` KAT wins). | `CH18V30` CNF builder & `closer_v7p8` |
| **`Z_NEW_ALT = ±0x01fe0000` vs. `Z_ASYM = ±0x01bdf800`** ([`Sha256R39C5ZNewAltAndZAsymCarriersProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39C5ZNewAltAndZAsymCarriersProofs.lean)) | Proves `Z_NEW_ALT` is an exact `NAF = 2` twin of `Z_NEW` (`-23.7875 b` `R22..28`, bit-17 sign flip only), while `Z_ASYM` and its `hw=4` siblings cut `zcW12` from `-9 b → -3 b` yet double `act_s1(W[24])` `6 → 12` (`NO-GO` at `-36.0074 b`). | Prioritize `Z_NEW` / `Z_NEW_ALT`; skip `Z_ASYM` / `SIB_13` / `SIB_11` |
| **`SHA-3 r=5` `15.99921 b` collision & per-round witness** ([`Sha3R5CollisionTrailAndConnectorProofs.lean`](sha3/proofs/Sha3R5CollisionTrailAndConnectorProofs.lean)) | Pure-kernel verification of an unmodified FIPS-202 5-round SHA3-256 ordinary collision (`CAP = 65,500`, `15.99921 b`, `< 974,087 B < 2^20 B`, **`-1.28851 b` / `2.44×` vs `sullibar`**, **`-2.93236 b` / `7.63×` vs `gbotrel`**), `Z_2` twin-symmetry quotient, `b32_4p` 128-step Gray recurrence, and `PAIR_OK` / `KB10` soundness. | Reference 5-round SHA3-256 solver & `Z_2` / `b32_4p` techniques |
| **`closer_v7p7` cascade & `O(1)` `R10 mod 64` DP** ([`Sha256R39CloserV7p7CascadeProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39CloserV7p7CascadeProofs.lean), [`Sha256R39R10Mod64ConvolutionAndGoldilocksProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39R10Mod64ConvolutionAndGoldilocksProofs.lean)) | **`179.70×` per-`dp8`** / **`77.21×–81.21×` total** vs H248; eliminates **`88.72%`** (`15,570/17,550`) of `KAT190324` `dw18_0` survivors and **`6/6` (`100%`)** of `sub75` `< 75g` false alarms; fixes `b31` `dCh10` bug (`327/585 → 0/585` FN!). | Run strictly *after* `dp8` with `hw(xE11)` open (`8..18`) |
| **`R=38` `WordRAM256` & CSA packing proofs** ([`Sha256R38WordRamAndTablePackingProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R38WordRamAndTablePackingProofs.lean)) | Formalizes CSA 3:2 bit-sliced compression and packing underlying the **`55.15853`** `WordRAM256` UCB redesign (`-0.27414 b` / `1.209×` vs CyberAxe's `120e0d8b` `55.43267`). | `R=37`/`R=38` `< 1 MiB` `WordRAM256` solvers |
| **`405` auto-mined `0`-FN clauses + `54` C99 guards** ([`tools/unsat_to_lean4_factory/`](tools/unsat_to_lean4_factory/), [`lean4_0fn_guard_pack_v2.h`](tools/unsat_to_lean4_factory/lean4_0fn_guard_pack_v2.h)) | Factory `v1..v6` (`47+60+70+70+78+80 = 405` unique clauses, `0` overlap, `0` FN) + ISO C99 header (`46` guards + `8` helpers, `0.419–1.907 ns/call` at `-O3`, `-Wall -Wextra -Werror -pedantic` clean). | Inject `v1–v4` lean units in CNF; keep `v5–v6` guards in C99 / GPU! |

### Drop-In `0.42–1.91 ns` ISO C99 `0`-FN Hot-Loop Guards ([`tools/unsat_to_lean4_factory/lean4_0fn_guard_pack_v2.h`](tools/unsat_to_lean4_factory/lean4_0fn_guard_pack_v2.h))
Compile directly with `-std=c99 -O3 -Wall -Wextra -Werror -pedantic` (zero x86 intrinsics, zero heap allocations, zero UB, CUDA `__host__ __device__` & aarch64 ready). Contains **`54` `L4GP_INLINE` functions (`46` guards + `8` helpers)** backward-compatible with v1 (`0` false negatives across `585` SHA-256 cores, `16` R=38 Table 5 witnesses, `13 + 10,000` 43R SFS witnesses, `121` BLAKE3 witnesses, and `725` SHA-3 active rows):

| Guard (`l4gp_*`) | Primitive | Real-Witness FN | Random Kill Rate | `ns/call` (`-O3`) | Best Placement |
|---|---|---:|---:|---:|---|
| `l4gp_sha3_chi5inv_diff_possible_u5` | SHA-3 `χ₅⁻¹` | `0` | `69.04%` (`707/1024`) | **`0.419 ns`** | Hot C99 / GPU backward `R4→R3→R2` filter |
| `l4gp_sha3_ker_theta_col_parity_ok` | SHA-3 `ker(θ)` | `0` | `50.00%` (`512/1024`) | **`0.449 ns`** | Column-parity pre-screen |
| `l4gp_blake3_r3_r1d4_dd1_mask_ok` | BLAKE3 `r=3` | `0` | `100.00%` | **`0.486 ns`** | C99 / GPU `R1_D4` post-filter |
| `l4gp_sha256_sfs43_soliton_00182087_b0_ok` | SHA-256 `43R` | `0` | `49.98%` | **`0.630 ns`** | `43R` `BaseC` / soliton pre-screen |
| `l4gp_sha3_r7_rc4_ox34_b0_ok` | SHA-3 `r=7` | `0` | `20.00%` (`2/10`) | **`0.777 ns`** | `RC[4]` `Δ₃₂` bit-0 screen |
| `l4gp_sha256_r39_r9_mod4_ok` | SHA-256 `R=39` | `0` | `75.00%` | **`0.782 ns`** | Stage-4/5 `R9` early screen |
| `l4gp_sha256_r38_table5_q19_6bit_ok` | SHA-256 `R=38` | `0` | `100.00%` | **`0.815 ns`** | `R=38` Table 5 `Q19` filter |
| `l4gp_blake3_r3_g0_comp_b2_cv4_parity_ok` | BLAKE3 `r=3` | `0` | `100.00%` | **`0.941 ns`** | `G0`-compensated `b2/cv4` parity check |
| `l4gp_sha256_r39_xa14_msb31_maj_ok` | SHA-256 `R=39` | `0` | `12.50%` | **`0.984 ns`** | CyberAxe `xA14[31]` zero-carry `Maj` lock |
| `l4gp_sha256_r39_r9_mod64_ok` | SHA-256 `R=39` | `0` | `98.44%` | **`1.002 ns`** | Stage-4/5 `R9 mod 64` filter |
| `l4gp_sha256_r39_joint_e8_low9_ok` | SHA-256 `R=39` | `0` | `99.80%` | **`1.011 ns`** | `JointE8` low-9-bit screen |
| `l4gp_blake3_r3_r1d4_a1_band_ok` | BLAKE3 `r=3` | `0` | `100.00%` | **`1.210 ns`** | Real-IV `R1_D4.a1` band filter |
| `l4gp_sha256_r38_dw25_bit0_odd_ok` | SHA-256 `R=38` | `0` | `96.88%` | **`1.907 ns`** | `dW[25]` bit-0 parity screen |
| `l4gp_sha256_sfs43_rotl4_24_wrap_ok` | SHA-256 `43R` | `0` | `62.58%` | `6.561 ns` | `ROTL(4)/ROTL(24)` wrap filter |
| `l4gp_sha256_r39_r10_c9_b0_ok` | SHA-256 `R=39` | `0` | `+16` on `sub75_dp4_only` | `~260 ns` | Late Stage-4 (strictly *after* `dp8`) |

### Measured SAT & DP Speedups (Matched-Seed A/B — What to Inject vs. Keep in C99!)

| Frontier / Tool | Measured Result | Recommended Deployment |
|---|---|---|
| **BLAKE3 `r=3` `B_riv10`** (`+10` real-IV unit clauses, zero seam bloat) | **`4.63×` median speedup** on `6/8` real-IV (`16.92s → 3.66s`, `10/10 SAT`, `19,422` conflicts) | **Inject in `blake3_shaman` CNF** |
| **BLAKE3 `r=3` `v1–v4` real-IV units** (`10` matched seeds) | **`3.28×` median / `3.45×` paired speedup** (`10.91s → 3.33s`, **`10/10` wins**); adding `+v5+v6` seam clauses regressed to `12.01s` (`0/10` wins) | **Keep `v1–v4` lean units in CNF; run `v5+v6` strictly in C99 (`0.49–1.21 ns`)** |
| **SHA-3 `r=6` `R0` `271b` (`v1–v6`)** (`4` trails × `10` seeds = `40` pairs, CaDiCaL 1.7.3) | **`56.22×` median conflict drop** (`646.5 → 11.5`; peak **`133.57×`** `935 → 7`); best wall-time is `+v1–v4` (`1.64×`, `13.33×` conflict drop, `38/40` wins) | **Inject `v1–v4` for fast solves; `v5+v6` `χ₅⁻¹` for hard solves & `0.42 ns` C99** |
| **SHA-256 `R=39` `O(1)` `r10_c9_dp64` + `r10_r11_c9_dp64` + `b31`-exact `dCh10`** | **`179.70×` per-`dp8`** & **`77.21×–81.21×` total** speedup vs H248 on `kat190324` (`6,339.72 → 78.07–82.11 ns/row`, **`99.7%`** standalone kill with `dp8_64`, `0/585` FN) | **Run in C99 `closer_v7p7` / `v7p8` strictly after `dp8` (keep `hw(xE11)` open `8..18`)** |
| **SHA-256 `v5+v6` aux-var CNF** | Redundant `Maj14/15` aux-var CNF bloat hurt VSIDS; C99 bitwise guards run in `0.63–1.91 ns/call` | **Keep SHA-256 `v5+v6` in C99 / GPU, not CDCL CNF** |

### Batch #4 Complete Module Index (`34` Modules, `797` Public Theorems)

| Src | Module | Target Directory | Pub Thms | Plain-English Use |
|---|---|---|---:|---|
| H227 | [`Sha256R38ScheduleAndTailOptimalityProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R38ScheduleAndTailOptimalityProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 21 | `R=38` Table 5 & shifted `Z_NEW` `K=25` schedule/tail bounds |
| H225b | [`Sha256R39ZNewFull39ClosureAndObstructionProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39ZNewFull39ClosureAndObstructionProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 20 | `Z_NEW` `0x02020000` `C1_RK` `s0(W[16])` & `zcW12` penalties |
| H233b-1 | [`AutoMinedSha256Dw18ZNewAndR38UnsatObstructions.lean`](sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Dw18ZNewAndR38UnsatObstructions.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 36 | Factory v3: `dw18`, `Z_NEW` `S18`, and `R=38` `dW[25]` clauses |
| H231 | [`Sha256R39ModNaf0ReachabilityAndCh18V21Proofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39ModNaf0ReachabilityAndCh18V21Proofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 22 | `mod_naf=0` reachability & `CH18V21` `hw(xE10)` unlock |
| H242-1 | [`AutoMinedSha256Ch18V21AndSfs43AddXorUnsatObstructions.lean`](sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Ch18V21AndSfs43AddXorUnsatObstructions.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 36 | Factory v4: `CH18V21` `dp8` & `43R` `add-xor` wrap clauses |
| H238b | [`Sha256R39Ch18V21R12R11Dp8Proofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39Ch18V21R12R11Dp8Proofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 20 | `R12+R11` `dp8` soundness/completeness & `v7.6` `ctz` prefix |
| H243 | [`AutoMinedCombinedGuardPackProofs.lean`](sha256/r39_b31_k31_naf5/proofs/AutoMinedCombinedGuardPackProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 16 | Soundness of combined v1 C99 `0`-FN guard pack (`247` clauses) |
| H249-1 | [`AutoMinedSha256R10AndSfs43BaseCUnsatObstructions.lean`](sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256R10AndSfs43BaseCUnsatObstructions.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 40 | Factory v5: `R10`/`R9`/`R15`/`dW[16]` & `43R` `BaseC` clauses |
| H248 | [`Sha256R39X2kW047AndR10ClosureProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39X2kW047AndR10ClosureProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 20 | `x2k_w047` `R10`/`R12` closure & `c9` enumeration soundness |
| H253-1 | [`AutoMinedSha256Stage12AndR38Table5UnsatObstructions.lean`](sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Stage12AndR38Table5UnsatObstructions.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 40 | Factory v6: Stage-1/2 `JointE8` & `R=38` Table 5 clauses |
| H254 | [`Sha256R39R10Mod64ConvolutionAndGoldilocksProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39R10Mod64ConvolutionAndGoldilocksProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 20 | `O(1)` `R10 mod 64` DP, `b31`-exact `dCh10` & `hw(xE11)` proofs |
| H255 | [`AutoMinedCombinedGuardPackV2Proofs.lean`](sha256/r39_b31_k31_naf5/proofs/AutoMinedCombinedGuardPackV2Proofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 20 | Soundness of `lean4_0fn_guard_pack_v2.h` (`405` clauses) |
| H257 | [`Sha256R39CloserV7p7CascadeProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39CloserV7p7CascadeProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 16 | Wave-83 `closer_v7p7_r10dp64` cascade, `b31` `dCh10` & `hw(xE11)` |
| H252 | [`Sha256R38WordRamAndTablePackingProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R38WordRamAndTablePackingProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 20 | `R=38` `WordRAM256` (`55.15853` UCB) CSA 3:2 & packing proofs |
| H265c | [`Sha256R39S3Exact128BitParallelProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39S3Exact128BitParallelProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 20 | `0 B` LUT `s3_exact_128_u64x2` filter (`93.1%–98.5%` FP cut) |
| H268 | [`Sha256R39Wave84ZNew9XorAndCosetInvarianceProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39Wave84ZNew9XorAndCosetInvarianceProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 16 | `Z_NEW` `9-XOR-ZC`, `m5_a17` coset invariance, carried `W24` & `pmask11` |
| H270 | [`Sha256R39C5ZNewAltAndZAsymCarriersProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39C5ZNewAltAndZAsymCarriersProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 14 | `Z_NEW_ALT` (`NAF=2` twin) vs `Z_ASYM` (`NO-GO`) & `+3 b` siblings |
| H272 | [`Sha256R39Dw18ModNaf1CarryAutomatonProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39Dw18ModNaf1CarryAutomatonProofs.lean) | `sha256/r39_b31_k31_naf5/proofs/` | 11 | `O(1)` `dw18ChTerm` inverter (`514k–797k×` `T=0`, `169k–221k×` `mod_naf<=1`) |
| H234 | [`Sha256Sfs43Rotl4Rotl24AndChBifProofs.lean`](sha256/r40/proofs/Sha256Sfs43Rotl4Rotl24AndChBifProofs.lean) | `sha256/r40/proofs/` | 23 | `43R` `ROTL(4)/ROTL(24)` MSB doubling & `Orbit 1` `r=14,26` kills |
| H237 | [`Sha256Sfs43BaseCResonanceAndS1CompatibilityProofs.lean`](sha256/r40/proofs/Sha256Sfs43BaseCResonanceAndS1CompatibilityProofs.lean) | `sha256/r40/proofs/` | 20 | `43R` `BaseC = 0x81f0bf1d` `S1`/`C1..C5` compatibility laws |
| H216b | [`Blake3R3DofBudgetAndRelaxationProofs.lean`](blake3/proofs/Blake3R3DofBudgetAndRelaxationProofs.lean) | `blake3/proofs/` | 20 | Active-`G` incidence, `w10=0x7FF80000` sign-twin & 6/8 witness |
| H232b | [`Blake3R3NonK15TrailsAndFeedforwardProofs.lean`](blake3/proofs/Blake3R3NonK15TrailsAndFeedforwardProofs.lean) | `blake3/proofs/` | 26 | Non-`k=15` trails, feedforward laws & `MSB-31` cancellation |
| H236 | [`Blake3R3G0JointCv0Cv4AndInversionProofs.lean`](blake3/proofs/Blake3R3G0JointCv0Cv4AndInversionProofs.lean) | `blake3/proofs/` | 24 | Joint `cv[0]/cv[4]` inversion & `R0_C0.c2` 13-bit invariant |
| H242-2 | [`AutoMinedBlake3R0C0C2AndSha3Chi5BilinUnsatObstructions.lean`](blake3/proofs/AutoMinedBlake3R0C0C2AndSha3Chi5BilinUnsatObstructions.lean) | `blake3/proofs/` | 34 | Factory v4: BLAKE3 `R0_C0/C2/D6` & SHA-3 `χ₅` bilinear clauses |
| H239b | [`Blake3R3G0ExactCompensationAndM47Proofs.lean`](blake3/proofs/Blake3R3G0ExactCompensationAndM47Proofs.lean) | `blake3/proofs/` | 20 | Exact `G0` compensation & `m[4..7]` fiber-sum invariants |
| H249-2 | [`AutoMinedBlake3R0R1LoopAndSha3Chi5InvUnsatObstructions.lean`](blake3/proofs/AutoMinedBlake3R0R1LoopAndSha3Chi5InvUnsatObstructions.lean) | `blake3/proofs/` | 38 | Factory v5: BLAKE3 `R0/R1` loop & SHA-3 `χ₅⁻¹`/`ker(θ)` clauses |
| H253-2 | [`AutoMinedBlake3R0C2C3K5AndSha3Chi5AnfUnsatObstructions.lean`](blake3/proofs/AutoMinedBlake3R0C2C3K5AndSha3Chi5AnfUnsatObstructions.lean) | `blake3/proofs/` | 40 | Factory v6: BLAKE3 `C2/C3/D47/k=5` & SHA-3 `χ₅` ANF/`RC4` clauses |
| H251 | [`Blake3R3RelaxedBackboneAndSlackProofs.lean`](blake3/proofs/Blake3R3RelaxedBackboneAndSlackProofs.lean) | `blake3/proofs/` | 20 | `R0_C1` bijectivity, `m[2]/m[3]` locking & slack-recovery laws |
| H226 | [`Sha3R6Sub94gJointR0R1AndEarlyR2Proofs.lean`](sha3/proofs/Sha3R6Sub94gJointR0R1AndEarlyR2Proofs.lean) | `sha3/proofs/` | 22 | `Hit #6` `93.36g` `polar0` certs, `χ₅` bijection & early-`R2` filters |
| H233b-2 | [`AutoMinedSha3V5PassiveAndBlake3FeedforwardUnsatObstructions.lean`](sha3/proofs/AutoMinedSha3V5PassiveAndBlake3FeedforwardUnsatObstructions.lean) | `sha3/proofs/` | 34 | Factory v3: SHA-3 `v5` passive & BLAKE3 feedforward clauses |
| H230b | [`Sha3R6V5PassiveLinearizationProofs.lean`](sha3/proofs/Sha3R6V5PassiveLinearizationProofs.lean) | `sha3/proofs/` | 10 | `v5` passive linearization & `dim-4 min quad rank = 3` wall |
| H240 | [`Sha3R6V5Hit6AndOpBoundProofs.lean`](sha3/proofs/Sha3R6V5Hit6AndOpBoundProofs.lean) | `sha3/proofs/` | 14 | `Hit #6` `v5` active/passive op-bound lower bounds |
| H247 | [`Sha3R6V6A1FirstChi5InvAndUnfixedDb0Proofs.lean`](sha3/proofs/Sha3R6V6A1FirstChi5InvAndUnfixedDb0Proofs.lean) | `sha3/proofs/` | 25 | `v6` `χ₅⁻¹` exact deg-3 ANF, non-affine sizes & `A^(1)`-first wall |
| H258 | [`Sha3R5CollisionTrailAndConnectorProofs.lean`](sha3/proofs/Sha3R5CollisionTrailAndConnectorProofs.lean) | `sha3/proofs/` | 19 | Real 5-round SHA3-256 collision (`15.99921 b`), `Z_2` quotient & `b32_4p` |

---

## Earlier Highlights (Batch #1–#3) — What You Can Use These Proofs For

Every `.lean` module in this repository is **standalone** (`0` imports, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `bv_decide`, `0` `ofReduceBool`, `0` custom axioms) and carries an explicit `#print axioms` check on every public theorem, verified by both `zksecurity/leap` and stock Lean `4.35.0` CI. Below is how to put them to work immediately:

### 1. Zero-FN CNF Locks & SAT Speedups
Inject mathematically proved, zero-false-negative (`0`-FN) unit-propagation locks directly into `shaman`, CaDiCaL, Kissat, or custom CDCL encoders without risking a single lost collision:
- **`r14_elim` & `CH18V20` locks:** Eliminate intermediate Round-14 variables (`T2[11]`/`T2[10]`, `A7` carry transfer, `xE13[0] = 0` mux lock) and unlock `~500×` faster Stage-1 solving (`Sha256R39R14CarryDpAndCh18V20Proofs.lean`, `AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean`).
- **Exact bit-level locks:** `w16[13] == dE16[13]` carry cancellation (`AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean`), CyberAxe's `xA14[31] == 1` zero-carry MSB law (`Sha256TwoBlockCv1GateFloorAndXa14MsbProofs.lean`), and `s14 = -s12 ↔ WL[17][1] ^ WL[17][22] ^ WL[17][24] ^ WL[17][29] = 1` (`Sha256S14NegS12Xor4AndDs0Proofs.lean`).
- **`405` auto-mined `0`-FN CNF clauses:** Ready to load from [`tools/unsat_to_lean4_factory/mined_clauses_master_v1_v6.json`](tools/unsat_to_lean4_factory/mined_clauses_master_v1_v6.json) (consolidating `v1` `47`, `v2` `60`, `v3` `70`, `v4` `70`, `v5` `78`, and `v6` `80` non-overlapping clauses), complete with `lean_var_map`, `orbit_size`, `bcp_triggers`, and copy-pasteable C99 filter expressions in [`lean4_0fn_guard_pack_v2.h`](tools/unsat_to_lean4_factory/lean4_0fn_guard_pack_v2.h).

### 2. Zero-FN GPU / TPU / C99 Fast Filters & Quotients
Drop provably lossless bitwise checks and state-space compressions straight into hot C99/CUDA/Metal/TPU search loops:
- **`0.17 ns` `zeffScreen` / `zeroRunScreen`:** Unconditionally reject impossible `dw18` / `mod_naf <= 1` tails before touching the round function (`Sha256R39Dw18ReachabilityAndModNafSpectrumProofs.lean`).
- **Birth & pre-filter cascades (`0`-FN):** `F2_ac + M9` (`~199×` speedup, `dp6 -> 4` bisimulation quotient in `Sha256AntiFreezeAndS5F2AcM9QuotientProofs.lean`), `F3_ac + R11 + b31` (`Sha256R39B0Dp32AndBirthMultipliersProofs.lean`), and `F3_r13 ∧ F2_plus ∧ F1 ∧ MITM4` (`Sha256Wave77ZeroDupD12AndBirthFilterProofs.lean`).
- **Exact lossless state-space quotients:**
  - **4-state `(bw, c10)` Inverse-MITM** (`c10 := -(ce + b10)`, `0` FN / `0` FP, replacing Lamb's 6-state `(bw, ce)` — `Sha256Exact4StateC10InverseMitmProofs.lean`),
  - **Lossless `dp48 -> dp32`** `b0` parity compression (`Sha256R39B0Dp32AndBirthMultipliersProofs.lean`),
  - **Zero-dup `d12` FSM** (`xW12` / `f12 ∩ maj11` automata — `Sha256Wave77ZeroDupD12AndBirthFilterProofs.lean`),
  - **`COUPLED_192 -> COUPLED_128`** Moore bisimulation (`1.50×` shrink) & 8 KB OR-linear `LUT_S4_BIT` (`16×` shrink — `Sha256LutS4AndCoupled128CloserProofs.lean`),
  - **`R14` 16-state → 8-state / 4-state `dCh` carry DP** with exact bit-0 kill counts (`16/64`, `64/512`, `256/1024`, `64/128` — `Sha256R39R14CarryDpAndCh18V20Proofs.lean`).
- **BLAKE3 `G` slide reparameterization:** `cv[0]/m[0]` invariance through all 8 quarter-rounds of `R0` and `m[1]/cv[4]` 6-of-8 locking (`Blake3R3G0AbsorptionAndSlideProofs.lean`).

### 3. Proven Dead-End Eliminations (Save Compute Immediately!)
Stop burning GPU/CPU cycles on families already killed universally across all `2^32..2^256` inputs:
- **`b = 31` global optimality & `Null1` / `0xd1002000` kills:** Exact GF(2) dual certificate proves only `{0, 0x80000000, 0x51002000, 0xd1002000}` lie in `ker([s0,s1]) ∩ ker([s0,s1] ∘ s0)`; `b = 31` uniquely wins weight, carry-freeness, and shift rigidity (`Sha256R39GlobalScheduleOptimalityProofs.lean`), while `Null1` (`0x51002000`) and `0xd1002000` fail mod-NAF lower bounds (`>= 9` and `>= 8`, `Null1AndZNewR39ClassificationProofs.lean`).
- **`mod_naf <= 1` late-tail rescue disproof:** Classifies `ctz6` dead remainders & `dW[27]` carry obstructions (`Sha256ModNaf1Dw27ObstructionProofs.lean`, `Sha256R39Dw18ReachabilityAndModNafSpectrumProofs.lean`).
- **2-block feedforward `R=40` & BLAKE3 obstructions:** Proves `W[39]` `σ₀` injectivity, universal `k >= 8` absorption floor, and backward MSB cascade (`Sha256TwoBlockDiffFeedforwardR40Proofs.lean`).
- **`0x01053803 <= 1 MiB` gate-floor & `CV₁` gauge bounds:** Proves shared-front Double-Claw gate floors (`Sha256TwoBlockCv1GateFloorAndXa14MsbProofs.lean`).
- **`43R_H190` apples-to-apples refutation:** Audits `43R_H190_103f0008` estimates against verified `rot25+` core-0 accounting (`Sha256Sfs43ApplesToApplesAuditProofs.lean`).
- **SHA-3 `r=7` & `χ₅` linearization walls:** Proves `χ₅` vs `χ₅⁻¹` ANF/DDT/`960` linearization floor and `θ`-kernel/period-32 lower bounds (`Sha3R6R7KerThetaAndChi5LinearizationProofs.lean`).
- **BLAKE3 `r=3` `hw2_k15_j3` zero-slack cliff:** Proves `R1_Diag`-inactive annihilation obstructions and `dm[11] = 0x80080000` carry-run cliff (`Blake3R3Hw2K15J3EscapeProofs.lean`, `Blake3R3G0G4CouplingAndCliffProofs.lean`).

### 4. Verified Constructive Trails & Witnesses
Anchor new searches on kernel-verified live witnesses and escapes:
- **`Z_NEW = 0x02020000` `C1_RK` escape** (`G11`: `dE14 = 1, hw(xE15) = 1, hw(xE16) = 1`) plus mandatory `hw(xE16) >= 3/4` unlock witnesses (`G3`, `G6`) (`Null1AndZNewR39ClassificationProofs.lean`).
- **SHA-3 `r=6` `polar0` `hr0` affine certificates & joint `R0+R1` DoF conservation** (`Sha3R6Polar0Sub100gAndJointR0R1Proofs.lean`).
- **`CH18V20` `ctz == 14` live witness** and `190324` R14 KAT (`Sha256R39R14CarryDpAndCh18V20Proofs.lean`).
- **`42R` / `43R` SFS `rot25+` cores** and `dCh = 0` / `Ori-E` / `Ori-G` BIF moments (`Sha256Sfs43ChBifAndDeBurstingProofs.lean`).

### 5. Automated UNSAT-to-Lean4 Theorem Factory ([`tools/unsat_to_lean4_factory/`](tools/unsat_to_lean4_factory/))
Run `unsat_to_lean4_factory.py` (v1) and `unsat_to_lean4_factory_v2.py` (v2) to automatically mine new CaDiCaL 1.9.5 contradictions on *your own* equations, minimize them to true MUSes, enforce zero overlap, emit pure-kernel Lean 4 proofs, and export ready-to-inject CNF + C99 filter JSON packs! See [`tools/unsat_to_lean4_factory/README.md`](tools/unsat_to_lean4_factory/README.md).

---

## Batch #2 & Batch #3 Proof Module Index (`21` Modules, `462` Public Theorems)

*(Together with the `68` earlier modules / `2,021` theorems and `34` Batch #4 modules / `797` theorems across `sha256/r39_b31_k31_naf5/proofs/`, `sha256/r40/proofs/`, `blake3/proofs/`, and `sha3/proofs/`, the full corpus totals **`123` modules / `3,280` public theorems**.)*

| Batch | Module | Domain | Thms | Practical Use |
|---|---|---|---:|---|
| B3 | [`Blake3R3G0AbsorptionAndSlideProofs.lean`](blake3/proofs/Blake3R3G0AbsorptionAndSlideProofs.lean) | BLAKE3 `r=3` | 17 | `cv[0]/m[0]` slide invariance & `m[1]/cv[4]` 6-of-8 `R0_Col G0` reparameterization |
| B3 | [`Sha256Sfs43ApplesToApplesAuditProofs.lean`](sha256/r40/proofs/Sha256Sfs43ApplesToApplesAuditProofs.lean) | SHA-256 `43R` | 17 | Apples-to-apples audit of `43R_H190_103f0008` vs. verified `rot25+` core-0 SFS costs |
| B3 | [`AutoMinedSha256R39UnsatObstructions.lean`](sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256R39UnsatObstructions.lean) | SHA-256 `R=39` | 23 | Factory v1: `23` auto-mined `0`-FN CNF/C99 obstructions (`K31-NAF5` / `E202` / `B104`) |
| B3 | [`AutoMinedBlake3AndSha3UnsatObstructions.lean`](blake3/proofs/AutoMinedBlake3AndSha3UnsatObstructions.lean) | BLAKE3 + SHA-3 | 24 | Factory v1: `12` BLAKE3 `r=3` + `12` SHA-3 `r=6/7` auto-mined `0`-FN clauses |
| B3 | [`Sha256R39R14CarryDpAndCh18V20Proofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39R14CarryDpAndCh18V20Proofs.lean) | SHA-256 `R=39` | 23 | `r14_elim` `T2[11]/T2[10]`, 16→8→4-state R14 carry DP, bit-0 kills & `CH18V20 ctz==14` witness |
| B3 | [`Null1AndZNewR39ClassificationProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Null1AndZNewR39ClassificationProofs.lean) | SHA-256 `R=39` | 13 | `Null1`/`0xd1002000` mod-NAF lower bounds & `Z_NEW` `hw(xE16)>=3/4` + `C1_RK` witness |
| B3 | [`Sha256R39Dw18ReachabilityAndModNafSpectrumProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39Dw18ReachabilityAndModNafSpectrumProofs.lean) | SHA-256 `R=39` | 16 | `0.17 ns` `zeffScreen`/`zeroRunScreen` `0`-FN soundness & `ctz6`/`mod_naf <= 1` kills |
| B3 | [`AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean`](sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean) | SHA-256 `39/43R` | 30 | Factory v2: `CH18V20` (`r14_elim`, `w16[13]`), Stage-5 `dfs_el9` & `43R` `Ori-E` clauses |
| B3 | [`AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean`](sha3/proofs/AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean) | SHA-3 + BLAKE3 | 32 | Factory v2: `16` SHA-3 `polar0`/`χ₅⁻¹` + `14` BLAKE3 `rotr` seam + `2` `χ₅⁻¹` bijections |
| B2 | [`Sha256R39GlobalScheduleOptimalityProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39GlobalScheduleOptimalityProofs.lean) | SHA-256 `R=39` | 19 | Global `b=31` optimality (SWAR-parity dual cert, refactored for stock Lean `4.35.0`!) |
| B2 | [`Sha256Wave77ZeroDupD12AndBirthFilterProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256Wave77ZeroDupD12AndBirthFilterProofs.lean) | SHA-256 `R=39` | 31 | Zero-dup `xW12`/`f12 ∩ maj11` FSM & `F3_r13 ∧ F2_plus ∧ F1 ∧ MITM4` `0`-FN composition |
| B2 | [`Sha256ModNaf1Dw27ObstructionProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256ModNaf1Dw27ObstructionProofs.lean) | SHA-256 `R=39` | 15 | `mod_naf ∈ {1, 2}` `dW[27]` obstructions & `k=31` zero-carry law |
| B2 | [`Sha256AntiFreezeAndS5F2AcM9QuotientProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256AntiFreezeAndS5F2AcM9QuotientProofs.lean) | SHA-256 `R=39` | 25 | `W12` carry-lock, `BITS9` Latin-square bijection, `F2_ac+M9` `0`-FN & `dp6 -> 4` quotient |
| B2 | [`Sha256TwoBlockCv1GateFloorAndXa14MsbProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256TwoBlockCv1GateFloorAndXa14MsbProofs.lean) | SHA-256 / BLAKE3 | 29 | 2-block `CV₁` gauge invariance, gate-floor bounds & CyberAxe `xA14[31]=1` MSB law |
| B2 | [`Sha256R39B0Dp32AndBirthMultipliersProofs.lean`](sha256/r39_b31_k31_naf5/proofs/Sha256R39B0Dp32AndBirthMultipliersProofs.lean) | SHA-256 `R=39` | 25 | `b0` R13 parity, lossless `dp48 -> dp32`, `w16[13]=1` `E202`/`B104` & `F3_ac+R11` `0`-FN |
| B2 | [`Sha256Sfs43ChBifAndDeBurstingProofs.lean`](sha256/r40/proofs/Sha256Sfs43ChBifAndDeBurstingProofs.lean) | SHA-256 `43R` | 38 | `dCh=0` fibers, `Ori-E`/`Ori-G` BIF moments, cluster-capping & `43R` `r=K-3` witnesses |
| B2 | [`Sha256TwoBlockDiffFeedforwardR40Proofs.lean`](sha256/r40/proofs/Sha256TwoBlockDiffFeedforwardR40Proofs.lean) | SHA-256 `40R` / B3 | 16 | `R=39→40` feedforward, `σ₀` injectivity, `k>=8` floor & BLAKE3 `r=3` `R0_Col` cancellation |
| B2 | [`Blake3R3G0G4CouplingAndCliffProofs.lean`](blake3/proofs/Blake3R3G0G4CouplingAndCliffProofs.lean) | BLAKE3 `r=3` | 22 | `R0_Col G0 <-> R1_Diag G4 <-> R2_Col G2` slide transport & `dm[11]=0x80080000` cliff |
| B2 | [`Blake3R3Hw2K15J3EscapeProofs.lean`](blake3/proofs/Blake3R3Hw2K15J3EscapeProofs.lean) | BLAKE3 `r=3` | 15 | `G` message bijection, `cv[1]`-shift invariance & `R1_Diag`-inactive annihilation kills |
| B2 | [`Sha3R6Polar0Sub100gAndJointR0R1Proofs.lean`](sha3/proofs/Sha3R6Polar0Sub100gAndJointR0R1Proofs.lean) | SHA-3 `r=6` | 13 | Period-32 `w₃=7` / `Hit #7`, `7` `polar0` affine certs & joint `R0+R1` DoF conservation |
| B2 | [`Sha3R6R7KerThetaAndChi5LinearizationProofs.lean`](sha3/proofs/Sha3R6R7KerThetaAndChi5LinearizationProofs.lean) | SHA-3 `r=6/7` | 19 | `χ₅`/`χ₅⁻¹` ANF/DDT/`960` bound, `ker(θ)` preimage, `CP`-kernel & `Δ₃₂(RC[4])` kills |

---

## Contents

| Directory | Contents | Count |
|---|---|---|
| [`tools/unsat_to_lean4_factory/`](tools/unsat_to_lean4_factory/) | Reusable automated UNSAT-miner → MUS-minimizer → pure-kernel Lean 4 theorem factories (`v1..v6`) + `405` exported `0`-FN CNF/C99 clauses (`mined_clauses_master_v1_v6.json`, per-wave `v1..v6` JSONs) + `lean4_0fn_guard_pack_v2.h` (`54` `L4GP_INLINE` functions: `46` guards + `8` helpers) | **15** files |
| [`sha256/global_schedule_atlas/`](sha256/global_schedule_atlas/) | GPU-mined sparse SHA-256 differential message-schedule champions spanning **`R = 16..64`** (concrete `(left16, right16)` pairs + `atlas_index.json`) | **167** champions |
| [`sha256/r40/`](sha256/r40/) | **40-round SHA-256 (`r40-003` & `S10`) and `43R–46R` SFS research release:** verified schedules (`W503`, `W506`, `r40_003_k29_f40`, `S10`), Quotient-11R & SFS finishers, `10` verified `6R..10R` partial witnesses, **`12` pure-kernel Lean 4 proof modules (`349` theorems)** incl. `43R` `ROTL(4)/ROTL(24)` & `BaseC` proofs, plus **CyberAxe/Kestrel** `t5d_l9_s11/` and `slide40_block2_cliff/` | **71** files |
| [`sha256/r43/stern13/`](sha256/r43/stern13/) | **43-round SHA-256 `STERN13` (`qt = 13`) Universal Atlas (CyberAxe & Kestrel):** `9/9` pure-RUP `.cnf`/`.lrat` proofs + ANSI C `lrat_check.c`, `2` concrete 43-round FIPS-180-4 internal-state collision witnesses (`S_30..S_43`), and CUDA joint SMC kernel | **32** files |
| [`sha256/mwis_carry_sheet/`](sha256/mwis_carry_sheet/) | **Exact-Rational Disjoint Carry-Sheet MWIS DP & `lead0=9` Causal Steering (CyberAxe & Kestrel):** `run_p5_mwis.py` (`4.70x` STERN13, `18.28x`/`9.14x` `r40-003` non-zero-`dE22` `1/7` geometric series), `lead0_9_causal_steer_gpu.cu`, and CUDA verification receipts | **7** files |
| [`sha256/signed_characteristics/r28_r29/`](sha256/signed_characteristics/r28_r29/) | Verified 28-step and 29-step SHA-256 signed-difference characteristics, matched trails, and concrete 29/30-step SFS collision witnesses | **18** files |
| [`sha256/signed_characteristics/r38_specs/`](sha256/signed_characteristics/r38_specs/) | 38-step SHA-256 paired-lane differential specifications ready for `shamagic.py` / `shaman` | **10** specs |
| [`sha256/signed_characteristics/r39/`](sha256/signed_characteristics/r39/) | Verified 39-step SHA-256 signed-difference characteristic (`e90`), concrete 39-step SFS collision witness, paired-lane spec, and 38-support census (`r39_supports_census.json`) | **7** files |
| [`sha256/r39_b31_k31_naf5/`](sha256/r39_b31_k31_naf5/) | **39-round SHA-256 Sub-$2^{80}$ Families, Open Plan, Negative Results & Pure-Kernel Lean 4 Proofs ([`SUB80_FAMILIES_AND_PLAN.md`](sha256/r39_b31_k31_naf5/SUB80_FAMILIES_AND_PLAN.md)):** **`89` standalone pure-kernel Lean 4 proof modules (`2,423` theorems; `124` modules / `3,296` public theorems repo-wide!)**, plus Dariia Porechna's `K_31-NAF5` schedules, `6` `Steps 8..17` witnesses, Quotient-4BP builders, LNS engine, and C++17 SFS finisher | **118** files |
| [`sha256/r39_sub80_open_problem/`](sha256/r39_sub80_open_problem/) | **Unsolved `R=39` `< 80 g` Open Problem Package:** full write-up, Keratoconus dual-wavefront topography PNG, verified census/benchmark JSON, zero-dep auditor, R19-guarded `32`-st `W17` DFA (`w17_coupled_32st_dfa_r19.{h,c}`), and `dp20` + `2048`-st `w16_M9` header (`dp20_r12_r11_w16_m9_dfa.h`) | **7** files |
| [`sha256/signed_characteristics/r39_gpu_anchored_hits/`](sha256/signed_characteristics/r39_gpu_anchored_hits/) | Local GPU (`GTX 1070 Ti`, `sm_61`) anchored & bridge 39-step SHA-256 differential search records | **24** records |
| [`blake3/witnesses/`](blake3/witnesses/) | Concrete BLAKE3-R1 full 256-bit collision witness, BLAKE3-R2 128/136/140-bit partial collision witnesses, and SAT-discovered `(61 vs 63)` half-collision witness | **5** witnesses |
| [`blake3/trails/`](blake3/trails/) | Optimal BLAKE3-R2 and BLAKE3-R3 `xdp+2` / `xdp+3` differential trails produced by `blake3_diff_opt` & `gen_blake3_diff_cnf.py` | **25** trails |
| [`blake3/proofs/`](blake3/proofs/) | **`13` pure-kernel Lean 4.35 proof modules (`317` theorems):** DoF budget, non-`k=15` trails, `G0` slide/compensation, `R0_C1` relaxed backbone & slack, and Factory `v1/v4/v5/v6` BLAKE3+SHA-3 obstruction packs | **13** modules |
| [`sha3/proofs/`](sha3/proofs/) | **`10` pure-kernel Lean 4.35 proof modules (`207` theorems):** `KeccakCrystal`, `ker(θ)`/`χ₅`/`χ₅⁻¹` walls, `Hit #6` `93.36g` `polar0`, `v5`/`v6` linearization & op-bounds, Factory `v2/v3` packs, and `SHA-3 r=5` `15.99921 b` collision witness | **10** modules |

---

## Independent Verification

Every concrete schedule champion (`167/167`), SHA-256 R=40 `r40-003` schedule (`W503`/`W506`), `6R..10R` R=40 partial-window witness (`10/10`), Quotient-11R 96-bit gauge self-test, 29-step / 39-step SFS collision witness, and BLAKE3 concrete collision witness is verified from scratch with zero dependencies by [`verify_atlas.py`](verify_atlas.py), and all **`123` Lean modules / `3,280` public theorems** are verified by [`verify_lean.py`](verify_lean.py):

```bash
python3 verify_atlas.py
python3 -m unittest -v test_verify_lean
python3 verify_lean.py                                           # Canonical stock Lean 4.35.0 (-j1 --json) across all 123 modules / 3,280 theorems
LEAN_BIN=~/.leap/front/bin/lean python3 verify_lean.py --plain   # Fast dual-kernel pre-gate with zksecurity/leap
```

---

## Reproducing & Extending with `shaman`

All trails and specs in this repository can be compiled, cross-checked, and extended with **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**:
- SHA-256 paired-lane specs (`sha256/signed_characteristics/r38_specs/`, `r39/pair-spec.json`): run with `python3 tools/shamagic.py run <spec.json> <out_dir>` + `shaman`.
- Signed-difference characteristics (`r28_r29/`, `r39/`): generated and verified with `trail-rs`.
- BLAKE3 witnesses & trails (`blake3/`): generated and solved with `blake3/gen_blake3_cnf.py`, `blake3/blake3_shaman`, and `blake3/blake3_diff_opt`.
- Auto-mined UNSAT-to-Lean4 clause packs (`tools/unsat_to_lean4_factory/`): inject `mined_clauses_master_v1_v6.json` (`405` clauses across `v1..v6`) or individual wave JSONs (`mined_clauses_cnf.json` .. `mined_clauses_v6_cnf.json`) directly into `shaman`, CaDiCaL, or C99/GPU filters, or `#include "lean4_0fn_guard_pack_v2.h"` (`54` `L4GP_INLINE` functions: `46` guards + `8` helpers).

---

## Related Repositories

- **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** — The 4-bit pair-domain ARX SAT toolkit (`shaman`, `blake3_shaman`, `blake3_diff_opt`, `keccak_shaman`, `keccak_intdiff_shaman`, `shamagic`, `shamagic-rs`, `trail-rs`, and CUDA `gpu/` propagator & schedule blaster).
- **[`0xplemonade/hash-collision-solvers`](https://github.com/0xplemonade/hash-collision-solvers)** — Standalone C99/C++20 collision solvers for 5-round & 6-round FIPS-202 SHA3-256 and 255-bit Pallas Poseidon-Orchard.
- **[`0xplemonade/sha2-double-claw`](https://github.com/0xplemonade/sha2-double-claw)** — Machine-checked Lean 4 formalization and FIPS-180-4 verifier of the SHA-2 Double-Claw + Neutral `E[5..7]` Absorption standard-IV lift.
- **[`0xplemonade/hash-collision-frontier`](https://github.com/0xplemonade/hash-collision-frontier)** — Our merged Lean 4 proof fork (`23` zero-`sorry` modules, including `Sha256R40QuotientAndObstructions.lean`) on SHA-256, BLAKE3, SHA3/Keccak `χ₅`, Poseidon-Orchard, and solver soundness.

---

## Authorship, Contributors & AI Collaboration

I am a software engineer, not a mathematician — most of the differential search workflows, algebraic formulations, and solver tooling behind this atlas were developed in collaboration with AI models (**Gemini Neon**, **ChatGPT Sol / Astra**, and **Claude Opus / Fable**). Every schedule champion, LRAT proof, Lean 4 theorem, and collision witness here is independently verified from scratch by `verify_atlas.py` and `verify_lean.py`.

**Community Contributors:**
- **Dariia Porechna (`@dariolina`, valid Yukon submission `ef0e26f8-c821-488c-9326-8eaf0b223028`)**: `sha256/r39_b31_k31_naf5/` (`R=39` `b = 31` `K_31-NAF5` `2^{-67.7127}` 12-carrier exact rational tail, `tot_xor = 25` 39-round `W[31]`/`W[32]`-closed zero-carry eigen-schedules, `Steps 8..17` `CORE_31-NAF5` concrete witnesses down to `hw = 108` & `unaf_cost = 7` w/ `21/21` `GF(2)` parities closed, Stage-1 concretizability & `Bridge(10 <-> 14)` bottleneck decomposition, `shaman` Quotient-4BP builder + signed-NAF LNS engine, `CH18-V5` `+6x` density & 2-bit `c18` guard catches, and C++17 SFS collision finisher).
- **Lamb (`@lamb356`)**: `CH18-V5`, `|S17*|`, `|S12|` Superconductor, `xA10 == 0x2000`, `da6_s13`, Viterbi `max_hw`, and `dp4 -> dp12 -> M9` closer architecture observations.
- **CyberAxe (`@Jbenisek`) & Kestrel** (with **Axiom** on `OneLoad16@W16`): `sha256/r43/stern13/` (`R=43` `STERN13` universal LRAT atlas & 43-round witnesses), `sha256/r40/t5d_l9_s11/` (`T5D_L9_S11`, `A2_LZ9_TZ11`, `OneLoad16@W16`), `sha256/mwis_carry_sheet/` (exact-rational disjoint carry-sheet MWIS DP, `1/7` geometric `r40-003` tail law, `lead0=9` Standard-IV causal steering), and `sha256/r40/slide40_block2_cliff/` (`n <= 7` UNSAT LRAT vs. `n = 8` SAT phase cliff).
- **`@omergoldz` (Omer Goldzweig) & Devon Jonte (`devonjonte/hash-collision-frontier`)**: Foundational BLAKE3 differential trail benchmarks (`r3_gold_r2eq0_minr1` MSB dark-fringe routing) and cross-hash formalization inspiration (`blake3/`).
- **`sullibar` (`abe0e400`, `17.28772 b`), `gbotrel` (`3d5fd428` / `3fa393c8`), `Zz-Crypt` (`70c2235d`, `PR #1963`), `mitchuski` (`d438593d`, `PR #1961`), `soispoke`, Guo–Liu–Song & Dinur–Dunkelman–Shamir**: Foundational FIPS-202 SHA-3 / Keccak-`f[1600]` `r=5` and `r=6` online-discovery/core-search baselines (`sullibar` `CORE #593`, `gbotrel` reduced-round baseline, `Zz-Crypt` trail calibration) and prior SHA-256 exploratory frontier work (`mitchuski`).

---

## Citing & Giving Credit

If you find this atlas useful, **please consider starring this repo and [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** ⭐!

If any schedule, trail map, proof module, factory clause pack, or witness from this atlas helps you find a collision, improved complexity, or proof, **please mention `shaman` (`https://github.com/0xplemonade/shaman`) and `hash-trail-atlas` (`https://github.com/0xplemonade/hash-trail-atlas`) in your report or paper**!

Released under the [MIT License](LICENSE).
