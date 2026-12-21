# hash-trail-atlas

An open, independently verified atlas of **SHA-256**, **BLAKE3**, and **SHA-3 / Keccak** differential message schedules, signed-difference characteristics, paired-lane specs, **`89` standalone pure-kernel Lean 4 proof modules (`2,483` public theorems)**, reusable UNSAT-to-Lean4 theorem factories, and concrete step-reduced collision witnesses discovered with **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**.

*(Kept in a dedicated companion repository so `0xplemonade/shaman` stays lean and focused on the solver/propagator toolkit. Includes our complete `R = 16..64` GPU schedule atlas and open-sourced 40-round SHA-256 `r40-003` schedules, Quotient-11R builder, `0.06 s` Rounds `20..39` SFS finisher, verified `6R..10R` partial witnesses, `89` pure-kernel Lean 4 proof modules, and the automated UNSAT-to-Lean4 clause-mining factory.)*

---

## What You Can Use These Proofs For (Practical Guide for Cryptanalysts & Solver Engineers)

Every `.lean` module in this repository is **standalone** (`0` imports, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `bv_decide`, `0` `ofReduceBool`, `0` custom axioms) and carries an explicit `#print axioms` check on every public theorem, verified by both `zksecurity/leap` and stock Lean `4.35.0` CI. Below is how to put them to work immediately:

### 1. Zero-FN CNF Locks & SAT Speedups
Inject mathematically proved, zero-false-negative (`0`-FN) unit-propagation locks directly into `shaman`, CaDiCaL, Kissat, or custom CDCL encoders without risking a single lost collision:
- **`r14_elim` & `CH18V20` locks:** Eliminate intermediate Round-14 variables (`T2[11]`/`T2[10]`, `A7` carry transfer, `xE13[0] = 0` mux lock) and unlock `~500×` faster Stage-1 solving (`Sha256R39R14CarryDpAndCh18V20Proofs.lean`, `AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean`).
- **Exact bit-level locks:** `w16[13] == dE16[13]` carry cancellation (`AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean`), CyberAxe's `xA14[31] == 1` zero-carry MSB law (`Sha256TwoBlockCv1GateFloorAndXa14MsbProofs.lean`), and `s14 = -s12 ↔ WL[17][1] ^ WL[17][22] ^ WL[17][24] ^ WL[17][29] = 1` (`Sha256S14NegS12Xor4AndDs0Proofs.lean`).
- **`107` auto-mined `0`-FN CNF clauses:** Ready to load from [`tools/unsat_to_lean4_factory/mined_clauses_cnf.json`](tools/unsat_to_lean4_factory/mined_clauses_cnf.json) (`47` v1 clauses) and [`tools/unsat_to_lean4_factory/mined_clauses_v2_cnf.json`](tools/unsat_to_lean4_factory/mined_clauses_v2_cnf.json) (`60` v2 non-overlapping clauses), complete with `lean_var_map`, `orbit_size`, `bcp_triggers`, and copy-pasteable C99 filter expressions.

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

*(Together with the `68` earlier modules / `2,021` theorems in `sha256/r39_b31_k31_naf5/proofs/`, `sha256/r40/proofs/`, `blake3/proofs/`, and `sha3/proofs/`, the full corpus totals **`89` modules / `2,483` public theorems**.)*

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
| [`tools/unsat_to_lean4_factory/`](tools/unsat_to_lean4_factory/) | Reusable automated UNSAT-miner → MUS-minimizer → pure-kernel Lean 4 theorem factories (`v1` H218 + `v2` H224) + `107` exported `0`-FN CNF/C99 clauses (`mined_clauses_cnf.json`, `mined_clauses_v2_cnf.json`) | **5** files |
| [`sha256/global_schedule_atlas/`](sha256/global_schedule_atlas/) | GPU-mined sparse SHA-256 differential message-schedule champions spanning **`R = 16..64`** (concrete `(left16, right16)` pairs + `atlas_index.json`) | **167** champions |
| [`sha256/r40/`](sha256/r40/) | **40-round SHA-256 (`r40-003` & `S10`) and `43R–46R` SFS research release:** verified schedules (`W503`, `W506`, `r40_003_k29_f40`, `S10`), Quotient-11R & SFS finishers, `10` verified `6R..10R` partial witnesses, **`10` pure-kernel Lean 4 proof modules (`306` theorems)** incl. `Sha256Sfs43ApplesToApplesAuditProofs.lean` (`17` thms), plus **CyberAxe/Kestrel** `t5d_l9_s11/` and `slide40_block2_cliff/` | **69** files |
| [`sha256/r43/stern13/`](sha256/r43/stern13/) | **43-round SHA-256 `STERN13` (`qt = 13`) Universal Atlas (CyberAxe & Kestrel):** `9/9` pure-RUP `.cnf`/`.lrat` proofs + ANSI C `lrat_check.c`, `2` concrete 43-round FIPS-180-4 internal-state collision witnesses (`S_30..S_43`), and CUDA joint SMC kernel | **32** files |
| [`sha256/mwis_carry_sheet/`](sha256/mwis_carry_sheet/) | **Exact-Rational Disjoint Carry-Sheet MWIS DP & `lead0=9` Causal Steering (CyberAxe & Kestrel):** `run_p5_mwis.py` (`4.70x` STERN13, `18.28x`/`9.14x` `r40-003` non-zero-`dE22` `1/7` geometric series), `lead0_9_causal_steer_gpu.cu`, and CUDA verification receipts | **7** files |
| [`sha256/signed_characteristics/r28_r29/`](sha256/signed_characteristics/r28_r29/) | Verified 28-step and 29-step SHA-256 signed-difference characteristics, matched trails, and concrete 29/30-step SFS collision witnesses | **18** files |
| [`sha256/signed_characteristics/r38_specs/`](sha256/signed_characteristics/r38_specs/) | 38-step SHA-256 paired-lane differential specifications ready for `shamagic.py` / `shaman` | **10** specs |
| [`sha256/signed_characteristics/r39/`](sha256/signed_characteristics/r39/) | Verified 39-step SHA-256 signed-difference characteristic (`e90`), concrete 39-step SFS collision witness, paired-lane spec, and 38-support census (`r39_supports_census.json`) | **7** files |
| [`sha256/r39_b31_k31_naf5/`](sha256/r39_b31_k31_naf5/) | **39-round SHA-256 Sub-$2^{80}$ Families, Open Plan, Negative Results & Pure-Kernel Lean 4 Proofs ([`SUB80_FAMILIES_AND_PLAN.md`](sha256/r39_b31_k31_naf5/SUB80_FAMILIES_AND_PLAN.md)):** **`70` standalone pure-kernel Lean 4 proof modules (`2,000` theorems; `89` modules / `2,483` public theorems repo-wide!)**, plus Dariia Porechna's `K_31-NAF5` schedules, `6` `Steps 8..17` witnesses, Quotient-4BP builders, LNS engine, and C++17 SFS finisher | **99** files |
| [`sha256/signed_characteristics/r39_gpu_anchored_hits/`](sha256/signed_characteristics/r39_gpu_anchored_hits/) | Local GPU (`GTX 1070 Ti`, `sm_61`) anchored & bridge 39-step SHA-256 differential search records | **24** records |
| [`blake3/witnesses/`](blake3/witnesses/) | Concrete BLAKE3-R1 full 256-bit collision witness, BLAKE3-R2 128/136/140-bit partial collision witnesses, and SAT-discovered `(61 vs 63)` half-collision witness | **5** witnesses |
| [`blake3/trails/`](blake3/trails/) | Optimal BLAKE3-R2 and BLAKE3-R3 `xdp+2` / `xdp+3` differential trails produced by `blake3_diff_opt` & `gen_blake3_diff_cnf.py` | **25** trails |
| [`blake3/proofs/`](blake3/proofs/) | **`5` pure-kernel Lean 4.35 proof modules (`95` theorems):** `Blake3G_VortexEraserProofs` (`17`), `Blake3R3Hw2K15J3EscapeProofs` (`15`), `Blake3R3G0G4CouplingAndCliffProofs` (`22`), `Blake3R3G0AbsorptionAndSlideProofs` (`17`), and `AutoMinedBlake3AndSha3UnsatObstructions` (`24`) | **5** modules |
| [`sha3/proofs/`](sha3/proofs/) | **`4` pure-kernel Lean 4.35 proof modules (`83` theorems):** `KeccakCrystal_ChiBraggProofs` (`19`), `Sha3R6R7KerThetaAndChi5LinearizationProofs` (`19`), `Sha3R6Polar0Sub100gAndJointR0R1Proofs` (`13`), and `AutoMinedSha3Polar0AndBlake3R1UnsatObstructions` (`32`) | **4** modules |

---

## Independent Verification

Every concrete schedule champion (`167/167`), SHA-256 R=40 `r40-003` schedule (`W503`/`W506`), `6R..10R` R=40 partial-window witness (`10/10`), Quotient-11R 96-bit gauge self-test, 29-step / 39-step SFS collision witness, and BLAKE3 concrete collision witness is verified from scratch with zero dependencies by [`verify_atlas.py`](verify_atlas.py), and all **`89` Lean modules / `2,483` public theorems** are verified by [`verify_lean.py`](verify_lean.py):

```bash
python3 verify_atlas.py
python3 -m unittest -v test_verify_lean
python3 verify_lean.py                                           # Canonical stock Lean 4.35.0 (-j1 --json) across all 89 modules / 2,483 theorems
LEAN_BIN=~/.leap/front/bin/lean python3 verify_lean.py --plain   # Fast dual-kernel pre-gate with zksecurity/leap
```

---

## Reproducing & Extending with `shaman`

All trails and specs in this repository can be compiled, cross-checked, and extended with **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**:
- SHA-256 paired-lane specs (`sha256/signed_characteristics/r38_specs/`, `r39/pair-spec.json`): run with `python3 tools/shamagic.py run <spec.json> <out_dir>` + `shaman`.
- Signed-difference characteristics (`r28_r29/`, `r39/`): generated and verified with `trail-rs`.
- BLAKE3 witnesses & trails (`blake3/`): generated and solved with `blake3/gen_blake3_cnf.py`, `blake3/blake3_shaman`, and `blake3/blake3_diff_opt`.
- Auto-mined UNSAT-to-Lean4 clause packs (`tools/unsat_to_lean4_factory/`): inject `mined_clauses_cnf.json` (`47` clauses) and `mined_clauses_v2_cnf.json` (`60` clauses) directly into `shaman`, CaDiCaL, or C99/GPU filters.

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
- **`Zz-Crypt` (`70c2235d`, `PR #1963`), `gbotrel` (`3fa393c8`), `soispoke`, `mitchuski`, Guo–Liu–Song & Dinur–Dunkelman–Shamir**: Foundational FIPS-202 SHA-3 / Keccak-`f[1600]` `r=6` trail calibration and algebraic benchmarks (`sha3/proofs/`).

---

## Citing & Giving Credit

If you find this atlas useful, **please consider starring this repo and [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** ⭐!

If any schedule, trail map, proof module, factory clause pack, or witness from this atlas helps you find a collision, improved complexity, or proof, **please mention `shaman` (`https://github.com/0xplemonade/shaman`) and `hash-trail-atlas` (`https://github.com/0xplemonade/hash-trail-atlas`) in your report or paper**!

Released under the [MIT License](LICENSE).
