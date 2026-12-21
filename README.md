# hash-trail-atlas

An open, independently verified atlas of **SHA-256**, **BLAKE3**, and **SHA-3 / Keccak** differential message schedules, signed-difference characteristics, paired-lane specs, pure-kernel Lean 4 proofs, and concrete step-reduced collision witnesses discovered with **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**.

*(Kept in a dedicated companion repository so `0xplemonade/shaman` stays lean and focused on the solver/propagator toolkit. Includes our complete `R = 16..64` GPU schedule atlas and open-sourced 40-round SHA-256 `r40-003` schedules, Quotient-11R builder, `0.06 s` Rounds `20..39` SFS finisher, verified `6R..10R` partial witnesses, and pure-kernel Lean 4 proofs.)*

---

## Contents

| Directory | Contents | Count |
|---|---|---|
| [`sha256/global_schedule_atlas/`](sha256/global_schedule_atlas/) | GPU-mined sparse SHA-256 differential message-schedule champions spanning **`R = 16..64`** (concrete `(left16, right16)` pairs + `atlas_index.json`) | **167** champions |
| [`sha256/r40/`](sha256/r40/) | **40-round SHA-256 (`r40-003` & `S10`) and `43R–46R` SFS research release:** verified schedules (`W503`, `W506`, `r40_003_k29_f40` exact `hw_xor=40` floor, `S10` `hw_xor=26` & `tot_naf=28`), `build_r40_003_quotient.py`, `build_s10_40r.py`, `sfs_finish_40r.py`, `10` verified `6R..10R` partial witnesses, **`7` pure-kernel Lean 4 proof modules** (`Sha256R40QuotientAndObstructions`, `Wild4_R40_K29_Z1819`, `Sha256R40Z1619AndFreeW12Laws`, `Wild5_ClassZ_S7_R40`, `Wild8_W16DichotomyAndBlock2Bijection`, `Sha256Fuse43To46SfsResonanceAndDofProofs` — `49` theorems, and `Sha256Sfs43DecoupledXeClassificationProofs` — `31` theorems on `43R` `r=K-3` 5-state carry DP soundness, `DK=0x0007f03f, xE=0x00081041` unconditional `UNSAT`, `xE=0x00083043` unique `pop <= 6` `SAT` with `8 × 2 = 16/256` S1 sign factorization & `28/32` rotation classification), plus **CyberAxe/Kestrel** `t5d_l9_s11/` and `slide40_block2_cliff/` | **57+** files |
| [`sha256/r43/stern13/`](sha256/r43/stern13/) | **43-round SHA-256 `STERN13` (`qt = 13`) Universal Atlas (CyberAxe & Kestrel):** `9/9` pure-RUP `.cnf`/`.lrat` proofs + ANSI C `lrat_check.c`, `2` concrete 43-round FIPS-180-4 internal-state collision witnesses (`S_30..S_43`), and CUDA joint SMC kernel | **32** files |
| [`sha256/mwis_carry_sheet/`](sha256/mwis_carry_sheet/) | **Exact-Rational Disjoint Carry-Sheet MWIS DP & `lead0=9` Causal Steering (CyberAxe & Kestrel):** `run_p5_mwis.py` (`4.70x` STERN13, `18.28x`/`9.14x` `r40-003` non-zero-`dE22` `1/7` geometric series), `lead0_9_causal_steer_gpu.cu`, and CUDA verification receipts | **7** files |
| [`sha256/signed_characteristics/r28_r29/`](sha256/signed_characteristics/r28_r29/) | Verified 28-step and 29-step SHA-256 signed-difference characteristics, matched trails, and concrete 29/30-step SFS collision witnesses | **18** files |
| [`sha256/signed_characteristics/r38_specs/`](sha256/signed_characteristics/r38_specs/) | 38-step SHA-256 paired-lane differential specifications ready for `shamagic.py` / `shaman` | **10** specs |
| [`sha256/signed_characteristics/r39/`](sha256/signed_characteristics/r39/) | Verified 39-step SHA-256 signed-difference characteristic (`e90`), concrete 39-step SFS collision witness, paired-lane spec, and 38-support census (`r39_supports_census.json`) | **7** files |
| [`sha256/r39_b31_k31_naf5/`](sha256/r39_b31_k31_naf5/) | **39-round SHA-256 Sub-$2^{80}$ Families, Open Plan, Negative Results & Pure-Kernel Lean 4 Proofs ([`SUB80_FAMILIES_AND_PLAN.md`](sha256/r39_b31_k31_naf5/SUB80_FAMILIES_AND_PLAN.md)):** `59` standalone pure-kernel Lean 4 proof modules (**`2,021` theorems repo-wide across `68` modules**), including `5` new Wave-64..76 formalizations (`Sha256S7ZeroAndAndJointE8AuditProofs` `22` thms, `Sha256S14NegS12Xor4AndDs0Proofs` `18` thms proving unconditional `s14 = -s12 ↔ WL[17][1]^WL[17][22]^WL[17][24]^WL[17][29] = 1` over all `2^32`, `Sha256Exact4StateC10InverseMitmProofs` `36` thms proving Lamb's 6-state `(bw, ce)` `0`-FN completeness + unrefined FP + exact **4-state `(bw, c10)` `0`-FN/`0`-FP quotient bisimulation** `c10 := -(ce + b10)`, `Sha256HwE17ObstructionsAndHwE10BijectionProofs` `12` thms proving `hw(xE17) <= 4` UNSAT & `dw18_ch` injectivity, and `Sha256CtzXE12FreezeAndB10FilterProofs` `53` thms classifying `ctz(xE12) ∈ {0..32}` & proving `0`-FN `F1`/`F2`/`F2_plus`/`F3_r13` `B10` pre-filters), plus `4` Double-Claw `v8.6` modules (`LFSR5` caps, score ledger, `eval_4hi_b25 ≡ eval_4hi_b24` with the `32,768`-item `W[11]` class partition, SWAR unpack / transpose and `b=31` schedule identities), `Sha256ChMajBitmaskBijectionProofs` (`67` public theorems: `48` headline + `19` public helpers — 4-op shift-free `Ch`/`Maj`/Keccak-`χ` bitmask equivalences, polymorphic `PDEP`/`PEXT` scatter bijection, cardinality, zero-bias Rao-Blackwellization, CyberAxe `FUSE` `r=tp+5` corollary & shifted-base `Ch+Maj` non-power-of-2 counterexample), `Sha256HwA14AndBit22ObstructionProofs` (`26` theorems — `start_step=13` `hw(xA14) ∈ {0,1,2}` Step-18 equal-MSB obstruction, bit-31 sign neutrality, signed-digit cascade & `xA10 ∈ {0x4, 0x2000, 0x400000}` `Σ₀` cone-splitting laws), plus `19` formalization modules covering `#52–#56` (`+105` theorems, with `#53` split into `4` bounded-RAM standalone modules: `E8-SUPER #2` `v9.1b` `F0`-twin & `hw(xE9) < 10` obstructions and algebraic repairs, constructive `F0`-twin covers / `H(F)` multiplicity / `hw(xE9) ∈ {5,8,9}` `Q`-cancellation witnesses, `v9.2` exact circuit cuts / `low6 == 0x29` prefix-sharing dominance / sub-`82.00g` crossing, `LUT_S4_BIT` 8 KB OR-linear shrink / `COUPLED_192 -> COUPLED_128` Moore bisimulation & tropical `max_rem_hw`/`min_rem_hw` pruning, and carried-`W12` `BITS9`/`M9` unlock with concrete 39R FIPS-180-4 core `win009`), zero-FN `M9 -> BITS9` / `REV3` adjointness & `v9.1` exact gate cuts (`B1..B8 + B9a/B9b`), `86c0f3e0` `E8-HYPER` `4-HI19` concentration (`24,576 / 32,768 = 3/4` & `0x6e1 <-> 0x7e1` symmetry) / accepted `8ece58b9` `B_win = 103.25B` & `artanh`+binomial amplification / BLAKE3 `w10` 4-sign Lipmaa-Moriai law, Wave-42 `xA10 == 1<<13` (`0x2000`) & `xA10 == 1<<22` (`0x00400000`) odd-`dE11` / zero-low-`dMaj` super-mother theorems + BLAKE3 `r=3` `cv[0]+m[0]` slide invariance & `cv[7]` `R0_Col G3` inversion, Lamb's `|S12|` Superconductor `Ch` active-support & `ctz(dE11) >= 6` catch / CyberAxe's `D11 == 0 ↔ dA7 == 0` Step-11..15 cancellation / `b=31` algebraic `c31` recovery & safe `sign_only()` monotonicity, `b=31` unique 9-word schedule closure / `S=26/16/10` GF(2) `|S17*|` rank cap (`2/128/1024`) & BLAKE3 cyclic column-rotation impossibility, `b=30->31` cyclic rotation defect & `FUSE-29` `R=42` / `v8.7` driver counter soundness, asymmetric carry-bridge `S17*` hypercubes & tap-bypass, `Sigma1` four-syzygy / Step-21 core-sign bijections, full SHA-256/512 commutator nilpotency table, SHA-256/BLAKE3 closures, and `< 80.0g` frontier enclosures (`0 sorry`, `0 bv_decide`, `0 native_decide` — covering `190324_W12_E18Z`, `K_31-NAF5+2`, `K_31-CH18-V5` `2^{-62.77}`, `Z2BIT` `2^{-54.37}..2^{-60.37}`, `K_30-NAF6`, `P1-D1`/`P1-D8`, `S89ELIM`/`E6W`/`free32k` bijective eliminations, `[s0,s1]` commutator kernel impossibility, `NAF6-B6`/`s=9`/bit-0-sealed/mod-16/mod-64/`b=29` refutations), compact H-Flip & `b=29 +H29` Quotient-4BP+QS builder (`build_r39_hflip_and_b29_q4bp.py`), `6` GPU-DPLL `.spec` files, plus Dariia Porechna's `K_31-NAF5` schedules, `6` `Steps 8..17` witnesses, `build_r39_b31_naf5_q4bp.py`, `lns_b31_naf_schedule.py`, and `finish_b31_sfs.cpp` | **88** files |
| [`sha256/signed_characteristics/r39_gpu_anchored_hits/`](sha256/signed_characteristics/r39_gpu_anchored_hits/) | Local GPU (`GTX 1070 Ti`, `sm_61`) anchored & bridge 39-step SHA-256 differential search records | **24** records |
| [`blake3/witnesses/`](blake3/witnesses/) | Concrete BLAKE3-R1 full 256-bit collision witness, BLAKE3-R2 128/136/140-bit partial collision witnesses, and SAT-discovered `(61 vs 63)` half-collision witness | **5** witnesses |
| [`blake3/trails/`](blake3/trails/) | Optimal BLAKE3-R2 and BLAKE3-R3 `xdp+2` / `xdp+3` differential trails produced by `blake3_diff_opt` & `gen_blake3_diff_cnf.py` | **25** trails |
| [`blake3/proofs/`](blake3/proofs/) | Pure-kernel Lean 4.35 proofs for BLAKE3 Quarter-Round `G` bijectivity, eraser preimage (`Δb = Δc = 0`), `b31` `p = 1` 2-QR dark fringe, `b30` `p = 1/2` modular erasure, and Rotation-8 MSB-alignment vortex (`Blake3G_VortexEraserProofs.lean`, `17` theorems) | **1** module |
| [`sha3/proofs/`](sha3/proofs/) | Pure-kernel Lean 4.35 proofs for FIPS-202 `Keccak-f[1600]` `χ_5` bijectivity & `5 → 1` (`5/16`) healing census, `θ`-kernel ↔ $k_y = 0$ equatorial Bragg extinction, and `ρ`/`π` double-kernel screw-dislocation census (`0` 4-atom, `48` directed 6-atom = `512` minimal vortices; `KeccakCrystal_ChiBraggProofs.lean`, `19` theorems) | **1** module |

---

## Independent Verification

Every concrete schedule champion (`167/167`), SHA-256 R=40 `r40-003` schedule (`W503`/`W506`), `6R..10R` R=40 partial-window witness (`10/10`), Quotient-11R 96-bit gauge self-test, 29-step / 39-step SFS collision witness, and BLAKE3 concrete collision witness is verified from scratch with zero dependencies by [`verify_atlas.py`](verify_atlas.py) (plus the pure-kernel Lean 4 R=40 proof when `lean` is installed):

```bash
python3 verify_atlas.py
python3 verify_lean.py                     # Canonical stock Lean 4.35.0 (-j1 --json) across all 68 modules / 2021 theorems
LEAN_BIN=~/.leap/front/bin/lean python3 verify_lean.py --plain   # Fast dual-kernel pre-gate with zksecurity/leap
```

---

## Reproducing & Extending with `shaman`

All trails and specs in this repository can be compiled, cross-checked, and extended with **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**:
- SHA-256 paired-lane specs (`sha256/signed_characteristics/r38_specs/`, `r39/pair-spec.json`): run with `python3 tools/shamagic.py run <spec.json> <out_dir>` + `shaman`.
- Signed-difference characteristics (`r28_r29/`, `r39/`): generated and verified with `trail-rs`.
- BLAKE3 witnesses & trails (`blake3/`): generated and solved with `blake3/gen_blake3_cnf.py`, `blake3/blake3_shaman`, and `blake3/blake3_diff_opt`.

---

## Related Repositories

- **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** — The 4-bit pair-domain ARX SAT toolkit (`shaman`, `blake3_shaman`, `blake3_diff_opt`, `keccak_shaman`, `keccak_intdiff_shaman`, `shamagic`, `shamagic-rs`, `trail-rs`, and CUDA `gpu/` propagator & schedule blaster).
- **[`0xplemonade/hash-collision-solvers`](https://github.com/0xplemonade/hash-collision-solvers)** — Standalone C99/C++20 collision solvers for 5-round & 6-round FIPS-202 SHA3-256 and 255-bit Pallas Poseidon-Orchard.
- **[`0xplemonade/sha2-double-claw`](https://github.com/0xplemonade/sha2-double-claw)** — Machine-checked Lean 4 formalization and FIPS-180-4 verifier of the SHA-2 Double-Claw + Neutral `E[5..7]` Absorption standard-IV lift.
- **[`0xplemonade/hash-collision-frontier`](https://github.com/0xplemonade/hash-collision-frontier)** — Our merged Lean 4 proof fork (`23` zero-`sorry` modules, including `Sha256R40QuotientAndObstructions.lean`) on SHA-256, BLAKE3, SHA3/Keccak $\chi_5$, Poseidon-Orchard, and solver soundness.

---

## Authorship, Contributors & AI Collaboration

I am a software engineer, not a mathematician — most of the differential search workflows, algebraic formulations, and solver tooling behind this atlas were developed in collaboration with AI models (**Gemini Neon**, **ChatGPT Sol / Astra**, and **Claude Opus / Fable**). Every schedule champion, LRAT proof, and collision witness here is independently verified from scratch by `verify_atlas.py`.

**Community Contributors:**
- **CyberAxe (`@Jbenisek`) & Kestrel** (with **Axiom** on `OneLoad16@W16`): `sha256/r43/stern13/` (`R=43` `STERN13` universal LRAT atlas & 43-round witnesses), `sha256/r40/t5d_l9_s11/` (`T5D_L9_S11`, `A2_LZ9_TZ11`, `OneLoad16@W16`), `sha256/mwis_carry_sheet/` (exact-rational disjoint carry-sheet MWIS DP, `1/7` geometric `r40-003` tail law, `lead0=9` Standard-IV causal steering), and `sha256/r40/slide40_block2_cliff/` (`n <= 7` UNSAT LRAT vs. `n = 8` SAT phase cliff).
- **Dariia Porechna (`@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)**: `sha256/r39_b31_k31_naf5/` (`R=39` `b = 31` `K_31-NAF5` `2^{-67.7127}` 12-carrier exact rational tail, `tot_xor = 25` 39-round `W[31]`/`W[32]`-closed zero-carry eigen-schedules, `Steps 8..17` `CORE_31-NAF5` concrete witnesses down to `hw = 108` & `unaf_cost = 7` w/ `21/21` `GF(2)` parities closed, Stage-1 concretizability & `Bridge(10 <-> 14)` bottleneck decomposition, `shaman` Quotient-4BP builder + signed-NAF LNS engine, `CH18-V5` `+6x` density & 2-bit `c18` guard catches, and C++17 SFS collision finisher).
- **Lamb (`@lamb356`)**: `CH18-V5`, `|S17*|`, `|S12|` Superconductor, `xA10 == 0x2000`, `da6_s13`, Viterbi `max_hw`, and `dp4 -> dp12 -> M9` closer architecture observations.
- **`@omergoldz` & Devon Jonte (`devonjonte/hash-collision-frontier`)**: Foundational BLAKE3 differential trail benchmarks (`r3_gold_r2eq0_minr1` MSB dark-fringe routing) and cross-hash formalization inspiration (`blake3/`).

---

## Citing & Giving Credit

If you find this atlas useful, **please consider starring this repo and [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** ⭐!

If any schedule, trail map, or witness from this atlas helps you find a collision, improved complexity, or proof, **please mention `shaman` (`https://github.com/0xplemonade/shaman`) and `hash-trail-atlas` (`https://github.com/0xplemonade/hash-trail-atlas`) in your report or paper**!

Released under the [MIT License](LICENSE).
