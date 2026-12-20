# SHA-256 R=39 Sub-$2^{80}$ Families, Pure-Kernel Lean 4 Proofs & Open Collaborative Plan

> **Why this document is open:** Breaking **$2^{80}$** on 39-round standard-IV SHA-256 (under strict `collision-gates-v3` gate accounting) sits at the intersection of **core search density** and **online Double-Claw overhead**. Every mathematical family, exact tail theorem, algebraic obstruction, bijective elimination, and refutation developed across this collaboration — jointly with **Dariia Porechna (`@dariolina`)** (`hash-trail-atlas` PRs `#1–#3`, `K_31-NAF5` exact rational tail, `free_A1011`, `modW12`, `F(XM)` LNS, and Carry-DFA) — is published here together with **33 standalone pure-kernel Lean 4 proof files** (`28` R=39 + `5` R=40/bridge; `875` public theorem declarations, `0 sorry`, `0 bv_decide`, `0 native_decide`, `0` custom axioms) and reproducible Quotient-4BP CNF / GPU-DPLL spec builders so anyone with multi-node CPU/GPU compute can audit, improve, or combine them directly.

---

## 1. Reported baseline and the remaining gap to $2^{80}$

On our live verified `b = 31` (`s = 8`) witness **`190324_W12_E18Z`** (`dW[8]=dW[10]=dW[17]=dW[26]=2^{31}`, `dW[24]=+0x06020000`, `xE[17]=0x01053803`, `hw=8`, clearing both hidden Step-18 carry-highway cliffs `E[18][17]=0` and `E[18][25]=0`), exact `collision-gates-v3` accounting decomposes as:

$$\log_2(\text{cost}) = \underbrace{\log_2\!\left(\frac{\ln(1/(1-p)) \cdot B_{\text{win}}}{59{,}073}\right)}_{+\,21.76\text{ bits (v6.2)}} - \underbrace{\log_2(\mu_{T1})}_{-\,9.31\text{ bits}} - \underbrace{\log_2(p_{\text{tail},T1})}_{+\,73.31\text{ bits}} \approx \mathbf{85.76\text{g}}$$

- **Double-Claw `v6.1` (`3fc6b96`):** `B_win = 507.310B g/SW` $\Rightarrow$ `86.038617g` (`valid` on Yukon `mooselumph/hashsmash-pareto/sha256`).
- **Double-Claw `v6.2` (`ed6457e1`, 14 bit-identical Boolean & control levers `L1..L14` on `190324_W12_E18Z`):**
  - Exact `b22_0`-mutual-exclusion 2-stream `S2_FHI12_FIN` (`6` `S2_H` masks instead of `12`) + `(b11, b12, b13)` specialization + 7 algebraic CSE reductions (`S2P_t74z8`/`t85z9`, `rc12`/`rc13` reuse, `c14`/`c18m` scalar fold, `da17_18` fold, `s0m11/s1m11`),
  - Unconditional-load `drain_s2_limb_b{0..2}_w{0..3}` + 6 zero-arg `K_f = 1` streams + hoisted `f10_ok(kp - a2)` (`8x` fewer `stage3_check_y` calls),
  - Exact period-2047 1-XOR-gate primitive-trinomial `LFSR11` (`x^{11} + x^9 + 1`, `11g/tick`),
  - Split `RU4_S1A`/`S1B` (`142g`/`92g`) + branchless `K_f = 1` `ru4_s3_par{0,1}(u64)` + `1`-bit `u1` stop-return across all online helpers,
  - Exact `8g` `b = 31` `f8_ok`/`f10_ok` & `kp - a2` cancellation (`L13`) + halving-OR `nz4/8/16/32/64` & `4g` masked-nibble extract (`L14`),
  - Unrolled `run_twin_4planes` & `drain_4limbs_b31_twin` with full `31`-site strict `3g/bit` WE-mux (incl. `S15_IN` `6,400b` & `DR_*` `3,520b`) + `28`-callee `K_f` frame-mux: cuts `B_win` by **`-83.46B` gates/SW** (`507.310B -> 423.852B`, verified **`85.762929g`** `valid` on Yukon `mooselumph/hashsmash-pareto/sha256`, PR #3326).

**Key takeaway:** Pure gate micro-optimization on the existing `190324` core has `~0.3g` left. Reaching **sub-$2^{80}$ (`< 80.0g`, `-5.76+` bits)** requires attacking the **`+73.31` passive tail** and/or collapsing the **`+12.45` net online overhead (`cost - yield`)** structurally.

---

## 2. Research families and Lean proof inventory

The 45 standalone SHA-256 Lean files contain 1,490 public theorem declarations. The 40 files in this directory account for 1,335. The five files in `../r40/proofs/`, including the [40-round quotient module](../r40/proofs/Sha256R40QuotientAndObstructions.lean), account for 155. Counts below include public helper theorems and exclude private declarations. A file may be cited in more than one section.

Each theorem has a corresponding `#print axioms` command. The source inventory counts commands. A completed Lean run checks the declarations and reports the dependencies for each public theorem. The verifier permits only `propext`, `Classical.choice` and `Quot.sound` in those reports. A theorem establishes its stated conclusion under its hypotheses. Separate witnesses can satisfy different properties without satisfying them jointly.

### Family 1 — `b = 31`, `s = 8`, `E18Z` Realized Baseline (`190324_W12_E18Z`)
- **Tail:** `2^{-73.13}` point / `2^{-73.31}` Bonferroni CP99 (`hw(xE17) = 8`, both hidden Step-18 cliffs `E[18][17]=0` (`+5.40b`) and `E[18][25]=0` (`+0.52b`) unconditionally cleared for 100% of `w18`).
- **Realized end-to-end score:** `86.0386g` (`v6.1`) $\to$ `85.7629g` (`v6.2`, `ed6457e1`). High-`G` Wave-12 `E18Z` cores (`G ~ 1,000..3,000`) reach `~82.5g–84.0g` without changing the tail.
- **Lean 4 Proofs:**
  - [`proofs/Sha256R39B31V61Proofs.lean`](proofs/Sha256R39B31V61Proofs.lean) — 22 theorems: unmodified FIPS-180-4 39R spec, universal & concrete Step-18 hidden-highway laws (`E18[17]=0, E18[25]=0`), `v6.1` circuit identities, `popcount(surv19) <= 3`, `Suffix24` equivalence, and concrete 39R SFS collision witness `190324-SFS-W01`.
  - [`proofs/Sha256R39B31V70Proofs.lean`](proofs/Sha256R39B31V70Proofs.lean) — 35 theorems: `FHI1213` fusion, 9-gate `S2P_BLK`, `top2 != 2` gate, Stage-3 `w11[23:22]` affine-family law (`3,584` items), truncated-sum monotonicity, and integer sum-of-squares parity.
  - [`proofs/Sha256R39B31V80PyramidProofs.lean`](proofs/Sha256R39B31V80PyramidProofs.lean) — 92 theorems: 4-level binary-hypercube Stage-2 pyramid factorization (`a2[8]/k11[8]` toggle invariance, `u10` cancellation in `c18`, 8-fold prefix compression), cross-4-round register bridges, and `s = 9` / `qt13` modular schedule obstructions.
  - [`proofs/Sha256R39B31V81E8Super2Proofs.lean`](proofs/Sha256R39B31V81E8Super2Proofs.lean) — 162 theorems: Double-Claw `v8.1` (`E8-SUPER #2` on `190324_W12_E18Z`) — `E12` & `A4/E8` gauge identities, exact 5-bit pair-neutral `E8` shift subspace `{3, 9, 19, 29, 30}`, `3-Way u192` Stage-2 lane-network correctness, Step-19 unconditional 9-bit mask `0x01053a03/0x00040000`, Step-20 clean-carry forcing of bits `{6, 20}`, and kernel-checked counterexamples refuting universal zero-FN for `S18_E_MASK` (`99.99937%` retention, soundness self-contained on the `S18_E_MASK` subset).
  - **Double-Claw `v8.6`** (live Yukon submission `adf463d1-c4af-4746-96d3-79db13648ff7`, `83.079912798927 g`; schedules by Dariia Porechna (`@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`); credit also Lamb (`@lamb356`), Devon Jonte, Li et al. (ePrint 2026/1120) and CyberAxe (`@Jbenisek`)):
    - [`proofs/Sha256R39B31V86Lfsr5Caps.lean`](proofs/Sha256R39B31V86Lfsr5Caps.lean) — 62 theorems: `LFSR5` (`x^5 + x^3 + 1`) bijection of `{1..31}` and exact period 31; exact `CAP` ticks complete and tick `CAP + 1` aborts for all 10 shipped hard-cap counters (plus the `b24`-only `FINB25`), with no `u16`/`u32` wrap of `HI`; `L = 0` never aborts.
    - [`proofs/Sha256R39B31V86CapsV7Score.lean`](proofs/Sha256R39B31V86CapsV7Score.lean) — 38 theorems: exact `eval_4hi_b25` vs `eval_4hi_b24` decomposition (`121,747,506,580` vs `123,195,697,400`, saving `1,448,190,820` g/SW), shipped outer-driver ledger `B_win_ship = 121,747,511,126`, `G_WIN = 4,958,002,756,260,636,966`, `B_pre`, `B_total = 603,857,989,226,548,427,839,539,312,580`, `D = 59,073`, and the exact bracket `2^83 < B_total / D < 2^83.08` (the literal `2^83 < B_total < 2^83.08` is false: `B_total ≈ 2^98.93`).
    - [`proofs/Sha256R39B31V86Eval4HiB25.lean`](proofs/Sha256R39B31V86Eval4HiB25.lean) — 28 theorems: `eval_4hi_b25 ≡ eval_4hi_b24` for every lane width; the `32,768 = 4 x 8,192` `W[11]` class partition `T1, C1, C2, C0` by a kernel-evaluated scan of all `2^16` candidates (`decide +kernel`, no `native_decide`), zero carry `W + DM11 = W ^ 0x14044aa8` (also universally, `zero_carry`), the two `d` values per class. The Row-26 weights `75 : 43 : 34 : 34` are not re-derived (see the module docstring).
    - [`proofs/Sha256R39B31V86SwarUnpack.lean`](proofs/Sha256R39B31V86SwarUnpack.lean) — 61 theorems: disjoint-support wiring law (`x &&& y = 0 → x ||| y = x + y = x ^^^ y`), `pack32_u1`, `pk2`, `spread32_even_v86` (every `|` disjoint for all inputs; bit `i` to bit `2 i`), the `TR64_PAIR` / `TRANSPOSE32X64` network (all 80 steps disjoint, each pair step an involution, exact `32 x 64` bit-matrix transpose), and the `b = 31` identities `sigma0 (x ^ 0x80000000) = sigma0 x ^ 0x11002000`, `sigma1 (x ^ 0x80000000) = sigma1 x ^ 0x00205000`, `sigma0 (sigma1 0x80000000) = sigma1 (sigma0 0x80000000) = 0x14044aa8`.
  - [`proofs/Sha256WavePrismOperators.lean`](proofs/Sha256WavePrismOperators.lean) — 120 theorems: exact GF(2) nilpotent commutator `(s0∘s1 + s1∘s0)^4 = 0`, `Σ0ᵀ` band-1..18 exclusions and exact 16-solution two-sided band-19 characterization, and `fwd24_bijective` 768-bit `a`-trace bijection.
  - [`proofs/Wild10_Lamb_P1D1_P1D8_Rot1K31.lean`](proofs/Wild10_Lamb_P1D1_P1D8_Rot1K31.lean) — 12 theorems: Lamb's `P1-D1` (`W18(a3)` single-variable law), `P1-D8` (`cv4..7` independence of `e0..e7, W4..W11`), `G2_ASYM_CHAR_CORE`, and exact `rol1` bit-0 defect law.
  - [`proofs/Wild12_B31_W11W12_Opt.lean`](proofs/Wild12_B31_W11W12_Opt.lean) — 24 theorems: exact 8-value `dW[12]` image, `2^{26}` `W[17]` bijection, commutator identity `s1(0x11002000) = s0(0x00205000) = 0x14044aa8`, and zero-carry NAF rigidity.
  - [`proofs/Wild19_B31_Gold_Proofs.lean`](proofs/Wild19_B31_Gold_Proofs.lean) — 32 theorems: Step-21 odd-parity obstruction (refutes every bit-0-sealed `xE17` mask), exact 12-equation `W_L[11] ∈ (T1 ∪ T2)` affine characterization, and `b=30` vs `b=31` gap.
  - **Rotation, Holonomy, Carry-Bridge `S17*`, Operator Sisters & Sub-$2^{80}$ Frontier Closures** (credits: Dariia Porechna (`@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`), Lamb (`@lamb356`), Devon Jonte, Li et al. (ePrint 2026/1120), CyberAxe (`@Jbenisek`), and `@omergoldz` on the BLAKE3 quarter-round closures):
    - [`proofs/Sha256M9PrunerAndV91CutsProofs.lean`](proofs/Sha256M9PrunerAndV91CutsProofs.lean) — 22 theorems: Part A (12 theorems) proves zero-FN soundness of the H6 `M9 -> BITS9` incremental pruner (`W12L = KC12 - ch12 - E8L` 3-term carry invariant `c_w ∈ {0,1,2}`, zero-carry necessity at `{12,14,21}`, exact RREF `BITS9` equivalence & 6-bit `b9Step` state machine, Galois adjointness of `b9RevStep`, `u = E8L[31]` `M9` early checks at `b=18,26`, end-to-end Stage-6 0-FN soundness, and concrete `190324` witness); Part B (10 theorems) proves bit-exact soundness of Double-Claw `v9.1` gate cuts `B1..B8 + B9a/B9b` (`s2_fin_drain_slice` hoists, `push_bb6` 6-bit/5-bit CSA parity, `scalar_reconstruct_y` `R_A`/`R_B` hoist, `s1_epil_u64` `INV & 0xf = 1`, `handle_true_claw` CSE, `K38` fold, waterfall ledger, `LFSR6` period-63, and ripple down-counter).
    - [`proofs/Sha256E8HyperAndBlake3SignProofs.lean`](proofs/Sha256E8HyperAndBlake3SignProofs.lean) — 20 theorems: exact `86c0f3e0` `E8-HYPER` (`E8-SUPER #2`) `4-HI19` concentration (`24,576 / 32,768 = 3/4`, `4.000× 6,144`, `100%` arithmetic `4-HI19` capture, and `w ^^^ 0x100#32` `0x6e1 <-> 0x7e1` involution); accepted `8ece58b9` exact `B_win = 103,245,171,164` & `B_total` ledger, 76-bit nested-sqrt `2^0.723990`, 18-term `artanh(39/161)` `G_WIN * p_win >= -ln(0.61)`, and elementary `M = 16` binomial proof of `1 - (1 - p_win_lo)^G_WIN >= 0.39`; universal 7-step Lipmaa–Moriai proof of the BLAKE3 `r = 3` `w10` 4-sign law (`P[26] ^^ P[25] = true`, exact 4-vs-4 / 8-vs-8 valid/UNSAT partition); and universal `|S12|` Superconductor `Ch` active-support & `b = 31` low-bit zero identities.
    - [`proofs/Sha256Bit13SuperMotherAndBlake3SlideProofs.lean`](proofs/Sha256Bit13SuperMotherAndBlake3SlideProofs.lean) — 18 theorems: Wave-42 `xA10 == 0x2000` (`1 << 13`) and `xA10 == 0x00400000` (`1 << 22`) super-mother theorems (`Sigma0` bit-0 oddness + `dMaj` exact vanishing on low 13 / low 22 bits => unconditional `ctz(dE11) == 0`, contrasting against `1 << 2` nonzero `dMaj` bit 2, plus `syz == 0` killing `dW27` for free); and BLAKE3 `r = 3` exact `(cv[0], m[0]) -> (cv[0] - d, m[0] + d)` slide invariance through `R0_Col`, `R0_Diag`, and `R1_Col G0/G1/G3` (`m[0]` entering only via `R1_Col G2`) plus exact `R0_Col G3` `cv[7]` algebraic inversion independent of `(cv[3], m[6], m[7])`.
    - [`proofs/Sha256SuperconductorAndD11Proofs.lean`](proofs/Sha256SuperconductorAndD11Proofs.lean) — 16 theorems: Lamb's `|S12|` Superconductor `Ch` active-support containment, bit-level `iff`, `popcount32` bound, and `xA10 = 0 => ctz(dE11) >= 6` low-6-bit collapse (with sharpness witnesses); CyberAxe's `D11 == 0 <-> dA7 == 0` Step-11..15 cancellation and concrete `190324` / `86c0f3e0` FIPS witnesses; universal `2^{224}` `lift_dc_pruned` `b = 31` algebraic `c31` recovery; and safe 4-bitplane `sign_only()` monotonicity, soundness, and exact 9-mask counterexample characterization of the buggy overwrite mask.
    - [`proofs/Sha256S17RankCapAndBlake3RotProofs.lean`](proofs/Sha256S17RankCapAndBlake3RotProofs.lean) — 138 theorems: SHA-256 9-word XOR schedule closure rank `286/288`, double-commutator kernel `{0, 0x51002000, 0x80000000, 0xd1002000}`, and uniqueness of `b = 31` among single-bit closures; exact GF(2) carry-free `|S17*|` rank cap (`S = 26` cap `2`, `S = 16` `128`, `S = 10` `1,024`, with explicit independent bases and bijections); and BLAKE3 `r = 3` cyclic column-rotation schedule consistency across all `2^16` supports (proving zero sparse compatible supports of weight `1..5`).
    - [`proofs/Sha256RotationAndFuse29Proofs.lean`](proofs/Sha256RotationAndFuse29Proofs.lean) — 64 theorems: exact cyclic rotation `rotl1` defect against `sigma0`/`sigma1` and exact commutation with `Sigma0`/`Sigma1`; `b=30 -> b=31` Table 23 row transport vs `W11`/`W12` residuals; `FUSE-29` `R=42` rejoin seam / bit-0 realizability / core bit-budget non-surjectivity; and `v8.7` branchless `b32`/`select32`/`sel8` and 256-bit `U256` window-loop exactness.
    - [`proofs/Sha256R39Sub80Frontier.lean`](proofs/Sha256R39Sub80Frontier.lean) — 53 theorems: machine-checked `collision-gates-v3` (`caps-v7`) `< 80.0g` frontier enclosures, `2^(-u/100)` rational brackets, and Wave-7/Double-Claw invariants.
    - [`proofs/Sha256R39WeirdLeanSistersAndLoopholes.lean`](proofs/Sha256R39WeirdLeanSistersAndLoopholes.lean) — 41 theorems: complete commutator nilpotency table of SHA-256 (`[Sigma0,Sigma1]=0`, `[sigma0,Sigma0]^2=[sigma0,Sigma1]^2=0`, `[sigma1,Sigma1]^5=0`, non-nilpotent `[sigma1,Sigma0]^5=[sigma1,Sigma0]`, `[sigma0,sigma1]^4=0`) and SHA-512 (`[sigma0,sigma1]^3=0`); Step-21 odd-parity & Step-18 `dE14` mod-16 tightness witnesses; and message-schedule echo/commutator duality at `W31..W33`.
    - [`proofs/Sha256R39SisterGeometryHolonomyProofs.lean`](proofs/Sha256R39SisterGeometryHolonomyProofs.lean) — 24 theorems: `Sigma1` four-syzygy collapse on `Y0`/`Z0`, `Ch` active-bit modular invariances, exact `32`-sign Step-21 core bijection (`128` assignments), `Z0`-phantom bit-`{17,25,26}` cancellation & borrow unlocking, and concrete 8-step `dW=0` carry-soliton witness.
    - [`proofs/Sha256R39SisterOperatorsProofs.lean`](proofs/Sha256R39SisterOperatorsProofs.lean) — 22 theorems: asymmetric multi-word carry-bridge `S17*` hypercube composition (`modular_carry_bridge_compose`, `s17_asymmetric_carry_bridge_sound`, `s17_carry_bridge_hypercube_compose`), 2-bit tap-bypass (`s17_tap_bypass_pos/neg`, 15 bypassable taps + 18 contiguous runs in `ker [s0, s1]`), `concrete_pairA_xm1_hw108_carry_bridge_4x`, explicit linear inverse of `sigma0`, and R=40 `s7+1` mod-4 UNSAT obstruction.
    - [`proofs/Sha256Blake3FormalClosures.lean`](proofs/Sha256Blake3FormalClosures.lean) — 17 theorems: SHA-256 `b=31` canonical `(A9, E9)` forcing, `F0` bit-31 `sigma0` three-bit twin law, `D9` `S89ELIM` 27 locked adjacent pairs, and BLAKE3 quarter-round `G` / 1-round formal closures.

### Family 2 — `b = 31`, `s = 8`, `K_31-NAF5` & `K_31-NAF5+2` (`dE17 = 0x00f7b7ff`)
- **Tail:** Exact rational 12-carrier tail **`2^{-67.712655}`** (Tier-1) / `2^{-68.552381}` (unfiltered, `0/128` dead classes) on `xE17 = 0x01084801` (`hw = 5`, `S = 10`). When `E16` matches `E17`'s `-1` signs at bits `{0, 14}` (**`K_31-NAF5+2`**), `dCh19` becomes invariant across the 4-point `{bit 0, bit 14}` coset of `E18`, giving an exact **`4x` (`+2.000b`)** `|e18_base|` expansion.
- **Critical Density Warning (Incorporating Lamb's Round-43 Calibration):**
  - Narrow `S <= 22` (`30` masks under fixed `dE17 = 0x00f7b7ff`, `dW9 = 0xef002000` `Z0` only, fixed `dE16 = -0x1e00`) is extremely thin (`S=10` `~2^{-16.1}`, all 30 masks `~2^{-11.7}`).
  - Even across the full `b = 31, s = 8` space up to `S <= 38` (`free_A1011`, mod `W[12]`, `Z0 + Z1`, all 16 `-dS1(Y0)` `dE16` offsets, after removing coupled-`y` `s20` false positives), expected `< 2^{80}` core count under `+11.77b` overhead is **`log2 E_joint ≈ -5.77`**.
  - **By contrast, `S = 24..28` has `~376k` masks (`E_shell` jumps to `2^{-2.1}, 2^{-0.6}, 2^{-0.02}`)** — abundant real cores exist there, and become `< 2^{80}` as soon as online overhead drops from `+12.4b` to `+6.5b..+8.5b` (Track 1 below)!
- **Lean 4 Proofs:**
  - [`proofs/K31Naf5Plus2TailLaw.lean`](proofs/K31Naf5Plus2TailLaw.lean) — 7 theorems: unique NAF-5 sign forcing, exact `dCh19` invariance, bit-sign dichotomy, and exact `4x` (`+2.000b`) `|e18_base|` expansion.
  - [`proofs/Sha256R39Core31Naf5.lean`](proofs/Sha256R39Core31Naf5.lean) — 7 theorems: `CORE_31-NAF5` gauge symmetries and 6-bit linear invariants.
  - [`proofs/Sha256R39BitVecTheorems.lean`](proofs/Sha256R39BitVecTheorems.lean) — 11 theorems: exact `19/128 > 1/8` carry-class laws.
  - [`proofs/Wild9_Sub80R39_ExactTailLaws.lean`](proofs/Wild9_Sub80R39_ExactTailLaws.lean) — 20 theorems: sub-$2^{80}$ exact tail collapse laws, `W[17]` modular invariance, and Double-Claw `a3` perturbation laws.

### Family 3 — `b = 31` Bit-31 **H-Flip** (`dA16 = (-Z)^H = 0x79fe0000`, `free_A1011`)
- **Structure:** Flips bit 31 of `A16` (`xA16 ∈ {0x86020000, 0x8a020000}`, `dA16 = 0x79fe0000`) with exact Row-20 RHS `0x80000000` and explicit `+Maj_18` Step-18 wormhole (`dE14 + dS1(E17) + dCh(E17,E16,E15) + dMaj(A17,A16,A15) = 2^{31}`). Frees `A[10], A[11], A[14], E[10..12]` with a single `hw(xE10) <= 16` online cap.
- **Targets emitted by [`build_r39_hflip_and_b29_q4bp.py`](build_r39_hflip_and_b29_q4bp.py):**
  - `exman_HF2_hwE15_1_e10c16` (`xE15 = 0x20000000`, `hw(E16) <= 4`, `hw(E17) <= 7`),
  - `exman_HF2_01094801_e10c16`, `exman_HF2_01094841_e10c16`, `exman_HF2_010a4801_e10c16` (pinned sparse `xE17` with `hw(E15) <= 4`, `hw(E16) <= 4`),
  - Compact `~13.7k`-var constant-folded + column-canceling Quotient-4BP CNFs + Wave-12 `QS` (`c q_s0`/`c q_s1` + `w-elim` `q_deltas`) + GPU-DPLL spec [`specs/b31_S21_HFLIP_freeA1011_hwE15_1.spec`](specs/b31_S21_HFLIP_freeA1011_hwE15_1.spec).

### Family 4 — `b = 31`, `K_31-CH18-V5` (`2^{-62.77}` Tail, `+5.000b` Over `K_31-NAF5`)
- **Structure:** Collapses `Ch(x, F17, F16) - Ch(x, E17, E16)` from 7 bits down to **3 bits** (`{9, 12, 25}`) and the full `R18(xi=0)` predicate to an exact rank-10 GF(2) system (`P(R18) = 2^{-10.000}` vs `2^{-15.000}`, preserving `r19Count = 2`), yielding a **`2^{-62.771181}`** tail (`+10.5b` faster than `190324`!).
- **Lean 4 Proofs:**
  - [`proofs/Sha256R39Ch18V5Breakthrough.lean`](proofs/Sha256R39Ch18V5Breakthrough.lean) — 6 theorems: exact 3-bit `Ch_18` law, exact 10-bit `R18` `↔` collapse, 10x10 full-rank pivot lift, `R19` invariance, and `dA13 = -9, dA12 = dA11 = 0` tight witness.
  - [`proofs/Sha256R39ForcedA13Law.lean`](proofs/Sha256R39ForcedA13Law.lean) — 6 theorems: universal forced `dA13` constraints.

### Family 5 — `Z2BIT` (`Z_NEW = 0x02020000` / `Z_30 = 0x01010000` / `Z_TWIN = 0x01fe0000`, `2^{-54.37}` to `2^{-60.37}` Tails!)
- **Structure:** Replaces `Z0 = 0x06020000` with the 2-bit carrier **`Z_NEW = 0x02020000`** (`dW24 = -Z_NEW = 0xfdfe0000`), collapsing `W9/W16` to a 20-dim GF(2) affine subspace (rank 12), `R18` to `2^{-9}`/`2^{-10}`, `Steps 22..25` to `2^{-12}` (`+2b` over `Z0`), and `Row 26` across 3 disjoint fibers to `>= 7/1024 = 2^{-7.19}` (`+1.58b` over `Z0`):
  - Exact zero-MC tails: **`V1_RK = 2^{-54.367744}`**, **`S3_RK = 2^{-57.179821}`**, **`S2b_RK = 2^{-58.179821}`**, **`C1_RK = 2^{-60.372466}`**.
  - Plus the **`free_dw12` 8-branch theorem** (`∀ W17 : BitVec 32`), unlocking `HW=4` (`0x04042008`), `NAF=5` (`0xfc0441f8`), `81x`-dense (`0xfbfc3e28`), and `Z_TWIN` (`0x01fe0000`).
  - **Exact obstructions proved:** `dE[14] = 0` is forbidden mod 16 on `S2b_RK / S3_RK / C1_RK` (whereas `V1_RK` achieves `dE[14] = 0` constructively!), `dA[13] mod 64 ∈ {9, 25, 41, 57}` on `0x0107b801`, and `s1(W16_R) ^ s1(W16_L) = 0x3c0cdff8` (`hw = 18`).
- **Lean 4 Proofs:**
  - [`proofs/Sha256R39Z2BitBreakthrough.lean`](proofs/Sha256R39Z2BitBreakthrough.lean) — 10 theorems (`V1` affine `W9/W16`, `R18`, `R19`, `Steps 21..25`, `Row 26` 3 fibers).
  - [`proofs/Sha256R39ExactZeroMCZ2BitLaws.lean`](proofs/Sha256R39ExactZeroMCZ2BitLaws.lean) — 12 theorems (`V1_RK/S3_RK/S2b_RK/C1_RK` & `K_30-Z2BIT` + universal `dE[14]=0` mod-16 obstruction).
  - [`proofs/Sha256R39SparseK31Laws.lean`](proofs/Sha256R39SparseK31Laws.lean) — 9 theorems (`dE14` mod-16, `C1` bit-17/18 cancellation, `s1(W16)` XOR invariant, `dA13` mod-64, full 39R `T1x15` schedule & non-zero `K_shift` 21R FIPS witnesses).
  - [`../r40/proofs/Sha256R40Z1619AndFreeW12Laws.lean`](../r40/proofs/Sha256R40Z1619AndFreeW12Laws.lean) — 10 theorems (Part B proves the R39 `K_31-Z2BIT` 8-branch `free_dw12` law + `HW=4`/`NAF=5`/`81x`-dense/`Z_TWIN` witnesses).

### Family 6 — Outside `b = 31, s = 8`: `b = 29 +H29` & `b = 30` (`K_30-NAF6`)
- **`b = 29 +H29` (`dA18 = -2^{29}`, `Z_29 = 0x01808000`, `dxE13[0]=1, E13[1..31]=EQ`):** Completely outside `b = 31, s = 8`; emitted by [`build_r39_hflip_and_b29_q4bp.py`](build_r39_hflip_and_b29_q4bp.py) (`h29_flip=True`, `dA16 = -Z_29 + 2^{29} = 0x1e7f8000`), alongside the unflipped sibling GPU spec [`specs/b29_S21_K29_NAF5_exact.spec`](specs/b29_S21_K29_NAF5_exact.spec) (`dA16 = +Z_29 = 0x01808000`).
- **`b = 30` (`K_30-NAF6`):** Minimum `S1` wrap-around weight `6` (vs `5` on `b = 31`); GPU spec [`specs/b30_S21_UNCONSTR_NAF6.spec`](specs/b30_S21_UNCONSTR_NAF6.spec).
- **Lean 4 Proofs:**
  - [`proofs/Wild16_S21_K30NAF6.lean`](proofs/Wild16_S21_K30NAF6.lean) — 15 theorems (`K_30-NAF6` weight-6 floor, `E6W5_S21` exact Step 19..21 closure for `negZ`/`posZ`, Step-18/19 sign audit).
  - [`proofs/DofAlgebraRefutations.lean`](proofs/DofAlgebraRefutations.lean) — 5 theorems (proves the `b=29` `q_delta12` `0x40000000` sign trap, `L13 => dE14=0`, mod-32/64 `dA14` waist forcing).
  - [`proofs/Wild18_4DChess_Holonomy_Singularity.lean`](proofs/Wild18_4DChess_Holonomy_Singularity.lean) — 15 theorems (carry-seam holonomy, bit-31 unique carry-free sink, `NAF6-B6` bit-18 topological obstruction, `s=9` SFS shift impossibility).

### Family 7 — 40-Round `r40-003(k=29)` `Z1819`/`Z17_19`/`Z16_19` + `W[28]` Fiber & 39R Portability
Directly addressing what from our 40R work transfers down to 39R:
- **What IS 40R-specific:** The double-`s1` Frobenius commutator cancellation `[s1, s0](s0(2^k)) = -(2 << k)` (`k ∈ {29, 30, 31}`) and the `W[21] <-> (W[26], g24)` bijection are native to the 40R `r40-003` 11-round quotient schedule.
- **What DOES port to 39R:**
  1. **Exact carried-fiber lifting (`W[28]` `17 * 2^{24}` fiber & `free_dw12` 8-branch lift):** Allowing 1-carry/multi-branch fibers instead of strict zero-carry locks unlocks massive schedule density (`81x` on `Z2BIT`, and aligns directly with Lamb's `E15` carry-lift jumping `0x01053801`/`0x09194805` from `0/64 -> 62..64/64`).
  2. **Double-Claw `v6.2` gate/control collapse (`-83.46B` g/SW -> `85.7629g`):** Fully portable to any `b = 30` (`CORE_351`), `b = 31`, or `b = 29` core.
- **Lean 4 Proofs (in [`../r40/proofs/`](../r40/proofs/)):**
  - [`../r40/proofs/Wild4_R40_K29_Z1819.lean`](../r40/proofs/Wild4_R40_K29_Z1819.lean) — 86 theorems (`[s1, s0]`, `W[28]` `17*2^{24}` fiber, gauge-5 lift, `Z1819` `Ch_23..25` collapse, 11R FIPS `S_29=0` witness).
  - [`../r40/proofs/Sha256R40Z1619AndFreeW12Laws.lean`](../r40/proofs/Sha256R40Z1619AndFreeW12Laws.lean) — 10 theorems (23-round 40R `Z17_19`/`Z16_19` FIPS collision witness + R39 `Z2BIT` `free_dw12`).
  - [`../r40/proofs/Wild5_ClassZ_S7_R40.lean`](../r40/proofs/Wild5_ClassZ_S7_R40.lean) — 22 theorems (`Class-Z` R=40 & `S7`).
  - [`../r40/proofs/Wild8_W16DichotomyAndBlock2Bijection.lean`](../r40/proofs/Wild8_W16DichotomyAndBlock2Bijection.lean) — 15 theorems (`W[16]` carry-forced dichotomy & Block-2 bijection).

---

## 3. Proven Negative Results, Obstructions & Bijective Elimination Laws (For R=39 Solvers)

To save community compute and speed up any SHA-256 R=39 SAT / GPU-DPLL solver, every major impossibility theorem, false-assumption refutation, and exact CNF/variable-elimination identity we proved is included in [`proofs/`](proofs/):

### A. Formal Impossibility Theorems & Empirical Traps (Do Not Burn Compute Here)
1. **Narrow `b = 31, s = 8` `S <= 22` fixed-`dE16` `Z0`-only (`0x00f7b7ff` `modBack`/`s16plus`):** Expected core count `~2^{-16.1}` (`S = 10`) to `~2^{-11.7}` (all 30 masks); even across full `b = 31, s = 8` `S <= 38` (`Z0+Z1`, 16 NAF `dE16`), `log2 E_joint ≈ -5.77` at `+11.77b` overhead (Lamb Round-43 audit).
2. **Low-10-Bit `[s0, s1]` Commutator Kernel Impossibility & NAF-1 Uniqueness ([`Wild1_CommutatorKernel.lean`](proofs/Wild1_CommutatorKernel.lean)):** Exact `BitVec 12 ≃ ker([s0, s1])` (`|ker| = 4096`): NO element of `ker([s0, s1])` of ANY Hamming weight has any bit `< 10` (`comm32 x = 0 -> x & 0x3ff = 0`), and `±2^{28}..±2^{31}` are the **only** NAF-1 kernel vectors (every other kernel vector has `hw(s0 x) + hw(s1 x) >= 10`). Also proves nonlinear modular schedule rigidity forcing `dW[18..21] = dW[27..28] = 0`.
3. **Bit-0-Sealed `xE17` Impossibility ([`Wild19_B31_Gold_Proofs.lean`](proofs/Wild19_B31_Gold_Proofs.lean)):** Step-21 odd-parity law unconditionally forces `xE17[0] = 1`, refuting `0x010c4840` (`Surgery 0->18`) and EVERY bit-0-sealed `xE17` mask (`xE17 & 1 == 0`).
4. **`NAF6-B6` Bit-18 Topological Obstruction & `s = 9` SFS Shift Impossibility ([`Wild18_4DChess_Holonomy_Singularity.lean`](proofs/Wild18_4DChess_Holonomy_Singularity.lean)):** Proves `xE17 = 0x01084841, xE16 = 0x00000200` has a topological bit-18 `dCh19` obstruction, proves `s = 9` SFS shift is impossible, and proves `0x80000000` is the **unique** nonzero carry-free sign-symmetric constant.
5. **Universal `dE[14] = 0` Mod-16 & `dA[13]` Mod-64 Obstructions ([`Sha256R39ExactZeroMCZ2BitLaws.lean`](proofs/Sha256R39ExactZeroMCZ2BitLaws.lean), [`Sha256R39SparseK31Laws.lean`](proofs/Sha256R39SparseK31Laws.lean), [`Wild14_E6W_ZeroWordLaws.lean`](proofs/Wild14_E6W_ZeroWordLaws.lean)):** Proves `dE[14] = 0` is mathematically impossible on `S2b_RK`, `S3_RK`, `C1_RK`, and `Y0 = 0x01084801` when `A[16..15], E[16..15]` agree on bits `0..5` (forcing `dE[14] % 16 ∈ {6..10}`); proves `dA[13] % 64 ∈ {9, 25, 41, 57}` on `Z2BIT` `0x0107b801`; proves `ALL12K` forces `dA[14] & 0x3f = 0` and `ALL12K + zE14` forces `(S1(E17R) - S1(E17L)) % 64 ∈ {23, 25, 39, 41}`.
6. **Algebraic DoF Trap Refutations ([`DofAlgebraRefutations.lean`](proofs/DofAlgebraRefutations.lean)):** Proves `b = 29` `q_delta 12` has nonzero RHS `0x40000000` (copying `b = 31`'s zero-RHS line falsely prunes 100% of `b = 29` solutions!), proves `b = 30` `lock_step = 13` forces `dE14 = 0` identically, and proves exact mod-32/64 `dA14` waist forcing.
7. **Coupled-`y` `s20` Decoupling False-Positive Trap:** Decoupling `y` bits whenever `yfree > 13` creates a ~41–57% false-positive rate (Lamb Round-43 audit); always run exact coupled `y` checks.

### B. Exact Bijective Eliminations & Solver Speedups That Help Every R=39 Search
1. **Step-8 + Step-9 Bijective Elimination (`S89ELIM`, [`Wild13_Step89_BijectiveElim.lean`](proofs/Wild13_Step89_BijectiveElim.lean) & [`Wild11_Step89_B31_Cone.lean`](proofs/Wild11_Step89_B31_Cone.lean)):** Eliminates `A[4..5], E[4..5], W[8..9]` bijectively with zero solution loss via the exact 8-bit Step-9 `(dE9, dA9)` cone (`<= 256` modular pairs), plus Step-10 `W[10]/E[6]` anti-borrow elimination and Step-12 `A8 + E8` MSB cancellation.
2. **6-Word + Step-18 Bijective Elimination (`E6W`, [`Wild14_E6W_ZeroWordLaws.lean`](proofs/Wild14_E6W_ZeroWordLaws.lean) & [`Wild3_Core31Path.lean`](proofs/Wild3_Core31Path.lean)):** Eliminates `W[10,11,13,14,15,18]` and `(A18, E18)` bijectively via the exact `EW18_diff` / `AE18_diff` equations.
3. **32,768x Free GF(2) Schedule Coupling (`free32k`, [`Wild15_E6W4_UnboundLaws.lean`](proofs/Wild15_E6W4_UnboundLaws.lean) & [`Wild6_AffineScheduleElim.lean`](proofs/Wild6_AffineScheduleElim.lean)):** Replaces fixed `(dW9, dW11, dW12)` locks with exact 3-literal GF(2) parity equations across all `8` signs of `dW[9]`, `8` signs of `dW[12]`, and `512` signs of `dW[11]` simultaneously (`2^{26} + 2^{20}` exact 2-cube partition on `W[9]/W[16]`).
4. **Multi-Claw Neutral Automorphisms & Nuclear Triple-Identity ([`Wild2_MultiClawNeutral.lean`](proofs/Wild2_MultiClawNeutral.lean)):** Proves zero curvature for `literal_common_xor` (vs nonzero curvature for `fixed_initial_xor`), exact 14-bit `Steps 22..25` collapse, Row-26 4-fiber rank, and all-width `maj/ch` decoupling.
5. **Wave-12 `QS` + Compact Q4BP + `RAM-Keep` Solver Recipe (published in [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)):**
   - Constant-folded column-canceling Quotient-4BP (`tools/compact_q4bp_cnf.py`, `-3.2k` vars / `-16.9k` clauses),
   - Native message-schedule `c q_s0`/`c q_s1` GF(2) systems + `w-elim` `q_deltas` (`tools/add_wave12_qs_annotations.py`, `+3.0x` `w-elim` implications/bt, `+2.2x` conflicts/bt),
   - `shaman` presets `wave12-ram-keep8` (`--gauss --set congruence=1 --carry-knife=5 --set stabilizeonly=1 --set rephase=0 --diff-phase --keep=8`, **`0.95s` median SAT** on `b=31 E18Z`, `~35 MB` RSS) and `wave12-shared-ram10`, plus GPU VRAM DPLL S21 + H-Flip (`gpu/gpu_pure12k_vram_dpll_s21.cu`).

---

## 4. Open research plan and projected costs

The figures in this section are projections. The cost target concerns a 39-round experiment with a prescribed initial value. A semi-free-start witness, a conditional probability and a solver timeout each answer different questions. An end-to-end claim needs the same configuration to support the initial-value condition, cost, success probability, memory use and advice size.

### Track 1 — Collapse Online Overhead (`+12.4b -> +6.5b..+8.5b`) So Abundant `S = 24..28` Cores Go Sub-$2^{80}$
- **Why this is the highest-probability path:** In `S = 24..28`, `~376,000` masks exist and `E_shell` jumps to `2^{-2.1} .. 2^{-0.02}` (abundant real cores exist, especially with `Z0 + Z1 = 0xF1002000`, all 16 `-dS1(Y0)` `dE16` offsets, and unlocked `E15` carries).
- **Concrete engineering levers:**
  1. Stack **Double-Claw `v6.2`** (`423.85B g/SW`, `-0.276b` vs `v6.1` already verified bit-exact) with **multi-`W[17]` (`|S17*| = 32..128`) harvesting** (`-3` to `-5` bits of amortized front-end overhead per survivor!).
  2. Prototype **active Step-18 neutral-bit steering** exploiting `P1-D1` (`W18(a3) = C18 + s0(a3 + c3) - a3`) and `P1-D8` (`cv4..7` independence of `e0..e7, W4..W11`, already Lean-proved in `Wild10`) to shave `3–6` bits directly off `R18`'s `-15.0` passive filter.
  - Together, a `2^{-71..72}` tail in `S = 24..28` + `7–8b` overhead lands at **`78.0g–79.5g`** without needing a `1-in-69,000` unicorn core.

### Track 2 — Multi-Node SAT / GPU-DPLL Assault on Non-`s = 8` Ultra-Low-Tail Families
Targets whose tail starts at **`2^{-54.4}` to `2^{-62.8}`** (giving `15–25` bits of headroom below `2^{80}` even with *current* Double-Claw overhead!):
1. **`K_31-Z2BIT` (`V1_RK = 2^{-54.37}`, `S3_RK = 2^{-57.18}`, `C1_RK = 2^{-60.37}`) + `free_dw12` 8-branch / `Z_TWIN = 0x01fe0000`:** Open core-coupling search with `free_A1011` and `dE[14] != 0` unlocked where required by our mod-16 obstruction theorem.
2. **`K_31-CH18-V5` (`2^{-62.77}` tail):** Open Step 8..17 core search targeting the 3-bit `Ch_18` / rank-10 `R18` boundary (`Sha256R39Ch18V5Breakthrough.lean`).
3. **`b = 31` H-Flip (`dA16 = 0x79fe0000`) & `b = 29 +H29` (`dA18 = -2^{29}`):** Emit compact `~13.7k`-var CNFs via [`build_r39_hflip_and_b29_q4bp.py`](build_r39_hflip_and_b29_q4bp.py) and solve with Wave-12 `QS` (`c q_s0`/`c q_s1` + `w-elim` `q_deltas`) + `shaman --gauss --set congruence=1 --carry-knife=5 --keep=8` (1T) / `--share=10` (multi-thread), plus GPU DPLL on `specs/*.spec`.
4. **Carry-nonlinear 2-block & non-canonical `q = 28..30` schedules** (outside `b = 31, s = 8` entirely, aligned with Lamb's Round-43 pivot).

### Track 3 — Upgrade `S = 24..28` (`Z0 + Z1`, 16 NAF `dE16`, Free `E15` Carries) with Wave-12 `QS`
- Combine Lamb's exact `Z1 = 0xF1002000` + 16 `-dS1(Y0)` `dE16` + `E15` carry-lift + `altA15_0c` Step-18 rules with our `0.95s`-median Wave-12 `QS` (`c q_s0`/`c q_s1` + `7` `w-elim` `q_deltas` + `--gauss --set congruence=1 --keep=8`) encoding to rapidly harvest high-`|S17*|` cores (`|S17*| >= 32..128`) for Track 1.

### Track 4 — Open Benchmarking & Shared Artifact Verification
- From the repository root, run `python3 verify_lean.py` with the toolchain in `lean-toolchain`. The verifier checks all 51 modules (1,602 public theorems) and matches each public theorem to its axiom report. `python3 verify_lean.py --inventory-only` compares source declarations and audit commands without invoking Lean.
- Regenerate bridged Wave-14 `CH18-V5 elim6w` (`noT26`) and Track-1B (`S = 24..28`) Quotient-4BP CNFs (with all 3 cross-4-round `c q_delta 7` bridges `9<->13 / 10<->14 / 11<->15` and `lift_dc_pruned.py` `.meta.json`) plus non-H-Flip GPU-DPLL `--s21` specs (~3s CPU):
  ```bash
  python3 -B sha256/r39_b31_k31_naf5/build_r39_ch18v5_and_w14_q4bp.py emit ./wave14_cnfs --specs
  ```
- Regenerate compact H-Flip and `b = 29 +H29` Quotient-4BP CNFs (~5s CPU):
  ```bash
  python3 -B sha256/r39_b31_k31_naf5/build_r39_hflip_and_b29_q4bp.py emit ./sub80_cnfs
  ```
- Pull requests, exact `E_shell` / `|S17*|` tables, `Z1` / `altA15_0c` rules, or SAT/GPU core hits on any Track 1–3 target are warmly welcomed! Special thanks and co-credit to **Dariia Porechna (`@dariolina`)** for `hash-trail-atlas` PRs `#1–#3`, the `K_31-NAF5` exact rational-tail framework, `free_A1011`, `modW12`, `F(XM)` LNS, and Carry-DFA tooling.
