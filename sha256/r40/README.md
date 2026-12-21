# 40-Round SHA-256 (`r40-003`) Atlas, Quotient-11R Formulation, Witnesses & Lean 4 Proofs

> **Honest Status:** We have **not** found a full 40-step SHA-256 semi-free-start (SFS) collision yet (the published record remains 39-step SHA-256 SFS by Li–Liu–Wang, EUROCRYPT 2024). Everything below is open-sourced so other researchers can inspect, verify, reuse, or push past the exact remaining 11-round head bottleneck.

---

## What Is Solved vs. Where the Wall Sits

### 1. Sparse 40-Round Support `r40-003` (`k = 13` / `k = 28`)
- **11-word active message-schedule support:** `W[9, 10, 11, 12, 13, 14, 17, 18, 19, 25, 28]`
  - **9-step quiet head:** `ΔW[0..8] = 0`
  - **2-step interior gap:** `ΔW[15..16] = 0`
  - **5-step carrier window:** `ΔW[20..24] = 0`
  - **11-step quiet tail:** `ΔW[29..39] = 0`
- **Concrete verified 40-round schedule champions ([`schedules/`](schedules/)):**
  - **11-word `r40-003` (`{9..14, 17..19, 25, 28}`, `qf=9, qt=11`, 96-bit tail gauge `(W[20], W[22], W[24])`):**
    - [`r40_003_W503.json`](schedules/r40_003_W503.json) — `tot_xor = 76`, `hw_xor(W[9..14]) = 59`, `tail_xor = 3`, `dW[19] = +2³` (`u3`), `dW[28] = -2³` (`n3`).
    - [`r40_003_W506.json`](schedules/r40_003_W506.json) — `tot_xor = 90`, `hw_xor(W[9..14]) = 75`, ultra-sparse `W[17], W[18]` (wt 4), `dW[19] = -2⁵` (`n5`), `dW[28] = +2⁵` (`u5`).
    - [`r40_003_k29_f40.json`](schedules/r40_003_k29_f40.json) — **exact single-bit front-weight minimum at `k = 29`**: **`hw_xor(W[9..14]) = 40`** (`[12, 8, 7, 4, 6, 3]`, `<= 39` UNSAT), `tot_xor = 84`, `dW[19] = -2²⁹`, `dW[28] = +2²⁹`, with `10–11` zero-diff LSBs on `W[11], W[14], W[18]`.
  - **10-word `S10` (`{9, 10, 12, 14, 17, 19, 25, 26, 27, 28}`, `qf=9, qt=11`, 192-bit 6-word free common gauge `W[11, 13, 15, 16, 18, 22]`):**
    - [`s10_f26_hw2.json`](schedules/s10_f26_hw2.json) — **`hw_xor(W[9..14]) = 26`** (`[6, 8, 0, 3, 0, 9]`, `front6_naf = 14`, `tail_naf = 17`, `tot_naf = 36`, `tot_xor = 85`, `dW[19] = -(2⁸ - 2¹) = 0xffffff02`); `W[11] = W[13] = 0` with `12–14` zero-diff LSBs on `W[12], W[14]` solves truncated `r = 9..15, zA=(12, 13, 14)` in `0.69 s`.
    - [`s10_totn28_k11.json`](schedules/s10_totn28_k11.json) — **signed-NAF record**: **`tot_naf = 28, tail_naf = 11, front6_naf = 14`**, single-impulse carrier `dW[19] = +2¹¹`, `dW[28] = -2¹¹`, `3–11` zero-diff LSBs across all 4 tail words `W[25..28]` and `10–32` zero-diff LSBs across `W[15..19]`; solves truncated `r = 9..15, zA=(10, 11)` in `0.23 s`.
- Plus **9** GPU-mined `R = 40` global schedule champions in [`../global_schedule_atlas/champions/`](../global_schedule_atlas/champions/) (`R40_*.json`).

### 2. Rounds `20..39` Are Completely Solved (`0.06 s` in C for SFS)
- **Exact `W[20..24] ↔ W[0..8]` Common-Prefix Bijection + 96-Bit Free Gauge `(W[20], W[22], W[24])`:**
  - Holding any valid `r40-003` active core `W[9..19]` fixed and choosing arbitrary common carrier words `W[20..24]` uniquely determines common `W[8], W[7], ..., W[0]` (`W_L[0..8] == W_R[0..8]`) via backward message expansion, leaving `W[9..19]` and compression steps `9..19` **100% invariant**.
  - On the full 40-round `r40-003` schedule, 3 common words `(W[20], W[22], W[24])` remain a completely free **96-bit gauge** (solving `W[23]` via `σ₁⁻¹` and `W[21]` via `W[28]`).
- **Measured exact tail complexity:** `|q_tail| = 43.58` bits (`k = 28`, 2,031 hits / 25.17M exact-sampler draws) and `45.04` bits (`k = 13`, 772 hits / 25.17M).
- **Standalone 0.06-second SFS Finisher ([`quotient_11r/sfs_finish_40r.py`](quotient_11r/sfs_finish_40r.py)):** Given *any* concrete 20-round SFS head reaching a valid step-19 `pinA19` carrier entry on `r40-003`, the embedded C 3-carry automaton sampler solves rounds `20..39` in ~`0.06 s` on 1 CPU core, back-solves common `W[8..0]`, rewinds `S_8` to a shared chaining value `IV'`, and verifies `SHA256_40(IV', M_L) == SHA256_40(IV', M_R)` in pure Python.

### 3. Exact Quotient-11R (`r40-003`) & Single-Stage 40R (`r40-003` + `S10`) Native 4BP Encodings
- **`r40-003` Quotient-11R ([`quotient_11r/build_r40_003_quotient.py`](quotient_11r/build_r40_003_quotient.py)):** Supports arbitrary `carrier_k in 0..31`, explicit `carrier_sign in {-1, +1}`, optional Sinz front-weight cap `max_front_wt`, `W[20] = g20` elimination at `end_step = 20`, native Round-25 `lock_ew25=True` closure (linking `A[17..20]` through `E[21..24]` with multi-bit carries across `k..31` directly into `W[25]`), and `lift` with exact `h30` `W[28]` fiber solving. Eliminating `T1[t]` and unifying zero-difference spine words shrinks the `Steps 9..20` core to `~21k` vars / `~125k` clauses while emitting native `c quotient_model 1` / `c q_*` directives directly consumable by **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**.
- **`r40-003` Single-Stage Fixed-Core 40R ([`quotient_11r/build_r40_003_full40r.py`](quotient_11r/build_r40_003_full40r.py)):** Projects out pure-free `W[15, 16, 20, 22]`, fixes `W[23] = σ₁⁻¹(c23)`, couples `W[24] → W[26] → W[21]` across Rounds `20..28`, and supports both open `ΔE[21..24]` and the `Z1819` bypass-tail preset (`A[18]=A[19]=0`, `E[22]=E[23]=0`, `A[20][0..k-1]=0`, `A[21..28]=E[25..28]=0` — solving concrete Rounds `19..28` with full 40-round gauge in `0.97 s` on `r40_003_k29_f40.json` without triggering the Section 6 `ΔW[25]` obstruction).
- **`S10` Single-Stage End-to-End 40-Round SFS ([`quotient_11r/build_s10_40r.py`](quotient_11r/build_s10_40r.py)):** On any fixed 10-word `S10` schedule core (`s10_f26_hw2.json` or `s10_totn28_k11.json`), projects out pure-free `W[15], W[16], W[22]`, links `W[11, 13, 18, 20, 21, 23, 24]` via 4 single-lane relations (`0` two-lane schedule clauses, `+192`-bit single-core surplus), and collapses the Round `25..28` tail collision to value-pinned common `E[25], E[26]` + Round-27 diff closure + `dE[24] = dA[20] = -dW[28]` (`~25.5k` vars / `~149k` clauses). Any SAT model lifts directly via `build_s10_40r.py lift` to a verified 40-round SHA-256 SFS collision without a separate Stage-2 finisher.

Generate the `r40-003` or `S10` native 4BP CNFs and run with `shaman`:

```bash
python3 sha256/r40/quotient_11r/build_r40_003_quotient.py selftest
python3 sha256/r40/quotient_11r/build_r40_003_quotient.py emit ./q4bp_out

python3 sha256/r40/quotient_11r/build_s10_40r.py selftest
python3 sha256/r40/quotient_11r/build_s10_40r.py emit sha256/r40/schedules/s10_f26_hw2.json ./s10_out

# Solve with 0xplemonade/shaman:
shaman ./q4bp_out/bench_10R_A10E14_3bit_freeW_q4bp.cnf \
  --w-elim --elim-e2 --dual-e2 --comp7 --ew-adder --model
```

### 4. Independently Verified Partial-Window Concrete Witnesses ([`partial_witnesses/`](partial_witnesses/))

Every witness below is verified bit-exact from scratch against FIPS-180-4 by `verify_atlas.py`:

| File | Window | Schedule Support | Highlight |
|---|---|---|---|
| `full40r_6R_W83.json` | Steps `9..14` (`6R`) | Full 40R (`wt=83`) | Equal `S_9`, `A[13..14]=0, E[14]=0` |
| `full40r_7R_W83.json` | Steps `9..15` (`7R`) | Full 40R (`wt=83`) | Equal `S_9`, `A[11,12,14,15]=0, E[12,15]=0` |
| `full40r_8R_W69.json` | Steps `9..16` (`8R`) | Full 40R (`wt=69`) | Equal `S_9`, `A[11..16]=0, E[15..16]=0` |
| `full40r_8R_W83.json` | Steps `9..16` (`8R`) | Full 40R (`wt=83`) | Equal `S_9`, `A[11,12,14..16]=0, E[16]=0` |
| `full40r_9R_W69.json` | Steps `9..17` (`9R`) | Full 40R (`wt=69`) | Equal `S_9`, **7 zero `A` (`11..17`) + 3 zero `E` (`15..17`)** |
| `full40r_9R_W83_{a,fr0,fr2}.json` | Steps `9..17` (`9R`) | Full 40R (`wt=83`) | Equal `S_9`, **7 zero `A` (`11..17`) + 3 zero `E` (`15..17`)** (3 distinct witnesses) |
| `s037a_10R_19step_sfs_witness_{1,2}.json` | Steps `9..18` (`10R`) | 19-step `r40-003` prefix `[9..14,17,18]` | **Full 256-bit 19-step SFS collision** (`A[11..18]=0, E[15..18]=0`, `ΔA[10] = -ΔW[18] = +1`; spec in [`specs/S037a_A10u_10R_spec.json`](specs/S037a_A10u_10R_spec.json)) |

### 5. Verified Structural Findings & Exact Remaining Bottleneck
- **Head density floor:** `r40-003` schedules have `min headW >= 91` active bits across `W[9..19]` (vs. `~20` bits in R39 `id=351`). The sparser cousin `r40-001` (`tailW <= 5`) proved **UNSAT** in `8.4 s`.
- **Universal 3-bit 10-round obstruction (machine-checked in Lean 4 + verified in Z3 & CaDiCaL):** In *any* 10-round SHA-2 collision `S_0 → S_10` with `ΔA[2..9] = 0` and `ΔE[6..9] = 0`, `ΔW[8]_0 = 0` and `ΔW[9]_0 = 0` strictly force `ΔW[0]_0 = 0` (even when upper bits of `W[8], W[9]` are active!). Thus `W[0]_0 = 'x'` with `W[8]_0 = W[9]_0 = '-'` is **impossible for every word width `w ≥ 1`**.
- **Exact remaining bottleneck:** Constructing a **value-consistent signed differential characteristic** across the dense 11-round `Steps 9..19` head on `r40-003`. While `10R` (`S037a`) solves in seconds–minutes, unguided monolithic 11-round CDCL/Quotient-4BP runs remain `UNKNOWN` at multi-core scale. Incremental bit-by-bit propagation-guided characteristic search (Mendel / Dobraunig–Eichlseder–Mendel / Li–Liu–Wang style) on `Steps 9..19` coupled to `build_r40_003_quotient.py` + `sfs_finish_40r.py` is the cleanest next path forward.

### 6. Pure-Kernel Lean 4 Formal Proofs ([`proofs/Sha256R40QuotientAndObstructions.lean`](proofs/Sha256R40QuotientAndObstructions.lean))

Compiled directly by the Lean 4 kernel with **0 `sorry`, 0 `bv_decide`, 0 `native_decide`** (**22 checked theorems**, also mirrored in [`0xplemonade/hash-collision-frontier`](https://github.com/0xplemonade/hash-collision-frontier) and [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)):

1. **`sha256_s1_inv_left`, `sha256_s1_inv_right`, `sha256_s1_bijective`**: Exact bijectivity of FIPS-180-4 `σ₁ : BitVec 32 → BitVec 32` over all `2³²` inputs via its explicit 32-column `GF(2)` inverse.
2. **`wStep_wBack_right`, `wStep_wBack_left`, `r40_003_quotient_gauge_lift_40r`**: Complete 40-round `r40-003` Quotient & **96-bit gauge `(W[20], W[22], W[24])` bijection theorem**, proving that any valid 11-word core + arbitrary 96-bit gauge lifts to a full 40-round FIPS-180-4 message-schedule pair matching on all 29 inactive words.
3. **`r40_003_stride9_and_q_eliminators`**: All-width proof of the 4 eliminated stride-9 (`'z'`) and 3-step (`'q'`) modular-difference schedule identities used by `shaman --w-elim`.
4. **`trace_ae_elim`, `sha2_elim_e2_identity`, `sha2_dual_e2_identity`**: All-width soundness proof of `shaman --elim-e2` (`'2'`) and `--dual-e2` (`'D'`) 2-step coupled propagators.
5. **`zero_a_window_forces_zero_e`, `s037a_collapse_laws`**: All-width proof of `S037a`'s automatic `ΔE[15..18] = 0` collapse, `ΔA[10] = ΔE[14] = -ΔW[18]`, and `ΔE[12] + ΔCh[16] = 0`.
6. **`ten_round_exact_cancellation_laws`, `ten_round_3bit_lsb_obstruction`**: All-width proof of `ΔA[1] = ΔE[5] = -ΔW[9]`, `ΔW[9] = 0 ⇒ ΔW[0] + ΔW[8] = 0`, and the universal 3-bit 10-round LSB impossibility (`W[8]_0 = W[9]_0 = '-' ⇒ W[0]_0 = '-'`).
7. **`exact_r1_step18_a14_bit_obstruction`, `exact_r1_step18_refutes_zero_a14`**: Proof for all `27 ≤ k < 32` that rotated `exactR1` forces bit `k - 27` of `A[14]` to flip across lanes, refuting `A_L[14] = A_R[14]`.
8. **`exact_r1_round25_dw25_lowbits_zero`, `exact_r1_k29_refutes_f40`**: Proof for all `26 ≤ k < 32` that ANY zero-`A[21..24]` carrier tail (`A[18..20]` equal on `< k`, `A[17]` & `E[25]` equal on `< k - 25`, with ZERO assumptions on `E[21..24]` or carries in `k..31`) forces `ΔW[25] ≡ 0 (mod 2^(k-25))`, refuting `r40_003_k29_f40` (`ΔW[25] = 0x1c1aec65`) under `exactR1(29)`.
9. **`s10_quotient_gauge_lift_40r`, `s10_gauge_fiber_uniqueness`**: Complete 40-round **192-bit 6-word gauge `(W[11], W[13], W[15], W[16], W[18], W[22])` bijection & uniqueness theorem** for the 10-word `S10` family (`{9, 10, 12, 14, 17, 19, 25, 26, 27, 28}`), proving an exact 1-to-1 correspondence between each fixed `S10` core's 40-round fiber and `(BitVec 32)⁶`.
10. **`s10_carrier_doubling_and_eliminators`, `z1819_tail_collapse_laws`**: All-width proof of `S10`'s exact carrier-doubling law (`ΔW[19] + 2·ΔW[10] = 0`) and schedule eliminators (`ΔW[9] + Δs0(W[10]) + Δs0(W[17]) = 0`, `Δs1(W[19]) = Δs1(W[28])`), plus the 7-part `Z1819` bypass-tail collapse theorem (`ΔA[20] = ΔE[24] = -ΔW[28]`, automatic `E[22]=E[23]=0` under carrier-bit `Maj` alignment, and exact Round `25..27` `Ch` closures).

### 7. Additional Pure-Kernel `40R–46R` SFS Proof Modules in `proofs/`

Alongside `Sha256R40QuotientAndObstructions.lean` (`22` theorems), `sha256/r40/proofs/` hosts `9` additional standalone zero-import pure-kernel Lean 4 modules (`10` modules / `306` theorems total in `sha256/r40/proofs/`):
- `Wild4_R40_K29_Z1819.lean` (`86`), `Sha256R40Z1619AndFreeW12Laws.lean` (`10`), `Wild5_ClassZ_S7_R40.lean` (`22`), `Wild8_W16DichotomyAndBlock2Bijection.lean` (`15`), `Sha256Sfs43DecoupledXeClassificationProofs.lean` (`31`), `Sha256Sfs43ChBifAndDeBurstingProofs.lean` (`38`), `Sha256TwoBlockDiffFeedforwardR40Proofs.lean` (`16`), and `Sha256Sfs43ApplesToApplesAuditProofs.lean` (`17`, apples-to-apples formal audit of `43R_H190_103f0008` vs. verified `rot25+` core-0 SFS accounting).
- **`Sha256Fuse43To46SfsResonanceAndDofProofs.lean` (`49` theorems, zero imports):** `43R–46R` SFS formalization covering (1) explicit 32×32 `GF(2)` inverses & bijectivity of `σ₀`/`σ₁` and the universal `14`-round quiet-tail ceiling (`single_kick_qt15_impossible`, `qt16_unconditionally_impossible`, `qt15_destroys_quiet_middle`, `double_kick_km1_qt15_impossible`), (2) the collision-complete DoF law `NET_DoF(p, K) = 9 - p` words (`41R:+5 .. 46R:0 .. 47R:-1`, `p = 5 ⇒ +128b`), (3) exact FIPS-180-4 `σ₁(0x80000000) = 0x00205000` (bits `{12, 14, 21}`, correcting earlier informal `0x00202002` notes) and exact 8-image uniformity (`2^29` inputs each via explicit `BitVec 29` bijection), (4) `m = (b + 14) mod 32` `σ₀²` resonance and all `8` `sum_NAF = 9` schedules, (5) universal `H121` last-5-round rigidity, and (6) concrete `43R–44R` `--with-s1b` base-core & soliton witnesses. Attributed to **Jeremy Benisek (CyberAxe `@Jbenisek`, `Jbenisek/sha256-42r-sfs-collision`)**, **Dariia Porechna (`@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)**, **Lamb (`@lamb356`)**, **AIMind**, **Li–Liu–Wang** (EUROCRYPT 2024), and **Mendel–Nad–Schläffer** (EUROCRYPT 2013).
