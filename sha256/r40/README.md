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
  - [`r40_003_W503.json`](schedules/r40_003_W503.json) — total XOR weight **76**, tail weight **3**, `W[19] = u3` (`0x00000008`), `W[28] = n3` (`0x00000008`).
  - [`r40_003_W506.json`](schedules/r40_003_W506.json) — total XOR weight **90**, ultra-sparse `W[17]` (wt 4) and `W[18]` (wt 4), `W[19] = n5` (`0x00000020`), `W[28] = u5` (`0x00000020`).
- Plus **9** GPU-mined `R = 40` global schedule champions in [`../global_schedule_atlas/champions/`](../global_schedule_atlas/champions/) (`R40_*.json`).

### 2. Rounds `20..39` Are Completely Solved (`0.06 s` in C for SFS)
- **Exact `W[20..24] ↔ W[0..8]` Common-Prefix Bijection + 96-Bit Free Gauge `(W[20], W[22], W[24])`:**
  - Holding any valid `r40-003` active core `W[9..19]` fixed and choosing arbitrary common carrier words `W[20..24]` uniquely determines common `W[8], W[7], ..., W[0]` (`W_L[0..8] == W_R[0..8]`) via backward message expansion, leaving `W[9..19]` and compression steps `9..19` **100% invariant**.
  - On the full 40-round `r40-003` schedule, 3 common words `(W[20], W[22], W[24])` remain a completely free **96-bit gauge** (solving `W[23]` via `σ₁⁻¹` and `W[21]` via `W[28]`).
- **Measured exact tail complexity:** `|q_tail| = 43.58` bits (`k = 28`, 2,031 hits / 25.17M exact-sampler draws) and `45.04` bits (`k = 13`, 772 hits / 25.17M).
- **Standalone 0.06-second SFS Finisher ([`quotient_11r/sfs_finish_40r.py`](quotient_11r/sfs_finish_40r.py)):** Given *any* concrete 20-round SFS head reaching a valid step-19 `pinA19` carrier entry on `r40-003`, the embedded C 3-carry automaton sampler solves rounds `20..39` in ~`0.06 s` on 1 CPU core, back-solves common `W[8..0]`, rewinds `S_8` to a shared chaining value `IV'`, and verifies `SHA256_40(IV', M_L) == SHA256_40(IV', M_R)` in pure Python.

### 3. Exact Quotient-11R Native 4BP Encoding ([`quotient_11r/build_r40_003_quotient.py`](quotient_11r/build_r40_003_quotient.py))
- Eliminating `T1[t]` directly into `(A[t], E[t])`, unifying zero-difference spine words (`A_L == A_R`, `E_L == E_R`), and collapsing `W[0..8, 20..24, 26..39]` into exact modular-difference schedule equations shrinks the 11-round `Steps 9..19` core from **`~41k` vars / `~676k` clauses** (`pairspec`) down to **`~18k` vars / `~110k` clauses** while emitting native `c quotient_model 1` / `c q_*` directives directly consumable by **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**.
- On the 10-round `S037a` benchmark (`bench_10R_A10E14_3bit_freeW_q4bp.cnf`), native Quotient-4BP in `shaman` achieves **`6×–17×` fewer conflicts** (`9,325` conflicts / `1.46 s` vs. `127,947` conflicts in plain Quotient CaDiCaL and `162,946` in legacy `pairspec` `shaman`).

Generate the 4 Quotient-4BP CNFs and run with `shaman`:

```bash
python3 sha256/r40/quotient_11r/build_r40_003_quotient.py selftest
python3 sha256/r40/quotient_11r/build_r40_003_quotient.py emit ./q4bp_out

# Solve the 10R benchmark or 11R targets with 0xplemonade/shaman:
shaman ./q4bp_out/bench_10R_A10E14_3bit_freeW_q4bp.cnf \
  --w-elim --elim-e2 --dual-e2 --comp7 --ew-adder --ww-decide=2 --model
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

Compiled directly by the Lean 4 kernel with **0 `sorry`, 0 `bv_decide`, 0 `native_decide`** (**14 checked theorems**, also mirrored in [`0xplemonade/hash-collision-frontier`](https://github.com/0xplemonade/hash-collision-frontier) and [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)):

1. **`sha256_s1_inv_left`, `sha256_s1_inv_right`, `sha256_s1_bijective`**: Exact bijectivity of FIPS-180-4 `σ₁ : BitVec 32 → BitVec 32` over all `2³²` inputs via its explicit 32-column `GF(2)` inverse.
2. **`wStep_wBack_right`, `wStep_wBack_left`, `r40_003_quotient_gauge_lift_40r`**: Complete 40-round `r40-003` Quotient & **96-bit gauge `(W[20], W[22], W[24])` bijection theorem**, proving that any valid 11-word core + arbitrary 96-bit gauge lifts to a full 40-round FIPS-180-4 message-schedule pair matching on all 29 inactive words.
3. **`r40_003_stride9_and_q_eliminators`**: All-width proof of the 4 eliminated stride-9 (`'z'`) and 3-step (`'q'`) modular-difference schedule identities used by `shaman --w-elim`.
4. **`trace_ae_elim`, `sha2_elim_e2_identity`, `sha2_dual_e2_identity`**: All-width soundness proof of `shaman --elim-e2` (`'2'`) and `--dual-e2` (`'D'`) 2-step coupled propagators.
5. **`zero_a_window_forces_zero_e`, `s037a_collapse_laws`**: All-width proof of `S037a`'s automatic `ΔE[15..18] = 0` collapse, `ΔA[10] = ΔE[14] = -ΔW[18]`, and `ΔE[12] + ΔCh[16] = 0`.
6. **`ten_round_exact_cancellation_laws`, `ten_round_3bit_lsb_obstruction`**: All-width proof of `ΔA[1] = ΔE[5] = -ΔW[9]`, `ΔW[9] = 0 ⇒ ΔW[0] + ΔW[8] = 0`, and the universal 3-bit 10-round LSB impossibility (`W[8]_0 = W[9]_0 = '-' ⇒ W[0]_0 = '-'`).
