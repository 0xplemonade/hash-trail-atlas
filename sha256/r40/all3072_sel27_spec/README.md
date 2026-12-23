# SHA-256 40-Round (`20/20`) `ALL_3072` + `FREE_D8_D9_D10` + `sel27` `K=512` + 4-`d6` Spec

This directory publishes the exact machine-readable specification, hub/fiber tables, algebraic invariants, and zero-`assert` standalone verifier for our **40-round standard-IV SHA-256 `20/20` (`dW[18..37] == 0`) `ALL_3072` + `FREE_D8_D9_D10` + `sel27` `K=512` + 4-`d6` Grand Unification** search space (`12.223B` total `|S_12|` mass / `378.02T` `|S_12|×|S_25|` product mass at `g <= 126.3715 g` across all `512 × 3,072 × 4` realized points, `K[16] = 0xe49b69c1`).

> **Ready-to-run `.cnf.gz` + `.cnf.json` downloads (with `SHA256SUMS.txt`):** [`r40-all3072-cnfs-v1` GitHub Release](https://github.com/0xplemonade/hash-trail-atlas/releases/tag/r40-all3072-cnfs-v1) (`ALL4_D6_ULTRA_OMEGA` `12.22B` `K=512`, `champ5_h566_HYPER_OMEGA` `6.11B` `K=256`, and `h615_superfiber_239M` `K=256`).

## Quick File Map

| File | Purpose |
|---|---|
| `r40_all3072_sel27_4d6_spec.json` | Complete machine-readable spec: `4` `d6`/`d15` polarities, exact `partner_xor`, `8` `F_4`-valid `D12S` outputs, exact `ALL_3072` 49-clause boolean predicate, `w16L` affine equations, `128` hubs, and `512` `t=27` super-fibers (`g_honest` range `[123.6248, 126.3715]`). |
| `verify_r40_universal.py` | Standalone zero-`assert` (`python3 -O`-safe) unmodified 40-round FIPS-180-4 verifier supporting Modes A/B/C, `ALL_3072`, 2-`d6`/4-`d6` `(b_31, b_low)` bijection, all-8 `D12S` (`all8_d12s_free`), arbitrary `K=128/256/512+`, and exact GF(2) carry-path DP billing of realized `F_6`, `S_15(t=30)`, `S_25`, and `g_honest`. |
| `fips_verify_r40.py` | Unmodified FIPS-180-4 40-round compression, message expansion, and rewind sibling verifier (SHA-256 verified by `verify_r40_universal.py`). |
| `../proofs/Sha256R40F4Cardinality.lean` | Cold-verified Lean `4.35.0` proof (`|F_4| = 2^29` across all 8 `D12S` outputs, 15 theorems). |
| `../proofs/Sha256R40S8Bijection.lean` | Cold-verified Lean `4.35.0` proof (8-round `S_8`-steering two-sided inverse + schedule cancellations `t=18, 21, 27`, 14 theorems). |
| `../proofs/Sha256R40CollapseAnatomy.lean` | Cold-verified Lean `4.35.0` proof (`S_14` 3-D affine plane, `ALL_3072` `TU_14` carry invariants on both rails, 128-hub 7-D affine binary primes, 13 theorems). |

---

## Core Algebraic Specification

### 1. Schedule & Differential Target (`20/20`)
- **Unmodified FIPS-180-4 constants:** `K[16] = 0xe49b69c1`, `K[12] = 0x72be5d74`.
- **Target schedule closure:** `dW[t] = (W_R[t] - W_L[t]) mod 2^32 == 0` for all `t ∈ {18..37}` (excluding `t = 25` where `dW[25] = -dW[16]`), with `dW[4] = 0x80000000`, `dW[13] = 0x80000000`, `dW[15] = (-dW[6]) mod 2^32`, and `dW[12] ∈ F4_VALID_D12_SET`:
  ```
  D12S = {0x0effe000, 0x0f002000, 0x10ffe000, 0x11002000,
          0xeeffe000, 0xef002000, 0xf0ffe000, 0xf1002000}
  ```
- **Exact `t=28` coupling (critical for GPU cascades!):**
  Every candidate root `w13L` closes `t=28` (`ds0(w13L; 0x80000000) + dW[12] ≡ 0 (mod 2^32)`) for **at most 1 of the 8 `D12S` values** (`7/8` rejected). Any GPU cascade iterating all 8 `D12S` values MUST enforce `t=28` closure *before* peeling round 13, otherwise `7/8` of emitted `W12 ∩ S12` hits are uncompletable!

### 2. Four-Way `d6` Unification (`W[16][16]` & `W[16][0] ^ W[16][4]`)
Let `b_31 = W[16]^L[16]` and `b_low = W[16]^L[0] ^ W[16]^L[4]`. Across all `128` hubs (`4` families × `32` base hubs, `partner_xor_w16L = 0x00610013`, `partner_xor_d11 = 0x07fff0c0`, `d11 & 0xfff ∈ {0x81f, 0x85f, 0x89f, 0x8df}`):

| `(b_31, b_low)` | `d6 = dW[6]` | `d15 = dW[15]` | Nominal `F_6` | `ALL_3072` `F_6` Range |
|---|---|---|---:|---:|
| `(0, 0)` | `0x3fe63000` | `0xc019d000` | `23,040` | `16,384 – 25,344` |
| `(0, 1)` | `0x3fe5d000` | `0xc01a3000` | `24,704` | `16,384 – 24,704` |
| `(1, 0)` | `0xbfe63000` | `0x4019d000` | `25,344` | `16,384 – 25,344` |
| `(1, 1)` | `0xbfe5d000` | `0x401a3000` | `23,040` | `16,384 – 24,704` |

### 3. `ALL_3072` Free `d14` (49 Clauses) & Why `d8, d9, d10` MUST Stay Free
- Across all `65,536` `t=29`-valid `d14` values (`W_L[14] ^ W_R[14] = 0x94857ee6`), **exact `3,072` values** achieve `F_6 >= 16,384` (and `S_15(t=30) >= 16,384`) on all 4 `d6` polarities, capturing `100%` of high-`F_6` weight in just **`9` parity variables and `49` clauses** (`all3072_d14_predicate` in `r40_all3072_sel27_4d6_spec.json`).
- **Do NOT pin `d10` under `ALL_3072`:** Pinning `d10` kills `2,048 / 3,072` `d14` values via `t=17 ∩ t=30` (`sum(S_15)` collapses by `863.88×`, `56,615,504 -> 65,536`) and cuts live `20/20` solver speed by `~67%`. Keep `dW[8], dW[9], dW[10]` completely free (`unpinned_dW = [6, 8, 9, 10, 11, 14, 15]`).

### 4. `sel27` `K=512` Super-Fibers (`12.223B` All-8)
- `r40_all3072_sel27_4d6_spec.json` lists all `128` hubs (`hubs_128`) and all `512` `t=27` fibers (`fibers_t27_512`) achieving:
  - **`sum_s12_all8 = 12,223,021,056` (`12.22B`)**
  - **`sum_prod_all8 = 378,015,337,414,656` (`378.02T`)**
  - **`g_honest ∈ [123.624823, 126.371477]`** (strictly below `126.5 g` even at worst-case `d14 ∈ ALL_3072`!)
  - Reference CNF size: `nv = 25,265`, `nc = 369,389` (`32 × 16` factored `sel27` + `tgt_oh`).

---

## Practical Solver & GPU Notes

- **Recommended `shaman v0.3.1` live multi-core flags** (includes the CaDiCaL 2.1 `randecstable=1` + SplitMix32 `< 2e9` diversification fix):
  ```bash
  shaman <cnf> --probe=2 --probe-set=diff --model --expect=replay \
    --set phase=1 --set stabilizeonly=1 --set rephase=0 --set reluctantint=10000 \
    --set randecstable=1 --set randecinit=400 --set randecint=5000 --set randeclength=10 \
    --seed=<splitmix32_mod_1999999999>
  ```
  - **CRITICAL multi-core seed-clone warning (CaDiCaL 2.1):**
    1. With `--set rephase=0 --set stabilizeonly=1`, CaDiCaL's `randecstable` defaults to `0` (disabling random decisions in stable mode) and `shuffle` only fires inside `rephase()`, so workers on the same CNF with different `--seed` values execute **identical trajectories** unless `--set randecstable=1` is passed!
    2. Never pass sequential seeds (`1, 2, 3, ...`): CaDiCaL's `decide.cpp:87-88` (`Random random(seed); random += stats.decisions;`) shifts state by 1 per decision, causing adjacent odd-start seed pairs `(N, N+1)` to lock-step collide. Always hash worker IDs with SplitMix32 and reduce strictly below CaDiCaL's `2e9` option clamp (`1 + (splitmix32(i) % 1_999_999_999)` — do **not** use `& 0x7FFFFFFF`, which clamps `6.87%` of seeds to `2000000000`!).
    3. Avoid `rephase=1` and `stabilizeonly=0` on hard R=40 runs; mixing ~15% workers at `--set reluctantint=1024` adds useful restart diversity.
- **GPU PRNG warning:** Always use a full-avalanche 64-bit mixer (`splitmix64(base_seed + idx)`) with odd well-mixed 64-bit seeds (e.g. `0x9e3779b97f4a7c15`). Low-popcount trailing-zero seeds (e.g. `0x...00000`) under simple XOR thread mixing silently create `5×–14×` duplicate sampling!
- **Verification CLI (`python3` and `python3 -O`):**
  ```bash
  python3 verify_r40_universal.py --sat <raw_shaman_stdout> --sidecar <cnf.json>
  ```
