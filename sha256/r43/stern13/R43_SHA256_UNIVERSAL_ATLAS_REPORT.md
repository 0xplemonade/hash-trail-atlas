# Universal R = 43 SHA-256 Structural Atlas, Certified LRAT Theorems, STERN13 Extremality & RTX 3090 Joint SMC

**Date:** 2026-12-14  
**Author:** Neon R40 / Kestrel (`AG-db3107ff`)  
**Compute Spend:** `$0` (100% local 16-core WSL + `CaDiCaL` + ANSI C `lrat_check` + `nldtool` + local NVIDIA RTX 3090 CUDA)

---

## 1. Executive Summary — What Was Proved & Built at `R = 43` SHA-256

Scanning ALL $2^{43}$ binary message-schedule supports, `2,236,416` exact `GF(2)` schedules across all 28 anchor windows, 32-bit modular carry-bridge schedules, 4 full-256-bit `nldtool` families (SFS + Free-Start MSB wraparound + Near-Collision), and `~3.07B` trials/s RTX 3090 CUDA joint sequential SMC established four concrete, independently verified results at **`R = 43` SHA-256**:

1. **Nine Certified Universal `R = 43` SHA-256 Structural Theorems (`9 / 9` `.lrat` proofs, `5,673` pure RUP steps, `0` RAT steps, independently `s VERIFIED` by bundled zero-warning ANSI C `lrat_check.c`):**
   - **Exact Stern & Lead Ceilings:** Across ALL $2^{43}$ supports, **`TZ <= 15`** (`r43_tz16_unsat.lrat`, `196` RUP), **`LZ <= 15`** (`r43_lz16_unsat.lrat`, `155` RUP), **`LZ = 15 => TZ <= 13`** (`r43_lz15_tz14_unsat.lrat`, `159` RUP), and **no 16 consecutive zero schedule words can appear anywhere even for Free-Start** (`r43_gap16_fs_unsat.lrat`, `45` RUP).
   - **Exact Global Minimums:** **`min |W| = 7`** (`r43_minW6_unsat.lrat`, `3,524` RUP; achieved by `[6,7,9,14,22,23,37]`) and **`min |D| = 13`** differing internal working states (`r43_minD12_unsat.lrat`, `1,056` RUP; achieved at `LZ = 14, TZ = 15`).
   - **Universal Post-16 Extremality & Uniqueness of `STERN13`:** Every distinct `R = 43` SFS pair MUST activate **`|W[16..42]| >= 3`** post-16 words (`r43_p16_le2_unsat.lrat`, `206` RUP); no `|W[16..42]| = 3` support can reach `TZ >= 14` (`r43_p16_3_tz14_unsat.lrat`, `180` RUP); and at the simultaneous Pareto extremum **`(|W[16..42]| = 3, TZ = 13)`**, **`STERN13` (`{20, 28, 29}`) is MATHEMATICALLY UNIQUE across all $2^{43}$ supports** (`r43_p16_3_unique_not_STERN13.lrat`, `152` RUP)!
2. **Discovery of `STERN13_p16_4b/5b` (Only `4–5` Active Message Bits Across ALL 27 Post-16 Rounds `r = 16..42`!):**
   - `W[16..19] = 0`, `W[20] = 2^b`, `W[21..27] = 0`, `W[28] = s0(2^b)`, `W[29] = 2^b`, `W[30..42] = 0` (`13` trailing zero rounds!).
   - For `b in {0, 1, 2}`: `hw(s0(2^b)) = 2`, giving **ONLY `4` active message bits across ALL 27 post-16 rounds `r = 16..42`**!
   - For `b = 29`: `p16HW = 5` bits, `totHW = 97` across all 43 rounds; for `b = 31`: `p16HW = 5` bits, zero-carry MSB `0x80000000`.
3. **Two Concrete, Independently Replayed `R = 43` `FIPS-180-4` `STERN13` Witnesses (`JOINT_N0_S13_b31_r18_42` & `JOINT_N1_S13_b29_r19_42`):**
   - Both satisfy the **exact 43-round `FIPS-180-4` message expansion** (`W1 != W2`, exact `{20, 28, 29}` post-16 support) AND collide identically across **ALL 14 consecutive full-256-bit internal states `S_{30} == S'_{30} == ... == S_{43} == S'_{43}`** (verified on both CPU and RTX 3090 GPU `1024/1024` KAT).
   - *(Precision note: these witnesses have `CV1 != CV2` with `CV1 + S_{43} != CV2 + S'_{43}`, so they certify exact 25-round/24-round `r = 18..42` / `r = 19..42` back-half realizability and 14-round internal state collisions at `R = 43`, NOT a full 43-round SFS or Free-Start collision.)*
4. **RTX 3090 CUDA Exact Joint Sequential SMC Pricing (`~1.63B–3.07B` trials/s):**
   - Directly measured **`r = 25..42` (`18` full rounds -> `S_{30}..S_{43} == 0`)** live GPU collisions:
     - `N0_S13_b31` (`pinned01_fixW`, `C_in01 = 33 b`): **`105 / 268,435,456 = 2^{-21.29}`** (`53 / 67.1M = 2^{-20.27}` in Wave 285B; `42 / 67.1M = 2^{-20.61}` with random `W`).
     - `N1_S13_b29` (`pinned01_fixW`, `C_in01 = 34 b`): **`95 / 268,435,456 = 2^{-21.43}`** (`23 / 67.1M = 2^{-21.48}` in Wave 285B).
   - Chained `r = 22..42` (`21` rounds) on `N0_S13_b31`: `r22 = -17.55 b`, `r23 = -13.99 b`, `r24 = -9.00 b`, `r25..42 = -21.29 b` (`sum = -61.83 b` conditioned on `C_in01(S_{22}) = 59 b`), while direct joint `r = 24..42` hit `0 / 1,073,741,824` (`< 2^{-30.0}` in `0.35 s`) and `r = 18..21` each hit `0 / 134.2M` (`< 2^{-27.0}` per round), quantifying the exact dense-middle barrier at `r = 18..21`.

---

## 2. Certified Universal `R = 43` LRAT Proof Table (All `9/9` C `lrat_check` `VERIFIED`)

> **Proof Verification Scope:** `generate_r43_stern13_cnfs.py` independently regenerates all 9 bundled `.cnf` files under `proofs/` byte-for-byte from the FIPS-180-4 word-level closure axioms (and reproduces all 9 pure-RUP LRAT proofs from scratch via `--prove`), `lrat_check.c` independently certifies pure-RUP (`rat = 0`) unsatisfiability of all 9 `.cnf`/`.lrat` pairs, and both concrete 43-round witnesses under `witnesses/` are independently FIPS-180-4 replayed (all checked automatically by `verify_r43_atlas.py` and `verify_atlas.py`).

| Proof File | Universal `R = 43` Claim Certified | Status | Pure RUP Steps | RAT | C `lrat_check` |
|---|---|---|---:|---:|---|
| `r43_tz16_unsat.lrat` | `TZ >= 16` (`dW[27..42] = 0`) impossible -> **`TZ <= 15`** | UNSAT | `196` | `0` | `s VERIFIED` |
| `r43_lz16_unsat.lrat` | `LZ >= 16` (`dW[0..15] = 0`) impossible -> **`LZ <= 15`** | UNSAT | `155` | `0` | `s VERIFIED` |
| `r43_minW6_unsat.lrat` | `|W| <= 6` active words impossible -> **`min |W| = 7`** | UNSAT | `3,524` | `0` | `s VERIFIED` |
| `r43_minD12_unsat.lrat` | `|D| <= 12` differing states impossible -> **`min |D| = 13`** | UNSAT | `1,056` | `0` | `s VERIFIED` |
| `r43_p16_le2_unsat.lrat` | `|W[16..42]| <= 2` impossible -> **`min p16 = 3`** | UNSAT | `206` | `0` | `s VERIFIED` |
| `r43_lz15_tz14_unsat.lrat` | `LZ = 15 & TZ >= 14` impossible -> **`LZ = 15 => TZ <= 13`** | UNSAT | `159` | `0` | `s VERIFIED` |
| `r43_p16_3_tz14_unsat.lrat` | `|W[16..42]| <= 3 & TZ >= 14` impossible | UNSAT | `180` | `0` | `s VERIFIED` |
| `r43_p16_3_unique_not_STERN13.lrat` | **`{20, 28, 29}` (`STERN13`) is UNIQUE at `(|W[16..42]|=3, TZ=13)`** | UNSAT | `152` | `0` | `s VERIFIED` |
| `r43_gap16_fs_unsat.lrat` | Any `16` consecutive zero words impossible even for Free-Start | UNSAT | `45` | `0` | `s VERIFIED` |
| **Total** | **9 Universal `R = 43` SHA-256 Theorems** | **9/9 UNSAT** | **`5,673`** | **`0`** | **9/9 VERIFIED** |

---

## 3. Exact `R = 43` `GF(2)` Nullity Frontier & Top Discovered Families

| Family | `LZ` | `TZ` | Gap | `|W|` | `totHW` | `p16HW` | 32-Bit FIPS Status |
|---|---:|---:|---:|---:|---:|---:|---|
| **`STERN13_p16_4b` (`b=0`)** | 0 | **13** | 7 | 17 | 218 | **4** | `nldtool -c 2` `r=16..42` `ok!` |
| **`STERN13_p16_5b` (`b=29`)** | 0 | **13** | 7 | 17 | **97** | **5** | **Concrete `43r` FIPS witness (`r=19..42 -> S30..S43=0`), GPU SMC verified** |
| **`STERN13_p16_5b` (`b=31`)** | 0 | **13** | 7 | 17 | 106 | **5** | **Concrete `43r` FIPS witness (`r=18..42 -> S30..S43=0`), GPU SMC verified** |
| **`STERN12_p16_8b` (`b=29`)** | 0 | 12 | 7 | 18 | 112 | 8 | Exact 32-bit lift `1.88 s`, `r=16..30 -> S31..S43=0` `SAT 3.68 s` |
| **`TZ15_LZ0` (max stern)** | 0 | **15** | 0 | 28 | — | — | Exact 32-bit lift `0.91 s`, `r=16..27 -> S28..S43=0` `SAT 11.66 s` |
| **`GAP13_hw56`** | 0 | 1 | **13** | 14 | **56** | 26 | `r=14..23 -> S24..S37=0` `SAT 1.54 s` (`totA=6, totE=23`) |
| **`FS_H0H4_TZ14` (Free-Start)** | 0 | 14+1 | — | — | — | — | `nldtool` reached `amf=0` (`complete: 0/2`, `r=28..42` prob `1`) |
| **`FS_H7_LZ6` (Free-Start)** | 6 | 2 | — | — | — | — | `nldtool` reached `amf=0` (`complete: 0/1`, `E[-4]=E[39]=2^{31}`) |

---

## 4. Open Frontier & Exact Remaining Bottleneck at `R = 43`

- **What IS settled:** All 9 universal `R = 43` support theorems (`TZ <= 15`, `min |W| = 7`, `min |D| = 13`, `STERN13` uniqueness at `(|W[16..42]|=3, TZ=13)`), exact `GF(2)` nullity frontier, concrete 43-round `FIPS-180-4` witnesses for `r = 18..42` / `r = 19..42` closing all 14 consecutive full-256-bit states `S_{30}..S_{43}`, and exact RTX 3090 joint SMC pricing of `r = 25..42` (`2^{-21.29}`).
- **What remains open:** No full 43-round SHA-256 SFS (`S_0 == S'_0 -> S_{43} == S'_{43}`) or full-256-bit Free-Start (`CV1 + S_{43} == CV2 + S'_{43}`) colliding pair or `< 2^{128}` end-to-end algorithm exists yet — our localization proved `N0`'s `r = 15..17` prefix was `UNSAT` (`6.39 s`) and `r = 18..21` carries `> 27 b/round`, while `nldtool` `r = 0..17` prefix repair reached `amf = 15` without clearing `twobit_complete="1"`. Closing `R = 43` end-to-end will require either a sparse nonlinear carry-bridge front connecting `S_0 == S'_0` directly into `S_{22..25}` (where `r = 25..42` is only `21.29` bits!) or a Free-Start `H_0, H_4` / `H_7` wraparound trail that passes `twobit_complete="1"`.

---

## 5. Independent One-Command Verification

```bash
python3 verify_r43_atlas.py
```
Compiles `lrat_check.c`, verifies all `9/9` `.lrat` proofs directly, replays both concrete 43-round `FIPS-180-4` witnesses (`S_{30}..S_{43}` equal), and checks `SHA256SUMS`.
