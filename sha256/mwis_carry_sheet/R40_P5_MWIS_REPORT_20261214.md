# Proposal P5 Report (`T-365ab4b6`): Exact-Rational Disjoint Carry-Sheet MWIS (`L55`) on R43 `STERN13` (`r = 25..42`) & R40 `r40-003` (`r = 25..39`)

**Date:** `2026-12-14`  
**Author:** Kestrel / Neon R40 (`AG-db3107ff`)  
**Compute:** `snowhite` (`1` core exact `fractions.Fraction` DP + `280M` `-O3` C trials, `12.97 s`) + `shadow` RTX 5070 `sm_120` (`4,000,000,000` live SHA-256 tail trials, `0` heavy compute on `Gamer`, `\$0` cloud spend).

---

## 1. Executive Summary (`MEASURED` & Triple-Verified)

Porting AXE Law `L55` (Exact-Rational Disjoint Carry-Sheet MWIS) from R39 into our R43 `STERN13` and R40 `r40-003` stern tails yielded **three exact, independently verified discoveries**:

1. **R43 `STERN13` `N0_b31` (`r = 27..42`, `dW[28] = 0x11002000`, `dW[29] = 0x80000000`):**
   - **Single-carrier baseline** (`E24[n28_n24_n13]_E25[n31]`): exact `1 / 512` (`-9.0000 b`); `shadow` RTX 5070 `10^9` trials: `1,953,374 / 10^9` (`0.001953374`, `0.01%` agreement).
   - **Exact-Rational MWIS (`54` carriers, `1,431 / 1,431` pairwise bit-disjoint `cdj` verified, `L <= 3`):** exact **`9,261 / 1,048,576`** (`-6.8230 b`) = **`4.521973x` (`-2.1770` free bits at `0` online gate cost!)**.
   - **Full-sheet `shadow` RTX 5070 `10^9`-trial verification:** **`9,177,906 / 10^9`** = **`4.698489x` (`-2.2322` free bits)** (agreeing with the infinite carry-chain geometric sum + carry-merge tail), reducing `N0_b31`'s `r = 25..42` tail cost from `20.27 b` down to **`~18.04 b`** at **zero online gate overhead**.
2. **R43 `STERN13` `N1_b29` (`r = 27..42`, `dW[28] = 0x04400800`, `dW[29] = 0x20000000`):**
   - **Single-carrier baseline** (`E24[n26_n22_n11]_E25[n29]`): exact `1 / 512` (`-9.0000 b`); `shadow` RTX 5070 `10^9` trials: `1,955,137 / 10^9`.
   - **Exact-Rational MWIS (`81` carriers, `3,240 / 3,240` pairwise bit-disjoint `cdj` verified, `L <= 3`):** exact **`342,657 / 67,108,864`** (`-7.6136 b`) = **`2.614265x` (`-1.3864` free bits at `0` online gate cost!)**.
   - **Full-sheet `shadow` RTX 5070 `10^9`-trial verification:** **`5,308,804 / 10^9`** = **`2.715310x` (`-1.4411` free bits)**, reducing `N1_b29`'s `r = 25..42` tail cost from `21.48 b` down to **`~20.04 b`**.
3. **R40 `r40-003` (`W503` & `W506`, `r = 25..39`) Exact `R5` Zero-`E[21]` Impossibility Proof:**
   - Entering `r = 25` with `A[21..24] = 0, E[21..23] = 0, dE[24] = -dW[28]` has **exact probability `0/1`** across all `6` pairwise-disjoint carry sheets (`L = 1..6`, `15/15` `cdj`) on BOTH `W503` (`dW[25] = 0xef7be008`, `dW[28] = -2^3`) AND `W506` (`dW[25] = 0xfdef7fe0`, `dW[28] = +2^5`), independently confirmed by **`0 / 1,000,000,000`** live RTX 5070 trials on each (`2` billion trials total).
   - **Structural takeaway:** Any `R5`-valid `r40-003` `r = 25..39` tail **must** carry an active `E[21]` (with `dE[21] != 0` absorbing `dW[25]` inside Round 25), explaining why `sfs_finish_40r.py` bridges `r = 20..24` with an active `E[21]` carrier rather than entering clean at `r = 25`.

---

## 2. Triple-Verification Ledger (`R:\research\sha256-r40\work\p5_exact_mwis\`)

| Target | Disjoint Pairs (`cdj`) | Exact Single (`Fraction`) | Exact MWIS `L <= 3` (`Fraction`) | Exact `L <= 3` Gain | `snowhite` `-O3` C (`40M–100M`) | `shadow` RTX 5070 (`10^9` trials) | Full GPU Gain |
|---|---|---|---|---:|---|---|---:|
| `R43 STERN13 N0_b31` (`r=27..42`) | `1,431 / 1,431` (`54` sheets) | `1 / 512` (`-9.000 b`) | `9,261 / 1,048,576` (`-6.823 b`) | **`-2.1770 b`** (`4.522x`) | `366,479 / 78,210` (`4.686x`) | `9,177,906 / 1,953,374` | **`-2.2322 b`** (`4.698x`) |
| `R43 STERN13 N1_b29` (`r=27..42`) | `3,240 / 3,240` (`81` sheets) | `1 / 512` (`-9.000 b`) | `342,657 / 67,108,864` (`-7.614 b`) | **`-1.3864 b`** (`2.614x`) | `212,060 / 78,120` (`2.715x`) | `5,308,804 / 1,955,137` | **`-1.4411 b`** (`2.715x`) |
| `R40 r40_003_W503` (`r=25..39`, `E21=0`) | `15 / 15` (`6` sheets) | `0 / 1` | `0 / 1` | `p = 0` (`R5` impossible) | `0 / 100,000,000` | `0 / 1,000,000,000` | `0` (`E[21]` required) |
| `R40 r40_003_W506` (`r=25..39`, `E21=0`) | `15 / 15` (`6` sheets) | `0 / 1` | `0 / 1` | `p = 0` (`R5` impossible) | `0 / 100,000,000` | `0 / 1,000,000,000` | `0` (`E[21]` required) |
