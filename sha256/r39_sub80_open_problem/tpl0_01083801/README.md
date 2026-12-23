# SHA-256 39-Round (`< 80 g`) `Tpl#0` (`Z0_01083801`, `74.98–78.84 g`) Spec, Wrap-Carry Fix & Cap Bank

This directory publishes our reproducible **`Tpl#0` (`Z0_01083801`, `78.84 g @ K=1 / 74.98 g @ K=32`)** sparse upper-differential artifacts, a critical **Step-19/20 wrap-carry fix**, **`116` freshly minted `s21 == 0, AL17[31] == AL16[31]` caps** (pricing down to **`76.444902 g`** exact `v2.1` and **`hw(xA12) = 10`**), our standalone C99 `L6`/`L6d`/`jnt_n19z` auditor, and our zero-`assert` (`python3 -O`-safe) unmodified 39-round FIPS-180-4 verifier.

> **Ready-to-run `Tpl#0` full-core `.cnf.gz` (`w16_s3 == 0`, `hw(xA12) <= 10`) & `78` verified `jnt_n19z > 0, m9_0 > 0` `< 80 g` caps (`18` strictly `< 78.0 g` down to `76.4492 g`, incl. `T2_11 == 0` `GOLD` `76.4624 g`):** [`r40-all3072-cnfs-v1` GitHub Release](https://github.com/0xplemonade/hash-trail-atlas/releases/tag/r40-all3072-cnfs-v1).

> **Attribution:** `Tpl#0` (`Z0_01083801`), Law `L1e` carry-absorption (`s21 == 0` with `AL17[31] == AL16[31]`), Law `L6` (`Δσ1(W16) mod 64` `s[3]` parity collapse), and Law `L6d` (4-state zero-false-kill DFA) build directly on **Lamb (`@lamb356`)**, building on the foundational 39-round `< 2^80` SHA-256 track by **Dariia Porechna (`@dariolina`)** and **Jeremy Benisek (CyberAxe, `@Jbenisek`)**.

## Quick File Map

| File | Purpose |
|---|---|
| `minted_caps_tpl0_116.jsonl` | `116` exact `Tpl#0` caps satisfying unmodified FIPS-180-4 `Step18/19/20` + `A11L == A11R` + `AL17[31] == AL16[31]` + `s21 == 0` + `dE14 = 0x00000120` (best `hw(xA12) = 10`, best priced exact `v2.1` = **`76.444902 g`**). |
| `tpl0_c99_mint.c` | Standalone ISO C99 constructive `Tpl#0` cap minter with the Step-19/20 `mask != 0` wrap-carry fix (`gcc -O3 -Wall -Wextra -o tpl0_c99_mint tpl0_c99_mint.c`). |
| `tpl0_cap_audit.c` | Standalone ISO C99 exact `L6` (`s3_free`, `ds1_pats`), `L6d` 4-state DFA (`0/5,000` false kills, `67.7%` random reject), and `jnt_n19z` cap auditor (`gcc -O3 -Wall -Wextra -o tpl0_cap_audit tpl0_cap_audit.c`). |
| `verify_r39_sub80g.py` | Zero-`assert` (`python3 -O`-safe) unmodified 39-round FIPS-180-4 witness verifier (`8/8` self-tests PASS under both `python3` and `python3 -O`, optional `--pricer-bin`). |

---

## Exact `Tpl#0` (`Z0_01083801`) Sparse Upper-Differential Skeleton

```
Z0     = 0x06020000  (dA16 = -Z0 = 0xf9fe0000, xA16 = 0x06020000)
xE17   = 0x01083801
dE16   = 0xffffde00
dE15   = xE15 = 0x20042000
dA15   = 0xe00c01c0,  xA15 = 0x20140240
dA14   = 0x7fffffc0,  xA14 = 0x80000040
dE14   = xE14 = 0x00000120  (naf = 2)
```

Required algebraic invariants:
- **`s21 == 0`** AND **`AL17[31] == AL16[31]`** (mandatory for `dW[19] == 0` and non-zero `ΔMaj19[31]`).
- **`xA12` left FREE** in SAT/CNF search (enabling sparse `hw(xA12) <= 10` basins without hitting the fixed-cap `-46 b` DoF wall).
- **`L6` (`Δσ1(W16) mod 64`):** `σ1(w16L ^ 0x11002000) ^ σ1(w16L) = 0x14044aa8`, `s[3] ∈ {0 -> 0x28, 1 -> 0x18}` verified exact; prioritize caps where `s[3]` is unfrozen (`s3_free == 1`, high `ds1_pats`).
- **`L6d` 4-state DFA:** `T[4][4] = {{0,1,0,2}, {1,1,1,1}, {0,3,2,2}, {1,3,2,3}}`, start `0`, accept `{0,2,3}` — `0/5,000` false kills on valid `dE9 & 0x3f == 0` transitions, `67.7%` random reject.

## Critical Step-19 / Step-20 Wrap-Carry Bug Catch (`mask != 0`)

Earlier `check_step19_exact` / `check_step20_exact` DP checks tested `(mask >> 4) & 1u` (`final_carry == 0`), which silently rejected **100%** of `Tpl#0` `dE16 = 0xffffde00` Step-19 wrap-around modular transitions (`mod 2^32` addition wraps!). Changing the terminal condition to `mask != 0` (plus direct `AL17[6]=1, AL16[6,9,18,20,29]=0, AL15[17,25,26]=0` steering) lifted:
- `valid_e17_step20`: `32/64 -> 64/64`
- `r19` survivors: `0 -> 4,164,096`
- Immediately minted `116` exact `Tpl#0` caps in `8 s` (`521.57M` trials), reaching **`76.444902 g`** (`tpl0_c99_0001`, `lp_r18_38_exact = -67.707041`, `p21_gap_b = 0.0`, `r22_gap_b = 0.0`) and **`hw(xA12) = 10`** (`tpl0_c99_0071`, `hw(xA13) = 11`).

> **Open Note:** Under 256 random `s21 == 0` `(W16L, W17L)` shells per cap, `0/116` of this first C99 constructive batch hit `raw > 0` in `tpl0_cap_audit` (while `KAT190324` scores `raw0 = 1,848, jnt_0 = 392`). Finding `Tpl#0` caps that simultaneously satisfy `hw(xA12) <= 10`, `s3_free == 1`, and `jnt_n19z > 0` (via open-`xA12` SAT cap minting or wider `(W16L, W17L)` search) is the active frontier!

## Quick Self-Test & Build

```bash
python3 verify_r39_sub80g.py --self-test
python3 -O verify_r39_sub80g.py --self-test
gcc -O3 -Wall -Wextra -o /tmp/tpl0_c99_mint tpl0_c99_mint.c
gcc -O3 -Wall -Wextra -o /tmp/tpl0_cap_audit tpl0_cap_audit.c
```
