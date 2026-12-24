# SHA-256 `R=39` `Hit7_EL8SWAP` Core (`78.688262 g` `#1` / `78.791014 g` `#2`), 8 Full 39R SFS Collisions, Exact Rational Tail Certificate & `M9`-Valid Sparse Core Corpus

This directory publishes the verified **`Hit7_EL8SWAP`** 39-round SHA-256 `b = 31` (`dW[24] = 0x06020000`, `dW[26] = 0x80000000`, `dW[27..38] = 0`) core behind our **`78.688262432833 g`** (`H940`, valid `#1`, `9ddc04aa-7c1f-463b-8b15-431adbfd1760`), **`78.791013900683 g`** (`H939`, valid `#2`, `376af958-8c7b-411f-a39b-9c78d01d8edd`), and earlier `80.583462070623 g` (`91f76fda`) / `80.984596121795 g` (`ad076c8f`) `collision-gates-v3 <= 1 MiB` submissions, together with:

1. **8 concrete full 39-round SFS collisions** (`4` base `d = 0` across 4 distinct `R26` `Δσ₀(W₁₁)` classes + `4` shifted `Arm-C` `S17*` targets `delta != 0`, all `M_L != M_R` with identical 256-bit Davies–Meyer digests),
2. **16 pairwise-disjoint standard-IV 2-block Step-17 witnesses** (`sid = 0..15`, covering all 16 `k22` streams from FIPS-180-4 `H₀`),
3. **Zero-Monte-Carlo exact rational `P5a_T1 = 43,908,997,970,958,825 / 2^123` (`2^-67.714633870`)** tail certificate and first-principles `fractions.Fraction` verifier,
4. **Exhaustive `EL8_fiber` uniqueness audit** proving `0x8a4d80cb` is the lone viable `dW[27] == 0` fiber point on `Hit7`, and
5. **12 independently verified `M9`-valid sparse `R=39` cores** mined with **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman) `v0.3.2`** (`--r10ab-only --f1-r12-dfa --f1-conflict-only --dw27-prop --m9-exact-2048 --automod-g3m1`).

> **Attribution:** Builds directly on the 39-round standard-IV SHA-256 Double-Claw / `b = 31` lineage of **Dariia Porechna (`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)**, **Lamb (`@lamb356`)**, and **Jeremy Benisek (CyberAxe, `@Jbenisek`)**.

---

## Quick Verification (`< 3 s`, Zero External Dependencies, `python3 -O` Safe)

```bash
python3 verify_hit7_el8swap.py
python3 -O verify_hit7_el8swap.py
```

---

## File Map

| File | Description |
|---|---|
| [`core_hit7_el8swap_full39.json`](core_hit7_el8swap_full39.json) | Exact 39-round `Hit7_EL8SWAP` core `(cv, mL, mR)` (`xE17 = 0x01084801`, `dA16 = 0xf9fe0000`, `dE16 = 0xffffe200`, `hw(xE9) = 11`, `dW11 = 0xebfbc9a8`, `dW12 = 0xffdfd000`, `dW24 = 0x06020000`, `dW26 = 0x80000000`, `dW[27..38] = 0`). |
| [`hit7_4class_39r_sfs_collisions.json`](hit7_4class_39r_sfs_collisions.json) | 4 concrete full 39-round SHA-256 semi-free-start collisions (`M_L != M_R`, exact 256-bit Davies–Meyer digest match) spanning 4 distinct `R26` `Δσ₀(W₁₁)` classes. |
| [`hit7_shifted_armc_39r_sfs_collisions.json`](hit7_shifted_armc_39r_sfs_collisions.json) | 4 additional concrete full 39-round SHA-256 semi-free-start collisions across non-zero `Arm-C` `S17*` target shifts (`delta != 0`, 8 full 39R SFS collisions total). |
| [`hit7_16stream_std_iv_witnesses.json`](hit7_16stream_std_iv_witnesses.json) | 16 concrete 2-block standard-IV Step-17 witnesses (replayed from FIPS-180-4 `H₀`) covering all 16 pairwise-disjoint `k22` streams (`8 grp_f + 4 grp_1 + 4 grp_d` = `2,304` disjoint `w11`s) from Yukon `#1` `91f76fda`. |
| [`hit7_p5a_exact_fraction_cert.json`](hit7_p5a_exact_fraction_cert.json) | Exact zero-MC rational `P5a_T1 = 43,908,997,970,958,825 / 2^123` (`2^-67.714633870`) tail certificate (`M1a`, `E18[6]=1/E18[20]=0` `0`-FN mask, `M1b + R22..25`, 110 `dW24` subcubes across all 16 `R26` classes, `R28 = 1/8`). |
| [`r39_m9_sparse_cores_corpus.json`](r39_m9_sparse_cores_corpus.json) | 12 independently verified `M9`-valid sparse `R=39` cores (`Steps 12..17` exact FIPS-180-4, `dW[18] == dW[19] == dW[27] == 0`), including `Hit7_orig` (`hw_xE9 = 11`), `b5_07_02` (`0x01084801`), `t0_l0_02` (`Tpl#0 0x01083801`), `hit5_neg5` (`0x010a4801`), and `T07_e15` (`hw_xE9 = 9`, `2^23` `E7` cube). |
| [`verify_hit7_el8swap.py`](verify_hit7_el8swap.py) | Standalone zero-dependency, zero-`assert` verifier checking all 5 JSON artifacts, the exhaustive `EL8_fiber` uniqueness proof, and the from-scratch `fractions.Fraction` `P5a_T1` recomputation. |

---

## Key Algebraic Takeaways

### 1. The `EL8_fiber` Bit-28 Swap & Uniqueness Theorem
- Raw SAT core `hit7_orig_e200_p0m9` (`EL8 = 0x9a4d80cb`, `WL12 = 0xee24c323`, `hw(xE9) = 11`) has **0** strong `w11` values because `EL8[28] = 1` pins `E7[28]` and clashes with bit 28 of the `W11M = 0x14044aa8` carry-kill boundary of `dW11 = 0xebfbc9a8`.
- Flipping bit 28 of `E8` (`0x9a4d80cb -> 0x8a4d80cb`) and adding `+0x10000000` to `W12` (`0xee24c323 -> 0xfe24c323`, `0xee049323 -> 0xfe049323`) keeps `dE8 = 0x80000000`, `dS1(E8) = 0x01efffc0`, `EL8 + WL12 = 0x887243ee`, `ER8 + WR12 = 0x085213ee`, `dW12 = 0xffdfd000`, `Δσ₀(W12) = 0x14043658`, and `dW[27] == 0` bit-exact while unlocking **`12,288` carry-kill `w11` values** (`8,192` in the `w11_const_mask` hypercube across `96` `k22` streams, `16` streams = `2,304` disjoint `w11`s packed in `935,939 B <= 1 MiB` -> **`80.583462 g`**).
- Exhaustive bit-serial DP over all `2^32` candidate `EL8` values confirms `32,768` preserve `dCh11`, `4,096` also preserve `dS1(E8)`, **4,092 break `dW[27] == 0`**, and among the **4** survivors (`0x8a4d80cb`, `0x9a4d80cb`, `0x887d81cb`, `0x987d81cb`), **`0x8a4d80cb` is uniquely viable** (`0x9a4d80cb` has `0` carry-kill `w11`, and `0x887d81cb`/`0x987d81cb` are `dCh10`-UNSAT).

### 2. Why `Hit7_EL8SWAP` Plateaus Near `~80.45–80.58 g` — and How to Break `< 79 g`
- `Hit7_EL8SWAP` has `ch10_split_bits = hw((~EL9) & (~xE9) & 0x3fffffff) = 10`, fragmenting its `8,192` strong `w11` values across `96` `k22` streams.
- Across the 12-core corpus in [`r39_m9_sparse_cores_corpus.json`](r39_m9_sparse_cores_corpus.json), `shaman v0.3.2` already hits each `< 79 g` ingredient individually (`hw_xE9 = 9` [`2^23` cube] on `T07_e15`, `ch10_split = 3` on `T06_e0`, `ch10_split = 6` on `G06_e0`, `b9 = 0` on 5 cores). Enforcing the **Dual-Metric `E9` filter** (`W11M` carry-kill closure + `b9 == 0` + `hw(xE9) <= 12` + `ch10_split <= 4`) directly in fresh `shaman v0.3.2` CNFs targets a drop-in **`~77.4–78.8 g`** core for the `<= 1 MiB` Double-Claw engine.
