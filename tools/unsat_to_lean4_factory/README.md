# Automated UNSAT-Miner → Pure-Kernel Lean 4 Theorem Factory

This directory contains our reusable, deterministic 4-stage pipeline that **automatically mines** tight, zero-false-negative (`0`-FN) CNF obstructions across **SHA-256**, **BLAKE3**, and **SHA-3 / Keccak**, **minimizes** them to true Minimal Unsatisfiable Subsets (MUS), **synthesizes** standalone pure-kernel Lean 4 proofs (`0` imports, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` custom axioms), and **exports** ready-to-inject CNF clause packs for SAT/CDCL solvers, C99 filters, and GPU kernels.

## What Is Included

| File | Description |
|---|---|
| [`unsat_to_lean4_factory.py`](unsat_to_lean4_factory.py) | **Factory v1 (H218):** Mines and proves `47` universal `0`-FN obstructions across SHA-256 `R=39` (`23`), BLAKE3 `r=3` (`12`), and SHA-3 `r=6/r=7` (`12`). |
| [`unsat_to_lean4_factory_v2.py`](unsat_to_lean4_factory_v2.py) | **Factory v2 (H224):** Programmatic zero-overlap gate vs v1; mines and proves `60` clauses across SHA-256 `CH18V20`/Stage-5/`43R` (`30`), SHA-3 `polar0`/`χ₅⁻¹` (`16`), and BLAKE3 `rotr` seams (`14`). |
| [`unsat_to_lean4_factory_v3.py`](unsat_to_lean4_factory_v3.py) | **Factory v3 (H233b):** Mines and proves `70` clauses across SHA-256 `dw18`/`Z_NEW` `S18`/`R=38` `dW[25]` (`36`) and SHA-3 `v5` passive + BLAKE3 feedforward (`34`). |
| [`unsat_to_lean4_factory_v4.py`](unsat_to_lean4_factory_v4.py) | **Factory v4 (H242):** Mines and proves `70` clauses across SHA-256 `CH18V21` `dp8`/`43R` `add-xor` (`36`) and BLAKE3 `R0_C0/C2/D6` + SHA-3 `χ₅` bilinear (`34`). |
| [`unsat_to_lean4_factory_v5.py`](unsat_to_lean4_factory_v5.py) | **Factory v5 (H249):** Mines and proves `78` clauses across SHA-256 `R10`/`R9`/`R15`/`dW[16]`/`43R` `BaseC` (`40`) and BLAKE3 `R0/R1` loop + SHA-3 `χ₅⁻¹`/`ker(θ)` (`38`). |
| [`unsat_to_lean4_factory_v6.py`](unsat_to_lean4_factory_v6.py) | **Factory v6 (H253):** Mines and proves `80` clauses across SHA-256 Stage-1/2 `JointE8`/`R=38` Table 5 (`40`) and BLAKE3 `C2/C3/D47/k=5` + SHA-3 `χ₅` ANF/`RC4` (`40`). |
| [`mined_clauses_cnf.json`](mined_clauses_cnf.json) .. [`mined_clauses_v6_cnf.json`](mined_clauses_v6_cnf.json) | Per-wave exported packs (`v1=47`, `v2=60`, `v3=70`, `v4=70`, `v5=78`, `v6=80`). |
| [`mined_clauses_master_v1_v6.json`](mined_clauses_master_v1_v6.json) | Consolidated **`405`** unique non-overlapping Lean-4-proved `0`-FN clauses across `196` models (`sha256_r39`: `136`, `sha3_r6_r7`: `102`, `blake3_r3`: `98`, `sha256_sfs43`: `41`, `sha256_r38`: `28`). |
| [`lean4_0fn_guard_pack_v2.h`](lean4_0fn_guard_pack_v2.h) | Drop-in strict ISO C99 / CUDA header with **`54` `L4GP_INLINE` functions (`46` guards + `8` helpers)**, `0` FN across verified witnesses (`0.419–1.907 ns/call` at `-O3`). |

## Resulting Published Pure-Kernel Lean 4 Modules (`405` Clauses Total + Guard-Pack Soundness)

- **v1 (47):** [`AutoMinedSha256R39UnsatObstructions.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256R39UnsatObstructions.lean) (`23`), [`AutoMinedBlake3AndSha3UnsatObstructions.lean`](../../blake3/proofs/AutoMinedBlake3AndSha3UnsatObstructions.lean) (`24`)
- **v2 (60):** [`AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean) (`30`), [`AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean`](../../sha3/proofs/AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean) (`32` = `30` mined + `2` `chi5Inv` bijections)
- **v3 (70):** [`AutoMinedSha256Dw18ZNewAndR38UnsatObstructions.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Dw18ZNewAndR38UnsatObstructions.lean) (`36`), [`AutoMinedSha3V5PassiveAndBlake3FeedforwardUnsatObstructions.lean`](../../sha3/proofs/AutoMinedSha3V5PassiveAndBlake3FeedforwardUnsatObstructions.lean) (`34`)
- **v4 (70):** [`AutoMinedSha256Ch18V21AndSfs43AddXorUnsatObstructions.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Ch18V21AndSfs43AddXorUnsatObstructions.lean) (`36`), [`AutoMinedBlake3R0C0C2AndSha3Chi5BilinUnsatObstructions.lean`](../../blake3/proofs/AutoMinedBlake3R0C0C2AndSha3Chi5BilinUnsatObstructions.lean) (`34`)
- **v5 (78):** [`AutoMinedSha256R10AndSfs43BaseCUnsatObstructions.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256R10AndSfs43BaseCUnsatObstructions.lean) (`40`), [`AutoMinedBlake3R0R1LoopAndSha3Chi5InvUnsatObstructions.lean`](../../blake3/proofs/AutoMinedBlake3R0R1LoopAndSha3Chi5InvUnsatObstructions.lean) (`38`)
- **v6 (80):** [`AutoMinedSha256Stage12AndR38Table5UnsatObstructions.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Stage12AndR38Table5UnsatObstructions.lean) (`40`), [`AutoMinedBlake3R0C2C3K5AndSha3Chi5AnfUnsatObstructions.lean`](../../blake3/proofs/AutoMinedBlake3R0C2C3K5AndSha3Chi5AnfUnsatObstructions.lean) (`40`)
- **Guard-Pack Soundness:** [`AutoMinedCombinedGuardPackProofs.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedCombinedGuardPackProofs.lean) (`16`), [`AutoMinedCombinedGuardPackV2Proofs.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedCombinedGuardPackV2Proofs.lean) (`20`)

## How It Works (Plain-English 4-Stage Pipeline)

1. **Stage 1 — Mine candidate contradictions (`cadical195`):** Encodes local cryptographic equations (e.g., SHA-256 `Ch`/`Maj`/carry steps, `r14_elim` & `w16[13]`, `43R` `Ori-E`, BLAKE3 `G` rotation seams & `add3` carries, SHA-3 `χ₅`, `χ₅⁻¹`, `polar0`, and `ker(θ)`) and queries CaDiCaL 1.9.5 for unsatisfiable local bit patterns.
2. **Stage 2 — True MUS minimization & filtering:** Drops literals one by one while keeping a SAT witness for every dropped literal (proving minimality), discards tautologies and single-bit trivia, deduplicates by bit-shift/rotation symmetry, enforces zero overlap between v1 and v2, and ranks clauses by pruning power and BCP trigger count.
3. **Stage 3 — Pure-kernel Lean 4 synthesis & verification:** Emits optimal DPLL `Bool` branching proofs lifted universally to `BitVec 32` / `BitVec 5` with zero external imports and explicit `#print axioms` checks on every headline theorem, then verifies cleanly with `leap lean` (and stock Lean `4.35.0` via CI).
4. **Stage 4 — Reproducible export:** Writes `mined_clauses*_cnf.json`, Lean modules, verification logs, and SHA-256 checksums to `--out-dir`.

## Quick Start

```bash
# Prerequisites: Python 3.10+, python-sat (cadical195), and Lean 4.35.0 or zksecurity/leap

# Generate v1 (47 clauses -> 2 Lean modules) into a chosen output directory:
python3 tools/unsat_to_lean4_factory/unsat_to_lean4_factory.py --out-dir ./factory_v1_out

# Generate v2 (60 non-overlapping clauses -> 2 Lean modules; reads v1 JSON from same directory by default):
python3 tools/unsat_to_lean4_factory/unsat_to_lean4_factory_v2.py --out-dir ./factory_v2_out

# Reproduce deterministically (runs cleanly in a temp dir and asserts byte-identical SHA-256 hashes):
python3 tools/unsat_to_lean4_factory/unsat_to_lean4_factory.py --out-dir ./factory_v1_out --reproduce
python3 tools/unsat_to_lean4_factory/unsat_to_lean4_factory_v2.py --out-dir ./factory_v2_out --reproduce

# Skip Lean verification (CNF/Lean emission only):
python3 tools/unsat_to_lean4_factory/unsat_to_lean4_factory.py --out-dir ./factory_v1_out --skip-leap
```

### Optional Environment Variables

- `LEAP_BIN`: Override the path to the `leap` binary (defaults to `leap` on `PATH`).
- `H218_CNF_JSON`: Override the v1 clause pack used by v2's zero-overlap gate (defaults to `tools/unsat_to_lean4_factory/mined_clauses_cnf.json`).
- `ATLAS_CORPUS_DIR`: Optional directory holding your own local verified witness JSONs for empirical `0`-FN cross-checks (note: universal soundness is already proved mathematically for *all* inputs in Lean 4!). Individual corpus paths can also be overridden via `SHA256_INDEX_JSON`, `SHA256_W70_GLOB`, `H213_LIVE_JSONL`, `H213_FOLLOWUP_JSON`, `SFS_42R_WITNESS_JSON`, `SFS_43R_CORES_JSON`, `BLAKE3_FREECV_JSON`, and `BLAKE3_G123_JSON`.

## How Downstream Tools Use `mined_clauses*_cnf.json`

Each entry contains the clause literals, `lean_var_map`, `orbit_size` (number of cyclic/linear bit positions where the theorem applies), `bcp_triggers`, and a copy-pasteable `c99_filter` guard:

- **SAT / CDCL solvers (`shaman`, CaDiCaL, Kissat):** Instantiate each clause across its valid `orbit_size` shifts and inject as redundant unit-propagation-accelerating CNF clauses (soundness guaranteed with zero false negatives).
- **C99 / CUDA / GPU search loops:** Inline `c99_filter` directly into inner loops to prune impossible bit patterns in ~1–2 bitwise cycles.

## Attribution

- **Dariia Porechna (`@dariolina`, valid Yukon submission `ef0e26f8-c821-488c-9326-8eaf0b223028`)**
- **Lamb (`@lamb356`)**
- **CyberAxe (`@Jbenisek`)**
- **Devon Jonte (`devonjonte/hash-collision-frontier`)**
- **`@omergoldz` (Omer Goldzweig)**
- **`Zz-Crypt` (SHA-3-256 `r=6`, `PR #1963`)**
- **`sullibar` (`abe0e400`, SHA-3-256 `r=5` online discovery)**
- **`gbotrel` (`3d5fd428` / `3fa393c8`)**
- **`mitchuski` (`d438593d`, `PR #1961`)**
