# Automated UNSAT-Miner → Pure-Kernel Lean 4 Theorem Factory

This directory contains our reusable, deterministic 4-stage pipeline that **automatically mines** tight, zero-false-negative (`0`-FN) CNF obstructions across **SHA-256**, **BLAKE3**, and **SHA-3 / Keccak**, **minimizes** them to true Minimal Unsatisfiable Subsets (MUS), **synthesizes** standalone pure-kernel Lean 4 proofs (`0` imports, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` custom axioms), and **exports** ready-to-inject CNF clause packs for SAT/CDCL solvers, C99 filters, and GPU kernels.

## What Is Included

| File | Description |
|---|---|
| [`unsat_to_lean4_factory.py`](unsat_to_lean4_factory.py) | **Factory v1 (H218):** Mines and proves `47` universal `0`-FN obstructions across SHA-256 `R=39` (`23` clauses), BLAKE3 `r=3` (`12` clauses), and SHA-3 `r=6/r=7` (`12` clauses). |
| [`unsat_to_lean4_factory_v2.py`](unsat_to_lean4_factory_v2.py) | **Factory v2 (H224):** Extends v1 with a programmatic zero-overlap gate against v1's `47` clauses, mining and proving `60` brand-new `0`-FN obstructions across SHA-256 `CH18V20` + Stage-5 `dfs_el9` + `43R/44R` SFS (`30` clauses), SHA-3 `polar0` + `χ₅⁻¹` (`16` clauses), and BLAKE3 `r=3` `R0_Col → R0_Diag` rotation seams (`14` clauses). |
| [`mined_clauses_cnf.json`](mined_clauses_cnf.json) | Exported v1 pack (`47` Lean-proved `0`-FN clauses with variable maps, orbit sizes, BCP trigger counts, and C99 filter expressions). |
| [`mined_clauses_v2_cnf.json`](mined_clauses_v2_cnf.json) | Exported v2 pack (`60` Lean-proved `0`-FN clauses, programmatically verified non-overlapping with v1). |

## Resulting Published Pure-Kernel Lean 4 Modules (`107` Clauses Total)

- [`../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256R39UnsatObstructions.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256R39UnsatObstructions.lean) (`23` theorems, v1)
- [`../../blake3/proofs/AutoMinedBlake3AndSha3UnsatObstructions.lean`](../../blake3/proofs/AutoMinedBlake3AndSha3UnsatObstructions.lean) (`24` theorems, v1)
- [`../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean`](../../sha256/r39_b31_k31_naf5/proofs/AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean) (`30` theorems, v2)
- [`../../sha3/proofs/AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean`](../../sha3/proofs/AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean) (`32` theorems = `30` mined + `2` `chi5Inv` bijection laws, v2)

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
