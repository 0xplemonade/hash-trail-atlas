# hash-trail-atlas

An open, independently verified atlas of **SHA-256** and **BLAKE3** differential message schedules, signed-difference characteristics, paired-lane specs, and concrete step-reduced collision witnesses discovered with **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**.

*(Kept in a dedicated companion repository so `0xplemonade/shaman` stays lean and focused on the solver/propagator toolkit. Includes our complete `R = 16..64` GPU schedule atlas and open-sourced 40-round SHA-256 `r40-003` schedules, Quotient-11R builder, `0.06 s` Rounds `20..39` SFS finisher, verified `6R..10R` partial witnesses, and pure-kernel Lean 4 proofs.)*

---

## Contents

| Directory | Contents | Count |
|---|---|---|
| [`sha256/global_schedule_atlas/`](sha256/global_schedule_atlas/) | GPU-mined sparse SHA-256 differential message-schedule champions spanning **`R = 16..64`** (concrete `(left16, right16)` pairs + `atlas_index.json`) | **167** champions |
| [`sha256/r40/`](sha256/r40/) | **40-round SHA-256 (`r40-003`) research release:** concrete `W503`/`W506` schedules, standalone Quotient-11R native 4BP CNF builder (`build_r40_003_quotient.py`), `0.06 s` C Rounds `20..39` SFS finisher (`sfs_finish_40r.py`), `S037a` 10R spec, **10** verified `6R..10R` partial-window concrete witnesses, and **14-theorem pure-kernel Lean 4 proof** (`Sha256R40QuotientAndObstructions.lean`) | **16** files |
| [`sha256/signed_characteristics/r28_r29/`](sha256/signed_characteristics/r28_r29/) | Verified 28-step and 29-step SHA-256 signed-difference characteristics, matched trails, and concrete 29/30-step SFS collision witnesses | **18** files |
| [`sha256/signed_characteristics/r38_specs/`](sha256/signed_characteristics/r38_specs/) | 38-step SHA-256 paired-lane differential specifications ready for `shamagic.py` / `shaman` | **10** specs |
| [`sha256/signed_characteristics/r39/`](sha256/signed_characteristics/r39/) | Verified 39-step SHA-256 signed-difference characteristic (`e90`), concrete 39-step SFS collision witness, paired-lane spec, and 38-support census (`r39_supports_census.json`) | **7** files |
| [`sha256/signed_characteristics/r39_gpu_anchored_hits/`](sha256/signed_characteristics/r39_gpu_anchored_hits/) | Local GPU (`GTX 1070 Ti`, `sm_61`) anchored & bridge 39-step SHA-256 differential search records | **24** records |
| [`blake3/witnesses/`](blake3/witnesses/) | Concrete BLAKE3-R1 full 256-bit collision witness, BLAKE3-R2 128/136/140-bit partial collision witnesses, and SAT-discovered `(61 vs 63)` half-collision witness | **5** witnesses |
| [`blake3/trails/`](blake3/trails/) | Optimal BLAKE3-R2 and BLAKE3-R3 `xdp+2` / `xdp+3` differential trails produced by `blake3_diff_opt` & `gen_blake3_diff_cnf.py` | **25** trails |

---

## Independent Verification

Every concrete schedule champion (`167/167`), SHA-256 R=40 `r40-003` schedule (`W503`/`W506`), `6R..10R` R=40 partial-window witness (`10/10`), Quotient-11R 96-bit gauge self-test, 29-step / 39-step SFS collision witness, and BLAKE3 concrete collision witness is verified from scratch with zero dependencies by [`verify_atlas.py`](verify_atlas.py) (plus the pure-kernel Lean 4 R=40 proof when `lean` is installed):

```bash
python3 verify_atlas.py
```

---

## Reproducing & Extending with `shaman`

All trails and specs in this repository can be compiled, cross-checked, and extended with **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)**:
- SHA-256 paired-lane specs (`sha256/signed_characteristics/r38_specs/`, `r39/pair-spec.json`): run with `python3 tools/shamagic.py run <spec.json> <out_dir>` + `shaman`.
- Signed-difference characteristics (`r28_r29/`, `r39/`): generated and verified with `trail-rs`.
- BLAKE3 witnesses & trails (`blake3/`): generated and solved with `blake3/gen_blake3_cnf.py`, `blake3/blake3_shaman`, and `blake3/blake3_diff_opt`.

---

## Related Repositories

- **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** — The 4-bit pair-domain ARX SAT toolkit (`shaman`, `blake3_shaman`, `blake3_diff_opt`, `keccak_shaman`, `keccak_intdiff_shaman`, `shamagic`, `shamagic-rs`, `trail-rs`, and CUDA `gpu/` propagator & schedule blaster).
- **[`0xplemonade/hash-collision-solvers`](https://github.com/0xplemonade/hash-collision-solvers)** — Standalone C99/C++20 collision solvers for 5-round & 6-round FIPS-202 SHA3-256 and 255-bit Pallas Poseidon-Orchard.
- **[`0xplemonade/sha2-double-claw`](https://github.com/0xplemonade/sha2-double-claw)** — Machine-checked Lean 4 formalization and FIPS-180-4 verifier of the SHA-2 Double-Claw + Neutral `E[5..7]` Absorption standard-IV lift.
- **[`0xplemonade/hash-collision-frontier`](https://github.com/0xplemonade/hash-collision-frontier)** — Our merged Lean 4 proof fork (`23` zero-`sorry` modules, including `Sha256R40QuotientAndObstructions.lean`) on SHA-256, BLAKE3, SHA3/Keccak $\chi_5$, Poseidon-Orchard, and solver soundness.

---

## Authorship & AI Collaboration

I am a software engineer, not a mathematician — most of the differential search workflows, algebraic formulations, and solver tooling behind this atlas were developed in collaboration with AI models (**Gemini Neon**, **ChatGPT Sol / Astra**, and **Claude Opus / Fable**). Every schedule champion and collision witness here is independently verified from scratch by `verify_atlas.py`.

---

## Citing & Giving Credit

If you find this atlas useful, **please consider starring this repo and [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** ⭐!

If any schedule, trail map, or witness from this atlas helps you find a collision, improved complexity, or proof, **please mention `shaman` (`https://github.com/0xplemonade/shaman`) and `hash-trail-atlas` (`https://github.com/0xplemonade/hash-trail-atlas`) in your report or paper**!

Released under the [MIT License](LICENSE).
