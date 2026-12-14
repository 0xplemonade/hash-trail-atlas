# Contributing to `hash-trail-atlas`

Contributions of verified differential schedules, signed-difference characteristics, paired-lane specs, and concrete step-reduced collision witnesses (SHA-256, BLAKE3, SHA-3/Keccak, Poseidon, and other ARX/sponge primitives) are welcome!

## Guidelines

1. **Every concrete schedule or collision witness must be independently verifiable.**
   - Run `python3 verify_atlas.py` and confirm `ALL ATLAS VERIFICATIONS PASSED 100%.` before opening a PR.
   - If you add a new primitive or witness schema, add a deterministic verifier check to `verify_atlas.py`.
2. **Keep files clean and self-contained.**
   - Do not include absolute local filesystem paths (`/home/user/...`), raw solver logs, or giant `.cnf` files (store compact JSON specs / characteristics reproducible with [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)).
3. **Code, solver, and proof contributions belong in the companion repos:**
   - Solver/propagator/GPU code → [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)
   - Lean 4 (`0 sorry`) formalizations → [`0xplemonade/hash-collision-frontier`](https://github.com/0xplemonade/hash-collision-frontier)
4. **License & Credit:**
   - Contributions are released under the [MIT License](LICENSE).
   - If you publish results built on trails from this atlas or tools from `shaman`, please cite `0xplemonade/shaman` and `0xplemonade/hash-trail-atlas` (see [`CITATION.cff`](CITATION.cff)).
