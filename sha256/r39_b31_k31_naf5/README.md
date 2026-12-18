# 39-Round SHA-256 `b = 31` (`K_31-NAF5`) Sub-$2^{80}$ Architecture, Exact 12-Carrier Rational Tail, `64×` `F_9` Surface, Concrete `9/9` Cores & Quotient-4BP Encodings

**Author:** Dariia Porechna (`@dariolina`)

> **Honest Status:** Every downstream component required for a **sub-$2^{80}$ (`~79.0`-bit) 39-round SHA-256 Standard-IV collision** on `b = 31` (`K_31-NAF5`) — the exact zero-Monte-Carlo 12-carrier closed-form rational tail (`2^{-67.712655}`), the `64×` larger Pair-A `F_9(W_9)` zero-borrow surface, ultra-sparse `hw = 84` signed-difference trails, concrete 39-round `b = 31` message-schedule champions (`tot_xor = 25`, `hw(ΔW_11) = 9`), concrete `Steps 8..17` (`9/9`, `ΔS_7 = 0`) `CORE_31-NAF5` witnesses (`hw = 108..123`), and the `< 1 s` C++17 39-step SFS finisher — is built and independently verified here.
>
> The **single remaining compute step** is closing the simultaneous 15-bit message-schedule coupling (`ΔW_11 = -Δσ_0(W_12) = -Δσ_1(W_16)` alongside `Δσ_0(W_16) = -Z` and `Δσ_0(W_17) = -ΔW_9`) inside one concrete `Steps 8..17` `CORE_31-NAF5` core. Everything below is open-sourced with a native **`0xplemonade/shaman`** Quotient-4BP (`c quotient_model 1`) CNF emitter so anyone with multi-node / GPU+SAT compute can run it directly and finish the `< 2^{80}` core.

---

## 1. Why `K_31-NAF5` (`b = 31`) Reaches `< 2^{80}` (Whereas `K_31` Cannot)

On the 9-active-word 39-round message-schedule support `W[8, 9, 10, 11, 12, 16, 17, 24, 26]` (`ΔW[0..7] = 0`, `ΔW[13..15] = 0`, `ΔW[18..23] = 0`, `ΔW[25] = 0`, `ΔW[27..38] = 0`) with `ΔW_8 = ΔW_{10} = ΔW_{17} = ΔW_{26} = H = 2^{31}` and `ΔW_{24} = +Z = +\texttt{0x06020000}`:

- Naively shifting `CORE_351` (`b = 30`, `arXiv:2611.38903`) to `K_31` (`ΔE_{17} = \texttt{0x00fac801}`) yields a Rows `18..38` tail of `2^{-73.378864}`, which after Double-Claw + gate overhead (`~11.8` bits) lands around `~85.2` bits (well above `2^{80}`).
- Switching to **`K_31-NAF5`** (`ΔE_{17} = \texttt{0x00f7b7ff}`, `xE_{17} = E_{17} \oplus F_{17} = \texttt{0x01084801}`, `hw = 5`, where `Σ_1(xE_{17}) = \texttt{0x800000a9}` has only 5 active bits `{0, 3, 5, 7, 31}` and bit 31 cancels `H` in `ΔA_{14}` automatically — building on `devonjonte/bench-hashes#4`) gains **`+5.666` bits** over `K_31` and **`+6.605` bits** over `b = 30` `CORE_351`:

| Metric (Rows `18..38`, Zero Monte Carlo) | Exact Rational Value (`verify_r39_b31_atlas.py`) | $\log_2$ Probability | Gain vs. `b = 30` (`CORE_351`) |
|---|---|---|---|
| **12-Carrier Tier-1 (`Top 8/128 W_11`, `75/2^{15}`)** | `10,483,087,575 / 2^{101}` | **`-67.712655`** | **`+6.605` bits** (`vs -74.317351`) |
| **12-Carrier Unfiltered (`All 128/128 W_11`, `1341/2^{20}`)** | `187,437,605,841 / 2^{106}` | **`-68.552381`** | **`+5.765` bits** (`0/128` dead `σ_0(W_11)` classes!) |
| **Row 28 (`Δσ_1(W_{26}) = -ΔW_{12}`)** | `1 / 8` (`16/128` uniform across all 8 signs) | **`-3.000000`** | **`+0.830` bits** (`vs 9/128`) |
| **Pair-A `F_9(W_9)` Zero-Borrow Surface (`W_9 = A - B`)** | `2^{16}` free `A` × `2^{19}` zero-borrow `B` (`2^{-10.0}` total `F_9`) | **`65,536 A_0/CV`, `2^{-10.0}` `F_9`** | **`64×` larger** (`32× A_0 × 2× F_9`) |

Combined with the verified Double-Claw v5.3 online gate efficiency (`86.084` bits on `b = 30`'s `2^{-74.317}` tail = `+11.767` bits overhead, before `b = 31`'s unlocked `A_2[30]` twin `S_{15}`-sharing and `64×` `F_9` savings), any concrete full-schedule `CORE_31-NAF5` core immediately yields a **`~78.8–79.5`-bit (`< 2^{80}`)** 39-round SHA-256 Standard-IV collision attack.

---

## 2. Exact Structural Theorems & Causal Invariants Discovered

1. **Fixed-Base `K_31-NAF5` Is `UNSAT` at `Steps 8..17` (`< 0.40 s` across all `8/8` `ΔW_9` signs):**
   - Minimal UNSAT core: `{dE14, dT1_8, dT1_9, dT1_17, step8, step9, step13, step15, step16, step17}`. Fixing concrete back-end base words locks `(A_{11..13}, B_{11..13})` and `ΔE_{13}` rigidly, contradicting Step 9's sparse `ΔA_9`. One **must** target the *base-free* `K_31-NAF5` Step-17 equivalence class.
2. **Mandatory 1-Bit Causal Row-18 Requirement (`A_{17}[31] == A_{16}[31]`):**
   - Because `B_{16}[31] == A_{16}[31]` (`xA_{16} = \texttt{0x06020000}`), whenever `A_{17}[31] \ne A_{16}[31]`, flipping bit 31 of `A_{18}` (`ΔA_{18} = H = 2^{31}`) flips `Maj(A_{18}, A_{17}, A_{16})[31]` with probability **1**, injecting `±H` into Row 18 and destroying **100%** of tail collisions! Adding `A_{17}[31] == A_{16}[31]` restores exact `S_{19} = 2^{-15.000}`, `S_{20|19} = 2^{-11.000}`, and the full `2^{-67.712655}` 12-carrier tail.
3. **Exact `r = 14..15` Weight & Boundary Theorems for `K_31-NAF5`:**
   - Under `A_{17}[31] == A_{16}[31]`, `ΔMaj_{18}[31] == 0` identically, so **`ΔA_{14} == 0` is provably `UNSAT`** (whereas `ΔA_{14} = H` with `1` active bit is exact).
   - Because `Σ_1(xE_{17}) = \texttt{0x800000a9}` is active at bits `{0, 3, 5, 7, 31}`, `ΔE_{14} == 0` forces `hw(xE_{15}) \ge 6` (`hw(xE_{15}) \le 5` proved `UNSAT` in `< 1.1 s` across all schedule pairs), whereas allowing `xE_{14} = \texttt{0x000000a8}` (`3` bits) unlocks the exact mathematical minimum **`hw(xE_{15}) = 2`** (`hw(xE_{15}) \le 1` proved `UNSAT` in `0.25–0.56 s`).
4. **Complete 39-Round Zero-Carry Linear Schedule Identity (`XM = \texttt{0x14044aa8}`):**
   - For `b = 31`, `M_9 = σ_0(H) = \texttt{0x11002000}` and `M_{12} = σ_1(H) = \texttt{0x00205000}` satisfy the exact bit-level coincidence:
     $$\sigma_1(M_9) = \sigma_0(M_{12}) = \texttt{0x14044aa8} \quad (\text{hw} = 9).$$
   - All `512/512` zero-carry signed sums on `XM = \texttt{0x14044aa8}` lie in the exact intersection `ΔW_{11} = -Δσ_1(W_{16}) = -Δσ_0(W_{12})` (`dW_{18} = dW_{27} = 0`), remain `100%` compatible with `xW_{16} = M_9 \land Δσ_0(W_{16}) = -Z` (`dW_{31} = 0`) and `Δσ_0(W_{17}) = -ΔW_9 \land Δσ_1(W_{17}) = -ΔW_{12}` (`dW_{32} = dW_{19} = 0`), and eliminate ~7,000 Tseitin subtractor variables!
5. **Two-Wall Stage-1 Realizability Obstruction & `Bridge(10 <-> 14)` Causal Hard Core:**
   - **Wall 1 (`0.01 s` `diff_only` UNSAT):** Decoupled Stage-1 Pure-SD trails (`S0`/`S1` treated as free signs on active bits + unshared 3-round `Ch`/`Maj` tables) fail concrete pair realizability in `0.01 s` across `14/14` sparse trails (`hw = 84..153`) even without base-value `A`/`E` adders or schedule `W` coupling.
   - **Wall 2 (`0.09 s` `base_A` cross-lane parity UNSAT):** Sharing concrete `(X, Y)` bits across `S0, S1, Ch, Maj` on 5-term ternary `(P, N)` adders yields `diff_only`-exact zero-carry `(XM, M12)` spines in `16.9–22.8 s`, which then fail lane-L `E_r = A_r + A_{r-4} - \Sigma_0(A_{r-1}) - \mathrm{Maj}(A_{r-1..r-3})` (`r = 12..17`) in `0.09–0.21 s` because active signed bits of `E_{12..17}` lock ~40 carry-coupled `A`-parities.
   - **Causal Split at `r = 12` & `Bridge(10 <-> 14)`:** Solving `r = 12..18` with `W_{16}` (`xW_{16} = M_9, \Delta W_{31} = 0`), `W_{17}` (`\Delta W_{32} = 0`), and `Bridge(11 <-> 15)` (`\Delta E_{15} - \Delta\Sigma_1(E_{14}) - \Delta\mathrm{Ch}_{15} + \Delta\mathrm{Maj}_{11} = 0`) succeeds in **`0.73–7.36 s`** (`hw(xA_9) = 10`, `\mathrm{NAF}(\Delta E_{11}) \le 4`), isolating the single 4-round feedback bottleneck **`Bridge(10 <-> 14)`**:
     $$\Delta \mathrm{Ch}(E_{13}, E_{12}, E_{11}) - \Delta \mathrm{Maj}(A_9, A_8, E_{11} + C_7) \equiv \Delta E_{14} - \Delta \Sigma_1(E_{13}) + \Delta \Sigma_0(A_9) \pmod{2^{32}}.$$
6. **Zero-Cliff Signed-NAF + `GF(2)` LNS Inside the Satisfying Manifold (`unaf_cost = 7`, `21/21` `GF(2)` Parities Closed):**
   - Starting *inside* the concrete `9/9` manifold (where all three bridges `9<->13`, `10<->14`, `11<->15` already hold) and replacing 2's-complement XOR schedule distance (which creates a false 5-bit sign-extension cliff across `-2^{28}`) with the unified signed-digit objective $\mathrm{NAF}(\Delta W_{19}) + w_{12,\mathrm{zc3}} + xm_{9,\mathrm{gf2}} + \mathrm{NAF}(\Delta W_{18})$ drove 39-round schedule defects down to **`7`** (`core31_naf5_pairA_unaf07_xm9_hw118.json`, `hw = 118`), closing **all `21/21` `GF(2)` & zero-carry parities (`xW_{16}=M_9`, `\Delta W_{31}=0`, `\Delta W_{32}=0`, `w_{12,\mathrm{zc3}}=0`, and `9/9` `XM` parities = `0`)** with only `\Delta W_{19} = -2^{22}` (`\mathrm{NAF}=1`) and `\mathrm{NAF}(\Delta W_{18}) = 6` (`\texttt{0x802202c0}`) left!

7. **Unlocking `free_A1011` (`+65b` Density), Exact Modular `W[12]`, & `S > 14` Carry-Expanded `xE_{17}` Without Breaking `< 2^{80}`:**
   - Locking `A_{10} = B_{10}` and `A_{11} = B_{11}` + strict zero-carry `xW_{12} = M_{12}` on a single `S = \mathrm{hw}(xE_{17}) + \mathrm{hw}(\Sigma_1(xE_{17})) = 10` mask starves expected solution density in Lamb's 18-equation carry-TM atlas (`\log_2 \mathbb{E}[\#\text{sols}] \approx -114`).
   - **Zero-online-cost (`0.000b`) relaxations (`naf5_freeA1011_modW12_modBack_pair{A,B}_q4bp`):** Double-Claw (`Steps 0..8`) only reads `S_7` and `(ΔA_8, ΔE_8) = (H, H)`, and the `Steps 18..38` tail never reads `xA_{10}, xA_{11}, xW_{12}, xA_{14}, xE_{14}, xE_{15}`! Unlocking `B_{10} \ne A_{10}` and `B_{11} \ne A_{11}` (`+65b` density, dissolving `Bridge(10 <-> 14)` and `Bridge(11 <-> 15)`), relaxing `W_{12}` to exact modular `ΔW_{19} = ΔW_{12} + Δσ_1(W_{17}) = 0` and `ΔW_{27} = Δσ_0(W_{12}) + ΔW_{11} = 0` (just as `CORE_351` carries in `W_{12}`, keeping `xW_{16} = M_9` so `0/128` dead `W_{11}` classes and Row 28 `1/8` are untouched), and freeing modular carries on `(A_{14}, E_{14}, E_{15}, A_{16})` preserves the **`2^{-67.712655}` tail with `0.000` bits loss**.
   - **Crossing `S > 14` with `100%` (`30/30`) tail survival (`naf5_freeA1011_modW12_{carryE17,s16plus}_pairA_q4bp`):** Replacing `xE_{17} = \texttt{0x01084801}` (`S = 10`) with modular `F_{17} = E_{17} + \texttt{0x00f7b7ff}` constrained only to avoid `Y_3 \cup xE_{16} = \texttt{0x003022c0}` (`\mathrm{hw}(xE_{17}) \le 8`) admits **`30` carry masks across `S \in \{10, 12, 14, 16, 18, 20, 22\}` (`24` masks at `S \ge 16`, `0/30` dead tail masks)**, with `S = 16` (`\texttt{0x0308c801}`, `\texttt{0x0108c803}`) costing just **`+2.000` bits** (`< 2^{80}` end-to-end!).

---

## 3. Directory Contents & Quick Start

| Path | Description |
|---|---|
| [`schedules/`](schedules/) | **3 concrete 39-round `b = 31` FIPS-180-4 zero-carry schedule pairs** (`support = [8,9,10,11,12,16,17,24,26]`, `qf=8, qt=12`, **`tot_xor = 25`**, `dW_{24} = +0x06020000`, `dW_{26} = 2^{31}`, `hw(ΔW_{11}) = 9` `0x0c044558`) across Pair-A, `shl1(Table 10)`, and Pair-B |
| [`partial_witnesses/`](partial_witnesses/) | **6 concrete `Steps 8..17` (`9/9`, `ΔS_7 = 0`) `CORE_31-NAF5` witnesses** verified bit-exact against FIPS-180-4 (`core31_naf5_pairA_unaf07_xm9_hw118.json` w/ **`21/21` `GF(2)` parities closed & `unaf_cost = 7`**, `xm1_hw108.json` at **`hw = 108`**, `xm1_hw118.json`, `sdef7_hw123.json`, `pairA_w17w10_hw122.json`, `pairB_w17w10_hw121.json`) |
| [`signed_trails/puresd_b31_ultrasparse.json`](signed_trails/puresd_b31_ultrasparse.json) | **4 ultra-sparse `Steps 8..18` signed-difference `{0, +, -}` characteristics**, reaching **`hw = 84`** on both `K_31-NAF5` (`naf5c_m60_s1`, sparser than MNS13 Table 10's `89`!) and `K_31-ROTL1` |
| [`build_r39_b31_naf5_q4bp.py`](build_r39_b31_naf5_q4bp.py) | Standalone Quotient-4BP (`c quotient_model 1`) + bit-cancelled `FastCNF` emitter & verifier for **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** (`>= 8ecb7db`), including high-density **`free_A1011` + modular-`W[12]` + `modBack` / `s16plus`** targets |
| [`lns_b31_naf_schedule.py`](lns_b31_naf_schedule.py) | Zero-cliff signed-NAF + `GF(2)` Quotient-4BP (`c quotient_model 1`) LNS ratchet engine (`--free-a1011 --modular-w12`, pre-wired with `shaman >= 8ecb7db` `--gauss` flags & randomized `--base-seed`) |
| [`finish_b31_sfs.cpp`](finish_b31_sfs.cpp) | Standalone C++17 39-step SHA-256 SFS collision witness finisher (`>= 12` 39-step collisions, 64-step distinct, in `< 1 s` once a schedule-closed core lands) |
| [`verify_r39_b31_atlas.py`](verify_r39_b31_atlas.py) | Fast (`~13 s`), zero-dependency stdlib verifier checking all schedules, concrete `9/9` witnesses, exact 12-carrier `Fraction` tail, `64×` `F_9` surface, Pure-SD trails, Quotient-4BP `selftest`, and C++17 compilation |

### Run Verification & Emit Native `shaman` (`>= 8ecb7db`) Quotient-4BP CNFs

> **Important (`shaman` version & flags):** Requires **`0xplemonade/shaman >= 8ecb7db`** (earlier `b0d433f` false-UNSATs `c q_const` on `c quotient_model 1` CNFs). Use **`--gauss`** (activates native `GF(2)` Gaussian elimination on `c q_s0`/`c q_s1` lines), `--set congruence=1`, `--carry-knife=5`, `--diff-phase`, `--set stabilizeonly=1`, `--set rephase=0`, and `--share=10` (multi-thread) or `--keep=8` (1T).

```bash
# 1. Verify all b=31 artifacts, 12-carrier exact rational tail, and 64x F9 surface:
python3 -B sha256/r39_b31_k31_naf5/verify_r39_b31_atlas.py

# 2. Emit ready-to-solve Quotient-4BP CNFs (high-density free_A1011 + modular-W12 + S>=16 + Goldilocks):
python3 -B sha256/r39_b31_k31_naf5/build_r39_b31_naf5_q4bp.py emit ./b31_q4bp_out

# 3a. Recommended flagship attack (free_A1011 + modular W[12] + modular r=14..16 back-carries, 0.000b tail loss; passes shaman model check with 0 not implied):
shaman --model --threads=16 --share=10 \
  --gauss --set congruence=1 --carry-knife=5 \
  --diff-phase --set stabilizeonly=1 --set rephase=0 \
  ./b31_q4bp_out/naf5_freeA1011_modW12_modBack_pairA_q4bp.cnf | tee solver.out

# 3b. S >= 16 carry-expanded E[17] variant (crosses Lamb's S > 14 threshold, +2.000b tail cost, still < 2^80):
shaman --model --threads=16 --share=10 \
  --gauss --set congruence=1 --carry-knife=5 \
  --diff-phase --set stabilizeonly=1 --set rephase=0 \
  ./b31_q4bp_out/naf5_freeA1011_modW12_s16plus_pairA_q4bp.cnf | tee solver_s16.out

# 3c. Or attack inside the concrete 9/9 manifold from `unaf07` via free_A1011 + modular-W[12] Quotient-4BP LNS:
python3 -B sha256/r39_b31_k31_naf5/lns_b31_naf_schedule.py run \
  --solver shaman --free-a1011 --modular-w12 --allow-uphill \
  --threads 8 --seconds 600 --out-dir ./b31_lns_out

# 4. Verify SAT model & generate >= 12 full 39-step FIPS-180-4 SFS collision pairs in < 1 s:
python3 -B sha256/r39_b31_k31_naf5/build_r39_b31_naf5_q4bp.py verify \
  ./b31_q4bp_out/naf5_freeA1011_modW12_modBack_pairA_q4bp.varmap.json solver.out
g++ -O3 -std=c++17 -Wall -Wextra sha256/r39_b31_k31_naf5/finish_b31_sfs.cpp -o finish_b31_sfs
./finish_b31_sfs solver.core31.txt 12
```

---

## 4. Extended Sub-$2^{80}$ Families, Pure-Kernel Lean 4 Proofs & Open Collaborative Roadmap

See **[`SUB80_FAMILIES_AND_PLAN.md`](SUB80_FAMILIES_AND_PLAN.md)** for our complete catalog of **7 R=39 & R=40 families**, exact proven dead ends/traps (including Round-43 `b=31, s=8` `S <= 22..38` density calibration), and our 4-track open plan to break `< 2^{80}`:

| Asset | Description |
|---|---|
| [`SUB80_FAMILIES_AND_PLAN.md`](SUB80_FAMILIES_AND_PLAN.md) | Full family catalog (`190324_W12_E18Z`, `K_31-NAF5+2`, `b=31` H-Flip, `K_31-CH18-V5` `2^{-62.77}`, `Z2BIT` `2^{-54.37}..2^{-60.37}`, `b=29 +H29`, `K_30-NAF6`, 40R `Z1819` portability), proven traps, and 4-track open plan |
| [`proofs/`](proofs/) | **24 standalone pure-kernel Lean 4 proof modules** (`0 sorry`, `0 bv_decide`, `0 native_decide`, `0` custom axioms) covering all R=39 families, obstructions, and concrete 39R SFS witness |
| [`../r40/proofs/`](../r40/proofs/) | **5 additional pure-kernel Lean 4 modules** (`Sha256R40QuotientAndObstructions`, `Wild4_R40_K29_Z1819`, `Sha256R40Z1619AndFreeW12Laws`, `Wild5_ClassZ_S7_R40`, `Wild8_W16DichotomyAndBlock2Bijection`) |
| [`build_r39_hflip_and_b29_q4bp.py`](build_r39_hflip_and_b29_q4bp.py) | Standalone compact constant-folded + column-canceling Quotient-4BP+QS CNF emitter for `b=31` H-Flip (`4` targets, `~13.9k` vars, DRAT-verified w/ Wave-12 `QS`) and `b=29 +H29` (`~13.5k` vars) |
| [`specs/`](specs/) | `6` GPU-DPLL / VRAM-beam `.spec` files (`b31` H-Flip `hwE15=1`/`01094801`/`01094841`/`010a4801`, `b29` `K29-NAF5`, `b30` `K30-NAF6`) |

