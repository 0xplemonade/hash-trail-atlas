/-!
# Sha256R39B31V86CapsV7Score — exact-integer `B_win` / `G_WIN` / `B_total` ledger of Double-Claw `v8.6`

Pure-kernel Lean 4 (core only).  Backs the live Yukon submission
`adf463d1-c4af-4746-96d3-79db13648ff7` (score `time_log2 = 83.079912798927`).

Attribution: Dariia Porechna (`@dariolina`, valid Yukon submission `ef0e26f8-c821-488c-9326-8eaf0b223028`)
for the `K_31-NAF5` schedules; Lamb (`@lamb356`), Devon Jonte, Li et al. (`ePrint 2026/1120`) and
CyberAxe (`@Jbenisek`) for the lines of work this engine builds on.

Inputs: the `eval_4hi_b25` / `eval_4hi_b24` sections of the engine receipt, the offline-gate total and
`D_DENOM = 59073` of the exact audit script, and the shipped constant
`static const u256_t G_WIN_256 = { .v = { 0x44ce5d3cfa52a926ULL, 0, 0, 0 } }`.

* §1 `eval_4hi_b25` vs `eval_4hi_b24` per-sweep gate decomposition (`121,747,506,580` vs `123,195,697,400`,
  saving `1,448,190,820` gates per sweep).
* §2 Y24-Fused dominance.
* §3 The shipped outer-driver ledger: `B_win_ship = 121,747,506,580 + 4,546 = 121,747,511,126`,
  `G_WIN`, `B_pre`, `B_total = G_WIN * B_win_ship + B_pre`.
* §4 The score `time_log2 = log2 (B_total / D)` with `D = 59,073` lies strictly in `(2^83, 2^83.08)`.
  The literal statement `2^83 < B_total < 2^83.08` is *false* (`B_total ≈ 2^98.93`); both are machine-checked.
* §5 Label check of the `2.33σ` yield bound.

No `sorry`, no custom axiom; every proof is a kernel `decide` / `omega` on exact integers.
-/
namespace Sha256R39B31V86CapsV7Score

/-! ## §1  `B_win` decomposition (b25 default build vs b24 build) -/
def prim25   : Nat := 111497458754
def cfgSc25  : Nat := 6512457687
def cfg1h25  : Nat := 3468976295
def frame    : Nat := 267539716      -- identical in both modes
def tgt      : Nat := 1074128        -- 16 target compressions, identical in both modes
def prim24   : Nat := 111199726845
def cfgSc24  : Nat := 7839928806
def cfg1h24  : Nat := 3887427905

def Bwin25 : Nat := 121747506580
def Bwin24 : Nat := 123195697400

theorem Bwin25_decomp : prim25 + tgt + cfgSc25 + cfg1h25 + frame = Bwin25 := by decide
theorem Bwin24_decomp : prim24 + tgt + cfgSc24 + cfg1h24 + frame = Bwin24 := by decide

/-- `eval_4hi_b25 < eval_4hi_b24` strictly. -/
theorem b25_strictly_cheaper : Bwin25 < Bwin24 := by decide
/-- The exact saving, in gates per sweep. -/
theorem b25_saving : Bwin24 - Bwin25 = 1448190820 := by decide

/-- Decomposition of the saving: b25 *adds* primitive gates (+297,731,909: the in-vector `bd25` term)
    but removes 1,327,471,119 + 418,451,610 config-mux gates (FINB25 counter/LFSR + byte-stage muxes). -/
theorem b25_saving_decomp :
    prim25 - prim24 = 297731909 ∧ cfgSc24 - cfgSc25 = 1327471119 ∧ cfg1h24 - cfg1h25 = 418451610 ∧
    (cfgSc24 - cfgSc25) + (cfg1h24 - cfg1h25) - (prim25 - prim24) = Bwin24 - Bwin25 := by decide
theorem b25_adds_primitives : prim24 < prim25 := by decide

/-! ## §2  Y24-Fused dominance (`track3a_y24_ab`) -/
def unfused25 : Nat := 124040131000
def unfused24 : Nat := 125488321820
def d_s3b   : Nat := 1423872000
def d_bp128 : Nat := 281610240
def d_bpwe  : Nat := 503101440
def d_frame : Nat := 77811300
def d_hdr   : Nat := 6229440
def d_net   : Nat := 2292624420

theorem y24_delta_sum : d_s3b + d_bp128 + d_bpwe + d_frame + d_hdr = d_net := by decide
theorem y24_fused_b25 : Bwin25 + d_net = unfused25 := by decide
theorem y24_fused_b24 : Bwin24 + d_net = unfused24 := by decide
/-- `B_win_fused < B_win_unfused` in BOTH modes, with the same exact gap. -/
theorem y24_strict_dominance : Bwin25 < unfused25 ∧ Bwin24 < unfused24 ∧
    unfused25 - Bwin25 = unfused24 - Bwin24 := by decide
/-- fused-b25 beats every other (fused/unfused × b24/b25) combination. -/
theorem best_of_four : Bwin25 < Bwin24 ∧ Bwin25 < unfused25 ∧ Bwin25 < unfused24 := by decide

/-! ## §3  Shipped outer-driver ledger: `B_win_ship`, `G_WIN`, `B_pre`, `B_total` -/

/-- The outer driver adds 4,546 gates per sweep on top of the `eval_4hi_b25` sweep. -/
def outerDriver : Nat := 4546
/-- The shipped per-sweep `B_win`, as the sum of the five shipped components
    `prim + tgt + cfgSc + cfg1h + frame` (the primitive and config components include the outer driver). -/
def primShip   : Nat := 111497462522
def cfgScShip  : Nat := 6512458455
def cfg1hShip  : Nat := 3468976305
def BwinShip   : Nat := 121747511126

theorem BwinShip_decomp : primShip + tgt + cfgScShip + cfg1hShip + frame = BwinShip := by decide
theorem BwinShip_eq_b25_plus_driver : Bwin25 + outerDriver = BwinShip := by decide
/-- Component-wise driver cost: `3768 + 0 + 768 + 10 + 0 = 4546`. -/
theorem driver_components :
    primShip - prim25 = 3768 ∧ cfgScShip - cfgSc25 = 768 ∧ cfg1hShip - cfg1h25 = 10 ∧
    (primShip - prim25) + (cfgScShip - cfgSc25) + (cfg1hShip - cfg1h25) = outerDriver := by decide
theorem BwinShip_val : BwinShip = 121747511126 := by decide
/-- The shipped (outer-driver) sweep is still strictly cheaper than the b24 build. -/
theorem ship_beats_b24 : BwinShip < Bwin24 ∧ Bwin24 - BwinShip = 1448186274 := by decide

def D : Nat := 59073
def Bpre : Nat :=
  232477700097579482165018624 + 462081715674807674077184 + 3547328187520874708992 +
  7494925723030781952 + 1732093841562927104 + 221708011720054669312 + 3303706820608 +
  453937478165844653017856 + 2896185794697543346176 + 2333550974708530148352 +
  56604752299550393361408 + 3541832309439033901056 + 2361221539626022600704 +
  14130435151199479001088 + 14130435151200883048448

theorem Bpre_val : Bpre = 233493495967862665607428864 := by decide

def G : Nat := 4958002756260636966
theorem G_hex : G = 0x44ce5d3cfa52a926 := by decide
theorem G_val : G = 4958002756260636966 := by decide
theorem G_fits_u64 : G < 2^64 := by decide

/-- The shipped total: `B_total = G_WIN * B_win_ship + B_pre`. -/
def Btot : Nat := G * BwinShip + Bpre
theorem Btot_val : Btot = 603857989226548427839539312580 := by decide
theorem D_val : D = 59073 := by decide

/-- The ledger rows of the receipt, recomputed with the shipped `B_win_ship` (exact). -/
theorem ledger_rows :
    (4865142885035456882 * BwinShip + Bpre = 592552531021401888311395697996) ∧   -- live mu_hat
    (4920633353111699690 * BwinShip + Bpre = 599308357400901207394653179804) ∧   -- Poisson99
    (4958002756260636966 * BwinShip + Bpre = 603857989226548427839539312580) ∧   -- shipped
    (4963527876396964385 * BwinShip + Bpre = 604530658851818436921020676374) := by decide  -- Student-t99

/-- `G_WIN` is strictly increasing in the yield-bound row order used by the receipt. -/
theorem G_order : 4865142885035456882 < 4920633353111699690 ∧ 4920633353111699690 < 4958002756260636966 ∧
    4958002756260636966 < 4963527876396964385 := by decide

/-! ## §4  The `2^83 .. 2^83.08` sandwich -/

/-- Disproof of the literal claim `2^83 < B_total < 2^83.08`: `B_total` lies in `(2^98, 2^99)`. -/
theorem literal_claim_false_lower : 2^98 < Btot := by decide
theorem literal_claim_false_upper : Btot < 2^99 := by decide
theorem literal_claim_false : ¬ (Btot < 2^84) := by decide

set_option exponentiation.threshold 40000 in
/-- Correct statement (what `time_log2` actually is): `2^83 < B_total / D < 2^83.08`, in exact integer
    form (no division, no logarithms):
      - `83.08 = 2077 / 25`      → `B_total^25 < D^25 * 2^2077`
      - `83.0799 < 34312 / 413`  → `D^413 * 2^34312 < B_total^413`  -/
theorem score_gt_83 : 2^83 * D < Btot := by decide
set_option exponentiation.threshold 40000 in
theorem score_lt_83_08 : Btot^25 < D^25 * 2^2077 := by decide
set_option exponentiation.threshold 40000 in
theorem score_gt_83_0799 : D^413 * 2^34312 < Btot^413 := by decide
theorem lower_frac_gt_83_0799 : 830799 * 413 < 34312 * 10000 := by decide
theorem upper_frac_eq_83_0800 : 2077 * 400 = 830800 := by decide

set_option exponentiation.threshold 40000 in
/-- Combined bracket: `2^83 < B_total / D < 2^83.08` as one exact statement
    (the first conjunct is `2^83 * D < B_total`, the second the 25th-power form of `< 2^(2077/25)`). -/
theorem score_bracket : 2^83 * D < Btot ∧ Btot^25 < D^25 * 2^2077 := by decide

/-- The shipped score `83.079912798927` lies inside the bracket: with `s = 83079912798927 / 10^12`,
    `83 < s < 83.08` (so `B_total / D = 2^s` is consistent with the bracket). -/
theorem shipped_score_in_bracket : 83 * 10^12 < 83079912798927 ∧ 83079912798927 < 83080000000000 := by decide

set_option exponentiation.threshold 40000 in
/-- Versus the accepted `v8.1` score `84.315742259832`: `B_total / D < 2^84.28 < 2^84.3157`, strictly. -/
theorem beats_v81 : Btot^25 < D^25 * 2^2107 := by decide
theorem v81_frac_lt : 2107 * 400 < 843157 := by decide

/-! ## §5  Label check of the `2.33σ` bound (exact rationals, scaled by `10^8`)
    reported `mu_lcb = 1140.138438`, `mu_hat = 1161.9`, `SE = 9.354388`:  `z_used = (mu_hat - mu_lcb) / SE`. -/
def muHat : Nat := 1161900000 * 100          -- 1161.9 × 10^8
def seN   : Nat := 935438800                 -- 9.354388 × 10^8
def muLcb : Nat := 114013843800              -- 1140.138438 × 10^8
/-- `z_used < 2.33`: the shipped bound is the 99% normal quantile 2.3263…, slightly less conservative
    than a literal `2.33σ`. -/
theorem lcb_is_below_233_sigma : (muHat - muLcb) * 100 < 233 * seN := by decide
theorem lcb_is_above_232_sigma : 232 * seN < (muHat - muLcb) * 100 := by decide

/-! ## Axiom audit (every public theorem) -/
#print axioms Bwin25_decomp
#print axioms Bwin24_decomp
#print axioms b25_strictly_cheaper
#print axioms b25_saving
#print axioms b25_saving_decomp
#print axioms b25_adds_primitives
#print axioms y24_delta_sum
#print axioms y24_fused_b25
#print axioms y24_fused_b24
#print axioms y24_strict_dominance
#print axioms best_of_four
#print axioms BwinShip_decomp
#print axioms BwinShip_eq_b25_plus_driver
#print axioms driver_components
#print axioms BwinShip_val
#print axioms ship_beats_b24
#print axioms Bpre_val
#print axioms G_hex
#print axioms G_val
#print axioms G_fits_u64
#print axioms Btot_val
#print axioms D_val
#print axioms ledger_rows
#print axioms G_order
#print axioms literal_claim_false_lower
#print axioms literal_claim_false_upper
#print axioms literal_claim_false
#print axioms score_gt_83
#print axioms score_lt_83_08
#print axioms score_gt_83_0799
#print axioms lower_frac_gt_83_0799
#print axioms upper_frac_eq_83_0800
#print axioms score_bracket
#print axioms shipped_score_in_bracket
#print axioms beats_v81
#print axioms v81_frac_lt
#print axioms lcb_is_below_233_sigma
#print axioms lcb_is_above_232_sigma

end Sha256R39B31V86CapsV7Score
