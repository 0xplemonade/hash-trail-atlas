/-!
# Sub80Frontier.lean  — machine-checked frontier & Wave-7 invariants for the `< 80.00 g` target

Lean 4.35.0, core library only (no Mathlib), NO `sorry`, NO custom `axiom`, NO `native_decide`,
NO `bv_decide`.  Every theorem is closed by `decide`/`omega`/`simp`/`rfl`, so `#print axioms`
shows only the Lean-core axioms (`propext`, `Quot.sound`, at most `Classical.choice`).

Scoring contract modelled (`collision-gates-v3`, `caps-v7`):
    time_log2 = log2( (G_WIN * B_win + B_pre) / D ),  D = 59073,
    G_WIN     = ceil( ln(1/0.61) / (W * p_tail) ),      (p_succ = 0.39)
    W         = S17* hits per sliding window (2.33-sigma LCB), B_win = gates per window.
`time_log2 < 80`  <=>  `G_WIN * B_win + B_pre < 2^80 * D`           (definition `Below80`).

The only facts Lean cannot see are two numeric enclosures that are inputs, not axioms:
  * ln(1/0.61)    in [0.49429, 0.49430]        (mpmath certificate in REPORT.md)
  * 2^(-u/100)    in [rlo/10^6, rhi/10^6]      (PROVED here exactly: `rlo^100 * 2^u <= 10^600 <= rhi^100 * 2^u`)
They enter the theorems as explicit hypotheses `hL`, `hr`, so each theorem is a statement about EVERY
rational inside the enclosure, hence about the true real constants.
-/
namespace Sub80

def D : Nat := 59073
def Bpre : Nat := 2 ^ 60            -- >= every B_pre used (2^52 deterministic, 2^60 offline SAT cap)
def T80 : Nat := 2 ^ 80 * D          -- threshold: Below80 <=> cost < T80

/-- ceiling division -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

theorem cdiv_le_iff {a b k : Nat} (hb : 0 < b) : cdiv a b ≤ k ↔ a ≤ k * b := by
  unfold cdiv
  have h1 : (a + b - 1) / b ≤ k ↔ (a + b - 1) / b < k + 1 := by omega
  rw [h1, Nat.div_lt_iff_lt_mul hb, Nat.add_mul, Nat.one_mul]
  omega

theorem le_cdiv_mul {a b : Nat} (hb : 0 < b) : a ≤ cdiv a b * b :=
  (cdiv_le_iff hb).1 (Nat.le_refl _)

theorem cdiv_mono {a a' b b' : Nat} (hb' : 0 < b') (ha : a ≤ a') (hb : b' ≤ b) :
    cdiv a b ≤ cdiv a' b' := by
  have hbpos : 0 < b := Nat.lt_of_lt_of_le hb' hb
  rw [cdiv_le_iff hbpos]
  have h := le_cdiv_mul (a := a') hb'
  have h2 : cdiv a' b' * b' ≤ cdiv a' b' * b := Nat.mul_le_mul_left _ hb
  omega

/-- G_WIN for L = Ln/10^5, W = Wn/10^4, p = (rn/10^6) * 2^(-e0):
    L/(W p) = Ln * 10^4 * 10^6 * 2^e0 / (10^5 * Wn * rn). -/
def Gwin (e0 Ln Wn rn : Nat) : Nat := cdiv (Ln * 10 ^ 10 * 2 ^ e0) (10 ^ 5 * Wn * rn)

/-- total cost model -/
def cost (G B : Nat) : Nat := G * B + Bpre

def Below80 (G B : Nat) : Prop := cost G B < T80

/-- exact enclosure of 2^(-u/100) by rn/10^6 (pure Nat arithmetic) -/
def Enc (u rlo rhi : Nat) : Prop := rlo ^ 100 * 2 ^ u ≤ 10 ^ 600 ∧ 10 ^ 600 ≤ rhi ^ 100 * 2 ^ u

set_option exponentiation.threshold 700 in
theorem enc27 : Enc 27 829319 829320 := by unfold Enc; decide
set_option exponentiation.threshold 700 in
theorem enc28 : Enc 28 823591 823592 := by unfold Enc; decide
set_option exponentiation.threshold 700 in
theorem enc19 : Enc 19 876605 876606 := by unfold Enc; decide
set_option exponentiation.threshold 700 in
theorem enc20 : Enc 20 870550 870551 := by unfold Enc; decide
set_option exponentiation.threshold 700 in
theorem enc70 : Enc 70 615572 615573 := by unfold Enc; decide
set_option exponentiation.threshold 700 in
theorem enc71 : Enc 71 611320 611321 := by unfold Enc; decide

/-- monotonicity of G_WIN: larger L, smaller p => larger G -/
theorem Gwin_mono {e0 L L' Wn r r' : Nat} (hW : 0 < Wn) (hr' : 0 < r')
    (hL : L ≤ L') (hr : r' ≤ r) : Gwin e0 L Wn r ≤ Gwin e0 L' Wn r' := by
  unfold Gwin
  apply cdiv_mono
  · have : 0 < 10 ^ 5 * Wn := Nat.mul_pos (by decide) hW
    exact Nat.mul_pos this hr'
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL)
  · exact Nat.mul_le_mul_left _ hr

theorem cost_mono_G {G G' : Nat} (B : Nat) (h : G ≤ G') : cost G B ≤ cost G' B := by
  unfold cost
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

/-! ## Part (a)  — the `< 80.00 g` threshold theorem (D = 59073, p_succ = 0.39) -/

def B86 : Nat := 121747506580      -- audited v8.6 B_win (g / sliding window)
def B87 : Nat := 85670000000       -- Wave-7 P1+P2 "v8.7" projection (NOT built; stated as parameter)
def Wn  : Nat := 11401384          -- W_233sigma = 1140.1384 S17* / SW  (v8.6 live LCB, E8-SUPER #2)
def T82 : Nat := 2 ^ 82 * D
def T83 : Nat := 2 ^ 83 * D
def T84 : Nat := 2 ^ 84 * D

-- tail 2^-73.276010 lies between 2^-73.27 (rn <= 829320) and 2^-73.28 (rn >= 823591)

/-- v8.6 at tail -73.276010: time_log2 is in [83,84), i.e. NOT below 80 (best AND worst case of the enclosure). -/
theorem v86_band_all (Ln rn : Nat) (hL1 : 49429 ≤ Ln) (hL2 : Ln ≤ 49430)
    (hr1 : 823591 ≤ rn) (hr2 : rn ≤ 829320) :
    T83 ≤ cost (Gwin 73 Ln Wn rn) B86 ∧ cost (Gwin 73 Ln Wn rn) B86 < T84 := by
  have hlo : cost (Gwin 73 49429 Wn 829320) B86 ≤ cost (Gwin 73 Ln Wn rn) B86 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL1 hr2)
  have hhi : cost (Gwin 73 Ln Wn rn) B86 ≤ cost (Gwin 73 49430 Wn 823591) B86 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL2 hr1)
  have e1 : T83 ≤ cost (Gwin 73 49429 Wn 829320) B86 := by unfold T83 cost Gwin cdiv Wn B86 D Bpre; decide
  have e2 : cost (Gwin 73 49430 Wn 823591) B86 < T84 := by unfold T84 cost Gwin cdiv Wn B86 D Bpre; decide
  exact ⟨Nat.le_trans e1 hlo, Nat.lt_of_le_of_lt hhi e2⟩

theorem v86_not_below80 (Ln rn : Nat) (hL1 : 49429 ≤ Ln) (hL2 : Ln ≤ 49430)
    (hr1 : 823591 ≤ rn) (hr2 : rn ≤ 829320) : ¬ Below80 (Gwin 73 Ln Wn rn) B86 := by
  have h := (v86_band_all Ln rn hL1 hL2 hr1 hr2).1
  have h83 : T80 ≤ T83 := by unfold T80 T83; decide
  unfold Below80
  omega

/-- v8.7 (P1+P2, 85.67 B) at tail -73.276010: time_log2 in [82,83) — still NOT below 80. -/
theorem v87_band_all (Ln rn : Nat) (hL1 : 49429 ≤ Ln) (hL2 : Ln ≤ 49430)
    (hr1 : 823591 ≤ rn) (hr2 : rn ≤ 829320) :
    T82 ≤ cost (Gwin 73 Ln Wn rn) B87 ∧ cost (Gwin 73 Ln Wn rn) B87 < T83 := by
  have hlo : cost (Gwin 73 49429 Wn 829320) B87 ≤ cost (Gwin 73 Ln Wn rn) B87 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL1 hr2)
  have hhi : cost (Gwin 73 Ln Wn rn) B87 ≤ cost (Gwin 73 49430 Wn 823591) B87 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL2 hr1)
  have e1 : T82 ≤ cost (Gwin 73 49429 Wn 829320) B87 := by unfold T82 cost Gwin cdiv Wn B87 D Bpre; decide
  have e2 : cost (Gwin 73 49430 Wn 823591) B87 < T83 := by unfold T83 cost Gwin cdiv Wn B87 D Bpre; decide
  exact ⟨Nat.le_trans e1 hlo, Nat.lt_of_le_of_lt hhi e2⟩

theorem v87_not_below80 (Ln rn : Nat) (hL1 : 49429 ≤ Ln) (hL2 : Ln ≤ 49430)
    (hr1 : 823591 ≤ rn) (hr2 : rn ≤ 829320) : ¬ Below80 (Gwin 73 Ln Wn rn) B87 := by
  have h := (v87_band_all Ln rn hL1 hL2 hr1 hr2).1
  have h82 : T80 ≤ T82 := by unfold T80 T82; decide
  unfold Below80
  omega

/-- the shipped v8.6 constant G_WIN_256 = 4,958,002,756,260,636,966 lies inside the proved G_WIN band -/
theorem shipped_G_in_band :
    Gwin 73 49429 Wn 829320 ≤ 4958002756260636966 ∧ 4958002756260636966 ≤ Gwin 73 49430 Wn 823591 := by
  unfold Gwin cdiv Wn; decide

/-- Required engine cost.  At W = 1140.1384 and tail 2^-73.276010 the engine must cost
    STRICTLY LESS than 14,364,071,267 g / SW (guaranteed pass) and cannot cost >= 14,464,282,130 g / SW. -/
theorem threshold_pass (Ln rn : Nat) (hL2 : Ln ≤ 49430) (hr1 : 823591 ≤ rn) :
    Below80 (Gwin 73 Ln Wn rn) 14364000000 := by
  have hhi : cost (Gwin 73 Ln Wn rn) 14364000000 ≤ cost (Gwin 73 49430 Wn 823591) 14364000000 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL2 hr1)
  have e2 : cost (Gwin 73 49430 Wn 823591) 14364000000 < T80 := by unfold T80 cost Gwin cdiv Wn D Bpre; decide
  unfold Below80
  omega

theorem threshold_fail (Ln rn : Nat) (hL1 : 49429 ≤ Ln) (hr0 : 0 < rn) (hr2 : rn ≤ 829320) :
    ¬ Below80 (Gwin 73 Ln Wn rn) 14464282130 := by
  have hlo : cost (Gwin 73 49429 Wn 829320) 14464282130 ≤ cost (Gwin 73 Ln Wn rn) 14464282130 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL1 hr2)
  have e1 : T80 ≤ cost (Gwin 73 49429 Wn 829320) 14464282130 := by unfold T80 cost Gwin cdiv Wn D Bpre; decide
  unfold Below80
  omega

/-- integer form of "8.4x ... 8.5x below v8.6" and "5.9x ... 6.0x below v8.7" -/
theorem ratio_v86 : 84 * 14464282130 < 10 * B86 ∧ 10 * B86 < 85 * 14364000000 := by unfold B86; decide
theorem ratio_v87 : 59 * 14464282130 < 10 * B87 ∧ 10 * B87 < 60 * 14364000000 := by unfold B87; decide

/-- Converse: required tail at W = 1140.1384.
    v8.6 : tail >= -70.19 passes, tail <= -70.20 fails.
    v8.7 : tail >= -70.70 passes, tail <= -70.71 fails. -/
theorem v86_tail_pass (Ln rn : Nat) (hL2 : Ln ≤ 49430) (hr1 : 876605 ≤ rn) :
    Below80 (Gwin 70 Ln Wn rn) B86 := by
  have hhi : cost (Gwin 70 Ln Wn rn) B86 ≤ cost (Gwin 70 49430 Wn 876605) B86 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL2 hr1)
  have e2 : cost (Gwin 70 49430 Wn 876605) B86 < T80 := by unfold T80 cost Gwin cdiv Wn B86 D Bpre; decide
  unfold Below80
  omega

theorem v86_tail_fail (Ln rn : Nat) (hL1 : 49429 ≤ Ln) (hr0 : 0 < rn) (hr2 : rn ≤ 870551) :
    ¬ Below80 (Gwin 70 Ln Wn rn) B86 := by
  have hlo : cost (Gwin 70 49429 Wn 870551) B86 ≤ cost (Gwin 70 Ln Wn rn) B86 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL1 hr2)
  have e1 : T80 ≤ cost (Gwin 70 49429 Wn 870551) B86 := by unfold T80 cost Gwin cdiv Wn B86 D Bpre; decide
  unfold Below80
  omega

theorem v87_tail_pass (Ln rn : Nat) (hL2 : Ln ≤ 49430) (hr1 : 615572 ≤ rn) :
    Below80 (Gwin 70 Ln Wn rn) B87 := by
  have hhi : cost (Gwin 70 Ln Wn rn) B87 ≤ cost (Gwin 70 49430 Wn 615572) B87 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL2 hr1)
  have e2 : cost (Gwin 70 49430 Wn 615572) B87 < T80 := by unfold T80 cost Gwin cdiv Wn B87 D Bpre; decide
  unfold Below80
  omega

theorem v87_tail_fail (Ln rn : Nat) (hL1 : 49429 ≤ Ln) (hr0 : 0 < rn) (hr2 : rn ≤ 611321) :
    ¬ Below80 (Gwin 70 Ln Wn rn) B87 := by
  have hlo : cost (Gwin 70 49429 Wn 611321) B87 ≤ cost (Gwin 70 Ln Wn rn) B87 :=
    cost_mono_G _ (Gwin_mono (by decide) (by omega) hL1 hr2)
  have e1 : T80 ≤ cost (Gwin 70 49429 Wn 611321) B87 := by unfold T80 cost Gwin cdiv Wn B87 D Bpre; decide
  unfold Below80
  omega

/-- Yield-side form (what a better CORE must deliver at tail -73.27, i.e. a 0.006 b BETTER tail than shipped):
    v8.6 needs W x 9 (8x still fails);  v8.7 needs W x 6 (5x still fails). -/
theorem v86_yield_8x_fails (Ln rn : Nat) (hL1 : 49429 ≤ Ln) (hr0 : 0 < rn) (hr2 : rn ≤ 829320) :
    ¬ Below80 (Gwin 73 Ln (8 * Wn) rn) B86 := by
  have hlo : cost (Gwin 73 49429 (8 * Wn) 829320) B86 ≤ cost (Gwin 73 Ln (8 * Wn) rn) B86 :=
    cost_mono_G _ (Gwin_mono (by unfold Wn; decide) (by omega) hL1 hr2)
  have e1 : T80 ≤ cost (Gwin 73 49429 (8 * Wn) 829320) B86 := by unfold T80 cost Gwin cdiv Wn B86 D Bpre; decide
  unfold Below80
  omega

theorem v86_yield_9x_passes (Ln rn : Nat) (hL2 : Ln ≤ 49430) (hr1 : 823591 ≤ rn) :
    Below80 (Gwin 73 Ln (9 * Wn) rn) B86 := by
  have hhi : cost (Gwin 73 Ln (9 * Wn) rn) B86 ≤ cost (Gwin 73 49430 (9 * Wn) 823591) B86 :=
    cost_mono_G _ (Gwin_mono (by unfold Wn; decide) (by omega) hL2 hr1)
  have e2 : cost (Gwin 73 49430 (9 * Wn) 823591) B86 < T80 := by unfold T80 cost Gwin cdiv Wn B86 D Bpre; decide
  unfold Below80
  omega

theorem v87_yield_5x_fails (Ln rn : Nat) (hL1 : 49429 ≤ Ln) (hr0 : 0 < rn) (hr2 : rn ≤ 829320) :
    ¬ Below80 (Gwin 73 Ln (5 * Wn) rn) B87 := by
  have hlo : cost (Gwin 73 49429 (5 * Wn) 829320) B87 ≤ cost (Gwin 73 Ln (5 * Wn) rn) B87 :=
    cost_mono_G _ (Gwin_mono (by unfold Wn; decide) (by omega) hL1 hr2)
  have e1 : T80 ≤ cost (Gwin 73 49429 (5 * Wn) 829320) B87 := by unfold T80 cost Gwin cdiv Wn B87 D Bpre; decide
  unfold Below80
  omega

theorem v87_yield_6x_passes (Ln rn : Nat) (hL2 : Ln ≤ 49430) (hr1 : 823591 ≤ rn) :
    Below80 (Gwin 73 Ln (6 * Wn) rn) B87 := by
  have hhi : cost (Gwin 73 Ln (6 * Wn) rn) B87 ≤ cost (Gwin 73 49430 (6 * Wn) 823591) B87 :=
    cost_mono_G _ (Gwin_mono (by unfold Wn; decide) (by omega) hL2 hr1)
  have e2 : cost (Gwin 73 49430 (6 * Wn) 823591) B87 < T80 := by unfold T80 cost Gwin cdiv Wn B87 D Bpre; decide
  unfold Below80
  omega

/-! ## Part (b) — Wave-7 `P1`: zero-sub-6-bit-borrow theorem -/

theorem and63 (x : BitVec 32) : (x &&& 0x3f).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and]
  have := Nat.and_two_pow_sub_one_eq_mod x.toNat 6
  simpa using this

theorem and26 (x : BitVec 32) : (x &&& 0x03ffffff).toNat = x.toNat % 67108864 := by
  rw [BitVec.toNat_and]
  have := Nat.and_two_pow_sub_one_eq_mod x.toNat 26
  simpa using this

/-- (b1) a delta with its 6 low bits clear never disturbs the 6 low bits of `X - f0 - delta`
    (the sub-6-bit region receives NO borrow). -/
theorem p1_low (X f0 delta : BitVec 32) (h : delta &&& 0x3f = 0) :
    ((X - f0 - delta) &&& 0x3f) = ((X - f0) &&& 0x3f) := by
  have h' : delta.toNat % 64 = 0 := by
    have := congrArg BitVec.toNat h
    rw [and63] at this; simpa using this
  apply BitVec.eq_of_toNat_eq
  rw [and63, and63]
  simp only [BitVec.toNat_sub]
  omega

/-- (b2) EXACT carry-free shift invariance: the upper 26 bits subtract independently of the lower 6.
    Note the mask: the identity holds modulo 2^26 (the shifted value lives in 26 bits). -/
theorem p1_shift (X f0 delta : BitVec 32) (h : delta &&& 0x3f = 0) :
    ((X - f0 - delta) >>> 6) = (((X - f0) >>> 6) - (delta >>> 6)) &&& 0x03ffffff := by
  have h' : delta.toNat % 64 = 0 := by
    have := congrArg BitVec.toNat h
    rw [and63] at this; simpa using this
  apply BitVec.eq_of_toNat_eq
  rw [and26]
  simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight]
  omega

/-- (b3) COUNTEREXAMPLE to the UNMASKED form: the wrap edge case (X - f0 = 0, delta = 0x40) puts
    0x03ffffff on the left but 0xffffffff on the right, so the 0x03ffffff mask in `p1_shift` is necessary. -/
theorem p1_unmasked_false :
    ¬ (∀ X f0 delta : BitVec 32, delta &&& 0x3f = 0 →
        ((X - f0 - delta) >>> 6) = ((X - f0) >>> 6) - (delta >>> 6)) := by
  intro h
  have := h 0 0 0x40 (by decide)
  revert this
  decide

/-- (b4) the hypothesis `delta &&& 0x3f = 0` is necessary: delta = 1 changes the low bits. -/
theorem p1_low_needs_hyp : ¬ (∀ X f0 delta : BitVec 32, ((X - f0 - delta) &&& 0x3f) = ((X - f0) &&& 0x3f)) := by
  intro h
  have := h 0 0 1
  revert this
  decide

/-! ## Part (c) — Wave-7 `P2-2B`: bit-31 decomposition of `(bv - u) ^^^ x` -/

theorem getMsb_eq (x : BitVec 32) : x.getLsbD 31 = decide (2147483648 ≤ x.toNat) := by
  have h := x.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  simp
  omega

theorem arith31 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    decide (2147483648 ≤ ((4294967296 - b) + a) % 4294967296) =
      (decide (2147483648 ≤ a) ^^ decide (2147483648 ≤ b) ^^ decide (a % 2147483648 < b % 2147483648)) := by
  by_cases h1 : 2147483648 ≤ a <;> by_cases h2 : 2147483648 ≤ b <;> by_cases h3 : a % 2147483648 < b % 2147483648 <;>
    simp [h1, h2, h3] <;> omega

theorem sub_bit31 (bv u : BitVec 32) :
    (bv - u).getLsbD 31 =
      (bv.getLsbD 31 ^^ u.getLsbD 31 ^^ decide (bv.toNat % 2147483648 < u.toNat % 2147483648)) := by
  rw [getMsb_eq, getMsb_eq, getMsb_eq, BitVec.toNat_sub]
  have := arith31 bv.toNat u.toNat bv.isLt u.isLt
  simpa using this

/-- bit 31 of `(bv - u) ^^^ x` = bv[31] ^ x[31] ^ u[31] ^ borrow31(bv[30:0], u[30:0]),
    with borrow31 := (bv mod 2^31 < u mod 2^31). -/
theorem bit31 (bv u x : BitVec 32) :
    (((bv - u) ^^^ x).getLsbD 31) =
      (bv.getLsbD 31 ^^ x.getLsbD 31 ^^ u.getLsbD 31 ^^ decide (bv.toNat % 2147483648 < u.toNat % 2147483648)) := by
  rw [BitVec.getLsbD_xor, sub_bit31]
  generalize bv.getLsbD 31 = a
  generalize u.getLsbD 31 = b
  generalize x.getLsbD 31 = c
  generalize decide (bv.toNat % 2147483648 < u.toNat % 2147483648) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- corollary: when u has bit 31 clear and the low-31 borrow is absent, bit 31 is plain XOR. -/
theorem bit31_no_borrow (bv u x : BitVec 32) (hb : ¬ (bv.toNat % 2147483648 < u.toNat % 2147483648)) :
    (((bv - u) ^^^ x).getLsbD 31) = (bv.getLsbD 31 ^^ x.getLsbD 31 ^^ u.getLsbD 31) := by
  rw [bit31]
  simp [hb]

/-! ## Part (d) — Wave-7 `C5`: exact water-filling inequality

Lane subset L_drop holds fraction alpha = a/d of Stage-2 gates and fraction beta = b/d of yield W.
Total cost B, Stage-2 cost S (so s = S/B).  After pruning: cost B' = (d*B - a*S)/d, yield W' = W*(d-b)/d.
B'/W' < B/W   <=>   (d*B - a*S) * W < B * (W * (d - b))   <=>   b*B < a*S   <=>   s > beta/alpha. -/

theorem water_filling (B S W a b d : Nat) (hW : 0 < W) (hb : b ≤ d) (haS : a * S ≤ d * B) :
    ((d * B - a * S) * W < B * (W * (d - b))) ↔ b * B < a * S := by
  have e : B * (W * (d - b)) = (B * (d - b)) * W := by
    rw [Nat.mul_comm W, ← Nat.mul_assoc]
  rw [e, Nat.mul_lt_mul_right hW]
  have h2 : B * (d - b) = B * d - B * b := Nat.mul_sub B d b
  rw [h2, Nat.mul_comm B d, Nat.mul_comm B b]
  have hY : b * B ≤ d * B := Nat.mul_le_mul_right B hb
  generalize d * B = X at *
  generalize b * B = Y at *
  generalize a * S = Z at *
  omega

/-- Bucket-3 prune (alpha = 1/4 of Stage-2 lanes, beta = 5869/46550 of yield): threshold s* = 23476/46550 = 50.43 %.
    (a = 46550, b = 23476, d = 186200, B = 1000.) -/
theorem c5_bucket3_threshold (S : Nat) (hS : S ≤ 1000) :
    ((186200 * 1000 - 46550 * S) * 1 < 1000 * (1 * (186200 - 23476))) ↔ 23476 * 1000 < 46550 * S :=
  water_filling 1000 S 1 46550 23476 186200 (by decide) (by decide) (by omega)

/-- C5 claim, instance by instance (Stage-2 share s = S/1000):
    K = 1: s = 0.248 (v8.6) and 0.370 (v8.7)  => pruning LOSES;
    K = 2: s = 0.58, K = 4: s = 0.68, K = 16: s = 0.80  => pruning WINS. -/
theorem c5_bucket3_K1_v86_fails : ¬ (23476 * 1000 < 46550 * 248) := by decide
theorem c5_bucket3_K1_v87_fails : ¬ (23476 * 1000 < 46550 * 370) := by decide
theorem c5_bucket3_K2_wins  : 23476 * 1000 < 46550 * 580 := by decide
theorem c5_bucket3_K4_wins  : 23476 * 1000 < 46550 * 680 := by decide
theorem c5_bucket3_K16_wins : 23476 * 1000 < 46550 * 800 := by decide
/-- sharp threshold: s = 0.504 loses, s = 0.505 wins (so s* is in (0.504, 0.505)) -/
theorem c5_bucket3_sharp : ¬ (23476 * 1000 < 46550 * 504) ∧ (23476 * 1000 < 46550 * 505) := by decide

/-- BUT the claim does NOT transfer to the lo3 half-lane prune (alpha = 1/2):
    190324 skew (beta = 0.3025, s* = 0.605): K = 2 (s = 0.58) LOSES, K = 4 (s = 0.68) wins;
    E8-SUPER #2 skew (beta = 0.3588, s* = 0.7176): K = 2 and K = 4 LOSE, only K = 16 (0.80) wins. -/
theorem c5_lo3_190324_K2_fails  : ¬ (3025 * 1000 < 5000 * 580) := by decide
theorem c5_lo3_190324_K4_wins   : 3025 * 1000 < 5000 * 680 := by decide
theorem c5_lo3_e8s2_K2_fails    : ¬ (3588 * 1000 < 5000 * 580) := by decide
theorem c5_lo3_e8s2_K4_fails    : ¬ (3588 * 1000 < 5000 * 680) := by decide
theorem c5_lo3_e8s2_K16_wins    : 3588 * 1000 < 5000 * 800 := by decide

/-- monotonicity: if pruning wins at share s it wins at every larger share (so "K >= K0" is a valid shape) -/
theorem water_filling_mono {a b B S S' : Nat} (h : b * B < a * S) (hS : S ≤ S') : b * B < a * S' :=
  Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left a hS)

end Sub80


#print axioms Sub80.cdiv_le_iff
#print axioms Sub80.le_cdiv_mul
#print axioms Sub80.cdiv_mono
#print axioms Sub80.enc27
#print axioms Sub80.enc28
#print axioms Sub80.enc19
#print axioms Sub80.enc20
#print axioms Sub80.enc70
#print axioms Sub80.enc71
#print axioms Sub80.Gwin_mono
#print axioms Sub80.cost_mono_G
#print axioms Sub80.v86_band_all
#print axioms Sub80.v86_not_below80
#print axioms Sub80.v87_band_all
#print axioms Sub80.v87_not_below80
#print axioms Sub80.shipped_G_in_band
#print axioms Sub80.threshold_pass
#print axioms Sub80.threshold_fail
#print axioms Sub80.ratio_v86
#print axioms Sub80.ratio_v87
#print axioms Sub80.v86_tail_pass
#print axioms Sub80.v86_tail_fail
#print axioms Sub80.v87_tail_pass
#print axioms Sub80.v87_tail_fail
#print axioms Sub80.v86_yield_8x_fails
#print axioms Sub80.v86_yield_9x_passes
#print axioms Sub80.v87_yield_5x_fails
#print axioms Sub80.v87_yield_6x_passes
#print axioms Sub80.and63
#print axioms Sub80.and26
#print axioms Sub80.p1_low
#print axioms Sub80.p1_shift
#print axioms Sub80.p1_unmasked_false
#print axioms Sub80.p1_low_needs_hyp
#print axioms Sub80.getMsb_eq
#print axioms Sub80.arith31
#print axioms Sub80.sub_bit31
#print axioms Sub80.bit31
#print axioms Sub80.bit31_no_borrow
#print axioms Sub80.water_filling
#print axioms Sub80.c5_bucket3_threshold
#print axioms Sub80.c5_bucket3_K1_v86_fails
#print axioms Sub80.c5_bucket3_K1_v87_fails
#print axioms Sub80.c5_bucket3_K2_wins
#print axioms Sub80.c5_bucket3_K4_wins
#print axioms Sub80.c5_bucket3_K16_wins
#print axioms Sub80.c5_bucket3_sharp
#print axioms Sub80.c5_lo3_190324_K2_fails
#print axioms Sub80.c5_lo3_190324_K4_wins
#print axioms Sub80.c5_lo3_e8s2_K2_fails
#print axioms Sub80.c5_lo3_e8s2_K4_fails
#print axioms Sub80.c5_lo3_e8s2_K16_wins
#print axioms Sub80.water_filling_mono
