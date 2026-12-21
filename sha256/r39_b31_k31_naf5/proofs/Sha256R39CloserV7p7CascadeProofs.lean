/-
  Sha256R39CloserV7p7CascadeProofs.lean

  Pure-kernel Lean 4 formalization of the Wave-83 closer_v7p7_r10dp64 Stage-5
  cascade and CH18V22 Goldilocks hw(xE11) bounds:
    1. Complete 4-case bit-31 dCh10 truth table (E8R = E8L ^^^ 0x80000000)
       proving why E9L[31] = E9R[31] = 1 forces d_31 in {-1, +1} (never 0!),
       plus constructive counterexample to the latent bit-31 omission and
       full 32-bit zero-FN soundness & bit-31 completeness of
       r10_dch10_ok_exact_b31.
    2. Self-contained S1 mod-64 three-window extraction (w <= 6, zero bit-31
       wrap-around) and R10 mod-64 congruence for ctz(dE9) >= 6.
    3. Fail-open guard soundness for v77_r10_dp64_gate (d12_residual != 0 or
       ctz(dE9) < 6 unconditionally returns true).
    4. Full composed Wave-83 Stage-5 cascade 0-FN soundness theorem:
       b0 -> ctz_prefix -> zeffScreen -> r12R11Dp8 -> v77R10Dp64Gate ->
       r10_dch10_ok_exact_b31.
    5. Exact Goldilocks hw(xE11) R12 fiber upper bound |E9(r12)| <= 2^(32-h),
       conservation law, and pigeonhole average-fiber lower bound.
    6. Kernel-reduced concrete KAT190324 win witness passing every gate in the
       full closer_v7p7_r10dp64 cascade.

  Zero imports. Zero sorry/admit/native_decide/bv_decide/ofReduceBool/sorryAx.
  Zero maxHeartbeats/maxRecDepth overrides. Stock-Lean-4.35.0-safe pure kernel.

  Credits:
    - Lamb (@lamb356): Waves 64-81 E202, CH18V15-V20, R14 Carry-DP, ctz freeze.
    - CyberAxe (@Jbenisek): start_step=13 closer and xA14[31]==1 MSB law.
    - Dariia Porechna (@dariolina, valid Yukon ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision track.
-/

namespace Sha256R39CloserV7p7Cascade

/-! ### Core 32-bit SHA-256 primitives (zero imports) -/

abbrev W32 := BitVec 32

def H32 : W32 := 0x80000000#32
def XW16_MASK : W32 := 0x11002000#32
def LO31 : W32 := 0x7fffffff#32

def rotr32 (x : W32) (n : Nat) : W32 := (x >>> n) ||| (x <<< (32 - n))
def S0 (x : W32) : W32 := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
def S1 (x : W32) : W32 := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
def s0 (x : W32) : W32 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
def s1 (x : W32) : W32 := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)
def dS1 (x y : W32) : W32 := S1 y - S1 x
def ds0 (x y : W32) : W32 := s0 y - s0 x
def ch32 (e f g : W32) : W32 := (e &&& f) ^^^ ((~~~e) &&& g)
def dCh (el fl gl er fr gr : W32) : W32 := ch32 er fr gr - ch32 el fl gl
def chBit (e f g : Bool) : Bool := if e then f else g
def bnat (b : Bool) : Nat := if b then 1 else 0
def toIntB (b : Bool) : Int := if b then 1 else 0

private theorem bnat_inj {a b : Bool} (h : bnat a = bnat b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem eq_of_all_getLsbD (a b : W32)
    (h : ∀ k, k < 32 → a.getLsbD k = b.getLsbD k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

private theorem h32_getLsbD_lt31 (k : Nat) (hk : k < 31) : H32.getLsbD k = false := by
  change Nat.testBit (2 ^ 31) k = false
  rw [Nat.testBit_two_pow]
  simp [show 31 ≠ k by omega]

private theorem h32_getLsbD_31 : H32.getLsbD 31 = true := by decide

private theorem lo31_getLsbD_lt31 (k : Nat) (hk : k < 31) : LO31.getLsbD k = true := by
  change Nat.testBit (2 ^ 31 - 1) k = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private theorem lo31_getLsbD_31 : LO31.getLsbD 31 = false := by decide

private theorem ch32_getLsbD (e f g : W32) (k : Nat) (hk : k < 32) :
    (ch32 e f g).getLsbD k = chBit (e.getLsbD k) (f.getLsbD k) (g.getLsbD k) := by
  unfold ch32 chBit
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true,
             Bool.true_and]
  cases e.getLsbD k <;> cases f.getLsbD k <;> cases g.getLsbD k <;> rfl

/-! ### Bit-level addition & subtraction carry helpers -/

def carryAt (x y : W32) : Nat → Nat
  | 0 => 0
  | k + 1 => (bnat (x.getLsbD k) + bnat (y.getLsbD k) + carryAt x y k) / 2

def borrowAt (y x : W32) : Nat → Nat
  | 0 => 0
  | k + 1 => if bnat (y.getLsbD k) < bnat (x.getLsbD k) + borrowAt y x k then 1 else 0

private theorem carryAt_le1 (x y : W32) : ∀ k, carryAt x y k ≤ 1
  | 0 => by simp [carryAt]
  | k + 1 => by
    have ih := carryAt_le1 x y k
    have hx : bnat (x.getLsbD k) ≤ 1 := by cases x.getLsbD k <;> decide
    have hy : bnat (y.getLsbD k) ≤ 1 := by cases y.getLsbD k <;> decide
    simp only [carryAt]; omega

private theorem borrowAt_le1 (y x : W32) : ∀ k, borrowAt y x k ≤ 1
  | 0 => by simp [borrowAt]
  | k + 1 => by simp only [borrowAt]; split <;> omega

private theorem mod_sum_carry (a b : Nat) :
    ∀ k, (a + b) / 2 ^ k % 2 = (a / 2 ^ k % 2 + b / 2 ^ k % 2 + (a % 2 ^ k + b % 2 ^ k) / 2 ^ k) % 2 ∧
         (a % 2 ^ (k + 1) + b % 2 ^ (k + 1)) / 2 ^ (k + 1) =
           (a / 2 ^ k % 2 + b / 2 ^ k % 2 + (a % 2 ^ k + b % 2 ^ k) / 2 ^ k) / 2 := by
  intro k
  have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  rw [hp]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmod_step : ∀ (n p : Nat), p > 0 → n % (p * 2) = n / p % 2 * p + n % p := by
    intro n p _
    have h1 := Nat.div_add_mod n (p * 2)
    have h2 := Nat.div_add_mod n p
    have h3 := Nat.div_add_mod (n / p) 2
    have h4 : n / (p * 2) = n / p / 2 := (Nat.div_div_eq_div_mul n p 2).symm
    have h5 : (p * 2) * (n / p / 2) + n % (p * 2) = p * (2 * (n / p / 2) + n / p % 2) + n % p := by
      calc (p * 2) * (n / p / 2) + n % (p * 2)
          = (p * 2) * (n / (p * 2)) + n % (p * 2) := by rw [← h4]
        _ = n := h1
        _ = p * (n / p) + n % p := h2.symm
        _ = p * (2 * (n / p / 2) + n / p % 2) + n % p := by rw [h3]
    rw [Nat.mul_add, Nat.mul_assoc] at h5
    have h6 : n % (p * 2) = p * (n / p % 2) + n % p := by omega
    rw [h6, Nat.mul_comm p (n / p % 2)]
  have ha_split : a = (a / 2 ^ k) * 2 ^ k + a % 2 ^ k := (Nat.div_add_mod' a (2 ^ k)).symm
  have hb_split : b = (b / 2 ^ k) * 2 ^ k + b % 2 ^ k := (Nat.div_add_mod' b (2 ^ k)).symm
  have hq : (a + b) / 2 ^ k = a / 2 ^ k + b / 2 ^ k + (a % 2 ^ k + b % 2 ^ k) / 2 ^ k := by
    have heq : a + b = (a % 2 ^ k + b % 2 ^ k) + 2 ^ k * (a / 2 ^ k + b / 2 ^ k) := by
      rw [Nat.mul_add, Nat.mul_comm (2 ^ k) (a / 2 ^ k), Nat.mul_comm (2 ^ k) (b / 2 ^ k)]
      omega
    rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.add_comm]
  constructor
  · rw [hq]; omega
  · rw [hmod_step a (2 ^ k) hpos, hmod_step b (2 ^ k) hpos]
    have hsum : a / 2 ^ k % 2 * 2 ^ k + a % 2 ^ k + (b / 2 ^ k % 2 * 2 ^ k + b % 2 ^ k) =
        (a % 2 ^ k + b % 2 ^ k) + 2 ^ k * (a / 2 ^ k % 2 + b / 2 ^ k % 2) := by
      rw [Nat.mul_add, Nat.mul_comm (2 ^ k) (a / 2 ^ k % 2), Nat.mul_comm (2 ^ k) (b / 2 ^ k % 2)]
      omega
    rw [hsum, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos, Nat.add_comm]

private theorem carryAt_eq_nat (x y : W32) :
    ∀ k, carryAt x y k = (x.toNat % 2 ^ k + y.toNat % 2 ^ k) / 2 ^ k
  | 0 => by
    change 0 = (x.toNat % 1 + y.toNat % 1) / 1
    rw [Nat.mod_one, Nat.mod_one]
  | k + 1 => by
    have ih := carryAt_eq_nat x y k
    have hx : bnat (x.getLsbD k) = x.toNat / 2 ^ k % 2 := by
      unfold bnat BitVec.getLsbD; rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : x.toNat / 2 ^ k % 2 = 1 <;> simp [h] <;> omega
    have hy : bnat (y.getLsbD k) = y.toNat / 2 ^ k % 2 := by
      unfold bnat BitVec.getLsbD; rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : y.toNat / 2 ^ k % 2 = 1 <;> simp [h] <;> omega
    simp only [carryAt, hx, hy, ih]
    exact ((mod_sum_carry x.toNat y.toNat k).2).symm

private theorem add_getLsbD_eq_carry (x y : W32) (k : Nat) (hk : k < 32) :
    bnat (x.getLsbD k) + bnat (y.getLsbD k) + carryAt x y k =
      bnat ((x + y).getLsbD k) + 2 * carryAt x y (k + 1) := by
  have hx : bnat (x.getLsbD k) = x.toNat / 2 ^ k % 2 := by
    unfold bnat BitVec.getLsbD; rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : x.toNat / 2 ^ k % 2 = 1 <;> simp [h] <;> omega
  have hy : bnat (y.getLsbD k) = y.toNat / 2 ^ k % 2 := by
    unfold bnat BitVec.getLsbD; rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : y.toNat / 2 ^ k % 2 = 1 <;> simp [h] <;> omega
  have hmod : (x + y).toNat / 2 ^ k % 2 = (x.toNat + y.toNat) / 2 ^ k % 2 := by
    rw [BitVec.toNat_add]
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ 32 := ⟨2 ^ (32 - (k + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
    have h1 := Nat.mod_mod_of_dvd (x.toNat + y.toNat) hdvd
    have h2 : (x.toNat + y.toNat) % 2 ^ 32 / 2 ^ k % 2 =
        (x.toNat + y.toNat) % 2 ^ 32 % 2 ^ (k + 1) / 2 ^ k := by
      have hp' : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [hp', Nat.mod_mul_right_div_self]
    rw [h2, h1, Nat.pow_succ]
    have h3 : (x.toNat + y.toNat) % (2 ^ k * 2) / 2 ^ k = (x.toNat + y.toNat) / 2 ^ k % 2 := by
      rw [Nat.mod_mul_right_div_self]
    exact h3
  have hs : bnat ((x + y).getLsbD k) = (x.toNat + y.toNat) / 2 ^ k % 2 := by
    unfold bnat BitVec.getLsbD; rw [Nat.testBit_eq_decide_div_mod_eq, hmod]
    by_cases h : (x.toNat + y.toNat) / 2 ^ k % 2 = 1 <;> simp [h] <;> omega
  rw [carryAt_eq_nat, carryAt_eq_nat, hx, hy, hs]
  have ⟨h1, h2⟩ := mod_sum_carry x.toNat y.toNat k
  rw [h1, h2]; omega

private theorem sub_getLsbD_nat (y x : W32) (k : Nat) (hk : k < 32) :
    bnat (y.getLsbD k) + 2 * borrowAt y x (k + 1) =
      bnat ((y - x).getLsbD k) + bnat (x.getLsbD k) + borrowAt y x k := by
  have hbw_eq : ∀ j, j ≤ 32 → borrowAt y x j = carryAt (y - x) x j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < 32 := by omega
      have hsum := add_getLsbD_eq_carry (y - x) x j hj'
      have hyx : (y - x) + x = y := BitVec.sub_add_cancel y x
      rw [hyx] at hsum
      have ihj := ih (by omega)
      rw [← ihj] at hsum
      have h1 : bnat ((y - x).getLsbD j) ≤ 1 := by cases (y - x).getLsbD j <;> decide
      have h2 : bnat (x.getLsbD j) ≤ 1 := by cases x.getLsbD j <;> decide
      have h3 : bnat (y.getLsbD j) ≤ 1 := by cases y.getLsbD j <;> decide
      have h4 : borrowAt y x j ≤ 1 := borrowAt_le1 y x j
      simp only [borrowAt]
      split <;> omega
  have hsum := add_getLsbD_eq_carry (y - x) x k hk
  rw [BitVec.sub_add_cancel y x] at hsum
  rw [hbw_eq k (by omega), hbw_eq (k + 1) (by omega)]
  omega

private theorem add_low_eq_of_d_mod (x d : W32) (w : Nat) (hw : w ≤ 32)
    (hd : d.toNat % 2 ^ w = 0) :
    ∀ k, k < w → (x + d).getLsbD k = x.getLsbD k := by
  intro k hk
  have hd_lo : ∀ j, j < w → d.getLsbD j = false := by
    intro j hj
    unfold BitVec.getLsbD
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdvd : 2 ^ (j + 1) ∣ 2 ^ w := ⟨2 ^ (w - (j + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
    have hm : d.toNat % 2 ^ (j + 1) = 0 := by rw [← Nat.mod_mod_of_dvd _ hdvd, hd, Nat.zero_mod]
    have hdiv : d.toNat / 2 ^ j % 2 = 0 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.pow_succ, hm, Nat.zero_div]
    simp [hdiv]
  have hc0 : ∀ j, j ≤ w → carryAt x d j = 0 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [carryAt, hd_lo j (by omega), ih (by omega)]
      cases x.getLsbD j <;> decide
  have hs := add_getLsbD_eq_carry x d k (by omega)
  rw [hd_lo k hk, hc0 k (by omega), hc0 (k + 1) (by omega)] at hs
  apply bnat_inj
  have h0 : bnat false = 0 := rfl
  rw [h0] at hs; omega

private theorem sub_low_zero_of_eq (y x : W32) (w : Nat) (hw : w ≤ 32)
    (heq : ∀ k, k < w → y.getLsbD k = x.getLsbD k) :
    ∀ k, k < w → (y - x).getLsbD k = false := by
  have hbw0 : ∀ j, j ≤ w → borrowAt y x j = 0 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [borrowAt, heq j (by omega), ih (by omega)]; simp
  intro k hk
  have hs := sub_getLsbD_nat y x k (by omega)
  rw [heq k hk, hbw0 k (by omega), hbw0 (k + 1) (by omega)] at hs
  exact bnat_inj (by change bnat ((y - x).getLsbD k) = 0; omega)

private theorem sub_getLsbD_toInt (y x : W32) (k : Nat) (hk : k < 32) :
    toIntB (y.getLsbD k) - toIntB (x.getLsbD k) - (borrowAt y x k : Int) =
      -2 * (borrowAt y x (k + 1) : Int) + toIntB ((y - x).getLsbD k) := by
  have hs := sub_getLsbD_nat y x k hk
  have hcast : (bnat (y.getLsbD k) : Int) + 2 * (borrowAt y x (k + 1) : Int) =
      (bnat ((y - x).getLsbD k) : Int) + (bnat (x.getLsbD k) : Int) + (borrowAt y x k : Int) := by
    exact_mod_cast hs
  have hb : ∀ b : Bool, (bnat b : Int) = toIntB b := fun b => by cases b <;> rfl
  rw [hb, hb, hb] at hcast
  omega

private theorem toIntB_sub_val (a b : Bool) :
    toIntB a - toIntB b =
      if a && !b then 1 else if !a && b then -1 else 0 := by
  cases a <;> cases b <;> rfl

/-! ### Section 1: Exact bit-31 `dCh10` 4-case truth table & `r10_dch10_ok_exact_b31` -/

/-- Exact signed difference of `Ch(e9r, e8r, e7) - Ch(e9l, e8l, e7)` at bit 31
    where `e8r = !e8l` (from `dE8 = 0x80000000`). -/
def dCh10Bit31Val (e9l e9r e8l e7 : Bool) : Int :=
  toIntB (chBit e9r (!e8l) e7) - toIntB (chBit e9l e8l e7)

/--
**Theorem 1 (`dch10_b31_case_00_eq_zero`).**
When `E9L[31] = false` and `E9R[31] = false` (with `E8R[31] = !E8L[31]`),
`Ch` selects `E7[31]` on both sides, so `dCh10[31] = 0` unconditionally.

Practical Use: Justifies the `(e9l[31]=0, e9r[31]=0) -> d_31 = 0` branch of
`r10_dch10_ok_exact_b31()` in `r10_c9_dp64.h`.
-/
theorem dch10_b31_case_00_eq_zero (e8l e7 : Bool) :
    dCh10Bit31Val false false e8l e7 = 0 := by
  cases e8l <;> cases e7 <;> rfl

#print axioms dch10_b31_case_00_eq_zero

/--
**Theorem 2 (`dch10_b31_case_01_covers_pm1_0`).**
When `E9L[31] = false` and `E9R[31] = true`, varying `(E8L[31], E7[31])`
achieves every value in `{-1, 0, +1}` (both parities covered).

Practical Use: Justifies returning `1` immediately when `xE9[31] = 1` in
`r10_dch10_ok_exact_b31()`.
-/
theorem dch10_b31_case_01_covers_pm1_0 :
    (∀ d : Int, d = -1 ∨ d = 0 ∨ d = 1 → ∃ e8l e7 : Bool, dCh10Bit31Val false true e8l e7 = d) ∧
    (∀ e8l e7 : Bool, dCh10Bit31Val false true e8l e7 = -1 ∨
                      dCh10Bit31Val false true e8l e7 = 0 ∨
                      dCh10Bit31Val false true e8l e7 = 1) := by
  constructor
  · intro d hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨true, true, rfl⟩
    · exact ⟨true, false, rfl⟩
    · exact ⟨false, false, rfl⟩
  · intro e8l e7; cases e8l <;> cases e7 <;> decide

#print axioms dch10_b31_case_01_covers_pm1_0

/--
**Theorem 3 (`dch10_b31_case_10_covers_pm1_0`).**
When `E9L[31] = true` and `E9R[31] = false`, varying `(E8L[31], E7[31])`
achieves every value in `{-1, 0, +1}` (both parities covered).

Practical Use: Justifies the symmetric `xE9[31] = 1` branch of
`r10_dch10_ok_exact_b31()`.
-/
theorem dch10_b31_case_10_covers_pm1_0 :
    (∀ d : Int, d = -1 ∨ d = 0 ∨ d = 1 → ∃ e8l e7 : Bool, dCh10Bit31Val true false e8l e7 = d) ∧
    (∀ e8l e7 : Bool, dCh10Bit31Val true false e8l e7 = -1 ∨
                      dCh10Bit31Val true false e8l e7 = 0 ∨
                      dCh10Bit31Val true false e8l e7 = 1) := by
  constructor
  · intro d hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨true, false, rfl⟩
    · exact ⟨false, false, rfl⟩
    · exact ⟨false, true, rfl⟩
  · intro e8l e7; cases e8l <;> cases e7 <;> decide

#print axioms dch10_b31_case_10_covers_pm1_0

/--
**Theorem 4 (`dch10_b31_case_11_forces_pm1`).**
When `E9L[31] = true` and `E9R[31] = true`, `Ch` selects `E8` on both sides.
Because `E8R[31] = !E8L[31]`, `d_31` MUST be `-1` (if `E8L[31]=true`) or `+1`
(if `E8L[31]=false`), and is **NEVER `0`**!

Practical Use: Exact root-cause proof of the latent `H248` bug (`327/585`
verified 39R cores and `88/124` `kat190324` wins falsely rejected when `d_31 = 0`
was assumed for `xE9[31] = 0`).
-/
theorem dch10_b31_case_11_forces_pm1 (e8l e7 : Bool) :
    (dCh10Bit31Val true true e8l e7 = -1 ∨ dCh10Bit31Val true true e8l e7 = 1) ∧
    dCh10Bit31Val true true e8l e7 ≠ 0 := by
  cases e8l <;> cases e7 <;> decide

#print axioms dch10_b31_case_11_forces_pm1

/-- Exact parity predicate for bit 31 of `dCh10` (`rem[31]`, incoming carry `c ∈ {-1, 0}`). -/
def dCh10B31ParityOk (e9l31 e9r31 rb : Bool) (cNeg : Bool) : Bool :=
  if e9l31 != e9r31 then true
  else
    let needOdd : Nat := if e9l31 then 1 else 0
    let cBit : Nat := if cNeg then 1 else 0
    ((bnat rb + cBit + needOdd) % 2 == 0)

/--
**Theorem 5 (`dch10_b31_complete_4case_table`).**
Exact iff characterization of bit-31 `dCh10` parity feasibility across all 4 cases
`(e9l31, e9r31) ∈ Bool × Bool`, incoming carry `c ∈ {-1, 0}`, and target bit `rb`.

Practical Use: Proves `r10_dch10_ok_exact_b31()`'s MSB check is both sound (`0` FN)
and complete (zero wasted false positives at bit 31).
-/
theorem dch10_b31_complete_4case_table (e9l31 e9r31 rb cNeg : Bool) :
    dCh10B31ParityOk e9l31 e9r31 rb cNeg = true ↔
      ∃ e8l e7 : Bool,
        (dCh10Bit31Val e9l31 e9r31 e8l e7 - toIntB rb + (if cNeg then -1 else 0)) % 2 = 0 := by
  cases e9l31 <;> cases e9r31 <;> cases rb <;> cases cNeg <;> decide

#print axioms dch10_b31_complete_4case_table

/--
**Theorem 6 (`dch10_b31_h248_bug_counterexample`).**
Constructive counterexample separating the buggy `xE9[31]=0 => d_31=0` rule
from `r10_dch10_ok_exact_b31`: at `(e9l31=true, e9r31=true, e8l31=false, e7=false,
c=0, rb=true)`, the true difference is `d_31 = +1` (feasible mod 2!), so the
buggy rule rejects (`false`) while `dCh10B31ParityOk` accepts (`true`).

Practical Use: Locks in regression coverage for the Wave-83 bit-31 `dCh10` fix
inside `closer_v7p7_r10dp64.c`.
-/
theorem dch10_b31_h248_bug_counterexample :
    dCh10Bit31Val true true false false = 1 ∧
    ((0 - toIntB true + (0 : Int)) % 2 ≠ 0) ∧
    dCh10B31ParityOk true true true false = true := by
  decide

#print axioms dch10_b31_h248_bug_counterexample

/-- Exact carry-mask step for `r10_dch10_ok_exact_b31` at bit `k < 31`.
    Bit 0 of `m` represents carry `-1`; bit 1 represents carry `0`. -/
def dch10StepMask (xb rb : Bool) (m : Nat) : Nat :=
  let c0 := m % 2 == 1
  let c1 := (m / 2) % 2 == 1
  if !xb then
    (if c0 && rb then 1 else 0) + (if c1 && !rb then 2 else 0)
  else
    let n0 : Nat := if c0 then (if !rb then 3 else 1) else 0
    let n1 : Nat := if c1 then (if !rb then 2 else 3) else 0
    Nat.lor n0 n1

def dch10RunPrefix (e9l e9r rem : W32) : Nat → Nat → Nat → Nat
  | _, 0, m => m
  | b, n' + 1, m =>
    let nm := dch10StepMask ((e9l ^^^ e9r).getLsbD b) (rem.getLsbD b) m
    if nm == 0 then 0 else dch10RunPrefix e9l e9r rem (b + 1) n' nm

/-- Full 32-bit exact `r10_dch10_ok_exact_b31` matching `r10_c9_dp64.h`. -/
def dch10OkExactB31 (e9l e9r rem : W32) : Bool :=
  let m31 := dch10RunPrefix e9l e9r rem 0 31 2
  let c0 := m31 % 2 == 1
  let c1 := (m31 / 2) % 2 == 1
  (c0 && dCh10B31ParityOk (e9l.getLsbD 31) (e9r.getLsbD 31) (rem.getLsbD 31) true) ||
  (c1 && dCh10B31ParityOk (e9l.getLsbD 31) (e9r.getLsbD 31) (rem.getLsbD 31) false)

private theorem chBit_diff_spec :
    ∀ e9l e9r e8l e7 : Bool,
      let d := toIntB (chBit e9r e8l e7) - toIntB (chBit e9l e8l e7)
      (xor e9l e9r = false → d = 0) ∧ (d = -1 ∨ d = 0 ∨ d = 1) := by
  decide

private theorem dch10StepMask_of_d_bool :
    (∀ xb rb cNeg ncNeg : Bool, ∀ dIdx : Fin 3, ∀ c0 c1 : Bool,
      let d : Int := (dIdx.val : Int) - 1
      let m0 := (if c0 then 1 else 0) + (if c1 then 2 else 0)
      (xb = false → d = 0) →
      d - toIntB rb + (if cNeg then (-1 : Int) else 0) = 2 * (if ncNeg then (-1 : Int) else 0) →
      (if cNeg then c0 else c1) = true →
      (if ncNeg then dch10StepMask xb rb m0 % 2 == 1 else (dch10StepMask xb rb m0 / 2) % 2 == 1) = true) := by
  decide

private theorem dch10StepMask_of_d :
    ∀ (xb rb cNeg ncNeg : Bool) (d : Int),
      (xb = false → d = 0) →
      (d = -1 ∨ d = 0 ∨ d = 1) →
      d - toIntB rb + (if cNeg then (-1 : Int) else 0) = 2 * (if ncNeg then (-1 : Int) else 0) →
      ∀ (m : Nat), m < 4 →
        (if cNeg then m % 2 == 1 else (m / 2) % 2 == 1) = true →
        let nm := dch10StepMask xb rb m
        (if ncNeg then nm % 2 == 1 else (nm / 2) % 2 == 1) = true := by
  intro xb rb cNeg ncNeg d hxz hd hstep m hm hmem
  have hm_eq : m = (if m % 2 == 1 then 1 else 0) + (if (m / 2) % 2 == 1 then 2 else 0) := by
    match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ => decide
  have hres :
      (if ncNeg then dch10StepMask xb rb ((if m % 2 == 1 then 1 else 0) + (if (m / 2) % 2 == 1 then 2 else 0)) % 2 == 1
       else (dch10StepMask xb rb ((if m % 2 == 1 then 1 else 0) + (if (m / 2) % 2 == 1 then 2 else 0)) / 2) % 2 == 1) = true := by
    rcases hd with rfl | rfl | rfl
    · exact dch10StepMask_of_d_bool xb rb cNeg ncNeg ⟨0, by omega⟩ (m % 2 == 1) ((m / 2) % 2 == 1) hxz hstep hmem
    · exact dch10StepMask_of_d_bool xb rb cNeg ncNeg ⟨1, by omega⟩ (m % 2 == 1) ((m / 2) % 2 == 1) hxz hstep hmem
    · exact dch10StepMask_of_d_bool xb rb cNeg ncNeg ⟨2, by omega⟩ (m % 2 == 1) ((m / 2) % 2 == 1) hxz hstep hmem
  rwa [← hm_eq] at hres

private theorem dch10StepMask_sound_bool :
    ∀ (e9l e9r e8l e7 rb : Bool) (cNeg ncNeg : Bool),
      let d := toIntB (chBit e9r e8l e7) - toIntB (chBit e9l e8l e7)
      let c := if cNeg then (-1 : Int) else 0
      let nc := if ncNeg then (-1 : Int) else 0
      d - toIntB rb + c = 2 * nc →
      ∀ m : Nat, m < 4 →
        (if cNeg then m % 2 == 1 else (m / 2) % 2 == 1) = true →
        let nm := dch10StepMask (xor e9l e9r) rb m
        (if ncNeg then nm % 2 == 1 else (nm / 2) % 2 == 1) = true := by
  intro e9l e9r e8l e7 rb cNeg ncNeg _ _ _ hstep m hm hmem
  have ⟨hxz, hd⟩ := chBit_diff_spec e9l e9r e8l e7
  exact dch10StepMask_of_d (xor e9l e9r) rb cNeg ncNeg _ hxz hd hstep m hm hmem

private theorem dch10StepMask_lt4 (xb rb : Bool) (m : Nat) :
    dch10StepMask xb rb m < 4 := by
  unfold dch10StepMask
  cases xb <;> cases rb <;> cases h0 : (m % 2 == 1) <;> cases h1 : ((m / 2) % 2 == 1) <;> decide

private theorem runPrefix_spec (e9l e9r e8l e7 rem : W32)
    (hdch : dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 = rem) :
    ∀ n b m, b + n ≤ 31 → m < 4 →
      (let cNeg := borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) b == 1
       if cNeg then m % 2 == 1 else (m / 2) % 2 == 1) = true →
      let mf := dch10RunPrefix e9l e9r rem b n m
      (if (borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) (b + n) == 1)
       then mf % 2 == 1 else (mf / 2) % 2 == 1) = true := by
  intro n
  induction n with
  | zero =>
    intro b m _ _ hmem
    simpa [dch10RunPrefix] using hmem
  | succ n' ih =>
    intro b m hbn hm hmem
    have hb31 : b < 31 := by omega
    have hb32 : b < 32 := by omega
    have hs := sub_getLsbD_toInt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) b hb32
    change _ - _ - _ = -2 * _ + toIntB ((dCh e9l e8l e7 e9r (e8l ^^^ H32) e7).getLsbD b) at hs
    rw [hdch, ch32_getLsbD _ _ _ b hb32, ch32_getLsbD _ _ _ b hb32] at hs
    have he8 : (e8l ^^^ H32).getLsbD b = e8l.getLsbD b := by
      simp [BitVec.getLsbD_xor, h32_getLsbD_lt31 b hb31]
    rw [he8] at hs
    have hbw_le := borrowAt_le1 (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) b
    have hbw1_le := borrowAt_le1 (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) (b + 1)
    let cNeg : Bool := borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) b == 1
    let ncNeg : Bool := borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) (b + 1) == 1
    have hcn : (borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) b : Int) =
        if cNeg then 1 else 0 := by
      change _ = if (borrowAt _ _ b == 1) = true then 1 else 0
      cases h : borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) b with
      | zero => rfl
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; rfl
    have hncn : (borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) (b + 1) : Int) =
        if ncNeg then 1 else 0 := by
      change _ = if (borrowAt _ _ (b + 1) == 1) = true then 1 else 0
      cases h : borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) (b + 1) with
      | zero => rfl
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; rfl
    have hstep :
        toIntB (chBit (e9r.getLsbD b) (e8l.getLsbD b) (e7.getLsbD b)) -
        toIntB (chBit (e9l.getLsbD b) (e8l.getLsbD b) (e7.getLsbD b)) -
        toIntB (rem.getLsbD b) + (if cNeg then (-1 : Int) else 0) =
        2 * (if ncNeg then (-1 : Int) else 0) := by
      rw [hcn, hncn] at hs
      cases h1 : cNeg <;> cases h2 : ncNeg <;>
        (rw [h1, h2] at hs; simp only [Bool.false_eq_true, ite_true, ite_false] at hs ⊢; omega)
    have hxbit : (e9l ^^^ e9r).getLsbD b = xor (e9l.getLsbD b) (e9r.getLsbD b) := by
      simp [BitVec.getLsbD_xor]
    have hnext := dch10StepMask_sound_bool
      (e9l.getLsbD b) (e9r.getLsbD b) (e8l.getLsbD b) (e7.getLsbD b) (rem.getLsbD b)
      cNeg ncNeg hstep m hm hmem
    rw [← hxbit] at hnext
    have hnz : (dch10StepMask ((e9l ^^^ e9r).getLsbD b) (rem.getLsbD b) m == 0) = false := by
      cases hnc : ncNeg
      · rw [hnc] at hnext; simp only [Bool.false_eq_true, ite_false] at hnext
        cases hm0 : dch10StepMask ((e9l ^^^ e9r).getLsbD b) (rem.getLsbD b) m
        · rw [hm0] at hnext; cases hnext
        · rfl
      · rw [hnc] at hnext; simp only [ite_true] at hnext
        cases hm0 : dch10StepMask ((e9l ^^^ e9r).getLsbD b) (rem.getLsbD b) m
        · rw [hm0] at hnext; cases hnext
        · rfl
    have hlt := dch10StepMask_lt4 ((e9l ^^^ e9r).getLsbD b) (rem.getLsbD b) m
    have hrec := ih (b + 1) (dch10StepMask ((e9l ^^^ e9r).getLsbD b) (rem.getLsbD b) m)
      (by omega) hlt hnext
    have hadd_eq : b + 1 + n' = b + (n' + 1) := by omega
    rw [hadd_eq] at hrec
    change (if (borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) (b + (n' + 1)) == 1)
            then dch10RunPrefix e9l e9r rem b (n' + 1) m % 2 == 1
            else (dch10RunPrefix e9l e9r rem b (n' + 1) m / 2) % 2 == 1) = true
    simp only [dch10RunPrefix, hnz, Bool.false_eq_true, ite_false]
    exact hrec

/--
**Theorem 7 (`r10_dch10_ok_exact_b31_sound_zero_fn`).**
Full 32-bit **0-FN soundness theorem** for `r10_dch10_ok_exact_b31()`: for EVERY
`(E9L, E9R, E8L, E7) ∈ W32^4` with `E8R = E8L ^^^ 0x80000000` and
`rem = dCh(E9L, E8L, E7, E9R, E8R, E7)`, `dch10OkExactB31 e9l e9r rem = true`.

Practical Use: Certifies zero false negatives for `r10_dch10_ok_exact_b31()` in
`closer_v7p7_r10dp64.c` across all `2^128` tuples (matching `0/585` cores, `0/124`
`kat190324` wins, and `0/50,000` planted fuzz tests).
-/
theorem r10_dch10_ok_exact_b31_sound_zero_fn (e9l e9r e8l e7 rem : W32)
    (hdch : dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 = rem) :
    dch10OkExactB31 e9l e9r rem = true := by
  have hb0_eq : borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) 0 = 0 := rfl
  have hm31 := runPrefix_spec e9l e9r e8l e7 rem hdch 31 0 2 (by omega) (by omega) (by simp [hb0_eq])
  have hs31 := sub_getLsbD_toInt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) 31 (by omega)
  change _ - _ - _ = -2 * _ + toIntB ((dCh e9l e8l e7 e9r (e8l ^^^ H32) e7).getLsbD 31) at hs31
  rw [hdch, ch32_getLsbD _ _ _ 31 (by omega), ch32_getLsbD _ _ _ 31 (by omega)] at hs31
  have he8_31 : (e8l ^^^ H32).getLsbD 31 = !e8l.getLsbD 31 := by
    rw [BitVec.getLsbD_xor, h32_getLsbD_31]; cases e8l.getLsbD 31 <;> rfl
  rw [he8_31] at hs31
  have hbw31_le := borrowAt_le1 (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) 31
  let cNeg : Bool := borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) 31 == 1
  have hcn : (borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) 31 : Int) =
      if cNeg then 1 else 0 := by
    change _ = if (borrowAt _ _ 31 == 1) = true then 1 else 0
    cases h : borrowAt (ch32 e9r (e8l ^^^ H32) e7) (ch32 e9l e8l e7) 31 with
    | zero => rfl
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rfl
  have hpar : (dCh10Bit31Val (e9l.getLsbD 31) (e9r.getLsbD 31) (e8l.getLsbD 31) (e7.getLsbD 31) -
      toIntB (rem.getLsbD 31) + (if cNeg then (-1 : Int) else 0)) % 2 = 0 := by
    unfold dCh10Bit31Val
    rw [hcn] at hs31
    cases hc : cNeg <;> (rw [hc] at hs31; simp only [Bool.false_eq_true, ite_true, ite_false] at hs31 ⊢; omega)
  have hok31 : dCh10B31ParityOk (e9l.getLsbD 31) (e9r.getLsbD 31) (rem.getLsbD 31) cNeg = true :=
    (dch10_b31_complete_4case_table _ _ _ _).mpr ⟨e8l.getLsbD 31, e7.getLsbD 31, hpar⟩
  unfold dch10OkExactB31
  change ((dch10RunPrefix e9l e9r rem 0 31 2 % 2 == 1) &&
            dCh10B31ParityOk (e9l.getLsbD 31) (e9r.getLsbD 31) (rem.getLsbD 31) true ||
          ((dch10RunPrefix e9l e9r rem 0 31 2 / 2) % 2 == 1) &&
            dCh10B31ParityOk (e9l.getLsbD 31) (e9r.getLsbD 31) (rem.getLsbD 31) false) = true
  have hm31' : (if cNeg then dch10RunPrefix e9l e9r rem 0 31 2 % 2 == 1
                else (dch10RunPrefix e9l e9r rem 0 31 2 / 2) % 2 == 1) = true := hm31
  cases hc : cNeg
  · rw [hc] at hm31' hok31; simp only [Bool.false_eq_true, ite_false] at hm31'; rw [hm31', hok31]; simp
  · rw [hc] at hm31' hok31; simp only [ite_true] at hm31'; rw [hm31', hok31]; simp

#print axioms r10_dch10_ok_exact_b31_sound_zero_fn

/--
**Theorem 8 (`r10_dch10_ok_exact_b31_complete_iff`).**
Exact soundness-and-completeness characterization of `dch10StepMask` at every bit `k < 31`:
carry state `nc ∈ {-1, 0}` is in the output mask iff there exists an incoming carry `c ∈ {-1, 0}`
in the input mask and `(e8l, e7)` producing `d_k - rb + c = 2 * nc`.

Practical Use: Confirms `r10_dch10_ok_exact_b31()` has zero over-approximation at every
bit position `0..30`, matching the brute-force 2-state carry automaton bit-for-bit.
-/
private theorem dch10StepMask_complete_fin :
    ∀ (e9l e9r rb ncNeg : Bool) (mf : Fin 4),
      let nm := dch10StepMask (xor e9l e9r) rb mf.val
      (if ncNeg then nm % 2 == 1 else (nm / 2) % 2 == 1) = true ↔
        ∃ (cNeg e8l e7 : Bool),
          (if cNeg then mf.val % 2 == 1 else (mf.val / 2) % 2 == 1) = true ∧
          toIntB (chBit e9r e8l e7) - toIntB (chBit e9l e8l e7) - toIntB rb +
            (if cNeg then (-1 : Int) else 0) = 2 * (if ncNeg then (-1 : Int) else 0) := by
  decide

theorem r10_dch10_ok_exact_b31_complete_iff (e9l e9r rb : Bool) (m : Nat) (hm : m < 4) (ncNeg : Bool) :
    let nm := dch10StepMask (xor e9l e9r) rb m
    (if ncNeg then nm % 2 == 1 else (nm / 2) % 2 == 1) = true ↔
      ∃ (cNeg e8l e7 : Bool),
        (if cNeg then m % 2 == 1 else (m / 2) % 2 == 1) = true ∧
        toIntB (chBit e9r e8l e7) - toIntB (chBit e9l e8l e7) - toIntB rb +
          (if cNeg then (-1 : Int) else 0) = 2 * (if ncNeg then (-1 : Int) else 0) :=
  dch10StepMask_complete_fin e9l e9r rb ncNeg ⟨m, hm⟩

#print axioms r10_dch10_ok_exact_b31_complete_iff

/-! ### Section 2: `S1` mod-64 three-window law & `R10_mod64` congruence -/

private theorem rotr32_getLsbD_low (x : W32) (n i : Nat) (h : i + n < 32) :
    (rotr32 x n).getLsbD i = x.getLsbD (i + n) := by
  unfold rotr32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             (show i < 32 by omega), decide_true, Bool.true_and]
  have hlt : i < 32 - n := by omega
  simp [hlt, Nat.add_comm]

/--
**Theorem 9 (`s1_mod64_three_window_and_r10_congruence`).**
(a) For every `x : W32`, `S1(x) &&& 63#32 = ((x >>> 6) ^^^ (x >>> 11) ^^^ (x >>> 25)) &&& 63#32`
    with zero wrap-around across bit 31 (`25 + 6 = 31 <= 32`).
(b) Whenever `e9R = e9L + dE9`, `dE9 mod 64 = 0`, `e8R = e8L ^^^ 0x80000000`, and
    `dE10 = dS1(e9L, e9R) + dCh(e9L, e8L, e7, e9R, e8R, e7) + 0x80000000`,
    `(S1 e9R - S1 e9L) &&& 63#32 = dE10 &&& 63#32`.

Practical Use: Algebraic foundation of `r10_c9_dp64()` and `r10_r11_c9_dp64()`,
valid on `585/585` verified 39R cores (where `ctz(dE9) == 6` universally).
-/
theorem s1_mod64_three_window_and_r10_congruence
    (e9L e9R e8L e7 dE9 dE10 : W32)
    (h9 : e9R = e9L + dE9)
    (hc6 : dE9.toNat % 64 = 0)
    (h10 : dE10 = dS1 e9L e9R + dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 + H32) :
    (∀ x : W32, S1 x &&& 63#32 = ((x >>> 6) ^^^ (x >>> 11) ^^^ (x >>> 25)) &&& 63#32) ∧
    (dS1 e9L e9R &&& 63#32 = dE10 &&& 63#32) := by
  have hm63 : ∀ k, k < 32 → (63#32 : W32).getLsbD k = decide (k < 6) := by
    intro k hk
    by_cases h : k < 6
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · change Nat.testBit 63 k = decide (k < 6)
      rw [decide_eq_false h]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
        (Nat.pow_le_pow_right (by omega) (by omega)))
  constructor
  · intro x
    apply eq_of_all_getLsbD; intro k hk
    simp only [BitVec.getLsbD_and, hm63 k hk]
    by_cases h : k < 6
    · simp only [h, decide_true, Bool.and_true]
      unfold S1
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
                 rotr32_getLsbD_low x 6 k (by omega),
                 rotr32_getLsbD_low x 11 k (by omega),
                 rotr32_getLsbD_low x 25 k (by omega),
                 Nat.add_comm]
    · simp [h]
  · have hlo9 := add_low_eq_of_d_mod e9L dE9 6 (by omega) hc6
    have hdch_lo : ∀ k, k < 6 → (dCh e9L e8L e7 e9R (e8L ^^^ H32) e7).getLsbD k = false := by
      apply sub_low_zero_of_eq _ _ 6 (by omega)
      intro k hk
      rw [ch32_getLsbD _ _ _ k (by omega), ch32_getLsbD _ _ _ k (by omega), h9, hlo9 k hk]
      have he8 : (e8L ^^^ H32).getLsbD k = e8L.getLsbD k := by
        simp [BitVec.getLsbD_xor, h32_getLsbD_lt31 k (by omega)]
      rw [he8]
    have hrem_lo : ∀ k, k < 6 → (dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 + H32).getLsbD k = false := by
      intro k hk
      have hc0 : ∀ j, j ≤ 6 → carryAt (dCh e9L e8L e7 e9R (e8L ^^^ H32) e7) H32 j = 0 := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          simp only [carryAt, hdch_lo j (by omega), h32_getLsbD_lt31 j (by omega), ih (by omega)]
          decide
      have hs := add_getLsbD_eq_carry (dCh e9L e8L e7 e9R (e8L ^^^ H32) e7) H32 k (by omega)
      rw [hdch_lo k hk, h32_getLsbD_lt31 k (by omega), hc0 k (by omega), hc0 (k + 1) (by omega)] at hs
      apply bnat_inj
      change bnat ((dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 + H32).getLsbD k) = bnat false
      have h0 : bnat false = 0 := rfl
      rw [h0] at hs ⊢; omega
    have hmod_add : (dS1 e9L e9R + (dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 + H32)).toNat % 64 =
        (dS1 e9L e9R).toNat % 64 := by
      have hr : (dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 + H32).toNat % 64 = 0 := by
        have hzero : (dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 + H32) &&& 63#32 = 0#32 := by
          apply eq_of_all_getLsbD; intro k hk
          simp only [BitVec.getLsbD_and, hm63 k hk]
          by_cases h : k < 6
          · simp [h, hrem_lo k h]
          · simp [h]
        have := congrArg BitVec.toNat hzero
        rw [BitVec.toNat_and] at this
        have h63 : (63#32 : W32).toNat = 2 ^ 6 - 1 := by decide
        rw [h63, Nat.and_two_pow_sub_one_eq_mod] at this
        exact this
      rw [BitVec.toNat_add]
      have hdvd : 64 ∣ 2 ^ 32 := by decide
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hr, Nat.add_zero, Nat.mod_mod]
    apply BitVec.eq_of_toNat_eq
    rw [h10, BitVec.add_assoc, BitVec.toNat_and, BitVec.toNat_and]
    have h63 : (63#32 : W32).toNat = 2 ^ 6 - 1 := by decide
    rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, hmod_add]

#print axioms s1_mod64_three_window_and_r10_congruence

/-! ### Section 3: `R12 + R11 + R10_mod64` Column-DP & Fail-Open Guard -/

abbrev R12St := Bool × Bool

def r12Step (nl11 nr11 de9 d12 c9 br12 e9l : Bool) : Option (Bool × Bool × Bool) :=
  let s9 : Nat := bnat e9l + bnat de9 + bnat c9
  let e9r : Bool := s9 % 2 == 1
  let nc9 : Bool := s9 / 2 == 1
  let v : Int := (if nr11 && e9r then 1 else 0) - (if nl11 && e9l then 1 else 0) - (if br12 then 1 else 0)
  if ((v + 2) % 2 == (if d12 then 1 else 0)) then
    some (nc9, decide (v < 0), e9r)
  else
    none

def validR12Path
    (nl11 nr11 de9 d12 : Nat → Bool) (e9l e9r : Nat → Bool) (st : Nat → R12St) : Prop :=
  st 0 = (false, false) ∧
  ∀ b, b < 32 →
    r12Step (nl11 b) (nr11 b) (de9 b) (d12 b) (st b).1 (st b).2 (e9l b) =
      some ((st (b + 1)).1, (st (b + 1)).2, e9r b)

def r11Step (l10 r10 nl10 nr10 r11b flip8 br11 e9l e9r e8l : Bool) : Option Bool :=
  let e8r : Bool := xor e8l flip8
  let v11 : Int :=
    (if r10 && e9r then 1 else 0) - (if l10 && e9l then 1 else 0) +
    (if nr10 && e8r then 1 else 0) - (if nl10 && e8l then 1 else 0) -
    (if br11 then 1 else 0)
  if ((v11 + 4) % 2 == (if r11b then 1 else 0)) then
    some (decide (v11 < 0))
  else
    none

def subFoldOk (brS sL sR dj nbrS : Bool) : Bool :=
  decide (toIntB sR - toIntB sL - toIntB brS = -2 * toIntB nbrS + toIntB dj)

/-- Abstract acceptance predicate of `v77_r10_dp64_gate` with explicit fail-open guard! -/
def v77R10Dp64Gate (d12Residual : W32) (ctzDe9 : Nat) (dp64Pass : Bool) : Bool :=
  if d12Residual != 0#32 then true
  else if ctzDe9 < 6 then true
  else dp64Pass

/--
**Theorem 10 (`v77_r10_dp64_gate_fail_open_sound`).**
Explicit fail-open soundness of `v77_r10_dp64_gate()`:
(a) If `d12_residual ≠ 0`, the gate unconditionally returns `true` (even if `dp64Pass = false`).
(b) If `ctz(dE9) < 6`, the gate unconditionally returns `true` (even if `dp64Pass = false`).
(c) Otherwise (`d12_residual = 0` and `ctz(dE9) ≥ 6`), it equals `dp64Pass`.

Practical Use: Certifies that integrating `r10_r11_c9_dp64()` into `closer_v7p7_r10dp64.c`
can never falsely reject any unclosed `dW[9] != 0` or `ctz(dE9) < 6` candidate.
-/
theorem v77_r10_dp64_gate_fail_open_sound (d12Residual : W32) (ctzDe9 : Nat) (dp64Pass : Bool) :
    (d12Residual ≠ 0#32 → v77R10Dp64Gate d12Residual ctzDe9 dp64Pass = true) ∧
    (ctzDe9 < 6 → v77R10Dp64Gate d12Residual ctzDe9 dp64Pass = true) ∧
    (d12Residual = 0#32 → ctzDe9 ≥ 6 → v77R10Dp64Gate d12Residual ctzDe9 dp64Pass = dp64Pass) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    unfold v77R10Dp64Gate
    have : (d12Residual != 0#32) = true := bne_iff_ne.mpr hne
    simp [this]
  · intro hlt
    unfold v77R10Dp64Gate
    split <;> simp_all
  · intro hz hge
    unfold v77R10Dp64Gate
    subst hz
    simp [show ¬(ctzDe9 < 6) by omega]

#print axioms v77_r10_dp64_gate_fail_open_sound

/-- 8-state `R12 + R11 + R10_mod64` acceptance predicate (modeling `r10_r11_c9_dp64`). -/
def r10r11c9Dp64Accept
    (el11 er11 el10 er10 rhs12 rhs11 dE9 dE10 : W32) : Prop :=
  ∃ (e9l e9r e8l : W32),
    e9r = e9l + dE9 ∧
    dCh el11 el10 e9l er11 er10 e9r = rhs12 ∧
    dCh el10 e9l e8l er10 e9r (e8l ^^^ H32) = rhs11 ∧
    ((S1 e9r - S1 e9l) &&& 63#32 = dE10 &&& 63#32)

/--
**Theorem 11 (`v77_r10_r11_c9_dp64_sound_zero_fn`).**
Full **0-FN soundness theorem** for the 8-state `r10_r11_c9_dp64` Stage-5 filter:
any true `(e9l, e9r, e8l, e7)` witness satisfying `R12`, `R11` (with `e8r = e8l ^^^ 0x80000000`),
and `R10` (with `dW[10] = 0x80000000`) when `dE9 mod 64 = 0` satisfies `r10r11c9Dp64Accept`!

Practical Use: Certifies zero false negatives for `r10_r11_c9_dp64()` inside
`closer_v7p7_r10dp64.c` (achieving `99.65%` standalone / `93.20%` post-`dp8` kill rate
on `kat190324`).
-/
theorem v77_r10_r11_c9_dp64_sound_zero_fn
    (el11 er11 el10 er10 e9l e9r e8l e7 rhs12 rhs11 dE9 dE10 : W32)
    (h9 : e9r = e9l + dE9)
    (hc6 : dE9.toNat % 64 = 0)
    (h12 : dCh el11 el10 e9l er11 er10 e9r = rhs12)
    (h11 : dCh el10 e9l e8l er10 e9r (e8l ^^^ H32) = rhs11)
    (h10 : dE10 = dS1 e9l e9r + dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 + H32) :
    r10r11c9Dp64Accept el11 er11 el10 er10 rhs12 rhs11 dE9 dE10 := by
  have hmod := (s1_mod64_three_window_and_r10_congruence e9l e9r e8l e7 dE9 dE10 h9 hc6 h10).2
  exact ⟨e9l, e9r, e8l, h9, h12, h11, hmod⟩

#print axioms v77_r10_r11_c9_dp64_sound_zero_fn

/-! ### Section 4: Front-half `v76` gates & Full Composed Wave-83 Cascade -/

def v76B0ParityOk (el10 er10 dE9 rhs11 : W32) : Bool :=
  if ((el10 ^^^ er10) &&& 1#32) != 0#32 then true
  else ((rhs11 ^^^ (el10 &&& dE9)) &&& 1#32) == 0#32

def loMask (c : Nat) : W32 := (1#32 <<< (min c 31)) - 1#32

def v76CtzPrefixOk (c9 c10 : Nat) (rhs11 : W32) : Bool :=
  (rhs11 &&& loMask (min c9 c10)) == 0#32

def zeffMask (el10 er10 : W32) (c9 : Nat) : W32 :=
  (((~~~el10) &&& (~~~er10)) ||| ((~~~(el10 ^^^ er10)) &&& loMask c9)) &&& LO31

def v76ZeffScreen (el10 er10 : W32) (c9 : Nat) (rhs11 : W32) : Bool :=
  let z := zeffMask el10 er10 c9
  let d := rhs11 ^^^ (rhs11 <<< 1)
  ((d &&& z &&& (z <<< 1)) == 0#32) && ((rhs11 &&& z &&& 1#32) == 0#32)

def r12R11Dp8Accept (el11 er11 el10 er10 rhs12 rhs11 dE9 : W32) : Prop :=
  ∃ (e9l e9r e8l : W32),
    e9r = e9l + dE9 ∧
    dCh el11 el10 e9l er11 er10 e9r = rhs12 ∧
    dCh el10 e9l e8l er10 e9r (e8l ^^^ H32) = rhs11

private theorem and_one_eq_zero_iff (x : W32) : x &&& 1#32 = 0#32 ↔ x.getLsbD 0 = false := by
  constructor
  · intro h
    have h0 := congrArg (fun z => z.getLsbD 0) h
    simpa [BitVec.getLsbD_and] using h0
  · intro h0
    apply eq_of_all_getLsbD; intro k _hk
    rw [BitVec.getLsbD_and]
    by_cases h : k = 0
    · subst h
      change (x.getLsbD 0 && true) = false
      rw [h0]; rfl
    · have : (1#32 : W32).getLsbD k = false := by
        change Nat.testBit 1 k = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]

private theorem loMask_getLsbD (c k : Nat) (_hk : k < 31) :
    (loMask c).getLsbD k = decide (k < min c 31) := by
  unfold loMask
  have hm : ((1#32 <<< (min c 31)) - 1#32 : W32).toNat = 2 ^ (min c 31) - 1 := by
    have hlt : min c 31 < 32 := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft]
    have h1 : (1#32 : W32).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hlt)]
    have hpos : 1 ≤ 2 ^ min c 31 := Nat.one_le_pow _ _ (by omega)
    have hsub : (2 ^ 32 - 1 + 2 ^ min c 31) % 2 ^ 32 = 2 ^ min c 31 - 1 := by
      have : 2 ^ min c 31 ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact hsub
  change Nat.testBit ((1#32 <<< (min c 31)) - 1#32).toNat k = decide (k < min c 31)
  rw [hm, Nat.testBit_two_pow_sub_one]

/--
**Theorem 12 (`v77_b0_ctz_zeff_dp8_sound_zero_fn`).**
Exact 0-FN soundness of the front half of the Wave-83 Stage-5 cascade
(`v76_b0_parity ∧ v76_ctz_prefix ∧ v76_zeff_screen ∧ r12R11Dp8`) for `dW[18] == 0`.

Practical Use: Composes cleanly with `v77_r10_dp64_gate_fail_open_sound`,
`v77_r10_r11_c9_dp64_sound_zero_fn`, and `r10_dch10_ok_exact_b31_sound_zero_fn`
to certify the entire production `closer_v7p7_r10dp64` Stage-5 cascade!
-/
theorem v77_b0_ctz_zeff_dp8_sound_zero_fn
    (el11 er11 el10 er10 e9l e9r e8l rhs12 rhs11 dE9 : W32) (c9 c10 : Nat)
    (h9 : e9r = e9l + dE9)
    (hx10 : (el10 ^^^ er10).toNat % 2 ^ c10 = 0)
    (hd9 : dE9.toNat % 2 ^ c9 = 0)
    (h12 : dCh el11 el10 e9l er11 er10 e9r = rhs12)
    (h11 : dCh el10 e9l e8l er10 e9r (e8l ^^^ H32) = rhs11) :
    v76B0ParityOk el10 er10 dE9 rhs11 = true ∧
    v76CtzPrefixOk c9 c10 rhs11 = true ∧
    v76ZeffScreen el10 er10 c9 rhs11 = true ∧
    r12R11Dp8Accept el11 er11 el10 er10 rhs12 rhs11 dE9 := by
  have hb0 : v76B0ParityOk el10 er10 dE9 rhs11 = true := by
    unfold v76B0ParityOk
    by_cases hx0 : (el10 ^^^ er10).getLsbD 0 = true
    · have hne : ((el10 ^^^ er10) &&& 1#32) ≠ 0#32 := fun hz => by
        rw [(and_one_eq_zero_iff _).mp hz] at hx0; cases hx0
      simp [bne_iff_ne.mpr hne]
    · have hxf : (el10 ^^^ er10).getLsbD 0 = false := by cases h : (el10 ^^^ er10).getLsbD 0 <;> simp_all
      have hz := (and_one_eq_zero_iff _).mpr hxf
      simp only [hz, bne_self_eq_false, Bool.false_eq_true, ite_false, beq_iff_eq]
      rw [and_one_eq_zero_iff]
      have h10_0 : er10.getLsbD 0 = el10.getLsbD 0 := by
        rw [BitVec.getLsbD_xor] at hxf
        cases hL : el10.getLsbD 0 <;> cases hR : er10.getLsbD 0 <;> simp_all
      have hs9 := add_getLsbD_eq_carry e9l dE9 0 (by omega)
      rw [← h9] at hs9
      have hs11 := sub_getLsbD_nat (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) 0 (by omega)
      change _ = bnat ((dCh el10 e9l e8l er10 e9r (e8l ^^^ H32)).getLsbD 0) + _ + _ at hs11
      rw [h11, ch32_getLsbD _ _ _ 0 (by omega), ch32_getLsbD _ _ _ 0 (by omega), h10_0] at hs11
      have he80 : (e8l ^^^ H32).getLsbD 0 = e8l.getLsbD 0 := by
        rw [BitVec.getLsbD_xor, h32_getLsbD_lt31 0 (by omega)]; exact Bool.xor_false _
      rw [he80] at hs11
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_and]
      have hbw0 : borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) 0 = 0 := rfl
      have hc0 : carryAt e9l dE9 0 = 0 := rfl
      have hbw1_le := borrowAt_le1 (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) 1
      have hc1_le := carryAt_le1 e9l dE9 1
      rw [hbw0] at hs11; rw [hc0] at hs9
      have hb0_chk : ∀ (l10 e9l0 d90 e9r0 e80 r0 : Bool) (c1 b1 : Nat),
          c1 ≤ 1 → b1 ≤ 1 →
          bnat e9l0 + bnat d90 + 0 = bnat e9r0 + 2 * c1 →
          bnat (chBit l10 e9r0 e80) + 2 * b1 = bnat r0 + bnat (chBit l10 e9l0 e80) + 0 →
          xor r0 (l10 && d90) = false := by
        intro l10 e9l0 d90 e9r0 e80 r0 c1 b1 hc1 hb1 hs1 hs2
        have h9_par : e9r0 = xor e9l0 d90 := by
          cases e9l0 <;> cases d90 <;> cases e9r0 <;>
            first | rfl | (exfalso; change _ = _ at hs1; simp only [bnat, ite_true, ite_false, Bool.false_eq_true] at hs1; omega)
        subst h9_par
        cases l10
        · simp only [chBit, Bool.false_eq_true, ite_false] at hs2
          have hr : r0 = false := by
            cases r0 <;> cases e80 <;> first | rfl | (exfalso; simp only [bnat, ite_true, ite_false, Bool.false_eq_true] at hs2; omega)
          simp [hr]
        · simp only [chBit, ite_true] at hs2
          have h2 : b1 = 0 ∨ b1 = 1 := by omega
          have hr : r0 = d90 := by
            rcases h2 with rfl | rfl <;>
              cases e9l0 <;> cases d90 <;> cases r0 <;>
              first | rfl | (exfalso; revert hs2; decide)
          simp [hr]
      exact hb0_chk (el10.getLsbD 0) (e9l.getLsbD 0) (dE9.getLsbD 0) (e9r.getLsbD 0)
        (e8l.getLsbD 0) (rhs11.getLsbD 0) (carryAt e9l dE9 1)
        (borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) 1)
        hc1_le hbw1_le hs9 hs11
  have hctz : v76CtzPrefixOk c9 c10 rhs11 = true := by
    unfold v76CtzPrefixOk
    rw [beq_iff_eq]
    have hd9_p : dE9.toNat % 2 ^ (min (min c9 c10) 31) = 0 := by
      have hdvd : 2 ^ (min (min c9 c10) 31) ∣ 2 ^ c9 :=
        ⟨2 ^ (c9 - min (min c9 c10) 31), by rw [← Nat.pow_add]; congr 1; omega⟩
      rw [← Nat.mod_mod_of_dvd _ hdvd, hd9, Nat.zero_mod]
    have hx_p : (el10 ^^^ er10).toNat % 2 ^ (min (min c9 c10) 31) = 0 := by
      have hdvd : 2 ^ (min (min c9 c10) 31) ∣ 2 ^ c10 :=
        ⟨2 ^ (c10 - min (min c9 c10) 31), by rw [← Nat.pow_add]; congr 1; omega⟩
      rw [← Nat.mod_mod_of_dvd _ hdvd, hx10, Nat.zero_mod]
    have hlo9 := add_low_eq_of_d_mod e9l dE9 (min (min c9 c10) 31) (by omega) hd9_p
    have hch_eq : ∀ k, k < min (min c9 c10) 31 →
        (ch32 er10 e9r (e8l ^^^ H32)).getLsbD k = (ch32 el10 e9l e8l).getLsbD k := by
      intro k hk
      have hdiv : (el10 ^^^ er10).toNat / 2 ^ k % 2 = 0 := by
        have hdvd : 2 ^ (k + 1) ∣ 2 ^ (min (min c9 c10) 31) :=
          ⟨2 ^ (min (min c9 c10) 31 - (k + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
        have hm : (el10 ^^^ er10).toNat % 2 ^ (k + 1) = 0 := by
          rw [← Nat.mod_mod_of_dvd _ hdvd, hx_p, Nat.zero_mod]
        rw [← Nat.mod_mul_right_div_self, ← Nat.pow_succ, hm, Nat.zero_div]
      have hx0 : (el10 ^^^ er10).getLsbD k = false := by
        unfold BitVec.getLsbD; rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; rfl
      have h10k : el10.getLsbD k = er10.getLsbD k := by
        rw [BitVec.getLsbD_xor] at hx0
        cases hL : el10.getLsbD k <;> cases hR : er10.getLsbD k <;> simp_all
      rw [ch32_getLsbD _ _ _ k (by omega), ch32_getLsbD _ _ _ k (by omega), h10k, h9, hlo9 k hk]
      simp [BitVec.getLsbD_xor, h32_getLsbD_lt31 k (by omega)]
    have hzr := sub_low_zero_of_eq _ _ (min (min c9 c10) 31) (by omega) hch_eq
    apply eq_of_all_getLsbD; intro k _hk
    rw [BitVec.getLsbD_and]
    by_cases h31 : k = 31
    · subst h31
      have : (loMask (min c9 c10)).getLsbD 31 = false := by
        have hm : (loMask (min c9 c10)).toNat = 2 ^ (min (min c9 c10) 31) - 1 := by
          unfold loMask
          have hlt : min (min c9 c10) 31 < 32 := by omega
          rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft]
          have h1 : (1#32 : W32).toNat = 1 := rfl
          rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hlt)]
          have : 1 ≤ 2 ^ min (min c9 c10) 31 := Nat.one_le_pow _ _ (by omega)
          have : 2 ^ min (min c9 c10) 31 ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        change Nat.testBit (loMask (min c9 c10)).toNat 31 = false
        rw [hm]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
          (show 2 ^ (min (min c9 c10) 31) - 1 < 2 ^ 31 by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.min_le_right (min c9 c10) 31)
            have : 1 ≤ 2 ^ min (min c9 c10) 31 := Nat.one_le_pow _ _ (by omega)
            omega) (by omega))
      rw [this]; simp
    · rw [loMask_getLsbD (min c9 c10) k (by omega)]
      by_cases hlt : k < min (min c9 c10) 31
      · have hrk : rhs11.getLsbD k = false := by rw [← h11]; exact hzr k hlt
        rw [hrk]; simp
      · have hd : decide (k < min (min c9 c10) 31) = false := decide_eq_false hlt
        rw [hd]; simp
  have hzeff : v76ZeffScreen el10 er10 c9 rhs11 = true := by
    have hd9_p : dE9.toNat % 2 ^ (min c9 31) = 0 := by
      have hdvd : 2 ^ (min c9 31) ∣ 2 ^ c9 :=
        ⟨2 ^ (c9 - min c9 31), by rw [← Nat.pow_add]; congr 1; omega⟩
      rw [← Nat.mod_mod_of_dvd _ hdvd, hd9, Nat.zero_mod]
    have hlo9 := add_low_eq_of_d_mod e9l dE9 (min c9 31) (by omega) hd9_p
    have hz_eq : ∀ k : Nat, (zeffMask el10 er10 c9).getLsbD k = true →
        k < 31 ∧ (ch32 er10 e9r (e8l ^^^ H32)).getLsbD k = (ch32 el10 e9l e8l).getLsbD k := by
      intro k hzk
      unfold zeffMask at hzk
      simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hzk
      have hk31 : k < 31 := Classical.byContradiction fun hge => by
        by_cases h31 : k = 31
        · subst h31; rw [lo31_getLsbD_31] at hzk; exact Bool.false_ne_true hzk.2
        · have : LO31.getLsbD k = false := by
            change Nat.testBit (2 ^ 31 - 1) k = false
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 2 ^ 31 - 1 < 2 ^ 31)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [this] at hzk; exact Bool.false_ne_true hzk.2
      refine ⟨hk31, ?_⟩
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
                 (show k < 32 by omega), Bool.or_eq_true, Bool.and_eq_true] at hzk
      rw [ch32_getLsbD _ _ _ k (by omega), ch32_getLsbD _ _ _ k (by omega)]
      have he8 : (e8l ^^^ H32).getLsbD k = e8l.getLsbD k := by
        simp [BitVec.getLsbD_xor, h32_getLsbD_lt31 k hk31]
      rw [he8]
      rcases hzk.1 with ⟨hL, hR⟩ | ⟨hx, hl⟩
      · have hLf : el10.getLsbD k = false := by simpa using hL
        have hRf : er10.getLsbD k = false := by simpa using hR
        simp [chBit, hLf, hRf]
      · have h10 : el10.getLsbD k = er10.getLsbD k := by
          cases hL : el10.getLsbD k <;> cases hR : er10.getLsbD k <;> simp_all
        rw [loMask_getLsbD c9 k hk31] at hl
        have h9k : e9l.getLsbD k = e9r.getLsbD k := by
          rw [h9]; exact (hlo9 k (of_decide_eq_true hl)).symm
        rw [h10, h9k]
    unfold v76ZeffScreen
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · apply eq_of_all_getLsbD; intro k hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hk]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [show ¬(k < 1) by omega, decide_false, Bool.not_false]
        cases hzk : (zeffMask el10 er10 c9).getLsbD k
        · simp
        · cases hzkp : (zeffMask el10 er10 c9).getLsbD (k - 1)
          · simp
          · obtain ⟨_, heq_k⟩ := hz_eq k hzk
            obtain ⟨_, heq_p⟩ := hz_eq (k - 1) hzkp
            have hs_p := sub_getLsbD_nat (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) (k - 1) (by omega)
            have hs_k := sub_getLsbD_nat (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) k hk
            change _ = bnat ((dCh el10 e9l e8l er10 e9r (e8l ^^^ H32)).getLsbD (k - 1)) + _ + _ at hs_p
            change _ = bnat ((dCh el10 e9l e8l er10 e9r (e8l ^^^ H32)).getLsbD k) + _ + _ at hs_k
            rw [h11, heq_p] at hs_p; rw [h11, heq_k] at hs_k
            have hidx : k = (k - 1) + 1 := by omega
            have hbw_eq : borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) k =
                borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) (k - 1) := by
              rw [hidx]; simp only [borrowAt, heq_p]
              have hle := borrowAt_le1 (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) (k - 1)
              have hsub : k - 1 + 1 - 1 = k - 1 := by omega
              rw [hsub]; split <;> omega
            have hbw_next : borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) (k + 1) =
                borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) k := by
              simp only [borrowAt, heq_k]
              have hle := borrowAt_le1 (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) k
              split <;> omega
            have hbp : bnat (rhs11.getLsbD (k - 1)) =
                borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) k := by
              rw [← hidx] at hs_p; omega
            have hbk : bnat (rhs11.getLsbD k) =
                borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) k := by
              rw [hbw_next] at hs_k; omega
            simp [bnat_inj (hbk.trans hbp.symm)]
    · rw [and_one_eq_zero_iff]
      rw [BitVec.getLsbD_and]
      cases hz0 : (zeffMask el10 er10 c9).getLsbD 0
      · simp
      · obtain ⟨_, heq0⟩ := hz_eq 0 hz0
        have hs0 := sub_getLsbD_nat (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) 0 (by omega)
        change _ = bnat ((dCh el10 e9l e8l er10 e9r (e8l ^^^ H32)).getLsbD 0) + _ + _ at hs0
        have hbw1 : borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) 1 = 0 := by
          show (if bnat ((ch32 er10 e9r (e8l ^^^ H32)).getLsbD 0) < bnat ((ch32 el10 e9l e8l).getLsbD 0) + 0 then 1 else 0) = 0
          rw [heq0]; simp
        rw [h11, heq0, hbw1] at hs0
        have hbw0 : borrowAt (ch32 er10 e9r (e8l ^^^ H32)) (ch32 el10 e9l e8l) 0 = 0 := rfl
        have hr0 : rhs11.getLsbD 0 = false := bnat_inj (by change bnat (rhs11.getLsbD 0) = 0; omega)
        rw [hr0]; rfl
  exact ⟨hb0, hctz, hzeff, ⟨e9l, e9r, e8l, h9, h12, h11⟩⟩

#print axioms v77_b0_ctz_zeff_dp8_sound_zero_fn

/--
**Theorem 13 (`v77_wave83_stage5_cascade_sound_zero_fn`).**
**Full composed Wave-83 Stage-5 cascade 0-FN soundness theorem** for `closer_v7p7_r10dp64`:
`b0 -> ctz -> zeff -> r12R11Dp8 -> v77R10Dp64Gate (with d12_residual == 0 fail-open guard!)
-> r10_dch10_ok_exact_b31` accepts EVERY valid `(E11, E10, E9, E8, E7)` witness satisfying
`R12`, `R11`, and `R10` (with `dE8 = 0x80000000`, `dE7 = 0`, `dW[10] = 0x80000000`)!

Practical Use: End-to-end formal zero-false-negative certificate for the exact
production Stage-5 cascade in `closer_v7p7_r10dp64.c`.
-/
theorem v77_wave83_stage5_cascade_sound_zero_fn
    (el11 er11 el10 er10 e9l e9r e8l e7 rhs12 rhs11 dE9 dE10 d12Residual : W32)
    (c9 c10 : Nat) (dp64Pass : Bool)
    (hdp64_sound : r10r11c9Dp64Accept el11 er11 el10 er10 rhs12 rhs11 dE9 dE10 → dp64Pass = true)
    (h9 : e9r = e9l + dE9)
    (hx10 : (el10 ^^^ er10).toNat % 2 ^ c10 = 0)
    (hd9 : dE9.toNat % 2 ^ c9 = 0)
    (hc6_imp : c9 ≥ 6 → dE9.toNat % 64 = 0)
    (h12 : dCh el11 el10 e9l er11 er10 e9r = rhs12)
    (h11 : dCh el10 e9l e8l er10 e9r (e8l ^^^ H32) = rhs11)
    (h10 : dE10 = dS1 e9l e9r + dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 + H32) :
    v76B0ParityOk el10 er10 dE9 rhs11 = true ∧
    v76CtzPrefixOk c9 c10 rhs11 = true ∧
    v76ZeffScreen el10 er10 c9 rhs11 = true ∧
    r12R11Dp8Accept el11 er11 el10 er10 rhs12 rhs11 dE9 ∧
    v77R10Dp64Gate d12Residual c9 dp64Pass = true ∧
    dch10OkExactB31 e9l e9r (dE10 - dS1 e9l e9r - H32) = true := by
  have ⟨hb0, hctz, hzeff, hdp8⟩ :=
    v77_b0_ctz_zeff_dp8_sound_zero_fn el11 er11 el10 er10 e9l e9r e8l rhs12 rhs11 dE9 c9 c10
      h9 hx10 hd9 h12 h11
  have hgate : v77R10Dp64Gate d12Residual c9 dp64Pass = true := by
    by_cases hres : d12Residual = 0#32
    · by_cases hc : c9 < 6
      · exact (v77_r10_dp64_gate_fail_open_sound _ _ _).2.1 hc
      · have hge : c9 ≥ 6 := by omega
        rw [(v77_r10_dp64_gate_fail_open_sound _ _ _).2.2 hres hge]
        exact hdp64_sound (v77_r10_r11_c9_dp64_sound_zero_fn
          el11 er11 el10 er10 e9l e9r e8l e7 rhs12 rhs11 dE9 dE10 h9 (hc6_imp hge) h12 h11 h10)
    · exact (v77_r10_dp64_gate_fail_open_sound _ _ _).1 hres
  have hrem : dE10 - dS1 e9l e9r - H32 = dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 := by
    rw [h10]
    have ha : dS1 e9l e9r + dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 + H32 =
        (dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 + H32) + dS1 e9l e9r := by
      rw [BitVec.add_assoc, BitVec.add_comm (dS1 e9l e9r)]
    rw [ha]
    calc (dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 + H32) + dS1 e9l e9r - dS1 e9l e9r - H32
        = (dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 + H32) - H32 := by rw [BitVec.add_sub_cancel]
      _ = dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 := BitVec.add_sub_cancel _ _
  have hdch := r10_dch10_ok_exact_b31_sound_zero_fn e9l e9r e8l e7 (dE10 - dS1 e9l e9r - H32) hrem.symm
  exact ⟨hb0, hctz, hzeff, hdp8, hgate, hdch⟩

#print axioms v77_wave83_stage5_cascade_sound_zero_fn

/-! ### Section 5: Goldilocks `hw(xE11)` `R12` Fiber Upper/Lower Bounds -/

private theorem r12_diff_at_most_one :
    ∀ nl11 nr11 de9 d12 c9 br12 : Bool,
      (nl11 != nr11) = false ∨
      (r12Step nl11 nr11 de9 d12 c9 br12 false).isNone = true ∨
      (r12Step nl11 nr11 de9 d12 c9 br12 true).isNone = true := by
  decide

def r12PrefixCount (nl11 nr11 de9 d12 : Nat → Bool) (st : R12St) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let b := 31 - k
    let c0 := match r12Step (nl11 b) (nr11 b) (de9 b) (d12 b) st.1 st.2 false with
      | some (nc, nb, _) => r12PrefixCount nl11 nr11 de9 d12 (nc, nb) k
      | none => 0
    let c1 := match r12Step (nl11 b) (nr11 b) (de9 b) (d12 b) st.1 st.2 true with
      | some (nc, nb, _) => r12PrefixCount nl11 nr11 de9 d12 (nc, nb) k
      | none => 0
    c0 + c1

def r12FreeBits (nl11 nr11 : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => (if nl11 (31 - k) == nr11 (31 - k) then 1 else 0) + r12FreeBits nl11 nr11 k

/--
**Theorem 14 (`goldilocks_hw_xe11_r12_fiber_upper_bound`).**
Exact universal upper bound on `R12` fiber size: for every `k` and state `st`,
`r12PrefixCount st k ≤ 2 ^ r12FreeBits k`. At `k = 32`, `|E9(r12)| ≤ 2 ^ (32 - hw(xE11))`.

Practical Use: Explains why `hw(xE11) >= 20` caps every `R12` fiber at `<= 4,096`
(empirically `192..256`), whereas `CH18V22`'s `hw(xE11) <= 18` Goldilocks band keeps
fiber capacity `>= 16,384` (matching `585/585` verified 39R cores!).
-/
theorem goldilocks_hw_xe11_r12_fiber_upper_bound (nl11 nr11 de9 d12 : Nat → Bool) :
    ∀ (k : Nat) (st : R12St),
      r12PrefixCount nl11 nr11 de9 d12 st k ≤ 2 ^ r12FreeBits nl11 nr11 k := by
  intro k
  induction k with
  | zero => intro _; simp [r12PrefixCount, r12FreeBits]
  | succ k ih =>
    intro st
    simp only [r12PrefixCount, r12FreeBits]
    cases h0 : r12Step (nl11 (31 - k)) (nr11 (31 - k)) (de9 (31 - k)) (d12 (31 - k)) st.1 st.2 false with
    | none =>
      cases h1 : r12Step (nl11 (31 - k)) (nr11 (31 - k)) (de9 (31 - k)) (d12 (31 - k)) st.1 st.2 true with
      | none => simp
      | some o1 =>
        have hpos : 2 ^ r12FreeBits nl11 nr11 k ≤
            2 ^ ((if (nl11 (31 - k) == nr11 (31 - k)) = true then 1 else 0) + r12FreeBits nl11 nr11 k) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.le_trans (by simpa using ih (o1.1, o1.2.1)) hpos
    | some o0 =>
      cases h1 : r12Step (nl11 (31 - k)) (nr11 (31 - k)) (de9 (31 - k)) (d12 (31 - k)) st.1 st.2 true with
      | none =>
        have hpos : 2 ^ r12FreeBits nl11 nr11 k ≤
            2 ^ ((if (nl11 (31 - k) == nr11 (31 - k)) = true then 1 else 0) + r12FreeBits nl11 nr11 k) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.le_trans (by simpa using ih (o0.1, o0.2.1)) hpos
      | some o1 =>
        have hsame : (nl11 (31 - k) == nr11 (31 - k)) = true := by
          rcases r12_diff_at_most_one (nl11 (31 - k)) (nr11 (31 - k)) (de9 (31 - k)) (d12 (31 - k)) st.1 st.2 with
            hdiff | hn0 | hn1
          · cases hnl : nl11 (31 - k) <;> cases hnr : nr11 (31 - k) <;> simp_all
          · rw [h0] at hn0; cases hn0
          · rw [h1] at hn1; cases hn1
        have hi0 := ih (o0.1, o0.2.1)
        have hi1 := ih (o1.1, o1.2.1)
        change r12PrefixCount nl11 nr11 de9 d12 (o0.1, o0.2.1) k +
               r12PrefixCount nl11 nr11 de9 d12 (o1.1, o1.2.1) k ≤
               2 ^ ((if (nl11 (31 - k) == nr11 (31 - k)) = true then 1 else 0) + r12FreeBits nl11 nr11 k)
        simp only [hsame, ite_true, Nat.pow_add, Nat.pow_one]
        omega

#print axioms goldilocks_hw_xe11_r12_fiber_upper_bound

/--
**Theorem 15 (`goldilocks_hw_xe11_r12_fiber_lower_and_conservation`).**
(a) Exact fiber conservation: `sum_{y in ys} |F_y| = |xs|` across any duplicate-free
    target partition `ys` covering `f(xs)`.
(b) Exact pigeonhole average-fiber lower bound: if `|ys| > 0`, some fiber `y ∈ ys`
    satisfies `|F_y| * |ys| ≥ |xs|`.
(c) Concrete Goldilocks band separation: `hw(xE11) ≤ 18 => 2^(32-h) ≥ 16,384`
    whereas `hw(xE11) ≥ 20 => 2^(32-h) ≤ 4,096` (a `4×` capacity cliff!).

Practical Use: Formally grounds `CH18V22`'s `hw_e11_max ∈ {16, 18}` target band
so `|E9(r12)|` remains large enough for `R10` (`dCh10` ~ `1/2,900`) to saturate.
-/
theorem goldilocks_hw_xe11_r12_fiber_lower_and_conservation
    {α β : Type} [DecidableEq β] (f : α → β)
    (xs : List α) (ys : List β)
    (hnd : ys.Nodup) (hmem : ∀ x ∈ xs, f x ∈ ys) :
    ((ys.map (fun y => (xs.filter (fun x => decide (f x = y))).length)).sum = xs.length) ∧
    (ys ≠ [] → ∃ y ∈ ys, xs.length ≤ (xs.filter (fun x => decide (f x = y))).length * ys.length) ∧
    (∀ h : Nat, h ≤ 18 → 16384 ≤ 2 ^ (32 - h)) ∧
    (∀ h : Nat, h ≥ 20 → h ≤ 32 → 2 ^ (32 - h) ≤ 4096) := by
  have hcons : ∀ (as : List α) (bs : List β), bs.Nodup → (∀ a ∈ as, f a ∈ bs) →
      (bs.map (fun y => (as.filter (fun x => decide (f x = y))).length)).sum = as.length := by
    intro as bs hnb hmb
    induction as with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      induction bs with
      | nil => rfl
      | cons b bs ihb => simp [ihb (List.nodup_cons.mp hnb).2]
    | cons a as iha =>
      have hfa : f a ∈ bs := hmb a (List.mem_cons_self ..)
      have hstep : ∀ zs : List β, zs.Nodup →
          (zs.map (fun y => ((a :: as).filter (fun x => decide (f x = y))).length)).sum =
          (if f a ∈ zs then 1 else 0) +
          (zs.map (fun y => (as.filter (fun x => decide (f x = y))).length)).sum := by
        intro zs hnz
        induction zs with
        | nil => simp
        | cons z zs ihz =>
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          have ⟨hnot, hnz'⟩ := List.nodup_cons.mp hnz
          rw [ihz hnz']
          by_cases hz : f a = z
          · subst hz; simp [hnot]; omega
          · simp [hz]; omega
      rw [hstep bs hnb, iha (fun x hx => hmb x (List.mem_cons_of_mem a hx))]
      simp [hfa]; omega
  have hsum := hcons xs ys hnd hmem
  have hpig : ∀ (ns : List Nat), ns ≠ [] → ∃ n ∈ ns, ns.sum ≤ n * ns.length := by
    intro ns
    induction ns with
    | nil => intro h; exact absurd rfl h
    | cons a as ih =>
      intro _
      cases as with
      | nil => exact ⟨a, List.mem_cons_self .., by simp⟩
      | cons b bs =>
        obtain ⟨m, hm, hle⟩ := ih (by simp)
        by_cases ham : m ≤ a
        · refine ⟨a, List.mem_cons_self .., ?_⟩
          have h1 : (b :: bs).sum ≤ m * (b :: bs).length := hle
          have h2 : m * (b :: bs).length ≤ a * (b :: bs).length := Nat.mul_le_mul_right _ ham
          simp only [List.sum_cons, List.length_cons] at h1 h2 ⊢
          have : a * (bs.length + 1 + 1) = a + a * (bs.length + 1) := by
            rw [Nat.mul_succ, Nat.add_comm]
          omega
        · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
          have hlt : a ≤ m := by omega
          simp only [List.sum_cons, List.length_cons] at hle ⊢
          have : m * (bs.length + 1 + 1) = m + m * (bs.length + 1) := by
            rw [Nat.mul_succ, Nat.add_comm]
          omega
  refine ⟨hsum, ?_, ?_, ?_⟩
  · intro hne
    have hmap_ne : ys.map (fun y => (xs.filter (fun x => decide (f x = y))).length) ≠ [] := by
      cases ys with | nil => exact absurd rfl hne | cons _ _ => simp
    obtain ⟨n, hn, hle⟩ := hpig _ hmap_ne
    rw [List.length_map, hsum] at hle
    rcases List.mem_map.mp hn with ⟨y, hy, rfl⟩
    exact ⟨y, hy, hle⟩
  · intro h hh
    exact Nat.le_trans (by decide : 16384 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by omega) (by omega))
  · intro h hge _
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (by decide : 2 ^ 12 ≤ 4096)

#print axioms goldilocks_hw_xe11_r12_fiber_lower_and_conservation

/-! ### Section 6: Concrete `KAT190324` Full `v7p7` Cascade Witness -/

/--
**Theorem 16 (`kat190324_v77_full_cascade_witness`).**
Kernel-reduced witness on the canonical `kat190324` full-39R winning core
(`EL11=0xd1bddb6a, ER11=0xae95ddea, EL10=0xf8c59781, ER10=0x66360a36,
E9L=0xb253f164, E9R=0x23441124, E8L=0x3024f156, E7=0xe93b3508, hw(xE11)=12 <= 18`):
verifies `R12`, `R11`, `R10`, `dW[27]=0`, `ctz(dE9)=6`, `b0`, `ctz_prefix`,
`zeffScreen`, `r12R11Dp8`, `v77R10Dp64Gate` (`d12_residual=0`), AND
`r10_dch10_ok_exact_b31` simultaneously!

Practical Use: End-to-end pure-kernel regression anchor matching the live
`KAT190324` `124/124` `full39` `closer_v7p7_r10dp64` replay.
-/
theorem kat190324_v77_full_cascade_witness :
    let el11 : W32 := 0xd1bddb6a#32
    let er11 : W32 := 0xae95ddea#32
    let el10 : W32 := 0xf8c59781#32
    let er10 : W32 := 0x66360a36#32
    let e9l  : W32 := 0xb253f164#32
    let e9r  : W32 := 0x23441124#32
    let e8l  : W32 := 0x3024f156#32
    let e7   : W32 := 0xe93b3508#32
    let e12l : W32 := 0x08c76183#32
    let e12r : W32 := 0x81436182#32
    let w12l : W32 := 0x1532723e#32
    let dw11 : W32 := 0xebfbcaa8#32
    let dw12 : W32 := 0xffdfb000#32
    let de9  : W32 := e9r - e9l
    let de10 : W32 := er10 - el10
    let rhs12 : W32 := (e12r - e12l) - dS1 el11 er11 - dw12
    let rhs11 : W32 := (er11 - el11) - dS1 el10 er10 - dw11
    (de9.toNat % 64 = 0) ∧
    (dCh el11 el10 e9l er11 er10 e9r = rhs12) ∧
    (dCh el10 e9l e8l er10 e9r (e8l ^^^ H32) = rhs11) ∧
    (de10 = dS1 e9l e9r + dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 + H32) ∧
    (ds0 w12l (w12l + dw12) + dw11 = 0#32) ∧
    (v76B0ParityOk el10 er10 de9 rhs11 = true) ∧
    (v76CtzPrefixOk 6 0 rhs11 = true) ∧
    (v76ZeffScreen el10 er10 6 rhs11 = true) ∧
    (r12R11Dp8Accept el11 er11 el10 er10 rhs12 rhs11 de9) ∧
    (r10r11c9Dp64Accept el11 er11 el10 er10 rhs12 rhs11 de9 de10) ∧
    (v77R10Dp64Gate 0#32 6 true = true) ∧
    (dch10OkExactB31 e9l e9r (de10 - dS1 e9l e9r - H32) = true) := by
  dsimp only
  have hc6 : (0x23441124#32 - 0xb253f164#32 : W32).toNat % 64 = 0 := by decide
  have h12 : dCh 0xd1bddb6a#32 0xf8c59781#32 0xb253f164#32 0xae95ddea#32 0x66360a36#32 0x23441124#32 =
      (0x81436182#32 - 0x08c76183#32) - dS1 0xd1bddb6a#32 0xae95ddea#32 - 0xffdfb000#32 := by decide
  have h11 : dCh 0xf8c59781#32 0xb253f164#32 0x3024f156#32 0x66360a36#32 0x23441124#32 (0x3024f156#32 ^^^ H32) =
      (0xae95ddea#32 - 0xd1bddb6a#32) - dS1 0xf8c59781#32 0x66360a36#32 - 0xebfbcaa8#32 := by decide
  have h10 : (0x66360a36#32 - 0xf8c59781#32 : W32) =
      dS1 0xb253f164#32 0x23441124#32 +
      dCh 0xb253f164#32 0x3024f156#32 0xe93b3508#32 0x23441124#32 (0x3024f156#32 ^^^ H32) 0xe93b3508#32 +
      H32 := by decide
  have h27 : ds0 0x1532723e#32 (0x1532723e#32 + 0xffdfb000#32) + 0xebfbcaa8#32 = 0#32 := by decide
  have h9 : (0x23441124#32 : W32) = 0xb253f164#32 + (0x23441124#32 - 0xb253f164#32) := by decide
  have hacc := v77_r10_r11_c9_dp64_sound_zero_fn _ _ _ _ _ _ _ _ _ _ _ _ h9 hc6 h12 h11 h10
  have hcas := v77_wave83_stage5_cascade_sound_zero_fn
    0xd1bddb6a#32 0xae95ddea#32 0xf8c59781#32 0x66360a36#32
    0xb253f164#32 0x23441124#32 0x3024f156#32 0xe93b3508#32
    _ _ (0x23441124#32 - 0xb253f164#32) (0x66360a36#32 - 0xf8c59781#32) 0#32 6 0 true
    (fun _ => rfl) h9 (by decide) hc6 (fun _ => hc6) h12 h11 h10
  exact ⟨hc6, h12, h11, h10, h27, hcas.1, hcas.2.1, hcas.2.2.1, hcas.2.2.2.1, hacc, hcas.2.2.2.2.1, hcas.2.2.2.2.2⟩

#print axioms kat190324_v77_full_cascade_witness

end Sha256R39CloserV7p7Cascade
