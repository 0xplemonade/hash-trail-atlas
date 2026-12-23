/-
  Sha256R39Sub80Laws.lean
  Pure-kernel Lean 4.35.0 formalization of the R=39 < 80 g algebraic unlock laws:
    1. Law L1e — Carry-Absorption Rescue Theorem:
       Simultaneous shift of (w17L, w17R, a17L, a17R, e17L, e17R) by +dw17 mod 2^32
       leaves all modular differences (dW17, dA17, dE17) and round-17 state differences
       identically invariant; exact necessary & sufficient bit-30 carry-out condition
       for flipping w17L[31] while preserving a17L[31]; exact iff existence theorem
       (w17L &&& 0x7fffffff ≠ a17L &&& 0x7fffffff); and connection to s21 = σ1(W17L)[21].
    2. Law L6 — Δσ1(W16) mod 64 Parity Collapse Theorem:
       For unmodified FIPS-180-4 sigma1 and xW16 = 0x11002000 (and any zero-carry
       additive dx with x + dx = x ^^^ 0x11002000), (sigma1(x + dx) - sigma1 x) mod 64
       collapses from 64 residues to exactly {0x18, 0x28} ({24, 40}), governed solely
       by the single parity bit l6S3 x = x[20] ^^ x[22] ^^ x[13]. Also proves mod 32,
       mod 16 (constant 8), bit-5 flip, bit-3 = 1, and non-vanishing mod 64.
    3. Law L6d — 4-State Zero-False-Kill Pre-Sieve DFA Soundness & Completeness:
       Transition table T[4][4] = {{0,1,0,2}, {1,1,1,1}, {0,3,2,2}, {1,3,2,3}}
       with start state 0 and accept set {0,2,3}. Proved sound (zero false kills!)
       by bit-by-bit subset-construction carry induction for any width n, specialized
       to n = 6 on SHA-256 ch32 (both +K and -K mod 64) and round-11 dE11 ≡ 0 (mod 64),
       plus exact completeness (↔) and non-triviality examples.

  Zero external imports, zero sorry, zero native_decide, zero bv_decide.
  Standard axioms only (propext, Classical.choice, Quot.sound).
-/

namespace Sha256R39Sub80Laws

-- ============================================================================
-- SHA-256 FIPS-180-4 Primitives on BitVec 32
-- ============================================================================

def rotr32 (x : BitVec 32) (r : Nat) : BitVec 32 :=
  (x >>> r) ||| (x <<< (32 - r))

def sigma1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

-- ============================================================================
-- Ripple-Carry Primitives & Exact Bridges to BitVec 32 Addition
-- ============================================================================

/-- Ripple-carry into bit k of a + b. -/
def addCarryIn (a b : BitVec 32) : Nat → Bool
  | 0 => false
  | k + 1 =>
      let ci := addCarryIn a b k
      let ai := a.getLsbD k
      let bi := b.getLsbD k
      (ai && bi) || (ai && ci) || (bi && ci)

/-- Carry-out of bit k (= carry-in to bit k + 1) of a + b. -/
def addCarryOut (a b : BitVec 32) (k : Nat) : Bool :=
  addCarryIn a b (k + 1)

private theorem addCarryIn_eq_bvCarry (x y : BitVec 32) :
    ∀ j : Nat, j < 32 → BitVec.carry j x y false = addCarryIn x y j := by
  intro j
  induction j with
  | zero =>
      intro _
      simp [addCarryIn, BitVec.carry_zero]
  | succ j ih =>
      intro hj
      simp [BitVec.carry_succ, ih (Nat.lt_of_succ_lt hj), addCarryIn, Bool.atLeastTwo]

private theorem getLsbD_add_eq (x y : BitVec 32) (i : Nat) (hi : i < 32) :
    (x + y).getLsbD i = ((x.getLsbD i).xor (y.getLsbD i)).xor (addCarryIn x y i) := by
  rw [BitVec.getLsbD_add hi, addCarryIn_eq_bvCarry x y i hi]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases addCarryIn x y i <;> rfl

private theorem nat_mod_pow2_succ (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * (n.testBit k).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : (n % (2 ^ k * 2)) % 2 ^ k = n % 2 ^ k := Nat.mod_mul_right_mod n (2 ^ k) 2
  have h2 : (n % (2 ^ k * 2)) / 2 ^ k = (n / 2 ^ k) % 2 := Nat.mod_mul_right_div_self n (2 ^ k) 2
  have h3 := Nat.mod_add_div (n % (2 ^ k * 2)) (2 ^ k)
  have hdiv : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
    rw [h1, h2] at h3
    exact h3.symm
  rw [hdiv]
  have hmod2 : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
  rcases hmod2 with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem addCarryIn_eq_decide_ge (x y : BitVec 32) :
    ∀ k : Nat, k ≤ 32 →
      addCarryIn x y k = decide (x.toNat % 2 ^ k + y.toNat % 2 ^ k ≥ 2 ^ k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [addCarryIn, Nat.mod_one]
  | succ k ih =>
      intro hk
      have hk_le : k ≤ 32 := Nat.le_of_succ_le hk
      have hk_lt : k < 32 := Nat.lt_of_succ_le hk
      have hci := ih hk_le
      have hx_bit : x.getLsbD k = x.toNat.testBit k := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hk_lt]
      have hy_bit : y.getLsbD k = y.toNat.testBit k := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hk_lt]
      have hx_mod := nat_mod_pow2_succ x.toNat k
      have hy_mod := nat_mod_pow2_succ y.toNat k
      have hx_lt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hy_lt : y.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      simp only [addCarryIn, hci, hx_bit, hy_bit]
      rw [hx_mod, hy_mod, hp]
      cases hx : x.toNat.testBit k <;> cases hy : y.toNat.testBit k <;>
        by_cases hc : x.toNat % 2 ^ k + y.toNat % 2 ^ k ≥ 2 ^ k <;>
        simp [hc] <;> omega

theorem addCarryOut_30_eq_decide_ge (x y : BitVec 32) :
    addCarryOut x y 30 = decide (x.toNat % 2 ^ 31 + y.toNat % 2 ^ 31 ≥ 2 ^ 31) := by
  exact addCarryIn_eq_decide_ge x y 31 (by omega)

-- ============================================================================
-- Helper Bit Formulas for rotr32, sigma1, and BitVec Masks
-- ============================================================================

private theorem rotr32_getLsbD (x : BitVec 32) (r k : Nat) (hr : 0 < r) (hr32 : r < 32) (hk : k < 32) :
    (rotr32 x r).getLsbD k = x.getLsbD ((k + r) % 32) := by
  unfold rotr32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k + r < 32
  · have hmod : (k + r) % 32 = k + r := Nat.mod_eq_of_lt hlt
    have hlt2 : k < 32 - r := by omega
    have hadd : r + k = k + r := Nat.add_comm r k
    simp [hmod, hlt2, hadd, hk]
  · have hmod : (k + r) % 32 = k - (32 - r) := by omega
    have hge : 32 - r ≤ k := by omega
    have hzero : x.getLsbD (k + r) = false := BitVec.getLsbD_of_ge x (k + r) (by omega)
    have hadd : r + k = k + r := Nat.add_comm r k
    simp [hadd, hzero, hmod, hge, hk]

private theorem sigma1_getLsbD (x : BitVec 32) (k : Nat) (hk : k < 32) :
    (sigma1 x).getLsbD k =
      ((x.getLsbD ((k + 17) % 32)).xor (x.getLsbD ((k + 19) % 32))).xor (x.getLsbD (k + 10)) := by
  unfold sigma1
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      rotr32_getLsbD x 17 k (by omega) (by omega) hk,
      rotr32_getLsbD x 19 k (by omega) (by omega) hk,
      BitVec.getLsbD_ushiftRight]
  have hadd : 10 + k = k + 10 := Nat.add_comm 10 k
  rw [hadd]

private theorem sigma1_xor (x y : BitVec 32) :
    sigma1 (x ^^^ y) = sigma1 x ^^^ sigma1 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hrhs : (sigma1 x ^^^ sigma1 y).getLsbD k =
      ((sigma1 x).getLsbD k).xor ((sigma1 y).getLsbD k) := BitVec.getLsbD_xor
  rw [sigma1_getLsbD (x ^^^ y) k hk, hrhs,
      sigma1_getLsbD x k hk, sigma1_getLsbD y k hk]
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD ((k + 17) % 32) <;> cases y.getLsbD ((k + 17) % 32) <;>
    cases x.getLsbD ((k + 19) % 32) <;> cases y.getLsbD ((k + 19) % 32) <;>
    cases x.getLsbD (k + 10) <;> cases y.getLsbD (k + 10) <;> rfl

private theorem lo31_toNat (x : BitVec 32) :
    (x &&& 0x7fffffff#32).toNat = x.toNat % 2 ^ 31 := by
  have h : (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 := by decide
  rw [BitVec.toNat_and, h]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 31

private theorem getLsbD_31_eq_decide (x : BitVec 32) :
    x.getLsbD 31 = decide (x.toNat ≥ 2 ^ 31) := by
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  by_cases hge : x.toNat ≥ 2 ^ 31
  · have hdiv : x.toNat / 2 ^ 31 = 1 := by omega
    simp [hge, hdiv]
  · have hdiv : x.toNat / 2 ^ 31 = 0 := by omega
    simp [hge, hdiv]

-- ============================================================================
-- Part 1: Law L1e — Carry-Absorption Rescue Theorem
-- ============================================================================

private theorem bv_neg_add_cancel (x : BitVec 32) : -x + x = 0#32 := by
  rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_add_neg_cancel (x : BitVec 32) : x + -x = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_add_sub_add_right (a b c : BitVec 32) : (a + c) - (b + c) = a - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
      BitVec.add_assoc a c, BitVec.sub_eq_add_neg (-b) c,
      BitVec.add_comm (-b) (-c), ← BitVec.add_assoc c (-c) (-b),
      bv_add_neg_cancel, BitVec.zero_add]

private theorem bv_add_sub_cancel_left (a b : BitVec 32) : (a + b) - a = b := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm a b, BitVec.add_assoc b a (-a),
      bv_add_neg_cancel, BitVec.add_zero]

/-- Shifting (w17L, w17R, a17L, a17R, e17L, e17R) simultaneously by +dw17 mod 2^32
    leaves all modular differences (dW17, dA17, dE17) and round-17 state differences
    identically invariant on both trails. -/
theorem l1e_shift_invariance
    (w17L dW17 a17L dA17 e17L dE17 dw17 : BitVec 32) :
    let w17R := w17L + dW17
    let a17R := a17L + dA17
    let e17R := e17L + dE17
    (w17R + dw17) - (w17L + dw17) = dW17 ∧
    (a17R + dw17) - (a17L + dw17) = dA17 ∧
    (e17R + dw17) - (e17L + dw17) = dE17 ∧
    (a17L + dw17) - (e17L + dw17) = a17L - e17L ∧
    (a17R + dw17) - (e17R + dw17) = a17R - e17R ∧
    (e17L + dw17) - (w17L + dw17) = e17L - w17L ∧
    (e17R + dw17) - (w17R + dw17) = e17R - w17R ∧
    (a17L + dw17) - (w17L + dw17) = a17L - w17L ∧
    (a17R + dw17) - (w17R + dw17) = a17R - w17R := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_add_sub_add_right, bv_add_sub_cancel_left]
  · rw [bv_add_sub_add_right, bv_add_sub_cancel_left]
  · rw [bv_add_sub_add_right, bv_add_sub_cancel_left]
  · rw [bv_add_sub_add_right]
  · rw [bv_add_sub_add_right]
  · rw [bv_add_sub_add_right]
  · rw [bv_add_sub_add_right]
  · rw [bv_add_sub_add_right]
  · rw [bv_add_sub_add_right]

/-- Exact bit-31 flip criterion in terms of the shift MSB and bit-30 carry-out. -/
theorem l1e_bit31_flip_iff (x dw : BitVec 32) :
    (x.getLsbD 31 != (x + dw).getLsbD 31) = true ↔
      (dw.getLsbD 31 != addCarryOut x dw 30) = true := by
  rw [getLsbD_add_eq x dw 31 (by omega)]
  change (x.getLsbD 31 != ((x.getLsbD 31).xor (dw.getLsbD 31)).xor (addCarryOut x dw 30)) = true ↔
    (dw.getLsbD 31 != addCarryOut x dw 30) = true
  cases x.getLsbD 31 <;> cases dw.getLsbD 31 <;> cases addCarryOut x dw 30 <;> decide

/-- Exact necessary and sufficient bit-30 carry-out condition for a shift dw17
    to flip w17L[31] while preserving a17L[31]. -/
theorem l1e_flip_w17_preserve_a17_iff (w17L a17L dw17 : BitVec 32) :
    ((w17L.getLsbD 31 != (w17L + dw17).getLsbD 31) = true ∧
     (a17L.getLsbD 31 == (a17L + dw17).getLsbD 31) = true) ↔
    ((addCarryOut w17L dw17 30 != addCarryOut a17L dw17 30) = true ∧
     dw17.getLsbD 31 = addCarryOut a17L dw17 30) := by
  rw [getLsbD_add_eq w17L dw17 31 (by omega), getLsbD_add_eq a17L dw17 31 (by omega)]
  change ((w17L.getLsbD 31 != ((w17L.getLsbD 31).xor (dw17.getLsbD 31)).xor (addCarryOut w17L dw17 30)) = true ∧
          (a17L.getLsbD 31 == ((a17L.getLsbD 31).xor (dw17.getLsbD 31)).xor (addCarryOut a17L dw17 30)) = true) ↔
         ((addCarryOut w17L dw17 30 != addCarryOut a17L dw17 30) = true ∧
          dw17.getLsbD 31 = addCarryOut a17L dw17 30)
  cases w17L.getLsbD 31 <;> cases a17L.getLsbD 31 <;> cases dw17.getLsbD 31 <;>
    cases addCarryOut w17L dw17 30 <;> cases addCarryOut a17L dw17 30 <;> decide

/-- Exact existence characterization: a carry-absorption shift dw17 flipping w17L[31]
    while preserving a17L[31] exists iff w17L and a17L differ in their low 31 bits. -/
theorem l1e_exists_rescue_shift_iff (w17L a17L : BitVec 32) :
    (∃ dw17 : BitVec 32,
      (w17L.getLsbD 31 != (w17L + dw17).getLsbD 31) = true ∧
      (a17L.getLsbD 31 == (a17L + dw17).getLsbD 31) = true) ↔
    (w17L &&& 0x7fffffff#32 != a17L &&& 0x7fffffff#32) = true := by
  constructor
  · rintro ⟨dw17, hw, ha⟩
    have ⟨hneq_c_b, _⟩ := (l1e_flip_w17_preserve_a17_iff w17L a17L dw17).mp ⟨hw, ha⟩
    have hneq_c : addCarryOut w17L dw17 30 ≠ addCarryOut a17L dw17 30 := by
      cases hc1 : addCarryOut w17L dw17 30 <;> cases hc2 : addCarryOut a17L dw17 30 <;> simp_all
    cases h : (w17L &&& 0x7fffffff#32 != a17L &&& 0x7fffffff#32)
    · have heq : (w17L &&& 0x7fffffff#32) = (a17L &&& 0x7fffffff#32) := by
        simpa [bne] using h
      have hmod_eq : w17L.toNat % 2 ^ 31 = a17L.toNat % 2 ^ 31 := by
        have := congrArg BitVec.toNat heq
        rwa [lo31_toNat, lo31_toNat] at this
      rw [addCarryOut_30_eq_decide_ge, addCarryOut_30_eq_decide_ge, hmod_eq] at hneq_c
      exact False.elim (hneq_c rfl)
    · rfl
  · intro hne_b
    have hne : w17L.toNat % 2 ^ 31 ≠ a17L.toNat % 2 ^ 31 := by
      intro heq
      have hbv : (w17L &&& 0x7fffffff#32) = (a17L &&& 0x7fffffff#32) := by
        apply BitVec.eq_of_toNat_eq
        rw [lo31_toNat, lo31_toNat, heq]
      simp [hbv] at hne_b
    have hlt_w : w17L.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (Nat.two_pow_pos 31)
    have hlt_a : a17L.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (Nat.two_pow_pos 31)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- Case lo31 w17L < lo31 a17L: choose dw17 = 2^32 - lo31 a17L (dw17[31] = true).
      let dwVal : Nat := 2 ^ 32 - a17L.toNat % 2 ^ 31
      have hdw_lo : 2 ^ 31 < dwVal := by omega
      have hdw_hi : dwVal < 2 ^ 32 := by omega
      let dw17 : BitVec 32 := BitVec.ofNat 32 dwVal
      refine ⟨dw17, ?_⟩
      rw [l1e_flip_w17_preserve_a17_iff]
      have hdw_toNat : dw17.toNat = dwVal := Nat.mod_eq_of_lt hdw_hi
      have hdw_mod31 : dw17.toNat % 2 ^ 31 = 2 ^ 31 - a17L.toNat % 2 ^ 31 := by
        rw [hdw_toNat]; omega
      have hdw_msb : dw17.getLsbD 31 = true := by
        rw [getLsbD_31_eq_decide, hdw_toNat]
        exact decide_eq_true (by omega)
      have hcw : addCarryOut w17L dw17 30 = false := by
        rw [addCarryOut_30_eq_decide_ge, hdw_mod31]
        exact decide_eq_false (by omega)
      have hca : addCarryOut a17L dw17 30 = true := by
        rw [addCarryOut_30_eq_decide_ge, hdw_mod31]
        exact decide_eq_true (by omega)
      simp [hcw, hca, hdw_msb]
    · -- Case lo31 w17L > lo31 a17L: choose dw17 = 2^31 - lo31 w17L (dw17[31] = false).
      let dwVal : Nat := 2 ^ 31 - w17L.toNat % 2 ^ 31
      have hdw_hi : dwVal < 2 ^ 31 := by omega
      have hdw_lt32 : dwVal < 2 ^ 32 := by omega
      let dw17 : BitVec 32 := BitVec.ofNat 32 dwVal
      refine ⟨dw17, ?_⟩
      rw [l1e_flip_w17_preserve_a17_iff]
      have hdw_toNat : dw17.toNat = dwVal := Nat.mod_eq_of_lt hdw_lt32
      have hdw_mod31 : dw17.toNat % 2 ^ 31 = dwVal := by
        rw [hdw_toNat]; exact Nat.mod_eq_of_lt hdw_hi
      have hdw_msb : dw17.getLsbD 31 = false := by
        rw [getLsbD_31_eq_decide, hdw_toNat]
        exact decide_eq_false (by omega)
      have hcw : addCarryOut w17L dw17 30 = true := by
        rw [addCarryOut_30_eq_decide_ge, hdw_mod31]
        exact decide_eq_true (by omega)
      have hca : addCarryOut a17L dw17 30 = false := by
        rw [addCarryOut_30_eq_decide_ge, hdw_mod31]
        exact decide_eq_false (by omega)
      refine ⟨by simp [hcw, hca], ?_⟩
      rw [hca]
      exact hdw_msb

/-- Full Law L1e Carry-Absorption Rescue Theorem: preserves all R17 differences
    and AL17[31] == AL16[31] while flipping w17L[31], with the exact bit-30 carry split. -/
theorem l1e_carry_absorption_rescue
    (w17L dW17 a17L dA17 e17L dE17 a16L : BitVec 32)
    (hlo : (w17L &&& 0x7fffffff#32 != a17L &&& 0x7fffffff#32) = true)
    (hmsb17 : a17L.getLsbD 31 = a16L.getLsbD 31) :
    ∃ dw17 : BitVec 32,
      let w17R := w17L + dW17
      let a17R := a17L + dA17
      let e17R := e17L + dE17
      (w17R + dw17) - (w17L + dw17) = dW17 ∧
      (a17R + dw17) - (a17L + dw17) = dA17 ∧
      (e17R + dw17) - (e17L + dw17) = dE17 ∧
      (a17L + dw17) - (e17L + dw17) = a17L - e17L ∧
      (e17L + dw17) - (w17L + dw17) = e17L - w17L ∧
      (w17L + dw17).getLsbD 31 = !(w17L.getLsbD 31) ∧
      (a17L + dw17).getLsbD 31 = a17L.getLsbD 31 ∧
      (a17L + dw17).getLsbD 31 = a16L.getLsbD 31 ∧
      (addCarryOut w17L dw17 30 != addCarryOut a17L dw17 30) = true ∧
      dw17.getLsbD 31 = addCarryOut a17L dw17 30 := by
  obtain ⟨dw17, hw, ha⟩ := (l1e_exists_rescue_shift_iff w17L a17L).mpr hlo
  have hinv := l1e_shift_invariance w17L dW17 a17L dA17 e17L dE17 dw17
  have hc := (l1e_flip_w17_preserve_a17_iff w17L a17L dw17).mp ⟨hw, ha⟩
  have hw_eq : (w17L + dw17).getLsbD 31 = !(w17L.getLsbD 31) := by
    cases h1 : w17L.getLsbD 31 <;> cases h2 : (w17L + dw17).getLsbD 31 <;> simp_all
  have ha_eq : (a17L + dw17).getLsbD 31 = a17L.getLsbD 31 := by
    cases h1 : a17L.getLsbD 31 <;> cases h2 : (a17L + dw17).getLsbD 31 <;> simp_all
  refine ⟨dw17, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.2.1,
    hw_eq, ha_eq, ha_eq.trans hmsb17, hc.1, hc.2⟩

/-- Exact bit-21 formula of σ1(W17L), connecting w17L[31] directly to s21. -/
theorem l1e_s21_bit_formula (w : BitVec 32) :
    (sigma1 w).getLsbD 21 = ((w.getLsbD 6).xor (w.getLsbD 8)).xor (w.getLsbD 31) := by
  simpa using sigma1_getLsbD w 21 (by omega)

-- ============================================================================
-- Part 2: Law L6 — Δσ1(W16) mod 64 Parity Collapse Theorem
-- ============================================================================

/-- Exact < 80 g W16 XOR mask (active bits 13, 24, 28). -/
def w16XorMask : BitVec 32 := 0x11002000#32

/-- Single parity bit governing Δσ1(W16) mod 64: w[20] ^^ w[22] ^^ w[13]. -/
def l6S3 (w : BitVec 32) : Bool :=
  ((w.getLsbD 20).xor (w.getLsbD 22)).xor (w.getLsbD 13)

theorem l6_sigma1_w16XorMask : sigma1 w16XorMask = 0x14044aa8#32 := by
  decide

theorem l6_sigma1_bit3_eq_l6S3 (w : BitVec 32) :
    (sigma1 w).getLsbD 3 = l6S3 w := by
  simpa [l6S3] using sigma1_getLsbD w 3 (by omega)

private theorem sub_and_3f_eq_low6 (a b : BitVec 32) :
    (a - b) &&& 0x3f#32 =
      BitVec.ofNat 32 (((a.toNat % 64) + (64 - b.toNat % 64)) % 64) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (0x3f#32 : BitVec 32).toNat = 2 ^ 6 - 1 := by decide
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub]
  have h1 : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 % 64 =
      (2 ^ 32 - b.toNat + a.toNat) % 64 := by
    exact Nat.mod_mul_right_mod _ 64 (2 ^ 26)
  have h2 : ((a.toNat % 64) + (64 - b.toNat % 64)) % 64 < 2 ^ 32 := by omega
  change (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 % 64 =
    ((a.toNat % 64) + (64 - b.toNat % 64)) % 64 % 2 ^ 32
  rw [h1, Nat.mod_eq_of_lt h2]
  have hb_lt : b.toNat < 2 ^ 32 := b.isLt
  have hdiv : 2 ^ 32 = 64 * 2 ^ 26 := by decide
  have hb_decomp : b.toNat = b.toNat % 64 + 64 * (b.toNat / 64) :=
    (Nat.mod_add_div b.toNat 64).symm
  have hsum : 2 ^ 32 - b.toNat + a.toNat =
      (a.toNat % 64 + (64 - b.toNat % 64)) + 64 * (2 ^ 26 - 1 - b.toNat / 64 + a.toNat / 64) := by
    omega
  rw [hsum, Nat.add_mul_mod_self_left]

private theorem xor28_sub_mod64 (n : Nat) (hn : n < 64) :
    ((n ^^^ 0x28) + (64 - n)) % 64 = if n.testBit 3 then 0x18 else 0x28 := by
  have : ∀ m : Fin 64, ((m.val ^^^ 0x28) + (64 - m.val)) % 64 =
      if m.val.testBit 3 then 0x18 else 0x28 := by decide
  exact this ⟨n, hn⟩

/-- Law L6 (Δσ1(W16) mod 64 Parity Collapse): for all w : BitVec 32,
    (sigma1 (w ^^^ 0x11002000) - sigma1 w) mod 64 is exactly 0x18 if l6S3 w else 0x28. -/
theorem l6_ds1_mod64_collapse (w : BitVec 32) :
    (sigma1 (w ^^^ w16XorMask) - sigma1 w) &&& 0x3f#32 =
      if l6S3 w then 0x18#32 else 0x28#32 := by
  rw [sigma1_xor, l6_sigma1_w16XorMask, sub_and_3f_eq_low6]
  have hxor_mod : (sigma1 w ^^^ 0x14044aa8#32).toNat % 64 =
      ((sigma1 w).toNat % 64) ^^^ 0x28 := by
    have hm64 : (64 : Nat) = 2 ^ 6 := by decide
    rw [BitVec.toNat_xor, hm64, ← Nat.and_two_pow_sub_one_eq_mod,
        ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_xor_distrib_right]
    have hconst : (0x14044aa8#32 : BitVec 32).toNat &&& (2 ^ 6 - 1) = 0x28 := by decide
    rw [hconst]
  have htb : ((sigma1 w).toNat % 64).testBit 3 = l6S3 w := by
    rw [← l6_sigma1_bit3_eq_l6S3 w, BitVec.getLsbD_eq_getElem (by omega),
        BitVec.getElem_eq_testBit_toNat, show (64 : Nat) = 2 ^ 6 by decide,
        Nat.testBit_mod_two_pow]
    simp
  rw [hxor_mod, xor28_sub_mod64 _ (Nat.mod_lt _ (by decide)), htb]
  cases l6S3 w <;> decide

/-- Law L6 for additive dW16 = ±2^13 ± 2^24 ± 2^28 (zero-carry flip x + dx = x ^^^ 0x11002000). -/
theorem l6_ds1_mod64_add_collapse (x dx : BitVec 32) (hzc : x + dx = x ^^^ w16XorMask) :
    (sigma1 (x + dx) - sigma1 x) &&& 0x3f#32 =
      if l6S3 x then 0x18#32 else 0x28#32 := by
  rw [hzc]
  exact l6_ds1_mod64_collapse x

private theorem add_eq_xor_of_and_eq_zero (x y : BitVec 32) (hdisj : x &&& y = 0#32) :
    x + y = x ^^^ y := by
  have hcarry : ∀ k : Nat, k ≤ 32 → addCarryIn x y k = false := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hk_lt : k < 32 := Nat.lt_of_succ_le hk
        have hci := ih (Nat.le_of_succ_le hk)
        have hbit : (x.getLsbD k && y.getLsbD k) = false := by
          have := congrArg (fun v => v.getLsbD k) hdisj
          simpa [BitVec.getLsbD_and, hk_lt] using this
        simp [addCarryIn, hci, hbit]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_add_eq x y k hk, hcarry k (Nat.le_of_lt hk), BitVec.getLsbD_xor]
  simp

/-- Disjoint additive corollary: when x &&& 0x11002000 = 0, x + 0x11002000 = x ^^^ 0x11002000. -/
theorem l6_ds1_add_disjoint_mod64 (x : BitVec 32) (hdisj : x &&& w16XorMask = 0#32) :
    (sigma1 (x + w16XorMask) - sigma1 x) &&& 0x3f#32 =
      if l6S3 x then 0x18#32 else 0x28#32 := by
  exact l6_ds1_mod64_add_collapse x w16XorMask (add_eq_xor_of_and_eq_zero x w16XorMask hdisj)

/-- Exact residue set, mod-32, mod-16 (constant 8), bit-5 parity flip, bit-3 = 1,
    and mod-64 non-vanishing corollaries of Law L6. -/
theorem l6_ds1_corollaries (w : BitVec 32) :
    let d := sigma1 (w ^^^ w16XorMask) - sigma1 w
    (d &&& 0x3f#32 = 0x18#32 ∨ d &&& 0x3f#32 = 0x28#32) ∧
    (d &&& 0x1f#32 = if l6S3 w then 0x18#32 else 0x08#32) ∧
    (d &&& 0x0f#32 = 0x08#32) ∧
    (d.getLsbD 5 = !(l6S3 w)) ∧
    (d.getLsbD 3 = true) ∧
    (d &&& 0x3f#32 ≠ 0#32) := by
  dsimp only
  have h64 := l6_ds1_mod64_collapse w
  have hm32 : (0x1f#32 : BitVec 32) = 0x3f#32 &&& 0x1f#32 := by decide
  have hm16 : (0x0f#32 : BitVec 32) = 0x3f#32 &&& 0x0f#32 := by decide
  have h32 : (sigma1 (w ^^^ w16XorMask) - sigma1 w) &&& 0x1f#32 =
      ((sigma1 (w ^^^ w16XorMask) - sigma1 w) &&& 0x3f#32) &&& 0x1f#32 := by
    rw [BitVec.and_assoc, ← hm32]
  have h16 : (sigma1 (w ^^^ w16XorMask) - sigma1 w) &&& 0x0f#32 =
      ((sigma1 (w ^^^ w16XorMask) - sigma1 w) &&& 0x3f#32) &&& 0x0f#32 := by
    rw [BitVec.and_assoc, ← hm16]
  have hb5 : (sigma1 (w ^^^ w16XorMask) - sigma1 w).getLsbD 5 =
      ((sigma1 (w ^^^ w16XorMask) - sigma1 w) &&& 0x3f#32).getLsbD 5 := by
    rw [BitVec.getLsbD_and]
    simp
  have hb3 : (sigma1 (w ^^^ w16XorMask) - sigma1 w).getLsbD 3 =
      ((sigma1 (w ^^^ w16XorMask) - sigma1 w) &&& 0x3f#32).getLsbD 3 := by
    rw [BitVec.getLsbD_and]
    simp
  rw [h32, h16, hb5, hb3, h64]
  cases l6S3 w <;> decide

-- ============================================================================
-- Part 3: Law L6d — 4-State Zero-False-Kill Pre-Sieve DFA Soundness & Exactness
-- ============================================================================

/-- Exact L6d transition table T[4][4] = {{0,1,0,2}, {1,1,1,1}, {0,3,2,2}, {1,3,2,3}}. -/
def l6dTrans (st sym : Fin 4) : Fin 4 :=
  match st.val, sym.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 2
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 2 | 2, 3 => 2
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 3
  | _, _ => 1

/-- Accept set {0, 2, 3} (state 1 is the unique dead/reject state). -/
def l6dAccept (st : Fin 4) : Bool :=
  st == 0 || st == 2 || st == 3

/-- One-bit transition using symbol sym = 2 * x_b + k_b. -/
def l6dStep (st : Fin 4) (xb kb : Bool) : Fin 4 :=
  l6dTrans st ⟨2 * xb.toNat + kb.toNat, by cases xb <;> cases kb <;> decide⟩

/-- Run L6d LSB-first for n bits starting from state 0. -/
def l6dRun (x K : BitVec 32) : Nat → Fin 4
  | 0 => 0
  | n + 1 => l6dStep (l6dRun x K n) (x.getLsbD n) (K.getLsbD n)

/-- Full 6-bit L6d pre-sieve check matching C99 l6d_check(xE10, K11). -/
def l6dCheck (x K : BitVec 32) : Bool :=
  l6dAccept (l6dRun x K 6)

/-- Subset-construction carry invariant: 0={false}, 1={}, 2={false,true}, 3={true}. -/
def l6dMem (st : Fin 4) (c : Bool) : Bool :=
  match st.val, c with
  | 0, false => true  | 0, true => false
  | 1, _ => false
  | 2, _ => true
  | 3, false => false | 3, true => true
  | _, _ => false

theorem l6d_mem_implies_accept (st : Fin 4) (c : Bool) (h : l6dMem st c = true) :
    l6dAccept st = true := by
  revert st c h
  decide

/-- Single-bit soundness: every valid carrying step keeps cNext inside l6dMem. -/
theorem l6d_step_sound
    (st : Fin 4) (xb kb cb cNext chL chR : Bool)
    (hmem : l6dMem st cb = true)
    (heq0 : xb = false → chL = chR)
    (hcarry : chR.toNat + kb.toNat + cb.toNat = chL.toNat + 2 * cNext.toNat) :
    l6dMem (l6dStep st xb kb) cNext = true := by
  have h : ∀ (s : Fin 4) (x k c c' l r : Bool),
      l6dMem s c = true →
      (x = false → l = r) →
      r.toNat + k.toNat + c.toNat = l.toNat + 2 * c'.toNat →
      l6dMem (l6dStep s x k) c' = true := by
    intro s x k c c' l r
    revert s x k c c' l r
    decide
  exact h st xb kb cb cNext chL chR hmem heq0 hcarry

/-- Ripple-carry tracking chR + K - chL over the low n bits. -/
def diffCarry (chR chL K : BitVec 32) : Nat → Bool
  | 0 => false
  | n + 1 =>
      let cb := diffCarry chR chL K n
      decide ((chR.getLsbD n).toNat + (K.getLsbD n).toNat + cb.toNat ≥ (chL.getLsbD n).toNat + 2)

private theorem diffCarry_step_and_sum (chR chL K : BitVec 32) :
    ∀ n : Nat, n ≤ 32 →
      ((chR.toNat % 2 ^ n + K.toNat % 2 ^ n =
        chL.toNat % 2 ^ n + 2 ^ n * (diffCarry chR chL K n).toNat) →
       ((chR - chL) + K).toNat % 2 ^ n = 0) ∧
      ((((chR - chL) + K).toNat % 2 ^ n = 0) →
       (chR.toNat % 2 ^ n + K.toNat % 2 ^ n =
        chL.toNat % 2 ^ n + 2 ^ n * (diffCarry chR chL K n).toNat)) := by
  intro n
  induction n with
  | zero =>
      intro _
      simp [diffCarry, Nat.mod_one]
  | succ n ih =>
      intro hn
      have hn_le : n ≤ 32 := Nat.le_of_succ_le hn
      have hn_lt : n < 32 := Nat.lt_of_succ_le hn
      have h_ih := ih hn_le
      have hr_mod := nat_mod_pow2_succ chR.toNat n
      have hl_mod := nat_mod_pow2_succ chL.toNat n
      have hk_mod := nat_mod_pow2_succ K.toNat n
      have hr_bit : chR.getLsbD n = chR.toNat.testBit n := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hn_lt]
      have hl_bit : chL.getLsbD n = chL.toNat.testBit n := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hn_lt]
      have hk_bit : K.getLsbD n = K.toNat.testBit n := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hn_lt]
      have hdiv_pow : 2 ^ 32 = 2 ^ (n + 1) * 2 ^ (32 - (n + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hrel : ∀ (m : Nat), m ≤ 32 →
          (((chR - chL) + K).toNat % 2 ^ m = 0 ↔
           (chR.toNat % 2 ^ m + K.toNat % 2 ^ m) % 2 ^ m = chL.toNat % 2 ^ m) := by
        intro m hm
        have hlt_l : chL.toNat < 2 ^ 32 := chL.isLt
        have hd : 2 ^ 32 = 2 ^ m * 2 ^ (32 - m) := by rw [← Nat.pow_add]; congr 1; omega
        have hsum_mod : ((chR - chL) + K).toNat % 2 ^ m =
            (2 ^ 32 - chL.toNat + chR.toNat + K.toNat) % 2 ^ m := by
          rw [BitVec.toNat_add, BitVec.toNat_sub]
          have hm1 : ((2 ^ 32 - chL.toNat + chR.toNat) % 2 ^ 32 + K.toNat) % 2 ^ 32 % 2 ^ m =
              ((2 ^ 32 - chL.toNat + chR.toNat) % 2 ^ 32 + K.toNat) % 2 ^ m := by
            rw [hd]; exact Nat.mod_mul_right_mod _ _ _
          rw [hm1]
          have hm2 : ((2 ^ 32 - chL.toNat + chR.toNat) % 2 ^ 32) % 2 ^ m =
              (2 ^ 32 - chL.toNat + chR.toNat) % 2 ^ m := by
            rw [hd]; exact Nat.mod_mul_right_mod _ _ _
          rw [Nat.add_mod ((2 ^ 32 - chL.toNat + chR.toNat) % 2 ^ 32) K.toNat (2 ^ m), hm2,
              ← Nat.add_mod]
        rw [hsum_mod]
        have hsub_add : 2 ^ 32 - chL.toNat + chR.toNat + K.toNat + chL.toNat =
            2 ^ 32 + chR.toNat + K.toNat := by omega
        have h2p : 2 ^ 32 % 2 ^ m = 0 := by rw [hd]; exact Nat.mul_mod_right _ _
        have hmod_r : (chR.toNat % 2 ^ m + K.toNat % 2 ^ m) % 2 ^ m =
            (chR.toNat + K.toNat) % 2 ^ m := by rw [← Nat.add_mod]
        rw [hmod_r]
        have hl_lt_m : chL.toNat % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
        constructor
        · intro hz
          have h1 : (2 ^ 32 - chL.toNat + chR.toNat + K.toNat + chL.toNat) % 2 ^ m =
              chL.toNat % 2 ^ m := by
            rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod]
          rw [hsub_add, Nat.add_assoc (2 ^ 32), Nat.add_mod (2 ^ 32), h2p, Nat.zero_add,
              Nat.mod_mod] at h1
          exact h1
        · intro heq
          have hcong : ((2 ^ 32 - chL.toNat + chR.toNat + K.toNat) % 2 ^ m +
              chL.toNat % 2 ^ m) % 2 ^ m = chL.toNat % 2 ^ m := by
            rw [← Nat.add_mod, hsub_add, Nat.add_assoc (2 ^ 32), Nat.add_mod (2 ^ 32), h2p,
                Nat.zero_add, Nat.mod_mod, heq]
          have ha_lt : (2 ^ 32 - chL.toNat + chR.toNat + K.toNat) % 2 ^ m < 2 ^ m :=
            Nat.mod_lt _ (Nat.two_pow_pos m)
          have hsub_zero : ∀ (A B P : Nat), A < P → B < P → (A + B) % P = B → A = 0 := by
            intro A B P hA hB hAB
            have hcase : A + B < P ∨ (P ≤ A + B ∧ A + B < P + P) := by omega
            rcases hcase with hlt_ab | ⟨hge_ab, hlt_ab2⟩
            · rw [Nat.mod_eq_of_lt hlt_ab] at hAB; omega
            · have hsub : (A + B) % P = A + B - P := by
                have h1 : A + B = (A + B - P) + P := by omega
                calc (A + B) % P = ((A + B - P) + P) % P := by rw [← h1]
                  _ = (A + B - P) % P := Nat.add_mod_right _ _
                  _ = A + B - P := Nat.mod_eq_of_lt (by omega)
              rw [hsub] at hAB; omega
          exact hsub_zero _ _ _ ha_lt hl_lt_m hcong
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      constructor
      · intro hsum
        rw [hrel (n + 1) hn]
        rw [hsum]
        cases diffCarry chR chL K (n + 1)
        · simp [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos (n + 1)))]
        · have hl1_lt : chL.toNat % 2 ^ (n + 1) < 2 ^ (n + 1) :=
            Nat.mod_lt _ (Nat.two_pow_pos (n + 1))
          simp [Nat.add_mod_right, Nat.mod_eq_of_lt hl1_lt]
      · intro hz1
        have heq1 : (chR.toNat % 2 ^ (n + 1) + K.toNat % 2 ^ (n + 1)) % 2 ^ (n + 1) =
            chL.toNat % 2 ^ (n + 1) := (hrel (n + 1) hn).mp hz1
        have hz0 : ((chR - chL) + K).toNat % 2 ^ n = 0 := by
          have : ((chR - chL) + K).toNat % 2 ^ (n + 1) % 2 ^ n =
              ((chR - chL) + K).toNat % 2 ^ n := by
            rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
          rw [← this, hz1, Nat.zero_mod]
        have hsum0 := h_ih.2 hz0
        rw [hr_mod, hk_mod, hl_mod] at heq1 ⊢
        simp only [diffCarry, hr_bit, hk_bit, hl_bit]
        have hl0_lt : chL.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
        have hbase :
            chR.toNat % 2 ^ n + 2 ^ n * (chR.toNat.testBit n).toNat +
            (K.toNat % 2 ^ n + 2 ^ n * (K.toNat.testBit n).toNat) =
            chL.toNat % 2 ^ n + 2 ^ n * ((chR.toNat.testBit n).toNat +
              (K.toNat.testBit n).toNat + (diffCarry chR chL K n).toNat) := by
          rw [Nat.mul_add, Nat.mul_add]
          omega
        rw [hbase] at heq1 ⊢
        have hstep_b : ∀ (r P : Nat) (_hr : r < P) (b1 b2 b3 c : Bool),
            (r + P * (b1.toNat + b2.toNat + c.toNat)) % (P * 2) = r + P * b3.toNat →
            r + P * (b1.toNat + b2.toNat + c.toNat) =
              r + P * b3.toNat +
                P * 2 * (decide (b1.toNat + b2.toNat + c.toNat ≥ b3.toNat + 2)).toNat := by
          intro r P hr b1 b2 b3 c hmod
          have hm2 : (r + P * 2) % (P * 2) = r := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r < P * 2)]
          have hm3 : (r + P * 3) % (P * 2) = r + P := by
            have : r + P * 3 = (r + P) + P * 2 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r + P < P * 2)]
          cases b1 <;> cases b2 <;> cases b3 <;> cases c <;>
            simp [Nat.mod_eq_of_lt (by omega : r < P * 2),
                  Nat.mod_eq_of_lt (by omega : r + P < P * 2)] at hmod ⊢
          all_goals try exact False.elim (by rw [hm2] at hmod; omega)
          all_goals try exact False.elim (by rw [hm3] at hmod; omega)
          all_goals try (rw [hm2] at hmod; omega)
          all_goals try (rw [hm3] at hmod; omega)
          all_goals omega
        rw [hpow] at heq1 ⊢
        exact hstep_b (chL.toNat % 2 ^ n) (2 ^ n) hl0_lt
          (chR.toNat.testBit n) (K.toNat.testBit n) (chL.toNat.testBit n)
          (diffCarry chR chL K n) heq1

/-- General n-bit soundness: any valid carrying trace of width n ≤ 32 with
    ((chR - chL) + K) % 2^n = 0 leaves diffCarry in l6dMem (l6dRun x K n). -/
theorem l6d_run_sound_n
    (x K chL chR : BitVec 32) :
    ∀ n : Nat, n ≤ 32 →
      (((chR - chL) + K).toNat % 2 ^ n = 0) →
      (∀ i : Nat, i < n → x.getLsbD i = false → chL.getLsbD i = chR.getLsbD i) →
      l6dMem (l6dRun x K n) (diffCarry chR chL K n) = true := by
  intro n
  induction n with
  | zero =>
      intro _ _ _
      rfl
  | succ n ih =>
      intro hn hz hzero
      have hn_le : n ≤ 32 := Nat.le_of_succ_le hn
      have hn_lt : n < 32 := Nat.lt_of_succ_le hn
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have hz0 : ((chR - chL) + K).toNat % 2 ^ n = 0 := by
        have : ((chR - chL) + K).toNat % 2 ^ (n + 1) % 2 ^ n =
            ((chR - chL) + K).toNat % 2 ^ n := by
          rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
        rw [← this, hz, Nat.zero_mod]
      have hmem := ih hn_le hz0 (fun i hi => hzero i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have hsum0 := (diffCarry_step_and_sum chR chL K n hn_le).2 hz0
      have hsum1 := (diffCarry_step_and_sum chR chL K (n + 1) hn).2 hz
      have hr_mod := nat_mod_pow2_succ chR.toNat n
      have hl_mod := nat_mod_pow2_succ chL.toNat n
      have hk_mod := nat_mod_pow2_succ K.toNat n
      have hr_bit : chR.getLsbD n = chR.toNat.testBit n := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hn_lt]
      have hl_bit : chL.getLsbD n = chL.toNat.testBit n := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hn_lt]
      have hk_bit : K.getLsbD n = K.toNat.testBit n := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hn_lt]
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have hcarry_eq :
          (chR.getLsbD n).toNat + (K.getLsbD n).toNat + (diffCarry chR chL K n).toNat =
          (chL.getLsbD n).toNat + 2 * (diffCarry chR chL K (n + 1)).toNat := by
        have heq_mul :
            2 ^ n * ((chR.getLsbD n).toNat + (K.getLsbD n).toNat + (diffCarry chR chL K n).toNat) =
            2 ^ n * ((chL.getLsbD n).toNat + 2 * (diffCarry chR chL K (n + 1)).toNat) := by
          rw [hr_bit, hk_bit, hl_bit]
          rw [hr_mod, hk_mod, hl_mod, hpow] at hsum1
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
          omega
        exact Nat.eq_of_mul_eq_mul_left hpos heq_mul
      exact l6d_step_sound (l6dRun x K n) (x.getLsbD n) (K.getLsbD n)
        (diffCarry chR chL K n) (diffCarry chR chL K (n + 1)) (chL.getLsbD n) (chR.getLsbD n)
        hmem (hzero n (Nat.lt_succ_self n)) hcarry_eq

private theorem and_3f_eq_zero_iff_mod64 (u : BitVec 32) :
    u &&& 0x3f#32 = 0#32 ↔ u.toNat % 64 = 0 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    have hm : (0x3f#32 : BitVec 32).toNat = 2 ^ 6 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod] at ht
    simpa using ht
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hm : (0x3f#32 : BitVec 32).toNat = 2 ^ 6 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    simpa using h

/-- Law L6d Zero-False-Kill Soundness Theorem (+K form):
    For ALL eL, eR, f, g, K : BitVec 32, if ((ch32 eR f g - ch32 eL f g) + K) mod 64 = 0,
    then l6dCheck (eL ^^^ eR) K = true. Never rejects a valid transition! -/
theorem l6d_ch32_zero_false_kills (eL eR f g K : BitVec 32)
    (heq : ((ch32 eR f g - ch32 eL f g) + K) &&& 0x3f#32 = 0#32) :
    l6dCheck (eL ^^^ eR) K = true := by
  have hz : ((ch32 eR f g - ch32 eL f g) + K).toNat % 2 ^ 6 = 0 :=
    (and_3f_eq_zero_iff_mod64 _).mp heq
  have hzero : ∀ i : Nat, i < 6 → (eL ^^^ eR).getLsbD i = false →
      (ch32 eL f g).getLsbD i = (ch32 eR f g).getLsbD i := by
    intro i _ hx
    have hbit : eL.getLsbD i = eR.getLsbD i := by
      rw [BitVec.getLsbD_xor] at hx
      cases h1 : eL.getLsbD i <;> cases h2 : eR.getLsbD i <;> simp_all
    simp [ch32, hbit]
  have hmem := l6d_run_sound_n (eL ^^^ eR) K (ch32 eL f g) (ch32 eR f g) 6 (by omega) hz hzero
  exact l6d_mem_implies_accept (l6dRun (eL ^^^ eR) K 6) (diffCarry (ch32 eR f g) (ch32 eL f g) K 6) hmem

private theorem bv_neg_sub (a b : BitVec 32) : -(a - b) = b - a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_sub]
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  omega

/-- Law L6d Zero-False-Kill Soundness Theorem (-K form, matching tpl0_cap_audit.c's K11 sign):
    For ALL eL, eR, f, g, K : BitVec 32, if ((ch32 eR f g - ch32 eL f g) - K) mod 64 = 0,
    then l6dCheck (eL ^^^ eR) K = true. -/
theorem l6d_ch32_sub_zero_false_kills (eL eR f g K : BitVec 32)
    (heq : ((ch32 eR f g - ch32 eL f g) - K) &&& 0x3f#32 = 0#32) :
    l6dCheck (eL ^^^ eR) K = true := by
  have hswap : ((ch32 eL f g - ch32 eR f g) + K) &&& 0x3f#32 = 0#32 := by
    have hneg : (ch32 eL f g - ch32 eR f g) + K = -((ch32 eR f g - ch32 eL f g) - K) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_sub]
      have hL : (ch32 eL f g).toNat < 2 ^ 32 := BitVec.isLt _
      have hR : (ch32 eR f g).toNat < 2 ^ 32 := BitVec.isLt _
      have hK : K.toNat < 2 ^ 32 := K.isLt
      omega
    rw [hneg]
    have hmz := (and_3f_eq_zero_iff_mod64 _).mp heq
    rw [and_3f_eq_zero_iff_mod64]
    rw [BitVec.toNat_neg]
    have hlt : ((ch32 eR f g - ch32 eL f g) - K).toNat < 2 ^ 32 := BitVec.isLt _
    have hdiv : 2 ^ 32 = 64 * 2 ^ 26 := by decide
    by_cases hz0 : ((ch32 eR f g - ch32 eL f g) - K).toNat = 0
    · simp [hz0]
    · have : (2 ^ 32 - ((ch32 eR f g - ch32 eL f g) - K).toNat) % 2 ^ 32 =
          2 ^ 32 - ((ch32 eR f g - ch32 eL f g) - K).toNat := by omega
      rw [this]; omega
  simpa [BitVec.xor_comm] using l6d_ch32_zero_false_kills eR eL f g K hswap

private theorem mask3f_getLsbD_lt (i : Nat) (h6 : i < 6) :
    (0x3f#32 : BitVec 32).getLsbD i = true := by
  have : ∀ k : Fin 6, (0x3f#32 : BitVec 32).getLsbD k.val = true := by decide
  exact this ⟨i, h6⟩

private theorem mask3f_getLsbD_ge (i : Nat) (h6 : ¬ i < 6) (hi : i < 32) :
    (0x3f#32 : BitVec 32).getLsbD i = false := by
  have : ∀ k : Fin 32, ¬ k.val < 6 → (0x3f#32 : BitVec 32).getLsbD k.val = false := by decide
  exact this ⟨i, hi⟩ h6

/-- Round-11 Bridge Corollary (dE11 ≡ 0 (mod 64) regime): when E9L ≡ E9R (mod 64),
    E8L ≡ E8R (mod 64), and dE11 ≡ 0 (mod 64), L6d accepts BOTH K11 = dS1_10 - ds1_w16
    and -K11 = ds1_w16 - dS1_10.
    Scope note: for general seeds with dE11 &&& 0x3f ≠ 0 (typical on full-M9 trails),
    include +dE11 in K11 = dS1_10 - ds1_w16 + dE11 and apply `l6d_ch32_zero_false_kills`
    with the same low-6 congruence on (E9, E8). -/
theorem l6d_round11_zero_false_kills
    (e10L e10R e9L e9R e8L e8R w16L w16R : BitVec 32)
    (he9 : e9L &&& 0x3f#32 = e9R &&& 0x3f#32)
    (he8 : e8L &&& 0x3f#32 = e8R &&& 0x3f#32)
    (hd11 : ((S1 e10R - S1 e10L) + (ch32 e10R e9R e8R - ch32 e10L e9L e8L) -
             (sigma1 w16R - sigma1 w16L)) &&& 0x3f#32 = 0#32) :
    let kTrue := (S1 e10R - S1 e10L) - (sigma1 w16R - sigma1 w16L)
    let kNeg  := (sigma1 w16R - sigma1 w16L) - (S1 e10R - S1 e10L)
    l6dCheck (e10L ^^^ e10R) kTrue = true ∧ l6dCheck (e10L ^^^ e10R) kNeg = true := by
  dsimp only
  have hch_eq : ch32 e10R e9R e8R &&& 0x3f#32 = ch32 e10R e9L e8L &&& 0x3f#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
    by_cases h6 : i < 6
    · have h9i : e9L.getLsbD i = e9R.getLsbD i := by
        have := congrArg (fun v => v.getLsbD i) he9
        rw [BitVec.getLsbD_and, BitVec.getLsbD_and, mask3f_getLsbD_lt i h6] at this
        simpa using this
      have h8i : e8L.getLsbD i = e8R.getLsbD i := by
        have := congrArg (fun v => v.getLsbD i) he8
        rw [BitVec.getLsbD_and, BitVec.getLsbD_and, mask3f_getLsbD_lt i h6] at this
        simpa using this
      simp [ch32, h9i, h8i]
    · rw [mask3f_getLsbD_ge i h6 hi]
      simp
  have hmod_ch : ((ch32 e10R e9L e8L - ch32 e10L e9L e8L) +
      ((S1 e10R - S1 e10L) - (sigma1 w16R - sigma1 w16L))) &&& 0x3f#32 = 0#32 := by
    have hch_mod : (ch32 e10R e9R e8R).toNat % 64 = (ch32 e10R e9L e8L).toNat % 64 := by
      have hm : (0x3f#32 : BitVec 32).toNat = 2 ^ 6 - 1 := by decide
      have := congrArg BitVec.toNat hch_eq
      rwa [BitVec.toNat_and, BitVec.toNat_and, hm,
           Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at this
    rw [and_3f_eq_zero_iff_mod64] at hd11 ⊢
    have hrearr :
        (ch32 e10R e9R e8R - ch32 e10L e9L e8L) +
          ((S1 e10R - S1 e10L) - (sigma1 w16R - sigma1 w16L)) =
        (S1 e10R - S1 e10L) + (ch32 e10R e9R e8R - ch32 e10L e9L e8L) -
          (sigma1 w16R - sigma1 w16L) := by
      rw [BitVec.sub_eq_add_neg (S1 e10R - S1 e10L),
          BitVec.sub_eq_add_neg ((S1 e10R - S1 e10L) + _),
          ← BitVec.add_assoc (ch32 e10R e9R e8R - ch32 e10L e9L e8L),
          BitVec.add_comm (ch32 e10R e9R e8R - ch32 e10L e9L e8L) (S1 e10R - S1 e10L)]
    have hd11' : ((ch32 e10R e9R e8R - ch32 e10L e9L e8L) +
        ((S1 e10R - S1 e10L) - (sigma1 w16R - sigma1 w16L))).toNat % 64 = 0 := by
      rw [hrearr]; exact hd11
    have hdiv : 2 ^ 32 = 64 * 2 ^ 26 := by decide
    have hstep : ∀ a b c : BitVec 32,
        ((a - b) + c).toNat % 64 = (a.toNat % 64 + (64 - b.toNat % 64) + c.toNat % 64) % 64 := by
      intro a b c
      rw [BitVec.toNat_add, BitVec.toNat_sub]
      have hm1 : ((2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 + c.toNat) % 2 ^ 32 % 64 =
          ((2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 + c.toNat) % 64 := by
        rw [hdiv]; exact Nat.mod_mul_right_mod _ _ _
      rw [hm1]
      have hm2 : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 % 64 =
          (2 ^ 32 - b.toNat + a.toNat) % 64 := by
        rw [hdiv]; exact Nat.mod_mul_right_mod _ _ _
      rw [Nat.add_mod _ c.toNat 64, hm2]
      have hb_lt : b.toNat < 2 ^ 32 := b.isLt
      have hb_d : b.toNat = b.toNat % 64 + 64 * (b.toNat / 64) := (Nat.mod_add_div _ _).symm
      have ha_d : a.toNat = a.toNat % 64 + 64 * (a.toNat / 64) := (Nat.mod_add_div _ _).symm
      have heq_a : 2 ^ 32 - b.toNat + a.toNat =
          (a.toNat % 64 + (64 - b.toNat % 64)) + 64 * (2 ^ 26 - 1 - b.toNat / 64 + a.toNat / 64) := by
        omega
      rw [heq_a, Nat.add_mul_mod_self_left, Nat.add_mod _ (c.toNat % 64) 64, Nat.mod_mod,
          ← Nat.add_mod]
    rw [hstep, ← hch_mod, ← hstep]
    exact hd11'
  have hmod_neg : ((ch32 e10R e9L e8L - ch32 e10L e9L e8L) -
      ((sigma1 w16R - sigma1 w16L) - (S1 e10R - S1 e10L))) &&& 0x3f#32 = 0#32 := by
    have heq_k : (ch32 e10R e9L e8L - ch32 e10L e9L e8L) -
        ((sigma1 w16R - sigma1 w16L) - (S1 e10R - S1 e10L)) =
        (ch32 e10R e9L e8L - ch32 e10L e9L e8L) +
        ((S1 e10R - S1 e10L) - (sigma1 w16R - sigma1 w16L)) := by
      have h1 : -((sigma1 w16R - sigma1 w16L) - (S1 e10R - S1 e10L)) =
          (S1 e10R - S1 e10L) - (sigma1 w16R - sigma1 w16L) := bv_neg_sub _ _
      rw [BitVec.sub_eq_add_neg _ ((sigma1 w16R - sigma1 w16L) - _), h1]
    rw [heq_k]
    exact hmod_ch
  exact ⟨l6d_ch32_zero_false_kills e10L e10R e9L e8L _ hmod_ch,
         l6d_ch32_sub_zero_false_kills e10L e10R e9L e8L _ hmod_neg⟩

-- Reverse direction helpers (Exact Completeness of L6d over all 4,096 6-bit (x, K) pairs):
-- used by `l6d_exact_iff` below.
private theorem l6d_step_complete (st : Fin 4) (xb kb cNext : Bool)
    (hmem : l6dMem (l6dStep st xb kb) cNext = true) :
    ∃ (cb chL chR : Bool),
      l6dMem st cb = true ∧
      (xb = false → chL = chR) ∧
      chR.toNat + kb.toNat + cb.toNat = chL.toNat + 2 * cNext.toNat := by
  have h : ∀ (s : Fin 4) (x k c' : Bool),
      l6dMem (l6dStep s x k) c' = true →
      ∃ (c l r : Bool),
        l6dMem s c = true ∧
        (x = false → l = r) ∧
        r.toNat + k.toNat + c.toNat = l.toNat + 2 * c'.toNat := by
    intro s x k c'
    revert s x k c'
    decide
  exact h st xb kb cNext hmem

private theorem l6d_run_complete_n (x K : BitVec 32) :
    ∀ (n : Nat), n ≤ 32 → ∀ (cOut : Bool),
      l6dMem (l6dRun x K n) cOut = true →
      ∃ (eL eR f g : BitVec 32),
        (∀ i : Nat, i < n → (eL ^^^ eR).getLsbD i = x.getLsbD i) ∧
        (ch32 eR f g).toNat % 2 ^ n + K.toNat % 2 ^ n =
          (ch32 eL f g).toNat % 2 ^ n + 2 ^ n * cOut.toNat := by
  intro n
  induction n with
  | zero =>
      intro _ cOut hmem
      have hc : cOut = false := by
        cases cOut <;> simp [l6dRun, l6dMem] at hmem ⊢
      refine ⟨0#32, 0#32, 0#32, 0#32, by intro i hi; omega, by simp [hc, Nat.mod_one]⟩
  | succ n ih =>
      intro hn cOut hmem
      have hn_le : n ≤ 32 := Nat.le_of_succ_le hn
      have hn_lt : n < 32 := Nat.lt_of_succ_le hn
      obtain ⟨cb, chL, chR, hcb, heq0, hstep⟩ :=
        l6d_step_complete (l6dRun x K n) (x.getLsbD n) (K.getLsbD n) cOut hmem
      obtain ⟨eL, eR, f, g, hxor, hsum⟩ := ih hn_le cb hcb
      -- Pick bit n of (eL, eR, f, g) realizing (x[n], chL, chR):
      -- g[n] = chL, f[n] = chR, eL[n] = false, eR[n] = x[n] (since x[n]=false => chL=chR)!
      let bit : BitVec 32 := 1#32 <<< n
      let eL' := (eL &&& ~~~bit)
      let eR' := (eR &&& ~~~bit) ||| (if x.getLsbD n then bit else 0#32)
      let f'  := (f  &&& ~~~bit) ||| (if chR then bit else 0#32)
      let g'  := (g  &&& ~~~bit) ||| (if chL then bit else 0#32)
      have hbit_eq : ∀ i : Nat, i < 32 → bit.getLsbD i = decide (i = n) := by
        intro i hi
        change (1#32 <<< n).getLsbD i = decide (i = n)
        rw [BitVec.getLsbD_shiftLeft]
        by_cases hlt : i < n
        · simp [hlt, show i ≠ n by omega]
        · have : i - n = 0 ↔ i = n := by omega
          by_cases heq : i = n
          · subst heq; simp [hi]
          · have hsub_pos : 0 < i - n := by omega
            have h1 : (1#32 : BitVec 32).getLsbD (i - n) = false := by
              rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
              have ht : (1#32 : BitVec 32).toNat = 1 := by decide
              rw [ht, Nat.testBit_eq_decide_div_mod_eq]
              have : 1 / 2 ^ (i - n) = 0 := Nat.div_eq_of_lt (by
                calc 1 < 2 := by decide
                  _ = 2 ^ 1 := by decide
                  _ ≤ 2 ^ (i - n) := Nat.pow_le_pow_right (by decide) hsub_pos)
              simp [this]
            simp [hlt, heq, h1]
      have hbit_ne : ∀ i : Nat, i < n → bit.getLsbD i = false := by
        intro i hi
        rw [hbit_eq i (by omega)]
        exact decide_eq_false (by omega)
      have hkeep_eL : ∀ i : Nat, i < n → eL'.getLsbD i = eL.getLsbD i := by
        intro i hi
        have hb := hbit_ne i hi
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hb]
        simp [show i < 32 by omega]
      have hkeep_eR : ∀ i : Nat, i < n → eR'.getLsbD i = eR.getLsbD i := by
        intro i hi
        have hb := hbit_ne i hi
        have hi32 : i < 32 := by omega
        cases hx : x.getLsbD n
        · simp only [eR', hx, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hb, hi32,
            Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.or_false, Bool.not_false,
            Bool.and_true, decide_true]
        · simp only [eR', hx, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hb, hi32,
            ↓reduceIte, Bool.or_false, Bool.not_false, Bool.and_true, decide_true]
      have hkeep_f : ∀ i : Nat, i < n → f'.getLsbD i = f.getLsbD i := by
        intro i hi
        have hb := hbit_ne i hi
        have hi32 : i < 32 := by omega
        cases hcr : chR
        · simp only [f', hcr, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hb, hi32,
            Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.or_false, Bool.not_false,
            Bool.and_true, decide_true]
        · simp only [f', hcr, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hb, hi32,
            ↓reduceIte, Bool.or_false, Bool.not_false, Bool.and_true, decide_true]
      have hkeep_g : ∀ i : Nat, i < n → g'.getLsbD i = g.getLsbD i := by
        intro i hi
        have hb := hbit_ne i hi
        have hi32 : i < 32 := by omega
        cases hcl : chL
        · simp only [g', hcl, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hb, hi32,
            Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.or_false, Bool.not_false,
            Bool.and_true, decide_true]
        · simp only [g', hcl, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hb, hi32,
            ↓reduceIte, Bool.or_false, Bool.not_false, Bool.and_true, decide_true]
      have hmod_keep : ∀ (u v : BitVec 32), (∀ i < n, u.getLsbD i = v.getLsbD i) →
          u.toNat % 2 ^ n = v.toNat % 2 ^ n := by
        intro u v huv
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hi : i < n
        · have hb := huv i hi
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getLsbD_eq_getElem (by omega),
              BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat] at hb
          simp [hi, hb]
        · simp [hi]
      have hbn : bit.getLsbD n = true := by rw [hbit_eq n hn_lt]; simp
      have heL_n : eL'.getLsbD n = false := by
        simp only [eL', BitVec.getLsbD_and, BitVec.getLsbD_not, hbn, hn_lt,
          decide_true, Bool.not_true, Bool.and_false]
      have heR_n : eR'.getLsbD n = x.getLsbD n := by
        cases hx : x.getLsbD n
        · simp only [eR', hx, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hbn, hn_lt,
            Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.or_false,
            decide_true, Bool.not_true, Bool.and_false]
        · simp only [eR', hx, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hbn, hn_lt,
            ↓reduceIte, decide_true, Bool.not_true, Bool.and_false, Bool.false_or]
      have hf_n : f'.getLsbD n = chR := by
        cases hcr : chR
        · simp only [f', hcr, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hbn, hn_lt,
            Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.or_false,
            decide_true, Bool.not_true, Bool.and_false]
        · simp only [f', hcr, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hbn, hn_lt,
            ↓reduceIte, decide_true, Bool.not_true, Bool.and_false, Bool.false_or]
      have hg_n : g'.getLsbD n = chL := by
        cases hcl : chL
        · simp only [g', hcl, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hbn, hn_lt,
            Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.or_false,
            decide_true, Bool.not_true, Bool.and_false]
        · simp only [g', hcl, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hbn, hn_lt,
            ↓reduceIte, decide_true, Bool.not_true, Bool.and_false, Bool.false_or]
      have hch_bit : ∀ (e a b : BitVec 32) (k : Nat), k < 32 →
          (ch32 e a b).getLsbD k =
            ((e.getLsbD k && a.getLsbD k).xor (!(e.getLsbD k) && b.getLsbD k)) := by
        intro e a b k hk
        simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hk,
          decide_true, Bool.true_and]
      have hchL_n : (ch32 eL' f' g').getLsbD n = chL := by
        rw [hch_bit _ _ _ _ hn_lt, heL_n, hf_n, hg_n]; simp
      have hchR_n : (ch32 eR' f' g').getLsbD n = chR := by
        rw [hch_bit _ _ _ _ hn_lt, heR_n, hf_n, hg_n]
        cases hx : x.getLsbD n
        · have hlr := heq0 hx; simp [hlr]
        · simp
      have hchL_keep : (ch32 eL' f' g').toNat % 2 ^ n = (ch32 eL f g).toNat % 2 ^ n :=
        hmod_keep _ _ (fun i hi => by simp [ch32, hkeep_eL i hi, hkeep_f i hi, hkeep_g i hi])
      have hchR_keep : (ch32 eR' f' g').toNat % 2 ^ n = (ch32 eR f g).toNat % 2 ^ n :=
        hmod_keep _ _ (fun i hi => by simp [ch32, hkeep_eR i hi, hkeep_f i hi, hkeep_g i hi])
      refine ⟨eL', eR', f', g', ?_, ?_⟩
      · intro i hi
        by_cases hlt : i < n
        · rw [BitVec.getLsbD_xor, hkeep_eL i hlt, hkeep_eR i hlt, ← BitVec.getLsbD_xor]
          exact hxor i hlt
        · have : i = n := by omega
          subst this
          rw [BitVec.getLsbD_xor, heL_n, heR_n]
          simp
      · rw [nat_mod_pow2_succ (ch32 eR' f' g').toNat n,
            nat_mod_pow2_succ K.toNat n,
            nat_mod_pow2_succ (ch32 eL' f' g').toNat n]
        have hr_b : (ch32 eR' f' g').toNat.testBit n = chR := by
          rw [← hchR_n, BitVec.getLsbD_eq_getElem hn_lt, BitVec.getElem_eq_testBit_toNat]
        have hl_b : (ch32 eL' f' g').toNat.testBit n = chL := by
          rw [← hchL_n, BitVec.getLsbD_eq_getElem hn_lt, BitVec.getElem_eq_testBit_toNat]
        have hk_b : K.toNat.testBit n = K.getLsbD n := by
          rw [BitVec.getLsbD_eq_getElem hn_lt, BitVec.getElem_eq_testBit_toNat]
        rw [hr_b, hl_b, hk_b, hchR_keep, hchL_keep, Nat.pow_succ, Nat.mul_assoc]
        have hma1 := Nat.mul_add (2 ^ n) chR.toNat (K.getLsbD n).toNat
        have hma2 := Nat.mul_add (2 ^ n) chL.toNat (2 * cOut.toNat)
        have hst := congrArg (fun t => 2 ^ n * t) hstep
        have hma3 := Nat.mul_add (2 ^ n) (chR.toNat + (K.getLsbD n).toNat) cb.toNat
        omega

private theorem l6dAccept_exists_mem (st : Fin 4) (h : l6dAccept st = true) :
    ∃ cOut : Bool, l6dMem st cOut = true := by
  rcases st with ⟨s, hs⟩
  match s, hs with
  | 0, _ => exact ⟨false, rfl⟩
  | 1, _ => simp [l6dAccept] at h
  | 2, _ => exact ⟨false, rfl⟩
  | 3, _ => exact ⟨true, rfl⟩

private theorem sub_add_mod64 (a b c : BitVec 32) :
    ((a - b) + c).toNat % 64 = (a.toNat % 64 + (64 - b.toNat % 64) + c.toNat % 64) % 64 := by
  have hdiv : 2 ^ 32 = 64 * 2 ^ 26 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  have hm1 : ((2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 + c.toNat) % 2 ^ 32 % 64 =
      ((2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 + c.toNat) % 64 := by
    rw [hdiv]; exact Nat.mod_mul_right_mod _ _ _
  rw [hm1]
  have hm2 : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 % 64 =
      (2 ^ 32 - b.toNat + a.toNat) % 64 := by
    rw [hdiv]; exact Nat.mod_mul_right_mod _ _ _
  rw [Nat.add_mod _ c.toNat 64, hm2]
  have hb_lt : b.toNat < 2 ^ 32 := b.isLt
  have hb_d : b.toNat = b.toNat % 64 + 64 * (b.toNat / 64) := (Nat.mod_add_div _ _).symm
  have ha_d : a.toNat = a.toNat % 64 + 64 * (a.toNat / 64) := (Nat.mod_add_div _ _).symm
  have heq_a : 2 ^ 32 - b.toNat + a.toNat =
      (a.toNat % 64 + (64 - b.toNat % 64)) + 64 * (2 ^ 26 - 1 - b.toNat / 64 + a.toNat / 64) := by
    omega
  rw [heq_a, Nat.add_mul_mod_self_left, Nat.add_mod _ (c.toNat % 64) 64, Nat.mod_mod,
      ← Nat.add_mod]

/-- Exact iff characterization of L6d over all 6-bit (x, K) pairs. -/
theorem l6d_exact_iff (x K : BitVec 32) :
    l6dCheck x K = true ↔
      ∃ (eL eR f g : BitVec 32),
        (eL ^^^ eR) &&& 0x3f#32 = x &&& 0x3f#32 ∧
        ((ch32 eR f g - ch32 eL f g) + K) &&& 0x3f#32 = 0#32 := by
  constructor
  · intro hacc
    obtain ⟨cOut, hc⟩ := l6dAccept_exists_mem (l6dRun x K 6) hacc
    obtain ⟨eL, eR, f, g, hxor, hsum⟩ := l6d_run_complete_n x K 6 (by omega) cOut hc
    refine ⟨eL, eR, f, g, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
      by_cases h6 : i < 6
      · rw [mask3f_getLsbD_lt i h6]
        simp [hxor i h6]
      · rw [mask3f_getLsbD_ge i h6 hi]
        simp
    · rw [and_3f_eq_zero_iff_mod64, sub_add_mod64]
      have hsum' : (ch32 eR f g).toNat % 64 + K.toNat % 64 =
          (ch32 eL f g).toNat % 64 + 64 * cOut.toNat := hsum
      have hl_lt : (ch32 eL f g).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
      have heq_m : (ch32 eR f g).toNat % 64 + (64 - (ch32 eL f g).toNat % 64) + K.toNat % 64 =
          64 * (1 + cOut.toNat) := by
        cases cOut <;> dsimp only [Bool.toNat] at hsum' ⊢ <;> omega
      rw [heq_m, Nat.mul_mod_right]
  · rintro ⟨eL, eR, f, g, hxor, hzero⟩
    have hrun_eq : l6dRun x K 6 = l6dRun (eL ^^^ eR) K 6 := by
      have hbit : ∀ i : Nat, i < 6 → (eL ^^^ eR).getLsbD i = x.getLsbD i := by
        intro i hi
        have := congrArg (fun v => v.getLsbD i) hxor
        rw [BitVec.getLsbD_and, BitVec.getLsbD_and, mask3f_getLsbD_lt i hi] at this
        simpa using this
      have hcongr : ∀ n : Nat, n ≤ 6 → l6dRun x K n = l6dRun (eL ^^^ eR) K n := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ihn =>
            intro hn
            simp [l6dRun, ihn (by omega), hbit n (by omega)]
      exact hcongr 6 (by omega)
    unfold l6dCheck
    rw [hrun_eq]
    exact l6d_ch32_zero_false_kills eL eR f g K hzero

/-- Non-vacuity witness: real KAT190324 R11 passes L6d, while (x=0, K=1) is rejected. -/
theorem l6d_kat190324_accept :
    l6dCheck (0xf8c59781#32 ^^^ 0x66360a36#32)
      ((S1 0x66360a36#32 - S1 0xf8c59781#32) -
       (sigma1 (0x51b443db#32 ^^^ w16XorMask) - sigma1 0x51b443db#32)) = true := by
  have hx : (0xf8c59781#32 : BitVec 32) ^^^ 0x66360a36#32 = 0x9ef39db7#32 := by decide
  have hs1 : S1 0x66360a36#32 = 0x845105da#32 := by decide
  have hs2 : S1 0xf8c59781#32 = 0x9517ce10#32 := by decide
  have hm1 : sigma1 (0x51b443db#32 ^^^ w16XorMask) = 0xbd86e554#32 := by decide
  have hm2 : sigma1 0x51b443db#32 = 0xa982affc#32 := by decide
  rw [hx, hs1, hs2, hm1, hm2]
  decide

theorem l6d_reject_zero_one : l6dCheck 0#32 1#32 = false := by
  decide

end Sha256R39Sub80Laws

-- ============================================================================
-- Strict Axiom Audit (declaration order)
-- ============================================================================
#print axioms Sha256R39Sub80Laws.addCarryOut_30_eq_decide_ge
#print axioms Sha256R39Sub80Laws.l1e_shift_invariance
#print axioms Sha256R39Sub80Laws.l1e_bit31_flip_iff
#print axioms Sha256R39Sub80Laws.l1e_flip_w17_preserve_a17_iff
#print axioms Sha256R39Sub80Laws.l1e_exists_rescue_shift_iff
#print axioms Sha256R39Sub80Laws.l1e_carry_absorption_rescue
#print axioms Sha256R39Sub80Laws.l1e_s21_bit_formula
#print axioms Sha256R39Sub80Laws.l6_sigma1_w16XorMask
#print axioms Sha256R39Sub80Laws.l6_sigma1_bit3_eq_l6S3
#print axioms Sha256R39Sub80Laws.l6_ds1_mod64_collapse
#print axioms Sha256R39Sub80Laws.l6_ds1_mod64_add_collapse
#print axioms Sha256R39Sub80Laws.l6_ds1_add_disjoint_mod64
#print axioms Sha256R39Sub80Laws.l6_ds1_corollaries
#print axioms Sha256R39Sub80Laws.l6d_mem_implies_accept
#print axioms Sha256R39Sub80Laws.l6d_step_sound
#print axioms Sha256R39Sub80Laws.l6d_run_sound_n
#print axioms Sha256R39Sub80Laws.l6d_ch32_zero_false_kills
#print axioms Sha256R39Sub80Laws.l6d_ch32_sub_zero_false_kills
#print axioms Sha256R39Sub80Laws.l6d_round11_zero_false_kills
#print axioms Sha256R39Sub80Laws.l6d_exact_iff
#print axioms Sha256R39Sub80Laws.l6d_kat190324_accept
#print axioms Sha256R39Sub80Laws.l6d_reject_zero_one
