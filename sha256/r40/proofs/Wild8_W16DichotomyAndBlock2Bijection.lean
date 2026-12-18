/-
Pure-kernel Lean 4 formalization — Wild Research Mission #8:
W[16] Carry-Forced Dichotomy, k ∈ {3,4,5} SHR-3/SHR-10 Uniqueness & Commutator Wall,
CORE_351 W[16] Exact 2^17 Pure-XOR Affine Fiber, and Exact Block-2 Connector Bijection
for Fixed-IV SHA-256 R=39.

Zero external dependencies, 0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 custom `axiom`,
0 `maxRecDepth` overrides. Every public theorem verified with `#print axioms`.
-/

namespace Wild8W16DichotomyAndBlock2

-- ============================================================================
-- Exact FIPS-180-4 SHA-256 32-bit Primitives (Pure Kernel)
-- ============================================================================

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def s0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def S0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def popcount32 (x : BitVec 32) : Nat :=
  (List.range 32).foldl (fun acc i => if x.getLsbD i then acc + 1 else acc) 0

-- ============================================================================
-- Shared Pure-Kernel BitVec Algebraic Helpers
-- ============================================================================

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_add_sub_cancel {w : Nat} (x y : BitVec w) : (x + y) - y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_add_cancel {w : Nat} (x y : BitVec w) : (x - y) + y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-y) y, bv_add_neg_self, BitVec.add_zero]

private theorem bv_add_left_cancel {w : Nat} (c a b : BitVec w) (h : c + a = c + b) : a = b := by
  have h1 : (a + c) - c = (b + c) - c := by
    rw [BitVec.add_comm a c, BitVec.add_comm b c, h]
  simpa [bv_add_sub_cancel] using h1

private theorem nat_xor_eq_add_of_and_eq_zero : ∀ a b : Nat, a &&& b = 0 → a ^^^ b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hand
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
          have h := congrArg (· / 2) hand
          rw [Nat.and_div_two_pow (n := 1)] at h
          simpa using h
        have hmod_and : (a % 2) &&& (b % 2) = 0 := by
          have h := congrArg (· % 2) hand
          rw [Nat.and_mod_two_pow (n := 1)] at h
          simpa using h
        have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) (b / 2) hdiv_and
        have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          simpa using (Nat.xor_div_two_pow (a := a) (b := b) (n := 1))
        have hmod_xor : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
          simpa using (Nat.xor_mod_two_pow (a := a) (b := b) (n := 1))
        have hbits : (a % 2) ^^^ (b % 2) = a % 2 + b % 2 := by
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp_all
        have hsplit : a ^^^ b = 2 * ((a ^^^ b) / 2) + (a ^^^ b) % 2 := by omega
        rw [hsplit, hdiv_xor, hmod_xor, hrec, hbits]
        omega

private theorem bitvec_add_xor_disjoint {w : Nat} (u c : BitVec w) (h : u &&& c = 0#w) :
    u ^^^ c = u + c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add]
  have hnat : u.toNat &&& c.toNat = 0 := by
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and] using ht
  have hsum := nat_xor_eq_add_of_and_eq_zero u.toNat c.toNat hnat
  have hlt : (u.toNat ^^^ c.toNat) < 2 ^ w := by
    rw [← BitVec.toNat_xor]; exact (u ^^^ c).isLt
  rw [← hsum, Nat.mod_eq_of_lt hlt]

private theorem bitvec_split_mask {w : Nat} (a m : BitVec w) :
    a = (a &&& ~~~m) + (a &&& m) := by
  have hdisj : (a &&& ~~~m) &&& (a &&& m) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hxor : (a &&& ~~~m) ^^^ (a &&& m) = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases m.getLsbD i <;> rfl
  rw [← bitvec_add_xor_disjoint _ _ hdisj, hxor]

private theorem rotr32_getLsbD (x : BitVec 32) (n j : Nat) (hn : n < 32) (hj : j < 32) :
    (rotr32 x n).getLsbD j = x.getLsbD ((j + n) % 32) := by
  simp only [rotr32, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    hj, decide_true, Bool.true_and]
  by_cases hlt : j + n < 32
  · have hjlt : j < 32 - n := by omega
    have hmod : (j + n) % 32 = j + n := Nat.mod_eq_of_lt hlt
    have hcomm : n + j = j + n := Nat.add_comm n j
    simp [hjlt, hmod, hcomm]
  · have hnj : ¬ (j < 32 - n) := by omega
    have h0 : x.getLsbD (n + j) = false := BitVec.getLsbD_of_ge x (n + j) (by omega)
    have hmod : (j + n) % 32 = j - (32 - n) := by omega
    simp [hnj, h0, hmod]

private theorem rotr32_xor (x y : BitVec 32) (n : Nat) (hn : n < 32) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, rotr32_getLsbD (x ^^^ y) n i hn hi,
      rotr32_getLsbD x n i hn hi, rotr32_getLsbD y n i hn hi, BitVec.getLsbD_xor]

theorem s0_32_xor (x y : BitVec 32) : s0_32 (x ^^^ y) = s0_32 x ^^^ s0_32 y := by
  unfold s0_32
  rw [rotr32_xor x y 7 (by omega), rotr32_xor x y 18 (by omega)]
  have hsh : (x ^^^ y) >>> 3 = (x >>> 3) ^^^ (y >>> 3) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  rw [hsh]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rotr32 x 7).getLsbD i <;> cases (rotr32 y 7).getLsbD i <;>
  cases (rotr32 x 18).getLsbD i <;> cases (rotr32 y 18).getLsbD i <;>
  cases (x >>> 3).getLsbD i <;> cases (y >>> 3).getLsbD i <;> rfl

theorem s1_32_xor (x y : BitVec 32) : s1_32 (x ^^^ y) = s1_32 x ^^^ s1_32 y := by
  unfold s1_32
  rw [rotr32_xor x y 17 (by omega), rotr32_xor x y 19 (by omega)]
  have hsh : (x ^^^ y) >>> 10 = (x >>> 10) ^^^ (y >>> 10) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  rw [hsh]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rotr32 x 17).getLsbD i <;> cases (rotr32 y 17).getLsbD i <;>
  cases (rotr32 x 19).getLsbD i <;> cases (rotr32 y 19).getLsbD i <;>
  cases (x >>> 10).getLsbD i <;> cases (y >>> 10).getLsbD i <;> rfl

-- ============================================================================
-- PART 1: k ∈ {3, 4, 5} SHR-3/SHR-10 Uniqueness & [s0, s1] Commutator Wall
-- ============================================================================

/-- Over all 32 single-bit shifts `2^k`, `hw(s0(s0(2^k))) = 2` holds iff `k ∈ {3, 4, 5}`. -/
theorem hw_s0_sq_unit_eq_2_iff :
    ∀ k : Fin 32,
      popcount32 (s0_32 (s0_32 (1#32 <<< k.val))) = 2 ↔
        k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by
  decide

/-- For every `k ∈ {3, 4, 5}`, `hw(s1(2^k)) = 2` (via SHR-10 truncation). -/
theorem hw_s1_unit_eq_2_of_k_345 :
    ∀ k : Fin 32, (k.val = 3 ∨ k.val = 4 ∨ k.val = 5) →
      popcount32 (s1_32 (1#32 <<< k.val)) = 2 := by
  decide

/-- Exact `[s0, s1]` commutator dichotomy:
    - For `k ∈ {28, 29, 30, 31}`, `[s0, s1](2^k) = 0` (exact 9-word zero-commutator island).
    - For `k ∈ {3, 4, 5}`, `[s0, s1](2^k) ≠ 0` (structural obstruction at `t = 26`). -/
theorem commutator_k28_31_zero_and_k345_nonzero :
    ∀ k : Fin 32,
      (k.val ≥ 28 → s0_32 (s1_32 (1#32 <<< k.val)) ^^^ s1_32 (s0_32 (1#32 <<< k.val)) = 0#32) ∧
      ((k.val = 3 ∨ k.val = 4 ∨ k.val = 5) →
        s0_32 (s1_32 (1#32 <<< k.val)) ^^^ s1_32 (s0_32 (1#32 <<< k.val)) ≠ 0#32) := by
  decide

-- ============================================================================
-- PART 2: Universal Mask-Addition Bijection & W[16] Carry-Forced Dichotomy
-- ============================================================================

private theorem bv_submask_xor_eq_sub {w : Nat} (v x : BitVec w) (hsub : v &&& x = v) :
    v ^^^ x = x - v := by
  have hdisj : (v ^^^ x) &&& v = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hs := congrArg (fun u => u.getLsbD i) hsub
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hs ⊢
    cases hv : v.getLsbD i <;> cases hx : x.getLsbD i <;> simp_all
  have hxor : (v ^^^ x) ^^^ v = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases v.getLsbD i <;> cases x.getLsbD i <;> rfl
  have hadd : (v ^^^ x) + v = x := by
    rw [← bitvec_add_xor_disjoint _ _ hdisj, hxor]
  have hsub2 := congrArg (· - v) hadd
  rw [bv_add_sub_cancel] at hsub2
  exact hsub2

private theorem two_pow_split {w : Nat} (hw : 0 < w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  cases w with
  | zero => omega
  | succ w' => simp [Nat.pow_succ, Nat.mul_comm]

private theorem bv_toNat_lt_half_of_msb_false {w : Nat} (hw : 0 < w) (v : BitVec w)
    (hmsb : v.getLsbD (w - 1) = false) :
    v.toNat < 2 ^ (w - 1) := by
  have hlt : v.toNat < 2 ^ w := v.isLt
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_split hw
  have hbit : v.toNat / 2 ^ (w - 1) % 2 = 0 := by
    have htest := BitVec.getLsbD_eq_getElem (x := v) (i := w - 1) (by omega)
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq] at htest
    rw [htest] at hmsb
    have hne : v.toNat / 2 ^ (w - 1) % 2 ≠ 1 := by
      intro heq; simp [heq] at hmsb
    omega
  have hq : v.toNat / 2 ^ (w - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    omega
  have hq0 : v.toNat / 2 ^ (w - 1) = 0 := by
    match h : v.toNat / 2 ^ (w - 1) with
    | 0 => rfl
    | 1 => rw [h] at hbit; exact absurd hbit (by decide)
    | n + 2 => omega
  have hpos := Nat.two_pow_pos (w - 1)
  have hdiv := Nat.div_add_mod v.toNat (2 ^ (w - 1))
  rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
  have hmod := Nat.mod_lt v.toNat hpos
  omega

/-- All-width universal mask-addition bijection (ZERO case splits!):
    For ANY mask `x` with MSB = 0 and submask `y0 ≤_bit x`, letting `d = (y0 ^^^ x) - y0`,
    a word `y` satisfies `(y + d) ^^^ y = x` if and only if `y &&& x = y0`. -/
theorem bv_add_xor_mask_iff {w : Nat} (hw : 0 < w) (y x y0 : BitVec w)
    (hsub0 : y0 &&& x = y0) (hmsb : x.getLsbD (w - 1) = false) :
    (y + ((y0 ^^^ x) - y0)) ^^^ y = x ↔ y &&& x = y0 := by
  let u := y &&& ~~~x
  let v := y &&& x
  have hy_split : y = u + v := bitvec_split_mask y x
  have hsubv : v &&& x = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [v, BitVec.getLsbD_and]
    cases y.getLsbD i <;> cases x.getLsbD i <;> rfl
  have hu_disj : ∀ z : BitVec w, z &&& x = z → u &&& z = 0#w := by
    intro z hz
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hzi := congrArg (fun t => t.getLsbD i) hz
    simp only [u, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and] at hzi ⊢
    cases hx : x.getLsbD i <;> cases hz2 : z.getLsbD i <;> simp_all
  have hsub_vx : (v ^^^ x) &&& x = v ^^^ x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hvi := congrArg (fun t => t.getLsbD i) hsubv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hvi ⊢
    cases hv : v.getLsbD i <;> cases hx : x.getLsbD i <;> simp_all
  have hyx_eq : y ^^^ x = u + (v ^^^ x) := by
    have hxor1 : y ^^^ x = u ^^^ (v ^^^ x) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [u, v, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        hi, decide_true, Bool.true_and]
      cases y.getLsbD i <;> cases x.getLsbD i <;> rfl
    rw [hxor1, bitvec_add_xor_disjoint u (v ^^^ x) (hu_disj (v ^^^ x) hsub_vx)]
  constructor
  · intro h
    have hadd_eq : y + ((y0 ^^^ x) - y0) = y ^^^ x := by
      have h1 := congrArg (· ^^^ y) h
      have hcancel : ∀ a : BitVec w, (a ^^^ y) ^^^ y = a := by
        intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases y.getLsbD i <;> rfl
      rw [hcancel] at h1
      have hcomm : x ^^^ y = y ^^^ x := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_xor]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
      rw [h1, hcomm]
    rw [hyx_eq, hy_split, BitVec.add_assoc] at hadd_eq
    have hv_eq : v + ((y0 ^^^ x) - y0) = v ^^^ x := bv_add_left_cancel u _ _ hadd_eq
    have hvy : v + (y0 ^^^ x) = y0 + (v ^^^ x) := by
      have h1 := congrArg (· + y0) hv_eq
      have hL : v + ((y0 ^^^ x) - y0) + y0 = v + (y0 ^^^ x) := by
        rw [BitVec.add_assoc, bv_sub_add_cancel]
      rw [hL, BitVec.add_comm (v ^^^ x) y0] at h1
      exact h1
    rw [bv_submask_xor_eq_sub y0 x hsub0, bv_submask_xor_eq_sub v x hsubv] at hvy
    have h2 : (v + v) + x = (y0 + y0) + x := by
      have h1 := congrArg (fun t => t + (v + y0)) hvy
      have hL : v + (x - y0) + (v + y0) = (v + v) + x := by
        rw [BitVec.sub_eq_add_neg]
        have hr : v + (x + -y0) + (v + y0) = (v + v) + x + (y0 + -y0) := by ac_rfl
        rw [hr, bv_add_neg_self, BitVec.add_zero]
      have hR : y0 + (x - v) + (v + y0) = (y0 + y0) + x := by
        rw [BitVec.sub_eq_add_neg]
        have hr : y0 + (x + -v) + (v + y0) = (y0 + y0) + x + (v + -v) := by ac_rfl
        rw [hr, bv_add_neg_self, BitVec.add_zero]
      rw [hL, hR] at h1
      exact h1
    have hdouble : v + v = y0 + y0 := by
      rw [BitVec.add_comm (v + v) x, BitVec.add_comm (y0 + y0) x] at h2
      exact bv_add_left_cancel x _ _ h2
    have hmsb_v : v.getLsbD (w - 1) = false := by
      have hvi := congrArg (fun t => t.getLsbD (w - 1)) hsubv
      simp only [BitVec.getLsbD_and, hmsb, Bool.and_false] at hvi
      exact hvi.symm
    have hmsb_0 : y0.getLsbD (w - 1) = false := by
      have h0i := congrArg (fun t => t.getLsbD (w - 1)) hsub0
      simp only [BitVec.getLsbD_and, hmsb, Bool.and_false] at h0i
      exact h0i.symm
    have hv_lt := bv_toNat_lt_half_of_msb_false hw v hmsb_v
    have h0_lt := bv_toNat_lt_half_of_msb_false hw y0 hmsb_0
    have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_split hw
    have hnat := congrArg BitVec.toNat hdouble
    simp only [BitVec.toNat_add] at hnat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    apply BitVec.eq_of_toNat_eq
    change v.toNat = y0.toNat
    omega
  · intro hv0
    have hv0' : v = y0 := hv0
    have hadd : y + ((y0 ^^^ x) - y0) = y ^^^ x := by
      rw [hyx_eq, hy_split, hv0', BitVec.add_assoc]
      have hc : y0 + ((y0 ^^^ x) - y0) = y0 ^^^ x := by
        rw [BitVec.add_comm, bv_sub_add_cancel]
      rw [hc]
    rw [hadd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases y.getLsbD i <;> cases x.getLsbD i <;> rfl

/-- Universal `K_31-Z2BIT` carry-free `W[16]` impossibility (`∀ w : BitVec 32`):
    If `(w + 0x0f002000) ^^^ w = 0x11002000` (carry-free minimal NAF), then
    `s0(w + 0x0f002000) - s0(w)` can NEVER equal `Z = 0x02020000` or `-Z = 0xfdfe0000`. -/
theorem k31_z2bit_w16_carry_free_impossible (w : BitVec 32)
    (hcf : (w + 0x0f002000#32) ^^^ w = 0x11002000#32) :
    s0_32 (w + 0x0f002000#32) - s0_32 w ≠ 0x02020000#32 ∧
    s0_32 (w + 0x0f002000#32) - s0_32 w ≠ 0xfdfe0000#32 := by
  have hs0_xor : s0_32 (w + 0x0f002000#32) ^^^ s0_32 w = 0x0a020000#32 := by
    rw [← s0_32_xor, hcf]
    decide
  let y := s0_32 w
  have hdiv4 : ∀ d : BitVec 32, (y + d) ^^^ y = 0x0a020000#32 →
      (((y.toNat + d.toNat) / 2 ^ 26) % 4) ^^^ ((y.toNat / 2 ^ 26) % 4) = 2 := by
    intro d heq
    have hnat := congrArg (fun v => (v.toNat / 2 ^ 26) % 4) heq
    rw [BitVec.toNat_xor, BitVec.toNat_add, Nat.xor_div_two_pow, Nat.xor_mod_two_pow (n := 2)] at hnat
    have hmod_div : ((y.toNat + d.toNat) % 2 ^ 32 / 2 ^ 26) % 4 = ((y.toNat + d.toNat) / 2 ^ 26) % 4 := by
      have h232 : (2 ^ 32 : Nat) = 2 ^ 26 * 64 := by decide
      omega
    rw [hmod_div] at hnat
    simpa using hnat
  constructor
  · intro hpos
    have hyadd : s0_32 (w + 0x0f002000#32) = y + 0x02020000#32 := by
      rw [← hpos, BitVec.add_comm y, bv_sub_add_cancel]
    have hxor' : (y + 0x02020000#32) ^^^ y = 0x0a020000#32 := by
      simpa [y, hyadd] using hs0_xor
    have h4 := hdiv4 0x02020000#32 hxor'
    have hdn : (0x02020000#32).toNat = 33685504 := rfl
    rw [hdn] at h4
    let q := y.toNat / 2 ^ 26
    let r := y.toNat % 2 ^ 26
    have hr : r < 2 ^ 26 := Nat.mod_lt _ (by decide)
    have hsplit : y.toNat = q * 2 ^ 26 + r := by omega
    have hq_step : (y.toNat + 33685504) / 2 ^ 26 = q ∨ (y.toNat + 33685504) / 2 ^ 26 = q + 1 := by
      omega
    have hq4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hq_step with hs | hs <;> rw [hs] at h4 <;> rcases hq4 with h0 | h1 | h2 | h3
    · change (q % 4) ^^^ (q % 4) = 2 at h4; rw [h0] at h4; exact absurd h4 (by decide)
    · change (q % 4) ^^^ (q % 4) = 2 at h4; rw [h1] at h4; exact absurd h4 (by decide)
    · change (q % 4) ^^^ (q % 4) = 2 at h4; rw [h2] at h4; exact absurd h4 (by decide)
    · change (q % 4) ^^^ (q % 4) = 2 at h4; rw [h3] at h4; exact absurd h4 (by decide)
    · change ((q + 1) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 1) % 4 = 1 := by omega
      rw [ha, h0] at h4; exact absurd h4 (by decide)
    · change ((q + 1) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 1) % 4 = 2 := by omega
      rw [ha, h1] at h4; exact absurd h4 (by decide)
    · change ((q + 1) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 1) % 4 = 3 := by omega
      rw [ha, h2] at h4; exact absurd h4 (by decide)
    · change ((q + 1) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 1) % 4 = 0 := by omega
      rw [ha, h3] at h4; exact absurd h4 (by decide)
  · intro hneg
    have hyadd : s0_32 (w + 0x0f002000#32) = y + 0xfdfe0000#32 := by
      rw [← hneg, BitVec.add_comm y, bv_sub_add_cancel]
    have hxor' : (y + 0xfdfe0000#32) ^^^ y = 0x0a020000#32 := by
      simpa [y, hyadd] using hs0_xor
    have h4 := hdiv4 0xfdfe0000#32 hxor'
    have hdn : (0xfdfe0000#32).toNat = 4261281792 := rfl
    rw [hdn] at h4
    let q := y.toNat / 2 ^ 26
    let r := y.toNat % 2 ^ 26
    have hr : r < 2 ^ 26 := Nat.mod_lt _ (by decide)
    have hsplit : y.toNat = q * 2 ^ 26 + r := by omega
    have hq_step : (y.toNat + 4261281792) / 2 ^ 26 = q + 63 ∨ (y.toNat + 4261281792) / 2 ^ 26 = q + 64 := by
      omega
    have hq4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hq_step with hs | hs <;> rw [hs] at h4 <;> rcases hq4 with h0 | h1 | h2 | h3
    · change ((q + 63) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 63) % 4 = 3 := by omega
      rw [ha, h0] at h4; exact absurd h4 (by decide)
    · change ((q + 63) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 63) % 4 = 0 := by omega
      rw [ha, h1] at h4; exact absurd h4 (by decide)
    · change ((q + 63) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 63) % 4 = 1 := by omega
      rw [ha, h2] at h4; exact absurd h4 (by decide)
    · change ((q + 63) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 63) % 4 = 2 := by omega
      rw [ha, h3] at h4; exact absurd h4 (by decide)
    · change ((q + 64) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 64) % 4 = 0 := by omega
      rw [ha, h0] at h4; exact absurd h4 (by decide)
    · change ((q + 64) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 64) % 4 = 1 := by omega
      rw [ha, h1] at h4; exact absurd h4 (by decide)
    · change ((q + 64) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 64) % 4 = 2 := by omega
      rw [ha, h2] at h4; exact absurd h4 (by decide)
    · change ((q + 64) % 4) ^^^ (q % 4) = 2 at h4
      have ha : (q + 64) % 4 = 3 := by omega
      rw [ha, h3] at h4; exact absurd h4 (by decide)

private theorem s0_32_getLsbD (x : BitVec 32) (j : Nat) (hj : j < 32) :
    (s0_32 x).getLsbD j =
      (x.getLsbD ((j + 7) % 32) ^^ x.getLsbD ((j + 18) % 32) ^^ x.getLsbD (j + 3)) := by
  simp only [s0_32, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    rotr32_getLsbD x 7 j (by omega) hj, rotr32_getLsbD x 18 j (by omega) hj, Nat.add_comm 3 j]

private theorem s1_32_getLsbD (x : BitVec 32) (j : Nat) (hj : j < 32) :
    (s1_32 x).getLsbD j =
      (x.getLsbD ((j + 17) % 32) ^^ x.getLsbD ((j + 19) % 32) ^^ x.getLsbD (j + 10)) := by
  simp only [s1_32, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    rotr32_getLsbD x 17 j (by omega) hj, rotr32_getLsbD x 19 j (by omega) hj, Nat.add_comm 10 j]

/-- The 15 pure-XOR GF(2) affine equations defining the carry-free `CORE_351` `W[16]` fiber. -/
def core351W16AffinePred (w : BitVec 32) : Prop :=
  w.getLsbD 12 = false ∧
  w.getLsbD 23 = true ∧
  w.getLsbD 27 = true ∧
  (w.getLsbD 23 ^^ w.getLsbD 2 ^^ w.getLsbD 19) = true ∧
  (w.getLsbD 31 ^^ w.getLsbD 10 ^^ w.getLsbD 27) = false ∧
  (w.getLsbD 1 ^^ w.getLsbD 12 ^^ w.getLsbD 29) = true ∧
  (w.getLsbD 19 ^^ w.getLsbD 21 ^^ w.getLsbD 12) = true ∧
  (w.getLsbD 21 ^^ w.getLsbD 23 ^^ w.getLsbD 14) = true ∧
  (w.getLsbD 23 ^^ w.getLsbD 25 ^^ w.getLsbD 16) = false ∧
  (w.getLsbD 25 ^^ w.getLsbD 27 ^^ w.getLsbD 18) = true ∧
  (w.getLsbD 27 ^^ w.getLsbD 29 ^^ w.getLsbD 20) = false ∧
  (w.getLsbD 30 ^^ w.getLsbD 0 ^^ w.getLsbD 23) = false ∧
  (w.getLsbD 2 ^^ w.getLsbD 4 ^^ w.getLsbD 27) = true ∧
  (w.getLsbD 10 ^^ w.getLsbD 12) = false ∧
  (w.getLsbD 12 ^^ w.getLsbD 14) = true

private theorem bv32_and_eq_iff_bits_3 (v x y0 : BitVec 32) (b0 b1 b2 : Nat)
    (hb0 : b0 < 32) (hb1 : b1 < 32) (hb2 : b2 < 32)
    (hxb : ∀ i : Fin 32, x.getLsbD i.val = (i.val == b0 || i.val == b1 || i.val == b2))
    (hy0_sub : y0 &&& x = y0) :
    v &&& x = y0 ↔
      v.getLsbD b0 = y0.getLsbD b0 ∧
      v.getLsbD b1 = y0.getLsbD b1 ∧
      v.getLsbD b2 = y0.getLsbD b2 := by
  have hx_t : ∀ b (hb : b < 32), (b == b0 || b == b1 || b == b2) = true → x.getLsbD b = true := by
    intro b hb hm; rw [hxb ⟨b, hb⟩]; exact hm
  constructor
  · intro heq
    have hget : ∀ b (hb : b < 32), (b == b0 || b == b1 || b == b2) = true → v.getLsbD b = y0.getLsbD b := by
      intro b hb hm
      have h := congrArg (fun u => u.getLsbD b) heq
      simp only [BitVec.getLsbD_and, hx_t b hb hm, Bool.and_true] at h
      exact h
    exact ⟨hget b0 hb0 (by simp), hget b1 hb1 (by simp), hget b2 hb2 (by simp)⟩
  · rintro ⟨h0, h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hxi := hxb ⟨i, hi⟩
    have hyi := congrArg (fun u => u.getLsbD i) hy0_sub
    simp only [BitVec.getLsbD_and] at hyi ⊢
    by_cases e0 : i = b0
    · subst e0; simp [hxi, h0]
    · by_cases e1 : i = b1
      · subst e1; simp [hxi, h1]
      · by_cases e2 : i = b2
        · subst e2; simp [hxi, h2]
        · have hxf : x.getLsbD i = false := by
            have hne0 : (i == b0) = false := beq_false_of_ne e0
            have hne1 : (i == b1) = false := beq_false_of_ne e1
            have hne2 : (i == b2) = false := beq_false_of_ne e2
            simpa [hne0, hne1, hne2] using hxi
          simp [hxf] at hyi ⊢; exact hyi

private theorem bv32_and_eq_iff_bits_9 (v x y0 : BitVec 32)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat)
    (hb0 : b0 < 32) (hb1 : b1 < 32) (hb2 : b2 < 32) (hb3 : b3 < 32)
    (hb4 : b4 < 32) (hb5 : b5 < 32) (hb6 : b6 < 32) (hb7 : b7 < 32) (hb8 : b8 < 32)
    (hxb : ∀ i : Fin 32, x.getLsbD i.val =
      (i.val == b0 || i.val == b1 || i.val == b2 || i.val == b3 || i.val == b4 ||
       i.val == b5 || i.val == b6 || i.val == b7 || i.val == b8))
    (hy0_sub : y0 &&& x = y0) :
    v &&& x = y0 ↔
      v.getLsbD b0 = y0.getLsbD b0 ∧ v.getLsbD b1 = y0.getLsbD b1 ∧
      v.getLsbD b2 = y0.getLsbD b2 ∧ v.getLsbD b3 = y0.getLsbD b3 ∧
      v.getLsbD b4 = y0.getLsbD b4 ∧ v.getLsbD b5 = y0.getLsbD b5 ∧
      v.getLsbD b6 = y0.getLsbD b6 ∧ v.getLsbD b7 = y0.getLsbD b7 ∧
      v.getLsbD b8 = y0.getLsbD b8 := by
  have hx_t : ∀ b (hb : b < 32), (b == b0 || b == b1 || b == b2 || b == b3 || b == b4 ||
      b == b5 || b == b6 || b == b7 || b == b8) = true → x.getLsbD b = true := by
    intro b hb hm; rw [hxb ⟨b, hb⟩]; exact hm
  constructor
  · intro heq
    have hget : ∀ b (hb : b < 32), (b == b0 || b == b1 || b == b2 || b == b3 || b == b4 ||
        b == b5 || b == b6 || b == b7 || b == b8) = true → v.getLsbD b = y0.getLsbD b := by
      intro b hb hm
      have h := congrArg (fun u => u.getLsbD b) heq
      simp only [BitVec.getLsbD_and, hx_t b hb hm, Bool.and_true] at h
      exact h
    exact ⟨hget b0 hb0 (by simp), hget b1 hb1 (by simp), hget b2 hb2 (by simp),
           hget b3 hb3 (by simp), hget b4 hb4 (by simp), hget b5 hb5 (by simp),
           hget b6 hb6 (by simp), hget b7 hb7 (by simp), hget b8 hb8 (by simp)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hxi := hxb ⟨i, hi⟩
    have hyi := congrArg (fun u => u.getLsbD i) hy0_sub
    simp only [BitVec.getLsbD_and] at hyi ⊢
    by_cases e0 : i = b0
    · subst e0; simp [hxi, h0]
    · by_cases e1 : i = b1
      · subst e1; simp [hxi, h1]
      · by_cases e2 : i = b2
        · subst e2; simp [hxi, h2]
        · by_cases e3 : i = b3
          · subst e3; simp [hxi, h3]
          · by_cases e4 : i = b4
            · subst e4; simp [hxi, h4]
            · by_cases e5 : i = b5
              · subst e5; simp [hxi, h5]
              · by_cases e6 : i = b6
                · subst e6; simp [hxi, h6]
                · by_cases e7 : i = b7
                  · subst e7; simp [hxi, h7]
                  · by_cases e8 : i = b8
                    · subst e8; simp [hxi, h8]
                    · have hxf : x.getLsbD i = false := by
                        have hne0 := beq_false_of_ne e0; have hne1 := beq_false_of_ne e1
                        have hne2 := beq_false_of_ne e2; have hne3 := beq_false_of_ne e3
                        have hne4 := beq_false_of_ne e4; have hne5 := beq_false_of_ne e5
                        have hne6 := beq_false_of_ne e6; have hne7 := beq_false_of_ne e7
                        have hne8 := beq_false_of_ne e8
                        simpa [hne0, hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8] using hxi
                      simp [hxf] at hyi ⊢; exact hyi

/-- Exact universal `↔` characterization (`∀ w : BitVec 32`) of the carry-free `CORE_351` `W[16]`
    schedule equations (`dW16 = 0xf7801000`, `ds0 = 0xfcff0000`, `ds1 = -0x0601dcd4`)
    as our 15 pure-XOR GF(2) clauses (`core351W16AffinePred w`). -/
theorem core351_w16_exact_15eq_affine_fiber (w : BitVec 32) :
    ((w + 0xf7801000#32) ^^^ w = 0x08801000#32 ∧
     s0_32 (w + 0xf7801000#32) - s0_32 w = 0xfcff0000#32 ∧
     s1_32 (w + 0xf7801000#32) - s1_32 w = 0xf9fe232c#32) ↔
    core351W16AffinePred w := by
  have h1_iff : (w + 0xf7801000#32) ^^^ w = 0x08801000#32 ↔ w &&& 0x08801000#32 = 0x08800000#32 := by
    simpa [show ((0x08800000#32 ^^^ 0x08801000#32) - 0x08800000#32) = 0xf7801000#32 by decide] using
      (bv_add_xor_mask_iff (w := 32) (by omega) w 0x08801000#32 0x08800000#32 (by decide) (by decide))
  have h2_iff : (s0_32 w + 0xfcff0000#32) ^^^ s0_32 w = 0x05010000#32 ↔
      s0_32 w &&& 0x05010000#32 = 0x04010000#32 := by
    simpa [show ((0x04010000#32 ^^^ 0x05010000#32) - 0x04010000#32) = 0xfcff0000#32 by decide] using
      (bv_add_xor_mask_iff (w := 32) (by omega) (s0_32 w) 0x05010000#32 0x04010000#32 (by decide) (by decide))
  have h3_iff : (s1_32 w + 0xf9fe232c#32) ^^^ s1_32 w = 0x0a022554#32 ↔
      s1_32 w &&& 0x0a022554#32 = 0x08020114#32 := by
    simpa [show ((0x08020114#32 ^^^ 0x0a022554#32) - 0x08020114#32) = 0xf9fe232c#32 by decide] using
      (bv_add_xor_mask_iff (w := 32) (by omega) (s1_32 w) 0x0a022554#32 0x08020114#32 (by decide) (by decide))
  have hbits1 : w &&& 0x08801000#32 = 0x08800000#32 ↔
      w.getLsbD 12 = false ∧ w.getLsbD 23 = true ∧ w.getLsbD 27 = true := by
    simpa using bv32_and_eq_iff_bits_3 w 0x08801000#32 0x08800000#32 12 23 27
      (by omega) (by omega) (by omega) (by decide) (by decide)
  have hbits2 : s0_32 w &&& 0x05010000#32 = 0x04010000#32 ↔
      (w.getLsbD 23 ^^ w.getLsbD 2 ^^ w.getLsbD 19) = true ∧
      (w.getLsbD 31 ^^ w.getLsbD 10 ^^ w.getLsbD 27) = false ∧
      (w.getLsbD 1 ^^ w.getLsbD 12 ^^ w.getLsbD 29) = true := by
    have hb := bv32_and_eq_iff_bits_3 (s0_32 w) 0x05010000#32 0x04010000#32 16 24 26
      (by omega) (by omega) (by omega) (by decide) (by decide)
    rw [hb, s0_32_getLsbD w 16 (by omega), s0_32_getLsbD w 24 (by omega), s0_32_getLsbD w 26 (by omega)]
    rfl
  have hbits3 : s1_32 w &&& 0x0a022554#32 = 0x08020114#32 ↔
      (w.getLsbD 19 ^^ w.getLsbD 21 ^^ w.getLsbD 12) = true ∧
      (w.getLsbD 21 ^^ w.getLsbD 23 ^^ w.getLsbD 14) = true ∧
      (w.getLsbD 23 ^^ w.getLsbD 25 ^^ w.getLsbD 16) = false ∧
      (w.getLsbD 25 ^^ w.getLsbD 27 ^^ w.getLsbD 18) = true ∧
      (w.getLsbD 27 ^^ w.getLsbD 29 ^^ w.getLsbD 20) = false ∧
      (w.getLsbD 30 ^^ w.getLsbD 0 ^^ w.getLsbD 23) = false ∧
      (w.getLsbD 2 ^^ w.getLsbD 4 ^^ w.getLsbD 27) = true ∧
      (w.getLsbD 10 ^^ w.getLsbD 12) = false ∧
      (w.getLsbD 12 ^^ w.getLsbD 14) = true := by
    have hb := bv32_and_eq_iff_bits_9 (s1_32 w) 0x0a022554#32 0x08020114#32
      2 4 6 8 10 13 17 25 27
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide)
    rw [hb,
      s1_32_getLsbD w 2 (by omega), s1_32_getLsbD w 4 (by omega),
      s1_32_getLsbD w 6 (by omega), s1_32_getLsbD w 8 (by omega),
      s1_32_getLsbD w 10 (by omega), s1_32_getLsbD w 13 (by omega),
      s1_32_getLsbD w 17 (by omega), s1_32_getLsbD w 25 (by omega),
      s1_32_getLsbD w 27 (by omega)]
    have h35 : w.getLsbD 35 = false := BitVec.getLsbD_of_ge w 35 (by omega)
    have h37 : w.getLsbD 37 = false := BitVec.getLsbD_of_ge w 37 (by omega)
    simp only [h35, h37, Bool.xor_false]
    rfl
  constructor
  · rintro ⟨hw_cf, hs0, hs1⟩
    have hm1 := h1_iff.mp hw_cf
    have hs0_x : (s0_32 w + 0xfcff0000#32) ^^^ s0_32 w = 0x05010000#32 := by
      have hadd : s0_32 (w + 0xf7801000#32) = s0_32 w + 0xfcff0000#32 := by
        rw [← hs0, BitVec.add_comm (s0_32 w), bv_sub_add_cancel]
      rw [← hadd, ← s0_32_xor, hw_cf]; decide
    have hs1_x : (s1_32 w + 0xf9fe232c#32) ^^^ s1_32 w = 0x0a022554#32 := by
      have hadd : s1_32 (w + 0xf7801000#32) = s1_32 w + 0xf9fe232c#32 := by
        rw [← hs1, BitVec.add_comm (s1_32 w), bv_sub_add_cancel]
      rw [← hadd, ← s1_32_xor, hw_cf]; decide
    have ⟨a0, a1, a2⟩ := hbits1.mp hm1
    have ⟨b0, b1, b2⟩ := hbits2.mp (h2_iff.mp hs0_x)
    have ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hbits3.mp (h3_iff.mp hs1_x)
    exact ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩
  · rintro ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩
    have hw_cf := h1_iff.mpr (hbits1.mpr ⟨a0, a1, a2⟩)
    have hs0_x := h2_iff.mpr (hbits2.mpr ⟨b0, b1, b2⟩)
    have hs1_x := h3_iff.mpr (hbits3.mpr ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩)
    have hs0_eq : s0_32 (w + 0xf7801000#32) = s0_32 w + 0xfcff0000#32 := by
      have hL : s0_32 (w + 0xf7801000#32) ^^^ s0_32 w = 0x05010000#32 := by
        rw [← s0_32_xor, hw_cf]; decide
      have hboth : s0_32 (w + 0xf7801000#32) ^^^ s0_32 w = (s0_32 w + 0xfcff0000#32) ^^^ s0_32 w := by
        rw [hL, hs0_x]
      have hc := congrArg (· ^^^ s0_32 w) hboth
      have hcancel : ∀ u : BitVec 32, (u ^^^ s0_32 w) ^^^ s0_32 w = u := by
        intro u; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_xor]; cases u.getLsbD i <;> cases (s0_32 w).getLsbD i <;> rfl
      simpa [hcancel] using hc
    have hs1_eq : s1_32 (w + 0xf7801000#32) = s1_32 w + 0xf9fe232c#32 := by
      have hL : s1_32 (w + 0xf7801000#32) ^^^ s1_32 w = 0x0a022554#32 := by
        rw [← s1_32_xor, hw_cf]; decide
      have hboth : s1_32 (w + 0xf7801000#32) ^^^ s1_32 w = (s1_32 w + 0xf9fe232c#32) ^^^ s1_32 w := by
        rw [hL, hs1_x]
      have hc := congrArg (· ^^^ s1_32 w) hboth
      have hcancel : ∀ u : BitVec 32, (u ^^^ s1_32 w) ^^^ s1_32 w = u := by
        intro u; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_xor]; cases u.getLsbD i <;> cases (s1_32 w).getLsbD i <;> rfl
      simpa [hcancel] using hc
    refine ⟨hw_cf, ?_, ?_⟩
    · rw [hs0_eq, BitVec.add_comm, bv_add_sub_cancel]
    · rw [hs1_eq, BitVec.add_comm, bv_add_sub_cancel]

/-- Row masks of the 15 linear functionals in `core351W16AffinePred`. -/
def core351W16RowMask : Fin 15 → BitVec 32
  | ⟨0, _⟩  => 0x00001000#32
  | ⟨1, _⟩  => 0x00800000#32
  | ⟨2, _⟩  => 0x08000000#32
  | ⟨3, _⟩  => 0x00880004#32
  | ⟨4, _⟩  => 0x88000400#32
  | ⟨5, _⟩  => 0x20001002#32
  | ⟨6, _⟩  => 0x00281000#32
  | ⟨7, _⟩  => 0x00a04000#32
  | ⟨8, _⟩  => 0x02810000#32
  | ⟨9, _⟩  => 0x0a040000#32
  | ⟨10, _⟩ => 0x28100000#32
  | ⟨11, _⟩ => 0x40800001#32
  | ⟨12, _⟩ => 0x08000014#32
  | ⟨13, _⟩ => 0x00001400#32
  | ⟨14, _⟩ => 0x00005000#32

/-- Explicit 15-vector dual basis `e_0..e_14` proving full GF(2) rank 15 (`fiber = 2^17 = 131,072`). -/
def core351W16DualBasis : Fin 15 → BitVec 32
  | ⟨0, _⟩  => 0x80205402#32
  | ⟨1, _⟩  => 0x00a90001#32
  | ⟨2, _⟩  => 0x88140010#32
  | ⟨3, _⟩  => 0x00000014#32
  | ⟨4, _⟩  => 0x80000000#32
  | ⟨5, _⟩  => 0x00000002#32
  | ⟨6, _⟩  => 0x00080014#32
  | ⟨7, _⟩  => 0x00280014#32
  | ⟨8, _⟩  => 0x00010000#32
  | ⟨9, _⟩  => 0x00040000#32
  | ⟨10, _⟩ => 0x00100000#32
  | ⟨11, _⟩ => 0x00000001#32
  | ⟨12, _⟩ => 0x00000010#32
  | ⟨13, _⟩ => 0x80000400#32
  | ⟨14, _⟩ => 0x00284014#32

def parity32 (x : BitVec 32) : Bool :=
  (popcount32 x) % 2 == 1

/-- Full rank 15 certificate (`M · E = I_15` over GF(2)) + concrete witness `w_sol = 0x88b14003`:
    proves the carry-free `CORE_351` `W[16]` fiber is a non-empty 17-dimensional affine subspace
    of exact cardinality `2^(32 - 15) = 2^17 = 131,072`. -/
theorem core351_w16_dual_basis_full_rank_15 :
    (∀ i j : Fin 15, parity32 (core351W16RowMask i &&& core351W16DualBasis j) = (i == j)) ∧
    ((0x88b14003#32 + 0xf7801000#32) ^^^ 0x88b14003#32 = 0x08801000#32 ∧
     s0_32 (0x88b14003#32 + 0xf7801000#32) - s0_32 0x88b14003#32 = 0xfcff0000#32 ∧
     s1_32 (0x88b14003#32 + 0xf7801000#32) - s1_32 0x88b14003#32 = 0xf9fe232c#32) := by
  decide

-- ============================================================================
-- PART 3: Exact FIPS-180-4 Block-2 Connector Bijection & Neutral Shift Laws
-- ============================================================================

structure State8 where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
deriving DecidableEq

/-- Exact unmodified FIPS-180-4 SHA-256 single compression step. -/
def shaStep (s : State8) (k w : BitVec 32) : State8 :=
  let t1 := s.h + S1_32 s.e + ch32 s.e s.f s.g + k + w
  let t2 := S0_32 s.a + maj32 s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- Exact inverse of `shaStep` given round constant `k` and message word `w`. -/
def shaStepInv (s : State8) (k w : BitVec 32) : State8 :=
  let t2 := S0_32 s.b + maj32 s.b s.c s.d
  let t1 := s.a - t2
  let d_prev := s.e - t1
  let h_prev := t1 - S1_32 s.f - ch32 s.f s.g s.h - k - w
  ⟨s.b, s.c, s.d, d_prev, s.f, s.g, s.h, h_prev⟩

theorem shaStepInv_shaStep (s : State8) (k w : BitVec 32) :
    shaStepInv (shaStep s k w) k w = s := by
  cases s with | mk a b c d e f g h =>
  simp only [shaStep, shaStepInv]
  congr 1
  · rw [bv_add_sub_cancel, bv_add_sub_cancel]
  · rw [bv_add_sub_cancel]
    repeat rw [BitVec.sub_eq_add_neg]
    have hr : h + S1_32 e + ch32 e f g + k + w + -S1_32 e + -ch32 e f g + -k + -w =
        h + (S1_32 e + -S1_32 e) + (ch32 e f g + -ch32 e f g) + (k + -k) + (w + -w) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self]
    simp

theorem shaStep_shaStepInv (s : State8) (k w : BitVec 32) :
    shaStep (shaStepInv s k w) k w = s := by
  cases s with | mk a b c d e f g h =>
  simp only [shaStep, shaStepInv]
  have ht1 : (a - (S0_32 b + maj32 b c d)) - S1_32 f - ch32 f g h - k - w +
      S1_32 f + ch32 f g h + k + w = a - (S0_32 b + maj32 b c d) := by
    repeat rw [BitVec.sub_eq_add_neg]
    have hr : a + -(S0_32 b + maj32 b c d) + -S1_32 f + -ch32 f g h + -k + -w +
        S1_32 f + ch32 f g h + k + w =
        a + -(S0_32 b + maj32 b c d) + (S1_32 f + -S1_32 f) + (ch32 f g h + -ch32 f g h) +
        (k + -k) + (w + -w) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self]
    simp
  congr 1
  · rw [ht1, bv_sub_add_cancel]
  · rw [ht1, bv_sub_add_cancel]

/-- Exact closed-form Block-2 `(CV, a0..a3, CORE) ↦ (e0..e7, m0..m11)` reconstruction
    matching `test_verified_good_pair` in `r39_v51_cap.c:2091-2110` for ANY round constants `K0..K11`. -/
structure Block2Witness where
  e0  : BitVec 32
  e1  : BitVec 32
  e2  : BitVec 32
  e3  : BitVec 32
  e4  : BitVec 32
  e5  : BitVec 32
  e6  : BitVec 32
  e7  : BitVec 32
  m0  : BitVec 32
  m1  : BitVec 32
  m2  : BitVec 32
  m3  : BitVec 32
  m4  : BitVec 32
  m5  : BitVec 32
  m6  : BitVec 32
  m7  : BitVec 32
  m8  : BitVec 32
  m9  : BitVec 32
  m10 : BitVec 32
  m11 : BitVec 32
deriving DecidableEq

def buildBlock2 (cv : State8)
    (a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11 : BitVec 32)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 : BitVec 32) : Block2Witness :=
  let e0  := a0 + cv.d - S0_32 cv.a - maj32 cv.a cv.b cv.c
  let e1  := a1 + cv.c - S0_32 a0   - maj32 a0   cv.a cv.b
  let e2  := a2 + cv.b - S0_32 a1   - maj32 a1   a0   cv.a
  let e3  := a3 + cv.a - S0_32 a2   - maj32 a2   a1   a0
  let e4  := a4 + a0   - S0_32 a3   - maj32 a3   a2   a1
  let e5  := a5 + a1   - S0_32 a4   - maj32 a4   a3   a2
  let e6  := a6 + a2   - S0_32 a5   - maj32 a5   a4   a3
  let e7  := a7 + a3   - S0_32 a6   - maj32 a6   a5   a4
  let m0  := e0  - cv.d - cv.h - S1_32 cv.e - ch32 cv.e cv.f cv.g - k0
  let m1  := e1  - cv.c - cv.g - S1_32 e0   - ch32 e0   cv.e cv.f - k1
  let m2  := e2  - cv.b - cv.f - S1_32 e1   - ch32 e1   e0   cv.e - k2
  let m3  := e3  - cv.a - cv.e - S1_32 e2   - ch32 e2   e1   e0   - k3
  let m4  := e4  - a0   - e0   - S1_32 e3   - ch32 e3   e2   e1   - k4
  let m5  := e5  - a1   - e1   - S1_32 e4   - ch32 e4   e3   e2   - k5
  let m6  := e6  - a2   - e2   - S1_32 e5   - ch32 e5   e4   e3   - k6
  let m7  := e7  - a3   - e3   - S1_32 e6   - ch32 e6   e5   e4   - k7
  let m8  := e8  - a4   - e4   - S1_32 e7   - ch32 e7   e6   e5   - k8
  let m9  := e9  - a5   - e5   - S1_32 e8   - ch32 e8   e7   e6   - k9
  let m10 := e10 - a6   - e6   - S1_32 e9   - ch32 e9   e8   e7   - k10
  let m11 := e11 - a7   - e7   - S1_32 e10  - ch32 e10  e9   e8   - k11
  ⟨e0, e1, e2, e3, e4, e5, e6, e7, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩

private theorem shaStep_hit_a_e (a b c d e f g h k anext enext : BitVec 32)
    (he : enext = anext + d - S0_32 a - maj32 a b c) :
    shaStep ⟨a, b, c, d, e, f, g, h⟩ k
      (enext - d - h - S1_32 e - ch32 e f g - k) =
      ⟨anext, a, b, c, enext, e, f, g⟩ := by
  simp only [shaStep]
  have ht1 : h + S1_32 e + ch32 e f g + k + (enext - d - h - S1_32 e - ch32 e f g - k) = enext - d := by
    repeat rw [BitVec.sub_eq_add_neg]
    have hr : h + S1_32 e + ch32 e f g + k + (enext + -d + -h + -S1_32 e + -ch32 e f g + -k) =
        enext + -d + (h + -h) + (S1_32 e + -S1_32 e) + (ch32 e f g + -ch32 e f g) + (k + -k) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self]
    simp
  congr 1
  · rw [ht1, he]
    repeat rw [BitVec.sub_eq_add_neg]
    have hr : anext + d + -S0_32 a + -maj32 a b c + -d + (S0_32 a + maj32 a b c) =
        anext + (d + -d) + (S0_32 a + -S0_32 a) + (maj32 a b c + -maj32 a b c) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self]
    simp
  · rw [ht1, BitVec.add_comm, bv_sub_add_cancel]

private theorem shaStep_hit_e (a b c d e f g h k enext : BitVec 32) :
    (shaStep ⟨a, b, c, d, e, f, g, h⟩ k
      (enext - d - h - S1_32 e - ch32 e f g - k)).e = enext := by
  simp only [shaStep]
  repeat rw [BitVec.sub_eq_add_neg]
  have hr : d + (h + S1_32 e + ch32 e f g + k + (enext + -d + -h + -S1_32 e + -ch32 e f g + -k)) =
      enext + (d + -d) + (h + -h) + (S1_32 e + -S1_32 e) + (ch32 e f g + -ch32 e f g) + (k + -k) := by ac_rfl
  rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self]
  simp

private theorem shaStep_e_unique (a b c d e f g h k w enext : BitVec 32)
    (hstep : (shaStep ⟨a, b, c, d, e, f, g, h⟩ k w).e = enext) :
    w = enext - d - h - S1_32 e - ch32 e f g - k := by
  simp only [shaStep] at hstep
  rw [← hstep]
  repeat rw [BitVec.sub_eq_add_neg]
  have hr : d + (h + S1_32 e + ch32 e f g + k + w) + -d + -h + -S1_32 e + -ch32 e f g + -k =
      w + (d + -d) + (h + -h) + (S1_32 e + -S1_32 e) + (ch32 e f g + -ch32 e f g) + (k + -k) := by ac_rfl
  rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self]
  simp

private theorem shaStep_ae_relation (s : State8) (k w : BitVec 32) :
    (shaStep s k w).e = (shaStep s k w).a + s.d - S0_32 s.a - maj32 s.a s.b s.c := by
  cases s with | mk a b c d e f g h =>
  simp only [shaStep]
  repeat rw [BitVec.sub_eq_add_neg]
  have hr : h + S1_32 e + ch32 e f g + k + w + (S0_32 a + maj32 a b c) + d + -S0_32 a + -maj32 a b c =
      d + (h + S1_32 e + ch32 e f g + k + w) + (S0_32 a + -S0_32 a) + (maj32 a b c + -maj32 a b c) := by ac_rfl
  rw [hr, bv_add_neg_self, bv_add_neg_self]
  simp

private theorem shaStep_step_e_shape (a b c d e f g h k enext : BitVec 32) :
    let w := enext - d - h - S1_32 e - ch32 e f g - k
    let sn := shaStep ⟨a, b, c, d, e, f, g, h⟩ k w
    sn = ⟨sn.a, a, b, c, enext, e, f, g⟩ := by
  intro w sn
  have he : sn.e = enext := shaStep_hit_e a b c d e f g h k enext
  simp only [sn, shaStep] at he ⊢
  rw [he]

/-- Exact 12-round unmodified FIPS-180-4 forward replay of `buildBlock2`:
    For ALL `cv`, `a0..a3`, `CORE_A4..A7`, `CORE_E8..E11`, and round constants `k0..k11`,
    running 8 rounds hits exact state `S_7 = ⟨a7,a6,a5,a4,e7,e6,e5,e4⟩`, and 4 further rounds
    hit exact `E[8..11] = (e8, e9, e10, e11)`. -/
theorem block2_bijection_forward (cv : State8)
    (a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11 : BitVec 32)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 : BitVec 32) :
    let bw := buildBlock2 cv a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11
                          k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
    let s0 := shaStep cv k0 bw.m0
    let s1 := shaStep s0 k1 bw.m1
    let s2 := shaStep s1 k2 bw.m2
    let s3 := shaStep s2 k3 bw.m3
    let s4 := shaStep s3 k4 bw.m4
    let s5 := shaStep s4 k5 bw.m5
    let s6 := shaStep s5 k6 bw.m6
    let s7 := shaStep s6 k7 bw.m7
    let s8 := shaStep s7 k8 bw.m8
    let s9 := shaStep s8 k9 bw.m9
    let s10 := shaStep s9 k10 bw.m10
    let s11 := shaStep s10 k11 bw.m11
    s7 = ⟨a7, a6, a5, a4, bw.e7, bw.e6, bw.e5, bw.e4⟩ ∧
    s8.e = e8 ∧ s9.e = e9 ∧ s10.e = e10 ∧ s11.e = e11 := by
  cases cv with | mk cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 =>
  dsimp only [buildBlock2]
  let e0 := a0 + cv3 - S0_32 cv0 - maj32 cv0 cv1 cv2
  let e1 := a1 + cv2 - S0_32 a0 - maj32 a0 cv0 cv1
  let e2 := a2 + cv1 - S0_32 a1 - maj32 a1 a0 cv0
  let e3 := a3 + cv0 - S0_32 a2 - maj32 a2 a1 a0
  let e4 := a4 + a0 - S0_32 a3 - maj32 a3 a2 a1
  let e5 := a5 + a1 - S0_32 a4 - maj32 a4 a3 a2
  let e6 := a6 + a2 - S0_32 a5 - maj32 a5 a4 a3
  let e7 := a7 + a3 - S0_32 a6 - maj32 a6 a5 a4
  have hs0 := shaStep_hit_a_e cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 k0 a0 e0 rfl
  have hs1 := shaStep_hit_a_e a0 cv0 cv1 cv2 e0 cv4 cv5 cv6 k1 a1 e1 rfl
  have hs2 := shaStep_hit_a_e a1 a0 cv0 cv1 e1 e0 cv4 cv5 k2 a2 e2 rfl
  have hs3 := shaStep_hit_a_e a2 a1 a0 cv0 e2 e1 e0 cv4 k3 a3 e3 rfl
  have hs4 := shaStep_hit_a_e a3 a2 a1 a0 e3 e2 e1 e0 k4 a4 e4 rfl
  have hs5 := shaStep_hit_a_e a4 a3 a2 a1 e4 e3 e2 e1 k5 a5 e5 rfl
  have hs6 := shaStep_hit_a_e a5 a4 a3 a2 e5 e4 e3 e2 k6 a6 e6 rfl
  have hs7 := shaStep_hit_a_e a6 a5 a4 a3 e6 e5 e4 e3 k7 a7 e7 rfl
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hs8_sh := shaStep_step_e_shape a7 a6 a5 a4 e7 e6 e5 e4 k8 e8
  have hs8e : (shaStep ⟨a7, a6, a5, a4, e7, e6, e5, e4⟩ k8
      (e8 - a4 - e4 - S1_32 e7 - ch32 e7 e6 e5 - k8)).e = e8 :=
    shaStep_hit_e a7 a6 a5 a4 e7 e6 e5 e4 k8 e8
  refine ⟨rfl, hs8e, ?_, ?_, ?_⟩
  · rw [hs8_sh]; exact shaStep_hit_e _ a7 a6 a5 e8 e7 e6 e5 k9 e9
  · rw [hs8_sh]
    have hs9_sh := shaStep_step_e_shape
      (shaStep ⟨a7, a6, a5, a4, e7, e6, e5, e4⟩ k8 (e8 - a4 - e4 - S1_32 e7 - ch32 e7 e6 e5 - k8)).a
      a7 a6 a5 e8 e7 e6 e5 k9 e9
    rw [hs9_sh]; exact shaStep_hit_e _ _ a7 a6 e9 e8 e7 e6 k10 e10
  · rw [hs8_sh]
    let a8 := (shaStep ⟨a7, a6, a5, a4, e7, e6, e5, e4⟩ k8 (e8 - a4 - e4 - S1_32 e7 - ch32 e7 e6 e5 - k8)).a
    have hs9_sh := shaStep_step_e_shape a8 a7 a6 a5 e8 e7 e6 e5 k9 e9
    rw [hs9_sh]
    let a9 := (shaStep ⟨a8, a7, a6, a5, e8, e7, e6, e5⟩ k9 (e9 - a5 - e5 - S1_32 e8 - ch32 e8 e7 e6 - k9)).a
    have hs10_sh := shaStep_step_e_shape a9 a8 a7 a6 e9 e8 e7 e6 k10 e10
    rw [hs10_sh]; exact shaStep_hit_e _ a9 a8 a7 e10 e9 e8 e7 k11 e11

/-- Exact uniqueness (injectivity / bijection inverse) of Block-2 message words `m0..m11`:
    ANY message `(w0..w11)` mapping `cv` to `(a0..a7)` in steps `0..7` and `(e8..e11)` in steps `8..11`
    is uniquely forced to equal `buildBlock2`. -/
theorem block2_bijection_unique (cv : State8)
    (a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11 : BitVec 32)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 : BitVec 32)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 32)
    (h0 : (shaStep cv k0 w0).a = a0)
    (h1 : (shaStep (shaStep cv k0 w0) k1 w1).a = a1)
    (h2 : (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2).a = a2)
    (h3 : (shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3).a = a3)
    (h4 : (shaStep (shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3) k4 w4).a = a4)
    (h5 : (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3) k4 w4) k5 w5).a = a5)
    (h6 : (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3) k4 w4) k5 w5) k6 w6).a = a6)
    (h7 : (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3) k4 w4) k5 w5) k6 w6) k7 w7).a = a7)
    (h8 : (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3) k4 w4) k5 w5) k6 w6) k7 w7) k8 w8).e = e8)
    (h9 : (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3) k4 w4) k5 w5) k6 w6) k7 w7) k8 w8) k9 w9).e = e9)
    (h10 : (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3) k4 w4) k5 w5) k6 w6) k7 w7) k8 w8) k9 w9) k10 w10).e = e10)
    (h11 : (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3) k4 w4) k5 w5) k6 w6) k7 w7) k8 w8) k9 w9) k10 w10) k11 w11).e = e11) :
    let bw := buildBlock2 cv a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11
                          k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
    w0 = bw.m0 ∧ w1 = bw.m1 ∧ w2 = bw.m2 ∧ w3 = bw.m3 ∧
    w4 = bw.m4 ∧ w5 = bw.m5 ∧ w6 = bw.m6 ∧ w7 = bw.m7 ∧
    w8 = bw.m8 ∧ w9 = bw.m9 ∧ w10 = bw.m10 ∧ w11 = bw.m11 := by
  cases cv with | mk cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 =>
  dsimp only [buildBlock2]
  let e0 := a0 + cv3 - S0_32 cv0 - maj32 cv0 cv1 cv2
  let e1 := a1 + cv2 - S0_32 a0 - maj32 a0 cv0 cv1
  let e2 := a2 + cv1 - S0_32 a1 - maj32 a1 a0 cv0
  let e3 := a3 + cv0 - S0_32 a2 - maj32 a2 a1 a0
  let e4 := a4 + a0 - S0_32 a3 - maj32 a3 a2 a1
  let e5 := a5 + a1 - S0_32 a4 - maj32 a4 a3 a2
  let e6 := a6 + a2 - S0_32 a5 - maj32 a5 a4 a3
  let e7 := a7 + a3 - S0_32 a6 - maj32 a6 a5 a4
  let s0 := shaStep ⟨cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7⟩ k0 w0
  have he0 : s0.e = e0 := by rw [shaStep_ae_relation, h0]
  have hw0 : w0 = e0 - cv3 - cv7 - S1_32 cv4 - ch32 cv4 cv5 cv6 - k0 :=
    shaStep_e_unique cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 k0 w0 e0 he0
  have hs0 : s0 = ⟨a0, cv0, cv1, cv2, e0, cv4, cv5, cv6⟩ := by
    simp only [s0, shaStep] at h0 he0 ⊢; rw [h0, he0]
  rw [show shaStep ⟨cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7⟩ k0 w0 = s0 from rfl, hs0] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  let s1 := shaStep ⟨a0, cv0, cv1, cv2, e0, cv4, cv5, cv6⟩ k1 w1
  have he1 : s1.e = e1 := by rw [shaStep_ae_relation, h1]
  have hw1 : w1 = e1 - cv2 - cv6 - S1_32 e0 - ch32 e0 cv4 cv5 - k1 :=
    shaStep_e_unique a0 cv0 cv1 cv2 e0 cv4 cv5 cv6 k1 w1 e1 he1
  have hs1 : s1 = ⟨a1, a0, cv0, cv1, e1, e0, cv4, cv5⟩ := by
    simp only [s1, shaStep] at h1 he1 ⊢; rw [h1, he1]
  rw [show shaStep ⟨a0, cv0, cv1, cv2, e0, cv4, cv5, cv6⟩ k1 w1 = s1 from rfl, hs1] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  let s2 := shaStep ⟨a1, a0, cv0, cv1, e1, e0, cv4, cv5⟩ k2 w2
  have he2 : s2.e = e2 := by rw [shaStep_ae_relation, h2]
  have hw2 : w2 = e2 - cv1 - cv5 - S1_32 e1 - ch32 e1 e0 cv4 - k2 :=
    shaStep_e_unique a1 a0 cv0 cv1 e1 e0 cv4 cv5 k2 w2 e2 he2
  have hs2 : s2 = ⟨a2, a1, a0, cv0, e2, e1, e0, cv4⟩ := by
    simp only [s2, shaStep] at h2 he2 ⊢; rw [h2, he2]
  rw [show shaStep ⟨a1, a0, cv0, cv1, e1, e0, cv4, cv5⟩ k2 w2 = s2 from rfl, hs2] at h3 h4 h5 h6 h7 h8 h9 h10 h11
  let s3 := shaStep ⟨a2, a1, a0, cv0, e2, e1, e0, cv4⟩ k3 w3
  have he3 : s3.e = e3 := by rw [shaStep_ae_relation, h3]
  have hw3 : w3 = e3 - cv0 - cv4 - S1_32 e2 - ch32 e2 e1 e0 - k3 :=
    shaStep_e_unique a2 a1 a0 cv0 e2 e1 e0 cv4 k3 w3 e3 he3
  have hs3 : s3 = ⟨a3, a2, a1, a0, e3, e2, e1, e0⟩ := by
    simp only [s3, shaStep] at h3 he3 ⊢; rw [h3, he3]
  rw [show shaStep ⟨a2, a1, a0, cv0, e2, e1, e0, cv4⟩ k3 w3 = s3 from rfl, hs3] at h4 h5 h6 h7 h8 h9 h10 h11
  let s4 := shaStep ⟨a3, a2, a1, a0, e3, e2, e1, e0⟩ k4 w4
  have he4 : s4.e = e4 := by rw [shaStep_ae_relation, h4]
  have hw4 : w4 = e4 - a0 - e0 - S1_32 e3 - ch32 e3 e2 e1 - k4 :=
    shaStep_e_unique a3 a2 a1 a0 e3 e2 e1 e0 k4 w4 e4 he4
  have hs4 : s4 = ⟨a4, a3, a2, a1, e4, e3, e2, e1⟩ := by
    simp only [s4, shaStep] at h4 he4 ⊢; rw [h4, he4]
  rw [show shaStep ⟨a3, a2, a1, a0, e3, e2, e1, e0⟩ k4 w4 = s4 from rfl, hs4] at h5 h6 h7 h8 h9 h10 h11
  let s5 := shaStep ⟨a4, a3, a2, a1, e4, e3, e2, e1⟩ k5 w5
  have he5 : s5.e = e5 := by rw [shaStep_ae_relation, h5]
  have hw5 : w5 = e5 - a1 - e1 - S1_32 e4 - ch32 e4 e3 e2 - k5 :=
    shaStep_e_unique a4 a3 a2 a1 e4 e3 e2 e1 k5 w5 e5 he5
  have hs5 : s5 = ⟨a5, a4, a3, a2, e5, e4, e3, e2⟩ := by
    simp only [s5, shaStep] at h5 he5 ⊢; rw [h5, he5]
  rw [show shaStep ⟨a4, a3, a2, a1, e4, e3, e2, e1⟩ k5 w5 = s5 from rfl, hs5] at h6 h7 h8 h9 h10 h11
  let s6 := shaStep ⟨a5, a4, a3, a2, e5, e4, e3, e2⟩ k6 w6
  have he6 : s6.e = e6 := by rw [shaStep_ae_relation, h6]
  have hw6 : w6 = e6 - a2 - e2 - S1_32 e5 - ch32 e5 e4 e3 - k6 :=
    shaStep_e_unique a5 a4 a3 a2 e5 e4 e3 e2 k6 w6 e6 he6
  have hs6 : s6 = ⟨a6, a5, a4, a3, e6, e5, e4, e3⟩ := by
    simp only [s6, shaStep] at h6 he6 ⊢; rw [h6, he6]
  rw [show shaStep ⟨a5, a4, a3, a2, e5, e4, e3, e2⟩ k6 w6 = s6 from rfl, hs6] at h7 h8 h9 h10 h11
  let s7 := shaStep ⟨a6, a5, a4, a3, e6, e5, e4, e3⟩ k7 w7
  have he7 : s7.e = e7 := by rw [shaStep_ae_relation, h7]
  have hw7 : w7 = e7 - a3 - e3 - S1_32 e6 - ch32 e6 e5 e4 - k7 :=
    shaStep_e_unique a6 a5 a4 a3 e6 e5 e4 e3 k7 w7 e7 he7
  have hs7 : s7 = ⟨a7, a6, a5, a4, e7, e6, e5, e4⟩ := by
    simp only [s7, shaStep] at h7 he7 ⊢; rw [h7, he7]
  rw [show shaStep ⟨a6, a5, a4, a3, e6, e5, e4, e3⟩ k7 w7 = s7 from rfl, hs7] at h8 h9 h10 h11
  let s8 := shaStep ⟨a7, a6, a5, a4, e7, e6, e5, e4⟩ k8 w8
  have hw8 : w8 = e8 - a4 - e4 - S1_32 e7 - ch32 e7 e6 e5 - k8 :=
    shaStep_e_unique a7 a6 a5 a4 e7 e6 e5 e4 k8 w8 e8 h8
  have hs8 : s8 = ⟨s8.a, a7, a6, a5, e8, e7, e6, e5⟩ := by
    simp only [s8, shaStep] at h8 ⊢; rw [h8]
  rw [show shaStep ⟨a7, a6, a5, a4, e7, e6, e5, e4⟩ k8 w8 = s8 from rfl, hs8] at h9 h10 h11
  let s9 := shaStep ⟨s8.a, a7, a6, a5, e8, e7, e6, e5⟩ k9 w9
  have hw9 : w9 = e9 - a5 - e5 - S1_32 e8 - ch32 e8 e7 e6 - k9 :=
    shaStep_e_unique s8.a a7 a6 a5 e8 e7 e6 e5 k9 w9 e9 h9
  have hs9 : s9 = ⟨s9.a, s8.a, a7, a6, e9, e8, e7, e6⟩ := by
    simp only [s9, shaStep] at h9 ⊢; rw [h9]
  rw [show shaStep ⟨s8.a, a7, a6, a5, e8, e7, e6, e5⟩ k9 w9 = s9 from rfl, hs9] at h10 h11
  let s10 := shaStep ⟨s9.a, s8.a, a7, a6, e9, e8, e7, e6⟩ k10 w10
  have hw10 : w10 = e10 - a6 - e6 - S1_32 e9 - ch32 e9 e8 e7 - k10 :=
    shaStep_e_unique s9.a s8.a a7 a6 e9 e8 e7 e6 k10 w10 e10 h10
  have hs10 : s10 = ⟨s10.a, s9.a, s8.a, a7, e10, e9, e8, e7⟩ := by
    simp only [s10, shaStep] at h10 ⊢; rw [h10]
  rw [show shaStep ⟨s9.a, s8.a, a7, a6, e9, e8, e7, e6⟩ k10 w10 = s10 from rfl, hs10] at h11
  have hw11 : w11 = e11 - a7 - e7 - S1_32 e10 - ch32 e10 e9 e8 - k11 :=
    shaStep_e_unique s10.a s9.a s8.a a7 e10 e9 e8 e7 k11 w11 e11 h11
  exact ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11⟩

/-- Exact `CV`-independence of `(e4..e7, m8..m11)` in Block-2:
    ALL 4 schedule-constrained words `m8..m11` (`F8, F9, F10, F11`) and `e4..e7` depend ONLY on
    `(a0..a3, CORE)` and have ZERO dependence on the Block-1 chaining value `CV`! -/
theorem block2_m8_11_cv_independent (cv cv' : State8)
    (a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11 : BitVec 32)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 : BitVec 32) :
    let b1 := buildBlock2 cv  a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
    let b2 := buildBlock2 cv' a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
    b1.e4 = b2.e4 ∧ b1.e5 = b2.e5 ∧ b1.e6 = b2.e6 ∧ b1.e7 = b2.e7 ∧
    b1.m8 = b2.m8 ∧ b1.m9 = b2.m9 ∧ b1.m10 = b2.m10 ∧ b1.m11 = b2.m11 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `cv7` neutral-shift law: shifting `cv.h` (`cv7`) by `δ` shifts ONLY `m0` by `-δ`
    and leaves `e0..e7` and ALL 11 message words `m1..m11` 100% invariant! -/
theorem block2_cv7_neutral_shift (cv : State8) (δ : BitVec 32)
    (a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11 : BitVec 32)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 : BitVec 32) :
    let cv' : State8 := { cv with h := cv.h + δ }
    let b1 := buildBlock2 cv  a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
    let b2 := buildBlock2 cv' a0 a1 a2 a3 a4 a5 a6 a7 e8 e9 e10 e11 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
    b2.m0 = b1.m0 - δ ∧
    b2.m1 = b1.m1 ∧ b2.m2 = b1.m2 ∧ b2.m3 = b1.m3 ∧ b2.m4 = b1.m4 ∧
    b2.m5 = b1.m5 ∧ b2.m6 = b1.m6 ∧ b2.m7 = b1.m7 ∧ b2.m8 = b1.m8 ∧
    b2.m9 = b1.m9 ∧ b2.m10 = b1.m10 ∧ b2.m11 = b1.m11 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [buildBlock2]
  repeat rw [BitVec.sub_eq_add_neg]
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]
  ac_rfl

-- ============================================================================
-- Axiom Audits (Every Public Theorem Must Use Only Standard Lean Axioms)
-- ============================================================================

#print axioms hw_s0_sq_unit_eq_2_iff
#print axioms hw_s1_unit_eq_2_of_k_345
#print axioms commutator_k28_31_zero_and_k345_nonzero
#print axioms bv_add_xor_mask_iff
#print axioms k31_z2bit_w16_carry_free_impossible
#print axioms core351_w16_exact_15eq_affine_fiber
#print axioms core351_w16_dual_basis_full_rank_15
#print axioms shaStepInv_shaStep
#print axioms shaStep_shaStepInv
#print axioms block2_bijection_forward
#print axioms block2_bijection_unique
#print axioms block2_m8_11_cv_independent
#print axioms block2_cv7_neutral_shift

end Wild8W16DichotomyAndBlock2

-- Complete direct axiom audit for all helper lemmas/theorems:
#print axioms Wild8W16DichotomyAndBlock2.s0_32_xor
#print axioms Wild8W16DichotomyAndBlock2.s1_32_xor
