/-
  Wild6_AffineScheduleElim.lean — Pure-Kernel Lean 4 Proofs (0 sorry, 0 bv_decide, 0 native_decide)

  Exact GF(2) Affine-Cube Schedule Elimination & Step-8..9 Closed-Form Propagation
  for SHA-256 R=39 `CORE_31-NAF5`:

  1. `sha256_wh_s0_exact_3xor_law` & `sha256_wh_s1_exact_3xor_law`:
     Exact `↔` 3-literal GF(2) XOR clause equivalence directly on `w`'s input bits for
     `W[8], W[10], W[17]` (`s0(w ^^^ H) - s0(w) = -dW9` across all 8 signs, and
     `s1(w ^^^ H) - s1(w) = -dW12` across all 8 signs).
  2. `sha256_dw9_s0_z0_2cube_exact_iff` (+ `cube0_sound`, `cube1_sound`):
     Exact `↔` 2-cube GF(2) affine partition across ALL `x : BitVec 32`, ALL 8
     `dW9 = ±2^28 ± 2^24 ± 2^13`, and BOTH signs `+Z0` (`W[9]`) and `-Z0` (`W[16]`):
     exact union of one 26-dim affine cube (`64/65`) and one 20-dim affine cube (`1/65`),
     total cardinality `2^26 + 2^20 = 68,157,440` (`65/4096 = 2^-5.978`).
  3. `sha256_w16_joint_0f_0bfbc668_exact_15eq_iff`:
     Exact `↔` equivalence for the joint `W[16]` condition
     `(ds0(W[16] + 0x0f002000) = -Z0 ∧ ds1(W[16] + 0x0f002000) = -0x0bfbc668)`
     collapsing to ONE single 17-dimensional affine subspace (15 linear GF(2) equations,
     0 carry branching — proving Cube 1 has 0 solutions by exact GF(2) parity!).
  4. `sha256_step8_step9_h_closed_form_propagation`:
     Exact Step-8..9 `dA[8] = dE[8] = H32` propagation on concrete 32-bit SHA-256
     primitives (`S0_32, S1_32, ch32, maj32`) from common `S_8` (`A[4..7], E[4..7]`) and
     `W[8]' = W[8] ^^^ H32` to the exact 8-bit closed-form Step-9 `(dE[9], dA[9])` law.
  5. `sha256_k31_naf5_optimal_39r_schedule_and_da13_7_witness`:
     Pure-kernel constructive witness verifying all 39 rounds (`t = 16..38`) of the
     `fibre_oracle`-optimal schedule `(dW9=0x0f002000, dW11=0x0bfbc668, dW12=0x00203000)`
     jointly with the `dA[11] = 0, dA[12] = 0, dA[13] = 7` spine on `K_31-NAF5`.
-/

namespace Wild6AffineScheduleElim

-- ============================================================================
-- Shared BitVec32 & Carry Helpers (Pure Kernel)
-- ============================================================================

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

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

private theorem bv32_one_shl_getLsbD (k i : Nat) (hi : i < 32) :
    (1#32 <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

private theorem bv32_xor_single_bit_sub (x : BitVec 32) (k : Nat) (hk : k < 32) :
    (x ^^^ (1#32 <<< k)) - x = if x.getLsbD k then -(1#32 <<< k) else (1#32 <<< k) := by
  by_cases hb : x.getLsbD k
  · simp only [hb, ↓reduceIte]
    have hdisj : (x ^^^ (1#32 <<< k)) &&& (1#32 <<< k) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, bv32_one_shl_getLsbD k i hi, BitVec.getLsbD_zero]
      by_cases heq : i = k
      · subst heq; simp [hb]
      · simp [heq]
    have hsum : (x ^^^ (1#32 <<< k)) + (1#32 <<< k) = x := by
      rw [← bitvec_add_xor_disjoint _ _ hdisj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases (1#32 <<< k).getLsbD i <;> rfl
    have hsub : (x ^^^ (1#32 <<< k)) - ((x ^^^ (1#32 <<< k)) + (1#32 <<< k)) = -(1#32 <<< k) := by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
      have hr : (x ^^^ 1#32 <<< k) + (-(x ^^^ 1#32 <<< k) + -(1#32 <<< k)) =
                ((x ^^^ 1#32 <<< k) + -(x ^^^ 1#32 <<< k)) + -(1#32 <<< k) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.zero_add]
    rw [hsum] at hsub
    exact hsub
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hdisj : x &&& (1#32 <<< k) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, bv32_one_shl_getLsbD k i hi, BitVec.getLsbD_zero]
      by_cases heq : i = k
      · subst heq; simp [hb]
      · simp [heq]
    rw [bitvec_add_xor_disjoint _ _ hdisj, BitVec.sub_eq_add_neg]
    have hr : x + (1#32 <<< k) + -x = (1#32 <<< k) + (x + -x) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]

private theorem bv32_xor_three_bits_sub (x : BitVec 32) (a b c : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b) ^^^ (1#32 <<< c))) - x =
      (if x.getLsbD a then -(1#32 <<< a) else (1#32 <<< a)) +
      (if x.getLsbD b then -(1#32 <<< b) else (1#32 <<< b)) +
      (if x.getLsbD c then -(1#32 <<< c) else (1#32 <<< c)) := by
  let x1 := x ^^^ (1#32 <<< a)
  let x2 := x1 ^^^ (1#32 <<< b)
  let x3 := x2 ^^^ (1#32 <<< c)
  have hx3 : x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b) ^^^ (1#32 <<< c)) = x3 := by
    dsimp [x3, x2, x1]; ac_rfl
  rw [hx3]
  have htel : x3 - x = (x1 - x) + (x2 - x1) + (x3 - x2) := by
    simp only [BitVec.sub_eq_add_neg]
    have hr : (x1 + -x) + (x2 + -x1) + (x3 + -x2) = x3 + -x + ((x1 + -x1) + (x2 + -x2)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero]
  rw [htel, bv32_xor_single_bit_sub x a ha, bv32_xor_single_bit_sub x1 b hb, bv32_xor_single_bit_sub x2 c hc]
  have hget1b : x1.getLsbD b = x.getLsbD b := by
    simp [x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a b hb, hab.symm]
  have hget2c : x2.getLsbD c = x.getLsbD c := by
    simp [x2, x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a c hc, bv32_one_shl_getLsbD b c hc, hac.symm, hbc.symm]
  rw [hget1b, hget2c]

private theorem bv32_rot_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv32_shr_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

-- ============================================================================
-- SHA-256 32-bit Primitives & CORE_31-NAF5 Constants
-- ============================================================================

def s0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def S0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def H32   : BitVec 32 := 0x80000000#32
def Z0_32 : BitVec 32 := 0x06020000#32

def dW9_of (b28 b24 b13 : Bool) : BitVec 32 :=
  (if b28 then 1#32 <<< 28 else -(1#32 <<< 28)) +
  (if b24 then 1#32 <<< 24 else -(1#32 <<< 24)) +
  (if b13 then 1#32 <<< 13 else -(1#32 <<< 13))

def dW12_of (b21 b14 b12 : Bool) : BitVec 32 :=
  (if b21 then 1#32 <<< 21 else -(1#32 <<< 21)) +
  (if b14 then 1#32 <<< 14 else -(1#32 <<< 14)) +
  (if b12 then 1#32 <<< 12 else -(1#32 <<< 12))

private theorem s0_32_xor (x y : BitVec 32) : s0_32 (x ^^^ y) = s0_32 x ^^^ s0_32 y := by
  simp only [s0_32, bv32_rot_xor, bv32_shr_xor]; ac_rfl

private theorem s1_32_xor (x y : BitVec 32) : s1_32 (x ^^^ y) = s1_32 x ^^^ s1_32 y := by
  simp only [s1_32, bv32_rot_xor, bv32_shr_xor]; ac_rfl

private theorem S0_32_xor (x y : BitVec 32) : S0_32 (x ^^^ y) = S0_32 x ^^^ S0_32 y := by
  simp only [S0_32, bv32_rot_xor]; ac_rfl

private theorem S1_32_xor (x y : BitVec 32) : S1_32 (x ^^^ y) = S1_32 x ^^^ S1_32 y := by
  simp only [S1_32, bv32_rot_xor]; ac_rfl

private theorem s0_xor_H32 (w : BitVec 32) :
    s0_32 (w ^^^ H32) = s0_32 w ^^^ ((1#32 <<< 28) ^^^ (1#32 <<< 24) ^^^ (1#32 <<< 13)) := by
  rw [s0_32_xor]
  have h : s0_32 H32 = (1#32 <<< 28) ^^^ (1#32 <<< 24) ^^^ (1#32 <<< 13) := by decide
  rw [h]

private theorem s1_xor_H32 (w : BitVec 32) :
    s1_32 (w ^^^ H32) = s1_32 w ^^^ ((1#32 <<< 21) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 12)) := by
  rw [s1_32_xor]
  have h : s1_32 H32 = (1#32 <<< 21) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 12) := by decide
  rw [h]

private theorem S0_xor_H32 (w : BitVec 32) :
    S0_32 (w ^^^ H32) = S0_32 w ^^^ ((1#32 <<< 29) ^^^ (1#32 <<< 18) ^^^ (1#32 <<< 9)) := by
  rw [S0_32_xor]
  have h : S0_32 H32 = (1#32 <<< 29) ^^^ (1#32 <<< 18) ^^^ (1#32 <<< 9) := by decide
  rw [h]

private theorem S1_xor_H32 (w : BitVec 32) :
    S1_32 (w ^^^ H32) = S1_32 w ^^^ ((1#32 <<< 25) ^^^ (1#32 <<< 20) ^^^ (1#32 <<< 6)) := by
  rw [S1_32_xor]
  have h : S1_32 H32 = (1#32 <<< 25) ^^^ (1#32 <<< 20) ^^^ (1#32 <<< 6) := by decide
  rw [h]

private theorem bv32_getLsbD_ge (x : BitVec 32) (i : Nat) (hi : 32 ≤ i) : x.getLsbD i = false := by
  change x.toNat.testBit i = false
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt hpow
  rw [Nat.div_eq_of_lt hlt]
  decide

private theorem bv32_rot_bit (x : BitVec 32) (r k : Nat) (hr : r < 32) (hk : k < 32) :
    (x.rotateRight r).getLsbD k = x.getLsbD ((k + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hk, decide_true, Bool.true_and, Nat.mod_eq_of_lt hr]
  by_cases hlt : k < 32 - r
  · have hm : (k + r) % 32 = r + k := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hlt, ↓reduceIte, hm]
  · have hm : (k + r) % 32 = k - (32 - r) := by
      have h1 : k + r = 32 + (k - (32 - r)) := by omega
      rw [h1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hlt, ↓reduceIte, hm]

private theorem s0_getLsbD_28 (w : BitVec 32) :
    (s0_32 w).getLsbD 28 = (w.getLsbD 3 ^^ w.getLsbD 14 ^^ w.getLsbD 31) := by
  rw [s0_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor, bv32_rot_bit w 7 28 (by omega) (by omega),
      bv32_rot_bit w 18 28 (by omega) (by omega), BitVec.getLsbD_ushiftRight]

private theorem s0_getLsbD_24 (w : BitVec 32) :
    (s0_32 w).getLsbD 24 = (w.getLsbD 31 ^^ w.getLsbD 10 ^^ w.getLsbD 27) := by
  rw [s0_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor, bv32_rot_bit w 7 24 (by omega) (by omega),
      bv32_rot_bit w 18 24 (by omega) (by omega), BitVec.getLsbD_ushiftRight]

private theorem s0_getLsbD_13 (w : BitVec 32) :
    (s0_32 w).getLsbD 13 = (w.getLsbD 20 ^^ w.getLsbD 31 ^^ w.getLsbD 16) := by
  rw [s0_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor, bv32_rot_bit w 7 13 (by omega) (by omega),
      bv32_rot_bit w 18 13 (by omega) (by omega), BitVec.getLsbD_ushiftRight]

private theorem s1_getLsbD_21 (w : BitVec 32) :
    (s1_32 w).getLsbD 21 = (w.getLsbD 6 ^^ w.getLsbD 8 ^^ w.getLsbD 31) := by
  rw [s1_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor, bv32_rot_bit w 17 21 (by omega) (by omega),
      bv32_rot_bit w 19 21 (by omega) (by omega), BitVec.getLsbD_ushiftRight]

private theorem s1_getLsbD_14 (w : BitVec 32) :
    (s1_32 w).getLsbD 14 = (w.getLsbD 31 ^^ w.getLsbD 1 ^^ w.getLsbD 24) := by
  rw [s1_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor, bv32_rot_bit w 17 14 (by omega) (by omega),
      bv32_rot_bit w 19 14 (by omega) (by omega), BitVec.getLsbD_ushiftRight]

private theorem s1_getLsbD_12 (w : BitVec 32) :
    (s1_32 w).getLsbD 12 = (w.getLsbD 29 ^^ w.getLsbD 31 ^^ w.getLsbD 22) := by
  rw [s1_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor, bv32_rot_bit w 17 12 (by omega) (by omega),
      bv32_rot_bit w 19 12 (by omega) (by omega), BitVec.getLsbD_ushiftRight]

-- ============================================================================
-- THEOREM 1: Exact 3-XOR Linear Clause Laws for W[8], W[10], W[17] (All 8 Signs)
-- ============================================================================

theorem sha256_wh_s0_exact_3xor_law (w : BitVec 32) (b28 b24 b13 : Bool) :
    (s0_32 (w ^^^ H32) - s0_32 w = -(dW9_of b28 b24 b13)) ↔
    (((w.getLsbD 3  ^^ w.getLsbD 14 ^^ w.getLsbD 31) = b28) ∧
     ((w.getLsbD 31 ^^ w.getLsbD 10 ^^ w.getLsbD 27) = b24) ∧
     ((w.getLsbD 20 ^^ w.getLsbD 31 ^^ w.getLsbD 16) = b13)) := by
  rw [s0_xor_H32, bv32_xor_three_bits_sub (s0_32 w) 28 24 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hiff :
      (((if (s0_32 w).getLsbD 28 then -(1#32 <<< 28) else (1#32 <<< 28)) +
        (if (s0_32 w).getLsbD 24 then -(1#32 <<< 24) else (1#32 <<< 24)) +
        (if (s0_32 w).getLsbD 13 then -(1#32 <<< 13) else (1#32 <<< 13))) = -(dW9_of b28 b24 b13)) ↔
      ((s0_32 w).getLsbD 28 = b28 ∧ (s0_32 w).getLsbD 24 = b24 ∧ (s0_32 w).getLsbD 13 = b13) := by
    dsimp [dW9_of]
    cases (s0_32 w).getLsbD 28 <;> cases (s0_32 w).getLsbD 24 <;> cases (s0_32 w).getLsbD 13 <;>
    cases b28 <;> cases b24 <;> cases b13 <;> decide
  rw [hiff, s0_getLsbD_28 w, s0_getLsbD_24 w, s0_getLsbD_13 w]

theorem sha256_wh_s1_exact_3xor_law (w : BitVec 32) (b21 b14 b12 : Bool) :
    (s1_32 (w ^^^ H32) - s1_32 w = -(dW12_of b21 b14 b12)) ↔
    (((w.getLsbD 6  ^^ w.getLsbD 8  ^^ w.getLsbD 31) = b21) ∧
     ((w.getLsbD 31 ^^ w.getLsbD 1  ^^ w.getLsbD 24) = b14) ∧
     ((w.getLsbD 29 ^^ w.getLsbD 31 ^^ w.getLsbD 22) = b12)) := by
  rw [s1_xor_H32, bv32_xor_three_bits_sub (s1_32 w) 21 14 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hiff :
      (((if (s1_32 w).getLsbD 21 then -(1#32 <<< 21) else (1#32 <<< 21)) +
        (if (s1_32 w).getLsbD 14 then -(1#32 <<< 14) else (1#32 <<< 14)) +
        (if (s1_32 w).getLsbD 12 then -(1#32 <<< 12) else (1#32 <<< 12))) = -(dW12_of b21 b14 b12)) ↔
      ((s1_32 w).getLsbD 21 = b21 ∧ (s1_32 w).getLsbD 14 = b14 ∧ (s1_32 w).getLsbD 12 = b12) := by
    dsimp [dW12_of]
    cases (s1_32 w).getLsbD 21 <;> cases (s1_32 w).getLsbD 14 <;> cases (s1_32 w).getLsbD 12 <;>
    cases b21 <;> cases b14 <;> cases b12 <;> decide
  rw [hiff, s1_getLsbD_21 w, s1_getLsbD_14 w, s1_getLsbD_12 w]

-- ============================================================================
-- Exact Bit-by-Bit Carry Characterization for `BitVec 32` Addition
-- ============================================================================

def addCarry32 (x d : BitVec 32) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let c := addCarry32 x d i
    (x.getLsbD i && d.getLsbD i) || (x.getLsbD i && c) || (d.getLsbD i && c)

private theorem addCarry32_step (x d : BitVec 32) (i : Nat) :
    addCarry32 x d (i + 1) =
      ((x.getLsbD i && d.getLsbD i) ||
       (x.getLsbD i && addCarry32 x d i) ||
       (d.getLsbD i && addCarry32 x d i)) := rfl

private theorem nat_mod_pow_succ_split (n i : Nat) :
    n % 2 ^ (i + 1) = (if n.testBit i then 1 else 0) * 2 ^ i + n % 2 ^ i := by
  have h1 : n % 2 ^ (i + 1) = (n % 2 ^ (i + 1)) / 2 ^ i * 2 ^ i + n % 2 ^ i := by
    have hp : 2 ^ i ∣ 2 ^ (i + 1) := ⟨2, by rw [Nat.pow_succ]⟩
    have hm : (n % 2 ^ (i + 1)) % 2 ^ i = n % 2 ^ i := Nat.mod_mod_of_dvd n hp
    calc n % 2 ^ (i + 1)
        = 2 ^ i * ((n % 2 ^ (i + 1)) / 2 ^ i) + (n % 2 ^ (i + 1)) % 2 ^ i := (Nat.div_add_mod _ _).symm
      _ = (n % 2 ^ (i + 1)) / 2 ^ i * 2 ^ i + n % 2 ^ i := by rw [hm, Nat.mul_comm]
  have h2 : (n % 2 ^ (i + 1)) / 2 ^ i = if n.testBit i then 1 else 0 := by
    have hdiv : (n % (2 ^ i * 2)) / 2 ^ i = (n / 2 ^ i) % 2 := by
      have hda := Nat.div_add_mod n (2 ^ i)
      have hdm := Nat.div_add_mod (n / 2 ^ i) 2
      have hlt : n % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
      have hmod2 : (n / 2 ^ i) % 2 = 0 ∨ (n / 2 ^ i) % 2 = 1 := by omega
      have hmul : n = (n / 2 ^ i / 2) * (2 ^ i * 2) + ((n / 2 ^ i) % 2 * 2 ^ i + n % 2 ^ i) := by
        calc n = 2 ^ i * (n / 2 ^ i) + n % 2 ^ i := hda.symm
          _ = 2 ^ i * (2 * (n / 2 ^ i / 2) + (n / 2 ^ i) % 2) + n % 2 ^ i := by rw [hdm]
          _ = 2 ^ i * (2 * (n / 2 ^ i / 2)) + 2 ^ i * ((n / 2 ^ i) % 2) + n % 2 ^ i := by rw [Nat.mul_add]
          _ = (n / 2 ^ i / 2) * (2 ^ i * 2) + ((n / 2 ^ i) % 2 * 2 ^ i + n % 2 ^ i) := by
            rw [Nat.mul_comm (2 ^ i) (2 * (n / 2 ^ i / 2)), Nat.mul_comm 2 (n / 2 ^ i / 2),
                Nat.mul_assoc (n / 2 ^ i / 2) 2 (2 ^ i), Nat.mul_comm 2 (2 ^ i),
                Nat.mul_comm (2 ^ i) ((n / 2 ^ i) % 2), Nat.add_assoc]
      have hsmall : (n / 2 ^ i) % 2 * 2 ^ i + n % 2 ^ i < 2 ^ i * 2 := by
        rcases hmod2 with h0 | h0 <;> simp [h0] <;> omega
      have hm : n % (2 ^ i * 2) = (n / 2 ^ i) % 2 * 2 ^ i + n % 2 ^ i := by
        calc n % (2 ^ i * 2)
            = ((n / 2 ^ i / 2) * (2 ^ i * 2) + ((n / 2 ^ i) % 2 * 2 ^ i + n % 2 ^ i)) % (2 ^ i * 2) :=
              congrArg (· % (2 ^ i * 2)) hmul
          _ = ((n / 2 ^ i) % 2 * 2 ^ i + n % 2 ^ i) % (2 ^ i * 2) := by
              rw [Nat.mul_comm (n / 2 ^ i / 2) (2 ^ i * 2), Nat.mul_add_mod]
          _ = (n / 2 ^ i) % 2 * 2 ^ i + n % 2 ^ i := Nat.mod_eq_of_lt hsmall
      rw [hm, Nat.mul_comm ((n / 2 ^ i) % 2) (2 ^ i), Nat.mul_add_div (Nat.two_pow_pos i),
          Nat.div_eq_of_lt hlt, Nat.add_zero]
    rw [show 2 ^ (i + 1) = 2 ^ i * 2 by rw [Nat.pow_succ], hdiv]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm2 : (n / 2 ^ i) % 2 = 0 ∨ (n / 2 ^ i) % 2 = 1 := by omega
    rcases hm2 with h | h <;> simp [h]
  rw [h1, h2]

private theorem bool_carry_arith (a b c : Bool) :
    (if ((a && b) || (a && c) || (b && c)) then 1 else 0) =
    ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)) / 2 := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_sum_mod2 (a b c : Bool) :
    (if (a ^^ b ^^ c) then 1 else 0) =
    ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)) % 2 := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem addCarry32_eq_div (x d : BitVec 32) :
    ∀ i : Nat, (if addCarry32 x d i then 1 else 0) = (x.toNat % 2 ^ i + d.toNat % 2 ^ i) / 2 ^ i := by
  intro i
  induction i with
  | zero => simp [addCarry32, Nat.mod_one]
  | succ i ih =>
    have hx := nat_mod_pow_succ_split x.toNat i
    have hd := nat_mod_pow_succ_split d.toNat i
    have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
    have hrem : x.toNat % 2 ^ i + d.toNat % 2 ^ i =
        (if addCarry32 x d i then 1 else 0) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i := by
      have hdm := Nat.div_add_mod (x.toNat % 2 ^ i + d.toNat % 2 ^ i) (2 ^ i)
      rw [← ih, Nat.mul_comm] at hdm
      exact hdm.symm
    have htx : x.toNat.testBit i = x.getLsbD i := rfl
    have htd : d.toNat.testBit i = d.getLsbD i := rfl
    have hsum : x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1) =
        ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) +
         (if addCarry32 x d i then 1 else 0)) * 2 ^ i +
        (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i := by
      calc x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1)
          = (if x.getLsbD i then 1 else 0) * 2 ^ i + x.toNat % 2 ^ i +
            ((if d.getLsbD i then 1 else 0) * 2 ^ i + d.toNat % 2 ^ i) := by rw [hx, hd, htx, htd]
        _ = ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0)) * 2 ^ i +
            (x.toNat % 2 ^ i + d.toNat % 2 ^ i) := by rw [Nat.add_mul]; omega
        _ = ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0)) * 2 ^ i +
            ((if addCarry32 x d i then 1 else 0) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) :=
          congrArg (_ + ·) hrem
        _ = ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) +
             (if addCarry32 x d i then 1 else 0)) * 2 ^ i +
            (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i := by rw [← Nat.add_assoc, ← Nat.add_mul]
    have hlt : (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have hdiv : (x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1)) / 2 ^ (i + 1) =
        ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) +
         (if addCarry32 x d i then 1 else 0)) / 2 := by
      rw [hsum, hpow, ← Nat.div_div_eq_div_mul]
      have hq : (((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) +
                  (if addCarry32 x d i then 1 else 0)) * 2 ^ i +
                 (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) / 2 ^ i =
                (if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) +
                (if addCarry32 x d i then 1 else 0) := by
        rw [Nat.mul_comm _ (2 ^ i), Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hq]
    rw [hdiv]
    exact bool_carry_arith (x.getLsbD i) (d.getLsbD i) (addCarry32 x d i)

private theorem bv32_add_getLsbD (x d : BitVec 32) (i : Nat) (hi : i < 32) :
    (x + d).getLsbD i = (x.getLsbD i ^^ d.getLsbD i ^^ addCarry32 x d i) := by
  have hdvd : 2 ^ (i + 1) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  have hmod : (x + d).toNat % 2 ^ (i + 1) = (x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1)) % 2 ^ (i + 1) := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
  have hx := nat_mod_pow_succ_split x.toNat i
  have hd := nat_mod_pow_succ_split d.toNat i
  have hc := addCarry32_eq_div x d i
  have hrem : x.toNat % 2 ^ i + d.toNat % 2 ^ i =
      (if addCarry32 x d i then 1 else 0) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i := by
    have hdm := Nat.div_add_mod (x.toNat % 2 ^ i + d.toNat % 2 ^ i) (2 ^ i)
    rw [← hc, Nat.mul_comm] at hdm; exact hdm.symm
  have htx : x.toNat.testBit i = x.getLsbD i := rfl
  have htd : d.toNat.testBit i = d.getLsbD i := rfl
  have hsum : x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1) =
      ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) +
       (if addCarry32 x d i then 1 else 0)) * 2 ^ i +
      (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i := by
    calc x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1)
        = (if x.getLsbD i then 1 else 0) * 2 ^ i + x.toNat % 2 ^ i +
          ((if d.getLsbD i then 1 else 0) * 2 ^ i + d.toNat % 2 ^ i) := by rw [hx, hd, htx, htd]
      _ = ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0)) * 2 ^ i +
          (x.toNat % 2 ^ i + d.toNat % 2 ^ i) := by rw [Nat.add_mul]; omega
      _ = ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0)) * 2 ^ i +
          ((if addCarry32 x d i then 1 else 0) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) :=
        congrArg (_ + ·) hrem
      _ = ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) +
           (if addCarry32 x d i then 1 else 0)) * 2 ^ i +
          (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i := by rw [← Nat.add_assoc, ← Nat.add_mul]
  have hlt : (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
  have hdiv : ((x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1)) % 2 ^ (i + 1)) / 2 ^ i =
      ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) +
       (if addCarry32 x d i then 1 else 0)) % 2 := by
    rw [hsum, hpow]
    let S := (if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) + (if addCarry32 x d i then 1 else 0)
    have hS : (S * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) =
              (S / 2) * (2 ^ i * 2) + ((S % 2) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) := by
      calc (S * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i)
          = ((2 * (S / 2) + S % 2) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) := by
            rw [Nat.div_add_mod S 2]
        _ = (S / 2) * (2 ^ i * 2) + ((S % 2) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) := by
            rw [Nat.add_mul, Nat.mul_comm 2 (S / 2), Nat.mul_assoc (S / 2) 2 (2 ^ i),
                Nat.mul_comm 2 (2 ^ i), Nat.add_assoc]
    have hsmall : (S % 2) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i < 2 ^ i * 2 := by
      have hm2 : S % 2 = 0 ∨ S % 2 = 1 := by omega
      rcases hm2 with h0 | h0 <;> simp [h0] <;> omega
    have hm : (S * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) % (2 ^ i * 2) =
              (S % 2) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i := by
      calc (S * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) % (2 ^ i * 2)
          = ((S / 2) * (2 ^ i * 2) + ((S % 2) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i)) % (2 ^ i * 2) :=
            congrArg (· % (2 ^ i * 2)) hS
        _ = ((S % 2) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i) % (2 ^ i * 2) := by
            rw [Nat.mul_comm (S / 2) (2 ^ i * 2), Nat.mul_add_mod]
        _ = (S % 2) * 2 ^ i + (x.toNat % 2 ^ i + d.toNat % 2 ^ i) % 2 ^ i := Nat.mod_eq_of_lt hsmall
    rw [hm, Nat.mul_comm (S % 2) (2 ^ i), Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt, Nat.add_zero]
  have ht : (x + d).getLsbD i = decide (((x + d).toNat % 2 ^ (i + 1) / 2 ^ i) % 2 = 1) := by
    change (x + d).toNat.testBit i = _
    have hda := Nat.div_add_mod (x + d).toNat (2 ^ i)
    have hdm := Nat.div_add_mod ((x + d).toNat / 2 ^ i) 2
    have hlt2 : (x + d).toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have hmul : (x + d).toNat = ((x + d).toNat / 2 ^ i / 2) * 2 ^ (i + 1) +
        (((x + d).toNat / 2 ^ i) % 2 * 2 ^ i + (x + d).toNat % 2 ^ i) := by
      calc (x + d).toNat = 2 ^ i * ((x + d).toNat / 2 ^ i) + (x + d).toNat % 2 ^ i := hda.symm
        _ = 2 ^ i * (2 * ((x + d).toNat / 2 ^ i / 2) + ((x + d).toNat / 2 ^ i) % 2) + (x + d).toNat % 2 ^ i := by rw [hdm]
        _ = 2 ^ i * (2 * ((x + d).toNat / 2 ^ i / 2)) + 2 ^ i * (((x + d).toNat / 2 ^ i) % 2) + (x + d).toNat % 2 ^ i := by rw [Nat.mul_add]
        _ = ((x + d).toNat / 2 ^ i / 2) * 2 ^ (i + 1) + (((x + d).toNat / 2 ^ i) % 2 * 2 ^ i + (x + d).toNat % 2 ^ i) := by
            rw [hpow, Nat.mul_comm (2 ^ i) (2 * ((x + d).toNat / 2 ^ i / 2)), Nat.mul_comm 2 ((x + d).toNat / 2 ^ i / 2),
                Nat.mul_assoc ((x + d).toNat / 2 ^ i / 2) 2 (2 ^ i), Nat.mul_comm 2 (2 ^ i),
                Nat.mul_comm (2 ^ i) (((x + d).toNat / 2 ^ i) % 2), Nat.add_assoc]
    have hsmall2 : ((x + d).toNat / 2 ^ i) % 2 * 2 ^ i + (x + d).toNat % 2 ^ i < 2 ^ (i + 1) := by
      have hm2 : ((x + d).toNat / 2 ^ i) % 2 = 0 ∨ ((x + d).toNat / 2 ^ i) % 2 = 1 := by omega
      rw [hpow]; rcases hm2 with h0 | h0 <;> simp only [h0, Nat.zero_mul, Nat.zero_add, Nat.one_mul] <;> omega
    have hm : (x + d).toNat % 2 ^ (i + 1) = ((x + d).toNat / 2 ^ i) % 2 * 2 ^ i + (x + d).toNat % 2 ^ i := by
      calc (x + d).toNat % 2 ^ (i + 1)
          = (((x + d).toNat / 2 ^ i / 2) * 2 ^ (i + 1) + (((x + d).toNat / 2 ^ i) % 2 * 2 ^ i + (x + d).toNat % 2 ^ i)) % 2 ^ (i + 1) :=
            congrArg (· % 2 ^ (i + 1)) hmul
        _ = (((x + d).toNat / 2 ^ i) % 2 * 2 ^ i + (x + d).toNat % 2 ^ i) % 2 ^ (i + 1) := by
            rw [Nat.mul_comm ((x + d).toNat / 2 ^ i / 2) (2 ^ (i + 1)), Nat.mul_add_mod]
        _ = ((x + d).toNat / 2 ^ i) % 2 * 2 ^ i + (x + d).toNat % 2 ^ i := Nat.mod_eq_of_lt hsmall2
    rw [Nat.testBit_eq_decide_div_mod_eq, hm, Nat.mul_comm (((x + d).toNat / 2 ^ i) % 2) (2 ^ i),
        Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt2, Nat.add_zero, Nat.mod_mod]
  rw [ht, hmod, hdiv]
  cases x.getLsbD i <;> cases d.getLsbD i <;> cases addCarry32 x d i <;> rfl

private theorem bv32_xor_sub_eq_iff_carry (s Q T : BitVec 32) :
    ((s ^^^ Q) - s = T) ↔
    (∀ i, i < 32 → addCarry32 s T i = (Q ^^^ T).getLsbD i) := by
  have heq : ((s ^^^ Q) - s = T) ↔ (s + T = s ^^^ Q) := by
    constructor
    · intro h; rw [← h]
      simp only [BitVec.sub_eq_add_neg]
      have hr : s + ((s ^^^ Q) + -s) = (s ^^^ Q) + (s + -s) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    · intro h; rw [← h]
      simp only [BitVec.sub_eq_add_neg]
      have hr : s + T + -s = T + (s + -s) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
  rw [heq]
  constructor
  · intro h i hi
    have hb := congrArg (fun v => v.getLsbD i) h
    rw [bv32_add_getLsbD s T i hi, BitVec.getLsbD_xor] at hb
    rw [BitVec.getLsbD_xor]
    cases hs : s.getLsbD i <;> cases ht : T.getLsbD i <;> cases hq : Q.getLsbD i <;> cases hc : addCarry32 s T i <;>
    simp_all
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [bv32_add_getLsbD s T i hi, h i hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    cases s.getLsbD i <;> cases T.getLsbD i <;> cases Q.getLsbD i <;> decide

/-- **Universal Exact GF(2) Linearization Lemma for `(s ^^^ Q) - s = T`:**
    For ALL `s Q T : BitVec 32`, `(s ^^^ Q) - s = T` holds **if and only if**
    `(Q ^^^ T)[0] = false` AND for every `i < 31`:
    - if `Q[i] = false`, the constant carry propagation `(Q ^^^ T)[i+1] = T[i]` holds;
    - if `Q[i] = true`,  the exact GF(2) bit constraint `s[i] = (Q ^^^ T)[i+1]` holds! -/
private theorem bv32_xor_sub_exact_linear (s Q T : BitVec 32) :
    ((s ^^^ Q) - s = T) ↔
    ((Q ^^^ T).getLsbD 0 = false ∧
     (∀ i, i < 31 → if Q.getLsbD i then s.getLsbD i = (Q ^^^ T).getLsbD (i + 1)
                    else (Q ^^^ T).getLsbD (i + 1) = T.getLsbD i)) := by
  rw [bv32_xor_sub_eq_iff_carry]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by omega); simpa [addCarry32] using h0
    · intro i hi
      have hci := h i (by omega)
      have hcn := h (i + 1) (by omega)
      dsimp [addCarry32] at hcn
      rw [hci] at hcn
      rw [BitVec.getLsbD_xor] at hcn ⊢
      cases hq : Q.getLsbD i <;> cases ht : T.getLsbD i <;> cases hs : s.getLsbD i <;> simp_all
  · rintro ⟨h0, hstep⟩ i hi
    induction i with
    | zero => simpa [addCarry32] using h0
    | succ m ihm =>
      have hprev := ihm (by omega)
      have hm := hstep m (by omega)
      dsimp [addCarry32]
      rw [hprev]
      rw [BitVec.getLsbD_xor] at hm ⊢
      cases hq : Q.getLsbD m <;> cases ht : T.getLsbD m <;> cases hs : s.getLsbD m <;> simp_all

-- ============================================================================
-- THEOREM 2: Exact 2-Cube GF(2) Affine Equivalence for `ds0(W + dW9) = ±Z0`
-- ============================================================================

def dw9_2cube_pred (x : BitVec 32) (b28 b24 b13 sg : Bool) : Prop :=
  ((x.getLsbD 0 ^^ x.getLsbD 11) = (b28 ^^ sg)) ∧
  ((x.getLsbD 3 ^^ x.getLsbD 20) = ((!b24) ^^ sg)) ∧
  ((x.getLsbD 2 ^^ x.getLsbD 30) = ((!b13) ^^ sg)) ∧
  ((x.getLsbD 13 = !b13 ∧ x.getLsbD 24 = !b24 ∧ x.getLsbD 28 = !b28) ∨
   (x.getLsbD 13 = b13 ∧ x.getLsbD 14 = !b13 ∧
    x.getLsbD 24 = b24 ∧ x.getLsbD 25 = !b24 ∧
    x.getLsbD 28 = b28 ∧ x.getLsbD 29 = !b28 ∧
    ((x.getLsbD 1 ^^ x.getLsbD 12) = (b28 ^^ sg)) ∧
    ((x.getLsbD 4 ^^ x.getLsbD 21) = ((!b24) ^^ sg)) ∧
    ((x.getLsbD 3 ^^ x.getLsbD 31) = ((!b13) ^^ sg))))

private def q_cand (q14 q15 q16 : Bool) : BitVec 32 :=
  (1#32 <<< 13) ^^^ (1#32 <<< 24) ^^^ (1#32 <<< 28) ^^^
  (if q14 then (1#32 <<< 14) ^^^ (1#32 <<< 25) ^^^ (1#32 <<< 29) else 0#32) ^^^
  (if q15 then (1#32 <<< 15) ^^^ (1#32 <<< 26) ^^^ (1#32 <<< 30) else 0#32) ^^^
  (if q16 then (1#32 <<< 16) ^^^ (1#32 <<< 27) ^^^ (1#32 <<< 31) else 0#32)

private theorem q_cand_getLsbD (q14 q15 q16 : Bool) (i : Nat) (hi : i < 32) :
    (q_cand q14 q15 q16).getLsbD i =
      (if i = 13 ∨ i = 24 ∨ i = 28 then true
       else if i = 14 ∨ i = 25 ∨ i = 29 then q14
       else if i = 15 ∨ i = 26 ∨ i = 30 then q15
       else if i = 16 ∨ i = 27 ∨ i = 31 then q16
       else false) := by
  have hfin : ∀ a b c : Bool, ∀ j : Fin 32,
      (q_cand a b c).getLsbD j.val =
        (if j.val = 13 ∨ j.val = 24 ∨ j.val = 28 then true
         else if j.val = 14 ∨ j.val = 25 ∨ j.val = 29 then a
         else if j.val = 15 ∨ j.val = 26 ∨ j.val = 30 then b
         else if j.val = 16 ∨ j.val = 27 ∨ j.val = 31 then c
         else false) := by decide
  exact hfin q14 q15 q16 ⟨i, hi⟩

private theorem dw9_getLsbD_table (b28 b24 b13 : Bool) (i : Nat) (hi : i < 32) :
    (dW9_of b28 b24 b13).getLsbD i =
      (if i < 13 then false
       else if i = 13 then true
       else if i ≤ 23 then !b13
       else if i = 24 then b13
       else if i ≤ 27 then !b24
       else if i = 28 then b24
       else !b28) := by
  have hfin : ∀ c28 c24 c13 : Bool, ∀ j : Fin 32,
      (dW9_of c28 c24 c13).getLsbD j.val =
        (if j.val < 13 then false
         else if j.val = 13 then true
         else if j.val ≤ 23 then !c13
         else if j.val = 24 then c13
         else if j.val ≤ 27 then !c24
         else if j.val = 28 then c24
         else !c28) := by decide
  exact hfin b28 b24 b13 ⟨i, hi⟩

private theorem dw9_low13_zero (b28 b24 b13 : Bool) (i : Nat) (hi : i < 13) :
    (dW9_of b28 b24 b13).getLsbD i = false := by
  rw [dw9_getLsbD_table b28 b24 b13 i (by omega)]; simp only [hi, ↓reduceIte]

private theorem dw9_add_low13_carry_zero (x : BitVec 32) (b28 b24 b13 : Bool) :
    ∀ i, i ≤ 13 → addCarry32 x (dW9_of b28 b24 b13) i = false := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih =>
    have hk := ih (by omega)
    have hd := dw9_low13_zero b28 b24 b13 k (by omega)
    dsimp [addCarry32]
    simp [hk, hd]

private theorem dw9_bit13_true (b28 b24 b13 : Bool) :
    (dW9_of b28 b24 b13).getLsbD 13 = true := by
  cases b28 <;> cases b24 <;> cases b13 <;> decide

private theorem dw9_bits23_24_diff (b28 b24 b13 : Bool) :
    ((dW9_of b28 b24 b13).getLsbD 24 ^^ (dW9_of b28 b24 b13).getLsbD 23) = true := by
  cases b28 <;> cases b24 <;> cases b13 <;> decide

private theorem z0_bit_table (sg : Bool) (i : Nat) (hi : i < 32) :
    (if sg then -Z0_32 else Z0_32).getLsbD i =
      (if i < 17 then false
       else if i = 17 then true
       else if i ≤ 24 then sg
       else if i ≤ 26 then !sg
       else sg) := by
  have hfin : ∀ s0 : Bool, ∀ j : Fin 32,
      (if s0 then -Z0_32 else Z0_32).getLsbD j.val =
        (if j.val < 17 then false
         else if j.val = 17 then true
         else if j.val ≤ 24 then s0
         else if j.val ≤ 26 then !s0
         else s0) := by decide
  exact hfin sg ⟨i, hi⟩

private theorem cube0_q_table (i : Nat) (hi : i < 32) :
    (0x11002000#32 : BitVec 32).getLsbD i = decide (i = 13 ∨ i = 24 ∨ i = 28) := by
  have hfin : ∀ j : Fin 32, (0x11002000#32 : BitVec 32).getLsbD j.val = decide (j.val = 13 ∨ j.val = 24 ∨ j.val = 28) := by
    decide
  exact hfin ⟨i, hi⟩

private theorem cube1_q_table (i : Nat) (hi : i < 32) :
    (0x33006000#32 : BitVec 32).getLsbD i =
      decide (i = 13 ∨ i = 14 ∨ i = 24 ∨ i = 25 ∨ i = 28 ∨ i = 29) := by
  have hfin : ∀ j : Fin 32, (0x33006000#32 : BitVec 32).getLsbD j.val =
      decide (j.val = 13 ∨ j.val = 14 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 28 ∨ j.val = 29) := by
    decide
  exact hfin ⟨i, hi⟩

private theorem s0_step_triple (q : BitVec 32) (k : Nat) (hk : k < 32) :
    (s0_32 q).getLsbD k =
      (q.getLsbD ((k + 7) % 32) ^^ q.getLsbD ((k + 18) % 32) ^^ (q >>> 3).getLsbD k) := by
  rw [s0_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      bv32_rot_bit q 7 k (by omega) hk, bv32_rot_bit q 18 k (by omega) hk]

private theorem bool_xor_mid_false {a b c : Bool} (ha : a = false) (hc : c = false)
    (h : (a ^^ b ^^ c) = false) : b = false := by
  subst ha; subst hc; cases b <;> cases h <;> rfl

private theorem bool_xor_right_false {a b c : Bool} (ha : a = false) (hb : b = false)
    (h : (a ^^ b ^^ c) = false) : c = false := by
  subst ha; subst hb; cases c <;> cases h <;> rfl

private theorem bool_xor_mid_true_right {a b c : Bool} (ha : a = false) (hc : c = true)
    (h : (a ^^ b ^^ c) = false) : b = true := by
  subst ha; subst hc; cases b <;> cases h <;> rfl

private theorem bool_xor_pair_right_false {a b c : Bool} (hc : c = false)
    (h : (a ^^ b ^^ c) = false) : b = a := by
  subst hc; cases a <;> cases b <;> cases h <;> rfl

private theorem bool_xor_pair_left_false {a b c : Bool} (ha : a = false)
    (h : (a ^^ b ^^ c) = false) : c = b := by
  subst ha; cases b <;> cases c <;> cases h <;> rfl

private theorem q_cand_eq_of_s0_low17_zero (q : BitVec 32)
    (hlow : ∀ i, i < 13 → q.getLsbD i = false)
    (h13  : q.getLsbD 13 = true)
    (hs0  : ∀ i, i < 17 → (s0_32 q).getLsbD i = false)
    (h24  : q.getLsbD 23 = false → q.getLsbD 24 = true) :
    q = q_cand (q.getLsbD 14) (q.getLsbD 15) (q.getLsbD 16) := by
  have hs0i : ∀ i, i < 17 → ((q.getLsbD ((i + 7) % 32) ^^ q.getLsbD ((i + 18) % 32) ^^ q.getLsbD (i + 3)) = false) := by
    intro i hi
    have hg := hs0 i hi
    rw [s0_step_triple q i (by omega), BitVec.getLsbD_ushiftRight, Nat.add_comm 3 i] at hg
    exact hg
  have h18 : q.getLsbD 18 = false := bool_xor_mid_false (hlow 7 (by omega)) (hlow 3 (by omega)) (hs0i 0 (by omega))
  have h19 : q.getLsbD 19 = false := bool_xor_mid_false (hlow 8 (by omega)) (hlow 4 (by omega)) (hs0i 1 (by omega))
  have h20 : q.getLsbD 20 = false := bool_xor_mid_false (hlow 9 (by omega)) (hlow 5 (by omega)) (hs0i 2 (by omega))
  have h21 : q.getLsbD 21 = false := bool_xor_mid_false (hlow 10 (by omega)) (hlow 6 (by omega)) (hs0i 3 (by omega))
  have h22 : q.getLsbD 22 = false := bool_xor_mid_false (hlow 11 (by omega)) (hlow 7 (by omega)) (hs0i 4 (by omega))
  have h23 : q.getLsbD 23 = false := bool_xor_mid_false (hlow 12 (by omega)) (hlow 8 (by omega)) (hs0i 5 (by omega))
  have h17 : q.getLsbD 17 = false := bool_xor_right_false h21 (hlow 0 (by omega)) (hs0i 14 (by omega))
  have h24t : q.getLsbD 24 = true := h24 h23
  have h28t : q.getLsbD 28 = true := bool_xor_mid_true_right h17 h13 (hs0i 10 (by omega))
  have h25 : q.getLsbD 25 = q.getLsbD 14 := bool_xor_pair_right_false (hlow 10 (by omega)) (hs0i 7 (by omega))
  have h26 : q.getLsbD 26 = q.getLsbD 15 := bool_xor_pair_right_false (hlow 11 (by omega)) (hs0i 8 (by omega))
  have h27 : q.getLsbD 27 = q.getLsbD 16 := bool_xor_pair_right_false (hlow 12 (by omega)) (hs0i 9 (by omega))
  have h29 : q.getLsbD 29 = q.getLsbD 14 := (bool_xor_pair_left_false h18 (hs0i 11 (by omega))).symm
  have h30 : q.getLsbD 30 = q.getLsbD 15 := (bool_xor_pair_left_false h19 (hs0i 12 (by omega))).symm
  have h31 : q.getLsbD 31 = q.getLsbD 16 := (bool_xor_pair_left_false h20 (hs0i 13 (by omega))).symm
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [q_cand_getLsbD (q.getLsbD 14) (q.getLsbD 15) (q.getLsbD 16) i hi]
  by_cases h132428 : i = 13 ∨ i = 24 ∨ i = 28
  · simp only [h132428, ↓reduceIte]
    rcases h132428 with rfl | rfl | rfl <;> assumption
  · simp only [h132428, ↓reduceIte]
    by_cases h142529 : i = 14 ∨ i = 25 ∨ i = 29
    · simp only [h142529, ↓reduceIte]
      rcases h142529 with rfl | rfl | rfl
      · rfl
      · exact h25
      · exact h29
    · simp only [h142529, ↓reduceIte]
      by_cases h152630 : i = 15 ∨ i = 26 ∨ i = 30
      · simp only [h152630, ↓reduceIte]
        rcases h152630 with rfl | rfl | rfl
        · rfl
        · exact h26
        · exact h30
      · simp only [h152630, ↓reduceIte]
        by_cases h162731 : i = 16 ∨ i = 27 ∨ i = 31
        · simp only [h162731, ↓reduceIte]
          rcases h162731 with rfl | rfl | rfl
          · rfl
          · exact h27
          · exact h31
        · simp only [h162731, ↓reduceIte]
          by_cases hlt13 : i < 13
          · exact hlow i hlt13
          · have h17_23 : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
            rcases h17_23 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem q_cand_check_eliminates_six (s : BitVec 32) (q14 q15 q16 sg : Bool)
    (h : (s ^^^ s0_32 (q_cand q14 q15 q16)) - s = (if sg then -Z0_32 else Z0_32)) :
    (q14 = false ∧ q15 = false ∧ q16 = false) ∨ (q14 = true ∧ q15 = false ∧ q16 = false) := by
  have hlin := (bv32_xor_sub_exact_linear s (s0_32 (q_cand q14 q15 q16)) (if sg then -Z0_32 else Z0_32)).mp h
  cases q14 <;> cases q15 <;> cases q16
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · have h19 := hlin.2 19 (by omega)
    have hq : (s0_32 (q_cand false false true)).getLsbD 19 = false := by decide
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h19
    cases sg <;> exact absurd h19 (by decide)
  · have h18 := hlin.2 18 (by omega)
    have hq : (s0_32 (q_cand false true false)).getLsbD 18 = false := by decide
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h18
    cases sg <;> exact absurd h18 (by decide)
  · have h18 := hlin.2 18 (by omega)
    have hq : (s0_32 (q_cand false true true)).getLsbD 18 = false := by decide
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h18
    cases sg <;> exact absurd h18 (by decide)
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · have h19 := hlin.2 19 (by omega)
    have hq : (s0_32 (q_cand true false true)).getLsbD 19 = false := by decide
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h19
    cases sg <;> exact absurd h19 (by decide)
  · have h27 := hlin.2 27 (by omega)
    have hq : (s0_32 (q_cand true true false)).getLsbD 27 = false := by decide
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h27
    cases sg <;> exact absurd h27 (by decide)
  · have h28 := hlin.2 28 (by omega)
    have hq : (s0_32 (q_cand true true true)).getLsbD 28 = false := by decide
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h28
    cases sg <;> exact absurd h28 (by decide)

private theorem bool_xor_eq_false {a b : Bool} (h : (a ^^ b) = false) : b = a := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_xor_eq_true {a b : Bool} (h : (a ^^ b) = true) : b = !a := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_xor_not_eq_true {a b : Bool} (h : (!a ^^ b) = true) : b = a := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_maj_true_false {a b : Bool}
    (h : ((a && true) || (a && false) || (true && false)) = b) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_maj_comp {a c r : Bool}
    (h : ((a && c) || (a && !c) || (c && !c)) = r) : a = r := by
  cases a <;> cases c <;> cases r <;> cases h <;> rfl

private theorem bool_maj_comp' {a c r : Bool}
    (h : ((a && !c) || (a && c) || (!c && c)) = r) : a = r := by
  cases a <;> cases c <;> cases r <;> cases h <;> rfl

private theorem dw9_cube0_carry_iff (x : BitVec 32) (b28 b24 b13 : Bool) :
    (x ^^^ (x + dW9_of b28 b24 b13) = 0x11002000#32) ↔
    (x.getLsbD 13 = !b13 ∧ x.getLsbD 24 = !b24 ∧ x.getLsbD 28 = !b28) := by
  have hd := dw9_getLsbD_table b28 b24 b13
  have hq : ∀ i, i < 32 → (x ^^^ (x + dW9_of b28 b24 b13)).getLsbD i =
      ((dW9_of b28 b24 b13).getLsbD i ^^ addCarry32 x (dW9_of b28 b24 b13) i) := by
    intro i hi
    rw [BitVec.getLsbD_xor, bv32_add_getLsbD x _ i hi]
    cases x.getLsbD i <;> cases (dW9_of b28 b24 b13).getLsbD i <;> cases addCarry32 x _ i <;> decide
  have h13 : (dW9_of b28 b24 b13).getLsbD 13 = true := by
    rw [hd 13 (by omega)]; rfl
  have h14 : (dW9_of b28 b24 b13).getLsbD 14 = !b13 := by
    rw [hd 14 (by omega)]; rfl
  have h24 : (dW9_of b28 b24 b13).getLsbD 24 = b13 := by
    rw [hd 24 (by omega)]; rfl
  have h25 : (dW9_of b28 b24 b13).getLsbD 25 = !b24 := by
    rw [hd 25 (by omega)]; rfl
  have h28 : (dW9_of b28 b24 b13).getLsbD 28 = b24 := by
    rw [hd 28 (by omega)]; rfl
  have h29 : (dW9_of b28 b24 b13).getLsbD 29 = !b28 := by
    rw [hd 29 (by omega)]; rfl
  have h14_23 : ∀ k, 14 ≤ k → k ≤ 23 → (dW9_of b28 b24 b13).getLsbD k = !b13 := by
    intro k hk1 hk2; rw [hd k (by omega)]
    simp only [show ¬(k < 13) by omega, show k ≠ 13 by omega, hk2, ↓reduceIte]
  have h25_27 : ∀ k, 25 ≤ k → k ≤ 27 → (dW9_of b28 b24 b13).getLsbD k = !b24 := by
    intro k hk1 hk2; rw [hd k (by omega)]
    simp only [show ¬(k < 13) by omega, show k ≠ 13 by omega, show ¬(k ≤ 23) by omega, show k ≠ 24 by omega, hk2, ↓reduceIte]
  have h29_31 : ∀ k, 29 ≤ k → k ≤ 31 → (dW9_of b28 b24 b13).getLsbD k = !b28 := by
    intro k hk1 hk2; rw [hd k (by omega)]
    simp only [show ¬(k < 13) by omega, show k ≠ 13 by omega, show ¬(k ≤ 23) by omega, show k ≠ 24 by omega, show ¬(k ≤ 27) by omega, show k ≠ 28 by omega, ↓reduceIte]
  constructor
  · intro heq
    have hq14 := congrArg (fun v => v.getLsbD 14) heq
    have hq23 := congrArg (fun v => v.getLsbD 23) heq
    have hq25 := congrArg (fun v => v.getLsbD 25) heq
    have hq27 := congrArg (fun v => v.getLsbD 27) heq
    have hq29 := congrArg (fun v => v.getLsbD 29) heq
    rw [hq 14 (by omega), h14, cube0_q_table 14 (by omega)] at hq14
    rw [hq 23 (by omega), h14_23 23 (by omega) (by omega), cube0_q_table 23 (by omega)] at hq23
    rw [hq 25 (by omega), h25, cube0_q_table 25 (by omega)] at hq25
    rw [hq 27 (by omega), h25_27 27 (by omega) (by omega), cube0_q_table 27 (by omega)] at hq27
    rw [hq 29 (by omega), h29, cube0_q_table 29 (by omega)] at hq29
    have hc13 := dw9_add_low13_carry_zero x b28 b24 b13 13 (by omega)
    have hc14 : addCarry32 x (dW9_of b28 b24 b13) 14 = !b13 := bool_xor_eq_false hq14
    have hc23 : addCarry32 x (dW9_of b28 b24 b13) 23 = !b13 := bool_xor_eq_false hq23
    have hc24 : addCarry32 x (dW9_of b28 b24 b13) 24 = !b13 := by
      rw [addCarry32_step _ _ 23, hc23, h14_23 23 (by omega) (by omega)]
      cases x.getLsbD 23 <;> cases b13 <;> decide
    have hc25 : addCarry32 x (dW9_of b28 b24 b13) 25 = !b24 := bool_xor_eq_false hq25
    have hc27 : addCarry32 x (dW9_of b28 b24 b13) 27 = !b24 := bool_xor_eq_false hq27
    have hc28 : addCarry32 x (dW9_of b28 b24 b13) 28 = !b24 := by
      rw [addCarry32_step _ _ 27, hc27, h25_27 27 (by omega) (by omega)]
      cases x.getLsbD 27 <;> cases b24 <;> decide
    have hc29 : addCarry32 x (dW9_of b28 b24 b13) 29 = !b28 := bool_xor_eq_false hq29
    rw [addCarry32_step _ _ 13, hc13, h13] at hc14
    rw [addCarry32_step _ _ 24, hc24, h24] at hc25
    rw [addCarry32_step _ _ 28, hc28, h28] at hc29
    exact ⟨bool_maj_true_false hc14, bool_maj_comp hc25, bool_maj_comp hc29⟩
  · rintro ⟨hx13, hx24, hx28⟩
    have hc14 : addCarry32 x (dW9_of b28 b24 b13) 14 = !b13 := by
      rw [addCarry32_step _ _ 13, dw9_add_low13_carry_zero x b28 b24 b13 13 (by omega), h13, hx13]
      cases b13 <;> decide
    have hc14_24 : ∀ k, 14 ≤ k → k ≤ 24 → addCarry32 x (dW9_of b28 b24 b13) k = !b13 := by
      intro k hk1 hk2
      have hsub : ∀ m, m ≤ 10 → addCarry32 x (dW9_of b28 b24 b13) (14 + m) = !b13 := by
        intro m hm; induction m with
        | zero => exact hc14
        | succ m ihm =>
          have hprev := ihm (by omega)
          have hdm := h14_23 (14 + m) (by omega) (by omega)
          change ((x.getLsbD (14 + m) && (dW9_of b28 b24 b13).getLsbD (14 + m)) ||
                  (x.getLsbD (14 + m) && addCarry32 x (dW9_of b28 b24 b13) (14 + m)) ||
                  ((dW9_of b28 b24 b13).getLsbD (14 + m) && addCarry32 x (dW9_of b28 b24 b13) (14 + m))) = !b13
          rw [hprev, hdm]; cases x.getLsbD (14 + m) <;> cases b13 <;> decide
      have := hsub (k - 14) (by omega); rwa [show 14 + (k - 14) = k by omega] at this
    have hc25 : addCarry32 x (dW9_of b28 b24 b13) 25 = !b24 := by
      rw [addCarry32_step _ _ 24, hc14_24 24 (by omega) (by omega), h24, hx24]; cases b13 <;> cases b24 <;> decide
    have hc25_28 : ∀ k, 25 ≤ k → k ≤ 28 → addCarry32 x (dW9_of b28 b24 b13) k = !b24 := by
      intro k hk1 hk2
      have hsub : ∀ m, m ≤ 3 → addCarry32 x (dW9_of b28 b24 b13) (25 + m) = !b24 := by
        intro m hm; induction m with
        | zero => exact hc25
        | succ m ihm =>
          have hprev := ihm (by omega)
          have hdm := h25_27 (25 + m) (by omega) (by omega)
          change ((x.getLsbD (25 + m) && (dW9_of b28 b24 b13).getLsbD (25 + m)) ||
                  (x.getLsbD (25 + m) && addCarry32 x (dW9_of b28 b24 b13) (25 + m)) ||
                  ((dW9_of b28 b24 b13).getLsbD (25 + m) && addCarry32 x (dW9_of b28 b24 b13) (25 + m))) = !b24
          rw [hprev, hdm]; cases x.getLsbD (25 + m) <;> cases b24 <;> decide
      have := hsub (k - 25) (by omega); rwa [show 25 + (k - 25) = k by omega] at this
    have hc29 : addCarry32 x (dW9_of b28 b24 b13) 29 = !b28 := by
      rw [addCarry32_step _ _ 28, hc25_28 28 (by omega) (by omega), h28, hx28]; cases b24 <;> cases b28 <;> decide
    have hc29_31 : ∀ k, 29 ≤ k → k ≤ 31 → addCarry32 x (dW9_of b28 b24 b13) k = !b28 := by
      intro k hk1 hk2
      have hsub : ∀ m, m ≤ 2 → addCarry32 x (dW9_of b28 b24 b13) (29 + m) = !b28 := by
        intro m hm; induction m with
        | zero => exact hc29
        | succ m ihm =>
          have hprev := ihm (by omega)
          have hdm := h29_31 (29 + m) (by omega) (by omega)
          change ((x.getLsbD (29 + m) && (dW9_of b28 b24 b13).getLsbD (29 + m)) ||
                  (x.getLsbD (29 + m) && addCarry32 x (dW9_of b28 b24 b13) (29 + m)) ||
                  ((dW9_of b28 b24 b13).getLsbD (29 + m) && addCarry32 x (dW9_of b28 b24 b13) (29 + m))) = !b28
          rw [hprev, hdm]; cases x.getLsbD (29 + m) <;> cases b28 <;> decide
      have := hsub (k - 29) (by omega); rwa [show 29 + (k - 29) = k by omega] at this
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hq i hi, cube0_q_table i hi]
    by_cases hlt13 : i < 13
    · rw [dw9_low13_zero b28 b24 b13 i hlt13, dw9_add_low13_carry_zero x b28 b24 b13 i (by omega)]
      simp [show i ≠ 13 ∧ i ≠ 24 ∧ i ≠ 28 by omega]
    · by_cases hi13 : i = 13
      · subst hi13; rw [h13, dw9_add_low13_carry_zero x b28 b24 b13 13 (by omega)]; rfl
      · by_cases hle23 : i ≤ 23
        · rw [h14_23 i (by omega) hle23, hc14_24 i (by omega) (by omega)]
          simp [show i ≠ 13 ∧ i ≠ 24 ∧ i ≠ 28 by omega]
        · by_cases hi24 : i = 24
          · subst hi24; rw [h24, hc14_24 24 (by omega) (by omega)]; cases b13 <;> decide
          · by_cases hle27 : i ≤ 27
            · rw [h25_27 i (by omega) hle27, hc25_28 i (by omega) (by omega)]
              simp [show i ≠ 13 ∧ i ≠ 24 ∧ i ≠ 28 by omega]
            · by_cases hi28 : i = 28
              · subst hi28; rw [h28, hc25_28 28 (by omega) (by omega)]; cases b24 <;> decide
              · rw [h29_31 i (by omega) (by omega), hc29_31 i (by omega) (by omega)]
                simp [show i ≠ 13 ∧ i ≠ 24 ∧ i ≠ 28 by omega]

private theorem dw9_cube1_carry_iff (x : BitVec 32) (b28 b24 b13 : Bool) :
    (x ^^^ (x + dW9_of b28 b24 b13) = 0x33006000#32) ↔
    (x.getLsbD 13 = b13 ∧ x.getLsbD 14 = !b13 ∧
     x.getLsbD 24 = b24 ∧ x.getLsbD 25 = !b24 ∧
     x.getLsbD 28 = b28 ∧ x.getLsbD 29 = !b28) := by
  have hd := dw9_getLsbD_table b28 b24 b13
  have hq : ∀ i, i < 32 → (x ^^^ (x + dW9_of b28 b24 b13)).getLsbD i =
      ((dW9_of b28 b24 b13).getLsbD i ^^ addCarry32 x (dW9_of b28 b24 b13) i) := by
    intro i hi
    rw [BitVec.getLsbD_xor, bv32_add_getLsbD x _ i hi]
    cases x.getLsbD i <;> cases (dW9_of b28 b24 b13).getLsbD i <;> cases addCarry32 x _ i <;> decide
  have h13 : (dW9_of b28 b24 b13).getLsbD 13 = true := by
    rw [hd 13 (by omega)]; rfl
  have h14 : (dW9_of b28 b24 b13).getLsbD 14 = !b13 := by
    rw [hd 14 (by omega)]; rfl
  have h24 : (dW9_of b28 b24 b13).getLsbD 24 = b13 := by
    rw [hd 24 (by omega)]; rfl
  have h25 : (dW9_of b28 b24 b13).getLsbD 25 = !b24 := by
    rw [hd 25 (by omega)]; rfl
  have h28 : (dW9_of b28 b24 b13).getLsbD 28 = b24 := by
    rw [hd 28 (by omega)]; rfl
  have h29 : (dW9_of b28 b24 b13).getLsbD 29 = !b28 := by
    rw [hd 29 (by omega)]; rfl
  have h14_23 : ∀ k, 14 ≤ k → k ≤ 23 → (dW9_of b28 b24 b13).getLsbD k = !b13 := by
    intro k hk1 hk2; rw [hd k (by omega)]
    simp only [show ¬(k < 13) by omega, show k ≠ 13 by omega, hk2, ↓reduceIte]
  have h25_27 : ∀ k, 25 ≤ k → k ≤ 27 → (dW9_of b28 b24 b13).getLsbD k = !b24 := by
    intro k hk1 hk2; rw [hd k (by omega)]
    simp only [show ¬(k < 13) by omega, show k ≠ 13 by omega, show ¬(k ≤ 23) by omega, show k ≠ 24 by omega, hk2, ↓reduceIte]
  have h29_31 : ∀ k, 29 ≤ k → k ≤ 31 → (dW9_of b28 b24 b13).getLsbD k = !b28 := by
    intro k hk1 hk2; rw [hd k (by omega)]
    simp only [show ¬(k < 13) by omega, show k ≠ 13 by omega, show ¬(k ≤ 23) by omega, show k ≠ 24 by omega, show ¬(k ≤ 27) by omega, show k ≠ 28 by omega, ↓reduceIte]
  constructor
  · intro heq
    have hq14 := congrArg (fun v => v.getLsbD 14) heq
    have hq15 := congrArg (fun v => v.getLsbD 15) heq
    have hq23 := congrArg (fun v => v.getLsbD 23) heq
    have hq25 := congrArg (fun v => v.getLsbD 25) heq
    have hq26 := congrArg (fun v => v.getLsbD 26) heq
    have hq27 := congrArg (fun v => v.getLsbD 27) heq
    have hq29 := congrArg (fun v => v.getLsbD 29) heq
    have hq30 := congrArg (fun v => v.getLsbD 30) heq
    rw [hq 14 (by omega), h14, cube1_q_table 14 (by omega)] at hq14
    rw [hq 15 (by omega), h14_23 15 (by omega) (by omega), cube1_q_table 15 (by omega)] at hq15
    rw [hq 23 (by omega), h14_23 23 (by omega) (by omega), cube1_q_table 23 (by omega)] at hq23
    rw [hq 25 (by omega), h25, cube1_q_table 25 (by omega)] at hq25
    rw [hq 26 (by omega), h25_27 26 (by omega) (by omega), cube1_q_table 26 (by omega)] at hq26
    rw [hq 27 (by omega), h25_27 27 (by omega) (by omega), cube1_q_table 27 (by omega)] at hq27
    rw [hq 29 (by omega), h29, cube1_q_table 29 (by omega)] at hq29
    rw [hq 30 (by omega), h29_31 30 (by omega) (by omega), cube1_q_table 30 (by omega)] at hq30
    have hc13 := dw9_add_low13_carry_zero x b28 b24 b13 13 (by omega)
    have hc14 : addCarry32 x (dW9_of b28 b24 b13) 14 = b13 := bool_xor_not_eq_true hq14
    have hc15 : addCarry32 x (dW9_of b28 b24 b13) 15 = !b13 := bool_xor_eq_false hq15
    have hc23 : addCarry32 x (dW9_of b28 b24 b13) 23 = !b13 := bool_xor_eq_false hq23
    have hc24 : addCarry32 x (dW9_of b28 b24 b13) 24 = !b13 := by
      rw [addCarry32_step _ _ 23, hc23, h14_23 23 (by omega) (by omega)]; cases x.getLsbD 23 <;> cases b13 <;> decide
    have hc25 : addCarry32 x (dW9_of b28 b24 b13) 25 = b24 := bool_xor_not_eq_true hq25
    have hc26 : addCarry32 x (dW9_of b28 b24 b13) 26 = !b24 := bool_xor_eq_false hq26
    have hc27 : addCarry32 x (dW9_of b28 b24 b13) 27 = !b24 := bool_xor_eq_false hq27
    have hc28 : addCarry32 x (dW9_of b28 b24 b13) 28 = !b24 := by
      rw [addCarry32_step _ _ 27, hc27, h25_27 27 (by omega) (by omega)]; cases x.getLsbD 27 <;> cases b24 <;> decide
    have hc29 : addCarry32 x (dW9_of b28 b24 b13) 29 = b28 := bool_xor_not_eq_true hq29
    have hc30 : addCarry32 x (dW9_of b28 b24 b13) 30 = !b28 := bool_xor_eq_false hq30
    have hx13 : x.getLsbD 13 = b13 := by
      rw [addCarry32_step _ _ 13, hc13, h13] at hc14
      exact bool_maj_true_false hc14
    have hx14 : x.getLsbD 14 = !b13 := by
      rw [addCarry32_step _ _ 14, hc14, h14] at hc15
      exact bool_maj_comp' hc15
    have hx24 : x.getLsbD 24 = b24 := by
      rw [addCarry32_step _ _ 24, hc24, h24] at hc25
      exact bool_maj_comp hc25
    have hx25 : x.getLsbD 25 = !b24 := by
      rw [addCarry32_step _ _ 25, hc25, h25] at hc26
      exact bool_maj_comp' hc26
    have hx28 : x.getLsbD 28 = b28 := by
      rw [addCarry32_step _ _ 28, hc28, h28] at hc29
      exact bool_maj_comp hc29
    have hx29 : x.getLsbD 29 = !b28 := by
      rw [addCarry32_step _ _ 29, hc29, h29] at hc30
      exact bool_maj_comp' hc30
    exact ⟨hx13, hx14, hx24, hx25, hx28, hx29⟩
  · rintro ⟨hx13, hx14, hx24, hx25, hx28, hx29⟩
    have hc14 : addCarry32 x (dW9_of b28 b24 b13) 14 = b13 := by
      rw [addCarry32_step _ _ 13, dw9_add_low13_carry_zero x b28 b24 b13 13 (by omega), h13, hx13]; cases b13 <;> decide
    have hc15 : addCarry32 x (dW9_of b28 b24 b13) 15 = !b13 := by
      rw [addCarry32_step _ _ 14, hc14, h14, hx14]; cases b13 <;> decide
    have hc15_24 : ∀ k, 15 ≤ k → k ≤ 24 → addCarry32 x (dW9_of b28 b24 b13) k = !b13 := by
      intro k hk1 hk2
      have hsub : ∀ m, m ≤ 9 → addCarry32 x (dW9_of b28 b24 b13) (15 + m) = !b13 := by
        intro m hm; induction m with
        | zero => exact hc15
        | succ m ihm =>
          have hprev := ihm (by omega)
          have hdm := h14_23 (15 + m) (by omega) (by omega)
          change ((x.getLsbD (15 + m) && (dW9_of b28 b24 b13).getLsbD (15 + m)) ||
                  (x.getLsbD (15 + m) && addCarry32 x (dW9_of b28 b24 b13) (15 + m)) ||
                  ((dW9_of b28 b24 b13).getLsbD (15 + m) && addCarry32 x (dW9_of b28 b24 b13) (15 + m))) = !b13
          rw [hprev, hdm]; cases x.getLsbD (15 + m) <;> cases b13 <;> decide
      have := hsub (k - 15) (by omega); rwa [show 15 + (k - 15) = k by omega] at this
    have hc25 : addCarry32 x (dW9_of b28 b24 b13) 25 = b24 := by
      rw [addCarry32_step _ _ 24, hc15_24 24 (by omega) (by omega), h24, hx24]; cases b13 <;> cases b24 <;> decide
    have hc26 : addCarry32 x (dW9_of b28 b24 b13) 26 = !b24 := by
      rw [addCarry32_step _ _ 25, hc25, h25, hx25]; cases b24 <;> decide
    have hc26_28 : ∀ k, 26 ≤ k → k ≤ 28 → addCarry32 x (dW9_of b28 b24 b13) k = !b24 := by
      intro k hk1 hk2
      have hsub : ∀ m, m ≤ 2 → addCarry32 x (dW9_of b28 b24 b13) (26 + m) = !b24 := by
        intro m hm; induction m with
        | zero => exact hc26
        | succ m ihm =>
          have hprev := ihm (by omega)
          have hdm := h25_27 (26 + m) (by omega) (by omega)
          change ((x.getLsbD (26 + m) && (dW9_of b28 b24 b13).getLsbD (26 + m)) ||
                  (x.getLsbD (26 + m) && addCarry32 x (dW9_of b28 b24 b13) (26 + m)) ||
                  ((dW9_of b28 b24 b13).getLsbD (26 + m) && addCarry32 x (dW9_of b28 b24 b13) (26 + m))) = !b24
          rw [hprev, hdm]; cases x.getLsbD (26 + m) <;> cases b24 <;> decide
      have := hsub (k - 26) (by omega); rwa [show 26 + (k - 26) = k by omega] at this
    have hc29 : addCarry32 x (dW9_of b28 b24 b13) 29 = b28 := by
      rw [addCarry32_step _ _ 28, hc26_28 28 (by omega) (by omega), h28, hx28]; cases b24 <;> cases b28 <;> decide
    have hc30 : addCarry32 x (dW9_of b28 b24 b13) 30 = !b28 := by
      rw [addCarry32_step _ _ 29, hc29, h29, hx29]; cases b28 <;> decide
    have hc30_31 : ∀ k, 30 ≤ k → k ≤ 31 → addCarry32 x (dW9_of b28 b24 b13) k = !b28 := by
      intro k hk1 hk2
      have hsub : ∀ m, m ≤ 1 → addCarry32 x (dW9_of b28 b24 b13) (30 + m) = !b28 := by
        intro m hm; induction m with
        | zero => exact hc30
        | succ m ihm =>
          have hprev := ihm (by omega)
          have hdm := h29_31 (30 + m) (by omega) (by omega)
          change ((x.getLsbD (30 + m) && (dW9_of b28 b24 b13).getLsbD (30 + m)) ||
                  (x.getLsbD (30 + m) && addCarry32 x (dW9_of b28 b24 b13) (30 + m)) ||
                  ((dW9_of b28 b24 b13).getLsbD (30 + m) && addCarry32 x (dW9_of b28 b24 b13) (30 + m))) = !b28
          rw [hprev, hdm]; cases x.getLsbD (30 + m) <;> cases b28 <;> decide
      have := hsub (k - 30) (by omega); rwa [show 30 + (k - 30) = k by omega] at this
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hq i hi, cube1_q_table i hi]
    by_cases hlt13 : i < 13
    · rw [dw9_low13_zero b28 b24 b13 i hlt13, dw9_add_low13_carry_zero x b28 b24 b13 i (by omega)]
      simp [show i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 28 ∧ i ≠ 29 by omega]
    · by_cases hi13 : i = 13
      · subst hi13; rw [h13, dw9_add_low13_carry_zero x b28 b24 b13 13 (by omega)]; rfl
      · by_cases hi14 : i = 14
        · subst hi14; rw [h14, hc14]; cases b13 <;> decide
        · by_cases hle23 : i ≤ 23
          · rw [h14_23 i (by omega) hle23, hc15_24 i (by omega) (by omega)]
            simp [show i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 28 ∧ i ≠ 29 by omega]
          · by_cases hi24 : i = 24
            · subst hi24; rw [h24, hc15_24 24 (by omega) (by omega)]; cases b13 <;> decide
            · by_cases hi25 : i = 25
              · subst hi25; rw [h25, hc25]; cases b24 <;> decide
              · by_cases hle27 : i ≤ 27
                · rw [h25_27 i (by omega) hle27, hc26_28 i (by omega) (by omega)]
                  simp [show i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 28 ∧ i ≠ 29 by omega]
                · by_cases hi28 : i = 28
                  · subst hi28; rw [h28, hc26_28 28 (by omega) (by omega)]; cases b24 <;> decide
                  · by_cases hi29 : i = 29
                    · subst hi29; rw [h29, hc29]; cases b28 <;> decide
                    · rw [h29_31 i (by omega) (by omega), hc30_31 i (by omega) (by omega)]
                      simp [show i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 28 ∧ i ≠ 29 by omega]

private theorem xor_eq_iff_add_eq (x y q : BitVec 32) : (x ^^^ y = q) → y = x ^^^ q := by
  intro h; rw [← h]
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> decide

private theorem s0_cube0_eq_iff (x : BitVec 32) (sg : Bool) :
    (s0_32 (x ^^^ 0x11002000#32) - s0_32 x = (if sg then -Z0_32 else Z0_32)) ↔
    ((s0_32 x).getLsbD 27 = sg ∧ (s0_32 x).getLsbD 25 = !sg ∧ (s0_32 x).getLsbD 17 = sg) := by
  have hs0q : s0_32 0x11002000#32 = (1#32 <<< 27) ^^^ (1#32 <<< 25) ^^^ (1#32 <<< 17) := by decide
  rw [s0_32_xor, hs0q, bv32_xor_three_bits_sub (s0_32 x) 27 25 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  cases (s0_32 x).getLsbD 27 <;> cases (s0_32 x).getLsbD 25 <;> cases (s0_32 x).getLsbD 17 <;> cases sg <;> decide

private theorem s0_cube1_eq_iff (x : BitVec 32) (sg : Bool) :
    (s0_32 (x ^^^ 0x33006000#32) - s0_32 x = (if sg then -Z0_32 else Z0_32)) ↔
    ((s0_32 x).getLsbD 28 = sg ∧ (s0_32 x).getLsbD 27 = !sg ∧ (s0_32 x).getLsbD 26 = !sg ∧
     (s0_32 x).getLsbD 25 = sg ∧ (s0_32 x).getLsbD 18 = sg ∧ (s0_32 x).getLsbD 17 = !sg) := by
  have hQ : s0_32 0x33006000#32 = 0x1e060000#32 := by decide
  rw [s0_32_xor, hQ, bv32_xor_sub_exact_linear]
  constructor
  · rintro ⟨_, h⟩
    have h17 := h 17 (by omega); have h18 := h 18 (by omega)
    have h25 := h 25 (by omega); have h26 := h 26 (by omega)
    have h27 := h 27 (by omega); have h28 := h 28 (by omega)
    cases sg <;> exact ⟨by simpa [Z0_32] using h28, by simpa [Z0_32] using h27,
                        by simpa [Z0_32] using h26, by simpa [Z0_32] using h25,
                        by simpa [Z0_32] using h18, by simpa [Z0_32] using h17⟩
  · rintro ⟨h28, h27, h26, h25, h18, h17⟩
    refine ⟨by cases sg <;> decide, ?_⟩
    intro i hi
    have hconst : ∀ s0 : Bool, ∀ j : Fin 31,
        (0x1e060000#32 : BitVec 32).getLsbD j.val = false →
        ((0x1e060000#32 ^^^ (if s0 then -Z0_32 else Z0_32)).getLsbD (j.val + 1) =
         (if s0 then -Z0_32 else Z0_32).getLsbD j.val) := by
      decide
    have hcases : i = 17 ∨ i = 18 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
        (0x1e060000#32 : BitVec 32).getLsbD i = false := by
      have hf : ∀ j : Fin 31, j.val = 17 ∨ j.val = 18 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨
          (0x1e060000#32 : BitVec 32).getLsbD j.val = false := by decide
      exact hf ⟨i, hi⟩
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | hqf
    · simp only [show (0x1e060000#32 : BitVec 32).getLsbD 17 = true from rfl, ↓reduceIte]
      cases sg <;> rw [h17] <;> decide
    · simp only [show (0x1e060000#32 : BitVec 32).getLsbD 18 = true from rfl, ↓reduceIte]
      cases sg <;> rw [h18] <;> decide
    · simp only [show (0x1e060000#32 : BitVec 32).getLsbD 25 = true from rfl, ↓reduceIte]
      cases sg <;> rw [h25] <;> decide
    · simp only [show (0x1e060000#32 : BitVec 32).getLsbD 26 = true from rfl, ↓reduceIte]
      cases sg <;> rw [h26] <;> decide
    · simp only [show (0x1e060000#32 : BitVec 32).getLsbD 27 = true from rfl, ↓reduceIte]
      cases sg <;> rw [h27] <;> decide
    · simp only [show (0x1e060000#32 : BitVec 32).getLsbD 28 = true from rfl, ↓reduceIte]
      cases sg <;> rw [h28] <;> decide
    · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      exact hconst sg ⟨i, hi⟩ hqf

private theorem s0_bits_17_18_25_26_27_28 (x : BitVec 32) :
    ((s0_32 x).getLsbD 17 = (x.getLsbD 24 ^^ x.getLsbD 3 ^^ x.getLsbD 20)) ∧
    ((s0_32 x).getLsbD 18 = (x.getLsbD 25 ^^ x.getLsbD 4 ^^ x.getLsbD 21)) ∧
    ((s0_32 x).getLsbD 25 = (x.getLsbD 0  ^^ x.getLsbD 11 ^^ x.getLsbD 28)) ∧
    ((s0_32 x).getLsbD 26 = (x.getLsbD 1  ^^ x.getLsbD 12 ^^ x.getLsbD 29)) ∧
    ((s0_32 x).getLsbD 27 = (x.getLsbD 2  ^^ x.getLsbD 13 ^^ x.getLsbD 30)) ∧
    ((s0_32 x).getLsbD 28 = (x.getLsbD 3  ^^ x.getLsbD 14 ^^ x.getLsbD 31)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [s0_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rot_bit x 7 _ (by omega) (by omega),
        bv32_rot_bit x 18 _ (by omega) (by omega),
        BitVec.getLsbD_ushiftRight]

theorem sha256_dw9_s0_z0_2cube_exact_iff (x : BitVec 32) (b28 b24 b13 sg : Bool) :
    (s0_32 (x + dW9_of b28 b24 b13) - s0_32 x = (if sg then -Z0_32 else Z0_32)) ↔
    dw9_2cube_pred x b28 b24 b13 sg := by
  have hbits := s0_bits_17_18_25_26_27_28 x
  constructor
  · intro h
    let d := dW9_of b28 b24 b13
    let q := x ^^^ (x + d)
    have hq_low : ∀ i, i < 13 → q.getLsbD i = false := by
      intro i hi
      change (x ^^^ (x + d)).getLsbD i = false
      rw [BitVec.getLsbD_xor, bv32_add_getLsbD x d i (by omega), dw9_low13_zero b28 b24 b13 i hi,
          dw9_add_low13_carry_zero x b28 b24 b13 i (by omega)]
      cases x.getLsbD i <;> decide
    have hq_13 : q.getLsbD 13 = true := by
      change (x ^^^ (x + d)).getLsbD 13 = true
      rw [BitVec.getLsbD_xor, bv32_add_getLsbD x d 13 (by omega), dw9_bit13_true b28 b24 b13,
          dw9_add_low13_carry_zero x b28 b24 b13 13 (by omega)]
      cases x.getLsbD 13 <;> decide
    have hs0_low : ∀ i, i < 17 → (s0_32 q).getLsbD i = false := by
      have hsub : (s0_32 x ^^^ s0_32 q) - s0_32 x = (if sg then -Z0_32 else Z0_32) := by
        have hxy : x + d = x ^^^ q := xor_eq_iff_add_eq x (x + d) q rfl
        rw [← s0_32_xor, ← hxy]
        exact h
      have hc := (bv32_xor_sub_eq_iff_carry (s0_32 x) (s0_32 q) (if sg then -Z0_32 else Z0_32)).mp hsub
      have hc0 : ∀ i, i ≤ 17 → addCarry32 (s0_32 x) (if sg then -Z0_32 else Z0_32) i = false := by
        intro i hi
        induction i with
        | zero => rfl
        | succ m ihm =>
          have hprev := ihm (by omega)
          have htm : (if sg then -Z0_32 else Z0_32).getLsbD m = false := by
            rw [z0_bit_table sg m (by omega)]; simp [show m < 17 by omega]
          dsimp [addCarry32]; rw [hprev, htm]; cases (s0_32 x).getLsbD m <;> decide
      intro i hi
      have hci := hc i (by omega)
      rw [hc0 i (by omega)] at hci
      have hti : (if sg then -Z0_32 else Z0_32).getLsbD i = false := by
        rw [z0_bit_table sg i (by omega)]; simp [hi]
      rw [BitVec.getLsbD_xor, hti] at hci
      simpa only [Bool.xor_false] using hci.symm
    have hq_24 : q.getLsbD 23 = false → q.getLsbD 24 = true := by
      intro h23
      have hq23 : q.getLsbD 23 = (d.getLsbD 23 ^^ addCarry32 x d 23) := by
        change (x ^^^ (x + d)).getLsbD 23 = _
        rw [BitVec.getLsbD_xor, bv32_add_getLsbD x d 23 (by omega)]
        cases x.getLsbD 23 <;> cases d.getLsbD 23 <;> cases addCarry32 x d 23 <;> decide
      rw [hq23] at h23
      have hc23 : addCarry32 x d 23 = d.getLsbD 23 := bool_xor_eq_false h23
      have hc24 : addCarry32 x d 24 = d.getLsbD 23 := by
        rw [addCarry32_step _ _ 23, hc23]; cases x.getLsbD 23 <;> cases d.getLsbD 23 <;> decide
      have hq24 : q.getLsbD 24 = (d.getLsbD 24 ^^ addCarry32 x d 24) := by
        change (x ^^^ (x + d)).getLsbD 24 = _
        rw [BitVec.getLsbD_xor, bv32_add_getLsbD x d 24 (by omega)]
        cases x.getLsbD 24 <;> cases d.getLsbD 24 <;> cases addCarry32 x d 24 <;> decide
      rw [hq24, hc24]
      exact dw9_bits23_24_diff b28 b24 b13
    have hqc := q_cand_eq_of_s0_low17_zero q hq_low hq_13 hs0_low hq_24
    have hsub_q : (s0_32 x ^^^ s0_32 (q_cand (q.getLsbD 14) (q.getLsbD 15) (q.getLsbD 16))) - s0_32 x =
        (if sg then -Z0_32 else Z0_32) := by
      have hxy : x + d = x ^^^ q := xor_eq_iff_add_eq x (x + d) q rfl
      rw [← hqc, ← s0_32_xor, ← hxy]; exact h
    rcases q_cand_check_eliminates_six (s0_32 x) (q.getLsbD 14) (q.getLsbD 15) (q.getLsbD 16) sg hsub_q
      with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have hq0 : q = 0x11002000#32 := by rw [hqc, ha, hb, hc]; decide
      have hfix := (dw9_cube0_carry_iff x b28 b24 b13).mp hq0
      have hxy : x + d = x ^^^ 0x11002000#32 := xor_eq_iff_add_eq x (x + d) 0x11002000#32 hq0
      rw [hxy] at h
      have hs0 := (s0_cube0_eq_iff x sg).mp h
      rw [hbits.2.2.2.2.1, hbits.2.2.1, hbits.1, hfix.1, hfix.2.1, hfix.2.2] at hs0
      refine ⟨?_, ?_, ?_, Or.inl hfix⟩
      · have h0 := hs0.2.1; revert h0
        generalize x.getLsbD 0 = a; generalize x.getLsbD 11 = b
        cases b28 <;> cases sg <;> cases a <;> cases b <;> decide
      · have h0 := hs0.2.2; revert h0
        generalize x.getLsbD 3 = a; generalize x.getLsbD 20 = b
        cases b24 <;> cases sg <;> cases a <;> cases b <;> decide
      · have h0 := hs0.1; revert h0
        generalize x.getLsbD 2 = a; generalize x.getLsbD 30 = b
        cases b13 <;> cases sg <;> cases a <;> cases b <;> decide
    · have hq1 : q = 0x33006000#32 := by rw [hqc, ha, hb, hc]; decide
      have hfix := (dw9_cube1_carry_iff x b28 b24 b13).mp hq1
      have hxy : x + d = x ^^^ 0x33006000#32 := xor_eq_iff_add_eq x (x + d) 0x33006000#32 hq1
      rw [hxy] at h
      have hs0 := (s0_cube1_eq_iff x sg).mp h
      rw [hbits.2.2.2.2.2, hbits.2.2.2.2.1, hbits.2.2.2.1, hbits.2.2.1, hbits.2.1, hbits.1,
          hfix.1, hfix.2.1, hfix.2.2.1, hfix.2.2.2.1, hfix.2.2.2.2.1, hfix.2.2.2.2.2] at hs0
      have hp0 : (x.getLsbD 0 ^^ x.getLsbD 11) = (b28 ^^ sg) := by
        have h0 := hs0.2.2.2.1; revert h0
        generalize x.getLsbD 0 = a; generalize x.getLsbD 11 = b
        cases b28 <;> cases sg <;> cases a <;> cases b <;> decide
      have hp1 : (x.getLsbD 3 ^^ x.getLsbD 20) = ((!b24) ^^ sg) := by
        have h0 := hs0.2.2.2.2.2; revert h0
        generalize x.getLsbD 3 = a; generalize x.getLsbD 20 = b
        cases b24 <;> cases sg <;> cases a <;> cases b <;> decide
      have hp2 : (x.getLsbD 2 ^^ x.getLsbD 30) = ((!b13) ^^ sg) := by
        have h0 := hs0.2.1; revert h0
        generalize x.getLsbD 2 = a; generalize x.getLsbD 30 = b
        cases b13 <;> cases sg <;> cases a <;> cases b <;> decide
      have hp3 : (x.getLsbD 1 ^^ x.getLsbD 12) = (b28 ^^ sg) := by
        have h0 := hs0.2.2.1; revert h0
        generalize x.getLsbD 1 = a; generalize x.getLsbD 12 = b
        cases b28 <;> cases sg <;> cases a <;> cases b <;> decide
      have hp4 : (x.getLsbD 4 ^^ x.getLsbD 21) = ((!b24) ^^ sg) := by
        have h0 := hs0.2.2.2.2.1; revert h0
        generalize x.getLsbD 4 = a; generalize x.getLsbD 21 = b
        cases b24 <;> cases sg <;> cases a <;> cases b <;> decide
      have hp5 : (x.getLsbD 3 ^^ x.getLsbD 31) = ((!b13) ^^ sg) := by
        have h0 := hs0.1; revert h0
        generalize x.getLsbD 3 = a; generalize x.getLsbD 31 = b
        cases b13 <;> cases sg <;> cases a <;> cases b <;> decide
      exact ⟨hp0, hp1, hp2, Or.inr ⟨hfix.1, hfix.2.1, hfix.2.2.1, hfix.2.2.2.1, hfix.2.2.2.2.1, hfix.2.2.2.2.2, hp3, hp4, hp5⟩⟩
  · rintro ⟨hp0, hp1, hp2, hcube⟩
    rcases hcube with h0 | h1
    · have hq0 := (dw9_cube0_carry_iff x b28 b24 b13).mpr h0
      have hxy : x + dW9_of b28 b24 b13 = x ^^^ 0x11002000#32 := xor_eq_iff_add_eq _ _ _ hq0
      rw [hxy, s0_cube0_eq_iff, hbits.2.2.2.2.1, hbits.2.2.1, hbits.1, h0.1, h0.2.1, h0.2.2]
      refine ⟨?_, ?_, ?_⟩
      · revert hp2; generalize x.getLsbD 2 = a; generalize x.getLsbD 30 = b
        cases b13 <;> cases sg <;> cases a <;> cases b <;> decide
      · revert hp0; generalize x.getLsbD 0 = a; generalize x.getLsbD 11 = b
        cases b28 <;> cases sg <;> cases a <;> cases b <;> decide
      · revert hp1; generalize x.getLsbD 3 = a; generalize x.getLsbD 20 = b
        cases b24 <;> cases sg <;> cases a <;> cases b <;> decide
    · rcases h1 with ⟨h13, h14, h24, h25, h28, h29, hp3, hp4, hp5⟩
      have hq1 := (dw9_cube1_carry_iff x b28 b24 b13).mpr ⟨h13, h14, h24, h25, h28, h29⟩
      have hxy : x + dW9_of b28 b24 b13 = x ^^^ 0x33006000#32 := xor_eq_iff_add_eq _ _ _ hq1
      rw [hxy, s0_cube1_eq_iff, hbits.2.2.2.2.2, hbits.2.2.2.2.1, hbits.2.2.2.1, hbits.2.2.1, hbits.2.1, hbits.1,
          h13, h14, h24, h25, h28, h29]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · revert hp5; generalize x.getLsbD 3 = a; generalize x.getLsbD 31 = b
        cases b13 <;> cases sg <;> cases a <;> cases b <;> decide
      · revert hp2; generalize x.getLsbD 2 = a; generalize x.getLsbD 30 = b
        cases b13 <;> cases sg <;> cases a <;> cases b <;> decide
      · revert hp3; generalize x.getLsbD 1 = a; generalize x.getLsbD 12 = b
        cases b28 <;> cases sg <;> cases a <;> cases b <;> decide
      · revert hp0; generalize x.getLsbD 0 = a; generalize x.getLsbD 11 = b
        cases b28 <;> cases sg <;> cases a <;> cases b <;> decide
      · revert hp4; generalize x.getLsbD 4 = a; generalize x.getLsbD 21 = b
        cases b24 <;> cases sg <;> cases a <;> cases b <;> decide
      · revert hp1; generalize x.getLsbD 3 = a; generalize x.getLsbD 20 = b
        cases b24 <;> cases sg <;> cases a <;> cases b <;> decide

theorem sha256_dw9_s0_z0_cube0_sound (x : BitVec 32) (b28 b24 b13 sg : Bool)
    (hp0 : (x.getLsbD 0 ^^ x.getLsbD 11) = (b28 ^^ sg))
    (hp1 : (x.getLsbD 3 ^^ x.getLsbD 20) = ((!b24) ^^ sg))
    (hp2 : (x.getLsbD 2 ^^ x.getLsbD 30) = ((!b13) ^^ sg))
    (hx13 : x.getLsbD 13 = !b13) (hx24 : x.getLsbD 24 = !b24) (hx28 : x.getLsbD 28 = !b28) :
    s0_32 (x + dW9_of b28 b24 b13) - s0_32 x = (if sg then -Z0_32 else Z0_32) :=
  (sha256_dw9_s0_z0_2cube_exact_iff x b28 b24 b13 sg).mpr ⟨hp0, hp1, hp2, Or.inl ⟨hx13, hx24, hx28⟩⟩

theorem sha256_dw9_s0_z0_cube1_sound (x : BitVec 32) (b28 b24 b13 sg : Bool)
    (hp0 : (x.getLsbD 0 ^^ x.getLsbD 11) = (b28 ^^ sg))
    (hp1 : (x.getLsbD 3 ^^ x.getLsbD 20) = ((!b24) ^^ sg))
    (hp2 : (x.getLsbD 2 ^^ x.getLsbD 30) = ((!b13) ^^ sg))
    (hx13 : x.getLsbD 13 = b13) (hx14 : x.getLsbD 14 = !b13)
    (hx24 : x.getLsbD 24 = b24) (hx25 : x.getLsbD 25 = !b24)
    (hx28 : x.getLsbD 28 = b28) (hx29 : x.getLsbD 29 = !b28)
    (hp3 : (x.getLsbD 1 ^^ x.getLsbD 12) = (b28 ^^ sg))
    (hp4 : (x.getLsbD 4 ^^ x.getLsbD 21) = ((!b24) ^^ sg))
    (hp5 : (x.getLsbD 3 ^^ x.getLsbD 31) = ((!b13) ^^ sg)) :
    s0_32 (x + dW9_of b28 b24 b13) - s0_32 x = (if sg then -Z0_32 else Z0_32) :=
  (sha256_dw9_s0_z0_2cube_exact_iff x b28 b24 b13 sg).mpr
    ⟨hp0, hp1, hp2, Or.inr ⟨hx13, hx14, hx24, hx25, hx28, hx29, hp3, hp4, hp5⟩⟩

-- ============================================================================
-- THEOREM 3: Exact 17-Dim Single-Cube Collapse of Joint W[16] (`0x0f002000`, `0x0bfbc668`)
-- ============================================================================

def w16_15eq_pred (x : BitVec 32) : Prop :=
  (x.getLsbD 0 = false) ∧ (x.getLsbD 3 = true) ∧
  ((x.getLsbD 3 ^^ x.getLsbD 5) = false) ∧
  ((x.getLsbD 0 ^^ x.getLsbD 11) = false) ∧
  (x.getLsbD 13 = false) ∧
  ((x.getLsbD 3 ^^ x.getLsbD 13 ^^ x.getLsbD 15) = false) ∧
  ((x.getLsbD 17 ^^ x.getLsbD 19) = false) ∧
  ((x.getLsbD 3 ^^ x.getLsbD 20) = false) ∧
  ((x.getLsbD 2 ^^ x.getLsbD 13 ^^ x.getLsbD 21) = false) ∧
  ((x.getLsbD 13 ^^ x.getLsbD 20 ^^ x.getLsbD 22) = true) ∧
  (x.getLsbD 24 = true) ∧
  ((x.getLsbD 17 ^^ x.getLsbD 24 ^^ x.getLsbD 26) = true) ∧
  (x.getLsbD 28 = false) ∧
  ((x.getLsbD 2 ^^ x.getLsbD 13 ^^ x.getLsbD 30) = true) ∧
  ((x.getLsbD 1 ^^ x.getLsbD 24 ^^ x.getLsbD 31) = false)

private theorem s1_cube0_0bfbc668_iff (x : BitVec 32) :
    (s1_32 (x ^^^ 0x11002000#32) - s1_32 x = -(0x0bfbc668#32)) ↔
    ((s1_32 x).getLsbD 3  = true ∧ (s1_32 x).getLsbD 5  = false ∧ (s1_32 x).getLsbD 7  = true ∧
     (s1_32 x).getLsbD 9  = false ∧ (s1_32 x).getLsbD 11 = true ∧ (s1_32 x).getLsbD 14 = false ∧
     (s1_32 x).getLsbD 18 = false ∧ (s1_32 x).getLsbD 26 = false ∧ (s1_32 x).getLsbD 28 = true) := by
  have hQ : s1_32 0x11002000#32 = 0x14044aa8#32 := by decide
  have hT : -(0x0bfbc668#32) = 0xf4043998#32 := by decide
  rw [s1_32_xor, hQ, hT, bv32_xor_sub_exact_linear]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨by simpa using h 3 (by omega), by simpa using h 5 (by omega), by simpa using h 7 (by omega),
           by simpa using h 9 (by omega), by simpa using h 11 (by omega), by simpa using h 14 (by omega),
           by simpa using h 18 (by omega), by simpa using h 26 (by omega), by simpa using h 28 (by omega)⟩
  · rintro ⟨h3, h5, h7, h9, h11, h14, h18, h26, h28⟩
    refine ⟨rfl, ?_⟩
    intro i hi
    have hconst : ∀ j : Fin 31,
        (0x14044aa8#32 : BitVec 32).getLsbD j.val = false →
        ((0x14044aa8#32 ^^^ 0xf4043998#32 : BitVec 32).getLsbD (j.val + 1) =
         (0xf4043998#32 : BitVec 32).getLsbD j.val) := by decide
    have hcases : i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9 ∨ i = 11 ∨ i = 14 ∨ i = 18 ∨ i = 26 ∨ i = 28 ∨
        (0x14044aa8#32 : BitVec 32).getLsbD i = false := by
      have hf : ∀ j : Fin 31, j.val = 3 ∨ j.val = 5 ∨ j.val = 7 ∨ j.val = 9 ∨ j.val = 11 ∨
          j.val = 14 ∨ j.val = 18 ∨ j.val = 26 ∨ j.val = 28 ∨
          (0x14044aa8#32 : BitVec 32).getLsbD j.val = false := by decide
      exact hf ⟨i, hi⟩
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hqf
    · simpa using h3
    · simpa using h5
    · simpa using h7
    · simpa using h9
    · simpa using h11
    · simpa using h14
    · simpa using h18
    · simpa using h26
    · simpa using h28
    · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      exact hconst ⟨i, hi⟩ hqf

private theorem s1_bits_for_cube0 (x : BitVec 32) :
    ((s1_32 x).getLsbD 3  = (x.getLsbD 20 ^^ x.getLsbD 22 ^^ x.getLsbD 13)) ∧
    ((s1_32 x).getLsbD 5  = (x.getLsbD 22 ^^ x.getLsbD 24 ^^ x.getLsbD 15)) ∧
    ((s1_32 x).getLsbD 7  = (x.getLsbD 24 ^^ x.getLsbD 26 ^^ x.getLsbD 17)) ∧
    ((s1_32 x).getLsbD 9  = (x.getLsbD 26 ^^ x.getLsbD 28 ^^ x.getLsbD 19)) ∧
    ((s1_32 x).getLsbD 11 = (x.getLsbD 28 ^^ x.getLsbD 30 ^^ x.getLsbD 21)) ∧
    ((s1_32 x).getLsbD 14 = (x.getLsbD 31 ^^ x.getLsbD 1  ^^ x.getLsbD 24)) ∧
    ((s1_32 x).getLsbD 18 = (x.getLsbD 3  ^^ x.getLsbD 5  ^^ x.getLsbD 28)) ∧
    ((s1_32 x).getLsbD 26 = (x.getLsbD 11 ^^ x.getLsbD 13)) ∧
    ((s1_32 x).getLsbD 28 = (x.getLsbD 13 ^^ x.getLsbD 15)) := by
  have hge26 : x.getLsbD (10 + 26) = false := bv32_getLsbD_ge x (10 + 26) (by omega)
  have hge28 : x.getLsbD (10 + 28) = false := bv32_getLsbD_ge x (10 + 28) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [s1_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rot_bit x 17 _ (by omega) (by omega),
        bv32_rot_bit x 19 _ (by omega) (by omega),
        BitVec.getLsbD_ushiftRight]
    try (first | rw [hge26, Bool.xor_false] | rw [hge28, Bool.xor_false])

private theorem s1_bits_for_cube1_contra (x : BitVec 32) :
    ((s1_32 x).getLsbD 3  = (x.getLsbD 20 ^^ x.getLsbD 22 ^^ x.getLsbD 13)) ∧
    ((s1_32 x).getLsbD 5  = (x.getLsbD 22 ^^ x.getLsbD 24 ^^ x.getLsbD 15)) ∧
    ((s1_32 x).getLsbD 14 = (x.getLsbD 31 ^^ x.getLsbD 1  ^^ x.getLsbD 24)) ∧
    ((s1_32 x).getLsbD 27 = (x.getLsbD 12 ^^ x.getLsbD 14)) ∧
    ((s1_32 x).getLsbD 28 = (x.getLsbD 13 ^^ x.getLsbD 15)) := by
  have hge27 : x.getLsbD (10 + 27) = false := bv32_getLsbD_ge x (10 + 27) (by omega)
  have hge28 : x.getLsbD (10 + 28) = false := bv32_getLsbD_ge x (10 + 28) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [s1_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rot_bit x 17 _ (by omega) (by omega),
        bv32_rot_bit x 19 _ (by omega) (by omega),
        BitVec.getLsbD_ushiftRight]
    try (first | rw [hge27, Bool.xor_false] | rw [hge28, Bool.xor_false])

/-- **Theorem 3 (Exact 17-Dim Single-Cube Collapse of Joint W[16]):**
    For `dW9 = 0x0f002000` and `dW11 = 0x0bfbc668`, the joint condition
    `ds0(W[16] + dW9) = -Z0 ∧ ds1(W[16] + dW9) = -dW11` collapses **without loss of any solution**
    to a SINGLE 17-dimensional GF(2) affine subspace (`w16_15eq_pred`, 15 linear XOR equations). -/
theorem sha256_w16_joint_0f_0bfbc668_exact_15eq_iff (x : BitVec 32) :
    (s0_32 (x + 0x0f002000#32) - s0_32 x = -Z0_32 ∧
     s1_32 (x + 0x0f002000#32) - s1_32 x = -(0x0bfbc668#32)) ↔
    w16_15eq_pred x := by
  have hdW9 : dW9_of true false true = 0x0f002000#32 := rfl
  have hs1c := s1_bits_for_cube0 x
  constructor
  · rintro ⟨hs0, hs1⟩
    rw [← hdW9, show -Z0_32 = (if true then -Z0_32 else Z0_32) from rfl,
        sha256_dw9_s0_z0_2cube_exact_iff] at hs0
    rcases hs0 with ⟨hp0, hp1, hp2, hcube⟩
    rcases hcube with ⟨hx13, hx24, hx28⟩ | ⟨hx13, hx14, hx24, hx25, hx28, hx29, hp3, hp4, hp5⟩
    · have hq0 := (dw9_cube0_carry_iff x true false true).mpr ⟨hx13, hx24, hx28⟩
      have hxy : x + 0x0f002000#32 = x ^^^ 0x11002000#32 := xor_eq_iff_add_eq _ _ _ hq0
      rw [hxy, s1_cube0_0bfbc668_iff] at hs1
      rcases hs1 with ⟨hs3, hs5, hs7, hs9, hs11, hs14, hs18, hs26, hs28⟩
      rw [hs1c.1] at hs3; rw [hs1c.2.1] at hs5; rw [hs1c.2.2.1] at hs7
      rw [hs1c.2.2.2.1] at hs9; rw [hs1c.2.2.2.2.1] at hs11; rw [hs1c.2.2.2.2.2.1] at hs14
      rw [hs1c.2.2.2.2.2.2.1] at hs18; rw [hs1c.2.2.2.2.2.2.2.1] at hs26; rw [hs1c.2.2.2.2.2.2.2.2] at hs28
      have e11 : x.getLsbD 11 = false := by
        revert hs26; rw [hx13]; generalize x.getLsbD 11 = a; cases a <;> decide
      have e0 : x.getLsbD 0 = false := by
        revert hp0; rw [e11]; generalize x.getLsbD 0 = a; cases a <;> decide
      have e15 : x.getLsbD 15 = true := by
        revert hs28; rw [hx13]; generalize x.getLsbD 15 = a; cases a <;> decide
      have e22 : x.getLsbD 22 = false := by
        revert hs5; rw [hx24, e15]; generalize x.getLsbD 22 = a; cases a <;> decide
      have e20 : x.getLsbD 20 = true := by
        revert hs3; rw [e22, hx13]; generalize x.getLsbD 20 = a; cases a <;> decide
      have e3 : x.getLsbD 3 = true := by
        revert hp1; rw [e20]; generalize x.getLsbD 3 = a; cases a <;> decide
      have e5 : x.getLsbD 5 = true := by
        revert hs18; rw [e3, hx28]; generalize x.getLsbD 5 = a; cases a <;> decide
      have e26 : x.getLsbD 26 = x.getLsbD 17 := by
        revert hs7; rw [hx24]; generalize x.getLsbD 26 = a; generalize x.getLsbD 17 = b
        cases a <;> cases b <;> decide
      have e19 : x.getLsbD 19 = x.getLsbD 17 := by
        revert hs9; rw [hx28, e26]; generalize x.getLsbD 17 = a; generalize x.getLsbD 19 = b
        cases a <;> cases b <;> decide
      have e30 : x.getLsbD 30 = !x.getLsbD 2 := by
        revert hp2; generalize x.getLsbD 2 = a; generalize x.getLsbD 30 = b
        cases a <;> cases b <;> decide
      have e21 : x.getLsbD 21 = x.getLsbD 2 := by
        revert hs11; rw [hx28, e30]; generalize x.getLsbD 2 = a; generalize x.getLsbD 21 = b
        cases a <;> cases b <;> decide
      refine ⟨e0, e3, ?_, ?_, hx13, ?_, ?_, ?_, ?_, ?_, hx24, ?_, hx28, ?_, ?_⟩
      · simp only [e3, e5]; rfl
      · simp only [e0, e11]; rfl
      · simp only [e3, hx13, e15]; rfl
      · rw [e19]; cases x.getLsbD 17 <;> rfl
      · simp only [e3, e20]; rfl
      · rw [hx13, e21]; cases x.getLsbD 2 <;> rfl
      · simp only [hx13, e20, e22]; rfl
      · rw [hx24, e26]; cases x.getLsbD 17 <;> rfl
      · rw [hx13, e30]; cases x.getLsbD 2 <;> rfl
      · revert hs14; rw [hx24]; generalize x.getLsbD 1 = a; generalize x.getLsbD 31 = b
        cases a <;> cases b <;> decide
    · -- Cube 1 (`q = 0x33006000#32`) is empty by 8-line GF(2) parity cancellation!
      have hq1 := (dw9_cube1_carry_iff x true false true).mpr ⟨hx13, hx14, hx24, hx25, hx28, hx29⟩
      have hxy : x + 0x0f002000#32 = x ^^^ 0x33006000#32 := xor_eq_iff_add_eq _ _ _ hq1
      have hQ1 : s1_32 0x33006000#32 = 0x3c0cdff8#32 := by decide
      have hT1 : -(0x0bfbc668#32) = 0xf4043998#32 := by decide
      rw [hxy, s1_32_xor, hQ1, hT1, bv32_xor_sub_exact_linear] at hs1
      have hs1c1 := s1_bits_for_cube1_contra x
      have e3  := hs1.2 3  (by omega); simp only [show (0x3c0cdff8#32 : BitVec 32).getLsbD 3 = true from rfl, ↓reduceIte, hs1c1.1] at e3
      have e5  := hs1.2 5  (by omega); simp only [show (0x3c0cdff8#32 : BitVec 32).getLsbD 5 = true from rfl, ↓reduceIte, hs1c1.2.1] at e5
      have e14 := hs1.2 14 (by omega); simp only [show (0x3c0cdff8#32 : BitVec 32).getLsbD 14 = true from rfl, ↓reduceIte, hs1c1.2.2.1] at e14
      have e27 := hs1.2 27 (by omega); simp only [show (0x3c0cdff8#32 : BitVec 32).getLsbD 27 = true from rfl, ↓reduceIte, hs1c1.2.2.2.1] at e27
      have e28 := hs1.2 28 (by omega); simp only [show (0x3c0cdff8#32 : BitVec 32).getLsbD 28 = true from rfl, ↓reduceIte, hs1c1.2.2.2.2] at e28
      rw [hx13] at e3 e28; rw [hx14] at e27; rw [hx24] at e5 e14
      have hb15 : x.getLsbD 15 = true := by revert e28; generalize x.getLsbD 15 = a; cases a <;> decide
      have hb22 : x.getLsbD 22 = false := by revert e5; rw [hb15]; generalize x.getLsbD 22 = a; cases a <;> decide
      have hb20 : x.getLsbD 20 = true := by revert e3; rw [hb22]; generalize x.getLsbD 20 = a; cases a <;> decide
      have hb3 : x.getLsbD 3 = true := by revert hp1; rw [hb20]; generalize x.getLsbD 3 = a; cases a <;> decide
      have hb31 : x.getLsbD 31 = false := by revert hp5; rw [hb3]; generalize x.getLsbD 31 = a; cases a <;> decide
      have hb12 : x.getLsbD 12 = false := by revert e27; generalize x.getLsbD 12 = a; cases a <;> decide
      have hb1 : x.getLsbD 1 = false := by revert hp3; rw [hb12]; generalize x.getLsbD 1 = a; cases a <;> decide
      rw [hb31, hb1] at e14
      exact absurd e14 (by decide)
  · rintro ⟨e0, e3, e35, e011, e13, e31315, e1719, e320, e21321, e132022, e24, e172426, e28, e21330, e12431⟩
    have e11 : x.getLsbD 11 = false := by
      revert e011; rw [e0]; generalize x.getLsbD 11 = a; cases a <;> decide
    have e5  : x.getLsbD 5  = true := by
      revert e35; rw [e3]; generalize x.getLsbD 5 = a; cases a <;> decide
    have e15 : x.getLsbD 15 = true := by
      revert e31315; rw [e3, e13]; generalize x.getLsbD 15 = a; cases a <;> decide
    have e19 : x.getLsbD 19 = x.getLsbD 17 := by
      revert e1719; generalize x.getLsbD 17 = a; generalize x.getLsbD 19 = b
      cases a <;> cases b <;> decide
    have e20 : x.getLsbD 20 = true := by
      revert e320; rw [e3]; generalize x.getLsbD 20 = a; cases a <;> decide
    have e21 : x.getLsbD 21 = x.getLsbD 2 := by
      revert e21321; rw [e13]; generalize x.getLsbD 2 = a; generalize x.getLsbD 21 = b
      cases a <;> cases b <;> decide
    have e22 : x.getLsbD 22 = false := by
      revert e132022; rw [e13, e20]; generalize x.getLsbD 22 = a; cases a <;> decide
    have e26 : x.getLsbD 26 = x.getLsbD 17 := by
      revert e172426; rw [e24]; generalize x.getLsbD 17 = a; generalize x.getLsbD 26 = b
      cases a <;> cases b <;> decide
    have e30 : x.getLsbD 30 = !x.getLsbD 2 := by
      revert e21330; rw [e13]; generalize x.getLsbD 2 = a; generalize x.getLsbD 30 = b
      cases a <;> cases b <;> decide
    have e31 : x.getLsbD 31 = !x.getLsbD 1 := by
      revert e12431; rw [e24]; generalize x.getLsbD 1 = a; generalize x.getLsbD 31 = b
      cases a <;> cases b <;> decide
    have hs0 : s0_32 (x + 0x0f002000#32) - s0_32 x = -Z0_32 := by
      rw [← hdW9]
      exact sha256_dw9_s0_z0_cube0_sound x true false true true
        (by simp only [e0, e11]; rfl)
        (by simp only [e3, e20]; rfl)
        (by rw [e30]; cases x.getLsbD 2 <;> rfl)
        e13 e24 e28
    have hq0 := (dw9_cube0_carry_iff x true false true).mpr ⟨e13, e24, e28⟩
    have hxy : x + 0x0f002000#32 = x ^^^ 0x11002000#32 := xor_eq_iff_add_eq _ _ _ hq0
    have hs1 : s1_32 (x + 0x0f002000#32) - s1_32 x = -(0x0bfbc668#32) := by
      rw [hxy, s1_cube0_0bfbc668_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs1c.1, e20, e22, e13]; rfl
      · rw [hs1c.2.1, e22, e24, e15]; rfl
      · rw [hs1c.2.2.1, e24, e26]; cases x.getLsbD 17 <;> rfl
      · rw [hs1c.2.2.2.1, e26, e28, e19]; cases x.getLsbD 17 <;> rfl
      · rw [hs1c.2.2.2.2.1, e28, e30, e21]; cases x.getLsbD 2 <;> rfl
      · rw [hs1c.2.2.2.2.2.1, e31, e24]; cases x.getLsbD 1 <;> rfl
      · rw [hs1c.2.2.2.2.2.2.1, e3, e5, e28]; rfl
      · rw [hs1c.2.2.2.2.2.2.2.1, e11, e13]; rfl
      · rw [hs1c.2.2.2.2.2.2.2.2, e13, e15]; rfl
    exact ⟨hs0, hs1⟩

-- ============================================================================
-- THEOREM 4: Step-8..9 `dA[8] = dE[8] = H32` Closed-Form Propagation
-- ============================================================================

private theorem bv32_add_H32_eq_xor (x : BitVec 32) : x + H32 = x ^^^ H32 := by
  have h0 : (x &&& H32) = 0#32 ∨ (x &&& H32) = H32 := by
    by_cases h31 : x.getLsbD 31
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, H32]
      by_cases hi31 : i = 31
      · subst hi31; simp [h31]
      · have hH : (0x80000000#32 : BitVec 32).getLsbD i = false := by
          have := bv32_one_shl_getLsbD 31 i hi
          have h1 : (0x80000000#32 : BitVec 32) = 1#32 <<< 31 := rfl
          rw [h1, this]; simp [hi31]
        simp [hH]
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, H32]
      by_cases hi31 : i = 31
      · subst hi31; have hf31 : x.getLsbD 31 = false := Bool.eq_false_iff.mpr h31
        simp only [hf31, Bool.false_and]
      · have hH : (0x80000000#32 : BitVec 32).getLsbD i = false := by
          have := bv32_one_shl_getLsbD 31 i hi
          have h1 : (0x80000000#32 : BitVec 32) = 1#32 <<< 31 := rfl
          rw [h1, this]; simp [hi31]
        simp [hH]
  rcases h0 with h | h
  · exact (bitvec_add_xor_disjoint x H32 h).symm
  · have hsum : (x ^^^ H32) + H32 = x := by
      have hdisj : (x ^^^ H32) &&& H32 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hx := congrArg (fun v => v.getLsbD i) h
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hx ⊢
        revert hx; generalize H32.getLsbD i = a; generalize x.getLsbD i = b
        cases a <;> cases b <;> decide
      rw [← bitvec_add_xor_disjoint _ _ hdisj]
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases H32.getLsbD i <;> decide
    have hh : H32 + H32 = 0#32 := rfl
    calc x + H32 = ((x ^^^ H32) + H32) + H32 := by rw [hsum]
      _ = (x ^^^ H32) + (H32 + H32) := by ac_rfl
      _ = x ^^^ H32 := by rw [hh, BitVec.add_zero]

private theorem ch32_xor_H32_sub (x y z : BitVec 32) :
    ch32 (x ^^^ H32) y z - ch32 x y z = if y.getLsbD 31 = z.getLsbD 31 then 0#32 else H32 := by
  have hflip : ch32 (x ^^^ H32) y z =
      ch32 x y z ^^^ (if y.getLsbD 31 = z.getLsbD 31 then 0#32 else H32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h31 : i = 31
    · subst h31
      have hH : H32.getLsbD 31 = true := rfl
      by_cases hyz : y.getLsbD 31 = z.getLsbD 31
      · simp only [hyz, ↓reduceIte, BitVec.getLsbD_zero, Bool.xor_false, hH]
        cases x.getLsbD 31 <;> cases y.getLsbD 31 <;> cases z.getLsbD 31 <;> decide
      · simp only [hyz, ↓reduceIte, hH]
        cases hx : x.getLsbD 31 <;> cases hy : y.getLsbD 31 <;> cases hz : z.getLsbD 31 <;>
        · revert hyz; simp only [hy, hz]; decide
    · have hH : H32.getLsbD i = false := by
        have h1 : H32 = 1#32 <<< 31 := rfl
        rw [h1, bv32_one_shl_getLsbD 31 i hi]; simp [h31]
      by_cases hyz : y.getLsbD 31 = z.getLsbD 31 <;>
        simp only [hyz, ↓reduceIte, BitVec.getLsbD_zero, hH, Bool.xor_false]
  rw [hflip]
  by_cases hyz : y.getLsbD 31 = z.getLsbD 31
  · simp only [hyz, ↓reduceIte, BitVec.xor_zero, BitVec.sub_self]
  · simp only [hyz, ↓reduceIte]
    have h1 : H32 = 1#32 <<< 31 := rfl
    rw [h1, bv32_xor_single_bit_sub (ch32 x y z) 31 (by omega)]
    cases (ch32 x y z).getLsbD 31 <;> decide

private theorem maj32_xor_H32_sub (x y z : BitVec 32) :
    maj32 (x ^^^ H32) y z - maj32 x y z = if y.getLsbD 31 = z.getLsbD 31 then 0#32 else H32 := by
  have hflip : maj32 (x ^^^ H32) y z =
      maj32 x y z ^^^ (if y.getLsbD 31 = z.getLsbD 31 then 0#32 else H32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h31 : i = 31
    · subst h31
      have hH : H32.getLsbD 31 = true := rfl
      by_cases hyz : y.getLsbD 31 = z.getLsbD 31
      · simp only [hyz, ↓reduceIte, BitVec.getLsbD_zero, Bool.xor_false, hH]
        cases x.getLsbD 31 <;> cases y.getLsbD 31 <;> cases z.getLsbD 31 <;> decide
      · simp only [hyz, ↓reduceIte, hH]
        cases hx : x.getLsbD 31 <;> cases hy : y.getLsbD 31 <;> cases hz : z.getLsbD 31 <;>
        · revert hyz; simp only [hy, hz]; decide
    · have hH : H32.getLsbD i = false := by
        have h1 : H32 = 1#32 <<< 31 := rfl
        rw [h1, bv32_one_shl_getLsbD 31 i hi]; simp [h31]
      by_cases hyz : y.getLsbD 31 = z.getLsbD 31 <;>
        simp only [hyz, ↓reduceIte, BitVec.getLsbD_zero, hH, Bool.xor_false]
  rw [hflip]
  by_cases hyz : y.getLsbD 31 = z.getLsbD 31
  · simp only [hyz, ↓reduceIte, BitVec.xor_zero, BitVec.sub_self]
  · simp only [hyz, ↓reduceIte]
    have h1 : H32 = 1#32 <<< 31 := rfl
    rw [h1, bv32_xor_single_bit_sub (maj32 x y z) 31 (by omega)]
    cases (maj32 x y z).getLsbD 31 <;> decide

/-- **Theorem 4 (Exact Step-8..9 `dA[8] = dE[8] = H32` Closed-Form Propagation):**
    From common `S_8` state `(A4..A7, E4..E7)` and `W8' = W8 ^^^ H32`, `W9' = W9 + dW9`:
    1) Step 8 unconditionally yields `B8 = A8 ^^^ H32`, `F8 = E8 ^^^ H32`, `B8 - A8 = H32`, `F8 - E8 = H32`;
    2) Step 9 `(F9 - E9, (B9 - A9) - (F9 - E9))` collapses unconditionally to exact closed-form
       3-bit `S1(E8)[25,20,6]` + 1-bit `Ch(E7[31]=E6[31])` + `dW9` and
       3-bit `S0(A8)[29,18,9]` + 1-bit `Maj(A7[31]=A6[31])`! -/
theorem sha256_step8_step9_h_closed_form_propagation
    (A4 A5 A6 A7 E4 E5 E6 E7 K8 K9 W8 W9 dW9 : BitVec 32) :
    let W8' := W8 ^^^ H32
    let W9' := W9 + dW9
    let T1_8  := E4 + S1_32 E7 + ch32 E7 E6 E5 + K8 + W8
    let T1_8' := E4 + S1_32 E7 + ch32 E7 E6 E5 + K8 + W8'
    let T2_8  := S0_32 A7 + maj32 A7 A6 A5
    let A8 := T1_8  + T2_8
    let B8 := T1_8' + T2_8
    let E8 := A4 + T1_8
    let F8 := A4 + T1_8'
    let T1_9  := E5 + S1_32 E8 + ch32 E8 E7 E6 + K9 + W9
    let T1_9' := E5 + S1_32 F8 + ch32 F8 E7 E6 + K9 + W9'
    let T2_9  := S0_32 A8 + maj32 A8 A7 A6
    let T2_9' := S0_32 B8 + maj32 B8 A7 A6
    let A9 := T1_9  + T2_9
    let B9 := T1_9' + T2_9'
    let E9 := A5 + T1_9
    let F9 := A5 + T1_9'
    (B8 = A8 ^^^ H32 ∧ F8 = E8 ^^^ H32 ∧ B8 - A8 = H32 ∧ F8 - E8 = H32) ∧
    (F9 - E9 =
      (if (S1_32 E8).getLsbD 25 then -(1#32 <<< 25) else (1#32 <<< 25)) +
      (if (S1_32 E8).getLsbD 20 then -(1#32 <<< 20) else (1#32 <<< 20)) +
      (if (S1_32 E8).getLsbD 6  then -(1#32 <<< 6)  else (1#32 <<< 6)) +
      (if E7.getLsbD 31 = E6.getLsbD 31 then 0#32 else H32) + dW9) ∧
    ((B9 - A9) - (F9 - E9) =
      (if (S0_32 A8).getLsbD 29 then -(1#32 <<< 29) else (1#32 <<< 29)) +
      (if (S0_32 A8).getLsbD 18 then -(1#32 <<< 18) else (1#32 <<< 18)) +
      (if (S0_32 A8).getLsbD 9  then -(1#32 <<< 9)  else (1#32 <<< 9)) +
      (if A7.getLsbD 31 = A6.getLsbD 31 then 0#32 else H32)) := by
  intro W8' W9' T1_8 T1_8' T2_8 A8 B8 E8 F8 T1_9 T1_9' T2_9 T2_9' A9 B9 E9 F9
  have hW8' : W8' = W8 + H32 := (bv32_add_H32_eq_xor W8).symm
  have hT1_8' : T1_8' = T1_8 + H32 := by
    dsimp [T1_8', T1_8]; rw [hW8']; ac_rfl
  have hB8_add : B8 = A8 + H32 := by dsimp [B8, A8]; rw [hT1_8']; ac_rfl
  have hF8_add : F8 = E8 + H32 := by dsimp [F8, E8]; rw [hT1_8']; ac_rfl
  have hB8_xor : B8 = A8 ^^^ H32 := by rw [hB8_add, bv32_add_H32_eq_xor]
  have hF8_xor : F8 = E8 ^^^ H32 := by rw [hF8_add, bv32_add_H32_eq_xor]
  have hB8_sub : B8 - A8 = H32 := by
    rw [hB8_add, BitVec.sub_eq_add_neg]
    have hr : A8 + H32 + -A8 = H32 + (A8 + -A8) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]
  have hF8_sub : F8 - E8 = H32 := by
    rw [hF8_add, BitVec.sub_eq_add_neg]
    have hr : E8 + H32 + -E8 = H32 + (E8 + -E8) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]
  have hdE9 : F9 - E9 = (S1_32 F8 - S1_32 E8) + (ch32 F8 E7 E6 - ch32 E8 E7 E6) + dW9 := by
    dsimp [F9, E9, T1_9', T1_9, W9']
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    have hr : A5 + (E5 + S1_32 F8 + ch32 F8 E7 E6 + K9 + (W9 + dW9)) +
              (-A5 + (-E5 + -S1_32 E8 + -ch32 E8 E7 E6 + -K9 + -W9)) =
              (S1_32 F8 + -S1_32 E8) + (ch32 F8 E7 E6 + -ch32 E8 E7 E6) + dW9 +
              ((A5 + -A5) + (E5 + -E5) + (K9 + -K9) + (W9 + -W9)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self]
    simp
  have hdA9 : (B9 - A9) - (F9 - E9) = (S0_32 B8 - S0_32 A8) + (maj32 B8 A7 A6 - maj32 A8 A7 A6) := by
    dsimp [B9, A9, F9, E9, T2_9', T2_9]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have hr : (T1_9' + (S0_32 B8 + maj32 B8 A7 A6)) + (-T1_9 + (-S0_32 A8 + -maj32 A8 A7 A6)) +
              (-A5 + -T1_9' + (A5 + T1_9)) =
              (S0_32 B8 + -S0_32 A8) + (maj32 B8 A7 A6 + -maj32 A8 A7 A6) +
              ((T1_9' + -T1_9') + (T1_9 + -T1_9) + (A5 + -A5)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self]
    simp
  have hS1 : S1_32 F8 - S1_32 E8 =
      (if (S1_32 E8).getLsbD 25 then -(1#32 <<< 25) else (1#32 <<< 25)) +
      (if (S1_32 E8).getLsbD 20 then -(1#32 <<< 20) else (1#32 <<< 20)) +
      (if (S1_32 E8).getLsbD 6  then -(1#32 <<< 6)  else (1#32 <<< 6)) := by
    rw [hF8_xor, S1_xor_H32]
    exact bv32_xor_three_bits_sub (S1_32 E8) 25 20 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hS0 : S0_32 B8 - S0_32 A8 =
      (if (S0_32 A8).getLsbD 29 then -(1#32 <<< 29) else (1#32 <<< 29)) +
      (if (S0_32 A8).getLsbD 18 then -(1#32 <<< 18) else (1#32 <<< 18)) +
      (if (S0_32 A8).getLsbD 9  then -(1#32 <<< 9)  else (1#32 <<< 9)) := by
    rw [hB8_xor, S0_xor_H32]
    exact bv32_xor_three_bits_sub (S0_32 A8) 29 18 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨hB8_xor, hF8_xor, hB8_sub, hF8_sub⟩, ?_, ?_⟩
  · rw [hdE9, hS1, hF8_xor, ch32_xor_H32_sub]
  · rw [hdA9, hS0, hB8_xor, maj32_xor_H32_sub]

-- ============================================================================
-- THEOREM 5: Kernel-Verified Optimal 39-Round Schedule + `dA[11..13]=(0,0,7)` Witness
-- ============================================================================

private def expandStep (w2 w7 w15 w16 : BitVec 32) : BitVec 32 :=
  s1_32 w2 + w7 + s0_32 w15 + w16

private def expandAux : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, acc => acc
  | n + 1, acc =>
    match acc with
    | _ :: w2 :: _ :: _ :: _ :: _ :: w7 :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: w15 :: w16 :: _ =>
      expandAux n (expandStep w2 w7 w15 w16 :: acc)
    | _ => acc

def expand39 (w0_15 : List (BitVec 32)) : List (BitVec 32) :=
  (expandAux 23 w0_15.reverse).reverse

/-- **Theorem 5 (Constructive 39-Round Optimal Schedule + `dA[11]=dA[12]=0, dA[13]=7` Witness):**
    Kernel-verified 39-round SHA-256 message schedule pair `(W, W')` realizing the
    `fibre_oracle`-optimal triple `(dW9 = 0x0f002000, dW11 = 0x0bfbc668, dW12 = 0x00203000, T = 0xc0018341)`
    with exact collision on `W[0..7], W[13..15], W[18..23], W[25], W[27..38]` and
    `dW[16] = dW[9], dW[17] = H, dW[24] = Z0, dW[26] = H`, jointly with the
    kernel-verified `dA[11] = 0, dA[12] = 0, dA[13] = 7` spine on `K_31-NAF5` (`D = 0x00f7b7ff`). -/
theorem sha256_k31_naf5_optimal_39r_schedule_and_da13_7_witness :
    let W0_15 : List (BitVec 32) :=
      [0xa41da3b2#32, 0xd9b4ec5a#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0x448b88da#32, 0x8963dfb8#32, 0x843fd63d#32, 0xc67d7224#32,
       0x530d337a#32, 0x00000000#32, 0x00000000#32, 0xdea773c8#32]
    let Wp0_15 : List (BitVec 32) :=
      [0xa41da3b2#32, 0xd9b4ec5a#32, 0x00000000#32, 0x00000000#32,
       0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
       0xc48b88da#32, 0x9863ffb8#32, 0x043fd63d#32, 0xd279388c#32,
       0x532d637a#32, 0x00000000#32, 0x00000000#32, 0xdea773c8#32]
    let W  := expand39 W0_15
    let Wp := expand39 Wp0_15
    let dW := List.zipWith (fun a b => b - a) W Wp
    (W.length = 39 ∧ Wp.length = 39) ∧
    (dW[8]!  = H32 ∧ dW[9]!  = 0x0f002000#32 ∧ dW[10]! = H32 ∧
     dW[11]! = 0x0bfbc668#32 ∧ dW[12]! = 0x00203000#32 ∧
     dW[16]! = 0x0f002000#32 ∧ dW[17]! = H32 ∧
     dW[24]! = Z0_32 ∧ dW[26]! = H32) ∧
    ((dW.take 8).all (· == 0#32) = true) ∧
    (((dW.drop 13).take 3).all (· == 0#32) = true) ∧
    (((dW.drop 18).take 6).all (· == 0#32) = true) ∧
    (dW[25]! = 0#32) ∧
    ((dW.drop 27).all (· == 0#32) = true) ∧
    -- Simultaneously verified dA[11]=0, dA[12]=0, dA[13]=7 spine on K_31-NAF5:
    (let dE17 := 0x00f7b7ff#32
     let dE16 := 0xffffe200#32
     let dA15 := 0xfff00040#32 + 0x1ffc0200#32
     let dE15 := 0xfff00040#32 - dA15 - dE16
     let A17 := 0xdbbf705c#32; let A16 := 0xbede1568#32; let B16 := A16 ^^^ Z0_32
     let A15 := 0x740aa63b#32; let B15 := A15 + dA15
     let A14 := 0x91670066#32; let B14 := A14 + (H32 + maj32 A17 B16 B15 - maj32 A17 A16 A15)
     let A13 := 0x70858b9d#32; let dA13 := dE17 + (S0_32 B16 - S0_32 A16) + (maj32 B16 B15 B14 - maj32 A16 A15 A14)
     let B13 := A13 + dA13
     let A12 := 0x98e6ef95#32; let dA12 := (dE16 - (0#32 - Z0_32)) + (S0_32 B15 - S0_32 A15) + (maj32 B15 B14 B13 - maj32 A15 A14 A13)
     let B12 := A12 + dA12
     let dA11 := (dE15 - dA15) + (S0_32 B14 - S0_32 A14) + (maj32 B14 B13 B12 - maj32 A14 A13 A12)
     dA13 = 7#32 ∧ dA12 = 0#32 ∧ dA11 = 0#32) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

#print axioms sha256_wh_s0_exact_3xor_law
#print axioms sha256_wh_s1_exact_3xor_law
#print axioms sha256_dw9_s0_z0_2cube_exact_iff
#print axioms sha256_dw9_s0_z0_cube0_sound
#print axioms sha256_dw9_s0_z0_cube1_sound
#print axioms sha256_w16_joint_0f_0bfbc668_exact_15eq_iff
#print axioms sha256_step8_step9_h_closed_form_propagation
#print axioms sha256_k31_naf5_optimal_39r_schedule_and_da13_7_witness

end Wild6AffineScheduleElim
