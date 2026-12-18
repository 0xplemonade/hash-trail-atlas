/-
Pure-kernel Lean 4 formalization of Wild SHA-256 R=39 Mission #1:
  1. Exact GF(2) Bijectivity of `s0_32` and `s1_32` (`inv_s0_32`, `inv_s1_32`, injectivity).
  2. Complete Exact 12-Dimensional Kernel Characterization of `comm32 = [s0_32, s1_32]` on `BitVec 32`:
     - Exact GF(2) isomorphism `BitVec 12 ≃ ker([s0, s1])` (`rank = 20`, `dim ker = 12`, `|ker| = 4096`).
     - Exact Low-10-Bit Impossibility Theorem (`comm32 x = 0 → x &&& 0x000003FF = 0`):
       no element of `ker([s0, s1])` of ANY Hamming weight contains bit `6` or any bit `< 10`!
     - Exact Complete Weight-1 (`4`), Weight-2 (`14`), Weight-3 (`38`), Weight-4 (`82`) Enumeration &
       NAF-1 Uniqueness (`±2^28..±2^31` are the ONLY NAF=1 kernel vectors; all other kernel vectors
       have `hw(s0 x) + hw(s1 x) >= 10`!).
     - Exact Shift-Rotation Commutator Decomposition (`[S3, S10] = 0`, `[R_a, R_b] = 0`).
  3. Exact Nonlinear Modular Schedule Rigidity & `W[18]` / `W[25]` Perturbation Theorems:
     - Tail zeros `{4..7, 13..15}` + `{22, 29, 30, 32..37}` unconditionally force
       `dW[18] = dW[19] = dW[20] = dW[21] = dW[27] = dW[28] = 0` on exact `BitVec 32`!
     - Step-38 collision (`st_38' = st_38`) + `dW[35..38] = 0` backward-forces `st_34' = st_34` (and `dW[34] = 0` if `st_33' = st_33`).
     - Exact `W[18]`-perturbation Step-18 absorption (`F14 - E14` shift by `-δ`) + 4-point cascade (`t = 20, 25, 33, 34`),
       and exact `W[25] = ±H` Step-25 `Ch` absorption + `t = 27, 32` schedule equations.
  4. Exact `K_31-NAF5` `Y0..Y3` Borrow-Fiber Identity (`D19 = +2^6 - 2^20`) & Concrete Verified `b = 6`
     Carry-Bridge Witness (`dW[18] = 0`, `W12 = 0x87f33c2d`, `W16 = 0x1e964229`).

Zero external dependencies, 0 `sorry`, 0 `bv_decide`, 0 `native_decide`.
-/
namespace Sha256R39Wild1

-- ============================================================================
-- Helper BitVec & GF(2) linear-extension infrastructure (pure kernel)
-- ============================================================================

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : -x + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_sub_eq_of_add {w : Nat} (a b c : BitVec w) (h : b - a = c) : b = a + c := by
  rw [← h, BitVec.sub_eq_add_neg]
  have hr : a + (b + -a) = b + (a + -a) := by ac_rfl
  rw [hr, bv_add_neg_self, BitVec.add_zero]

private theorem eq_of_sub_zero {w : Nat} (a b : BitVec w) (h : b - a = 0#w) : b = a := by
  have := bv_sub_eq_of_add a b 0#w h
  simpa [BitVec.add_zero] using this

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

private theorem bv32_xor_two_bits_sub (x : BitVec 32) (a b : Nat)
    (ha : a < 32) (hb : b < 32) (hab : a ≠ b) :
    (x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b))) - x =
      (if x.getLsbD a then -(1#32 <<< a) else (1#32 <<< a)) +
      (if x.getLsbD b then -(1#32 <<< b) else (1#32 <<< b)) := by
  let x1 := x ^^^ (1#32 <<< a)
  let x2 := x1 ^^^ (1#32 <<< b)
  have hx2 : x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b)) = x2 := by dsimp [x2, x1]; ac_rfl
  rw [hx2]
  have htel : x2 - x = (x1 - x) + (x2 - x1) := by
    simp only [BitVec.sub_eq_add_neg]
    have hr : (x1 + -x) + (x2 + -x1) = x2 + -x + (x1 + -x1) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]
  rw [htel, bv32_xor_single_bit_sub x a ha, bv32_xor_single_bit_sub x1 b hb]
  have hget1b : x1.getLsbD b = x.getLsbD b := by
    simp [x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a b hb, hab.symm]
  rw [hget1b]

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
  have hx3 : x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b) ^^^ (1#32 <<< c)) = x3 := by dsimp [x3, x2, x1]; ac_rfl
  rw [hx3]
  have htel : x3 - x = (x1 - x) + (x2 - x1) + (x3 - x2) := by
    simp only [BitVec.sub_eq_add_neg]
    have hr : (x1 + -x) + (x2 + -x1) + (x3 + -x2) = x3 + -x + ((x1 + -x1) + (x2 + -x2)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero]
  rw [htel, bv32_xor_single_bit_sub x a ha, bv32_xor_single_bit_sub x1 b hb, bv32_xor_single_bit_sub x2 c hc]
  have h1b : x1.getLsbD b = x.getLsbD b := by
    simp [x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a b hb, hab.symm]
  have h2c : x2.getLsbD c = x.getLsbD c := by
    simp [x2, x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a c hc, bv32_one_shl_getLsbD b c hc, hac.symm, hbc.symm]
  rw [h1b, h2c]

private theorem bv32_xor_four_bits_sub (x : BitVec 32) (a b c d : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32) (hd : d < 32)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b) ^^^ (1#32 <<< c) ^^^ (1#32 <<< d))) - x =
      (if x.getLsbD a then -(1#32 <<< a) else (1#32 <<< a)) +
      (if x.getLsbD b then -(1#32 <<< b) else (1#32 <<< b)) +
      (if x.getLsbD c then -(1#32 <<< c) else (1#32 <<< c)) +
      (if x.getLsbD d then -(1#32 <<< d) else (1#32 <<< d)) := by
  let x1 := x ^^^ (1#32 <<< a)
  let x2 := x1 ^^^ (1#32 <<< b)
  let x3 := x2 ^^^ (1#32 <<< c)
  let x4 := x3 ^^^ (1#32 <<< d)
  have hx4 : x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b) ^^^ (1#32 <<< c) ^^^ (1#32 <<< d)) = x4 := by
    dsimp [x4, x3, x2, x1]; ac_rfl
  rw [hx4]
  have htel : x4 - x = (x1 - x) + (x2 - x1) + (x3 - x2) + (x4 - x3) := by
    simp only [BitVec.sub_eq_add_neg]
    have hr : (x1 + -x) + (x2 + -x1) + (x3 + -x2) + (x4 + -x3) =
              x4 + -x + ((x1 + -x1) + (x2 + -x2) + (x3 + -x3)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  rw [htel, bv32_xor_single_bit_sub x a ha, bv32_xor_single_bit_sub x1 b hb,
      bv32_xor_single_bit_sub x2 c hc, bv32_xor_single_bit_sub x3 d hd]
  have h1b : x1.getLsbD b = x.getLsbD b := by
    simp [x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a b hb, hab.symm]
  have h2c : x2.getLsbD c = x.getLsbD c := by
    simp [x2, x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a c hc, bv32_one_shl_getLsbD b c hc, hac.symm, hbc.symm]
  have h3d : x3.getLsbD d = x.getLsbD d := by
    simp [x3, x2, x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a d hd, bv32_one_shl_getLsbD b d hd,
          bv32_one_shl_getLsbD c d hd, had.symm, hbd.symm, hcd.symm]
  rw [h1b, h2c, h3d]

private theorem bv_one_shl_getLsbD {w : Nat} (k i : Nat) (hi : i < w) :
    (1#w <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

private def recon {w : Nat} (x : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | n + 1 => recon x n ^^^ (if x.getLsbD n then (1#w <<< n) else 0#w)

private theorem recon_getLsbD {w : Nat} (x : BitVec w) :
    ∀ n i : Nat, i < w → (recon x n).getLsbD i = (if i < n then x.getLsbD i else false) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    simp [recon]
  | succ n ih =>
    intro i hi
    simp only [recon, BitVec.getLsbD_xor, ih i hi]
    by_cases hlt : i < n
    · have hne : i ≠ n := by omega
      have hlt' : i < n + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
      cases hxn : x.getLsbD n
      · simp
      · simp [bv_one_shl_getLsbD n i hi, hne]
    · by_cases heq : i = n
      · subst heq
        have h1 : ¬(i < i) := by omega
        have h2 : i < i + 1 := by omega
        simp only [h1, h2, ↓reduceIte, Bool.false_xor]
        cases hxi : x.getLsbD i
        · simp
        · simp [bv_one_shl_getLsbD i i hi]
      · have h1 : ¬(i < n + 1) := by omega
        simp only [hlt, h1, ↓reduceIte, Bool.false_xor]
        cases hxn : x.getLsbD n
        · simp
        · simp [bv_one_shl_getLsbD n i hi, heq]

private theorem recon_eq {w : Nat} (x : BitVec w) : recon x w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [recon_getLsbD x w i hi]
  simp [hi]

private theorem bv_linear_ext {w w' : Nat} (L1 L2 : BitVec w → BitVec w')
    (h1_0 : L1 0#w = 0#w') (h1_xor : ∀ a b, L1 (a ^^^ b) = L1 a ^^^ L1 b)
    (h2_0 : L2 0#w = 0#w') (h2_xor : ∀ a b, L2 (a ^^^ b) = L2 a ^^^ L2 b)
    (hbasis : ∀ i : Fin w, L1 (1#w <<< i.val) = L2 (1#w <<< i.val)) :
    ∀ x : BitVec w, L1 x = L2 x := by
  intro x
  have hrec : ∀ n, n ≤ w → L1 (recon x n) = L2 (recon x n) := by
    intro n hn
    induction n with
    | zero => simp [recon, h1_0, h2_0]
    | succ n ih =>
      simp only [recon, h1_xor, h2_xor, ih (by omega)]
      cases x.getLsbD n
      · simp [h1_0, h2_0]
      · simp [hbasis ⟨n, by omega⟩]
  rw [← recon_eq x]
  exact hrec w (Nat.le_refl w)

private theorem bv_rot_xor {w : Nat} (x y : BitVec w) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv_shr_xor {w : Nat} (x y : BitVec w) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem bv_shl_xor {w : Nat} (x y : BitVec w) (n : Nat) :
    (x ^^^ y) <<< n = (x <<< n) ^^^ (y <<< n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h : i < n <;> simp [h]

private theorem bv_and_xor {w : Nat} (x y m : BitVec w) :
    (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl

private def matMulLoop {w w' : Nat} (cols : Fin w → BitVec w') (x : BitVec w) : Nat → BitVec w'
  | 0 => 0#w'
  | n + 1 =>
    matMulLoop cols x n ^^^
      (if h : n < w then (if x.getLsbD n then cols ⟨n, h⟩ else 0#w') else 0#w')

def matMul {w w' : Nat} (cols : Fin w → BitVec w') (x : BitVec w) : BitVec w' :=
  matMulLoop cols x w

private theorem matMul_zero {w w' : Nat} (cols : Fin w → BitVec w') :
    matMul cols 0#w = 0#w' := by
  have h : ∀ n, matMulLoop cols 0#w n = 0#w' := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [matMulLoop, ih, BitVec.getLsbD_zero, Bool.false_eq_true, ↓reduceIte]
      split <;> simp
  exact h w

private theorem matMul_xor {w w' : Nat} (cols : Fin w → BitVec w') (a b : BitVec w) :
    matMul cols (a ^^^ b) = matMul cols a ^^^ matMul cols b := by
  have hcancel : ∀ c u : BitVec w', c ^^^ (c ^^^ u) = u := by
    intro c u; rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have h : ∀ n, matMulLoop cols (a ^^^ b) n = matMulLoop cols a n ^^^ matMulLoop cols b n := by
    intro n; induction n with
    | zero => simp [matMulLoop]
    | succ n ih =>
      simp only [matMulLoop, ih]
      by_cases hn : n < w
      · simp only [hn, ↓reduceDIte, BitVec.getLsbD_xor]
        cases a.getLsbD n <;> cases b.getLsbD n
        · simp [BitVec.xor_zero]
        · simp [BitVec.xor_zero]; ac_rfl
        · simp [BitVec.xor_zero]; ac_rfl
        · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
          rw [BitVec.xor_zero]
          have h2 : (matMulLoop cols a n ^^^ cols ⟨n, hn⟩) ^^^ (matMulLoop cols b n ^^^ cols ⟨n, hn⟩) =
                    cols ⟨n, hn⟩ ^^^ (cols ⟨n, hn⟩ ^^^ (matMulLoop cols a n ^^^ matMulLoop cols b n)) := by ac_rfl
          rw [h2, hcancel]
      · simp [hn]
  exact h w

-- ============================================================================
-- SHA-256 primitives & GF(2) linearity
-- ============================================================================

def s0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def comm32 (x : BitVec 32) : BitVec 32 :=
  s0_32 (s1_32 x) ^^^ s1_32 (s0_32 x)

def S0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def popcnt32 (x : BitVec 32) : Nat :=
  (List.range 32).countP (fun i => x.getLsbD i)

theorem s0_32_zero : s0_32 0#32 = 0#32 := by decide
theorem s1_32_zero : s1_32 0#32 = 0#32 := by decide
theorem comm32_zero : comm32 0#32 = 0#32 := by decide

theorem s0_32_xor (x y : BitVec 32) : s0_32 (x ^^^ y) = s0_32 x ^^^ s0_32 y := by
  simp only [s0_32, bv_rot_xor, bv_shr_xor]; ac_rfl

theorem s1_32_xor (x y : BitVec 32) : s1_32 (x ^^^ y) = s1_32 x ^^^ s1_32 y := by
  simp only [s1_32, bv_rot_xor, bv_shr_xor]; ac_rfl

theorem comm32_xor (x y : BitVec 32) : comm32 (x ^^^ y) = comm32 x ^^^ comm32 y := by
  simp only [comm32, s0_32_xor, s1_32_xor]; ac_rfl

-- ============================================================================
-- THEOREM 1: Exact GF(2) Bijectivity / Injectivity of s0_32 and s1_32
-- ============================================================================

private def invS0Cols (i : Fin 32) : BitVec 32 :=
  match i.val with
  | 0  => 0x185744e9#32 | 1  => 0x30ae89d2#32 | 2  => 0x615d13a4#32 | 3  => 0xdaed63a1#32
  | 4  => 0x9cd03a8e#32 | 5  => 0x08fdcc39#32 | 6  => 0x11fb9872#32 | 7  => 0x23f730e4#32
  | 8  => 0x5fb92521#32 | 9  => 0xbf724a42#32 | 10 => 0x57ee6948#32 | 11 => 0xafdcd290#32
  | 12 => 0x76b358ec#32 | 13 => 0xf531f531#32 | 14 => 0xc36917ae#32 | 15 => 0xb78f9679#32
  | 16 => 0x4615d13e#32 | 17 => 0x947ce695#32 | 18 => 0x19a4740f#32 | 19 => 0x2b1facf7#32
  | 20 => 0x4e681d07#32 | 21 => 0x84877ee7#32 | 22 => 0x385344eb#32 | 23 => 0x70a689d6#32
  | 24 => 0xf91a5745#32 | 25 => 0xc36917af#32 | 26 => 0xb78f967b#32 | 27 => 0x4615d13a#32
  | 28 => 0x8c2ba274#32 | 29 => 0x290afdcd#32 | 30 => 0x4a42bf73#32 | 31 => 0x94857ee6#32
  | _  => 0#32

private def invS1Cols (i : Fin 32) : BitVec 32 :=
  match i.val with
  | 0  => 0x2ccfffed#32 | 1  => 0x75500037#32 | 2  => 0xeaa0006e#32 | 3  => 0x589d5570#32
  | 4  => 0xb13aaae0#32 | 5  => 0xc367ff81#32 | 6  => 0x27dd5543#32 | 7  => 0x4fbaaa86#32
  | 8  => 0xb3baaae1#32 | 9  => 0xc667ff83#32 | 10 => 0x2ddd5547#32 | 11 => 0x5bbaaa8e#32
  | 12 => 0x9bbaaaf1#32 | 13 => 0x9667ffa3#32 | 14 => 0x8ddd5507#32 | 15 => 0x9667ffa2#32
  | 16 => 0x8ddd5505#32 | 17 => 0x9667ffa6#32 | 18 => 0x8ddd550d#32 | 19 => 0x9667ffb6#32
  | 20 => 0x8ddd552d#32 | 21 => 0x9667fff6#32 | 22 => 0x8ddd55ad#32 | 23 => 0x9667fef6#32
  | 24 => 0x8ddd57ad#32 | 25 => 0xbaa8051b#32 | 26 => 0xf88d5f9a#32 | 27 => 0x50081575#32
  | 28 => 0xa0102aea#32 | 29 => 0xe132ff95#32 | 30 => 0x6377556b#32 | 31 => 0xc6eeaad6#32
  | _  => 0#32

def inv_s0_32 (x : BitVec 32) : BitVec 32 := matMul invS0Cols x
def inv_s1_32 (x : BitVec 32) : BitVec 32 := matMul invS1Cols x

theorem sha256_s0_left_inv : ∀ x : BitVec 32, inv_s0_32 (s0_32 x) = x := by
  apply bv_linear_ext (fun x => inv_s0_32 (s0_32 x)) id
  · simp [inv_s0_32, s0_32_zero, matMul_zero]
  · intro a b; simp [inv_s0_32, s0_32_xor, matMul_xor]
  · rfl
  · intro a b; rfl
  · decide

theorem sha256_s0_right_inv : ∀ x : BitVec 32, s0_32 (inv_s0_32 x) = x := by
  apply bv_linear_ext (fun x => s0_32 (inv_s0_32 x)) id
  · simp [inv_s0_32, matMul_zero, s0_32_zero]
  · intro a b; simp [inv_s0_32, matMul_xor, s0_32_xor]
  · rfl
  · intro a b; rfl
  · decide

theorem sha256_s1_left_inv : ∀ x : BitVec 32, inv_s1_32 (s1_32 x) = x := by
  apply bv_linear_ext (fun x => inv_s1_32 (s1_32 x)) id
  · simp [inv_s1_32, s1_32_zero, matMul_zero]
  · intro a b; simp [inv_s1_32, s1_32_xor, matMul_xor]
  · rfl
  · intro a b; rfl
  · decide

theorem sha256_s1_right_inv : ∀ x : BitVec 32, s1_32 (inv_s1_32 x) = x := by
  apply bv_linear_ext (fun x => s1_32 (inv_s1_32 x)) id
  · simp [inv_s1_32, matMul_zero, s1_32_zero]
  · intro a b; simp [inv_s1_32, matMul_xor, s1_32_xor]
  · rfl
  · intro a b; rfl
  · decide

theorem sha256_s0_injective {x y : BitVec 32} (h : s0_32 x = s0_32 y) : x = y := by
  have h1 := congrArg inv_s0_32 h
  simpa [sha256_s0_left_inv] using h1

theorem sha256_s1_injective {x y : BitVec 32} (h : s1_32 x = s1_32 y) : x = y := by
  have h1 := congrArg inv_s1_32 h
  simpa [sha256_s1_left_inv] using h1

-- ============================================================================
-- THEOREM 2: Exact 12-Dimensional Kernel ker([s0, s1]) & Low-10 Impossibility
-- ============================================================================

def kerCommBasis : Fin 12 → BitVec 32
  | ⟨0, _⟩  => 0x00024000#32  -- bits {14, 17}
  | ⟨1, _⟩  => 0x00210400#32  -- bits {10, 16, 21}
  | ⟨2, _⟩  => 0x00400800#32  -- bits {11, 22}
  | ⟨3, _⟩  => 0x00801000#32  -- bits {12, 23}
  | ⟨4, _⟩  => 0x01002000#32  -- bits {13, 24}
  | ⟨5, _⟩  => 0x02004000#32  -- bits {14, 25}
  | ⟨6, _⟩  => 0x04008000#32  -- bits {15, 26}
  | ⟨7, _⟩  => 0x08010000#32  -- bits {16, 27}
  | ⟨8, _⟩  => 0x10000000#32  -- bit  {28}
  | ⟨9, _⟩  => 0x20000000#32  -- bit  {29}
  | ⟨10, _⟩ => 0x40000000#32  -- bit  {30}
  | ⟨11, _⟩ => 0x80000000#32  -- bit  {31}

def liftKer12 (c : BitVec 12) : BitVec 32 := matMul kerCommBasis c

private theorem liftKer12_eq_bits (c : BitVec 12) :
    liftKer12 c =
      (if c.getLsbD 0  then 0x00024000#32 else 0#32) ^^^
      (if c.getLsbD 1  then 0x00210400#32 else 0#32) ^^^
      (if c.getLsbD 2  then 0x00400800#32 else 0#32) ^^^
      (if c.getLsbD 3  then 0x00801000#32 else 0#32) ^^^
      (if c.getLsbD 4  then 0x01002000#32 else 0#32) ^^^
      (if c.getLsbD 5  then 0x02004000#32 else 0#32) ^^^
      (if c.getLsbD 6  then 0x04008000#32 else 0#32) ^^^
      (if c.getLsbD 7  then 0x08010000#32 else 0#32) ^^^
      (if c.getLsbD 8  then 0x10000000#32 else 0#32) ^^^
      (if c.getLsbD 9  then 0x20000000#32 else 0#32) ^^^
      (if c.getLsbD 10 then 0x40000000#32 else 0#32) ^^^
      (if c.getLsbD 11 then 0x80000000#32 else 0#32) := by
  simp [liftKer12, matMul, matMulLoop, kerCommBasis]

-- Projection onto the 12 free coordinates {17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31}:
private def projKerCols : Fin 32 → BitVec 12
  | ⟨17, _⟩ => 0x001#12
  | ⟨21, _⟩ => 0x002#12
  | ⟨22, _⟩ => 0x004#12
  | ⟨23, _⟩ => 0x008#12
  | ⟨24, _⟩ => 0x010#12
  | ⟨25, _⟩ => 0x020#12
  | ⟨26, _⟩ => 0x040#12
  | ⟨27, _⟩ => 0x080#12
  | ⟨28, _⟩ => 0x100#12
  | ⟨29, _⟩ => 0x200#12
  | ⟨30, _⟩ => 0x400#12
  | ⟨31, _⟩ => 0x800#12
  | _       => 0x000#12

def projKer12 (x : BitVec 32) : BitVec 12 := matMul projKerCols x

-- Explicit bitwise 20-pivot left-inverse of comm32 on {0..16, 18, 19, 20}:
def invIm20 (y : BitVec 32) : BitVec 32 :=
  ((y &&& 0x00003f80#32) >>> 4) ^^^ ((y &&& 0xfe000000#32) >>> 15) ^^^
  ((y &&& 0x00000070#32) >>> 4) ^^^ ((y &&& 0x00000030#32) <<< 2) ^^^
  ((y &&& 0x00000030#32) <<< 4) ^^^ ((y &&& 0x00000040#32) <<< 2) ^^^
  ((y &&& 0x01c00000#32) >>> 4) ^^^ ((y &&& 0x00400000#32) >>> 7) ^^^
  ((y &&& 0x01000000#32) >>> 9) ^^^ ((y &&& 0x00800000#32) >>> 9) ^^^
  ((y &&& 0x00800000#32) >>> 7)

private theorem invIm20_zero : invIm20 0#32 = 0#32 := by decide

private theorem invIm20_xor (a b : BitVec 32) : invIm20 (a ^^^ b) = invIm20 a ^^^ invIm20 b := by
  simp only [invIm20, bv_and_xor, bv_shr_xor, bv_shl_xor]; ac_rfl

theorem liftKer12_proj_left_inv : ∀ c : BitVec 12, projKer12 (liftKer12 c) = c := by
  apply bv_linear_ext (fun c => projKer12 (liftKer12 c)) id
  · simp [liftKer12, projKer12, matMul_zero]
  · intro a b; simp [liftKer12, projKer12, matMul_xor]
  · rfl
  · intro a b; rfl
  · decide

theorem liftKer12_injective {c1 c2 : BitVec 12} (h : liftKer12 c1 = liftKer12 c2) : c1 = c2 := by
  have h1 := congrArg projKer12 h
  simpa [liftKer12_proj_left_inv] using h1

private theorem comm32_lift_proj_zero : ∀ x : BitVec 32, comm32 (liftKer12 (projKer12 x)) = 0#32 := by
  apply bv_linear_ext (fun x => comm32 (liftKer12 (projKer12 x))) (fun _ => 0#32)
  · simp [projKer12, liftKer12, matMul_zero, comm32_zero]
  · intro a b; simp [projKer12, liftKer12, matMul_xor, comm32_xor]
  · rfl
  · intro _ _; decide
  · decide

theorem comm32_liftKer12_zero (c : BitVec 12) : comm32 (liftKer12 c) = 0#32 := by
  have h := comm32_lift_proj_zero (liftKer12 c)
  simpa [liftKer12_proj_left_inv] using h

private theorem invIm20_comm_residual :
    ∀ x : BitVec 32, invIm20 (comm32 x) = x ^^^ liftKer12 (projKer12 x) := by
  apply bv_linear_ext (fun x => invIm20 (comm32 x)) (fun x => x ^^^ liftKer12 (projKer12 x))
  · simp [comm32_zero, invIm20_zero]
  · intro a b; simp [comm32_xor, invIm20_xor]
  · simp [projKer12, liftKer12, matMul_zero]
  · intro a b; simp [projKer12, liftKer12, matMul_xor]; ac_rfl
  · decide

theorem sha256_comm_kernel_exact_basis_12 (x : BitVec 32) :
    comm32 x = 0#32 ↔ ∃ c : BitVec 12, x = liftKer12 c := by
  constructor
  · intro hx
    refine ⟨projKer12 x, ?_⟩
    have hr := invIm20_comm_residual x
    rw [hx, invIm20_zero] at hr
    have hxor := congrArg (fun u => u ^^^ liftKer12 (projKer12 x)) hr
    have hr2 : (x ^^^ liftKer12 (projKer12 x)) ^^^ liftKer12 (projKer12 x) = x := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [BitVec.zero_xor, hr2] at hxor
    exact hxor.symm
  · rintro ⟨c, rfl⟩
    exact comm32_liftKer12_zero c

theorem sha256_comm_kernel_eq_lift_proj {x : BitVec 32} (hx : comm32 x = 0#32) :
    x = liftKer12 (projKer12 x) := by
  have hr := invIm20_comm_residual x
  rw [hx, invIm20_zero] at hr
  have hxor := congrArg (fun u => u ^^^ liftKer12 (projKer12 x)) hr
  have hr2 : (x ^^^ liftKer12 (projKer12 x)) ^^^ liftKer12 (projKer12 x) = x := by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [BitVec.zero_xor, hr2] at hxor
  exact hxor.symm

-- Exact Low-10-Bit Impossibility: NO element of ker([s0, s1]) has ANY bit < 10!
private theorem lift_proj_low10_zero :
    ∀ x : BitVec 32, liftKer12 (projKer12 x) &&& 0x000003FF#32 = 0#32 := by
  apply bv_linear_ext (fun x => liftKer12 (projKer12 x) &&& 0x000003FF#32) (fun _ => 0#32)
  · simp [projKer12, liftKer12, matMul_zero]
  · intro a b; simp [projKer12, liftKer12, matMul_xor, bv_and_xor]
  · rfl
  · intro _ _; decide
  · decide

theorem sha256_comm_kernel_low10_impossible (x : BitVec 32) (hx : comm32 x = 0#32) :
    x &&& 0x000003FF#32 = 0#32 := by
  rw [sha256_comm_kernel_eq_lift_proj hx]
  exact lift_proj_low10_zero x

theorem sha256_comm_kernel_no_bit_lt_10 (x : BitVec 32) (hx : comm32 x = 0#32)
    (b : Nat) (hb : b < 10) : x.getLsbD b = false := by
  have hand := sha256_comm_kernel_low10_impossible x hx
  have hbit := congrArg (fun v => v.getLsbD b) hand
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
  have hm : (0x000003FF#32 : BitVec 32).getLsbD b = true := by
    have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hm, Bool.and_true] at hbit
  exact hbit

-- Fast exact byte-split popcount & incremental depth-12 binary tree for ker([s0, s1]):
private def bytePopTable : Nat → Nat
  | n => (n &&& 1) + ((n >>> 1) &&& 1) + ((n >>> 2) &&& 1) + ((n >>> 3) &&& 1) +
         ((n >>> 4) &&& 1) + ((n >>> 5) &&& 1) + ((n >>> 6) &&& 1) + ((n >>> 7) &&& 1)

private def fastPopcnt32 (x : BitVec 32) : Nat :=
  let n := x.toNat
  bytePopTable (n &&& 0xff) + bytePopTable ((n >>> 8) &&& 0xff) +
  bytePopTable ((n >>> 16) &&& 0xff) + bytePopTable ((n >>> 24) &&& 0xff)

private def treeAll (f : Nat → Bool) : Nat → Nat → Bool
  | 0, k => f k
  | d + 1, k => treeAll f d k && treeAll f d (k + (1 <<< d))

private theorem treeAll_spec (f : Nat → Bool) :
    ∀ d base, treeAll f d base = true → ∀ j, j < (1 <<< d) → f (base + j) = true := by
  intro d
  induction d with
  | zero =>
    intro base h j hj
    have hj0 : j = 0 := by omega
    subst hj0; simpa [treeAll] using h
  | succ d ih =>
    intro base h j hj
    simp only [treeAll, Bool.and_eq_true] at h
    have _hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    by_cases hlt : j < (1 <<< d)
    · exact ih base h.1 j hlt
    · have hj2 : j - (1 <<< d) < (1 <<< d) := by omega
      have heq : base + j = (base + (1 <<< d)) + (j - (1 <<< d)) := by omega
      rw [heq]
      exact ih (base + (1 <<< d)) h.2 (j - (1 <<< d)) hj2

private theorem bytePopTable_tree :
    treeAll (fun k =>
      bytePopTable k == (List.range 8).countP (fun i => (BitVec.ofNat 8 k).getLsbD i)) 8 0 = true := by decide

private theorem bytePopTable_eq (b : BitVec 8) :
    bytePopTable b.toNat = (List.range 8).countP (fun i => b.getLsbD i) := by
  have hall := treeAll_spec _ 8 0 bytePopTable_tree b.toNat (by simpa using b.isLt)
  simp only [Nat.zero_add, beq_iff_eq] at hall
  have hof : BitVec.ofNat 8 b.toNat = b := by apply BitVec.eq_of_toNat_eq; simp
  rw [hof] at hall
  exact hall

private theorem fastPopcnt32_eq_popcnt32 (x : BitVec 32) :
    fastPopcnt32 x = popcnt32 x := by
  let b0 : BitVec 8 := x.extractLsb' 0 8
  let b1 : BitVec 8 := x.extractLsb' 8 8
  let b2 : BitVec 8 := x.extractLsb' 16 8
  let b3 : BitVec 8 := x.extractLsb' 24 8
  have hff : (0xff : Nat) = 2 ^ 8 - 1 := rfl
  have hb0 : b0.toNat = x.toNat &&& 0xff := by
    dsimp [b0]; rw [hff, Nat.and_two_pow_sub_one_eq_mod]
  have hb1 : b1.toNat = (x.toNat >>> 8) &&& 0xff := by
    dsimp [b1]; rw [hff, Nat.and_two_pow_sub_one_eq_mod]
  have hb2 : b2.toNat = (x.toNat >>> 16) &&& 0xff := by
    dsimp [b2]; rw [hff, Nat.and_two_pow_sub_one_eq_mod]
  have hb3 : b3.toNat = (x.toNat >>> 24) &&& 0xff := by
    dsimp [b3]; rw [hff, Nat.and_two_pow_sub_one_eq_mod]
  have hpop : popcnt32 x =
      (List.range 8).countP (fun i => b0.getLsbD i) +
      (List.range 8).countP (fun i => b1.getLsbD i) +
      (List.range 8).countP (fun i => b2.getLsbD i) +
      (List.range 8).countP (fun i => b3.getLsbD i) := by
    have hsplit : ∀ f : Nat → Bool,
        (List.range 32).countP f =
          (List.range 8).countP (fun i => f i) +
          (List.range 8).countP (fun i => f (i + 8)) +
          (List.range 8).countP (fun i => f (i + 16)) +
          (List.range 8).countP (fun i => f (i + 24)) := by
      intro f
      have r32 : List.range 32 =
          List.range 8 ++ (List.range 8).map (· + 8) ++ (List.range 8).map (· + 16) ++ (List.range 8).map (· + 24) := by
        decide
      rw [r32, List.countP_append, List.countP_append, List.countP_append,
          List.countP_map, List.countP_map, List.countP_map]
      rfl
    rw [popcnt32, hsplit]
    have h8 : ∀ g1 g2 : Nat → Bool, (∀ i, i < 8 → g1 i = g2 i) →
        (List.range 8).countP g1 = (List.range 8).countP g2 := by
      intro g1 g2 h
      apply List.countP_congr
      intro i hi; simp [h i (List.mem_range.mp hi)]
    rw [h8 (fun i => x.getLsbD i) (fun i => b0.getLsbD i) (fun i hi => by simp [b0, hi]),
        h8 (fun i => x.getLsbD (i + 8)) (fun i => b1.getLsbD i) (fun i hi => by simp [b1, hi, Nat.add_comm]),
        h8 (fun i => x.getLsbD (i + 16)) (fun i => b2.getLsbD i) (fun i hi => by simp [b2, hi, Nat.add_comm]),
        h8 (fun i => x.getLsbD (i + 24)) (fun i => b3.getLsbD i) (fun i hi => by simp [b3, hi, Nat.add_comm])]
  rw [hpop, ← bytePopTable_eq b0, ← bytePopTable_eq b1, ← bytePopTable_eq b2, ← bytePopTable_eq b3,
      hb0, hb1, hb2, hb3]
  rfl

-- Direct basis vectors for incremental O(1)-per-node traversal:
private def kerBaseVec (d : Nat) : BitVec 32 :=
  match d with
  | 0  => 0x00024000#32
  | 1  => 0x00210400#32
  | 2  => 0x00400800#32
  | 3  => 0x00801000#32
  | 4  => 0x01002000#32
  | 5  => 0x02004000#32
  | 6  => 0x04008000#32
  | 7  => 0x08010000#32
  | 8  => 0x10000000#32
  | 9  => 0x20000000#32
  | 10 => 0x40000000#32
  | 11 => 0x80000000#32
  | _  => 0#32

private def kerS0Vec (d : Nat) : BitVec 32 :=
  match d with
  | 0  => 0x90004c80#32
  | 1  => 0x41046280#32
  | 2  => 0x02088100#32
  | 3  => 0x04110200#32
  | 4  => 0x08220400#32
  | 5  => 0x10440800#32
  | 6  => 0x20881000#32
  | 7  => 0x41102000#32
  | 8  => 0x02200400#32
  | 9  => 0x04400800#32
  | 10 => 0x08801000#32
  | 11 => 0x11002000#32
  | _  => 0#32

private def kerS1Vec (d : Nat) : BitVec 32 :=
  match d with
  | 0  => 0x68000091#32
  | 1  => 0xa2800855#32
  | 2  => 0x0500102a#32
  | 3  => 0x0a002054#32
  | 4  => 0x140040a8#32
  | 5  => 0x28008150#32
  | 6  => 0x500102a0#32
  | 7  => 0xa0020540#32
  | 8  => 0x00040a00#32
  | 9  => 0x00081400#32
  | 10 => 0x00102800#32
  | 11 => 0x00205000#32
  | _  => 0#32

private theorem kerS0Vec_eq : ∀ d : Fin 12, kerS0Vec d.val = s0_32 (kerBaseVec d.val) := by decide
private theorem kerS1Vec_eq : ∀ d : Fin 12, kerS1Vec d.val = s1_32 (kerBaseVec d.val) := by decide

private def isHighNaf1 (x : BitVec 32) : Bool :=
  x == 0#32 || x == 0x10000000#32 || x == 0x20000000#32 || x == 0x40000000#32 ||
  x == 0x80000000#32 || x == 0xc0000000#32 || x == 0xe0000000#32 || x == 0xf0000000#32

private def kerTreeAll (d : Nat) (v s0v s1v : BitVec 32) : Bool :=
  match d with
  | 0 => isHighNaf1 v || 10 ≤ fastPopcnt32 s0v + fastPopcnt32 s1v
  | d + 1 =>
    kerTreeAll d v s0v s1v &&
    kerTreeAll d (v ^^^ kerBaseVec d) (s0v ^^^ kerS0Vec d) (s1v ^^^ kerS1Vec d)

private def kerWeightTuple (d : Nat) (v : BitVec 32) : Nat × Nat × Nat × Nat × Nat :=
  match d with
  | 0 =>
    let hw := fastPopcnt32 v
    (if hw == 0 then 1 else 0,
     if hw == 1 then 1 else 0,
     if hw == 2 then 1 else 0,
     if hw == 3 then 1 else 0,
     if hw == 4 then 1 else 0)
  | d + 1 =>
    let a := kerWeightTuple d v
    let b := kerWeightTuple d (v ^^^ kerBaseVec d)
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

private def kerCountTree (w d : Nat) (v : BitVec 32) : Nat :=
  match d with
  | 0 => if popcnt32 v == w then 1 else 0
  | d + 1 => kerCountTree w d v + kerCountTree w d (v ^^^ kerBaseVec d)

private theorem kerWeightTuple_eq_kerCountTree :
    ∀ d v,
      kerWeightTuple d v =
        (kerCountTree 0 d v, kerCountTree 1 d v, kerCountTree 2 d v, kerCountTree 3 d v, kerCountTree 4 d v) := by
  intro d
  induction d with
  | zero =>
    intro v
    simp [kerWeightTuple, kerCountTree, fastPopcnt32_eq_popcnt32]
  | succ d ih =>
    intro v
    simp only [kerWeightTuple, kerCountTree, ih v, ih (v ^^^ kerBaseVec d)]

-- Soundness of incremental depth-12 kerTreeAll for ALL c : BitVec 12:
private def liftPrefix (c : BitVec 12) : Nat → BitVec 32
  | 0 => 0#32
  | d + 1 => liftPrefix c d ^^^ (if c.getLsbD d then kerBaseVec d else 0#32)

private theorem liftPrefix_12_eq (c : BitVec 12) : liftPrefix c 12 = liftKer12 c := by
  rw [liftKer12_eq_bits]
  simp [liftPrefix, kerBaseVec]

private theorem kerTreeAll_spec (c : BitVec 12) :
    ∀ d v, d ≤ 12 → kerTreeAll d v (s0_32 v) (s1_32 v) = true →
      (isHighNaf1 (v ^^^ liftPrefix c d) ||
       10 ≤ fastPopcnt32 (s0_32 (v ^^^ liftPrefix c d)) + fastPopcnt32 (s1_32 (v ^^^ liftPrefix c d))) = true := by
  intro d
  induction d with
  | zero =>
    intro v _ h
    simpa [kerTreeAll, liftPrefix] using h
  | succ d ih =>
    intro v hd h
    simp only [kerTreeAll, Bool.and_eq_true] at h
    have hpass : kerTreeAll d (v ^^^ kerBaseVec d) (s0_32 (v ^^^ kerBaseVec d)) (s1_32 (v ^^^ kerBaseVec d)) = true := by
      have hs0d : kerS0Vec d = s0_32 (kerBaseVec d) := kerS0Vec_eq ⟨d, by omega⟩
      have hs1d : kerS1Vec d = s1_32 (kerBaseVec d) := kerS1Vec_eq ⟨d, by omega⟩
      simpa [hs0d, hs1d, s0_32_xor, s1_32_xor] using h.2
    cases hbit : c.getLsbD d
    · have h1 := ih v (by omega) h.1
      simpa [liftPrefix, hbit] using h1
    · have h2 := ih (v ^^^ kerBaseVec d) (by omega) hpass
      have hxor : (v ^^^ kerBaseVec d) ^^^ liftPrefix c d = v ^^^ (liftPrefix c d ^^^ kerBaseVec d) := by ac_rfl
      simpa [liftPrefix, hbit, hxor] using h2

private theorem kerWeightTuple_checked :
    kerWeightTuple 12 0#32 = (1, 4, 14, 38, 82) := by decide

theorem sha256_comm_kernel_weight_enumerator_low :
    kerCountTree 0 12 0#32 = 1 ∧
    kerCountTree 1 12 0#32 = 4 ∧
    kerCountTree 2 12 0#32 = 14 ∧
    kerCountTree 3 12 0#32 = 38 ∧
    kerCountTree 4 12 0#32 = 82 := by
  have ht := kerWeightTuple_checked
  rw [kerWeightTuple_eq_kerCountTree] at ht
  have h1 := congrArg (·.1) ht
  have h2 := congrArg (·.2.1) ht
  have h3 := congrArg (·.2.2.1) ht
  have h4 := congrArg (·.2.2.2.1) ht
  have h5 := congrArg (·.2.2.2.2) ht
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem ker_all4096_hw_s0_s1_ge10 :
    kerTreeAll 12 0#32 0#32 0#32 = true := by decide

theorem sha256_comm_kernel_sigma_weight_barrier (x : BitVec 32) (hx : comm32 x = 0#32)
    (hnon1 : isHighNaf1 x = false) :
    10 ≤ popcnt32 (s0_32 x) + popcnt32 (s1_32 x) := by
  have hall : kerTreeAll 12 0#32 (s0_32 0#32) (s1_32 0#32) = true := by
    simpa [s0_32_zero, s1_32_zero] using ker_all4096_hw_s0_s1_ge10
  have hspec := kerTreeAll_spec (projKer12 x) 12 0#32 (Nat.le_refl 12) hall
  rw [BitVec.zero_xor, liftPrefix_12_eq, ← sha256_comm_kernel_eq_lift_proj hx] at hspec
  simp only [hnon1, Bool.false_or, decide_eq_true_eq, fastPopcnt32_eq_popcnt32] at hspec
  exact hspec

-- Exact Operator Decomposition of [s0, s1]: [S3, S10] = 0 and [R_a, R_b] = 0!
theorem sha256_shift_right_commute (x : BitVec 32) :
    (x >>> 10) >>> 3 = (x >>> 3) >>> 10 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _hi
  simp only [BitVec.getLsbD_ushiftRight]
  have hsum1 : 10 + (3 + i) = 3 + (10 + i) := by omega
  rw [hsum1]

theorem sha256_rotate_right_commute (x : BitVec 32) (a b : Nat) :
    (x.rotateRight a).rotateRight b = (x.rotateRight b).rotateRight a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  have hd : ∀ k, k < 32 → decide (k < 32) = true := fun _ hk => decide_eq_true hk
  split <;> split <;> split <;> split
  all_goals try (rw [hd _ (by omega)]; simp only [Bool.true_and])
  all_goals try (rw [hd _ (by omega)]; simp only [Bool.true_and])
  all_goals (try omega)
  all_goals (congr 1; omega)

-- ============================================================================
-- THEOREM 3: Exact Nonlinear Modular Schedule Rigidity & W[18]/W[25] Laws
-- ============================================================================

private theorem step_diff_eq (W W' : Nat → BitVec 32) (t : Nat)
    (hL : W t  = s1_32 (W  (t - 2)) + W  (t - 7) + s0_32 (W  (t - 15)) + W  (t - 16))
    (hR : W' t = s1_32 (W' (t - 2)) + W' (t - 7) + s0_32 (W' (t - 15)) + W' (t - 16)) :
    W' t - W t =
      (s1_32 (W' (t - 2)) - s1_32 (W (t - 2))) + (W' (t - 7) - W (t - 7)) +
      (s0_32 (W' (t - 15)) - s0_32 (W (t - 15))) + (W' (t - 16) - W (t - 16)) := by
  rw [hL, hR]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

-- Exact All-Nonlinear Modular Rigidity Theorem:
-- Zero linearity assumptions! Tail collision zeros at {4..7, 13..15} and {22, 29, 30, 32..37}
-- unconditionally force dW[18] = dW[19] = dW[20] = dW[21] = dW[27] = dW[28] = 0!
theorem sha256_tail_zeros_force_dW18_to_28_zero
    (W W' : Nat → BitVec 32)
    (hrecL : ∀ t, 16 ≤ t → t ≤ 38 → W  t = s1_32 (W  (t - 2)) + W  (t - 7) + s0_32 (W  (t - 15)) + W  (t - 16))
    (hrecR : ∀ t, 16 ≤ t → t ≤ 38 → W' t = s1_32 (W' (t - 2)) + W' (t - 7) + s0_32 (W' (t - 15)) + W' (t - 16))
    (h4 : W' 4 = W 4) (h5 : W' 5 = W 5) (h6 : W' 6 = W 6) (_h7 : W' 7 = W 7)
    (h13 : W' 13 = W 13) (h14 : W' 14 = W 14) (_h15 : W' 15 = W 15)
    (h22 : W' 22 = W 22) (h29 : W' 29 = W 29) (h30 : W' 30 = W 30)
    (h32 : W' 32 = W 32) (h33 : W' 33 = W 33) (h34 : W' 34 = W 34)
    (h35 : W' 35 = W 35) (h36 : W' 36 = W 36) (h37 : W' 37 = W 37) :
    W' 21 = W 21 ∧ W' 19 = W 19 ∧ W' 20 = W 20 ∧ W' 18 = W 18 ∧ W' 27 = W 27 ∧ W' 28 = W 28 := by
  have hd : ∀ t, 16 ≤ t → t ≤ 38 →
      W' t - W t = (s1_32 (W' (t - 2)) - s1_32 (W (t - 2))) + (W' (t - 7) - W (t - 7)) +
                   (s0_32 (W' (t - 15)) - s0_32 (W (t - 15))) + (W' (t - 16) - W (t - 16)) :=
    fun t h1 h2 => step_diff_eq W W' t (hrecL t h1 h2) (hrecR t h1 h2)
  have h21 : W' 21 = W 21 := by
    have h := hd 37 (by omega) (by omega)
    rw [h37, h35, h30, h22] at h
    simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at h
    exact eq_of_sub_zero _ _ h.symm
  have h19 : W' 19 = W 19 := by
    have h := hd 21 (by omega) (by omega)
    rw [h21, h14, h6, h5] at h
    simp only [BitVec.sub_self, BitVec.add_zero] at h
    have hs : s1_32 (W' 19) = s1_32 (W 19) := eq_of_sub_zero _ _ h.symm
    exact sha256_s1_injective hs
  have h20 : W' 20 = W 20 := by
    have h := hd 36 (by omega) (by omega)
    rw [h36, h34, h29, h21] at h
    simp only [BitVec.sub_self, BitVec.zero_add] at h
    exact eq_of_sub_zero _ _ h.symm
  have h18 : W' 18 = W 18 := by
    have h := hd 20 (by omega) (by omega)
    rw [h20, h13, h5, h4] at h
    simp only [BitVec.sub_self, BitVec.add_zero] at h
    have hs : s1_32 (W' 18) = s1_32 (W 18) := eq_of_sub_zero _ _ h.symm
    exact sha256_s1_injective hs
  have h27 : W' 27 = W 27 := by
    have h := hd 34 (by omega) (by omega)
    rw [h34, h32, h19, h18] at h
    simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at h
    exact eq_of_sub_zero _ _ h.symm
  have h28 : W' 28 = W 28 := by
    have h := hd 35 (by omega) (by omega)
    rw [h35, h33, h20, h19] at h
    simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at h
    exact eq_of_sub_zero _ _ h.symm
  exact ⟨h21, h19, h20, h18, h27, h28⟩

-- Backward round inversion: ANY Step-38 SHA-256 collision with dW[35..38] = 0 forces st_34' = st_34!
structure ShaState where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32

def shaStep (st : ShaState) (k w : BitVec 32) : ShaState :=
  let t1 := st.h + S1_32 st.e + ch32 st.e st.f st.g + k + w
  let t2 := S0_32 st.a + maj32 st.a st.b st.c
  ⟨t1 + t2, st.a, st.b, st.c, st.d + t1, st.e, st.f, st.g⟩

theorem sha256_step_invertible_if_w_eq (s1 s2 : ShaState) (k w : BitVec 32)
    (heq : shaStep s1 k w = shaStep s2 k w) : s1 = s2 := by
  have ha : (shaStep s1 k w).b = (shaStep s2 k w).b := congrArg ShaState.b heq
  have hb : (shaStep s1 k w).c = (shaStep s2 k w).c := congrArg ShaState.c heq
  have hc : (shaStep s1 k w).d = (shaStep s2 k w).d := congrArg ShaState.d heq
  have he : (shaStep s1 k w).f = (shaStep s2 k w).f := congrArg ShaState.f heq
  have hf : (shaStep s1 k w).g = (shaStep s2 k w).g := congrArg ShaState.g heq
  have hg : (shaStep s1 k w).h = (shaStep s2 k w).h := congrArg ShaState.h heq
  have hA : (shaStep s1 k w).a = (shaStep s2 k w).a := congrArg ShaState.a heq
  have hE : (shaStep s1 k w).e = (shaStep s2 k w).e := congrArg ShaState.e heq
  dsimp [shaStep] at ha hb hc he hf hg hA hE
  cases s1 with | mk a1 b1 c1 d1 e1 f1 g1 h1 =>
  cases s2 with | mk a2 b2 c2 d2 e2 f2 g2 h2 =>
  dsimp at ha hb hc he hf hg hA hE
  subst ha hb hc he hf hg
  have ht1 : h1 + S1_32 e1 + ch32 e1 f1 g1 + k + w =
             h2 + S1_32 e1 + ch32 e1 f1 g1 + k + w := by
    have hsub := congrArg (fun u => u - (S0_32 a1 + maj32 a1 b1 c1)) hA
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero] using hsub
  have hd : d1 = d2 := by
    rw [ht1] at hE
    have hsub := congrArg (fun u => u - (h2 + S1_32 e1 + ch32 e1 f1 g1 + k + w)) hE
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero] using hsub
  have hh : h1 = h2 := by
    have hsub := congrArg (fun u => u - (S1_32 e1 + ch32 e1 f1 g1 + k + w)) ht1
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero] using hsub
  subst hd hh; rfl

theorem sha256_step38_collision_forces_dW34_zero
    (st33 st33' : ShaState) (k34 k35 k36 k37 k38 w34 w34' w35 w36 w37 w38 : BitVec 32)
    (h33 : st33 = st33')
    (h38 : shaStep (shaStep (shaStep (shaStep (shaStep st33 k34 w34) k35 w35) k36 w36) k37 w37) k38 w38 =
           shaStep (shaStep (shaStep (shaStep (shaStep st33' k34 w34') k35 w35) k36 w36) k37 w37) k38 w38) :
    w34' = w34 := by
  have h37 := sha256_step_invertible_if_w_eq _ _ k38 w38 h38
  have h36 := sha256_step_invertible_if_w_eq _ _ k37 w37 h37
  have h35 := sha256_step_invertible_if_w_eq _ _ k36 w36 h36
  have h34 := sha256_step_invertible_if_w_eq _ _ k35 w35 h35
  rw [← h33] at h34
  have hA := congrArg ShaState.a h34
  dsimp [shaStep] at hA
  have hsub := congrArg (fun u => u - (st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34)
                                     - (S0_32 st33.a + maj32 st33.a st33.b st33.c)) hA
  simp only [BitVec.sub_eq_add_neg] at hsub
  have hr1 : st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34 + w34 +
             (S0_32 st33.a + maj32 st33.a st33.b st33.c) +
             -(st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34) +
             -(S0_32 st33.a + maj32 st33.a st33.b st33.c) = w34 := by
    have ha : st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34 + w34 +
              (S0_32 st33.a + maj32 st33.a st33.b st33.c) +
              -(st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34) +
              -(S0_32 st33.a + maj32 st33.a st33.b st33.c) =
              w34 + ((st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34 +
                     -(st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34)) +
                     ((S0_32 st33.a + maj32 st33.a st33.b st33.c) +
                     -(S0_32 st33.a + maj32 st33.a st33.b st33.c))) := by ac_rfl
    rw [ha, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero]
  have hr2 : st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34 + w34' +
             (S0_32 st33.a + maj32 st33.a st33.b st33.c) +
             -(st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34) +
             -(S0_32 st33.a + maj32 st33.a st33.b st33.c) = w34' := by
    have ha : st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34 + w34' +
              (S0_32 st33.a + maj32 st33.a st33.b st33.c) +
              -(st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34) +
              -(S0_32 st33.a + maj32 st33.a st33.b st33.c) =
              w34' + ((st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34 +
                      -(st33.h + S1_32 st33.e + ch32 st33.e st33.f st33.g + k34)) +
                      ((S0_32 st33.a + maj32 st33.a st33.b st33.c) +
                      -(S0_32 st33.a + maj32 st33.a st33.b st33.c))) := by ac_rfl
    rw [ha, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero]
  rw [hr1, hr2] at hsub
  exact hsub.symm

-- Exact W[18]-Perturbation Step-18 Absorption & 4-Point Message-Schedule Cascade:
-- If dW18 = delta absorbs commutator mismatch at t=18, shifting (F14 - E14) by -delta
-- leaves T1_18, E18, A18 100% invariant, while forcing the exact 4-point cascade at t in {20, 25, 33, 34}!
theorem sha256_dw18_step18_absorption_and_cascade
    (_st17 st17' : ShaState) (k18 w18 delta : BitVec 32)
    (W W' : Nat → BitVec 32)
    (hrecL : ∀ t, 16 ≤ t → t ≤ 38 → W  t = s1_32 (W  (t - 2)) + W  (t - 7) + s0_32 (W  (t - 15)) + W  (t - 16))
    (hrecR : ∀ t, 16 ≤ t → t ≤ 38 → W' t = s1_32 (W' (t - 2)) + W' (t - 7) + s0_32 (W' (t - 15)) + W' (t - 16))
    (hpre  : ∀ t, t ≤ 7 → W' t = W t)
    (h13 : W' 13 = W 13)
    (h18 : W' 18 = W 18 + delta) (h19 : W' 19 = W 19)
    (h23 : W' 23 = W 23) (h27 : W' 27 = W 27)
    (h31 : W' 31 = W 31) (h32 : W' 32 = W 32) :
    -- 1. Step 18 invariance when st17'.h = st17_base.h - delta:
    shaStep { st17' with h := st17'.h - delta } k18 (w18 + delta) = shaStep st17' k18 w18 ∧
    -- 2. Exact 4-point schedule cascade (t = 20, 25, 33, 34):
    (W' 20 - W 20 = s1_32 (W 18 + delta) - s1_32 (W 18)) ∧
    (W' 25 - W 25 = delta + (s0_32 (W' 10) - s0_32 (W 10)) + (W' 9 - W 9)) ∧
    (W' 33 - W 33 = (W' 26 - W 26) + (s0_32 (W 18 + delta) - s0_32 (W 18)) + (W' 17 - W 17)) ∧
    (W' 34 - W 34 = delta) := by
  have hd : ∀ t, 16 ≤ t → t ≤ 38 →
      W' t - W t = (s1_32 (W' (t - 2)) - s1_32 (W (t - 2))) + (W' (t - 7) - W (t - 7)) +
                   (s0_32 (W' (t - 15)) - s0_32 (W (t - 15))) + (W' (t - 16) - W (t - 16)) :=
    fun t h1 h2 => step_diff_eq W W' t (hrecL t h1 h2) (hrecR t h1 h2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [shaStep]
    have ht1 : (st17'.h - delta) + S1_32 st17'.e + ch32 st17'.e st17'.f st17'.g + k18 + (w18 + delta) =
               st17'.h + S1_32 st17'.e + ch32 st17'.e st17'.f st17'.g + k18 + w18 := by
      simp only [BitVec.sub_eq_add_neg]
      have hr : st17'.h + -delta + S1_32 st17'.e + ch32 st17'.e st17'.f st17'.g + k18 + (w18 + delta) =
                st17'.h + S1_32 st17'.e + ch32 st17'.e st17'.f st17'.g + k18 + w18 + (delta + -delta) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    have ht1' : (st17'.h - delta) + S1_32 st17'.e + ch32 st17'.e st17'.f st17'.g + k18 + (w18 + delta) =
                st17'.h + S1_32 st17'.e + ch32 st17'.e st17'.f st17'.g + k18 + w18 := ht1
    rw [ht1']
  · have h := hd 20 (by omega) (by omega)
    rw [h18, h13, hpre 5 (by omega), hpre 4 (by omega)] at h
    simpa [BitVec.sub_self, BitVec.add_zero] using h
  · have h := hd 25 (by omega) (by omega)
    rw [h23, h18] at h
    simp only [BitVec.sub_self, BitVec.zero_add] at h
    have h18d : (W 18 + delta) - W 18 = delta := by
      rw [BitVec.sub_eq_add_neg]
      have hr : W 18 + delta + -W 18 = delta + (W 18 + -W 18) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    rw [h18d] at h
    exact h
  · have h := hd 33 (by omega) (by omega)
    rw [h31, h18] at h
    simp only [BitVec.sub_self, BitVec.zero_add] at h
    exact h
  · have h := hd 34 (by omega) (by omega)
    rw [h32, h27, h19, h18] at h
    simp only [BitVec.sub_self, BitVec.zero_add] at h
    have h18d : (W 18 + delta) - W 18 = delta := by
      rw [BitVec.sub_eq_add_neg]
      have hr : W 18 + delta + -W 18 = delta + (W 18 + -W 18) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    rw [h18d] at h
    exact h

-- Exact dW[25] Step-25 Ch-Absorption Identity:
-- Whenever e24 vanishes on every bit where e22 and f22 differ ((f22 ^^^ e22) &&& e24 = 0),
-- ch32 e24 e23 f22 - ch32 e24 e23 e22 = f22 - e22 (so dW25 = -(f22 - e22) absorbs Step 25 identically!).
theorem sha256_dw25_step25_ch_absorption
    (e24 e23 e22 f22 : BitVec 32)
    (he24 : (f22 ^^^ e22) &&& e24 = 0#32) :
    (ch32 e24 e23 f22 - ch32 e24 e23 e22) + (-(f22 - e22)) = 0#32 := by
  have hsplit_ch : ∀ v : BitVec 32, ch32 e24 e23 v = (e24 &&& e23) + ((~~~e24) &&& v) := by
    intro v
    have hdisj : (e24 &&& e23) &&& ((~~~e24) &&& v) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases e24.getLsbD i <;> cases e23.getLsbD i <;> cases v.getLsbD i <;> rfl
    rw [← bitvec_add_xor_disjoint _ _ hdisj]; rfl
  have hsplit_v : ∀ v : BitVec 32, v = (e24 &&& v) + ((~~~e24) &&& v) := by
    intro v
    have hdisj : (e24 &&& v) &&& ((~~~e24) &&& v) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases e24.getLsbD i <;> cases v.getLsbD i <;> rfl
    have hxor : (e24 &&& v) ^^^ ((~~~e24) &&& v) = v := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases e24.getLsbD i <;> cases v.getLsbD i <;> rfl
    rw [← bitvec_add_xor_disjoint _ _ hdisj, hxor]
  have hcommon : e24 &&& f22 = e24 &&& e22 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _hi
    have hgi := congrArg (fun u => u.getLsbD i) he24
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hgi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
    cases h1 : f22.getLsbD i <;> cases h2 : e22.getLsbD i <;> cases h3 : e24.getLsbD i
    all_goals simp [h1, h2, h3] at hgi ⊢
  have hcancel : ∀ a b k : BitVec 32, (k + a) - (k + b) = a - b := by
    intro a b k
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    have hr : k + a + (-k + -b) = a + -b + (k + -k) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]
  have hch_eq : ch32 e24 e23 f22 - ch32 e24 e23 e22 = f22 - e22 := by
    rw [hsplit_ch f22, hsplit_ch e22, hcancel]
    calc
      ((~~~e24) &&& f22) - ((~~~e24) &&& e22)
          = ((e24 &&& f22) + ((~~~e24) &&& f22)) - ((e24 &&& f22) + ((~~~e24) &&& e22)) := (hcancel _ _ _).symm
      _   = ((e24 &&& f22) + ((~~~e24) &&& f22)) - ((e24 &&& e22) + ((~~~e24) &&& e22)) := by rw [hcommon]
      _   = f22 - e22 := by rw [← hsplit_v f22, ← hsplit_v e22]
  rw [hch_eq, bv_add_neg_self]

-- ============================================================================
-- THEOREM 4: K_31-NAF5 Borrow-Fiber Identity & Concrete b=6 Carry-Bridge
-- ============================================================================

-- Exact Y0..Y3 borrow-fiber equivalence for D19 = +2^6 - 2^20 (0xfff00040#32):
theorem sha256_k31_y_borrow_fibers_exact :
    let D19 : BitVec 32 := 0x00000040#32 - 0x00100000#32
    ∀ e19 : BitVec 32,
      -- Y0 = {6, 20}: e19[6]=0, e19[20]=1
      ((e19.getLsbD 6 = false ∧ e19.getLsbD 20 = true) → (e19 ^^^ 0x00100040#32) - e19 = D19) ∧
      -- Y1 = {6, 7, 20}: e19[6]=1, e19[7]=0, e19[20]=1
      ((e19.getLsbD 6 = true ∧ e19.getLsbD 7 = false ∧ e19.getLsbD 20 = true) → (e19 ^^^ 0x001000c0#32) - e19 = D19) ∧
      -- Y2 = {6, 20, 21}: e19[6]=0, e19[20]=0, e19[21]=1
      ((e19.getLsbD 6 = false ∧ e19.getLsbD 20 = false ∧ e19.getLsbD 21 = true) → (e19 ^^^ 0x00300040#32) - e19 = D19) ∧
      -- Y3 = {6, 7, 20, 21}: e19[6]=1, e19[7]=0, e19[20]=0, e19[21]=1
      ((e19.getLsbD 6 = true ∧ e19.getLsbD 7 = false ∧ e19.getLsbD 20 = false ∧ e19.getLsbD 21 = true) →
        (e19 ^^^ 0x003000c0#32) - e19 = D19) := by
  intro D19 e19
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h6, h20⟩
    have hm : (0x00100040#32 : BitVec 32) = (1#32 <<< 20) ^^^ (1#32 <<< 6) := by decide
    rw [hm, bv32_xor_two_bits_sub e19 20 6 (by omega) (by omega) (by omega), h20, h6]
    decide
  · rintro ⟨h6, h7, h20⟩
    have hm : (0x001000c0#32 : BitVec 32) = (1#32 <<< 20) ^^^ (1#32 <<< 7) ^^^ (1#32 <<< 6) := by decide
    rw [hm, bv32_xor_three_bits_sub e19 20 7 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h20, h7, h6]
    decide
  · rintro ⟨h6, h20, h21⟩
    have hm : (0x00300040#32 : BitVec 32) = (1#32 <<< 21) ^^^ (1#32 <<< 20) ^^^ (1#32 <<< 6) := by decide
    rw [hm, bv32_xor_three_bits_sub e19 21 20 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h21, h20, h6]
    decide
  · rintro ⟨h6, h7, h20, h21⟩
    have hm : (0x003000c0#32 : BitVec 32) = (1#32 <<< 21) ^^^ (1#32 <<< 20) ^^^ (1#32 <<< 7) ^^^ (1#32 <<< 6) := by decide
    rw [hm, bv32_xor_four_bits_sub e19 21 20 7 6
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h21, h20, h7, h6]
    decide

-- Concrete verified b = 6 (H6 = 0x00000040) carry-bridged t=18 x t=27 schedule witness (dW[18] = 0):
-- Even though [s0, s1](2^6) = 0x00200400 != 0, carries in W12 + dW12 and W16 + dW9 bridge dW11 = 0xffe2ac06!
theorem sha256_b6_commutator_and_concrete_carry_bridge :
    let H6   : BitVec 32 := 0x00000040#32
    let Z6   : BitVec 32 := 0x01000003#32
    let dW9  : BitVec 32 := 0x7feffff8#32
    let dW12 : BitVec 32 := 0x00280000#32
    let dW11 : BitVec 32 := 0xffe2ac06#32
    let W12  : BitVec 32 := 0x87f33c2d#32
    let W16  : BitVec 32 := 0x1e964229#32
    comm32 H6 = 0x00200400#32 ∧
    (s0_32 (W16 + dW9) - s0_32 W16 = -Z6) ∧
    (s1_32 (W16 + dW9) - s1_32 W16 + dW11 = 0#32) ∧
    (s0_32 (W12 + dW12) - s0_32 W12 + dW11 = 0#32) := by
  decide

#print axioms s0_32_zero
#print axioms s1_32_zero
#print axioms comm32_zero
#print axioms s0_32_xor
#print axioms s1_32_xor
#print axioms comm32_xor
#print axioms sha256_s0_left_inv
#print axioms sha256_s0_right_inv
#print axioms sha256_s1_left_inv
#print axioms sha256_s1_right_inv
#print axioms sha256_s0_injective
#print axioms sha256_s1_injective
#print axioms liftKer12_proj_left_inv
#print axioms liftKer12_injective
#print axioms comm32_liftKer12_zero
#print axioms sha256_comm_kernel_exact_basis_12
#print axioms sha256_comm_kernel_eq_lift_proj
#print axioms sha256_comm_kernel_low10_impossible
#print axioms sha256_comm_kernel_no_bit_lt_10
#print axioms sha256_comm_kernel_weight_enumerator_low
#print axioms sha256_comm_kernel_sigma_weight_barrier
#print axioms sha256_shift_right_commute
#print axioms sha256_rotate_right_commute
#print axioms sha256_tail_zeros_force_dW18_to_28_zero
#print axioms sha256_step_invertible_if_w_eq
#print axioms sha256_step38_collision_forces_dW34_zero
#print axioms sha256_dw18_step18_absorption_and_cascade
#print axioms sha256_dw25_step25_ch_absorption
#print axioms sha256_k31_y_borrow_fibers_exact
#print axioms sha256_b6_commutator_and_concrete_carry_bridge

end Sha256R39Wild1
