/-
Pure-kernel Lean 4 formalization of the `K_31-NAF5+2` Wave-2 Tail Law (`SHA-256 R=39`, `b = 31`):

  1. Unique NAF-5 Sign Forcing (`k31_naf5_e17_unique_signs`):
     For `dE17 = 0x00f7b7ff` and `xE17 = 0x01084801`, the 5 active bits `{0, 11, 14, 19, 24}`
     of `(E17, E17')` are uniquely forced to signs `(-1, -1, -1, -1, +1)` — in particular
     `E17[0] = 1, E17'[0] = 0` and `E17[14] = 1, E17'[14] = 0`.
  2. Exact `dCh19` Invariance (`k31_naf5_plus2_dch19_invariance`):
     Whenever `E16` matches `E17`'s `-1` sign at both bit `0` and bit `14`
     (`xE16[0] = 1, E16'[0] < E16[0]` and `xE16[14] = 1, E16'[14] < E16[14]`),
     flipping `E18[0]` and/or `E18[14]` leaves `ch32(E18, E17, E16)`, `ch32(E18, E17', E16')`,
     and `dCh19 = ch32(E18, E17', E16') - ch32(E18, E17, E16)` identically invariant.
  3. Exact Sign Dichotomy (`k31_naf5_bit_sign_dichotomy`):
     For any bit `k < 31` where `E17` has `-1` sign (`E17[k] = 1, E17'[k] = 0`),
     flipping `E18[k]` leaves `dCh19` invariant if and only if `E16` matches `E17`'s `-1` sign at bit `k`.
  4. Exact `4x` (`+2.000b`) `|e18_base|: 1 -> 4` Expansion
     (`k31_naf5_plus2_exact_4x_expansion` & `k31_naf5_baseline_exact_1x_pinned`):
     On the 4-point `{bit 0, bit 14}` coset of any `E18`, baseline `K_31-NAF5` (`xE16[0] = xE16[14] = 0`)
     pins both bits uniquely (cardinality `1` per target `dCh19`), whereas `K_31-NAF5+2` preserves `dCh19`
     across all `4` distinct coset points (cardinality `4` per target `dCh19`, exact `+2.000` bits).

Standalone Lean 4 (zero external dependencies, 0 `sorry`, 0 `native_decide`, 0 `bv_decide`,
only standard Lean core axioms verified via `#print axioms`).
-/
namespace K31Naf5Plus2TailLaw

-- ============================================================================
-- Pure-kernel BitVec arithmetic helpers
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

private theorem bv32_xor_five_bits_sub (x : BitVec 32) (a b c d e : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32) (hd : d < 32) (he : e < 32)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    (x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b) ^^^ (1#32 <<< c) ^^^ (1#32 <<< d) ^^^ (1#32 <<< e))) - x =
      (if x.getLsbD a then -(1#32 <<< a) else (1#32 <<< a)) +
      (if x.getLsbD b then -(1#32 <<< b) else (1#32 <<< b)) +
      (if x.getLsbD c then -(1#32 <<< c) else (1#32 <<< c)) +
      (if x.getLsbD d then -(1#32 <<< d) else (1#32 <<< d)) +
      (if x.getLsbD e then -(1#32 <<< e) else (1#32 <<< e)) := by
  let x1 := x ^^^ (1#32 <<< a)
  let x2 := x1 ^^^ (1#32 <<< b)
  let x3 := x2 ^^^ (1#32 <<< c)
  let x4 := x3 ^^^ (1#32 <<< d)
  let x5 := x4 ^^^ (1#32 <<< e)
  have hx5 : x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b) ^^^ (1#32 <<< c) ^^^ (1#32 <<< d) ^^^ (1#32 <<< e)) = x5 := by
    dsimp [x5, x4, x3, x2, x1]; ac_rfl
  rw [hx5]
  have htel : x5 - x = (x1 - x) + (x2 - x1) + (x3 - x2) + (x4 - x3) + (x5 - x4) := by
    simp only [BitVec.sub_eq_add_neg]
    have hr : (x1 + -x) + (x2 + -x1) + (x3 + -x2) + (x4 + -x3) + (x5 + -x4) =
              x5 + -x + ((x1 + -x1) + (x2 + -x2) + (x3 + -x3) + (x4 + -x4)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  rw [htel, bv32_xor_single_bit_sub x a ha, bv32_xor_single_bit_sub x1 b hb,
      bv32_xor_single_bit_sub x2 c hc, bv32_xor_single_bit_sub x3 d hd,
      bv32_xor_single_bit_sub x4 e he]
  have h1b : x1.getLsbD b = x.getLsbD b := by
    simp [x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a b hb, hab.symm]
  have h2c : x2.getLsbD c = x.getLsbD c := by
    simp [x2, x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a c hc, bv32_one_shl_getLsbD b c hc,
          hac.symm, hbc.symm]
  have h3d : x3.getLsbD d = x.getLsbD d := by
    simp [x3, x2, x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a d hd, bv32_one_shl_getLsbD b d hd,
          bv32_one_shl_getLsbD c d hd, had.symm, hbd.symm, hcd.symm]
  have h4e : x4.getLsbD e = x.getLsbD e := by
    simp [x4, x3, x2, x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a e he, bv32_one_shl_getLsbD b e he,
          bv32_one_shl_getLsbD c e he, bv32_one_shl_getLsbD d e he,
          hae.symm, hbe.symm, hce.symm, hde.symm]
  rw [h1b, h2c, h3d, h4e]

private theorem bv32_sub_diff_rearrange (a b a' b' : BitVec 32) :
    (a' - b') - (a - b) = (a' - a) - (b' - b) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

private theorem bv32_one_shl_ne_zero (k : Nat) (hk : k < 32) : (1#32 <<< k) ≠ 0#32 := by
  intro h
  have hg := congrArg (fun v => v.getLsbD k) h
  simp [bv32_one_shl_getLsbD k k hk] at hg

private theorem bv32_neg_one_shl_ne_zero (k : Nat) (hk : k < 32) : -(1#32 <<< k) ≠ 0#32 := by
  intro h
  have h0 : (1#32 <<< k) = 0#32 := by
    have := congrArg Neg.neg h
    simpa [BitVec.neg_neg] using this
  exact bv32_one_shl_ne_zero k hk h0

private theorem bv32_two_mul_one_shl_ne_zero (k : Nat) (hk : k < 31) :
    (1#32 <<< k) + (1#32 <<< k) ≠ 0#32 := by
  have hk1 : k + 1 < 32 := by omega
  have hsh : (1#32 <<< k) + (1#32 <<< k) = 1#32 <<< (k + 1) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : 2 ^ (k + 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hk1
    have hltk : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32)]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
    rw [Nat.mod_eq_of_lt hltk, Nat.mod_eq_of_lt hlt]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [← hpow, Nat.mod_eq_of_lt hlt]
  rw [hsh]
  exact bv32_one_shl_ne_zero (k + 1) hk1

private theorem bv32_neg_two_mul_one_shl_ne_zero (k : Nat) (hk : k < 31) :
    (-(1#32 <<< k)) + (-(1#32 <<< k)) ≠ 0#32 := by
  intro h
  have hneg : -((1#32 <<< k) + (1#32 <<< k)) = 0#32 := by
    rw [BitVec.neg_add, BitVec.sub_eq_add_neg]; exact h
  have hpos : (1#32 <<< k) + (1#32 <<< k) = 0#32 := by
    have := congrArg Neg.neg hneg
    simpa [BitVec.neg_neg] using this
  exact bv32_two_mul_one_shl_ne_zero k hk hpos

-- ============================================================================
-- SHA-256 Ch primitive and K_31-NAF5+2 constants
-- ============================================================================

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def dCh19 (e18 e17 e17' e16 e16' : BitVec 32) : BitVec 32 :=
  ch32 e18 e17' e16' - ch32 e18 e17 e16

def D_E17_NAF5 : BitVec 32 := 0x00f7b7ff#32
def X_E17_NAF5 : BitVec 32 := 0x01084801#32
def M_PLUS2    : BitVec 32 := 0x00004001#32  -- bits {0, 14}
def X_E16_BASE : BitVec 32 := 0x00002200#32  -- baseline K_31-NAF5 E16 XOR mask
def X_E16_P2   : BitVec 32 := 0x00006201#32  -- K_31-NAF5+2 E16 XOR mask (adds bits 0 and 14)

-- ============================================================================
-- THEOREM 1: Exact Unique NAF-5 Sign Pattern of (E17, E17')
-- ============================================================================

theorem k31_naf5_e17_unique_signs
    (e17 e17' : BitVec 32)
    (hsub : e17' - e17 = D_E17_NAF5)
    (hxor : e17' ^^^ e17 = X_E17_NAF5) :
    (e17.getLsbD 0 = true  ∧ e17'.getLsbD 0 = false) ∧
    (e17.getLsbD 11 = true ∧ e17'.getLsbD 11 = false) ∧
    (e17.getLsbD 14 = true ∧ e17'.getLsbD 14 = false) ∧
    (e17.getLsbD 19 = true ∧ e17'.getLsbD 19 = false) ∧
    (e17.getLsbD 24 = false ∧ e17'.getLsbD 24 = true) := by
  have he17' : e17' = e17 ^^^ X_E17_NAF5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hxi := congrArg (fun v => v.getLsbD i) hxor
    simp only [BitVec.getLsbD_xor] at hxi ⊢
    cases h1 : e17'.getLsbD i <;> cases h2 : e17.getLsbD i <;> cases h3 : X_E17_NAF5.getLsbD i <;> simp_all
  have hmask : X_E17_NAF5 =
      (1#32 <<< 0) ^^^ (1#32 <<< 11) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 19) ^^^ (1#32 <<< 24) := by
    decide
  rw [he17', hmask] at hsub
  rw [bv32_xor_five_bits_sub e17 0 11 14 19 24
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)] at hsub
  have hbits : e17.getLsbD 0 = true ∧ e17.getLsbD 11 = true ∧ e17.getLsbD 14 = true ∧
               e17.getLsbD 19 = true ∧ e17.getLsbD 24 = false := by
    cases h0  : e17.getLsbD 0  <;>
    cases h11 : e17.getLsbD 11 <;>
    cases h14 : e17.getLsbD 14 <;>
    cases h19 : e17.getLsbD 19 <;>
    cases h24 : e17.getLsbD 24 <;>
    simp only [h0, h11, h14, h19, h24] at hsub
    all_goals first
      | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | exact absurd hsub (by decide)
  rcases hbits with ⟨h0, h11, h14, h19, h24⟩
  have hget' : ∀ k, e17'.getLsbD k = (e17.getLsbD k ^^ X_E17_NAF5.getLsbD k) := by
    intro k; rw [he17', BitVec.getLsbD_xor]
  refine ⟨⟨h0, ?_⟩, ⟨h11, ?_⟩, ⟨h14, ?_⟩, ⟨h19, ?_⟩, ⟨h24, ?_⟩⟩
  · rw [hget' 0, h0]; decide
  · rw [hget' 11, h11]; decide
  · rw [hget' 14, h14]; decide
  · rw [hget' 19, h19]; decide
  · rw [hget' 24, h24]; decide

-- ============================================================================
-- Helper: Exact effect of flipping bit k of e18 on ch32 and dCh19
-- ============================================================================

private theorem ch32_flip_single_bit (e18 y z : BitVec 32) (k : Nat) (hk : k < 32) :
    ch32 (e18 ^^^ (1#32 <<< k)) y z =
      if y.getLsbD k = z.getLsbD k then ch32 e18 y z
      else ch32 e18 y z ^^^ (1#32 <<< k) := by
  by_cases heq : y.getLsbD k = z.getLsbD k
  · simp only [heq, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               bv32_one_shl_getLsbD k i hi, hi, decide_true, Bool.true_and]
    by_cases hik : i = k
    · subst hik; simp only [heq, decide_true]
      cases e18.getLsbD i <;> cases z.getLsbD i <;> rfl
    · simp [hik]
  · simp only [heq, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               bv32_one_shl_getLsbD k i hi, hi, decide_true, Bool.true_and]
    by_cases hik : i = k
    · subst hik
      cases hy : y.getLsbD i <;> cases hz : z.getLsbD i
      · exact absurd (hy.trans hz.symm) heq
      · simp only [decide_true]; cases e18.getLsbD i <;> rfl
      · simp only [decide_true]; cases e18.getLsbD i <;> rfl
      · exact absurd (hy.trans hz.symm) heq
    · simp [hik]

private theorem ch32_getLsbD (e18 y z : BitVec 32) (k : Nat) (hk : k < 32) :
    (ch32 e18 y z).getLsbD k = if e18.getLsbD k then y.getLsbD k else z.getLsbD k := by
  simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
             hk, decide_true, Bool.true_and]
  cases e18.getLsbD k <;> cases y.getLsbD k <;> cases z.getLsbD k <;> rfl

-- Exact formula for flipping a single bit k of e18 on dCh19 when E17 has -1 sign at bit k:
theorem dch19_flip_single_bit_formula
    (e18 e17 e17' e16 e16' : BitVec 32) (k : Nat) (hk : k < 32)
    (he17_1 : e17.getLsbD k = true) (he17'_0 : e17'.getLsbD k = false) :
    dCh19 (e18 ^^^ (1#32 <<< k)) e17 e17' e16 e16' - dCh19 e18 e17 e17' e16 e16' =
      match e16.getLsbD k, e16'.getLsbD k with
      | true,  false => 0#32
      | false, false => if e18.getLsbD k then (1#32 <<< k) else -(1#32 <<< k)
      | true,  true  => if e18.getLsbD k then (1#32 <<< k) else -(1#32 <<< k)
      | false, true  => if e18.getLsbD k then (1#32 <<< k) + (1#32 <<< k)
                        else (-(1#32 <<< k)) + (-(1#32 <<< k)) := by
  dsimp only [dCh19]
  rw [bv32_sub_diff_rearrange]
  rw [ch32_flip_single_bit e18 e17' e16' k hk, ch32_flip_single_bit e18 e17 e16 k hk]
  cases h16 : e16.getLsbD k <;> cases h16' : e16'.getLsbD k
  · -- e16[k] = false, e16'[k] = false: ch' unchanged, ch flips
    simp only [he17_1, he17'_0, ↓reduceIte, Bool.true_eq_false]
    rw [BitVec.sub_self, bv32_xor_single_bit_sub _ k hk, ch32_getLsbD e18 e17 e16 k hk, he17_1, h16]
    cases e18.getLsbD k <;> simp [BitVec.sub_eq_add_neg, BitVec.neg_neg]
  · -- e16[k] = false, e16'[k] = true: both ch' and ch flip in opposite directions
    simp only [he17_1, he17'_0, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    rw [bv32_xor_single_bit_sub _ k hk, bv32_xor_single_bit_sub _ k hk,
        ch32_getLsbD e18 e17' e16' k hk, ch32_getLsbD e18 e17 e16 k hk,
        he17_1, he17'_0, h16, h16']
    cases e18.getLsbD k <;> simp [BitVec.sub_eq_add_neg, BitVec.neg_neg]
  · -- e16[k] = true, e16'[k] = false (matches E17's -1 sign!): both unchanged!
    simp only [he17_1, he17'_0, ↓reduceIte]
    rw [BitVec.sub_self, BitVec.sub_self, BitVec.sub_self]
  · -- e16[k] = true, e16'[k] = true: ch' flips, ch unchanged
    simp only [he17_1, he17'_0, ↓reduceIte, Bool.false_eq_true]
    rw [BitVec.sub_self, bv32_xor_single_bit_sub _ k hk, ch32_getLsbD e18 e17' e16' k hk, he17'_0, h16']
    cases e18.getLsbD k <;> simp [BitVec.sub_eq_add_neg]

-- ============================================================================
-- THEOREM 2: Exact Bit-k Sign Dichotomy (k < 31)
-- ============================================================================

theorem k31_naf5_bit_sign_dichotomy
    (e18 e17 e17' e16 e16' : BitVec 32) (k : Nat) (hk : k < 31)
    (he17_1 : e17.getLsbD k = true) (he17'_0 : e17'.getLsbD k = false) :
    dCh19 (e18 ^^^ (1#32 <<< k)) e17 e17' e16 e16' = dCh19 e18 e17 e17' e16 e16' ↔
      (e16.getLsbD k = true ∧ e16'.getLsbD k = false) := by
  have hk32 : k < 32 := by omega
  have hform := dch19_flip_single_bit_formula e18 e17 e17' e16 e16' k hk32 he17_1 he17'_0
  constructor
  · intro heq
    rw [heq, BitVec.sub_self] at hform
    cases h16 : e16.getLsbD k <;> cases h16' : e16'.getLsbD k
    · simp only [h16, h16'] at hform
      cases hb : e18.getLsbD k <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hform
      · exact absurd hform.symm (bv32_neg_one_shl_ne_zero k hk32)
      · exact absurd hform.symm (bv32_one_shl_ne_zero k hk32)
    · simp only [h16, h16'] at hform
      cases hb : e18.getLsbD k <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hform
      · exact absurd hform.symm (bv32_neg_two_mul_one_shl_ne_zero k hk)
      · exact absurd hform.symm (bv32_two_mul_one_shl_ne_zero k hk)
    · exact ⟨rfl, rfl⟩
    · simp only [h16, h16'] at hform
      cases hb : e18.getLsbD k <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hform
      · exact absurd hform.symm (bv32_neg_one_shl_ne_zero k hk32)
      · exact absurd hform.symm (bv32_one_shl_ne_zero k hk32)
  · rintro ⟨h16, h16'⟩
    simp only [h16, h16'] at hform
    have hadd : dCh19 (e18 ^^^ (1#32 <<< k)) e17 e17' e16 e16' =
                (dCh19 (e18 ^^^ (1#32 <<< k)) e17 e17' e16 e16' - dCh19 e18 e17 e17' e16 e16') +
                dCh19 e18 e17 e17' e16 e16' := by
      rw [BitVec.sub_eq_add_neg]
      have hr : dCh19 (e18 ^^^ 1#32 <<< k) e17 e17' e16 e16' + -dCh19 e18 e17 e17' e16 e16' +
                  dCh19 e18 e17 e17' e16 e16' =
                dCh19 (e18 ^^^ 1#32 <<< k) e17 e17' e16 e16' +
                  (-dCh19 e18 e17 e17' e16 e16' + dCh19 e18 e17 e17' e16 e16') := by ac_rfl
      rw [hr, BitVec.add_comm (-_), bv_add_neg_self, BitVec.add_zero]
    rw [hadd, hform, BitVec.zero_add]

-- ============================================================================
-- THEOREM 3: K_31-NAF5+2 Exact dCh19 Invariance at Bits {0, 14}
-- ============================================================================

private theorem bool_lt_iff_true_false (a b : Bool) :
    (b.toNat < a.toNat) ↔ (a = true ∧ b = false) := by
  cases a <;> cases b <;> decide

theorem k31_naf5_plus2_dch19_invariance
    (e17 e17' e16 e16' e18 m : BitVec 32)
    (he17_sub : e17' - e17 = D_E17_NAF5)
    (he17_xor : e17' ^^^ e17 = X_E17_NAF5)
    (he16_x0  : (e16 ^^^ e16').getLsbD 0 = true)
    (he16_lt0 : (e16'.getLsbD 0).toNat < (e16.getLsbD 0).toNat)
    (he16_x14 : (e16 ^^^ e16').getLsbD 14 = true)
    (he16_lt14 : (e16'.getLsbD 14).toNat < (e16.getLsbD 14).toNat)
    (hm : m &&& ~~~M_PLUS2 = 0#32) :
    ch32 (e18 ^^^ m) e17  e16  = ch32 e18 e17  e16  ∧
    ch32 (e18 ^^^ m) e17' e16' = ch32 e18 e17' e16' ∧
    dCh19 (e18 ^^^ m) e17 e17' e16 e16' = dCh19 e18 e17 e17' e16 e16' := by
  have _ := he16_x0
  have _ := he16_x14
  have hsigns := k31_naf5_e17_unique_signs e17 e17' he17_sub he17_xor
  rcases hsigns with ⟨⟨h17_0, h17'_0⟩, _, ⟨h17_14, h17'_14⟩, _, _⟩
  rcases (bool_lt_iff_true_false _ _).mp he16_lt0 with ⟨h16_0, h16'_0⟩
  rcases (bool_lt_iff_true_false _ _).mp he16_lt14 with ⟨h16_14, h16'_14⟩
  have hm_only : ∀ i, i < 32 → i ≠ 0 → i ≠ 14 → m.getLsbD i = false := by
    intro i hi hne0 hne14
    have hmi := congrArg (fun v => v.getLsbD i) hm
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hmi
    have hmp : M_PLUS2.getLsbD i = false := by
      have hmp_eq : M_PLUS2 = (1#32 <<< 0) ^^^ (1#32 <<< 14) := by decide
      rw [hmp_eq, BitVec.getLsbD_xor, bv32_one_shl_getLsbD 0 i hi, bv32_one_shl_getLsbD 14 i hi]
      simp [hne0, hne14]
    rw [hmp] at hmi
    simpa using hmi
  have hchL : ch32 (e18 ^^^ m) e17 e16 = ch32 e18 e17 e16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h0 : i = 0
    · subst h0; rw [h17_0, h16_0]; cases e18.getLsbD 0 <;> cases m.getLsbD 0 <;> rfl
    · by_cases h14 : i = 14
      · subst h14; rw [h17_14, h16_14]; cases e18.getLsbD 14 <;> cases m.getLsbD 14 <;> rfl
      · rw [hm_only i hi h0 h14]; simp
  have hchR : ch32 (e18 ^^^ m) e17' e16' = ch32 e18 e17' e16' := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h0 : i = 0
    · subst h0; rw [h17'_0, h16'_0]; cases e18.getLsbD 0 <;> cases m.getLsbD 0 <;> rfl
    · by_cases h14 : i = 14
      · subst h14; rw [h17'_14, h16'_14]; cases e18.getLsbD 14 <;> cases m.getLsbD 14 <;> rfl
      · rw [hm_only i hi h0 h14]; simp
  exact ⟨hchL, hchR, by simp only [dCh19, hchL, hchR]⟩

-- ============================================================================
-- THEOREM 4: Exact 4x (+2.000b) `|e18_base|: 1 -> 4` Coset Expansion
-- ============================================================================

def plus2Coset (e18 : BitVec 32) : List (BitVec 32) :=
  [e18, e18 ^^^ (1#32 <<< 0), e18 ^^^ (1#32 <<< 14), e18 ^^^ M_PLUS2]

private theorem xor_ne_of_mask_ne (x m1 m2 : BitVec 32) (h : m1 ≠ m2) :
    x ^^^ m1 ≠ x ^^^ m2 := by
  intro heq
  apply h
  have := congrArg (fun v => x ^^^ v) heq
  have h1 : x ^^^ (x ^^^ m1) = m1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases m1.getLsbD i <;> rfl
  have h2 : x ^^^ (x ^^^ m2) = m2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases m2.getLsbD i <;> rfl
  rw [h1, h2] at this
  exact this

theorem plus2Coset_nodup (e18 : BitVec 32) :
    (plus2Coset e18).length = 4 ∧ (plus2Coset e18).Nodup := by
  refine ⟨rfl, ?_⟩
  have h01 : e18 ≠ e18 ^^^ (1#32 <<< 0) := by
    simpa [BitVec.xor_zero] using xor_ne_of_mask_ne e18 0#32 (1#32 <<< 0) (by decide)
  have h02 : e18 ≠ e18 ^^^ (1#32 <<< 14) := by
    simpa [BitVec.xor_zero] using xor_ne_of_mask_ne e18 0#32 (1#32 <<< 14) (by decide)
  have h03 : e18 ≠ e18 ^^^ M_PLUS2 := by
    simpa [BitVec.xor_zero] using xor_ne_of_mask_ne e18 0#32 M_PLUS2 (by decide)
  have h12 : e18 ^^^ (1#32 <<< 0) ≠ e18 ^^^ (1#32 <<< 14) :=
    xor_ne_of_mask_ne e18 (1#32 <<< 0) (1#32 <<< 14) (by decide)
  have h13 : e18 ^^^ (1#32 <<< 0) ≠ e18 ^^^ M_PLUS2 :=
    xor_ne_of_mask_ne e18 (1#32 <<< 0) M_PLUS2 (by decide)
  have h23 : e18 ^^^ (1#32 <<< 14) ≠ e18 ^^^ M_PLUS2 :=
    xor_ne_of_mask_ne e18 (1#32 <<< 14) M_PLUS2 (by decide)
  simp only [plus2Coset, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
             not_or, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩

theorem k31_naf5_plus2_exact_4x_expansion
    (e17 e17' e16 e16' e18 tgt : BitVec 32)
    (he17_sub : e17' - e17 = D_E17_NAF5)
    (he17_xor : e17' ^^^ e17 = X_E17_NAF5)
    (he16_x0  : (e16 ^^^ e16').getLsbD 0 = true)
    (he16_lt0 : (e16'.getLsbD 0).toNat < (e16.getLsbD 0).toNat)
    (he16_x14 : (e16 ^^^ e16').getLsbD 14 = true)
    (he16_lt14 : (e16'.getLsbD 14).toNat < (e16.getLsbD 14).toNat)
    (hhit : dCh19 e18 e17 e17' e16 e16' = tgt) :
    ((plus2Coset e18).filter (fun x => dCh19 x e17 e17' e16 e16' == tgt)).length = 4 := by
  have hm0  := (k31_naf5_plus2_dch19_invariance e17 e17' e16 e16' e18 (1#32 <<< 0)
                  he17_sub he17_xor he16_x0 he16_lt0 he16_x14 he16_lt14 (by decide)).2.2
  have hm14 := (k31_naf5_plus2_dch19_invariance e17 e17' e16 e16' e18 (1#32 <<< 14)
                  he17_sub he17_xor he16_x0 he16_lt0 he16_x14 he16_lt14 (by decide)).2.2
  have hm014 := (k31_naf5_plus2_dch19_invariance e17 e17' e16 e16' e18 M_PLUS2
                  he17_sub he17_xor he16_x0 he16_lt0 he16_x14 he16_lt14 (by decide)).2.2
  simp only [plus2Coset, List.filter_cons, List.filter_nil, hm0, hm14, hm014, hhit,
             beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_nil]

theorem k31_naf5_baseline_exact_1x_pinned
    (e17 e17' e16 e16' e18 tgt : BitVec 32)
    (he17_sub : e17' - e17 = D_E17_NAF5)
    (he17_xor : e17' ^^^ e17 = X_E17_NAF5)
    (he16_x0  : (e16 ^^^ e16').getLsbD 0 = false)
    (he16_x14 : (e16 ^^^ e16').getLsbD 14 = false)
    (hhit : dCh19 e18 e17 e17' e16 e16' = tgt) :
    ((plus2Coset e18).filter (fun x => dCh19 x e17 e17' e16 e16' == tgt)).length = 1 := by
  have hsigns := k31_naf5_e17_unique_signs e17 e17' he17_sub he17_xor
  rcases hsigns with ⟨⟨h17_0, h17'_0⟩, _, ⟨h17_14, h17'_14⟩, _, _⟩
  have h16_eq0 : e16'.getLsbD 0 = e16.getLsbD 0 := by
    rw [BitVec.getLsbD_xor] at he16_x0
    cases h1 : e16.getLsbD 0 <;> cases h2 : e16'.getLsbD 0 <;> simp_all
  have h16_eq14 : e16'.getLsbD 14 = e16.getLsbD 14 := by
    rw [BitVec.getLsbD_xor] at he16_x14
    cases h1 : e16.getLsbD 14 <;> cases h2 : e16'.getLsbD 14 <;> simp_all
  have hd0 := dch19_flip_single_bit_formula e18 e17 e17' e16 e16' 0 (by omega) h17_0 h17'_0
  have hd14 := dch19_flip_single_bit_formula e18 e17 e17' e16 e16' 14 (by omega) h17_14 h17'_14
  have hne0 : dCh19 (e18 ^^^ (1#32 <<< 0)) e17 e17' e16 e16' ≠ tgt := by
    intro heq
    rw [heq, hhit, BitVec.sub_self, h16_eq0] at hd0
    cases h16v : e16.getLsbD 0 <;> cases hb : e18.getLsbD 0 <;>
      simp only [h16v, hb, ↓reduceIte, Bool.false_eq_true] at hd0 <;>
      exact absurd hd0 (by decide)
  have hne14 : dCh19 (e18 ^^^ (1#32 <<< 14)) e17 e17' e16 e16' ≠ tgt := by
    intro heq
    rw [heq, hhit, BitVec.sub_self, h16_eq14] at hd14
    cases h16v : e16.getLsbD 14 <;> cases hb : e18.getLsbD 14 <;>
      simp only [h16v, hb, ↓reduceIte, Bool.false_eq_true] at hd14 <;>
      exact absurd hd14 (by decide)
  have hne014 : dCh19 (e18 ^^^ M_PLUS2) e17 e17' e16 e16' ≠ tgt := by
    intro heq
    have hm_split : e18 ^^^ M_PLUS2 = (e18 ^^^ (1#32 <<< 0)) ^^^ (1#32 <<< 14) := by
      have hm_eq : M_PLUS2 = (1#32 <<< 0) ^^^ (1#32 <<< 14) := by decide
      rw [hm_eq, BitVec.xor_assoc]
    have hd14_b := dch19_flip_single_bit_formula (e18 ^^^ (1#32 <<< 0)) e17 e17' e16 e16' 14 (by omega) h17_14 h17'_14
    have hbit14 : (e18 ^^^ (1#32 <<< 0)).getLsbD 14 = e18.getLsbD 14 := by
      rw [BitVec.getLsbD_xor, bv32_one_shl_getLsbD 0 14 (by omega)]
      simp
    rw [← hm_split, heq, hbit14] at hd14_b
    have hsum : (tgt - dCh19 (e18 ^^^ (1#32 <<< 0)) e17 e17' e16 e16') +
                (dCh19 (e18 ^^^ (1#32 <<< 0)) e17 e17' e16 e16' - dCh19 e18 e17 e17' e16 e16') = 0#32 := by
      rw [hhit]
      simp only [BitVec.sub_eq_add_neg]
      have hr : (tgt + -dCh19 (e18 ^^^ 1#32 <<< 0) e17 e17' e16 e16') +
                (dCh19 (e18 ^^^ 1#32 <<< 0) e17 e17' e16 e16' + -tgt) =
                (tgt + -tgt) +
                (-dCh19 (e18 ^^^ 1#32 <<< 0) e17 e17' e16 e16' + dCh19 (e18 ^^^ 1#32 <<< 0) e17 e17' e16 e16') := by
        ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_comm (-_), bv_add_neg_self, BitVec.add_zero]
    rw [hd14_b, hd0, h16_eq0, h16_eq14] at hsum
    cases h16_0v : e16.getLsbD 0 <;>
    cases h16_14v : e16.getLsbD 14 <;>
    cases hb0 : e18.getLsbD 0 <;>
    cases hb14 : e18.getLsbD 14 <;>
    simp only [h16_0v, h16_14v, hb0, hb14, ↓reduceIte, Bool.false_eq_true] at hsum <;>
    exact absurd hsum (by decide)
  have hbeq0 : (dCh19 (e18 ^^^ (1#32 <<< 0)) e17 e17' e16 e16' == tgt) = false :=
    beq_false_of_ne hne0
  have hbeq14 : (dCh19 (e18 ^^^ (1#32 <<< 14)) e17 e17' e16 e16' == tgt) = false :=
    beq_false_of_ne hne14
  have hbeq014 : (dCh19 (e18 ^^^ M_PLUS2) e17 e17' e16 e16' == tgt) = false :=
    beq_false_of_ne hne014
  simp only [plus2Coset, List.filter_cons, List.filter_nil, hhit, beq_self_eq_true,
             hbeq0, hbeq14, hbeq014, ↓reduceIte, Bool.false_eq_true,
             List.length_cons, List.length_nil]

-- ============================================================================
-- Pure-kernel axiom audit (only standard Lean core axioms; 0 sorry / 0 custom)
-- ============================================================================

#print axioms k31_naf5_e17_unique_signs
#print axioms dch19_flip_single_bit_formula
#print axioms k31_naf5_bit_sign_dichotomy
#print axioms k31_naf5_plus2_dch19_invariance
#print axioms plus2Coset_nodup
#print axioms k31_naf5_plus2_exact_4x_expansion
#print axioms k31_naf5_baseline_exact_1x_pinned

end K31Naf5Plus2TailLaw
