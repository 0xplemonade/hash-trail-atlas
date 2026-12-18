/-
Wild12_B31_W11W12_Opt.lean
Pure-kernel Lean 4 formalization of the b=31 (K_31-CF3) (dW[11], dW[12]) schedule space:

  1. Universal BitVec XOR-Subtraction Identity (`bv_xor_sub_eq_sub_double_and`, `b31_add_msb_eq_xor`):
     For ALL `y, m : BitVec w`, `(y ^^^ m) - y = m - ((y &&& m) + (y &&& m))`,
     and on b=31 `w + 0x80000000#32 = w ^^^ 0x80000000#32` identically (zero carries).
  2. Exact 8-Value W[17] `ds0`/`ds1` Image Theorem (`b31_w17_ds1_exact_8_values`, `b31_w17_ds1_add_exact_8_values`):
     Subject to `s0(W17 ^^^ 0x80000000) - s0(W17) = 0x10ffe000`, the modular difference
     `dW[12] = -(s1(W17 ^^^ 0x80000000) - s1(W17))` takes EXACTLY the 8 values
       `{0xffdfb000, 0xffdfd000, 0xffe03000, 0xffe05000, 0x001fb000, 0x001fd000, 0x00203000, 0x00205000}`
     and ALL 8 are reachable.
  3. Universal Exact GF(2) Affine Characterization & 2^26 Parameterization of W[17]
     (`b31_w17_affine_iff_all8`, `b31_w17_exact_26free_bijection`,
      `b31_w17_winner_00203000_iff`, `b31_w17_baseline_ffdfd000_iff`):
     For EVERY one of the 8 valid `dW[12]` values, the joint `(ds0, ds1)` constraint on `W[17]`
     is equivalent (`↔`) to 6 linearly independent pure-XOR equations with private pivot bits
     `{16, 27, 3, 29, 1, 6}`, establishing an explicit bijection with the 26 free bits (`|W17| = 2^26`).
  4. Commutator Intersection Law, Zero-Carry W[16] 512-Image & NAF-Weight Rigidity Theorem
     (`b31_commutator_mask_identity`, `b31_w16_zc_image_512_exact`,
      `b31_zc_naf_rigidity_theorem`, `b31_double_fiber_w12_64_iff`):
     - `s1(0x11002000) = s0(0x00205000) = 0x14044aa8` (hw = 9, all bit gaps >= 2).
     - Every zero-carry W[16] (`(W16 + 0xef002000) ^^^ W16 = 0x11002000`) maps into the
       512-element set `SignedSpan(0x14044aa8)`, and EVERY one of the 512 × 8 = 4,096
       zero-carry `(dW[11], dW[12])` pairs has rigid exact `naf(dW[11]) + naf(dW[12]) = 9 + 3 = 12`!
     - Exactly 64 / 512 zero-carry `dW[11]` values intersect `SignedSpan(s0(0x00203000)) = SignedSpan(0x0c044668)`,
       unlocking TWO disjoint `2^20` pure-XOR W[12] fibers (`2^21` zero-carry W[12] solutions)
       on all 4 Type-A `dW[12] ∈ {0xffdfd000, 0xffe03000, 0x001fd000, 0x00203000}`.
  5. Exact GF(2) Affine Soundness & Equivalence (`↔`) on W[16] and BOTH Disjoint W[12] Fibers
     for the Global #1 Winner `(dW[11]=0x0bfbc668, dW[12]=0x00203000)` (plus carry-branch `dx=0x33006000`
     witness proving `|W[16]| > 2^17`) AND for Baseline `(dW[11]=0x0c03b9a8, dW[12]=0xffdfd000)`.

Verification policy:
  - Pure Lean 4 kernel proofs ONLY (NO sorry, NO bv_decide, NO native_decide,
    NO custom axioms, NO maxRecDepth overrides).
  - Checked via `#print axioms` on every public theorem.
-/

namespace Wild12B31W11W12Opt

-- ============================================================================
-- Exact FIPS-180-4 SHA-256 32-bit Primitives (Pure Kernel)
-- ============================================================================

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def s0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

/-- Computable NAF weight of an unsigned integer with bounded fuel `k`. -/
def nafWeightAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n =>
      if n % 2 = 1 then
        let m4 := n % 4
        let n' := if m4 = 1 then (n - 1) / 2 else (n + 1) / 2
        1 + nafWeightAux fuel n'
      else
        nafWeightAux fuel (n / 2)

/-- Exact signed 32-bit modular NAF weight `min(NAF(x), NAF(-x mod 2^32))`. -/
def nafWeight32 (x : BitVec 32) : Nat :=
  let a := nafWeightAux 34 x.toNat
  let b := nafWeightAux 34 (-x).toNat
  if a ≤ b then a else b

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

/-- Universal exact XOR-subtraction identity for ALL bitwidths and ALL masks `m`:
    `(y ^^^ m) - y = m - ((y &&& m) + (y &&& m))`. -/
theorem bv_xor_sub_eq_sub_double_and {w : Nat} (y m : BitVec w) :
    (y ^^^ m) - y = m - ((y &&& m) + (y &&& m)) := by
  let u := y &&& ~~~m
  let v := y &&& m
  have hy : y = u + v := bitvec_split_mask y m
  have hsubv : v &&& m = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [v, BitVec.getLsbD_and]
    cases y.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hdisj_u : u &&& (v ^^^ m) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, v, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases y.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hxor_u : u ^^^ (v ^^^ m) = y ^^^ m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, v, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases y.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hym : y ^^^ m = u + (v ^^^ m) := by
    rw [← hxor_u, bitvec_add_xor_disjoint u (v ^^^ m) hdisj_u]
  have hvx : v ^^^ m = m - v := bv_submask_xor_eq_sub v m hsubv
  have hsub : u + (m - v) - (u + v) = m - (v + v) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    have hre : u + (m + -v) + (-u + -v) = (u + -u) + (m + (-v + -v)) := by ac_rfl
    rw [hre, bv_add_neg_self, BitVec.zero_add]
  rw [hym, hvx]
  have hgoal : u + (m - v) - y = u + (m - v) - (u + v) := congrArg (u + (m - v) - ·) hy
  exact hgoal.trans hsub

/-- Exact b=31 MSB addition-equals-XOR law: adding `0x80000000` NEVER carries! -/
theorem b31_add_msb_eq_xor (w : BitVec 32) :
    w + 0x80000000#32 = w ^^^ 0x80000000#32 := by
  have h := bv_xor_sub_eq_sub_double_and w 0x80000000#32
  have h2 : (w &&& 0x80000000#32) + (w &&& 0x80000000#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have hcases : w &&& 0x80000000#32 = 0#32 ∨ w &&& 0x80000000#32 = 0x80000000#32 := by
      cases hw31 : w.getLsbD 31
      · left
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases h31 : i = 31
        · subst h31; rw [hw31]; decide
        · have hm : (0x80000000#32).getLsbD i = false := by
            have hall : ∀ j : Fin 32, j.val ≠ 31 → (0x80000000#32).getLsbD j.val = false := by decide
            exact hall ⟨i, hi⟩ h31
          simp [hm]
      · right
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and]
        by_cases h31 : i = 31
        · subst h31; rw [hw31]; decide
        · have hm : (0x80000000#32).getLsbD i = false := by
            have hall : ∀ j : Fin 32, j.val ≠ 31 → (0x80000000#32).getLsbD j.val = false := by decide
            exact hall ⟨i, hi⟩ h31
          simp [hm]
    rcases hcases with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [h2, BitVec.sub_zero] at h
  have h3 := congrArg (· + w) h
  rw [bv_sub_add_cancel, BitVec.add_comm] at h3
  exact h3.symm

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

/-- Universal exact mask-subtraction bijection for any mask `m` with MSB = 0:
    given submask `y0 &&& m = y0`, `(y ^^^ m) - y = m - (y0 + y0)` iff `y &&& m = y0`. -/
theorem bv_xor_sub_eq_iff {w : Nat} (hw : 0 < w) (y m y0 : BitVec w)
    (hsub0 : y0 &&& m = y0) (hmsb : m.getLsbD (w - 1) = false) :
    (y ^^^ m) - y = m - (y0 + y0) ↔ y &&& m = y0 := by
  rw [bv_xor_sub_eq_sub_double_and]
  constructor
  · intro heq
    have hdouble : (y &&& m) + (y &&& m) = y0 + y0 := by
      have h1 := congrArg (fun t => m - t) heq
      have hsub_sub : ∀ a b : BitVec w, a - (a - b) = b := by
        intro a b
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        have hr : a + (-a + b) = (a + -a) + b := by ac_rfl
        rw [hr, bv_add_neg_self, BitVec.zero_add]
      rw [hsub_sub, hsub_sub] at h1
      exact h1
    have hmsb_v : (y &&& m).getLsbD (w - 1) = false := by
      simp [BitVec.getLsbD_and, hmsb]
    have hmsb_0 : y0.getLsbD (w - 1) = false := by
      have h0i := congrArg (fun u => u.getLsbD (w - 1)) hsub0
      simp only [BitVec.getLsbD_and, hmsb, Bool.and_false] at h0i
      exact h0i.symm
    have hv_lt := bv_toNat_lt_half_of_msb_false hw (y &&& m) hmsb_v
    have h0_lt := bv_toNat_lt_half_of_msb_false hw y0 hmsb_0
    have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_split hw
    have hnat := congrArg BitVec.toNat hdouble
    simp only [BitVec.toNat_add] at hnat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    apply BitVec.eq_of_toNat_eq
    omega
  · intro hv; rw [hv]

/-- Universal exact mask-addition bijection: `(y + (m - (y0 + y0))) ^^^ y = m ↔ y &&& m = y0`. -/
theorem bv_add_xor_eq_iff {w : Nat} (hw : 0 < w) (y m y0 : BitVec w)
    (hsub0 : y0 &&& m = y0) (hmsb : m.getLsbD (w - 1) = false) :
    (y + (m - (y0 + y0))) ^^^ y = m ↔ y &&& m = y0 := by
  have hcancel : ∀ a : BitVec w, (a ^^^ y) ^^^ y = a := by
    intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hcomm : m ^^^ y = y ^^^ m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]; cases m.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [← bv_xor_sub_eq_iff hw y m y0 hsub0 hmsb]
  constructor
  · intro h
    have h1 := congrArg (· ^^^ y) h
    rw [hcancel, hcomm] at h1
    have h2 := congrArg (· - y) h1
    rw [BitVec.add_comm y, bv_add_sub_cancel] at h2
    exact h2.symm
  · intro h
    have h1 := congrArg (· + y) h
    rw [bv_sub_add_cancel, BitVec.add_comm] at h1
    rw [← h1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]; cases y.getLsbD i <;> cases m.getLsbD i <;> rfl

-- ============================================================================
-- Bit-level linearity of s0_32 and s1_32
-- ============================================================================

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
            have hne0 := beq_false_of_ne e0; have hne1 := beq_false_of_ne e1
            have hne2 := beq_false_of_ne e2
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

-- ============================================================================
-- PART 1: Exact 8-Value W[17] `ds0`/`ds1` Image Theorem on b=31
-- ============================================================================

def dw12Submask (b12 b14 b21 : Bool) : BitVec 32 :=
  (if b12 then 0x00001000#32 else 0#32) |||
  (if b14 then 0x00004000#32 else 0#32) |||
  (if b21 then 0x00200000#32 else 0#32)

def dw12FromBits (b12 b14 b21 : Bool) : BitVec 32 :=
  -(0x00205000#32 - (dw12Submask b12 b14 b21 + dw12Submask b12 b14 b21))

def dw12FromIdx (j : Fin 8) : BitVec 32 :=
  dw12FromBits ((j.val % 2) == 1) (((j.val / 2) % 2) == 1) (((j.val / 4) % 2) == 1)

def isValidDW12 (d : BitVec 32) : Prop :=
  d = 0xffdfb000#32 ∨ d = 0xffdfd000#32 ∨ d = 0xffe03000#32 ∨ d = 0xffe05000#32 ∨
  d = 0x001fb000#32 ∨ d = 0x001fd000#32 ∨ d = 0x00203000#32 ∨ d = 0x00205000#32

private theorem and_00205000_eq_submask (y : BitVec 32) :
    y &&& 0x00205000#32 = dw12Submask (y.getLsbD 12) (y.getLsbD 14) (y.getLsbD 21) := by
  have hmask : ∀ i : Fin 32, (0x00205000#32).getLsbD i.val =
      (i.val == 12 || i.val == 14 || i.val == 21) := by decide
  have hsub : ∀ b12 b14 b21 : Bool,
      dw12Submask b12 b14 b21 &&& 0x00205000#32 = dw12Submask b12 b14 b21 := by decide
  have hbits : ∀ b12 b14 b21 : Bool,
      (dw12Submask b12 b14 b21).getLsbD 12 = b12 ∧
      (dw12Submask b12 b14 b21).getLsbD 14 = b14 ∧
      (dw12Submask b12 b14 b21).getLsbD 21 = b21 := by decide
  rw [bv32_and_eq_iff_bits_3 y 0x00205000#32 _ 12 14 21 (by decide) (by decide) (by decide)
      hmask (hsub _ _ _)]
  have hb := hbits (y.getLsbD 12) (y.getLsbD 14) (y.getLsbD 21)
  exact ⟨hb.1.symm, hb.2.1.symm, hb.2.2.symm⟩

private theorem s0_msb_eq : s0_32 0x80000000#32 = 0x11002000#32 := by decide
private theorem s1_msb_eq : s1_32 0x80000000#32 = 0x00205000#32 := by decide

/-- Exact W[17] `ds1` formula for ANY `w : BitVec 32`:
    `-(s1(w ^^^ 0x80000000) - s1(w))` is uniquely determined by the 3 bits `(12, 14, 21)` of `s1(w)`. -/
theorem b31_w17_ds1_formula (w : BitVec 32) :
    -(s1_32 (w ^^^ 0x80000000#32) - s1_32 w) =
      dw12FromBits ((s1_32 w).getLsbD 12) ((s1_32 w).getLsbD 14) ((s1_32 w).getLsbD 21) := by
  rw [s1_32_xor, s1_msb_eq, bv_xor_sub_eq_sub_double_and, and_00205000_eq_submask]
  rfl

/-- Exact 8-value image theorem for `W[17]` on `b = 31` (`s0(W17 ^^^ 2^31) - s0(W17) = 0x10ffe000`):
    `dW[12] = -(s1(W17 ^^^ 2^31) - s1(W17))` is reachable IF AND ONLY IF `dW[12]` is one of
    the 8 exact values `{0xffdfb000, 0xffdfd000, 0xffe03000, 0xffe05000, 0x001fb000, 0x001fd000, 0x00203000, 0x00205000}`. -/
theorem b31_w17_ds1_exact_8_values (dW12 : BitVec 32) :
    (∃ w : BitVec 32,
        s0_32 (w ^^^ 0x80000000#32) - s0_32 w = 0x10ffe000#32 ∧
        -(s1_32 (w ^^^ 0x80000000#32) - s1_32 w) = dW12) ↔
    isValidDW12 dW12 := by
  constructor
  · rintro ⟨w, _, h1⟩
    rw [b31_w17_ds1_formula] at h1
    rw [← h1]
    have hall : ∀ b12 b14 b21 : Bool, isValidDW12 (dw12FromBits b12 b14 b21) := by
      intro b12 b14 b21
      cases b12 <;> cases b14 <;> cases b21 <;>
        simp [isValidDW12, dw12FromBits, dw12Submask]
    exact hall _ _ _
  · intro hvalid
    rcases hvalid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0x00010000#32, by decide⟩
    · exact ⟨0x20010000#32, by decide⟩
    · exact ⟨0x00010002#32, by decide⟩
    · exact ⟨0x20010002#32, by decide⟩
    · exact ⟨0x00010040#32, by decide⟩
    · exact ⟨0x20010040#32, by decide⟩
    · exact ⟨0x00010042#32, by decide⟩
    · exact ⟨0x20010042#32, by decide⟩

/-- Modular-addition form (`w + 0x80000000`) of the exact 8-value `W[17]` image theorem. -/
theorem b31_w17_ds1_add_exact_8_values (dW12 : BitVec 32) :
    (∃ w : BitVec 32,
        s0_32 (w + 0x80000000#32) - s0_32 w = 0x10ffe000#32 ∧
        -(s1_32 (w + 0x80000000#32) - s1_32 w) = dW12) ↔
    isValidDW12 dW12 := by
  simp only [b31_add_msb_eq_xor]
  exact b31_w17_ds1_exact_8_values dW12

-- ============================================================================
-- PART 2: Universal Exact GF(2) Affine Characterization & 2^26 Bijection of W[17]
-- ============================================================================

/-- Exact 6-equation GF(2) affine predicate on `W[17]` for arbitrary `(b12, b14, b21)`. -/
def w17AffinePred (b12 b14 b21 : Bool) (w : BitVec 32) : Prop :=
  (w.getLsbD 20 ^^ w.getLsbD 31 ^^ w.getLsbD 16) = true ∧
  (w.getLsbD 31 ^^ w.getLsbD 10 ^^ w.getLsbD 27) = false ∧
  (w.getLsbD 3  ^^ w.getLsbD 14 ^^ w.getLsbD 31) = false ∧
  (w.getLsbD 29 ^^ w.getLsbD 31 ^^ w.getLsbD 22) = b12 ∧
  (w.getLsbD 31 ^^ w.getLsbD 1  ^^ w.getLsbD 24) = b14 ∧
  (w.getLsbD 6  ^^ w.getLsbD 8  ^^ w.getLsbD 31) = b21

/-- Universal exact `↔` GF(2) affine characterization of `W[17]` for ALL 8 valid `dW[12]` values. -/
theorem b31_w17_affine_iff_all8 (b12 b14 b21 : Bool) (w : BitVec 32) :
    (s0_32 (w + 0x80000000#32) - s0_32 w = 0x10ffe000#32 ∧
     -(s1_32 (w + 0x80000000#32) - s1_32 w) = dw12FromBits b12 b14 b21) ↔
    w17AffinePred b12 b14 b21 w := by
  rw [b31_add_msb_eq_xor, s0_32_xor, s0_msb_eq, s1_32_xor, s1_msb_eq]
  have hs0 : (s0_32 w ^^^ 0x11002000#32) - s0_32 w = 0x10ffe000#32 ↔
      s0_32 w &&& 0x11002000#32 = 0x00002000#32 := by
    have hconst : (0x10ffe000#32 : BitVec 32) = 0x11002000#32 - (0x00002000#32 + 0x00002000#32) := by decide
    rw [hconst]
    exact bv_xor_sub_eq_iff (by decide) (s0_32 w) 0x11002000#32 0x00002000#32 (by decide) (by decide)
  have hs1 : -((s1_32 w ^^^ 0x00205000#32) - s1_32 w) = dw12FromBits b12 b14 b21 ↔
      s1_32 w &&& 0x00205000#32 = dw12Submask b12 b14 b21 := by
    have hneg : ∀ a b : BitVec 32, -a = -b ↔ a = b := by
      intro a b; constructor
      · intro h; have h2 := congrArg (-·) h; simpa [BitVec.neg_neg] using h2
      · intro h; rw [h]
    dsimp only [dw12FromBits]
    rw [hneg]
    have hsub : ∀ x y z : Bool, dw12Submask x y z &&& 0x00205000#32 = dw12Submask x y z := by decide
    exact bv_xor_sub_eq_iff (by decide) (s1_32 w) 0x00205000#32 (dw12Submask b12 b14 b21)
      (hsub b12 b14 b21) (by decide)
  rw [hs0, hs1]
  have hm0 : ∀ i : Fin 32, (0x11002000#32).getLsbD i.val = (i.val == 13 || i.val == 24 || i.val == 28) := by decide
  have hm1 : ∀ i : Fin 32, (0x00205000#32).getLsbD i.val = (i.val == 12 || i.val == 14 || i.val == 21) := by decide
  have hsub1 : ∀ x y z : Bool, dw12Submask x y z &&& 0x00205000#32 = dw12Submask x y z := by decide
  have hb1 : ∀ x y z : Bool,
      (dw12Submask x y z).getLsbD 12 = x ∧
      (dw12Submask x y z).getLsbD 14 = y ∧
      (dw12Submask x y z).getLsbD 21 = z := by decide
  rw [bv32_and_eq_iff_bits_3 (s0_32 w) 0x11002000#32 0x00002000#32 13 24 28
        (by decide) (by decide) (by decide) hm0 (by decide),
      bv32_and_eq_iff_bits_3 (s1_32 w) 0x00205000#32 (dw12Submask b12 b14 b21) 12 14 21
        (by decide) (by decide) (by decide) hm1 (hsub1 b12 b14 b21)]
  rw [s0_32_getLsbD w 13 (by decide), s0_32_getLsbD w 24 (by decide), s0_32_getLsbD w 28 (by decide),
      s1_32_getLsbD w 12 (by decide), s1_32_getLsbD w 14 (by decide), s1_32_getLsbD w 21 (by decide)]
  have hhb := hb1 b12 b14 b21
  rw [hhb.1, hhb.2.1, hhb.2.2]
  have hr0 : (0x00002000#32).getLsbD 13 = true := by decide
  have hr1 : (0x00002000#32).getLsbD 24 = false := by decide
  have hr2 : (0x00002000#32).getLsbD 28 = false := by decide
  rw [hr0, hr1, hr2]
  dsimp only [w17AffinePred]
  have ha : ∀ A B C D E F : Prop, ((A ∧ B ∧ C) ∧ (D ∧ E ∧ F)) ↔ (A ∧ B ∧ C ∧ D ∧ E ∧ F) := by
    intro A B C D E F
    exact ⟨fun ⟨⟨a, b, c⟩, d, e, f⟩ => ⟨a, b, c, d, e, f⟩,
           fun ⟨a, b, c, d, e, f⟩ => ⟨⟨a, b, c⟩, d, e, f⟩⟩
  exact ha _ _ _ _ _ _

/-- Mask of the 6 linearly independent private pivot bits `{1, 3, 6, 16, 27, 29}` of `W[17]`. -/
def w17PivotMask : BitVec 32 := 0x2801004a#32

/-- Explicit reconstruction of `W[17]` from the 26 free bits `u` (`u &&& w17PivotMask = 0`). -/
def w17SolveFromFree (b12 b14 b21 : Bool) (u : BitVec 32) : BitVec 32 :=
  let base := u &&& ~~~w17PivotMask
  let p16 := !(base.getLsbD 20 ^^ base.getLsbD 31)
  let p27 := base.getLsbD 31 ^^ base.getLsbD 10
  let p3  := base.getLsbD 14 ^^ base.getLsbD 31
  let p29 := b12 ^^ base.getLsbD 31 ^^ base.getLsbD 22
  let p1  := b14 ^^ base.getLsbD 31 ^^ base.getLsbD 24
  let p6  := b21 ^^ base.getLsbD 8  ^^ base.getLsbD 31
  base |||
    (if p16 then 0x00010000#32 else 0#32) |||
    (if p27 then 0x08000000#32 else 0#32) |||
    (if p3  then 0x00000008#32 else 0#32) |||
    (if p29 then 0x20000000#32 else 0#32) |||
    (if p1  then 0x00000002#32 else 0#32) |||
    (if p6  then 0x00000040#32 else 0#32)

/-- Exact 2^26 free-bit bijection theorem for `W[17]` across ALL 8 valid `dW[12]` values:
    1. For every `u`, `w17SolveFromFree b12 b14 b21 u` satisfies `w17AffinePred b12 b14 b21`.
    2. Projecting onto the 26 free bits (`· &&& ~~~w17PivotMask`) is a left inverse on all free-bit words.
    3. Every solution `w` of `w17AffinePred b12 b14 b21` is uniquely recovered by `w17SolveFromFree b12 b14 b21 w`.
    Hence `|W[17]| = 2^26 = 67,108,864` identically for every one of the 8 `dW[12]` values. -/
theorem b31_w17_exact_26free_bijection (b12 b14 b21 : Bool) :
    (∀ u : BitVec 32, w17AffinePred b12 b14 b21 (w17SolveFromFree b12 b14 b21 u)) ∧
    (∀ u : BitVec 32, u &&& w17PivotMask = 0#32 →
        w17SolveFromFree b12 b14 b21 u &&& ~~~w17PivotMask = u) ∧
    (∀ w : BitVec 32, w17AffinePred b12 b14 b21 w →
        w17SolveFromFree b12 b14 b21 w = w) := by
  have hbit_base : ∀ (u : BitVec 32) (j : Nat), (j = 20 ∨ j = 31 ∨ j = 10 ∨ j = 14 ∨ j = 22 ∨ j = 24 ∨ j = 8) →
      (u &&& ~~~w17PivotMask).getLsbD j = u.getLsbD j := by
    intro u j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h : (~~~w17PivotMask).getLsbD 20 = true := by decide
      rw [BitVec.getLsbD_and, h, Bool.and_true]
    · have h : (~~~w17PivotMask).getLsbD 31 = true := by decide
      rw [BitVec.getLsbD_and, h, Bool.and_true]
    · have h : (~~~w17PivotMask).getLsbD 10 = true := by decide
      rw [BitVec.getLsbD_and, h, Bool.and_true]
    · have h : (~~~w17PivotMask).getLsbD 14 = true := by decide
      rw [BitVec.getLsbD_and, h, Bool.and_true]
    · have h : (~~~w17PivotMask).getLsbD 22 = true := by decide
      rw [BitVec.getLsbD_and, h, Bool.and_true]
    · have h : (~~~w17PivotMask).getLsbD 24 = true := by decide
      rw [BitVec.getLsbD_and, h, Bool.and_true]
    · have h : (~~~w17PivotMask).getLsbD 8 = true := by decide
      rw [BitVec.getLsbD_and, h, Bool.and_true]
  have hpiv_mask : ∀ i : Fin 32, w17PivotMask.getLsbD i.val =
      (i.val == 1 || i.val == 3 || i.val == 6 || i.val == 16 || i.val == 27 || i.val == 29) := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro u
    dsimp only [w17AffinePred, w17SolveFromFree]
    have hget : ∀ (b : BitVec 32) (p16 p27 p3 p29 p1 p6 : Bool) (i : Nat), i < 32 →
        (b ||| (if p16 then 0x00010000#32 else 0#32) |||
               (if p27 then 0x08000000#32 else 0#32) |||
               (if p3  then 0x00000008#32 else 0#32) |||
               (if p29 then 0x20000000#32 else 0#32) |||
               (if p1  then 0x00000002#32 else 0#32) |||
               (if p6  then 0x00000040#32 else 0#32)).getLsbD i =
        (b.getLsbD i || (i == 16 && p16) || (i == 27 && p27) || (i == 3 && p3) ||
         (i == 29 && p29) || (i == 1 && p1) || (i == 6 && p6)) := by
      intro b p16 p27 p3 p29 p1 p6 i hi
      simp only [BitVec.getLsbD_or]
      have hc : ∀ (p : Bool) (k : Nat) (c : BitVec 32),
          (∀ j : Fin 32, c.getLsbD j.val = (j.val == k)) →
          (if p then c else 0#32).getLsbD i = ((i == k) && p) := by
        intro p k c hc
        cases p
        · simp
        · simp [hc ⟨i, hi⟩]
      rw [hc p16 16 0x00010000#32 (by decide),
          hc p27 27 0x08000000#32 (by decide),
          hc p3  3  0x00000008#32 (by decide),
          hc p29 29 0x20000000#32 (by decide),
          hc p1  1  0x00000002#32 (by decide),
          hc p6  6  0x00000040#32 (by decide)]
    have hz : ∀ j : Nat, (j = 16 ∨ j = 27 ∨ j = 3 ∨ j = 29 ∨ j = 1 ∨ j = 6) →
        (u &&& ~~~w17PivotMask).getLsbD j = false := by
      intro j hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · have h : (~~~w17PivotMask).getLsbD 16 = false := by decide
        rw [BitVec.getLsbD_and, h, Bool.and_false]
      · have h : (~~~w17PivotMask).getLsbD 27 = false := by decide
        rw [BitVec.getLsbD_and, h, Bool.and_false]
      · have h : (~~~w17PivotMask).getLsbD 3 = false := by decide
        rw [BitVec.getLsbD_and, h, Bool.and_false]
      · have h : (~~~w17PivotMask).getLsbD 29 = false := by decide
        rw [BitVec.getLsbD_and, h, Bool.and_false]
      · have h : (~~~w17PivotMask).getLsbD 1 = false := by decide
        rw [BitVec.getLsbD_and, h, Bool.and_false]
      · have h : (~~~w17PivotMask).getLsbD 6 = false := by decide
        rw [BitVec.getLsbD_and, h, Bool.and_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hget _ _ _ _ _ _ _ 20 (by decide), hget _ _ _ _ _ _ _ 31 (by decide), hget _ _ _ _ _ _ _ 16 (by decide),
          hz 16 (by simp)]
      cases (u &&& ~~~w17PivotMask).getLsbD 20 <;> cases (u &&& ~~~w17PivotMask).getLsbD 31 <;> rfl
    · rw [hget _ _ _ _ _ _ _ 31 (by decide), hget _ _ _ _ _ _ _ 10 (by decide), hget _ _ _ _ _ _ _ 27 (by decide),
          hz 27 (by simp)]
      cases (u &&& ~~~w17PivotMask).getLsbD 31 <;> cases (u &&& ~~~w17PivotMask).getLsbD 10 <;> rfl
    · rw [hget _ _ _ _ _ _ _ 3 (by decide), hget _ _ _ _ _ _ _ 14 (by decide), hget _ _ _ _ _ _ _ 31 (by decide),
          hz 3 (by simp)]
      cases (u &&& ~~~w17PivotMask).getLsbD 14 <;> cases (u &&& ~~~w17PivotMask).getLsbD 31 <;> rfl
    · rw [hget _ _ _ _ _ _ _ 29 (by decide), hget _ _ _ _ _ _ _ 31 (by decide), hget _ _ _ _ _ _ _ 22 (by decide),
          hz 29 (by simp)]
      cases b12 <;> cases (u &&& ~~~w17PivotMask).getLsbD 31 <;> cases (u &&& ~~~w17PivotMask).getLsbD 22 <;> rfl
    · rw [hget _ _ _ _ _ _ _ 31 (by decide), hget _ _ _ _ _ _ _ 1 (by decide), hget _ _ _ _ _ _ _ 24 (by decide),
          hz 1 (by simp)]
      cases b14 <;> cases (u &&& ~~~w17PivotMask).getLsbD 31 <;> cases (u &&& ~~~w17PivotMask).getLsbD 24 <;> rfl
    · rw [hget _ _ _ _ _ _ _ 6 (by decide), hget _ _ _ _ _ _ _ 8 (by decide), hget _ _ _ _ _ _ _ 31 (by decide),
          hz 6 (by simp)]
      cases b21 <;> cases (u &&& ~~~w17PivotMask).getLsbD 8 <;> cases (u &&& ~~~w17PivotMask).getLsbD 31 <;> rfl
  · intro u hu
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hui := congrArg (fun x => x.getLsbD i) hu
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hui
    dsimp only [w17SolveFromFree]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases hp : w17PivotMask.getLsbD i = true
    · simp only [hp, Bool.and_true, Bool.not_true, Bool.and_false] at hui ⊢
      exact hui.symm
    · have hpf : w17PivotMask.getLsbD i = false := by
        cases h : w17PivotMask.getLsbD i
        · rfl
        · exact absurd h hp
      have hne : ∀ c : BitVec 32, c &&& ~~~w17PivotMask = 0#32 → c.getLsbD i = false := by
        intro c hc
        have hci := congrArg (fun x => x.getLsbD i) hc
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
          hi, decide_true, hpf, Bool.not_false, Bool.and_true] at hci
        exact hci
      have hc0 : ∀ (p : Bool) (c : BitVec 32), c &&& ~~~w17PivotMask = 0#32 →
          (if p then c else 0#32).getLsbD i = false := by
        intro p c hc; cases p
        · simp
        · exact hne c hc
      rw [hc0 _ 0x00010000#32 (by decide), hc0 _ 0x08000000#32 (by decide),
          hc0 _ 0x00000008#32 (by decide), hc0 _ 0x20000000#32 (by decide),
          hc0 _ 0x00000002#32 (by decide), hc0 _ 0x00000040#32 (by decide)]
      simp [hpf]
  · intro w hw
    rcases hw with ⟨h16, h27, h3, h29, h1, h6⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [w17SolveFromFree]
    rw [hbit_base w 20 (by simp), hbit_base w 31 (by simp), hbit_base w 10 (by simp),
        hbit_base w 14 (by simp), hbit_base w 22 (by simp), hbit_base w 24 (by simp),
        hbit_base w 8 (by simp)]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    have hc : ∀ (p : Bool) (k : Nat) (c : BitVec 32),
        (∀ j : Fin 32, c.getLsbD j.val = (j.val == k)) →
        (if p then c else 0#32).getLsbD i = ((i == k) && p) := by
      intro p k c hc
      cases p
      · simp
      · simp [hc ⟨i, hi⟩]
    rw [hc _ 16 0x00010000#32 (by decide), hc _ 27 0x08000000#32 (by decide),
        hc _ 3  0x00000008#32 (by decide), hc _ 29 0x20000000#32 (by decide),
        hc _ 1  0x00000002#32 (by decide), hc _ 6  0x00000040#32 (by decide)]
    by_cases e16 : i = 16
    · subst e16
      have hpm : w17PivotMask.getLsbD 16 = true := by decide
      rw [hpm]; simp only [Bool.not_true, Bool.and_false, beq_self_eq_true, Bool.true_and, Bool.false_or]
      cases h20 : w.getLsbD 20 <;> cases h31 : w.getLsbD 31 <;> cases h16v : w.getLsbD 16 <;>
        (rw [h20, h31, h16v] at h16; first | rfl | exact absurd h16 (by decide))
    · by_cases e27 : i = 27
      · subst e27
        have hpm : w17PivotMask.getLsbD 27 = true := by decide
        rw [hpm]; simp only [Bool.not_true, Bool.and_false, beq_self_eq_true, Bool.true_and, Bool.false_or]
        cases h31 : w.getLsbD 31 <;> cases h10 : w.getLsbD 10 <;> cases h27v : w.getLsbD 27 <;>
          (rw [h31, h10, h27v] at h27; first | rfl | exact absurd h27 (by decide))
      · by_cases e3 : i = 3
        · subst e3
          have hpm : w17PivotMask.getLsbD 3 = true := by decide
          rw [hpm]; simp only [Bool.not_true, Bool.and_false, beq_self_eq_true, Bool.true_and, Bool.false_or]
          cases h3v : w.getLsbD 3 <;> cases h14 : w.getLsbD 14 <;> cases h31 : w.getLsbD 31 <;>
            (rw [h3v, h14, h31] at h3; first | rfl | exact absurd h3 (by decide))
        · by_cases e29 : i = 29
          · subst e29
            have hpm : w17PivotMask.getLsbD 29 = true := by decide
            rw [hpm]; simp only [Bool.not_true, Bool.and_false, beq_self_eq_true, Bool.true_and, Bool.false_or]
            cases b12 <;> cases h29v : w.getLsbD 29 <;> cases h31 : w.getLsbD 31 <;> cases h22 : w.getLsbD 22 <;>
              (rw [h29v, h31, h22] at h29; first | rfl | exact absurd h29 (by decide))
          · by_cases e1 : i = 1
            · subst e1
              have hpm : w17PivotMask.getLsbD 1 = true := by decide
              rw [hpm]; simp only [Bool.not_true, Bool.and_false, beq_self_eq_true, Bool.true_and, Bool.false_or]
              cases b14 <;> cases h31 : w.getLsbD 31 <;> cases h1v : w.getLsbD 1 <;> cases h24 : w.getLsbD 24 <;>
                (rw [h31, h1v, h24] at h1; first | rfl | exact absurd h1 (by decide))
            · by_cases e6 : i = 6
              · subst e6
                have hpm : w17PivotMask.getLsbD 6 = true := by decide
                rw [hpm]; simp only [Bool.not_true, Bool.and_false, beq_self_eq_true, Bool.true_and, Bool.false_or]
                cases b21 <;> cases h6v : w.getLsbD 6 <;> cases h8 : w.getLsbD 8 <;> cases h31 : w.getLsbD 31 <;>
                  (rw [h6v, h8, h31] at h6; first | rfl | exact absurd h6 (by decide))
              · have hpm := hpiv_mask ⟨i, hi⟩
                have h1' := beq_false_of_ne e1; have h3' := beq_false_of_ne e3
                have h6' := beq_false_of_ne e6; have h16' := beq_false_of_ne e16
                have h27' := beq_false_of_ne e27; have h29' := beq_false_of_ne e29
                have hpf : w17PivotMask.getLsbD i = false := by
                  simpa [h1', h3', h6', h16', h27', h29'] using hpm
                simp [hpf, h1', h3', h6', h16', h27', h29']

/-- Specialized exact `W[17]` GF(2) characterization for winning `dW[12] = 0x00203000#32`. -/
theorem b31_w17_winner_00203000_iff (w : BitVec 32) :
    (s0_32 (w + 0x80000000#32) - s0_32 w = 0x10ffe000#32 ∧
     -(s1_32 (w + 0x80000000#32) - s1_32 w) = 0x00203000#32) ↔
    w17AffinePred false true true w := by
  have hd : dw12FromBits false true true = 0x00203000#32 := by decide
  rw [← hd]
  exact b31_w17_affine_iff_all8 false true true w

/-- Specialized exact `W[17]` GF(2) characterization for baseline `dW[12] = 0xffdfd000#32`. -/
theorem b31_w17_baseline_ffdfd000_iff (w : BitVec 32) :
    (s0_32 (w + 0x80000000#32) - s0_32 w = 0x10ffe000#32 ∧
     -(s1_32 (w + 0x80000000#32) - s1_32 w) = 0xffdfd000#32) ↔
    w17AffinePred true false false w := by
  have hd : dw12FromBits true false false = 0xffdfd000#32 := by decide
  rw [← hd]
  exact b31_w17_affine_iff_all8 true false false w

-- ============================================================================
-- PART 3: Commutator Intersection Law, Zero-Carry W[16] 512-Image & NAF Rigidity
-- ============================================================================

/-- Exact commutator mask identity on `b = 31`:
    `s1(s0(2^31)) = s0(s1(2^31)) = 0x14044aa8` (hw = 9, bits `{3,5,7,9,11,14,18,26,28}`),
    and the second Type-A W[12] zero-carry mask satisfies `s0(0x00203000) = 0x0c044668`. -/
theorem b31_commutator_mask_identity :
    s1_32 0x11002000#32 = 0x14044aa8#32 ∧
    s0_32 0x00205000#32 = 0x14044aa8#32 ∧
    s0_32 0x00203000#32 = 0x0c044668#32 := by
  decide

def dw11Submask9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : BitVec 32 :=
  (if b0 then 0x00000008#32 else 0#32) |||
  (if b1 then 0x00000020#32 else 0#32) |||
  (if b2 then 0x00000080#32 else 0#32) |||
  (if b3 then 0x00000200#32 else 0#32) |||
  (if b4 then 0x00000800#32 else 0#32) |||
  (if b5 then 0x00004000#32 else 0#32) |||
  (if b6 then 0x00040000#32 else 0#32) |||
  (if b7 then 0x04000000#32 else 0#32) |||
  (if b8 then 0x10000000#32 else 0#32)

def dw11FromBits9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : BitVec 32 :=
  -(0x14044aa8#32 - (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8 + dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8))

private theorem and_14044aa8_eq_submask (y : BitVec 32) :
    y &&& 0x14044aa8#32 =
      dw11Submask9 (y.getLsbD 3) (y.getLsbD 5) (y.getLsbD 7) (y.getLsbD 9) (y.getLsbD 11)
                   (y.getLsbD 14) (y.getLsbD 18) (y.getLsbD 26) (y.getLsbD 28) := by
  have hm : ∀ i : Fin 32, (0x14044aa8#32).getLsbD i.val =
      (i.val == 3 || i.val == 5 || i.val == 7 || i.val == 9 || i.val == 11 ||
       i.val == 14 || i.val == 18 || i.val == 26 || i.val == 28) := by decide
  have hsub : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8 &&& 0x14044aa8#32 =
      dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8 := by decide
  rw [bv32_and_eq_iff_bits_9 y 0x14044aa8#32 _ 3 5 7 9 11 14 18 26 28
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hm (hsub _ _ _ _ _ _ _ _ _)]
  have hbits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8).getLsbD 3  = b0 ∧
      (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8).getLsbD 5  = b1 ∧
      (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8).getLsbD 7  = b2 ∧
      (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8).getLsbD 9  = b3 ∧
      (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8).getLsbD 11 = b4 ∧
      (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8).getLsbD 14 = b5 ∧
      (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8).getLsbD 18 = b6 ∧
      (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8).getLsbD 26 = b7 ∧
      (dw11Submask9 b0 b1 b2 b3 b4 b5 b6 b7 b8).getLsbD 28 = b8 := by decide
  have hb := hbits (y.getLsbD 3) (y.getLsbD 5) (y.getLsbD 7) (y.getLsbD 9) (y.getLsbD 11)
                   (y.getLsbD 14) (y.getLsbD 18) (y.getLsbD 26) (y.getLsbD 28)
  exact ⟨hb.1.symm, hb.2.1.symm, hb.2.2.1.symm, hb.2.2.2.1.symm, hb.2.2.2.2.1.symm,
         hb.2.2.2.2.2.1.symm, hb.2.2.2.2.2.2.1.symm, hb.2.2.2.2.2.2.2.1.symm, hb.2.2.2.2.2.2.2.2.symm⟩

/-- Exact 512-image theorem for zero-carry `W[16]`:
    Every `w16` with `(w16 + 0xef002000) ^^^ w16 = 0x11002000` maps `-(s1(w16 + 0xef002000) - s1(w16))`
    into the 512-element set `{dw11FromBits9 b0..b8}`. -/
theorem b31_w16_zc_image_512_exact (w16 : BitVec 32)
    (hzc : (w16 + 0xef002000#32) ^^^ w16 = 0x11002000#32) :
    -(s1_32 (w16 + 0xef002000#32) - s1_32 w16) =
      dw11FromBits9 ((s1_32 w16).getLsbD 3) ((s1_32 w16).getLsbD 5) ((s1_32 w16).getLsbD 7)
                    ((s1_32 w16).getLsbD 9) ((s1_32 w16).getLsbD 11) ((s1_32 w16).getLsbD 14)
                    ((s1_32 w16).getLsbD 18) ((s1_32 w16).getLsbD 26) ((s1_32 w16).getLsbD 28) := by
  have hadd : w16 + 0xef002000#32 = w16 ^^^ 0x11002000#32 := by
    have h1 := congrArg (· ^^^ w16) hzc
    have hcancel : ∀ a : BitVec 32, (a ^^^ w16) ^^^ w16 = a := by
      intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases w16.getLsbD i <;> rfl
    have hcomm : 0x11002000#32 ^^^ w16 = w16 ^^^ 0x11002000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases (0x11002000#32).getLsbD i <;> cases w16.getLsbD i <;> rfl
    rw [hcancel, hcomm] at h1
    exact h1
  rw [hadd, s1_32_xor, b31_commutator_mask_identity.1, bv_xor_sub_eq_sub_double_and,
      and_14044aa8_eq_submask]
  rfl

/-- Exact NAF-weight rigidity over all 512 zero-carry `dW[11]` values and all 8 `dW[12]` values. -/
theorem b31_zc_naf_all512_and_all8 :
    (∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool, nafWeight32 (dw11FromBits9 b0 b1 b2 b3 b4 b5 b6 b7 b8) = 9) ∧
    (∀ j : Fin 8, nafWeight32 (dw12FromIdx j) = 3) := by
  decide

/-- Universal NAF-Weight Rigidity Theorem (DISPROOF of `naf < 12` on zero-carry `W[16]`):
    For EVERY zero-carry `W[16]` word `w16` and EVERY `W[17]` word `w17`,
    `naf(dW[11]) + naf(dW[12]) = 9 + 3 = 12` IDENTICALLY. -/
theorem b31_zc_naf_rigidity_theorem (w16 w17 : BitVec 32)
    (hzc16 : (w16 + 0xef002000#32) ^^^ w16 = 0x11002000#32) :
    nafWeight32 (-(s1_32 (w16 + 0xef002000#32) - s1_32 w16)) +
    nafWeight32 (-(s1_32 (w17 + 0x80000000#32) - s1_32 w17)) = 12 := by
  rw [b31_w16_zc_image_512_exact w16 hzc16, b31_zc_naf_all512_and_all8.1]
  rw [b31_add_msb_eq_xor, b31_w17_ds1_formula]
  have h8 : ∀ b12 b14 b21 : Bool, nafWeight32 (dw12FromBits b12 b14 b21) = 3 := by decide
  rw [h8]

/-- Exact 64-element double-fiber `W[12]` intersection law:
    Among all 512 zero-carry `dW[11]` values `dw11FromBits9 b0..b8`, `dW[11]` ALSO lies in
    `SignedSpan(s0(0x00203000)) = SignedSpan(0x0c044668)` IF AND ONLY IF its 3 sign pairs
    `(5,7)`, `(9,11)`, `(26,28)` are anti-aligned (`64 / 512` values, unlocking `2^20 + 2^20 = 2^21`
    disjoint zero-carry `W[12]` solutions on all 4 Type-A `dW[12]` values). -/
def isInSignedSpan0c044668 (dW11 : BitVec 32) : Bool :=
  let diff := 0x0c044668#32 + dW11
  let v := diff >>> 1
  (diff &&& 1#32 == 0#32) && (v &&& 0x0c044668#32 == v)

def isDoubleFiberBits (b1 b2 b3 b4 b7 b8 : Bool) : Bool :=
  (b1 != b2) && (b3 != b4) && (b7 != b8)

def sumBool (f : Bool → Nat) : Nat := f false + f true

def countDoubleFiber9 : Nat :=
  sumBool fun b0 => sumBool fun b1 => sumBool fun b2 =>
  sumBool fun b3 => sumBool fun b4 => sumBool fun b5 =>
  sumBool fun b6 => sumBool fun b7 => sumBool fun b8 =>
    if isInSignedSpan0c044668 (dw11FromBits9 b0 b1 b2 b3 b4 b5 b6 b7 b8) then 1 else 0

theorem b31_double_fiber_w12_64_iff :
    (∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      isInSignedSpan0c044668 (dw11FromBits9 b0 b1 b2 b3 b4 b5 b6 b7 b8) =
      isDoubleFiberBits b1 b2 b3 b4 b7 b8) ∧
    countDoubleFiber9 = 64 := by
  have hiff : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      isInSignedSpan0c044668 (dw11FromBits9 b0 b1 b2 b3 b4 b5 b6 b7 b8) =
      isDoubleFiberBits b1 b2 b3 b4 b7 b8 := by decide
  refine ⟨hiff, ?_⟩
  have hsum : countDoubleFiber9 =
      sumBool fun _ => sumBool fun b1 => sumBool fun b2 =>
      sumBool fun b3 => sumBool fun b4 => sumBool fun _ =>
      sumBool fun _ => sumBool fun b7 => sumBool fun b8 =>
        if isDoubleFiberBits b1 b2 b3 b4 b7 b8 then 1 else 0 := by
    unfold countDoubleFiber9
    have hstep : ∀ (f g : Bool → Nat), (∀ b, f b = g b) → sumBool f = sumBool g := by
      intro f g h; simp only [sumBool, h]
    apply hstep; intro b0; apply hstep; intro b1; apply hstep; intro b2
    apply hstep; intro b3; apply hstep; intro b4; apply hstep; intro b5
    apply hstep; intro b6; apply hstep; intro b7; apply hstep; intro b8
    rw [hiff]
  rw [hsum]
  decide

-- ============================================================================
-- PART 4: Exact GF(2) Affine Soundness & Equivalence (`↔`) for Winner & Baseline
-- ============================================================================

/-- Exact 15 pure-XOR GF(2) equations for zero-carry `W[16]` on global #1 winner `dW[11] = 0x0bfbc668`. -/
def w16WinnerPred (w : BitVec 32) : Prop :=
  w.getLsbD 13 = false ∧ w.getLsbD 24 = true ∧ w.getLsbD 28 = true ∧
  (w.getLsbD 24 ^^ w.getLsbD 3  ^^ w.getLsbD 20) = true ∧
  (w.getLsbD 0  ^^ w.getLsbD 11 ^^ w.getLsbD 28) = false ∧
  (w.getLsbD 2  ^^ w.getLsbD 13 ^^ w.getLsbD 30) = true ∧
  (w.getLsbD 20 ^^ w.getLsbD 22 ^^ w.getLsbD 13) = true ∧
  (w.getLsbD 22 ^^ w.getLsbD 24 ^^ w.getLsbD 15) = false ∧
  (w.getLsbD 24 ^^ w.getLsbD 26 ^^ w.getLsbD 17) = true ∧
  (w.getLsbD 26 ^^ w.getLsbD 28 ^^ w.getLsbD 19) = false ∧
  (w.getLsbD 28 ^^ w.getLsbD 30 ^^ w.getLsbD 21) = true ∧
  (w.getLsbD 31 ^^ w.getLsbD 1  ^^ w.getLsbD 24) = false ∧
  (w.getLsbD 3  ^^ w.getLsbD 5  ^^ w.getLsbD 28) = false ∧
  (w.getLsbD 11 ^^ w.getLsbD 13) = false ∧
  (w.getLsbD 13 ^^ w.getLsbD 15) = true

/-- Exact `↔` GF(2) affine characterization of zero-carry `W[16]` for global #1 winner `dW[11] = 0x0bfbc668`. -/
theorem b31_w16_winner_0bfbc668_iff (w : BitVec 32) :
    ((w + 0xef002000#32) ^^^ w = 0x11002000#32 ∧
     s0_32 (w + 0xef002000#32) - s0_32 w = 0xf9fe0000#32 ∧
     -(s1_32 (w + 0xef002000#32) - s1_32 w) = 0x0bfbc668#32) ↔
    w16WinnerPred w := by
  have hzc_iff : (w + 0xef002000#32) ^^^ w = 0x11002000#32 ↔ w &&& 0x11002000#32 = 0x11000000#32 := by
    have hd : (0xef002000#32 : BitVec 32) = 0x11002000#32 - (0x11000000#32 + 0x11000000#32) := by decide
    rw [hd]
    exact bv_add_xor_eq_iff (by decide) w 0x11002000#32 0x11000000#32 (by decide) (by decide)
  have hzc_bits : w &&& 0x11002000#32 = 0x11000000#32 ↔
      (w.getLsbD 13 = false ∧ w.getLsbD 24 = true ∧ w.getLsbD 28 = true) := by
    have hm : ∀ i : Fin 32, (0x11002000#32).getLsbD i.val = (i.val == 13 || i.val == 24 || i.val == 28) := by decide
    rw [bv32_and_eq_iff_bits_3 w 0x11002000#32 0x11000000#32 13 24 28 (by decide) (by decide) (by decide) hm (by decide)]
    have h0 : (0x11000000#32).getLsbD 13 = false := by decide
    have h1 : (0x11000000#32).getLsbD 24 = true := by decide
    have h2 : (0x11000000#32).getLsbD 28 = true := by decide
    rw [h0, h1, h2]
  have hs0_11 : s0_32 0x11002000#32 = 0x0a020000#32 := by decide
  have hs0_iff : (s0_32 (w ^^^ 0x11002000#32) - s0_32 w = 0xf9fe0000#32) ↔
      ((w.getLsbD 24 ^^ w.getLsbD 3 ^^ w.getLsbD 20) = true ∧
       (w.getLsbD 0  ^^ w.getLsbD 11 ^^ w.getLsbD 28) = false ∧
       (w.getLsbD 2  ^^ w.getLsbD 13 ^^ w.getLsbD 30) = true) := by
    rw [s0_32_xor, hs0_11]
    have hd : (0xf9fe0000#32 : BitVec 32) = 0x0a020000#32 - (0x08020000#32 + 0x08020000#32) := by decide
    rw [hd, bv_xor_sub_eq_iff (by decide) (s0_32 w) 0x0a020000#32 0x08020000#32 (by decide) (by decide)]
    have hm : ∀ i : Fin 32, (0x0a020000#32).getLsbD i.val = (i.val == 17 || i.val == 25 || i.val == 27) := by decide
    rw [bv32_and_eq_iff_bits_3 (s0_32 w) 0x0a020000#32 0x08020000#32 17 25 27 (by decide) (by decide) (by decide) hm (by decide)]
    rw [s0_32_getLsbD w 17 (by decide), s0_32_getLsbD w 25 (by decide), s0_32_getLsbD w 27 (by decide)]
    have h0 : (0x08020000#32).getLsbD 17 = true := by decide
    have h1 : (0x08020000#32).getLsbD 25 = false := by decide
    have h2 : (0x08020000#32).getLsbD 27 = true := by decide
    rw [h0, h1, h2]
  have hs1_iff : (-(s1_32 (w ^^^ 0x11002000#32) - s1_32 w) = 0x0bfbc668#32) ↔
      ((w.getLsbD 20 ^^ w.getLsbD 22 ^^ w.getLsbD 13) = true ∧
       (w.getLsbD 22 ^^ w.getLsbD 24 ^^ w.getLsbD 15) = false ∧
       (w.getLsbD 24 ^^ w.getLsbD 26 ^^ w.getLsbD 17) = true ∧
       (w.getLsbD 26 ^^ w.getLsbD 28 ^^ w.getLsbD 19) = false ∧
       (w.getLsbD 28 ^^ w.getLsbD 30 ^^ w.getLsbD 21) = true ∧
       (w.getLsbD 31 ^^ w.getLsbD 1  ^^ w.getLsbD 24) = false ∧
       (w.getLsbD 3  ^^ w.getLsbD 5  ^^ w.getLsbD 28) = false ∧
       (w.getLsbD 11 ^^ w.getLsbD 13) = false ∧
       (w.getLsbD 13 ^^ w.getLsbD 15) = true) := by
    rw [s1_32_xor, b31_commutator_mask_identity.1]
    have hneg : ∀ a b : BitVec 32, -a = b ↔ a = -b := fun a b =>
      ⟨fun h => by rw [← h, BitVec.neg_neg], fun h => by rw [h, BitVec.neg_neg]⟩
    rw [hneg]
    have hd : -(0x0bfbc668#32 : BitVec 32) = 0x14044aa8#32 - (0x10000888#32 + 0x10000888#32) := by decide
    rw [hd, bv_xor_sub_eq_iff (by decide) (s1_32 w) 0x14044aa8#32 0x10000888#32 (by decide) (by decide)]
    have hm : ∀ i : Fin 32, (0x14044aa8#32).getLsbD i.val =
      (i.val == 3 || i.val == 5 || i.val == 7 || i.val == 9 || i.val == 11 ||
       i.val == 14 || i.val == 18 || i.val == 26 || i.val == 28) := by decide
    rw [bv32_and_eq_iff_bits_9 (s1_32 w) 0x14044aa8#32 0x10000888#32 3 5 7 9 11 14 18 26 28
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hm (by decide)]
    rw [s1_32_getLsbD w 3 (by decide), s1_32_getLsbD w 5 (by decide), s1_32_getLsbD w 7 (by decide),
        s1_32_getLsbD w 9 (by decide), s1_32_getLsbD w 11 (by decide), s1_32_getLsbD w 14 (by decide),
        s1_32_getLsbD w 18 (by decide), s1_32_getLsbD w 26 (by decide), s1_32_getLsbD w 28 (by decide)]
    have hb36 : w.getLsbD 36 = false := BitVec.getLsbD_of_ge w 36 (by decide)
    have hb38 : w.getLsbD 38 = false := BitVec.getLsbD_of_ge w 38 (by decide)
    have hc0 : (0x10000888#32).getLsbD 3  = true  := by decide
    have hc1 : (0x10000888#32).getLsbD 5  = false := by decide
    have hc2 : (0x10000888#32).getLsbD 7  = true  := by decide
    have hc3 : (0x10000888#32).getLsbD 9  = false := by decide
    have hc4 : (0x10000888#32).getLsbD 11 = true  := by decide
    have hc5 : (0x10000888#32).getLsbD 14 = false := by decide
    have hc6 : (0x10000888#32).getLsbD 18 = false := by decide
    have hc7 : (0x10000888#32).getLsbD 26 = false := by decide
    have hc8 : (0x10000888#32).getLsbD 28 = true  := by decide
    rw [hb36, hb38, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
    simp
  have hadd_of_zc : (w + 0xef002000#32) ^^^ w = 0x11002000#32 →
      w + 0xef002000#32 = w ^^^ 0x11002000#32 := by
    intro h
    have h1 := congrArg (· ^^^ w) h
    have hcancel : ∀ a : BitVec 32, (a ^^^ w) ^^^ w = a := by
      intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases w.getLsbD i <;> rfl
    have hcomm : 0x11002000#32 ^^^ w = w ^^^ 0x11002000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases (0x11002000#32).getLsbD i <;> cases w.getLsbD i <;> rfl
    rw [hcancel, hcomm] at h1; exact h1
  constructor
  · rintro ⟨hzc, h0, h1⟩
    have ha := hadd_of_zc hzc
    rw [ha] at h0 h1
    have hb := hzc_bits.mp (hzc_iff.mp hzc)
    have hp0 := hs0_iff.mp h0
    have hp1 := hs1_iff.mp h1
    exact ⟨hb.1, hb.2.1, hb.2.2, hp0.1, hp0.2.1, hp0.2.2,
           hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2.1,
           hp1.2.2.2.2.2.1, hp1.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.2⟩
  · intro hp
    rcases hp with ⟨b13, b24, b28, q0, q1, q2, r0, r1, r2, r3, r4, r5, r6, r7, r8⟩
    have hzc := hzc_iff.mpr (hzc_bits.mpr ⟨b13, b24, b28⟩)
    have ha := hadd_of_zc hzc
    refine ⟨hzc, ?_, ?_⟩
    · rw [ha]; exact hs0_iff.mpr ⟨q0, q1, q2⟩
    · rw [ha]; exact hs1_iff.mpr ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩

/-- Exact 12 pure-XOR GF(2) equations for `W[12]` Fiber A (`dx = 0x00203000`, `w_12 = false`)
    on global #1 winner `(dW[11] = 0x0bfbc668, dW[12] = 0x00203000)`. -/
def w12WinnerFiberAPred (w : BitVec 32) : Prop :=
  w.getLsbD 12 = false ∧ w.getLsbD 13 = false ∧ w.getLsbD 21 = false ∧
  (w.getLsbD 10 ^^ w.getLsbD 21 ^^ w.getLsbD 6)  = true ∧
  (w.getLsbD 12 ^^ w.getLsbD 23 ^^ w.getLsbD 8)  = true ∧
  (w.getLsbD 13 ^^ w.getLsbD 24 ^^ w.getLsbD 9)  = true ∧
  (w.getLsbD 16 ^^ w.getLsbD 27 ^^ w.getLsbD 12) = true ∧
  (w.getLsbD 17 ^^ w.getLsbD 28 ^^ w.getLsbD 13) = true ∧
  (w.getLsbD 21 ^^ w.getLsbD 0  ^^ w.getLsbD 17) = false ∧
  (w.getLsbD 25 ^^ w.getLsbD 4  ^^ w.getLsbD 21) = false ∧
  (w.getLsbD 1  ^^ w.getLsbD 12 ^^ w.getLsbD 29) = true ∧
  (w.getLsbD 2  ^^ w.getLsbD 13 ^^ w.getLsbD 30) = true

/-- Exact 12 pure-XOR GF(2) equations for `W[12]` Fiber B (`dx = 0x00205000`, `w_12 = true`)
    on global #1 winner `(dW[11] = 0x0bfbc668, dW[12] = 0x00203000)`. -/
def w12WinnerFiberBPred (w : BitVec 32) : Prop :=
  w.getLsbD 12 = true ∧ w.getLsbD 14 = false ∧ w.getLsbD 21 = false ∧
  (w.getLsbD 10 ^^ w.getLsbD 21 ^^ w.getLsbD 6)  = true ∧
  (w.getLsbD 12 ^^ w.getLsbD 23 ^^ w.getLsbD 8)  = false ∧
  (w.getLsbD 14 ^^ w.getLsbD 25 ^^ w.getLsbD 10) = true ∧
  (w.getLsbD 16 ^^ w.getLsbD 27 ^^ w.getLsbD 12) = false ∧
  (w.getLsbD 18 ^^ w.getLsbD 29 ^^ w.getLsbD 14) = true ∧
  (w.getLsbD 21 ^^ w.getLsbD 0  ^^ w.getLsbD 17) = false ∧
  (w.getLsbD 25 ^^ w.getLsbD 4  ^^ w.getLsbD 21) = false ∧
  (w.getLsbD 1  ^^ w.getLsbD 12 ^^ w.getLsbD 29) = false ∧
  (w.getLsbD 3  ^^ w.getLsbD 14 ^^ w.getLsbD 31) = true

/-- Exact `↔` GF(2) affine characterization of `W[12]` Fiber A (`dx = 0x00203000`, `2^20` solutions)
    for global #1 winner `(0x0bfbc668, 0x00203000)`. -/
theorem b31_w12_winner_fiberA_iff (w : BitVec 32) :
    ((w + 0x00203000#32) ^^^ w = 0x00203000#32 ∧
     -(s0_32 (w + 0x00203000#32) - s0_32 w) = 0x0bfbc668#32) ↔
    w12WinnerFiberAPred w := by
  have hzc_iff : (w + 0x00203000#32) ^^^ w = 0x00203000#32 ↔ w &&& 0x00203000#32 = 0#32 := by
    have hd : (0x00203000#32 : BitVec 32) = 0x00203000#32 - (0#32 + 0#32) := by decide
    rw [hd]
    exact bv_add_xor_eq_iff (by decide) w 0x00203000#32 0#32 (by decide) (by decide)
  have hzc_bits : w &&& 0x00203000#32 = 0#32 ↔
      (w.getLsbD 12 = false ∧ w.getLsbD 13 = false ∧ w.getLsbD 21 = false) := by
    have hm : ∀ i : Fin 32, (0x00203000#32).getLsbD i.val = (i.val == 12 || i.val == 13 || i.val == 21) := by decide
    rw [bv32_and_eq_iff_bits_3 w 0x00203000#32 0#32 12 13 21 (by decide) (by decide) (by decide) hm (by decide)]
    simp
  have hs0_iff : (-(s0_32 (w ^^^ 0x00203000#32) - s0_32 w) = 0x0bfbc668#32) ↔
      ((w.getLsbD 10 ^^ w.getLsbD 21 ^^ w.getLsbD 6)  = true ∧
       (w.getLsbD 12 ^^ w.getLsbD 23 ^^ w.getLsbD 8)  = true ∧
       (w.getLsbD 13 ^^ w.getLsbD 24 ^^ w.getLsbD 9)  = true ∧
       (w.getLsbD 16 ^^ w.getLsbD 27 ^^ w.getLsbD 12) = true ∧
       (w.getLsbD 17 ^^ w.getLsbD 28 ^^ w.getLsbD 13) = true ∧
       (w.getLsbD 21 ^^ w.getLsbD 0  ^^ w.getLsbD 17) = false ∧
       (w.getLsbD 25 ^^ w.getLsbD 4  ^^ w.getLsbD 21) = false ∧
       (w.getLsbD 1  ^^ w.getLsbD 12 ^^ w.getLsbD 29) = true ∧
       (w.getLsbD 2  ^^ w.getLsbD 13 ^^ w.getLsbD 30) = true) := by
    rw [s0_32_xor, b31_commutator_mask_identity.2.2]
    have hneg : ∀ a b : BitVec 32, -a = b ↔ a = -b := fun a b =>
      ⟨fun h => by rw [← h, BitVec.neg_neg], fun h => by rw [h, BitVec.neg_neg]⟩
    rw [hneg]
    have hd : -(0x0bfbc668#32 : BitVec 32) = 0x0c044668#32 - (0x0c000668#32 + 0x0c000668#32) := by decide
    rw [hd, bv_xor_sub_eq_iff (by decide) (s0_32 w) 0x0c044668#32 0x0c000668#32 (by decide) (by decide)]
    have hm : ∀ i : Fin 32, (0x0c044668#32).getLsbD i.val =
      (i.val == 3 || i.val == 5 || i.val == 6 || i.val == 9 || i.val == 10 ||
       i.val == 14 || i.val == 18 || i.val == 26 || i.val == 27) := by decide
    rw [bv32_and_eq_iff_bits_9 (s0_32 w) 0x0c044668#32 0x0c000668#32 3 5 6 9 10 14 18 26 27
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hm (by decide)]
    rw [s0_32_getLsbD w 3 (by decide), s0_32_getLsbD w 5 (by decide), s0_32_getLsbD w 6 (by decide),
        s0_32_getLsbD w 9 (by decide), s0_32_getLsbD w 10 (by decide), s0_32_getLsbD w 14 (by decide),
        s0_32_getLsbD w 18 (by decide), s0_32_getLsbD w 26 (by decide), s0_32_getLsbD w 27 (by decide)]
    have hc0 : (0x0c000668#32).getLsbD 3  = true  := by decide
    have hc1 : (0x0c000668#32).getLsbD 5  = true  := by decide
    have hc2 : (0x0c000668#32).getLsbD 6  = true  := by decide
    have hc3 : (0x0c000668#32).getLsbD 9  = true  := by decide
    have hc4 : (0x0c000668#32).getLsbD 10 = true  := by decide
    have hc5 : (0x0c000668#32).getLsbD 14 = false := by decide
    have hc6 : (0x0c000668#32).getLsbD 18 = false := by decide
    have hc7 : (0x0c000668#32).getLsbD 26 = true  := by decide
    have hc8 : (0x0c000668#32).getLsbD 27 = true  := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
  have hadd_of_zc : (w + 0x00203000#32) ^^^ w = 0x00203000#32 →
      w + 0x00203000#32 = w ^^^ 0x00203000#32 := by
    intro h
    have h1 := congrArg (· ^^^ w) h
    have hcancel : ∀ a : BitVec 32, (a ^^^ w) ^^^ w = a := by
      intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases w.getLsbD i <;> rfl
    have hcomm : 0x00203000#32 ^^^ w = w ^^^ 0x00203000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases (0x00203000#32).getLsbD i <;> cases w.getLsbD i <;> rfl
    rw [hcancel, hcomm] at h1; exact h1
  constructor
  · rintro ⟨hzc, h0⟩
    have ha := hadd_of_zc hzc
    rw [ha] at h0
    have hb := hzc_bits.mp (hzc_iff.mp hzc)
    have hp := hs0_iff.mp h0
    exact ⟨hb.1, hb.2.1, hb.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
           hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
  · intro hp
    rcases hp with ⟨b0, b1, b2, r0, r1, r2, r3, r4, r5, r6, r7, r8⟩
    have hzc := hzc_iff.mpr (hzc_bits.mpr ⟨b0, b1, b2⟩)
    have ha := hadd_of_zc hzc
    refine ⟨hzc, ?_⟩
    rw [ha]; exact hs0_iff.mpr ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩

/-- Exact `↔` GF(2) affine characterization of `W[12]` Fiber B (`dx = 0x00205000`, `2^20` solutions)
    for global #1 winner `(0x0bfbc668, 0x00203000)`. -/
theorem b31_w12_winner_fiberB_iff (w : BitVec 32) :
    ((w + 0x00203000#32) ^^^ w = 0x00205000#32 ∧
     -(s0_32 (w + 0x00203000#32) - s0_32 w) = 0x0bfbc668#32) ↔
    w12WinnerFiberBPred w := by
  have hzc_iff : (w + 0x00203000#32) ^^^ w = 0x00205000#32 ↔ w &&& 0x00205000#32 = 0x00001000#32 := by
    have hd : (0x00203000#32 : BitVec 32) = 0x00205000#32 - (0x00001000#32 + 0x00001000#32) := by decide
    rw [hd]
    exact bv_add_xor_eq_iff (by decide) w 0x00205000#32 0x00001000#32 (by decide) (by decide)
  have hzc_bits : w &&& 0x00205000#32 = 0x00001000#32 ↔
      (w.getLsbD 12 = true ∧ w.getLsbD 14 = false ∧ w.getLsbD 21 = false) := by
    have hm : ∀ i : Fin 32, (0x00205000#32).getLsbD i.val = (i.val == 12 || i.val == 14 || i.val == 21) := by decide
    rw [bv32_and_eq_iff_bits_3 w 0x00205000#32 0x00001000#32 12 14 21 (by decide) (by decide) (by decide) hm (by decide)]
    have h0 : (0x00001000#32).getLsbD 12 = true := by decide
    have h1 : (0x00001000#32).getLsbD 14 = false := by decide
    have h2 : (0x00001000#32).getLsbD 21 = false := by decide
    rw [h0, h1, h2]
  have hs0_iff : (-(s0_32 (w ^^^ 0x00205000#32) - s0_32 w) = 0x0bfbc668#32) ↔
      ((w.getLsbD 10 ^^ w.getLsbD 21 ^^ w.getLsbD 6)  = true ∧
       (w.getLsbD 12 ^^ w.getLsbD 23 ^^ w.getLsbD 8)  = false ∧
       (w.getLsbD 14 ^^ w.getLsbD 25 ^^ w.getLsbD 10) = true ∧
       (w.getLsbD 16 ^^ w.getLsbD 27 ^^ w.getLsbD 12) = false ∧
       (w.getLsbD 18 ^^ w.getLsbD 29 ^^ w.getLsbD 14) = true ∧
       (w.getLsbD 21 ^^ w.getLsbD 0  ^^ w.getLsbD 17) = false ∧
       (w.getLsbD 25 ^^ w.getLsbD 4  ^^ w.getLsbD 21) = false ∧
       (w.getLsbD 1  ^^ w.getLsbD 12 ^^ w.getLsbD 29) = false ∧
       (w.getLsbD 3  ^^ w.getLsbD 14 ^^ w.getLsbD 31) = true) := by
    rw [s0_32_xor, b31_commutator_mask_identity.2.1]
    have hneg : ∀ a b : BitVec 32, -a = b ↔ a = -b := fun a b =>
      ⟨fun h => by rw [← h, BitVec.neg_neg], fun h => by rw [h, BitVec.neg_neg]⟩
    rw [hneg]
    have hd : -(0x0bfbc668#32 : BitVec 32) = 0x14044aa8#32 - (0x10000888#32 + 0x10000888#32) := by decide
    rw [hd, bv_xor_sub_eq_iff (by decide) (s0_32 w) 0x14044aa8#32 0x10000888#32 (by decide) (by decide)]
    have hm : ∀ i : Fin 32, (0x14044aa8#32).getLsbD i.val =
      (i.val == 3 || i.val == 5 || i.val == 7 || i.val == 9 || i.val == 11 ||
       i.val == 14 || i.val == 18 || i.val == 26 || i.val == 28) := by decide
    rw [bv32_and_eq_iff_bits_9 (s0_32 w) 0x14044aa8#32 0x10000888#32 3 5 7 9 11 14 18 26 28
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hm (by decide)]
    rw [s0_32_getLsbD w 3 (by decide), s0_32_getLsbD w 5 (by decide), s0_32_getLsbD w 7 (by decide),
        s0_32_getLsbD w 9 (by decide), s0_32_getLsbD w 11 (by decide), s0_32_getLsbD w 14 (by decide),
        s0_32_getLsbD w 18 (by decide), s0_32_getLsbD w 26 (by decide), s0_32_getLsbD w 28 (by decide)]
    have hc0 : (0x10000888#32).getLsbD 3  = true  := by decide
    have hc1 : (0x10000888#32).getLsbD 5  = false := by decide
    have hc2 : (0x10000888#32).getLsbD 7  = true  := by decide
    have hc3 : (0x10000888#32).getLsbD 9  = false := by decide
    have hc4 : (0x10000888#32).getLsbD 11 = true  := by decide
    have hc5 : (0x10000888#32).getLsbD 14 = false := by decide
    have hc6 : (0x10000888#32).getLsbD 18 = false := by decide
    have hc7 : (0x10000888#32).getLsbD 26 = false := by decide
    have hc8 : (0x10000888#32).getLsbD 28 = true  := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
  have hadd_of_zc : (w + 0x00203000#32) ^^^ w = 0x00205000#32 →
      w + 0x00203000#32 = w ^^^ 0x00205000#32 := by
    intro h
    have h1 := congrArg (· ^^^ w) h
    have hcancel : ∀ a : BitVec 32, (a ^^^ w) ^^^ w = a := by
      intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases w.getLsbD i <;> rfl
    have hcomm : 0x00205000#32 ^^^ w = w ^^^ 0x00205000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases (0x00205000#32).getLsbD i <;> cases w.getLsbD i <;> rfl
    rw [hcancel, hcomm] at h1; exact h1
  constructor
  · rintro ⟨hzc, h0⟩
    have ha := hadd_of_zc hzc
    rw [ha] at h0
    have hb := hzc_bits.mp (hzc_iff.mp hzc)
    have hp := hs0_iff.mp h0
    exact ⟨hb.1, hb.2.1, hb.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
           hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
  · intro hp
    rcases hp with ⟨b0, b1, b2, r0, r1, r2, r3, r4, r5, r6, r7, r8⟩
    have hzc := hzc_iff.mpr (hzc_bits.mpr ⟨b0, b1, b2⟩)
    have ha := hadd_of_zc hzc
    refine ⟨hzc, ?_⟩
    rw [ha]; exact hs0_iff.mpr ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩

/-- Disjointness + Soundness of the Dual-Fiber `W[12]` Law (`2^20 + 2^20 = 2^21` pure-XOR solutions)
    for `(dW[11] = 0x0bfbc668, dW[12] = 0x00203000)`: Fiber A (`w_12 = false`) and Fiber B (`w_12 = true`)
    are strictly disjoint and BOTH satisfy `-(s0(w + 0x00203000) - s0(w)) = 0x0bfbc668`. -/
theorem b31_w12_winner_dual_fiber_disjoint_sound (w : BitVec 32) :
    (¬ (w12WinnerFiberAPred w ∧ w12WinnerFiberBPred w)) ∧
    ((w12WinnerFiberAPred w ∨ w12WinnerFiberBPred w) →
      -(s0_32 (w + 0x00203000#32) - s0_32 w) = 0x0bfbc668#32) := by
  constructor
  · rintro ⟨ha, hb⟩
    have h1 := ha.1; have h2 := hb.1
    rw [h1] at h2; exact Bool.false_ne_true h2
  · rintro (ha | hb)
    · exact ((b31_w12_winner_fiberA_iff w).mpr ha).2
    · exact ((b31_w12_winner_fiberB_iff w).mpr hb).2

/-- Baseline `(0x0c03b9a8, 0xffdfd000)` Dual-Fiber `W[12]` Fiber B (`dx = 0x00205000`, `w_12 = false`)
    exact `↔` GF(2) affine characterization — unlocking the second disjoint `2^20` fiber that solved
    `r=10..18 ALL12K` in 8.84s on single-core 15! -/
def w12BaselineFiberBPred (w : BitVec 32) : Prop :=
  w.getLsbD 12 = false ∧ w.getLsbD 14 = true ∧ w.getLsbD 21 = true ∧
  (w.getLsbD 10 ^^ w.getLsbD 21 ^^ w.getLsbD 6)  = true ∧
  (w.getLsbD 12 ^^ w.getLsbD 23 ^^ w.getLsbD 8)  = true ∧
  (w.getLsbD 14 ^^ w.getLsbD 25 ^^ w.getLsbD 10) = false ∧
  (w.getLsbD 16 ^^ w.getLsbD 27 ^^ w.getLsbD 12) = true ∧
  (w.getLsbD 18 ^^ w.getLsbD 29 ^^ w.getLsbD 14) = false ∧
  (w.getLsbD 21 ^^ w.getLsbD 0  ^^ w.getLsbD 17) = false ∧
  (w.getLsbD 25 ^^ w.getLsbD 4  ^^ w.getLsbD 21) = true ∧
  (w.getLsbD 1  ^^ w.getLsbD 12 ^^ w.getLsbD 29) = false ∧
  (w.getLsbD 3  ^^ w.getLsbD 14 ^^ w.getLsbD 31) = true

theorem b31_w12_baseline_fiberB_iff (w : BitVec 32) :
    ((w + 0xffdfd000#32) ^^^ w = 0x00205000#32 ∧
     -(s0_32 (w + 0xffdfd000#32) - s0_32 w) = 0x0c03b9a8#32) ↔
    w12BaselineFiberBPred w := by
  have hzc_iff : (w + 0xffdfd000#32) ^^^ w = 0x00205000#32 ↔ w &&& 0x00205000#32 = 0x00204000#32 := by
    have hd : (0xffdfd000#32 : BitVec 32) = 0x00205000#32 - (0x00204000#32 + 0x00204000#32) := by decide
    rw [hd]
    exact bv_add_xor_eq_iff (by decide) w 0x00205000#32 0x00204000#32 (by decide) (by decide)
  have hzc_bits : w &&& 0x00205000#32 = 0x00204000#32 ↔
      (w.getLsbD 12 = false ∧ w.getLsbD 14 = true ∧ w.getLsbD 21 = true) := by
    have hm : ∀ i : Fin 32, (0x00205000#32).getLsbD i.val = (i.val == 12 || i.val == 14 || i.val == 21) := by decide
    rw [bv32_and_eq_iff_bits_3 w 0x00205000#32 0x00204000#32 12 14 21 (by decide) (by decide) (by decide) hm (by decide)]
    have h0 : (0x00204000#32).getLsbD 12 = false := by decide
    have h1 : (0x00204000#32).getLsbD 14 = true := by decide
    have h2 : (0x00204000#32).getLsbD 21 = true := by decide
    rw [h0, h1, h2]
  have hs0_iff : (-(s0_32 (w ^^^ 0x00205000#32) - s0_32 w) = 0x0c03b9a8#32) ↔
      ((w.getLsbD 10 ^^ w.getLsbD 21 ^^ w.getLsbD 6)  = true ∧
       (w.getLsbD 12 ^^ w.getLsbD 23 ^^ w.getLsbD 8)  = true ∧
       (w.getLsbD 14 ^^ w.getLsbD 25 ^^ w.getLsbD 10) = false ∧
       (w.getLsbD 16 ^^ w.getLsbD 27 ^^ w.getLsbD 12) = true ∧
       (w.getLsbD 18 ^^ w.getLsbD 29 ^^ w.getLsbD 14) = false ∧
       (w.getLsbD 21 ^^ w.getLsbD 0  ^^ w.getLsbD 17) = false ∧
       (w.getLsbD 25 ^^ w.getLsbD 4  ^^ w.getLsbD 21) = true ∧
       (w.getLsbD 1  ^^ w.getLsbD 12 ^^ w.getLsbD 29) = false ∧
       (w.getLsbD 3  ^^ w.getLsbD 14 ^^ w.getLsbD 31) = true) := by
    rw [s0_32_xor, b31_commutator_mask_identity.2.1]
    have hneg : ∀ a b : BitVec 32, -a = b ↔ a = -b := fun a b =>
      ⟨fun h => by rw [← h, BitVec.neg_neg], fun h => by rw [h, BitVec.neg_neg]⟩
    rw [hneg]
    have hd : -(0x0c03b9a8#32 : BitVec 32) = 0x14044aa8#32 - (0x10040228#32 + 0x10040228#32) := by decide
    rw [hd, bv_xor_sub_eq_iff (by decide) (s0_32 w) 0x14044aa8#32 0x10040228#32 (by decide) (by decide)]
    have hm : ∀ i : Fin 32, (0x14044aa8#32).getLsbD i.val =
      (i.val == 3 || i.val == 5 || i.val == 7 || i.val == 9 || i.val == 11 ||
       i.val == 14 || i.val == 18 || i.val == 26 || i.val == 28) := by decide
    rw [bv32_and_eq_iff_bits_9 (s0_32 w) 0x14044aa8#32 0x10040228#32 3 5 7 9 11 14 18 26 28
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hm (by decide)]
    rw [s0_32_getLsbD w 3 (by decide), s0_32_getLsbD w 5 (by decide), s0_32_getLsbD w 7 (by decide),
        s0_32_getLsbD w 9 (by decide), s0_32_getLsbD w 11 (by decide), s0_32_getLsbD w 14 (by decide),
        s0_32_getLsbD w 18 (by decide), s0_32_getLsbD w 26 (by decide), s0_32_getLsbD w 28 (by decide)]
    have hc0 : (0x10040228#32).getLsbD 3  = true  := by decide
    have hc1 : (0x10040228#32).getLsbD 5  = true  := by decide
    have hc2 : (0x10040228#32).getLsbD 7  = false := by decide
    have hc3 : (0x10040228#32).getLsbD 9  = true  := by decide
    have hc4 : (0x10040228#32).getLsbD 11 = false := by decide
    have hc5 : (0x10040228#32).getLsbD 14 = false := by decide
    have hc6 : (0x10040228#32).getLsbD 18 = true  := by decide
    have hc7 : (0x10040228#32).getLsbD 26 = false := by decide
    have hc8 : (0x10040228#32).getLsbD 28 = true  := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
  have hadd_of_zc : (w + 0xffdfd000#32) ^^^ w = 0x00205000#32 →
      w + 0xffdfd000#32 = w ^^^ 0x00205000#32 := by
    intro h
    have h1 := congrArg (· ^^^ w) h
    have hcancel : ∀ a : BitVec 32, (a ^^^ w) ^^^ w = a := by
      intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases w.getLsbD i <;> rfl
    have hcomm : 0x00205000#32 ^^^ w = w ^^^ 0x00205000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]; cases (0x00205000#32).getLsbD i <;> cases w.getLsbD i <;> rfl
    rw [hcancel, hcomm] at h1; exact h1
  constructor
  · rintro ⟨hzc, h0⟩
    have ha := hadd_of_zc hzc
    rw [ha] at h0
    have hb := hzc_bits.mp (hzc_iff.mp hzc)
    have hp := hs0_iff.mp h0
    exact ⟨hb.1, hb.2.1, hb.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
           hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
  · intro hp
    rcases hp with ⟨b0, b1, b2, r0, r1, r2, r3, r4, r5, r6, r7, r8⟩
    have hzc := hzc_iff.mpr (hzc_bits.mpr ⟨b0, b1, b2⟩)
    have ha := hadd_of_zc hzc
    refine ⟨hzc, ?_⟩
    rw [ha]; exact hs0_iff.mpr ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩

/-- Concrete non-zero-carry (`dx = 0x33006000`) witness on `W[16]` for global #1 winner
    `dW[11] = 0x0bfbc668`, proving `0x0bfbc668` lies in BOTH `W[16]` branches (`|W16| = 2^17 + 2^5`). -/
theorem b31_w16_winner_hits_carry_branch :
    ∃ w : BitVec 32,
      (w + 0xef002000#32) ^^^ w = 0x33006000#32 ∧
      s0_32 (w + 0xef002000#32) - s0_32 w = 0xf9fe0000#32 ∧
      -(s1_32 (w + 0xef002000#32) - s1_32 w) = 0x0bfbc668#32 := by
  exact ⟨0x6239a01b#32, by decide⟩

end Wild12B31W11W12Opt

-- ============================================================================
-- Pure-Kernel Axiom Audit (EVERY public theorem must depend ONLY on standard Lean axioms)
-- ============================================================================
#print axioms Wild12B31W11W12Opt.bv_xor_sub_eq_sub_double_and
#print axioms Wild12B31W11W12Opt.b31_add_msb_eq_xor
#print axioms Wild12B31W11W12Opt.bv_xor_sub_eq_iff
#print axioms Wild12B31W11W12Opt.bv_add_xor_eq_iff
#print axioms Wild12B31W11W12Opt.b31_w17_ds1_formula
#print axioms Wild12B31W11W12Opt.b31_w17_ds1_exact_8_values
#print axioms Wild12B31W11W12Opt.b31_w17_ds1_add_exact_8_values
#print axioms Wild12B31W11W12Opt.b31_w17_affine_iff_all8
#print axioms Wild12B31W11W12Opt.b31_w17_exact_26free_bijection
#print axioms Wild12B31W11W12Opt.b31_w17_winner_00203000_iff
#print axioms Wild12B31W11W12Opt.b31_w17_baseline_ffdfd000_iff
#print axioms Wild12B31W11W12Opt.b31_commutator_mask_identity
#print axioms Wild12B31W11W12Opt.b31_w16_zc_image_512_exact
#print axioms Wild12B31W11W12Opt.b31_zc_naf_all512_and_all8
#print axioms Wild12B31W11W12Opt.b31_zc_naf_rigidity_theorem
#print axioms Wild12B31W11W12Opt.b31_double_fiber_w12_64_iff
#print axioms Wild12B31W11W12Opt.b31_w16_winner_0bfbc668_iff
#print axioms Wild12B31W11W12Opt.b31_w12_winner_fiberA_iff
#print axioms Wild12B31W11W12Opt.b31_w12_winner_fiberB_iff
#print axioms Wild12B31W11W12Opt.b31_w12_winner_dual_fiber_disjoint_sound
#print axioms Wild12B31W11W12Opt.b31_w12_baseline_fiberB_iff
#print axioms Wild12B31W11W12Opt.b31_w16_winner_hits_carry_branch

-- Complete direct axiom audit for all helper lemmas/theorems:
#print axioms Wild12B31W11W12Opt.s0_32_xor
#print axioms Wild12B31W11W12Opt.s1_32_xor
