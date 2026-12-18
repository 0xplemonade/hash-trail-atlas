/-
Wild15_E6W4_UnboundLaws.lean
Pure-kernel Lean 4.35 formalization of the seven exact algebraic laws underlying
`K_31-CF3` / `E6W_V3_FREE32K` / `E6W_V4_UNBOUND` on `b = 31`:

  1. `b31_s0_dx16_and_s1_dx16_s0_dx12_identities`:
     Exact GF(2) identities on 32-bit SHA-256 `s0` / `s1`:
       - `s0 0x80000000#32 = 0x11002000#32`, `s1 0x80000000#32 = 0x00205000#32`
       - `s0 0x11002000#32 = 0x0a020000#32` (3 bits `{17, 25, 27}`)
       - `s1 0x11002000#32 = 0x14044aa8#32` (9 bits `{3, 5, 7, 9, 11, 14, 18, 26, 28}`)
       - `s0 0x00205000#32 = 0x14044aa8#32 = s1 0x11002000#32`
  2. `b31_free32k_w16_ds0_exact_iff`:
     For ALL `w16 : BitVec 32` with `w16R = w16 ^^^ 0x11002000#32` (covering all 8
     `dW[16] = ±2^28 ±2^24 ±2^13`):
       `s0 w16R - s0 w16 = 0xf9fe0000#32` iff
       `(s0 w16).getLsbD 27 = true ∧ (s0 w16).getLsbD 25 = false ∧ (s0 w16).getLsbD 17 = true`.
  3. `b31_free32k_w17_w12_w11_exact_coupling`:
     For ALL `w16, w17, w12 : BitVec 32` with `w16R = w16 ^^^ 0x11002000#32`,
     `w17R = w17 ^^^ 0x80000000#32`, `w12R = w12 ^^^ 0x00205000#32`:
       - `s0 w17R - s0 w17 = -(w16R - w16)` iff `∀ b ∈ [28, 24, 13], (s0 w17).getLsbD b ≠ w16.getLsbD b`
       - `w12R - w12 = -(s1 w17R - s1 w17)` iff `∀ b ∈ [21, 14, 12], w12.getLsbD b ≠ (s1 w17).getLsbD b`
       - `s0 w12R - s0 w12 = s1 w16R - s1 w16` iff
         `∀ j ∈ [3, 5, 7, 9, 11, 14, 18, 26, 28], (s0 w12).getLsbD j = (s1 w16).getLsbD j`.
  4. `b31_w10_anti_borrow_all8_dw9`:
     Closed-form O(1) `w10_anti_borrow` construction (`w30 = !s30`, toggling `(w31, w3, w10, w16)`)
     proved universally for ALL `S_base : BitVec 32`, ALL `want_msb : Bool`, and ALL 8
     `dW9 = ±2^28 ±2^24 ±2^13` to satisfy BOTH `(S_base - w10).getLsbD 31 = want_msb`
     AND `s0 (w10 ^^^ 0x80000000#32) - s0 w10 = -dW9`.
  5. `b31_step19_a17_a16_msb_eq_kills_zA14_and_enables_msbA14`:
     At Step 19, `(maj a18R a17 a16R).getLsbD 31 = (maj a18L a17 a16L).getLsbD 31` iff
     `a17.getLsbD 31 = a16L.getLsbD 31`; and whenever `a17[31] = a16L[31] = a16R[31]`,
     `(maj a17 a16R a15R).getLsbD 31 = (maj a17 a16L a15L).getLsbD 31`, so
     `maj a17 a16R a15R - maj a17 a16L a15L = 0x80000000#32` is impossible (`zA14` UNSAT!),
     whereas `dA14 = 0x80000000#32` (`msbA14`) cancels `dA18 = 0x80000000#32` into
     `maj a17 a16R a15R = maj a17 a16L a15L`.
  6. `b31_step20_e17_bit6_bit20_zero_tax_invariance`:
     At Step 20 with `e19R = e19L ^^^ 0x00100040#32`, when `e19L[6] = false` and `e19L[20] = false`
     (`dE19 = +2^20 + 2^6`), `ch e19R e18 e17R - ch e19L e18 e17L` is completely independent of
     `e17R[6]` and `e17R[20]`; symmetrically when `e19L[b] = true`, independent of `e17L[b]`.
  7. `b31_e17_bit6_cancels_s1_bit0_ze14_tax`:
     For ANY `e17L, e17R : BitVec 32` whose XOR difference has bit 11 set and bit 25 clear:
     when bit 6 is set (`0x01084841`-family), `(S1 e17R ^^^ S1 e17L).getLsbD 0 = false` and
     `(S1 e17R - S1 e17L).getLsbD 0 = false` (killing the Wild14 `zE14` bit-0 parity obstruction),
     whereas when bit 6 is clear (`LAMB_0108`), both equal `true`.

Verification policy:
  - Pure Lean 4.35 kernel proofs ONLY (ZERO sorry, ZERO bv_decide, ZERO native_decide,
    ZERO custom axioms, ZERO maxRecDepth overrides, ZERO warnings).
  - Checked via `#print axioms` on EVERY public theorem.
-/

namespace Wild15E6W4UnboundLaws

abbrev W32 := BitVec 32

-- ============================================================================
-- Exact FIPS-180-4 SHA-256 32-bit Primitives (Pure Kernel)
-- ============================================================================

def ror32 (x : W32) (n : Nat) : W32 :=
  BitVec.rotateRight x n

def S0 (x : W32) : W32 :=
  ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22

def S1 (x : W32) : W32 :=
  ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25

def s0 (x : W32) : W32 :=
  ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)

def s1 (x : W32) : W32 :=
  ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)

def ch (x y z : W32) : W32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj (x y z : W32) : W32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

-- ============================================================================
-- Core Pure-Kernel BitVec Algebraic & Bitwise Helpers
-- ============================================================================

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_add_sub_cancel {w : Nat} (x y : BitVec w) : (x + y) - y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_add_cancel {w : Nat} (x y : BitVec w) : (x - y) + y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-y) y, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_sub_cancel {w : Nat} (a b : BitVec w) : a - (a - b) = b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have h : a + (-a + b) = (a + -a) + b := by ac_rfl
  rw [h, bv_add_neg_self, BitVec.zero_add]

private theorem bv_neg_sub {w : Nat} (a b : BitVec w) : -(a - b) = b - a := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_comm]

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

private theorem bv_xor_sub_eq_sub_double_and {w : Nat} (y m : BitVec w) :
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
  exact (congrArg (u + (m - v) - ·) hy).trans hsub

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

private theorem bv_double_inj_of_msb_false {w : Nat} (hw : 0 < w) (a b : BitVec w)
    (ha : a.getLsbD (w - 1) = false) (hb : b.getLsbD (w - 1) = false)
    (heq : a + a = b + b) : a = b := by
  have ha_lt := bv_toNat_lt_half_of_msb_false hw a ha
  have hb_lt := bv_toNat_lt_half_of_msb_false hw b hb
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_split hw
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  apply BitVec.eq_of_toNat_eq
  omega

private theorem bv_xor_sub_eq_const_iff {w : Nat} (hw : 0 < w) (y m y0 : BitVec w)
    (hsub0 : y0 &&& m = y0) (hmsb : m.getLsbD (w - 1) = false) :
    (y ^^^ m) - y = m - (y0 + y0) ↔ y &&& m = y0 := by
  rw [bv_xor_sub_eq_sub_double_and]
  constructor
  · intro heq
    have hdouble : (y &&& m) + (y &&& m) = y0 + y0 := by
      have h1 := congrArg (fun t => m - t) heq
      simpa only [bv_sub_sub_cancel] using h1
    have hmsb_v : (y &&& m).getLsbD (w - 1) = false := by
      simp [BitVec.getLsbD_and, hmsb]
    have hmsb_0 : y0.getLsbD (w - 1) = false := by
      have h0i := congrArg (fun u => u.getLsbD (w - 1)) hsub0
      simp only [BitVec.getLsbD_and, hmsb, Bool.and_false] at h0i
      exact h0i.symm
    exact bv_double_inj_of_msb_false hw (y &&& m) y0 hmsb_v hmsb_0 hdouble
  · intro hv; rw [hv]

private theorem bv_xor_sub_eq_xor_sub_iff {w : Nat} (hw : 0 < w) (x y m : BitVec w)
    (hmsb : m.getLsbD (w - 1) = false) :
    (x ^^^ m) - x = (y ^^^ m) - y ↔ x &&& m = y &&& m := by
  rw [bv_xor_sub_eq_sub_double_and x m, bv_xor_sub_eq_sub_double_and y m]
  constructor
  · intro heq
    have hdouble : (x &&& m) + (x &&& m) = (y &&& m) + (y &&& m) := by
      have h1 := congrArg (fun t => m - t) heq
      simpa only [bv_sub_sub_cancel] using h1
    exact bv_double_inj_of_msb_false hw (x &&& m) (y &&& m)
      (by simp [BitVec.getLsbD_and, hmsb]) (by simp [BitVec.getLsbD_and, hmsb]) hdouble
  · intro h; rw [h]

private theorem bv_xor_sub_eq_neg_xor_sub_iff {w : Nat} (hw : 0 < w) (x y m : BitVec w)
    (hmsb : m.getLsbD (w - 1) = false) :
    (x ^^^ m) - x = -((y ^^^ m) - y) ↔ x &&& m = (y ^^^ m) &&& m := by
  have hneg : -((y ^^^ m) - y) = ((y ^^^ m) ^^^ m) - (y ^^^ m) := by
    rw [bv_neg_sub]
    have hxx : (y ^^^ m) ^^^ m = y := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hxx]
  rw [hneg]
  exact bv_xor_sub_eq_xor_sub_iff hw x (y ^^^ m) m hmsb

private theorem ror32_getLsbD (x : W32) (n i : Nat) (hi : i < 32) :
    (ror32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  have hm : (i + n) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hm]
  simp only [ror32, BitVec.getElem_rotateRight]
  split <;> (congr 1; omega)

private theorem ror32_xor (x y : W32) (n : Nat) :
    ror32 (x ^^^ y) n = ror32 x n ^^^ ror32 y n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, ror32_getLsbD (x ^^^ y) n i hi,
      ror32_getLsbD x n i hi, ror32_getLsbD y n i hi, BitVec.getLsbD_xor]

private theorem s0_xor (x y : W32) : s0 (x ^^^ y) = s0 x ^^^ s0 y := by
  unfold s0
  rw [ror32_xor x y 7, ror32_xor x y 18]
  have hsh : (x ^^^ y) >>> 3 = (x >>> 3) ^^^ (y >>> 3) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  rw [hsh]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (ror32 x 7).getLsbD i <;> cases (ror32 y 7).getLsbD i <;>
  cases (ror32 x 18).getLsbD i <;> cases (ror32 y 18).getLsbD i <;>
  cases (x >>> 3).getLsbD i <;> cases (y >>> 3).getLsbD i <;> rfl

private theorem s1_xor (x y : W32) : s1 (x ^^^ y) = s1 x ^^^ s1 y := by
  unfold s1
  rw [ror32_xor x y 17, ror32_xor x y 19]
  have hsh : (x ^^^ y) >>> 10 = (x >>> 10) ^^^ (y >>> 10) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  rw [hsh]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (ror32 x 17).getLsbD i <;> cases (ror32 y 17).getLsbD i <;>
  cases (ror32 x 19).getLsbD i <;> cases (ror32 y 19).getLsbD i <;>
  cases (x >>> 10).getLsbD i <;> cases (y >>> 10).getLsbD i <;> rfl

private theorem S1_xor (x y : W32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  unfold S1
  rw [ror32_xor x y 6, ror32_xor x y 11, ror32_xor x y 25]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (ror32 x 6).getLsbD i <;> cases (ror32 y 6).getLsbD i <;>
  cases (ror32 x 11).getLsbD i <;> cases (ror32 y 11).getLsbD i <;>
  cases (ror32 x 25).getLsbD i <;> cases (ror32 y 25).getLsbD i <;> rfl

private theorem bv32_and_eq_iff_list (x y m : W32) (bits : List Nat)
    (hbits_lt : ∀ b ∈ bits, b < 32)
    (hm : ∀ i : Fin 32, m.getLsbD i.val = decide (i.val ∈ bits)) :
    x &&& m = y &&& m ↔ ∀ b ∈ bits, x.getLsbD b = y.getLsbD b := by
  constructor
  · intro heq b hb
    have hlt := hbits_lt b hb
    have hmb : m.getLsbD b = true := by
      have h := hm ⟨b, hlt⟩
      simpa [hb] using h
    have hi := congrArg (fun u => u.getLsbD b) heq
    simpa only [BitVec.getLsbD_and, hmb, Bool.and_true] using hi
  · intro hall
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    have hmi := hm ⟨i, hi⟩
    by_cases hmem : i ∈ bits
    · have hmt : m.getLsbD i = true := by simpa [hmem] using hmi
      rw [hmt, Bool.and_true, Bool.and_true]
      exact hall i hmem
    · have hmf : m.getLsbD i = false := by simpa [hmem] using hmi
      rw [hmf, Bool.and_false, Bool.and_false]

private theorem bv32_and_eq_xor_iff_list (x y m : W32) (bits : List Nat)
    (hbits_lt : ∀ b ∈ bits, b < 32)
    (hm : ∀ i : Fin 32, m.getLsbD i.val = decide (i.val ∈ bits)) :
    x &&& m = (y ^^^ m) &&& m ↔ ∀ b ∈ bits, x.getLsbD b ≠ y.getLsbD b := by
  rw [bv32_and_eq_iff_list x (y ^^^ m) m bits hbits_lt hm]
  constructor
  · intro hall b hb
    have hlt := hbits_lt b hb
    have hmb : m.getLsbD b = true := by simpa [hb] using hm ⟨b, hlt⟩
    have h := hall b hb
    simp only [BitVec.getLsbD_xor, hmb, Bool.xor_true] at h
    cases hy : y.getLsbD b <;> simp_all
  · intro hall b hb
    have hlt := hbits_lt b hb
    have hmb : m.getLsbD b = true := by simpa [hb] using hm ⟨b, hlt⟩
    have h := hall b hb
    simp only [BitVec.getLsbD_xor, hmb, Bool.xor_true]
    cases hx : x.getLsbD b <;> cases hy : y.getLsbD b
    · exact absurd (hx.trans hy.symm) h
    · rfl
    · rfl
    · exact absurd (hx.trans hy.symm) h

private theorem pow2_8  : (2 ^ 8  : Nat) = 256        := rfl
private theorem pow2_16 : (2 ^ 16 : Nat) = 65536      := by rw [show 16 = 8 + 8 from rfl, Nat.pow_add, pow2_8]
private theorem pow2_30 : (2 ^ 30 : Nat) = 1073741824 := by
  have h14 : (2 ^ 14 : Nat) = 16384 := by rw [show 14 = 8 + 6 from rfl, Nat.pow_add, pow2_8]
  rw [show 30 = 16 + 14 from rfl, Nat.pow_add, pow2_16, h14]
private theorem pow2_31 : (2 ^ 31 : Nat) = 2147483648 := by rw [Nat.pow_succ, pow2_30]
private theorem pow2_32 : (2 ^ 32 : Nat) = 4294967296 := by rw [Nat.pow_succ, pow2_31]

private theorem nat_testBit_eq_one_mod2 (n i : Nat) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases h : (n / 2 ^ i) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem w32_getLsbD_iff_div_mod (x : W32) (i : Nat) :
    x.getLsbD i = decide ((x.toNat / 2 ^ i) % 2 = 1) := by
  change x.toNat.testBit i = _
  exact nat_testBit_eq_one_mod2 x.toNat i

private theorem w32_getLsbD_31_eq_decide (x : W32) :
    x.getLsbD 31 = decide (2147483648 ≤ x.toNat) := by
  rw [w32_getLsbD_iff_div_mod, pow2_31]
  have hx : x.toNat < 4294967296 := by rw [← pow2_32]; exact x.isLt
  by_cases h : 2147483648 ≤ x.toNat
  · have hdiv : x.toNat / 2147483648 = 1 := by omega
    rw [hdiv, decide_eq_true h]; rfl
  · have hdiv : x.toNat / 2147483648 = 0 := by omega
    rw [hdiv, decide_eq_false h]; rfl

private theorem w32_getLsbD_30_eq_decide (x : W32) :
    x.getLsbD 30 = decide (1073741824 ≤ x.toNat % 2147483648) := by
  rw [w32_getLsbD_iff_div_mod, pow2_30]
  have hx : x.toNat < 4294967296 := by rw [← pow2_32]; exact x.isLt
  by_cases h : 1073741824 ≤ x.toNat % 2147483648
  · have hmod : (x.toNat / 1073741824) % 2 = 1 := by omega
    rw [hmod, decide_eq_true h]; rfl
  · have hmod : (x.toNat / 1073741824) % 2 = 0 := by omega
    rw [hmod, decide_eq_false h]; rfl

private theorem w32_sub_toNat_eq (x c : W32) :
    (x - c).toNat = (4294967296 - c.toNat + x.toNat) % 4294967296 := by
  rw [BitVec.toNat_sub, pow2_32]

private theorem w32_xor_msb_eq_add_msb (x : W32) :
    x ^^^ 0x80000000#32 = x + 0x80000000#32 := by
  have h := bv_xor_sub_eq_sub_double_and x 0x80000000#32
  have h2 : (x &&& 0x80000000#32) + (x &&& 0x80000000#32) = 0#32 := by
    have hcases : x &&& 0x80000000#32 = 0#32 ∨ x &&& 0x80000000#32 = 0x80000000#32 := by
      have hm : ∀ i : Fin 32, (0x80000000#32).getLsbD i.val = decide (i.val = 31) := by decide
      cases hx31 : x.getLsbD 31
      · left
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨i, hi⟩]
        by_cases h31 : i = 31
        · subst h31; rw [hx31]; rfl
        · simp only [decide_eq_false h31, Bool.and_false]
      · right
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, hm ⟨i, hi⟩]
        by_cases h31 : i = 31
        · subst h31; rw [hx31]; rfl
        · simp only [decide_eq_false h31, Bool.and_false]
    rcases hcases with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [h2, BitVec.sub_zero] at h
  have h3 := congrArg (· + x) h
  rw [bv_sub_add_cancel, BitVec.add_comm] at h3
  exact h3

private theorem w32_msb_add_self : (0x80000000#32 : W32) + 0x80000000#32 = 0#32 := by decide

private theorem w32_getLsbD_0_sub (x y : W32) :
    (x - y).getLsbD 0 = (x ^^^ y).getLsbD 0 := by
  rw [w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod, w32_sub_toNat_eq]
  simp only [Nat.pow_zero, Nat.div_one, BitVec.toNat_xor]
  have hmod_xor : (x.toNat ^^^ y.toNat) % 2 = (x.toNat % 2) ^^^ (y.toNat % 2) := by
    simpa using (Nat.xor_mod_two_pow (a := x.toNat) (b := y.toNat) (n := 1))
  rw [hmod_xor]
  have hy : y.toNat < 4294967296 := by rw [← pow2_32]; exact y.isLt
  have hx2 : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1 := by omega
  have hy2 : y.toNat % 2 = 0 ∨ y.toNat % 2 = 1 := by omega
  rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1
  · have hsub : (4294967296 - y.toNat + x.toNat) % 4294967296 % 2 = 0 := by omega
    rw [hsub, hx0, hy0]; rfl
  · have hsub : (4294967296 - y.toNat + x.toNat) % 4294967296 % 2 = 1 := by omega
    rw [hsub, hx0, hy1]; rfl
  · have hsub : (4294967296 - y.toNat + x.toNat) % 4294967296 % 2 = 1 := by omega
    rw [hsub, hx1, hy0]; rfl
  · have hsub : (4294967296 - y.toNat + x.toNat) % 4294967296 % 2 = 0 := by omega
    rw [hsub, hx1, hy1]; rfl

-- ============================================================================
-- THEOREM 1: Exact b=31 GF(2) Schedule Identities (s0(dx16), s1(dx16) = s0(dx12))
-- ============================================================================

/-- **Theorem 1 (`b31_s0_dx16_and_s1_dx16_s0_dx12_identities`)**:
    Exact GF(2) identities on 32-bit SHA-256 `s0` / `s1`:
      - `s0 (0x11002000#32) = 0x0a020000#32` (3 bits `{17, 25, 27}`),
      - `s1 (0x11002000#32) = 0x14044aa8#32` (9 bits `{3, 5, 7, 9, 11, 14, 18, 26, 28}`),
      - `s0 (0x00205000#32) = 0x14044aa8#32 = s1 (0x11002000#32)`! -/
theorem b31_s0_dx16_and_s1_dx16_s0_dx12_identities :
    s0 0x80000000#32 = 0x11002000#32 ∧
    s1 0x80000000#32 = 0x00205000#32 ∧
    s0 0x11002000#32 = 0x0a020000#32 ∧
    s1 0x11002000#32 = 0x14044aa8#32 ∧
    s0 0x00205000#32 = 0x14044aa8#32 ∧
    s1 0x11002000#32 = s0 0x00205000#32 ∧
    (∀ i : Fin 32, (0x0a020000#32).getLsbD i.val = decide (i.val ∈ [17, 25, 27])) ∧
    (∀ i : Fin 32, (0x14044aa8#32).getLsbD i.val = decide (i.val ∈ [3, 5, 7, 9, 11, 14, 18, 26, 28])) := by
  decide

-- ============================================================================
-- THEOREM 2: Free-32K W16 ds0 = -0x06020000 Exact 3-Bit IFF (All 8 dW16!)
-- ============================================================================

/-- **Theorem 2 (`b31_free32k_w16_ds0_exact_iff`)**:
    For ALL `w16 : BitVec 32` with `w16R = w16 ^^^ 0x11002000#32` (simultaneously covering
    ALL 8 `dW[16] = ±2^28 ±2^24 ±2^13`):
      `s0 w16R - s0 w16 = 0xf9fe0000#32` (`-0x06020000`) **iff**
      `(s0 w16).getLsbD 27 = true ∧ (s0 w16).getLsbD 25 = false ∧ (s0 w16).getLsbD 17 = true`. -/
theorem b31_free32k_w16_ds0_exact_iff (w16 : W32) :
    let w16R := w16 ^^^ 0x11002000#32
    (s0 w16R - s0 w16 = 0xf9fe0000#32) ↔
      ((s0 w16).getLsbD 27 = true ∧ (s0 w16).getLsbD 25 = false ∧ (s0 w16).getLsbD 17 = true) := by
  dsimp only
  have hs0_dx : s0 0x11002000#32 = 0x0a020000#32 := by decide
  rw [s0_xor, hs0_dx]
  have htarget : (0xf9fe0000#32 : W32) = 0x0a020000#32 - (0x08020000#32 + 0x08020000#32) := by decide
  rw [htarget, bv_xor_sub_eq_const_iff (by decide) (s0 w16) 0x0a020000#32 0x08020000#32 (by decide) (by decide)]
  have hy0_and : (0x08020000#32 : W32) = 0x08020000#32 &&& 0x0a020000#32 := by decide
  have hm : ∀ i : Fin 32, (0x0a020000#32).getLsbD i.val = decide (i.val ∈ [17, 25, 27]) := by decide
  have hlt : ∀ b ∈ [17, 25, 27], b < 32 := by decide
  rw [hy0_and, bv32_and_eq_iff_list (s0 w16) 0x08020000#32 0x0a020000#32 [17, 25, 27] hlt hm]
  have hb17 : (0x08020000#32).getLsbD 17 = true  := by decide
  have hb25 : (0x08020000#32).getLsbD 25 = false := by decide
  have hb27 : (0x08020000#32).getLsbD 27 = true  := by decide
  constructor
  · intro h
    exact ⟨(h 27 (by decide)).trans hb27, (h 25 (by decide)).trans hb25, (h 17 (by decide)).trans hb17⟩
  · rintro ⟨h27, h25, h17⟩ b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact h17.trans hb17.symm
    · exact h25.trans hb25.symm
    · exact h27.trans hb27.symm

-- ============================================================================
-- THEOREM 3: Free-32K Exact 15-Bit Linear Coupling Across (W16, W17, W12, W11)
-- ============================================================================

/-- **Theorem 3 (`b31_free32k_w17_w12_w11_exact_coupling`)**:
    For ALL `w16, w17, w12 : BitVec 32` with `w16R = w16 ^^^ 0x11002000#32`,
    `w17R = w17 ^^^ 0x80000000#32`, `w12R = w12 ^^^ 0x00205000#32`:
      - `s0 w17R - s0 w17 = -(w16R - w16)` iff `∀ b ∈ [28, 24, 13], (s0 w17).getLsbD b ≠ w16.getLsbD b`,
      - `w12R - w12 = -(s1 w17R - s1 w17)` iff `∀ b ∈ [21, 14, 12], w12.getLsbD b ≠ (s1 w17).getLsbD b`,
      - `s0 w12R - s0 w12 = s1 w16R - s1 w16` iff
        `∀ j ∈ [3, 5, 7, 9, 11, 14, 18, 26, 28], (s0 w12).getLsbD j = (s1 w16).getLsbD j`! -/
theorem b31_free32k_w17_w12_w11_exact_coupling (w16 w17 w12 : W32) :
    let w16R := w16 ^^^ 0x11002000#32
    let w17R := w17 ^^^ 0x80000000#32
    let w12R := w12 ^^^ 0x00205000#32
    ((s0 w17R - s0 w17 = -(w16R - w16)) ↔
      ∀ b ∈ [28, 24, 13], (s0 w17).getLsbD b ≠ w16.getLsbD b) ∧
    ((w12R - w12 = -(s1 w17R - s1 w17)) ↔
      ∀ b ∈ [21, 14, 12], w12.getLsbD b ≠ (s1 w17).getLsbD b) ∧
    ((s0 w12R - s0 w12 = s1 w16R - s1 w16) ↔
      ∀ j ∈ [3, 5, 7, 9, 11, 14, 18, 26, 28], (s0 w12).getLsbD j = (s1 w16).getLsbD j) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hs0_80 : s0 0x80000000#32 = 0x11002000#32 := by decide
    have hm : ∀ i : Fin 32, (0x11002000#32).getLsbD i.val = decide (i.val ∈ [28, 24, 13]) := by decide
    rw [s0_xor, hs0_80,
        bv_xor_sub_eq_neg_xor_sub_iff (by decide) (s0 w17) w16 0x11002000#32 (by decide),
        bv32_and_eq_xor_iff_list (s0 w17) w16 0x11002000#32 [28, 24, 13] (by decide) hm]
  · have hs1_80 : s1 0x80000000#32 = 0x00205000#32 := by decide
    have hm : ∀ i : Fin 32, (0x00205000#32).getLsbD i.val = decide (i.val ∈ [21, 14, 12]) := by decide
    rw [s1_xor, hs1_80,
        bv_xor_sub_eq_neg_xor_sub_iff (by decide) w12 (s1 w17) 0x00205000#32 (by decide),
        bv32_and_eq_xor_iff_list w12 (s1 w17) 0x00205000#32 [21, 14, 12] (by decide) hm]
  · have hs0_12 : s0 0x00205000#32 = 0x14044aa8#32 := by decide
    have hs1_16 : s1 0x11002000#32 = 0x14044aa8#32 := by decide
    have hm : ∀ i : Fin 32, (0x14044aa8#32).getLsbD i.val =
        decide (i.val ∈ [3, 5, 7, 9, 11, 14, 18, 26, 28]) := by decide
    rw [s0_xor, s1_xor, hs0_12, hs1_16,
        bv_xor_sub_eq_xor_sub_iff (by decide) (s0 w12) (s1 w16) 0x14044aa8#32 (by decide),
        bv32_and_eq_iff_list (s0 w12) (s1 w16) 0x14044aa8#32 [3, 5, 7, 9, 11, 14, 18, 26, 28]
          (by decide) hm]

-- ============================================================================
-- THEOREM 4: Closed-Form O(1) `w10_anti_borrow` Across ALL 8 `dW9`
-- ============================================================================

/-- Exact parameterization of all 8 `dW9 = ±2^28 ±2^24 ±2^13` (`true` = minus sign). -/
def dw9OfSigns (n28 n24 n13 : Bool) : W32 :=
  (if n28 then -(1#32 <<< 28) else (1#32 <<< 28)) +
  (if n24 then -(1#32 <<< 24) else (1#32 <<< 24)) +
  (if n13 then -(1#32 <<< 13) else (1#32 <<< 13))

/-- Helper assembling `w10` from explicit `(w31, w30)` and the 3 sign flags `(n28, n24, n13)`. -/
def w10_anti_borrow_bits (w31 w30 n28 n24 n13 : Bool) : W32 :=
  let w3  := w31 ^^ (!n28)
  let w10 := w31 ^^ (!n24)
  let w16 := w31 ^^ (!n13)
  (if w31 then 0x80000000#32 else 0#32) |||
  (if w30 then 0x40000000#32 else 0#32) |||
  (if w16 then 0x00010000#32 else 0#32) |||
  (if w10 then 0x00000400#32 else 0#32) |||
  (if w3  then 0x00000008#32 else 0#32)

/-- Closed-form O(1) bit-30 anti-borrow construction (`w30 = !s30`, toggling `(w31, w3, w10, w16)`). -/
def w10_anti_borrow (S_base : W32) (want_msb n28 n24 n13 : Bool) : W32 :=
  let s30 := S_base.getLsbD 30
  let w30 := !s30
  let w31 := S_base.getLsbD 31 ^^ want_msb ^^ (!s30)
  w10_anti_borrow_bits w31 w30 n28 n24 n13

private theorem w10_anti_borrow_bits_s0_exact :
    ∀ (w31 w30 n28 n24 n13 : Bool),
      let w10 := w10_anti_borrow_bits w31 w30 n28 n24 n13
      s0 (w10 ^^^ 0x80000000#32) - s0 w10 = -(dw9OfSigns n28 n24 n13) := by
  decide

private theorem w10_anti_borrow_bits_toNat_bounds :
    ∀ (w31 w30 n28 n24 n13 : Bool),
      let v := (w10_anti_borrow_bits w31 w30 n28 n24 n13).toNat
      (w31 = false ∧ w30 = false → v < 1073741824) ∧
      (w31 = false ∧ w30 = true  → 1073741824 ≤ v ∧ v < 2147483648) ∧
      (w31 = true  ∧ w30 = false → 2147483648 ≤ v ∧ v < 3221225472) ∧
      (w31 = true  ∧ w30 = true  → 3221225472 ≤ v ∧ v < 4294967296) := by
  decide

/-- **Theorem 4 (`b31_w10_anti_borrow_all8_dw9`)**:
    For ALL `S_base : BitVec 32`, ALL `want_msb : Bool`, and ALL 8 `dW9 = ±2^28 ±2^24 ±2^13`,
    the closed-form O(1) `w10_anti_borrow` construction returns `w10 : BitVec 32` satisfying BOTH:
      1. `((S_base - w10).getLsbD 31 = want_msb)`, AND
      2. `s0 (w10 ^^^ 0x80000000#32) - s0 w10 = -dW9`! -/
theorem b31_w10_anti_borrow_all8_dw9 (S_base : W32) (want_msb n28 n24 n13 : Bool) :
    let dW9 := dw9OfSigns n28 n24 n13
    let w10 := w10_anti_borrow S_base want_msb n28 n24 n13
    ((S_base - w10).getLsbD 31 = want_msb) ∧
    (s0 (w10 ^^^ 0x80000000#32) - s0 w10 = -dW9) := by
  dsimp only [w10_anti_borrow]
  refine ⟨?_, w10_anti_borrow_bits_s0_exact _ _ n28 n24 n13⟩
  have hlt : S_base.toNat < 4294967296 := by rw [← pow2_32]; exact S_base.isLt
  have h31 := w32_getLsbD_31_eq_decide S_base
  have h30 := w32_getLsbD_30_eq_decide S_base
  rw [w32_getLsbD_31_eq_decide, w32_sub_toNat_eq]
  cases hb30 : S_base.getLsbD 30 <;> cases hb31 : S_base.getLsbD 31 <;> cases want_msb
  · rw [hb30] at h30; rw [hb31] at h31
    have h1 : ¬ (2147483648 ≤ S_base.toNat) := of_decide_eq_false h31.symm
    have h2 : ¬ (1073741824 ≤ S_base.toNat % 2147483648) := of_decide_eq_false h30.symm
    have hbd := (w10_anti_borrow_bits_toNat_bounds true true n28 n24 n13).2.2.2 ⟨rfl, rfl⟩
    simp only [Bool.false_xor, Bool.not_false]
    exact decide_eq_false (by omega)
  · rw [hb30] at h30; rw [hb31] at h31
    have h1 : ¬ (2147483648 ≤ S_base.toNat) := of_decide_eq_false h31.symm
    have h2 : ¬ (1073741824 ≤ S_base.toNat % 2147483648) := of_decide_eq_false h30.symm
    have hbd := (w10_anti_borrow_bits_toNat_bounds false true n28 n24 n13).2.1 ⟨rfl, rfl⟩
    simp only [Bool.false_xor, Bool.not_false, Bool.xor_self]
    exact decide_eq_true (by omega)
  · rw [hb30] at h30; rw [hb31] at h31
    have h1 : 2147483648 ≤ S_base.toNat := of_decide_eq_true h31.symm
    have h2 : ¬ (1073741824 ≤ S_base.toNat % 2147483648) := of_decide_eq_false h30.symm
    have hbd := (w10_anti_borrow_bits_toNat_bounds false true n28 n24 n13).2.1 ⟨rfl, rfl⟩
    simp only [Bool.xor_false, Bool.not_false, Bool.xor_self]
    exact decide_eq_false (by omega)
  · rw [hb30] at h30; rw [hb31] at h31
    have h1 : 2147483648 ≤ S_base.toNat := of_decide_eq_true h31.symm
    have h2 : ¬ (1073741824 ≤ S_base.toNat % 2147483648) := of_decide_eq_false h30.symm
    have hbd := (w10_anti_borrow_bits_toNat_bounds true true n28 n24 n13).2.2.2 ⟨rfl, rfl⟩
    simp only [Bool.xor_self, Bool.false_xor, Bool.not_false]
    exact decide_eq_true (by omega)
  · rw [hb30] at h30; rw [hb31] at h31
    have h1 : ¬ (2147483648 ≤ S_base.toNat) := of_decide_eq_false h31.symm
    have h2 : 1073741824 ≤ S_base.toNat % 2147483648 := of_decide_eq_true h30.symm
    have hbd := (w10_anti_borrow_bits_toNat_bounds false false n28 n24 n13).1 ⟨rfl, rfl⟩
    simp only [Bool.false_xor, Bool.not_true]
    exact decide_eq_false (by omega)
  · rw [hb30] at h30; rw [hb31] at h31
    have h1 : ¬ (2147483648 ≤ S_base.toNat) := of_decide_eq_false h31.symm
    have h2 : 1073741824 ≤ S_base.toNat % 2147483648 := of_decide_eq_true h30.symm
    have hbd := (w10_anti_borrow_bits_toNat_bounds true false n28 n24 n13).2.2.1 ⟨rfl, rfl⟩
    simp only [Bool.false_xor, Bool.not_true, Bool.xor_false]
    exact decide_eq_true (by omega)
  · rw [hb30] at h30; rw [hb31] at h31
    have h1 : 2147483648 ≤ S_base.toNat := of_decide_eq_true h31.symm
    have h2 : 1073741824 ≤ S_base.toNat % 2147483648 := of_decide_eq_true h30.symm
    have hbd := (w10_anti_borrow_bits_toNat_bounds true false n28 n24 n13).2.2.1 ⟨rfl, rfl⟩
    simp only [Bool.xor_false, Bool.not_true]
    exact decide_eq_false (by omega)
  · rw [hb30] at h30; rw [hb31] at h31
    have h1 : 2147483648 ≤ S_base.toNat := of_decide_eq_true h31.symm
    have h2 : 1073741824 ≤ S_base.toNat % 2147483648 := of_decide_eq_true h30.symm
    have hbd := (w10_anti_borrow_bits_toNat_bounds false false n28 n24 n13).1 ⟨rfl, rfl⟩
    simp only [Bool.xor_self, Bool.not_true]
    exact decide_eq_true (by omega)

-- ============================================================================
-- THEOREM 5: Step-19 `A17[31] = A16[31]` Kills `zA14` and Enables `msbA14`
-- ============================================================================

/-- **Theorem 5 (`b31_step19_a17_a16_msb_eq_kills_zA14_and_enables_msbA14`)**:
    (a) At Step 19, for any `a18L, a17, a16L, a16R : BitVec 32` with
        `a18R = a18L ^^^ 0x80000000#32` and `a16R.getLsbD 31 = a16L.getLsbD 31`:
          `(maj a18R a17 a16R).getLsbD 31 = (maj a18L a17 a16L).getLsbD 31` **iff**
          `a17.getLsbD 31 = a16L.getLsbD 31`.
    (b) Whenever `a17.getLsbD 31 = a16L.getLsbD 31` and `a16R.getLsbD 31 = a16L.getLsbD 31`,
        for ALL `a15L, a15R, a14L : BitVec 32`:
          - `(maj a17 a16R a15R).getLsbD 31 = (maj a17 a16L a15L).getLsbD 31`,
          - `maj a17 a16R a15R - maj a17 a16L a15L ≠ 0x80000000#32` (`zA14` is unconditionally UNSAT!),
          - whereas `a14R = a14L ^^^ 0x80000000#32` (`msbA14`) cancels `dA18 = 0x80000000#32` in
            Step-18 `AE18_diff` identically into `maj a17 a16R a15R = maj a17 a16L a15L`! -/
theorem b31_step19_a17_a16_msb_eq_kills_zA14_and_enables_msbA14
    (a18L a17 a16L a16R : W32)
    (ha16_msb : a16R.getLsbD 31 = a16L.getLsbD 31) :
    let a18R := a18L ^^^ 0x80000000#32
    (((maj a18R a17 a16R).getLsbD 31 = (maj a18L a17 a16L).getLsbD 31) ↔
      a17.getLsbD 31 = a16L.getLsbD 31) ∧
    (a17.getLsbD 31 = a16L.getLsbD 31 →
      ∀ (a15L a15R a14L : W32),
        (maj a17 a16R a15R).getLsbD 31 = (maj a17 a16L a15L).getLsbD 31 ∧
        (maj a17 a16R a15R - maj a17 a16L a15L ≠ 0x80000000#32) ∧
        (let a14R_msb := a14L ^^^ 0x80000000#32
         (a14R_msb + maj a17 a16L a15L = a14L + maj a17 a16R a15R + 0x80000000#32) ↔
           maj a17 a16R a15R = maj a17 a16L a15L)) := by
  dsimp only
  have h80_31 : (0x80000000#32).getLsbD 31 = true := by decide
  constructor
  · simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, h80_31, ha16_msb]
    cases a18L.getLsbD 31 <;> cases a17.getLsbD 31 <;> cases a16L.getLsbD 31 <;> decide
  · intro h17_16 a15L a15R a14L
    have hmaj31 : (maj a17 a16R a15R).getLsbD 31 = (maj a17 a16L a15L).getLsbD 31 := by
      simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha16_msb, h17_16]
      cases a16L.getLsbD 31 <;> cases a15R.getLsbD 31 <;> cases a15L.getLsbD 31 <;> rfl
    refine ⟨hmaj31, ?_, ?_⟩
    · intro hsub
      have hadd : maj a17 a16R a15R = maj a17 a16L a15L ^^^ 0x80000000#32 := by
        have h1 := congrArg (· + maj a17 a16L a15L) hsub
        rw [bv_sub_add_cancel, BitVec.add_comm, ← w32_xor_msb_eq_add_msb] at h1
        exact h1
      have hbit := congrArg (fun u => u.getLsbD 31) hadd
      simp only [BitVec.getLsbD_xor, h80_31, Bool.xor_true] at hbit
      rw [hmaj31] at hbit
      cases h : (maj a17 a16L a15L).getLsbD 31 <;> simp_all
    · rw [w32_xor_msb_eq_add_msb]
      have hlhs : a14L + 0x80000000#32 + maj a17 a16L a15L =
                  (a14L + 0x80000000#32) + maj a17 a16L a15L := rfl
      have hrhs : a14L + maj a17 a16R a15R + 0x80000000#32 =
                  (a14L + 0x80000000#32) + maj a17 a16R a15R := by ac_rfl
      rw [hlhs, hrhs]
      constructor
      · intro heq
        have h1 := congrArg (· - (a14L + 0x80000000#32)) heq
        rw [BitVec.add_comm (a14L + 0x80000000#32), bv_add_sub_cancel,
            BitVec.add_comm (a14L + 0x80000000#32), bv_add_sub_cancel] at h1
        exact h1.symm
      · intro heq; rw [heq]

-- ============================================================================
-- THEOREM 6: Step-20 `E17[6]` & `E17[20]` Zero-Tax `dCh20` Invariance
-- ============================================================================

private theorem ch_xor_z_bit_of_x_true (x y z : W32) (b : Nat) (hb : b < 32)
    (hxb : x.getLsbD b = true) :
    ch x y (z ^^^ (1#32 <<< b)) = ch x y z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases hib : i = b
  · subst hib; simp [hxb]
  · have hsh : (1#32 <<< b).getLsbD i = false := by
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases hlt : i < b
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
        have hpos : 0 < i - b := by omega
        change (1 : Nat).testBit (i - b) = false
        rw [nat_testBit_eq_one_mod2]
        have hge2 : 2 ≤ 2 ^ (i - b) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos
          simpa using this
        have hdiv : 1 / 2 ^ (i - b) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv]; rfl
    simp [hsh]

/-- **Theorem 6 (`b31_step20_e17_bit6_bit20_zero_tax_invariance`)**:
    For ANY `e19L, e18, e17L, e17R : BitVec 32` with `e19R = e19L ^^^ 0x00100040#32`:
      - When `e19L.getLsbD 6 = false` and `e19L.getLsbD 20 = false` (`dE19 = +2^20 + 2^6`),
        `ch e19R e18 e17R - ch e19L e18 e17L` is completely independent of `e17R.getLsbD 6`,
        `e17R.getLsbD 20`, and both simultaneously!
      - Symmetrically, for any `b < 32` with `e19L.getLsbD b = true`, `ch e19R e18 e17R - ch e19L e18 e17L`
        is completely independent of `e17L.getLsbD b` (and for `b ∈ {6, 20}` with `e19L.getLsbD b = false`,
        independent of `e17R.getLsbD b`)! -/
theorem b31_step20_e17_bit6_bit20_zero_tax_invariance
    (e19L e18 e17L e17R : W32) :
    let e19R := e19L ^^^ 0x00100040#32
    ((e19L.getLsbD 6 = false ∧ e19L.getLsbD 20 = false) →
      (ch e19R e18 (e17R ^^^ (1#32 <<< 6)) - ch e19L e18 e17L =
        ch e19R e18 e17R - ch e19L e18 e17L) ∧
      (ch e19R e18 (e17R ^^^ (1#32 <<< 20)) - ch e19L e18 e17L =
        ch e19R e18 e17R - ch e19L e18 e17L) ∧
      (ch e19R e18 (e17R ^^^ 0x00100040#32) - ch e19L e18 e17L =
        ch e19R e18 e17R - ch e19L e18 e17L)) ∧
    (∀ b : Nat, b < 32 → e19L.getLsbD b = true →
      ch e19R e18 e17R - ch e19L e18 (e17L ^^^ (1#32 <<< b)) =
        ch e19R e18 e17R - ch e19L e18 e17L) ∧
    (∀ b : Nat, (b = 6 ∨ b = 20) → e19L.getLsbD b = false →
      ch e19R e18 (e17R ^^^ (1#32 <<< b)) - ch e19L e18 e17L =
        ch e19R e18 e17R - ch e19L e18 e17L) := by
  dsimp only
  have hm6  : (0x00100040#32).getLsbD 6  = true := by decide
  have hm20 : (0x00100040#32).getLsbD 20 = true := by decide
  have hcomb : (0x00100040#32 : W32) = (1#32 <<< 6) ^^^ (1#32 <<< 20) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h6, h20⟩
    let e19R : W32 := e19L ^^^ 0x00100040#32
    have hr6 : e19R.getLsbD 6 = true := by
      simp only [e19R, BitVec.getLsbD_xor, h6, hm6]; rfl
    have hr20 : e19R.getLsbD 20 = true := by
      simp only [e19R, BitVec.getLsbD_xor, h20, hm20]; rfl
    have hch6 := ch_xor_z_bit_of_x_true e19R e18 e17R 6 (by decide) hr6
    have hch20 := ch_xor_z_bit_of_x_true e19R e18 e17R 20 (by decide) hr20
    have hch_both : ch e19R e18 (e17R ^^^ 0x00100040#32) = ch e19R e18 e17R := by
      rw [hcomb, ← BitVec.xor_assoc,
          ch_xor_z_bit_of_x_true e19R e18 (e17R ^^^ (1#32 <<< 6)) 20 (by decide) hr20,
          hch6]
    exact ⟨by rw [hch6], by rw [hch20], by rw [hch_both]⟩
  · intro b hb hxb
    rw [ch_xor_z_bit_of_x_true e19L e18 e17L b hb hxb]
  · intro b hb hxb
    rcases hb with rfl | rfl
    · have hr6 : (e19L ^^^ 0x00100040#32).getLsbD 6 = true := by
        simp only [BitVec.getLsbD_xor, hxb, hm6]; rfl
      rw [ch_xor_z_bit_of_x_true (e19L ^^^ 0x00100040#32) e18 e17R 6 (by decide) hr6]
    · have hr20 : (e19L ^^^ 0x00100040#32).getLsbD 20 = true := by
        simp only [BitVec.getLsbD_xor, hxb, hm20]; rfl
      rw [ch_xor_z_bit_of_x_true (e19L ^^^ 0x00100040#32) e18 e17R 20 (by decide) hr20]

-- ============================================================================
-- THEOREM 7: `E17[6]` Cancels `S1(E17)[0]`, Eliminating the `zE14` Bit-0 Tax
-- ============================================================================

/-- **Theorem 7 (`b31_e17_bit6_cancels_s1_bit0_ze14_tax`)**:
    For ANY `e17L, e17R : BitVec 32` whose XOR difference `e17L ^^^ e17R` has bit 11 set
    and bit 25 clear:
      - When bit 6 is SET (`0x01084841`-family): `(S1 e17R ^^^ S1 e17L).getLsbD 0 = false`
        AND `(S1 e17R - S1 e17L).getLsbD 0 = false`, directly eliminating the Wild14 Step-18
        `zE14` bit-0 parity obstruction!
      - When bit 6 is CLEAR (`LAMB_0108` `0x01084801`-family): `(S1 e17R ^^^ S1 e17L).getLsbD 0 = true`
        AND `(S1 e17R - S1 e17L).getLsbD 0 = true`! -/
theorem b31_e17_bit6_cancels_s1_bit0_ze14_tax
    (e17L e17R : W32)
    (hb11 : (e17L ^^^ e17R).getLsbD 11 = true)
    (hb25 : (e17L ^^^ e17R).getLsbD 25 = false) :
    ((e17L ^^^ e17R).getLsbD 6 = true →
      (S1 e17R ^^^ S1 e17L).getLsbD 0 = false ∧
      (S1 e17R - S1 e17L).getLsbD 0 = false) ∧
    ((e17L ^^^ e17R).getLsbD 6 = false →
      (S1 e17R ^^^ S1 e17L).getLsbD 0 = true ∧
      (S1 e17R - S1 e17L).getLsbD 0 = true) := by
  have hs1_xor0 : (S1 e17R ^^^ S1 e17L).getLsbD 0 =
      ((e17L ^^^ e17R).getLsbD 6 ^^ (e17L ^^^ e17R).getLsbD 11 ^^ (e17L ^^^ e17R).getLsbD 25) := by
    rw [BitVec.xor_comm (S1 e17R) (S1 e17L), ← S1_xor]
    simp only [S1, BitVec.getLsbD_xor,
      ror32_getLsbD _ 6 0 (by decide), ror32_getLsbD _ 11 0 (by decide),
      ror32_getLsbD _ 25 0 (by decide)]
  constructor
  · intro hb6
    have hxor : (S1 e17R ^^^ S1 e17L).getLsbD 0 = false := by
      rw [hs1_xor0, hb6, hb11, hb25]; rfl
    exact ⟨hxor, (w32_getLsbD_0_sub (S1 e17R) (S1 e17L)).trans hxor⟩
  · intro hb6
    have hxor : (S1 e17R ^^^ S1 e17L).getLsbD 0 = true := by
      rw [hs1_xor0, hb6, hb11, hb25]; rfl
    exact ⟨hxor, (w32_getLsbD_0_sub (S1 e17R) (S1 e17L)).trans hxor⟩

end Wild15E6W4UnboundLaws

-- ============================================================================
-- Pure-Kernel Axiom Audit on EVERY Public Theorem
-- ============================================================================

#print axioms Wild15E6W4UnboundLaws.b31_s0_dx16_and_s1_dx16_s0_dx12_identities
#print axioms Wild15E6W4UnboundLaws.b31_free32k_w16_ds0_exact_iff
#print axioms Wild15E6W4UnboundLaws.b31_free32k_w17_w12_w11_exact_coupling
#print axioms Wild15E6W4UnboundLaws.b31_w10_anti_borrow_all8_dw9
#print axioms Wild15E6W4UnboundLaws.b31_step19_a17_a16_msb_eq_kills_zA14_and_enables_msbA14
#print axioms Wild15E6W4UnboundLaws.b31_step20_e17_bit6_bit20_zero_tax_invariance
#print axioms Wild15E6W4UnboundLaws.b31_e17_bit6_cancels_s1_bit0_ze14_tax
