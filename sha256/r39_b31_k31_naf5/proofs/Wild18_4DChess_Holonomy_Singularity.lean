/-
Pure-kernel Lean 4 formalization of Wild Research Mission #18:
4D-Chess Holonomy, Bit-31 Boundary Sink, NAF6-B6 Topological Obstruction,
Sigma0^-1 Double-Singularity Collapse, s=9 SFS Shift Impossibility,
and P0b Triangular Preprocessing Bijection.

Theorems proved over exact BitVec 32 (plus all-width generalizations):
  1. Carry-Seam Holonomy Law (`rotl1_sub_holonomy`, `rotl1_sub_covariant_iff`):
     For all xL, xR : BitVec 32,
       rotl1 xR - rotl1 xL = 2 * (xR - xL) + (msbBit xR - msbBit xL),
     and exact covariance holds iff xR and xL agree at bit 31.
  2. Bit-31 Zero-Carry-Out Sink Theorem (`b31_add_eq_xor`, `b31_add_eq_sub`,
     `b31_unique_nonzero_carry_free`):
     For all x : BitVec 32,
       x + 0x80000000#32 = x ^^^ 0x80000000#32 = x - 0x80000000#32,
     and 0x80000000#32 is the UNIQUE nonzero constant with this carry-free
     sign-symmetric property.
  3. NAF6-B6 Bit-18 Topological Obstruction (`naf6b6_bit18_dch19_zero`,
     `naf6b6_dch19_mod_impossibility`):
     If bit 18 is inactive in both xE17 and xE16, then bit 18 of
     Ch(E18, E17R, E16R) ^^^ Ch(E18, E17L, E16L) is identically 0 for every E18.
     Moreover, for the concrete NAF6-B6 masks (xE17 = 0x01084841, xE16 = 0x00000200),
     bits 15..18 are all inactive, forcing modular difference dCh19 to NEVER hit
     +-2^18 +- 2^9 (mod 2^32) for any (E18, E17L, E16L).
  4. Sigma0^-1 Double-Singularity Collapse (`double_singularity_maj_collapse`,
     `double_singularity_maj_collapse_general`, `double_singularity_two_buckets`):
     When a4 = 0 and a5 = 1 <<< 14, Maj(a5, a4, a3) = a3 &&& (1 <<< 14) for all a3
     (collapsing 31/32 bits to 0 and funneling HI19 into 2 buckets) and
     Maj(a6, a5, a4) = a6 &&& (1 <<< 14) for all a6 (decoupling a6 on 31/32 bits).
     Generalized to arbitrary gauge a4 with a5 = a4 ^^^ (1 <<< 14).
  5. s = 9 Fixed-IV / SFS Shift Impossibility (`s9_sfs_5gap_forces_dw9_zero`):
     On the exact modular SHA-256 schedule recurrence, dW[0..8] = 0 and
     dW[19..23] = 0 unconditionally force dW[14] = dW[15] = dW[16] = dW[9] = 0.
  6. Bonus: P0b Triangular Bijection (`p0b_triangular_w18_w20_bijection`,
     `p0b_triangular_w16_w20_bijection`):
     Exact O(1) modular bijection (m2, m3, m4) <-> (W18, W19, W20) for fixed
     (W11..W13, W16, W17, m5), plus full 5-word extension (m0..m4) <-> (W16..W20).

Zero external dependencies, 0 `sorry`, 0 `bv_decide`, 0 `native_decide`.
-/

namespace Wild18_4DChess

-- ============================================================================
-- Basic SHA-256 primitives & pure-kernel BitVec arithmetic helpers
-- ============================================================================

def rotl1 (x : BitVec 32) : BitVec 32 :=
  x.rotateLeft 1

def msbBit (x : BitVec 32) : BitVec 32 :=
  if x.getLsbD 31 then 1#32 else 0#32

def Ch (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ (~~~e &&& g)

def Maj (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def s0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_sub_eq_of_add {w : Nat} (a b c : BitVec w) (h : b - a = c) : b = a + c := by
  rw [← h, BitVec.sub_eq_add_neg]
  have hr : a + (b + -a) = b + (a + -a) := by ac_rfl
  rw [hr, bv_add_neg_self, BitVec.add_zero]

private theorem bv_eq_of_sub_eq_zero {w : Nat} (a b : BitVec w) (h : a - b = 0#w) : a = b := by
  have := bv_sub_eq_of_add b a 0#w h
  simpa [BitVec.add_zero] using this

private theorem bv32_one_shl_getLsbD (k i : Nat) (hi : i < 32) :
    (1#32 <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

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

-- ============================================================================
-- THEOREM 1: Carry-Seam Holonomy Law (`rotl1_sub_holonomy`)
-- ============================================================================

private theorem bv32_two_mul_eq_shl1 (x : BitVec 32) : 2#32 * x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft]
  simp only [BitVec.toNat_ofNat]
  have h1 : 2 % 2 ^ 32 = 2 := by decide
  rw [h1, Nat.shiftLeft_eq]
  simp [Nat.mul_comm]

theorem rotl1_eq_two_mul_add_msb (x : BitVec 32) :
    rotl1 x = 2#32 * x + msbBit x := by
  rw [bv32_two_mul_eq_shl1]
  have hdisj : (x <<< 1) &&& msbBit x = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and, msbBit]
    cases hx : x.getLsbD 31
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_one]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · simp [hi0]
  rw [← bitvec_add_xor_disjoint (x <<< 1) (msbBit x) hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rotl1, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor,
             BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, msbBit]
  by_cases hi0 : i = 0
  · subst hi0
    cases x.getLsbD 31 <;> simp
  · have hlt : i ≠ 0 := hi0
    cases x.getLsbD 31 <;> simp [hlt, BitVec.getLsbD_one]

/-- **Theorem 1A (Carry-Seam Holonomy Law):**
    The exact modular difference of `rotl1` splits into the covariant term
    `2 * (xR - xL)` plus the bit-31 monodromy charge `msbBit xR - msbBit xL`
    injected at bit 0 across the broken `31 -> 0` carry seam. -/
theorem rotl1_sub_holonomy (xL xR : BitVec 32) :
    rotl1 xR - rotl1 xL = 2#32 * (xR - xL) + (msbBit xR - msbBit xL) := by
  rw [rotl1_eq_two_mul_add_msb xR, rotl1_eq_two_mul_add_msb xL]
  rw [BitVec.mul_sub]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- **Theorem 1B (Exact Covariance Obstruction Characterization):**
    `rotl1` is modularly covariant (`rotl1 xR - rotl1 xL = 2 * (xR - xL)`)
    if and only if `xR` and `xL` have identical MSB (zero bit-31 seam crossing). -/
theorem rotl1_sub_covariant_iff (xL xR : BitVec 32) :
    rotl1 xR - rotl1 xL = 2#32 * (xR - xL) ↔ xR.getLsbD 31 = xL.getLsbD 31 := by
  rw [rotl1_sub_holonomy]
  constructor
  · intro h
    have h0 : msbBit xR - msbBit xL = 0#32 := by
      have hsub := congrArg (· - 2#32 * (xR - xL)) h
      simp only [BitVec.sub_eq_add_neg] at hsub
      have hr : 2#32 * (xR + -xL) + (msbBit xR + -msbBit xL) + -(2#32 * (xR + -xL)) =
                (msbBit xR + -msbBit xL) + (2#32 * (xR + -xL) + -(2#32 * (xR + -xL))) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero] at hsub
      simpa [BitVec.sub_eq_add_neg] using hsub
    have hmsb : msbBit xR = msbBit xL := bv_eq_of_sub_eq_zero _ _ h0
    unfold msbBit at hmsb
    cases hR : xR.getLsbD 31 <;> cases hL : xL.getLsbD 31 <;> rw [hR, hL] at hmsb
    · exact absurd hmsb (by decide)
    · exact absurd hmsb (by decide)
  · intro h
    have hmsb : msbBit xR = msbBit xL := by unfold msbBit; rw [h]
    rw [hmsb, BitVec.sub_self, BitVec.add_zero]

-- ============================================================================
-- THEOREM 2: Bit-31 Zero-Carry-Out Sink Theorem
-- ============================================================================

/-- **Theorem 2A (Bit-31 Addition Equals XOR):**
    Adding `0x80000000#32` (`2^31`) to any 32-bit word is identically XOR:
    bit 31 has zero carry-out into any higher bit. -/
theorem b31_add_eq_xor (x : BitVec 32) :
    x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_xor]
  have hx := x.isLt
  have hmask : (0x80000000#32).toNat = 2 ^ 31 := by decide
  rw [hmask]
  have hlt : x.toNat < 2 ^ 31 ∨ 2 ^ 31 ≤ x.toNat := by omega
  rcases hlt with hlo | hhi
  · have hand : x.toNat &&& 2 ^ 31 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : 31 = i
      · subst hi
        have htb : x.toNat.testBit 31 = false := Nat.testBit_lt_two_pow hlo
        simp [htb]
      · simp [hi]
    rw [nat_xor_eq_add_of_and_eq_zero x.toNat (2 ^ 31) hand]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have hsub_lt : x.toNat - 2 ^ 31 < 2 ^ 31 := by omega
    have hand : (x.toNat - 2 ^ 31) &&& 2 ^ 31 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : 31 = i
      · subst hi
        have htb : (x.toNat - 2 ^ 31).testBit 31 = false := Nat.testBit_lt_two_pow hsub_lt
        simp [htb]
      · simp [hi]
    have hxor_x : (x.toNat - 2 ^ 31) ^^^ 2 ^ 31 = x.toNat := by
      rw [nat_xor_eq_add_of_and_eq_zero _ _ hand]; omega
    have hxor_cancel : x.toNat ^^^ 2 ^ 31 = x.toNat - 2 ^ 31 := by
      calc x.toNat ^^^ 2 ^ 31
          = ((x.toNat - 2 ^ 31) ^^^ 2 ^ 31) ^^^ 2 ^ 31 := by rw [hxor_x]
        _ = (x.toNat - 2 ^ 31) ^^^ (2 ^ 31 ^^^ 2 ^ 31) := Nat.xor_assoc _ _ _
        _ = x.toNat - 2 ^ 31 := by rw [Nat.xor_self, Nat.xor_zero]
    rw [hxor_cancel]
    omega

/-- **Theorem 2B (Bit-31 Sign Symmetry: `+2^31 = -2^31`):** -/
theorem b31_add_eq_sub (x : BitVec 32) :
    x + 0x80000000#32 = x - 0x80000000#32 := by
  have hneg : -(0x80000000#32) = 0x80000000#32 := by decide
  rw [BitVec.sub_eq_add_neg, hneg]

/-- **Theorem 2C (Uniqueness of Bit-31 as the Nonzero Carry-Free & Sign-Symmetric Sink):** -/
theorem b31_unique_nonzero_carry_free (k : BitVec 32) :
    (∀ x : BitVec 32, x + k = x ^^^ k) ↔ (k = 0#32 ∨ k = 0x80000000#32) := by
  constructor
  · intro hall
    have hk := hall k
    rw [BitVec.xor_self] at hk
    have hnat := congrArg BitVec.toNat hk
    rw [BitVec.toNat_add] at hnat
    simp only [BitVec.toNat_ofNat] at hnat
    have hlt := k.isLt
    have hcases : k.toNat = 0 ∨ k.toNat = 2 ^ 31 := by omega
    rcases hcases with h0 | h31
    · left; apply BitVec.eq_of_toNat_eq; simpa using h0
    · right; apply BitVec.eq_of_toNat_eq; simpa using h31
  · rintro (rfl | rfl)
    · intro x; simp
    · exact b31_add_eq_xor

-- ============================================================================
-- THEOREM 3: The NAF6-B6 Bit-18 Topological Obstruction
-- ============================================================================

/-- **Theorem 3A (General Bit-18 `dCh19` Topological Obstruction):**
    Whenever bit 18 is inactive in both `xE17 = E17R ^^^ E17L` and
    `xE16 = E16R ^^^ E16L`, bit 18 of `Ch(E18, E17R, E16R) ^^^ Ch(E18, E17L, E16L)`
    is identically 0 for EVERY `E18 : BitVec 32`. -/
theorem naf6b6_bit18_dch19_zero (E18 E17L E17R E16L E16R : BitVec 32)
    (h17 : (E17R ^^^ E17L) &&& (1#32 <<< 18) = 0#32)
    (h16 : (E16R ^^^ E16L) &&& (1#32 <<< 18) = 0#32) :
    (Ch E18 E17R E16R ^^^ Ch E18 E17L E16L) &&& (1#32 <<< 18) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
             bv32_one_shl_getLsbD 18 i hi]
  by_cases hi18 : i = 18
  · subst hi18
    have hb17 := congrArg (fun v => v.getLsbD 18) h17
    have hb16 := congrArg (fun v => v.getLsbD 18) h16
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
               bv32_one_shl_getLsbD 18 18 (by omega), decide_true, Bool.and_true] at hb17 hb16
    simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               show (18 : Nat) < 32 by omega, decide_true, Bool.true_and, Bool.and_true]
    cases he : E18.getLsbD 18 <;>
      cases hfR : E17R.getLsbD 18 <;> cases hfL : E17L.getLsbD 18 <;>
      cases hgR : E16R.getLsbD 18 <;> cases hgL : E16L.getLsbD 18 <;>
      simp_all
  · simp [hi18]

/-- **Theorem 3B (Concrete NAF6-B6 Modular `dCh19` Checkmate Theorem):**
    For the exact NAF6-B6 differential masks `xE17 = 0x01084841#32` and
    `xE16 = 0x00000200#32`, bits 15, 16, 17, and 18 are ALL inactive in
    `Ch(E18, E17R, E16R) ^^^ Ch(E18, E17L, E16L)`. Consequently, even in exact
    modular 32-bit arithmetic (including arbitrary carries from lower bits `0..14`),
    `Ch(E18, E17R, E16R) - Ch(E18, E17L, E16L)` can NEVER equal ANY of the four
    Step-19 targets `+-2^18 +- 2^9 (mod 2^32)` for ANY `(E18, E17L, E16L)`. -/
theorem naf6b6_dch19_mod_impossibility (E18 E17L E17R E16L E16R : BitVec 32)
    (h17 : E17R ^^^ E17L = 0x01084841#32)
    (h16 : E16R ^^^ E16L = 0x00000200#32) :
    let dCh := Ch E18 E17R E16R - Ch E18 E17L E16L
    dCh ≠ ((1#32 <<< 18) + (1#32 <<< 9)) ∧
    dCh ≠ ((1#32 <<< 18) - (1#32 <<< 9)) ∧
    dCh ≠ (-(1#32 <<< 18) + (1#32 <<< 9)) ∧
    dCh ≠ (-(1#32 <<< 18) - (1#32 <<< 9)) := by
  dsimp only
  have hbits_eq : ∀ b : Nat, 15 ≤ b → b ≤ 18 →
      (Ch E18 E17R E16R).getLsbD b = (Ch E18 E17L E16L).getLsbD b := by
    intro b hb1 hb2
    have hb17 : (E17R ^^^ E17L).getLsbD b = false := by
      rw [h17]
      have : b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hb16 : (E16R ^^^ E16L).getLsbD b = false := by
      rw [h16]
      have : b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    simp only [BitVec.getLsbD_xor] at hb17 hb16
    simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               show b < 32 by omega, decide_true, Bool.true_and]
    cases he : E18.getLsbD b <;>
      cases hfR : E17R.getLsbD b <;> cases hfL : E17L.getLsbD b <;>
      cases hgR : E16R.getLsbD b <;> cases hgL : E16L.getLsbD b <;>
      simp_all
  -- Show (ChR.toNat % 2^19) / 2^15 = (ChL.toNat % 2^19) / 2^15
  have hq : ((Ch E18 E17R E16R).toNat % 2 ^ 19) / 2 ^ 15 =
            ((Ch E18 E17L E16L).toNat % 2 ^ 19) / 2 ^ 15 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
        Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hk : k + 15 < 19
    · have hlt_dec : decide (k + 15 < 19) = true := decide_eq_true hk
      rw [hlt_dec, Bool.true_and, Bool.true_and]
      have h15 : 15 ≤ k + 15 := by omega
      have h18 : k + 15 ≤ 18 := by omega
      exact hbits_eq (k + 15) h15 h18
    · have hlt_dec : decide (k + 15 < 19) = false := decide_eq_false hk
      rw [hlt_dec, Bool.false_and, Bool.false_and]
  have hmod19_aux : ∀ a b : Nat, a < 2 ^ 32 → b < 2 ^ 32 →
      (a % 2 ^ 19) / 2 ^ 15 = (b % 2 ^ 19) / 2 ^ 15 →
      ((2 ^ 32 - b + a) % 2 ^ 32) % 2 ^ 19 < 2 ^ 15 ∨
      2 ^ 19 - 2 ^ 15 < ((2 ^ 32 - b + a) % 2 ^ 32) % 2 ^ 19 := by
    intro a b ha hb hdiv
    omega
  have hmod19 : ((Ch E18 E17R E16R - Ch E18 E17L E16L).toNat) % 2 ^ 19 < 2 ^ 15 ∨
                2 ^ 19 - 2 ^ 15 < ((Ch E18 E17R E16R - Ch E18 E17L E16L).toNat) % 2 ^ 19 := by
    rw [BitVec.toNat_sub]
    exact hmod19_aux _ _ (Ch E18 E17R E16R).isLt (Ch E18 E17L E16L).isLt hq
  have hne_target : ∀ t : BitVec 32,
      2 ^ 15 ≤ t.toNat % 2 ^ 19 → t.toNat % 2 ^ 19 ≤ 2 ^ 19 - 2 ^ 15 →
      Ch E18 E17R E16R - Ch E18 E17L E16L ≠ t := by
    intro t ht1 ht2 heq
    rw [heq] at hmod19
    omega
  exact ⟨hne_target _ (by decide) (by decide),
         hne_target _ (by decide) (by decide),
         hne_target _ (by decide) (by decide),
         hne_target _ (by decide) (by decide)⟩

-- ============================================================================
-- THEOREM 4: Sigma0^-1 Double-Singularity Collapse Theorem
-- ============================================================================

/-- **Theorem 4A (Exact Zero-Gauge Double-Singularity Collapse):**
    When `a4 = 0#32` and `a5 = (1#32 <<< 14)`:
    1. `Maj a5 a4 a3 = a3 &&& (1#32 <<< 14)` for ALL `a3` (31/32 bits collapse to 0).
    2. `Maj a6 a5 a4 = a6 &&& (1#32 <<< 14)` for ALL `a6` (decoupling `a6` on 31/32 bits). -/
theorem double_singularity_maj_collapse (a3 a6 : BitVec 32) :
    let a4 : BitVec 32 := 0#32
    let a5 : BitVec 32 := 1#32 <<< 14
    Maj a5 a4 a3 = a3 &&& (1#32 <<< 14) ∧
    Maj a6 a5 a4 = a6 &&& (1#32 <<< 14) := by
  dsimp only
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases a3.getLsbD i <;> cases (1#32 <<< 14).getLsbD i <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases a6.getLsbD i <;> cases (1#32 <<< 14).getLsbD i <;> rfl

/-- **Theorem 4B (Two-Bucket HI19 Funnel Corollary):**
    Under `a4 = 0#32, a5 = 1#32 <<< 14`, `Maj a5 a4 a3` takes at most 2 values
    (`0#32` or `1#32 <<< 14`), funneling all `a3` values into 2 toggling `HI19` buckets. -/
theorem double_singularity_two_buckets (a3 : BitVec 32) :
    Maj (1#32 <<< 14) 0#32 a3 = 0#32 ∨ Maj (1#32 <<< 14) 0#32 a3 = (1#32 <<< 14) := by
  rw [(double_singularity_maj_collapse a3 0#32).1]
  cases hb : a3.getLsbD 14
  · left
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, bv32_one_shl_getLsbD 14 i hi]
    by_cases hi14 : i = 14
    · subst hi14; rw [hb]; rfl
    · simp [hi14]
  · right
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, bv32_one_shl_getLsbD 14 i hi]
    by_cases hi14 : i = 14
    · subst hi14; rw [hb]; rfl
    · simp [hi14]

/-- **Theorem 4C (General Gauge Double-Singularity Collapse):**
    For arbitrary `a4` and `a5 = a4 ^^^ (1#32 <<< 14)`, `Maj(a5, a4, x)` and
    `Maj(x, a5, a4)` collapse to the constant `a4` on 31/32 bits and equal `x`
    ONLY at bit 14. -/
theorem double_singularity_maj_collapse_general (a4 x : BitVec 32) :
    let m : BitVec 32 := 1#32 <<< 14
    let a5 : BitVec 32 := a4 ^^^ m
    Maj a5 a4 x = (a4 &&& ~~~m) ^^^ (x &&& m) ∧
    Maj x a5 a4 = (a4 &&& ~~~m) ^^^ (x &&& m) := by
  dsimp only
  constructor <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               hi, decide_true, Bool.true_and]
    cases a4.getLsbD i <;> cases x.getLsbD i <;> cases (1#32 <<< 14).getLsbD i <;> rfl

-- ============================================================================
-- THEOREM 5: The s = 9 Fixed-IV / SFS Shift Impossibility Theorem
-- ============================================================================

def Sha24Rec (WL WR : Nat → BitVec 32) : Prop :=
  ∀ t, 16 ≤ t → t ≤ 23 →
    WL t = s1_32 (WL (t - 2)) + WL (t - 7) + s0_32 (WL (t - 15)) + WL (t - 16) ∧
    WR t = s1_32 (WR (t - 2)) + WR (t - 7) + s0_32 (WR (t - 15)) + WR (t - 16)

private theorem bv_cancel_add_three_sides {w : Nat} (a b x y z : BitVec w)
    (h : x + a + y + z = x + b + y + z) : a = b := by
  have hsub : (x + a + y + z) - (x + b + y + z) = 0#w := by rw [h, BitVec.sub_self]
  have hab : a - b = 0#w := by
    rw [← hsub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    have hr : x + a + y + z + (-x + -b + -y + -z) =
              a + -b + ((x + -x) + (y + -y) + (z + -z)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  exact bv_eq_of_sub_eq_zero a b hab

/-- **Theorem 5 (s = 9 Fixed-IV / SFS 5-Gap Shift Impossibility):**
    On the exact modular SHA-256 schedule recurrence, if `dW[0..8] = 0` and
    `dW[19..23] = 0` (5-word zero gap), then unconditionally over `BitVec 32`:
      `dW[14] = dW[15] = dW[16] = dW[9] = 0`. -/
theorem s9_sfs_5gap_forces_dw9_zero (WL WR : Nat → BitVec 32)
    (hrec : Sha24Rec WL WR)
    (hpre : ∀ t, t ≤ 8 → WR t = WL t)
    (hgap : ∀ t, 19 ≤ t → t ≤ 23 → WR t = WL t) :
    (WR 14 = WL 14 ∧ WR 15 = WL 15 ∧ WR 16 = WL 16 ∧ WR 9 = WL 9) ∧
    (WR 14 - WL 14 = 0#32 ∧ WR 15 - WL 15 = 0#32 ∧
     WR 16 - WL 16 = 0#32 ∧ WR 9 - WL 9 = 0#32) := by
  have h0  := hpre 0  (by omega)
  have h1  := hpre 1  (by omega)
  have h5  := hpre 5  (by omega)
  have h6  := hpre 6  (by omega)
  have h7  := hpre 7  (by omega)
  have h8  := hpre 8  (by omega)
  have h19 := hgap 19 (by omega) (by omega)
  have h20 := hgap 20 (by omega) (by omega)
  have h21 := hgap 21 (by omega) (by omega)
  have h22 := hgap 22 (by omega) (by omega)
  have h23 := hgap 23 (by omega) (by omega)
  have ⟨hL21, hR21⟩ := hrec 21 (by omega) (by omega)
  have ⟨hL22, hR22⟩ := hrec 22 (by omega) (by omega)
  have ⟨hL23, hR23⟩ := hrec 23 (by omega) (by omega)
  have ⟨hL16, hR16⟩ := hrec 16 (by omega) (by omega)
  -- Step 1: t = 21 forces WR 14 = WL 14
  have h14 : WR 14 = WL 14 := by
    rw [hR21, hL21, h19, h6, h5] at h21
    exact bv_cancel_add_three_sides _ _ _ _ _ h21
  -- Step 2: t = 22 forces WR 15 = WL 15
  have h15 : WR 15 = WL 15 := by
    rw [hR22, hL22, h20, h7, h6] at h22
    exact bv_cancel_add_three_sides _ _ _ _ _ h22
  -- Step 3: t = 23 forces WR 16 = WL 16
  have h16 : WR 16 = WL 16 := by
    rw [hR23, hL23, h21, h8, h7] at h23
    exact bv_cancel_add_three_sides _ _ _ _ _ h23
  -- Step 4: t = 16 with WR 16 = WL 16 and WR 14 = WL 14 forces WR 9 = WL 9
  have h9 : WR 9 = WL 9 := by
    rw [hR16, hL16, h14, h1, h0] at h16
    exact bv_cancel_add_three_sides _ _ _ _ _ h16
  refine ⟨⟨h14, h15, h16, h9⟩, ?_⟩
  simp [h14, h15, h16, h9]

-- ============================================================================
-- THEOREM 6 (Bonus): P0b Triangular Bijection (m2, m3, m4) <-> (W18, W19, W20)
-- ============================================================================

private theorem bv_solve_wm16 {w : Nat} (W_t s1_m2 W_m7 s0_m15 W_m16 : BitVec w) :
    (W_t = s1_m2 + W_m7 + s0_m15 + W_m16) ↔
      W_m16 = W_t - s1_m2 - W_m7 - s0_m15 := by
  constructor
  · intro h
    rw [h]
    simp only [BitVec.sub_eq_add_neg]
    have hr : s1_m2 + W_m7 + s0_m15 + W_m16 + -s1_m2 + -W_m7 + -s0_m15 =
              W_m16 + ((s1_m2 + -s1_m2) + (W_m7 + -W_m7) + (s0_m15 + -s0_m15)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  · intro h
    rw [h]
    simp only [BitVec.sub_eq_add_neg]
    have hr : s1_m2 + W_m7 + s0_m15 + (W_t + -s1_m2 + -W_m7 + -s0_m15) =
              W_t + ((s1_m2 + -s1_m2) + (W_m7 + -W_m7) + (s0_m15 + -s0_m15)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]

/-- **Theorem 6A (All-Width P0b Triangular Bijection `(m2, m3, m4) <-> (W18, W19, W20)`):**
    For fixed `(W11, W12, W13, W16, W17, m5)` and arbitrary `f0, f1`, the 3-word
    forward schedule equations for `(W18, W19, W20)` have a unique exact solution
    `(m2, m3, m4)` obtained by O(1) triangular back-substitution. -/
theorem p0b_triangular_w18_w20_bijection_gen {w : Nat}
    (f0 f1 : BitVec w → BitVec w)
    (W11 W12 W13 W16 W17 m5 W18 W19 W20 : BitVec w) :
    let m4 := W20 - f1 W18 - W13 - f0 m5
    let m3 := W19 - f1 W17 - W12 - f0 m4
    let m2 := W18 - f1 W16 - W11 - f0 m3
    (W18 = f1 W16 + W11 + f0 m3 + m2 ∧
     W19 = f1 W17 + W12 + f0 m4 + m3 ∧
     W20 = f1 W18 + W13 + f0 m5 + m4) ∧
    (∀ m2' m3' m4' : BitVec w,
      (W18 = f1 W16 + W11 + f0 m3' + m2' ∧
       W19 = f1 W17 + W12 + f0 m4' + m3' ∧
       W20 = f1 W18 + W13 + f0 m5 + m4') →
      m2' = m2 ∧ m3' = m3 ∧ m4' = m4) := by
  dsimp only
  constructor
  · exact ⟨(bv_solve_wm16 _ _ _ _ _).mpr rfl,
           (bv_solve_wm16 _ _ _ _ _).mpr rfl,
           (bv_solve_wm16 _ _ _ _ _).mpr rfl⟩
  · rintro m2' m3' m4' ⟨h18, h19, h20⟩
    have e4 : m4' = W20 - f1 W18 - W13 - f0 m5 := (bv_solve_wm16 _ _ _ _ _).mp h20
    have e3 : m3' = W19 - f1 W17 - W12 - f0 m4' := (bv_solve_wm16 _ _ _ _ _).mp h19
    have e2 : m2' = W18 - f1 W16 - W11 - f0 m3' := (bv_solve_wm16 _ _ _ _ _).mp h18
    subst e4; subst e3; subst e2
    exact ⟨rfl, rfl, rfl⟩

/-- **Theorem 6B (Concrete SHA-256 BitVec 32 P0b Triangular Bijection `(m2, m3, m4) <-> (W18, W19, W20)`):** -/
theorem p0b_triangular_w18_w20_bijection
    (W11 W12 W13 W16 W17 m5 W18 W19 W20 : BitVec 32) :
    let m4 := W20 - s1_32 W18 - W13 - s0_32 m5
    let m3 := W19 - s1_32 W17 - W12 - s0_32 m4
    let m2 := W18 - s1_32 W16 - W11 - s0_32 m3
    (W18 = s1_32 W16 + W11 + s0_32 m3 + m2 ∧
     W19 = s1_32 W17 + W12 + s0_32 m4 + m3 ∧
     W20 = s1_32 W18 + W13 + s0_32 m5 + m4) ∧
    (∀ m2' m3' m4' : BitVec 32,
      (W18 = s1_32 W16 + W11 + s0_32 m3' + m2' ∧
       W19 = s1_32 W17 + W12 + s0_32 m4' + m3' ∧
       W20 = s1_32 W18 + W13 + s0_32 m5 + m4') →
      m2' = m2 ∧ m3' = m3 ∧ m4' = m4) :=
  p0b_triangular_w18_w20_bijection_gen s0_32 s1_32 W11 W12 W13 W16 W17 m5 W18 W19 W20

/-- **Theorem 6C (Full 5-Word P0b Triangular Bijection `(m0..m4) <-> (W16..W20)`):**
    Extending back-substitution through `(m1, m0)` preserves fixed `(W16, W17)`
    while hitting arbitrary target `(W18, W19, W20)` with 100% invertibility. -/
theorem p0b_triangular_w16_w20_bijection
    (W9 W10 W11 W12 W13 W14 W15 m5 W16 W17 W18 W19 W20 : BitVec 32) :
    let m4 := W20 - s1_32 W18 - W13 - s0_32 m5
    let m3 := W19 - s1_32 W17 - W12 - s0_32 m4
    let m2 := W18 - s1_32 W16 - W11 - s0_32 m3
    let m1 := W17 - s1_32 W15 - W10 - s0_32 m2
    let m0 := W16 - s1_32 W14 - W9  - s0_32 m1
    (W16 = s1_32 W14 + W9  + s0_32 m1 + m0 ∧
     W17 = s1_32 W15 + W10 + s0_32 m2 + m1 ∧
     W18 = s1_32 W16 + W11 + s0_32 m3 + m2 ∧
     W19 = s1_32 W17 + W12 + s0_32 m4 + m3 ∧
     W20 = s1_32 W18 + W13 + s0_32 m5 + m4) ∧
    (∀ m0' m1' m2' m3' m4' : BitVec 32,
      (W16 = s1_32 W14 + W9  + s0_32 m1' + m0' ∧
       W17 = s1_32 W15 + W10 + s0_32 m2' + m1' ∧
       W18 = s1_32 W16 + W11 + s0_32 m3' + m2' ∧
       W19 = s1_32 W17 + W12 + s0_32 m4' + m3' ∧
       W20 = s1_32 W18 + W13 + s0_32 m5  + m4') →
      m0' = m0 ∧ m1' = m1 ∧ m2' = m2 ∧ m3' = m3 ∧ m4' = m4) := by
  dsimp only
  constructor
  · exact ⟨(bv_solve_wm16 _ _ _ _ _).mpr rfl,
           (bv_solve_wm16 _ _ _ _ _).mpr rfl,
           (bv_solve_wm16 _ _ _ _ _).mpr rfl,
           (bv_solve_wm16 _ _ _ _ _).mpr rfl,
           (bv_solve_wm16 _ _ _ _ _).mpr rfl⟩
  · rintro m0' m1' m2' m3' m4' ⟨h16, h17, h18, h19, h20⟩
    have e4 : m4' = W20 - s1_32 W18 - W13 - s0_32 m5 := (bv_solve_wm16 _ _ _ _ _).mp h20
    have e3 : m3' = W19 - s1_32 W17 - W12 - s0_32 m4' := (bv_solve_wm16 _ _ _ _ _).mp h19
    have e2 : m2' = W18 - s1_32 W16 - W11 - s0_32 m3' := (bv_solve_wm16 _ _ _ _ _).mp h18
    have e1 : m1' = W17 - s1_32 W15 - W10 - s0_32 m2' := (bv_solve_wm16 _ _ _ _ _).mp h17
    have e0 : m0' = W16 - s1_32 W14 - W9  - s0_32 m1' := (bv_solve_wm16 _ _ _ _ _).mp h16
    subst e4; subst e3; subst e2; subst e1; subst e0
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Wild18_4DChess

#print axioms Wild18_4DChess.rotl1_sub_holonomy
#print axioms Wild18_4DChess.rotl1_sub_covariant_iff
#print axioms Wild18_4DChess.b31_add_eq_xor
#print axioms Wild18_4DChess.b31_add_eq_sub
#print axioms Wild18_4DChess.b31_unique_nonzero_carry_free
#print axioms Wild18_4DChess.naf6b6_bit18_dch19_zero
#print axioms Wild18_4DChess.naf6b6_dch19_mod_impossibility
#print axioms Wild18_4DChess.double_singularity_maj_collapse
#print axioms Wild18_4DChess.double_singularity_two_buckets
#print axioms Wild18_4DChess.double_singularity_maj_collapse_general
#print axioms Wild18_4DChess.s9_sfs_5gap_forces_dw9_zero
#print axioms Wild18_4DChess.p0b_triangular_w18_w20_bijection
#print axioms Wild18_4DChess.p0b_triangular_w16_w20_bijection

-- Complete direct axiom audit for all helper lemmas/theorems:
#print axioms Wild18_4DChess.rotl1_eq_two_mul_add_msb
#print axioms Wild18_4DChess.p0b_triangular_w18_w20_bijection_gen
