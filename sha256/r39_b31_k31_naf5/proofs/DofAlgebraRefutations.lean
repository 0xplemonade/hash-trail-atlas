/-
DofAlgebraRefutations.lean
Pure-kernel Lean 4 formalization of 4 exact algebraic refutation & structural laws
from the Degrees-of-Freedom & Over-Constrained Trap Audit:

  1. `b29_qdelta12_unsound_refutation`:
     In `b = 29` (`dA8 = +2^29`, `dE8 = +2^29`), every exact FIPS-180-4 Step-12 pair
     satisfies `dE12 - dS1_12 - dCh_12 - dW12 = 0x40000000 ≠ 0` (mod 2^32), proving
     the `b = 31`-copied `q_delta 7 12 +E12 -S1_12 -Ch_12 -W12` line in `build_b29_fleet.py`
     is unsound (falsely prunes all true `b = 29` solutions under `--comp7`).

  2. `k30_l13_forces_de14_zero`:
     In `b = 30` `lock_step = 13` (CORE_351 frozen through Step 13, `W14L = W14R`),
     for ALL 32-bit `w14`, `ER14 = EL14` identically (`dE14 = 0` cannot be freed in `L13`!).

  3. `b30_ae18_forces_da14_mod32_zero` and `b31_ae18_forces_da14_mod64_zero`:
     Exact mod-32 (`b = 30`) and mod-64 (`b = 31`) lossless waist forcing laws on `dA[14]`
     from `AE-18` + `A17L = A17R` + `A16` low-bit equality + Step 19a `A15` low-bit equality.

  4. `rotl1_valV04_ae16_forces_a15_lo4`:
     Under `exman_E6W5_S21_rotl1_valV04_A12_16_E14_16` (bits 4..31 of `AL[12..16], EL[16]`
     locked to `rotl1(CORE_351)`), ANY solution to `(AE-16)` has `AL[15] & 0xF = 0xE`
     (zero free low bits left in `AL[15]`, and identically on `AR[15]`).

Verification policy:
  - 100% pure Lean 4 kernel ONLY (ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`,
    ZERO custom axioms). Every theorem checked with `#print axioms`.
-/

namespace DofAlgebraRefutations

abbrev W32 := BitVec 32

def ror32 (x : W32) (n : Nat) : W32 := BitVec.rotateRight x n
def S0 (x : W32) : W32 := ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22
def S1 (x : W32) : W32 := ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25
def ch (x y z : W32) : W32 := (x &&& y) ^^^ ((~~~x) &&& z)
def maj (x y z : W32) : W32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private theorem bv_add_neg_self (x : W32) : x + -x = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_sub_add_sub (a b c d : W32) : (a + c) - (b + d) = (a - b) + (c - d) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]
  ac_rfl

private theorem bv_sub_cancel_right (a b c : W32) : (a + c) - (b + c) = a - b := by
  rw [bv_sub_add_sub, BitVec.sub_self, BitVec.add_zero]

private theorem bv_add_sub_cancel_right (a b : W32) : (a + b) - b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

-- ============================================================================
-- THEOREM 1: b = 29 `q_delta 7 12` Soundness Bug Refutation
-- ============================================================================

/-- In `b = 29`, `dA8 = +2^29` and `dE8 = +2^29`, so every exact Step-12 pair satisfies
    `dE12 - dS1_12 - dCh_12 - dW12 = 0x40000000` (and NEVER `0`). -/
theorem b29_qdelta12_unsound_refutation
    (A8L A8R E8L E8R S1L S1R ChL ChR W12L W12R K12 E12L E12R : W32)
    (hA8 : A8R - A8L = 0x20000000#32)
    (hE8 : E8R - E8L = 0x20000000#32)
    (hEL : E12L = A8L + E8L + S1L + ChL + K12 + W12L)
    (hER : E12R = A8R + E8R + S1R + ChR + K12 + W12R) :
    (E12R - E12L) - (S1R - S1L) - (ChR - ChL) - (W12R - W12L) = 0x40000000#32 ∧
    (E12R - E12L) - (S1R - S1L) - (ChR - ChL) - (W12R - W12L) ≠ 0#32 := by
  have h1 : E12R - E12L = (A8R - A8L) + (E8R - E8L) + (S1R - S1L) + (ChR - ChL) + (W12R - W12L) := by
    rw [hEL, hER]
    rw [bv_sub_add_sub, bv_sub_cancel_right, bv_sub_add_sub, bv_sub_add_sub, bv_sub_add_sub]
  have h2 : (E12R - E12L) - (S1R - S1L) - (ChR - ChL) - (W12R - W12L) = (A8R - A8L) + (E8R - E8L) := by
    rw [h1]
    have hstep : ∀ x p q r : W32, (x + p + q + r) - p - q - r = x := by
      intro x p q r
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      have hre : x + p + q + r + -p + -q + -r = x + (p + -p) + (q + -q) + (r + -r) := by ac_rfl
      rw [hre, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
    exact hstep _ _ _ _
  have h3 : (A8R - A8L) + (E8R - E8L) = 0x40000000#32 := by
    rw [hA8, hE8]; decide
  rw [h2, h3]
  exact ⟨rfl, by decide⟩

-- ============================================================================
-- THEOREM 2: `b = 30` `lock_step = 13` Forces `dE[14] = 0` Identically
-- ============================================================================

/-- In `b = 30` `L13` (CORE_351 frozen through Step 13, `W14L = W14R = w14`),
    `ER14 = EL14` holds for ALL 32-bit `w14`! Thus `L13_fE14` cannot free `dE[14]`. -/
theorem k30_l13_forces_de14_zero (w14 : W32) :
    let A10L : W32 := 0x24b9a00a#32
    let A10R : W32 := 0x24b9a00a#32
    let E10L : W32 := 0x9e2b27ed#32
    let E10R : W32 := 0x3f0ad907#32
    let E11L : W32 := 0xff01b8e4#32
    let E11R : W32 := 0xb709b9e4#32
    let E12L : W32 := 0xbc4a3994#32
    let E12R : W32 := 0xf8883994#32
    let E13L : W32 := 0xa87dbd19#32
    let E13R : W32 := 0x82412611#32
    let K14  : W32 := 0x9bdc06a7#32
    (A10R + E10R + S1 E13R + ch E13R E12R E11R + K14 + w14) =
    (A10L + E10L + S1 E13L + ch E13L E12L E11L + K14 + w14) := by
  have hconst :
      (0x24b9a00a#32 + 0x3f0ad907#32 + S1 0x82412611#32 +
        ch 0x82412611#32 0xf8883994#32 0xb709b9e4#32 + 0x9bdc06a7#32) =
      (0x24b9a00a#32 + 0x9e2b27ed#32 + S1 0xa87dbd19#32 +
        ch 0xa87dbd19#32 0xbc4a3994#32 0xff01b8e4#32 + 0x9bdc06a7#32) := by
    decide
  dsimp only
  rw [hconst]

-- ============================================================================
-- THEOREM 3: Exact Mod-2^k Lossless Waist Laws on `dA[14]` (`b = 30` & `b = 31`)
-- ============================================================================

private theorem bv32_eq_mod_of_and_eq {k : Nat} (hk : k ≤ 32) (x y : W32)
    (h : x &&& BitVec.ofNat 32 (2 ^ k - 1) = y &&& BitVec.ofNat 32 (2 ^ k - 1)) :
    x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
  have hnat := congrArg BitVec.toNat h
  have hlt : 2 ^ k - 1 < 2 ^ 32 := by
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  have hland : ∀ z : W32, (z &&& BitVec.ofNat 32 (2 ^ k - 1)).toNat = z.toNat % 2 ^ k := by
    intro z
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]
  rw [hland, hland] at hnat
  exact hnat

private theorem maj_and_eq {k : Nat} (a xL xR yL yR : W32)
    (hx : xL &&& BitVec.ofNat 32 (2 ^ k - 1) = xR &&& BitVec.ofNat 32 (2 ^ k - 1))
    (hy : yL &&& BitVec.ofNat 32 (2 ^ k - 1) = yR &&& BitVec.ofNat 32 (2 ^ k - 1)) :
    maj a xR yR &&& BitVec.ofNat 32 (2 ^ k - 1) = maj a xL yL &&& BitVec.ofNat 32 (2 ^ k - 1) := by
  ext i hi
  simp only [maj, BitVec.getElem_and, BitVec.getElem_xor]
  have hxi := congrArg (fun v => v[i]'hi) hx
  have hyi := congrArg (fun v => v[i]'hi) hy
  simp only [BitVec.getElem_and] at hxi hyi
  by_cases hm : (BitVec.ofNat 32 (2 ^ k - 1))[i]'hi = true
  · simp only [hm, Bool.and_true] at hxi hyi ⊢
    rw [hxi, hyi]
  · simp only [hm, Bool.and_false]

private theorem sub_mod_eq_zero_of_mod_eq {k : Nat} (hk : k ≤ 32) (x y : W32)
    (h : x.toNat % 2 ^ k = y.toNat % 2 ^ k) : (x - y).toNat % 2 ^ k = 0 := by
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hsub : (x - y).toNat = (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, Nat.add_comm]
  rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
  have hy_le : y.toNat ≤ 2 ^ 32 := Nat.le_of_lt y.isLt
  have h1 : (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ k =
      ((x.toNat % 2 ^ k) + (2 ^ 32 - y.toNat) % 2 ^ k) % 2 ^ k := Nat.add_mod _ _ _
  rw [h1, h, ← Nat.add_mod, Nat.add_sub_cancel' hy_le]
  exact Nat.mod_eq_zero_of_dvd hdvd

/-- Exact `b = 30` lossless waist law: `AE-18` + `A16[0..4]` equal + `A15[0..4]` equal
    forces `(A14R - A14L) % 32 = 0` (so `A14L[0..4] = A14R[0..4]`). -/
theorem b30_ae18_forces_da14_mod32_zero
    (A17 A16L A16R A15L A15R A14L A14R : W32)
    (h16 : A16L &&& 0x1f#32 = A16R &&& 0x1f#32)
    (h15 : A15L &&& 0x1f#32 = A15R &&& 0x1f#32)
    (hae18 : (A14R - A14L) + 0xc0000000#32 = maj A17 A16R A15R - maj A17 A16L A15L) :
    (A14R - A14L).toNat % 32 = 0 := by
  have hmaj : maj A17 A16R A15R &&& BitVec.ofNat 32 (2 ^ 5 - 1) =
              maj A17 A16L A15L &&& BitVec.ofNat 32 (2 ^ 5 - 1) :=
    maj_and_eq (k := 5) A17 A16L A16R A15L A15R h16 h15
  have hmaj_mod := bv32_eq_mod_of_and_eq (k := 5) (by omega) _ _ hmaj
  have hdmaj0 : (maj A17 A16R A15R - maj A17 A16L A15L).toNat % 32 = 0 :=
    sub_mod_eq_zero_of_mod_eq (k := 5) (by omega) _ _ hmaj_mod
  have hda : A14R - A14L = (maj A17 A16R A15R - maj A17 A16L A15L) - 0xc0000000#32 := by
    rw [← hae18, bv_add_sub_cancel_right]
  rw [hda]
  exact sub_mod_eq_zero_of_mod_eq (k := 5) (by omega) _ _ (by rw [hdmaj0]; decide)

/-- Exact `b = 31` lossless waist law: `AE-18` + `A16[0..5]` equal + `A15[0..5]` equal
    forces `(A14R - A14L) % 64 = 0` (proving `xA14[0..5] = 0` costs 0.000 bits!). -/
theorem b31_ae18_forces_da14_mod64_zero
    (A17 A16L A16R A15L A15R A14L A14R : W32)
    (h16 : A16L &&& 0x3f#32 = A16R &&& 0x3f#32)
    (h15 : A15L &&& 0x3f#32 = A15R &&& 0x3f#32)
    (hae18 : (A14R - A14L) + 0x80000000#32 = maj A17 A16R A15R - maj A17 A16L A15L) :
    (A14R - A14L).toNat % 64 = 0 := by
  have hmaj : maj A17 A16R A15R &&& BitVec.ofNat 32 (2 ^ 6 - 1) =
              maj A17 A16L A15L &&& BitVec.ofNat 32 (2 ^ 6 - 1) :=
    maj_and_eq (k := 6) A17 A16L A16R A15L A15R h16 h15
  have hmaj_mod := bv32_eq_mod_of_and_eq (k := 6) (by omega) _ _ hmaj
  have hdmaj0 : (maj A17 A16R A15R - maj A17 A16L A15L).toNat % 64 = 0 :=
    sub_mod_eq_zero_of_mod_eq (k := 6) (by omega) _ _ hmaj_mod
  have hda : A14R - A14L = (maj A17 A16R A15R - maj A17 A16L A15L) - 0x80000000#32 := by
    rw [← hae18, bv_add_sub_cancel_right]
  rw [hda]
  exact sub_mod_eq_zero_of_mod_eq (k := 6) (by omega) _ _ (by rw [hdmaj0]; decide)

-- ============================================================================
-- THEOREM 4: `rotl1_valV04_A12_16_E14_16` Forces `AL[15][0..3] = 0xE`
-- ============================================================================

def v04_base_A12 : W32 := 0xb05379b0#32
def v04_base_A13 : W32 := 0x7ebc3f20#32
def v04_base_A14 : W32 := 0x7a9eaca0#32
def v04_base_A15 : W32 := 0x4d3f1e90#32
def v04_base_A16 : W32 := 0x991fa990#32
def v04_base_E16 : W32 := 0x2eed0d30#32
def v04_base_lhs : W32 := v04_base_A16 + v04_base_A12 - v04_base_E16

def v04_check_triple (x15 x14 x13 : Fin 16) : Bool :=
  let a15 := v04_base_A15 + BitVec.ofNat 32 x15.val
  let a14 := v04_base_A14 + BitVec.ofNat 32 x14.val
  let a13 := v04_base_A13 + BitVec.ofNat 32 x13.val
  let rhs := S0 a15 + maj a15 a14 a13
  let shifted := (rhs - v04_base_lhs + 15#32).toNat
  !(shifted ≤ 45) || (x15.val == 14)

private theorem v04_check_all_triples :
    ∀ x15 : Fin 16, ∀ x14 : Fin 16, ∀ x13 : Fin 16, v04_check_triple x15 x14 x13 = true := by
  decide

private theorem shifted_le_45 (x16 x12 xe16 : Fin 16) :
    (BitVec.ofNat 32 x16.val + BitVec.ofNat 32 x12.val - BitVec.ofNat 32 xe16.val + 15#32).toNat ≤ 45 := by
  have hx16 : (BitVec.ofNat 32 x16.val).toNat = x16.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx12 : (BitVec.ofNat 32 x12.val).toNat = x12.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hxe16 : (BitVec.ofNat 32 xe16.val).toNat = xe16.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hre : BitVec.ofNat 32 x16.val + BitVec.ofNat 32 x12.val - BitVec.ofNat 32 xe16.val + 15#32 =
      BitVec.ofNat 32 (x16.val + x12.val + (15 - xe16.val)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_add, hx16, hx12, hxe16]
    have h15 : (15#32 : W32).toNat = 15 := rfl
    rw [h15, BitVec.toNat_ofNat]
    have hlt1 : x16.val + x12.val < 2 ^ 32 := by omega
    have hlt2 : x16.val + x12.val + (15 - xe16.val) < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.add_comm (2 ^ 32 - xe16.val)]
    by_cases hge : xe16.val ≤ x16.val + x12.val
    · have ha : x16.val + x12.val + (2 ^ 32 - xe16.val) = 2 ^ 32 + (x16.val + x12.val - xe16.val) := by omega
      rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have hb : x16.val + x12.val + (2 ^ 32 - xe16.val) < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hb]
      have hc : x16.val + x12.val + (2 ^ 32 - xe16.val) + 15 =
          2 ^ 32 + (x16.val + x12.val + (15 - xe16.val)) := by omega
      rw [hc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hre, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exact `rotl1_valV04` algebraic forcing theorem: locking bits 4..31 of `AL[12..16], EL[16]`
    to `rotl1(CORE_351)` forces `AL[15]`'s low nibble `x15 = 14 (0xE)` for ALL choices of
    the remaining low nibbles `x12, x13, x14, x16, xe16 : Fin 16`. -/
theorem rotl1_valV04_ae16_forces_a15_lo4
    (x12 x13 x14 x15 x16 xe16 : Fin 16)
    (hae16 :
      (v04_base_A16 + BitVec.ofNat 32 x16.val) + (v04_base_A12 + BitVec.ofNat 32 x12.val) =
      (v04_base_E16 + BitVec.ofNat 32 xe16.val) +
        S0 (v04_base_A15 + BitVec.ofNat 32 x15.val) +
        maj (v04_base_A15 + BitVec.ofNat 32 x15.val)
            (v04_base_A14 + BitVec.ofNat 32 x14.val)
            (v04_base_A13 + BitVec.ofNat 32 x13.val)) :
    x15.val = 14 := by
  let a15 := v04_base_A15 + BitVec.ofNat 32 x15.val
  let a14 := v04_base_A14 + BitVec.ofNat 32 x14.val
  let a13 := v04_base_A13 + BitVec.ofNat 32 x13.val
  have hrhs : S0 a15 + maj a15 a14 a13 - v04_base_lhs =
      BitVec.ofNat 32 x16.val + BitVec.ofNat 32 x12.val - BitVec.ofNat 32 xe16.val := by
    have hsub1 : (v04_base_A16 + BitVec.ofNat 32 x16.val) + (v04_base_A12 + BitVec.ofNat 32 x12.val) -
        (v04_base_E16 + BitVec.ofNat 32 xe16.val) = S0 a15 + maj a15 a14 a13 := by
      dsimp only [a15, a14, a13]
      rw [hae16, BitVec.add_assoc (v04_base_E16 + BitVec.ofNat 32 xe16.val), BitVec.add_comm (v04_base_E16 + BitVec.ofNat 32 xe16.val), bv_add_sub_cancel_right]
    rw [← hsub1, v04_base_lhs]
    have hre : ∀ A B C x y z : W32, (A + x) + (B + y) - (C + z) - (A + B - C) = x + y - z := by
      intro A B C x y z
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      rw [BitVec.neg_add, BitVec.neg_add, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_neg]
      have h1 : A + x + (B + y) + (-C + -z) + (-A + -B + C) =
          (A + -A) + (B + -B) + (C + -C) + (x + y + -z) := by ac_rfl
      rw [h1, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    exact hre _ _ _ _ _ _
  have hle : (S0 (v04_base_A15 + BitVec.ofNat 32 x15.val) +
      maj (v04_base_A15 + BitVec.ofNat 32 x15.val)
          (v04_base_A14 + BitVec.ofNat 32 x14.val)
          (v04_base_A13 + BitVec.ofNat 32 x13.val) - v04_base_lhs + 15#32).toNat ≤ 45 := by
    change (S0 a15 + maj a15 a14 a13 - v04_base_lhs + 15#32).toNat ≤ 45
    rw [hrhs]
    exact shifted_le_45 x16 x12 xe16
  have hchk := v04_check_all_triples x15 x14 x13
  unfold v04_check_triple at hchk
  dsimp only at hchk
  rw [decide_eq_true hle] at hchk
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
  exact hchk

#print axioms b29_qdelta12_unsound_refutation
#print axioms k30_l13_forces_de14_zero
#print axioms b30_ae18_forces_da14_mod32_zero
#print axioms b31_ae18_forces_da14_mod64_zero
#print axioms rotl1_valV04_ae16_forces_a15_lo4

end DofAlgebraRefutations
