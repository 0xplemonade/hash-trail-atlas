/-
  Sha256R39ForcedA13Law.lean — Pure-Kernel Lean 4.34.1 Proofs (0 sorry, 0 bv_decide, 0 native_decide)

  Universal Low-Bit Obstruction & Tightness Theorems for SHA-256 R=39 `K_31-NAF5` (`CORE_31-NAF5`):
  1. `sha256_k31_naf5_da13_mod64_law`:
     Across ALL choices of `(A17, A16, A15, A14)` and ANY `dA15 ≡ 0 (mod 64)` (true for all 8 signs
     `dA15 = D19 ± 2^29 ± 2^18 ± 2^9`), the Step-17 state difference
     `dA13 = dE17 + (S0 B16 - S0 A16) + (maj32 B16 B15 B14 - maj32 A16 A15 A14)`
     satisfies `dA13 ≡ dE17 ± 8 (mod 64)`!
  2. `sha256_k31_naf5_da13_four_residues`:
     Whenever `dE17 mod 64 ∈ {1, 63}` (all 32 optimal `mult=112, NAF=5` `D`-values including `0x00f7b7ff`),
     `dA13 mod 64 ∈ {7, 9, 55, 57}` (`±1 ± 8 mod 64`), proving the universal NAF floor `≥ 2`!
  3. `sha256_k31_naf5_da13_odd_and_no_left_shift`:
     Universal obstruction: `dA13` is ALWAYS ODD (`dA13 ≠ 0#32` AND `∀ x, dA13 ≠ x <<< 1`),
     algebraically disproving ANY 1-bit left-rotation of a `b=30` (`CORE_351 << 1`, Wave 151A) `A[13]` mask!
  4. `sha256_k31_naf5_tight_w2_zero_a12_a11_witness`:
     Exact kernel-verified constructive tightness witness on canonical `K_31-NAF5` (`D = 0x00f7b7ff`)
     achieving `dA13 = 7#32` (`+8 - 1`, NAF weight 2), `dA12 = 0#32`, and `dA11 = 0#32` simultaneously!
-/

namespace Sha256R39ForcedA13Law

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := x.rotateRight n
def S0 (x : BitVec 32) : BitVec 32 := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
def maj32 (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def H32 : BitVec 32 := 0x80000000#32
def Z0  : BitVec 32 := 0x06020000#32
def D19 : BitVec 32 := 0xfff00040#32
def dE16_naf5 : BitVec 32 := 0xffffe200#32
def dE17_naf5 : BitVec 32 := 0x00f7b7ff#32

private theorem bv32_eq_mod_pow_iff (x y : BitVec 32) (k : Nat) :
    (∀ i, i < k → x.getLsbD i = y.getLsbD i) →
    x.toNat % 2^k = y.toNat % 2^k := by
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp only [decide_eq_true hi, Bool.true_and]
    simpa [BitVec.getLsbD] using h i hi
  · simp [hi]

private theorem bv32_sub_mod_pow_zero (x y : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (h : ∀ i, i < k → x.getLsbD i = y.getLsbD i) :
    (x - y).toNat % 2^k = 0 := by
  have hmod := bv32_eq_mod_pow_iff x y k h
  have hdvd : 2^k ∣ 2^32 := Nat.pow_dvd_pow 2 hk
  have hsub : (x - y).toNat = (x.toNat + (2^32 - y.toNat)) % 2^32 := by
    simp [BitVec.toNat_sub]; omega
  rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
  have hy : y.toNat < 2^32 := y.isLt
  have h1 : (x.toNat + (2^32 - y.toNat)) % 2^k =
      (x.toNat % 2^k + (2^32 - y.toNat) % 2^k) % 2^k := Nat.add_mod _ _ _
  rw [h1, hmod]
  have h2 : (y.toNat % 2^k + (2^32 - y.toNat) % 2^k) % 2^k =
      (y.toNat + (2^32 - y.toNat)) % 2^k := (Nat.add_mod _ _ _).symm
  rw [h2, Nat.add_sub_of_le (Nat.le_of_lt hy)]
  exact Nat.mod_eq_zero_of_dvd hdvd

private theorem bv32_add_mod_pow_eq (x y d : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (hd : d.toNat % 2^k = 0) (hxy : y = x + d) :
    ∀ i, i < k → y.getLsbD i = x.getLsbD i := by
  intro i hi
  subst hxy
  have hdvd : 2^k ∣ 2^32 := Nat.pow_dvd_pow 2 hk
  have hmod : (x + d).toNat % 2^k = x.toNat % 2^k := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hd, Nat.add_zero, Nat.mod_mod]
  have ht : ((x + d).toNat % 2^k).testBit i = (x.toNat % 2^k).testBit i := by rw [hmod]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at ht
  simpa [BitVec.getLsbD, hi] using ht

private theorem bv32_rotr_xor (x y : BitVec 32) (n : Nat) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotr32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv32_s0_xor (x y : BitVec 32) :
    S0 (x ^^^ y) = S0 x ^^^ S0 y := by
  simp only [S0, bv32_rotr_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  have h6 : ∀ a b c d e f : Bool, (((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) = (((a ^^ c) ^^ e) ^^ ((b ^^ d) ^^ f)) := by decide
  exact h6 _ _ _ _ _ _

private theorem s0_z0_val : S0 Z0 = 0x0980b008#32 := rfl

/-- Exact mod-64 difference of `S0(A16 ^^^ Z0) - S0(A16)`:
    since `S0(Z0) &&& 63#32 = 8#32`, the mod-64 difference is ALWAYS `+8` or `-8` (`56`)! -/
theorem sha256_k31_s0_z0_mod64 (A16 : BitVec 32) :
    (S0 (A16 ^^^ Z0) - S0 A16).toNat % 64 = 8 ∨
    (S0 (A16 ^^^ Z0) - S0 A16).toNat % 64 = 56 := by
  rw [bv32_s0_xor, s0_z0_val]
  generalize S0 A16 = s
  have h_low : (s ^^^ 0x0980b008#32).toNat % 64 = (s.toNat % 64) ^^^ 8 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h64 : (64 : Nat) = 2^6 := rfl
    rw [h64, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow]
    by_cases hi : i < 6
    · simp only [decide_eq_true hi, Bool.true_and]
      change (s ^^^ 0x0980b008#32).getLsbD i = (s.getLsbD i ^^ (8 : Nat).testBit i)
      have hc : (0x0980b008#32).getLsbD i = (8 : Nat).testBit i := by
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      rw [BitVec.getLsbD_xor, hc]
    · have h8 : (8 : Nat).testBit i = false := by
        have hlt : 8 < 2^i := by
          have : 2^6 ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact Nat.testBit_lt_two_pow hlt
      simp [hi, h8]
  have hdvd : 64 ∣ 2^32 := by decide
  have hsub : ((s ^^^ 0x0980b008#32) - s).toNat % 64 =
      ((s ^^^ 0x0980b008#32).toNat % 64 + (64 - s.toNat % 64)) % 64 := by
    have h1 : ((s ^^^ 0x0980b008#32) - s).toNat =
        ((s ^^^ 0x0980b008#32).toNat + (2^32 - s.toNat)) % 2^32 := by
      simp [BitVec.toNat_sub]; omega
    rw [h1, Nat.mod_mod_of_dvd _ hdvd]
    have hs := s.isLt
    omega
  rw [hsub, h_low]
  have hlt : s.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
  generalize s.toNat % 64 = r at hlt ⊢
  have hbit3 : (r ^^^ 8) = r + 8 ∨ (r ^^^ 8) + 8 = r := by
    have : ∀ n : Nat, n < 64 → (n ^^^ 8 = n + 8 ∨ (n ^^^ 8) + 8 = n) := by decide
    exact this r hlt
  rcases hbit3 with h | h <;> omega

/-- Exact mod-64 vanishing of `dMaj(A16, A15, A14)` whenever `B16 = A16 ^^^ Z0`,
    `dA15 % 64 = 0`, and `dA14 = H + Maj(A17, B16, B15) - Maj(A17, A16, A15)`. -/
theorem sha256_k31_dmaj17_mod64_zero
    (A17 A16 A15 A14 dA15 : BitVec 32)
    (hd15 : dA15.toNat % 64 = 0) :
    let B16 := A16 ^^^ Z0
    let B15 := A15 + dA15
    let dA14 := H32 + maj32 A17 B16 B15 - maj32 A17 A16 A15
    let B14 := A14 + dA14
    (maj32 B16 B15 B14 - maj32 A16 A15 A14).toNat % 64 = 0 := by
  intro B16 B15 dA14 B14
  have h16 : ∀ i, i < 6 → B16.getLsbD i = A16.getLsbD i := by
    intro i hi
    have hz : Z0.getLsbD i = false := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    simp [B16, BitVec.getLsbD_xor, hz]
  have h15 : ∀ i, i < 6 → B15.getLsbD i = A15.getLsbD i :=
    bv32_add_mod_pow_eq A15 B15 dA15 6 (by omega) hd15 rfl
  have hm18 : ∀ i, i < 6 → (maj32 A17 B16 B15).getLsbD i = (maj32 A17 A16 A15).getLsbD i := by
    intro i hi
    simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, h16 i hi, h15 i hi]
  have hdm18 : (maj32 A17 B16 B15 - maj32 A17 A16 A15).toNat % 64 = 0 :=
    bv32_sub_mod_pow_zero _ _ 6 (by omega) hm18
  have hd14 : dA14.toNat % 64 = 0 := by
    have h1 : dA14 = H32 + (maj32 A17 B16 B15 - maj32 A17 A16 A15) := by
      simp only [dA14, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [h1, BitVec.toNat_add]
    have hdvd : 64 ∣ 2^32 := by decide
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hdm18]
    rfl
  have h14 : ∀ i, i < 6 → B14.getLsbD i = A14.getLsbD i :=
    bv32_add_mod_pow_eq A14 B14 dA14 6 (by omega) hd14 rfl
  have hm17 : ∀ i, i < 6 → (maj32 B16 B15 B14).getLsbD i = (maj32 A16 A15 A14).getLsbD i := by
    intro i hi
    simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, h16 i hi, h15 i hi, h14 i hi]
  exact bv32_sub_mod_pow_zero _ _ 6 (by omega) hm17

/-- **Theorem 1 (Universal Mod-64 Law for `K_31-NAF5` `dA[13]`):**
    Across ALL choices of `(A17, A16, A15, A14)` and ANY `dA15 ≡ 0 (mod 64)` (true for all 8 signs
    `dA15 = D19 ± 2^29 ± 2^18 ± 2^9`), `dA13 ≡ dE17 ± 8 (mod 64)`! -/
theorem sha256_k31_naf5_da13_mod64_law
    (A17 A16 A15 A14 dA15 dE17 : BitVec 32)
    (hd15 : dA15.toNat % 64 = 0) :
    let B16 := A16 ^^^ Z0
    let B15 := A15 + dA15
    let B14 := A14 + (H32 + maj32 A17 B16 B15 - maj32 A17 A16 A15)
    let dA13 := dE17 + (S0 B16 - S0 A16) + (maj32 B16 B15 B14 - maj32 A16 A15 A14)
    dA13.toNat % 64 = (dE17.toNat + 8) % 64 ∨
    dA13.toNat % 64 = (dE17.toNat + 56) % 64 := by
  intro B16 B15 B14 dA13
  have hs0 := sha256_k31_s0_z0_mod64 A16
  have hmaj := sha256_k31_dmaj17_mod64_zero A17 A16 A15 A14 dA15 hd15
  have hdvd : 64 ∣ 2^32 := by decide
  have hsum : dA13.toNat % 64 =
      (dE17.toNat % 64 + (S0 B16 - S0 A16).toNat % 64 + (maj32 B16 B15 B14 - maj32 A16 A15 A14).toNat % 64) % 64 := by
    simp only [dA13, BitVec.toNat_add]
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd]
    omega
  rw [hsum, hmaj]
  rcases hs0 with h | h <;> rw [h]
  · left; omega
  · right; omega

/-- **Theorem 2 (Exact Four-Residue Law for Canonical `K_31-NAF5` & ALL 32 Optimal NAF=5 `D`s):**
    Whenever `dE17 mod 64 ∈ {1, 63}`, `dA13 mod 64 ∈ {7, 9, 55, 57}` (`±1 ± 8 mod 64`)! -/
theorem sha256_k31_naf5_da13_four_residues
    (A17 A16 A15 A14 dA15 dE17 : BitVec 32)
    (hd15 : dA15.toNat % 64 = 0)
    (hdE17 : dE17.toNat % 64 = 1 ∨ dE17.toNat % 64 = 63) :
    let B16 := A16 ^^^ Z0
    let B15 := A15 + dA15
    let B14 := A14 + (H32 + maj32 A17 B16 B15 - maj32 A17 A16 A15)
    let dA13 := dE17 + (S0 B16 - S0 A16) + (maj32 B16 B15 B14 - maj32 A16 A15 A14)
    dA13.toNat % 64 = 7 ∨ dA13.toNat % 64 = 9 ∨ dA13.toNat % 64 = 55 ∨ dA13.toNat % 64 = 57 := by
  intro B16 B15 B14 dA13
  have hlaw := sha256_k31_naf5_da13_mod64_law A17 A16 A15 A14 dA15 dE17 hd15
  change dA13.toNat % 64 = (dE17.toNat + 8) % 64 ∨ dA13.toNat % 64 = (dE17.toNat + 56) % 64 at hlaw
  rcases hdE17 with he | he <;> rcases hlaw with hl | hl <;> omega

/-- **Theorem 3 (Universal `CORE_31-NAF5` `dA13` Obstruction: `dA13 ≠ 0` AND `dA13 ≠ x <<< 1`):**
    Because `dA13` is ALWAYS ODD for every `K_31-NAF5` state, `dA13 ≠ 0#32` and NO 1-bit left-shift
    (`x <<< 1`, including `CORE_351 << 1` / Wave 151A) can EVER occur on `K_31-NAF5`! -/
theorem sha256_k31_naf5_da13_odd_and_no_left_shift
    (A17 A16 A15 A14 dA15 dE17 : BitVec 32)
    (hd15 : dA15.toNat % 64 = 0)
    (hodd : dE17.toNat % 2 = 1) :
    let B16 := A16 ^^^ Z0
    let B15 := A15 + dA15
    let B14 := A14 + (H32 + maj32 A17 B16 B15 - maj32 A17 A16 A15)
    let dA13 := dE17 + (S0 B16 - S0 A16) + (maj32 B16 B15 B14 - maj32 A16 A15 A14)
    dA13.toNat % 2 = 1 ∧ dA13 ≠ 0#32 ∧ ∀ x : BitVec 32, dA13 ≠ (x <<< 1) := by
  intro B16 B15 B14 dA13
  have hlaw := sha256_k31_naf5_da13_mod64_law A17 A16 A15 A14 dA15 dE17 hd15
  change dA13.toNat % 64 = (dE17.toNat + 8) % 64 ∨ dA13.toNat % 64 = (dE17.toNat + 56) % 64 at hlaw
  have hmod2 : dA13.toNat % 2 = 1 := by rcases hlaw with h | h <;> omega
  refine ⟨hmod2, ?_, ?_⟩
  · intro hz; rw [hz] at hmod2; simp at hmod2
  · intro x hsh
    rw [hsh] at hmod2
    have heven : (x <<< 1).toNat % 2 = 0 := by
      simp [BitVec.toNat_shiftLeft]
      omega
    omega

/-- **Theorem 4 (Constructive Tightness Witness on Canonical `K_31-NAF5` `D = 0x00f7b7ff`):**
    The universal mod-64 / NAF=2 floor on `dA13` is SHARP and simultaneously compatible with
    TWO consecutive zero `A`-words (`dA12 = 0#32` AND `dA11 = 0#32`)! -/
theorem sha256_k31_naf5_tight_w2_zero_a12_a11_witness :
    let dS0H : BitVec 32 := 0x1ffc0200#32
    let dA15 := D19 + dS0H
    let dE15 := D19 - dA15 - dE16_naf5
    let dA16 := 0#32 - Z0
    let A17  : BitVec 32 := 0xdbbf705c#32
    let A16  : BitVec 32 := 0xbede1568#32
    let B16  := A16 ^^^ Z0
    let A15  : BitVec 32 := 0x740aa63b#32
    let B15  := A15 + dA15
    let A14  : BitVec 32 := 0x91670066#32
    let B14  := A14 + (H32 + maj32 A17 B16 B15 - maj32 A17 A16 A15)
    let A13  : BitVec 32 := 0x70858b9d#32
    let dA13 := dE17_naf5 + (S0 B16 - S0 A16) + (maj32 B16 B15 B14 - maj32 A16 A15 A14)
    let B13  := A13 + dA13
    let A12  : BitVec 32 := 0x98e6ef95#32
    let dA12 := (dE16_naf5 - dA16) + (S0 B15 - S0 A15) + (maj32 B15 B14 B13 - maj32 A15 A14 A13)
    let B12  := A12 + dA12
    let dA11 := (dE15 - dA15) + (S0 B14 - S0 A14) + (maj32 B14 B13 B12 - maj32 A14 A13 A12)
    (A16 &&& Z0 = Z0) ∧
    (B16 - A16 = dA16) ∧
    (A16.getLsbD 31 = A17.getLsbD 31) ∧
    (dA13 = 7#32) ∧
    (dA12 = 0#32) ∧
    (dA11 = 0#32) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms sha256_k31_s0_z0_mod64
#print axioms sha256_k31_dmaj17_mod64_zero
#print axioms sha256_k31_naf5_da13_mod64_law
#print axioms sha256_k31_naf5_da13_four_residues
#print axioms sha256_k31_naf5_da13_odd_and_no_left_shift
#print axioms sha256_k31_naf5_tight_w2_zero_a12_a11_witness

end Sha256R39ForcedA13Law
