/-!
Pure-kernel Lean 4.35 formalization of:
  - Part A (SHA-256 Step 11 Super-Mother Laws, Wave 42):
    - Exact FIPS-180-4 `Sigma0`, `Maj`, and Step 11 `dE11` modular expansion.
    - Universal `xA10 = 0x2000` (`1 << 13`) theorem: `dSigma0(A10)` is always odd
      (`&&& 1 = 1`), `dMaj(A10, A9, A8)` vanishes on all 13 low bits `0..12`
      whenever `A9, A8` match on bits `0..12`, and `dE11` is unconditionally odd
      (`ctz(dE11) = 0`) when the spine parity `dA11 + dD10` is even (in
      particular when `dA11 = dD10 = 0`).
    - Universal `xA10 = 0x00400000` (`1 << 22`) sister theorem: `dSigma0(A10)` is
      always odd AND `dMaj(A10, A9, A8)` vanishes on all 22 low bits `0..21`,
      likewise forcing `ctz(dE11) = 0`.
    - Contrast theorem for `xA10 = 0x00000004` (`1 << 2`): hits bit 0 via
      `ROTR 2`, but injects nonzero `dMaj` at bit 2 (`∃ a a9 a8`).
    - Syzygy zero-propagation law: `dW18 - dW27 = 0 → (dW18 = 0 ↔ dW27 = 0)`.
    - Concrete non-vacuous witnesses for `1 << 13`, `1 << 22`, and `1 << 2`.
  - Part B (BLAKE3 `r = 3` Exact Slide & `cv[7]` Inversion Laws):
    - Official BLAKE3 Quarter-Round `G` with rotations `(16, 12, 8, 7)` and
      official message permutation `[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]`.
    - Exact `(cv0, m0) -> (cv0 - delta, m0 + delta)` slide invariance for
      `R0_Col G0`, full Round-0 Column + Diagonal state, and `R1_Col G0, G1, G3`.
    - Exact `R1_Col G2` entry localization: `(a, b, c, d, mx)` and first-half
      state `(a1, d1, c1, b1)` stay invariant; `delta` enters Round 1 only via
      `my = m[0] + delta`.
    - Exact `cv[7]` algebraic inversion `b = rotl12 (rotl7 b' ^^^ c') ^^^ (c' - d')`
      and independence from `(cv[3], m[6], m[7], IV[3], flags)`.
    - Concrete non-vacuous witness using standard BLAKE3 IV words and a nonzero
      slide delta.

Attribution:
  - SHA-256 Double-Claw / `< 2^80` and comparative carry-soliton structures
    credit Dariia Porechna (`@dariolina`, valid Yukon submission
    `ef0e26f8-c821-488c-9326-8eaf0b223028`).
  - Wave 42 SHA-256 `xA10 = 0x2000` / `0x00400000` Super-Mother analysis and
    Trail research credit Lamb (`@lamb356`) and CyberAxe (`@Jbenisek`).
  - BLAKE3 differential trail structures and `r = 3` research credit
    `@omergoldz` and Devon Jonte.

All proofs check directly in the Lean 4.35 kernel using only standard kernel
foundations (`propext`, `Classical.choice`, `Quot.sound`, or none).
-/

namespace Sha256Bit13SuperMotherAndBlake3SlideProofs

-- ============================================================================
-- Section 0: Pure-Kernel `BitVec 32` Group, Bit-Mask, and Rotation Helpers
-- ============================================================================

private theorem bv_sub_eq {w : Nat} (x y : BitVec w) : x - y = x + (-y) :=
  BitVec.sub_eq_add_neg x y

private theorem bv_neg_add {w : Nat} (x y : BitVec w) : -(x + y) = (-x) + (-y) := by
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + (-x) = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : (-x) + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_add_sub_cancel {w : Nat} (x y : BitVec w) : x + y - y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_add_cancel {w : Nat} (x y : BitVec w) : x - y + y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_neg_add_self, BitVec.add_zero]

private theorem bv_eq_of_sub_eq_zero {w : Nat} {x y : BitVec w} (h : x - y = 0#w) : x = y := by
  have h1 : x = (x - y) + y := (bv_sub_add_cancel x y).symm
  rw [h1, h, BitVec.zero_add]

private theorem bv_xor_cancel_right {w : Nat} (x y : BitVec w) : (x ^^^ y) ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv_rotR_rotL_cancel (x : BitVec 32) (n : Nat) :
    (x.rotateRight n).rotateLeft n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]
  have hlt : n % 32 < 32 := Nat.mod_lt n (by omega)
  by_cases h1 : i < n % 32
  · have h2 : ¬ (32 - n % 32 + i < 32 - n % 32) := by omega
    have h3 : 32 - n % 32 + i < 32 := by omega
    simp [hi, h1, h2, h3]
  · have h2 : i - n % 32 < 32 - n % 32 := by omega
    have h3 : n % 32 + (i - n % 32) = i := by omega
    simp [hi, h1, h2, h3]

private theorem bv_and_one_eq_one_iff (x : BitVec 32) :
    (x &&& 1#32 = 1#32) ↔ x.getLsbD 0 = true := by
  constructor
  · intro h
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) h
    simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [BitVec.getLsbD_and, BitVec.getLsbD_one]
      simpa using h
    · simp [BitVec.getLsbD_one, hi0]

private theorem bv_and_one_eq_zero_iff (x : BitVec 32) :
    (x &&& 1#32 = 0#32) ↔ x.getLsbD 0 = false := by
  constructor
  · intro h
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) h
    simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      simpa using h
    · simp [BitVec.getLsbD_one, hi0]

private theorem bv_getLsbD_zero_eq_mod2 (x : BitVec 32) :
    x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  simp [BitVec.getLsbD, Nat.testBit_zero]

private theorem bv_sub_getLsbD_zero (x y : BitVec 32) :
    (x - y).getLsbD 0 = xor (x.getLsbD 0) (y.getLsbD 0) := by
  rw [bv_getLsbD_zero_eq_mod2, bv_getLsbD_zero_eq_mod2, bv_getLsbD_zero_eq_mod2]
  have hsub : (x - y).toNat = (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 := BitVec.toNat_sub x y
  have hy : y.toNat < 2 ^ 32 := y.isLt
  rw [hsub]
  have hmod : ((2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32) % 2 =
      (2 ^ 32 - y.toNat + x.toNat) % 2 := by omega
  rw [hmod]
  by_cases hx1 : x.toNat % 2 = 1 <;> by_cases hy1 : y.toNat % 2 = 1 <;>
    simp [hx1, hy1] <;> omega

private theorem bv_add_getLsbD_zero (x y : BitVec 32) :
    (x + y).getLsbD 0 = xor (x.getLsbD 0) (y.getLsbD 0) := by
  rw [bv_getLsbD_zero_eq_mod2, bv_getLsbD_zero_eq_mod2, bv_getLsbD_zero_eq_mod2]
  have hadd : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 32 := BitVec.toNat_add x y
  rw [hadd]
  have hmod : ((x.toNat + y.toNat) % 2 ^ 32) % 2 = (x.toNat + y.toNat) % 2 := by omega
  rw [hmod]
  by_cases hx1 : x.toNat % 2 = 1 <;> by_cases hy1 : y.toNat % 2 = 1 <;>
    simp [hx1, hy1] <;> omega

private theorem bv_neg_getLsbD_zero (x : BitVec 32) :
    (-x).getLsbD 0 = x.getLsbD 0 := by
  have h : (-x) = 0#32 - x := by rw [bv_sub_eq, BitVec.zero_add]
  rw [h, bv_sub_getLsbD_zero]
  simp

private theorem bv_toNat_mod_eq_of_low_bits {k : Nat} (x y : BitVec 32)
    (h : ∀ i, i < k → x.getLsbD i = y.getLsbD i) :
    x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · have := h i hi
    simp only [BitVec.getLsbD] at this
    simp [hi, this]
  · simp [hi]

private theorem bv_sub_low_bits_zero_of_eq {k : Nat} (hk : k ≤ 32) (x y : BitVec 32)
    (h : ∀ i, i < k → x.getLsbD i = y.getLsbD i) :
    ∀ i, i < k → (x - y).getLsbD i = false := by
  have hmod : x.toNat % 2 ^ k = y.toNat % 2 ^ k := bv_toNat_mod_eq_of_low_bits x y h
  have hdiv : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  rcases hdiv with ⟨q, hq⟩
  have hsub : (x - y).toNat = (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 := BitVec.toNat_sub x y
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have hx0 : x.toNat = x.toNat / 2 ^ k * 2 ^ k + x.toNat % 2 ^ k := (Nat.div_add_mod' _ _).symm
  have hy0 : y.toNat = y.toNat / 2 ^ k * 2 ^ k + y.toNat % 2 ^ k := (Nat.div_add_mod' _ _).symm
  have hdvd_diff : 2 ^ k ∣ (2 ^ 32 - y.toNat + x.toNat) := by
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hq_eq : 2 ^ 32 = q * 2 ^ k := by rw [hq, Nat.mul_comm]
    have hqy : y.toNat / 2 ^ k ≤ q := by
      have : y.toNat / 2 ^ k * 2 ^ k ≤ q * 2 ^ k := by
        calc y.toNat / 2 ^ k * 2 ^ k ≤ y.toNat := Nat.div_mul_le_self _ _
          _ ≤ 2 ^ 32 := Nat.le_of_lt hy
          _ = q * 2 ^ k := hq_eq
      exact Nat.le_of_mul_le_mul_right this hpow_pos
    have hsum : 2 ^ 32 - y.toNat + x.toNat =
        (q - y.toNat / 2 ^ k + x.toNat / 2 ^ k) * 2 ^ k := by
      rw [Nat.add_mul, Nat.sub_mul, ← hq_eq]
      omega
    exact ⟨q - y.toNat / 2 ^ k + x.toNat / 2 ^ k, by rw [Nat.mul_comm, ← hsum]⟩
  have hsub_mod : (x - y).toNat % 2 ^ k = 0 := by
    rw [hsub]
    have hdvd_32 : 2 ^ k ∣ 2 ^ 32 := ⟨q, hq⟩
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff hdvd_32).mpr hdvd_diff)
  intro i hi
  have htb : ((x - y).toNat % 2 ^ k).testBit i = (x - y).toNat.testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [hi]
  rw [hsub_mod, Nat.zero_testBit] at htb
  simp only [BitVec.getLsbD]
  exact htb.symm

private theorem bv_and_mask_eq_imp_bits {k : Nat} {mask x y : BitVec 32}
    (hmask : ∀ i, i < k → mask.getLsbD i = true)
    (heq : x &&& mask = y &&& mask) :
    ∀ i, i < k → x.getLsbD i = y.getLsbD i := by
  intro i hi
  have h := congrArg (fun v : BitVec 32 => v.getLsbD i) heq
  simpa [BitVec.getLsbD_and, hmask i hi] using h

private theorem bv_and_mask_eq_zero_of_bits {k : Nat} {mask z : BitVec 32}
    (hmask_hi : ∀ i, i < 32 → k ≤ i → mask.getLsbD i = false)
    (hz : ∀ i, i < k → z.getLsbD i = false) :
    z &&& mask = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hik : i < k
  · simp [hz i hik]
  · simp [hmask_hi i hi (Nat.le_of_not_lt hik)]

private theorem mask13_bit_true : ∀ i, i < 13 → (0x1fff#32).getLsbD i = true := by
  intro i hi
  have h : (0x1fff#32).toNat = 2 ^ 13 - 1 := rfl
  rw [BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem mask13_bit_false : ∀ i, i < 32 → 13 ≤ i → (0x1fff#32).getLsbD i = false := by
  intro i _ hi2
  have h : (0x1fff#32).toNat = 2 ^ 13 - 1 := rfl
  rw [BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_false (by omega)

private theorem mask22_bit_true : ∀ i, i < 22 → (0x3fffff#32).getLsbD i = true := by
  intro i hi
  have h : (0x3fffff#32).toNat = 2 ^ 22 - 1 := rfl
  rw [BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem mask22_bit_false : ∀ i, i < 32 → 22 ≤ i → (0x3fffff#32).getLsbD i = false := by
  intro i _ hi2
  have h : (0x3fffff#32).toNat = 2 ^ 22 - 1 := rfl
  rw [BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_false (by omega)

private theorem bv_single_bit_getLsbD_ne (a : BitVec 32) (k : Nat) (hk : k < 32) :
    (a ^^^ (1#32 <<< k)).getLsbD k = !(a.getLsbD k) := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  simp [hk]

private theorem bv_single_bit_getLsbD_other (a : BitVec 32) (k i : Nat)
    (hi : i < 32) (hne : i ≠ k) :
    (a ^^^ (1#32 <<< k)).getLsbD i = a.getLsbD i := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  by_cases hle : k ≤ i
  · have hsub_ne : i - k ≠ 0 := by omega
    simp [hi, BitVec.getLsbD_one, hsub_ne]
  · have hlt : i < k := by omega
    simp [hi, hlt]

-- ============================================================================
-- Section 1: Part A — SHA-256 `Sigma0`, `Maj`, Step 11 `dE11`, and Wave 42 Laws
-- ============================================================================

/-- FIPS-180-4 SHA-256 `Σ₀(x) = ROTR²(x) ⊕ ROTR¹³(x) ⊕ ROTR²²(x)`. -/
def Sigma0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

/-- FIPS-180-4 SHA-256 majority function `Maj(a, b, c) = (a ∧ b) ⊕ (a ∧ c) ⊕ (b ∧ c)`. -/
def Maj (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- SHA-256 Step 11 `E₁₁` expressed via `A₁₁, D₁₀ (= A₇), A₁₀, A₉, A₈`:
    since `A₁₁ = T₁ + Σ₀(A₁₀) + Maj(A₁₀, A₉, A₈)` and `E₁₁ = D₁₀ + T₁`,
    `E₁₁ = A₁₁ + D₁₀ - Σ₀(A₁₀) - Maj(A₁₀, A₉, A₈)`. -/
def step11E (a11 a10 a9 a8 d10 : BitVec 32) : BitVec 32 :=
  a11 + d10 - Sigma0 a10 - Maj a10 a9 a8

/-- Step 11 modular difference `dE₁₁ = E₁₁R - E₁₁L`. -/
def step11_dE (a11R a11L a10R a10L a9R a9L a8R a8L d10R d10L : BitVec 32) : BitVec 32 :=
  step11E a11R a10R a9R a8R d10R - step11E a11L a10L a9L a8L d10L

private theorem sigma0_bit0 (x : BitVec 32) :
    (Sigma0 x).getLsbD 0 = xor (xor (x.getLsbD 2) (x.getLsbD 13)) (x.getLsbD 22) := by
  simp [Sigma0]

private theorem sigma0_flip_rot_bit_odd (a : BitVec 32) (k : Nat)
    (hk : k = 2 ∨ k = 13 ∨ k = 22) :
    ((Sigma0 (a ^^^ (1#32 <<< k)) - Sigma0 a) &&& 1#32) = 1#32 := by
  rw [bv_and_one_eq_one_iff, bv_sub_getLsbD_zero, sigma0_bit0, sigma0_bit0]
  rcases hk with rfl | rfl | rfl
  · rw [bv_single_bit_getLsbD_ne a 2 (by omega),
        bv_single_bit_getLsbD_other a 2 13 (by omega) (by omega),
        bv_single_bit_getLsbD_other a 2 22 (by omega) (by omega)]
    cases a.getLsbD 2 <;> cases a.getLsbD 13 <;> cases a.getLsbD 22 <;> rfl
  · rw [bv_single_bit_getLsbD_other a 13 2 (by omega) (by omega),
        bv_single_bit_getLsbD_ne a 13 (by omega),
        bv_single_bit_getLsbD_other a 13 22 (by omega) (by omega)]
    cases a.getLsbD 2 <;> cases a.getLsbD 13 <;> cases a.getLsbD 22 <;> rfl
  · rw [bv_single_bit_getLsbD_other a 22 2 (by omega) (by omega),
        bv_single_bit_getLsbD_other a 22 13 (by omega) (by omega),
        bv_single_bit_getLsbD_ne a 22 (by omega)]
    cases a.getLsbD 2 <;> cases a.getLsbD 13 <;> cases a.getLsbD 22 <;> rfl

private theorem maj_bit_congr {aR aL bR bL cR cL : BitVec 32} {i : Nat}
    (ha : aR.getLsbD i = aL.getLsbD i)
    (hb : bR.getLsbD i = bL.getLsbD i)
    (hc : cR.getLsbD i = cL.getLsbD i) :
    (Maj aR bR cR).getLsbD i = (Maj aL bL cL).getLsbD i := by
  simp [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb, hc]

/-- **Exact Step 11 `dE₁₁` Modular Expansion:**
    `dE₁₁ = -(Σ₀(A₁₀R) - Σ₀(A₁₀L)) - (Maj(A₁₀R, A₉R, A₈R) - Maj(A₁₀L, A₉L, A₈L)) + (A₁₁R - A₁₁L) + (D₁₀R - D₁₀L)`. -/
theorem step11_dE_decomp (a11R a11L a10R a10L a9R a9L a8R a8L d10R d10L : BitVec 32) :
    step11_dE a11R a11L a10R a10L a9R a9L a8R a8L d10R d10L =
      -(Sigma0 a10R - Sigma0 a10L)
      - (Maj a10R a9R a8R - Maj a10L a9L a8L)
      + (a11R - a11L)
      + (d10R - d10L) := by
  simp only [step11_dE, step11E, bv_sub_eq, bv_neg_add, BitVec.neg_neg]
  ac_rfl

/-- **Wave 42 `xA10 = 0x2000` (`1 << 13`) Odd-`dΣ₀` Theorem:**
    For ALL `a : BitVec 32`, flipping bit 13 flips bit 0 of `Σ₀(a)` via `ROTR¹³`,
    so `(Σ₀(a ⊕ 0x2000) - Σ₀(a)) ∧ 1 = 1` unconditionally. -/
theorem bit13_sigma0_bit0_odd (a : BitVec 32) :
    ((Sigma0 (a ^^^ 0x2000#32) - Sigma0 a) &&& 1#32) = 1#32 := by
  have hmask : (0x2000#32 : BitVec 32) = 1#32 <<< 13 := rfl
  rw [hmask]
  exact sigma0_flip_rot_bit_odd a 13 (Or.inr (Or.inl rfl))

/-- **Wave 42 `xA10 = 0x2000` (`1 << 13`) Low-13-Bit Zero-`dMaj` Theorem:**
    Whenever `A₉` and `A₈` agree on bits `0..12` (`&&& 0x1fff`), flipping bit 13
    of `A₁₀` induces ZERO carry/difference in `Maj(A₁₀, A₉, A₈)` across ALL
    13 low bits `0..12`. -/
theorem bit13_maj_low13_zero (a a9R a9L a8R a8L : BitVec 32)
    (h9 : a9R &&& 0x1fff#32 = a9L &&& 0x1fff#32)
    (h8 : a8R &&& 0x1fff#32 = a8L &&& 0x1fff#32) :
    ((Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L) &&& 0x1fff#32) = 0#32 := by
  have h9b := bv_and_mask_eq_imp_bits mask13_bit_true h9
  have h8b := bv_and_mask_eq_imp_bits mask13_bit_true h8
  have hmaj : ∀ i, i < 13 → (Maj (a ^^^ 0x2000#32) a9R a8R).getLsbD i = (Maj a a9L a8L).getLsbD i := by
    intro i hi
    have hmask : (0x2000#32 : BitVec 32) = 1#32 <<< 13 := rfl
    have ha : (a ^^^ 0x2000#32).getLsbD i = a.getLsbD i := by
      rw [hmask]
      exact bv_single_bit_getLsbD_other a 13 i (by omega) (by omega)
    exact maj_bit_congr ha (h9b i hi) (h8b i hi)
  have hzero := bv_sub_low_bits_zero_of_eq (k := 13) (by omega) _ _ hmaj
  exact bv_and_mask_eq_zero_of_bits mask13_bit_false hzero

/-- **Wave 42 `xA10 = 0x2000` Guarantees `ctz(dE₁₁) = 0` (Even Spine Parity Form):**
    Even under arbitrary spine differences `(dA₁₁, dD₁₀)` with even sum parity
    and matching bit 0 on `(A₉, A₈)`, flipping bit 13 of `A₁₀` forces `dE₁₁` odd. -/
theorem bit13_ctz_dE11_zero_of_even_spine
    (a11R a11L a a9R a9L a8R a8L d10R d10L : BitVec 32)
    (h9 : a9R &&& 1#32 = a9L &&& 1#32)
    (h8 : a8R &&& 1#32 = a8L &&& 1#32)
    (hspine : (((a11R - a11L) + (d10R - d10L)) &&& 1#32) = 0#32) :
    (step11_dE a11R a11L (a ^^^ 0x2000#32) a a9R a9L a8R a8L d10R d10L &&& 1#32) = 1#32 := by
  have hs0 : (Sigma0 (a ^^^ 0x2000#32) - Sigma0 a).getLsbD 0 = true :=
    (bv_and_one_eq_one_iff _).mp (bit13_sigma0_bit0_odd a)
  have h9_0 : a9R.getLsbD 0 = a9L.getLsbD 0 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) h9
    simpa [BitVec.getLsbD_and] using this
  have h8_0 : a8R.getLsbD 0 = a8L.getLsbD 0 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) h8
    simpa [BitVec.getLsbD_and] using this
  have ha_0 : (a ^^^ 0x2000#32).getLsbD 0 = a.getLsbD 0 := by
    have hmask : (0x2000#32 : BitVec 32) = 1#32 <<< 13 := rfl
    rw [hmask]
    exact bv_single_bit_getLsbD_other a 13 0 (by omega) (by omega)
  have hmaj_0 : (Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L).getLsbD 0 = false := by
    rw [bv_sub_getLsbD_zero, maj_bit_congr ha_0 h9_0 h8_0]
    exact Bool.xor_self _
  have hsp_0 : ((a11R - a11L) + (d10R - d10L)).getLsbD 0 = false :=
    (bv_and_one_eq_zero_iff _).mp hspine
  rw [step11_dE_decomp, bv_and_one_eq_one_iff]
  have hrearr :
      -(Sigma0 (a ^^^ 0x2000#32) - Sigma0 a)
        - (Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L)
        + (a11R - a11L) + (d10R - d10L) =
      (-(Sigma0 (a ^^^ 0x2000#32) - Sigma0 a)
        - (Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L))
      + ((a11R - a11L) + (d10R - d10L)) := by
    simp only [bv_sub_eq]; ac_rfl
  rw [hrearr, bv_add_getLsbD_zero, bv_sub_getLsbD_zero, bv_neg_getLsbD_zero, hs0, hmaj_0, hsp_0]
  rfl

/-- **Wave 42 `xA10 = 0x2000` Guarantees `ctz(dE₁₁) = 0` (`dA₁₁ = dD₁₀ = 0` Form):**
    Combining `bit13_sigma0_bit0_odd` and `bit13_maj_low13_zero`, whenever `A₁₁`
    and `D₁₀ (= A₇)` match and `A₉, A₈` agree on bits `0..12`, `dE₁₁` is
    unconditionally odd (`dE₁₁ ∧ 1 = 1`, i.e. `ctz(dE₁₁) = 0`). -/
theorem bit13_guarantees_ctz_dE11_zero
    (a11 a a9R a9L a8R a8L d10 : BitVec 32)
    (h9 : a9R &&& 0x1fff#32 = a9L &&& 0x1fff#32)
    (h8 : a8R &&& 0x1fff#32 = a8L &&& 0x1fff#32) :
    (step11_dE a11 a11 (a ^^^ 0x2000#32) a a9R a9L a8R a8L d10 d10 &&& 1#32) = 1#32 := by
  have h9_0 : a9R &&& 1#32 = a9L &&& 1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hb := bv_and_mask_eq_imp_bits mask13_bit_true h9 0 (by omega)
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hb]
    · simp [BitVec.getLsbD_one, hi0]
  have h8_0 : a8R &&& 1#32 = a8L &&& 1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hb := bv_and_mask_eq_imp_bits mask13_bit_true h8 0 (by omega)
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hb]
    · simp [BitVec.getLsbD_one, hi0]
  have hsp : (((a11 - a11) + (d10 - d10)) &&& 1#32) = 0#32 := by
    simp [BitVec.sub_self]
  exact bit13_ctz_dE11_zero_of_even_spine a11 a11 a a9R a9L a8R a8L d10 d10 h9_0 h8_0 hsp

/-- **Wave 42 `xA10 = 0x00400000` (`1 << 22`) Super-Mother Sister Theorem:**
    Flipping bit 22 flips bit 0 of `Σ₀(a)` via `ROTR²²` unconditionally AND
    leaves `Maj(A₁₀, A₉, A₈)` difference identically zero across ALL 22 low bits
    `0..21` (`&&& 0x3fffff = 0`) whenever `A₉, A₈` agree on bits `0..21`. -/
theorem bit22_sigma0_bit0_odd_and_maj_low22_zero (a a9R a9L a8R a8L : BitVec 32)
    (h9 : a9R &&& 0x3fffff#32 = a9L &&& 0x3fffff#32)
    (h8 : a8R &&& 0x3fffff#32 = a8L &&& 0x3fffff#32) :
    ((Sigma0 (a ^^^ 0x00400000#32) - Sigma0 a) &&& 1#32) = 1#32 ∧
    ((Maj (a ^^^ 0x00400000#32) a9R a8R - Maj a a9L a8L) &&& 0x3fffff#32) = 0#32 := by
  have hmask : (0x00400000#32 : BitVec 32) = 1#32 <<< 22 := rfl
  refine ⟨?_, ?_⟩
  · rw [hmask]
    exact sigma0_flip_rot_bit_odd a 22 (Or.inr (Or.inr rfl))
  · have h9b := bv_and_mask_eq_imp_bits mask22_bit_true h9
    have h8b := bv_and_mask_eq_imp_bits mask22_bit_true h8
    have hmaj : ∀ i, i < 22 →
        (Maj (a ^^^ 0x00400000#32) a9R a8R).getLsbD i = (Maj a a9L a8L).getLsbD i := by
      intro i hi
      have ha : (a ^^^ 0x00400000#32).getLsbD i = a.getLsbD i := by
        rw [hmask]
        exact bv_single_bit_getLsbD_other a 22 i (by omega) (by omega)
      exact maj_bit_congr ha (h9b i hi) (h8b i hi)
    have hzero := bv_sub_low_bits_zero_of_eq (k := 22) (by omega) _ _ hmaj
    exact bv_and_mask_eq_zero_of_bits mask22_bit_false hzero

/-- **Wave 42 `xA10 = 0x00400000` Guarantees `ctz(dE₁₁) = 0` (`dA₁₁ = dD₁₀ = 0` Form):**
    Bit-22 companion to `bit13_guarantees_ctz_dE11_zero`. -/
theorem bit22_guarantees_ctz_dE11_zero
    (a11 a a9R a9L a8R a8L d10 : BitVec 32)
    (h9 : a9R &&& 0x3fffff#32 = a9L &&& 0x3fffff#32)
    (h8 : a8R &&& 0x3fffff#32 = a8L &&& 0x3fffff#32) :
    (step11_dE a11 a11 (a ^^^ 0x00400000#32) a a9R a9L a8R a8L d10 d10 &&& 1#32) = 1#32 := by
  have hboth := bit22_sigma0_bit0_odd_and_maj_low22_zero a a9R a9L a8R a8L h9 h8
  have hs0 : (Sigma0 (a ^^^ 0x00400000#32) - Sigma0 a).getLsbD 0 = true :=
    (bv_and_one_eq_one_iff _).mp hboth.1
  have hmaj_0 : (Maj (a ^^^ 0x00400000#32) a9R a8R - Maj a a9L a8L).getLsbD 0 = false := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) hboth.2
    simpa [BitVec.getLsbD_and, mask22_bit_true 0 (by omega)] using this
  rw [step11_dE_decomp, bv_and_one_eq_one_iff]
  simp only [BitVec.sub_self, BitVec.add_zero]
  rw [bv_sub_getLsbD_zero, bv_neg_getLsbD_zero, hs0, hmaj_0]
  rfl

/-- **Why `1 << 13` and `1 << 22` Strictly Dominate `1 << 2`:**
    Flipping bit 2 (`0x00000004`) also guarantees odd `dΣ₀` via `ROTR²` for ALL
    `a : BitVec 32`, BUT injects nonzero `dMaj` already at bit 2
    (witnessed by `a = 0, a9 = 4, a8 = 0`). -/
theorem bit2_sigma0_bit0_odd_but_maj_bit2_nonzero :
    (∀ a : BitVec 32, ((Sigma0 (a ^^^ 0x00000004#32) - Sigma0 a) &&& 1#32) = 1#32) ∧
    (∃ a a9 a8 : BitVec 32,
      ((Maj (a ^^^ 0x00000004#32) a9 a8 - Maj a a9 a8) &&& 0x00000004#32) ≠ 0#32) := by
  refine ⟨?_, ⟨0#32, 4#32, 0#32, by decide⟩⟩
  intro a
  have hmask : (0x00000004#32 : BitVec 32) = 1#32 <<< 2 := rfl
  rw [hmask]
  exact sigma0_flip_rot_bit_odd a 2 (Or.inl rfl)

/-- **Syzygy Zero-Propagation Law:**
    Whenever `dW₁₈ - dW₂₇ = 0`, vanishing of `dW₁₈` is equivalent to vanishing of `dW₂₇`. -/
theorem syz_zero_kills_dW27_for_free (dW18 dW27 : BitVec 32)
    (h : dW18 - dW27 = 0#32) :
    dW18 = 0#32 ↔ dW27 = 0#32 := by
  have heq : dW18 = dW27 := bv_eq_of_sub_eq_zero h
  subst heq
  exact Iff.rfl

/-- **Part A Concrete Non-Vacuous Witness Theorem:**
    Verifies concrete inputs for `1 << 13` (with `A₉, A₈` agreeing on bits `0..12`
    yet differing at bits `13` and `15`), `1 << 22` (agreeing on `0..21` yet
    differing at bits `22` and `24`), and `1 << 2` (nonzero bit-2 `dMaj`). -/
theorem partA_super_mother_witness_nonvacuous :
    let a := 0x12345678#32
    let a9L := 0x00001234#32
    let a9R := 0x00003234#32
    let a8L := 0x00000567#32
    let a8R := 0x00008567#32
    let b9L := 0x00123456#32
    let b9R := 0x00523456#32
    let b8L := 0x00056789#32
    let b8R := 0x01056789#32
    a9R ≠ a9L ∧
    a8R ≠ a8L ∧
    (step11_dE 0x99887766#32 0x99887766#32 (a ^^^ 0x2000#32) a a9R a9L a8R a8L
      0x55443322#32 0x55443322#32 &&& 1#32) = 1#32 ∧
    ((Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L) &&& 0x1fff#32) = 0#32 ∧
    ((Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L)) ≠ 0#32 ∧
    b9R ≠ b9L ∧
    b8R ≠ b8L ∧
    (step11_dE 0x99887766#32 0x99887766#32 (a ^^^ 0x00400000#32) a b9R b9L b8R b8L
      0x55443322#32 0x55443322#32 &&& 1#32) = 1#32 ∧
    ((Maj (a ^^^ 0x00400000#32) b9R b8R - Maj a b9L b8L) &&& 0x3fffff#32) = 0#32 ∧
    ((Maj (a ^^^ 0x00400000#32) b9R b8R - Maj a b9L b8L)) ≠ 0#32 ∧
    ((Maj (0#32 ^^^ 4#32) 4#32 0#32 - Maj 0#32 4#32 0#32) &&& 4#32) = 4#32 := by
  decide

-- ============================================================================
-- Section 2: Part B — BLAKE3 `r = 3` Exact Slide & `cv[7]` Inversion Laws
-- ============================================================================

/-- 4-word 128-bit BLAKE3 Quarter-Round state `(a, b, c, d)` over `BitVec 32`. -/
abbrev State4 := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

/-- Exact official BLAKE3 Quarter-Round `G` with rotation schedule `(16, 12, 8, 7)`. -/
def G : State4 → BitVec 32 → BitVec 32 → State4
  | (a, b, c, d), mx, my =>
    let a1 := a + b + mx
    let d1 := (d ^^^ a1).rotateRight 16
    let c1 := c + d1
    let b1 := (b ^^^ c1).rotateRight 12
    let a2 := a1 + b1 + my
    let d2 := (d1 ^^^ a2).rotateRight 8
    let c2 := c1 + d2
    let b2 := (b1 ^^^ c2).rotateRight 7
    (a2, b2, c2, d2)

/-- First half `(a1, d1, c1, b1)` of BLAKE3 Quarter-Round `G` (before `my` enters). -/
def GFirstHalf : State4 → BitVec 32 → State4
  | (a, b, c, d), mx =>
    let a1 := a + b + mx
    let d1 := (d ^^^ a1).rotateRight 16
    let c1 := c + d1
    let b1 := (b ^^^ c1).rotateRight 12
    (a1, d1, c1, b1)

/-- 16-word BLAKE3 compression state matrix `v[0..15]`. -/
@[ext]
structure State16 where
  v0  : BitVec 32
  v1  : BitVec 32
  v2  : BitVec 32
  v3  : BitVec 32
  v4  : BitVec 32
  v5  : BitVec 32
  v6  : BitVec 32
  v7  : BitVec 32
  v8  : BitVec 32
  v9  : BitVec 32
  v10 : BitVec 32
  v11 : BitVec 32
  v12 : BitVec 32
  v13 : BitVec 32
  v14 : BitVec 32
  v15 : BitVec 32
  deriving DecidableEq

/-- 16-word BLAKE3 message block `m[0..15]`. -/
@[ext]
structure Msg16 where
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
  m12 : BitVec 32
  m13 : BitVec 32
  m14 : BitVec 32
  m15 : BitVec 32
  deriving DecidableEq

/-- Official BLAKE3 message schedule permutation
    `MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]`. -/
def blake3Perm (m : Msg16) : Msg16 :=
  { m0 := m.m2,  m1 := m.m6,  m2 := m.m3,  m3 := m.m10,
    m4 := m.m7,  m5 := m.m0,  m6 := m.m4,  m7 := m.m13,
    m8 := m.m1,  m9 := m.m11, m10 := m.m12, m11 := m.m5,
    m12 := m.m9, m13 := m.m14, m14 := m.m15, m15 := m.m8 }

/-- Shift message word `m[0]` by `+delta`, fixing `m[1..15]`. -/
def Msg16.shiftM0 (m : Msg16) (delta : BitVec 32) : Msg16 :=
  { m with m0 := m.m0 + delta }

/-- Initial BLAKE3 4x4 compression state matrix:
    row 0 = `cv[0..3]`, row 1 = `cv[4..7]`, row 2 = `IV[0..3]`,
    row 3 = `(t0, t1, blockLen, flags)`. -/
def blake3InitState
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags : BitVec 32) :
    State16 :=
  { v0 := cv0, v1 := cv1, v2 := cv2, v3 := cv3,
    v4 := cv4, v5 := cv5, v6 := cv6, v7 := cv7,
    v8 := iv0, v9 := iv1, v10 := iv2, v11 := iv3,
    v12 := t0, v13 := t1, v14 := blockLen, v15 := flags }

/-- BLAKE3 column step (`G0, G1, G2, G3`). -/
def blake3ColStep (s : State16) (m : Msg16) : State16 :=
  let (v0', v4', v8',  v12') := G (s.v0, s.v4, s.v8,  s.v12) m.m0 m.m1
  let (v1', v5', v9',  v13') := G (s.v1, s.v5, s.v9,  s.v13) m.m2 m.m3
  let (v2', v6', v10', v14') := G (s.v2, s.v6, s.v10, s.v14) m.m4 m.m5
  let (v3', v7', v11', v15') := G (s.v3, s.v7, s.v11, s.v15) m.m6 m.m7
  { v0 := v0', v1 := v1', v2 := v2', v3 := v3',
    v4 := v4', v5 := v5', v6 := v6', v7 := v7',
    v8 := v8', v9 := v9', v10 := v10', v11 := v11',
    v12 := v12', v13 := v13', v14 := v14', v15 := v15' }

/-- BLAKE3 diagonal step (`G4, G5, G6, G7`). -/
def blake3DiagStep (s : State16) (m : Msg16) : State16 :=
  let (v0', v5', v10', v15') := G (s.v0, s.v5, s.v10, s.v15) m.m8  m.m9
  let (v1', v6', v11', v12') := G (s.v1, s.v6, s.v11, s.v12) m.m10 m.m11
  let (v2', v7', v8',  v13') := G (s.v2, s.v7, s.v8,  s.v13) m.m12 m.m13
  let (v3', v4', v9',  v14') := G (s.v3, s.v4, s.v9,  s.v14) m.m14 m.m15
  { v0 := v0', v1 := v1', v2 := v2', v3 := v3',
    v4 := v4', v5 := v5', v6 := v6', v7 := v7',
    v8 := v8', v9 := v9', v10 := v10', v11 := v11',
    v12 := v12', v13 := v13', v14 := v14', v15 := v15' }

/-- One full BLAKE3 round (column step followed by diagonal step). -/
def blake3Round (s : State16) (m : Msg16) : State16 :=
  blake3DiagStep (blake3ColStep s m) m

/-- Round-1 column `G0` output using `m1[0..1] = (m[2], m[6])`. -/
def blake3R1ColG0 (s0 : State16) (m : Msg16) : State4 :=
  let m1 := blake3Perm m
  G (s0.v0, s0.v4, s0.v8, s0.v12) m1.m0 m1.m1

/-- Round-1 column `G1` output using `m1[2..3] = (m[3], m[10])`. -/
def blake3R1ColG1 (s0 : State16) (m : Msg16) : State4 :=
  let m1 := blake3Perm m
  G (s0.v1, s0.v5, s0.v9, s0.v13) m1.m2 m1.m3

/-- Round-1 column `G2` output using `m1[4..5] = (m[7], m[0])`. -/
def blake3R1ColG2 (s0 : State16) (m : Msg16) : State4 :=
  let m1 := blake3Perm m
  G (s0.v2, s0.v6, s0.v10, s0.v14) m1.m4 m1.m5

/-- Round-1 column `G3` output using `m1[6..7] = (m[4], m[13])`. -/
def blake3R1ColG3 (s0 : State16) (m : Msg16) : State4 :=
  let m1 := blake3Perm m
  G (s0.v3, s0.v7, s0.v11, s0.v15) m1.m6 m1.m7

/-- Exact closed-form recovery of quarter-round input `b` from `(b', c', d')`. -/
def recoverB (b' c' d' : BitVec 32) : BitVec 32 :=
  ((b'.rotateLeft 7 ^^^ c').rotateLeft 12) ^^^ (c' - d')

/-- **Track 3 BLAKE3 `G0` Exact Slide Invariance:**
    For ALL `cv0, cv4, iv0, t0, m0, m1, delta : BitVec 32`, shifting
    `(cv0, m0) ↦ (cv0 - delta, m0 + delta)` leaves ALL 4 outputs of
    `G(cv0, cv4, iv0, t0, m0, m1)` strictly bit-for-bit identical. -/
theorem blake3_g0_cv0_m0_slide_invariant
    (cv0 cv4 iv0 t0 m0 m1 delta : BitVec 32) :
    G (cv0 - delta, cv4, iv0, t0) (m0 + delta) m1 = G (cv0, cv4, iv0, t0) m0 m1 := by
  have hsum : (cv0 - delta) + cv4 + (m0 + delta) = cv0 + cv4 + m0 := by
    simp only [bv_sub_eq]
    have hre : (cv0 + -delta) + cv4 + (m0 + delta) =
        (cv0 + cv4 + m0) + (-delta + delta) := by ac_rfl
    rw [hre, bv_neg_add_self, BitVec.add_zero]
  simp only [G, hsum]

/-- **Track 3 BLAKE3 Round-0 Column-Step Slide Invariance:**
    Shifting `(cv0, m0) ↦ (cv0 - delta, m0 + delta)` with fixed `cv[1..7]` and
    `m[1..15]` leaves all 16 words of the Round-0 column state identical. -/
theorem blake3_r0_col_slide_invariant
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta : BitVec 32)
    (m : Msg16) :
    blake3ColStep
      (blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
      (m.shiftM0 delta) =
    blake3ColStep
      (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
      m := by
  simp only [blake3ColStep, blake3InitState, Msg16.shiftM0,
    blake3_g0_cv0_m0_slide_invariant]

/-- **Track 3 BLAKE3 Round-0 Column + Diagonal + `R1_Col G0, G1, G3` Exact Slide Invariance:**
    Shifting `(cv0, m0) ↦ (cv0 - delta, m0 + delta)` with fixed `cv[1..7]` and
    `m[1..15]` leaves the entire Round-0 Column state, the entire Round-0
    Column + Diagonal state, AND `R1_Col G0, G1, G3` outputs strictly invariant. -/
theorem blake3_r0_col_diag_r1_g013_slide_invariant
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta : BitVec 32)
    (m : Msg16) :
    let sInitL := blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags
    let sInitR := blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags
    let mR := m.shiftM0 delta
    let r0ColL := blake3ColStep sInitL m
    let r0ColR := blake3ColStep sInitR mR
    let r0L := blake3Round sInitL m
    let r0R := blake3Round sInitR mR
    r0ColR = r0ColL ∧
    r0R = r0L ∧
    blake3R1ColG0 r0R mR = blake3R1ColG0 r0L m ∧
    blake3R1ColG1 r0R mR = blake3R1ColG1 r0L m ∧
    blake3R1ColG3 r0R mR = blake3R1ColG3 r0L m := by
  have hcol :
      blake3ColStep
        (blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        (m.shiftM0 delta) =
      blake3ColStep
        (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        m :=
    blake3_r0_col_slide_invariant cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta m
  have hr0 :
      blake3Round
        (blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        (m.shiftM0 delta) =
      blake3Round
        (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        m := by
    unfold blake3Round
    rw [hcol]
    simp only [blake3DiagStep, Msg16.shiftM0]
  refine ⟨hcol, hr0, ?_, ?_, ?_⟩
  · unfold blake3R1ColG0; rw [hr0]; simp only [blake3Perm, Msg16.shiftM0]
  · unfold blake3R1ColG1; rw [hr0]; simp only [blake3Perm, Msg16.shiftM0]
  · unfold blake3R1ColG3; rw [hr0]; simp only [blake3Perm, Msg16.shiftM0]

/-- **Track 3 BLAKE3 `R1_Col G2` Entry Localization Law:**
    `m[0]` enters Round 1 only as `my` (`m1[5] = m[0]`) inside `R1_Col G2`;
    its state inputs `(v2, v6, v10, v14)`, `mx` (`m[7]`), and entire first-half
    state `(a1, d1, c1, b1)` remain bit-for-bit invariant under the slide. -/
theorem blake3_r1_g2_first_half_and_m0_entry
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta : BitVec 32)
    (m : Msg16) :
    let sInitL := blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags
    let sInitR := blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags
    let mR := m.shiftM0 delta
    let r0L := blake3Round sInitL m
    let r0R := blake3Round sInitR mR
    GFirstHalf (r0R.v2, r0R.v6, r0R.v10, r0R.v14) (blake3Perm mR).m4 =
      GFirstHalf (r0L.v2, r0L.v6, r0L.v10, r0L.v14) (blake3Perm m).m4 ∧
    (blake3Perm mR).m5 = m.m0 + delta ∧
    blake3R1ColG2 r0R mR =
      G (r0L.v2, r0L.v6, r0L.v10, r0L.v14) m.m7 (m.m0 + delta) := by
  have hcol :=
    blake3_r0_col_slide_invariant cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta m
  have hr0 :
      blake3Round
        (blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        (m.shiftM0 delta) =
      blake3Round
        (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        m := by
    unfold blake3Round
    rw [hcol]
    simp only [blake3DiagStep, Msg16.shiftM0]
  refine ⟨?_, rfl, ?_⟩
  · rw [hr0]
    simp only [blake3Perm, Msg16.shiftM0]
  · unfold blake3R1ColG2
    rw [hr0]
    simp only [blake3Perm, Msg16.shiftM0]

/-- **Track 6 BLAKE3 `cv[7]` Exact Inversion Theorem:**
    For ALL `a, b, c, d, mx, my : BitVec 32`, if `(a', b', c', d') = G(a, b, c, d, mx, my)`,
    then `b = rotl12 (rotl7 b' ^^^ c') ^^^ (c' - d')` identically. -/
theorem blake3_g3_cv7_exact_inversion
    (a b c d mx my a' b' c' d' : BitVec 32)
    (h : G (a, b, c, d) mx my = (a', b', c', d')) :
    b = ((b'.rotateLeft 7 ^^^ c').rotateLeft 12) ^^^ (c' - d') := by
  simp only [G, Prod.mk.injEq] at h
  rcases h with ⟨_, hb', hc', hd'⟩
  subst hb'; subst hc'; subst hd'
  rw [bv_rotR_rotL_cancel, bv_xor_cancel_right, bv_add_sub_cancel,
      bv_rotR_rotL_cancel, bv_xor_cancel_right]

/-- **Track 6 BLAKE3 `cv[7]` Independence of `(cv[3], m[6], m[7], IV[3], flags)`:**
    If any two calls to `G` produce the same `(b', c', d')`, their `b` inputs
    MUST be bit-for-bit identical regardless of `a, c, d, mx, my`. -/
theorem blake3_g3_cv7_indep_of_cv3_m6_m7
    (cv3L cv3R cv7L cv7R iv3L iv3R flagsL flagsR m6L m6R m7L m7R : BitVec 32)
    (hb : (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.1 =
          (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.1)
    (hc : (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.2.1 =
          (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.2.1)
    (hd : (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.2.2 =
          (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.2.2) :
    cv7L = cv7R := by
  have hL : cv7L = recoverB
      (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.1
      (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.2.1
      (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.2.2 :=
    blake3_g3_cv7_exact_inversion cv3L cv7L iv3L flagsL m6L m7L _ _ _ _ rfl
  have hR : cv7R = recoverB
      (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.1
      (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.2.1
      (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.2.2 :=
    blake3_g3_cv7_exact_inversion cv3R cv7R iv3R flagsR m6R m7R _ _ _ _ rfl
  rw [hL, hR, hb, hc, hd]

/-- **Track 6 BLAKE3 Round-0 Column `G3` `cv[7]` Exact Recovery:**
    Reading `(v7, v11, v15)` after the Round-0 column step recovers `cv[7]`
    via `recoverB`, independent of `cv[3], IV[3], flags, m[6], m[7]`. -/
theorem blake3_r0_g3_cv7_exact_recovery
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags : BitVec 32)
    (m : Msg16) :
    let r0Col :=
      blake3ColStep
        (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags) m
    recoverB r0Col.v7 r0Col.v11 r0Col.v15 = cv7 := by
  dsimp only [recoverB, blake3ColStep, blake3InitState]
  exact (blake3_g3_cv7_exact_inversion cv3 cv7 iv3 flags m.m6 m.m7 _ _ _ _ rfl).symm

/-- **Part B Concrete Non-Vacuous Witness Theorem:**
    Uses the official BLAKE3 IV words `(0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a)`
    and nonzero `delta = 0x13579bdf` to verify:
    - `(cv0 - delta, m0 + delta) ≠ (cv0, m0)`,
    - Round 0 and `R1_Col G0, G1, G3` are bit-for-bit identical,
    - `R1_Col G2` genuinely changes (so Round-1 slide invariance stops strictly at `G2`),
    - `recoverB` recovers `cv7` exactly from two distinct `(cv3, m6, m7)` calls
      whose `a'` outputs differ. -/
theorem blake3_slide_and_cv7_witness_nonvacuous :
    let cv0 := 0x6a09e667#32
    let cv1 := 0xbb67ae85#32
    let cv2 := 0x3c6ef372#32
    let cv3 := 0xa54ff53a#32
    let cv4 := 0x510e527f#32
    let cv5 := 0x9b05688c#32
    let cv6 := 0x1f83d9ab#32
    let cv7 := 0x5be0cd19#32
    let iv0 := 0x6a09e667#32
    let iv1 := 0xbb67ae85#32
    let iv2 := 0x3c6ef372#32
    let iv3 := 0xa54ff53a#32
    let delta := 0x13579bdf#32
    let m : Msg16 :=
      { m0 := 0x01020304#32, m1 := 0x11121314#32, m2 := 0x21222324#32, m3 := 0x31323334#32,
        m4 := 0x41424344#32, m5 := 0x51525354#32, m6 := 0x61626364#32, m7 := 0x71727374#32,
        m8 := 0x81828384#32, m9 := 0x91929394#32, m10 := 0xa1a2a3a4#32, m11 := 0xb1b2b3b4#32,
        m12 := 0xc1c2c3c4#32, m13 := 0xd1d2d3d4#32, m14 := 0xe1e2e3e4#32, m15 := 0xf1f2f3f4#32 }
    let sInitL := blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 0#32 0#32 64#32 11#32
    let sInitR := blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 0#32 0#32 64#32 11#32
    let mR := m.shiftM0 delta
    let r0L := blake3Round sInitL m
    let r0R := blake3Round sInitR mR
    let g3L := G (cv3, cv7, iv3, 11#32) m.m6 m.m7
    let g3R := G (cv3 ^^^ 0xdeadbeef#32, cv7, iv3, 11#32) (m.m6 + 1#32) (m.m7 ^^^ 0x55aa55aa#32)
    cv0 - delta ≠ cv0 ∧
    mR.m0 ≠ m.m0 ∧
    r0R = r0L ∧
    blake3R1ColG0 r0R mR = blake3R1ColG0 r0L m ∧
    blake3R1ColG1 r0R mR = blake3R1ColG1 r0L m ∧
    blake3R1ColG3 r0R mR = blake3R1ColG3 r0L m ∧
    blake3R1ColG2 r0R mR ≠ blake3R1ColG2 r0L m ∧
    g3L.1 ≠ g3R.1 ∧
    recoverB g3L.2.1 g3L.2.2.1 g3L.2.2.2 = cv7 ∧
    recoverB g3R.2.1 g3R.2.2.1 g3R.2.2.2 = cv7 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · exact (blake3_r0_col_diag_r1_g013_slide_invariant
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0x510e527f#32 0x9b05688c#32 0x1f83d9ab#32 0x5be0cd19#32
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0#32 0#32 64#32 11#32 0x13579bdf#32 _).2.1
  · exact (blake3_r0_col_diag_r1_g013_slide_invariant
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0x510e527f#32 0x9b05688c#32 0x1f83d9ab#32 0x5be0cd19#32
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0#32 0#32 64#32 11#32 0x13579bdf#32 _).2.2.1
  · exact (blake3_r0_col_diag_r1_g013_slide_invariant
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0x510e527f#32 0x9b05688c#32 0x1f83d9ab#32 0x5be0cd19#32
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0#32 0#32 64#32 11#32 0x13579bdf#32 _).2.2.2.1
  · exact (blake3_r0_col_diag_r1_g013_slide_invariant
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0x510e527f#32 0x9b05688c#32 0x1f83d9ab#32 0x5be0cd19#32
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0#32 0#32 64#32 11#32 0x13579bdf#32 _).2.2.2.2
  · decide

-- ============================================================================
-- Section 3: Kernel Foundation Audit (`#print axioms`)
-- ============================================================================

#print axioms step11_dE_decomp
#print axioms bit13_sigma0_bit0_odd
#print axioms bit13_maj_low13_zero
#print axioms bit13_ctz_dE11_zero_of_even_spine
#print axioms bit13_guarantees_ctz_dE11_zero
#print axioms bit22_sigma0_bit0_odd_and_maj_low22_zero
#print axioms bit22_guarantees_ctz_dE11_zero
#print axioms bit2_sigma0_bit0_odd_but_maj_bit2_nonzero
#print axioms syz_zero_kills_dW27_for_free
#print axioms partA_super_mother_witness_nonvacuous
#print axioms blake3_g0_cv0_m0_slide_invariant
#print axioms blake3_r0_col_slide_invariant
#print axioms blake3_r0_col_diag_r1_g013_slide_invariant
#print axioms blake3_r1_g2_first_half_and_m0_entry
#print axioms blake3_g3_cv7_exact_inversion
#print axioms blake3_g3_cv7_indep_of_cv3_m6_m7
#print axioms blake3_r0_g3_cv7_exact_recovery
#print axioms blake3_slide_and_cv7_witness_nonvacuous

end Sha256Bit13SuperMotherAndBlake3SlideProofs
