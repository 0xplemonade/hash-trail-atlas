/-!
# Sha256R39SisterGeometryHolonomyProofs

Pure-kernel Lean 4 (core library only: no imports, no Mathlib) for bit-level and integer-level identities used in
the 39-round / 40-round `b = 31` SHA-256 analysis.  The statements are over `BitVec 32` with the unmodified
FIPS 180-4 functions (plus Boolean and `Int` models for the step-21 sign bookkeeping); every proof is closed by
the kernel, and the `#print axioms` block at the end of the namespace reports only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

What is proved
1. `Sigma1` syzygies.  `sigma1_Y0_exact`, `sigma1_Z0_exact`: `Sigma1 0x00100040 = 0x00006201` and
   `Sigma1 0x06020000 = 0x0118C843`.  `getLsbD_Sigma1`, `syzygy_bit0/9/13/14`: for ALL `x`,
   `Sigma1(x)[0] = x[6] ^ x[11] ^ x[25]`, `[9] = x[15] ^ x[20] ^ x[2]`, `[13] = x[19] ^ x[24] ^ x[6]`,
   `[14] = x[20] ^ x[25] ^ x[7]`.  `clean_e19_four_syzygy_collapse`: if `e19[6] = 0` and `e19[20] = 1` these four
   bits are the stated XOR (or negated XOR) of the remaining input bits.  `bit25_carry_dE17_invariance`: the two
   numeric identities `0x02000000 - 0x01084801 = 0x01000000 - 0x00084801 = 0x00f7b7ff`.
2. `Ch` invariance.  `ch_active_matched_invariant`, `ch_common_bit_modular_invariant`,
   `ch18_signed_match_invariant`: for all `e, fL, fR, gL, gR` and `i < 32`, flipping bit `i` of `e` leaves
   `Ch e fR gR - Ch e fL gL` (mod `2^32`) unchanged when `fL[i] = gL[i]` and `fR[i] = gR[i]`, or when
   `fL[i] = fR[i]` and `gL[i] = gR[i]`.
3. Step-21 sign bookkeeping.  `step21_mod_iff_int_zero`: for the modelled sums, congruence to `0` mod `2^32` is
   equivalent to equality to `0` in `Int`.  `core32_step21_exact_bijection`: for every sign assignment of the five
   core bits and of `(y6, y20)` (that is `2^5 * 2^2 = 128` assignments) the equation holds iff the listed
   sign relations hold, and these leave exactly the two branches stated in the theorem.
   `z0_phantom_bit_cancellation`, `z0_phantom_full_vector_cancellation`: any ternary coefficient vector on the
   bits `{17, 25, 26}` can be cancelled by suitable `e18, e19` bits.  `syzygy1_bit25_26_borrow_obstruction`,
   `syzygy1_bit25_26_unlocked_when_e19_25_true`: the integer bound `>= 2^25` for the locked case and the exact
   cancellation for the unlocked case.
4. `soliton_7r_dw0_collision_8r`: for the listed concrete 8-step data (first eight SHA-256 round constants, chosen
   message words, initial states differing by `+1` in `a`) the state difference moves one register per step
   (`a -> b -> ... -> h`) for seven steps with equal message words, and the eighth step with message words that
   differ by `-1` leads to equal states.  This is a local collision of the 8-step state iteration, not a hash
   collision.
5. `sigma1_carry_focusing`: `sigma1 (0x3 <<< b) = 0xF <<< (b + 13)` for `b <= 8`.
   `stage2_v82_pc18_indep_u10`, `stage2_v82_e23_indep_u8`, `stage2_v82_e24_indep_u9`,
   `stage2_v82_tc_lin_indep_u7`: four Boolean XOR expressions are independent of one of their variables.

Credits: Dariia Porechna (`@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`; the `b = 31`
Double-Claw line of work), Devon Jonte (`b = 30 -> b = 31` insight and BLAKE3 work), Li et al. (ePrint 2026/1120;
Table 23), Lamb (`@lamb356`), Cyberaxe (`@Jbenisek`), and `@omergoldz` (BLAKE3 work).
-/

namespace Sha256R39SisterGeometryHolonomyProofs

/-! ## 0. FIPS 180-4 SHA-256 primitives (`BitVec 32`) -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def Sigma0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def Sigma1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def sigma0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def sigma1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def Ch (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def Maj (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

structure ShaState where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
deriving DecidableEq, Repr

def shaStep (st : ShaState) (k w : BitVec 32) : ShaState :=
  let t1 := st.h + Sigma1 st.e + Ch st.e st.f st.g + k + w
  let t2 := Sigma0 st.a + Maj st.a st.b st.c
  { a := t1 + t2
    b := st.a
    c := st.b
    d := st.c
    e := st.d + t1
    f := st.e
    g := st.f
    h := st.g }

def stateDiff (sL sR : ShaState) : ShaState :=
  { a := sR.a - sL.a
    b := sR.b - sL.b
    c := sR.c - sL.c
    d := sR.d - sL.d
    e := sR.e - sL.e
    f := sR.f - sL.f
    g := sR.g - sL.g
    h := sR.h - sL.h }

def Y0 : BitVec 32 := 0x00100040#32
def Z0 : BitVec 32 := 0x06020000#32

/-! ## 1. Step-20 `Sigma1` syzygies (universal over `BitVec 32`) -/

private theorem getLsbD_rotr32_lt (x : BitVec 32) (n i : Nat) (hn : n < 32) (hi : i < 32) :
    (rotr32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  unfold rotr32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i + n < 32
  · have hlt : i < 32 - n := by omega
    have hmod : (i + n) % 32 = i + n := Nat.mod_eq_of_lt h
    rw [hmod]
    simp [hi, hlt, Nat.add_comm]
  · have hge : ¬ (i < 32 - n) := by omega
    have hge32 : 32 ≤ n + i := by omega
    have hfalse : x.getLsbD (n + i) = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hge32))
    have hmod : (i + n) % 32 = i - (32 - n) := by omega
    rw [hfalse, hmod]
    simp [hi, hge]

theorem sigma1_Y0_exact : Sigma1 Y0 = 0x00006201#32 := rfl

theorem sigma1_Z0_exact : Sigma1 Z0 = 0x0118C843#32 := rfl

theorem getLsbD_Sigma1 (x : BitVec 32) (i : Nat) (hi : i < 32) :
    (Sigma1 x).getLsbD i =
      (x.getLsbD ((i + 6) % 32) ^^ x.getLsbD ((i + 11) % 32) ^^ x.getLsbD ((i + 25) % 32)) := by
  unfold Sigma1
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  rw [getLsbD_rotr32_lt x 6 i (by decide) hi]
  rw [getLsbD_rotr32_lt x 11 i (by decide) hi]
  rw [getLsbD_rotr32_lt x 25 i (by decide) hi]

/-- Syzygy 1 (Bit-25): Sigma1(x)[0] = x[6] XOR x[11] XOR x[25] for all x. -/
theorem syzygy_bit0 (x : BitVec 32) :
    (Sigma1 x).getLsbD 0 = (x.getLsbD 6 ^^ x.getLsbD 11 ^^ x.getLsbD 25) := by
  simpa using getLsbD_Sigma1 x 0 (by decide)

/-- Syzygy 2 (Bits 2 & 15): Sigma1(x)[9] = x[15] XOR x[20] XOR x[2] for all x. -/
theorem syzygy_bit9 (x : BitVec 32) :
    (Sigma1 x).getLsbD 9 = (x.getLsbD 15 ^^ x.getLsbD 20 ^^ x.getLsbD 2) := by
  simpa using getLsbD_Sigma1 x 9 (by decide)

/-- Syzygy 3 (Baseline CH18-V5): Sigma1(x)[13] = x[19] XOR x[24] XOR x[6] for all x. -/
theorem syzygy_bit13 (x : BitVec 32) :
    (Sigma1 x).getLsbD 13 = (x.getLsbD 19 ^^ x.getLsbD 24 ^^ x.getLsbD 6) := by
  simpa using getLsbD_Sigma1 x 13 (by decide)

/-- Syzygy 4 (Bits 7 & 25): Sigma1(x)[14] = x[20] XOR x[25] XOR x[7] for all x. -/
theorem syzygy_bit14 (x : BitVec 32) :
    (Sigma1 x).getLsbD 14 = (x.getLsbD 20 ^^ x.getLsbD 25 ^^ x.getLsbD 7) := by
  simpa using getLsbD_Sigma1 x 14 (by decide)

/-- Step-20 clean-`E19` collapse: when `E19[6] = 0` and `E19[20] = 1`, the four bits `{0, 9, 13, 14}` of
    `Sigma1 E19` are affine functions (XOR, possibly negated) of `E19[{2, 7, 11, 15, 19, 24, 25}]`. -/
theorem clean_e19_four_syzygy_collapse (e19 : BitVec 32)
    (h6 : e19.getLsbD 6 = false) (h20 : e19.getLsbD 20 = true) :
    (Sigma1 e19).getLsbD 0 = (e19.getLsbD 11 ^^ e19.getLsbD 25) ∧
    (Sigma1 e19).getLsbD 9 = !(e19.getLsbD 15 ^^ e19.getLsbD 2) ∧
    (Sigma1 e19).getLsbD 13 = (e19.getLsbD 19 ^^ e19.getLsbD 24) ∧
    (Sigma1 e19).getLsbD 14 = !(e19.getLsbD 25 ^^ e19.getLsbD 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [syzygy_bit0, h6]; cases e19.getLsbD 11 <;> cases e19.getLsbD 25 <;> rfl
  · rw [syzygy_bit9, h20]; cases e19.getLsbD 15 <;> cases e19.getLsbD 2 <;> rfl
  · rw [syzygy_bit13, h6]; cases e19.getLsbD 19 <;> cases e19.getLsbD 24 <;> rfl
  · rw [syzygy_bit14, h20]; cases e19.getLsbD 25 <;> cases e19.getLsbD 7 <;> rfl

/-- Two numeric identities: `2^25 - 0x01084801 = 2^24 - 0x00084801 = 0x00f7b7ff` modulo `2^32`.  They record that
    the replacement of `+2^24` by `-2^24 + 2^25` (which are equal as integers) leaves the value `0x00f7b7ff`
    unchanged; reading this as a carry equivalence that activates a syzygy is an interpretation. -/
theorem bit25_carry_dE17_invariance :
    ((0x02000000#32 - 0x01084801#32 : BitVec 32) = 0x00f7b7ff#32) ∧
    ((0x01000000#32 - 0x00084801#32 : BitVec 32) = 0x00f7b7ff#32) := by
  exact ⟨rfl, rfl⟩

/-! ## 2. Universal `Ch` bitwise-matching modular invariance -/

private theorem getLsbD_Ch (e f g : BitVec 32) (i : Nat) (hi : i < 32) :
    (Ch e f g).getLsbD i = if e.getLsbD i then f.getLsbD i else g.getLsbD i := by
  unfold Ch
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not]
  rw [decide_eq_true hi, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem getLsbD_one_shl (i j : Nat) (hj : j < 32) :
    ((1#32 : BitVec 32) <<< i).getLsbD j = decide (j = i) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : j = i
  · subst h; simp [hj]
  · by_cases hlt : j < i
    · simp [hj, hlt, h]
    · have hne : j - i ≠ 0 := by omega
      have h1 : (1#32 : BitVec 32).getLsbD (j - i) = false := by
        rw [BitVec.getLsbD_ofNat]
        have hpow : 2 ≤ 2 ^ (j - i) := Nat.le_self_pow hne 2
        have hdiv : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (by omega)
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      simp [hj, hlt, h, h1]

private theorem nat_testBit_add_two_pow_of_false (n i k : Nat) (hn : n.testBit i = false) :
    (n + 2 ^ i).testBit k = (n ^^^ 2 ^ i).testBit k := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have hpi : 0 < 2 ^ i := Nat.two_pow_pos i
  have htb_mod : ∀ m t : Nat, m.testBit t = decide (m / 2 ^ t % 2 = 1) := by
    intro m t
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have : m / 2 ^ t % 2 = 0 ∨ m / 2 ^ t % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  rw [htb_mod n i] at hn
  have hmod0 : n / 2 ^ i % 2 = 0 := by
    have : n / 2 ^ i % 2 = 0 ∨ n / 2 ^ i % 2 = 1 := by omega
    rcases this with h | h
    · exact h
    · simp [h] at hn
  rw [htb_mod (n + 2 ^ i) k, htb_mod n k]
  by_cases hki : k = i
  · subst hki
    have hdiv : (n + 2 ^ k) / 2 ^ k = n / 2 ^ k + 1 := Nat.add_div_right n hpi
    rw [hdiv]
    have h1 : (n / 2 ^ k + 1) % 2 = 1 := by omega
    simp [h1, hmod0]
  · have hne : i ≠ k := Ne.symm hki
    simp only [decide_eq_false hne, Bool.xor_false]
    by_cases hlt : k < i
    · have hpow : 2 ^ i = 2 ^ (i - k) * 2 ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv : (n + 2 ^ i) / 2 ^ k = n / 2 ^ k + 2 ^ (i - k) := by
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      have heven : 2 ^ (i - k) % 2 = 0 := by
        have : 2 ^ (i - k) = 2 * 2 ^ (i - k - 1) := by
          conv => lhs; rw [show i - k = (i - k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      rw [hdiv]
      have : (n / 2 ^ k + 2 ^ (i - k)) % 2 = n / 2 ^ k % 2 := by omega
      rw [this]
    · have hgt : i < k := by omega
      have hsplit : n % 2 ^ (i + 1) < 2 ^ i := by
        have h2 := Nat.mod_lt n hpi
        have h3 : n % (2 ^ i * 2) = n % 2 ^ i + 2 ^ i * ((n / 2 ^ i) % 2) := Nat.mod_mul
        rw [Nat.pow_succ, h3, hmod0]
        omega
      have hpowk : 2 ^ k = 2 ^ (i + 1) * 2 ^ (k - (i + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv_step : (n + 2 ^ i) / 2 ^ (i + 1) = n / 2 ^ (i + 1) := by
        have hp1 : 0 < 2 ^ (i + 1) := Nat.two_pow_pos (i + 1)
        have hq := Nat.div_add_mod n (2 ^ (i + 1))
        have hpow1 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
        have hlt2 : n % 2 ^ (i + 1) + 2 ^ i < 2 ^ (i + 1) := by omega
        have hrew : n + 2 ^ i = (n % 2 ^ (i + 1) + 2 ^ i) + 2 ^ (i + 1) * (n / 2 ^ (i + 1)) := by omega
        rw [hrew, Nat.add_mul_div_left _ _ hp1, Nat.div_eq_of_lt hlt2, Nat.zero_add]
      have hdivk : (n + 2 ^ i) / 2 ^ k = n / 2 ^ k := by
        rw [hpowk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_step]
      rw [hdivk]

private theorem xor_bit_eq_add_of_false (x : BitVec 32) (i : Nat) (hi : i < 32)
    (hx : x.getLsbD i = false) :
    x ^^^ (1#32 <<< i) = x + (1#32 <<< i) := by
  have h1shl : ((1#32 : BitVec 32) <<< i).toNat = 2 ^ i := by
    rw [BitVec.toNat_shiftLeft]
    have hpow : 2 ^ i < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hi
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
  have hxnat : x.toNat.testBit i = false := by
    simpa [BitVec.getLsbD] using hx
  have hnat : x.toNat ^^^ 2 ^ i = x.toNat + 2 ^ i := by
    apply Nat.eq_of_testBit_eq
    intro k
    exact (nat_testBit_add_two_pow_of_false x.toNat i k hxnat).symm
  have hlt32 : x.toNat + 2 ^ i < 2 ^ 32 := by
    have hxorlt : x.toNat ^^^ 2 ^ i < 2 ^ 32 :=
      Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) hi)
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add, h1shl, hnat, Nat.mod_eq_of_lt hlt32]

private theorem xor_bit_eq_sub_of_true (x : BitVec 32) (i : Nat) (hi : i < 32)
    (hx : x.getLsbD i = true) :
    x ^^^ (1#32 <<< i) = x - (1#32 <<< i) := by
  let y := x ^^^ (1#32 <<< i)
  have hy : y.getLsbD i = false := by
    show (x ^^^ (1#32 <<< i)).getLsbD i = false
    rw [BitVec.getLsbD_xor, getLsbD_one_shl i i hi, hx]
    simp
  have hadd : y ^^^ (1#32 <<< i) = y + (1#32 <<< i) := xor_bit_eq_add_of_false y i hi hy
  have hyx : y ^^^ (1#32 <<< i) = x := by
    show (x ^^^ (1#32 <<< i)) ^^^ (1#32 <<< i) = x
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [hyx] at hadd
  have : x - (1#32 <<< i) = (y + (1#32 <<< i)) - (1#32 <<< i) := by rw [← hadd]
  rw [this, BitVec.add_sub_cancel]

private theorem bv32_add_sub_add_right (a b c : BitVec 32) : (a + c) - (b + c) = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  omega

private theorem bv32_sub_sub_sub_right (a b c : BitVec 32) : (a - c) - (b - c) = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  omega

/-- Active-matched invariance: if `fL[i] = gL[i]` and `fR[i] = gR[i]`, then flipping `e[i]` leaves both
    `Ch(e, fR, gR)` and `Ch(e, fL, gL)` unchanged, hence also their difference. -/
theorem ch_active_matched_invariant (e fL fR gL gR : BitVec 32) (i : Nat) (hi : i < 32)
    (hL : fL.getLsbD i = gL.getLsbD i) (hR : fR.getLsbD i = gR.getLsbD i) :
    Ch (e ^^^ (1#32 <<< i)) fR gR - Ch (e ^^^ (1#32 <<< i)) fL gL =
      Ch e fR gR - Ch e fL gL := by
  have heqR : Ch (e ^^^ (1#32 <<< i)) fR gR = Ch e fR gR := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [getLsbD_Ch _ _ _ j hj, getLsbD_Ch _ _ _ j hj]
    rw [BitVec.getLsbD_xor, getLsbD_one_shl i j hj]
    by_cases hji : j = i
    · subst hji; rw [hR]; cases e.getLsbD j <;> simp
    · simp [hji]
  have heqL : Ch (e ^^^ (1#32 <<< i)) fL gL = Ch e fL gL := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [getLsbD_Ch _ _ _ j hj, getLsbD_Ch _ _ _ j hj]
    rw [BitVec.getLsbD_xor, getLsbD_one_shl i j hj]
    by_cases hji : j = i
    · subst hji; rw [hL]; cases e.getLsbD j <;> simp
    · simp [hji]
  rw [heqR, heqL]

/-- Common-bit modular invariance: if `fL[i] = fR[i]` and `gL[i] = gR[i]` (also when `f[i] ≠ g[i]`), then
    flipping `e[i]` changes `Ch(e, fR, gR)` and `Ch(e, fL, gL)` by the same signed power `±2^i`, so the
    difference `Ch(e, fR, gR) - Ch(e, fL, gL)` is unchanged modulo `2^32`. -/
theorem ch_common_bit_modular_invariant (e fL fR gL gR : BitVec 32) (i : Nat) (hi : i < 32)
    (hf : fL.getLsbD i = fR.getLsbD i) (hg : gL.getLsbD i = gR.getLsbD i) :
    Ch (e ^^^ (1#32 <<< i)) fR gR - Ch (e ^^^ (1#32 <<< i)) fL gL =
      Ch e fR gR - Ch e fL gL := by
  by_cases hfg : fL.getLsbD i = gL.getLsbD i
  · exact ch_active_matched_invariant e fL fR gL gR i hi hfg (by rw [← hf, hfg, hg])
  · have hxorR : Ch (e ^^^ (1#32 <<< i)) fR gR = Ch e fR gR ^^^ (1#32 <<< i) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_xor, getLsbD_Ch _ _ _ j hj, getLsbD_Ch _ _ _ j hj]
      rw [BitVec.getLsbD_xor, getLsbD_one_shl i j hj]
      by_cases hji : j = i
      · subst hji
        rw [← hf, ← hg]
        cases h1 : fL.getLsbD j <;> cases h2 : gL.getLsbD j
        · exact absurd (h1.trans h2.symm) hfg
        · cases e.getLsbD j <;> simp
        · cases e.getLsbD j <;> simp
        · exact absurd (h1.trans h2.symm) hfg
      · simp [hji]
    have hxorL : Ch (e ^^^ (1#32 <<< i)) fL gL = Ch e fL gL ^^^ (1#32 <<< i) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_xor, getLsbD_Ch _ _ _ j hj, getLsbD_Ch _ _ _ j hj]
      rw [BitVec.getLsbD_xor, getLsbD_one_shl i j hj]
      by_cases hji : j = i
      · subst hji
        cases h1 : fL.getLsbD j <;> cases h2 : gL.getLsbD j
        · exact absurd (h1.trans h2.symm) hfg
        · cases e.getLsbD j <;> simp
        · cases e.getLsbD j <;> simp
        · exact absurd (h1.trans h2.symm) hfg
      · simp [hji]
    have hsame : (Ch e fR gR).getLsbD i = (Ch e fL gL).getLsbD i := by
      rw [getLsbD_Ch _ _ _ i hi, getLsbD_Ch _ _ _ i hi, hf, hg]
    rw [hxorR, hxorL]
    cases hb : (Ch e fL gL).getLsbD i
    · have hbR : (Ch e fR gR).getLsbD i = false := hsame.trans hb
      rw [xor_bit_eq_add_of_false _ i hi hbR, xor_bit_eq_add_of_false _ i hi hb]
      exact bv32_add_sub_add_right _ _ _
    · have hbR : (Ch e fR gR).getLsbD i = true := hsame.trans hb
      rw [xor_bit_eq_sub_of_true _ i hi hbR, xor_bit_eq_sub_of_true _ i hi hb]
      exact bv32_sub_sub_sub_right _ _ _

/-- Unified matching theorem: under either of the two matching hypotheses, flipping `e[i]` has no effect on
    `Ch(e, fR, gR) - Ch(e, fL, gL)` (mod `2^32`). -/
theorem ch18_signed_match_invariant (e fL fR gL gR : BitVec 32) (i : Nat) (hi : i < 32)
    (hsigned :
      (fR.getLsbD i = fL.getLsbD i ∧ gR.getLsbD i = gL.getLsbD i) ∨
      (fL.getLsbD i = gL.getLsbD i ∧ fR.getLsbD i = gR.getLsbD i)) :
    Ch (e ^^^ (1#32 <<< i)) fR gR - Ch (e ^^^ (1#32 <<< i)) fL gL =
      Ch e fR gR - Ch e fL gL := by
  rcases hsigned with ⟨hf, hg⟩ | ⟨hL, hR⟩
  · exact ch_common_bit_modular_invariant e fL fR gL gR i hi hf.symm hg.symm
  · exact ch_active_matched_invariant e fL fR gL gR i hi hL hR

/-! ## 3. Step-21 sign bookkeeping (128 sign assignments) and the `Z0` bit cancellations on `{17, 25, 26}` -/

def sgn (b : Bool) : Int := if b then 1 else -1

def coreDiffInt (e0 e11 e14 e19 e24 : Bool) : Int :=
  sgn e0 * (2 ^ 0) + sgn e11 * (2 ^ 11) + sgn e14 * (2 ^ 14) +
  sgn e19 * (2 ^ 19) + sgn e24 * (2 ^ 24)

def step21SumInt (s0 s1 s6 s11 s14 s15 s19 s20 s24 : Bool)
    (e20_6 e20_20 y6 y20 : Bool) : Int :=
  sgn s0 * (2 ^ 0) + sgn s1 * (2 ^ 1) + sgn s6 * (2 ^ 6) +
  sgn s11 * (2 ^ 11) + sgn s14 * (2 ^ 14) + sgn s15 * (2 ^ 15) +
  sgn s19 * (2 ^ 19) + sgn s20 * (2 ^ 20) + sgn s24 * (2 ^ 24) +
  (if e20_6 then sgn y6 * (2 ^ 6) else 0) +
  (if e20_20 then sgn y20 * (2 ^ 20) else 0)

private theorem sgn_bounds (b : Bool) : -1 ≤ sgn b ∧ sgn b ≤ 1 := by
  cases b <;> decide

private theorem if_sgn_bounds (e y : Bool) :
    -1 ≤ (if e then sgn y else 0) ∧ (if e then sgn y else 0) ≤ 1 := by
  cases e <;> cases y <;> decide

/-- Modular-to-integer collapse on step 21: every residual `coreDiffInt + step21SumInt` has absolute value
    strictly less than `2^31`, so congruence to `0` modulo `2^32` is equivalent to equality to `0` in `Int`. -/
theorem step21_mod_iff_int_zero (e0 e11 e14 e19 e24 : Bool)
    (s0 s1 s6 s11 s14 s15 s19 s20 s24 e20_6 e20_20 y6 y20 : Bool) :
    (coreDiffInt e0 e11 e14 e19 e24 +
      step21SumInt s0 s1 s6 s11 s14 s15 s19 s20 s24 e20_6 e20_20 y6 y20) % (2 ^ 32 : Int) = 0 ↔
    coreDiffInt e0 e11 e14 e19 e24 +
      step21SumInt s0 s1 s6 s11 s14 s15 s19 s20 s24 e20_6 e20_20 y6 y20 = 0 := by
  have he0 := sgn_bounds e0; have he11 := sgn_bounds e11; have he14 := sgn_bounds e14
  have he19 := sgn_bounds e19; have he24 := sgn_bounds e24
  have hs0 := sgn_bounds s0; have hs1 := sgn_bounds s1; have hs6 := sgn_bounds s6
  have hs11 := sgn_bounds s11; have hs14 := sgn_bounds s14; have hs15 := sgn_bounds s15
  have hs19 := sgn_bounds s19; have hs20 := sgn_bounds s20; have hs24 := sgn_bounds s24
  have hy6 := sgn_bounds y6; have hy20 := sgn_bounds y20
  have hbound :
      -(2 ^ 31 : Int) <
        (coreDiffInt e0 e11 e14 e19 e24 +
          step21SumInt s0 s1 s6 s11 s14 s15 s19 s20 s24 e20_6 e20_20 y6 y20) ∧
      (coreDiffInt e0 e11 e14 e19 e24 +
        step21SumInt s0 s1 s6 s11 s14 s15 s19 s20 s24 e20_6 e20_20 y6 y20) < (2 ^ 31 : Int) := by
    unfold coreDiffInt step21SumInt
    cases e20_6 <;> cases e20_20 <;> simp <;> omega
  constructor
  · intro hmod
    have h1 := hbound.1
    have h2 := hbound.2
    omega
  · intro h0
    rw [h0]
    rfl

/-- Step-21 equation characterization.  For every sign assignment `(e0, e11, e14, e19, e24)` of the five core bits
    `{0, 11, 14, 19, 24}` and every `D19` sign `(y6, y20)` (128 assignments in total), the step-21 equation
    `coreDiffInt + step21SumInt = 0` holds iff
    `s0 = e0, s1 = !e0, s6 = !y6, e20_6 = true, s11 = !e11, s14 = e14, s15 = !e14, s24 = !e24` and one of
      - Branch 1: `s19 = !e19`, `e20_20 = true`, `s20 = !y20`,
      - Branch 2: `s19 = e19`,  `e20_20 = false`, `s20 = !e19`.
    The two branches differ in `e20_20`, so every assignment has exactly two solutions. -/
theorem core32_step21_exact_bijection
    (e0 e11 e14 e19 e24 y6 y20 : Bool)
    (s0 s1 s6 s11 s14 s15 s19 s20 s24 e20_6 e20_20 : Bool) :
    coreDiffInt e0 e11 e14 e19 e24 +
      step21SumInt s0 s1 s6 s11 s14 s15 s19 s20 s24 e20_6 e20_20 y6 y20 = 0 ↔
    (s0 = e0 ∧ s1 = !e0 ∧ s6 = !y6 ∧ e20_6 = true ∧ s11 = !e11 ∧
     s14 = e14 ∧ s15 = !e14 ∧ s24 = !e24 ∧
     ((s19 = !e19 ∧ e20_20 = true ∧ s20 = !y20) ∨
      (s19 = e19  ∧ e20_20 = false ∧ s20 = !e19))) := by
  -- Decompose cleanly into the 6 bit-disjoint clusters:
  --   c01  ∈ {-3, -1, 1, 3}               (bits 0..1)
  --   c6   ∈ {-2, -1, 0, 1, 2} * 2^6      (bit 6)
  --   c11  ∈ {-2, 0, 2} * 2^11            (bit 11)
  --   c145 ∈ {-3, -1, 1, 3} * 2^14        (bits 14..15)
  --   c190 ∈ {-4..4} * 2^19               (bits 19..20)
  --   c24  ∈ {-2, 0, 2} * 2^24            (bit 24)
  have hsum :
      coreDiffInt e0 e11 e14 e19 e24 +
        step21SumInt s0 s1 s6 s11 s14 s15 s19 s20 s24 e20_6 e20_20 y6 y20 =
      (sgn e0 + sgn s0 + 2 * sgn s1) +
      (sgn s6 + (if e20_6 then sgn y6 else 0)) * (2 ^ 6) +
      (sgn e11 + sgn s11) * (2 ^ 11) +
      (sgn e14 + sgn s14 + 2 * sgn s15) * (2 ^ 14) +
      (sgn e19 + sgn s19 + 2 * (sgn s20 + (if e20_20 then sgn y20 else 0))) * (2 ^ 19) +
      (sgn e24 + sgn s24) * (2 ^ 24) := by
    unfold coreDiffInt step21SumInt
    cases e20_6 <;> cases e20_20 <;> simp <;> omega
  rw [hsum]
  -- Bound each cluster coefficient individually:
  have b01 : -4 ≤ sgn e0 + sgn s0 + 2 * sgn s1 ∧ sgn e0 + sgn s0 + 2 * sgn s1 ≤ 4 := by
    cases e0 <;> cases s0 <;> cases s1 <;> decide
  have b6 : -2 ≤ sgn s6 + (if e20_6 then sgn y6 else 0) ∧ sgn s6 + (if e20_6 then sgn y6 else 0) ≤ 2 := by
    cases s6 <;> cases e20_6 <;> cases y6 <;> decide
  have b11 : -2 ≤ sgn e11 + sgn s11 ∧ sgn e11 + sgn s11 ≤ 2 := by
    cases e11 <;> cases s11 <;> decide
  have b145 : -4 ≤ sgn e14 + sgn s14 + 2 * sgn s15 ∧ sgn e14 + sgn s14 + 2 * sgn s15 ≤ 4 := by
    cases e14 <;> cases s14 <;> cases s15 <;> decide
  have b190 : -6 ≤ sgn e19 + sgn s19 + 2 * (sgn s20 + (if e20_20 then sgn y20 else 0)) ∧
              sgn e19 + sgn s19 + 2 * (sgn s20 + (if e20_20 then sgn y20 else 0)) ≤ 6 := by
    cases e19 <;> cases s19 <;> cases s20 <;> cases e20_20 <;> cases y20 <;> decide
  have b24 : -2 ≤ sgn e24 + sgn s24 ∧ sgn e24 + sgn s24 ≤ 2 := by
    cases e24 <;> cases s24 <;> decide
  have hsplit :
      ((sgn e0 + sgn s0 + 2 * sgn s1) +
       (sgn s6 + (if e20_6 then sgn y6 else 0)) * (2 ^ 6) +
       (sgn e11 + sgn s11) * (2 ^ 11) +
       (sgn e14 + sgn s14 + 2 * sgn s15) * (2 ^ 14) +
       (sgn e19 + sgn s19 + 2 * (sgn s20 + (if e20_20 then sgn y20 else 0))) * (2 ^ 19) +
       (sgn e24 + sgn s24) * (2 ^ 24) = 0) ↔
      (sgn e0 + sgn s0 + 2 * sgn s1 = 0 ∧
       sgn s6 + (if e20_6 then sgn y6 else 0) = 0 ∧
       sgn e11 + sgn s11 = 0 ∧
       sgn e14 + sgn s14 + 2 * sgn s15 = 0 ∧
       sgn e19 + sgn s19 + 2 * (sgn s20 + (if e20_20 then sgn y20 else 0)) = 0 ∧
       sgn e24 + sgn s24 = 0) := by
    constructor
    · intro hz; omega
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; omega
  rw [hsplit]
  have c01 : (sgn e0 + sgn s0 + 2 * sgn s1 = 0) ↔ (s0 = e0 ∧ s1 = !e0) := by
    cases e0 <;> cases s0 <;> cases s1 <;> decide
  have c6 : (sgn s6 + (if e20_6 then sgn y6 else 0) = 0) ↔ (s6 = !y6 ∧ e20_6 = true) := by
    cases s6 <;> cases e20_6 <;> cases y6 <;> decide
  have c11 : (sgn e11 + sgn s11 = 0) ↔ (s11 = !e11) := by
    cases e11 <;> cases s11 <;> decide
  have c145 : (sgn e14 + sgn s14 + 2 * sgn s15 = 0) ↔ (s14 = e14 ∧ s15 = !e14) := by
    cases e14 <;> cases s14 <;> cases s15 <;> decide
  have c190 : (sgn e19 + sgn s19 + 2 * (sgn s20 + (if e20_20 then sgn y20 else 0)) = 0) ↔
      ((s19 = !e19 ∧ e20_20 = true ∧ s20 = !y20) ∨ (s19 = e19 ∧ e20_20 = false ∧ s20 = !e19)) := by
    cases e19 <;> cases s19 <;> cases s20 <;> cases e20_20 <;> cases y20 <;> decide
  have c24 : (sgn e24 + sgn s24 = 0) ↔ (s24 = !e24) := by
    cases e24 <;> cases s24 <;> decide
  rw [c01, c6, c11, c145, c190, c24]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, ⟨h6, h7⟩, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h9, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h9, h8⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, ⟨h6, h7⟩, h8, h9⟩

/-- Single-bit cancellation: for every ternary value `s17z ∈ {-1, 0, +1}` there are bits `e18z, e19z` with
    `s17z + (e18z - e19z) = 0` (where `e18z - e19z` ranges over `{-1, 0, +1}`; this is the value of
    `Ch(0, e19[z], e18[z]) - Ch(1, e19[z], e18[z])` for the step-21 flip `E20[z]: 1 -> 0`). -/
def bitInt (b : Bool) : Int := if b then 1 else 0

theorem z0_phantom_bit_cancellation (s17z : Int) (hs : s17z = -1 ∨ s17z = 0 ∨ s17z = 1) :
    ∃ (e18z e19z : Bool),
      s17z + (bitInt e18z - bitInt e19z) = 0 := by
  rcases hs with rfl | rfl | rfl
  · exact ⟨true, false, rfl⟩
  · exact ⟨false, false, rfl⟩
  · exact ⟨false, true, rfl⟩

/-- Full three-bit cancellation on `{17, 25, 26}`: for every ternary vector `(t17, t25, t26) ∈ {-1, 0, +1}^3`
    there exist `(e18_17, e18_25, e18_26)` and `(e19_17, e19_25, e19_26)` with
    `t17*2^17 + t25*2^25 + t26*2^26 + Σ (e18_z - e19_z) * 2^z = 0` in `Int`. -/
theorem z0_phantom_full_vector_cancellation
    (t17 t25 t26 : Int)
    (h17 : t17 = -1 ∨ t17 = 0 ∨ t17 = 1)
    (h25 : t25 = -1 ∨ t25 = 0 ∨ t25 = 1)
    (h26 : t26 = -1 ∨ t26 = 0 ∨ t26 = 1) :
    ∃ (e18_17 e18_25 e18_26 e19_17 e19_25 e19_26 : Bool),
      (t17 * 2^17 + t25 * 2^25 + t26 * 2^26) +
      ((bitInt e18_17 - bitInt e19_17) * 2^17 +
       (bitInt e18_25 - bitInt e19_25) * 2^25 +
       (bitInt e18_26 - bitInt e19_26) * 2^26) = 0 := by
  obtain ⟨a17, b17, ha17⟩ := z0_phantom_bit_cancellation t17 h17
  obtain ⟨a25, b25, ha25⟩ := z0_phantom_bit_cancellation t25 h25
  obtain ⟨a26, b26, ha26⟩ := z0_phantom_bit_cancellation t26 h26
  refine ⟨a17, a25, a26, b17, b25, b26, ?_⟩
  omega

/-- Borrow-ceiling obstruction on bits `{25, 26}` when `E19[25] = 0`: with `s17[25] = s17[26] = +1` and
    `e19_25 = 0`, the integer residual `2^25 + 2^26 + (e18_25 - 0) * 2^25 + (e18_26 - e19_26) * 2^26` is at least
    `2^25` for all choices of `e18_25, e18_26, e19_26`, so it cannot vanish.  (Cancelling it would need
    `-3 * 2^25`; the `(+1, 0)` case is cancelled by the borrow `+2^25 - 2^26 = -2^25`, which is not part of this
    statement.) -/
theorem syzygy1_bit25_26_borrow_obstruction (e18_25 e18_26 e19_26 : Bool) :
    (1 * (2 ^ 25 : Int) + 1 * (2 ^ 26 : Int)) +
      ((bitInt e18_25 - 0) * (2 ^ 25 : Int) + (bitInt e18_26 - bitInt e19_26) * (2 ^ 26 : Int)) ≥
      (2 ^ 25 : Int) := by
  cases e18_25 <;> cases e18_26 <;> cases e19_26 <;> decide

theorem syzygy1_bit25_26_unlocked_when_e19_25_true :
    (1 * (2 ^ 25 : Int) + 1 * (2 ^ 26 : Int)) +
      ((bitInt false - bitInt true) * (2 ^ 25 : Int) +
       (bitInt false - bitInt true) * (2 ^ 26 : Int)) = 0 := rfl

/-! ## 4. Seven equal-message steps that move a `+1` difference through all registers, then a local collision -/

def K0 : BitVec 32 := 0x428a2f98#32
def K1 : BitVec 32 := 0x71374491#32
def K2 : BitVec 32 := 0xb5c0fbcf#32
def K3 : BitVec 32 := 0xe9b5dba5#32
def K4 : BitVec 32 := 0x3956c25b#32
def K5 : BitVec 32 := 0x59f111f1#32
def K6 : BitVec 32 := 0x923f82a4#32
def K7 : BitVec 32 := 0xab1c5ed5#32

def solitonSL0 : ShaState :=
  { a := 0x01b7ffff#32, b := 0x0003ff80#32, c := 0x00000000#32, d := 0x55555555#32,
    e := 0x11111111#32, f := 0x22222222#32, g := 0x33333333#32, h := 0x44444444#32 }

def solitonSR0 : ShaState :=
  { solitonSL0 with a := solitonSL0.a + 1#32 }

def solW0 : BitVec 32 := 0x87b66cce#32
def solW1 : BitVec 32 := 0xabf6af4e#32
def solW2 : BitVec 32 := 0x0e766d81#32
def solW3 : BitVec 32 := 0x2717183d#32
def solW4 : BitVec 32 := 0x73b9e685#32
def solW5 : BitVec 32 := 0x9a09cde4#32
def solW6 : BitVec 32 := 0x13579bdf#32
def solW7L : BitVec 32 := 0x2468ace0#32
def solW7R : BitVec 32 := solW7L - 1#32

def solSL1 : ShaState := ⟨0x0003ff80#32, 0x01b7ffff#32, 0x0003ff80#32, 0x00000000#32, 0x74eb470f#32, 0x11111111#32, 0x22222222#32, 0x33333333#32⟩
def solSR1 : ShaState := ⟨0x0003ff80#32, 0x01b80000#32, 0x0003ff80#32, 0x00000000#32, 0x74eb470f#32, 0x11111111#32, 0x22222222#32, 0x33333333#32⟩
def solSL2 : ShaState := ⟨0x0003ff80#32, 0x0003ff80#32, 0x01b7ffff#32, 0x0003ff80#32, 0x0c010001#32, 0x74eb470f#32, 0x11111111#32, 0x22222222#32⟩
def solSR2 : ShaState := ⟨0x0003ff80#32, 0x0003ff80#32, 0x01b80000#32, 0x0003ff80#32, 0x0c010001#32, 0x74eb470f#32, 0x11111111#32, 0x22222222#32⟩
def solSL3 : ShaState := ⟨0xf3ff20a8#32, 0x0003ff80#32, 0x0003ff80#32, 0x01b7ffff#32, 0x000020a9#32, 0x0c010001#32, 0x74eb470f#32, 0x11111111#32⟩
def solSR3 : ShaState := ⟨0xf3ff20a8#32, 0x0003ff80#32, 0x0003ff80#32, 0x01b80000#32, 0x000020a9#32, 0x0c010001#32, 0x74eb470f#32, 0x11111111#32⟩
def solSL4 : ShaState := ⟨0x0d38939c#32, 0xf3ff20a8#32, 0x0003ff80#32, 0x0003ff80#32, 0x49b19fff#32, 0x000020a9#32, 0x0c010001#32, 0x74eb470f#32⟩
def solSR4 : ShaState := ⟨0x0d38939c#32, 0xf3ff20a8#32, 0x0003ff80#32, 0x0003ff80#32, 0x49b1a000#32, 0x000020a9#32, 0x0c010001#32, 0x74eb470f#32⟩
def solSL5 : ShaState := ⟨0x7f17f11f#32, 0x0d38939c#32, 0xf3ff20a8#32, 0x0003ff80#32, 0x00000000#32, 0x49b19fff#32, 0x000020a9#32, 0x0c010001#32⟩
def solSR5 : ShaState := ⟨0x7f17f11f#32, 0x0d38939c#32, 0xf3ff20a8#32, 0x0003ff80#32, 0x00000000#32, 0x49b1a000#32, 0x000020a9#32, 0x0c010001#32⟩
def solSL6 : ShaState := ⟨0x88362b1f#32, 0x7f17f11f#32, 0x0d38939c#32, 0xf3ff20a8#32, 0xffffffff#32, 0x00000000#32, 0x49b19fff#32, 0x000020a9#32⟩
def solSR6 : ShaState := ⟨0x88362b1f#32, 0x7f17f11f#32, 0x0d38939c#32, 0xf3ff20a8#32, 0xffffffff#32, 0x00000000#32, 0x49b1a000#32, 0x000020a9#32⟩
def solSL7 : ShaState := ⟨0x152ba7a0#32, 0x88362b1f#32, 0x7f17f11f#32, 0x0d38939c#32, 0x99965fd3#32, 0xffffffff#32, 0x00000000#32, 0x49b19fff#32⟩
def solSR7 : ShaState := ⟨0x152ba7a0#32, 0x88362b1f#32, 0x7f17f11f#32, 0x0d38939c#32, 0x99965fd3#32, 0xffffffff#32, 0x00000000#32, 0x49b1a000#32⟩
def solSL8 : ShaState := ⟨0xe613f1ff#32, 0x152ba7a0#32, 0x88362b1f#32, 0x7f17f11f#32, 0x3f40219b#32, 0x99965fd3#32, 0xffffffff#32, 0x00000000#32⟩

private theorem sol_step1L : shaStep solitonSL0 K0 solW0 = solSL1 := rfl
private theorem sol_step1R : shaStep solitonSR0 K0 solW0 = solSR1 := rfl
private theorem sol_step2L : shaStep solSL1 K1 solW1 = solSL2 := rfl
private theorem sol_step2R : shaStep solSR1 K1 solW1 = solSR2 := rfl
private theorem sol_step3L : shaStep solSL2 K2 solW2 = solSL3 := rfl
private theorem sol_step3R : shaStep solSR2 K2 solW2 = solSR3 := rfl
private theorem sol_step4L : shaStep solSL3 K3 solW3 = solSL4 := rfl
private theorem sol_step4R : shaStep solSR3 K3 solW3 = solSR4 := rfl
private theorem sol_step5L : shaStep solSL4 K4 solW4 = solSL5 := rfl
private theorem sol_step5R : shaStep solSR4 K4 solW4 = solSR5 := rfl
private theorem sol_step6L : shaStep solSL5 K5 solW5 = solSL6 := rfl
private theorem sol_step6R : shaStep solSR5 K5 solW5 = solSR6 := rfl
private theorem sol_step7L : shaStep solSL6 K6 solW6 = solSL7 := rfl
private theorem sol_step7R : shaStep solSR6 K6 solW6 = solSR7 := rfl
private theorem sol_step8L : shaStep solSL7 K7 solW7L = solSL8 := rfl
private theorem sol_step8R : shaStep solSR7 K7 solW7R = solSL8 := rfl

/-- Concrete 8-step local collision of the SHA-256 state iteration.  Starting from two states that differ by `+1`
    in register `a` only (all other seven words equal), seven consecutive steps with identical message words
    (`W0 .. W6`, i.e. `DeltaW[0..6] = 0`) move the single `+1` difference through the registers
    `a -> b -> c -> d -> e -> f -> g -> h`, and the eighth step with message words differing by `-1` yields equal
    states (`sL8 = sR8`).  The round constants are the first eight FIPS 180-4 constants; the initial states and
    message words are the listed concrete values (not the standard initial hash value). -/
theorem soliton_7r_dw0_collision_8r :
    let sL1 := shaStep solitonSL0 K0 solW0
    let sR1 := shaStep solitonSR0 K0 solW0
    let sL2 := shaStep sL1 K1 solW1
    let sR2 := shaStep sR1 K1 solW1
    let sL3 := shaStep sL2 K2 solW2
    let sR3 := shaStep sR2 K2 solW2
    let sL4 := shaStep sL3 K3 solW3
    let sR4 := shaStep sR3 K3 solW3
    let sL5 := shaStep sL4 K4 solW4
    let sR5 := shaStep sR4 K4 solW4
    let sL6 := shaStep sL5 K5 solW5
    let sR6 := shaStep sR5 K5 solW5
    let sL7 := shaStep sL6 K6 solW6
    let sR7 := shaStep sR6 K6 solW6
    let sL8 := shaStep sL7 K7 solW7L
    let sR8 := shaStep sR7 K7 solW7R
    stateDiff solitonSL0 solitonSR0 = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ ∧
    stateDiff sL1 sR1 = ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ ∧
    stateDiff sL2 sR2 = ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ ∧
    stateDiff sL3 sR3 = ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ ∧
    stateDiff sL4 sR4 = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ ∧
    stateDiff sL5 sR5 = ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ ∧
    stateDiff sL6 sR6 = ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ ∧
    stateDiff sL7 sR7 = ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ ∧
    sL8 = sR8 := by
  dsimp only
  rw [sol_step1L, sol_step1R, sol_step2L, sol_step2R, sol_step3L, sol_step3R,
      sol_step4L, sol_step4R, sol_step5L, sol_step5R, sol_step6L, sol_step6R,
      sol_step7L, sol_step7R, sol_step8L, sol_step8R]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. `sigma1` of a two-bit block and four Boolean cancellation laws -/

/-- For every `b ≤ 8`, the two-bit block `0x3 <<< b` maps under `sigma1` to the contiguous four-bit block
    `0xF <<< (b + 13)`.  (The reading as a map of modular differences `±2^b -> ±2^(b+13)` and any
    probability or rank statement are interpretations that are not formalized.) -/
theorem sigma1_carry_focusing (b : Nat) (hb : b ≤ 8) :
    sigma1 ((3#32 : BitVec 32) <<< b) = (0xF#32 : BitVec 32) <<< (b + 13) := by
  match b with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | b + 9 => omega

/-- Four Boolean cancellation laws (the `stage2_v82_*` theorems below), over all `Bool` assignments:
      - `pc18` is independent of `u10`,
      - `t85u19` and `e23` are independent of `u8`,
      - `t96u20` and `e24` are independent of `u9`,
      - `tc_lin` is independent of `u7`. -/
theorem stage2_v82_pc18_indep_u10 (u3 u4 u6 u7 z0 z3 z7 u10 u10' : Bool) :
    let pc18 (x10 : Bool) := (u3 ^^ u7 ^^ z0) ^^ (x10 ^^ u6 ^^ z3) ^^ u4 ^^ (x10 ^^ z7)
    pc18 u10 = pc18 u10' := by
  dsimp only
  have h : ∀ x : Bool,
      ((u3 ^^ u7 ^^ z0) ^^ (x ^^ u6 ^^ z3) ^^ u4 ^^ (x ^^ z7)) =
      ((u3 ^^ u7 ^^ z0) ^^ u6 ^^ z3 ^^ u4 ^^ z7) := by
    intro x
    generalize (u3 ^^ u7 ^^ z0) = a
    cases a <;> cases u6 <;> cases z3 <;> cases u4 <;> cases z7 <;> cases x <;> rfl
  rw [h u10, h u10']

theorem stage2_v82_e23_indep_u8 (u4 u7 u9 z1 z4 z5 z8 u8 u8' : Bool) :
    let t85u19 (x8 : Bool) := (x8 ^^ z5) ^^ (u4 ^^ x8 ^^ z1)
    let e23 (x8 : Bool) := ((u7 ^^ z4) ^^ z8) ^^ t85u19 x8 ^^ u9
    t85u19 u8 = t85u19 u8' ∧ e23 u8 = e23 u8' := by
  have ht : ∀ x : Bool, ((x ^^ z5) ^^ (u4 ^^ x ^^ z1)) = (z5 ^^ u4 ^^ z1) := by
    intro x; cases z5 <;> cases u4 <;> cases z1 <;> cases x <;> rfl
  dsimp only
  refine ⟨by rw [ht u8, ht u8'], by rw [ht u8, ht u8']⟩

theorem stage2_v82_e24_indep_u9 (u5 u8 u10 z2 z5 z6 z9 u9 u9' : Bool) :
    let t96u20 (x9 : Bool) := (x9 ^^ z6) ^^ (u5 ^^ x9 ^^ z2)
    let e24 (x9 : Bool) := ((u8 ^^ z5) ^^ z9) ^^ t96u20 x9 ^^ u10
    t96u20 u9 = t96u20 u9' ∧ e24 u9 = e24 u9' := by
  have ht : ∀ x : Bool, ((x ^^ z6) ^^ (u5 ^^ x ^^ z2)) = (z6 ^^ u5 ^^ z2) := by
    intro x; cases z6 <;> cases u5 <;> cases z2 <;> cases x <;> rfl
  dsimp only
  refine ⟨by rw [ht u9, ht u9'], by rw [ht u9, ht u9']⟩

theorem stage2_v82_tc_lin_indep_u7 (u3 u8 u10 z0 z4 z7 u7 u7' : Bool) :
    let tc_lin (x7 : Bool) := (u3 ^^ x7 ^^ z0) ^^ (x7 ^^ z4) ^^ (u8 ^^ (u10 ^^ z7))
    tc_lin u7 = tc_lin u7' := by
  have h : ∀ x : Bool, ((u3 ^^ x ^^ z0) ^^ (x ^^ z4)) = (u3 ^^ z0 ^^ z4) := by
    intro x; cases u3 <;> cases z0 <;> cases z4 <;> cases x <;> rfl
  dsimp only
  rw [h u7, h u7']

-- ============================================================================
-- Axiom report (one line per public theorem; checked by the corpus verifier)
-- ============================================================================

#print axioms sigma1_Y0_exact
#print axioms sigma1_Z0_exact
#print axioms getLsbD_Sigma1
#print axioms syzygy_bit0
#print axioms syzygy_bit9
#print axioms syzygy_bit13
#print axioms syzygy_bit14
#print axioms clean_e19_four_syzygy_collapse
#print axioms bit25_carry_dE17_invariance
#print axioms ch_active_matched_invariant
#print axioms ch_common_bit_modular_invariant
#print axioms ch18_signed_match_invariant
#print axioms step21_mod_iff_int_zero
#print axioms core32_step21_exact_bijection
#print axioms z0_phantom_bit_cancellation
#print axioms z0_phantom_full_vector_cancellation
#print axioms syzygy1_bit25_26_borrow_obstruction
#print axioms syzygy1_bit25_26_unlocked_when_e19_25_true
#print axioms soliton_7r_dw0_collision_8r
#print axioms sigma1_carry_focusing
#print axioms stage2_v82_pc18_indep_u10
#print axioms stage2_v82_e23_indep_u8
#print axioms stage2_v82_e24_indep_u9
#print axioms stage2_v82_tc_lin_indep_u7

end Sha256R39SisterGeometryHolonomyProofs
