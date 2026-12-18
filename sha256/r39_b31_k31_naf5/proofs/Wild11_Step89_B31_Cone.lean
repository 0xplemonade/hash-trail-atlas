/-
Wild11_Step89_B31_Cone.lean
Pure-kernel Lean 4 formalization of the exact Step 8, Step 9, and Step 10 front-cone
and obstruction laws on b = 31 (K_31-CF3 / PURE12K):
  dW[8] = 0x80000000, dW[9] = 0xef002000, dW[10] = 0x80000000.

Theorems formalized (100% universal over all BitVec 32 inputs):
  1. `b31_bit31_add_eq_xor`:
     `x + 0x80000000#32 = x ^^^ 0x80000000#32` (zero-carry MSB sign-blindness).
  2. `b31_step8_exact_diff`:
     Zero pre-state `A[4..7], E[4..7]` + `dW[8] = 0x80000000` =>
     `dE[8] = 0x80000000`, `dA[8] = 0x80000000`, `E8R = E8L ^^^ 0x80000000`,
     `A8R = A8L ^^^ 0x80000000`, and all shifted state words `(b,c,d,f,g,h)` match.
  3. `b31_step9_s1_exact` & `b31_step9_s1_8vals`:
     Exact closed form and 8-element range of `S1(x ^^^ 0x80000000) - S1(x)`
     (`±2^25 ± 2^20 ± 2^6`).
  4. `b31_step9_s0_exact` & `b31_step9_s0_8vals`:
     Exact closed form and 8-element range of `S0(x ^^^ 0x80000000) - S0(x)`
     (`±2^29 ± 2^18 ± 2^9`).
  5. `b31_step9_ch_2vals` & `b31_step9_maj_2vals`:
     Exact 2-value collapse `{0, 0x80000000}` of `ch32` and `maj32` on MSB-only diff.
  6. `b31_step9_dE9_16_cone` & `b31_step9_dT2_16_cone`:
     Exact 16-element modular cone of `dE[9]` and exact 16-element modular cone of `dT2[9]`
     (yielding at most 16×16 = 256 modular `(dE[9], dA[9])` pairs).
  7. `b31_step9_lowbits_mod128_law` & `b31_rol1_core351_dE9_impossible`:
     Every valid b=31 Step-9 execution satisfies `dE[9] &&& 0x7f = 0x40`,
     `dA[9] &&& 0x7f = 0x40`, `xE[9] &&& 0x7f = 0x40`, `xA[9] &&& 0x7f = 0x40`.
     Corollary: `rol1(CORE_351 dE[9]) = 0xf0f01fc1` is 100% IMPOSSIBLE on b=31.
  8. `b31_step10_zA10_bit0_parity_law` & `b31_step10_carryfree_s25_neg_impossible`:
     Universal Step-10 bit-0 parity law: `dA[10][0] = false` (in particular `dA[10] = 0`)
     forces `xE[9][11] ^^^ xE[9][25] ^^^ xA[9][13] ^^^ xA[9][22] = true`.
     Corollary: ALL 8 `s25 = -1` carry-free `dE[9]` values (128/256 carry-free pairs)
     are 100% UNSAT under `dA[10] = 0`.
  9. `b31_step10_isolated_bit17_obstruction` & `b31_step10_sum12_12of16_dead`:
     Exact integer carry-flush obstruction across dead bits 10..12 and 16 forcing
     `dA[10][17] = true` (`dA[10] ≠ 0`) whenever `(S1 xE9)[17] = true` and `(S0 xA9)[17] = false`.
     Corollary: ALL 12/16 `SumNAF = 12` carry-free `(xE9 = 0x11102040, xA9 = 0x11142240)`
     pairs (and all 56/128 remaining dead `s25 = +1` carry-free pairs) are 100% UNSAT
     under `dA[10] = 0`, leaving ONLY the 4 `s20 = -1, t18 = +1` ultra-sparse pairs!

Verification policy:
  - Pure Lean 4.35 kernel proofs ONLY (NO sorry, NO bv_decide, NO native_decide,
    NO custom axioms, NO maxRecDepth overrides).
  - Checked via `#print axioms` on every public theorem.
-/

namespace Wild11Step89B31

abbrev W32 := BitVec 32

def ror32 (x : W32) (n : Nat) : W32 :=
  BitVec.rotateRight x n

def S0 (x : W32) : W32 :=
  ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22

def S1 (x : W32) : W32 :=
  ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25

def ch32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

structure ShaState where
  a : W32
  b : W32
  c : W32
  d : W32
  e : W32
  f : W32
  g : W32
  h : W32
  deriving DecidableEq, Repr

def shaStep (s : ShaState) (k w : W32) : ShaState :=
  let t1 := s.h + S1 s.e + ch32 s.e s.f s.g + k + w
  let t2 := S0 s.a + maj32 s.a s.b s.c
  { a := t1 + t2
    b := s.a
    c := s.b
    d := s.c
    e := s.d + t1
    f := s.e
    g := s.f
    h := s.g }

-- ============================================================================
-- Helper bit-level & modular W32 lemmas (100% pure kernel)
-- ============================================================================

private theorem ror32_getLsbD (x : W32) (n i : Nat) (hi : i < 32) :
    (ror32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  have hm : (i + n) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hm]
  simp only [ror32, BitVec.getElem_rotateRight]
  split
  · congr 1; omega
  · congr 1; omega

private theorem w32_add_comm (a b : W32) : a + b = b + a := BitVec.add_comm a b
private theorem w32_add_assoc (a b c : W32) : a + b + c = a + (b + c) := BitVec.add_assoc a b c
private theorem w32_sub_eq (a b : W32) : a - b = a + (-b) := BitVec.sub_eq_add_neg a b

private theorem w32_add_neg_self (b : W32) : b + (-b) = 0#32 := by
  rw [← w32_sub_eq, BitVec.sub_self]

private theorem w32_sub_add_cancel (a b : W32) : (a - b) + b = a := by
  rw [w32_sub_eq, w32_add_assoc, w32_add_comm (-b) b, w32_add_neg_self, BitVec.add_zero]

private theorem w32_add_sub_cancel_left (a b : W32) : (a + b) - a = b := by
  rw [w32_sub_eq, w32_add_comm a b, w32_add_assoc, w32_add_neg_self, BitVec.add_zero]

private theorem w32_add_sub_cancel_right (a b : W32) : (a + b) - b = a := by
  rw [w32_sub_eq, w32_add_assoc, w32_add_neg_self, BitVec.add_zero]

private theorem w32_sub_add_sub (a b c d : W32) : (a + c) - (b + d) = (a - b) + (c - d) := by
  rw [w32_sub_eq, BitVec.neg_add, w32_sub_eq (-b) d, w32_sub_eq a b, w32_sub_eq c d]
  rw [w32_add_assoc, ← w32_add_assoc c (-b) (-d), w32_add_comm c (-b),
      w32_add_assoc (-b) c (-d), ← w32_add_assoc a (-b)]

private theorem w32_add_sub_add_left (c a b : W32) : (c + a) - (c + b) = a - b := by
  rw [w32_sub_add_sub, BitVec.sub_self, BitVec.zero_add]

private theorem w32_add_sub_add_right (a b c : W32) : (a + c) - (b + c) = a - b := by
  rw [w32_sub_add_sub, BitVec.sub_self, BitVec.add_zero]

private theorem S1_xor (x y : W32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [S1, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi]
  cases x.getLsbD ((i + 6) % 32) <;> cases y.getLsbD ((i + 6) % 32) <;>
  cases x.getLsbD ((i + 11) % 32) <;> cases y.getLsbD ((i + 11) % 32) <;>
  cases x.getLsbD ((i + 25) % 32) <;> cases y.getLsbD ((i + 25) % 32) <;> rfl

private theorem S0_xor (x y : W32) : S0 (x ^^^ y) = S0 x ^^^ S0 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [S0, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi]
  cases x.getLsbD ((i + 2) % 32) <;> cases y.getLsbD ((i + 2) % 32) <;>
  cases x.getLsbD ((i + 13) % 32) <;> cases y.getLsbD ((i + 13) % 32) <;>
  cases x.getLsbD ((i + 22) % 32) <;> cases y.getLsbD ((i + 22) % 32) <;> rfl

private theorem testBit_add_two_pow_lt (y k i : Nat) (hi : i < k) :
    (y + 2 ^ k).testBit i = y.testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hk : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - 1 - i)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1; omega
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  rw [hk, Nat.add_mul_div_left _ _ hpos]
  have hmod : (y / 2 ^ i + 2 * 2 ^ (k - 1 - i)) % 2 = (y / 2 ^ i) % 2 := by omega
  rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, hmod]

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

private theorem w32_xor_single_bit_false (y : W32) (k : Nat) (hk : k < 32)
    (hbit : y.getLsbD k = false) :
    y ^^^ (1#32 <<< k) = y + (1#32 <<< k) := by
  have hp_lt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk
  have hsh : (1#32 <<< k).toNat = 2 ^ k := by
    simp only [BitVec.toNat_shiftLeft]
    have h1 : (1#32).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt hp_lt
  have hdiv0 : (y.toNat / 2 ^ k) % 2 = 0 := by
    rw [w32_getLsbD_iff_div_mod] at hbit
    have hne : (y.toNat / 2 ^ k) % 2 ≠ 1 := by
      intro h1; rw [h1] at hbit; exact Bool.noConfusion hbit
    omega
  have hpos_k : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hpos_k1 : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
  have h2k1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hq : y.toNat / 2 ^ k = 2 * (y.toNat / 2 ^ (k + 1)) := by
    rw [h2k1, ← Nat.div_div_eq_div_mul]; omega
  have hrem : y.toNat % 2 ^ (k + 1) = y.toNat % 2 ^ k := by
    have h1 := Nat.div_add_mod y.toNat (2 ^ k)
    have h2 := Nat.div_add_mod y.toNat (2 ^ (k + 1))
    rw [hq] at h1
    have h3 : 2 ^ k * (2 * (y.toNat / 2 ^ (k + 1))) = 2 ^ (k + 1) * (y.toNat / 2 ^ (k + 1)) := by
      rw [h2k1]; rw [← Nat.mul_assoc]
    omega
  have hlt_rem : y.toNat % 2 ^ (k + 1) < 2 ^ k := by
    rw [hrem]; exact Nat.mod_lt _ hpos_k
  have hlt_sum : y.toNat + 2 ^ k < 2 ^ 32 := by
    have hle32 : 2 ^ (k + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv_lt : y.toNat / 2 ^ (k + 1) < 2 ^ (32 - (k + 1)) := by
      have hmul : 2 ^ (k + 1) * 2 ^ (32 - (k + 1)) = 2 ^ 32 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hy := y.isLt
      rw [← hmul] at hy
      exact Nat.div_lt_of_lt_mul hy
    have h2 := Nat.div_add_mod y.toNat (2 ^ (k + 1))
    have hmul : 2 ^ (k + 1) * 2 ^ (32 - (k + 1)) = 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hstep : 2 ^ (k + 1) * (y.toNat / 2 ^ (k + 1) + 1) ≤ 2 ^ 32 := by
      rw [← hmul]
      exact Nat.mul_le_mul_left _ hdiv_lt
    have h3 : y.toNat + 2 ^ k < 2 ^ (k + 1) * (y.toNat / 2 ^ (k + 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hrem_plus : y.toNat % 2 ^ (k + 1) + 2 ^ k < 2 ^ (k + 1) := by omega
      omega
    exact Nat.lt_of_lt_of_le h3 hstep
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add, hsh, Nat.mod_eq_of_lt hlt_sum]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hik : i = k
  · subst hik
    have h1 : y.toNat.testBit i = false := hbit
    have h2 : (2 ^ i).testBit i = true := by rw [Nat.testBit_two_pow]; simp
    have h3 : (y.toNat + 2 ^ i).testBit i = true := by
      rw [nat_testBit_eq_one_mod2]
      have hdiv : (y.toNat + 2 ^ i) / 2 ^ i = y.toNat / 2 ^ i + 1 := by
        have hmul : y.toNat + 2 ^ i = y.toNat + 2 ^ i * 1 := by omega
        rw [hmul, Nat.add_mul_div_left _ _ hpos_k]
      rw [hdiv]
      have : (y.toNat / 2 ^ i + 1) % 2 = 1 := by omega
      rw [this]; rfl
    rw [h1, h2, h3]; rfl
  · have h2 : (2 ^ k).testBit i = false := by
      rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hik)
    rw [h2, Bool.xor_false]
    by_cases hlt : i < k
    · exact (testBit_add_two_pow_lt y.toNat k i hlt).symm
    · have hgt : k + 1 ≤ i := by omega
      have hpow_split : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv_eq : (y.toNat + 2 ^ k) / 2 ^ (k + 1) = y.toNat / 2 ^ (k + 1) := by
        have hdecomp := Nat.div_add_mod y.toNat (2 ^ (k + 1))
        have hr_lt : y.toNat % 2 ^ (k + 1) + 2 ^ k < 2 ^ (k + 1) := by omega
        have heq : y.toNat + 2 ^ k = (y.toNat % 2 ^ (k + 1) + 2 ^ k) + 2 ^ (k + 1) * (y.toNat / 2 ^ (k + 1)) := by omega
        rw [heq, Nat.add_mul_div_left _ _ hpos_k1, Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      rw [nat_testBit_eq_one_mod2, nat_testBit_eq_one_mod2, hpow_split,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]

private theorem w32_xor_single_bit_eq_add_or_sub (y : W32) (k : Nat) (hk : k < 32) :
    y ^^^ (1#32 <<< k) = if y.getLsbD k then y - (1#32 <<< k) else y + (1#32 <<< k) := by
  cases h : y.getLsbD k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact w32_xor_single_bit_false y k hk h
  · simp only [↓reduceIte]
    let z := y ^^^ (1#32 <<< k)
    have hz_bit : z.getLsbD k = false := by
      simp only [z, BitVec.getLsbD_xor, h, BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and,
                 Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self]
      rfl
    have hzx : z ^^^ (1#32 <<< k) = y := by
      simp only [z, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hadd := w32_xor_single_bit_false z k hk hz_bit
    rw [hzx] at hadd
    have hsub := congrArg (· - (1#32 <<< k)) hadd
    simpa [w32_add_sub_cancel_right] using hsub.symm

-- ============================================================================
-- Theorem 1: b = 31 Zero-Carry MSB Sign-Blindness (`+ 2^31 = ^^^ 2^31`)
-- ============================================================================

theorem b31_bit31_add_eq_xor (x : W32) :
    x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  have hconst : (1#32 <<< 31) = 0x80000000#32 := by decide
  have hneg : -(0x80000000#32) = 0x80000000#32 := by decide
  have h := w32_xor_single_bit_eq_add_or_sub x 31 (by decide)
  rw [hconst] at h
  cases x.getLsbD 31 <;> simp [w32_sub_eq, hneg] at h <;> exact h.symm

-- ============================================================================
-- Theorem 2: Exact Step 8 Difference Law on b = 31 (Universal over all W32!)
-- ============================================================================

/--
With zero pre-state difference (`A[4..7]`, `E[4..7]` identical on L and R) and
`w8R - w8L = 0x80000000`, Step 8 produces EXACTLY:
  `dE[8] = 0x80000000`, `dA[8] = 0x80000000`,
  `E8R = E8L ^^^ 0x80000000`, `A8R = A8L ^^^ 0x80000000`,
and all shifted words `(b,c,d,f,g,h)` remain identical.
-/
theorem b31_step8_exact_diff
    (s : ShaState) (K8 w8L w8R : W32)
    (hw8 : w8R - w8L = 0x80000000#32) :
    let s8L := shaStep s K8 w8L
    let s8R := shaStep s K8 w8R
    s8R.e - s8L.e = 0x80000000#32 ∧
    s8R.a - s8L.a = 0x80000000#32 ∧
    s8R.e = s8L.e ^^^ 0x80000000#32 ∧
    s8R.a = s8L.a ^^^ 0x80000000#32 ∧
    s8R.b = s8L.b ∧ s8R.c = s8L.c ∧ s8R.d = s8L.d ∧
    s8R.f = s8L.f ∧ s8R.g = s8L.g ∧ s8R.h = s8L.h := by
  intro s8L s8R
  have hde : s8R.e - s8L.e = 0x80000000#32 := by
    dsimp only [s8L, s8R, shaStep]
    rw [w32_add_sub_add_left, w32_add_sub_add_left, hw8]
  have hda : s8R.a - s8L.a = 0x80000000#32 := by
    dsimp only [s8L, s8R, shaStep]
    rw [w32_add_sub_add_right, w32_add_sub_add_left, hw8]
  have he_xor : s8R.e = s8L.e ^^^ 0x80000000#32 := by
    rw [← b31_bit31_add_eq_xor, ← hde, w32_add_comm, w32_sub_add_cancel]
  have ha_xor : s8R.a = s8L.a ^^^ 0x80000000#32 := by
    rw [← b31_bit31_add_eq_xor, ← hda, w32_add_comm, w32_sub_add_cancel]
  exact ⟨hde, hda, he_xor, ha_xor, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Theorem 3: Exact 8-Value Characterization of S1(x ^^^ 2^31) - S1(x)
--            and S0(x ^^^ 2^31) - S0(x) + 2-Value Collapse of Ch / Maj
-- ============================================================================

private theorem w32_xor_three_bits_sub (y : W32) (k1 k2 k3 : Nat)
    (hk1 : k1 < 32) (hk2 : k2 < 32) (hk3 : k3 < 32)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) :
    (((y ^^^ (1#32 <<< k1)) ^^^ (1#32 <<< k2)) ^^^ (1#32 <<< k3)) - y =
      (if y.getLsbD k1 then -(1#32 <<< k1) else (1#32 <<< k1)) +
      (if y.getLsbD k2 then -(1#32 <<< k2) else (1#32 <<< k2)) +
      (if y.getLsbD k3 then -(1#32 <<< k3) else (1#32 <<< k3)) := by
  let y1 := y ^^^ (1#32 <<< k1)
  let y2 := y1 ^^^ (1#32 <<< k2)
  have hbit_ne : ∀ (a b : Nat), a < 32 → a ≠ b → ((1#32 <<< b).getLsbD a) = false := by
    intro a b ha hne
    simp only [BitVec.getLsbD_shiftLeft, ha, decide_true, Bool.true_and]
    by_cases hlt : a < b
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
      have hpos : 0 < a - b := by omega
      change ((1 : Nat).testBit (a - b)) = false
      rw [nat_testBit_eq_one_mod2]
      have hge2 : 2 ≤ 2 ^ (a - b) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos
        simpa using this
      have hdiv : 1 / 2 ^ (a - b) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]; rfl
  have hy1_k2 : y1.getLsbD k2 = y.getLsbD k2 := by
    simp only [y1, BitVec.getLsbD_xor, hbit_ne k2 k1 hk2 (Ne.symm h12), Bool.xor_false]
  have hy2_k3 : y2.getLsbD k3 = y.getLsbD k3 := by
    simp only [y2, y1, BitVec.getLsbD_xor,
               hbit_ne k3 k1 hk3 (Ne.symm h13),
               hbit_ne k3 k2 hk3 (Ne.symm h23), Bool.xor_false]
  have step1 : y1 = y + (if y.getLsbD k1 then -(1#32 <<< k1) else (1#32 <<< k1)) := by
    have h := w32_xor_single_bit_eq_add_or_sub y k1 hk1
    cases hb : y.getLsbD k1 <;> simp [y1, hb, w32_sub_eq] at h ⊢ <;> exact h
  have step2 : y2 = y1 + (if y.getLsbD k2 then -(1#32 <<< k2) else (1#32 <<< k2)) := by
    have h := w32_xor_single_bit_eq_add_or_sub y1 k2 hk2
    rw [hy1_k2] at h
    cases hb : y.getLsbD k2 <;> simp [y2, hb, w32_sub_eq] at h ⊢ <;> exact h
  have step3 : y2 ^^^ (1#32 <<< k3) = y2 + (if y.getLsbD k3 then -(1#32 <<< k3) else (1#32 <<< k3)) := by
    have h := w32_xor_single_bit_eq_add_or_sub y2 k3 hk3
    rw [hy2_k3] at h
    cases hb : y.getLsbD k3 <;> simp [hb, w32_sub_eq] at h ⊢ <;> exact h
  change (y2 ^^^ (1#32 <<< k3)) - y = _
  rw [step3, step2, step1, w32_add_assoc, w32_add_assoc, w32_add_sub_cancel_left, ← w32_add_assoc]

theorem b31_step9_s1_exact (x : W32) :
    S1 (x ^^^ 0x80000000#32) - S1 x =
      (if (S1 x).getLsbD 25 then -(1#32 <<< 25) else (1#32 <<< 25)) +
      (if (S1 x).getLsbD 20 then -(1#32 <<< 20) else (1#32 <<< 20)) +
      (if (S1 x).getLsbD 6  then -(1#32 <<< 6)  else (1#32 <<< 6)) := by
  have hm : S1 0x80000000#32 = ((1#32 <<< 25) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 6) := by decide
  rw [S1_xor, hm]
  have hre : S1 x ^^^ (((1#32 <<< 25) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 6)) =
             (((S1 x ^^^ (1#32 <<< 25)) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 6)) := by
    simp only [BitVec.xor_assoc]
  rw [hre]
  exact w32_xor_three_bits_sub (S1 x) 25 20 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

def b31_dS1_9_set : List W32 :=
  [ 0x02100040#32, 0x020fffc0#32, 0x01f00040#32, 0x01efffc0#32,
    0xfe100040#32, 0xfe0fffc0#32, 0xfdf00040#32, 0xfdefffc0#32 ]

theorem b31_step9_s1_8vals (x : W32) :
    (S1 (x ^^^ 0x80000000#32) - S1 x) ∈ b31_dS1_9_set := by
  rw [b31_step9_s1_exact]
  cases (S1 x).getLsbD 25 <;> cases (S1 x).getLsbD 20 <;> cases (S1 x).getLsbD 6 <;> decide

theorem b31_step9_s0_exact (x : W32) :
    S0 (x ^^^ 0x80000000#32) - S0 x =
      (if (S0 x).getLsbD 29 then -(1#32 <<< 29) else (1#32 <<< 29)) +
      (if (S0 x).getLsbD 18 then -(1#32 <<< 18) else (1#32 <<< 18)) +
      (if (S0 x).getLsbD 9  then -(1#32 <<< 9)  else (1#32 <<< 9)) := by
  have hm : S0 0x80000000#32 = ((1#32 <<< 29) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 9) := by decide
  rw [S0_xor, hm]
  have hre : S0 x ^^^ (((1#32 <<< 29) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 9)) =
             (((S0 x ^^^ (1#32 <<< 29)) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 9)) := by
    simp only [BitVec.xor_assoc]
  rw [hre]
  exact w32_xor_three_bits_sub (S0 x) 29 18 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

def b31_dS0_9_set : List W32 :=
  [ 0x20040200#32, 0x2003fe00#32, 0x1ffc0200#32, 0x1ffbfe00#32,
    0xe0040200#32, 0xe003fe00#32, 0xdffc0200#32, 0xdffbfe00#32 ]

theorem b31_step9_s0_8vals (x : W32) :
    (S0 (x ^^^ 0x80000000#32) - S0 x) ∈ b31_dS0_9_set := by
  rw [b31_step9_s0_exact]
  cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> cases (S0 x).getLsbD 9 <;> decide

private theorem bit31_const_getLsbD (i : Nat) (hi : i < 32) :
    (0x80000000#32).getLsbD i = decide (i = 31) := by
  by_cases h31 : i = 31
  · subst h31; decide
  · have hlt : i < 31 := by omega
    rw [decide_eq_false h31, w32_getLsbD_iff_div_mod]
    have h80 : (0x80000000#32).toNat = 2 ^ 31 := by simp [BitVec.toNat_ofNat]
    rw [h80]
    have hpow : 2 ^ 31 = 2 ^ i * (2 * 2 ^ (30 - i)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    rw [hpow, Nat.mul_div_right _ hpos]
    have hmod : (2 * 2 ^ (30 - i)) % 2 = 0 := by omega
    rw [hmod]; rfl

theorem b31_step9_ch_exact (x y z : W32) :
    ch32 (x ^^^ 0x80000000#32) y z - ch32 x y z =
      if y.getLsbD 31 = z.getLsbD 31 then 0#32 else 0x80000000#32 := by
  have hxor : ch32 (x ^^^ 0x80000000#32) y z =
              if y.getLsbD 31 = z.getLsbD 31 then ch32 x y z
              else ch32 x y z ^^^ 0x80000000#32 := by
    split
    · rename_i heq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 hi, decide_true, Bool.true_and, bit31_const_getLsbD i hi]
      by_cases h31 : i = 31
      · subst h31; rw [heq]; cases x.getLsbD 31 <;> cases z.getLsbD 31 <;> rfl
      · simp [h31]
    · rename_i hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 hi, decide_true, Bool.true_and, bit31_const_getLsbD i hi]
      by_cases h31 : i = 31
      · subst h31
        cases hx : x.getLsbD 31 <;> cases hy : y.getLsbD 31 <;> cases hz : z.getLsbD 31
        · exact absurd (hy.trans hz.symm) hne
        · rfl
        · rfl
        · exact absurd (hy.trans hz.symm) hne
        · exact absurd (hy.trans hz.symm) hne
        · rfl
        · rfl
        · exact absurd (hy.trans hz.symm) hne
      · simp [h31]
  rw [hxor]
  split
  · exact BitVec.sub_self _
  · rw [← b31_bit31_add_eq_xor, w32_add_sub_cancel_left]

theorem b31_step9_ch_2vals (x y z : W32) :
    ch32 (x ^^^ 0x80000000#32) y z - ch32 x y z = 0#32 ∨
    ch32 (x ^^^ 0x80000000#32) y z - ch32 x y z = 0x80000000#32 := by
  rw [b31_step9_ch_exact]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem b31_step9_maj_exact (x y z : W32) :
    maj32 (x ^^^ 0x80000000#32) y z - maj32 x y z =
      if y.getLsbD 31 = z.getLsbD 31 then 0#32 else 0x80000000#32 := by
  have hxor : maj32 (x ^^^ 0x80000000#32) y z =
              if y.getLsbD 31 = z.getLsbD 31 then maj32 x y z
              else maj32 x y z ^^^ 0x80000000#32 := by
    split
    · rename_i heq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, bit31_const_getLsbD i hi]
      by_cases h31 : i = 31
      · subst h31; rw [heq]; cases x.getLsbD 31 <;> cases z.getLsbD 31 <;> rfl
      · simp [h31]
    · rename_i hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, bit31_const_getLsbD i hi]
      by_cases h31 : i = 31
      · subst h31
        cases hx : x.getLsbD 31 <;> cases hy : y.getLsbD 31 <;> cases hz : z.getLsbD 31
        · exact absurd (hy.trans hz.symm) hne
        · rfl
        · rfl
        · exact absurd (hy.trans hz.symm) hne
        · exact absurd (hy.trans hz.symm) hne
        · rfl
        · rfl
        · exact absurd (hy.trans hz.symm) hne
      · simp [h31]
  rw [hxor]
  split
  · exact BitVec.sub_self _
  · rw [← b31_bit31_add_eq_xor, w32_add_sub_cancel_left]

theorem b31_step9_maj_2vals (x y z : W32) :
    maj32 (x ^^^ 0x80000000#32) y z - maj32 x y z = 0#32 ∨
    maj32 (x ^^^ 0x80000000#32) y z - maj32 x y z = 0x80000000#32 := by
  rw [b31_step9_maj_exact]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

-- ============================================================================
-- Theorem 4: Exact 16-Element Modular dE[9] Cone & 16-Element dT2[9] Cone
-- ============================================================================

/-- All 16 exact modular `dE[9]` values on b=31 (K_31-CF3), ordered by NAF weight (5, 6, 7). -/
def b31_dE9_16_set : List W32 :=
  [ 0xf1102040#32, 0xf0f02040#32, 0xf1101fc0#32, 0xf0f01fc0#32,
    0x71102040#32, 0x70f02040#32, 0xed102040#32, 0xecf02040#32,
    0x71101fc0#32, 0x70f01fc0#32, 0xed101fc0#32, 0xecf01fc0#32,
    0x6d102040#32, 0x6cf02040#32, 0x6d101fc0#32, 0x6cf01fc0#32 ]

/-- All 16 exact modular `dT2[9] = dA[9] - dE[9]` values on b=31. -/
def b31_dT2_16_set : List W32 :=
  [ 0x20040200#32, 0x2003fe00#32, 0x1ffc0200#32, 0x1ffbfe00#32,
    0xe0040200#32, 0xe003fe00#32, 0xdffc0200#32, 0xdffbfe00#32,
    0xa0040200#32, 0xa003fe00#32, 0x9ffc0200#32, 0x9ffbfe00#32,
    0x60040200#32, 0x6003fe00#32, 0x5ffc0200#32, 0x5ffbfe00#32 ]

private theorem step9_dE9_formula
    (s : ShaState) (K8 K9 w8L w8R w9L w9R : W32)
    (hw8 : w8R - w8L = 0x80000000#32)
    (hw9 : w9R - w9L = 0xef002000#32) :
    let s8L := shaStep s K8 w8L
    let s8R := shaStep s K8 w8R
    let s9L := shaStep s8L K9 w9L
    let s9R := shaStep s8R K9 w9R
    s9R.e - s9L.e =
      (S1 (s8L.e ^^^ 0x80000000#32) - S1 s8L.e) +
      (ch32 (s8L.e ^^^ 0x80000000#32) s8L.f s8L.g - ch32 s8L.e s8L.f s8L.g) +
      0xef002000#32 := by
  intro s8L s8R s9L s9R
  have h8 := b31_step8_exact_diff s K8 w8L w8R hw8
  rcases h8 with ⟨_, _, he8, _, _, _, hd8, hf8, hg8, hh8⟩
  dsimp only [s9L, s9R, shaStep]
  rw [hd8, hh8, he8, hf8, hg8]
  rw [w32_add_sub_add_left]
  rw [w32_sub_add_sub, hw9]
  rw [w32_add_sub_add_right]
  rw [w32_sub_add_sub]
  rw [w32_add_sub_add_left]

private theorem step9_dT2_formula
    (s : ShaState) (K8 K9 w8L w8R w9L w9R : W32)
    (hw8 : w8R - w8L = 0x80000000#32) :
    let s8L := shaStep s K8 w8L
    let s8R := shaStep s K8 w8R
    let s9L := shaStep s8L K9 w9L
    let s9R := shaStep s8R K9 w9R
    (s9R.a - s9L.a) - (s9R.e - s9L.e) =
      (S0 (s8L.a ^^^ 0x80000000#32) - S0 s8L.a) +
      (maj32 (s8L.a ^^^ 0x80000000#32) s8L.b s8L.c - maj32 s8L.a s8L.b s8L.c) := by
  intro s8L s8R s9L s9R
  have h8 := b31_step8_exact_diff s K8 w8L w8R hw8
  rcases h8 with ⟨_, _, _, ha8, hb8, hc8, hd8, _, _, _⟩
  dsimp only [s9L, s9R, shaStep]
  rw [hd8, ha8, hb8, hc8]
  rw [w32_add_sub_add_left, w32_sub_add_sub, w32_add_sub_cancel_left, w32_sub_add_sub]

/-- Exact 16-element modular `dE[9]` cone theorem on `b = 31` (`K_31-CF3`). -/
theorem b31_step9_dE9_16_cone
    (s : ShaState) (K8 K9 w8L w8R w9L w9R : W32)
    (hw8 : w8R - w8L = 0x80000000#32)
    (hw9 : w9R - w9L = 0xef002000#32) :
    let s9L := shaStep (shaStep s K8 w8L) K9 w9L
    let s9R := shaStep (shaStep s K8 w8R) K9 w9R
    (s9R.e - s9L.e) ∈ b31_dE9_16_set := by
  intro s9L s9R
  have hform := step9_dE9_formula s K8 K9 w8L w8R w9L w9R hw8 hw9
  dsimp only [s9L, s9R]
  rw [hform]
  let s8L := shaStep s K8 w8L
  have hs1 := b31_step9_s1_8vals s8L.e
  have hch := b31_step9_ch_2vals s8L.e s8L.f s8L.g
  change (S1 (s8L.e ^^^ 0x80000000#32) - S1 s8L.e) +
         (ch32 (s8L.e ^^^ 0x80000000#32) s8L.f s8L.g - ch32 s8L.e s8L.f s8L.g) +
         0xef002000#32 ∈ b31_dE9_16_set
  simp only [b31_dS1_9_set, List.mem_cons, List.not_mem_nil, or_false] at hs1
  rcases hch with hc | hc <;> rw [hc] <;>
  rcases hs1 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Exact 16-element modular `dT2[9] = dA[9] - dE[9]` cone theorem on `b = 31`. -/
theorem b31_step9_dT2_16_cone
    (s : ShaState) (K8 K9 w8L w8R w9L w9R : W32)
    (hw8 : w8R - w8L = 0x80000000#32) :
    let s9L := shaStep (shaStep s K8 w8L) K9 w9L
    let s9R := shaStep (shaStep s K8 w8R) K9 w9R
    ((s9R.a - s9L.a) - (s9R.e - s9L.e)) ∈ b31_dT2_16_set := by
  intro s9L s9R
  have hform := step9_dT2_formula s K8 K9 w8L w8R w9L w9R hw8
  dsimp only [s9L, s9R]
  rw [hform]
  let s8L := shaStep s K8 w8L
  have hs0 := b31_step9_s0_8vals s8L.a
  have hmj := b31_step9_maj_2vals s8L.a s8L.b s8L.c
  change (S0 (s8L.a ^^^ 0x80000000#32) - S0 s8L.a) +
         (maj32 (s8L.a ^^^ 0x80000000#32) s8L.b s8L.c - maj32 s8L.a s8L.b s8L.c) ∈ b31_dT2_16_set
  simp only [b31_dS0_9_set, List.mem_cons, List.not_mem_nil, or_false] at hs0
  rcases hmj with hm | hm <;> rw [hm] <;>
  rcases hs0 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

-- ============================================================================
-- Theorem 5: Universal Low-Bit Mod-128 Law & Impossibility of rol1(CORE_351) dE9
-- ============================================================================

private theorem xor_low7_of_sub_low7 (a b : W32)
    (hsub : (b - a) &&& 0x7f#32 = 0x40#32) :
    (b ^^^ a) &&& 0x7f#32 = 0x40#32 := by
  have hb : b = a + (b - a) := by rw [w32_add_comm, w32_sub_add_cancel]
  have h7_mod : (b - a).toNat % 128 = 64 := by
    have h1 := congrArg BitVec.toNat hsub
    have h2 : ((b - a) &&& 0x7f#32).toNat = (b - a).toNat % 128 := by
      have : (0x7f#32).toNat = 2 ^ 7 - 1 := by decide
      rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
    rw [h2] at h1
    exact h1
  have hb_mod : b.toNat % 128 = (a.toNat % 128 + 64) % 128 := by
    have h1 := congrArg BitVec.toNat hb
    rw [BitVec.toNat_add] at h1
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases hlt7 : i < 7
  · have hmask : (0x7f#32).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hmask, Bool.and_true, BitVec.getLsbD_xor,
        w32_getLsbD_iff_div_mod b i, w32_getLsbD_iff_div_mod a i]
    have hidx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : (b.toNat / 1) % 2 = (a.toNat / 1) % 2 := by omega
      rw [this]; cases decide ((a.toNat / 1) % 2 = 1) <;> rfl
    · have : (b.toNat / 2) % 2 = (a.toNat / 2) % 2 := by omega
      rw [this]; cases decide ((a.toNat / 2) % 2 = 1) <;> rfl
    · have : (b.toNat / 4) % 2 = (a.toNat / 4) % 2 := by omega
      rw [this]; cases decide ((a.toNat / 4) % 2 = 1) <;> rfl
    · have : (b.toNat / 8) % 2 = (a.toNat / 8) % 2 := by omega
      rw [this]; cases decide ((a.toNat / 8) % 2 = 1) <;> rfl
    · have : (b.toNat / 16) % 2 = (a.toNat / 16) % 2 := by omega
      rw [this]; cases decide ((a.toNat / 16) % 2 = 1) <;> rfl
    · have : (b.toNat / 32) % 2 = (a.toNat / 32) % 2 := by omega
      rw [this]; cases decide ((a.toNat / 32) % 2 = 1) <;> rfl
    · have h6 : (b.toNat / 64) % 2 = 1 - (a.toNat / 64) % 2 := by omega
      change (decide ((b.toNat / 64) % 2 = 1) ^^ decide ((a.toNat / 64) % 2 = 1)) = true
      rw [h6]
      have h01 : (a.toNat / 64) % 2 = 0 ∨ (a.toNat / 64) % 2 = 1 := by omega
      rcases h01 with h0 | h0 <;> rw [h0] <;> rfl
  · have hge7 : 7 ≤ i := by omega
    have hmask : (0x7f#32).getLsbD i = false := by
      rw [w32_getLsbD_iff_div_mod]
      have hle : 128 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge7
        simpa using this
      have hdiv : (0x7f#32).toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by change 127 < 2 ^ i; omega)
      rw [hdiv]; rfl
    have h40 : (0x40#32).getLsbD i = false := by
      rw [w32_getLsbD_iff_div_mod]
      have hle : 128 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge7
        simpa using this
      have hdiv : (0x40#32).toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by change 64 < 2 ^ i; omega)
      rw [hdiv]; rfl
    rw [hmask, Bool.and_false, h40]

private theorem mod128_of_and_7f (x c : W32) (h : x &&& 0x7f#32 = c) :
    x.toNat % 128 = c.toNat := by
  have h1 := congrArg BitVec.toNat h
  have h2 : (x &&& 0x7f#32).toNat = x.toNat % 128 := by
    have : (0x7f#32).toNat = 2 ^ 7 - 1 := by decide
    rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
  rw [h2] at h1
  exact h1

private theorem and_7f_of_sub_eq_0_64 (dA dE : W32)
    (hT7 : (dA - dE) &&& 0x7f#32 = 0#32)
    (hE7 : dE &&& 0x7f#32 = 0x40#32) :
    dA &&& 0x7f#32 = 0x40#32 := by
  have hT_mod : (dA - dE).toNat % 128 = 0 := mod128_of_and_7f (dA - dE) 0#32 hT7
  have hE_mod : dE.toNat % 128 = 64 := mod128_of_and_7f dE 0x40#32 hE7
  have hsplit : dA = (dA - dE) + dE := (w32_sub_add_cancel dA dE).symm
  have hsp := congrArg BitVec.toNat hsplit
  rw [BitVec.toNat_add] at hsp
  apply BitVec.eq_of_toNat_eq
  have h2 : (dA &&& 0x7f#32).toNat = dA.toNat % 128 := by
    have : (0x7f#32).toNat = 2 ^ 7 - 1 := by decide
    rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
  rw [h2]
  change dA.toNat % 128 = 64
  omega

/--
Every valid b=31 Step-9 execution satisfies `dE[9] ≡ 64 (mod 128)`, `dA[9] ≡ 64 (mod 128)`,
`xE[9] &&& 0x7f = 0x40`, and `xA[9] &&& 0x7f = 0x40` (bits 0..5 ALWAYS zero, bit 6 ALWAYS one).
-/
theorem b31_step9_lowbits_mod128_law
    (s : ShaState) (K8 K9 w8L w8R w9L w9R : W32)
    (hw8 : w8R - w8L = 0x80000000#32)
    (hw9 : w9R - w9L = 0xef002000#32) :
    let s9L := shaStep (shaStep s K8 w8L) K9 w9L
    let s9R := shaStep (shaStep s K8 w8R) K9 w9R
    ((s9R.e - s9L.e) &&& 0x7f#32 = 0x40#32) ∧
    ((s9R.a - s9L.a) &&& 0x7f#32 = 0x40#32) ∧
    ((s9R.e ^^^ s9L.e) &&& 0x7f#32 = 0x40#32) ∧
    ((s9R.a ^^^ s9L.a) &&& 0x7f#32 = 0x40#32) := by
  intro s9L s9R
  have hE := b31_step9_dE9_16_cone s K8 K9 w8L w8R w9L w9R hw8 hw9
  have hT := b31_step9_dT2_16_cone s K8 K9 w8L w8R w9L w9R hw8
  dsimp only [s9L, s9R] at hE hT ⊢
  have hE7 : (s9R.e - s9L.e) &&& 0x7f#32 = 0x40#32 := by
    simp only [b31_dE9_16_set, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hT7 : ((s9R.a - s9L.a) - (s9R.e - s9L.e)) &&& 0x7f#32 = 0#32 := by
    simp only [b31_dT2_16_set, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hA7 : (s9R.a - s9L.a) &&& 0x7f#32 = 0x40#32 :=
    and_7f_of_sub_eq_0_64 (s9R.a - s9L.a) (s9R.e - s9L.e) hT7 hE7
  exact ⟨hE7, hA7, xor_low7_of_sub_low7 s9L.e s9R.e hE7, xor_low7_of_sub_low7 s9L.a s9R.a hA7⟩

/-- Direct impossibility of `rol1(CORE_351 dE[9]) = 0xf0f01fc1` on `b = 31` (bit-0 wrap defect!). -/
theorem b31_rol1_core351_dE9_impossible
    (s : ShaState) (K8 K9 w8L w8R w9L w9R : W32)
    (hw8 : w8R - w8L = 0x80000000#32)
    (hw9 : w9R - w9L = 0xef002000#32) :
    let s9L := shaStep (shaStep s K8 w8L) K9 w9L
    let s9R := shaStep (shaStep s K8 w8R) K9 w9R
    s9R.e - s9L.e ≠ 0xf0f01fc1#32 := by
  intro s9L s9R hEq
  have hlow := (b31_step9_lowbits_mod128_law s K8 K9 w8L w8R w9L w9R hw8 hw9).1
  dsimp only [s9L, s9R] at hEq hlow
  rw [hEq] at hlow
  exact absurd hlow (by decide)

-- ============================================================================
-- Theorem 6: Universal Step-10 Bit-0 Parity Law & 128/256 `s25 = -1` Obstruction!
-- ============================================================================

private theorem lsb_add (x y : W32) : (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod, BitVec.toNat_add]
  have h1 : (2 ^ 0 : Nat) = 1 := rfl
  rw [h1, Nat.div_one, Nat.div_one, Nat.div_one]
  have hmod : ((x.toNat + y.toNat) % 2 ^ 32) % 2 = (x.toNat % 2 + y.toNat % 2) % 2 := by omega
  rw [hmod]
  have hx : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1 := by omega
  have hy : y.toNat % 2 = 0 ∨ y.toNat % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> rfl

private theorem bool_eq_of_xor_false {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem bool_xor_cancel_step10 (h s1r s1l ch k w s0r s0l mj : Bool) :
    ((h ^^ s1r ^^ ch ^^ k ^^ w ^^ (s0r ^^ mj)) ^^
     (h ^^ s1l ^^ ch ^^ k ^^ w ^^ (s0l ^^ mj))) =
    ((s1r ^^ s1l) ^^ (s0r ^^ s0l)) := by
  have step_mj : ∀ u v : Bool, ((u ^^ (s0r ^^ mj)) ^^ (v ^^ (s0l ^^ mj))) = ((u ^^ s0r) ^^ (v ^^ s0l)) := by
    intro u v; cases u <;> cases v <;> cases s0r <;> cases s0l <;> cases mj <;> rfl
  have step_w : ∀ a b : Bool, ((a ^^ w ^^ s0r) ^^ (b ^^ w ^^ s0l)) = ((a ^^ s0r) ^^ (b ^^ s0l)) := by
    intro a b; cases a <;> cases b <;> cases w <;> cases s0r <;> cases s0l <;> rfl
  have step_k : ∀ a b : Bool, ((a ^^ k ^^ s0r) ^^ (b ^^ k ^^ s0l)) = ((a ^^ s0r) ^^ (b ^^ s0l)) := by
    intro a b; cases a <;> cases b <;> cases k <;> cases s0r <;> cases s0l <;> rfl
  have step_ch : ∀ a b : Bool, ((a ^^ ch ^^ s0r) ^^ (b ^^ ch ^^ s0l)) = ((a ^^ s0r) ^^ (b ^^ s0l)) := by
    intro a b; cases a <;> cases b <;> cases ch <;> cases s0r <;> cases s0l <;> rfl
  rw [step_mj, step_w, step_k, step_ch]
  cases h <;> cases s1r <;> cases s1l <;> cases s0r <;> cases s0l <;> rfl

private theorem bool_xor4_of_true_xor_false {a b c d : Bool}
    (h : ((true ^^ a ^^ b) ^^ (c ^^ d)) = false) : (a ^^ b ^^ c ^^ d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem lsb_sub (x y : W32) : (x - y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  have h := lsb_add (x - y) y
  rw [w32_sub_add_cancel] at h
  rw [h]
  cases (x - y).getLsbD 0 <;> cases y.getLsbD 0 <;> rfl

/--
Universal Step-10 Bit-0 Parity Law on `b = 31` (`dW8=0x80000000, dW9=0xef002000, dW10=0x80000000`):
For EVERY 32-bit execution, bit 0 of `dA[10]` equals:
  `true ^^ xE[9][11] ^^ xE[9][25] ^^ xA[9][13] ^^ xA[9][22]`.
Hence ANY trail with `dA[10] = 0` (even just bit 0 of `dA[10]` = 0) MUST satisfy:
  `xE[9][11] ^^ xE[9][25] ^^ xA[9][13] ^^ xA[9][22] = true`!
-/
theorem b31_step10_zA10_bit0_parity_law
    (s : ShaState) (K8 K9 K10 w8L w8R w9L w9R w10L w10R : W32)
    (hw8  : w8R - w8L   = 0x80000000#32)
    (hw9  : w9R - w9L   = 0xef002000#32)
    (hw10 : w10R - w10L = 0x80000000#32) :
    let s9L  := shaStep (shaStep s K8 w8L) K9 w9L
    let s9R  := shaStep (shaStep s K8 w8R) K9 w9R
    let s10L := shaStep s9L K10 w10L
    let s10R := shaStep s9R K10 w10R
    (s10R.a - s10L.a).getLsbD 0 = false →
      ((s9R.e ^^^ s9L.e).getLsbD 11 ^^
       (s9R.e ^^^ s9L.e).getLsbD 25 ^^
       (s9R.a ^^^ s9L.a).getLsbD 13 ^^
       (s9R.a ^^^ s9L.a).getLsbD 22) = true := by
  intro s9L s9R s10L s10R hda10_0
  have h8 := b31_step8_exact_diff s K8 w8L w8R hw8
  rcases h8 with ⟨_, _, he8, ha8, hb8, _, _, hf8, hg8, _⟩
  have hlow := b31_step9_lowbits_mod128_law s K8 K9 w8L w8R w9L w9R hw8 hw9
  rcases hlow with ⟨_, _, hxE7, hxA7⟩
  have hget : ∀ (v : W32) (i : Nat), (v &&& 0x7f#32 = 0x40#32) → i < 7 →
      v.getLsbD i = decide (i = 6) := by
    intro v i hv hi7
    have h1 := congrArg (fun u => u.getLsbD i) hv
    rw [BitVec.getLsbD_and] at h1
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [show (0x7f#32).getLsbD 0 = true by decide] using h1
    · simpa [show (0x7f#32).getLsbD 1 = true by decide] using h1
    · simpa [show (0x7f#32).getLsbD 2 = true by decide] using h1
    · simpa [show (0x7f#32).getLsbD 3 = true by decide] using h1
    · simpa [show (0x7f#32).getLsbD 4 = true by decide] using h1
    · simpa [show (0x7f#32).getLsbD 5 = true by decide] using h1
    · simpa [show (0x7f#32).getLsbD 6 = true by decide] using h1
  have hxE_0 : (s9R.e ^^^ s9L.e).getLsbD 0 = false := hget _ 0 hxE7 (by decide)
  have hxE_6 : (s9R.e ^^^ s9L.e).getLsbD 6 = true  := hget _ 6 hxE7 (by decide)
  have hxA_0 : (s9R.a ^^^ s9L.a).getLsbD 0 = false := hget _ 0 hxA7 (by decide)
  have hxA_2 : (s9R.a ^^^ s9L.a).getLsbD 2 = false := hget _ 2 hxA7 (by decide)
  have hE9_0 : s9R.e.getLsbD 0 = s9L.e.getLsbD 0 := by
    rw [BitVec.getLsbD_xor] at hxE_0; exact bool_eq_of_xor_false hxE_0
  have hA9_0 : s9R.a.getLsbD 0 = s9L.a.getLsbD 0 := by
    rw [BitVec.getLsbD_xor] at hxA_0; exact bool_eq_of_xor_false hxA_0
  have hE8_0 : s9R.f.getLsbD 0 = s9L.f.getLsbD 0 := by
    change (shaStep s K8 w8R).e.getLsbD 0 = (shaStep s K8 w8L).e.getLsbD 0
    rw [he8, BitVec.getLsbD_xor, show (0x80000000#32).getLsbD 0 = false by decide, Bool.xor_false]
  have hA8_0 : s9R.b.getLsbD 0 = s9L.b.getLsbD 0 := by
    change (shaStep s K8 w8R).a.getLsbD 0 = (shaStep s K8 w8L).a.getLsbD 0
    rw [ha8, BitVec.getLsbD_xor, show (0x80000000#32).getLsbD 0 = false by decide, Bool.xor_false]
  have hE7_0 : s9R.g = s9L.g := hf8
  have hE6_0 : s9R.h = s9L.h := hg8
  have hA7_0 : s9R.c = s9L.c := hb8
  have hch_0 : (ch32 s9R.e s9R.f s9R.g).getLsbD 0 = (ch32 s9L.e s9L.f s9L.g).getLsbD 0 := by
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               show (0 : Nat) < 32 by decide, decide_true, Bool.true_and,
               hE9_0, hE8_0, hE7_0]
  have hmj_0 : (maj32 s9R.a s9R.b s9R.c).getLsbD 0 = (maj32 s9L.a s9L.b s9L.c).getLsbD 0 := by
    simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, hA9_0, hA8_0, hA7_0]
  have hw10_0 : w10R.getLsbD 0 = w10L.getLsbD 0 := by
    have h0 := congrArg (fun u => u.getLsbD 0) hw10
    rw [lsb_sub, show (0x80000000#32).getLsbD 0 = false by decide] at h0
    exact bool_eq_of_xor_false h0
  have hS1_0 : ((S1 s9R.e).getLsbD 0 ^^ (S1 s9L.e).getLsbD 0) =
      (true ^^ (s9R.e ^^^ s9L.e).getLsbD 11 ^^ (s9R.e ^^^ s9L.e).getLsbD 25) := by
    have h1 : ((S1 s9R.e).getLsbD 0 ^^ (S1 s9L.e).getLsbD 0) = (S1 (s9R.e ^^^ s9L.e)).getLsbD 0 := by
      rw [S1_xor, BitVec.getLsbD_xor]
    rw [h1]
    unfold S1
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        ror32_getLsbD _ 6 0 (by decide), ror32_getLsbD _ 11 0 (by decide), ror32_getLsbD _ 25 0 (by decide)]
    rw [show (0 + 6) % 32 = 6 by decide, show (0 + 11) % 32 = 11 by decide,
        show (0 + 25) % 32 = 25 by decide, hxE_6]
  have hS0_0 : ((S0 s9R.a).getLsbD 0 ^^ (S0 s9L.a).getLsbD 0) =
      ((s9R.a ^^^ s9L.a).getLsbD 13 ^^ (s9R.a ^^^ s9L.a).getLsbD 22) := by
    have h1 : ((S0 s9R.a).getLsbD 0 ^^ (S0 s9L.a).getLsbD 0) = (S0 (s9R.a ^^^ s9L.a)).getLsbD 0 := by
      rw [S0_xor, BitVec.getLsbD_xor]
    rw [h1]
    unfold S0
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        ror32_getLsbD _ 2 0 (by decide), ror32_getLsbD _ 13 0 (by decide), ror32_getLsbD _ 22 0 (by decide)]
    rw [show (0 + 2) % 32 = 2 by decide, show (0 + 13) % 32 = 13 by decide,
        show (0 + 22) % 32 = 22 by decide, hxA_2, Bool.false_xor]
  dsimp only [s10L, s10R, shaStep] at hda10_0
  rw [lsb_sub] at hda10_0
  simp only [lsb_add, hE6_0, hch_0, hmj_0, hw10_0] at hda10_0
  have hcancel := bool_xor_cancel_step10
    (s9L.h.getLsbD 0) ((S1 s9R.e).getLsbD 0) ((S1 s9L.e).getLsbD 0)
    ((ch32 s9L.e s9L.f s9L.g).getLsbD 0) (K10.getLsbD 0) (w10L.getLsbD 0)
    ((S0 s9R.a).getLsbD 0) ((S0 s9L.a).getLsbD 0) ((maj32 s9L.a s9L.b s9L.c).getLsbD 0)
  rw [hcancel, hS1_0, hS0_0] at hda10_0
  exact bool_xor4_of_true_xor_false hda10_0

/--
Exact 128/256 Carry-Free `s25 = -1` Disproof:
Any carry-free `(xE[9], xA[9])` with `xE[9][11]=0, xE[9][25]=1, xA[9][13]=1, xA[9][22]=0`
(which covers ALL 8 `s25 = -1` min-NAF `dE[9]` masks × ALL 16 min-NAF `dA[9]` masks = 128/256 pairs!)
CANNOT have `dA[10] = 0` (`s10R.a ≠ s10L.a`)!
-/
theorem b31_step10_carryfree_s25_neg_impossible
    (s : ShaState) (K8 K9 K10 w8L w8R w9L w9R w10L w10R : W32)
    (hw8  : w8R - w8L   = 0x80000000#32)
    (hw9  : w9R - w9L   = 0xef002000#32)
    (hw10 : w10R - w10L = 0x80000000#32)
    (hxE11 : ((shaStep (shaStep s K8 w8R) K9 w9R).e ^^^ (shaStep (shaStep s K8 w8L) K9 w9L).e).getLsbD 11 = false)
    (hxE25 : ((shaStep (shaStep s K8 w8R) K9 w9R).e ^^^ (shaStep (shaStep s K8 w8L) K9 w9L).e).getLsbD 25 = true)
    (hxA13 : ((shaStep (shaStep s K8 w8R) K9 w9R).a ^^^ (shaStep (shaStep s K8 w8L) K9 w9L).a).getLsbD 13 = true)
    (hxA22 : ((shaStep (shaStep s K8 w8R) K9 w9R).a ^^^ (shaStep (shaStep s K8 w8L) K9 w9L).a).getLsbD 22 = false) :
    (shaStep (shaStep (shaStep s K8 w8R) K9 w9R) K10 w10R).a ≠
    (shaStep (shaStep (shaStep s K8 w8L) K9 w9L) K10 w10L).a := by
  intro heq
  have hzero : ((shaStep (shaStep (shaStep s K8 w8R) K9 w9R) K10 w10R).a -
                (shaStep (shaStep (shaStep s K8 w8L) K9 w9L) K10 w10L).a).getLsbD 0 = false := by
    rw [heq, BitVec.sub_self]; rfl
  have hpar := b31_step10_zA10_bit0_parity_law s K8 K9 K10 w8L w8R w9L w9R w10L w10R hw8 hw9 hw10 hzero
  rw [hxE11, hxE25, hxA13, hxA22] at hpar
  exact Bool.noConfusion hpar

-- ============================================================================
-- Theorem 7: Exact Step-10 Isolated Bit-17 Carry-Flush Obstruction
--            (Kills ALL 12/16 SumNAF=12 pairs & ALL 56 dead s25=+1 pairs!)
-- ============================================================================

private theorem bit_eq_of_xor_false (x y : W32) (k p : Nat) (hp : 2 ^ k = p)
    (h : (x ^^^ y).getLsbD k = false) :
    (x.toNat / p) % 2 = (y.toNat / p) % 2 := by
  rw [BitVec.getLsbD_xor, w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod, hp] at h
  have hx : (x.toNat / p) % 2 = 0 ∨ (x.toNat / p) % 2 = 1 := by omega
  have hy : (y.toNat / p) % 2 = 0 ∨ (y.toNat / p) % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at h ⊢ <;>
  first | rfl | exact Bool.noConfusion h

private theorem bit_ne_of_xor_true (x y : W32) (k p : Nat) (hp : 2 ^ k = p)
    (h : (x ^^^ y).getLsbD k = true) :
    (x.toNat / p) % 2 ≠ (y.toNat / p) % 2 := by
  rw [BitVec.getLsbD_xor, w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod, hp] at h
  have hx : (x.toNat / p) % 2 = 0 ∨ (x.toNat / p) % 2 = 1 := by omega
  have hy : (y.toNat / p) % 2 = 0 ∨ (y.toNat / p) % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at h ⊢ <;>
  first | omega | exact Bool.noConfusion h

/--
Pure arithmetic core of the Step-10 Bit-17 carry-flush obstruction:
For ANY 4 pairs of 32-bit words `(u1,v1), (u2,v2), (u3,v3), (u4,v4)` (`S1, Ch, S0, Maj`):
  - All 4 pairs agree on bits 10, 11, 12 (`|Σ loL - Σ loR| < 4 * 2^10 < 2^13 => carry_13 equal`),
  - At bit 13: `u1,v1` and `u3,v3` agree (`|Δ_13| ≤ 2`),
  - At bit 14: `u2,v2`, `u3,v3`, `u4,v4` agree (`|Δ_14| ≤ 1`),
  - At bit 15: `u1,v1`, `u2,v2`, `u4,v4` agree (`|Δ_15| ≤ 1`),
  - At bit 16: ALL 4 pairs agree (`|Δ_{13..16}| ≤ 2 + 2 + 4 = 8 < 16 => carry_17 equal`),
  - At bit 17: `u2,v2`, `u3,v3`, `u4,v4` agree, while `u1,v1` DIFFER!
Then `(u1 + u2 + u3 + u4 + 0x80000000#32) ≠ (v1 + v2 + v3 + v4)`!
-/
private theorem nat_mod_double (n m : Nat) :
    n % (2 * m) = n % m + m * ((n / m) % 2) := by
  have h1 := Nat.div_add_mod n (2 * m)
  have h2 := Nat.div_add_mod n m
  have h3 : n / (2 * m) = (n / m) / 2 := by rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have h4 := Nat.div_add_mod (n / m) 2
  have h5 : 2 * m * (n / (2 * m)) + m * ((n / m) % 2) = m * (n / m) := by
    rw [h3]
    have hm : 2 * m * ((n / m) / 2) = m * (2 * ((n / m) / 2)) := by
      rw [Nat.mul_comm 2 m, Nat.mul_assoc]
    rw [hm, ← Nat.mul_add, h4]
  omega

private theorem nat_mod_8192_decomp (n : Nat) :
    n % 8192 = n % 1024 + (1024 * ((n / 1024) % 2) + 2048 * ((n / 2048) % 2) + 4096 * ((n / 4096) % 2)) := by
  have h1 : n % 8192 = n % 4096 + 4096 * ((n / 4096) % 2) := nat_mod_double n 4096
  have h2 : n % 4096 = n % 2048 + 2048 * ((n / 2048) % 2) := nat_mod_double n 2048
  have h3 : n % 2048 = n % 1024 + 1024 * ((n / 1024) % 2) := nat_mod_double n 1024
  rw [h1, h2, h3, Nat.add_assoc (n % 1024), Nat.add_assoc (n % 1024)]

private theorem nat_mod_131072_decomp (n : Nat) :
    n % 131072 = n % 8192 + 8192 * ((n / 8192) % 2) + 16384 * ((n / 16384) % 2) +
                 32768 * ((n / 32768) % 2) + 65536 * ((n / 65536) % 2) := by
  have h1 : n % 131072 = n % 65536 + 65536 * ((n / 65536) % 2) := nat_mod_double n 65536
  have h2 : n % 65536  = n % 32768 + 32768 * ((n / 32768) % 2) := nat_mod_double n 32768
  have h3 : n % 32768  = n % 16384 + 16384 * ((n / 16384) % 2) := nat_mod_double n 16384
  have h4 : n % 16384  = n % 8192  + 8192  * ((n / 8192)  % 2) := nat_mod_double n 8192
  rw [h1, h2, h3, h4]

private theorem nat_mod_262144_decomp (n : Nat) :
    n % 262144 = n % 131072 + 131072 * ((n / 131072) % 2) :=
  nat_mod_double n 131072

private theorem nat_step1_eq (a1 a2 a3 a4 b1 b2 b3 b4 C : Nat)
    (ha1 : a1 < 1024) (ha2 : a2 < 1024) (ha3 : a3 < 1024) (ha4 : a4 < 1024)
    (hb1 : b1 < 1024) (hb2 : b2 < 1024) (hb3 : b3 < 1024) (hb4 : b4 < 1024)
    (h : (a1 + a2 + a3 + a4 + C) % 8192 = (b1 + b2 + b3 + b4 + C) % 8192) :
    a1 + a2 + a3 + a4 + C = b1 + b2 + b3 + b4 + C := by
  omega

private theorem nat_step2_eq (x1 x2 x3 x4 y1 y2 y3 y4 S : Nat)
    (hx1 : x1 < 2) (hx2 : x2 < 2) (hx3 : x3 < 2) (hx4 : x4 < 2)
    (hy1 : y1 < 2) (hy2 : y2 < 2) (hy3 : y3 < 2) (hy4 : y4 < 2)
    (h : (S + (8192 * x1 + 8192 * x2 + 16384 * x3 + 32768 * x4)) % 131072 =
         (S + (8192 * y1 + 8192 * y2 + 16384 * y3 + 32768 * y4)) % 131072) :
    S + (8192 * x1 + 8192 * x2 + 16384 * x3 + 32768 * x4) =
    S + (8192 * y1 + 8192 * y2 + 16384 * y3 + 32768 * y4) := by
  omega

private theorem nat_step3_ne (x y S : Nat)
    (hx : x < 2) (hy : y < 2) (hne : x ≠ y)
    (h : (S + 131072 * x) % 262144 = (S + 131072 * y) % 262144) : False := by
  omega

private theorem nat_rearr_step1 (a1 c1 a2 c2 a3 c3 a4 c4 : Nat) :
    (a1 + c1) + (a2 + c2) + (a3 + c3) + (a4 + c4) =
    a1 + a2 + a3 + a4 + (c1 + c2 + c3 + c4) := by omega

private theorem nat_rearr_step2
    (l1 l2 l3 l4 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : Nat) :
    (l1 + a1 + b1 + c1 + d1) + (l2 + a2 + b2 + c2 + d2) +
    (l3 + a3 + b3 + c3 + d3) + (l4 + a4 + b4 + c4 + d4) =
    ((l1 + l2 + l3 + l4) + (a1 + a3) + (b2 + b3 + b4) + (c1 + c2 + c4) + (d1 + d2 + d3 + d4)) +
    (a2 + a4 + b1 + c3) := by omega

private theorem nat_rearr_step3 (l1 l2 l3 l4 p1 p2 p3 p4 : Nat) :
    (l1 + p1) + (l2 + p2) + (l3 + p3) + (l4 + p4) =
    ((l1 + l2 + l3 + l4) + (p2 + p3 + p4)) + p1 := by omega

private theorem nat_sum4_mod_eq (a1 a2 a3 a4 b1 b2 b3 b4 M : Nat)
    (h : (a1 + a2 + a3 + a4) % M = (b1 + b2 + b3 + b4) % M) :
    (a1 % M + a2 % M + a3 % M + a4 % M) % M = (b1 % M + b2 % M + b3 % M + b4 % M) % M := by
  have hL : (a1 % M + a2 % M + a3 % M + a4 % M) % M = (a1 + a2 + a3 + a4) % M := by
    simp only [Nat.add_mod, Nat.mod_mod]
  have hR : (b1 % M + b2 % M + b3 % M + b4 % M) % M = (b1 + b2 + b3 + b4) % M := by
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [hL, hR, h]

private theorem pow2_8  : (2 ^ 8  : Nat) = 256        := rfl
private theorem pow2_16 : (2 ^ 16 : Nat) = 65536      := by rw [show 16 = 8 + 8 from rfl, Nat.pow_add, pow2_8]
private theorem pow2_31 : (2 ^ 31 : Nat) = 2147483648 := by
  have h15 : (2 ^ 15 : Nat) = 32768 := by rw [show 15 = 8 + 7 from rfl, Nat.pow_add, pow2_8]
  rw [show 31 = 16 + 15 from rfl, Nat.pow_add, pow2_16, h15]
private theorem pow2_32 : (2 ^ 32 : Nat) = 4294967296 := by rw [Nat.pow_succ, pow2_31]

private theorem h80_toNat_pow31 : (0x80000000#32).toNat = 2 ^ 31 := by
  change (BitVec.ofNat 32 2147483648).toNat = 2 ^ 31
  rw [BitVec.toNat_ofNat, pow2_32, pow2_31]

private theorem sum4_toNat_mod (u1 u2 u3 u4 c v1 v2 v3 v4 : W32)
    (heq : u1 + u2 + u3 + u4 + c = v1 + v2 + v3 + v4) :
    (u1.toNat + u2.toNat + u3.toNat + u4.toNat + c.toNat) % 2 ^ 32 =
    (v1.toNat + v2.toNat + v3.toNat + v4.toNat) % 2 ^ 32 := by
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, Nat.mod_add_mod] at h
  exact h

private theorem nat_mod_pow2_of_add_pow31 (a b k p : Nat) (hk : k ≤ 31) (hp : 2 ^ k = p)
    (h : (a + 2 ^ 31) % 2 ^ 32 = b % 2 ^ 32) : a % p = b % p := by
  rw [← hp]
  have h1 := congrArg (· % 2 ^ k) h
  have hd32 : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  have hd31 : 2 ^ k ∣ 2 ^ 31 := Nat.pow_dvd_pow 2 hk
  rw [Nat.mod_mod_of_dvd _ hd32, Nat.mod_mod_of_dvd _ hd32] at h1
  rcases hd31 with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_left] at h1
  exact h1

private theorem four_word_bit17_carry_flush_ne
    (u1 u2 u3 u4 v1 v2 v3 v4 : W32)
    (h10_1 : (u1 ^^^ v1).getLsbD 10 = false) (h10_2 : (u2 ^^^ v2).getLsbD 10 = false)
    (h10_3 : (u3 ^^^ v3).getLsbD 10 = false) (h10_4 : (u4 ^^^ v4).getLsbD 10 = false)
    (h11_1 : (u1 ^^^ v1).getLsbD 11 = false) (h11_2 : (u2 ^^^ v2).getLsbD 11 = false)
    (h11_3 : (u3 ^^^ v3).getLsbD 11 = false) (h11_4 : (u4 ^^^ v4).getLsbD 11 = false)
    (h12_1 : (u1 ^^^ v1).getLsbD 12 = false) (h12_2 : (u2 ^^^ v2).getLsbD 12 = false)
    (h12_3 : (u3 ^^^ v3).getLsbD 12 = false) (h12_4 : (u4 ^^^ v4).getLsbD 12 = false)
    (h13_1 : (u1 ^^^ v1).getLsbD 13 = false) (h13_3 : (u3 ^^^ v3).getLsbD 13 = false)
    (h14_2 : (u2 ^^^ v2).getLsbD 14 = false) (h14_3 : (u3 ^^^ v3).getLsbD 14 = false)
    (h14_4 : (u4 ^^^ v4).getLsbD 14 = false)
    (h15_1 : (u1 ^^^ v1).getLsbD 15 = false) (h15_2 : (u2 ^^^ v2).getLsbD 15 = false)
    (h15_4 : (u4 ^^^ v4).getLsbD 15 = false)
    (h16_1 : (u1 ^^^ v1).getLsbD 16 = false) (h16_2 : (u2 ^^^ v2).getLsbD 16 = false)
    (h16_3 : (u3 ^^^ v3).getLsbD 16 = false) (h16_4 : (u4 ^^^ v4).getLsbD 16 = false)
    (h17_1 : (u1 ^^^ v1).getLsbD 17 = true)
    (h17_2 : (u2 ^^^ v2).getLsbD 17 = false) (h17_3 : (u3 ^^^ v3).getLsbD 17 = false)
    (h17_4 : (u4 ^^^ v4).getLsbD 17 = false) :
    u1 + u2 + u3 + u4 + 0x80000000#32 ≠ v1 + v2 + v3 + v4 := by
  intro heq
  have hnat := sum4_toNat_mod u1 u2 u3 u4 0x80000000#32 v1 v2 v3 v4 heq
  rw [h80_toNat_pow31] at hnat
  have hp10 : 2 ^ 10 = 1024   := by rw [show 10 = 8 + 2 from rfl, Nat.pow_add, pow2_8]
  have hp11 : 2 ^ 11 = 2048   := by rw [Nat.pow_succ, hp10]
  have hp12 : 2 ^ 12 = 4096   := by rw [Nat.pow_succ, hp11]
  have hp13 : 2 ^ 13 = 8192   := by rw [Nat.pow_succ, hp12]
  have hp14 : 2 ^ 14 = 16384  := by rw [Nat.pow_succ, hp13]
  have hp15 : 2 ^ 15 = 32768  := by rw [Nat.pow_succ, hp14]
  have hp16 : 2 ^ 16 = 65536  := pow2_16
  have hp17 : 2 ^ 17 = 131072 := by rw [Nat.pow_succ, hp16]
  have hp18 : 2 ^ 18 = 262144 := by rw [Nat.pow_succ, hp17]
  have hmod18     := nat_mod_pow2_of_add_pow31 _ _ 18 262144 (by decide) hp18 hnat
  have hmod17_raw := nat_mod_pow2_of_add_pow31 _ _ 17 131072 (by decide) hp17 hnat
  have hmod13_raw := nat_mod_pow2_of_add_pow31 _ _ 13 8192   (by decide) hp13 hnat
  -- Step 1: Carry flush across dead bits 10..12 => exact equality of mod-8192 sums!
  have hmod13 := nat_sum4_mod_eq u1.toNat u2.toNat u3.toNat u4.toNat v1.toNat v2.toNat v3.toNat v4.toNat 8192 hmod13_raw
  have e10_1 := bit_eq_of_xor_false u1 v1 10 1024 hp10 h10_1
  have e10_2 := bit_eq_of_xor_false u2 v2 10 1024 hp10 h10_2
  have e10_3 := bit_eq_of_xor_false u3 v3 10 1024 hp10 h10_3
  have e10_4 := bit_eq_of_xor_false u4 v4 10 1024 hp10 h10_4
  have e11_1 := bit_eq_of_xor_false u1 v1 11 2048 hp11 h11_1
  have e11_2 := bit_eq_of_xor_false u2 v2 11 2048 hp11 h11_2
  have e11_3 := bit_eq_of_xor_false u3 v3 11 2048 hp11 h11_3
  have e11_4 := bit_eq_of_xor_false u4 v4 11 2048 hp11 h11_4
  have e12_1 := bit_eq_of_xor_false u1 v1 12 4096 hp12 h12_1
  have e12_2 := bit_eq_of_xor_false u2 v2 12 4096 hp12 h12_2
  have e12_3 := bit_eq_of_xor_false u3 v3 12 4096 hp12 h12_3
  have e12_4 := bit_eq_of_xor_false u4 v4 12 4096 hp12 h12_4
  have hsum13_eq : u1.toNat % 8192 + u2.toNat % 8192 + u3.toNat % 8192 + u4.toNat % 8192 =
                   v1.toNat % 8192 + v2.toNat % 8192 + v3.toNat % 8192 + v4.toNat % 8192 := by
    rw [nat_mod_8192_decomp u1.toNat, nat_mod_8192_decomp u2.toNat,
        nat_mod_8192_decomp u3.toNat, nat_mod_8192_decomp u4.toNat,
        nat_mod_8192_decomp v1.toNat, nat_mod_8192_decomp v2.toNat,
        nat_mod_8192_decomp v3.toNat, nat_mod_8192_decomp v4.toNat,
        e10_1, e10_2, e10_3, e10_4, e11_1, e11_2, e11_3, e11_4, e12_1, e12_2, e12_3, e12_4,
        nat_rearr_step1 (u1.toNat % 1024), nat_rearr_step1 (v1.toNat % 1024)] at hmod13 ⊢
    exact nat_step1_eq _ _ _ _ _ _ _ _ _
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      hmod13
  -- Step 2: Bounded weight across bits 13..15 + dead bit 16 => exact equality of mod-131072 sums!
  have hmod17 := nat_sum4_mod_eq u1.toNat u2.toNat u3.toNat u4.toNat v1.toNat v2.toNat v3.toNat v4.toNat 131072 hmod17_raw
  have e13_1 := bit_eq_of_xor_false u1 v1 13 8192  hp13 h13_1
  have e13_3 := bit_eq_of_xor_false u3 v3 13 8192  hp13 h13_3
  have e14_2 := bit_eq_of_xor_false u2 v2 14 16384 hp14 h14_2
  have e14_3 := bit_eq_of_xor_false u3 v3 14 16384 hp14 h14_3
  have e14_4 := bit_eq_of_xor_false u4 v4 14 16384 hp14 h14_4
  have e15_1 := bit_eq_of_xor_false u1 v1 15 32768 hp15 h15_1
  have e15_2 := bit_eq_of_xor_false u2 v2 15 32768 hp15 h15_2
  have e15_4 := bit_eq_of_xor_false u4 v4 15 32768 hp15 h15_4
  have e16_1 := bit_eq_of_xor_false u1 v1 16 65536 hp16 h16_1
  have e16_2 := bit_eq_of_xor_false u2 v2 16 65536 hp16 h16_2
  have e16_3 := bit_eq_of_xor_false u3 v3 16 65536 hp16 h16_3
  have e16_4 := bit_eq_of_xor_false u4 v4 16 65536 hp16 h16_4
  have hsum17_eq : u1.toNat % 131072 + u2.toNat % 131072 + u3.toNat % 131072 + u4.toNat % 131072 =
                   v1.toNat % 131072 + v2.toNat % 131072 + v3.toNat % 131072 + v4.toNat % 131072 := by
    rw [nat_mod_131072_decomp u1.toNat, nat_mod_131072_decomp u2.toNat,
        nat_mod_131072_decomp u3.toNat, nat_mod_131072_decomp u4.toNat,
        nat_mod_131072_decomp v1.toNat, nat_mod_131072_decomp v2.toNat,
        nat_mod_131072_decomp v3.toNat, nat_mod_131072_decomp v4.toNat,
        e13_1, e13_3, e14_2, e14_3, e14_4, e15_1, e15_2, e15_4,
        e16_1, e16_2, e16_3, e16_4,
        nat_rearr_step2 (u1.toNat % 8192), nat_rearr_step2 (v1.toNat % 8192), hsum13_eq] at hmod17 ⊢
    exact nat_step2_eq _ _ _ _ _ _ _ _ _
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      hmod17
  -- Step 3: Isolated odd flip at bit 17 contradicts mod-262144 equality!
  have n17_1 := bit_ne_of_xor_true  u1 v1 17 131072 hp17 h17_1
  have e17_2 := bit_eq_of_xor_false u2 v2 17 131072 hp17 h17_2
  have e17_3 := bit_eq_of_xor_false u3 v3 17 131072 hp17 h17_3
  have e17_4 := bit_eq_of_xor_false u4 v4 17 131072 hp17 h17_4
  have hmod18' := nat_sum4_mod_eq u1.toNat u2.toNat u3.toNat u4.toNat v1.toNat v2.toNat v3.toNat v4.toNat 262144 hmod18
  rw [nat_mod_262144_decomp u1.toNat, nat_mod_262144_decomp u2.toNat,
      nat_mod_262144_decomp u3.toNat, nat_mod_262144_decomp u4.toNat,
      nat_mod_262144_decomp v1.toNat, nat_mod_262144_decomp v2.toNat,
      nat_mod_262144_decomp v3.toNat, nat_mod_262144_decomp v4.toNat,
      e17_2, e17_3, e17_4,
      nat_rearr_step3 (u1.toNat % 131072), nat_rearr_step3 (v1.toNat % 131072), hsum17_eq] at hmod18'
  exact nat_step3_ne _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) n17_1 hmod18'

/--
Exact Step-10 Isolated Bit-17 Carry-Flush Obstruction on `b = 31`:
Whenever `xE[9]` and `xA[9]` match the carry-free dead-bit pattern on bits 10..17
(in particular for ALL 12/16 dead `SumNAF = 12` pairs `(xE9 = 0x11102040, xA9 = 0x11142240)`
and all 56 dead `s25 = +1` carry-free pairs!), `dA[10] = 0` is 100% IMPOSSIBLE (`s10R.a ≠ s10L.a`)!
-/
theorem b31_step10_isolated_bit17_obstruction
    (s : ShaState) (K8 K9 K10 w8L w8R w9L w9R w10L w10R : W32)
    (hw8  : w8R - w8L   = 0x80000000#32)
    (hw10 : w10R - w10L = 0x80000000#32)
    (xE xA : W32)
    (hxE : (shaStep (shaStep s K8 w8R) K9 w9R).e ^^^ (shaStep (shaStep s K8 w8L) K9 w9L).e = xE)
    (hxA : (shaStep (shaStep s K8 w8R) K9 w9R).a ^^^ (shaStep (shaStep s K8 w8L) K9 w9L).a = xA)
    (hE_dead : (xE &&& 0x0003dc00#32) = 0#32)
    (hA_dead : (xA &&& 0x0003dc00#32) = 0#32)
    (hS1_pat : (S1 xE &&& 0x0003bc00#32) = 0x00020000#32)
    (hS0_pat : (S0 xA &&& 0x00037c00#32) = 0#32) :
    (shaStep (shaStep (shaStep s K8 w8R) K9 w9R) K10 w10R).a ≠
    (shaStep (shaStep (shaStep s K8 w8L) K9 w9L) K10 w10L).a := by
  let s8L  := shaStep s K8 w8L
  let s8R  := shaStep s K8 w8R
  let s9L  := shaStep s8L K9 w9L
  let s9R  := shaStep s8R K9 w9R
  let s10L := shaStep s9L K10 w10L
  let s10R := shaStep s9R K10 w10R
  intro ha10_eq
  have h8 := b31_step8_exact_diff s K8 w8L w8R hw8
  rcases h8 with ⟨_, _, he8, ha8, hb8, _, _, hf8, hg8, _⟩
  have hw10' : w10R = w10L + 0x80000000#32 := by
    have htmp := congrArg (· + w10L) hw10
    rw [w32_sub_add_cancel, w32_add_comm] at htmp
    exact htmp
  have hE8 : s9R.f = s9L.f ^^^ 0x80000000#32 := by dsimp only [s9L, s9R, shaStep]; exact he8
  have hA8 : s9R.b = s9L.b ^^^ 0x80000000#32 := by dsimp only [s9L, s9R, shaStep]; exact ha8
  have hE7 : s9R.g = s9L.g := by dsimp only [s9L, s9R, shaStep]; exact hf8
  have hE6 : s9R.h = s9L.h := by dsimp only [s9L, s9R, shaStep]; exact hg8
  have hA7 : s9R.c = s9L.c := by dsimp only [s9L, s9R, shaStep]; exact hb8
  -- Extract equality of the 4-word sum + 0x80000000 from s10R.a = s10L.a
  have hsum_eq :
      S1 s9R.e + ch32 s9R.e s9R.f s9R.g + S0 s9R.a + maj32 s9R.a s9R.b s9R.c + 0x80000000#32 =
      S1 s9L.e + ch32 s9L.e s9L.f s9L.g + S0 s9L.a + maj32 s9L.a s9L.b s9L.c := by
    have hdiff : s10R.a - s10L.a = 0#32 := by rw [ha10_eq, BitVec.sub_self]
    dsimp only [s10L, s10R, shaStep] at hdiff
    rw [hE6, hw10'] at hdiff
    have hrearr :
        (s9L.h + S1 s9R.e + ch32 s9R.e s9R.f s9R.g + K10 + (w10L + 0x80000000#32) +
          (S0 s9R.a + maj32 s9R.a s9R.b s9R.c)) -
        (s9L.h + S1 s9L.e + ch32 s9L.e s9L.f s9L.g + K10 + w10L +
          (S0 s9L.a + maj32 s9L.a s9L.b s9L.c)) =
        (S1 s9R.e + ch32 s9R.e s9R.f s9R.g + S0 s9R.a + maj32 s9R.a s9R.b s9R.c + 0x80000000#32) -
        (S1 s9L.e + ch32 s9L.e s9L.f s9L.g + S0 s9L.a + maj32 s9L.a s9L.b s9L.c) := by
      -- Cancel common terms s9L.h, K10, w10L via commutativity/associativity
      let C := s9L.h + K10 + w10L
      have hL : s9L.h + S1 s9L.e + ch32 s9L.e s9L.f s9L.g + K10 + w10L + (S0 s9L.a + maj32 s9L.a s9L.b s9L.c) =
                C + (S1 s9L.e + ch32 s9L.e s9L.f s9L.g + S0 s9L.a + maj32 s9L.a s9L.b s9L.c) := by
        dsimp only [C]
        ac_rfl
      have hR : s9L.h + S1 s9R.e + ch32 s9R.e s9R.f s9R.g + K10 + (w10L + 0x80000000#32) + (S0 s9R.a + maj32 s9R.a s9R.b s9R.c) =
                C + (S1 s9R.e + ch32 s9R.e s9R.f s9R.g + S0 s9R.a + maj32 s9R.a s9R.b s9R.c + 0x80000000#32) := by
        dsimp only [C]
        ac_rfl
      rw [hL, hR, w32_add_sub_add_left]
    rw [hrearr] at hdiff
    have := congrArg (· + (S1 s9L.e + ch32 s9L.e s9L.f s9L.g + S0 s9L.a + maj32 s9L.a s9L.b s9L.c)) hdiff
    simpa [w32_sub_add_cancel, BitVec.zero_add] using this
  -- Helper lemmas extracting dead bits of S1, S0, Ch, Maj on bits 10..17
  have hS1x : S1 s9R.e ^^^ S1 s9L.e = S1 xE := by rw [← S1_xor, hxE]
  have hS0x : S0 s9R.a ^^^ S0 s9L.a = S0 xA := by rw [← S0_xor, hxA]
  have hCh_bit : ∀ k : Nat, k < 31 → xE.getLsbD k = false →
      (ch32 s9R.e s9R.f s9R.g ^^^ ch32 s9L.e s9L.f s9L.g).getLsbD k = false := by
    intro k hk hxk
    have hek : s9R.e.getLsbD k = s9L.e.getLsbD k := by
      have h1 := congrArg (fun v => v.getLsbD k) hxE
      rw [BitVec.getLsbD_xor, hxk] at h1
      exact bool_eq_of_xor_false h1
    have hfk : s9R.f.getLsbD k = s9L.f.getLsbD k := by
      rw [hE8, BitVec.getLsbD_xor, bit31_const_getLsbD k (by omega),
          decide_eq_false (by omega), Bool.xor_false]
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               show k < 32 by omega, decide_true, Bool.true_and, hek, hfk, hE7, Bool.xor_self]
  have hMj_bit : ∀ k : Nat, k < 31 → xA.getLsbD k = false →
      (maj32 s9R.a s9R.b s9R.c ^^^ maj32 s9L.a s9L.b s9L.c).getLsbD k = false := by
    intro k hk hxk
    have hak : s9R.a.getLsbD k = s9L.a.getLsbD k := by
      have h1 := congrArg (fun v => v.getLsbD k) hxA
      rw [BitVec.getLsbD_xor, hxk] at h1
      exact bool_eq_of_xor_false h1
    have hbk : s9R.b.getLsbD k = s9L.b.getLsbD k := by
      rw [hA8, BitVec.getLsbD_xor, bit31_const_getLsbD k (by omega),
          decide_eq_false (by omega), Bool.xor_false]
    simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, hak, hbk, hA7, Bool.xor_self]
  have ext0 : ∀ (w m : W32) (k : Nat), (w &&& m = 0#32) → m.getLsbD k = true → w.getLsbD k = false := by
    intro w m k hw hm
    have h1 := congrArg (fun v => v.getLsbD k) hw
    rw [BitVec.getLsbD_and, hm, Bool.and_true] at h1
    simpa using h1
  have ext1 : ∀ (w m c : W32) (k : Nat), (w &&& m = c) → m.getLsbD k = true → c.getLsbD k = true → w.getLsbD k = true := by
    intro w m c k hw hm hc
    have h1 := congrArg (fun v => v.getLsbD k) hw
    rw [BitVec.getLsbD_and, hm, Bool.and_true, hc] at h1
    exact h1
  have ext0c : ∀ (w m c : W32) (k : Nat), (w &&& m = c) → m.getLsbD k = true → c.getLsbD k = false → w.getLsbD k = false := by
    intro w m c k hw hm hc
    have h1 := congrArg (fun v => v.getLsbD k) hw
    rw [BitVec.getLsbD_and, hm, Bool.and_true, hc] at h1
    exact h1
  exact four_word_bit17_carry_flush_ne
    (S1 s9R.e) (ch32 s9R.e s9R.f s9R.g) (S0 s9R.a) (maj32 s9R.a s9R.b s9R.c)
    (S1 s9L.e) (ch32 s9L.e s9L.f s9L.g) (S0 s9L.a) (maj32 s9L.a s9L.b s9L.c)
    (by rw [hS1x]; exact ext0c _ _ _ 10 hS1_pat (by decide) (by decide))
    (hCh_bit 10 (by decide) (ext0 _ _ 10 hE_dead (by decide)))
    (by rw [hS0x]; exact ext0 _ _ 10 hS0_pat (by decide))
    (hMj_bit 10 (by decide) (ext0 _ _ 10 hA_dead (by decide)))
    (by rw [hS1x]; exact ext0c _ _ _ 11 hS1_pat (by decide) (by decide))
    (hCh_bit 11 (by decide) (ext0 _ _ 11 hE_dead (by decide)))
    (by rw [hS0x]; exact ext0 _ _ 11 hS0_pat (by decide))
    (hMj_bit 11 (by decide) (ext0 _ _ 11 hA_dead (by decide)))
    (by rw [hS1x]; exact ext0c _ _ _ 12 hS1_pat (by decide) (by decide))
    (hCh_bit 12 (by decide) (ext0 _ _ 12 hE_dead (by decide)))
    (by rw [hS0x]; exact ext0 _ _ 12 hS0_pat (by decide))
    (hMj_bit 12 (by decide) (ext0 _ _ 12 hA_dead (by decide)))
    (by rw [hS1x]; exact ext0c _ _ _ 13 hS1_pat (by decide) (by decide))
    (by rw [hS0x]; exact ext0 _ _ 13 hS0_pat (by decide))
    (hCh_bit 14 (by decide) (ext0 _ _ 14 hE_dead (by decide)))
    (by rw [hS0x]; exact ext0 _ _ 14 hS0_pat (by decide))
    (hMj_bit 14 (by decide) (ext0 _ _ 14 hA_dead (by decide)))
    (by rw [hS1x]; exact ext0c _ _ _ 15 hS1_pat (by decide) (by decide))
    (hCh_bit 15 (by decide) (ext0 _ _ 15 hE_dead (by decide)))
    (hMj_bit 15 (by decide) (ext0 _ _ 15 hA_dead (by decide)))
    (by rw [hS1x]; exact ext0c _ _ _ 16 hS1_pat (by decide) (by decide))
    (hCh_bit 16 (by decide) (ext0 _ _ 16 hE_dead (by decide)))
    (by rw [hS0x]; exact ext0 _ _ 16 hS0_pat (by decide))
    (hMj_bit 16 (by decide) (ext0 _ _ 16 hA_dead (by decide)))
    (by rw [hS1x]; exact ext1  _ _ _ 17 hS1_pat (by decide) (by decide))
    (hCh_bit 17 (by decide) (ext0 _ _ 17 hE_dead (by decide)))
    (by rw [hS0x]; exact ext0 _ _ 17 hS0_pat (by decide))
    (hMj_bit 17 (by decide) (ext0 _ _ 17 hA_dead (by decide)))
    hsum_eq

/--
Corollary killing ALL 12/16 dead `SumNAF = 12` (`r2m = 5, hw(xA9) = 7`) carry-free pairs
(`xE[9] = 0x11102040`, `xA[9] = 0x11142240`): `dA[10] = 0` is 100% IMPOSSIBLE!
Only the 4 `s20 = -1, t18 = +1` pairs (`xA[9] = 0x110c2240`) escape Bit 17.
-/
theorem b31_step10_sum12_12of16_dead
    (s : ShaState) (K8 K9 K10 w8L w8R w9L w9R w10L w10R : W32)
    (hw8  : w8R - w8L   = 0x80000000#32)
    (hw10 : w10R - w10L = 0x80000000#32)
    (hxE : (shaStep (shaStep s K8 w8R) K9 w9R).e ^^^ (shaStep (shaStep s K8 w8L) K9 w9L).e = 0x11102040#32)
    (hxA : (shaStep (shaStep s K8 w8R) K9 w9R).a ^^^ (shaStep (shaStep s K8 w8L) K9 w9L).a = 0x11142240#32) :
    (shaStep (shaStep (shaStep s K8 w8R) K9 w9R) K10 w10R).a ≠
    (shaStep (shaStep (shaStep s K8 w8L) K9 w9L) K10 w10L).a :=
  b31_step10_isolated_bit17_obstruction s K8 K9 K10 w8L w8R w9L w9R w10L w10R
    hw8 hw10 0x11102040#32 0x11142240#32 hxE hxA
    (by decide) (by decide) (by decide) (by decide)

-- ============================================================================
-- Axiom Audit on EVERY Public Theorem
-- ============================================================================

#print axioms b31_bit31_add_eq_xor
#print axioms b31_step8_exact_diff
#print axioms b31_step9_s1_exact
#print axioms b31_step9_s1_8vals
#print axioms b31_step9_s0_exact
#print axioms b31_step9_s0_8vals
#print axioms b31_step9_ch_exact
#print axioms b31_step9_ch_2vals
#print axioms b31_step9_maj_exact
#print axioms b31_step9_maj_2vals
#print axioms b31_step9_dE9_16_cone
#print axioms b31_step9_dT2_16_cone
#print axioms b31_step9_lowbits_mod128_law
#print axioms b31_rol1_core351_dE9_impossible
#print axioms b31_step10_zA10_bit0_parity_law
#print axioms b31_step10_carryfree_s25_neg_impossible
#print axioms b31_step10_isolated_bit17_obstruction
#print axioms b31_step10_sum12_12of16_dead

end Wild11Step89B31
