/-
Pure-kernel Lean 4 formalization of R=39 b=31 Gold & Obstruction Formalization:
Our `b = 31` Gold Breakthroughs and `CORE_351 (b = 30)` Negative Result.

All five theorem families are formalized over exact `BitVec 32` (and `BitVec 11`)
with ZERO external dependencies, ZERO `sorry` / `sorryAx`, ZERO `native_decide`,
and ZERO `bv_decide` (or external SAT/SMT oracles):

  1. Step-21 Odd-Parity Obstruction (`step21_odd_parity_refutes_bit0_sealed`,
     `step21_refutes_surgery_0_to_18`):
     For `dE20 = -0x06020000 = 0xf9fe0000#32`, `xE20[0..16] = 0` identically,
     and `xE20[25] = 1 <-> E20L &&& 0x01fe0000#32 ≠ 0#32` (holding for BOTH
     dual-ZC `{0x06020000, 0x0a020000}`, ALL 6 `<= 1`-carry `xE20` patterns, and
     every `xE20` not activating all 8 bits `17..24`). Combined with `dE18 = 0`
     and any bit-0-inactive `dE19` (such as `0xfff00040#32` or any `+-2^20 +- 2^6`),
     `S1(xE20)[0] = 1` and `dCh(E20, E19, E18)[0] = 0`, unconditionally forcing
     `dE17` to be odd (`xE17[0] = 1`). Corollary: `0x010c4840` (`Surgery 0->18`)
     and EVERY bit-0-sealed `xE17` mask (`xE17 &&& 1 = 0`) is UNSAT at Step 21.

  2. Exact 12-Equation `W_L[11] ∈ (T1 ∪ T2)` Characterization
     (`w11_t12_exact_12eq_iff`, `w11_t1_vs_t2_exact_iff`,
     `w11_t12_affine_subspace_sound`):
     Across ALL 512 zero-carry signed spans `dW[11] = 0x14044AA8 - 2 * v11`
     (`v11 ⊆ 0x14044AA8`, 9 bits `{3, 5, 7, 9, 11, 14, 18, 26, 28}`),
     zero-carry `W_L[11] ∈ (T1 ∪ T2)` holds IF AND ONLY IF our 12 linear GF(2)
     equations hold (`W_L[11] &&& 0x14044AA8 = v11`, `y[6] = y[7]`,
     `y[6] ≠ y[10]`, `y[15] ≠ y[17]` where `y = s0(W_L[11])`). Moreover,
     `y[6] = false` selects `T1` and `y[6] = true` selects `T2`, and our
     20-dimensional constructive affine subspace (`B31_W11_FREE = 0xE8A99155`
     + 5-vector coset basis) lands 100% inside `T1 ∪ T2`.

  3. `HI19` Single-Pair Collapse, `HI19 ^ 8` Bit-14 Identity & Exact `Zcf` Law
     (`hi19_zero_leak_bitwise_collapse`, `hi19_zero_leak_single_pair_collapse`,
     `b31_zcf_step21_forces_e18_bit17_zero`, `b31_zcf_bit17_trap_refutes_zcf`,
     `b31_zcf_bit26_xA16_06_vs_0a`):
     Under `xE9[b] = 0 → E9L[b] = 1` and `A4[b] = A5[b]` on `{11..29} \ {14}`
     with `A4[14] ≠ A5[14]`, `Ch(E9, E8, E7)` and `Maj(A5, A4, a3)` become
     independent of `(E7, a3)` on all 18 bits `{11..29} \ {14}` while bit 14
     tracks `a3[14]`, collapsing `HI19 = (kp >>> 11) &&& 0x7FFFF` cleanly onto
     a single `HI19 ^ 8` pair per low-11 carry class (and at most 6 values
     globally). For `Zcf`, we prove the exact Step-21 Bit-17 law (`dE17 = 0x00fac803`
     forces `E18[17] = 0 ∧ E19L[17] = 1` for BOTH dual-ZC `E20` branches), deriving
     the exact necessary unlock condition `offA[16] = 1 ∨ A17[17] = offA[17]`
     and clarifying the exact bit-26 difference between `xA16 = 0x06020000` and
     `xA16 = 0x0a020000`.

  4. `b = 31 v6` 4-Plane Zero-Borrow Super-Sharing & 25-Bit Bit-30 Twin
     `S15`-Sharing Soundness (`b31_v6_4plane_lo5_invariant`,
     `b31_v6_4plane_f9_ok_sound`, `b31_v6_twin_y25_invariant`,
     `b31_v6_bit30_twin_s15_sound`):
     Universal proof over `BitVec 32` and `BitVec 11` that:
     - `S0`, `S1`, and low-5 residues are invariant across all 4 plane masks;
     - Every `B` in the 8-bit `pB_b31(PAR)` subspace (`FIXED_ZERO_B = {10,13,19,24,28}`,
       `B[2]^B[30]=PAR`, `B[3]^B[20]=1`, `B[11]=B[0]`) satisfies
       `f9_ok_b31((pat_wire_b31 idx11 ^^^ pm) - B) = true` for ALL `idx11 : BitVec 11`
       and BOTH planes of `PAR` (`0, 0x80000000` vs `0x40000000, 0xC0000000`);
     - `f0` and its Bit-30 Twin `f0 ^^^ 0x40000000` (and all 4 top-2-bit completions)
       share the identical 25-bit `Y25` input, and the 1-line `handle_true_claw`
       recovery (`df32 &&& 0x3fffffff == 0`, `fib = f0_30 - df32`) is BOTH
       sound (0 false positives) and complete (0 false negatives).

  5. `CORE_351 (b = 30)` Naive `A[4..6]` Double-Singularity Obstruction &
     Bit-30 vs Bit-31 Structural Asymmetry
     (`fips_a4_a7_zero_dof_rigidity`,
     `core351_b30_naive_double_singularity_obstruction`,
     `core351_e8_gauge_shift_obstruction`,
     `b30_vs_b31_bit30_carry_asymmetry`, `b30_e6_bit30_locks_fib_bit30`):
     Formalizes exact unmodified FIPS-180-4 backward rigidity (`A[4..7]` has 0 DOF
     for fixed `(A[8..11], E[8..11])`), proving that naive `A[4..6]` Double-Singularity
     breaks forward state propagation on `CORE_351 W00`, that the unique `E[8]`
     gauge shift breaks both `dS1(E8)` and `ds0(W12)`, and proving the exact
     bit-30 carry-leakage / sign-asymmetry / `E6[30]`-locking mechanism that
     prevents Bit-30 Twin `S15`-sharing on `b = 30` (`K* = 3`, `86.13g` cap).
-/

namespace Wild19_B31_Gold

-- ============================================================================
-- SECTION 0: SHA-256 Primitives & Pure-Kernel BitVec Arithmetic Library
-- ============================================================================

def S0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def s0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def Ch (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ (~~~e &&& g)

def Maj (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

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

private theorem bv_two_mul {w : Nat} (x : BitVec w) : 2#w * x = x + x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h2 : 2 % 2 ^ w * x.toNat % 2 ^ w = (2 * x.toNat) % 2 ^ w := by
    rw [Nat.mod_mul_mod]
  rw [h2, Nat.two_mul]

/-- Universal algebraic XOR-to-subtraction identity over `BitVec w`:
    `(x ^^^ m) - x = m - 2 * (x &&& m)`. -/
theorem bv_xor_sub_eq_mask_sub_two_and {w : Nat} (x m : BitVec w) :
    (x ^^^ m) - x = m - 2#w * (x &&& m) := by
  let a := x &&& ~~~m
  let b := x &&& m
  let c := m &&& ~~~x
  have hab_disj : a &&& b = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [a, b, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hac_disj : a &&& c = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [a, c, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hbc_disj : b &&& c = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [b, c, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hx : a ^^^ b = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [a, b, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hxm : a ^^^ c = x ^^^ m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [a, c, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hm : b ^^^ c = m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [b, c, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hx_add : x = a + b := by rw [← hx, bitvec_add_xor_disjoint a b hab_disj]
  have hxm_add : x ^^^ m = a + c := by rw [← hxm, bitvec_add_xor_disjoint a c hac_disj]
  have hm_add : m = b + c := by rw [← hm, bitvec_add_xor_disjoint b c hbc_disj]
  change (x ^^^ m) - x = m - 2#w * b
  rw [bv_two_mul b, hxm_add, hx_add, hm_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  have hr1 : a + c + (-a + -b) = c + -b + (a + -a) := by ac_rfl
  have hr2 : b + c + (-b + -b) = c + -b + (b + -b) := by ac_rfl
  rw [hr1, hr2, bv_add_neg_self, bv_add_neg_self]

private theorem bv_xor_eq_iff {w : Nat} (a b c : BitVec w) :
    a ^^^ b = c ↔ a = b ^^^ c := by
  constructor <;> intro h
  · calc a = (a ^^^ b) ^^^ b := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
         _ = c ^^^ b := by rw [h]
         _ = b ^^^ c := BitVec.xor_comm c b
  · rw [h, BitVec.xor_comm b c, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv_and_xor_distrib_right {w : Nat} (a b c : BitVec w) :
    (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem bv32_rotr_getLsbD (x : BitVec 32) (r i : Nat) (hr : r < 32) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  have hrm : r % 32 = r := Nat.mod_eq_of_lt hr
  rw [hrm, decide_eq_true hi, Bool.true_and]
  by_cases hlt : i < 32 - r
  · simp only [hlt, ↓reduceIte]
    have hm : (i + r) % 32 = r + i := by omega
    rw [hm]
  · simp only [hlt, ↓reduceIte]
    have hm : (i + r) % 32 = i - (32 - r) := by omega
    rw [hm]

private theorem bv32_getLsbD_false_div_mod (x : BitVec 32) (k : Nat) (h : x.getLsbD k = false) :
    (x.toNat / 2 ^ k) % 2 = 0 := by
  have ht : x.toNat.testBit k = false := h
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at ht
  omega

private theorem bv32_rotr_xor (x y : BitVec 32) (k : Nat) :
    (x ^^^ y).rotateRight k = x.rotateRight k ^^^ y.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv32_ushr_xor (x y : BitVec 32) (k : Nat) :
    (x ^^^ y) >>> k = (x >>> k) ^^^ (y >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

theorem S0_xor (x y : BitVec 32) : S0 (x ^^^ y) = S0 x ^^^ S0 y := by
  unfold S0
  rw [bv32_rotr_xor, bv32_rotr_xor, bv32_rotr_xor]
  ac_rfl

theorem S1_xor (x y : BitVec 32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  unfold S1
  rw [bv32_rotr_xor, bv32_rotr_xor, bv32_rotr_xor]
  ac_rfl

theorem s0_xor (x y : BitVec 32) : s0 (x ^^^ y) = s0 x ^^^ s0 y := by
  unfold s0
  rw [bv32_rotr_xor, bv32_rotr_xor, bv32_ushr_xor]
  ac_rfl

private theorem bv32_getLsbD_0_iff (x : BitVec 32) :
    x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

private theorem bv32_add_getLsbD_0 (x y : BitVec 32) :
    (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [bv32_getLsbD_0_iff, bv32_getLsbD_0_iff, bv32_getLsbD_0_iff, BitVec.toNat_add]
  have hmod : (x.toNat + y.toNat) % 2 ^ 32 % 2 = (x.toNat + y.toNat) % 2 := by
    have : 2 ^ 32 = 2 * 2 ^ 31 := by decide
    omega
  rw [hmod]
  have hx : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1 := by omega
  have hy : y.toNat % 2 = 0 ∨ y.toNat % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy] <;> omega

private theorem bv32_sub_getLsbD_0 (x y : BitVec 32) :
    (x - y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  have h : x = y + (x - y) := bv_sub_eq_of_add y x (x - y) rfl
  have h0 := congrArg (fun v => v.getLsbD 0) h
  rw [bv32_add_getLsbD_0] at h0
  cases hx : x.getLsbD 0 <;> cases hy : y.getLsbD 0 <;> cases hd : (x - y).getLsbD 0 <;>
    rw [hx, hy, hd] at h0 <;> first | rfl | exact Bool.noConfusion h0

private theorem bv32_mod_pow_iff (k : Nat) (_hk : k ≤ 32) (a b : BitVec 32) :
    a.toNat % 2 ^ k = b.toNat % 2 ^ k ↔ ∀ i, i < k → a.getLsbD i = b.getLsbD i := by
  constructor
  · intro h i hi
    have htb := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
    have hdec : decide (i < k) = true := decide_eq_true hi
    simpa [hdec, BitVec.getLsbD] using htb
  · intro hall
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · have hdec : decide (i < k) = true := decide_eq_true hi
      simpa [hdec, BitVec.getLsbD] using hall i hi
    · have hdec : decide (i < k) = false := decide_eq_false hi
      simp [hdec]

private theorem bv32_add_mod30_eq (a a' b b' : BitVec 32)
    (ha : a.toNat % 2 ^ 30 = a'.toNat % 2 ^ 30) (hb : b.toNat % 2 ^ 30 = b'.toNat % 2 ^ 30) :
    (a + b).toNat % 2 ^ 30 = (a' + b').toNat % 2 ^ 30 := by
  rw [BitVec.toNat_add, BitVec.toNat_add]; omega

private theorem bv32_sub_mod30_eq (a a' b b' : BitVec 32)
    (ha : a.toNat % 2 ^ 30 = a'.toNat % 2 ^ 30) (hb : b.toNat % 2 ^ 30 = b'.toNat % 2 ^ 30) :
    (a - b).toNat % 2 ^ 30 = (a' - b').toNat % 2 ^ 30 := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := b.isLt; have := b'.isLt; omega

private theorem bv32_and_7ffff_toNat (a : BitVec 32) :
    (a &&& 0x0007FFFF#32).toNat = a.toNat % 2 ^ 19 := by
  have hm : (0x0007FFFF#32).toNat = 2 ^ 19 - 1 := by decide
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_and_3ffff_toNat (a : BitVec 32) :
    (a &&& 0x0003FFFF#32).toNat = a.toNat % 2 ^ 18 := by
  have hm : (0x0003FFFF#32).toNat = 2 ^ 18 - 1 := by decide
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_mod19_2mul (A B z z' : BitVec 32)
    (hz : z &&& 0x0003FFFF#32 = z') :
    ((A + (B - 2#32 * z)) &&& 0x0007FFFF#32) = ((A + (B - 2#32 * z')) &&& 0x0007FFFF#32) := by
  have hzn := congrArg BitVec.toNat hz
  rw [bv32_and_3ffff_toNat] at hzn
  have hmul : (2#32 * z).toNat % 2 ^ 19 = (2#32 * z').toNat % 2 ^ 19 := by
    rw [BitVec.toNat_mul, BitVec.toNat_mul]
    have h2n : (2#32).toNat = 2 := by decide
    rw [h2n]; omega
  have hsub : (B - 2#32 * z).toNat % 2 ^ 19 = (B - 2#32 * z').toNat % 2 ^ 19 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    have := (2#32 * z).isLt; have := (2#32 * z').isLt; omega
  apply BitVec.eq_of_toNat_eq
  rw [bv32_and_7ffff_toNat, bv32_and_7ffff_toNat, BitVec.toNat_add, BitVec.toNat_add]
  omega

private theorem bv32_drop_mod19_term (x d y : BitVec 32)
    (hd : d.toNat % 2 ^ 19 = 0)
    (h : ((x + d + y) &&& 0x01FFFFFF#32) = 0#32) :
    ((x + y) &&& 0x0007FFFF#32) = 0#32 := by
  have hn := congrArg BitVec.toNat h
  have hm25 : (0x01FFFFFF#32).toNat = 2 ^ 25 - 1 := by decide
  rw [BitVec.toNat_and, hm25, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_add] at hn
  change ((x.toNat + d.toNat) % 2 ^ 32 + y.toNat) % 2 ^ 32 % 2 ^ 25 = 0 at hn
  apply BitVec.eq_of_toNat_eq
  rw [bv32_and_7ffff_toNat, BitVec.toNat_add]
  change (x.toNat + y.toNat) % 2 ^ 32 % 2 ^ 19 = 0
  omega

private theorem bv32_getLsbD_eq_testBit (x : BitVec 32) (i : Nat) :
    x.getLsbD i = x.toNat.testBit i := rfl

-- ============================================================================
-- FAMILY 1: Step-21 Odd-Parity Obstruction
--   (`step21_odd_parity_refutes_bit0_sealed`, `step21_refutes_surgery_0_to_18`)
-- ============================================================================

def D_E20_NEGZ : BitVec 32 := 0xf9fe0000#32   -- -0x06020000 mod 2^32
def D_E19_B31  : BitVec 32 := 0xfff00040#32   -- -2^20 + 2^6 mod 2^32

/-- **Theorem 1A (Exact Low-17 Zero-Mask for `dE20 = -0x06020000`):**
    Because `0xf9fe0000` has all low 17 bits `0..16` equal to 0, for EVERY
    `E20L : BitVec 32`, `xE20 = (E20L + 0xf9fe0000) ^^^ E20L` vanishes identically
    on bits `0..16` (in particular bits `0`, `6`, and `11` are ALWAYS inactive). -/
theorem e20_negZ_lo17_zero (E20L : BitVec 32) :
    ((E20L + D_E20_NEGZ) ^^^ E20L) &&& 0x0001ffff#32 = 0#32 := by
  have hmod : (E20L + D_E20_NEGZ).toNat % 2 ^ 17 = E20L.toNat % 2 ^ 17 := by
    rw [BitVec.toNat_add]
    have hD : D_E20_NEGZ.toNat = 4194172928 := by decide
    have h32 : (2 ^ 32 : Nat) = 2 ^ 17 * 2 ^ 15 := by decide
    have hD17 : D_E20_NEGZ.toNat % 2 ^ 17 = 0 := by decide
    omega
  have hbits := (bv32_mod_pow_iff 17 (by omega) _ _).mp hmod
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  by_cases h17 : i < 17
  · rw [hbits i h17]; simp
  · have hm : (0x0001ffff#32).getLsbD i = false := by
      have : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨
             i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hm]; simp

/-- **Theorem 1B (Exact Bit-25 Activation Criterion & 8-Bit Carry-Ripple Floor):**
    For `E20R = E20L + 0xf9fe0000#32` and `xE20 = E20R ^^^ E20L`:
    1. `xE20.getLsbD 25 = true ↔ (E20L &&& 0x01fe0000#32) ≠ 0#32`.
    2. If `xE20.getLsbD 25 = false`, then `xE20 &&& 0x01fe0000#32 = 0x01fe0000#32`
       (all 8 consecutive bits `17..24` are active, forcing `hw(xE20) ≥ 8`). -/
theorem e20_negZ_bit25_iff (E20L : BitVec 32) :
    let xE20 := (E20L + D_E20_NEGZ) ^^^ E20L
    (xE20.getLsbD 25 = true ↔ (E20L &&& 0x01fe0000#32) ≠ 0#32) ∧
    (xE20.getLsbD 25 = false → xE20 &&& 0x01fe0000#32 = 0x01fe0000#32) := by
  dsimp only
  -- Split E20L at bit 17 and bit 25:
  -- Let mid = (E20L.toNat / 2^17) % 2^8 (bits 17..24 of E20L).
  have hmid_zero : (E20L &&& 0x01fe0000#32) = 0#32 ↔ (E20L.toNat / 2 ^ 17) % 2 ^ 8 = 0 := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit]
      by_cases hk : k < 8
      · have hdec : decide (k < 8) = true := decide_eq_true hk
        rw [hdec, Bool.true_and]
        have hb := congrArg (fun v => v.getLsbD (k + 17)) h
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
        have hm : (0x01fe0000#32).getLsbD (k + 17) = true := by
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hm, Bool.and_true] at hb
        simpa [BitVec.getLsbD, Nat.add_comm] using hb
      · have hdec : decide (k < 8) = false := decide_eq_false hk
        simp [hdec]
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hrange : 17 ≤ i ∧ i < 25
      · have htb := congrArg (fun n => n.testBit (i - 17)) h
        rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit] at htb
        have hdec : decide (i - 17 < 8) = true := decide_eq_true (by omega)
        have hidx : i - 17 + 17 = i := by omega
        rw [hdec, Bool.true_and, hidx] at htb
        rw [bv32_getLsbD_eq_testBit, htb]; rfl
      · have hm : (0x01fe0000#32).getLsbD i = false := by
          have : i < 17 ∨ (25 ≤ i ∧ i < 32) := by omega
          rcases this with hlo | hhi
          · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                   i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                             rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · have : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hm]; simp
  -- Exact arithmetic at bit 25:
  -- D_E20_NEGZ = 0xf9fe0000 = 124 * 2^25 + 255 * 2^17 (bit 25 of D is 0, bits 17..24 of D are 255!)
  have hbit25 : ((E20L + D_E20_NEGZ) ^^^ E20L).getLsbD 25 =
                decide ((E20L.toNat / 2 ^ 17) % 2 ^ 8 ≠ 0) := by
    rw [BitVec.getLsbD_xor, bv32_getLsbD_eq_testBit, bv32_getLsbD_eq_testBit, BitVec.toNat_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hD : D_E20_NEGZ.toNat = 124 * 2 ^ 25 + 255 * 2 ^ 17 := by decide
    have hxlt := E20L.isLt
    by_cases hmz : (E20L.toNat / 2 ^ 17) % 2 ^ 8 = 0
    · have hsum_div : ((E20L.toNat + D_E20_NEGZ.toNat) % 2 ^ 32) / 2 ^ 25 % 2 = E20L.toNat / 2 ^ 25 % 2 := by
        omega
      rw [hsum_div, hmz]
      cases decide (E20L.toNat / 2 ^ 25 % 2 = 1) <;> rfl
    · have hsum_div : ((E20L.toNat + D_E20_NEGZ.toNat) % 2 ^ 32) / 2 ^ 25 % 2 = (E20L.toNat / 2 ^ 25 + 1) % 2 := by
        omega
      rw [hsum_div, decide_eq_true hmz]
      have hhi : E20L.toNat / 2 ^ 25 % 2 = 0 ∨ E20L.toNat / 2 ^ 25 % 2 = 1 := by omega
      rcases hhi with h0 | h1
      · have : (E20L.toNat / 2 ^ 25 + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (E20L.toNat / 2 ^ 25 + 1) % 2 = 0 := by omega
        simp [h1, this]
  constructor
  · rw [hbit25]
    constructor
    · intro h heq
      have h0 := hmid_zero.mp heq
      simp [h0] at h
    · intro hne
      have h0 : (E20L.toNat / 2 ^ 17) % 2 ^ 8 ≠ 0 := fun hz => hne (hmid_zero.mpr hz)
      exact decide_eq_true h0
  · intro hf
    rw [hbit25] at hf
    have hmz : (E20L.toNat / 2 ^ 17) % 2 ^ 8 = 0 := by
      by_cases hne : (E20L.toNat / 2 ^ 17) % 2 ^ 8 = 0
      · exact hne
      · rw [decide_eq_true hne] at hf; exact Bool.noConfusion hf
    have he0 : E20L &&& 0x01fe0000#32 = 0#32 := hmid_zero.mpr hmz
    -- Since mid = 0 and D_E20_NEGZ has bits 17..24 = 255 and bits 0..16 = 0,
    -- (E20L + D_E20_NEGZ) has bits 17..24 = 255 while E20L has bits 17..24 = 0!
    have hr_mid : ((E20L + D_E20_NEGZ).toNat / 2 ^ 17) % 2 ^ 8 = 255 := by
      rw [BitVec.toNat_add]
      have hD : D_E20_NEGZ.toNat = 124 * 2 ^ 25 + 255 * 2 ^ 17 := by decide
      have hxlt := E20L.isLt
      omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    by_cases hrange : 17 ≤ i ∧ i < 25
    · have hm : (0x01fe0000#32).getLsbD i = true := by
        have : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hl0 : E20L.getLsbD i = false := by
        have hb := congrArg (fun v => v.getLsbD i) he0
        simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm] using hb
      have hr1 : (E20L + D_E20_NEGZ).getLsbD i = true := by
        have htb := congrArg (fun n => n.testBit (i - 17)) hr_mid
        rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at htb
        have hdec : decide (i - 17 < 8) = true := decide_eq_true (by omega)
        have hidx : i - 17 + 17 = i := by omega
        have h255 : (255 : Nat).testBit (i - 17) = true := by
          have : i - 17 = 0 ∨ i - 17 = 1 ∨ i - 17 = 2 ∨ i - 17 = 3 ∨
                 i - 17 = 4 ∨ i - 17 = 5 ∨ i - 17 = 6 ∨ i - 17 = 7 := by omega
          rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
        rw [hdec, Bool.true_and, hidx, h255] at htb
        exact htb
      rw [hr1, hl0, hm]; rfl
    · have hm : (0x01fe0000#32).getLsbD i = false := by
        have : i < 17 ∨ (25 ≤ i ∧ i < 32) := by omega
        rcases this with hlo | hhi
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                 i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · have : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hm]; simp

/-- **Theorem 1C (All Dual-ZC and `<= 1`-Carry `E20` Masks Have `xE20[25] = 1`):**
    Every dual-ZC `xE20 ∈ {0x06020000, 0x0a020000}` and all 6 `<= 1`-carry
    `xE20 ∈ {0x06020000, 0x0a020000, 0x06060000, 0x0a060000, 0x0e020000, 0x1a020000}`
    (indeed, every `xE20` not saturating all 8 bits `0x01fe0000#32`) has `xE20[25] = 1`. -/
theorem e20_negZ_dual_zc_and_1carry_have_bit25 (E20L : BitVec 32)
    (hmask : let x := (E20L + D_E20_NEGZ) ^^^ E20L
             x = 0x06020000#32 ∨ x = 0x0a020000#32 ∨
             x = 0x06060000#32 ∨ x = 0x0a060000#32 ∨
             x = 0x0e020000#32 ∨ x = 0x1a020000#32) :
    ((E20L + D_E20_NEGZ) ^^^ E20L).getLsbD 25 = true := by
  dsimp only at hmask
  rcases hmask with h | h | h | h | h | h <;> rw [h] <;> decide

/-- **Theorem 1D (Step-21 Odd-Parity Theorem):**
    For `E20R = E20L + 0xf9fe0000#32` with `xE20[25] = true` (which holds whenever
    `E20L &&& 0x01fe0000#32 ≠ 0#32`, covering all dual-ZC and `<= 1`-carry patterns),
    `dE18 = 0`, and ANY bit-0-inactive `E19` pair `(E19R ^^^ E19L).getLsbD 0 = false`
    (in particular `dE19 = 0xfff00040#32` or any `+-2^20 +- 2^6`):
    1. `(S1 E20R - S1 E20L).getLsbD 0 = true`.
    2. `(Ch E20R E19R E18 - Ch E20L E19L E18).getLsbD 0 = false`.
    3. Step 21 (`(E17R - E17L) + (S1 E20R - S1 E20L) + (Ch E20R E19R E18 - Ch E20L E19L E18) = 0#32`)
       unconditionally forces `dE17` to be **odd** (`(E17R - E17L).getLsbD 0 = true` and
       `(E17R ^^^ E17L).getLsbD 0 = true`). -/
theorem step21_odd_parity_forces_de17_odd
    (E20L E19L E19R E18 E17L E17R : BitVec 32)
    (hb25 : ((E20L + D_E20_NEGZ) ^^^ E20L).getLsbD 25 = true)
    (he19_b0 : (E19R ^^^ E19L).getLsbD 0 = false)
    (hstep21 : (E17R - E17L) + (S1 (E20L + D_E20_NEGZ) - S1 E20L) +
               (Ch (E20L + D_E20_NEGZ) E19R E18 - Ch E20L E19L E18) = 0#32) :
    (S1 (E20L + D_E20_NEGZ) - S1 E20L).getLsbD 0 = true ∧
    (Ch (E20L + D_E20_NEGZ) E19R E18 - Ch E20L E19L E18).getLsbD 0 = false ∧
    (E17R - E17L).getLsbD 0 = true ∧
    (E17R ^^^ E17L).getLsbD 0 = true := by
  let E20R := E20L + D_E20_NEGZ
  let xE20 := E20R ^^^ E20L
  have hlo := e20_negZ_lo17_zero E20L
  have hx0 : xE20.getLsbD 0 = false := by
    have hb := congrArg (fun v => v.getLsbD 0) hlo
    simpa [xE20, E20R, BitVec.getLsbD_and, BitVec.getLsbD_zero] using hb
  have hx6 : xE20.getLsbD 6 = false := by
    have hb := congrArg (fun v => v.getLsbD 6) hlo
    simpa [xE20, E20R, BitVec.getLsbD_and, BitVec.getLsbD_zero] using hb
  have hx11 : xE20.getLsbD 11 = false := by
    have hb := congrArg (fun v => v.getLsbD 11) hlo
    simpa [xE20, E20R, BitVec.getLsbD_and, BitVec.getLsbD_zero] using hb
  have hs1_b0 : (S1 E20R - S1 E20L).getLsbD 0 = true := by
    rw [bv32_sub_getLsbD_0, ← BitVec.getLsbD_xor, ← S1_xor]
    unfold S1
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rotr_getLsbD _ 6 0 (by omega) (by omega),
        bv32_rotr_getLsbD _ 11 0 (by omega) (by omega),
        bv32_rotr_getLsbD _ 25 0 (by omega) (by omega)]
    change xE20.getLsbD 6 ^^ xE20.getLsbD 11 ^^ xE20.getLsbD 25 = true
    rw [hx6, hx11, hb25]; rfl
  have hch_b0 : (Ch E20R E19R E18 - Ch E20L E19L E18).getLsbD 0 = false := by
    rw [bv32_sub_getLsbD_0]
    simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               show (0 : Nat) < 32 by omega, decide_true, Bool.true_and]
    simp only [xE20, BitVec.getLsbD_xor] at hx0
    simp only [BitVec.getLsbD_xor] at he19_b0
    cases h20r : E20R.getLsbD 0 <;> cases h20l : E20L.getLsbD 0 <;>
      cases h19r : E19R.getLsbD 0 <;> cases h19l : E19L.getLsbD 0 <;>
      cases h18 : E18.getLsbD 0 <;> simp_all
  have hsum0 := congrArg (fun v => v.getLsbD 0) hstep21
  rw [bv32_add_getLsbD_0, bv32_add_getLsbD_0, hs1_b0, hch_b0, BitVec.getLsbD_zero] at hsum0
  have hd17_0 : (E17R - E17L).getLsbD 0 = true := by
    cases hd : (E17R - E17L).getLsbD 0 <;> simp_all
  have hx17_0 : (E17R ^^^ E17L).getLsbD 0 = true := by
    rw [BitVec.getLsbD_xor, ← bv32_sub_getLsbD_0]
    exact hd17_0
  exact ⟨hs1_b0, hch_b0, hd17_0, hx17_0⟩

/-- Helper: any `dE19 ∈ {+-2^20 +- 2^6}` (in particular `0xfff00040#32`) has bit 0 inactive. -/
theorem e19_pm20_pm6_bit0_inactive (E19L E19R : BitVec 32)
    (hd19 : E19R - E19L = 0xfff00040#32 ∨ E19R - E19L = 0x00100040#32 ∨
            E19R - E19L = 0x000fffc0#32 ∨ E19R - E19L = 0xffeffec0#32 ∨
            E19R - E19L = 0xffefffc0#32) :
    (E19R ^^^ E19L).getLsbD 0 = false := by
  rw [BitVec.getLsbD_xor, ← bv32_sub_getLsbD_0]
  rcases hd19 with h | h | h | h | h <;> rw [h] <;> decide

/-- **MAIN THEOREM 1 (`step21_odd_parity_refutes_bit0_sealed`):**
    EVERY bit-0-sealed `xE17` mask (`(E17R ^^^ E17L) &&& 1#32 = 0#32`) is UNSAT
    at Step 21 for `dE20 = -0x06020000` (`0xf9fe0000#32`) whenever `xE20[25] = 1`
    (equivalently `E20L &&& 0x01fe0000#32 ≠ 0#32`, covering BOTH dual-ZC and ALL
    `<= 1`-carry `E20` patterns), `dE18 = 0`, and any bit-0-inactive `dE19`
    (such as `dE19 = 0xfff00040#32` or any `+-2^20 +- 2^6`). -/
theorem step21_odd_parity_refutes_bit0_sealed
    (E20L E19L E19R E18 E17L E17R : BitVec 32)
    (hb25 : ((E20L + D_E20_NEGZ) ^^^ E20L).getLsbD 25 = true)
    (he19_b0 : (E19R ^^^ E19L).getLsbD 0 = false)
    (hsealed : (E17R ^^^ E17L) &&& 1#32 = 0#32) :
    (E17R - E17L) + (S1 (E20L + D_E20_NEGZ) - S1 E20L) +
    (Ch (E20L + D_E20_NEGZ) E19R E18 - Ch E20L E19L E18) ≠ 0#32 := by
  intro hstep21
  have ⟨_, _, _, hx17_0⟩ := step21_odd_parity_forces_de17_odd E20L E19L E19R E18 E17L E17R hb25 he19_b0 hstep21
  have hb := congrArg (fun v => v.getLsbD 0) hsealed
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, BitVec.getLsbD_zero,
             decide_true, Bool.and_true] at hb
  rw [hx17_0] at hb
  exact Bool.noConfusion hb

/-- **Corollary 1 (`step21_refutes_surgery_0_to_18`):**
    `Surgery 0->18` (`xE17 = 0x010c4840#32`) is unconditionally UNSAT at Step 21
    for `dE20 = 0xf9fe0000#32` (all dual-ZC and `<= 1`-carry `E20`, and all `E20L`
    with `E20L &&& 0x01fe0000#32 ≠ 0#32`) and `dE19 = 0xfff00040#32`. -/
theorem step21_refutes_surgery_0_to_18
    (E20L E19L E19R E18 E17L E17R : BitVec 32)
    (hmid : E20L &&& 0x01fe0000#32 ≠ 0#32)
    (hd19 : E19R - E19L = D_E19_B31)
    (hsurg : E17R ^^^ E17L = 0x010c4840#32) :
    (E17R - E17L) + (S1 (E20L + D_E20_NEGZ) - S1 E20L) +
    (Ch (E20L + D_E20_NEGZ) E19R E18 - Ch E20L E19L E18) ≠ 0#32 := by
  have hb25 : ((E20L + D_E20_NEGZ) ^^^ E20L).getLsbD 25 = true :=
    (e20_negZ_bit25_iff E20L).1.mpr hmid
  have he19 : (E19R ^^^ E19L).getLsbD 0 = false :=
    e19_pm20_pm6_bit0_inactive E19L E19R (Or.inl hd19)
  have hsealed : (E17R ^^^ E17L) &&& 1#32 = 0#32 := by rw [hsurg]; decide
  exact step21_odd_parity_refutes_bit0_sealed E20L E19L E19R E18 E17L E17R hb25 he19 hsealed

-- ============================================================================
-- FAMILY 2: Exact 12-Equation `W_L[11] ∈ (T1 ∪ T2)` Characterization
--   (`w11_t12_exact_12eq_iff`, `w11_t1_vs_t2_exact_iff`,
--    `w11_t12_affine_subspace_sound`)
-- ============================================================================

def B31_DW11_MASK : BitVec 32 := 0x14044AA8#32  -- bits {3,5,7,9,11,14,18,26,28}
def B31_S0_DW11   : BitVec 32 := 0x400284C1#32  -- s0(0x14044AA8) = bits {0,6,7,10,15,17,30}
def B31_W11_FREE  : BitVec 32 := 0xE8A99155#32  -- 15 free bits

def isB31W11T1 (d : BitVec 32) : Bool :=
  d == 0xC0017CBF#32 || d == 0xBFFE7CBF#32 || d == 0xBFFE7CC1#32 || d == 0x40017CBF#32 ||
  d == 0xC0017CC1#32 || d == 0x40017CC1#32 || d == 0x3FFE7CBF#32 || d == 0x3FFE7CC1#32

def isB31W11T2 (d : BitVec 32) : Bool :=
  d == 0xC001833F#32 || d == 0xBFFE833F#32 || d == 0x4001833F#32 || d == 0xBFFE8341#32 ||
  d == 0xC0018341#32 || d == 0x3FFE8341#32 || d == 0x3FFE833F#32 || d == 0x40018341#32

def isB31W11T12 (d : BitVec 32) : Bool :=
  isB31W11T1 d || isB31W11T2 d

/-- The 12 linear GF(2) equations for `W_L[11] ∈ (T1 ∪ T2)` at signed span `v11`:
    9 bit-pinning equations `w &&& 0x14044AA8 = v11` + 3 `s0(w)` parity equations
    `y[6] = y[7]`, `y[6] ≠ y[10]`, `y[15] ≠ y[17]`. -/
def w11T12Eq12 (v11 w : BitVec 32) : Prop :=
  let y := s0 w
  w &&& B31_DW11_MASK = v11 ∧
  y.getLsbD 6 = y.getLsbD 7 ∧
  y.getLsbD 6 ≠ y.getLsbD 10 ∧
  y.getLsbD 15 ≠ y.getLsbD 17

/-- **Theorem 2A (Exact 9-Bit Zero-Carry Biconditional Across All 512 `dW[11]`):**
    For EVERY submask `v11 ⊆ 0x14044AA8#32` (all 512 signed spans `dw11 = 0x14044AA8 - 2 * v11`)
    and EVERY `w : BitVec 32`:
      `(w + dw11) ^^^ w = 0x14044AA8#32 ↔ w &&& 0x14044AA8#32 = v11`. -/
theorem w11_zc_xor_iff (v11 w : BitVec 32)
    (hv : v11 &&& ~~~B31_DW11_MASK = 0#32) :
    let dw11 := B31_DW11_MASK - 2#32 * v11
    (w + dw11) ^^^ w = B31_DW11_MASK ↔ w &&& B31_DW11_MASK = v11 := by
  dsimp only
  have hsub := bv_xor_sub_eq_mask_sub_two_and w B31_DW11_MASK
  constructor
  · intro hxor
    have hadd : w + (B31_DW11_MASK - 2#32 * v11) = w ^^^ B31_DW11_MASK :=
      (bv_xor_eq_iff _ _ _).mp hxor
    have hd : B31_DW11_MASK - 2#32 * v11 = B31_DW11_MASK - 2#32 * (w &&& B31_DW11_MASK) := by
      rw [← hsub, ← hadd]
      simp only [BitVec.sub_eq_add_neg]
      have hr : w + (B31_DW11_MASK + -(2#32 * v11)) + -w =
                B31_DW11_MASK + -(2#32 * v11) + (w + -w) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    have h2eq : 2#32 * v11 = 2#32 * (w &&& B31_DW11_MASK) := by
      have hneg := congrArg (fun t => B31_DW11_MASK - t) hd
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg] at hneg
      have hr1 : B31_DW11_MASK + (-B31_DW11_MASK + 2#32 * v11) =
                 (B31_DW11_MASK + -B31_DW11_MASK) + 2#32 * v11 := by ac_rfl
      have hr2 : B31_DW11_MASK + (-B31_DW11_MASK + 2#32 * (w &&& B31_DW11_MASK)) =
                 (B31_DW11_MASK + -B31_DW11_MASK) + 2#32 * (w &&& B31_DW11_MASK) := by ac_rfl
      rw [hr1, hr2, bv_add_neg_self, BitVec.zero_add, BitVec.zero_add] at hneg
      exact hneg
    -- Both v11 and (w &&& B31_DW11_MASK) have MSB (bit 31) = false, so < 2^31!
    have hv_lt : v11.toNat < 2 ^ 31 := by
      have hb31 : v11.getLsbD 31 = false := by
        have h31 := congrArg (fun t => t.getLsbD 31) hv
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
                   show (31 : Nat) < 32 by omega, decide_true, Bool.true_and] at h31
        have hm31 : B31_DW11_MASK.getLsbD 31 = false := by decide
        rw [hm31] at h31; simpa using h31
      have hlt := v11.isLt
      have hdiv := bv32_getLsbD_false_div_mod v11 31 hb31
      omega
    have hw_lt : (w &&& B31_DW11_MASK).toNat < 2 ^ 31 := by
      have hb31 : (w &&& B31_DW11_MASK).getLsbD 31 = false := by
        rw [BitVec.getLsbD_and]
        have hm31 : B31_DW11_MASK.getLsbD 31 = false := by decide
        rw [hm31, Bool.and_false]
      have hlt := (w &&& B31_DW11_MASK).isLt
      have hdiv := bv32_getLsbD_false_div_mod (w &&& B31_DW11_MASK) 31 hb31
      omega
    have hnat := congrArg BitVec.toNat h2eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul] at hnat
    have h2 : (2#32).toNat = 2 := by decide
    rw [h2] at hnat
    apply BitVec.eq_of_toNat_eq
    omega
  · intro hand
    rw [hand] at hsub
    have hadd : w + (B31_DW11_MASK - 2#32 * v11) = w ^^^ B31_DW11_MASK := by
      rw [← hsub, BitVec.sub_eq_add_neg]
      have hr : w + ((w ^^^ B31_DW11_MASK) + -w) = (w ^^^ B31_DW11_MASK) + (w + -w) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    exact (bv_xor_eq_iff _ _ _).mpr hadd

private def pack7 (b0 b6 b7 b10 b15 b17 b30 : Bool) : BitVec 32 :=
  (if b0  then 1#32 <<< 0  else 0#32) |||
  (if b6  then 1#32 <<< 6  else 0#32) |||
  (if b7  then 1#32 <<< 7  else 0#32) |||
  (if b10 then 1#32 <<< 10 else 0#32) |||
  (if b15 then 1#32 <<< 15 else 0#32) |||
  (if b17 then 1#32 <<< 17 else 0#32) |||
  (if b30 then 1#32 <<< 30 else 0#32)

private theorem y_and_s0dw11_eq_pack7 (y : BitVec 32) :
    y &&& B31_S0_DW11 =
      pack7 (y.getLsbD 0) (y.getLsbD 6) (y.getLsbD 7) (y.getLsbD 10)
            (y.getLsbD 15) (y.getLsbD 17) (y.getLsbD 30) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold pack7
  have hbit : ∀ (c : Bool) (k : Nat),
      (if c then 1#32 <<< k else 0#32).getLsbD i = (c && decide (i = k)) := by
    intro c k; cases c
    · simp
    · simp [bv32_one_shl_getLsbD k i hi]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, hbit]
  have hcases :
      i = 0 ∨ i = 6 ∨ i = 7 ∨ i = 10 ∨ i = 15 ∨ i = 17 ∨ i = 30 ∨
      (i ≠ 0 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 10 ∧ i ≠ 15 ∧ i ≠ 17 ∧ i ≠ 30) := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h0, h6, h7, h10, h15, h17, h30⟩
  · have hm : B31_S0_DW11.getLsbD 0  = true := by decide
    rw [hm]; simp
  · have hm : B31_S0_DW11.getLsbD 6  = true := by decide
    rw [hm]; simp
  · have hm : B31_S0_DW11.getLsbD 7  = true := by decide
    rw [hm]; simp
  · have hm : B31_S0_DW11.getLsbD 10 = true := by decide
    rw [hm]; simp
  · have hm : B31_S0_DW11.getLsbD 15 = true := by decide
    rw [hm]; simp
  · have hm : B31_S0_DW11.getLsbD 17 = true := by decide
    rw [hm]; simp
  · have hm : B31_S0_DW11.getLsbD 30 = true := by decide
    rw [hm]; simp
  · have hm : B31_S0_DW11.getLsbD i = false := by
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 9 ∨
             i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 18 ∨ i = 19 ∨
             i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨
             i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl <;> decide
    simp [hm, h0, h6, h7, h10, h15, h17, h30]

private theorem pack7_t12_iff_bool :
    ∀ b0 b6 b7 b10 b15 b17 b30 : Bool,
      isB31W11T12 (B31_S0_DW11 - 2#32 * pack7 b0 b6 b7 b10 b15 b17 b30) =
        ((b6 == b7) && (b6 != b10) && (b15 != b17)) := by
  decide

private theorem pack7_t1_t2_split :
    ∀ b0 b6 b7 b10 b15 b17 b30 : Bool,
      ((b6 == b7) && (b6 != b10) && (b15 != b17)) = true →
      (isB31W11T1 (B31_S0_DW11 - 2#32 * pack7 b0 b6 b7 b10 b15 b17 b30) = !b6 ∧
       isB31W11T2 (B31_S0_DW11 - 2#32 * pack7 b0 b6 b7 b10 b15 b17 b30) = b6) := by
  decide

/-- **MAIN THEOREM 2 (`w11_t12_exact_12eq_iff`):**
    Exact biconditional across ALL 512 signed `dW[11]` spans (`v11 ⊆ 0x14044AA8#32`,
    `dw11 = 0x14044AA8#32 - 2#32 * v11`) and ALL `w : BitVec 32`:
    zero-carry `W_L[11] ∈ (T1 ∪ T2)` holds IF AND ONLY IF our 12 linear GF(2)
    equations `w11T12Eq12 v11 w` hold. -/
theorem w11_t12_exact_12eq_iff (v11 w : BitVec 32)
    (hv : v11 &&& ~~~B31_DW11_MASK = 0#32) :
    let dw11 := B31_DW11_MASK - 2#32 * v11
    ((w + dw11) ^^^ w = B31_DW11_MASK ∧ isB31W11T12 (s0 (w + dw11) - s0 w) = true) ↔
      w11T12Eq12 v11 w := by
  dsimp only
  have hs0m : s0 B31_DW11_MASK = B31_S0_DW11 := by decide
  have hzc := w11_zc_xor_iff v11 w hv
  have hrew : ∀ (h : (w + (B31_DW11_MASK - 2#32 * v11)) ^^^ w = B31_DW11_MASK),
      s0 (w + (B31_DW11_MASK - 2#32 * v11)) - s0 w =
        B31_S0_DW11 - 2#32 * pack7 ((s0 w).getLsbD 0) ((s0 w).getLsbD 6) ((s0 w).getLsbD 7)
          ((s0 w).getLsbD 10) ((s0 w).getLsbD 15) ((s0 w).getLsbD 17) ((s0 w).getLsbD 30) := by
    intro h
    have hadd : w + (B31_DW11_MASK - 2#32 * v11) = w ^^^ B31_DW11_MASK :=
      (bv_xor_eq_iff _ _ _).mp h
    rw [hadd, s0_xor, hs0m, bv_xor_sub_eq_mask_sub_two_and, y_and_s0dw11_eq_pack7]
  constructor
  · rintro ⟨hxor, ht12⟩
    have hand := hzc.mp hxor
    rw [hrew hxor, pack7_t12_iff_bool] at ht12
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht12
    exact ⟨hand, ht12.1.1, ht12.1.2, ht12.2⟩
  · rintro ⟨hand, h67, h610, h1517⟩
    have hxor := hzc.mpr hand
    refine ⟨hxor, ?_⟩
    rw [hrew hxor, pack7_t12_iff_bool]
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    exact ⟨⟨h67, h610⟩, h1517⟩

/-- **Theorem 2B (Exact `T1` vs `T2` Tier Split):**
    Under the 12 linear equations `w11T12Eq12 v11 w`, `W_L[11]` lands in `T1`
    iff `(s0 w).getLsbD 6 = false` and in `T2` iff `(s0 w).getLsbD 6 = true`. -/
theorem w11_t1_vs_t2_exact_iff (v11 w : BitVec 32)
    (hv : v11 &&& ~~~B31_DW11_MASK = 0#32)
    (heq : w11T12Eq12 v11 w) :
    let dw11 := B31_DW11_MASK - 2#32 * v11
    (isB31W11T1 (s0 (w + dw11) - s0 w) = true ↔ (s0 w).getLsbD 6 = false) ∧
    (isB31W11T2 (s0 (w + dw11) - s0 w) = true ↔ (s0 w).getLsbD 6 = true) := by
  dsimp only
  have hs0m : s0 B31_DW11_MASK = B31_S0_DW11 := by decide
  have hxor := (w11_zc_xor_iff v11 w hv).mpr heq.1
  have hadd : w + (B31_DW11_MASK - 2#32 * v11) = w ^^^ B31_DW11_MASK :=
    (bv_xor_eq_iff _ _ _).mp hxor
  rw [hadd, s0_xor, hs0m, bv_xor_sub_eq_mask_sub_two_and, y_and_s0dw11_eq_pack7]
  have hcond :
      (((s0 w).getLsbD 6 == (s0 w).getLsbD 7) &&
       ((s0 w).getLsbD 6 != (s0 w).getLsbD 10) &&
       ((s0 w).getLsbD 15 != (s0 w).getLsbD 17)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    exact ⟨⟨heq.2.1, heq.2.2.1⟩, heq.2.2.2⟩
  have ⟨ht1, ht2⟩ := pack7_t1_t2_split
    ((s0 w).getLsbD 0) ((s0 w).getLsbD 6) ((s0 w).getLsbD 7) ((s0 w).getLsbD 10)
    ((s0 w).getLsbD 15) ((s0 w).getLsbD 17) ((s0 w).getLsbD 30) hcond
  rw [ht1, ht2]
  cases (s0 w).getLsbD 6 <;> simp

/-- Exact constructive affine base word from `derive_b31_w11_subspace` in `pack_b31_v6.py`. -/
def deriveW11Base (v11 : BitVec 32) : BitVec 32 :=
  let y := s0 v11
  let w1 := if y.getLsbD 6 != y.getLsbD 7  then v11 ^^^ (1#32 <<< 10) else v11
  let w2 := if y.getLsbD 6 == y.getLsbD 10 then w1  ^^^ (1#32 <<< 17) else w1
  let w3 := if y.getLsbD 15 == y.getLsbD 17 then w2 ^^^ (1#32 <<< 1)  else w2
  w3

/-- Exact 5-vector coset generator (`B31_W11_COSET_BASIS` from `pack_b31_v6.py`). -/
def w11CosetVec (c0 c1 c2 c3 c4 : Bool) : BitVec 32 :=
  (if c0 then 0x02000400#32 else 0#32) ^^^
  (if c1 then 0x01022002#32 else 0#32) ^^^
  (if c2 then 0x00400002#32 else 0#32) ^^^
  (if c3 then 0x00100002#32 else 0#32) ^^^
  (if c4 then 0x00002400#32 else 0#32)

private theorem s0_free_kernel (f : BitVec 32) (hf : f &&& ~~~B31_W11_FREE = 0#32) :
    f &&& B31_DW11_MASK = 0#32 ∧
    (s0 f).getLsbD 6 = (s0 f).getLsbD 7 ∧
    (s0 f).getLsbD 6 = (s0 f).getLsbD 10 ∧
    (s0 f).getLsbD 15 = (s0 f).getLsbD 17 := by
  have hbit_zero : ∀ i, i < 32 → B31_W11_FREE.getLsbD i = false → f.getLsbD i = false := by
    intro i hi hfree
    have hb := congrArg (fun v => v.getLsbD i) hf
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, hfree, Bool.not_false, Bool.and_true] at hb
    exact hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hfree : B31_W11_FREE.getLsbD i = false
    · rw [hbit_zero i hi hfree]; rfl
    · have hm : B31_DW11_MASK.getLsbD i = false := by
        have hdisj : B31_W11_FREE &&& B31_DW11_MASK = 0#32 := by decide
        have hb := congrArg (fun v => v.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
        cases hfi : B31_W11_FREE.getLsbD i <;> simp_all
      rw [hm]; simp
  · -- s0(f)[6] = f[13] ^ f[24] ^ f[9]; s0(f)[7] = f[14] ^ f[25] ^ f[10]
    unfold s0
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rotr_getLsbD _ 7 6 (by omega) (by omega), bv32_rotr_getLsbD _ 18 6 (by omega) (by omega),
        bv32_rotr_getLsbD _ 7 7 (by omega) (by omega), bv32_rotr_getLsbD _ 18 7 (by omega) (by omega),
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    have h9  := hbit_zero 9  (by omega) (by decide)
    have h10 := hbit_zero 10 (by omega) (by decide)
    have h13 := hbit_zero 13 (by omega) (by decide)
    have h14 := hbit_zero 14 (by omega) (by decide)
    have h24 := hbit_zero 24 (by omega) (by decide)
    have h25 := hbit_zero 25 (by omega) (by decide)
    change (f.getLsbD 13 ^^ f.getLsbD 24 ^^ f.getLsbD 9) = (f.getLsbD 14 ^^ f.getLsbD 25 ^^ f.getLsbD 10)
    rw [h9, h10, h13, h14, h24, h25]
  · -- s0(f)[10] = f[17] ^ f[28] ^ f[13]; all outside B31_W11_FREE!
    unfold s0
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rotr_getLsbD _ 7 6 (by omega) (by omega), bv32_rotr_getLsbD _ 18 6 (by omega) (by omega),
        bv32_rotr_getLsbD _ 7 10 (by omega) (by omega), bv32_rotr_getLsbD _ 18 10 (by omega) (by omega),
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    have h9  := hbit_zero 9  (by omega) (by decide)
    have h13 := hbit_zero 13 (by omega) (by decide)
    have h17 := hbit_zero 17 (by omega) (by decide)
    have h24 := hbit_zero 24 (by omega) (by decide)
    have h28 := hbit_zero 28 (by omega) (by decide)
    change (f.getLsbD 13 ^^ f.getLsbD 24 ^^ f.getLsbD 9) = (f.getLsbD 17 ^^ f.getLsbD 28 ^^ f.getLsbD 13)
    rw [h9, h13, h17, h24, h28]
  · -- s0(f)[15] = f[22] ^ f[1] ^ f[18]; s0(f)[17] = f[24] ^ f[3] ^ f[20]; all outside B31_W11_FREE!
    unfold s0
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rotr_getLsbD _ 7 15 (by omega) (by omega), bv32_rotr_getLsbD _ 18 15 (by omega) (by omega),
        bv32_rotr_getLsbD _ 7 17 (by omega) (by omega), bv32_rotr_getLsbD _ 18 17 (by omega) (by omega),
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    have h1  := hbit_zero 1  (by omega) (by decide)
    have h3  := hbit_zero 3  (by omega) (by decide)
    have h18 := hbit_zero 18 (by omega) (by decide)
    have h20 := hbit_zero 20 (by omega) (by decide)
    have h22 := hbit_zero 22 (by omega) (by decide)
    have h24 := hbit_zero 24 (by omega) (by decide)
    change (f.getLsbD 22 ^^ f.getLsbD 1 ^^ f.getLsbD 18) = (f.getLsbD 24 ^^ f.getLsbD 3 ^^ f.getLsbD 20)
    rw [h1, h3, h18, h20, h22, h24]

private theorem w11_coset_kernel (c0 c1 c2 c3 c4 : Bool) :
    let cv := w11CosetVec c0 c1 c2 c3 c4
    cv &&& B31_DW11_MASK = 0#32 ∧
    (s0 cv).getLsbD 6 = (s0 cv).getLsbD 7 ∧
    (s0 cv).getLsbD 6 = (s0 cv).getLsbD 10 ∧
    (s0 cv).getLsbD 15 = (s0 cv).getLsbD 17 := by
  revert c0 c1 c2 c3 c4
  decide

private theorem deriveW11Base_eq12 (v11 : BitVec 32)
    (hv : v11 &&& ~~~B31_DW11_MASK = 0#32) :
    w11T12Eq12 v11 (deriveW11Base v11) := by
  unfold deriveW11Base w11T12Eq12
  dsimp only
  let y := s0 v11
  let p1 := y.getLsbD 6 != y.getLsbD 7
  let p2 := y.getLsbD 6 == y.getLsbD 10
  let p3 := y.getLsbD 15 == y.getLsbD 17
  let corr : BitVec 32 :=
    (if p1 then 1#32 <<< 10 else 0#32) ^^^
    (if p2 then 1#32 <<< 17 else 0#32) ^^^
    (if p3 then 1#32 <<< 1  else 0#32)
  have hbase_eq :
      (if p3 then (if p2 then (if p1 then v11 ^^^ (1#32 <<< 10) else v11) ^^^ (1#32 <<< 17)
                         else (if p1 then v11 ^^^ (1#32 <<< 10) else v11)) ^^^ (1#32 <<< 1)
       else (if p2 then (if p1 then v11 ^^^ (1#32 <<< 10) else v11) ^^^ (1#32 <<< 17)
                   else (if p1 then v11 ^^^ (1#32 <<< 10) else v11))) = v11 ^^^ corr := by
    have hgen : ∀ a b c : Bool,
        (if c then (if b then (if a then v11 ^^^ (1#32 <<< 10) else v11) ^^^ (1#32 <<< 17)
                         else (if a then v11 ^^^ (1#32 <<< 10) else v11)) ^^^ (1#32 <<< 1)
         else (if b then (if a then v11 ^^^ (1#32 <<< 10) else v11) ^^^ (1#32 <<< 17)
                    else (if a then v11 ^^^ (1#32 <<< 10) else v11))) =
        v11 ^^^ ((if a then 1#32 <<< 10 else 0#32) ^^^
                 (if b then 1#32 <<< 17 else 0#32) ^^^
                 (if c then 1#32 <<< 1  else 0#32)) := by
      intro a b c; cases a <;> cases b <;> cases c <;> simp [BitVec.xor_assoc]
    exact hgen p1 p2 p3
  rw [hbase_eq]
  have hv_and : v11 &&& B31_DW11_MASK = v11 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun t => t.getLsbD i) hv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and] at hb
    simp only [BitVec.getLsbD_and]
    revert hb
    cases v11.getLsbD i <;> cases B31_DW11_MASK.getLsbD i <;> simp
  have hcorr_disj : corr &&& B31_DW11_MASK = 0#32 := by
    have : ∀ a b c : Bool,
        (((if a then 1#32 <<< 10 else 0#32) ^^^ (if b then 1#32 <<< 17 else 0#32) ^^^
          (if c then 1#32 <<< 1 else 0#32)) &&& B31_DW11_MASK) = 0#32 := by decide
    exact this p1 p2 p3
  have hcorr_s0 :
      ((s0 corr).getLsbD 6 ^^ (s0 corr).getLsbD 7) = p1 ∧
      ((s0 corr).getLsbD 6 ^^ (s0 corr).getLsbD 10) = p2 ∧
      ((s0 corr).getLsbD 15 ^^ (s0 corr).getLsbD 17) = p3 := by
    have : ∀ a b c : Bool,
        let u := (if a then 1#32 <<< 10 else 0#32) ^^^ (if b then 1#32 <<< 17 else 0#32) ^^^
                 (if c then 1#32 <<< 1 else 0#32)
        ((s0 u).getLsbD 6 ^^ (s0 u).getLsbD 7) = a ∧
        ((s0 u).getLsbD 6 ^^ (s0 u).getLsbD 10) = b ∧
        ((s0 u).getLsbD 15 ^^ (s0 u).getLsbD 17) = c := by decide
    exact this p1 p2 p3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bv_and_xor_distrib_right, hv_and, hcorr_disj, BitVec.xor_zero]
  · rw [s0_xor]
    simp only [BitVec.getLsbD_xor]
    have hc1 := hcorr_s0.1
    cases hy6 : y.getLsbD 6 <;> cases hy7 : y.getLsbD 7 <;>
      cases hc6 : (s0 corr).getLsbD 6 <;> cases hc7 : (s0 corr).getLsbD 7 <;>
      simp_all [p1, y]
  · rw [s0_xor]
    simp only [BitVec.getLsbD_xor]
    have hc2 := hcorr_s0.2.1
    cases hy6 : y.getLsbD 6 <;> cases hy10 : y.getLsbD 10 <;>
      cases hc6 : (s0 corr).getLsbD 6 <;> cases hc10 : (s0 corr).getLsbD 10 <;>
      simp_all [p2, y]
  · rw [s0_xor]
    simp only [BitVec.getLsbD_xor]
    have hc3 := hcorr_s0.2.2
    cases hy15 : y.getLsbD 15 <;> cases hy17 : y.getLsbD 17 <;>
      cases hc15 : (s0 corr).getLsbD 15 <;> cases hc17 : (s0 corr).getLsbD 17 <;>
      simp_all [p3, y]

/-- **Theorem 2C (20-Dimensional Constructive Affine Subspace Soundness):**
    For ALL 512 dynamic `dW[11]` (`v11 ⊆ 0x14044AA8#32`), ALL `2^15` free-bit
    assignments `f ⊆ B31_W11_FREE`, and ALL `2^5 = 32` coset choices
    `(c0, c1, c2, c3, c4)`, the word `w = deriveW11Base v11 ^^^ f ^^^ w11CosetVec ...`
    satisfies all 12 equations and lands in `T1 ∪ T2` with ZERO misses. -/
theorem w11_t12_affine_subspace_sound
    (v11 f : BitVec 32) (c0 c1 c2 c3 c4 : Bool)
    (hv : v11 &&& ~~~B31_DW11_MASK = 0#32)
    (hf : f &&& ~~~B31_W11_FREE = 0#32) :
    let dw11 := B31_DW11_MASK - 2#32 * v11
    let w := deriveW11Base v11 ^^^ f ^^^ w11CosetVec c0 c1 c2 c3 c4
    (w + dw11) ^^^ w = B31_DW11_MASK ∧ isB31W11T12 (s0 (w + dw11) - s0 w) = true := by
  dsimp only
  apply (w11_t12_exact_12eq_iff v11 _ hv).mpr
  have hb := deriveW11Base_eq12 v11 hv
  have hfk := s0_free_kernel f hf
  have hck := w11_coset_kernel c0 c1 c2 c3 c4
  unfold w11T12Eq12 at hb ⊢
  dsimp only at hb ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bv_and_xor_distrib_right, bv_and_xor_distrib_right,
        hb.1, hfk.1, hck.1, BitVec.xor_zero, BitVec.xor_zero]
  · rw [s0_xor, s0_xor]
    simp only [BitVec.getLsbD_xor, hb.2.1, hfk.2.1, hck.2.1]
  · rw [s0_xor, s0_xor]
    simp only [BitVec.getLsbD_xor, hfk.2.2.1, hck.2.2.1]
    have hneq := hb.2.2.1
    revert hneq
    cases (s0 (deriveW11Base v11)).getLsbD 6 <;> cases (s0 (deriveW11Base v11)).getLsbD 10 <;>
      cases (s0 f).getLsbD 10 <;> cases (s0 (w11CosetVec c0 c1 c2 c3 c4)).getLsbD 10 <;>
      simp
  · rw [s0_xor, s0_xor]
    simp only [BitVec.getLsbD_xor, hfk.2.2.2, hck.2.2.2]
    have hneq := hb.2.2.2
    revert hneq
    cases (s0 (deriveW11Base v11)).getLsbD 15 <;> cases (s0 (deriveW11Base v11)).getLsbD 17 <;>
      cases (s0 f).getLsbD 17 <;> cases (s0 (w11CosetVec c0 c1 c2 c3 c4)).getLsbD 17 <;>
      simp

-- ============================================================================
-- FAMILY 3: `HI19` Single-Pair Collapse, `HI19 ^ 8` Bit-14 Identity & Exact `Zcf` Law
--   (`hi19_zero_leak_bitwise_collapse`, `hi19_zero_leak_single_pair_collapse`,
--    `b31_zcf_step21_forces_e18_bit17_zero`, `b31_zcf_bit17_trap_refutes_zcf`,
--    `b31_zcf_bit26_xA16_06_vs_0a`)
-- ============================================================================

def K10_SHA256 : BitVec 32 := 0x243185BE#32

def calcA3 (e7b e7 : BitVec 32) : BitVec 32 := e7 - e7b
def calcC6 (c6b A5 A4 e7b e7 : BitVec 32) : BitVec 32 := c6b - Maj A5 A4 (calcA3 e7b e7)
def calcKp (E10 A6 c6b E9L E8 A5 A4 e7b e7 : BitVec 32) : BitVec 32 :=
  E10 - A6 - calcC6 c6b A5 A4 e7b e7 - S1 E9L - Ch E9L E8 e7 - K10_SHA256
def calcHI19 (kp : BitVec 32) : BitVec 32 := (kp >>> 11) &&& 0x0007FFFF#32

/-- Exact algebraic simplification of `calcKp` separating the `e7`-independent base `K0`. -/
theorem calcKp_eq_base_add_maj_sub_ch (E10 A6 c6b E9L E8 A5 A4 e7b e7 : BitVec 32) :
    calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7 =
      (E10 - A6 - c6b - S1 E9L - K10_SHA256) + Maj A5 A4 (calcA3 e7b e7) - Ch E9L E8 e7 := by
  unfold calcKp calcC6
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-- **Theorem 3A (Bitwise Zero-Leak Dependency Vanishing & Bit-14 Isolation):**
    When `xE9[b] = false → E9L[b] = true` and `A4[b] = A5[b]` on all 18 bits
    `{11..29} \ {14}` while `A4[14] ≠ A5[14]`:
    1. For EVERY `e7, e7'` agreeing on `xE9` (`e7 &&& xE9 = e7' &&& xE9`) and EVERY
       `b ∈ {11..29} \ {14}`: `Ch E9L E8 e7` agrees with `Ch E9L E8 e7'` at bit `b`,
       and `Maj A5 A4 (calcA3 e7b e7)` agrees with `Maj A5 A4 (calcA3 e7b e7')` at bit `b`.
    2. At bit `14`: `(Maj A5 A4 a3).getLsbD 14 = a3.getLsbD 14` for ALL `a3`. -/
theorem hi19_zero_leak_bitwise_collapse
    (xE9 E9L E8 A5 A4 e7b e7 e7' : BitVec 32)
    (hR2 : e7 &&& xE9 = e7' &&& xE9)
    (hChZero : ∀ b, 11 ≤ b → b ≤ 29 → b ≠ 14 → xE9.getLsbD b = false → E9L.getLsbD b = true)
    (hMajZero : ∀ b, 11 ≤ b → b ≤ 29 → b ≠ 14 → A4.getLsbD b = A5.getLsbD b)
    (hPair14 : A4.getLsbD 14 ≠ A5.getLsbD 14) :
    (∀ b, 11 ≤ b → b ≤ 29 → b ≠ 14 →
      (Ch E9L E8 e7).getLsbD b = (Ch E9L E8 e7').getLsbD b ∧
      (Maj A5 A4 (calcA3 e7b e7)).getLsbD b = (Maj A5 A4 (calcA3 e7b e7')).getLsbD b) ∧
    (∀ a3 : BitVec 32, (Maj A5 A4 a3).getLsbD 14 = a3.getLsbD 14) := by
  constructor
  · intro b hb1 hb2 hne
    constructor
    · simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 show b < 32 by omega, decide_true, Bool.true_and]
      cases hx : xE9.getLsbD b
      · have he9 := hChZero b hb1 hb2 hne hx
        rw [he9]; simp
      · have hr := congrArg (fun v => v.getLsbD b) hR2
        simp only [BitVec.getLsbD_and, hx, Bool.and_true] at hr
        rw [hr]
    · simp only [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      have ha := hMajZero b hb1 hb2 hne
      rw [ha]
      cases A5.getLsbD b <;> cases (calcA3 e7b e7).getLsbD b <;>
        cases (calcA3 e7b e7').getLsbD b <;> rfl
  · intro a3
    simp only [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases h4 : A4.getLsbD 14 <;> cases h5 : A5.getLsbD 14 <;> cases a3.getLsbD 14 <;> simp_all

/-- Low-11 contribution to `kp`: `(K0 &&& 0x7ff) + (Maj &&& 0x7ff) - (Ch &&& 0x7ff)`. -/
def kpLo11Sum (K0 E9L E8 A5 A4 e7b e7 : BitVec 32) : BitVec 32 :=
  (K0 &&& 0x7FF#32) + (Maj A5 A4 (calcA3 e7b e7) &&& 0x7FF#32) - (Ch E9L E8 e7 &&& 0x7FF#32)

private theorem bv32_split_lo11 (x : BitVec 32) :
    x = (x &&& 0x7FF#32) + (x &&& 0xFFFFF800#32) := by
  have hdisj : (x &&& 0x7FF#32) &&& (x &&& 0xFFFFF800#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 : (0x7FF#32 &&& 0xFFFFF800#32).getLsbD i = false := by
      have : (0x7FF#32 &&& 0xFFFFF800#32) = 0#32 := by decide
      rw [this]; simp
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0 ⊢
    revert h0
    cases x.getLsbD i <;> cases (0x7FF#32).getLsbD i <;> cases (0xFFFFF800#32).getLsbD i <;> simp
  rw [← bitvec_add_xor_disjoint _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : (0x7FF#32 ^^^ 0xFFFFF800#32) = 0xFFFFFFFF#32 := by decide
  have hb := congrArg (fun v => v.getLsbD i) h1
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and] at hb ⊢
  have hall : (0xFFFFFFFF#32).getLsbD i = true := by
    have : 0xFFFFFFFF#32 = BitVec.allOnes 32 := by decide
    rw [this, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  rw [hall] at hb
  revert hb
  cases x.getLsbD i <;> cases (0x7FF#32).getLsbD i <;> cases (0xFFFFF800#32).getLsbD i <;> simp

private theorem hi19_eq_of_mod30_eq (x y : BitVec 32)
    (h : x.toNat % 2 ^ 30 = y.toNat % 2 ^ 30) :
    calcHI19 x = calcHI19 y := by
  have hbits := (bv32_mod_pow_iff 30 (by omega) x y).mp h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [calcHI19, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases h19 : i < 19
  · have hm : (0x0007FFFF#32).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
             i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hm, Bool.and_true, Bool.and_true]
    exact hbits (11 + i) (by omega)
  · have hm : (0x0007FFFF#32).getLsbD i = false := by
      have : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨
             i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hm]; simp

private theorem hi19_add_bit14_of_bit14_false (x : BitVec 32) (hb14 : x.getLsbD 14 = false) :
    calcHI19 (x + (1#32 <<< 14)) = calcHI19 x ^^^ 8#32 := by
  have hdisj : x &&& (1#32 <<< 14) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, bv32_one_shl_getLsbD 14 i hi]
    by_cases h14 : i = 14
    · subst h14; rw [hb14]; rfl
    · simp [h14]
  rw [← bitvec_add_xor_disjoint x (1#32 <<< 14) hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [calcHI19, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  by_cases h3 : i = 3
  · subst h3
    have h14 : (1#32 <<< 14).getLsbD (11 + 3) = true := by decide
    have hm  : (0x0007FFFF#32).getLsbD 3 = true := by decide
    have h8  : (8#32).getLsbD 3 = true := by decide
    rw [h14, hm, h8]; cases x.getLsbD 14 <;> rfl
  · have h14 : (1#32 <<< 14).getLsbD (11 + i) = false := by
      by_cases hlt : 11 + i < 32
      · rw [bv32_one_shl_getLsbD 14 (11 + i) hlt]
        exact decide_eq_false (by omega)
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
    have h8 : (8#32).getLsbD i = false := by
      have : 8#32 = 1#32 <<< 3 := by decide
      rw [this, bv32_one_shl_getLsbD 3 i hi]
      exact decide_eq_false h3
    rw [h14, h8]; simp

/-- **MAIN THEOREM 3 (`hi19_zero_leak_single_pair_collapse`):**
    Under the `GOLD` zero-leak equations on `{11..29} \ {14}`, bit-14 `Ch` invariance
    (`xE9[14] = false → E9L[14] = true`), and `A4[14] ≠ A5[14]`:
    For ANY two valid `e7, e7'` agreeing on `xE9` (`e7 &&& xE9 = e7' &&& xE9`) with
    matching low-11 carry (`(kpLo11Sum ... e7 >>> 11) = (kpLo11Sum ... e7' >>> 11)` mod `2^19`):
    1. If `a3(e7)[14] = a3(e7')[14]`, then `calcHI19 (kp e7') = calcHI19 (kp e7)` (exact bucket match!).
    2. If `a3(e7)[14] = false`, `a3(e7')[14] = true`, and `(kp e7)[14] = false`, then
       `calcHI19 (kp e7') = calcHI19 (kp e7) ^^^ 8#32` (exact single `HI19 ^ 8` pair collapse!).
    3. Globally (without assuming matching low-11 carry), `kpLo11Sum`'s carry into bit 11
       takes only values in `{-1, 0, +1}` (3 values), bounding the entire `HI19` spectrum
       to at most `6` buckets (vs `2^19 = 524,288` unconstrained). -/
theorem hi19_zero_leak_single_pair_collapse
    (E10 A6 c6b xE9 E9L E8 A5 A4 e7b e7 e7' : BitVec 32)
    (hR2 : e7 &&& xE9 = e7' &&& xE9)
    (hChZero : ∀ b, 11 ≤ b → b ≤ 29 → xE9.getLsbD b = false → E9L.getLsbD b = true)
    (hMajZero : ∀ b, 11 ≤ b → b ≤ 29 → b ≠ 14 → A4.getLsbD b = A5.getLsbD b)
    (hPair14 : A4.getLsbD 14 ≠ A5.getLsbD 14) :
    let K0  := E10 - A6 - c6b - S1 E9L - K10_SHA256
    let kp  := calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7
    let kp' := calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7'
    let cLo  := calcHI19 (kpLo11Sum K0 E9L E8 A5 A4 e7b e7)
    let cLo' := calcHI19 (kpLo11Sum K0 E9L E8 A5 A4 e7b e7')
    -- (1) Same carry class + same a3[14] => identical HI19 bucket
    (cLo = cLo' → (calcA3 e7b e7).getLsbD 14 = (calcA3 e7b e7').getLsbD 14 →
      calcHI19 kp' = calcHI19 kp) ∧
    -- (2) Same carry class + toggling a3[14] (0 -> 1) with kp[14] = false => exact HI19 ^ 8 pair
    (cLo = cLo' → (calcA3 e7b e7).getLsbD 14 = false → (calcA3 e7b e7').getLsbD 14 = true →
      kp.getLsbD 14 = false → calcHI19 kp' = calcHI19 kp ^^^ 8#32) ∧
    -- (3) Global low-11 carry takes ONLY 3 values {0, 1, 0x7ffff (-1 mod 2^19)}
    (cLo = 0#32 ∨ cLo = 1#32 ∨ cLo = 0x0007FFFF#32) := by
  dsimp only
  let K0  := E10 - A6 - c6b - S1 E9L - K10_SHA256
  let kp  := calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7
  let kp' := calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7'
  have hbw := hi19_zero_leak_bitwise_collapse xE9 E9L E8 A5 A4 e7b e7 e7' hR2
    (fun b h1 h2 _ => hChZero b h1 h2) hMajZero hPair14
  -- Ch agrees on ALL bits 11..29 (including 14!)
  have hCh11_29 : ∀ b, 11 ≤ b → b ≤ 29 → (Ch E9L E8 e7).getLsbD b = (Ch E9L E8 e7').getLsbD b := by
    intro b hb1 hb2
    by_cases h14 : b = 14
    · subst h14
      simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 show (14 : Nat) < 32 by omega, decide_true, Bool.true_and]
      cases hx : xE9.getLsbD 14
      · have he9 := hChZero 14 (by omega) (by omega) hx
        rw [he9]; simp
      · have hr := congrArg (fun v => v.getLsbD 14) hR2
        simp only [BitVec.getLsbD_and, hx, Bool.and_true] at hr
        rw [hr]
    · exact (hbw.1 b hb1 hb2 h14).1
  -- Decompose kp and kp' via lo11Sum + hi terms (mod 2^30):
  have hCh_hi_mod30 :
      (Ch E9L E8 e7 &&& 0xFFFFF800#32).toNat % 2 ^ 30 =
      (Ch E9L E8 e7' &&& 0xFFFFF800#32).toNat % 2 ^ 30 := by
    apply (bv32_mod_pow_iff 30 (by omega) _ _).mpr
    intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h11 : i < 11
    · have hm : (0xFFFFF800#32).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
               i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hm]; simp
    · rw [hCh11_29 i (by omega) (by omega)]
  have hkp_decomp : ∀ u : BitVec 32,
      calcKp E10 A6 c6b E9L E8 A5 A4 e7b u =
        kpLo11Sum K0 E9L E8 A5 A4 e7b u +
        ((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b u) &&& 0xFFFFF800#32) -
         (Ch E9L E8 u &&& 0xFFFFF800#32)) := by
    intro u
    rw [calcKp_eq_base_add_maj_sub_ch]
    unfold kpLo11Sum
    have hK := bv32_split_lo11 K0
    have hM := bv32_split_lo11 (Maj A5 A4 (calcA3 e7b u))
    have hC := bv32_split_lo11 (Ch E9L E8 u)
    have hregroup : ∀ a1 a2 b1 b2 c1 c2 : BitVec 32,
        (a1 + a2) + (b1 + b2) - (c1 + c2) = (a1 + b1 - c1) + (a2 + b2 - c2) := by
      intro a1 a2 b1 b2 c1 c2
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    have hstep := hregroup (K0 &&& 0x7FF#32) (K0 &&& 0xFFFFF800#32)
      (Maj A5 A4 (calcA3 e7b u) &&& 0x7FF#32) (Maj A5 A4 (calcA3 e7b u) &&& 0xFFFFF800#32)
      (Ch E9L E8 u &&& 0x7FF#32) (Ch E9L E8 u &&& 0xFFFFF800#32)
    rw [← hK, ← hM, ← hC] at hstep
    exact hstep
  -- Helper: if cLo = cLo', then the high bits 11..29 of lo11Sum agree mod 2^30 (up to bits 0..10)!
  -- Specifically, (loSum.toNat % 2^30) / 2^11 = (calcHI19 loSum).toNat!
  have hdiv11_eq_hi19 : ∀ x : BitVec 32, (x.toNat % 2 ^ 30) / 2 ^ 11 = (calcHI19 x).toNat := by
    intro x
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
    change (decide (k + 11 < 30) && x.getLsbD (k + 11)) = (calcHI19 x).getLsbD k
    simp only [calcHI19, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases hk : k < 19
    · have hd : decide (k + 11 < 30) = true := decide_eq_true (by omega)
      have hm : (0x0007FFFF#32).getLsbD k = true := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
               k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hd, Bool.true_and, hm, Bool.and_true, Nat.add_comm]
    · have hd : decide (k + 11 < 30) = false := decide_eq_false (by omega)
      have hm : (0x0007FFFF#32).getLsbD k = false := by
        by_cases h32 : k < 32
        · have : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨
                 k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl <;> decide
        · exact BitVec.getLsbD_of_ge _ _ (by omega)
      rw [hd, Bool.false_and, hm, Bool.and_false]
  -- Also note: any hi-aligned term `H` (`H.toNat % 2^11 = 0`) added to `L` shifts `(L + H) / 2^11` cleanly!
  have hhi_aligned : ∀ x : BitVec 32, (x &&& 0xFFFFF800#32).toNat % 2 ^ 11 = 0 := by
    intro x
    apply (bv32_mod_pow_iff 11 (by omega) (x &&& 0xFFFFF800#32) 0#32).mpr
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    have hm : (0xFFFFF800#32).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
             i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hm]; simp
  -- Core arithmetic lemma: if H is aligned mod 2^11, calcHI19(L + H) depends ONLY on calcHI19(L) and (H.toNat % 2^30) / 2^11!
  have hhi19_add_aligned : ∀ L H : BitVec 32, H.toNat % 2 ^ 11 = 0 →
      (calcHI19 (L + H)).toNat = ((calcHI19 L).toNat + (H.toNat % 2 ^ 30) / 2 ^ 11) % 2 ^ 19 := by
    intro L H hHal
    rw [← hdiv11_eq_hi19 (L + H), ← hdiv11_eq_hi19 L, BitVec.toNat_add]
    have hL := L.isLt; have hH := H.isLt
    omega
  have hH_al : ∀ u : BitVec 32,
      ((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b u) &&& 0xFFFFF800#32) -
       (Ch E9L E8 u &&& 0xFFFFF800#32)).toNat % 2 ^ 11 = 0 := by
    intro u
    rw [BitVec.toNat_sub, BitVec.toNat_add]
    have h1 := hhi_aligned K0
    have h2 := hhi_aligned (Maj A5 A4 (calcA3 e7b u))
    have h3 := hhi_aligned (Ch E9L E8 u)
    have hl1 := (K0 &&& 0xFFFFF800#32).isLt
    have hl2 := (Maj A5 A4 (calcA3 e7b u) &&& 0xFFFFF800#32).isLt
    have hl3 := (Ch E9L E8 u &&& 0xFFFFF800#32).isLt
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): same carry class + same a3[14] => identical HI19
    intro hcLo ha14
    have hMaj_hi_mod30 :
        (Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32).toNat % 2 ^ 30 =
        (Maj A5 A4 (calcA3 e7b e7') &&& 0xFFFFF800#32).toNat % 2 ^ 30 := by
      apply (bv32_mod_pow_iff 30 (by omega) _ _).mpr
      intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases h11 : i < 11
      · have hm : (0xFFFFF800#32).getLsbD i = false := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                 i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hm]; simp
      · by_cases h14 : i = 14
        · subst h14
          rw [hbw.2 (calcA3 e7b e7), hbw.2 (calcA3 e7b e7'), ha14]
        · rw [(hbw.1 i (by omega) (by omega) h14).2]
    apply BitVec.eq_of_toNat_eq
    change (calcHI19 (calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7')).toNat =
           (calcHI19 (calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7)).toNat
    rw [hkp_decomp e7', hkp_decomp e7, hhi19_add_aligned _ _ (hH_al e7'), hhi19_add_aligned _ _ (hH_al e7)]
    have hH_mod :
        (((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b e7') &&& 0xFFFFF800#32) -
          (Ch E9L E8 e7' &&& 0xFFFFF800#32)).toNat % 2 ^ 30) =
        (((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32) -
          (Ch E9L E8 e7 &&& 0xFFFFF800#32)).toNat % 2 ^ 30) :=
      bv32_sub_mod30_eq _ _ _ _
        (bv32_add_mod30_eq _ _ _ _ rfl hMaj_hi_mod30.symm)
        hCh_hi_mod30.symm
    rw [hcLo, hH_mod]
  · -- Part (2): same carry class + a3[14] flips 0 -> 1 + kp[14] = false => HI19 ^ 8
    intro hcLo ha14_0 ha14_1 hkp14
    -- On bits 11..29, Maj(e7') = Maj(e7) + 2^14!
    have hMaj_step :
        (Maj A5 A4 (calcA3 e7b e7') &&& 0xFFFFF800#32).toNat % 2 ^ 30 =
        ((Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32) + (1#32 <<< 14)).toNat % 2 ^ 30 := by
      have hm14_0 : (Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32).getLsbD 14 = false := by
        rw [BitVec.getLsbD_and, hbw.2, ha14_0]; rfl
      have hdisj : (Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32) &&& (1#32 <<< 14) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, bv32_one_shl_getLsbD 14 i hi]
        by_cases h14 : i = 14
        · subst h14; rw [hbw.2, ha14_0]; rfl
        · simp [h14]
      rw [← bitvec_add_xor_disjoint _ _ hdisj]
      apply (bv32_mod_pow_iff 30 (by omega) _ _).mpr
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, bv32_one_shl_getLsbD 14 i (by omega)]
      by_cases h11 : i < 11
      · have hm : (0xFFFFF800#32).getLsbD i = false := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                 i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl <;> decide
        have hne : i ≠ 14 := by omega
        rw [hm]; simp [hne]
      · by_cases h14 : i = 14
        · subst h14
          have hm : (0xFFFFF800#32).getLsbD 14 = true := by decide
          rw [hm, Bool.and_true, Bool.and_true, hbw.2, hbw.2, ha14_0, ha14_1]; rfl
        · rw [(hbw.1 i (by omega) (by omega) h14).2]; simp [h14]
    rw [← hi19_add_bit14_of_bit14_false kp hkp14]
    apply BitVec.eq_of_toNat_eq
    change (calcHI19 (calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7')).toNat =
           (calcHI19 (calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7 + (1#32 <<< 14))).toNat
    have hkp_plus :
        calcKp E10 A6 c6b E9L E8 A5 A4 e7b e7 + (1#32 <<< 14) =
          kpLo11Sum K0 E9L E8 A5 A4 e7b e7 +
          (((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32) -
            (Ch E9L E8 e7 &&& 0xFFFFF800#32)) + (1#32 <<< 14)) := by
      rw [hkp_decomp e7]; ac_rfl
    have hHal_plus :
        (((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32) -
          (Ch E9L E8 e7 &&& 0xFFFFF800#32)) + (1#32 <<< 14)).toNat % 2 ^ 11 = 0 := by
      rw [BitVec.toNat_add]
      have h1 := hH_al e7
      have h14 : (1#32 <<< 14).toNat = 16384 := by decide
      have hlt := ((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32) -
                   (Ch E9L E8 e7 &&& 0xFFFFF800#32)).isLt
      omega
    rw [hkp_decomp e7', hkp_plus, hhi19_add_aligned _ _ (hH_al e7'), hhi19_add_aligned _ _ hHal_plus, hcLo]
    have hH_mod :
        (((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b e7') &&& 0xFFFFF800#32) -
          (Ch E9L E8 e7' &&& 0xFFFFF800#32)).toNat % 2 ^ 30) =
        ((((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32) -
           (Ch E9L E8 e7 &&& 0xFFFFF800#32)) + (1#32 <<< 14)).toNat % 2 ^ 30) := by
      have hre : ((K0 &&& 0xFFFFF800#32) + (Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32) -
                   (Ch E9L E8 e7 &&& 0xFFFFF800#32)) + (1#32 <<< 14) =
                 (K0 &&& 0xFFFFF800#32) + ((Maj A5 A4 (calcA3 e7b e7) &&& 0xFFFFF800#32) + (1#32 <<< 14)) -
                   (Ch E9L E8 e7 &&& 0xFFFFF800#32) := by
        simp only [BitVec.sub_eq_add_neg]; ac_rfl
      rw [hre]
      exact bv32_sub_mod30_eq _ _ _ _
        (bv32_add_mod30_eq _ _ _ _ rfl hMaj_step)
        hCh_hi_mod30.symm
    rw [hH_mod]
  · -- Part (3): Global carry bound cLo ∈ {0, 1, 0x0007FFFF (-1 mod 2^19)}
    have hlt_lo : ∀ x : BitVec 32, (x &&& 0x7FF#32).toNat < 2048 := by
      intro x
      have h := BitVec.toNat_and x 0x7FF#32
      have h7 : (0x7FF#32).toNat = 2047 := by decide
      rw [h, h7]
      exact Nat.lt_succ_of_le Nat.and_le_right
    have ha := hlt_lo K0
    have hb := hlt_lo (Maj A5 A4 (calcA3 e7b e7))
    have hc := hlt_lo (Ch E9L E8 e7)
    have hval := hdiv11_eq_hi19 (kpLo11Sum K0 E9L E8 A5 A4 e7b e7)
    unfold kpLo11Sum at hval
    rw [BitVec.toNat_sub, BitVec.toNat_add] at hval
    have hcases :
        (calcHI19 (kpLo11Sum K0 E9L E8 A5 A4 e7b e7)).toNat = 0 ∨
        (calcHI19 (kpLo11Sum K0 E9L E8 A5 A4 e7b e7)).toNat = 1 ∨
        (calcHI19 (kpLo11Sum K0 E9L E8 A5 A4 e7b e7)).toNat = 524287 := by
      unfold kpLo11Sum
      omega
    rcases hcases with h0 | h1 | hm1
    · left; apply BitVec.eq_of_toNat_eq; exact h0
    · right; left; apply BitVec.eq_of_toNat_eq; exact h1
    · right; right; apply BitVec.eq_of_toNat_eq; exact hm1

-- ----------------------------------------------------------------------------
-- Exact `Zcf` Step-21 Bit-17 Law & Step-19 Bit-17 Trap / Bit-26 Audit
-- ----------------------------------------------------------------------------

def DE17_ROTL1 : BitVec 32 := 0x00fac803#32

private def s1Mask19_06 (b0 b1 b2 b3 b4 b5 : Bool) : BitVec 32 :=
  (if b0 then 1#32 <<< 0  else 0#32) |||
  (if b1 then 1#32 <<< 1  else 0#32) |||
  (if b2 then 1#32 <<< 6  else 0#32) |||
  (if b3 then 1#32 <<< 11 else 0#32) |||
  (if b4 then 1#32 <<< 14 else 0#32) |||
  (if b5 then 1#32 <<< 15 else 0#32)

private def s1Mask19_0a (b0 b1 b2 b3 b4 b5 : Bool) : BitVec 32 :=
  (if b0 then 1#32 <<< 0  else 0#32) |||
  (if b1 then 1#32 <<< 2  else 0#32) |||
  (if b2 then 1#32 <<< 6  else 0#32) |||
  (if b3 then 1#32 <<< 11 else 0#32) |||
  (if b4 then 1#32 <<< 14 else 0#32) |||
  (if b5 then 1#32 <<< 16 else 0#32)

private theorem zcf_mod19_refutes_s17_nonneg_06 :
    ∀ b0 b1 b2 b3 b4 b5 d6 s17p : Bool,
      let ds1 := 0x0118c843#32 - 2#32 * s1Mask19_06 b0 b1 b2 b3 b4 b5
      let dc6 := if d6 then (1#32 <<< 6) else 0#32
      let dc17 := if s17p then (1#32 <<< 17) else 0#32
      ((DE17_ROTL1 + ds1 + dc6 + dc17) &&& 0x0007FFFF#32) ≠ 0#32 := by
  decide

private theorem zcf_mod19_refutes_s17_nonneg_0a :
    ∀ b0 b1 b2 b3 b4 b5 d6 s17p : Bool,
      let ds1 := 0x01294845#32 - 2#32 * s1Mask19_0a b0 b1 b2 b3 b4 b5
      let dc6 := if d6 then (1#32 <<< 6) else 0#32
      let dc17 := if s17p then (1#32 <<< 17) else 0#32
      ((DE17_ROTL1 + ds1 + dc6 + dc17) &&& 0x0007FFFF#32) ≠ 0#32 := by
  decide

private theorem s1Mask19_06_eq (y : BitVec 32) :
    (y &&& 0x0118c843#32) &&& 0x0003FFFF#32 =
      s1Mask19_06 (y.getLsbD 0) (y.getLsbD 1) (y.getLsbD 6) (y.getLsbD 11) (y.getLsbD 14) (y.getLsbD 15) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold s1Mask19_06
  have hbit : ∀ (c : Bool) (k : Nat),
      (if c then 1#32 <<< k else 0#32).getLsbD i = (c && decide (i = k)) := by
    intro c k; cases c
    · simp
    · simp [bv32_one_shl_getLsbD k i hi]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, hbit]
  have hc :
      i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 11 ∨ i = 14 ∨ i = 15 ∨
      (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 6 ∧ i ≠ 11 ∧ i ≠ 14 ∧ i ≠ 15) := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | ⟨n0, n1, n6, n11, n14, n15⟩
  · have hm1 : (0x0118c843#32).getLsbD 0  = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 0  = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x0118c843#32).getLsbD 1  = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 1  = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x0118c843#32).getLsbD 6  = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 6  = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x0118c843#32).getLsbD 11 = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 11 = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x0118c843#32).getLsbD 14 = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 14 = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x0118c843#32).getLsbD 15 = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 15 = true := by decide
    rw [hm1, hm2]; simp
  · have hm : ((0x0118c843#32).getLsbD i && (0x0003FFFF#32).getLsbD i) = false := by
      have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
             i = 12 ∨ i = 13 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨
             i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
             i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Bool.and_assoc, hm]; simp [n0, n1, n6, n11, n14, n15]

private theorem s1Mask19_0a_eq (y : BitVec 32) :
    (y &&& 0x01294845#32) &&& 0x0003FFFF#32 =
      s1Mask19_0a (y.getLsbD 0) (y.getLsbD 2) (y.getLsbD 6) (y.getLsbD 11) (y.getLsbD 14) (y.getLsbD 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold s1Mask19_0a
  have hbit : ∀ (c : Bool) (k : Nat),
      (if c then 1#32 <<< k else 0#32).getLsbD i = (c && decide (i = k)) := by
    intro c k; cases c
    · simp
    · simp [bv32_one_shl_getLsbD k i hi]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, hbit]
  have hc :
      i = 0 ∨ i = 2 ∨ i = 6 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨
      (i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 11 ∧ i ≠ 14 ∧ i ≠ 16) := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | ⟨n0, n2, n6, n11, n14, n16⟩
  · have hm1 : (0x01294845#32).getLsbD 0  = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 0  = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x01294845#32).getLsbD 2  = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 2  = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x01294845#32).getLsbD 6  = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 6  = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x01294845#32).getLsbD 11 = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 11 = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x01294845#32).getLsbD 14 = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 14 = true := by decide
    rw [hm1, hm2]; simp
  · have hm1 : (0x01294845#32).getLsbD 16 = true := by decide
    have hm2 : (0x0003FFFF#32).getLsbD 16 = true := by decide
    rw [hm1, hm2]; simp
  · have hm : ((0x01294845#32).getLsbD i && (0x0003FFFF#32).getLsbD i) = false := by
      have : i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
             i = 12 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨
             i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
             i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Bool.and_assoc, hm]; simp [n0, n2, n6, n11, n14, n16]

private theorem zcf_dual_zc_e20L_bit17_true (E20L : BitVec 32)
    (hzc : (E20L + D_E20_NEGZ) ^^^ E20L = 0x06020000#32 ∨
           (E20L + D_E20_NEGZ) ^^^ E20L = 0x0a020000#32) :
    E20L.getLsbD 17 = true := by
  -- If E20L[17] = false, then since D_E20_NEGZ[0..16] = 0 and D_E20_NEGZ[17] = 1,
  -- no carry enters bit 18, so xE20[18] = D_E20_NEGZ[18] = true, contradicting hzc!
  cases hf : E20L.getLsbD 17
  · have hx18_true : ((E20L + D_E20_NEGZ) ^^^ E20L).getLsbD 18 = true := by
      rw [BitVec.getLsbD_xor, bv32_getLsbD_eq_testBit, bv32_getLsbD_eq_testBit, BitVec.toNat_add]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hD : D_E20_NEGZ.toNat = 4194172928 := by decide
      have h17div := bv32_getLsbD_false_div_mod E20L 17 hf
      have hlt := E20L.isLt
      have hsum : ((E20L.toNat + D_E20_NEGZ.toNat) % 2 ^ 32) / 2 ^ 18 % 2 = (E20L.toNat / 2 ^ 18 + 1) % 2 := by
        omega
      rw [hsum]
      have hq : E20L.toNat / 2 ^ 18 % 2 = 0 ∨ E20L.toNat / 2 ^ 18 % 2 = 1 := by omega
      rcases hq with h0 | h1
      · have : (E20L.toNat / 2 ^ 18 + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (E20L.toNat / 2 ^ 18 + 1) % 2 = 0 := by omega
        simp [h1, this]
    rcases hzc with h | h <;> rw [h] at hx18_true <;> exact Bool.noConfusion hx18_true
  · rfl

private theorem e19_zc_bits_6_20 (E19L : BitVec 32)
    (hx19 : (E19L + D_E19_B31) ^^^ E19L = 0x00100040#32) :
    E19L.getLsbD 6 = false ∧ E19L.getLsbD 20 = true := by
  have hsub := bv_xor_sub_eq_mask_sub_two_and E19L 0x00100040#32
  have hadd : E19L + D_E19_B31 = E19L ^^^ 0x00100040#32 :=
    (bv_xor_eq_iff _ _ _).mp hx19
  have hd : D_E19_B31 = 0x00100040#32 - 2#32 * (E19L &&& 0x00100040#32) := by
    rw [← hsub, ← hadd]
    simp only [BitVec.sub_eq_add_neg]
    have hr : E19L + D_E19_B31 + -E19L = D_E19_B31 + (E19L + -E19L) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]
  have h2 : 2#32 * (E19L &&& 0x00100040#32) = 0x00200000#32 := by
    have h1 := congrArg (fun t => 0x00100040#32 - t) hd
    have hc : 0x00100040#32 - D_E19_B31 = 0x00200000#32 := by decide
    rw [hc] at h1
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg] at h1
    have hr : 0x00100040#32 + (-0x00100040#32 + 2#32 * (E19L &&& 0x00100040#32)) =
              (0x00100040#32 + -0x00100040#32) + 2#32 * (E19L &&& 0x00100040#32) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.zero_add] at h1
    exact h1.symm
  have hand : E19L &&& 0x00100040#32 = 0x00100000#32 := by
    have hnat := congrArg BitVec.toNat h2
    rw [BitVec.toNat_mul] at hnat
    have hlt : (E19L &&& 0x00100040#32).toNat < 2 ^ 31 := by
      have h := BitVec.toNat_and E19L 0x00100040#32
      have hm : (0x00100040#32).toNat = 0x00100040 := by decide
      rw [h, hm]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have h2n : (2#32).toNat = 2 := by decide
    have ht : (0x00200000#32).toNat = 0x00200000 := by decide
    have ht2 : (0x00100000#32).toNat = 0x00100000 := by decide
    rw [h2n, ht] at hnat
    apply BitVec.eq_of_toNat_eq; rw [ht2]; omega
  constructor
  · have hb := congrArg (fun v => v.getLsbD 6) hand
    simpa [BitVec.getLsbD_and] using hb
  · have hb := congrArg (fun v => v.getLsbD 20) hand
    simpa [BitVec.getLsbD_and] using hb

/-- **Theorem 3B (Exact Step-21 `Zcf` Bit-17 Law for `rotl1_unB01`):**
    For `dE17 = 0x00fac803#32`, `dE19 = 0xfff00040#32` (`xE19 = 0x00100040#32`),
    `dE18 = 0`, and ANY dual-ZC `E20` (`dE20 = 0xf9fe0000#32`, `xE20 ∈ {0x06020000, 0x0a020000}`),
    the Step-21 equation unconditionally forces **`E18[17] = false` AND `E19L[17] = true`**. -/
theorem b31_zcf_step21_forces_e18_bit17_zero
    (E20L E19L E18 : BitVec 32)
    (hzc : (E20L + D_E20_NEGZ) ^^^ E20L = 0x06020000#32 ∨
           (E20L + D_E20_NEGZ) ^^^ E20L = 0x0a020000#32)
    (hx19 : (E19L + D_E19_B31) ^^^ E19L = 0x00100040#32)
    (hstep21 : DE17_ROTL1 + (S1 (E20L + D_E20_NEGZ) - S1 E20L) +
               (Ch (E20L + D_E20_NEGZ) (E19L + D_E19_B31) E18 - Ch E20L E19L E18) = 0#32) :
    E18.getLsbD 17 = false ∧ E19L.getLsbD 17 = true := by
  let E20R := E20L + D_E20_NEGZ
  let E19R := E19L + D_E19_B31
  have he20_17 : E20L.getLsbD 17 = true := zcf_dual_zc_e20L_bit17_true E20L hzc
  have ⟨he19_6, he19_20⟩ := e19_zc_bits_6_20 E19L hx19
  -- Exact mod-2^25 decomposition of Ch(E20R, E19R, E18) - Ch(E20L, E19L, E18):
  -- On bits 0..24, E20R differs from E20L ONLY at bit 17, and E19R differs from E19L ONLY at bits 6 and 20!
  have hCh_diff_mod25 :
      ((Ch E20R E19R E18 - Ch E20L E19L E18) &&& 0x01FFFFFF#32) =
      (((if E20L.getLsbD 6  then 1#32 <<< 6  else 0#32) +
        (if E20L.getLsbD 20 then -(1#32 <<< 20) else 0#32) +
        ((if E18.getLsbD 17 then 1#32 <<< 17 else 0#32) -
         (if E19L.getLsbD 17 then 1#32 <<< 17 else 0#32))) &&& 0x01FFFFFF#32) := by
    -- Split ChR and ChL at bits {6, 17, 20}: outside {6, 17, 20} within 0..24 they are identical!
    let M0 : BitVec 32 := 0x01EDFFBF#32
    let C0 := Ch E20L E19L E18 &&& M0
    have hsplit : ∀ (X : BitVec 32),
        (∀ i, i < 25 → i ≠ 6 → i ≠ 17 → i ≠ 20 → X.getLsbD i = (Ch E20L E19L E18).getLsbD i) →
        (X &&& 0x01FFFFFF#32) =
          C0 + (if X.getLsbD 6  then 1#32 <<< 6  else 0#32) +
               (if X.getLsbD 17 then 1#32 <<< 17 else 0#32) +
               (if X.getLsbD 20 then 1#32 <<< 20 else 0#32) := by
      intro X hagree
      have h3disj :
          ((if X.getLsbD 6  then 1#32 <<< 6  else 0#32) ^^^
           (if X.getLsbD 17 then 1#32 <<< 17 else 0#32) ^^^
           (if X.getLsbD 20 then 1#32 <<< 20 else 0#32)) =
          ((if X.getLsbD 6  then 1#32 <<< 6  else 0#32) +
           (if X.getLsbD 17 then 1#32 <<< 17 else 0#32) +
           (if X.getLsbD 20 then 1#32 <<< 20 else 0#32)) := by
        cases X.getLsbD 6 <;> cases X.getLsbD 17 <;> cases X.getLsbD 20 <;> decide
      have hdisjC : C0 &&&
          ((if X.getLsbD 6  then 1#32 <<< 6  else 0#32) +
           (if X.getLsbD 17 then 1#32 <<< 17 else 0#32) +
           (if X.getLsbD 20 then 1#32 <<< 20 else 0#32)) = 0#32 := by
        rw [← h3disj]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [C0, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
        by_cases h6 : i = 6
        · subst h6
          have hM6 : M0.getLsbD 6 = false := by decide
          rw [hM6]; simp
        · by_cases h17 : i = 17
          · subst h17
            have hM17 : M0.getLsbD 17 = false := by decide
            rw [hM17]; simp
          · by_cases h20 : i = 20
            · subst h20
              have hM20 : M0.getLsbD 20 = false := by decide
              rw [hM20]; simp
            · have hz : ∀ (c : Bool) (k : Nat), i ≠ k → (if c then 1#32 <<< k else 0#32).getLsbD i = false := by
                intro c k hne
                cases c
                · simp
                · simp [bv32_one_shl_getLsbD k i hi, hne]
              rw [hz _ 6 h6, hz _ 17 h17, hz _ 20 h20]; simp
      have hadd_assoc :
          C0 + (if X.getLsbD 6  then 1#32 <<< 6  else 0#32) +
               (if X.getLsbD 17 then 1#32 <<< 17 else 0#32) +
               (if X.getLsbD 20 then 1#32 <<< 20 else 0#32) =
          C0 + ((if X.getLsbD 6  then 1#32 <<< 6  else 0#32) +
                (if X.getLsbD 17 then 1#32 <<< 17 else 0#32) +
                (if X.getLsbD 20 then 1#32 <<< 20 else 0#32)) := by ac_rfl
      rw [hadd_assoc, ← bitvec_add_xor_disjoint _ _ hdisjC, ← h3disj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [C0, BitVec.getLsbD_and, BitVec.getLsbD_xor]
      by_cases h6 : i = 6
      · subst h6; cases X.getLsbD 6 <;> cases X.getLsbD 17 <;> cases X.getLsbD 20 <;>
          cases (Ch E20L E19L E18).getLsbD 6 <;> decide
      · by_cases h17 : i = 17
        · subst h17; cases X.getLsbD 6 <;> cases X.getLsbD 17 <;> cases X.getLsbD 20 <;>
            cases (Ch E20L E19L E18).getLsbD 17 <;> decide
        · by_cases h20 : i = 20
          · subst h20; cases X.getLsbD 6 <;> cases X.getLsbD 17 <;> cases X.getLsbD 20 <;>
              cases (Ch E20L E19L E18).getLsbD 20 <;> decide
          · have hz : ∀ (c : Bool) (k : Nat), i ≠ k → (if c then 1#32 <<< k else 0#32).getLsbD i = false := by
              intro c k hne
              cases c
              · simp
              · simp [bv32_one_shl_getLsbD k i hi, hne]
            rw [hz _ 6 h6, hz _ 17 h17, hz _ 20 h20, Bool.xor_false, Bool.xor_false, Bool.xor_false]
            have hM0_eq : M0 = 0x01FFFFFF#32 ^^^ ((1#32 <<< 6) ||| (1#32 <<< 17) ||| (1#32 <<< 20)) := by decide
            by_cases h25 : i < 25
            · have hm1 : (0x01FFFFFF#32).getLsbD i = true := by
                have : (0x01FFFFFF#32).toNat = 2 ^ 25 - 1 := by decide
                change (0x01FFFFFF#32).toNat.testBit i = true
                rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h25
              have hm2 : M0.getLsbD i = true := by
                rw [hM0_eq]
                simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, hm1,
                           bv32_one_shl_getLsbD 6 i hi, bv32_one_shl_getLsbD 17 i hi, bv32_one_shl_getLsbD 20 i hi]
                simp [h6, h17, h20]
              rw [hm1, hm2, Bool.and_true, Bool.and_true]
              exact hagree i h25 h6 h17 h20
            · have hm1 : (0x01FFFFFF#32).getLsbD i = false := by
                have : (0x01FFFFFF#32).toNat = 2 ^ 25 - 1 := by decide
                change (0x01FFFFFF#32).toNat.testBit i = false
                rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h25
              have hm2 : M0.getLsbD i = false := by
                rw [hM0_eq]
                simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, hm1,
                           bv32_one_shl_getLsbD 6 i hi, bv32_one_shl_getLsbD 17 i hi, bv32_one_shl_getLsbD 20 i hi]
                simp [h6, h17, h20]
              rw [hm1, hm2]; simp
    have hR_agree : ∀ i, i < 25 → i ≠ 6 → i ≠ 17 → i ≠ 20 →
        (Ch E20R E19R E18).getLsbD i = (Ch E20L E19L E18).getLsbD i := by
      intro i hi h6 h17 h20
      have h20eq : E20R.getLsbD i = E20L.getLsbD i := by
        have hx0 : (E20R ^^^ E20L).getLsbD i = false := by
          rcases hzc with h | h <;> rw [h]
          · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
                   i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨
                   i = 19 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                             rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
                   i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨
                   i = 19 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                             rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [BitVec.getLsbD_xor] at hx0
        revert hx0; cases E20R.getLsbD i <;> cases E20L.getLsbD i <;> simp
      have h19eq : E19R.getLsbD i = E19L.getLsbD i := by
        have hx0 : (E19R ^^^ E19L).getLsbD i = false := by
          rw [hx19]
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
                 i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨
                 i = 19 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [BitVec.getLsbD_xor] at hx0
        revert hx0; cases E19R.getLsbD i <;> cases E19L.getLsbD i <;> simp
      simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 show i < 32 by omega, decide_true, Bool.true_and, h20eq, h19eq]
    -- Bits {6, 17, 20} of ChR and ChL:
    have he20r_6 : E20R.getLsbD 6 = E20L.getLsbD 6 := by
      have hx0 : (E20R ^^^ E20L).getLsbD 6 = false := by rcases hzc with h | h <;> rw [h] <;> decide
      rw [BitVec.getLsbD_xor] at hx0; revert hx0; cases E20R.getLsbD 6 <;> cases E20L.getLsbD 6 <;> simp
    have he20r_20 : E20R.getLsbD 20 = E20L.getLsbD 20 := by
      have hx0 : (E20R ^^^ E20L).getLsbD 20 = false := by rcases hzc with h | h <;> rw [h] <;> decide
      rw [BitVec.getLsbD_xor] at hx0; revert hx0; cases E20R.getLsbD 20 <;> cases E20L.getLsbD 20 <;> simp
    have he20r_17 : E20R.getLsbD 17 = false := by
      have hx1 : (E20R ^^^ E20L).getLsbD 17 = true := by rcases hzc with h | h <;> rw [h] <;> decide
      rw [BitVec.getLsbD_xor, he20_17] at hx1; revert hx1; cases E20R.getLsbD 17 <;> simp
    have he19r_6 : E19R.getLsbD 6 = true := by
      have hx1 : (E19R ^^^ E19L).getLsbD 6 = true := by rw [hx19]; decide
      rw [BitVec.getLsbD_xor, he19_6] at hx1; revert hx1; cases E19R.getLsbD 6 <;> simp
    have he19r_20 : E19R.getLsbD 20 = false := by
      have hx1 : (E19R ^^^ E19L).getLsbD 20 = true := by rw [hx19]; decide
      rw [BitVec.getLsbD_xor, he19_20] at hx1; revert hx1; cases E19R.getLsbD 20 <;> simp
    have he19r_17 : E19R.getLsbD 17 = E19L.getLsbD 17 := by
      have hx0 : (E19R ^^^ E19L).getLsbD 17 = false := by rw [hx19]; decide
      rw [BitVec.getLsbD_xor] at hx0; revert hx0; cases E19R.getLsbD 17 <;> cases E19L.getLsbD 17 <;> simp
    have hCh_sub_mod :
        ((Ch E20R E19R E18 - Ch E20L E19L E18) &&& 0x01FFFFFF#32) =
        (((Ch E20R E19R E18 &&& 0x01FFFFFF#32) - (Ch E20L E19L E18 &&& 0x01FFFFFF#32)) &&& 0x01FFFFFF#32) := by
      have hmask : ∀ a : BitVec 32, (a &&& 0x01FFFFFF#32).toNat = a.toNat % 2 ^ 25 := by
        intro a
        have hm : (0x01FFFFFF#32).toNat = 2 ^ 25 - 1 := by decide
        rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
      apply BitVec.eq_of_toNat_eq
      rw [hmask, hmask, BitVec.toNat_sub, BitVec.toNat_sub, hmask, hmask]
      have h1 := (Ch E20R E19R E18).isLt; have h2 := (Ch E20L E19L E18).isLt
      omega
    rw [hCh_sub_mod, hsplit (Ch E20R E19R E18) hR_agree, hsplit (Ch E20L E19L E18) (fun _ _ _ _ _ => rfl)]
    have hChR6 : (Ch E20R E19R E18).getLsbD 6 = (E20L.getLsbD 6 || E18.getLsbD 6) := by
      simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 show (6 : Nat) < 32 by omega, decide_true, Bool.true_and, he20r_6, he19r_6]
      cases E20L.getLsbD 6 <;> cases E18.getLsbD 6 <;> rfl
    have hChL6 : (Ch E20L E19L E18).getLsbD 6 = (!E20L.getLsbD 6 && E18.getLsbD 6) := by
      simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 show (6 : Nat) < 32 by omega, decide_true, Bool.true_and, he19_6]
      cases E20L.getLsbD 6 <;> cases E18.getLsbD 6 <;> rfl
    have hChR20 : (Ch E20R E19R E18).getLsbD 20 = (!E20L.getLsbD 20 && E18.getLsbD 20) := by
      simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 show (20 : Nat) < 32 by omega, decide_true, Bool.true_and, he20r_20, he19r_20]
      cases E20L.getLsbD 20 <;> cases E18.getLsbD 20 <;> rfl
    have hChL20 : (Ch E20L E19L E18).getLsbD 20 = (E20L.getLsbD 20 || E18.getLsbD 20) := by
      simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 show (20 : Nat) < 32 by omega, decide_true, Bool.true_and, he19_20]
      cases E20L.getLsbD 20 <;> cases E18.getLsbD 20 <;> rfl
    have hChR17 : (Ch E20R E19R E18).getLsbD 17 = E18.getLsbD 17 := by
      simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 show (17 : Nat) < 32 by omega, decide_true, Bool.true_and, he20r_17]
      simp
    have hChL17 : (Ch E20L E19L E18).getLsbD 17 = E19L.getLsbD 17 := by
      simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 show (17 : Nat) < 32 by omega, decide_true, Bool.true_and, he20_17]
      simp
    rw [hChR6, hChL6, hChR20, hChL20, hChR17, hChL17]
    have hdiff6 :
        (if E20L.getLsbD 6 || E18.getLsbD 6 then 1#32 <<< 6 else 0#32) -
        (if !E20L.getLsbD 6 && E18.getLsbD 6 then 1#32 <<< 6 else 0#32) =
        (if E20L.getLsbD 6 then 1#32 <<< 6 else 0#32) := by
      cases E20L.getLsbD 6 <;> cases E18.getLsbD 6 <;> decide
    have hdiff20 :
        (if !E20L.getLsbD 20 && E18.getLsbD 20 then 1#32 <<< 20 else 0#32) -
        (if E20L.getLsbD 20 || E18.getLsbD 20 then 1#32 <<< 20 else 0#32) =
        (if E20L.getLsbD 20 then -(1#32 <<< 20) else 0#32) := by
      cases E20L.getLsbD 20 <;> cases E18.getLsbD 20 <;> decide
    have hcancel : ∀ a b c d e f g : BitVec 32,
        (a + b + c + d) - (a + e + f + g) = (b - e) + (d - g) + (c - f) := by
      intro a b c d e f g
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      have hr : a + b + c + d + (-a + -e + -f + -g) =
                (b + -e) + (d + -g) + (c + -f) + (a + -a) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    rw [hcancel, hdiff6, hdiff20]
  -- Reduce Step-21 equation modulo 2^25 (i.e. `&&& 0x01FFFFFF#32`):
  have hmask25 : ∀ a : BitVec 32, (a &&& 0x01FFFFFF#32).toNat = a.toNat % 2 ^ 25 := by
    intro a
    have hm : (0x01FFFFFF#32).toNat = 2 ^ 25 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hstep25 :
      ((DE17_ROTL1 + (S1 E20R - S1 E20L) +
        (if E20L.getLsbD 6  then 1#32 <<< 6  else 0#32) +
        (if E20L.getLsbD 20 then -(1#32 <<< 20) else 0#32) +
        ((if E18.getLsbD 17 then 1#32 <<< 17 else 0#32) -
         (if E19L.getLsbD 17 then 1#32 <<< 17 else 0#32))) &&& 0x01FFFFFF#32) = 0#32 := by
    have h0 := congrArg (fun v => v &&& 0x01FFFFFF#32) hstep21
    have h1 : (0#32 &&& 0x01FFFFFF#32) = 0#32 := by decide
    rw [h1] at h0
    have hmod_add : ∀ x y : BitVec 32,
        ((x + y) &&& 0x01FFFFFF#32) = ((x + (y &&& 0x01FFFFFF#32)) &&& 0x01FFFFFF#32) := by
      intro x y; apply BitVec.eq_of_toNat_eq
      rw [hmask25, hmask25, BitVec.toNat_add, BitVec.toNat_add, hmask25]
      have hx := x.isLt; have hy := y.isLt; omega
    rw [hmod_add, hCh_diff_mod25, ← hmod_add] at h0
    simpa [BitVec.add_assoc] using h0
  -- Now prove (E18[17] = false ∧ E19L[17] = true) by refuting the other 3 cases mod 2^19!
  have hrefute :
      ∀ (s17p : Bool),
        ((if E18.getLsbD 17 then 1#32 <<< 17 else 0#32) -
         (if E19L.getLsbD 17 then 1#32 <<< 17 else 0#32)) =
        (if s17p then 1#32 <<< 17 else 0#32) → False := by
    intro s17p h17eq
    rw [h17eq] at hstep25
    have hd20 : (if E20L.getLsbD 20 then -(1#32 <<< 20) else 0#32).toNat % 2 ^ 19 = 0 := by
      cases E20L.getLsbD 20 <;> decide
    have hstep19 := bv32_drop_mod19_term _ _ _ hd20 hstep25
    have hreassoc : ∀ a b c d : BitVec 32, a + b + c + d = (a + c + d) + b := by
      intro a b c d; ac_rfl
    rcases hzc with h06 | h0a
    · have hadd : E20R = E20L ^^^ 0x06020000#32 :=
        (bv_xor_eq_iff _ _ _).mp h06
      have hs1c : S1 0x06020000#32 = 0x0118c843#32 := by decide
      rw [hadd, S1_xor, hs1c, bv_xor_sub_eq_mask_sub_two_and] at hstep19
      rw [hreassoc] at hstep19
      rw [bv32_mod19_2mul _ 0x0118c843#32 (S1 E20L &&& 0x0118c843#32) _ (s1Mask19_06_eq (S1 E20L)),
          ← hreassoc] at hstep19
      exact zcf_mod19_refutes_s17_nonneg_06
        ((S1 E20L).getLsbD 0) ((S1 E20L).getLsbD 1) ((S1 E20L).getLsbD 6)
        ((S1 E20L).getLsbD 11) ((S1 E20L).getLsbD 14) ((S1 E20L).getLsbD 15)
        (E20L.getLsbD 6) s17p hstep19
    · have hadd : E20R = E20L ^^^ 0x0a020000#32 :=
        (bv_xor_eq_iff _ _ _).mp h0a
      have hs1c : S1 0x0a020000#32 = 0x01294845#32 := by decide
      rw [hadd, S1_xor, hs1c, bv_xor_sub_eq_mask_sub_two_and] at hstep19
      rw [hreassoc] at hstep19
      rw [bv32_mod19_2mul _ 0x01294845#32 (S1 E20L &&& 0x01294845#32) _ (s1Mask19_0a_eq (S1 E20L)),
          ← hreassoc] at hstep19
      exact zcf_mod19_refutes_s17_nonneg_0a
        ((S1 E20L).getLsbD 0) ((S1 E20L).getLsbD 2) ((S1 E20L).getLsbD 6)
        ((S1 E20L).getLsbD 11) ((S1 E20L).getLsbD 14) ((S1 E20L).getLsbD 16)
        (E20L.getLsbD 6) s17p hstep19
  cases h18 : E18.getLsbD 17 <;> cases h19 : E19L.getLsbD 17
  · exact absurd (hrefute false (by rw [h18, h19]; decide)) id
  · exact ⟨rfl, rfl⟩
  · exact absurd (hrefute true  (by rw [h18, h19]; decide)) id
  · exact absurd (hrefute false (by rw [h18, h19]; decide)) id

/-- **Theorem 3C (Exact Step-19 Bit-17 `Zcf = 0` Trap & Unlock Condition):**
    When `E18[16] = false` (forced by `dCh19` on `rotl1_unB01`) and `A18 = E18 + offA`
    satisfies `A18[17] = A17[17]` (forced by `dMaj19[17] = 0`):
    if `offA[16] = false ∧ A17[17] ≠ offA[17]`, then `E18[17] = true` unconditionally —
    refuting BOTH dual-ZC `Zcf` branches! Hence `offA[16] = true ∨ A17[17] = offA[17]`
    is an EXACT necessary condition for `Zcf > 0` on `rotl1_unB01`. -/
theorem b31_zcf_bit17_trap_refutes_zcf
    (E20L E19L E18 offA A17 : BitVec 32)
    (he18_16 : E18.getLsbD 16 = false)
    (ha18_17 : (E18 + offA).getLsbD 17 = A17.getLsbD 17)
    (hzc : (E20L + D_E20_NEGZ) ^^^ E20L = 0x06020000#32 ∨
           (E20L + D_E20_NEGZ) ^^^ E20L = 0x0a020000#32)
    (hx19 : (E19L + D_E19_B31) ^^^ E19L = 0x00100040#32)
    (hstep21 : DE17_ROTL1 + (S1 (E20L + D_E20_NEGZ) - S1 E20L) +
               (Ch (E20L + D_E20_NEGZ) (E19L + D_E19_B31) E18 - Ch E20L E19L E18) = 0#32) :
    offA.getLsbD 16 = true ∨ A17.getLsbD 17 = offA.getLsbD 17 := by
  have ⟨he18_17, _⟩ := b31_zcf_step21_forces_e18_bit17_zero E20L E19L E18 hzc hx19 hstep21
  cases hoff16 : offA.getLsbD 16
  · right
    -- When E18[16] = false and offA[16] = false, (E18 % 2^17) + (offA % 2^17) < 2 * 2^16 = 2^17,
    -- so carry into bit 17 is ZERO!
    have he16_0 : E18.toNat % 2 ^ 17 < 2 ^ 16 := by
      have hdiv := bv32_getLsbD_false_div_mod E18 16 he18_16
      omega
    have ho16_0 : offA.toNat % 2 ^ 17 < 2 ^ 16 := by
      have hdiv := bv32_getLsbD_false_div_mod offA 16 hoff16
      omega
    have hbit17 : (E18 + offA).getLsbD 17 = (E18.getLsbD 17 ^^ offA.getLsbD 17) := by
      rw [bv32_getLsbD_eq_testBit, bv32_getLsbD_eq_testBit, bv32_getLsbD_eq_testBit, BitVec.toNat_add]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have h1 := E18.isLt; have h2 := offA.isLt
      have hdiv : ((E18.toNat + offA.toNat) % 2 ^ 32) / 2 ^ 17 % 2 =
                  (E18.toNat / 2 ^ 17 + offA.toNat / 2 ^ 17) % 2 := by omega
      rw [hdiv]
      have ha : E18.toNat / 2 ^ 17 % 2 = 0 ∨ E18.toNat / 2 ^ 17 % 2 = 1 := by omega
      have hb : offA.toNat / 2 ^ 17 % 2 = 0 ∨ offA.toNat / 2 ^ 17 % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] <;> omega
    rw [hbit17, he18_17, Bool.false_xor] at ha18_17
    exact ha18_17.symm
  · left; rfl

/-- **Theorem 3D (Exact Bit-26 Asymmetry Between `xA16 = 0x06020000` and `0x0a020000`):**
    At Step 19 (`dA18 = 0x80000000`, `dA17 = 0`):
    1. When `xA16 = 0x06020000#32` (bit 26 active in `A16`), `Maj(A18, A17, A16R)[26] = Maj(A18, A17, A16L)[26]`
       holds IF AND ONLY IF `A18[26] = A17[26]` (directly coupling `A17[26]` to `A18[26]`).
    2. When `xA16 = 0x0a020000#32` (bit 26 inactive in `A16`), `Maj(A18, A17, A16R)[26] = Maj(A18, A17, A16L)[26]`
       holds IDENTICALLY regardless of `A17[26]` (explaining why `offA[16] = 1 ∨ A17[17] = offA[17]`
       is the true exact `Zcf` unlock gate on `rotl1_unB01` rather than the empirical `A17[26] = 0` guard). -/
theorem b31_zcf_bit26_xA16_06_vs_0a (A18 A17 A16L A16R : BitVec 32) :
    (A16R ^^^ A16L = 0x06020000#32 →
      ((Maj (A18 + 0x80000000#32) A17 A16R).getLsbD 26 = (Maj A18 A17 A16L).getLsbD 26 ↔
        A18.getLsbD 26 = A17.getLsbD 26)) ∧
    (A16R ^^^ A16L = 0x0a020000#32 →
      (Maj (A18 + 0x80000000#32) A17 A16R).getLsbD 26 = (Maj A18 A17 A16L).getLsbD 26) := by
  have h18_26 : (A18 + 0x80000000#32).getLsbD 26 = A18.getLsbD 26 := by
    have hmod : (A18 + 0x80000000#32).toNat % 2 ^ 31 = A18.toNat % 2 ^ 31 := by
      rw [BitVec.toNat_add]
      have h8 : (0x80000000#32).toNat = 2 ^ 31 := by decide
      have hlt := A18.isLt; omega
    exact (bv32_mod_pow_iff 31 (by omega) _ _).mp hmod 26 (by omega)
  constructor
  · intro hx
    have h26 : (A16R ^^^ A16L).getLsbD 26 = true := by rw [hx]; decide
    simp only [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, h18_26] at h26 ⊢
    revert h26
    cases A18.getLsbD 26 <;> cases A17.getLsbD 26 <;>
      cases A16R.getLsbD 26 <;> cases A16L.getLsbD 26 <;> simp
  · intro hx
    have h26 : (A16R ^^^ A16L).getLsbD 26 = false := by rw [hx]; decide
    simp only [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, h18_26] at h26 ⊢
    revert h26
    cases A18.getLsbD 26 <;> cases A17.getLsbD 26 <;>
      cases A16R.getLsbD 26 <;> cases A16L.getLsbD 26 <;> simp

-- ============================================================================
-- FAMILY 4: `b = 31 v6` 4-Plane Zero-Borrow Super-Sharing &
--           25-Bit Bit-30 Twin `S15`-Sharing Soundness
--   (`b31_v6_4plane_lo5_invariant`, `b31_v6_4plane_f9_ok_sound`,
--    `b31_v6_twin_y25_invariant`, `b31_v6_bit30_twin_s15_sound`)
-- ============================================================================

def f9_ok_b31 (w : BitVec 32) : Bool :=
  (s0 (w + 0xef002000#32) - s0 w) == 0x06020000#32

/-- Exact `pat_wire_b31(idx11)` from `emit_s15_b31_v6.cpp`. -/
def pat_wire_b31 (idx11 : BitVec 11) : BitVec 32 :=
  let i32 : BitVec 32 := idx11.zeroExtend 32
  0xfff81c0f#32 |||
    (((i32 >>> 8) &&& 7#32) <<< 4) |||
    ((i32 &&& 7#32) <<< 7) |||
    (((i32 >>> 3) &&& 0x1f#32) <<< 14)

/-- Exact 8-bit `pB_b31(PAR)` subspace condition from `emit_s15_b31_v6.cpp`:
    `FIXED_ZERO_B = {10, 13, 19, 24, 28}` (`0x11082400#32`),
    `B[2] ^^ B[30] = par`, `B[3] ^^ B[20] = true`, `B[11] = B[0]`. -/
def inPB_b31 (par : Bool) (B : BitVec 32) : Prop :=
  B &&& 0x11082400#32 = 0#32 ∧
  (B.getLsbD 2 ^^ B.getLsbD 30) = par ∧
  (B.getLsbD 3 ^^ B.getLsbD 20) = true ∧
  B.getLsbD 11 = B.getLsbD 0

/-- 25-bit `S15` input `Y25(x) = (x >>> 5) &&& 0x01FFFFFF#32` (bits `5..29`, `B_HI = 29`). -/
def Y25 (x : BitVec 32) : BitVec 32 :=
  (x >>> 5) &&& 0x01FFFFFF#32

/-- **Theorem 4A (Exact 4-Plane `(b31, b30)` Low-5 Invariance):**
    For ALL `x : BitVec 32` and ALL 4 plane masks
    `pm ∈ {0x00000000, 0x80000000, 0x40000000, 0xC0000000}`,
    flipping bits `{30, 31}` has ZERO effect on the low 5 bits (`&&& 0x1F#32`)
    of `x`, `S0 x`, or `S1 x`. Hence one Stage-1 call feeds all 4 planes. -/
theorem b31_v6_4plane_lo5_invariant (x pm : BitVec 32)
    (hpm : pm = 0x00000000#32 ∨ pm = 0x80000000#32 ∨
           pm = 0x40000000#32 ∨ pm = 0xC0000000#32) :
    (x ^^^ pm) &&& 0x1F#32 = x &&& 0x1F#32 ∧
    S0 (x ^^^ pm) &&& 0x1F#32 = S0 x &&& 0x1F#32 ∧
    S1 (x ^^^ pm) &&& 0x1F#32 = S1 x &&& 0x1F#32 := by
  have h1 : pm &&& 0x1F#32 = 0#32 := by rcases hpm with rfl | rfl | rfl | rfl <;> decide
  have h2 : S0 pm &&& 0x1F#32 = 0#32 := by rcases hpm with rfl | rfl | rfl | rfl <;> decide
  have h3 : S1 pm &&& 0x1F#32 = 0#32 := by rcases hpm with rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rw [bv_and_xor_distrib_right, h1, BitVec.xor_zero]
  · rw [S0_xor, bv_and_xor_distrib_right, h2, BitVec.xor_zero]
  · rw [S1_xor, bv_and_xor_distrib_right, h3, BitVec.xor_zero]

private theorem pat_wire_fixed_bits (idx11 : BitVec 11) :
    let pw := pat_wire_b31 idx11
    pw.toNat % 16 = 15 ∧
    (pw.toNat / 2 ^ 10) % 16 = 7 ∧
    (pw.toNat / 2 ^ 19) % 2 ^ 11 = 2 ^ 11 - 1 ∧
    pw.getLsbD 30 = true := by
  dsimp only
  let pw := pat_wire_b31 idx11
  have hfixed : ∀ i, (i < 4 ∨ (10 ≤ i ∧ i ≤ 12) ∨ (19 ≤ i ∧ i ≤ 30)) → pw.getLsbD i = true := by
    intro i hi
    unfold pw pat_wire_b31
    simp only [BitVec.getLsbD_or]
    have hm : (0xfff81c0f#32).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
             i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨
             i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hm]; simp
  have hb13 : pw.getLsbD 13 = false := by
    unfold pw pat_wire_b31
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
               show (13 : Nat) < 32 by omega, decide_true, Bool.true_and]
    have h0 : (0xfff81c0f#32).getLsbD 13 = false := by decide
    have h1 : (7#32).getLsbD (13 - 4) = false := by decide
    have h2 : (7#32).getLsbD (13 - 7) = false := by decide
    rw [h0, h1, h2]; simp
  refine ⟨?_, ?_, ?_, hfixed 30 (by omega)⟩
  · apply Nat.eq_of_testBit_eq; intro k
    rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
    by_cases hk : k < 4
    · have hd : decide (k < 4) = true := decide_eq_true hk
      have h15 : (15 : Nat).testBit k = true := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      rw [hd, Bool.true_and, h15]; exact hfixed k (Or.inl hk)
    · have hd : decide (k < 4) = false := decide_eq_false hk
      have h15 : (15 : Nat).testBit k = false := by
        have : (15 : Nat) = 2 ^ 4 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hk
      rw [hd, Bool.false_and, h15]
  · apply Nat.eq_of_testBit_eq; intro k
    rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hk : k < 4
    · have hd : decide (k < 4) = true := decide_eq_true hk
      rw [hd, Bool.true_and]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact hfixed 10 (by omega)
      · exact hfixed 11 (by omega)
      · exact hfixed 12 (by omega)
      · exact hb13
    · have hd : decide (k < 4) = false := decide_eq_false hk
      have h7 : (7 : Nat).testBit k = false := by
        have : (7 : Nat) = 2 ^ 3 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
      rw [hd, Bool.false_and, h7]
  · apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 11
    · have hd : decide (k < 11) = true := decide_eq_true hk
      rw [hd, Bool.true_and]
      exact hfixed (k + 19) (by omega)
    · have hd : decide (k < 11) = false := decide_eq_false hk
      rw [hd, Bool.false_and]

/-- **Theorem 4B (Universal 4-Plane `PAR = 0/1` Zero-Borrow `f9_ok_b31` Soundness):**
    For ALL `idx11 : BitVec 11`, ALL `par : Bool`, ALL `B : BitVec 32` in the 8-bit
    `pB_b31(par)` subspace, and BOTH plane masks belonging to `par`
    (`0x00000000, 0x80000000` for `par = false`; `0x40000000, 0xC0000000` for `par = true`):
      `f9_ok_b31 ((pat_wire_b31 idx11 ^^^ pm) - B) = true`
    UNIVERSALLY (across all `2^11 × 2^24` pairs with zero sampling!). -/
theorem b31_v6_4plane_f9_ok_sound
    (idx11 : BitVec 11) (par : Bool) (B pm : BitVec 32)
    (hB : inPB_b31 par B)
    (hpm : (par = false ∧ (pm = 0x00000000#32 ∨ pm = 0x80000000#32)) ∨
           (par = true  ∧ (pm = 0x40000000#32 ∨ pm = 0xC0000000#32))) :
    f9_ok_b31 ((pat_wire_b31 idx11 ^^^ pm) - B) = true := by
  let pw0 := pat_wire_b31 idx11
  let pw  := pw0 ^^^ pm
  let w   := pw - B
  have ⟨hlo4, hmid10, hhi19, hp30⟩ := pat_wire_fixed_bits idx11
  change pw0.toNat % 16 = 15 at hlo4
  change (pw0.toNat / 2 ^ 10) % 16 = 7 at hmid10
  change (pw0.toNat / 2 ^ 19) % 2 ^ 11 = 2 ^ 11 - 1 at hhi19
  change pw0.getLsbD 30 = true at hp30
  have hpm_mod30 : pm.toNat % 2 ^ 30 = 0 := by
    rcases hpm with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> decide
  have hpm_30 : pm.getLsbD 30 = par := by
    rcases hpm with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hpw_mod30 : pw.toNat % 2 ^ 30 = pw0.toNat % 2 ^ 30 := by
    apply (bv32_mod_pow_iff 30 (by omega) pw pw0).mpr
    intro i hi
    have hpm_i : pm.getLsbD i = false := by
      have := (bv32_mod_pow_iff 30 (by omega) pm 0#32).mp (by simpa using hpm_mod30) i hi
      simpa using this
    simp [pw, BitVec.getLsbD_xor, hpm_i]
  have hpw_30 : pw.getLsbD 30 = !par := by
    rw [show pw = pw0 ^^^ pm from rfl, BitVec.getLsbD_xor, hp30, hpm_30]
    cases par <;> rfl
  -- Extract the 5 FIXED_ZERO_B bits of B: {10, 13, 19, 24, 28}
  have hBfz : ∀ k, (k = 10 ∨ k = 13 ∨ k = 19 ∨ k = 24 ∨ k = 28) → B.getLsbD k = false := by
    intro k hk
    have hb := congrArg (fun v => v.getLsbD k) hB.1
    have hm : (0x11082400#32).getLsbD k = true := by
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm] using hb
  have hB10 := hBfz 10 (by omega)
  have hB13 := hBfz 13 (by omega)
  have hB19 := hBfz 19 (by omega)
  have hB24 := hBfz 24 (by omega)
  have hB28 := hBfz 28 (by omega)
  -- 1) Bits 0..3: pw % 16 = 15 => w % 16 = 15 - B % 16 => w[k] = !B[k] for k < 4
  have hw_lo4 : ∀ k, k < 4 → w.getLsbD k = !B.getLsbD k := by
    have hw16 : w.toNat % 16 = 15 - B.toNat % 16 := by
      rw [show w = pw - B from rfl, BitVec.toNat_sub]
      have hpw16 : pw.toNat % 16 = 15 := by omega
      have h1 := pw.isLt; have h2 := B.isLt; omega
    intro k hk
    have htb : w.toNat.testBit k = (15 - B.toNat % 16).testBit k := by
      have h := congrArg (fun n => n.testBit k) hw16
      rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow] at h
      have hd : decide (k < 4) = true := decide_eq_true hk
      simpa [hd] using h
    have hcomp : ∀ n : Nat, n < 16 → ∀ j : Nat, j < 4 → (15 - n).testBit j = !n.testBit j := by
      intro n hn j hj
      have : ∀ x : Fin 16, ∀ y : Fin 4, (15 - x.val).testBit y.val = !x.val.testBit y.val := by decide
      exact this ⟨n, hn⟩ ⟨j, hj⟩
    rw [bv32_getLsbD_eq_testBit, htb, hcomp (B.toNat % 16) (Nat.mod_lt _ (by decide)) k hk,
        show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
    have hd : decide (k < 4) = true := decide_eq_true hk
    simp [hd, BitVec.getLsbD]
  have hw0 := hw_lo4 0 (by omega)
  have hw2 := hw_lo4 2 (by omega)
  have hw3 := hw_lo4 3 (by omega)
  -- 2) Bits 10..13: pw[10..13] = 0111, B[10] = 0, B[13] = 0 => zero borrow at bit 11..13!
  --    Thus w[11] = !B[11] and w[13] = false!
  have hB10_0 := bv32_getLsbD_false_div_mod B 10 hB10
  have hB13_0 := bv32_getLsbD_false_div_mod B 13 hB13
  have hw11 : w.getLsbD 11 = !B.getLsbD 11 := by
    rw [bv32_getLsbD_eq_testBit, bv32_getLsbD_eq_testBit,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rw [show w = pw - B from rfl, BitVec.toNat_sub]
    have hpw10 : (pw.toNat / 2 ^ 10) % 16 = 7 := by omega
    have h1 := pw.isLt; have h2 := B.isLt
    have hb11 : (B.toNat / 2 ^ 11) % 2 = 0 ∨ (B.toNat / 2 ^ 11) % 2 = 1 := by omega
    rcases hb11 with h0 | h1b
    · have : ((2 ^ 32 - B.toNat + pw.toNat) % 2 ^ 32) / 2 ^ 11 % 2 = 1 := by omega
      simp [h0, this]
    · have : ((2 ^ 32 - B.toNat + pw.toNat) % 2 ^ 32) / 2 ^ 11 % 2 = 0 := by omega
      simp [h1b, this]
  have hw13 : w.getLsbD 13 = false := by
    rw [bv32_getLsbD_eq_testBit, Nat.testBit_eq_decide_div_mod_eq,
        show w = pw - B from rfl, BitVec.toNat_sub]
    have hpw10 : (pw.toNat / 2 ^ 10) % 16 = 7 := by omega
    have h1 := pw.isLt; have h2 := B.isLt
    have : ((2 ^ 32 - B.toNat + pw.toNat) % 2 ^ 32) / 2 ^ 13 % 2 = 0 := by omega
    simp [this]
  -- 3) Bits 19..29 & bit 30: pw[19..29] = ALL 1s (2^11 - 1), B[19] = 0 =>
  --    borrow out of bit 19 is 0, AND borrow out of bit 29 (into bit 30) is 0!
  --    Hence w[20..29] = !B[20..29], AND w[30] = pw[30] ^^ B[30]!
  have hB19_0 := bv32_getLsbD_false_div_mod B 19 hB19
  have hpw19 : (pw.toNat / 2 ^ 19) % 2 ^ 11 = 2 ^ 11 - 1 := by omega
  have hw_20_29 : (w.toNat / 2 ^ 20) % 2 ^ 10 = 2 ^ 10 - 1 - (B.toNat / 2 ^ 20) % 2 ^ 10 := by
    rw [show w = pw - B from rfl, BitVec.toNat_sub]
    have h1 := pw.isLt; have h2 := B.isLt
    omega
  have hw_bit_20_29 : ∀ k, 20 ≤ k → k ≤ 29 → w.getLsbD k = !B.getLsbD k := by
    intro k hk1 hk2
    have htb := congrArg (fun n => n.testBit (k - 20)) hw_20_29
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at htb
    have hd : decide (k - 20 < 10) = true := decide_eq_true (by omega)
    have hidx : k - 20 + 20 = k := by omega
    rw [hd, Bool.true_and, hidx] at htb
    have hcomp : ∀ n : Nat, n < 2 ^ 10 → ∀ j : Nat, j < 10 →
        (2 ^ 10 - 1 - n).testBit j = !n.testBit j := by
      intro n hn j hj
      have hsub_add : (2 ^ 10 - 1 - n) + n = 2 ^ 10 - 1 := by omega
      have hdisj : (2 ^ 10 - 1 - n) &&& n = 0 := by
        -- Actually even cleaner: 2^10 - 1 - n = n ^^^ (2^10 - 1) for n < 2^10!
        have hxor : ∀ a : Nat, a < 2 ^ 10 → a &&& (2 ^ 10 - 1 - a) = 0 := by
          intro a ha
          -- Prove by induction on m = 10? Or testBit directly on 1024?
          -- Better: prove for ALL w : Nat by BitVec 10!
          have hbv : (BitVec.ofNat 10 a) &&& (~~~(BitVec.ofNat 10 a)) = 0#10 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
          have hnot : (~~~(BitVec.ofNat 10 a)).toNat = 2 ^ 10 - 1 - a := by
            rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
          have ht := congrArg BitVec.toNat hbv
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hnot] at ht
          simpa using ht
        rw [Nat.and_comm]; exact hxor n hn
      have hxor_eq : (2 ^ 10 - 1 - n) ^^^ n = 2 ^ 10 - 1 := by
        rw [nat_xor_eq_add_of_and_eq_zero _ _ hdisj, hsub_add]
      have hjtb := congrArg (fun x => x.testBit j) hxor_eq
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hj] at hjtb
      revert hjtb
      cases (2 ^ 10 - 1 - n).testBit j <;> cases n.testBit j <;> simp
    rw [bv32_getLsbD_eq_testBit, htb, hcomp _ (Nat.mod_lt _ (by decide)) (k - 20) (by omega),
        Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hd, Bool.true_and, hidx]
    rfl
  have hw20 := hw_bit_20_29 20 (by omega) (by omega)
  have hw24 : w.getLsbD 24 = true := by rw [hw_bit_20_29 24 (by omega) (by omega), hB24]; rfl
  have hw28 : w.getLsbD 28 = true := by rw [hw_bit_20_29 28 (by omega) (by omega), hB28]; rfl
  -- Bit 30: since B % 2^30 <= pw % 2^30 (no borrow into bit 30!), w[30] = pw[30] ^^ B[30]!
  have hnob30 : B.toNat % 2 ^ 30 ≤ pw.toNat % 2 ^ 30 := by
    have h1 := pw.isLt; have h2 := B.isLt; omega
  have hw30 : w.getLsbD 30 = (pw.getLsbD 30 ^^ B.getLsbD 30) := by
    rw [bv32_getLsbD_eq_testBit, bv32_getLsbD_eq_testBit, bv32_getLsbD_eq_testBit,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        show w = pw - B from rfl, BitVec.toNat_sub]
    have h1 := pw.isLt; have h2 := B.isLt
    have hp30d : pw.toNat / 2 ^ 30 % 2 = 0 ∨ pw.toNat / 2 ^ 30 % 2 = 1 := by omega
    have hb30d : B.toNat / 2 ^ 30 % 2 = 0 ∨ B.toNat / 2 ^ 30 % 2 = 1 := by omega
    rcases hp30d with hp0 | hp1 <;> rcases hb30d with hb0 | hb1
    · have : ((2 ^ 32 - B.toNat + pw.toNat) % 2 ^ 32) / 2 ^ 30 % 2 = 0 := by omega
      simp [hp0, hb0, this]
    · have : ((2 ^ 32 - B.toNat + pw.toNat) % 2 ^ 32) / 2 ^ 30 % 2 = 1 := by omega
      simp [hp0, hb1, this]
    · have : ((2 ^ 32 - B.toNat + pw.toNat) % 2 ^ 32) / 2 ^ 30 % 2 = 1 := by omega
      simp [hp1, hb0, this]
    · have : ((2 ^ 32 - B.toNat + pw.toNat) % 2 ^ 32) / 2 ^ 30 % 2 = 0 := by omega
      simp [hp1, hb1, this]
  -- 4) Exact zero-carry addition w + 0xef002000 = w ^^^ 0x11002000:
  have hw_and_11 : w &&& 0x11002000#32 = 0x11000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    have hc : i = 13 ∨ i = 24 ∨ i = 28 ∨ (i ≠ 13 ∧ i ≠ 24 ∧ i ≠ 28) := by omega
    rcases hc with rfl | rfl | rfl | ⟨n13, n24, n28⟩
    · rw [hw13]; decide
    · rw [hw24]; decide
    · rw [hw28]; decide
    · have hm1 : (0x11002000#32).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
               i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
               i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hm2 : (0x11000000#32).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
               i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
               i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hm1, hm2]; simp
  have hw_add : w + 0xef002000#32 = w ^^^ 0x11002000#32 := by
    have hsub := bv_xor_sub_eq_mask_sub_two_and w 0x11002000#32
    rw [hw_and_11] at hsub
    have hconst : 0x11002000#32 - 2#32 * 0x11000000#32 = 0xef002000#32 := by decide
    rw [hconst] at hsub
    exact (bv_sub_eq_of_add w (w ^^^ 0x11002000#32) 0xef002000#32 hsub).symm
  -- 5) Evaluate s0(w) at bits {17, 25, 27} = support of s0(0x11002000) = 0x0A020000:
  have hs0_17 : (s0 w).getLsbD 17 = false := by
    unfold s0
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rotr_getLsbD _ 7 17 (by omega) (by omega),
        bv32_rotr_getLsbD _ 18 17 (by omega) (by omega), BitVec.getLsbD_ushiftRight]
    change (w.getLsbD 24 ^^ w.getLsbD 3 ^^ w.getLsbD 20) = false
    rw [hw24, hw3, hw20]
    have h320 := hB.2.2.1
    revert h320
    cases B.getLsbD 3 <;> cases B.getLsbD 20 <;> simp
  have hs0_25 : (s0 w).getLsbD 25 = true := by
    unfold s0
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rotr_getLsbD _ 7 25 (by omega) (by omega),
        bv32_rotr_getLsbD _ 18 25 (by omega) (by omega), BitVec.getLsbD_ushiftRight]
    change (w.getLsbD 0 ^^ w.getLsbD 11 ^^ w.getLsbD 28) = true
    rw [hw0, hw11, hw28, hB.2.2.2]
    cases B.getLsbD 0 <;> rfl
  have hs0_27 : (s0 w).getLsbD 27 = false := by
    unfold s0
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv32_rotr_getLsbD _ 7 27 (by omega) (by omega),
        bv32_rotr_getLsbD _ 18 27 (by omega) (by omega), BitVec.getLsbD_ushiftRight]
    change (w.getLsbD 2 ^^ w.getLsbD 13 ^^ w.getLsbD 30) = false
    rw [hw2, hw13, hw30, hpw_30]
    have h230 := hB.2.1
    revert h230
    cases par <;> cases B.getLsbD 2 <;> cases B.getLsbD 30 <;> simp
  have hs0_and : s0 w &&& 0x0A020000#32 = 0x02000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    have hc : i = 17 ∨ i = 25 ∨ i = 27 ∨ (i ≠ 17 ∧ i ≠ 25 ∧ i ≠ 27) := by omega
    rcases hc with rfl | rfl | rfl | ⟨n17, n25, n27⟩
    · rw [hs0_17]; decide
    · rw [hs0_25]; decide
    · rw [hs0_27]; decide
    · have hm1 : (0x0A020000#32).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
               i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨ i = 19 ∨
               i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 26 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hm2 : (0x02000000#32).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
               i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨ i = 19 ∨
               i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 26 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hm1, hm2]; simp
  unfold f9_ok_b31
  change (s0 (w + 0xef002000#32) - s0 w == 0x06020000#32) = true
  have hs0c : s0 0x11002000#32 = 0x0A020000#32 := by decide
  rw [hw_add, s0_xor, hs0c, bv_xor_sub_eq_mask_sub_two_and, hs0_and]
  decide

private theorem bv32_and_3fff_toNat (x : BitVec 32) :
    (x &&& 0x3FFFFFFF#32).toNat = x.toNat % 2 ^ 30 := by
  have hm : (0x3FFFFFFF#32).toNat = 2 ^ 30 - 1 := by decide
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_and_1f_toNat (x : BitVec 32) :
    (x &&& 0x1F#32).toNat = x.toNat % 2 ^ 5 := by
  have hm : (0x1F#32).toNat = 2 ^ 5 - 1 := by decide
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem Y25_toNat (x : BitVec 32) :
    (Y25 x).toNat = (x.toNat % 2 ^ 30) / 2 ^ 5 := by
  unfold Y25
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  change ((x >>> 5) &&& 0x01FFFFFF#32).getLsbD k = (decide (k + 5 < 30) && x.getLsbD (k + 5))
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hk : k < 25
  · have hd : decide (k + 5 < 30) = true := decide_eq_true (by omega)
    have hm : (0x01FFFFFF#32).getLsbD k = true := by
      have hm25 : (0x01FFFFFF#32).toNat = 2 ^ 25 - 1 := by decide
      change (0x01FFFFFF#32).toNat.testBit k = true
      rw [hm25, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
    rw [hd, Bool.true_and, hm, Bool.and_true, Nat.add_comm]
  · have hd : decide (k + 5 < 30) = false := decide_eq_false (by omega)
    have hm : (0x01FFFFFF#32).getLsbD k = false := by
      have hm25 : (0x01FFFFFF#32).toNat = 2 ^ 25 - 1 := by decide
      change (0x01FFFFFF#32).toNat.testBit k = false
      rw [hm25, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hk
    rw [hd, Bool.false_and, hm, Bool.and_false]

/-- **Theorem 4C (Universal 25-Bit Twin `Y25` Invariance Across All 4 Top-2-Bit Completions):**
    For ALL `Xv, f0 : BitVec 32` and ALL 4 top-2-bit masks
    `q ∈ {0#32, 0x40000000#32, 0x80000000#32, 0xC0000000#32}` (specifically BOTH `f0`
    and its Bit-30 Twin `f0 ^^^ 0x40000000#32`), the low-5 residue and the 25-bit `S15`
    input `Y25` are 100% IDENTICAL:
      `Y25 (Xv - (f0 ^^^ q)) = Y25 (Xv - f0) = Y25 (Xv - (f0 &&& 0x3FFFFFFF#32))`. -/
theorem b31_v6_twin_y25_invariant (Xv f0 q : BitVec 32)
    (hq : q = 0x00000000#32 ∨ q = 0x40000000#32 ∨
          q = 0x80000000#32 ∨ q = 0xC0000000#32) :
    let f0_30 := f0 &&& 0x3FFFFFFF#32
    ((Xv - (f0 ^^^ q)) &&& 0x3FFFFFFF#32) = ((Xv - f0_30) &&& 0x3FFFFFFF#32) ∧
    Y25 (Xv - (f0 ^^^ q)) = Y25 (Xv - f0_30) ∧
    ((Xv - (f0 ^^^ q)) &&& 0x1F#32) = ((Xv - f0_30) &&& 0x1F#32) := by
  dsimp only
  have hmod_fq : (f0 ^^^ q).toNat % 2 ^ 30 = (f0 &&& 0x3FFFFFFF#32).toNat % 2 ^ 30 := by
    apply (bv32_mod_pow_iff 30 (by omega) _ _).mpr
    intro i hi
    have hqi : q.getLsbD i = false := by
      have hqm : q.toNat % 2 ^ 30 = 0 := by rcases hq with rfl | rfl | rfl | rfl <;> decide
      have := (bv32_mod_pow_iff 30 (by omega) q 0#32).mp (by simpa using hqm) i hi
      simpa using this
    have hmi : (0x3FFFFFFF#32).getLsbD i = true := by
      have hm30 : (0x3FFFFFFF#32).toNat = 2 ^ 30 - 1 := by decide
      change (0x3FFFFFFF#32).toNat.testBit i = true
      rw [hm30, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    simp [BitVec.getLsbD_xor, BitVec.getLsbD_and, hqi, hmi]
  have hdiff30 : (Xv - (f0 ^^^ q)).toNat % 2 ^ 30 = (Xv - (f0 &&& 0x3FFFFFFF#32)).toNat % 2 ^ 30 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    have h1 := Xv.isLt; have h2 := (f0 ^^^ q).isLt; have h3 := (f0 &&& 0x3FFFFFFF#32).isLt
    omega
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [bv32_and_3fff_toNat, bv32_and_3fff_toNat, hdiff30]
  · apply BitVec.eq_of_toNat_eq; rw [Y25_toNat, Y25_toNat, hdiff30]
  · apply BitVec.eq_of_toNat_eq; rw [bv32_and_1f_toNat, bv32_and_1f_toNat]; omega

/-- **MAIN THEOREM 4 (`b31_v6_bit30_twin_s15_sound`):**
    Exact Universal Soundness & Completeness of `b = 31 v6` 25-Bit Bit-30 Twin
    `S15`-Sharing + 4-Plane `PAR = 0/1` Zero-Borrow Reduction over `BitVec 32`:
    Let `f0_30 = f0 &&& 0x3FFFFFFF#32`, `x32 = Xv - f0_30`, `df32 = (s0 u - u) - x32`,
    and `fib = f0_30 - df32` (exact `handle_true_claw` code from `BLUEPRINT_V55_B31_V6.md`).
    Whenever `u` satisfies low-5 zero-borrow `((s0 u ^^^ u) &&& 0x1F#32 = 0#32)` and
    `(Xv - f0_30) &&& 0x1F#32 = 0#32`:
    1. **Exact 25-Bit Reduction:**
       `(df32 &&& 0x3FFFFFFF#32 = 0#32) ↔ Y25 (s0 u - u) = Y25 (Xv - f0_30)`
       (which equals `Y25 (Xv - (f0 ^^^ 0x40000000#32))` for its Bit-30 Twin!).
    2. **Zero False Positives (Soundness):**
       `df32 &&& 0x3FFFFFFF#32 = 0#32` implies BOTH the exact 32-bit claw
       `Xv - fib = s0 u - u` AND `fib &&& 0x3FFFFFFF#32 = f0_30` (so `fib` is one of
       the 4 top-2-bit completions covering BOTH Bit-30 twins `{f0, f0 ^^^ 0x40000000}`).
    3. **Zero False Negatives (Completeness):**
       For ANY `fib'` with `fib' &&& 0x3FFFFFFF#32 = f0_30` satisfying `Xv - fib' = s0 u - u`,
       we have `Y25 (s0 u - u) = Y25 (Xv - f0_30)`, `df32 &&& 0x3FFFFFFF#32 = 0#32`,
       and `f0_30 - df32 = fib'` (exact 32-bit recovery!).
    4. **Combined 4-Plane `D_{B8,b5}(par)` `f9_ok_b31` Guarantee:**
       If additionally `inPB_b31 par (s0 u)`, then `f9_ok_b31 ((pat_wire_b31 idx11 ^^^ pm) - s0 u) = true`
       for ALL `idx11 : BitVec 11` and BOTH planes `pm` of `par`. -/
theorem b31_v6_bit30_twin_s15_sound
    (Xv f0 u : BitVec 32)
    (hlo_u : (s0 u ^^^ u) &&& 0x1F#32 = 0#32)
    (hlo_x : (Xv - (f0 &&& 0x3FFFFFFF#32)) &&& 0x1F#32 = 0#32) :
    let f0_30 := f0 &&& 0x3FFFFFFF#32
    let x32   := Xv - f0_30
    let df32  := (s0 u - u) - x32
    let fib   := f0_30 - df32
    -- (1) Exact 25-bit Y25 equivalence (shared by f0 and Bit-30 twin f0 ^^^ 0x40000000)
    ((df32 &&& 0x3FFFFFFF#32 = 0#32 ↔ Y25 (s0 u - u) = Y25 x32) ∧
     Y25 x32 = Y25 (Xv - (f0 ^^^ 0x40000000#32))) ∧
    -- (2) Soundness (0 FP): exact 32-bit claw & exact top-2-bit completion of f0_30
    (df32 &&& 0x3FFFFFFF#32 = 0#32 →
      Xv - fib = s0 u - u ∧
      fib &&& 0x3FFFFFFF#32 = f0_30 ∧
      (fib = f0_30 ∨ fib = f0_30 ^^^ 0x40000000#32 ∨
       fib = f0_30 ^^^ 0x80000000#32 ∨ fib = f0_30 ^^^ 0xC0000000#32)) ∧
    -- (3) Completeness (0 FN): ANY matching 32-bit twin completion is hit & recovered verbatim
    (∀ fib' : BitVec 32, fib' &&& 0x3FFFFFFF#32 = f0_30 → Xv - fib' = s0 u - u →
      Y25 (s0 u - u) = Y25 x32 ∧ df32 &&& 0x3FFFFFFF#32 = 0#32 ∧ fib = fib') ∧
    -- (4) Combined 4-plane f9_ok_b31 soundness on D_{B8,b5}(par)
    (∀ (par : Bool) (idx11 : BitVec 11) (pm : BitVec 32),
      inPB_b31 par (s0 u) →
      ((par = false ∧ (pm = 0x00000000#32 ∨ pm = 0x80000000#32)) ∨
       (par = true  ∧ (pm = 0x40000000#32 ∨ pm = 0xC0000000#32))) →
      f9_ok_b31 ((pat_wire_b31 idx11 ^^^ pm) - s0 u) = true) := by
  dsimp only
  let f0_30 := f0 &&& 0x3FFFFFFF#32
  let x32   := Xv - f0_30
  let df32  := (s0 u - u) - x32
  let fib   := f0_30 - df32
  -- From (s0 u ^^^ u) &&& 0x1F = 0, s0 u and u agree mod 32, so (s0 u - u) % 32 = 0!
  have hsu_lo5 : (s0 u - u).toNat % 32 = 0 := by
    have hmod5 : (s0 u).toNat % 2 ^ 5 = u.toNat % 2 ^ 5 := by
      apply (bv32_mod_pow_iff 5 (by omega) _ _).mpr
      intro i hi
      have hb := congrArg (fun v => v.getLsbD i) hlo_u
      have hm : (0x1F#32).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hm, Bool.and_true] at hb
      revert hb
      cases (s0 u).getLsbD i <;> cases u.getLsbD i <;> simp
    rw [BitVec.toNat_sub]
    have h1 := (s0 u).isLt; have h2 := u.isLt; omega
  have hx_lo5 : x32.toNat % 32 = 0 := by
    have h := congrArg BitVec.toNat hlo_x
    rw [bv32_and_1f_toNat] at h
    exact h
  -- Exact algebraic claw identity: Xv - fib = s0 u - u unconditionally!
  have hclaw_id : Xv - fib = s0 u - u := by
    simp only [fib, df32, x32, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have hr : Xv + (-f0_30 + ((s0 u + -u) + (-Xv + f0_30))) =
              (s0 u + -u) + ((Xv + -Xv) + (f0_30 + -f0_30)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero]
  -- Helper: (df32 &&& 0x3FFFFFFF = 0) ↔ (s0 u - u).toNat % 2^30 = x32.toNat % 2^30
  have hdf_iff_mod30 :
      df32 &&& 0x3FFFFFFF#32 = 0#32 ↔ (s0 u - u).toNat % 2 ^ 30 = x32.toNat % 2 ^ 30 := by
    constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      rw [bv32_and_3fff_toNat, show df32 = (s0 u - u) - x32 from rfl, BitVec.toNat_sub] at hn
      have h1 := (s0 u - u).isLt; have h2 := x32.isLt
      simp only [BitVec.toNat_ofNat] at hn; omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_3fff_toNat, show df32 = (s0 u - u) - x32 from rfl, BitVec.toNat_sub]
      have h1 := (s0 u - u).isLt; have h2 := x32.isLt
      simp only [BitVec.toNat_ofNat]; omega
  -- Helper: any x with x &&& 0x3FFFFFFF = f0_30 is one of the 4 top-2-bit completions of f0_30!
  have h4comp : ∀ z : BitVec 32, z &&& 0x3FFFFFFF#32 = f0_30 →
      z = f0_30 ∨ z = f0_30 ^^^ 0x40000000#32 ∨
      z = f0_30 ^^^ 0x80000000#32 ∨ z = f0_30 ^^^ 0xC0000000#32 := by
    intro z hz
    have hf30 : f0_30.getLsbD 30 = false := by
      have : (0x3FFFFFFF#32).getLsbD 30 = false := by decide
      rw [show f0_30 = f0 &&& 0x3FFFFFFF#32 from rfl, BitVec.getLsbD_and, this, Bool.and_false]
    have hf31 : f0_30.getLsbD 31 = false := by
      have : (0x3FFFFFFF#32).getLsbD 31 = false := by decide
      rw [show f0_30 = f0 &&& 0x3FFFFFFF#32 from rfl, BitVec.getLsbD_and, this, Bool.and_false]
    have hlo30 : ∀ i, i < 30 → z.getLsbD i = f0_30.getLsbD i := by
      intro i hi
      have hb := congrArg (fun v => v.getLsbD i) hz
      have hm : (0x3FFFFFFF#32).getLsbD i = true := by
        have hm30 : (0x3FFFFFFF#32).toNat = 2 ^ 30 - 1 := by decide
        change (0x3FFFFFFF#32).toNat.testBit i = true
        rw [hm30, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      simpa [BitVec.getLsbD_and, hm] using hb
    have hfinish : ∀ mask : BitVec 32,
        mask.toNat % 2 ^ 30 = 0 →
        mask.getLsbD 30 = z.getLsbD 30 →
        mask.getLsbD 31 = z.getLsbD 31 →
        z = f0_30 ^^^ mask := by
      intro mask hmlo hm30 hm31
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]
      by_cases h30 : i < 30
      · have hmi : mask.getLsbD i = false := by
          have := (bv32_mod_pow_iff 30 (by omega) mask 0#32).mp (by simpa using hmlo) i h30
          simpa using this
        rw [hlo30 i h30, hmi, Bool.xor_false]
      · have hc : i = 30 ∨ i = 31 := by omega
        rcases hc with rfl | rfl
        · rw [hf30, hm30, Bool.false_xor]
        · rw [hf31, hm31, Bool.false_xor]
    cases hz30 : z.getLsbD 30 <;> cases hz31 : z.getLsbD 31
    · left
      have := hfinish 0#32 (by decide) (by rw [hz30]; rfl) (by rw [hz31]; rfl)
      simpa using this
    · right; right; left
      exact hfinish 0x80000000#32 (by decide) (by rw [hz30]; decide) (by rw [hz31]; decide)
    · right; left
      exact hfinish 0x40000000#32 (by decide) (by rw [hz30]; decide) (by rw [hz31]; decide)
    · right; right; right
      exact hfinish 0xC0000000#32 (by decide) (by rw [hz30]; decide) (by rw [hz31]; decide)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hdf_iff_mod30]
    constructor
    · intro h30; apply BitVec.eq_of_toNat_eq; rw [Y25_toNat, Y25_toNat, h30]
    · intro hy25
      have hn := congrArg BitVec.toNat hy25
      rw [Y25_toNat, Y25_toNat] at hn
      change (s0 u - u).toNat % 2 ^ 30 / 2 ^ 5 = x32.toNat % 2 ^ 30 / 2 ^ 5 at hn
      omega
  · exact ((b31_v6_twin_y25_invariant Xv f0 0x40000000#32 (Or.inr (Or.inl rfl))).2.1).symm
  · intro hdf
    have hfib30 : fib &&& 0x3FFFFFFF#32 = f0_30 := by
      have hdf30 := congrArg BitVec.toNat hdf
      rw [bv32_and_3fff_toNat] at hdf30
      change df32.toNat % 2 ^ 30 = 0 at hdf30
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_3fff_toNat, show fib = f0_30 - df32 from rfl, BitVec.toNat_sub]
      have h1 := f0_30.isLt; have h2 := df32.isLt
      have hf30lt : f0_30.toNat < 2 ^ 30 := by
        rw [show f0_30 = f0 &&& 0x3FFFFFFF#32 from rfl, bv32_and_3fff_toNat]
        exact Nat.mod_lt _ (by decide)
      omega
    exact ⟨hclaw_id, hfib30, h4comp fib hfib30⟩
  · intro fib' hfib'30 hclaw'
    have hfib_eq : fib = fib' := by
      have h1 : Xv - fib = Xv - fib' := by rw [hclaw_id, hclaw']
      have h2 := congrArg (fun t => Xv - t) h1
      have hinv : ∀ a b : BitVec 32, a - (a - b) = b := by
        intro a b; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        have hr : a + (-a + b) = (a + -a) + b := by ac_rfl
        rw [hr, bv_add_neg_self, BitVec.zero_add]
      rw [hinv, hinv] at h2
      exact h2
    have hdf30 : df32 &&& 0x3FFFFFFF#32 = 0#32 := by
      have hsub : df32 = f0_30 - fib' := by
        rw [← hfib_eq]
        simp only [fib, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        have hr : f0_30 + (-f0_30 + df32) = (f0_30 + -f0_30) + df32 := by ac_rfl
        rw [hr, bv_add_neg_self, BitVec.zero_add]
      rw [hsub]
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_3fff_toNat, BitVec.toNat_sub]
      have hfn := congrArg BitVec.toNat hfib'30
      rw [bv32_and_3fff_toNat] at hfn
      change fib'.toNat % 2 ^ 30 = f0_30.toNat at hfn
      have hf30lt : f0_30.toNat < 2 ^ 30 := by
        rw [show f0_30 = f0 &&& 0x3FFFFFFF#32 from rfl, bv32_and_3fff_toNat]
        exact Nat.mod_lt _ (by decide)
      have h1 := f0_30.isLt; have h2 := fib'.isLt
      simp only [BitVec.toNat_ofNat]; omega
    have hy25 : Y25 (s0 u - u) = Y25 x32 := by
      have h30 := hdf_iff_mod30.mp hdf30
      apply BitVec.eq_of_toNat_eq; rw [Y25_toNat, Y25_toNat, h30]
    exact ⟨hy25, hdf30, hfib_eq⟩
  · intro par idx11 pm hB hpm
    exact b31_v6_4plane_f9_ok_sound idx11 par (s0 u) pm hB hpm

-- ============================================================================
-- FAMILY 5: `CORE_351 (b = 30)` Naive `A[4..6]` Double-Singularity Obstruction
--           & Exact `b = 30` vs `b = 31` Structural Asymmetry
--   (`fips_a4_a7_zero_dof_rigidity`,
--    `core351_b30_naive_double_singularity_obstruction`,
--    `core351_e8_gauge_shift_obstruction`,
--    `b30_vs_b31_bit30_carry_asymmetry`, `b30_e6_bit30_locks_fib_bit30`)
-- ============================================================================

/-- Exact unmodified FIPS-180-4 SHA-256 step relation at step `r` (`r ≥ 4`):
    there exists `T1` such that
      `A r = T1 + S0 (A (r - 1)) + Maj (A (r - 1)) (A (r - 2)) (A (r - 3))`
      `E r = A (r - 4) + T1`. -/
def FipsStep (A E : Nat → BitVec 32) (r : Nat) : Prop :=
  ∃ T1 : BitVec 32,
    A r = T1 + S0 (A (r - 1)) + Maj (A (r - 1)) (A (r - 2)) (A (r - 3)) ∧
    E r = A (r - 4) + T1

/-- Exact backward `A`-elimination recurrence of unmodified FIPS-180-4 SHA-256:
    `A (r - 4) = E r - A r + S0 (A (r - 1)) + Maj (A (r - 1)) (A (r - 2)) (A (r - 3))`. -/
theorem fips_step_prev_a (A E : Nat → BitVec 32) (r : Nat) (h : FipsStep A E r) :
    A (r - 4) = E r - A r + S0 (A (r - 1)) + Maj (A (r - 1)) (A (r - 2)) (A (r - 3)) := by
  obtain ⟨T1, hA, hE⟩ := h
  rw [hA, hE]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  let s := S0 (A (r - 1))
  let m := Maj (A (r - 1)) (A (r - 2)) (A (r - 3))
  have hr : (A (r - 4) + T1) + (-T1 + -s + -m) + s + m =
            A (r - 4) + ((T1 + -T1) + (s + -s) + (m + -m)) := by ac_rfl
  rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
      BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]

/-- Exact forward `A`-propagation identity of unmodified FIPS-180-4 SHA-256:
    `A r = E r - A (r - 4) + S0 (A (r - 1)) + Maj (A (r - 1)) (A (r - 2)) (A (r - 3))`. -/
theorem fips_step_fwd_a (A E : Nat → BitVec 32) (r : Nat) (h : FipsStep A E r) :
    A r = E r - A (r - 4) + S0 (A (r - 1)) + Maj (A (r - 1)) (A (r - 2)) (A (r - 3)) := by
  obtain ⟨T1, hA, hE⟩ := h
  rw [hA, hE]
  simp only [BitVec.sub_eq_add_neg]
  let s := S0 (A (r - 1))
  let m := Maj (A (r - 1)) (A (r - 2)) (A (r - 3))
  have hr : (A (r - 4) + T1) + -A (r - 4) + s + m =
            (T1 + s + m) + (A (r - 4) + -A (r - 4)) := by ac_rfl
  rw [hr, bv_add_neg_self, BitVec.add_zero]

/-- **Theorem 5A (Unmodified FIPS-180-4 Zero-DOF Backward Rigidity of `A[4..7]`):**
    In unmodified FIPS-180-4 SHA-256, fixing `(A[8..11], E[8..11])` leaves **0 DOF**
    in `A[4..7]`: any two FIPS-180-4 traces agreeing on `(A[8..11], E[8..11])`
    must have identical `A[7]`, `A[6]`, `A[5]`, and `A[4]`. -/
theorem fips_a4_a7_zero_dof_rigidity
    (A E A' E' : Nat → BitVec 32)
    (hF  : ∀ r, 8 ≤ r → r ≤ 11 → FipsStep A E r)
    (hF' : ∀ r, 8 ≤ r → r ≤ 11 → FipsStep A' E' r)
    (hA  : A' 8 = A 8 ∧ A' 9 = A 9 ∧ A' 10 = A 10 ∧ A' 11 = A 11)
    (hE  : E' 8 = E 8 ∧ E' 9 = E 9 ∧ E' 10 = E 10 ∧ E' 11 = E 11) :
    A' 7 = A 7 ∧ A' 6 = A 6 ∧ A' 5 = A 5 ∧ A' 4 = A 4 := by
  obtain ⟨hA8, hA9, hA10, hA11⟩ := hA
  obtain ⟨hE8, hE9, hE10, hE11⟩ := hE
  have h7 : A' 7 = A 7 := by
    have p  := fips_step_prev_a A E 11 (hF 11 (by omega) (by omega))
    have p' := fips_step_prev_a A' E' 11 (hF' 11 (by omega) (by omega))
    rw [p', p, hA8, hA9, hA10, hA11, hE11]
  have h6 : A' 6 = A 6 := by
    have p  := fips_step_prev_a A E 10 (hF 10 (by omega) (by omega))
    have p' := fips_step_prev_a A' E' 10 (hF' 10 (by omega) (by omega))
    rw [p', p, h7, hA8, hA9, hA10, hE10]
  have h5 : A' 5 = A 5 := by
    have p  := fips_step_prev_a A E 9 (hF 9 (by omega) (by omega))
    have p' := fips_step_prev_a A' E' 9 (hF' 9 (by omega) (by omega))
    rw [p', p, h6, h7, hA8, hA9, hE9]
  have h4 : A' 4 = A 4 := by
    have p  := fips_step_prev_a A E 8 (hF 8 (by omega) (by omega))
    have p' := fips_step_prev_a A' E' 8 (hF' 8 (by omega) (by omega))
    rw [p', p, h5, h6, h7, hA8, hE8]
  exact ⟨h7, h6, h5, h4⟩

-- Concrete verified `CORE_351 W00` baseline constants (from `audit_c351_double_singularity.py`)
def C351_A4  : BitVec 32 := 0xd491068f#32
def C351_A5  : BitVec 32 := 0x5e52d03d#32
def C351_E8  : BitVec 32 := 0x899478a0#32
def C351_W12 : BitVec 32 := 0xe81e9d82#32
def C351_DW11 : BitVec 32 := 0x0601dcd4#32
def C351_DW12 : BitVec 32 := 0xffefe800#32
def C351_DS1_E8 : BitVec 32 := 0x00f7ffe0#32

/-- **MAIN THEOREM 5 (`core351_b30_naive_double_singularity_obstruction`):**
    Formal obstruction proving why naive `A[4..6]` Double-Singularity fails unmodified
    FIPS-180-4 on `CORE_351 (b = 30)`:
    1. **General Impossibility:** For ANY unmodified FIPS-180-4 trace `(A, E)` whose
       base core does not already satisfy Double-Singularity (`A 5 ≠ A 4 ^^^ (1#32 <<< 14)`),
       NO unmodified FIPS-180-4 trace `(A', E')` can simultaneously preserve `(A[8..11], E[8..11])`
       and impose Double-Singularity `A' 5 = A' 4 ^^^ (1#32 <<< 14)`.
    2. **Forward Divergence on `CORE_351 W00`:** On the concrete verified `CORE_351 W00`
       baseline (`A4 = 0xd491068f`, `A5 = 0x5e52d03d`, where `A4 ^^^ A5 = 0x8ac3d6b2 ≠ 0x00004000`),
       imposing Double-Singularity `A' 5 = A' 4 ^^^ (1#32 <<< 14)` while holding `E[8..11]`
       fixed unconditionally perturbs at least one of `A[8], A[9], A[10], A[11]`!
    3. **Exact Step-8 Shift Formula:** Holding `(A[5..7], E[8])` fixed while shifting `A' 4 ≠ A 4`
       forces `A' 8 - A 8 = -(A' 4 - A 4) ≠ 0#32`. -/
theorem core351_b30_naive_double_singularity_obstruction
    (A E A' E' : Nat → BitVec 32)
    (hF  : ∀ r, 8 ≤ r → r ≤ 11 → FipsStep A E r)
    (hF' : ∀ r, 8 ≤ r → r ≤ 11 → FipsStep A' E' r) :
    -- (1) General rigidity obstruction
    (A 5 ≠ A 4 ^^^ (1#32 <<< 14) →
     A' 5 = A' 4 ^^^ (1#32 <<< 14) →
     (E' 8 = E 8 ∧ E' 9 = E 9 ∧ E' 10 = E 10 ∧ E' 11 = E 11) →
     ¬ (A' 8 = A 8 ∧ A' 9 = A 9 ∧ A' 10 = A 10 ∧ A' 11 = A 11)) ∧
    -- (2) Concrete CORE_351 W00 witness
    (A 4 = C351_A4 → A 5 = C351_A5 →
     A' 5 = A' 4 ^^^ (1#32 <<< 14) →
     (E' 8 = E 8 ∧ E' 9 = E 9 ∧ E' 10 = E 10 ∧ E' 11 = E 11) →
     A' 8 ≠ A 8 ∨ A' 9 ≠ A 9 ∨ A' 10 ≠ A 10 ∨ A' 11 ≠ A 11) ∧
    -- (3) Exact Step-8 forward shift law
    (A' 5 = A 5 → A' 6 = A 6 → A' 7 = A 7 → E' 8 = E 8 →
      A' 8 - A 8 = -(A' 4 - A 4)) := by
  have h1 : A 5 ≠ A 4 ^^^ (1#32 <<< 14) →
      A' 5 = A' 4 ^^^ (1#32 <<< 14) →
      (E' 8 = E 8 ∧ E' 9 = E 9 ∧ E' 10 = E 10 ∧ E' 11 = E 11) →
      ¬ (A' 8 = A 8 ∧ A' 9 = A 9 ∧ A' 10 = A 10 ∧ A' 11 = A 11) := by
    intro hne hds hE hA
    have ⟨_, _, h5, h4⟩ := fips_a4_a7_zero_dof_rigidity A E A' E' hF hF' hA hE
    rw [h5, h4] at hds
    exact hne hds
  refine ⟨h1, ?_, ?_⟩
  · intro ha4 ha5 hds hE
    have hne : A 5 ≠ A 4 ^^^ (1#32 <<< 14) := by rw [ha4, ha5]; decide
    have hnot := h1 hne hds hE
    by_cases h8 : A' 8 = A 8
    · by_cases h9 : A' 9 = A 9
      · by_cases h10 : A' 10 = A 10
        · by_cases h11 : A' 11 = A 11
          · exact absurd ⟨h8, h9, h10, h11⟩ hnot
          · exact Or.inr (Or.inr (Or.inr h11))
        · exact Or.inr (Or.inr (Or.inl h10))
      · exact Or.inr (Or.inl h9)
    · exact Or.inl h8
  · intro h5 h6 h7 hE8
    have hf  := fips_step_fwd_a A E 8 (hF 8 (by omega) (by omega))
    have hf' := fips_step_fwd_a A' E' 8 (hF' 8 (by omega) (by omega))
    rw [hf', hf, h5, h6, h7, hE8]
    let X := S0 (A 7) + Maj (A 7) (A 6) (A 5)
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have hr : (E 8 + -A' 4 + S0 (A 7) + Maj (A 7) (A 6) (A 5)) +
              (-(E 8) + A 4 + -S0 (A 7) + -Maj (A 7) (A 6) (A 5)) =
              (-A' 4 + A 4) + ((E 8 + -E 8) + (S0 (A 7) + -S0 (A 7)) +
                               (Maj (A 7) (A 6) (A 5) + -Maj (A 7) (A 6) (A 5))) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]

/-- **Theorem 5B (`CORE_351 W00` `E[8]` Gauge-Shift Obstruction):**
    Even relaxing `E[8]` (while holding `A[5..8]` fixed) via the exact FIPS-180-4
    gauge-shift law `A' 4 - A 4 = E' 8 - E 8`, hitting Double-Singularity
    `A' 4 = A 5 ^^^ (1#32 <<< 14)` on `CORE_351 W00` UNIQUELY forces
    `E' 8 = 0x1356024e#32` and `W' 12 = W 12 - (E' 8 - E 8)`, which violates BOTH:
    1. Step-9 `dS1(E8)`: `S1(E'8 + 0x40000000) - S1(E'8) = 0x00f80020 ≠ 0x00f7ffe0`; AND
    2. Step-12 schedule constraint `ds0(W12) = -dW11`: `0xb5fe0154 ≠ 0xf9fe232c`. -/
theorem core351_e8_gauge_shift_obstruction
    (A E A' E' : Nat → BitVec 32)
    (hF8  : FipsStep A E 8)
    (hF8' : FipsStep A' E' 8)
    (hfix : A' 5 = A 5 ∧ A' 6 = A 6 ∧ A' 7 = A 7 ∧ A' 8 = A 8)
    (hbase : A 4 = C351_A4 ∧ A 5 = C351_A5 ∧ E 8 = C351_E8)
    (hds : A' 4 = A' 5 ^^^ (1#32 <<< 14)) :
    E' 8 = 0x1356024e#32 ∧
    (S1 (E' 8 + 0x40000000#32) - S1 (E' 8)) ≠ C351_DS1_E8 ∧
    let W12' := C351_W12 - (E' 8 - C351_E8)
    (s0 (W12' + C351_DW12) - s0 W12') ≠ -C351_DW11 := by
  have hp  := fips_step_prev_a A E 8 hF8
  have hp' := fips_step_prev_a A' E' 8 hF8'
  obtain ⟨h5, h6, h7, h8⟩ := hfix
  obtain ⟨ha4, ha5, he8⟩ := hbase
  have hshift : A' 4 - A 4 = E' 8 - E 8 := by
    rw [hp', hp, h5, h6, h7, h8]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have hr : (E' 8 + -A 8 + S0 (A 7) + Maj (A 7) (A 6) (A 5)) +
              (-E 8 + A 8 + -S0 (A 7) + -Maj (A 7) (A 6) (A 5)) =
              (E' 8 + -E 8) + ((A 8 + -A 8) + (S0 (A 7) + -S0 (A 7)) +
                               (Maj (A 7) (A 6) (A 5) + -Maj (A 7) (A 6) (A 5))) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  have he8' : E' 8 = 0x1356024e#32 := by
    have h1 := bv_sub_eq_of_add (E 8) (E' 8) (A' 4 - A 4) hshift.symm
    rw [h1, hds, h5, ha4, ha5, he8]
    decide
  refine ⟨he8', ?_, ?_⟩
  · rw [he8']; decide
  · dsimp only; rw [he8']; decide

/-- **Theorem 5C (Exact `b = 30` vs `b = 31` Bit-30 Carry Leakage & Sign Asymmetry):**
    Universally over ALL `x : BitVec 32`:
    1. On `b = 31` (`2^31 = 0x80000000#32`): carry-free (`(x + 2^31) ^^^ x = 2^31`)
       and sign-symmetric (`x + 2^31 = x - 2^31`) for EVERY `x` (0 constraints).
    2. On `b = 30` (`CORE_351`):
       - Adding `+2^30 = 0x40000000#32` (`dA8, dE8, dW8`) is carry-free IF AND ONLY IF
         `x[30] = false`; when `x[30] = true`, carry leaks into bit 31
         (`(x + 0x40000000#32) ^^^ x = 0xC0000000#32`, doubling active bits).
       - Adding `-2^30 = 0xC0000000#32` (`dA18, dW10, dW17`) is borrow-free IF AND ONLY IF
         `x[30] = true`; when `x[30] = false`, borrow leaks into bit 31
         (`(x + 0xC0000000#32) ^^^ x = 0xC0000000#32`).
       - Sign symmetry FAILS for EVERY `x`: `x + 0x40000000#32 ≠ x - 0x40000000#32`. -/
theorem b30_vs_b31_bit30_carry_asymmetry (x : BitVec 32) :
    -- (1) b = 31 is unconditionally carry-free & sign-symmetric
    ((x + 0x80000000#32) ^^^ x = 0x80000000#32 ∧ x + 0x80000000#32 = x - 0x80000000#32) ∧
    -- (2) b = 30 (+2^30) is carry-free iff x[30] = false, leaking into bit 31 otherwise
    (((x + 0x40000000#32) ^^^ x = 0x40000000#32 ↔ x.getLsbD 30 = false) ∧
     (x.getLsbD 30 = true → (x + 0x40000000#32) ^^^ x = 0xC0000000#32)) ∧
    -- (3) b = 30 (-2^30) is borrow-free iff x[30] = true, leaking into bit 31 otherwise
    (((x + 0xC0000000#32) ^^^ x = 0x40000000#32 ↔ x.getLsbD 30 = true) ∧
     (x.getLsbD 30 = false → (x + 0xC0000000#32) ^^^ x = 0xC0000000#32)) ∧
    -- (4) b = 30 breaks sign symmetry universally
    (x + 0x40000000#32 ≠ x - 0x40000000#32) := by
  have hmod30 : ∀ d : BitVec 32, d.toNat % 2 ^ 30 = 0 →
      ∀ i, i < 30 → ((x + d) ^^^ x).getLsbD i = false := by
    intro d hd i hi
    have hm : (x + d).toNat % 2 ^ 30 = x.toNat % 2 ^ 30 := by
      rw [BitVec.toNat_add]
      have h1 := x.isLt; have h2 := d.isLt; omega
    have hbit := (bv32_mod_pow_iff 30 (by omega) _ _).mp hm i hi
    simp [BitVec.getLsbD_xor, hbit]
  -- Exact top-2-bit computation for adding d = c * 2^30 (c ∈ {1, 2, 3}):
  have htop2 : ∀ d : BitVec 32, ∀ c : Nat, d.toNat = c * 2 ^ 30 → c < 4 →
      ((x + d) ^^^ x).toNat / 2 ^ 30 = ((x.toNat / 2 ^ 30 + c) % 4) ^^^ (x.toNat / 2 ^ 30) := by
    intro d c hdc hc
    rw [BitVec.toNat_xor, Nat.xor_div_two_pow, BitVec.toNat_add]
    have h1 := x.isLt
    have hdiv : ((x.toNat + d.toNat) % 2 ^ 32) / 2 ^ 30 = (x.toNat / 2 ^ 30 + c) % 4 := by
      omega
    rw [hdiv]
  have hfrom_top2 : ∀ d t : BitVec 32, d.toNat % 2 ^ 30 = 0 → t.toNat % 2 ^ 30 = 0 →
      ((x + d) ^^^ x = t ↔ ((x + d) ^^^ x).toNat / 2 ^ 30 = t.toNat / 2 ^ 30) := by
    intro d t hd ht
    constructor
    · intro h; rw [h]
    · intro hdiv
      apply BitVec.eq_of_toNat_eq
      have hlo : ((x + d) ^^^ x).toNat % 2 ^ 30 = 0 := by
        apply (bv32_mod_pow_iff 30 (by omega) _ 0#32).mpr
        intro i hi; simpa using hmod30 d hd i hi
      omega
  have hx30 : x.getLsbD 30 = decide ((x.toNat / 2 ^ 30) % 2 = 1) := by
    rw [bv32_getLsbD_eq_testBit, Nat.testBit_eq_decide_div_mod_eq]
  have hq_lt : x.toNat / 2 ^ 30 < 4 := by have := x.isLt; omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- b = 31 carry-free
    rw [hfrom_top2 0x80000000#32 0x80000000#32 (by decide) (by decide)]
    rw [htop2 0x80000000#32 2 (by decide) (by decide)]
    have ht : (0x80000000#32).toNat / 2 ^ 30 = 2 := by decide
    rw [ht]
    have : x.toNat / 2 ^ 30 = 0 ∨ x.toNat / 2 ^ 30 = 1 ∨
           x.toNat / 2 ^ 30 = 2 ∨ x.toNat / 2 ^ 30 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  · -- b = 31 sign-symmetric
    have hneg : -(0x80000000#32) = 0x80000000#32 := by decide
    rw [BitVec.sub_eq_add_neg, hneg]
  · -- +2^30 carry-free iff x[30] = false
    rw [hfrom_top2 0x40000000#32 0x40000000#32 (by decide) (by decide)]
    rw [htop2 0x40000000#32 1 (by decide) (by decide), hx30]
    have ht : (0x40000000#32).toNat / 2 ^ 30 = 1 := by decide
    rw [ht]
    have : x.toNat / 2 ^ 30 = 0 ∨ x.toNat / 2 ^ 30 = 1 ∨
           x.toNat / 2 ^ 30 = 2 ∨ x.toNat / 2 ^ 30 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  · -- +2^30 with x[30] = true leaks into bit 31 (0xC0000000)
    intro h30
    rw [hx30] at h30
    rw [hfrom_top2 0x40000000#32 0xC0000000#32 (by decide) (by decide)]
    rw [htop2 0x40000000#32 1 (by decide) (by decide)]
    have ht : (0xC0000000#32).toNat / 2 ^ 30 = 3 := by decide
    rw [ht]
    have : x.toNat / 2 ^ 30 = 0 ∨ x.toNat / 2 ^ 30 = 1 ∨
           x.toNat / 2 ^ 30 = 2 ∨ x.toNat / 2 ^ 30 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] at h30 ⊢ <;> simp_all <;> decide
  · -- -2^30 borrow-free iff x[30] = true
    rw [hfrom_top2 0xC0000000#32 0x40000000#32 (by decide) (by decide)]
    rw [htop2 0xC0000000#32 3 (by decide) (by decide), hx30]
    have ht : (0x40000000#32).toNat / 2 ^ 30 = 1 := by decide
    rw [ht]
    have : x.toNat / 2 ^ 30 = 0 ∨ x.toNat / 2 ^ 30 = 1 ∨
           x.toNat / 2 ^ 30 = 2 ∨ x.toNat / 2 ^ 30 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  · -- -2^30 with x[30] = false leaks into bit 31 (0xC0000000)
    intro h30
    rw [hx30] at h30
    rw [hfrom_top2 0xC0000000#32 0xC0000000#32 (by decide) (by decide)]
    rw [htop2 0xC0000000#32 3 (by decide) (by decide)]
    have ht : (0xC0000000#32).toNat / 2 ^ 30 = 3 := by decide
    rw [ht]
    have : x.toNat / 2 ^ 30 = 0 ∨ x.toNat / 2 ^ 30 = 1 ∨
           x.toNat / 2 ^ 30 = 2 ∨ x.toNat / 2 ^ 30 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] at h30 ⊢ <;> simp_all <;> decide
  · -- Sign asymmetry: x + 0x40000000 ≠ x - 0x40000000
    intro heq
    have hdiff := congrArg (fun t => t - x) heq
    have hL : (x + 0x40000000#32) - x = 0x40000000#32 := by
      simp only [BitVec.sub_eq_add_neg]
      have hr : x + 0x40000000#32 + -x = 0x40000000#32 + (x + -x) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    have hR : (x - 0x40000000#32) - x = -0x40000000#32 := by
      simp only [BitVec.sub_eq_add_neg]
      have hr : x + -0x40000000#32 + -x = -0x40000000#32 + (x + -x) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    rw [hL, hR] at hdiff
    exact absurd hdiff (by decide)

/-- **Theorem 5D (`CORE_351 (b = 30)` Bit-30 `E6` Locking Kills Bit-30 Twin `S15`-Sharing):**
    On `CORE_351 (b = 30)`:
    1. `dE8 = +2^30 = 0x40000000#32` zero-carry forces `E8[30] = false` (by Theorem 5C),
       and `p2_dp33` at `b_top = 30` locks `E6[30] = E7[30]`, where `E6 = A2 + C6`.
    2. Consequently, `Ch(E8, E7, E6)[30] = E7[30]` is fixed, AND for ANY two `A2, A2'`
       sharing the same low-30 bits (`A2 &&& 0x3FFFFFFF#32 = A2' &&& 0x3FFFFFFF#32`) and
       satisfying the `b_top = 30` lock `(A2 + C6)[30] = E7[30] = (A2' + C6)[30]`,
       we MUST have `A2[30] = A2'[30]` AND the exact same bit 30 of
       `fib = Maj(A4, A3, A2) - Ch(E8, E7, E6)` (`fib[30] = fib'[30]`)!
    In contrast, on `b = 31 v6`, `b_top = 31` leaves `A2[30]` completely unlocked,
    enabling BOTH Bit-30 twins `{f0, f0 ^^^ 0x40000000}` to share a single 25-bit `s15`
    call (halving Stage-3/4 cost and shifting `K*` from `3 -> 8`). -/
theorem b30_e6_bit30_locks_fib_bit30
    (A4 A3 C6 E8 E7 A2 A2' : BitVec 32)
    (he8_zc : (E8 + 0x40000000#32) ^^^ E8 = 0x40000000#32)
    (he6_lock  : (A2  + C6).getLsbD 30 = E7.getLsbD 30)
    (he6_lock' : (A2' + C6).getLsbD 30 = E7.getLsbD 30)
    (hlo30 : A2 &&& 0x3FFFFFFF#32 = A2' &&& 0x3FFFFFFF#32) :
    (Ch E8 E7 (A2 + C6)).getLsbD 30 = E7.getLsbD 30 ∧
    A2.getLsbD 30 = A2'.getLsbD 30 ∧
    (Maj A4 A3 A2  - Ch E8 E7 (A2  + C6)).getLsbD 30 =
    (Maj A4 A3 A2' - Ch E8 E7 (A2' + C6)).getLsbD 30 := by
  have he8_30 : E8.getLsbD 30 = false := (b30_vs_b31_bit30_carry_asymmetry E8).2.1.1.mp he8_zc
  have hch30 : (Ch E8 E7 (A2 + C6)).getLsbD 30 = E7.getLsbD 30 := by
    simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               show (30 : Nat) < 32 by omega, decide_true, Bool.true_and, he8_30, he6_lock]
    simp
  have hlo30_nat : A2.toNat % 2 ^ 30 = A2'.toNat % 2 ^ 30 := by
    have h := congrArg BitVec.toNat hlo30
    rw [bv32_and_3fff_toNat, bv32_and_3fff_toNat] at h
    exact h
  have ha2_30 : A2.getLsbD 30 = A2'.getLsbD 30 := by
    have hbit30_add : ∀ x : BitVec 32,
        (x + C6).getLsbD 30 = decide ((x.toNat / 2 ^ 30 + C6.toNat / 2 ^ 30 +
                                       (x.toNat % 2 ^ 30 + C6.toNat % 2 ^ 30) / 2 ^ 30) % 2 = 1) := by
      intro x
      rw [bv32_getLsbD_eq_testBit, Nat.testBit_eq_decide_div_mod_eq, BitVec.toNat_add]
      have hx := x.isLt; have hc := C6.isLt
      have hdiv : ((x.toNat + C6.toNat) % 2 ^ 32) / 2 ^ 30 % 2 =
                  (x.toNat / 2 ^ 30 + C6.toNat / 2 ^ 30 +
                   (x.toNat % 2 ^ 30 + C6.toNat % 2 ^ 30) / 2 ^ 30) % 2 := by omega
      rw [hdiv]
    have heq := he6_lock.trans he6_lock'.symm
    rw [hbit30_add A2, hbit30_add A2', hlo30_nat] at heq
    rw [bv32_getLsbD_eq_testBit, bv32_getLsbD_eq_testBit,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h1 : A2.toNat / 2 ^ 30 % 2 = 0 ∨ A2.toNat / 2 ^ 30 % 2 = 1 := by omega
    have h2 : A2'.toNat / 2 ^ 30 % 2 = 0 ∨ A2'.toNat / 2 ^ 30 % 2 = 1 := by omega
    have hneq : ∀ a b c : Nat, a % 2 ≠ b % 2 →
        decide ((a + c) % 2 = 1) ≠ decide ((b + c) % 2 = 1) := by
      intro a b c hne hc
      have hiff : (a + c) % 2 = 1 ↔ (b + c) % 2 = 1 := by
        simpa [decide_eq_decide] using hc
      omega
    rw [Nat.add_assoc, Nat.add_assoc] at heq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · simp [h1, h2]
    · exact absurd heq (hneq _ _ _ (by omega))
    · exact absurd heq (hneq _ _ _ (by omega))
    · simp [h1, h2]
  -- Since A2 and A2' agree on ALL bits 0..30 (including bit 30!), both Maj(A4,A3,A2) and
  -- Ch(E8,E7,A2+C6) agree on ALL bits 0..30, hence their difference agrees on bit 30!
  have ha2_mod31 : A2.toNat % 2 ^ 31 = A2'.toNat % 2 ^ 31 := by
    apply (bv32_mod_pow_iff 31 (by omega) A2 A2').mpr
    intro i hi
    by_cases h30 : i < 30
    · exact (bv32_mod_pow_iff 30 (by omega) A2 A2').mp hlo30_nat i h30
    · have : i = 30 := by omega
      subst this; exact ha2_30
  have he6_mod31 : (A2 + C6).toNat % 2 ^ 31 = (A2' + C6).toNat % 2 ^ 31 := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    have h1 := A2.isLt; have h2 := A2'.isLt; have h3 := C6.isLt; omega
  have hmaj_mod31 : (Maj A4 A3 A2).toNat % 2 ^ 31 = (Maj A4 A3 A2').toNat % 2 ^ 31 := by
    apply (bv32_mod_pow_iff 31 (by omega) _ _).mpr
    intro i hi
    have hi_eq := (bv32_mod_pow_iff 31 (by omega) _ _).mp ha2_mod31 i hi
    simp only [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, hi_eq]
  have hch_mod31 : (Ch E8 E7 (A2 + C6)).toNat % 2 ^ 31 = (Ch E8 E7 (A2' + C6)).toNat % 2 ^ 31 := by
    apply (bv32_mod_pow_iff 31 (by omega) _ _).mpr
    intro i hi
    have hi_eq := (bv32_mod_pow_iff 31 (by omega) _ _).mp he6_mod31 i hi
    simp only [Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               show i < 32 by omega, decide_true, Bool.true_and, hi_eq]
  have hfib_mod31 :
      (Maj A4 A3 A2 - Ch E8 E7 (A2 + C6)).toNat % 2 ^ 31 =
      (Maj A4 A3 A2' - Ch E8 E7 (A2' + C6)).toNat % 2 ^ 31 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    have h1 := (Maj A4 A3 A2).isLt; have h2 := (Maj A4 A3 A2').isLt
    have h3 := (Ch E8 E7 (A2 + C6)).isLt; have h4 := (Ch E8 E7 (A2' + C6)).isLt
    omega
  exact ⟨hch30, ha2_30, (bv32_mod_pow_iff 31 (by omega) _ _).mp hfib_mod31 30 (by omega)⟩

end Wild19_B31_Gold

-- ============================================================================
-- AXIOM AUDIT: ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`
-- ============================================================================
#print axioms Wild19_B31_Gold.e20_negZ_lo17_zero
#print axioms Wild19_B31_Gold.e20_negZ_bit25_iff
#print axioms Wild19_B31_Gold.e20_negZ_dual_zc_and_1carry_have_bit25
#print axioms Wild19_B31_Gold.step21_odd_parity_forces_de17_odd
#print axioms Wild19_B31_Gold.step21_odd_parity_refutes_bit0_sealed
#print axioms Wild19_B31_Gold.step21_refutes_surgery_0_to_18

#print axioms Wild19_B31_Gold.w11_zc_xor_iff
#print axioms Wild19_B31_Gold.w11_t12_exact_12eq_iff
#print axioms Wild19_B31_Gold.w11_t1_vs_t2_exact_iff
#print axioms Wild19_B31_Gold.w11_t12_affine_subspace_sound

#print axioms Wild19_B31_Gold.hi19_zero_leak_bitwise_collapse
#print axioms Wild19_B31_Gold.hi19_zero_leak_single_pair_collapse
#print axioms Wild19_B31_Gold.b31_zcf_step21_forces_e18_bit17_zero
#print axioms Wild19_B31_Gold.b31_zcf_bit17_trap_refutes_zcf
#print axioms Wild19_B31_Gold.b31_zcf_bit26_xA16_06_vs_0a

#print axioms Wild19_B31_Gold.b31_v6_4plane_lo5_invariant
#print axioms Wild19_B31_Gold.b31_v6_4plane_f9_ok_sound
#print axioms Wild19_B31_Gold.b31_v6_twin_y25_invariant
#print axioms Wild19_B31_Gold.b31_v6_bit30_twin_s15_sound

#print axioms Wild19_B31_Gold.fips_a4_a7_zero_dof_rigidity
#print axioms Wild19_B31_Gold.core351_b30_naive_double_singularity_obstruction
#print axioms Wild19_B31_Gold.core351_e8_gauge_shift_obstruction
#print axioms Wild19_B31_Gold.b30_vs_b31_bit30_carry_asymmetry
#print axioms Wild19_B31_Gold.b30_e6_bit30_locks_fib_bit30

-- Complete direct axiom audit for all helper lemmas/theorems:
#print axioms Wild19_B31_Gold.bv_xor_sub_eq_mask_sub_two_and
#print axioms Wild19_B31_Gold.S0_xor
#print axioms Wild19_B31_Gold.S1_xor
#print axioms Wild19_B31_Gold.s0_xor
#print axioms Wild19_B31_Gold.e19_pm20_pm6_bit0_inactive
#print axioms Wild19_B31_Gold.calcKp_eq_base_add_maj_sub_ch
#print axioms Wild19_B31_Gold.fips_step_prev_a
#print axioms Wild19_B31_Gold.fips_step_fwd_a
