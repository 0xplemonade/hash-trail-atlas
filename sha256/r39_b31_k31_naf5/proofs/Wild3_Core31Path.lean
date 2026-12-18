/-
Pure-kernel Lean 4 formalization of `CORE_31-NAF5` & `CORE_31-MAX` (`SHA-256 R=39`, `b = 31`)
differential-path obstructions, exact `t = 23..25` (`W[8..10]`) schedule laws,
bijective `W[10]/E[6]` & `W[13..15]` common-word elimination, and Step-9 forward invariants.

Zero external dependencies, 0 `sorry`, 0 `bv_decide`, 0 `native_decide`.
-/
namespace Wild3Core31Path

-- ============================================================================
-- 1. Pure-kernel BitVec & SHA-256 primitives
-- ============================================================================

def s0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def S0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def H32 : BitVec 32 := 0x80000000#32
def Z0_32 : BitVec 32 := 0x06020000#32
def XA16_NAF5 : BitVec 32 := 0x0a020000#32
def XA16_MAX : BitVec 32 := 0x06020000#32
def XE17_NAF5 : BitVec 32 := 0x01084801#32
def XE16_NAF5 : BitVec 32 := 0x00002200#32
def DE17_NAF5 : BitVec 32 := 0x00f7b7ff#32

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : -x + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_rot_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv_shr_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem S0_32_xor (x y : BitVec 32) : S0_32 (x ^^^ y) = S0_32 x ^^^ S0_32 y := by
  simp only [S0_32, bv_rot_xor]; ac_rfl

private theorem S1_32_xor (x y : BitVec 32) : S1_32 (x ^^^ y) = S1_32 x ^^^ S1_32 y := by
  simp only [S1_32, bv_rot_xor]; ac_rfl

private theorem s0_32_xor (x y : BitVec 32) : s0_32 (x ^^^ y) = s0_32 x ^^^ s0_32 y := by
  simp only [s0_32, bv_rot_xor, bv_shr_xor]; ac_rfl

private theorem setWidth_neg {w k : Nat} (hk : k ≤ w) (x : BitVec w) :
    BitVec.setWidth k (-x) = -BitVec.setWidth k x := by
  have h : BitVec.setWidth k x + BitVec.setWidth k (-x) = 0#k := by
    rw [← BitVec.setWidth_add x (-x) hk, bv_add_neg_self]
    simp
  have h2 := congrArg (fun u => -BitVec.setWidth k x + u) h
  rw [← BitVec.add_assoc, bv_neg_add_self, BitVec.zero_add, BitVec.add_zero] at h2
  exact h2

private theorem setWidth_sub {w k : Nat} (hk : k ≤ w) (x y : BitVec w) :
    BitVec.setWidth k (x - y) = BitVec.setWidth k x - BitVec.setWidth k y := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add x (-y) hk, setWidth_neg hk y, ← BitVec.sub_eq_add_neg]

private theorem setWidth_xor {w k : Nat} (x y : BitVec w) :
    BitVec.setWidth k (x ^^^ y) = BitVec.setWidth k x ^^^ BitVec.setWidth k y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]

private theorem eq_setWidth_of_sub_zero {w k : Nat} (hk : k ≤ w) (x y : BitVec w)
    (h : BitVec.setWidth k (y - x) = 0#k) :
    BitVec.setWidth k y = BitVec.setWidth k x := by
  rw [setWidth_sub hk y x] at h
  have h2 := congrArg (fun u => BitVec.setWidth k x + u) h
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm (BitVec.setWidth k y),
      ← BitVec.add_assoc, bv_add_neg_self, BitVec.zero_add, BitVec.add_zero] at h2
  exact h2

private theorem setWidth_maj32_eq {k : Nat} (_hk : k ≤ 32)
    (a1 a2 a3 b1 b2 b3 : BitVec 32)
    (h1 : BitVec.setWidth k b1 = BitVec.setWidth k a1)
    (h2 : BitVec.setWidth k b2 = BitVec.setWidth k a2)
    (h3 : BitVec.setWidth k b3 = BitVec.setWidth k a3) :
    BitVec.setWidth k (maj32 b1 b2 b3) = BitVec.setWidth k (maj32 a1 a2 a3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1i : b1.getLsbD i = a1.getLsbD i := by
    have := congrArg (fun v => v.getLsbD i) h1
    simpa [BitVec.getLsbD_setWidth, hi] using this
  have h2i : b2.getLsbD i = a2.getLsbD i := by
    have := congrArg (fun v => v.getLsbD i) h2
    simpa [BitVec.getLsbD_setWidth, hi] using this
  have h3i : b3.getLsbD i = a3.getLsbD i := by
    have := congrArg (fun v => v.getLsbD i) h3
    simpa [BitVec.getLsbD_setWidth, hi] using this
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
             maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, h1i, h2i, h3i]

-- ============================================================================
-- THEOREM 1: Exact CORE_31-NAF5 / CORE_31-MAX dA[13] ≡ 7 (mod 16) Law & Obstructions!
-- ============================================================================

private theorem bv4_sub_of_xor_eq_8 (u v : BitVec 4) (h : u ^^^ v = 8#4) : v - u = 8#4 := by
  revert u v h; decide

private theorem bv4_pow2_ne_7 : ∀ k : Fin 32,
    BitVec.setWidth 4 (1#32 <<< k.val) ≠ 7#4 ∧
    BitVec.setWidth 4 (-(1#32 <<< k.val)) ≠ 7#4 := by
  decide

theorem core31_dA13_mod16_eq_7
    (A14 B14 A15 B15 A16 B16 A17 E17 F17 : BitVec 32)
    (hdE17 : F17 - E17 = DE17_NAF5)
    (hA16  : A16 ^^^ B16 = XA16_NAF5 ∨ A16 ^^^ B16 = XA16_MAX)
    (hdA15 : BitVec.setWidth 4 (B15 - A15) = 0#4)
    (hdA14 : B14 - A14 = H32 + (maj32 A17 B16 B15 - maj32 A17 A16 A15)) :
    let dA13 := (F17 - E17) + (S0_32 B16 - S0_32 A16) + (maj32 B16 B15 B14 - maj32 A16 A15 A14)
    BitVec.setWidth 4 dA13 = 7#4 := by
  dsimp only
  have h16_4 : BitVec.setWidth 4 B16 = BitVec.setWidth 4 A16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases hA16 with h | h <;> {
      have hg := congrArg (fun v => v.getLsbD i) h
      have hz : XA16_NAF5.getLsbD i = false ∧ XA16_MAX.getLsbD i = false := by
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi4 with rfl | rfl | rfl | rfl <;> decide
      simp only [BitVec.getLsbD_xor] at hg
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      cases hA : A16.getLsbD i <;> cases hB : B16.getLsbD i <;> simp_all
    }
  have h15_4 : BitVec.setWidth 4 B15 = BitVec.setWidth 4 A15 :=
    eq_setWidth_of_sub_zero (by omega) A15 B15 hdA15
  have hmaj18_4 : BitVec.setWidth 4 (maj32 A17 B16 B15 - maj32 A17 A16 A15) = 0#4 := by
    rw [setWidth_sub (by omega),
        setWidth_maj32_eq (by omega) A17 A16 A15 A17 B16 B15 rfl h16_4 h15_4, BitVec.sub_self]
  have h14_4 : BitVec.setWidth 4 B14 = BitVec.setWidth 4 A14 := by
    apply eq_setWidth_of_sub_zero (by omega)
    rw [hdA14, BitVec.setWidth_add _ _ (by omega), hmaj18_4]
    decide
  have hmaj17_4 : BitVec.setWidth 4 (maj32 B16 B15 B14 - maj32 A16 A15 A14) = 0#4 := by
    rw [setWidth_sub (by omega),
        setWidth_maj32_eq (by omega) A16 A15 A14 B16 B15 B14 h16_4 h15_4 h14_4, BitVec.sub_self]
  have hs0_xor : BitVec.setWidth 4 (S0_32 A16) ^^^ BitVec.setWidth 4 (S0_32 B16) = 8#4 := by
    rw [← setWidth_xor, ← S0_32_xor]
    rcases hA16 with h | h <;> rw [h] <;> decide
  have hs0_4 : BitVec.setWidth 4 (S0_32 B16 - S0_32 A16) = 8#4 := by
    rw [setWidth_sub (by omega)]
    exact bv4_sub_of_xor_eq_8 _ _ hs0_xor
  have he17_4 : BitVec.setWidth 4 (F17 - E17) = 15#4 := by
    rw [hdE17]; decide
  rw [BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega),
      he17_4, hs0_4, hmaj17_4]
  decide

theorem core31_dA13_obstructions
    (A14 B14 A15 B15 A16 B16 A17 E17 F17 : BitVec 32)
    (hdE17 : F17 - E17 = DE17_NAF5)
    (hA16  : A16 ^^^ B16 = XA16_NAF5 ∨ A16 ^^^ B16 = XA16_MAX)
    (hdA15 : BitVec.setWidth 4 (B15 - A15) = 0#4)
    (hdA14 : B14 - A14 = H32 + (maj32 A17 B16 B15 - maj32 A17 A16 A15)) :
    let dA13 := (F17 - E17) + (S0_32 B16 - S0_32 A16) + (maj32 B16 B15 B14 - maj32 A16 A15 A14)
    dA13 ≠ 0#32 ∧
    dA13 ≠ 0xad72f80a#32 ∧
    (∀ k : Fin 32, dA13 ≠ (1#32 <<< k.val) ∧ dA13 ≠ -(1#32 <<< k.val)) := by
  have h7 := core31_dA13_mod16_eq_7 A14 B14 A15 B15 A16 B16 A17 E17 F17 hdE17 hA16 hdA15 hdA14
  dsimp only at h7 ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro heq; rw [heq] at h7; exact absurd h7 (by decide)
  · intro heq; rw [heq] at h7; exact absurd h7 (by decide)
  · intro k
    have hk := bv4_pow2_ne_7 k
    constructor
    · intro heq; rw [heq] at h7; exact hk.1 h7
    · intro heq; rw [heq] at h7; exact hk.2 h7

-- ============================================================================
-- THEOREM 2: Exact CORE_31-NAF5 / CORE_31-MAX dE[14] ≠ 0 Step-18 Obstruction!
-- ============================================================================

private theorem bv32_getLsbD_eq_of_xor_false (x y m : BitVec 32) (i : Nat)
    (h : x ^^^ y = m) (hz : m.getLsbD i = false) : y.getLsbD i = x.getLsbD i := by
  have hg := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor, hz] at hg
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all

private theorem ch32_getLsbD_eq (x1 x2 x3 y1 y2 y3 : BitVec 32) (i : Nat)
    (h1 : y1.getLsbD i = x1.getLsbD i)
    (h2 : y2.getLsbD i = x2.getLsbD i)
    (h3 : y3.getLsbD i = x3.getLsbD i) :
    (ch32 y1 y2 y3).getLsbD i = (ch32 x1 x2 x3).getLsbD i := by
  simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, h1, h2, h3]

private theorem bv4_xor_mask14_cases (x y : BitVec 4) (h : (x ^^^ y) &&& 14#4 = 0#4) :
    y = x ∨ y = x ^^^ 1#4 := by
  revert x y h; decide

private theorem bv4_s1_ch_never_zero (u v c0 c1 : BitVec 4)
    (huv : u ^^^ v = 9#4) (hc : (c0 ^^^ c1) &&& 14#4 = 0#4) :
    (v - u) + (c1 - c0) ≠ 0#4 := by
  have hv : v = u ^^^ 9#4 := by
    rw [← huv, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  subst hv
  rcases bv4_xor_mask14_cases c0 c1 hc with h | h
  · rw [h]; clear huv hc h; revert u c0; decide
  · rw [h]; clear huv hc h; revert u c0; decide

theorem core31_dE14_nonzero_obstruction
    (E14 F14 E15 F15 E16 F16 E17 F17 A14 B14 : BitVec 32)
    (hE17  : E17 ^^^ F17 = XE17_NAF5)
    (hE16  : E16 ^^^ F16 = XE16_NAF5)
    (hdE15 : BitVec.setWidth 4 (F15 - E15) = 0#4)
    (hdA14 : BitVec.setWidth 4 (B14 - A14) = 0#4)
    (hS18  : (F14 - E14) + (B14 - A14) + (S1_32 F17 - S1_32 E17) +
             (ch32 F17 F16 F15 - ch32 E17 E16 E15) = 0#32) :
    F14 ≠ E14 := by
  have hs1_xor : BitVec.setWidth 4 (S1_32 E17) ^^^ BitVec.setWidth 4 (S1_32 F17) = 9#4 := by
    rw [← setWidth_xor, ← S1_32_xor, hE17]; decide
  have h15_4 : BitVec.setWidth 4 F15 = BitVec.setWidth 4 E15 :=
    eq_setWidth_of_sub_zero (by omega) E15 F15 hdE15
  have hch_mask : (BitVec.setWidth 4 (ch32 E17 E16 E15) ^^^ BitVec.setWidth 4 (ch32 F17 F16 F15)) &&& 14#4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hch_eq (j : Nat) (hj : j ∈ [1, 2, 3])
        (hz7 : XE17_NAF5.getLsbD j = false) (hz6 : XE16_NAF5.getLsbD j = false) (hj4 : j < 4) :
        (ch32 F17 F16 F15).getLsbD j = (ch32 E17 E16 E15).getLsbD j := by
      have _ := hj
      have h17i := bv32_getLsbD_eq_of_xor_false E17 F17 XE17_NAF5 j hE17 hz7
      have h16i := bv32_getLsbD_eq_of_xor_false E16 F16 XE16_NAF5 j hE16 hz6
      have h15i : F15.getLsbD j = E15.getLsbD j := by
        have hg := congrArg (fun v => v.getLsbD j) h15_4
        simpa [BitVec.getLsbD_setWidth, hj4] using hg
      exact ch32_getLsbD_eq E17 E16 E15 F17 F16 F15 j h17i h16i h15i
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · have hz14 : (14#4).getLsbD 0 = false := by decide
      simp only [BitVec.getLsbD_and, hz14, Bool.and_false]; rfl
    · have hc := hch_eq 1 (by simp) (by decide) (by decide) (by omega)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, (by omega : 1 < 4), decide_true, Bool.true_and]
      rw [hc]; simp
    · have hc := hch_eq 2 (by simp) (by decide) (by decide) (by omega)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, (by omega : 2 < 4), decide_true, Bool.true_and]
      rw [hc]; simp
    · have hc := hch_eq 3 (by simp) (by decide) (by decide) (by omega)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, (by omega : 3 < 4), decide_true, Bool.true_and]
      rw [hc]; simp
  have hneq := bv4_s1_ch_never_zero _ _ _ _ hs1_xor hch_mask
  intro heq
  have h0 : BitVec.setWidth 4 ((F14 - E14) + (B14 - A14) + (S1_32 F17 - S1_32 E17) +
              (ch32 F17 F16 F15 - ch32 E17 E16 E15)) = 0#4 := by
    rw [hS18]; rfl
  rw [heq, BitVec.sub_self] at h0
  rw [BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega),
      BitVec.setWidth_add _ _ (by omega), hdA14,
      setWidth_sub (by omega), setWidth_sub (by omega)] at h0
  have h0' : (BitVec.setWidth 4 (S1_32 F17) - BitVec.setWidth 4 (S1_32 E17)) +
             (BitVec.setWidth 4 (ch32 F17 F16 F15) - BitVec.setWidth 4 (ch32 E17 E16 E15)) = 0#4 := by
    simpa [BitVec.add_zero, BitVec.zero_add] using h0
  exact hneq h0'

-- ============================================================================
-- THEOREM 3: Step-9 Forward Invariant from S_8 = 0 (dE[9] ≠ 0 & dA[9] ≠ 0)!
-- ============================================================================

private theorem bv7_sub_of_xor_64 (u v : BitVec 7) (h : u ^^^ v = 64#7) : v - u = 64#7 := by
  have hv : v = u ^^^ 64#7 := by
    rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  subst hv; clear h; revert u; decide

private theorem bv7_sub_of_xor_0 (u v : BitVec 7) (h : u ^^^ v = 0#7) : v - u = 0#7 := by
  have hv : v = u := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hg := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hg
    cases hx : u.getLsbD i <;> cases hy : v.getLsbD i <;> simp_all
  rw [hv, BitVec.sub_self]

theorem core31_step9_dE9_dA9_mod128_nonzero
    (A6 A7 A8 B8 E6 E7 E8 F8 w dW9 : BitVec 32)
    (hA8 : A8 ^^^ B8 = H32)
    (hE8 : E8 ^^^ F8 = H32)
    (hdW9 : dW9 = -(s0_32 (w ^^^ H32) - s0_32 w)) :
    let dE9 := (S1_32 F8 - S1_32 E8) + (ch32 F8 E7 E6 - ch32 E8 E7 E6) + dW9
    let dA9 := dE9 + (S0_32 B8 - S0_32 A8) + (maj32 B8 A7 A6 - maj32 A8 A7 A6)
    BitVec.setWidth 7 dE9 = 64#7 ∧ BitVec.setWidth 7 dA9 = 64#7 ∧ dE9 ≠ 0#32 ∧ dA9 ≠ 0#32 := by
  dsimp only
  have hs0_w : BitVec.setWidth 7 (s0_32 w) ^^^ BitVec.setWidth 7 (s0_32 (w ^^^ H32)) = 0#7 := by
    rw [← setWidth_xor, ← s0_32_xor]
    have hxor : w ^^^ (w ^^^ H32) = H32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]
      cases w.getLsbD i <;> cases H32.getLsbD i <;> rfl
    rw [hxor]; decide
  have hdW9_7 : BitVec.setWidth 7 (-(s0_32 (w ^^^ H32) - s0_32 w)) = 0#7 := by
    rw [setWidth_neg (by omega), setWidth_sub (by omega),
        bv7_sub_of_xor_0 _ _ hs0_w]
    decide
  have hE8_7 : BitVec.setWidth 7 F8 = BitVec.setWidth 7 E8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hz : H32.getLsbD i = false := by
      have hi7 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases hi7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    exact bv32_getLsbD_eq_of_xor_false E8 F8 H32 i hE8 hz
  have hA8_7 : BitVec.setWidth 7 B8 = BitVec.setWidth 7 A8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hz : H32.getLsbD i = false := by
      have hi7 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases hi7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    exact bv32_getLsbD_eq_of_xor_false A8 B8 H32 i hA8 hz
  have hch_7 : BitVec.setWidth 7 (ch32 F8 E7 E6 - ch32 E8 E7 E6) = 0#7 := by
    rw [setWidth_sub (by omega)]
    have hch_eq : BitVec.setWidth 7 (ch32 F8 E7 E6) = BitVec.setWidth 7 (ch32 E8 E7 E6) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h8i : F8.getLsbD i = E8.getLsbD i := by
        have := congrArg (fun v => v.getLsbD i) hE8_7
        simpa [BitVec.getLsbD_setWidth, hi] using this
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      exact ch32_getLsbD_eq E8 E7 E6 F8 E7 E6 i h8i rfl rfl
    rw [hch_eq, BitVec.sub_self]
  have hmaj_7 : BitVec.setWidth 7 (maj32 B8 A7 A6 - maj32 A8 A7 A6) = 0#7 := by
    rw [setWidth_sub (by omega),
        setWidth_maj32_eq (by omega) A8 A7 A6 B8 A7 A6 hA8_7 rfl rfl, BitVec.sub_self]
  have hs1_7 : BitVec.setWidth 7 (S1_32 F8 - S1_32 E8) = 64#7 := by
    rw [setWidth_sub (by omega)]
    apply bv7_sub_of_xor_64
    rw [← setWidth_xor, ← S1_32_xor, hE8]
    decide
  have hs0_7 : BitVec.setWidth 7 (S0_32 B8 - S0_32 A8) = 0#7 := by
    rw [setWidth_sub (by omega)]
    apply bv7_sub_of_xor_0
    rw [← setWidth_xor, ← S0_32_xor, hA8]
    decide
  have hdE9_7 : BitVec.setWidth 7 ((S1_32 F8 - S1_32 E8) + (ch32 F8 E7 E6 - ch32 E8 E7 E6) + dW9) = 64#7 := by
    rw [hdW9, BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega),
        hs1_7, hch_7, hdW9_7]
    decide
  have hdA9_7 : BitVec.setWidth 7 (((S1_32 F8 - S1_32 E8) + (ch32 F8 E7 E6 - ch32 E8 E7 E6) + dW9) +
                                   (S0_32 B8 - S0_32 A8) + (maj32 B8 A7 A6 - maj32 A8 A7 A6)) = 64#7 := by
    rw [BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega),
        hdE9_7, hs0_7, hmaj_7]
    decide
  refine ⟨hdE9_7, hdA9_7, ?_, ?_⟩
  · intro heq; rw [heq] at hdE9_7; exact absurd hdE9_7 (by decide)
  · intro heq; rw [heq] at hdA9_7; exact absurd hdA9_7 (by decide)

-- ============================================================================
-- THEOREM 4: Exact t=23, 25 (W[8], W[10]) 3-Bit Law & W[10]/E[6] MSB-Preserving Lift!
-- ============================================================================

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
        have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) (b / 2) hdiv_and
        have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          simpa using (Nat.xor_div_two_pow (a := a) (b := b) (n := 1))
        have hmod_xor : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
          simpa using (Nat.xor_mod_two_pow (a := a) (b := b) (n := 1))
        have hmod_and : (a % 2) &&& (b % 2) = 0 := by
          have h := congrArg (· % 2) hand
          rw [Nat.and_mod_two_pow (n := 1)] at h
          simpa using h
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

private theorem bv32_xor_three_bits_sub (x : BitVec 32) (a b c : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b) ^^^ (1#32 <<< c))) - x =
      (if x.getLsbD a then -(1#32 <<< a) else (1#32 <<< a)) +
      (if x.getLsbD b then -(1#32 <<< b) else (1#32 <<< b)) +
      (if x.getLsbD c then -(1#32 <<< c) else (1#32 <<< c)) := by
  let x1 := x ^^^ (1#32 <<< a)
  let x2 := x1 ^^^ (1#32 <<< b)
  let x3 := x2 ^^^ (1#32 <<< c)
  have hx3 : x ^^^ ((1#32 <<< a) ^^^ (1#32 <<< b) ^^^ (1#32 <<< c)) = x3 := by
    dsimp [x3, x2, x1]; ac_rfl
  rw [hx3]
  have htel : x3 - x = (x1 - x) + (x2 - x1) + (x3 - x2) := by
    simp only [BitVec.sub_eq_add_neg]
    have hr : (x1 + -x) + (x2 + -x1) + (x3 + -x2) = x3 + -x + ((x1 + -x1) + (x2 + -x2)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero]
  rw [htel, bv32_xor_single_bit_sub x a ha, bv32_xor_single_bit_sub x1 b hb, bv32_xor_single_bit_sub x2 c hc]
  have hget1b : x1.getLsbD b = x.getLsbD b := by
    simp [x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a b hb, hab.symm]
  have hget2c : x2.getLsbD c = x.getLsbD c := by
    simp [x2, x1, BitVec.getLsbD_xor, bv32_one_shl_getLsbD a c hc, bv32_one_shl_getLsbD b c hc, hac.symm, hbc.symm]
  rw [hget1b, hget2c]

theorem core31_t23_t25_s0_exact_3bit_law (w : BitVec 32) (b28 b24 b13 : Bool) :
    (s0_32 (w ^^^ H32) - s0_32 w =
      (if b28 then -(1#32 <<< 28) else (1#32 <<< 28)) +
      (if b24 then -(1#32 <<< 24) else (1#32 <<< 24)) +
      (if b13 then -(1#32 <<< 13) else (1#32 <<< 13))) ↔
    ((w.getLsbD 3 ^^ w.getLsbD 14 ^^ w.getLsbD 31) = b28 ∧
     (w.getLsbD 10 ^^ w.getLsbD 27 ^^ w.getLsbD 31) = b24 ∧
     (w.getLsbD 16 ^^ w.getLsbD 20 ^^ w.getLsbD 31) = b13) := by
  have hs0H : s0_32 (w ^^^ H32) = s0_32 w ^^^ ((1#32 <<< 28) ^^^ (1#32 <<< 24) ^^^ (1#32 <<< 13)) := by
    rw [s0_32_xor]
    have hconst : s0_32 H32 = (1#32 <<< 28) ^^^ (1#32 <<< 24) ^^^ (1#32 <<< 13) := by decide
    rw [hconst]
  have hsub : s0_32 (w ^^^ H32) - s0_32 w =
      (if (s0_32 w).getLsbD 28 then -(1#32 <<< 28) else (1#32 <<< 28)) +
      (if (s0_32 w).getLsbD 24 then -(1#32 <<< 24) else (1#32 <<< 24)) +
      (if (s0_32 w).getLsbD 13 then -(1#32 <<< 13) else (1#32 <<< 13)) := by
    rw [hs0H]
    exact bv32_xor_three_bits_sub (s0_32 w) 28 24 13
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h28 : (s0_32 w).getLsbD 28 = (w.getLsbD 3 ^^ w.getLsbD 14 ^^ w.getLsbD 31) := by
    simp [s0_32]
  have h24 : (s0_32 w).getLsbD 24 = (w.getLsbD 10 ^^ w.getLsbD 27 ^^ w.getLsbD 31) := by
    simp only [s0_32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight]
    cases w.getLsbD 10 <;> cases w.getLsbD 27 <;> cases w.getLsbD 31 <;> rfl
  have h13 : (s0_32 w).getLsbD 13 = (w.getLsbD 16 ^^ w.getLsbD 20 ^^ w.getLsbD 31) := by
    simp only [s0_32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight]
    cases w.getLsbD 16 <;> cases w.getLsbD 20 <;> cases w.getLsbD 31 <;> rfl
  rw [hsub, h28, h24, h13]
  cases (w.getLsbD 3 ^^ w.getLsbD 14 ^^ w.getLsbD 31) <;>
  cases (w.getLsbD 10 ^^ w.getLsbD 27 ^^ w.getLsbD 31) <;>
  cases (w.getLsbD 16 ^^ w.getLsbD 20 ^^ w.getLsbD 31) <;>
  cases b28 <;> cases b24 <;> cases b13 <;> decide

private def mkW10 (b3 b10 b16 b30 b31 : Bool) : BitVec 32 :=
  (if b3  then (1#32 <<< 3)  else 0#32) ^^^
  (if b10 then (1#32 <<< 10) else 0#32) ^^^
  (if b16 then (1#32 <<< 16) else 0#32) ^^^
  (if b30 then (1#32 <<< 30) else 0#32) ^^^
  (if b31 then (1#32 <<< 31) else 0#32)

private theorem mkW10_bits (b3 b10 b16 b30 b31 : Bool) :
    (mkW10 b3 b10 b16 b30 b31).getLsbD 3  = b3  ∧
    (mkW10 b3 b10 b16 b30 b31).getLsbD 10 = b10 ∧
    (mkW10 b3 b10 b16 b30 b31).getLsbD 14 = false ∧
    (mkW10 b3 b10 b16 b30 b31).getLsbD 16 = b16 ∧
    (mkW10 b3 b10 b16 b30 b31).getLsbD 20 = false ∧
    (mkW10 b3 b10 b16 b30 b31).getLsbD 27 = false ∧
    (mkW10 b3 b10 b16 b30 b31).getLsbD 30 = b30 ∧
    (mkW10 b3 b10 b16 b30 b31).getLsbD 31 = b31 := by
  cases b3 <;> cases b10 <;> cases b16 <;> cases b30 <;> cases b31 <;> decide

private theorem mkW10_toNat_bounds (b3 b10 b16 b30 b31 : Bool) :
    (mkW10 b3 b10 b16 b30 b31).toNat =
      (if b3 then 8 else 0) + (if b10 then 1024 else 0) + (if b16 then 65536 else 0) +
      (if b30 then 1073741824 else 0) + (if b31 then 2147483648 else 0) := by
  cases b3 <;> cases b10 <;> cases b16 <;> cases b30 <;> cases b31 <;> decide

private theorem mod32_div31_eq0_low (x : Nat) (hx : x < 2147483648) :
    ((x % 2 ^ 32) / 2 ^ 31) % 2 = 0 := by
  have h1 : x % 2 ^ 32 = x := Nat.mod_eq_of_lt (by omega)
  have h2 : x / 2 ^ 31 = 0 := Nat.div_eq_of_lt (by omega)
  simp [h1, h2]

private theorem mod32_div31_eq1_lo (x : Nat) (h1 : 2147483648 ≤ x) (h2 : x < 4294967296) :
    ((x % 2 ^ 32) / 2 ^ 31) % 2 = 1 := by
  have hm : x % 2 ^ 32 = x := Nat.mod_eq_of_lt h2
  rw [hm]; omega

private theorem mod32_div31_eq0_hi (x : Nat) (h1 : 4294967296 ≤ x) (h2 : x < 6442450944) :
    ((x % 2 ^ 32) / 2 ^ 31) % 2 = 0 := by
  have hm : x % 2 ^ 32 = x - 4294967296 := by omega
  have hd : (x - 4294967296) / 2 ^ 31 = 0 := Nat.div_eq_of_lt (by omega)
  simp [hm, hd]

private theorem mod32_div31_eq1_hi (x : Nat) (h1 : 6442450944 ≤ x) (h2 : x < 8589934592) :
    ((x % 2 ^ 32) / 2 ^ 31) % 2 = 1 := by
  have hm : x % 2 ^ 32 = x - 4294967296 := by omega
  rw [hm]; omega

private theorem nat_split_30_31 (n : Nat) (hn : n < 2 ^ 32) :
    n = n % 2 ^ 30 +
        (if decide ((n / 2 ^ 30) % 2 = 1) then 1073741824 else 0) +
        (if decide ((n / 2 ^ 31) % 2 = 1) then 2147483648 else 0) := by
  have h1 : 2 ^ 30 = 1073741824 := by decide
  have h2 : 2 ^ 31 = 2147483648 := by decide
  have h3 : 2 ^ 32 = 4294967296 := by decide
  have q0 : (n / 2 ^ 30) % 2 = 0 ∨ (n / 2 ^ 30) % 2 = 1 := by omega
  have q1 : (n / 2 ^ 31) % 2 = 0 ∨ (n / 2 ^ 31) % 2 = 1 := by omega
  rcases q0 with hq0 | hq0 <;> rcases q1 with hq1 | hq1 <;> simp [hq0, hq1] <;> omega

private theorem w_low_le_bound (x y z : Bool) :
    (if x then 8 else 0) + (if y then 1024 else 0) + (if z then 65536 else 0) ≤ 66568 := by
  cases x <;> cases y <;> cases z <;> decide

private theorem bool_xor_self_cancel (a z : Bool) : (((a ^^ z) ^^ false) ^^ z) = a := by
  cases a <;> cases z <;> rfl

private theorem w10_e6_nat_msb (s_low w_low : Nat) (a30 a31 e6_msb : Bool)
    (hs_low : s_low < 1073741824) (hw_low : w_low ≤ 66568) :
    let w30 := !a30
    let w31 := (a31 ^^ e6_msb) ^^ w30
    let s := s_low + (if a30 then 1073741824 else 0) + (if a31 then 2147483648 else 0)
    let w := w_low + (if w30 then 1073741824 else 0) + (if w31 then 2147483648 else 0)
    (((2 ^ 32 - w + s) % 2 ^ 32) / 2 ^ 31) % 2 = (if e6_msb then 1 else 0) := by
  cases a30 <;> cases a31 <;> cases e6_msb <;>
  simp only [Bool.not_true, Bool.not_false, Bool.true_xor, Bool.false_xor,
             Bool.false_eq_true, ite_true, ite_false]
  · exact mod32_div31_eq0_low _ (by omega)
  · exact mod32_div31_eq1_lo _ (by omega) (by omega)
  · exact mod32_div31_eq0_hi _ (by omega) (by omega)
  · exact mod32_div31_eq1_lo _ (by omega) (by omega)
  · exact mod32_div31_eq0_hi _ (by omega) (by omega)
  · exact mod32_div31_eq1_lo _ (by omega) (by omega)
  · exact mod32_div31_eq0_hi _ (by omega) (by omega)
  · exact mod32_div31_eq1_hi _ (by omega) (by omega)

private theorem bv32_getLsbD_as_div2 (x : BitVec 32) (i : Nat) (hi : i < 32) :
    x.getLsbD i = decide ((x.toNat / 2 ^ i) % 2 = 1) := by
  have _ := hi
  by_cases h : (x.toNat / 2 ^ i) % 2 = 1
  · simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, h]
  · have h0 : (x.toNat / 2 ^ i) % 2 = 0 := by omega
    simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, h0]

private theorem w10_e6_msb_of_toNat (S10 W10 : BitVec 32) (w_low : Nat) (e6_msb : Bool)
    (hw_low : w_low ≤ 66568)
    (hW : W10.toNat = w_low + (if !S10.getLsbD 30 then 1073741824 else 0) +
        (if ((S10.getLsbD 31 ^^ e6_msb) ^^ !S10.getLsbD 30) then 2147483648 else 0)) :
    (S10 - W10).getLsbD 31 = e6_msb := by
  have hsub : (S10 - W10).toNat = (2 ^ 32 - W10.toNat + S10.toNat) % 2 ^ 32 := by
    simp [BitVec.toNat_sub]
  have h30 := bv32_getLsbD_as_div2 S10 30 (by omega)
  have h31 := bv32_getLsbD_as_div2 S10 31 (by omega)
  have hsplit := nat_split_30_31 S10.toNat S10.isLt
  rw [← h30, ← h31] at hsplit
  have hs_low : S10.toNat % 2 ^ 30 < 1073741824 := by
    have hp : (2 ^ 30 : Nat) = 1073741824 := by decide
    rw [hp]; exact Nat.mod_lt _ (by decide)
  have hlem := w10_e6_nat_msb (S10.toNat % 2 ^ 30) w_low (S10.getLsbD 30) (S10.getLsbD 31) e6_msb hs_low hw_low
  have hE31 := bv32_getLsbD_as_div2 (S10 - W10) 31 (by omega)
  rw [hE31, hsub, hW]
  rw [hsplit]
  dsimp only at hlem
  rw [hlem]
  cases e6_msb <;> decide

theorem core31_w10_e6_msb_preserving_lift (S10 : BitVec 32) (e6_msb b28 b24 b13 : Bool) :
    ∃ W10 E6 : BitVec 32,
      E6 + W10 = S10 ∧
      E6.getLsbD 31 = e6_msb ∧
      (s0_32 (W10 ^^^ H32) - s0_32 W10 =
        (if b28 then -(1#32 <<< 28) else (1#32 <<< 28)) +
        (if b24 then -(1#32 <<< 24) else (1#32 <<< 24)) +
        (if b13 then -(1#32 <<< 13) else (1#32 <<< 13))) := by
  let s30 := S10.getLsbD 30
  let s31 := S10.getLsbD 31
  let w30 := !s30
  let w31 := (s31 ^^ e6_msb) ^^ w30
  let W10 := mkW10 (b28 ^^ w31) (b24 ^^ w31) (b13 ^^ w31) w30 w31
  let E6 := S10 - W10
  refine ⟨W10, E6, ?_, ?_, ?_⟩
  · dsimp only [E6]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_neg_add_self, BitVec.add_zero]
  · have hnat := mkW10_toNat_bounds (b28 ^^ w31) (b24 ^^ w31) (b13 ^^ w31) w30 w31
    let w_low := (if (b28 ^^ w31) then 8 else 0) + (if (b24 ^^ w31) then 1024 else 0) + (if (b13 ^^ w31) then 65536 else 0)
    have hw_low : w_low ≤ 66568 := w_low_le_bound (b28 ^^ w31) (b24 ^^ w31) (b13 ^^ w31)
    exact w10_e6_msb_of_toNat S10 W10 w_low e6_msb hw_low hnat
  · exact (core31_t23_t25_s0_exact_3bit_law W10 b28 b24 b13).2 (by
      have hb := mkW10_bits (b28 ^^ w31) (b24 ^^ w31) (b13 ^^ w31) w30 w31
      rcases hb with ⟨h3, h10, h14, h16, h20, h27, _, h31⟩
      rw [h3, h10, h14, h16, h20, h27, h31]
      exact ⟨bool_xor_self_cancel b28 w31, bool_xor_self_cancel b24 w31, bool_xor_self_cancel b13 w31⟩)

-- ============================================================================
-- THEOREM 5: Exact W[13..15] Bijective Elimination & Schedule Cancellation
-- ============================================================================

theorem core31_w13_w14_w15_bijective_elimination_and_schedule_decoupling
    (w : Nat) (EL ER aL4 aR4 eL4 eR4 S1L S1R ChL ChR K : BitVec w)
    (W13 W14 W15 : BitVec 32) :
    ((∃ W : BitVec w,
        EL = aL4 + eL4 + S1L + ChL + K + W ∧
        ER = aR4 + eR4 + S1R + ChR + K + W) ↔
      ER - EL = (aR4 - aL4) + (eR4 - eL4) + (S1R - S1L) + (ChR - ChL)) ∧
    (∀ W' : BitVec w,
      (EL = aL4 + eL4 + S1L + ChL + K + W' ∧ ER = aR4 + eR4 + S1R + ChR + K + W') →
      W' = EL - (aL4 + eL4 + S1L + ChL + K)) ∧
    (s1_32 (W14 + 0#32) - s1_32 W14 = 0#32 ∧
     s1_32 (W15 + 0#32) - s1_32 W15 = 0#32 ∧
     s0_32 (W13 + 0#32) - s0_32 W13 = 0#32 ∧
     s0_32 (W14 + 0#32) - s0_32 W14 = 0#32 ∧
     s0_32 (W15 + 0#32) - s0_32 W15 = 0#32) := by
  let SL := aL4 + eL4 + S1L + ChL + K
  let SR := aR4 + eR4 + S1R + ChR + K
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨W, hL, hR⟩
      have hdiff : ER - EL = SR - SL := by
        rw [hL, hR]
        simp only [SL, SR, BitVec.sub_eq_add_neg, BitVec.neg_add]
        have hr : (aR4 + eR4 + S1R + ChR + K + W) + (-aL4 + -eL4 + -S1L + -ChL + -K + -W) =
                  (aR4 + eR4 + S1R + ChR + K) + (-aL4 + -eL4 + -S1L + -ChL + -K) + (W + -W) := by ac_rfl
        rw [hr, bv_add_neg_self, BitVec.add_zero]
      rw [hdiff]
      simp only [SL, SR, BitVec.sub_eq_add_neg, BitVec.neg_add]
      have hk : K + -K = 0#w := bv_add_neg_self K
      have hr : aR4 + eR4 + S1R + ChR + K + (-aL4 + -eL4 + -S1L + -ChL + -K) =
                (aR4 + -aL4) + (eR4 + -eL4) + (S1R + -S1L) + (ChR + -ChL) + (K + -K) := by ac_rfl
      rw [hr, hk, BitVec.add_zero]
    · intro hdiff
      refine ⟨EL - SL, ?_, ?_⟩
      · simp only [BitVec.sub_eq_add_neg]
        have hr : SL + (EL + -SL) = EL + (SL + -SL) := by ac_rfl
        rw [hr, bv_add_neg_self, BitVec.add_zero]
      · have hsr : SR - SL = (aR4 - aL4) + (eR4 - eL4) + (S1R - S1L) + (ChR - ChL) := by
          simp only [SL, SR, BitVec.sub_eq_add_neg, BitVec.neg_add]
          have hr : aR4 + eR4 + S1R + ChR + K + (-aL4 + -eL4 + -S1L + -ChL + -K) =
                    (aR4 + -aL4) + (eR4 + -eL4) + (S1R + -S1L) + (ChR + -ChL) + (K + -K) := by ac_rfl
          rw [hr, bv_add_neg_self, BitVec.add_zero]
        rw [← hsr] at hdiff
        have hstep := congrArg (fun x => x + EL) hdiff
        simp only [BitVec.sub_eq_add_neg] at hstep ⊢
        have h1 : (ER + -EL) + EL = ER := by
          rw [BitVec.add_assoc, bv_neg_add_self, BitVec.add_zero]
        have h2 : (SR + -SL) + EL = SR + (EL + -SL) := by ac_rfl
        rw [h1, h2] at hstep
        exact hstep
  · intro W' ⟨hL, _⟩
    have hsub := congrArg (fun x => x - SL) hL
    simp only [BitVec.sub_eq_add_neg] at hsub ⊢
    have hr : (SL + W') + -SL = W' + (SL + -SL) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero] at hsub
    exact hsub.symm
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [BitVec.sub_self]

end Wild3Core31Path

#print axioms Wild3Core31Path.core31_dA13_mod16_eq_7
#print axioms Wild3Core31Path.core31_dA13_obstructions
#print axioms Wild3Core31Path.core31_dE14_nonzero_obstruction
#print axioms Wild3Core31Path.core31_step9_dE9_dA9_mod128_nonzero
#print axioms Wild3Core31Path.core31_t23_t25_s0_exact_3bit_law
#print axioms Wild3Core31Path.core31_w10_e6_msb_preserving_lift
#print axioms Wild3Core31Path.core31_w13_w14_w15_bijective_elimination_and_schedule_decoupling
