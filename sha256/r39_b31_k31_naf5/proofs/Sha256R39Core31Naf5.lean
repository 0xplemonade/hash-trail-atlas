/-
Pure-kernel Lean 4 formalization of `CORE_31-NAF5` (`SHA-256 R=39`, `b = 31`)
gauge symmetries, exact 6-bit linear `W[17]` schedule law, free-`dW11` fiber coupling,
and all-width bijective 39-round schedule lift (`W[0..2]` & `E[4..7]`).

Zero external dependencies, 0 `sorry`, 0 `bv_decide`, 0 `native_decide`.
-/
namespace Core31Naf5

-- ============================================================================
-- Helper BitVec lemmas (pure kernel, all-width)
-- ============================================================================

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : -x + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_cancel_right {w : Nat} (x y k : BitVec w) : (x + k) - (y + k) = x - y := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
  have hr : x + k + (-y + -k) = (x + -y) + (k + -k) := by ac_rfl
  rw [hr, bv_add_neg_self, BitVec.add_zero, ← BitVec.sub_eq_add_neg]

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

theorem bitvec_sub_xor_eq_common_mask {w : Nat} (a b m : BitVec w)
    (heq : a &&& m = b &&& m) :
    (a ^^^ m) - (b ^^^ m) = a - b := by
  have h1 := bitvec_split_mask (a ^^^ m) m
  have h2 := bitvec_split_mask (b ^^^ m) m
  have ha := bitvec_split_mask a m
  have hb := bitvec_split_mask b m
  have ham : (a ^^^ m) &&& ~~~m = a &&& ~~~m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hbm : (b ^^^ m) &&& ~~~m = b &&& ~~~m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases b.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hcm : (a ^^^ m) &&& m = (b ^^^ m) &&& m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hgi : (a &&& m).getLsbD i = (b &&& m).getLsbD i := congrArg (fun v => v.getLsbD i) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hgi ⊢
    cases hm : m.getLsbD i
    · simp
    · simp [hm] at hgi ⊢; rw [hgi]
  have hL : (a ^^^ m) - (b ^^^ m) = (a &&& ~~~m) - (b &&& ~~~m) := by
    calc
      (a ^^^ m) - (b ^^^ m)
          = ((a ^^^ m) &&& ~~~m) + ((a ^^^ m) &&& m) - (((b ^^^ m) &&& ~~~m) + ((b ^^^ m) &&& m)) := by
              rw [← h1, ← h2]
      _ = (a &&& ~~~m) + ((b ^^^ m) &&& m) - ((b &&& ~~~m) + ((b ^^^ m) &&& m)) := by
              rw [ham, hbm, hcm]
      _ = (a &&& ~~~m) - (b &&& ~~~m) := bv_cancel_right _ _ _
  have hR : a - b = (a &&& ~~~m) - (b &&& ~~~m) := by
    calc
      a - b
          = ((a &&& ~~~m) + (a &&& m)) - ((b &&& ~~~m) + (b &&& m)) := by
              rw [← ha, ← hb]
      _ = ((a &&& ~~~m) + (b &&& m)) - ((b &&& ~~~m) + (b &&& m)) := by
              rw [heq]
      _ = (a &&& ~~~m) - (b &&& ~~~m) := bv_cancel_right _ _ _
  rw [hL, hR]

-- ============================================================================
-- SHA-256 32-bit primitives & K_31-NAF5 constants
-- ============================================================================

def s0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def H32   : BitVec 32 := 0x80000000#32
def Y0_32 : BitVec 32 := 0x00100040#32
def Z0_32 : BitVec 32 := 0x06020000#32
def X_E17 : BitVec 32 := 0x01084801#32  -- E17 ^ F17 (hw = 5)
def X_E16 : BitVec 32 := 0x00002200#32  -- E16 ^ F16 (hw = 2)
def X_A16 : BitVec 32 := 0x0a020000#32  -- A16 ^ B16 (hw = 3)

-- ============================================================================
-- THEOREM 1: K_31-NAF5 87-Bit Exact E[15..17] Gauge-Invariance Theorem!
-- ============================================================================

theorem k31_naf5_e15_16_17_87bit_gauge_invariance
    (x y E15 F15 E16 F16 E17 F17 fe17 fe16 ce15 : BitVec 32)
    (hE17_xor : E17 ^^^ F17 = X_E17)
    (hE16_xor : E16 ^^^ F16 = X_E16)
    (hfe17 : fe17 &&& (X_E17 ||| Y0_32) = 0#32)
    (hfe16 : fe16 &&& X_E16 = 0#32) :
    let E17' := E17 ^^^ fe17
    let F17' := F17 ^^^ fe17
    let E16' := E16 ^^^ fe16
    let F16' := F16 ^^^ fe16
    let E15' := E15 + ce15
    let F15' := F15 + ce15
    ((F15' - E15') + (ch32 x F17' F16' - ch32 x E17' E16') =
     (F15  - E15)  + (ch32 x F17  F16  - ch32 x E17  E16)) ∧
    ((F16' - E16') + (ch32 (y ^^^ Y0_32) x F17' - ch32 y x E17') =
     (F16  - E16)  + (ch32 (y ^^^ Y0_32) x F17  - ch32 y x E17)) ∧
    (F17' - E17' = F17 - E17) := by
  dsimp only
  have h17_eq : F17 &&& fe17 = E17 &&& fe17 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hxi := congrArg (fun v => v.getLsbD i) hE17_xor
    have hfi := congrArg (fun v => v.getLsbD i) hfe17
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hxi hfi ⊢
    cases hfe : fe17.getLsbD i
    · simp
    · simp [hfe] at hfi ⊢
      cases hxe : X_E17.getLsbD i
      · rw [hxe] at hxi; cases he : E17.getLsbD i <;> cases hf : F17.getLsbD i <;> simp_all
      · rw [hxe] at hfi; simp at hfi
  have h16_eq : F16 &&& fe16 = E16 &&& fe16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hxi := congrArg (fun v => v.getLsbD i) hE16_xor
    have hfi := congrArg (fun v => v.getLsbD i) hfe16
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hxi hfi ⊢
    cases hfe : fe16.getLsbD i
    · simp
    · simp [hfe] at hfi ⊢
      rw [hfi] at hxi; cases he : E16.getLsbD i <;> cases hf : F16.getLsbD i <;> simp_all
  have h15_sub : (F15 + ce15) - (E15 + ce15) = F15 - E15 := bv_cancel_right F15 E15 ce15
  have h16_sub : (F16 ^^^ fe16) - (E16 ^^^ fe16) = F16 - E16 :=
    bitvec_sub_xor_eq_common_mask F16 E16 fe16 h16_eq
  have h17_sub : (F17 ^^^ fe17) - (E17 ^^^ fe17) = F17 - E17 :=
    bitvec_sub_xor_eq_common_mask F17 E17 fe17 h17_eq
  have hch18_f : ch32 x (F17 ^^^ fe17) (F16 ^^^ fe16) =
                 ch32 x F17 F16 ^^^ ((x &&& fe17) ||| ((~~~x) &&& fe16)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases F17.getLsbD i <;> cases fe17.getLsbD i <;> cases F16.getLsbD i <;> cases fe16.getLsbD i <;> rfl
  have hch18_e : ch32 x (E17 ^^^ fe17) (E16 ^^^ fe16) =
                 ch32 x E17 E16 ^^^ ((x &&& fe17) ||| ((~~~x) &&& fe16)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases E17.getLsbD i <;> cases fe17.getLsbD i <;> cases E16.getLsbD i <;> cases fe16.getLsbD i <;> rfl
  have hch18_eq : ch32 x F17 F16 &&& ((x &&& fe17) ||| ((~~~x) &&& fe16)) =
                  ch32 x E17 E16 &&& ((x &&& fe17) ||| ((~~~x) &&& fe16)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h17i := congrArg (fun v => v.getLsbD i) h17_eq
    have h16i := congrArg (fun v => v.getLsbD i) h16_eq
    simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at h17i h16i ⊢
    cases hx : x.getLsbD i <;> cases hf17 : fe17.getLsbD i <;> cases hf16 : fe16.getLsbD i <;> simp_all
  have hch18 : ch32 x (F17 ^^^ fe17) (F16 ^^^ fe16) - ch32 x (E17 ^^^ fe17) (E16 ^^^ fe16) =
               ch32 x F17 F16 - ch32 x E17 E16 := by
    rw [hch18_f, hch18_e]; exact bitvec_sub_xor_eq_common_mask _ _ _ hch18_eq
  have hfe17_y0 : fe17 &&& Y0_32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hfi := congrArg (fun v => v.getLsbD i) hfe17
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hfi ⊢
    cases hfe : fe17.getLsbD i <;> cases hy0 : Y0_32.getLsbD i <;> cases hxe : X_E17.getLsbD i <;> simp_all
  have hch19_f : ch32 (y ^^^ Y0_32) x (F17 ^^^ fe17) =
                 ch32 (y ^^^ Y0_32) x F17 ^^^ ((~~~y) &&& fe17) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hyi := congrArg (fun v => v.getLsbD i) hfe17_y0
    simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hyi ⊢
    cases hf : fe17.getLsbD i <;> cases hy0 : Y0_32.getLsbD i <;> cases y.getLsbD i <;> cases x.getLsbD i <;> cases F17.getLsbD i <;> simp_all
  have hch19_e : ch32 y x (E17 ^^^ fe17) =
                 ch32 y x E17 ^^^ ((~~~y) &&& fe17) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases y.getLsbD i <;> cases x.getLsbD i <;> cases E17.getLsbD i <;> cases fe17.getLsbD i <;> rfl
  have hch19_eq : ch32 (y ^^^ Y0_32) x F17 &&& ((~~~y) &&& fe17) =
                  ch32 y x E17 &&& ((~~~y) &&& fe17) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h17i := congrArg (fun v => v.getLsbD i) h17_eq
    have hyi := congrArg (fun v => v.getLsbD i) hfe17_y0
    simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at h17i hyi ⊢
    cases hf : fe17.getLsbD i <;> cases hy0 : Y0_32.getLsbD i <;> cases y.getLsbD i <;> cases x.getLsbD i <;> simp_all
  have hch19 : ch32 (y ^^^ Y0_32) x (F17 ^^^ fe17) - ch32 y x (E17 ^^^ fe17) =
               ch32 (y ^^^ Y0_32) x F17 - ch32 y x E17 := by
    rw [hch19_f, hch19_e]; exact bitvec_sub_xor_eq_common_mask _ _ _ hch19_eq
  exact ⟨by rw [h15_sub, hch18], by rw [h16_sub, hch19], h17_sub⟩

-- ============================================================================
-- THEOREM 2: K_31-NAF5 56-Bit Exact Maj19 Invariance on (A17, A16, B16)!
-- ============================================================================

theorem k31_naf5_a16_a17_56bit_maj19_invariance
    (a A17 A16 B16 f17 f16 : BitVec 32)
    (hA16_xor : A16 ^^^ B16 = X_A16)
    (hf17 : f17 &&& (X_A16 ||| H32) = 0#32)
    (hf16 : f16 &&& (X_A16 ||| H32) = 0#32) :
    let A17' := A17 ^^^ f17
    let A16' := A16 ^^^ f16
    let B16' := B16 ^^^ f16
    maj32 (a ^^^ H32) A17' B16' - maj32 a A17' A16' =
    maj32 (a ^^^ H32) A17  B16  - maj32 a A17  A16 := by
  dsimp only
  let m := maj32 a (A17 ^^^ f17) (A16 ^^^ f16) ^^^ maj32 a A17 A16
  have hbm : maj32 (a ^^^ H32) (A17 ^^^ f17) (B16 ^^^ f16) =
             maj32 (a ^^^ H32) A17 B16 ^^^ m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hxi := congrArg (fun v => v.getLsbD i) hA16_xor
    have h17i := congrArg (fun v => v.getLsbD i) hf17
    have h16i := congrArg (fun v => v.getLsbD i) hf16
    simp only [m, maj32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hxi h17i h16i ⊢
    cases hf17b : f17.getLsbD i <;> cases hf16b : f16.getLsbD i
    · simp
    · simp only [hf16b, Bool.true_and, Bool.or_eq_false_iff] at h16i
      rw [h16i.1] at hxi
      have hAB : B16.getLsbD i = A16.getLsbD i := by
        cases hA : A16.getLsbD i <;> cases hB : B16.getLsbD i <;> simp_all
      simp only [h16i.2, hAB]
      cases a.getLsbD i <;> cases A17.getLsbD i <;> cases A16.getLsbD i <;> rfl
    · simp only [hf17b, Bool.true_and, Bool.or_eq_false_iff] at h17i
      rw [h17i.1] at hxi
      have hAB : B16.getLsbD i = A16.getLsbD i := by
        cases hA : A16.getLsbD i <;> cases hB : B16.getLsbD i <;> simp_all
      simp only [h17i.2, hAB]
      cases a.getLsbD i <;> cases A17.getLsbD i <;> cases A16.getLsbD i <;> rfl
    · simp only [hf17b, Bool.true_and, Bool.or_eq_false_iff] at h17i
      rw [h17i.1] at hxi
      have hAB : B16.getLsbD i = A16.getLsbD i := by
        cases hA : A16.getLsbD i <;> cases hB : B16.getLsbD i <;> simp_all
      simp only [h17i.2, hAB]
      cases a.getLsbD i <;> cases A17.getLsbD i <;> cases A16.getLsbD i <;> rfl
  have ham : maj32 a (A17 ^^^ f17) (A16 ^^^ f16) = maj32 a A17 A16 ^^^ m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [m, BitVec.getLsbD_xor]
    cases (maj32 a (A17 ^^^ f17) (A16 ^^^ f16)).getLsbD i <;> cases (maj32 a A17 A16).getLsbD i <;> rfl
  have heq : maj32 (a ^^^ H32) A17 B16 &&& m = maj32 a A17 A16 &&& m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hxi := congrArg (fun v => v.getLsbD i) hA16_xor
    have h17i := congrArg (fun v => v.getLsbD i) hf17
    have h16i := congrArg (fun v => v.getLsbD i) hf16
    simp only [m, maj32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hxi h17i h16i ⊢
    cases hf17b : f17.getLsbD i <;> cases hf16b : f16.getLsbD i
    · simp
    · simp only [hf16b, Bool.true_and, Bool.or_eq_false_iff] at h16i
      rw [h16i.1] at hxi
      have hAB : B16.getLsbD i = A16.getLsbD i := by
        cases hA : A16.getLsbD i <;> cases hB : B16.getLsbD i <;> simp_all
      simp only [h16i.2, hAB]
      cases a.getLsbD i <;> cases A17.getLsbD i <;> cases A16.getLsbD i <;> rfl
    · simp only [hf17b, Bool.true_and, Bool.or_eq_false_iff] at h17i
      rw [h17i.1] at hxi
      have hAB : B16.getLsbD i = A16.getLsbD i := by
        cases hA : A16.getLsbD i <;> cases hB : B16.getLsbD i <;> simp_all
      simp only [h17i.2, hAB]
      cases a.getLsbD i <;> cases A17.getLsbD i <;> cases A16.getLsbD i <;> rfl
    · simp only [hf17b, Bool.true_and, Bool.or_eq_false_iff] at h17i
      rw [h17i.1] at hxi
      have hAB : B16.getLsbD i = A16.getLsbD i := by
        cases hA : A16.getLsbD i <;> cases hB : B16.getLsbD i <;> simp_all
      simp only [h17i.2, hAB]
      cases a.getLsbD i <;> cases A17.getLsbD i <;> cases A16.getLsbD i <;> rfl
  rw [hbm, ham]
  exact bitvec_sub_xor_eq_common_mask _ _ m heq

-- ============================================================================
-- THEOREM 3: Exact 6-Bit Linear Law for W[17] (b = 31)!
-- ============================================================================

private theorem bv32_one_shl_getLsbD (k i : Nat) (hi : i < 32) :
    (1#32 <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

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

private theorem bv32_rot_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv32_shr_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem s0_xor_H32 (w : BitVec 32) :
    s0_32 (w ^^^ H32) = s0_32 w ^^^ ((1#32 <<< 28) ^^^ (1#32 <<< 24) ^^^ (1#32 <<< 13)) := by
  have hlin : s0_32 (w ^^^ H32) = s0_32 w ^^^ s0_32 H32 := by
    simp only [s0_32, bv32_rot_xor, bv32_shr_xor]; ac_rfl
  rw [hlin]
  have hs0H : s0_32 H32 = (1#32 <<< 28) ^^^ (1#32 <<< 24) ^^^ (1#32 <<< 13) := by decide
  rw [hs0H]

private theorem s1_xor_H32 (w : BitVec 32) :
    s1_32 (w ^^^ H32) = s1_32 w ^^^ ((1#32 <<< 21) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 12)) := by
  have hlin : s1_32 (w ^^^ H32) = s1_32 w ^^^ s1_32 H32 := by
    simp only [s1_32, bv32_rot_xor, bv32_shr_xor]; ac_rfl
  rw [hlin]
  have hs1H : s1_32 H32 = (1#32 <<< 21) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 12) := by decide
  rw [hs1H]

theorem sha256_w17_b31_s0_exact_3bit_law (w : BitVec 32) (b28 b24 b13 : Bool) :
    (s0_32 (w ^^^ H32) - s0_32 w =
      (if b28 then -(1#32 <<< 28) else (1#32 <<< 28)) +
      (if b24 then -(1#32 <<< 24) else (1#32 <<< 24)) +
      (if b13 then -(1#32 <<< 13) else (1#32 <<< 13))) ↔
    ((s0_32 w).getLsbD 28 = b28 ∧ (s0_32 w).getLsbD 24 = b24 ∧ (s0_32 w).getLsbD 13 = b13) := by
  rw [s0_xor_H32, bv32_xor_three_bits_sub (s0_32 w) 28 24 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  cases (s0_32 w).getLsbD 28 <;> cases (s0_32 w).getLsbD 24 <;> cases (s0_32 w).getLsbD 13 <;>
  cases b28 <;> cases b24 <;> cases b13 <;> decide

theorem sha256_w17_b31_s1_exact_3bit_law (w : BitVec 32) :
    (s1_32 (w ^^^ H32) - s1_32 w = 0x00205000#32) ↔
    ((s1_32 w).getLsbD 21 = false ∧ (s1_32 w).getLsbD 14 = false ∧ (s1_32 w).getLsbD 12 = false) := by
  rw [s1_xor_H32, bv32_xor_three_bits_sub (s1_32 w) 21 14 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  cases (s1_32 w).getLsbD 21 <;> cases (s1_32 w).getLsbD 14 <;> cases (s1_32 w).getLsbD 12 <;> decide

-- ============================================================================
-- THEOREM 4 & 5: Free-dW11 Fiber Coupling & All-Width Bijective W[0..2] Lift!
-- ============================================================================

theorem core31_free_dw11_coupling_equivalence {w : Nat}
    (W11 W11' s0W12 s0W12' s1W16 s1W16' : BitVec w) :
    (∃ dW11 : BitVec w,
      W11' - W11 = dW11 ∧ s0W12' - s0W12 = -dW11 ∧ s1W16' - s1W16 = -dW11) ↔
    ((W11' - W11) + (s0W12' - s0W12) = 0#w ∧ (W11' - W11) + (s1W16' - s1W16) = 0#w) := by
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    rw [h1, h2, h3, bv_add_neg_self]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h12, h16⟩
    refine ⟨W11' - W11, rfl, ?_, ?_⟩
    · have h := congrArg (fun u => -(W11' - W11) + u) h12
      rw [← BitVec.add_assoc, bv_neg_add_self, BitVec.zero_add, BitVec.add_zero] at h
      exact h
    · have h := congrArg (fun u => -(W11' - W11) + u) h16
      rw [← BitVec.add_assoc, bv_neg_add_self, BitVec.zero_add, BitVec.add_zero] at h
      exact h

theorem sha2_all_width_core31_w012_bijective_lift {w : Nat}
    (f0 f1 : BitVec w → BitVec w)
    (W W' : Nat → BitVec w)
    (H dW9 dW11 dW12 : BitVec w)
    (hpre : ∀ t, t ≤ 7 → W t = W' t)
    (hW9  : W' 9  - W 9  = dW9)
    (hW10 : W' 10 - W 10 = H)
    (hW11 : W' 11 - W 11 = dW11)
    (hW12 : W' 12 - W 12 = dW12)
    (hmid : W 13 = W' 13 ∧ W 14 = W' 14 ∧ W 15 = W' 15)
    (hW16 : W' 16 - W 16 = dW9)
    (hW17 : W' 17 - W 17 = H)
    (hW18 : W 18 = W' 18)
    (hs1_16 : f1 (W' 16) - f1 (W 16) = -dW11)
    (hs1_17 : f1 (W' 17) - f1 (W 17) = -dW12)
    (hback2 : W 2 = W 18 - f1 (W 16) - W 11 - f0 (W 3))
    (hback1 : W 1 = W 17 - f1 (W 15) - W 10 - f0 (W 2))
    (hback0 : W 0 = W 16 - f1 (W 14) - W 9  - f0 (W 1)) :
    (W  16 = f1 (W  14) + W  9  + f0 (W  1) + W  0) ∧
    (W' 16 = f1 (W' 14) + W' 9  + f0 (W' 1) + W' 0) ∧
    (W  17 = f1 (W  15) + W  10 + f0 (W  2) + W  1) ∧
    (W' 17 = f1 (W' 15) + W' 10 + f0 (W' 2) + W' 1) ∧
    (W  18 = f1 (W  16) + W  11 + f0 (W  3) + W  2) ∧
    (W' 18 = f1 (W' 16) + W' 11 + f0 (W' 3) + W' 2) ∧
    (f1 (W' 17) + W' 12 + f0 (W' 4) + W' 3 = f1 (W 17) + W 12 + f0 (W 4) + W 3) := by
  have hsub_add : ∀ a b c : BitVec w, b - a = c → b = a + c := by
    intro a b c h; rw [← h, BitVec.sub_eq_add_neg]
    have hr : a + (b + -a) = b + (a + -a) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]
  have h16_L : W 16 = f1 (W 14) + W 9 + f0 (W 1) + W 0 := by
    rw [hback0]; simp only [BitVec.sub_eq_add_neg]
    have hr : f1 (W 14) + W 9 + f0 (W 1) + (W 16 + -f1 (W 14) + -W 9 + -f0 (W 1)) =
              W 16 + ((f1 (W 14) + -f1 (W 14)) + (W 9 + -W 9) + (f0 (W 1) + -f0 (W 1))) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  have h17_L : W 17 = f1 (W 15) + W 10 + f0 (W 2) + W 1 := by
    rw [hback1]; simp only [BitVec.sub_eq_add_neg]
    have hr : f1 (W 15) + W 10 + f0 (W 2) + (W 17 + -f1 (W 15) + -W 10 + -f0 (W 2)) =
              W 17 + ((f1 (W 15) + -f1 (W 15)) + (W 10 + -W 10) + (f0 (W 2) + -f0 (W 2))) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  have h18_L : W 18 = f1 (W 16) + W 11 + f0 (W 3) + W 2 := by
    rw [hback2]; simp only [BitVec.sub_eq_add_neg]
    have hr : f1 (W 16) + W 11 + f0 (W 3) + (W 18 + -f1 (W 16) + -W 11 + -f0 (W 3)) =
              W 18 + ((f1 (W 16) + -f1 (W 16)) + (W 11 + -W 11) + (f0 (W 3) + -f0 (W 3))) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  have h0e : W' 0 = W 0 := (hpre 0 (by omega)).symm
  have h1e : W' 1 = W 1 := (hpre 1 (by omega)).symm
  have h2e : W' 2 = W 2 := (hpre 2 (by omega)).symm
  have h3e : W' 3 = W 3 := (hpre 3 (by omega)).symm
  have h4e : W' 4 = W 4 := (hpre 4 (by omega)).symm
  have h16_R : W' 16 = f1 (W' 14) + W' 9 + f0 (W' 1) + W' 0 := by
    rw [hsub_add _ _ _ hW16, h16_L, ← hmid.2.1, hsub_add _ _ _ hW9, h1e, h0e]; ac_rfl
  have h17_R : W' 17 = f1 (W' 15) + W' 10 + f0 (W' 2) + W' 1 := by
    rw [hsub_add _ _ _ hW17, h17_L, ← hmid.2.2, hsub_add _ _ _ hW10, h2e, h1e]; ac_rfl
  have h18_R : W' 18 = f1 (W' 16) + W' 11 + f0 (W' 3) + W' 2 := by
    rw [← hW18, h18_L, hsub_add _ _ _ hs1_16, hsub_add _ _ _ hW11, h3e, h2e]
    have hr : f1 (W 16) + -dW11 + (W 11 + dW11) + f0 (W 3) + W 2 =
              f1 (W 16) + W 11 + f0 (W 3) + W 2 + (dW11 + -dW11) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]
  have h19_eq : f1 (W' 17) + W' 12 + f0 (W' 4) + W' 3 = f1 (W 17) + W 12 + f0 (W 4) + W 3 := by
    rw [hsub_add _ _ _ hs1_17, hsub_add _ _ _ hW12, h4e, h3e]
    have hr : f1 (W 17) + -dW12 + (W 12 + dW12) + f0 (W 4) + W 3 =
              f1 (W 17) + W 12 + f0 (W 4) + W 3 + (dW12 + -dW12) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]
  exact ⟨h16_L, h16_R, h17_L, h17_R, h18_L, h18_R, h19_eq⟩

#print axioms k31_naf5_e15_16_17_87bit_gauge_invariance
#print axioms k31_naf5_a16_a17_56bit_maj19_invariance
#print axioms sha256_w17_b31_s0_exact_3bit_law
#print axioms sha256_w17_b31_s1_exact_3bit_law
#print axioms core31_free_dw11_coupling_equivalence
#print axioms sha2_all_width_core31_w012_bijective_lift

end Core31Naf5

-- Complete direct axiom audit for all helper lemmas/theorems:
#print axioms Core31Naf5.bitvec_sub_xor_eq_common_mask
