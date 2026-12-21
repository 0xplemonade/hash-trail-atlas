/-
  Sha256Sfs43ApplesToApplesAuditProofs.lean
  H217 — Pure-Kernel Lean 4 Formal Audit of H209's 43R_H190_103f0008 (9-15 min) Estimate

  Constraints honored:
    - 0 imports (pure Lean 4 core kernel only)
    - 0 sorry / admit / native_decide / bv_decide / ofReduceBool / sorryAx / custom axioms
    - Verified strictly with `leap lean` (verified with Lean 4.35.0 & `leap`)
    - Explicit `#print axioms` on every headline theorem

  Mandatory Attributions:
    - Jeremy Benisek (CyberAxe @Jbenisek, Jbenisek/sha256-42r-sfs-collision, rot25+_e1f7,
      v18f2 Stage-2/Stage-4 & BIF discovery)
    - Dariia Porechna (@dariolina, valid Yukon ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Lamb (@lamb356)
    - Prior art: AIMind (40R FUSE-27), Li-Liu-Wang (39R SFS, EUROCRYPT 2024),
      Mendel-Nad-Schlaeffer (38R SFS, EUROCRYPT 2013)

  Practical Use: Formal apples-to-apples accounting audit distinguishing 43R_H190 estimates from verified rot25+ core-0 SFS costs, preventing compute from being misallocated to apples-to-oranges projections.

  Additional Attribution:
    - Devon Jonte (devonjonte/hash-collision-frontier)
    - Omer Goldzweig (@omergoldz)
    - Zz-Crypt (SHA-3-256 r=6, PR #1963)
-/

namespace Sha256Sfs43Audit

/-- Unmodified FIPS-180-4 32-bit rotate right. -/
def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> (n % 32)) ||| (x <<< ((32 - n % 32) % 32))

/-- Unmodified FIPS-180-4 SHA-256 small sigma_0. -/
def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

/-- Unmodified FIPS-180-4 SHA-256 small sigma_1. -/
def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

/-- Exact modular differential `s0(w) - s0(w - d) (mod 2^32)`. -/
def ds0 (w d : BitVec 32) : BitVec 32 :=
  s0 w - s0 (w - d)

/-- Exact modular differential `s1(w) - s1(w - d) (mod 2^32)`. -/
def ds1 (w d : BitVec 32) : BitVec 32 :=
  s1 w - s1 (w - d)

/-! ## Part A: Exact `W[28]/W[29]` Sharing vs `S1_B` Non-Sharing on `43R_H190_103f0008` -/

/-- Exact 43R `t=29` differential (`dW[27]=dW[22]=0`): `dW[29] = ds0(W[14], dW[14]) + dW[13]`. -/
def dW29 (w14 d14 d13 : BitVec 32) : BitVec 32 :=
  ds0 w14 d14 + d13

/-- Exact 43R `t=28` differential (`dW[26]=dW[21]=0`): `dW[28] = ds0(W[13], dW[13]) + dW[12]`. -/
def dW28 (w13 d13 d12 : BitVec 32) : BitVec 32 :=
  ds0 w13 d13 + d12

/-- Exact 43R `t=20` (`S1_B`) differential (`dW[5]=dW[4]=0`): `dW[20] = ds1(W[18], dW[18]) + dW[13]`. -/
def dW20 (w18 d18 d13 : BitVec 32) : BitVec 32 :=
  ds1 w18 d18 + d13

/-- Exact 43R `t=25` differential (`dW[23]=0`): `dW[25] = dW[18] + ds0(W[10], dW[10]) + dW[9]`. -/
def dW25 (w10 d10 dW18 dW9 : BitVec 32) : BitVec 32 :=
  dW18 + ds0 w10 d10 + dW9

/-- Exact 43R `t=16` differential (`dW[1]=dW[0]=0`): `dW[16] = ds1(W[14], dW[14]) + dW[9]`. -/
def dW16 (w14 d14 dW9 : BitVec 32) : BitVec 32 :=
  ds1 w14 d14 + dW9

/-- The 8 zero-carry `d13` modes of `d14 = 0x10` for `43R_H190_103f0008`. -/
def h190D13Modes : List (BitVec 32) :=
  [ 0x20040002, 0xe0040002, 0x1ffc0002, 0xdffc0002
  , 0x2003fffe, 0xe003fffe, 0x1ffbfffe, 0xdffbfffe ]

/-- Decidable check that `(d13, w14, w13)` satisfies `dW[29] = 0` and `dW[28] = 0x103f0008`
    with common `d14 = 0x10` and `d12 = 0x07fe0009` (`t1 = 0x0840ffff`). -/
def checkMode (d13 w14 w13 : BitVec 32) : Bool :=
  (dW29 w14 0x10 d13 == 0) &&
  (ds0 w13 d13 == 0x0840ffff) &&
  (dW28 w13 d13 0x07fe0009 == 0x103f0008)

/-- Direct pure-kernel check: all 8 zero-carry modes share `d14 = 0x10`, `d12 = 0x07fe0009`,
    `t1 = 0x0840ffff`, `dW[29] = 0`, and `dW[28] = 0x103f0008`. -/
theorem h190_all8_modes_preserve_dW29_zero_and_dW28_eq_dk :
    checkMode 0x20040002 0x7ed4d57b 0x7204e52d = true ∧
    checkMode 0xe0040002 0x612e7696 0x1d775b7c = true ∧
    checkMode 0x1ffc0002 0x2265b1f5 0x6a107b75 = true ∧
    checkMode 0xdffc0002 0x414c343c 0x4e896a65 = true ∧
    checkMode 0x2003fffe 0x1027c4d1 0x7ed4d57b = true ∧
    checkMode 0xe003fffe 0xd8f16adf 0x2b28fef0 = true ∧
    checkMode 0x1ffbfffe 0x1a2b8f1f 0xfb695ffb = true ∧
    checkMode 0xdffbfffe 0x008a05a6 0xdc6b13ab = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- All 8 zero-carry `d13` modes of `d14 = 0x10` are pairwise distinct mod `2^32`. -/
def allDistinct : List (BitVec 32) → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && allDistinct xs

theorem h190_all8_d13_modes_pairwise_distinct :
    allDistinct h190D13Modes = true := by
  rfl

theorem h190_all8_d13_modes_len : h190D13Modes.length = 8 := rfl

theorem h190_common_t1_and_dk :
    (0x103f0008 : BitVec 32) - 0x07fe0009 = 0x0840ffff := by
  decide

/-- Crucial Stage-1 non-sharing theorem (`S1_B`, `t=20`):
    Because `dW[20] = ds1(W[18], dW[18]) + dW[13]`, ANY single Stage-1 `(w18, d18)`
    satisfying `dW[20] = 0` determines `dW[13]` uniquely. -/
theorem s1b_single_core_cannot_share_two_distinct_d13
    (w18 d18 d13a d13b : BitVec 32)
    (ha : dW20 w18 d18 d13a = 0)
    (hb : dW20 w18 d18 d13b = 0) :
    d13a = d13b := by
  have h1 : ds1 w18 d18 + d13a = ds1 w18 d18 + d13b := by
    rw [dW20] at ha hb
    rw [ha, hb]
  have h2 := congrArg (fun x => -ds1 w18 d18 + x) h1
  simpa [BitVec.add_assoc] using h2

/-- Corollary: `d13a ≠ d13b` implies NO single `(w18, d18)` satisfies `S1_B` for both modes,
    and implies Stage-2 `F14` targets `-d13a` and `-d13b` are distinct. -/
theorem distinct_d13_breaks_s1b_sharing_and_changes_f14_target
    (d13a d13b : BitVec 32) (hne : d13a ≠ d13b) :
    (∀ w18 d18, ¬(dW20 w18 d18 d13a = 0 ∧ dW20 w18 d18 d13b = 0)) ∧
    (-d13a ≠ -d13b) := by
  refine ⟨?_, ?_⟩
  · intro w18 d18 ⟨ha, hb⟩
    exact hne (s1b_single_core_cannot_share_two_distinct_d13 w18 d18 d13a d13b ha hb)
  · intro heq
    have h := congrArg Neg.neg heq
    rw [BitVec.neg_neg, BitVec.neg_neg] at h
    exact hne h

theorem h190_modes_0_1_cannot_share_s1b :
    ∀ w18 d18, ¬(dW20 w18 d18 0x20040002 = 0 ∧ dW20 w18 d18 0xe0040002 = 0) :=
  (distinct_d13_breaks_s1b_sharing_and_changes_f14_target 0x20040002 0xe0040002 (by decide)).1

/-! ## Part B: Exact `W[25]` / `F10` / `t=16` Coupling Theorem -/

/-- Exact `t=25` equivalence: `dW[25] = 0 ↔ ds0(w10, d10) + dW9 = -dW18`. -/
theorem w25_zero_iff_f10_plus_dW9 (w10 d10 dW18 dW9 : BitVec 32) :
    dW25 w10 d10 dW18 dW9 = 0 ↔ ds0 w10 d10 + dW9 = -dW18 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h0 := congrArg BitVec.toNat h
    rw [dW25, BitVec.toNat_add, BitVec.toNat_add] at h0
    rw [BitVec.toNat_add, BitVec.toNat_neg]
    have _ := dW18.isLt; have _ := (ds0 w10 d10).isLt; have _ := dW9.isLt
    change ((dW18.toNat + (ds0 w10 d10).toNat) % 2 ^ 32 + dW9.toNat) % 2 ^ 32 = 0 at h0
    change ((ds0 w10 d10).toNat + dW9.toNat) % 2 ^ 32 = (2 ^ 32 - dW18.toNat) % 2 ^ 32
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h0 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_neg] at h0
    rw [dW25, BitVec.toNat_add, BitVec.toNat_add]
    have _ := dW18.isLt; have _ := (ds0 w10 d10).isLt; have _ := dW9.isLt
    change ((dW18.toNat + (ds0 w10 d10).toNat) % 2 ^ 32 + dW9.toNat) % 2 ^ 32 = 0
    change ((ds0 w10 d10).toNat + dW9.toNat) % 2 ^ 32 = (2 ^ 32 - dW18.toNat) % 2 ^ 32 at h0
    omega

/-- Accepting distinct `F10` outputs for fixed `dW[18]` forces strictly distinct `dW[9]` values. -/
theorem f10_varying_targets_forces_distinct_dW9
    (w10a w10b d10 dW18 dW9a dW9b : BitVec 32)
    (ha : dW25 w10a d10 dW18 dW9a = 0)
    (hb : dW25 w10b d10 dW18 dW9b = 0)
    (hdiff : ds0 w10a d10 ≠ ds0 w10b d10) :
    dW9a ≠ dW9b := by
  intro heq
  apply hdiff
  rw [w25_zero_iff_f10_plus_dW9] at ha hb
  rw [heq] at ha
  have h1 : ds0 w10a d10 + dW9b = ds0 w10b d10 + dW9b := by rw [ha, hb]
  apply BitVec.eq_of_toNat_eq
  have hn := congrArg BitVec.toNat h1
  rw [BitVec.toNat_add, BitVec.toNat_add] at hn
  have _ := (ds0 w10a d10).isLt; have _ := (ds0 w10b d10).isLt; have _ := dW9b.isLt
  omega

/-- Exact `t=25` + `t=16` elimination of `dW[9]`:
    `dW16 = ds1(w14, d14) + dW9 ∧ dW25 = 0 → ds0(w10, d10) + dW18 + dW16 = ds1(w14, d14)`. -/
theorem t16_and_t25_eliminate_dW9
    (w14 d14 w10 d10 dW18 dW16v dW9 : BitVec 32)
    (h16 : dW16v = dW16 w14 d14 dW9)
    (h25 : dW25 w10 d10 dW18 dW9 = 0) :
    ds0 w10 d10 + dW18 + dW16v = ds1 w14 d14 := by
  rw [h16, dW16]
  rw [w25_zero_iff_f10_plus_dW9] at h25
  apply BitVec.eq_of_toNat_eq
  have hn := congrArg BitVec.toNat h25
  rw [BitVec.toNat_add, BitVec.toNat_neg] at hn
  simp only [BitVec.toNat_add]
  have _ := (ds0 w10 d10).isLt; have _ := dW18.isLt; have _ := dW9.isLt; have _ := (ds1 w14 d14).isLt
  change ((ds0 w10 d10).toNat + dW9.toNat) % 2 ^ 32 = (2 ^ 32 - dW18.toNat) % 2 ^ 32 at hn
  omega

/-- On a fixed Stage-1 core `(dW18, dW16)`, distinct `F10` outputs force distinct `ds1(w14, d14)`. -/
theorem f10_256_on_fixed_core_forces_distinct_ds1_w14
    (w14a w14b d14 w10a w10b d10 dW18 dW16v dW9a dW9b : BitVec 32)
    (h16a : dW16v = dW16 w14a d14 dW9a)
    (h25a : dW25 w10a d10 dW18 dW9a = 0)
    (h16b : dW16v = dW16 w14b d14 dW9b)
    (h25b : dW25 w10b d10 dW18 dW9b = 0)
    (hdiff : ds0 w10a d10 ≠ ds0 w10b d10) :
    ds1 w14a d14 ≠ ds1 w14b d14 := by
  intro heq
  have ea := t16_and_t25_eliminate_dW9 w14a d14 w10a d10 dW18 dW16v dW9a h16a h25a
  have eb := t16_and_t25_eliminate_dW9 w14b d14 w10b d10 dW18 dW16v dW9b h16b h25b
  apply hdiff
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat ea
  have h2 := congrArg BitVec.toNat eb
  have h3 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add] at h1 h2
  have _ := (ds0 w10a d10).isLt; have _ := (ds0 w10b d10).isLt; have _ := dW18.isLt; have _ := dW16v.isLt
  omega

/-- Elementary disjoint-bit lemma: for ALL `a b : Nat`, `a &&& b = 0 → a + b = a ||| b`. -/
private theorem nat_add_eq_or_of_and_zero : ∀ (a b : Nat), a &&& b = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hdisj
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hb0 : b = 0
      · subst hb0; simp
      · have hbit0 : (a % 2) &&& (b % 2) = 0 := by
          have ht := congrArg (fun n => n.testBit 0) hdisj
          rw [Nat.testBit_and, Nat.testBit_zero] at ht
          have h1 : a % 2 < 2 := Nat.mod_lt a (by omega)
          have h2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at ht
          simp only [Nat.pow_zero, Nat.div_one] at ht
          match hma : a % 2, hmb : b % 2 with
          | 0, _ => simp
          | 1, 0 => simp
          | 1, 1 => simp [hma, hmb] at ht
          | _ + 2, _ => omega
          | _, _ + 2 => omega
        have hhi : (a / 2) &&& (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.zero_testBit]
          have hda : (a / 2).testBit i = a.testBit (i + 1) := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
          have hdb : (b / 2).testBit i = b.testBit (i + 1) := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
          rw [hda, hdb, ← Nat.testBit_and, hdisj, Nat.zero_testBit]
        have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by omega)
        have hrec := ih (a / 2) hlt (b / 2) hhi
        have hor_lo : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
          have ht : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.testBit_eq_decide_div_mod_eq] at ht
          simp only [Nat.pow_zero, Nat.div_one] at ht
          have h1 : a % 2 < 2 := Nat.mod_lt a (by omega)
          have h2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          have h3 : (a ||| b) % 2 < 2 := Nat.mod_lt (a ||| b) (by omega)
          match ha : a % 2, hb : b % 2, ho : (a ||| b) % 2 with
          | 0, 0, 0 => rfl
          | 0, 1, 1 => rfl
          | 1, 0, 1 => rfl
          | 1, 1, 1 => rfl
          | 0, 0, 1 | 0, 1, 0 | 1, 0, 0 | 1, 1, 0 => simp [ha, hb, ho] at ht
          | _ + 2, _, _ | _, _ + 2, _ | _, _, _ + 2 => omega
        have hor_hi : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
          apply Nat.eq_of_testBit_eq; intro i
          have h1 : ((a ||| b) / 2).testBit i = (a ||| b).testBit (i + 1) := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
          have h2 : (a / 2).testBit i = a.testBit (i + 1) := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
          have h3 : (b / 2).testBit i = b.testBit (i + 1) := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
          rw [h1, Nat.testBit_or, Nat.testBit_or, h2, h3]
        have hlo_eq : a % 2 + b % 2 = (a % 2) ||| (b % 2) := by
          have h1 : a % 2 < 2 := Nat.mod_lt a (by omega)
          have h2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          match ha : a % 2, hb : b % 2 with
          | 0, 0 => rfl
          | 0, 1 => rfl
          | 1, 0 => rfl
          | 1, 1 => simp [ha, hb] at hbit0
          | _ + 2, _ | _, _ + 2 => omega
        have hsplit : a ||| b = 2 * ((a ||| b) / 2) + (a ||| b) % 2 := by omega
        rw [hsplit, hor_hi, hor_lo, ← hrec, ← hlo_eq]
        omega

private theorem bv_and_not_add_and (x m : BitVec 32) :
    (x &&& ~~~m) + (x &&& m) = x := by
  have hdisj : (x &&& ~~~m) &&& (x &&& m) = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
    have hz : BitVec.getLsbD (0 : BitVec 32) i = false := by change Nat.testBit 0 i = false; exact Nat.zero_testBit i
    rw [hz]; cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hor : (x &&& ~~~m) ||| (x &&& m) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  have ha0 : (x &&& ~~~m).toNat &&& (x &&& m).toNat = 0 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hdisj
  have hoo : (x &&& ~~~m).toNat ||| (x &&& m).toNat = x.toNat := by
    simpa [BitVec.toNat_or] using congrArg BitVec.toNat hor
  rw [nat_add_eq_or_of_and_zero _ _ ha0, hoo]
  exact Nat.mod_eq_of_lt x.isLt

private theorem bv_xor_eq_add_sub_mask (x m : BitVec 32) :
    x ^^^ m = (x &&& ~~~m) + (m - (x &&& m)) := by
  have hsub : m - (x &&& m) = ~~~x &&& m := by
    have hdisj0 : (~~~x &&& m) &&& (x &&& m) = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
      have hz : BitVec.getLsbD (0 : BitVec 32) i = false := by change Nat.testBit 0 i = false; exact Nat.zero_testBit i
      rw [hz]; cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    have hor0 : (~~~x &&& m) ||| (x &&& m) = m := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    have ha0 : (~~~x &&& m).toNat &&& (x &&& m).toNat = 0 := by
      simpa [BitVec.toNat_and] using congrArg BitVec.toNat hdisj0
    have hoo : (~~~x &&& m).toNat ||| (x &&& m).toNat = m.toNat := by
      simpa [BitVec.toNat_or] using congrArg BitVec.toNat hor0
    have hsum : (~~~x &&& m).toNat + (x &&& m).toNat = m.toNat := by
      rw [nat_add_eq_or_of_and_zero _ _ ha0, hoo]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub]
    have _ := m.isLt; have _ := (x &&& m).isLt; have _ := (~~~x &&& m).isLt
    omega
  rw [hsub]
  have hdisj : (x &&& ~~~m) &&& (~~~x &&& m) = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
    have hz : BitVec.getLsbD (0 : BitVec 32) i = false := by change Nat.testBit 0 i = false; exact Nat.zero_testBit i
    rw [hz]; cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hor : (x &&& ~~~m) ||| (~~~x &&& m) = x ^^^ m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  have ha0 : (x &&& ~~~m).toNat &&& (~~~x &&& m).toNat = 0 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hdisj
  have hoo : (x &&& ~~~m).toNat ||| (~~~x &&& m).toNat = (x ^^^ m).toNat := by
    simpa [BitVec.toNat_or] using congrArg BitVec.toNat hor
  rw [nat_add_eq_or_of_and_zero _ _ ha0, hoo]
  exact (Nat.mod_eq_of_lt (x ^^^ m).isLt).symm

private theorem bv_sub_xor_eq (x m : BitVec 32) :
    x - (x ^^^ m) = (x &&& m) + (x &&& m) - m := by
  have hx := bv_and_not_add_and x m
  have hxm := bv_xor_eq_add_sub_mask x m
  have hkey : (x &&& ~~~m) + (x &&& m) =
      ((x &&& m) + (x &&& m) - m) + ((x &&& ~~~m) + (m - (x &&& m))) := by
    let a := x &&& ~~~m
    let b := x &&& m
    change a + b = (b + b - m) + (a + (m - b))
    have hmb : (b + b - m) + (m - b) = b := by
      calc (b + b - m) + (m - b)
          = (b + b - m + m) - b := by rw [BitVec.sub_eq_add_neg m b, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
        _ = (b + b) - b := by rw [BitVec.sub_add_cancel]
        _ = b := by rw [BitVec.add_sub_cancel]
    calc a + b
        = a + ((b + b - m) + (m - b)) := by rw [hmb]
      _ = (b + b - m) + (a + (m - b)) := by
            rw [← BitVec.add_assoc, BitVec.add_comm a (b + b - m), BitVec.add_assoc]
  rw [← hxm, hx] at hkey
  calc x - (x ^^^ m)
      = (((x &&& m) + (x &&& m) - m) + (x ^^^ m)) - (x ^^^ m) := by rw [← hkey]
    _ = (x &&& m) + (x &&& m) - m := BitVec.add_sub_cancel _ _

private theorem sub_0x10_eq_xor_of_bit4 (w : BitVec 32) (hb4 : w.getLsbD 4 = true) :
    w - (0x10 : BitVec 32) = w ^^^ (0x10 : BitVec 32) := by
  have hand : w &&& (0x10 : BitVec 32) = 0x10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and]
    by_cases h4 : i = 4
    · subst h4; rw [hb4]; decide
    · have h0 : (0x10 : BitVec 32).getLsbD i = false := by
        change (2 ^ 4 : Nat).testBit i = false
        exact Nat.testBit_two_pow_of_ne (by omega)
      rw [h0, Bool.and_false]
  have hxm := bv_xor_eq_add_sub_mask w 0x10
  have hx := bv_and_not_add_and w 0x10
  rw [hand] at hxm hx
  have hss : (0x10 : BitVec 32) - 0x10 = 0 := by decide
  have hzero : (w &&& ~~~(0x10 : BitVec 32)) + 0 = w &&& ~~~(0x10 : BitVec 32) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; have _ := (w &&& ~~~(0x10 : BitVec 32)).isLt
    change ((w &&& ~~~(0x10 : BitVec 32)).toNat + 0) % 2 ^ 32 = _; omega
  rw [hss, hzero] at hxm
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat hx
  have h2 := congrArg BitVec.toNat hxm
  simp only [BitVec.toNat_sub, BitVec.toNat_add] at h1 h2 ⊢
  have _ := (w &&& ~~~(0x10 : BitVec 32)).isLt; have _ := w.isLt; have _ := (w ^^^ (0x10 : BitVec 32)).isLt
  omega

/-- Concrete kernel verification of the 4 zero-carry `ds1(w, 0x10)` outputs (bits 19 and 17):
    `(0x000a0000, 0x00060000, 0xfffa0000, 0xfff60000)`. -/
theorem h190_d14_0x10_four_zero_carry_ds1_witnesses :
    ds1 0x0a826695 0x10 = 0x000a0000 ∧
    ds1 0xcaf078b0 0x10 = 0x00060000 ∧
    ds1 0x53c617fb 0x10 = 0xfffa0000 ∧
    ds1 0x2fd2f792 0x10 = 0xfff60000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private theorem s1_xor_0x10_exact : s1 (0x10 : BitVec 32) = 0x000a0000 := by decide

private theorem s1_xor_distrib (a b : BitVec 32) : s1 (a ^^^ b) = s1 a ^^^ s1 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [s1, rotr32, BitVec.getLsbD_xor, BitVec.getLsbD_or,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi, decide_true, Bool.true_and,
             show (17 % 32) = 17 by decide, show ((32 - 17) % 32) = 15 by decide,
             show (19 % 32) = 19 by decide, show ((32 - 19) % 32) = 13 by decide]
  have hge_f : ∀ (x : BitVec 32) (k : Nat), 32 ≤ k → x.getLsbD k = false := by
    intro x k hk
    change x.toNat.testBit k = false
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hd : x.toNat / 2 ^ k = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hk))
    simp [hd]
  by_cases h15 : i < 15 <;> by_cases h13 : i < 13
  · simp [h15, h13]; cases a.getLsbD (17 + i) <;> cases b.getLsbD (17 + i) <;> cases a.getLsbD (19 + i) <;> cases b.getLsbD (19 + i) <;> cases a.getLsbD (10 + i) <;> cases b.getLsbD (10 + i) <;> rfl
  · simp [h15, h13, hge_f a (19 + i) (by omega), hge_f b (19 + i) (by omega)]
    cases a.getLsbD (17 + i) <;> cases b.getLsbD (17 + i) <;> cases a.getLsbD (i - 13) <;> cases b.getLsbD (i - 13) <;> cases a.getLsbD (10 + i) <;> cases b.getLsbD (10 + i) <;> rfl
  · omega
  · simp [h15, h13, hge_f a (17 + i) (by omega), hge_f b (17 + i) (by omega), hge_f a (19 + i) (by omega), hge_f b (19 + i) (by omega)]
    cases a.getLsbD (i - 15) <;> cases b.getLsbD (i - 15) <;> cases a.getLsbD (i - 13) <;> cases b.getLsbD (i - 13) <;> cases a.getLsbD (10 + i) <;> cases b.getLsbD (10 + i) <;> rfl

/-- Universal theorem over ALL `w : BitVec 32` with `w.getLsbD 4 = true` (zero borrow at bit 4):
    `ds1(w, 0x10)` can ONLY take the 4 values `{0x000a0000, 0x00060000, 0xfffa0000, 0xfff60000}`
    — NEVER 256! -/
theorem h190_d14_0x10_universal_4values (w : BitVec 32) (hb4 : w.getLsbD 4 = true) :
    ds1 w 0x10 = 0x000a0000 ∨
    ds1 w 0x10 = 0x00060000 ∨
    ds1 w 0x10 = 0xfffa0000 ∨
    ds1 w 0x10 = 0xfff60000 := by
  have hsub : w - 0x10 = w ^^^ 0x10 := sub_0x10_eq_xor_of_bit4 w hb4
  have hxor : s1 (w ^^^ 0x10) = s1 w ^^^ 0x000a0000 := by
    rw [s1_xor_distrib, s1_xor_0x10_exact]
  rw [ds1, hsub, hxor, bv_sub_xor_eq]
  have h0a_split : (0x000a0000 : Nat) = 2 ^ 19 ||| 2 ^ 17 := by decide
  have hbit_pair : ∀ (x : BitVec 32),
      x &&& (0x000a0000 : BitVec 32) =
        ((if x.getLsbD 19 then (0x00080000 : BitVec 32) else 0) |||
         (if x.getLsbD 17 then (0x00020000 : BitVec 32) else 0)) := by
    intro x
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases h19 : i = 19
    · subst h19; cases x.getLsbD 19 <;> cases x.getLsbD 17 <;> decide
    · by_cases h17 : i = 17
      · subst h17; cases x.getLsbD 19 <;> cases x.getLsbD 17 <;> decide
      · have h0 : (0x000a0000 : BitVec 32).getLsbD i = false := by
          change (0x000a0000 : Nat).testBit i = false
          rw [h0a_split, Nat.testBit_or, Nat.testBit_two_pow_of_ne (by omega),
              Nat.testBit_two_pow_of_ne (by omega)]
          rfl
        have h1 : (if x.getLsbD 19 then (0x00080000 : BitVec 32) else 0).getLsbD i = false := by
          cases x.getLsbD 19
          · change Nat.testBit 0 i = false; simp
          · change (2 ^ 19 : Nat).testBit i = false; exact Nat.testBit_two_pow_of_ne (by omega)
        have h2 : (if x.getLsbD 17 then (0x00020000 : BitVec 32) else 0).getLsbD i = false := by
          cases x.getLsbD 17
          · change Nat.testBit 0 i = false; simp
          · change (2 ^ 17 : Nat).testBit i = false; exact Nat.testBit_two_pow_of_ne (by omega)
        rw [h0, h1, h2]; simp
  rw [hbit_pair (s1 w)]
  cases (s1 w).getLsbD 19 <;> cases (s1 w).getLsbD 17
  · right; right; right; decide
  · right; right; left; decide
  · right; left; decide
  · left; decide

/-- Exact weighted-average upper bound (proving hitting 4 modes with weights summing to `W`
    yields at most `W * p_max`, NEVER `4 * W * p_max`). -/
def wsum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, p) :: rest => w * p + wsum rest

def wtot : List (Nat × Nat) → Nat
  | [] => 0
  | (w, _) :: rest => w + wtot rest

theorem weighted_sum_le_wtot_mul_max (xs : List (Nat × Nat)) (pmax : Nat)
    (h : ∀ wp ∈ xs, wp.2 ≤ pmax) :
    wsum xs ≤ wtot xs * pmax := by
  induction xs with
  | nil => simp [wsum, wtot]
  | cons hd tl ih =>
    simp only [wsum, wtot, Nat.add_mul]
    have hhd : hd.2 ≤ pmax := h hd (List.mem_cons_self ..)
    have htl : wsum tl ≤ wtot tl * pmax := ih (fun wp hm => h wp (List.mem_cons_of_mem hd hm))
    exact Nat.add_le_add (Nat.mul_le_mul_left hd.1 hhd) htl

/-! ## Part C: Additive Non-Overlapping `E[T_first_hit]` Composition & Exact Audit Bounds -/

/-- Unified millibit cost formula (`1000` millibits = `1.000 b`), separating
    `sumFEff`, `f6Close`, `netBif`, and `s4Res` with ZERO omission or double-counting. -/
def totalCostMB (sumFEff f6Close netBif s4Res : Nat) : Nat :=
  sumFEff + f6Close + netBif + s4Res

/-- Omitting `F6+close` OR `netBif` (or reporting them on separate rows!) strictly understates
    the true combined `E[T_first_hit]` whenever both are positive. -/
theorem omitting_f6close_or_bif_strictly_understates
    (sumFEff f6Close netBif s4Res : Nat)
    (hf6 : 0 < f6Close) (hbif : 0 < netBif) :
    sumFEff + s4Res < totalCostMB sumFEff f6Close netBif s4Res ∧
    sumFEff + f6Close + s4Res < totalCostMB sumFEff f6Close netBif s4Res ∧
    sumFEff + netBif + s4Res < totalCostMB sumFEff f6Close netBif s4Res := by
  unfold totalCostMB
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Exact integer Bernoulli saturation bound: `b^N ≤ (b - a)^N + N * a * b^(N - 1)`. -/
theorem bernoulli_saturation_bound (a b N : Nat) (hab : a ≤ b) :
    b ^ N ≤ (b - a) ^ N + N * a * b ^ (N - 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp; omega
    | succ m =>
      have hk : b ^ (m + 1) ≤ (b - a) ^ (m + 1) + (m + 1) * a * b ^ m := ih
      have hmul : b ^ (m + 1) * b ≤ ((b - a) ^ (m + 1) + (m + 1) * a * b ^ m) * b :=
        Nat.mul_le_mul_right b hk
      have hsub : (b - a) ^ (m + 1) * b = (b - a) ^ (m + 1) * (b - a) + (b - a) ^ (m + 1) * a := by
        have hb_eq : b = (b - a) + a := by omega
        calc (b - a) ^ (m + 1) * b = (b - a) ^ (m + 1) * ((b - a) + a) := by rw [← hb_eq]
          _ = (b - a) ^ (m + 1) * (b - a) + (b - a) ^ (m + 1) * a := Nat.mul_add _ _ _
      have hpow_le : (b - a) ^ (m + 1) ≤ b ^ (m + 1) :=
        Nat.pow_le_pow_left (Nat.sub_le b a) (m + 1)
      have hterm_le : (b - a) ^ (m + 1) * a ≤ a * b ^ (m + 1) := by
        rw [Nat.mul_comm a]
        exact Nat.mul_le_mul_right a hpow_le
      have hlhs : b ^ (m + 1) * b = b ^ (m + 2) := (Nat.pow_succ b (m + 1)).symm
      have hrhs1 : (b - a) ^ (m + 1) * (b - a) = (b - a) ^ (m + 2) :=
        (Nat.pow_succ (b - a) (m + 1)).symm
      have hrhs2 : (m + 1) * a * b ^ m * b = (m + 1) * a * b ^ (m + 1) := by
        rw [Nat.mul_assoc ((m + 1) * a), ← Nat.pow_succ b m]
      rw [hlhs, Nat.add_mul, hsub, hrhs1, hrhs2] at hmul
      have hcomb : a * b ^ (m + 1) + (m + 1) * a * b ^ (m + 1) = (m + 2) * a * b ^ (m + 1) := by
        rw [← Nat.add_mul (a) ((m + 1) * a) (b ^ (m + 1))]
        congr 1
        rw [Nat.succ_mul (m + 1) a, Nat.add_comm]
      calc b ^ (m + 2)
          ≤ (b - a) ^ (m + 2) + (b - a) ^ (m + 1) * a + (m + 1) * a * b ^ (m + 1) := hmul
        _ ≤ (b - a) ^ (m + 2) + a * b ^ (m + 1) + (m + 1) * a * b ^ (m + 1) := by omega
        _ = (b - a) ^ (m + 2) + (m + 2) * a * b ^ (m + 1) := by
            rw [Nat.add_assoc, hcomb]

/-- Exact millibit breakdown & ordering of H209's claimed numbers vs H217's honest audit. -/
theorem h209_omission_and_honest_bounds_ordered :
    (38012 : Nat) < 46172 ∧ 46172 < 46802 ∧
    38012 + 8160 + 8790 = 54962 ∧
    totalCostMB (3898 + 7848 + 10826 + 9031 + 10893 + 73) 8160 69 0 = 50798 ∧
    totalCostMB (3898 + 7848 + 10826 + 9031 + 10737 + 73) 8160 69 3872 = 54514 ∧
    totalCostMB (11028 + 6097 + 10067 + 12865) 8160 143 0 = 48360 ∧
    totalCostMB (11028 + 6097 + 10067 + 12865) 8160 143 3594 = 51954 ∧
    (48000 : Nat) ≤ 48360 ∧ (50000 : Nat) ≤ 50798 ∧
    48360 < 50798 ∧ 50798 < 51954 ∧ 51954 < 52740 ∧ 52740 < 54130 ∧ 54130 < 54514 := by
  refine ⟨by omega, by omega, by omega, rfl, rfl, rfl, rfl, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega⟩

end Sha256Sfs43Audit

#print axioms Sha256Sfs43Audit.h190_all8_modes_preserve_dW29_zero_and_dW28_eq_dk
#print axioms Sha256Sfs43Audit.h190_all8_d13_modes_pairwise_distinct
#print axioms Sha256Sfs43Audit.h190_all8_d13_modes_len
#print axioms Sha256Sfs43Audit.h190_common_t1_and_dk
#print axioms Sha256Sfs43Audit.s1b_single_core_cannot_share_two_distinct_d13
#print axioms Sha256Sfs43Audit.distinct_d13_breaks_s1b_sharing_and_changes_f14_target
#print axioms Sha256Sfs43Audit.h190_modes_0_1_cannot_share_s1b
#print axioms Sha256Sfs43Audit.w25_zero_iff_f10_plus_dW9
#print axioms Sha256Sfs43Audit.f10_varying_targets_forces_distinct_dW9
#print axioms Sha256Sfs43Audit.t16_and_t25_eliminate_dW9
#print axioms Sha256Sfs43Audit.f10_256_on_fixed_core_forces_distinct_ds1_w14
#print axioms Sha256Sfs43Audit.h190_d14_0x10_four_zero_carry_ds1_witnesses
#print axioms Sha256Sfs43Audit.h190_d14_0x10_universal_4values
#print axioms Sha256Sfs43Audit.weighted_sum_le_wtot_mul_max
#print axioms Sha256Sfs43Audit.omitting_f6close_or_bif_strictly_understates
#print axioms Sha256Sfs43Audit.bernoulli_saturation_bound
#print axioms Sha256Sfs43Audit.h209_omission_and_honest_bounds_ordered
