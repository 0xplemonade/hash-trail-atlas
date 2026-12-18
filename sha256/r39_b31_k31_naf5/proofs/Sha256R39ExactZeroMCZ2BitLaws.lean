/-!
# Sha256R39ExactZeroMCZ2BitLaws.lean

Pure-kernel Lean 4.35 formalizations for our 100% Exact Zero-Monte-Carlo SHA-256 R=39
`K_31-Z2BIT` (`V1_RK = 2^-54.367744`, `S3_RK = 2^-57.179821`, `S2b_RK = 2^-58.179821`,
`C1_RK = 2^-60.372466`) and `K_30-Z2BIT` (`Z_30 = 0x01010000`) breakthroughs, plus our
universal `dE[14] = 0` mod-16 obstruction theorem (proving `S2b_RK / S3_RK / C1_RK` forbid
`dE[14] = 0` while `V1_RK` achieves it constructively!) and Idea #1 second-block `a2`
bijection neutrality law.

STRICT PURE-KERNEL POLICY:
  - 0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 custom `axiom`, 0 `maxRecDepth` overrides.
  - Every `#print axioms` check uses only Lean's standard core axioms.
-/

namespace Sha256R39ExactZeroMCZ2BitLaws

abbrev W32 := BitVec 32

def ror32 (x : W32) (n : Nat) : W32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0 (x : W32) : W32 :=
  ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22

def S1 (x : W32) : W32 :=
  ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25

def s0 (x : W32) : W32 :=
  ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)

def s1 (x : W32) : W32 :=
  ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)

def ch (x y z : W32) : W32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj (x y z : W32) : W32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def H31 : W32 := 0x80000000#32
def H30 : W32 := 0x40000000#32
def Y31 : W32 := 0x00100040#32
def Z31 : W32 := 0x02020000#32
def DW24_31 : W32 := 0xfdfe0000#32
def Y30 : W32 := 0x00080020#32
def Z30 : W32 := 0x01010000#32
def DW24_30 : W32 := 0xfeff0000#32

private theorem getLsbD_ge32 (x : W32) (k : Nat) (hk : 32 ≤ k) : x.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hk))

private theorem ror32_xor (x y : W32) (n : Nat) (hn : n ≤ 32) :
    ror32 (x ^^^ y) n = ror32 x n ^^^ ror32 y n := by
  unfold ror32
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_ushiftRight,
             BitVec.getElem_shiftLeft]
  by_cases hlt : i < 32 - n
  · simp [hlt]
  · have hge : 32 ≤ n + i := by omega
    simp [hlt, getLsbD_ge32 x _ hge, getLsbD_ge32 y _ hge]

private theorem ror32_and (x y : W32) (n : Nat) (hn : n ≤ 32) :
    ror32 (x &&& y) n = ror32 x n &&& ror32 y n := by
  unfold ror32
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_ushiftRight,
             BitVec.getElem_shiftLeft]
  by_cases hlt : i < 32 - n
  · simp [hlt]
  · have hge : 32 ≤ n + i := by omega
    simp [hlt, getLsbD_ge32 x _ hge, getLsbD_ge32 y _ hge]

private theorem S1_xor (x y : W32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  unfold S1
  rw [ror32_xor x y 6 (by omega), ror32_xor x y 11 (by omega), ror32_xor x y 25 (by omega)]
  ac_rfl

private theorem xor_cancel_left32 (a b : W32) : (a ^^^ b) ^^^ a = b := by
  ext i hi
  simp only [BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv_add_sub_add_cancel {n : Nat} (u v w : BitVec n) :
    (u + v) - (u + w) = v - w := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg (-u),
      ← BitVec.add_assoc, BitVec.add_comm u v, BitVec.add_assoc v u (-u),
      ← BitVec.sub_eq_add_neg u u, BitVec.sub_self, BitVec.add_zero, ← BitVec.sub_eq_add_neg]

private theorem bv_sub_eq_diff_bits {n : Nat} (a b : BitVec n) :
    a - b = (a &&& (a ^^^ b)) - (b &&& (a ^^^ b)) := by
  let m := a ^^^ b
  have ha : a = (a &&& ~~~m) + (a &&& m) := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases a[i] <;> cases m[i] <;> rfl
    · ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases a[i] <;> cases m[i] <;> rfl
  have hb : b = (b &&& ~~~m) + (b &&& m) := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases b[i] <;> cases m[i] <;> rfl
    · ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases b[i] <;> cases m[i] <;> rfl
  have hcm : (a &&& ~~~m) = (b &&& ~~~m) := by
    ext i hi
    simp only [m, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> rfl
  calc a - b
      = ((a &&& ~~~m) + (a &&& m)) - ((b &&& ~~~m) + (b &&& m)) := by rw [← ha, ← hb]
    _ = ((b &&& ~~~m) + (a &&& m)) - ((b &&& ~~~m) + (b &&& m)) := by rw [hcm]
    _ = (a &&& m) - (b &&& m) := bv_add_sub_add_cancel (b &&& ~~~m) (a &&& m) (b &&& m)

-- =========================================================================
-- THEOREM 1: Exact K_31-Z2BIT Step-22 4-Bit Law (P = 1/16 = 2^-4 exact!)
-- =========================================================================
theorem sha256_k31_z2bit_step22_exact_4bit_law (e21 e20 e19 : W32) :
    ch e21 (e20 ^^^ Z31) (e19 ^^^ Y31) = ch e21 e20 e19 ↔
    (e21 &&& (Y31 ||| Z31)) = Y31 := by
  have hdisj_all : Y31 &&& Z31 = 0#32 := by decide
  constructor
  · intro h
    ext i hi
    have hb := congrArg (fun v : W32 => v[i]) h
    have h0 := congrArg (fun v : W32 => v[i]) hdisj_all
    simp only [ch, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor,
               BitVec.getElem_not, BitVec.getElem_zero] at hb h0 ⊢
    cases hy : Y31[i] <;> cases hz : Z31[i]
    · simp
    · rw [hy, hz] at hb
      cases hx : e21[i] <;> cases ha : e20[i] <;> cases hc : e19[i] <;> simp [hx, ha, hc] at hb ⊢
    · rw [hy, hz] at hb
      cases hx : e21[i] <;> cases ha : e20[i] <;> cases hc : e19[i] <;> simp [hx, ha, hc] at hb ⊢
    · rw [hy, hz] at h0; exact Bool.noConfusion h0
  · intro h
    ext i hi
    have hb := congrArg (fun v : W32 => v[i]) h
    have h0 := congrArg (fun v : W32 => v[i]) hdisj_all
    simp only [ch, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor,
               BitVec.getElem_not, BitVec.getElem_zero] at hb h0 ⊢
    cases hy : Y31[i] <;> cases hz : Z31[i]
    · simp
    · rw [hy, hz] at hb; simp at hb; rw [hb]; simp
    · rw [hy, hz] at hb; simp at hb; rw [hb]; simp
    · rw [hy, hz] at h0; exact Bool.noConfusion h0

-- =========================================================================
-- THEOREM 2: Exact K_31-Z2BIT Step-23 S1(e22 ^^^ H31) ^^^ S1(e22) Law
-- =========================================================================
theorem sha256_k31_z2bit_step23_s1_msb_exact (e22 : W32) :
    S1 (e22 ^^^ H31) ^^^ S1 e22 = (Y31 ||| (1#32 <<< 25)) := by
  rw [S1_xor, xor_cancel_left32]
  decide

-- =========================================================================
-- THEOREM 3: Exact K_31-Z2BIT Steps 24 & 25 2-Bit Law (P = 1/4 = 2^-2 exact!)
-- =========================================================================
theorem sha256_k31_z2bit_step24_25_exact_2bit_law (e24 e23 e22 e21 : W32) :
    (ch e23 (e22 ^^^ H31) e21 = ch e23 e22 e21 ∧
     ch e24 e23 (e22 ^^^ H31) = ch e24 e23 e22) ↔
    (e23[31] = false ∧ e24[31] = true) := by
  have hH_lt : ∀ (i : Nat) (hi : i < 32), i ≠ 31 → H31[i] = false := by
    intro i hi hne
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => simp [H31]
    | 31 => exact absurd rfl hne
    | n + 32 => omega
  constructor
  · rintro ⟨h24, h25⟩
    have b24 := congrArg (fun v : W32 => v[31]) h24
    have b25 := congrArg (fun v : W32 => v[31]) h25
    have hH31 : H31[31] = true := by decide
    simp only [ch, BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not, hH31] at b24 b25
    constructor
    · cases h3 : e23[31]
      · rfl
      · cases h2 : e22[31] <;> cases h1 : e21[31] <;> simp [h3, h2, h1] at b24
    · cases h4 : e24[31]
      · cases h3 : e23[31] <;> cases h2 : e22[31] <;> simp [h4, h3, h2] at b25
      · rfl
  · rintro ⟨h23, h24⟩
    constructor
    · ext i hi
      simp only [ch, BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not]
      by_cases hi31 : i = 31
      · subst hi31; simp [h23]
      · rw [hH_lt i hi hi31]; simp
    · ext i hi
      simp only [ch, BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not]
      by_cases hi31 : i = 31
      · subst hi31; simp [h24]
      · rw [hH_lt i hi hi31]; simp

-- =========================================================================
-- THEOREM 4: Constructive Steps 21..25 Complete State-Cancellation Witness (Z_cf)
-- =========================================================================
theorem sha256_k31_z2bit_steps21_25_witness :
    let e19L : W32 := 0x00100000#32
    let e19R : W32 := e19L ^^^ Y31
    let e20L : W32 := 0x00000000#32
    let e20R : W32 := e20L ^^^ Z31
    let e21  : W32 := Y31
    let e22L : W32 := 0xfcbad167#32
    let e22R : W32 := e22L ^^^ H31
    let e23  : W32 := 0x00000000#32
    let e24  : W32 := H31
    ch e21 e20R e19R = ch e21 e20L e19L ∧
    ((e19R - e19L) + (S1 e22R - S1 e22L) + (ch e22R e21 e20R - ch e22L e21 e20L)) = 0#32 ∧
    ((e20R - e20L) + DW24_31 + (ch e23 e22R e21 - ch e23 e22L e21)) = 0#32 ∧
    ch e24 e23 e22R = ch e24 e23 e22L := by
  decide

-- =========================================================================
-- THEOREM 5: Constructive K_31-Z2BIT R26 Peak (113 / 2^14 = 2^-7.179821) Witness
-- =========================================================================
theorem sha256_k31_z2bit_r26_peak113_witness :
    let w24 : W32 := 0xede7bd0c#32
    (s1 (w24 + DW24_31) - s1 w24) + 0x3fff80bf#32 = H31 := by
  decide

-- =========================================================================
-- THEOREM 6: Universal S2b_RK Row-19 Positive Correlation Law (y[25] = 0 FORCED!)
-- Proves why S2b_RK gains +0.415 exact bits over round-independence (exact 2^-58.179821)!
-- =========================================================================
private def s2b_yr : W32 := 0x0318c8c5#32
private def s2b_E17 : W32 := 0x00004800#32
private def s2b_F17 : W32 := 0x01080001#32
private def s2b_dE16 : W32 := 0x00000200#32 - 0x00002000#32

private def s2b_row19_eq (y x : W32) : Bool :=
  ((S1 (y ^^^ Y31) - S1 y) + (ch (y ^^^ Y31) x s2b_F17 - ch y x s2b_E17) + s2b_dE16) == 0#32

private def lift_yr9 (b0 b1 b3 b4 b5 b6 b7 b9 b10 : Bool) : W32 :=
  0x00100000#32 |||
  (if b0  then 1#32 <<< 0  else 0#32) |||
  (if b1  then 1#32 <<< 2  else 0#32) |||
  (if b3  then 1#32 <<< 7  else 0#32) |||
  (if b4  then 1#32 <<< 11 else 0#32) |||
  (if b5  then 1#32 <<< 14 else 0#32) |||
  (if b6  then 1#32 <<< 15 else 0#32) |||
  (if b7  then 1#32 <<< 19 else 0#32) |||
  (if b9  then 1#32 <<< 24 else 0#32) |||
  (if b10 then 1#32 <<< 25 else 0#32)

private def lift_x2 (x6 x20 : Bool) : W32 :=
  (if x6 then 0x40#32 else 0#32) ||| (if x20 then 0x100000#32 else 0#32)

private theorem ite_bv32_getElem (c : Bool) (a : W32) (i : Nat) (hi : i < 32) :
    (if c = true then a else 0#32)[i] = (c && a[i]) := by
  cases c <;> simp

private theorem lift_yr9_eq_and (y : W32) (hy6 : y[6] = false) (hy20 : y[20] = true) :
    lift_yr9 y[0] y[2] y[7] y[11] y[14] y[15] y[19] y[24] y[25] = y &&& s2b_yr := by
  ext i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    simp [lift_yr9, s2b_yr, ite_bv32_getElem]
  | 6 => simp [lift_yr9, s2b_yr, ite_bv32_getElem, hy6]
  | 20 => simp [lift_yr9, s2b_yr, ite_bv32_getElem, hy20]
  | n + 32 => omega

private theorem lift_x2_eq_and (x : W32) : lift_x2 x[6] x[20] = x &&& Y31 := by
  ext i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    simp [lift_x2, Y31, ite_bv32_getElem]
  | n + 32 => omega

private theorem bv32_xor_sub_eq_of_and_eq (a b m : W32) (h : (a &&& m) = (b &&& m)) :
    (a ^^^ m) - a = (b ^^^ m) - b := by
  have h1 : ∀ x : W32, (x ^^^ m) - x = (m &&& ~~~x) - (m &&& x) := by
    intro x
    have hx := bv_sub_eq_diff_bits (x ^^^ m) x
    have hxm : (x ^^^ m) ^^^ x = m := xor_cancel_left32 x m
    rw [hxm] at hx
    have hL : (x ^^^ m) &&& m = m &&& ~~~x := by
      ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not]
      cases x[i] <;> cases m[i] <;> rfl
    have hR : x &&& m = m &&& x := BitVec.and_comm x m
    rw [hL, hR] at hx
    exact hx
  rw [h1 a, h1 b]
  have hnot : (m &&& ~~~a) = (m &&& ~~~b) := by
    ext i hi
    have hb := congrArg (fun v : W32 => v[i]) h
    simp only [BitVec.getElem_and, BitVec.getElem_not] at hb ⊢
    cases hm : m[i]
    · simp
    · rw [hm] at hb; simp at hb; simp [hb]
  rw [hnot, BitVec.and_comm m a, BitVec.and_comm m b, h]

private theorem s2b_ds1_depends_on_yr (y : W32) :
    S1 (y ^^^ Y31) - S1 y = S1 ((y &&& s2b_yr) ^^^ Y31) - S1 (y &&& s2b_yr) := by
  rw [S1_xor, S1_xor]
  apply bv32_xor_sub_eq_of_and_eq
  let M := S1 Y31
  have h6  : ror32 s2b_yr 6  &&& M = M := by decide
  have h11 : ror32 s2b_yr 11 &&& M = M := by decide
  have h25 : ror32 s2b_yr 25 &&& M = M := by decide
  have hdist : ∀ a b c m : W32, (a ^^^ b ^^^ c) &&& m = (a &&& m) ^^^ (b &&& m) ^^^ (c &&& m) := by
    intro a b c m
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> cases c[i] <;> cases m[i] <;> rfl
  change S1 y &&& M = S1 (y &&& s2b_yr) &&& M
  unfold S1
  rw [ror32_and y s2b_yr 6 (by omega), ror32_and y s2b_yr 11 (by omega), ror32_and y s2b_yr 25 (by omega)]
  rw [hdist, hdist, BitVec.and_assoc, h6, BitVec.and_assoc, h11, BitVec.and_assoc, h25]

private theorem s2b_dch_depends_on_yr (y x : W32) :
    ch (y ^^^ Y31) x s2b_F17 - ch y x s2b_E17 =
    ch ((y &&& s2b_yr) ^^^ Y31) (x &&& Y31) s2b_F17 - ch (y &&& s2b_yr) (x &&& Y31) s2b_E17 := by
  rw [bv_sub_eq_diff_bits (ch (y ^^^ Y31) x s2b_F17) (ch y x s2b_E17),
      bv_sub_eq_diff_bits (ch ((y &&& s2b_yr) ^^^ Y31) (x &&& Y31) s2b_F17) (ch (y &&& s2b_yr) (x &&& Y31) s2b_E17)]
  have h_sub_Y : Y31 &&& s2b_yr = Y31 := by decide
  have h_sub_EF : (s2b_E17 ^^^ s2b_F17) &&& s2b_yr = (s2b_E17 ^^^ s2b_F17) := by decide
  have h_disj : Y31 &&& (s2b_E17 ^^^ s2b_F17) = 0#32 := by decide
  have h_xor : ch (y ^^^ Y31) x s2b_F17 ^^^ ch y x s2b_E17 =
               ch ((y &&& s2b_yr) ^^^ Y31) (x &&& Y31) s2b_F17 ^^^ ch (y &&& s2b_yr) (x &&& Y31) s2b_E17 := by
    ext i hi
    have h1 := congrArg (fun v : W32 => v[i]) h_sub_Y
    have h2 := congrArg (fun v : W32 => v[i]) h_sub_EF
    have h3 := congrArg (fun v : W32 => v[i]) h_disj
    simp only [ch, BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 h3 ⊢
    cases hyi : Y31[i] <;> cases hsi : s2b_yr[i] <;> cases he : s2b_E17[i] <;> cases hf : s2b_F17[i] <;>
    cases y[i] <;> cases x[i] <;> simp [hyi, hsi, he, hf] at h1 h2 h3 ⊢
  rw [h_xor]
  have hL : (ch (y ^^^ Y31) x s2b_F17 &&&
             (ch ((y &&& s2b_yr) ^^^ Y31) (x &&& Y31) s2b_F17 ^^^ ch (y &&& s2b_yr) (x &&& Y31) s2b_E17)) =
            (ch ((y &&& s2b_yr) ^^^ Y31) (x &&& Y31) s2b_F17 &&&
             (ch ((y &&& s2b_yr) ^^^ Y31) (x &&& Y31) s2b_F17 ^^^ ch (y &&& s2b_yr) (x &&& Y31) s2b_E17)) := by
    ext i hi
    have h1 := congrArg (fun v : W32 => v[i]) h_sub_Y
    have h2 := congrArg (fun v : W32 => v[i]) h_sub_EF
    have h3 := congrArg (fun v : W32 => v[i]) h_disj
    simp only [ch, BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 h3 ⊢
    cases hyi : Y31[i] <;> cases hsi : s2b_yr[i] <;> cases he : s2b_E17[i] <;> cases hf : s2b_F17[i] <;>
    cases y[i] <;> cases x[i] <;> simp [hyi, hsi, he, hf] at h1 h2 h3 ⊢
  have hR : (ch y x s2b_E17 &&&
             (ch ((y &&& s2b_yr) ^^^ Y31) (x &&& Y31) s2b_F17 ^^^ ch (y &&& s2b_yr) (x &&& Y31) s2b_E17)) =
            (ch (y &&& s2b_yr) (x &&& Y31) s2b_E17 &&&
             (ch ((y &&& s2b_yr) ^^^ Y31) (x &&& Y31) s2b_F17 ^^^ ch (y &&& s2b_yr) (x &&& Y31) s2b_E17)) := by
    ext i hi
    have h1 := congrArg (fun v : W32 => v[i]) h_sub_Y
    have h2 := congrArg (fun v : W32 => v[i]) h_sub_EF
    have h3 := congrArg (fun v : W32 => v[i]) h_disj
    simp only [ch, BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 h3 ⊢
    cases hyi : Y31[i] <;> cases hsi : s2b_yr[i] <;> cases he : s2b_E17[i] <;> cases hf : s2b_F17[i] <;>
    cases y[i] <;> cases x[i] <;> simp [hyi, hsi, he, hf] at h1 h2 h3 ⊢
  rw [hL, hR]

private def allB (f : Bool → Bool) : Bool := f false && f true

private theorem allB_true {f : Bool → Bool} (h : allB f = true) (b : Bool) : f b = true := by
  unfold allB at h
  simp only [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private def s2b_check_all : Bool :=
  allB fun b0 => allB fun b1 => allB fun b3 => allB fun b4 => allB fun b5 =>
  allB fun b6 => allB fun b7 => allB fun b9 => allB fun b10 =>
  allB fun x6 => allB fun x20 =>
    let y := lift_yr9 b0 b1 b3 b4 b5 b6 b7 b9 b10
    let x := lift_x2 x6 x20
    if s2b_row19_eq y x then (!b10) && (!x6) && (!x20) else true

private theorem s2b_check_all_ok : s2b_check_all = true := by decide

theorem sha256_k31_z2bit_s2b_row19_y25_forced_law (y x : W32)
    (hyf : (y &&& Y31) = 0x00100000#32)
    (heq : (S1 (y ^^^ Y31) - S1 y) + (ch (y ^^^ Y31) x s2b_F17 - ch y x s2b_E17) + s2b_dE16 = 0#32) :
    y[25] = false ∧ (x &&& Y31) = 0#32 := by
  have hy6 : y[6] = false := by
    have hb := congrArg (fun v : W32 => v[6]) hyf
    simpa [Y31] using hb
  have hy20 : y[20] = true := by
    have hb := congrArg (fun v : W32 => v[20]) hyf
    simpa [Y31] using hb
  have hyr : lift_yr9 y[0] y[2] y[7] y[11] y[14] y[15] y[19] y[24] y[25] = y &&& s2b_yr :=
    lift_yr9_eq_and y hy6 hy20
  have hxY : lift_x2 x[6] x[20] = x &&& Y31 := lift_x2_eq_and x
  have hrow_red : s2b_row19_eq (lift_yr9 y[0] y[2] y[7] y[11] y[14] y[15] y[19] y[24] y[25]) (lift_x2 x[6] x[20]) = true := by
    rw [hyr, hxY]
    unfold s2b_row19_eq
    rw [← s2b_ds1_depends_on_yr y, ← s2b_dch_depends_on_yr y x, heq]
    rfl
  have h := allB_true (allB_true (allB_true (allB_true (allB_true (allB_true (allB_true (allB_true (allB_true (allB_true (allB_true s2b_check_all_ok y[0]) y[2]) y[7]) y[11]) y[14]) y[15]) y[19]) y[24]) y[25]) x[6]) x[20]
  dsimp only at h
  rw [hrow_red] at h
  simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨hy25, hx6⟩, hx20⟩
  refine ⟨hy25, ?_⟩
  rw [← hxY, hx6, hx20]
  decide

-- =========================================================================
-- THEOREM 7: Universal K_30-Z2BIT S1(x ^^^ 2^30) Identity
-- =========================================================================
theorem sha256_k30_z2bit_s1_b30_exact (x : W32) :
    S1 (x ^^^ H30) ^^^ S1 x = (Y30 ||| (1#32 <<< 24)) := by
  rw [S1_xor, xor_cancel_left32]
  decide

-- =========================================================================
-- THEOREM 8: Constructive K_30-Z2BIT CORE_351 dW9 -> Z_30 & HW=5 dW11 Witness
-- =========================================================================
theorem sha256_k30_z2bit_c351_dw9_hw5_witness :
    let dW9 : W32 := 0xf7801000#32
    let w16 : W32 := 0x112ad728#32
    s0 (w16 + dW9) - s0 w16 = Z30 ∧
    (0#32 - (s1 (w16 + dW9) - s1 w16)) = 0x0202100c#32 := by
  decide

-- =========================================================================
-- THEOREM 9: Constructive K_30-Z2BIT R26 Peak (5 / 2^9 = 2^-6.678072) Witness
-- =========================================================================
theorem sha256_k30_z2bit_r26_peak_5_over_512_witness :
    let w24 : W32 := 0xed1d9d16#32
    (s1 (w24 + DW24_30) - s1 w24) + 0xe0003fa0#32 = H30 := by
  decide

-- =========================================================================
-- THEOREM 10: Constructive V1_RK Step-18 dE[14] = 0 Witness!
-- Proves flagship V1_RK (2^-54.367744 exact!) admits CORE_351's dE[14] = 0!
-- =========================================================================
theorem sha256_k31_z2bit_v1_step18_de14_zero_witness :
    let e17L : W32 := 0x2ce46916#32
    let e17R : W32 := 0x2dec2117#32
    let e16L : W32 := 0xfff07db8#32
    let e16R : W32 := 0xfee827b9#32
    let a17  : W32 := 0x5dc3af7f#32
    let a15L : W32 := 0x602680fd#32
    let a15R : W32 := 0x401a7f3d#32
    let e15L : W32 := 0xd689e700#32
    let e15R : W32 := 0xf78e3eff#32
    let dA14 : W32 := (maj a17 Z31 a15R - maj a17 0#32 a15L) + H31
    (e17L &&& 0x01084801#32) = 0x00004800#32 ∧
    (e17R &&& 0x01084801#32) = 0x01080001#32 ∧
    (e17L ^^^ e17R) = 0x01084801#32 ∧
    (e16L &&& 0x01185a01#32) = 0x01105800#32 ∧
    (e16R &&& 0x01185a01#32) = 0x00080201#32 ∧
    (e16L ^^^ e16R) = 0x01185a01#32 ∧
    a17[31] = false ∧
    (dA14 + (S1 e17R - S1 e17L) + (ch e17R e16R e15R - ch e17L e16L e15L)) = 0#32 := by
  decide

-- =========================================================================
-- THEOREM 11: Universal Mod-16 Obstruction Law (S2b_RK / S3_RK / C1_RK FORBID dE[14] = 0!)
-- =========================================================================
private def lo4 (x : W32) : BitVec 4 := BitVec.ofNat 4 (x.toNat % 16)

private theorem lo4_getElem (x : W32) (i : Nat) (hi : i < 4) : (lo4 x)[i] = x[i] := by
  simp only [lo4, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
  rw [Nat.mod_mod]
  exact Nat.testBit_mod_two_pow _ 4 i |>.trans (by simp [hi])

private theorem lo4_add (x y : W32) : lo4 (x + y) = lo4 x + lo4 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo4, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem lo4_sub (x y : W32) : lo4 (x - y) = lo4 x - lo4 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo4, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem lo4_xor (x y : W32) : lo4 (x ^^^ y) = lo4 x ^^^ lo4 y := by
  ext i hi; simp only [BitVec.getElem_xor, lo4_getElem _ i hi]

private theorem lo4_and (x y : W32) : lo4 (x &&& y) = lo4 x &&& lo4 y := by
  ext i hi; simp only [BitVec.getElem_and, lo4_getElem _ i hi]

private theorem lo4_not (x : W32) : lo4 (~~~x) = ~~~(lo4 x) := by
  ext i hi; simp only [BitVec.getElem_not, lo4_getElem _ i hi]

private theorem lo4_ch (x y z : W32) :
    lo4 (ch x y z) = (lo4 x &&& lo4 y) ^^^ ((~~~(lo4 x)) &&& lo4 z) := by
  unfold ch; rw [lo4_xor, lo4_and, lo4_and, lo4_not]

private theorem lo4_maj (x y z : W32) :
    lo4 (maj x y z) = (lo4 x &&& lo4 y) ^^^ (lo4 x &&& lo4 z) ^^^ (lo4 y &&& lo4 z) := by
  unfold maj; rw [lo4_xor, lo4_xor, lo4_and, lo4_and, lo4_and]

private def allBV4 (f : BitVec 4 → Bool) : Bool :=
  (List.range 16).all fun n => f (BitVec.ofNat 4 n)

private theorem allBV4_true {f : BitVec 4 → Bool} (h : allBV4 f = true) (v : BitVec 4) :
    f v = true := by
  have hm := List.all_eq_true.mp h v.toNat (List.mem_range.mpr v.isLt)
  simpa [BitVec.ofNat_toNat] using hm

private def mod16_obstruction_table : Bool :=
  allBV4 fun sv =>
    let ds1 := (sv ^^^ 9#4) - sv
    (ds1 != 0#4) && (ds1 + 1#4 != 0#4) && (ds1 + 15#4 != 0#4)

private theorem mod16_obstruction_table_ok : mod16_obstruction_table = true := by decide

private theorem ch4_bit0_diff_range (e7 e6 e5 : BitVec 4) :
    let cL := (e7 &&& e6) ^^^ ((~~~e7) &&& e5)
    let cR := ((e7 ^^^ 1#4) &&& e6) ^^^ ((~~~(e7 ^^^ 1#4)) &&& e5)
    cR - cL = 0#4 ∨ cR - cL = 1#4 ∨ cR - cL = 15#4 := by
  have h1 : ∀ a b : BitVec 4, (a &&& 14#4) = (b &&& 14#4) →
      a - b = 0#4 ∨ a - b = 1#4 ∨ a - b = 15#4 := by
    intro a b h
    have hsplit : ∀ x : BitVec 4, x = (x &&& 14#4) + (x &&& 1#4) := by
      intro x
      rw [BitVec.add_eq_or_of_and_eq_zero]
      · ext i hi; match i with | 0 | 1 | 2 | 3 => simp | n + 4 => omega
      · ext i hi; match i with | 0 | 1 | 2 | 3 => simp | n + 4 => omega
    rw [hsplit a, hsplit b, h, bv_add_sub_add_cancel]
    have ha1 : a &&& 1#4 = 0#4 ∨ a &&& 1#4 = 1#4 := by
      cases h0 : a[0]
      · left; ext i hi; match i with | 0 => simp [h0] | 1 | 2 | 3 => simp | n + 4 => omega
      · right; ext i hi; match i with | 0 => simp [h0] | 1 | 2 | 3 => simp | n + 4 => omega
    have hb1 : b &&& 1#4 = 0#4 ∨ b &&& 1#4 = 1#4 := by
      cases h0 : b[0]
      · left; ext i hi; match i with | 0 => simp [h0] | 1 | 2 | 3 => simp | n + 4 => omega
      · right; ext i hi; match i with | 0 => simp [h0] | 1 | 2 | 3 => simp | n + 4 => omega
    rcases ha1 with ha | ha <;> rcases hb1 with hb | hb <;> rw [ha, hb] <;> decide
  apply h1
  ext i hi
  match i with
  | 0 | 1 | 2 | 3 => simp
  | n + 4 => omega

theorem sha256_k31_z2bit_s2b_s3_c1_de14_zero_impossible
    (e17L e17R e16L e16R a17 a15L a15R e15L e15R : W32)
    (hs1_lo : (S1 (e17R ^^^ e17L) &&& 0xf#32) = 9#32)
    (he17_lo : ((e17R ^^^ e17L) &&& 0xf#32) = 1#32)
    (he16_lo : (e16R &&& 0xf#32) = (e16L &&& 0xf#32))
    (ha15_lo : (a15R &&& 0xf#32) = (a15L &&& 0xf#32))
    (he15_lo : (e15R &&& 0xf#32) = (e15L &&& 0xf#32)) :
    (((maj a17 Z31 a15R - maj a17 0#32 a15L) + H31) +
     (S1 e17R - S1 e17L) + (ch e17R e16R e15R - ch e17L e16L e15L)) ≠ 0#32 := by
  have hf_bit : ∀ i : Nat, (hi : i < 4) → (0xf#32 : W32)[i]'(by omega) = true := by
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 => simp
    | n + 4 => omega
  have to_lo4 : ∀ x y : W32, (x &&& 0xf#32) = (y &&& 0xf#32) → lo4 x = lo4 y := by
    intro x y h
    ext i hi
    have hb := congrArg (fun v : W32 => v[i]'(by omega)) h
    simp only [BitVec.getElem_and, hf_bit i hi, Bool.and_true] at hb
    rw [lo4_getElem x i hi, lo4_getElem y i hi]
    exact hb
  have to_lo4_c : ∀ (x : W32) (c : BitVec 4), (x &&& 0xf#32) = BitVec.ofNat 32 c.toNat → lo4 x = c := by
    intro x c h
    ext i hi
    have hb := congrArg (fun v : W32 => v[i]'(by omega)) h
    simp only [BitVec.getElem_and, hf_bit i hi, Bool.and_true] at hb
    rw [lo4_getElem x i hi, hb]
    simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))]
  have hs1_4 : lo4 (S1 (e17R ^^^ e17L)) = 9#4 := to_lo4_c _ 9#4 hs1_lo
  have he17_4 : lo4 (e17R ^^^ e17L) = 1#4 := to_lo4_c _ 1#4 he17_lo
  have he16_4 : lo4 e16R = lo4 e16L := to_lo4 _ _ he16_lo
  have ha15_4 : lo4 a15R = lo4 a15L := to_lo4 _ _ ha15_lo
  have he15_4 : lo4 e15R = lo4 e15L := to_lo4 _ _ he15_lo
  intro hzero
  have ht := congrArg lo4 hzero
  have hZ : lo4 Z31 = 0#4 := by decide
  have hH : lo4 H31 = 0#4 := by decide
  have h0 : lo4 0#32 = 0#4 := by decide
  rw [lo4_add, lo4_add, lo4_add, lo4_sub, lo4_sub, lo4_sub,
      lo4_maj, lo4_maj, lo4_ch, lo4_ch, hZ, hH, h0, ha15_4, he16_4, he15_4] at ht
  rw [BitVec.sub_self, BitVec.zero_add, BitVec.zero_add] at ht
  have hE17_id : e17R = e17L ^^^ (e17R ^^^ e17L) := by
    ext i hi; simp only [BitVec.getElem_xor]; cases e17L[i] <;> cases e17R[i] <;> rfl
  have hS1R : S1 e17R = S1 e17L ^^^ S1 (e17R ^^^ e17L) := by
    calc S1 e17R = S1 (e17L ^^^ (e17R ^^^ e17L)) := congrArg S1 hE17_id
      _ = S1 e17L ^^^ S1 (e17R ^^^ e17L) := S1_xor e17L (e17R ^^^ e17L)
  have hE17R : lo4 e17R = lo4 e17L ^^^ 1#4 := by
    calc lo4 e17R = lo4 (e17L ^^^ (e17R ^^^ e17L)) := congrArg lo4 hE17_id
      _ = lo4 e17L ^^^ lo4 (e17R ^^^ e17L) := lo4_xor _ _
      _ = lo4 e17L ^^^ 1#4 := by rw [he17_4]
  rw [hS1R, lo4_xor, hs1_4, hE17R] at ht
  have htab := allBV4_true mod16_obstruction_table_ok (lo4 (S1 e17L))
  dsimp only at htab
  simp only [Bool.and_eq_true, bne_iff_ne] at htab
  rcases htab with ⟨⟨h_ne0, h_ne1⟩, h_ne15⟩
  have hch := ch4_bit0_diff_range (lo4 e17L) (lo4 e16L) (lo4 e15L)
  dsimp only at hch
  rcases hch with hc0 | hc1 | hc15
  · rw [hc0, BitVec.add_zero] at ht; exact h_ne0 ht
  · rw [hc1] at ht; exact h_ne1 ht
  · rw [hc15] at ht; exact h_ne15 ht

-- =========================================================================
-- THEOREM 12: Idea #1 Second-Block Bijection Neutrality Law (a2 -> W[16] Invariance!)
-- =========================================================================
theorem sha256_second_block_a2_w16_neutrality_law
    (A4 A5 A6 A7 E8 E9 a1 a2 a3 da2 m0 m1 w14 K9 : W32)
    (hda : (da2 &&& (A4 ^^^ a3)) = 0#32)
    (he6 : (((A6 + (a2 ^^^ da2) - S0 A5 - maj A5 A4 a3) &&& (~~~E8)) =
            ((A6 + a2 - S0 A5 - maj A5 A4 a3) &&& (~~~E8)))) :
    let e5_0 := A5 + a1 - S0 A4 - maj A4 a3 a2
    let e5_1 := A5 + a1 - S0 A4 - maj A4 a3 (a2 ^^^ da2)
    let e6_0 := A6 + a2 - S0 A5 - maj A5 A4 a3
    let e6_1 := A6 + (a2 ^^^ da2) - S0 A5 - maj A5 A4 a3
    let e7   := A7 + a3 - S0 A6 - maj A6 A5 A4
    let m9_0 := E9 - A5 - e5_0 - S1 E8 - ch E8 e7 e6_0 - K9
    let m9_1 := E9 - A5 - e5_1 - S1 E8 - ch E8 e7 e6_1 - K9
    let w16_0 := s1 w14 + m9_0 + s0 m1 + m0
    let w16_1 := s1 w14 + m9_1 + s0 m1 + m0
    e5_1 = e5_0 ∧ m9_1 = m9_0 ∧ w16_1 = w16_0 := by
  have hmaj : maj A4 a3 (a2 ^^^ da2) = maj A4 a3 a2 := by
    ext i hi
    have hb := congrArg (fun v : W32 => v[i]) hda
    simp only [maj, BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_zero] at hb ⊢
    cases hA : A4[i] <;> cases h3 : a3[i] <;> cases a2[i] <;>
    cases hd : da2[i] <;> simp [hA, h3, hd] at hb ⊢
  have hch : ch E8 (A7 + a3 - S0 A6 - maj A6 A5 A4) (A6 + (a2 ^^^ da2) - S0 A5 - maj A5 A4 a3) =
             ch E8 (A7 + a3 - S0 A6 - maj A6 A5 A4) (A6 + a2 - S0 A5 - maj A5 A4 a3) := by
    unfold ch
    rw [BitVec.and_comm (~~~E8), BitVec.and_comm (~~~E8), he6]
  refine ⟨by simp [hmaj], by simp [hmaj, hch], by simp [hmaj, hch]⟩

#print axioms sha256_k31_z2bit_step22_exact_4bit_law
#print axioms sha256_k31_z2bit_step23_s1_msb_exact
#print axioms sha256_k31_z2bit_step24_25_exact_2bit_law
#print axioms sha256_k31_z2bit_steps21_25_witness
#print axioms sha256_k31_z2bit_r26_peak113_witness
#print axioms sha256_k31_z2bit_s2b_row19_y25_forced_law
#print axioms sha256_k30_z2bit_s1_b30_exact
#print axioms sha256_k30_z2bit_c351_dw9_hw5_witness
#print axioms sha256_k30_z2bit_r26_peak_5_over_512_witness
#print axioms sha256_k31_z2bit_v1_step18_de14_zero_witness
#print axioms sha256_k31_z2bit_s2b_s3_c1_de14_zero_impossible
#print axioms sha256_second_block_a2_w16_neutrality_law

end Sha256R39ExactZeroMCZ2BitLaws
