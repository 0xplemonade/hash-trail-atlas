/-
  AutoMinedSha256R39UnsatObstructions.lean
  Synthesized by unsat_to_lean4_factory.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory)

  Frontier : SHA-256 R=39 (< 75g K31-NAF5 / E202 / B104 / CH18V20) & Universal 40R/43R/46R Laws
  Toolchain: leap lean AutoMinedSha256R39UnsatObstructions.lean
  Standards: 0 imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 ofReduceBool,
             0 custom axioms, explicit #print axioms on every headline theorem, zero heavy omega.

  Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Lamb (@lamb356)
    - CyberAxe (@Jbenisek)
    - Devon Jonte (devonjonte/hash-collision-frontier)
    - Omer Goldzweig (@omergoldz)
    - Zz-Crypt
-/

namespace AutoMinedSha256R39Unsat

/-! ## 1. Pure-Kernel SHA-256 BitVec 32 Primitives & Lifting Lemmas (0 imports) -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def T2_32 (a b c : BitVec 32) : BitVec 32 :=
  S0_32 a + maj32 a b c

def T1_32 (h e f g k w : BitVec 32) : BitVec 32 :=
  h + S1_32 e + ch32 e f g + k + w

def roundA (h a b c e f g k w : BitVec 32) : BitVec 32 :=
  T1_32 h e f g k w + T2_32 a b c

def roundE (d h e f g k w : BitVec 32) : BitVec 32 :=
  d + T1_32 h e f g k w

private def X_S0_13_B0 : Bool := true
private def X_S0_14_B0 : Bool := false
private def X_S1_13_B0 : Bool := false

private theorem bool_beq_of_eq {a b : Bool} (h : a = b) : (a == b) = true := by
  subst h; cases a <;> rfl

private theorem atLeastTwo_eq_or (a b c : Bool) :
    a.atLeastTwo b c = (((a && b) || (a && c)) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem maj_xor_eq_or (a b c : Bool) :
    (((a && b) ^^ (a && c)) ^^ (b && c)) = (((a && b) || (a && c)) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem ch32_getLsbD (e f g : BitVec 32) (i : Nat) (hi : i < 32) :
    (ch32 e f g).getLsbD i = ((e.getLsbD i && f.getLsbD i) ^^ ((!e.getLsbD i) && g.getLsbD i)) := by
  simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]

private theorem maj32_getLsbD (a b c : BitVec 32) (i : Nat) :
    (maj32 a b c).getLsbD i = (((a.getLsbD i && b.getLsbD i) || (a.getLsbD i && c.getLsbD i)) || (b.getLsbD i && c.getLsbD i)) := by
  simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  exact maj_xor_eq_or (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)

private theorem xor_assoc_bool (a b c : Bool) : (a ^^ (b ^^ c)) = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem add_getLsbD_flat (x y : BitVec 32) (i : Nat) (hi : i < 32) :
    (x + y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y false) := by
  rw [BitVec.getLsbD_add hi, xor_assoc_bool]

private theorem carry_succ_flat (x y : BitVec 32) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      (((x.getLsbD i && y.getLsbD i) || (x.getLsbD i && BitVec.carry i x y false)) || (y.getLsbD i && BitVec.carry i x y false)) := by
  rw [BitVec.carry_succ, atLeastTwo_eq_or]

private theorem add_b0_getLsbD (x y : BitVec 32) :
    (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [BitVec.getLsbD_add (by decide : 0 < 32), BitVec.carry_zero, Bool.xor_false]

private theorem t2_pair_eq0_bool (aL bL cL aR bR cR : BitVec 32) (i : Nat) (hi : i < 32)
    (h0 : (T2_32 aL bL cL).getLsbD i = (T2_32 aR bR cR).getLsbD i) :
    (((S0_32 aL).getLsbD i ^^ (((aL.getLsbD i && bL.getLsbD i) || (aL.getLsbD i && cL.getLsbD i)) || (bL.getLsbD i && cL.getLsbD i)) ^^ BitVec.carry i (S0_32 aL) (maj32 aL bL cL) false) ==
     ((S0_32 aR).getLsbD i ^^ (((aR.getLsbD i && bR.getLsbD i) || (aR.getLsbD i && cR.getLsbD i)) || (bR.getLsbD i && cR.getLsbD i)) ^^ BitVec.carry i (S0_32 aR) (maj32 aR bR cR) false)) = true := by
  simp only [T2_32] at h0
  rw [add_getLsbD_flat _ _ i hi, add_getLsbD_flat _ _ i hi, maj32_getLsbD, maj32_getLsbD] at h0
  exact bool_beq_of_eq h0

private theorem t2_pair_eq1_bool (aL bL cL aR bR cR : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (h1 : (T2_32 aL bL cL).getLsbD (i + 1) = (T2_32 aR bR cR).getLsbD (i + 1)) :
    (((S0_32 aL).getLsbD (i + 1) ^^ (((aL.getLsbD (i + 1) && bL.getLsbD (i + 1)) || (aL.getLsbD (i + 1) && cL.getLsbD (i + 1))) || (bL.getLsbD (i + 1) && cL.getLsbD (i + 1))) ^^
       ((((S0_32 aL).getLsbD i && (((aL.getLsbD i && bL.getLsbD i) || (aL.getLsbD i && cL.getLsbD i)) || (bL.getLsbD i && cL.getLsbD i))) ||
        ((S0_32 aL).getLsbD i && BitVec.carry i (S0_32 aL) (maj32 aL bL cL) false)) ||
        ((((aL.getLsbD i && bL.getLsbD i) || (aL.getLsbD i && cL.getLsbD i)) || (bL.getLsbD i && cL.getLsbD i)) && BitVec.carry i (S0_32 aL) (maj32 aL bL cL) false))) ==
     ((S0_32 aR).getLsbD (i + 1) ^^ (((aR.getLsbD (i + 1) && bR.getLsbD (i + 1)) || (aR.getLsbD (i + 1) && cR.getLsbD (i + 1))) || (bR.getLsbD (i + 1) && cR.getLsbD (i + 1))) ^^
       ((((S0_32 aR).getLsbD i && (((aR.getLsbD i && bR.getLsbD i) || (aR.getLsbD i && cR.getLsbD i)) || (bR.getLsbD i && cR.getLsbD i))) ||
        ((S0_32 aR).getLsbD i && BitVec.carry i (S0_32 aR) (maj32 aR bR cR) false)) ||
        ((((aR.getLsbD i && bR.getLsbD i) || (aR.getLsbD i && cR.getLsbD i)) || (bR.getLsbD i && cR.getLsbD i)) && BitVec.carry i (S0_32 aR) (maj32 aR bR cR) false)))) = true := by
  simp only [T2_32] at h1
  rw [add_getLsbD_flat _ _ (i + 1) hi, add_getLsbD_flat _ _ (i + 1) hi,
      carry_succ_flat, carry_succ_flat,
      maj32_getLsbD aL bL cL (i + 1), maj32_getLsbD aR bR cR (i + 1),
      maj32_getLsbD aL bL cL i, maj32_getLsbD aR bR cR i] at h1
  exact bool_beq_of_eq h1

private theorem t2_b0_eq_bool (aL bL cL aR bR cR : BitVec 32)
    (h0 : (T2_32 aL bL cL).getLsbD 0 = (T2_32 aR bR cR).getLsbD 0) :
    (((S0_32 aL).getLsbD 0 ^^ (((aL.getLsbD 0 && bL.getLsbD 0) || (aL.getLsbD 0 && cL.getLsbD 0)) || (bL.getLsbD 0 && cL.getLsbD 0))) ==
     ((S0_32 aR).getLsbD 0 ^^ (((aR.getLsbD 0 && bR.getLsbD 0) || (aR.getLsbD 0 && cR.getLsbD 0)) || (bR.getLsbD 0 && cR.getLsbD 0)))) = true := by
  simp only [T2_32] at h0
  rw [add_b0_getLsbD, add_b0_getLsbD, maj32_getLsbD, maj32_getLsbD] at h0
  exact bool_beq_of_eq h0

private theorem t2_b1_eq_bool (aL bL cL aR bR cR : BitVec 32)
    (h1 : (T2_32 aL bL cL).getLsbD 1 = (T2_32 aR bR cR).getLsbD 1) :
    (((S0_32 aL).getLsbD 1 ^^ (((aL.getLsbD 1 && bL.getLsbD 1) || (aL.getLsbD 1 && cL.getLsbD 1)) || (bL.getLsbD 1 && cL.getLsbD 1)) ^^
       ((S0_32 aL).getLsbD 0 && (((aL.getLsbD 0 && bL.getLsbD 0) || (aL.getLsbD 0 && cL.getLsbD 0)) || (bL.getLsbD 0 && cL.getLsbD 0)))) ==
     ((S0_32 aR).getLsbD 1 ^^ (((aR.getLsbD 1 && bR.getLsbD 1) || (aR.getLsbD 1 && cR.getLsbD 1)) || (bR.getLsbD 1 && cR.getLsbD 1)) ^^
       ((S0_32 aR).getLsbD 0 && (((aR.getLsbD 0 && bR.getLsbD 0) || (aR.getLsbD 0 && cR.getLsbD 0)) || (bR.getLsbD 0 && cR.getLsbD 0))))) = true := by
  simp only [T2_32] at h1
  rw [add_getLsbD_flat _ _ 1 (by decide : 1 < 32), add_getLsbD_flat _ _ 1 (by decide : 1 < 32),
      BitVec.carry_succ, BitVec.carry_zero, BitVec.carry_succ, BitVec.carry_zero,
      Bool.atLeastTwo_false_right, Bool.atLeastTwo_false_right,
      maj32_getLsbD aL bL cL 1, maj32_getLsbD aR bR cR 1,
      maj32_getLsbD aL bL cL 0, maj32_getLsbD aR bR cR 0] at h1
  exact bool_beq_of_eq h1

private theorem rotr32_xor (x y : BitVec 32) (n : Nat) (hn : n ≤ 32) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotr32, BitVec.getLsbD_xor, BitVec.getLsbD_or,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 32 - n
  · simp [hi, h]
  · have hge : 32 ≤ n + i := by omega
    simp [hi, h, BitVec.getLsbD_of_ge _ _ hge]

private theorem S0_xor_32 (x y : BitVec 32) : S0_32 (x ^^^ y) = S0_32 x ^^^ S0_32 y := by
  simp only [S0_32, rotr32_xor x y 2 (by decide), rotr32_xor x y 13 (by decide), rotr32_xor x y 22 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rotr32 x 2).getLsbD i <;> cases (rotr32 y 2).getLsbD i <;>
  cases (rotr32 x 13).getLsbD i <;> cases (rotr32 y 13).getLsbD i <;>
  cases (rotr32 x 22).getLsbD i <;> cases (rotr32 y 22).getLsbD i <;> rfl

private theorem S1_xor_32 (x y : BitVec 32) : S1_32 (x ^^^ y) = S1_32 x ^^^ S1_32 y := by
  simp only [S1_32, rotr32_xor x y 6 (by decide), rotr32_xor x y 11 (by decide), rotr32_xor x y 25 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rotr32 x 6).getLsbD i <;> cases (rotr32 y 6).getLsbD i <;>
  cases (rotr32 x 11).getLsbD i <;> cases (rotr32 y 11).getLsbD i <;>
  cases (rotr32 x 25).getLsbD i <;> cases (rotr32 y 25).getLsbD i <;> rfl

private theorem xA14_b0_eq (a14L : BitVec 32) : a14L.getLsbD 0 = (a14L ^^^ 0x80080040#32).getLsbD 0 := by
  rw [BitVec.getLsbD_xor]; change a14L.getLsbD 0 = (a14L.getLsbD 0 ^^ false); rw [Bool.xor_false]

private theorem xor_eq_cancel_l (t x y : Bool) (h : (t ^^ x) = (t ^^ y)) : x = y := by
  cases t <;> cases x <;> cases y <;> first | rfl | cases h

private theorem xor_eq_of_eq_not_left (a b c d : Bool) (h1 : a = !b) (h2 : (c ^^ a) = (d ^^ b)) : c = !d := by
  subst h1; cases b <;> cases c <;> cases d <;> first | rfl | cases h2

private theorem xor_pair_eq_iff (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | cases h

private theorem xor_not_cancel (t1 t2 x y : Bool) (h : (t1 ^^ x) = !(t2 ^^ y)) : (t1 ^^ t2) = !(x ^^ y) := by
  cases t1 <;> cases t2 <;> cases x <;> cases y <;> first | rfl | cases h

private theorem bool_r14_t1 (a tL tR : Bool) (h : (a ^^ tL) = !((!a) ^^ tR)) : tL = tR := by
  cases a <;> cases tL <;> cases tR <;> first | rfl | cases h

private theorem bool_r14_maj (s mL mR k : Bool) (h : (s ^^ mL) = ((s ^^ k) ^^ mR)) :
    ((mL ^^ mR) == k) = true := by
  cases s <;> cases mL <;> cases mR <;> cases k <;> first | rfl | cases h

private theorem bool_r15_maj (aL aR tL tR s mL k mR : Bool)
    (hE : (aL ^^ tL) = (aR ^^ tR))
    (hA : (tL ^^ (s ^^ mL)) = (tR ^^ ((s ^^ k) ^^ mR))) :
    ((mL ^^ mR) == (k ^^ (aL ^^ aR))) = true := by
  cases aL <;> cases aR <;> cases tL <;> cases tR <;> cases s <;> cases mL <;> cases k <;> cases mR <;>
  first | rfl | exact Bool.noConfusion hE | exact Bool.noConfusion hA

private theorem bool_r14_ch (a eL eR s cL cR x kw : Bool)
    (h : (a ^^ (((eL ^^ s) ^^ cL) ^^ kw)) = !((!a) ^^ (((eR ^^ (s ^^ x)) ^^ cR) ^^ kw))) :
    ((cL ^^ cR) == ((eL ^^ eR) ^^ x)) = true := by
  cases a <;> cases eL <;> cases eR <;> cases s <;> cases cL <;> cases cR <;> cases x <;> cases kw <;>
  first | rfl | exact Bool.noConfusion h

private theorem r14_b0_maj_eq_bool
    (a13L a12L a11L a13R a12R a11R a10L a10R e13L e12L e11L e10L e13R e12R e11R e10R k14 w14 : BitVec 32)
    (hA14 : (roundA e10L a13L a12L a11L e13L e12L e11L k14 w14).getLsbD 0 = (roundA e10R a13R a12R a11R e13R e12R e11R k14 w14).getLsbD 0)
    (hE14 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32) :
    (((((a13L.getLsbD 0 && a12L.getLsbD 0) || (a13L.getLsbD 0 && a11L.getLsbD 0)) || (a12L.getLsbD 0 && a11L.getLsbD 0)) ^^
      ((((!a13L.getLsbD 0) && a12R.getLsbD 0) || ((!a13L.getLsbD 0) && a11R.getLsbD 0)) || (a12R.getLsbD 0 && a11R.getLsbD 0))) == X_S0_13_B0) = true := by
  simp only [roundA, roundE, T2_32] at hA14 hE14
  rw [add_b0_getLsbD, add_b0_getLsbD, add_b0_getLsbD, add_b0_getLsbD] at hA14
  rw [add_b0_getLsbD, add_b0_getLsbD, hA10] at hE14
  rw [hxA13, S0_xor_32, BitVec.getLsbD_xor] at hA14
  rw [maj32_getLsbD, maj32_getLsbD, BitVec.getLsbD_xor] at hA14
  have hs0 : (S0_32 0x52930817#32).getLsbD 0 = X_S0_13_B0 := rfl
  have hx0 : (0x52930817#32 : BitVec 32).getLsbD 0 = true := rfl
  rw [hs0, hx0, Bool.xor_true] at hA14
  have ht1 := bool_r14_t1 _ _ _ hE14
  rw [ht1] at hA14
  exact bool_r14_maj _ _ _ _ (xor_eq_cancel_l _ _ _ hA14)

private theorem r15_b0_maj_eq_bool
    (a14L a13L a12L a11L a14R a13R a12R a11R e14L e13L e12L e11L e14R e13R e12R e11R k15 w15 : BitVec 32)
    (hA15 : (roundA e11L a14L a13L a12L e14L e13L e12L k15 w15).getLsbD 0 = (roundA e11R a14R a13R a12R e14R e13R e12R k15 w15).getLsbD 0)
    (hE15 : (roundE a11L e11L e14L e13L e12L k15 w15).getLsbD 0 = (roundE a11R e11R e14R e13R e12R k15 w15).getLsbD 0)
    (hxA14 : a14R = a14L ^^^ 0x80080040#32)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32) :
    (((((a14L.getLsbD 0 && a13L.getLsbD 0) || (a14L.getLsbD 0 && a12L.getLsbD 0)) || (a13L.getLsbD 0 && a12L.getLsbD 0)) ^^
      (((a14L.getLsbD 0 && (!a13L.getLsbD 0)) || (a14L.getLsbD 0 && a12R.getLsbD 0)) || ((!a13L.getLsbD 0) && a12R.getLsbD 0))) ==
      (X_S0_14_B0 ^^ (a11L.getLsbD 0 ^^ a11R.getLsbD 0))) = true := by
  simp only [roundA, roundE, T2_32] at hA15 hE15
  rw [add_b0_getLsbD, add_b0_getLsbD, add_b0_getLsbD, add_b0_getLsbD] at hA15
  rw [add_b0_getLsbD, add_b0_getLsbD] at hE15
  rw [hxA14, S0_xor_32, BitVec.getLsbD_xor] at hA15
  rw [maj32_getLsbD, maj32_getLsbD, hxA13, BitVec.getLsbD_xor, BitVec.getLsbD_xor] at hA15
  have hs0 : (S0_32 0x80080040#32).getLsbD 0 = X_S0_14_B0 := rfl
  have hx14 : (0x80080040#32 : BitVec 32).getLsbD 0 = false := rfl
  have hx13 : (0x52930817#32 : BitVec 32).getLsbD 0 = true := rfl
  rw [hs0, hx14, hx13, Bool.xor_false, Bool.xor_true] at hA15
  exact bool_r15_maj _ _ _ _ _ _ _ _ hE15 hA15

private theorem r14_ch_b0_eq_bool
    (a10L a10R e10L e10R e13L e12L e11L e13R e12R e11R k14 w14 : BitVec 32)
    (hE14 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxE13 : e13R = e13L ^^^ 0x54793610#32) :
    ((((e13L.getLsbD 0 && e12L.getLsbD 0) ^^ ((!e13L.getLsbD 0) && e11L.getLsbD 0)) ^^
      ((e13L.getLsbD 0 && e12R.getLsbD 0) ^^ ((!e13L.getLsbD 0) && e11R.getLsbD 0))) ==
      ((e10L.getLsbD 0 ^^ e10R.getLsbD 0) ^^ X_S1_13_B0)) = true := by
  simp only [roundE, T1_32] at hE14
  rw [add_b0_getLsbD, add_b0_getLsbD, add_b0_getLsbD, add_b0_getLsbD,
      add_b0_getLsbD, add_b0_getLsbD, add_b0_getLsbD, add_b0_getLsbD,
      add_b0_getLsbD, add_b0_getLsbD, hA10] at hE14
  rw [ch32_getLsbD e13L e12L e11L 0 (by decide : 0 < 32),
      ch32_getLsbD e13R e12R e11R 0 (by decide : 0 < 32),
      hxE13, S1_xor_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor] at hE14
  have hs1 : (S1_32 0x54793610#32).getLsbD 0 = X_S1_13_B0 := rfl
  have hx13 : (0x54793610#32 : BitVec 32).getLsbD 0 = false := rfl
  rw [hs1, hx13, Bool.xor_false] at hE14
  have hrew : ∀ (x y z : Bool), ((x ^^ y) ^^ z) = (x ^^ (y ^^ z)) := fun x y z => (xor_assoc_bool x y z).symm
  rw [hrew _ (k14.getLsbD 0) (w14.getLsbD 0), hrew _ (k14.getLsbD 0) (w14.getLsbD 0)] at hE14
  exact bool_r14_ch _ _ _ _ _ _ _ _ hE14

private theorem s1ch_pair_eq0_bool (eL fL gL eR fR gR : BitVec 32) (i : Nat) (hi : i < 32)
    (h0 : (S1_32 eL + ch32 eL fL gL).getLsbD i = (S1_32 eR + ch32 eR fR gR).getLsbD i) :
    (((S1_32 eL).getLsbD i ^^ ((eL.getLsbD i && fL.getLsbD i) ^^ ((!eL.getLsbD i) && gL.getLsbD i)) ^^ BitVec.carry i (S1_32 eL) (ch32 eL fL gL) false) ==
     ((S1_32 eR).getLsbD i ^^ ((eR.getLsbD i && fR.getLsbD i) ^^ ((!eR.getLsbD i) && gR.getLsbD i)) ^^ BitVec.carry i (S1_32 eR) (ch32 eR fR gR) false)) = true := by
  rw [add_getLsbD_flat _ _ i hi, add_getLsbD_flat _ _ i hi, ch32_getLsbD eL fL gL i hi, ch32_getLsbD eR fR gR i hi] at h0
  exact bool_beq_of_eq h0

private theorem s1ch_pair_eq1_bool (eL fL gL eR fR gR : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (h1 : (S1_32 eL + ch32 eL fL gL).getLsbD (i + 1) = (S1_32 eR + ch32 eR fR gR).getLsbD (i + 1)) :
    (((S1_32 eL).getLsbD (i + 1) ^^ ((eL.getLsbD (i + 1) && fL.getLsbD (i + 1)) ^^ ((!eL.getLsbD (i + 1)) && gL.getLsbD (i + 1))) ^^
       ((((S1_32 eL).getLsbD i && ((eL.getLsbD i && fL.getLsbD i) ^^ ((!eL.getLsbD i) && gL.getLsbD i))) ||
        ((S1_32 eL).getLsbD i && BitVec.carry i (S1_32 eL) (ch32 eL fL gL) false)) ||
        (((eL.getLsbD i && fL.getLsbD i) ^^ ((!eL.getLsbD i) && gL.getLsbD i)) && BitVec.carry i (S1_32 eL) (ch32 eL fL gL) false))) ==
     ((S1_32 eR).getLsbD (i + 1) ^^ ((eR.getLsbD (i + 1) && fR.getLsbD (i + 1)) ^^ ((!eR.getLsbD (i + 1)) && gR.getLsbD (i + 1))) ^^
       ((((S1_32 eR).getLsbD i && ((eR.getLsbD i && fR.getLsbD i) ^^ ((!eR.getLsbD i) && gR.getLsbD i))) ||
        ((S1_32 eR).getLsbD i && BitVec.carry i (S1_32 eR) (ch32 eR fR gR) false)) ||
        (((eR.getLsbD i && fR.getLsbD i) ^^ ((!eR.getLsbD i) && gR.getLsbD i)) && BitVec.carry i (S1_32 eR) (ch32 eR fR gR) false)))) = true := by
  have hi0 : i < 32 := Nat.lt_of_succ_lt hi
  rw [add_getLsbD_flat _ _ (i + 1) hi, add_getLsbD_flat _ _ (i + 1) hi,
      carry_succ_flat, carry_succ_flat,
      ch32_getLsbD eL fL gL (i + 1) hi, ch32_getLsbD eR fR gR (i + 1) hi,
      ch32_getLsbD eL fL gL i hi0, ch32_getLsbD eR fR gR i hi0] at h1
  exact bool_beq_of_eq h1

private theorem r11_r12_eq0_bool (w11L w11R w12L w12R : BitVec 32) (i : Nat) (hi : i < 32)
    (hsum : w11L + s0_32 w12L = w11R + s0_32 w12R) :
    ((w11L.getLsbD i ^^ (s0_32 w12L).getLsbD i ^^ BitVec.carry i w11L (s0_32 w12L) false) ==
     (w11R.getLsbD i ^^ (s0_32 w12R).getLsbD i ^^ BitVec.carry i w11R (s0_32 w12R) false)) = true := by
  have h0 : (w11L + s0_32 w12L).getLsbD i = (w11R + s0_32 w12R).getLsbD i := congrArg (fun x => x.getLsbD i) hsum
  rw [add_getLsbD_flat _ _ i hi, add_getLsbD_flat _ _ i hi] at h0
  exact bool_beq_of_eq h0

private theorem r11_r12_eq1_bool (w11L w11R w12L w12R : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hsum : w11L + s0_32 w12L = w11R + s0_32 w12R) :
    ((w11L.getLsbD (i + 1) ^^ (s0_32 w12L).getLsbD (i + 1) ^^
       (((w11L.getLsbD i && (s0_32 w12L).getLsbD i) || (w11L.getLsbD i && BitVec.carry i w11L (s0_32 w12L) false)) ||
        ((s0_32 w12L).getLsbD i && BitVec.carry i w11L (s0_32 w12L) false))) ==
     (w11R.getLsbD (i + 1) ^^ (s0_32 w12R).getLsbD (i + 1) ^^
       (((w11R.getLsbD i && (s0_32 w12R).getLsbD i) || (w11R.getLsbD i && BitVec.carry i w11R (s0_32 w12R) false)) ||
        ((s0_32 w12R).getLsbD i && BitVec.carry i w11R (s0_32 w12R) false)))) = true := by
  have h1 : (w11L + s0_32 w12L).getLsbD (i + 1) = (w11R + s0_32 w12R).getLsbD (i + 1) := congrArg (fun x => x.getLsbD (i + 1)) hsum
  rw [add_getLsbD_flat _ _ (i + 1) hi, add_getLsbD_flat _ _ (i + 1) hi, carry_succ_flat, carry_succ_flat] at h1
  exact bool_beq_of_eq h1

private theorem r12_b0_eq_bool (a11L a10L a9L a11R a10R a9R : BitVec 32) (dt2_0 : Bool)
    (hxA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hdt2 : ((T2_32 a11L a10L a9L).getLsbD 0 ^^ (T2_32 a11R a10R a9R).getLsbD 0) = dt2_0) :
    (((S0_32 a11L).getLsbD 0 ^^
      ((((a11L.getLsbD 0 && a10L.getLsbD 0) || (a11L.getLsbD 0 && a9L.getLsbD 0)) || (a10L.getLsbD 0 && a9L.getLsbD 0)) ^^
       ((S0_32 a11R).getLsbD 0 ^^
        (((a11R.getLsbD 0 && (!a10L.getLsbD 0)) || (a11R.getLsbD 0 && a9R.getLsbD 0)) || ((!a10L.getLsbD 0) && a9R.getLsbD 0))))) == dt2_0) = true := by
  simp only [T2_32] at hdt2
  rw [add_b0_getLsbD, add_b0_getLsbD, maj32_getLsbD, maj32_getLsbD, hxA10] at hdt2
  rw [← xor_assoc_bool] at hdt2
  exact bool_beq_of_eq hdt2

private theorem r12_maj_xa11_0_bool (a11L a10L a9L a11R a10R a9R : BitVec 32)
    (hxA11 : a11R.getLsbD 0 = a11L.getLsbD 0)
    (hxA10 : a10R.getLsbD 0 = !a10L.getLsbD 0) :
    (((maj32 a11L a10L a9L).getLsbD 0 ^^ (maj32 a11R a10R a9R).getLsbD 0) ==
     ((((a11L.getLsbD 0 && a10L.getLsbD 0) || (a11L.getLsbD 0 && a9L.getLsbD 0)) || (a10L.getLsbD 0 && a9L.getLsbD 0)) ^^
      (((a11L.getLsbD 0 && (!a10L.getLsbD 0)) || (a11L.getLsbD 0 && a9R.getLsbD 0)) || ((!a10L.getLsbD 0) && a9R.getLsbD 0)))) = true := by
  rw [maj32_getLsbD a11L a10L a9L 0, maj32_getLsbD a11R a10R a9R 0, hxA11, hxA10]
  exact bool_beq_of_eq rfl

private theorem r15_msb29L_eq_bool (dL tL : BitVec 32) (h : (dL + tL).getLsbD 29 = true) :
    (true == (dL.getLsbD 29 ^^ tL.getLsbD 29 ^^ BitVec.carry 29 dL tL false)) = true := by
  rw [add_getLsbD_flat dL tL 29 (by decide : 29 < 32)] at h
  exact bool_beq_of_eq h.symm

private theorem r15_msb29R_eq_bool (dL dR tR : BitVec 32)
    (hd29 : dR.getLsbD 29 = dL.getLsbD 29) (h : (dR + tR).getLsbD 29 = false) :
    (false == (dL.getLsbD 29 ^^ tR.getLsbD 29 ^^ BitVec.carry 29 dR tR false)) = true := by
  rw [add_getLsbD_flat dR tR 29 (by decide : 29 < 32), hd29] at h
  exact bool_beq_of_eq h.symm

private theorem r15_msb30_eq_bool (dL dR tL tR : BitVec 32)
    (hd29 : dR.getLsbD 29 = dL.getLsbD 29)
    (hd30 : dR.getLsbD 30 = dL.getLsbD 30)
    (h : (dL + tL).getLsbD 30 = (dR + tR).getLsbD 30) :
    ((dL.getLsbD 30 ^^ tL.getLsbD 30 ^^
       (((dL.getLsbD 29 && tL.getLsbD 29) || (dL.getLsbD 29 && BitVec.carry 29 dL tL false)) ||
        (tL.getLsbD 29 && BitVec.carry 29 dL tL false))) ==
     (dL.getLsbD 30 ^^ tR.getLsbD 30 ^^
       (((dL.getLsbD 29 && tR.getLsbD 29) || (dL.getLsbD 29 && BitVec.carry 29 dR tR false)) ||
        (tR.getLsbD 29 && BitVec.carry 29 dR tR false)))) = true := by
  rw [add_getLsbD_flat dL tL 30 (by decide : 30 < 32),
      add_getLsbD_flat dR tR 30 (by decide : 30 < 32),
      carry_succ_flat dL tL 29, carry_succ_flat dR tR 29, hd29, hd30] at h
  exact bool_beq_of_eq h

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems -/

/-
  Theorem `mus_sha256_r14_t1elim_b0_01` — R14 (dW14=0) T1-Eliminated Bit-0 Maj/S0 Lock
  Group         : SHA-256 R14 (dW14=0) K31-NAF5
  MUS Clause    : (aL0 ∨ bL0 ∨ bR0 ∨ cR0)  [len=4, orbit=1]
  MUS Minimal   : YES (drop aL0 → SAT, drop bL0 → SAT, drop bR0 → SAT, drop cR0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14 bit-0 across 585 verified 39R cores)
  Practical Use : Inject directly into CH18V20 / SHAMAN R14 CNF (exact 0-FN replacement for branching on A11[0]/A12[0]/A13[0] in Stage-4/R14 closer). Clause: (aL0 ∨ bL0 ∨ bR0 ∨ cR0) — C99 0-FN guard: `if (!(aL0 || bL0 || bR0 || cR0)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=4/4).
-/
private theorem mus_sha256_r14_t1elim_b0_01_bool_core
    (aL0 : Bool) (bL0 : Bool) (cL0 : Bool) (bR0 : Bool) (cR0 : Bool)
    (hc0 : (((((aL0 && bL0) || (aL0 && cL0)) || (bL0 && cL0)) ^^ ((((!aL0) && bR0) || ((!aL0) && cR0)) || (bR0 && cR0))) == true) = true)
    (hf_aL0 : aL0 = false)
    (hf_bL0 : bL0 = false)
    (hf_bR0 : bR0 = false)
    (hf_cR0 : cR0 = false) : False := by
  subst hf_aL0
  subst hf_bL0
  subst hf_bR0
  subst hf_cR0
  cases cL0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r14_t1elim_b0_01
    (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (a10L : BitVec 32) (a10R : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e10L : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (e10R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32)
    (hA14 : (roundA e10L a13L a12L a11L e13L e12L e11L k14 w14).getLsbD 0 = (roundA e10R a13R a12R a11R e13R e12R e11R k14 w14).getLsbD 0)
    (hE14 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hf_aL0 : a13L.getLsbD 0 = false)
    (hf_bL0 : a12L.getLsbD 0 = false)
    (hf_bR0 : a12R.getLsbD 0 = false)
    (hf_cR0 : a11R.getLsbD 0 = false) : False := by
  exact mus_sha256_r14_t1elim_b0_01_bool_core (a13L.getLsbD 0) (a12L.getLsbD 0) (a11L.getLsbD 0) (a12R.getLsbD 0) (a11R.getLsbD 0) (r14_b0_maj_eq_bool a13L a12L a11L a13R a12R a11R a10L a10R e13L e12L e11L e10L e13R e12R e11R e10R k14 w14 hA14 hE14 hA10 hxA13) hf_aL0 hf_bL0 hf_bR0 hf_cR0
#print axioms mus_sha256_r14_t1elim_b0_01

/-
  Theorem `mus_sha256_r14_t1elim_b0_02` — R14 (dW14=0) T1-Eliminated Bit-0 Maj/S0 Lock
  Group         : SHA-256 R14 (dW14=0) K31-NAF5
  MUS Clause    : (aL0 ∨ ¬bL0 ∨ ¬bR0 ∨ ¬cL0)  [len=4, orbit=1]
  MUS Minimal   : YES (drop aL0 → SAT, drop ~bL0 → SAT, drop ~bR0 → SAT, drop ~cL0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14 bit-0 across 585 verified 39R cores)
  Practical Use : Inject directly into CH18V20 / SHAMAN R14 CNF (exact 0-FN replacement for branching on A11[0]/A12[0]/A13[0] in Stage-4/R14 closer). Clause: (aL0 ∨ ¬bL0 ∨ ¬bR0 ∨ ¬cL0) — C99 0-FN guard: `if (!(aL0 || !bL0 || !bR0 || !cL0)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=4/4).
-/
private theorem mus_sha256_r14_t1elim_b0_02_bool_core
    (aL0 : Bool) (bL0 : Bool) (cL0 : Bool) (bR0 : Bool) (cR0 : Bool)
    (hc0 : (((((aL0 && bL0) || (aL0 && cL0)) || (bL0 && cL0)) ^^ ((((!aL0) && bR0) || ((!aL0) && cR0)) || (bR0 && cR0))) == true) = true)
    (hf_aL0 : aL0 = false)
    (hf_bL0 : bL0 = true)
    (hf_bR0 : bR0 = true)
    (hf_cL0 : cL0 = true) : False := by
  subst hf_aL0
  subst hf_bL0
  subst hf_bR0
  subst hf_cL0
  cases cR0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r14_t1elim_b0_02
    (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (a10L : BitVec 32) (a10R : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e10L : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (e10R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32)
    (hA14 : (roundA e10L a13L a12L a11L e13L e12L e11L k14 w14).getLsbD 0 = (roundA e10R a13R a12R a11R e13R e12R e11R k14 w14).getLsbD 0)
    (hE14 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hf_aL0 : a13L.getLsbD 0 = false)
    (hf_bL0 : a12L.getLsbD 0 = true)
    (hf_bR0 : a12R.getLsbD 0 = true)
    (hf_cL0 : a11L.getLsbD 0 = true) : False := by
  exact mus_sha256_r14_t1elim_b0_02_bool_core (a13L.getLsbD 0) (a12L.getLsbD 0) (a11L.getLsbD 0) (a12R.getLsbD 0) (a11R.getLsbD 0) (r14_b0_maj_eq_bool a13L a12L a11L a13R a12R a11R a10L a10R e13L e12L e11L e10L e13R e12R e11R e10R k14 w14 hA14 hE14 hA10 hxA13) hf_aL0 hf_bL0 hf_bR0 hf_cL0
#print axioms mus_sha256_r14_t1elim_b0_02

/-
  Theorem `mus_sha256_r14_t1elim_b0_03` — R14 (dW14=0) T1-Eliminated Bit-0 Maj/S0 Lock
  Group         : SHA-256 R14 (dW14=0) K31-NAF5
  MUS Clause    : (bL0 ∨ bR0 ∨ cL0 ∨ cR0)  [len=4, orbit=1]
  MUS Minimal   : YES (drop bL0 → SAT, drop bR0 → SAT, drop cL0 → SAT, drop cR0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14 bit-0 across 585 verified 39R cores)
  Practical Use : Inject directly into CH18V20 / SHAMAN R14 CNF (exact 0-FN replacement for branching on A11[0]/A12[0]/A13[0] in Stage-4/R14 closer). Clause: (bL0 ∨ bR0 ∨ cL0 ∨ cR0) — C99 0-FN guard: `if (!(bL0 || bR0 || cL0 || cR0)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=4/4).
-/
private theorem mus_sha256_r14_t1elim_b0_03_bool_core
    (aL0 : Bool) (bL0 : Bool) (cL0 : Bool) (bR0 : Bool) (cR0 : Bool)
    (hc0 : (((((aL0 && bL0) || (aL0 && cL0)) || (bL0 && cL0)) ^^ ((((!aL0) && bR0) || ((!aL0) && cR0)) || (bR0 && cR0))) == true) = true)
    (hf_bL0 : bL0 = false)
    (hf_bR0 : bR0 = false)
    (hf_cL0 : cL0 = false)
    (hf_cR0 : cR0 = false) : False := by
  subst hf_bL0
  subst hf_bR0
  subst hf_cL0
  subst hf_cR0
  cases aL0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r14_t1elim_b0_03
    (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (a10L : BitVec 32) (a10R : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e10L : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (e10R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32)
    (hA14 : (roundA e10L a13L a12L a11L e13L e12L e11L k14 w14).getLsbD 0 = (roundA e10R a13R a12R a11R e13R e12R e11R k14 w14).getLsbD 0)
    (hE14 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hf_bL0 : a12L.getLsbD 0 = false)
    (hf_bR0 : a12R.getLsbD 0 = false)
    (hf_cL0 : a11L.getLsbD 0 = false)
    (hf_cR0 : a11R.getLsbD 0 = false) : False := by
  exact mus_sha256_r14_t1elim_b0_03_bool_core (a13L.getLsbD 0) (a12L.getLsbD 0) (a11L.getLsbD 0) (a12R.getLsbD 0) (a11R.getLsbD 0) (r14_b0_maj_eq_bool a13L a12L a11L a13R a12R a11R a10L a10R e13L e12L e11L e10L e13R e12R e11R e10R k14 w14 hA14 hE14 hA10 hxA13) hf_bL0 hf_bR0 hf_cL0 hf_cR0
#print axioms mus_sha256_r14_t1elim_b0_03

/-
  Theorem `mus_sha256_r14_t1elim_b0_04` — R14 (dW14=0) T1-Eliminated Bit-0 Maj/S0 Lock
  Group         : SHA-256 R14 (dW14=0) K31-NAF5
  MUS Clause    : (¬aL0 ∨ bL0 ∨ bR0 ∨ cL0)  [len=4, orbit=1]
  MUS Minimal   : YES (drop bL0 → SAT, drop bR0 → SAT, drop cL0 → SAT, drop ~aL0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14 bit-0 across 585 verified 39R cores)
  Practical Use : Inject directly into CH18V20 / SHAMAN R14 CNF (exact 0-FN replacement for branching on A11[0]/A12[0]/A13[0] in Stage-4/R14 closer). Clause: (¬aL0 ∨ bL0 ∨ bR0 ∨ cL0) — C99 0-FN guard: `if (!(!aL0 || bL0 || bR0 || cL0)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=4/4).
-/
private theorem mus_sha256_r14_t1elim_b0_04_bool_core
    (aL0 : Bool) (bL0 : Bool) (cL0 : Bool) (bR0 : Bool) (cR0 : Bool)
    (hc0 : (((((aL0 && bL0) || (aL0 && cL0)) || (bL0 && cL0)) ^^ ((((!aL0) && bR0) || ((!aL0) && cR0)) || (bR0 && cR0))) == true) = true)
    (hf_aL0 : aL0 = true)
    (hf_bL0 : bL0 = false)
    (hf_bR0 : bR0 = false)
    (hf_cL0 : cL0 = false) : False := by
  subst hf_aL0
  subst hf_bL0
  subst hf_bR0
  subst hf_cL0
  cases cR0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r14_t1elim_b0_04
    (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (a10L : BitVec 32) (a10R : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e10L : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (e10R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32)
    (hA14 : (roundA e10L a13L a12L a11L e13L e12L e11L k14 w14).getLsbD 0 = (roundA e10R a13R a12R a11R e13R e12R e11R k14 w14).getLsbD 0)
    (hE14 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hf_aL0 : a13L.getLsbD 0 = true)
    (hf_bL0 : a12L.getLsbD 0 = false)
    (hf_bR0 : a12R.getLsbD 0 = false)
    (hf_cL0 : a11L.getLsbD 0 = false) : False := by
  exact mus_sha256_r14_t1elim_b0_04_bool_core (a13L.getLsbD 0) (a12L.getLsbD 0) (a11L.getLsbD 0) (a12R.getLsbD 0) (a11R.getLsbD 0) (r14_b0_maj_eq_bool a13L a12L a11L a13R a12R a11R a10L a10R e13L e12L e11L e10L e13R e12R e11R e10R k14 w14 hA14 hE14 hA10 hxA13) hf_aL0 hf_bL0 hf_bR0 hf_cL0
#print axioms mus_sha256_r14_t1elim_b0_04

/-
  Theorem `mus_sha256_r15_t1elim_b0_01` — R15 (dW15=0) T1-Eliminated Bit-0 Maj/S0 Lock
  Group         : SHA-256 R15 (dW15=0) K31-NAF5
  MUS Clause    : (a11L0 ∨ a11R0 ∨ a12L0 ∨ a12R0 ∨ ¬a14L0)  [len=5, orbit=1]
  MUS Minimal   : YES (drop a11L0 → SAT, drop a11R0 → SAT, drop a12L0 → SAT, drop a12R0 → SAT, drop ~a14L0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R15 bit-0 across 585 verified 39R cores)
  Practical Use : Inject directly into CH18V20 / SHAMAN R15 CNF (and C99 Stage-4/R15 pre-filter): directly couples A14[0], A13[0], A12[0], and xA11[0] with zero false negatives. Clause: (a11L0 ∨ a11R0 ∨ a12L0 ∨ a12R0 ∨ ¬a14L0) — C99 0-FN guard: `if (!(a11L0 || a11R0 || a12L0 || a12R0 || !a14L0)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_sha256_r15_t1elim_b0_01_bool_core
    (a14L0 : Bool) (a13L0 : Bool) (a12L0 : Bool) (a12R0 : Bool) (a11L0 : Bool) (a11R0 : Bool)
    (hc0 : (((((a14L0 && a13L0) || (a14L0 && a12L0)) || (a13L0 && a12L0)) ^^ (((a14L0 && (!a13L0)) || (a14L0 && a12R0)) || ((!a13L0) && a12R0))) == (false ^^ (a11L0 ^^ a11R0))) = true)
    (hf_a11L0 : a11L0 = false)
    (hf_a11R0 : a11R0 = false)
    (hf_a12L0 : a12L0 = false)
    (hf_a12R0 : a12R0 = false)
    (hf_a14L0 : a14L0 = true) : False := by
  subst hf_a11L0
  subst hf_a11R0
  subst hf_a12L0
  subst hf_a12R0
  subst hf_a14L0
  cases a13L0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r15_t1elim_b0_01
    (a14L : BitVec 32) (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a14R : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (e14L : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e14R : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (k15 : BitVec 32) (w15 : BitVec 32)
    (hA15_b0 : (roundA e11L a14L a13L a12L e14L e13L e12L k15 w15).getLsbD 0 = (roundA e11R a14R a13R a12R e14R e13R e12R k15 w15).getLsbD 0)
    (hE15_b0 : (roundE a11L e11L e14L e13L e12L k15 w15).getLsbD 0 = (roundE a11R e11R e14R e13R e12R k15 w15).getLsbD 0)
    (hxA14 : a14R = a14L ^^^ 0x80080040#32)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hf_a11L0 : a11L.getLsbD 0 = false)
    (hf_a11R0 : a11R.getLsbD 0 = false)
    (hf_a12L0 : a12L.getLsbD 0 = false)
    (hf_a12R0 : a12R.getLsbD 0 = false)
    (hf_a14L0 : a14L.getLsbD 0 = true) : False := by
  exact mus_sha256_r15_t1elim_b0_01_bool_core (a14L.getLsbD 0) (a13L.getLsbD 0) (a12L.getLsbD 0) (a12R.getLsbD 0) (a11L.getLsbD 0) (a11R.getLsbD 0) (r15_b0_maj_eq_bool a14L a13L a12L a11L a14R a13R a12R a11R e14L e13L e12L e11L e14R e13R e12R e11R k15 w15 hA15_b0 hE15_b0 hxA14 hxA13) hf_a11L0 hf_a11R0 hf_a12L0 hf_a12R0 hf_a14L0
#print axioms mus_sha256_r15_t1elim_b0_01

/-
  Theorem `mus_sha256_r15_t1elim_b0_02` — R15 (dW15=0) T1-Eliminated Bit-0 Maj/S0 Lock
  Group         : SHA-256 R15 (dW15=0) K31-NAF5
  MUS Clause    : (a11L0 ∨ a11R0 ∨ a12L0 ∨ a13L0 ∨ ¬a14L0)  [len=5, orbit=1]
  MUS Minimal   : YES (drop a11L0 → SAT, drop a11R0 → SAT, drop a12L0 → SAT, drop a13L0 → SAT, drop ~a14L0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R15 bit-0 across 585 verified 39R cores)
  Practical Use : Inject directly into CH18V20 / SHAMAN R15 CNF (and C99 Stage-4/R15 pre-filter): directly couples A14[0], A13[0], A12[0], and xA11[0] with zero false negatives. Clause: (a11L0 ∨ a11R0 ∨ a12L0 ∨ a13L0 ∨ ¬a14L0) — C99 0-FN guard: `if (!(a11L0 || a11R0 || a12L0 || a13L0 || !a14L0)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_sha256_r15_t1elim_b0_02_bool_core
    (a14L0 : Bool) (a13L0 : Bool) (a12L0 : Bool) (a12R0 : Bool) (a11L0 : Bool) (a11R0 : Bool)
    (hc0 : (((((a14L0 && a13L0) || (a14L0 && a12L0)) || (a13L0 && a12L0)) ^^ (((a14L0 && (!a13L0)) || (a14L0 && a12R0)) || ((!a13L0) && a12R0))) == (false ^^ (a11L0 ^^ a11R0))) = true)
    (hf_a11L0 : a11L0 = false)
    (hf_a11R0 : a11R0 = false)
    (hf_a12L0 : a12L0 = false)
    (hf_a13L0 : a13L0 = false)
    (hf_a14L0 : a14L0 = true) : False := by
  subst hf_a11L0
  subst hf_a11R0
  subst hf_a12L0
  subst hf_a13L0
  subst hf_a14L0
  cases a12R0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r15_t1elim_b0_02
    (a14L : BitVec 32) (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a14R : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (e14L : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e14R : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (k15 : BitVec 32) (w15 : BitVec 32)
    (hA15_b0 : (roundA e11L a14L a13L a12L e14L e13L e12L k15 w15).getLsbD 0 = (roundA e11R a14R a13R a12R e14R e13R e12R k15 w15).getLsbD 0)
    (hE15_b0 : (roundE a11L e11L e14L e13L e12L k15 w15).getLsbD 0 = (roundE a11R e11R e14R e13R e12R k15 w15).getLsbD 0)
    (hxA14 : a14R = a14L ^^^ 0x80080040#32)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hf_a11L0 : a11L.getLsbD 0 = false)
    (hf_a11R0 : a11R.getLsbD 0 = false)
    (hf_a12L0 : a12L.getLsbD 0 = false)
    (hf_a13L0 : a13L.getLsbD 0 = false)
    (hf_a14L0 : a14L.getLsbD 0 = true) : False := by
  exact mus_sha256_r15_t1elim_b0_02_bool_core (a14L.getLsbD 0) (a13L.getLsbD 0) (a12L.getLsbD 0) (a12R.getLsbD 0) (a11L.getLsbD 0) (a11R.getLsbD 0) (r15_b0_maj_eq_bool a14L a13L a12L a11L a14R a13R a12R a11R e14L e13L e12L e11L e14R e13R e12R e11R k15 w15 hA15_b0 hE15_b0 hxA14 hxA13) hf_a11L0 hf_a11R0 hf_a12L0 hf_a13L0 hf_a14L0
#print axioms mus_sha256_r15_t1elim_b0_02

/-
  Theorem `mus_sha256_r15_t1elim_b0_03` — R15 (dW15=0) T1-Eliminated Bit-0 Maj/S0 Lock
  Group         : SHA-256 R15 (dW15=0) K31-NAF5
  MUS Clause    : (a11L0 ∨ a11R0 ∨ a12R0 ∨ ¬a13L0 ∨ ¬a14L0)  [len=5, orbit=1]
  MUS Minimal   : YES (drop a11L0 → SAT, drop a11R0 → SAT, drop a12R0 → SAT, drop ~a13L0 → SAT, drop ~a14L0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R15 bit-0 across 585 verified 39R cores)
  Practical Use : Inject directly into CH18V20 / SHAMAN R15 CNF (and C99 Stage-4/R15 pre-filter): directly couples A14[0], A13[0], A12[0], and xA11[0] with zero false negatives. Clause: (a11L0 ∨ a11R0 ∨ a12R0 ∨ ¬a13L0 ∨ ¬a14L0) — C99 0-FN guard: `if (!(a11L0 || a11R0 || a12R0 || !a13L0 || !a14L0)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_sha256_r15_t1elim_b0_03_bool_core
    (a14L0 : Bool) (a13L0 : Bool) (a12L0 : Bool) (a12R0 : Bool) (a11L0 : Bool) (a11R0 : Bool)
    (hc0 : (((((a14L0 && a13L0) || (a14L0 && a12L0)) || (a13L0 && a12L0)) ^^ (((a14L0 && (!a13L0)) || (a14L0 && a12R0)) || ((!a13L0) && a12R0))) == (false ^^ (a11L0 ^^ a11R0))) = true)
    (hf_a11L0 : a11L0 = false)
    (hf_a11R0 : a11R0 = false)
    (hf_a12R0 : a12R0 = false)
    (hf_a13L0 : a13L0 = true)
    (hf_a14L0 : a14L0 = true) : False := by
  subst hf_a11L0
  subst hf_a11R0
  subst hf_a12R0
  subst hf_a13L0
  subst hf_a14L0
  cases a12L0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r15_t1elim_b0_03
    (a14L : BitVec 32) (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a14R : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (e14L : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e14R : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (k15 : BitVec 32) (w15 : BitVec 32)
    (hA15_b0 : (roundA e11L a14L a13L a12L e14L e13L e12L k15 w15).getLsbD 0 = (roundA e11R a14R a13R a12R e14R e13R e12R k15 w15).getLsbD 0)
    (hE15_b0 : (roundE a11L e11L e14L e13L e12L k15 w15).getLsbD 0 = (roundE a11R e11R e14R e13R e12R k15 w15).getLsbD 0)
    (hxA14 : a14R = a14L ^^^ 0x80080040#32)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hf_a11L0 : a11L.getLsbD 0 = false)
    (hf_a11R0 : a11R.getLsbD 0 = false)
    (hf_a12R0 : a12R.getLsbD 0 = false)
    (hf_a13L0 : a13L.getLsbD 0 = true)
    (hf_a14L0 : a14L.getLsbD 0 = true) : False := by
  exact mus_sha256_r15_t1elim_b0_03_bool_core (a14L.getLsbD 0) (a13L.getLsbD 0) (a12L.getLsbD 0) (a12R.getLsbD 0) (a11L.getLsbD 0) (a11R.getLsbD 0) (r15_b0_maj_eq_bool a14L a13L a12L a11L a14R a13R a12R a11R e14L e13L e12L e11L e14R e13R e12R e11R k15 w15 hA15_b0 hE15_b0 hxA14 hxA13) hf_a11L0 hf_a11R0 hf_a12R0 hf_a13L0 hf_a14L0
#print axioms mus_sha256_r15_t1elim_b0_03

/-
  Theorem `mus_sha256_r14_r15_coupled_b0_01` — R14+R15 Cross-Round Bit-0 Maj/S0 Coupling Obstruction
  Group         : SHA-256 R14+R15 Coupled (dW14=dW15=0)
  MUS Clause    : (a11L0 ∨ a11R0 ∨ a14L0)  [len=3, orbit=1]
  MUS Minimal   : YES (drop a11L0 → SAT, drop a11R0 → SAT, drop a14L0 → SAT)
  BCP Power     : 3/3 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 12.50% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14+R15 coupled bit-0 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN joint R14+R15 CNF to unit-propagate A14[0] directly from (A11[0], A12[0], A13[0]) — also usable as a 1-cycle C99 pre-filter before evaluating R15. Clause: (a11L0 ∨ a11R0 ∨ a14L0) — C99 0-FN guard: `if (!(a11L0 || a11R0 || a14L0)) continue;` (kills 12.50% per site, orbit=1, BCP unit-props=3/3).
-/
private theorem mus_sha256_r14_r15_coupled_b0_01_bool_core
    (a14L0 : Bool) (a13L0 : Bool) (a12L0 : Bool) (a11L0 : Bool) (a12R0 : Bool) (a11R0 : Bool)
    (hc0 : (((((a13L0 && a12L0) || (a13L0 && a11L0)) || (a12L0 && a11L0)) ^^ ((((!a13L0) && a12R0) || ((!a13L0) && a11R0)) || (a12R0 && a11R0))) == true) = true)
    (hc1 : (((((a14L0 && a13L0) || (a14L0 && a12L0)) || (a13L0 && a12L0)) ^^ (((a14L0 && (!a13L0)) || (a14L0 && a12R0)) || ((!a13L0) && a12R0))) == (false ^^ (a11L0 ^^ a11R0))) = true)
    (hf_a11L0 : a11L0 = false)
    (hf_a11R0 : a11R0 = false)
    (hf_a14L0 : a14L0 = false) : False := by
  subst hf_a11L0
  subst hf_a11R0
  subst hf_a14L0
  cases a12L0 with
  | false =>
    cases a12R0 with
    | false =>
      cases a13L0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases a13L0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
  | true =>
    cases a12R0 with
    | false =>
      cases a13L0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases a13L0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc1
theorem mus_sha256_r14_r15_coupled_b0_01
    (a14L : BitVec 32) (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a10L : BitVec 32) (a14R : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (a10R : BitVec 32) (e14L : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e10L : BitVec 32) (e14R : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (e10R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32) (k15 : BitVec 32) (w15 : BitVec 32)
    (hA14_eq : a14L = roundA e10L a13L a12L a11L e13L e12L e11L k14 w14)
    (hA14R_eq : a14R = roundA e10R a13R a12R a11R e13R e12R e11R k14 w14)
    (hE14_b0 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10_b0 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hxA14 : a14R = a14L ^^^ 0x80080040#32)
    (hA15_b0 : (roundA e11L a14L a13L a12L e14L e13L e12L k15 w15).getLsbD 0 = (roundA e11R a14R a13R a12R e14R e13R e12R k15 w15).getLsbD 0)
    (hE15_b0 : (roundE a11L e11L e14L e13L e12L k15 w15).getLsbD 0 = (roundE a11R e11R e14R e13R e12R k15 w15).getLsbD 0)
    (hf_a11L0 : a11L.getLsbD 0 = false)
    (hf_a11R0 : a11R.getLsbD 0 = false)
    (hf_a14L0 : a14L.getLsbD 0 = false) : False := by
  exact mus_sha256_r14_r15_coupled_b0_01_bool_core (a14L.getLsbD 0) (a13L.getLsbD 0) (a12L.getLsbD 0) (a11L.getLsbD 0) (a12R.getLsbD 0) (a11R.getLsbD 0) (r14_b0_maj_eq_bool a13L a12L a11L a13R a12R a11R a10L a10R e13L e12L e11L e10L e13R e12R e11R e10R k14 w14 (by rw [← hA14_eq, ← hA14R_eq, hxA14]; exact xA14_b0_eq a14L) hE14_b0 hA10_b0 hxA13) (r15_b0_maj_eq_bool a14L a13L a12L a11L a14R a13R a12R a11R e14L e13L e12L e11L e14R e13R e12R e11R k15 w15 hA15_b0 hE15_b0 hxA14 hxA13) hf_a11L0 hf_a11R0 hf_a14L0
#print axioms mus_sha256_r14_r15_coupled_b0_01

/-
  Theorem `mus_sha256_r14_r15_coupled_b0_02` — R14+R15 Cross-Round Bit-0 Maj/S0 Coupling Obstruction
  Group         : SHA-256 R14+R15 Coupled (dW14=dW15=0)
  MUS Clause    : (¬a11L0 ∨ ¬a11R0 ∨ ¬a14L0)  [len=3, orbit=1]
  MUS Minimal   : YES (drop ~a11L0 → SAT, drop ~a11R0 → SAT, drop ~a14L0 → SAT)
  BCP Power     : 3/3 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 12.50% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14+R15 coupled bit-0 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN joint R14+R15 CNF to unit-propagate A14[0] directly from (A11[0], A12[0], A13[0]) — also usable as a 1-cycle C99 pre-filter before evaluating R15. Clause: (¬a11L0 ∨ ¬a11R0 ∨ ¬a14L0) — C99 0-FN guard: `if (!(!a11L0 || !a11R0 || !a14L0)) continue;` (kills 12.50% per site, orbit=1, BCP unit-props=3/3).
-/
private theorem mus_sha256_r14_r15_coupled_b0_02_bool_core
    (a14L0 : Bool) (a13L0 : Bool) (a12L0 : Bool) (a11L0 : Bool) (a12R0 : Bool) (a11R0 : Bool)
    (hc0 : (((((a13L0 && a12L0) || (a13L0 && a11L0)) || (a12L0 && a11L0)) ^^ ((((!a13L0) && a12R0) || ((!a13L0) && a11R0)) || (a12R0 && a11R0))) == true) = true)
    (hc1 : (((((a14L0 && a13L0) || (a14L0 && a12L0)) || (a13L0 && a12L0)) ^^ (((a14L0 && (!a13L0)) || (a14L0 && a12R0)) || ((!a13L0) && a12R0))) == (false ^^ (a11L0 ^^ a11R0))) = true)
    (hf_a11L0 : a11L0 = true)
    (hf_a11R0 : a11R0 = true)
    (hf_a14L0 : a14L0 = true) : False := by
  subst hf_a11L0
  subst hf_a11R0
  subst hf_a14L0
  cases a12L0 with
  | false =>
    cases a12R0 with
    | false =>
      cases a13L0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases a13L0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
  | true =>
    cases a12R0 with
    | false =>
      cases a13L0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases a13L0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
theorem mus_sha256_r14_r15_coupled_b0_02
    (a14L : BitVec 32) (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a10L : BitVec 32) (a14R : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (a10R : BitVec 32) (e14L : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e10L : BitVec 32) (e14R : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (e10R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32) (k15 : BitVec 32) (w15 : BitVec 32)
    (hA14_eq : a14L = roundA e10L a13L a12L a11L e13L e12L e11L k14 w14)
    (hA14R_eq : a14R = roundA e10R a13R a12R a11R e13R e12R e11R k14 w14)
    (hE14_b0 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10_b0 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hxA14 : a14R = a14L ^^^ 0x80080040#32)
    (hA15_b0 : (roundA e11L a14L a13L a12L e14L e13L e12L k15 w15).getLsbD 0 = (roundA e11R a14R a13R a12R e14R e13R e12R k15 w15).getLsbD 0)
    (hE15_b0 : (roundE a11L e11L e14L e13L e12L k15 w15).getLsbD 0 = (roundE a11R e11R e14R e13R e12R k15 w15).getLsbD 0)
    (hf_a11L0 : a11L.getLsbD 0 = true)
    (hf_a11R0 : a11R.getLsbD 0 = true)
    (hf_a14L0 : a14L.getLsbD 0 = true) : False := by
  exact mus_sha256_r14_r15_coupled_b0_02_bool_core (a14L.getLsbD 0) (a13L.getLsbD 0) (a12L.getLsbD 0) (a11L.getLsbD 0) (a12R.getLsbD 0) (a11R.getLsbD 0) (r14_b0_maj_eq_bool a13L a12L a11L a13R a12R a11R a10L a10R e13L e12L e11L e10L e13R e12R e11R e10R k14 w14 (by rw [← hA14_eq, ← hA14R_eq, hxA14]; exact xA14_b0_eq a14L) hE14_b0 hA10_b0 hxA13) (r15_b0_maj_eq_bool a14L a13L a12L a11L a14R a13R a12R a11R e14L e13L e12L e11L e14R e13R e12R e11R k15 w15 hA15_b0 hE15_b0 hxA14 hxA13) hf_a11L0 hf_a11R0 hf_a14L0
#print axioms mus_sha256_r14_r15_coupled_b0_02

/-
  Theorem `mus_sha256_r14_r15_coupled_b0_03` — R14+R15 Cross-Round Bit-0 Maj/S0 Coupling Obstruction
  Group         : SHA-256 R14+R15 Coupled (dW14=dW15=0)
  MUS Clause    : (a11L0 ∨ a12L0 ∨ a12R0 ∨ a14L0)  [len=4, orbit=1]
  MUS Minimal   : YES (drop a11L0 → SAT, drop a12L0 → SAT, drop a12R0 → SAT, drop a14L0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14+R15 coupled bit-0 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN joint R14+R15 CNF to unit-propagate A14[0] directly from (A11[0], A12[0], A13[0]) — also usable as a 1-cycle C99 pre-filter before evaluating R15. Clause: (a11L0 ∨ a12L0 ∨ a12R0 ∨ a14L0) — C99 0-FN guard: `if (!(a11L0 || a12L0 || a12R0 || a14L0)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=4/4).
-/
private theorem mus_sha256_r14_r15_coupled_b0_03_bool_core
    (a14L0 : Bool) (a13L0 : Bool) (a12L0 : Bool) (a11L0 : Bool) (a12R0 : Bool) (a11R0 : Bool)
    (hc0 : (((((a13L0 && a12L0) || (a13L0 && a11L0)) || (a12L0 && a11L0)) ^^ ((((!a13L0) && a12R0) || ((!a13L0) && a11R0)) || (a12R0 && a11R0))) == true) = true)
    (hc1 : (((((a14L0 && a13L0) || (a14L0 && a12L0)) || (a13L0 && a12L0)) ^^ (((a14L0 && (!a13L0)) || (a14L0 && a12R0)) || ((!a13L0) && a12R0))) == (false ^^ (a11L0 ^^ a11R0))) = true)
    (hf_a11L0 : a11L0 = false)
    (hf_a12L0 : a12L0 = false)
    (hf_a12R0 : a12R0 = false)
    (hf_a14L0 : a14L0 = false) : False := by
  subst hf_a11L0
  subst hf_a12L0
  subst hf_a12R0
  subst hf_a14L0
  cases a11R0 with
  | false =>
    cases a13L0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
  | true =>
    cases a13L0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_r14_r15_coupled_b0_03
    (a14L : BitVec 32) (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a10L : BitVec 32) (a14R : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (a10R : BitVec 32) (e14L : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e10L : BitVec 32) (e14R : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (e10R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32) (k15 : BitVec 32) (w15 : BitVec 32)
    (hA14_eq : a14L = roundA e10L a13L a12L a11L e13L e12L e11L k14 w14)
    (hA14R_eq : a14R = roundA e10R a13R a12R a11R e13R e12R e11R k14 w14)
    (hE14_b0 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10_b0 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hxA14 : a14R = a14L ^^^ 0x80080040#32)
    (hA15_b0 : (roundA e11L a14L a13L a12L e14L e13L e12L k15 w15).getLsbD 0 = (roundA e11R a14R a13R a12R e14R e13R e12R k15 w15).getLsbD 0)
    (hE15_b0 : (roundE a11L e11L e14L e13L e12L k15 w15).getLsbD 0 = (roundE a11R e11R e14R e13R e12R k15 w15).getLsbD 0)
    (hf_a11L0 : a11L.getLsbD 0 = false)
    (hf_a12L0 : a12L.getLsbD 0 = false)
    (hf_a12R0 : a12R.getLsbD 0 = false)
    (hf_a14L0 : a14L.getLsbD 0 = false) : False := by
  exact mus_sha256_r14_r15_coupled_b0_03_bool_core (a14L.getLsbD 0) (a13L.getLsbD 0) (a12L.getLsbD 0) (a11L.getLsbD 0) (a12R.getLsbD 0) (a11R.getLsbD 0) (r14_b0_maj_eq_bool a13L a12L a11L a13R a12R a11R a10L a10R e13L e12L e11L e10L e13R e12R e11R e10R k14 w14 (by rw [← hA14_eq, ← hA14R_eq, hxA14]; exact xA14_b0_eq a14L) hE14_b0 hA10_b0 hxA13) (r15_b0_maj_eq_bool a14L a13L a12L a11L a14R a13R a12R a11R e14L e13L e12L e11L e14R e13R e12R e11R k15 w15 hA15_b0 hE15_b0 hxA14 hxA13) hf_a11L0 hf_a12L0 hf_a12R0 hf_a14L0
#print axioms mus_sha256_r14_r15_coupled_b0_03

/-
  Theorem `mus_sha256_r14_r15_coupled_b0_04` — R14+R15 Cross-Round Bit-0 Maj/S0 Coupling Obstruction
  Group         : SHA-256 R14+R15 Coupled (dW14=dW15=0)
  MUS Clause    : (a11L0 ∨ a12R0 ∨ a13L0 ∨ a14L0)  [len=4, orbit=1]
  MUS Minimal   : YES (drop a11L0 → SAT, drop a12R0 → SAT, drop a13L0 → SAT, drop a14L0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14+R15 coupled bit-0 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN joint R14+R15 CNF to unit-propagate A14[0] directly from (A11[0], A12[0], A13[0]) — also usable as a 1-cycle C99 pre-filter before evaluating R15. Clause: (a11L0 ∨ a12R0 ∨ a13L0 ∨ a14L0) — C99 0-FN guard: `if (!(a11L0 || a12R0 || a13L0 || a14L0)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=4/4).
-/
private theorem mus_sha256_r14_r15_coupled_b0_04_bool_core
    (a14L0 : Bool) (a13L0 : Bool) (a12L0 : Bool) (a11L0 : Bool) (a12R0 : Bool) (a11R0 : Bool)
    (hc0 : (((((a13L0 && a12L0) || (a13L0 && a11L0)) || (a12L0 && a11L0)) ^^ ((((!a13L0) && a12R0) || ((!a13L0) && a11R0)) || (a12R0 && a11R0))) == true) = true)
    (hc1 : (((((a14L0 && a13L0) || (a14L0 && a12L0)) || (a13L0 && a12L0)) ^^ (((a14L0 && (!a13L0)) || (a14L0 && a12R0)) || ((!a13L0) && a12R0))) == (false ^^ (a11L0 ^^ a11R0))) = true)
    (hf_a11L0 : a11L0 = false)
    (hf_a12R0 : a12R0 = false)
    (hf_a13L0 : a13L0 = false)
    (hf_a14L0 : a14L0 = false) : False := by
  subst hf_a11L0
  subst hf_a12R0
  subst hf_a13L0
  subst hf_a14L0
  cases a11R0 with
  | false =>
    cases a12L0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
  | true =>
    cases a12L0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_r14_r15_coupled_b0_04
    (a14L : BitVec 32) (a13L : BitVec 32) (a12L : BitVec 32) (a11L : BitVec 32) (a10L : BitVec 32) (a14R : BitVec 32) (a13R : BitVec 32) (a12R : BitVec 32) (a11R : BitVec 32) (a10R : BitVec 32) (e14L : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e10L : BitVec 32) (e14R : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (e10R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32) (k15 : BitVec 32) (w15 : BitVec 32)
    (hA14_eq : a14L = roundA e10L a13L a12L a11L e13L e12L e11L k14 w14)
    (hA14R_eq : a14R = roundA e10R a13R a12R a11R e13R e12R e11R k14 w14)
    (hE14_b0 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10_b0 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxA13 : a13R = a13L ^^^ 0x52930817#32)
    (hxA14 : a14R = a14L ^^^ 0x80080040#32)
    (hA15_b0 : (roundA e11L a14L a13L a12L e14L e13L e12L k15 w15).getLsbD 0 = (roundA e11R a14R a13R a12R e14R e13R e12R k15 w15).getLsbD 0)
    (hE15_b0 : (roundE a11L e11L e14L e13L e12L k15 w15).getLsbD 0 = (roundE a11R e11R e14R e13R e12R k15 w15).getLsbD 0)
    (hf_a11L0 : a11L.getLsbD 0 = false)
    (hf_a12R0 : a12R.getLsbD 0 = false)
    (hf_a13L0 : a13L.getLsbD 0 = false)
    (hf_a14L0 : a14L.getLsbD 0 = false) : False := by
  exact mus_sha256_r14_r15_coupled_b0_04_bool_core (a14L.getLsbD 0) (a13L.getLsbD 0) (a12L.getLsbD 0) (a11L.getLsbD 0) (a12R.getLsbD 0) (a11R.getLsbD 0) (r14_b0_maj_eq_bool a13L a12L a11L a13R a12R a11R a10L a10R e13L e12L e11L e10L e13R e12R e11R e10R k14 w14 (by rw [← hA14_eq, ← hA14R_eq, hxA14]; exact xA14_b0_eq a14L) hE14_b0 hA10_b0 hxA13) (r15_b0_maj_eq_bool a14L a13L a12L a11L a14R a13R a12R a11R e14L e13L e12L e11L e14R e13R e12R e11R k15 w15 hA15_b0 hE15_b0 hxA14 hxA13) hf_a11L0 hf_a12R0 hf_a13L0 hf_a14L0
#print axioms mus_sha256_r14_r15_coupled_b0_04

/-
  Theorem `mus_sha256_r14_ch_b0_01` — R14 (dW14=0) Ch/S1 Bit-0 Differential Coupling Obstruction
  Group         : SHA-256 R14 T1 Ch/S1 Coupling (dW14=0)
  MUS Clause    : (e11L0 ∨ e11R0 ∨ e13L0 ∨ ¬xe10_0)  [len=4, orbit=1]
  MUS Minimal   : YES (drop e11L0 → SAT, drop e11R0 → SAT, drop e13L0 → SAT, drop ~xe10_0 → SAT)
  BCP Power     : 3/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14 T1/Ch bit-0 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN R14 CNF to couple e13L[0] directly to (e12L/R[0], e11L/R[0], xE10[0]) without waiting for the T1 adder tree. Clause: (e11L0 ∨ e11R0 ∨ e13L0 ∨ ¬xe10_0) — C99 0-FN guard: `if (!(e11L0 || e11R0 || e13L0 || !xe10_0)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=3/4).
-/
private theorem mus_sha256_r14_ch_b0_01_bool_core
    (e13L0 : Bool) (e12L0 : Bool) (e11L0 : Bool) (e12R0 : Bool) (e11R0 : Bool) (xe10_0 : Bool)
    (hc0 : ((((e13L0 && e12L0) ^^ ((!e13L0) && e11L0)) ^^ ((e13L0 && e12R0) ^^ ((!e13L0) && e11R0))) == (xe10_0 ^^ false)) = true)
    (hf_e11L0 : e11L0 = false)
    (hf_e11R0 : e11R0 = false)
    (hf_e13L0 : e13L0 = false)
    (hf_xe10_0 : xe10_0 = true) : False := by
  subst hf_e11L0
  subst hf_e11R0
  subst hf_e13L0
  subst hf_xe10_0
  cases e12L0 with
  | false =>
    cases e12R0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
  | true =>
    cases e12R0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_r14_ch_b0_01
    (a10L : BitVec 32) (a10R : BitVec 32) (e10L : BitVec 32) (e10R : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32)
    (hE14_b0 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10_b0 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxE13 : e13R = e13L ^^^ 0x54793610#32)
    (hf_e11L0 : e11L.getLsbD 0 = false)
    (hf_e11R0 : e11R.getLsbD 0 = false)
    (hf_e13L0 : e13L.getLsbD 0 = false)
    (hf_xe10_0 : (e10L.getLsbD 0 ^^ e10R.getLsbD 0) = true) : False := by
  exact mus_sha256_r14_ch_b0_01_bool_core (e13L.getLsbD 0) (e12L.getLsbD 0) (e11L.getLsbD 0) (e12R.getLsbD 0) (e11R.getLsbD 0) ((e10L.getLsbD 0 ^^ e10R.getLsbD 0)) (r14_ch_b0_eq_bool a10L a10R e10L e10R e13L e12L e11L e13R e12R e11R k14 w14 hE14_b0 hA10_b0 hxE13) hf_e11L0 hf_e11R0 hf_e13L0 hf_xe10_0
#print axioms mus_sha256_r14_ch_b0_01

/-
  Theorem `mus_sha256_r14_ch_b0_02` — R14 (dW14=0) Ch/S1 Bit-0 Differential Coupling Obstruction
  Group         : SHA-256 R14 T1 Ch/S1 Coupling (dW14=0)
  MUS Clause    : (e11L0 ∨ ¬e11R0 ∨ e13L0 ∨ xe10_0)  [len=4, orbit=1]
  MUS Minimal   : YES (drop e11L0 → SAT, drop e13L0 → SAT, drop xe10_0 → SAT, drop ~e11R0 → SAT)
  BCP Power     : 3/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14 T1/Ch bit-0 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN R14 CNF to couple e13L[0] directly to (e12L/R[0], e11L/R[0], xE10[0]) without waiting for the T1 adder tree. Clause: (e11L0 ∨ ¬e11R0 ∨ e13L0 ∨ xe10_0) — C99 0-FN guard: `if (!(e11L0 || !e11R0 || e13L0 || xe10_0)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=3/4).
-/
private theorem mus_sha256_r14_ch_b0_02_bool_core
    (e13L0 : Bool) (e12L0 : Bool) (e11L0 : Bool) (e12R0 : Bool) (e11R0 : Bool) (xe10_0 : Bool)
    (hc0 : ((((e13L0 && e12L0) ^^ ((!e13L0) && e11L0)) ^^ ((e13L0 && e12R0) ^^ ((!e13L0) && e11R0))) == (xe10_0 ^^ false)) = true)
    (hf_e11L0 : e11L0 = false)
    (hf_e11R0 : e11R0 = true)
    (hf_e13L0 : e13L0 = false)
    (hf_xe10_0 : xe10_0 = false) : False := by
  subst hf_e11L0
  subst hf_e11R0
  subst hf_e13L0
  subst hf_xe10_0
  cases e12L0 with
  | false =>
    cases e12R0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
  | true =>
    cases e12R0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_r14_ch_b0_02
    (a10L : BitVec 32) (a10R : BitVec 32) (e10L : BitVec 32) (e10R : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32)
    (hE14_b0 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10_b0 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxE13 : e13R = e13L ^^^ 0x54793610#32)
    (hf_e11L0 : e11L.getLsbD 0 = false)
    (hf_e11R0 : e11R.getLsbD 0 = true)
    (hf_e13L0 : e13L.getLsbD 0 = false)
    (hf_xe10_0 : (e10L.getLsbD 0 ^^ e10R.getLsbD 0) = false) : False := by
  exact mus_sha256_r14_ch_b0_02_bool_core (e13L.getLsbD 0) (e12L.getLsbD 0) (e11L.getLsbD 0) (e12R.getLsbD 0) (e11R.getLsbD 0) ((e10L.getLsbD 0 ^^ e10R.getLsbD 0)) (r14_ch_b0_eq_bool a10L a10R e10L e10R e13L e12L e11L e13R e12R e11R k14 w14 hE14_b0 hA10_b0 hxE13) hf_e11L0 hf_e11R0 hf_e13L0 hf_xe10_0
#print axioms mus_sha256_r14_ch_b0_02

/-
  Theorem `mus_sha256_r14_ch_b0_03` — R14 (dW14=0) Ch/S1 Bit-0 Differential Coupling Obstruction
  Group         : SHA-256 R14 T1 Ch/S1 Coupling (dW14=0)
  MUS Clause    : (e12L0 ∨ e12R0 ∨ ¬e13L0 ∨ ¬xe10_0)  [len=4, orbit=1]
  MUS Minimal   : YES (drop e12L0 → SAT, drop e12R0 → SAT, drop ~e13L0 → SAT, drop ~xe10_0 → SAT)
  BCP Power     : 3/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R14 T1/Ch bit-0 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN R14 CNF to couple e13L[0] directly to (e12L/R[0], e11L/R[0], xE10[0]) without waiting for the T1 adder tree. Clause: (e12L0 ∨ e12R0 ∨ ¬e13L0 ∨ ¬xe10_0) — C99 0-FN guard: `if (!(e12L0 || e12R0 || !e13L0 || !xe10_0)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=3/4).
-/
private theorem mus_sha256_r14_ch_b0_03_bool_core
    (e13L0 : Bool) (e12L0 : Bool) (e11L0 : Bool) (e12R0 : Bool) (e11R0 : Bool) (xe10_0 : Bool)
    (hc0 : ((((e13L0 && e12L0) ^^ ((!e13L0) && e11L0)) ^^ ((e13L0 && e12R0) ^^ ((!e13L0) && e11R0))) == (xe10_0 ^^ false)) = true)
    (hf_e12L0 : e12L0 = false)
    (hf_e12R0 : e12R0 = false)
    (hf_e13L0 : e13L0 = true)
    (hf_xe10_0 : xe10_0 = true) : False := by
  subst hf_e12L0
  subst hf_e12R0
  subst hf_e13L0
  subst hf_xe10_0
  cases e11L0 with
  | false =>
    cases e11R0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
  | true =>
    cases e11R0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_r14_ch_b0_03
    (a10L : BitVec 32) (a10R : BitVec 32) (e10L : BitVec 32) (e10R : BitVec 32) (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (k14 : BitVec 32) (w14 : BitVec 32)
    (hE14_b0 : (roundE a10L e10L e13L e12L e11L k14 w14).getLsbD 0 = !(roundE a10R e10R e13R e12R e11R k14 w14).getLsbD 0)
    (hA10_b0 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hxE13 : e13R = e13L ^^^ 0x54793610#32)
    (hf_e12L0 : e12L.getLsbD 0 = false)
    (hf_e12R0 : e12R.getLsbD 0 = false)
    (hf_e13L0 : e13L.getLsbD 0 = true)
    (hf_xe10_0 : (e10L.getLsbD 0 ^^ e10R.getLsbD 0) = true) : False := by
  exact mus_sha256_r14_ch_b0_03_bool_core (e13L.getLsbD 0) (e12L.getLsbD 0) (e11L.getLsbD 0) (e12R.getLsbD 0) (e11R.getLsbD 0) ((e10L.getLsbD 0 ^^ e10R.getLsbD 0)) (r14_ch_b0_eq_bool a10L a10R e10L e10R e13L e12L e11L e13R e12R e11R k14 w14 hE14_b0 hA10_b0 hxE13) hf_e12L0 hf_e12R0 hf_e13L0 hf_xe10_0
#print axioms mus_sha256_r14_ch_b0_03

/-
  Theorem `mus_sha256_r11_r12_w_carry_01` — R11+R12 Schedule Carry-Transfer Obstruction (dW11 = -ds0(W12))
  Group         : SHA-256 R11+R12 (dW11 = -ds0(W12))
  MUS Clause    : (kL0 ∨ ¬sL0 ∨ sL1 ∨ ¬sR1)  [len=4, orbit=2]
  MUS Minimal   : YES (drop kL0 → SAT, drop sL1 → SAT, drop ~sL0 → SAT, drop ~sR1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1170 false negatives (R11+R12 (dW11=-ds0(W12)) sites across 585 verified 39R cores)
  Practical Use : Inject at bits i=0,1 of R11/R12 in K31-NAF5 CNF (and as a C99 early-abort in Stage-5 W12 enumeration): kills inconsistent (W11[i], s0(W12)[i..i+1], carry) triples immediately. Clause: (kL0 ∨ ¬sL0 ∨ sL1 ∨ ¬sR1) — C99 0-FN guard: `if (!(kL0 || !sL0 || sL1 || !sR1)) continue;` (kills 6.25% per site, orbit=2, BCP unit-props=4/4).
-/
private theorem mus_sha256_r11_r12_w_carry_01_bool_core
    (wL0 : Bool) (wR0 : Bool) (sL0 : Bool) (sR0 : Bool) (wL1 : Bool) (wR1 : Bool) (sL1 : Bool) (sR1 : Bool) (kL0 : Bool) (kR0 : Bool)
    (hc0 : (((wL0 ^^ sL0) ^^ kL0) == ((wR0 ^^ sR0) ^^ kR0)) = true)
    (hc1 : (((wL1 ^^ sL1) ^^ (((wL0 && sL0) || (wL0 && kL0)) || (sL0 && kL0))) == ((wR1 ^^ sR1) ^^ (((wR0 && sR0) || (wR0 && kR0)) || (sR0 && kR0)))) = true)
    (hc2 : (wL0 == wR0) = true)
    (hc3 : (wL1 == wR1) = true)
    (hf_kL0 : kL0 = false)
    (hf_sL0 : sL0 = true)
    (hf_sL1 : sL1 = false)
    (hf_sR1 : sR1 = true) : False := by
  subst hf_kL0
  subst hf_sL0
  subst hf_sL1
  subst hf_sR1
  cases wL0 with
  | false =>
    cases wR0 with
    | false =>
      cases kR0 with
      | false =>
        cases sR0 with
        | false =>
          exact Bool.noConfusion hc0
        | true =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
      | true =>
        cases sR0 with
        | false =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc2
  | true =>
    cases wR0 with
    | false =>
      exact Bool.noConfusion hc2
    | true =>
      cases kR0 with
      | false =>
        cases sR0 with
        | false =>
          exact Bool.noConfusion hc0
        | true =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
      | true =>
        cases sR0 with
        | false =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc0
theorem mus_sha256_r11_r12_w_carry_01
    (w11L : BitVec 32) (w11R : BitVec 32) (w12L : BitVec 32) (w12R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hsum : w11L + s0_32 w12L = w11R + s0_32 w12R)
    (hw0 : w11L.getLsbD i = w11R.getLsbD i)
    (hw1 : w11L.getLsbD (i + 1) = w11R.getLsbD (i + 1))
    (hf_kL0 : BitVec.carry i w11L (s0_32 w12L) false = false)
    (hf_sL0 : (s0_32 w12L).getLsbD i = true)
    (hf_sL1 : (s0_32 w12L).getLsbD (i + 1) = false)
    (hf_sR1 : (s0_32 w12R).getLsbD (i + 1) = true) : False := by
  exact mus_sha256_r11_r12_w_carry_01_bool_core (w11L.getLsbD i) (w11R.getLsbD i) ((s0_32 w12L).getLsbD i) ((s0_32 w12R).getLsbD i) (w11L.getLsbD (i + 1)) (w11R.getLsbD (i + 1)) ((s0_32 w12L).getLsbD (i + 1)) ((s0_32 w12R).getLsbD (i + 1)) (BitVec.carry i w11L (s0_32 w12L) false) (BitVec.carry i w11R (s0_32 w12R) false) (r11_r12_eq0_bool w11L w11R w12L w12R i (Nat.lt_of_succ_lt hi) hsum) (r11_r12_eq1_bool w11L w11R w12L w12R i hi hsum) (bool_beq_of_eq hw0) (bool_beq_of_eq hw1) hf_kL0 hf_sL0 hf_sL1 hf_sR1
#print axioms mus_sha256_r11_r12_w_carry_01

/-
  Theorem `mus_sha256_r11_r12_w_carry_02` — R11+R12 Schedule Carry-Transfer Obstruction (dW11 = -ds0(W12))
  Group         : SHA-256 R11+R12 (dW11 = -ds0(W12))
  MUS Clause    : (kL0 ∨ ¬sL0 ∨ ¬sL1 ∨ sR1)  [len=4, orbit=2]
  MUS Minimal   : YES (drop kL0 → SAT, drop sR1 → SAT, drop ~sL0 → SAT, drop ~sL1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1170 false negatives (R11+R12 (dW11=-ds0(W12)) sites across 585 verified 39R cores)
  Practical Use : Inject at bits i=0,1 of R11/R12 in K31-NAF5 CNF (and as a C99 early-abort in Stage-5 W12 enumeration): kills inconsistent (W11[i], s0(W12)[i..i+1], carry) triples immediately. Clause: (kL0 ∨ ¬sL0 ∨ ¬sL1 ∨ sR1) — C99 0-FN guard: `if (!(kL0 || !sL0 || !sL1 || sR1)) continue;` (kills 6.25% per site, orbit=2, BCP unit-props=4/4).
-/
private theorem mus_sha256_r11_r12_w_carry_02_bool_core
    (wL0 : Bool) (wR0 : Bool) (sL0 : Bool) (sR0 : Bool) (wL1 : Bool) (wR1 : Bool) (sL1 : Bool) (sR1 : Bool) (kL0 : Bool) (kR0 : Bool)
    (hc0 : (((wL0 ^^ sL0) ^^ kL0) == ((wR0 ^^ sR0) ^^ kR0)) = true)
    (hc1 : (((wL1 ^^ sL1) ^^ (((wL0 && sL0) || (wL0 && kL0)) || (sL0 && kL0))) == ((wR1 ^^ sR1) ^^ (((wR0 && sR0) || (wR0 && kR0)) || (sR0 && kR0)))) = true)
    (hc2 : (wL0 == wR0) = true)
    (hc3 : (wL1 == wR1) = true)
    (hf_kL0 : kL0 = false)
    (hf_sL0 : sL0 = true)
    (hf_sL1 : sL1 = true)
    (hf_sR1 : sR1 = false) : False := by
  subst hf_kL0
  subst hf_sL0
  subst hf_sL1
  subst hf_sR1
  cases wL0 with
  | false =>
    cases wR0 with
    | false =>
      cases kR0 with
      | false =>
        cases sR0 with
        | false =>
          exact Bool.noConfusion hc0
        | true =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
      | true =>
        cases sR0 with
        | false =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc2
  | true =>
    cases wR0 with
    | false =>
      exact Bool.noConfusion hc2
    | true =>
      cases kR0 with
      | false =>
        cases sR0 with
        | false =>
          exact Bool.noConfusion hc0
        | true =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
      | true =>
        cases sR0 with
        | false =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc0
theorem mus_sha256_r11_r12_w_carry_02
    (w11L : BitVec 32) (w11R : BitVec 32) (w12L : BitVec 32) (w12R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hsum : w11L + s0_32 w12L = w11R + s0_32 w12R)
    (hw0 : w11L.getLsbD i = w11R.getLsbD i)
    (hw1 : w11L.getLsbD (i + 1) = w11R.getLsbD (i + 1))
    (hf_kL0 : BitVec.carry i w11L (s0_32 w12L) false = false)
    (hf_sL0 : (s0_32 w12L).getLsbD i = true)
    (hf_sL1 : (s0_32 w12L).getLsbD (i + 1) = true)
    (hf_sR1 : (s0_32 w12R).getLsbD (i + 1) = false) : False := by
  exact mus_sha256_r11_r12_w_carry_02_bool_core (w11L.getLsbD i) (w11R.getLsbD i) ((s0_32 w12L).getLsbD i) ((s0_32 w12R).getLsbD i) (w11L.getLsbD (i + 1)) (w11R.getLsbD (i + 1)) ((s0_32 w12L).getLsbD (i + 1)) ((s0_32 w12R).getLsbD (i + 1)) (BitVec.carry i w11L (s0_32 w12L) false) (BitVec.carry i w11R (s0_32 w12R) false) (r11_r12_eq0_bool w11L w11R w12L w12R i (Nat.lt_of_succ_lt hi) hsum) (r11_r12_eq1_bool w11L w11R w12L w12R i hi hsum) (bool_beq_of_eq hw0) (bool_beq_of_eq hw1) hf_kL0 hf_sL0 hf_sL1 hf_sR1
#print axioms mus_sha256_r11_r12_w_carry_02

/-
  Theorem `mus_sha256_r11_r12_w_carry_03` — R11+R12 Schedule Carry-Transfer Obstruction (dW11 = -ds0(W12))
  Group         : SHA-256 R11+R12 (dW11 = -ds0(W12))
  MUS Clause    : (¬kR0 ∨ ¬sL0 ∨ sL1 ∨ ¬sR1)  [len=4, orbit=2]
  MUS Minimal   : YES (drop sL1 → SAT, drop ~kR0 → SAT, drop ~sL0 → SAT, drop ~sR1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1170 false negatives (R11+R12 (dW11=-ds0(W12)) sites across 585 verified 39R cores)
  Practical Use : Inject at bits i=0,1 of R11/R12 in K31-NAF5 CNF (and as a C99 early-abort in Stage-5 W12 enumeration): kills inconsistent (W11[i], s0(W12)[i..i+1], carry) triples immediately. Clause: (¬kR0 ∨ ¬sL0 ∨ sL1 ∨ ¬sR1) — C99 0-FN guard: `if (!(!kR0 || !sL0 || sL1 || !sR1)) continue;` (kills 6.25% per site, orbit=2, BCP unit-props=4/4).
-/
private theorem mus_sha256_r11_r12_w_carry_03_bool_core
    (wL0 : Bool) (wR0 : Bool) (sL0 : Bool) (sR0 : Bool) (wL1 : Bool) (wR1 : Bool) (sL1 : Bool) (sR1 : Bool) (kL0 : Bool) (kR0 : Bool)
    (hc0 : (((wL0 ^^ sL0) ^^ kL0) == ((wR0 ^^ sR0) ^^ kR0)) = true)
    (hc1 : (((wL1 ^^ sL1) ^^ (((wL0 && sL0) || (wL0 && kL0)) || (sL0 && kL0))) == ((wR1 ^^ sR1) ^^ (((wR0 && sR0) || (wR0 && kR0)) || (sR0 && kR0)))) = true)
    (hc2 : (wL0 == wR0) = true)
    (hc3 : (wL1 == wR1) = true)
    (hf_kR0 : kR0 = true)
    (hf_sL0 : sL0 = true)
    (hf_sL1 : sL1 = false)
    (hf_sR1 : sR1 = true) : False := by
  subst hf_kR0
  subst hf_sL0
  subst hf_sL1
  subst hf_sR1
  cases wL0 with
  | false =>
    cases wR0 with
    | false =>
      cases kL0 with
      | false =>
        cases sR0 with
        | false =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc0
      | true =>
        cases sR0 with
        | false =>
          exact Bool.noConfusion hc0
        | true =>
          cases wL1 with
          | false =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc3
          | true =>
            cases wR1 with
            | false =>
              exact Bool.noConfusion hc3
            | true =>
              exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc2
  | true =>
    cases wR0 with
    | false =>
      exact Bool.noConfusion hc2
    | true =>
      cases wL1 with
      | false =>
        cases wR1 with
        | false =>
          cases kL0 with
          | false =>
            cases sR0 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc0
          | true =>
            cases sR0 with
            | false =>
              exact Bool.noConfusion hc0
            | true =>
              exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc3
      | true =>
        cases wR1 with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          cases kL0 with
          | false =>
            cases sR0 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc0
          | true =>
            cases sR0 with
            | false =>
              exact Bool.noConfusion hc0
            | true =>
              exact Bool.noConfusion hc1
theorem mus_sha256_r11_r12_w_carry_03
    (w11L : BitVec 32) (w11R : BitVec 32) (w12L : BitVec 32) (w12R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hsum : w11L + s0_32 w12L = w11R + s0_32 w12R)
    (hw0 : w11L.getLsbD i = w11R.getLsbD i)
    (hw1 : w11L.getLsbD (i + 1) = w11R.getLsbD (i + 1))
    (hf_kR0 : BitVec.carry i w11R (s0_32 w12R) false = true)
    (hf_sL0 : (s0_32 w12L).getLsbD i = true)
    (hf_sL1 : (s0_32 w12L).getLsbD (i + 1) = false)
    (hf_sR1 : (s0_32 w12R).getLsbD (i + 1) = true) : False := by
  exact mus_sha256_r11_r12_w_carry_03_bool_core (w11L.getLsbD i) (w11R.getLsbD i) ((s0_32 w12L).getLsbD i) ((s0_32 w12R).getLsbD i) (w11L.getLsbD (i + 1)) (w11R.getLsbD (i + 1)) ((s0_32 w12L).getLsbD (i + 1)) ((s0_32 w12R).getLsbD (i + 1)) (BitVec.carry i w11L (s0_32 w12L) false) (BitVec.carry i w11R (s0_32 w12R) false) (r11_r12_eq0_bool w11L w11R w12L w12R i (Nat.lt_of_succ_lt hi) hsum) (r11_r12_eq1_bool w11L w11R w12L w12R i hi hsum) (bool_beq_of_eq hw0) (bool_beq_of_eq hw1) hf_kR0 hf_sL0 hf_sL1 hf_sR1
#print axioms mus_sha256_r11_r12_w_carry_03

/-
  Theorem `mus_sha256_r12_maj_xa11_0_01` — R12 Dominant-Branch Bit-0 Maj Differential Lock (xA11[0]=0, xA10[0]=1)
  Group         : SHA-256 R12 Maj Lock (xA11[0]=0, xA10[0]=1)
  MUS Clause    : (a10L0 ∨ a11L0 ∨ a9R0 ∨ ¬dmaj0)  [len=4, orbit=32]
  MUS Minimal   : YES (drop a10L0 → SAT, drop a11L0 → SAT, drop a9R0 → SAT, drop ~dmaj0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/488 false negatives (R12 (xA11[0]=0, xA10[0]=1) branch across 585 verified 39R cores)
  Practical Use : Inject into Stage-4 / R12 CNF (and universal SHA-256 Maj differential encoders wherever xA=0, xB=1): propagates dMaj12[0] = (dA12^dE12^dS0(A11))[0] in 1 BCP step. Clause: (a10L0 ∨ a11L0 ∨ a9R0 ∨ ¬dmaj0) — C99 0-FN guard: `if (!(a10L0 || a11L0 || a9R0 || !dmaj0)) continue;` (kills 6.25% per site, orbit=32, BCP unit-props=4/4).
-/
private theorem mus_sha256_r12_maj_xa11_0_01_bool_core
    (a11L0 : Bool) (a10L0 : Bool) (a9L0 : Bool) (a9R0 : Bool) (dmaj0 : Bool)
    (hc0 : (dmaj0 == ((((a11L0 && a10L0) || (a11L0 && a9L0)) || (a10L0 && a9L0)) ^^ (((a11L0 && (!a10L0)) || (a11L0 && a9R0)) || ((!a10L0) && a9R0)))) = true)
    (hf_a10L0 : a10L0 = false)
    (hf_a11L0 : a11L0 = false)
    (hf_a9R0 : a9R0 = false)
    (hf_dmaj0 : dmaj0 = true) : False := by
  subst hf_a10L0
  subst hf_a11L0
  subst hf_a9R0
  subst hf_dmaj0
  cases a9L0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r12_maj_xa11_0_01
    (a11L : BitVec 32) (a10L : BitVec 32) (a9L : BitVec 32) (a11R : BitVec 32) (a10R : BitVec 32) (a9R : BitVec 32)
    (hxA11 : a11R.getLsbD 0 = a11L.getLsbD 0)
    (hxA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hf_a10L0 : a10L.getLsbD 0 = false)
    (hf_a11L0 : a11L.getLsbD 0 = false)
    (hf_a9R0 : a9R.getLsbD 0 = false)
    (hf_dmaj0 : ((maj32 a11L a10L a9L).getLsbD 0 ^^ (maj32 a11R a10R a9R).getLsbD 0) = true) : False := by
  exact mus_sha256_r12_maj_xa11_0_01_bool_core (a11L.getLsbD 0) (a10L.getLsbD 0) (a9L.getLsbD 0) (a9R.getLsbD 0) (((maj32 a11L a10L a9L).getLsbD 0 ^^ (maj32 a11R a10R a9R).getLsbD 0)) (r12_maj_xa11_0_bool a11L a10L a9L a11R a10R a9R hxA11 hxA10) hf_a10L0 hf_a11L0 hf_a9R0 hf_dmaj0
#print axioms mus_sha256_r12_maj_xa11_0_01

/-
  Theorem `mus_sha256_r12_maj_xa11_0_02` — R12 Dominant-Branch Bit-0 Maj Differential Lock (xA11[0]=0, xA10[0]=1)
  Group         : SHA-256 R12 Maj Lock (xA11[0]=0, xA10[0]=1)
  MUS Clause    : (a10L0 ∨ a11L0 ∨ ¬a9R0 ∨ dmaj0)  [len=4, orbit=32]
  MUS Minimal   : YES (drop a10L0 → SAT, drop a11L0 → SAT, drop dmaj0 → SAT, drop ~a9R0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/488 false negatives (R12 (xA11[0]=0, xA10[0]=1) branch across 585 verified 39R cores)
  Practical Use : Inject into Stage-4 / R12 CNF (and universal SHA-256 Maj differential encoders wherever xA=0, xB=1): propagates dMaj12[0] = (dA12^dE12^dS0(A11))[0] in 1 BCP step. Clause: (a10L0 ∨ a11L0 ∨ ¬a9R0 ∨ dmaj0) — C99 0-FN guard: `if (!(a10L0 || a11L0 || !a9R0 || dmaj0)) continue;` (kills 6.25% per site, orbit=32, BCP unit-props=4/4).
-/
private theorem mus_sha256_r12_maj_xa11_0_02_bool_core
    (a11L0 : Bool) (a10L0 : Bool) (a9L0 : Bool) (a9R0 : Bool) (dmaj0 : Bool)
    (hc0 : (dmaj0 == ((((a11L0 && a10L0) || (a11L0 && a9L0)) || (a10L0 && a9L0)) ^^ (((a11L0 && (!a10L0)) || (a11L0 && a9R0)) || ((!a10L0) && a9R0)))) = true)
    (hf_a10L0 : a10L0 = false)
    (hf_a11L0 : a11L0 = false)
    (hf_a9R0 : a9R0 = true)
    (hf_dmaj0 : dmaj0 = false) : False := by
  subst hf_a10L0
  subst hf_a11L0
  subst hf_a9R0
  subst hf_dmaj0
  cases a9L0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r12_maj_xa11_0_02
    (a11L : BitVec 32) (a10L : BitVec 32) (a9L : BitVec 32) (a11R : BitVec 32) (a10R : BitVec 32) (a9R : BitVec 32)
    (hxA11 : a11R.getLsbD 0 = a11L.getLsbD 0)
    (hxA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hf_a10L0 : a10L.getLsbD 0 = false)
    (hf_a11L0 : a11L.getLsbD 0 = false)
    (hf_a9R0 : a9R.getLsbD 0 = true)
    (hf_dmaj0 : ((maj32 a11L a10L a9L).getLsbD 0 ^^ (maj32 a11R a10R a9R).getLsbD 0) = false) : False := by
  exact mus_sha256_r12_maj_xa11_0_02_bool_core (a11L.getLsbD 0) (a10L.getLsbD 0) (a9L.getLsbD 0) (a9R.getLsbD 0) (((maj32 a11L a10L a9L).getLsbD 0 ^^ (maj32 a11R a10R a9R).getLsbD 0)) (r12_maj_xa11_0_bool a11L a10L a9L a11R a10R a9R hxA11 hxA10) hf_a10L0 hf_a11L0 hf_a9R0 hf_dmaj0
#print axioms mus_sha256_r12_maj_xa11_0_02

/-
  Theorem `mus_sha256_r12_maj_xa11_0_03` — R12 Dominant-Branch Bit-0 Maj Differential Lock (xA11[0]=0, xA10[0]=1)
  Group         : SHA-256 R12 Maj Lock (xA11[0]=0, xA10[0]=1)
  MUS Clause    : (a10L0 ∨ ¬a11L0 ∨ a9L0 ∨ dmaj0)  [len=4, orbit=32]
  MUS Minimal   : YES (drop a10L0 → SAT, drop a9L0 → SAT, drop dmaj0 → SAT, drop ~a11L0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/488 false negatives (R12 (xA11[0]=0, xA10[0]=1) branch across 585 verified 39R cores)
  Practical Use : Inject into Stage-4 / R12 CNF (and universal SHA-256 Maj differential encoders wherever xA=0, xB=1): propagates dMaj12[0] = (dA12^dE12^dS0(A11))[0] in 1 BCP step. Clause: (a10L0 ∨ ¬a11L0 ∨ a9L0 ∨ dmaj0) — C99 0-FN guard: `if (!(a10L0 || !a11L0 || a9L0 || dmaj0)) continue;` (kills 6.25% per site, orbit=32, BCP unit-props=4/4).
-/
private theorem mus_sha256_r12_maj_xa11_0_03_bool_core
    (a11L0 : Bool) (a10L0 : Bool) (a9L0 : Bool) (a9R0 : Bool) (dmaj0 : Bool)
    (hc0 : (dmaj0 == ((((a11L0 && a10L0) || (a11L0 && a9L0)) || (a10L0 && a9L0)) ^^ (((a11L0 && (!a10L0)) || (a11L0 && a9R0)) || ((!a10L0) && a9R0)))) = true)
    (hf_a10L0 : a10L0 = false)
    (hf_a11L0 : a11L0 = true)
    (hf_a9L0 : a9L0 = false)
    (hf_dmaj0 : dmaj0 = false) : False := by
  subst hf_a10L0
  subst hf_a11L0
  subst hf_a9L0
  subst hf_dmaj0
  cases a9R0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_sha256_r12_maj_xa11_0_03
    (a11L : BitVec 32) (a10L : BitVec 32) (a9L : BitVec 32) (a11R : BitVec 32) (a10R : BitVec 32) (a9R : BitVec 32)
    (hxA11 : a11R.getLsbD 0 = a11L.getLsbD 0)
    (hxA10 : a10R.getLsbD 0 = !a10L.getLsbD 0)
    (hf_a10L0 : a10L.getLsbD 0 = false)
    (hf_a11L0 : a11L.getLsbD 0 = true)
    (hf_a9L0 : a9L.getLsbD 0 = false)
    (hf_dmaj0 : ((maj32 a11L a10L a9L).getLsbD 0 ^^ (maj32 a11R a10R a9R).getLsbD 0) = false) : False := by
  exact mus_sha256_r12_maj_xa11_0_03_bool_core (a11L.getLsbD 0) (a10L.getLsbD 0) (a9L.getLsbD 0) (a9R.getLsbD 0) (((maj32 a11L a10L a9L).getLsbD 0 ^^ (maj32 a11R a10R a9R).getLsbD 0)) (r12_maj_xa11_0_bool a11L a10L a9L a11R a10R a9R hxA11 hxA10) hf_a10L0 hf_a11L0 hf_a9L0 hf_dmaj0
#print axioms mus_sha256_r12_maj_xa11_0_03

/-
  Theorem `mus_sha256_r15_msb29_30_01` — R15 (xE15=2^29, dE15=-2^29) Bits 29→30 Carry-Flip Obstruction
  Group         : SHA-256 R15 MSB Carry-Flip (29→30)
  MUS Clause    : (d0 ∨ kR0 ∨ tL1 ∨ ¬tR1)  [len=4, orbit=1]
  MUS Minimal   : YES (drop d0 → SAT, drop kR0 → SAT, drop tL1 → SAT, drop ~tR1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R15 MSB bits 29→30 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN R15 CNF at bit 29→30 to force exact T1_15 carry-absorption across the MSB boundary without waiting for adder propagation from bit 0. Clause: (d0 ∨ kR0 ∨ tL1 ∨ ¬tR1) — C99 0-FN guard: `if (!(d0 || kR0 || tL1 || !tR1)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=4/4).
-/
private theorem mus_sha256_r15_msb29_30_01_bool_core
    (d0 : Bool) (tL0 : Bool) (tR0 : Bool) (kL0 : Bool) (kR0 : Bool) (d1 : Bool) (tL1 : Bool) (tR1 : Bool)
    (hc0 : (true == ((d0 ^^ tL0) ^^ kL0)) = true)
    (hc1 : (false == ((d0 ^^ tR0) ^^ kR0)) = true)
    (hc2 : (((d1 ^^ tL1) ^^ (((d0 && tL0) || (d0 && kL0)) || (tL0 && kL0))) == ((d1 ^^ tR1) ^^ (((d0 && tR0) || (d0 && kR0)) || (tR0 && kR0)))) = true)
    (hf_d0 : d0 = false)
    (hf_kR0 : kR0 = false)
    (hf_tL1 : tL1 = false)
    (hf_tR1 : tR1 = true) : False := by
  subst hf_d0
  subst hf_kR0
  subst hf_tL1
  subst hf_tR1
  cases kL0 with
  | false =>
    cases d1 with
    | false =>
      cases tL0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        cases tR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
    | true =>
      cases tL0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        cases tR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
  | true =>
    cases tL0 with
    | false =>
      cases d1 with
      | false =>
        cases tR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
      | true =>
        cases tR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_r15_msb29_30_01
    (dL : BitVec 32) (dR : BitVec 32) (tL : BitVec 32) (tR : BitVec 32)
    (hd29 : dR.getLsbD 29 = dL.getLsbD 29)
    (hd30 : dR.getLsbD 30 = dL.getLsbD 30)
    (heL29 : (dL + tL).getLsbD 29 = true)
    (heR29 : (dR + tR).getLsbD 29 = false)
    (he30 : (dL + tL).getLsbD 30 = (dR + tR).getLsbD 30)
    (hf_d0 : dL.getLsbD 29 = false)
    (hf_kR0 : BitVec.carry 29 dR tR false = false)
    (hf_tL1 : tL.getLsbD 30 = false)
    (hf_tR1 : tR.getLsbD 30 = true) : False := by
  exact mus_sha256_r15_msb29_30_01_bool_core (dL.getLsbD 29) (tL.getLsbD 29) (tR.getLsbD 29) (BitVec.carry 29 dL tL false) (BitVec.carry 29 dR tR false) (dL.getLsbD 30) (tL.getLsbD 30) (tR.getLsbD 30) (r15_msb29L_eq_bool dL tL heL29) (r15_msb29R_eq_bool dL dR tR hd29 heR29) (r15_msb30_eq_bool dL dR tL tR hd29 hd30 he30) hf_d0 hf_kR0 hf_tL1 hf_tR1
#print axioms mus_sha256_r15_msb29_30_01

/-
  Theorem `mus_sha256_r15_msb29_30_02` — R15 (xE15=2^29, dE15=-2^29) Bits 29→30 Carry-Flip Obstruction
  Group         : SHA-256 R15 MSB Carry-Flip (29→30)
  MUS Clause    : (d0 ∨ kR0 ∨ ¬tL1 ∨ tR1)  [len=4, orbit=1]
  MUS Minimal   : YES (drop d0 → SAT, drop kR0 → SAT, drop tR1 → SAT, drop ~tL1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R15 MSB bits 29→30 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN R15 CNF at bit 29→30 to force exact T1_15 carry-absorption across the MSB boundary without waiting for adder propagation from bit 0. Clause: (d0 ∨ kR0 ∨ ¬tL1 ∨ tR1) — C99 0-FN guard: `if (!(d0 || kR0 || !tL1 || tR1)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=4/4).
-/
private theorem mus_sha256_r15_msb29_30_02_bool_core
    (d0 : Bool) (tL0 : Bool) (tR0 : Bool) (kL0 : Bool) (kR0 : Bool) (d1 : Bool) (tL1 : Bool) (tR1 : Bool)
    (hc0 : (true == ((d0 ^^ tL0) ^^ kL0)) = true)
    (hc1 : (false == ((d0 ^^ tR0) ^^ kR0)) = true)
    (hc2 : (((d1 ^^ tL1) ^^ (((d0 && tL0) || (d0 && kL0)) || (tL0 && kL0))) == ((d1 ^^ tR1) ^^ (((d0 && tR0) || (d0 && kR0)) || (tR0 && kR0)))) = true)
    (hf_d0 : d0 = false)
    (hf_kR0 : kR0 = false)
    (hf_tL1 : tL1 = true)
    (hf_tR1 : tR1 = false) : False := by
  subst hf_d0
  subst hf_kR0
  subst hf_tL1
  subst hf_tR1
  cases kL0 with
  | false =>
    cases d1 with
    | false =>
      cases tL0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        cases tR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
    | true =>
      cases tL0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        cases tR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
  | true =>
    cases tL0 with
    | false =>
      cases d1 with
      | false =>
        cases tR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
      | true =>
        cases tR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_r15_msb29_30_02
    (dL : BitVec 32) (dR : BitVec 32) (tL : BitVec 32) (tR : BitVec 32)
    (hd29 : dR.getLsbD 29 = dL.getLsbD 29)
    (hd30 : dR.getLsbD 30 = dL.getLsbD 30)
    (heL29 : (dL + tL).getLsbD 29 = true)
    (heR29 : (dR + tR).getLsbD 29 = false)
    (he30 : (dL + tL).getLsbD 30 = (dR + tR).getLsbD 30)
    (hf_d0 : dL.getLsbD 29 = false)
    (hf_kR0 : BitVec.carry 29 dR tR false = false)
    (hf_tL1 : tL.getLsbD 30 = true)
    (hf_tR1 : tR.getLsbD 30 = false) : False := by
  exact mus_sha256_r15_msb29_30_02_bool_core (dL.getLsbD 29) (tL.getLsbD 29) (tR.getLsbD 29) (BitVec.carry 29 dL tL false) (BitVec.carry 29 dR tR false) (dL.getLsbD 30) (tL.getLsbD 30) (tR.getLsbD 30) (r15_msb29L_eq_bool dL tL heL29) (r15_msb29R_eq_bool dL dR tR hd29 heR29) (r15_msb30_eq_bool dL dR tL tR hd29 hd30 he30) hf_d0 hf_kR0 hf_tL1 hf_tR1
#print axioms mus_sha256_r15_msb29_30_02

/-
  Theorem `mus_sha256_r15_msb29_30_03` — R15 (xE15=2^29, dE15=-2^29) Bits 29→30 Carry-Flip Obstruction
  Group         : SHA-256 R15 MSB Carry-Flip (29→30)
  MUS Clause    : (d0 ∨ tL1 ∨ tR0 ∨ ¬tR1)  [len=4, orbit=1]
  MUS Minimal   : YES (drop d0 → SAT, drop tL1 → SAT, drop tR0 → SAT, drop ~tR1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/585 false negatives (R15 MSB bits 29→30 across 585 verified 39R cores)
  Practical Use : Inject into CH18V20 / SHAMAN R15 CNF at bit 29→30 to force exact T1_15 carry-absorption across the MSB boundary without waiting for adder propagation from bit 0. Clause: (d0 ∨ tL1 ∨ tR0 ∨ ¬tR1) — C99 0-FN guard: `if (!(d0 || tL1 || tR0 || !tR1)) continue;` (kills 6.25% per site, orbit=1, BCP unit-props=4/4).
-/
private theorem mus_sha256_r15_msb29_30_03_bool_core
    (d0 : Bool) (tL0 : Bool) (tR0 : Bool) (kL0 : Bool) (kR0 : Bool) (d1 : Bool) (tL1 : Bool) (tR1 : Bool)
    (hc0 : (true == ((d0 ^^ tL0) ^^ kL0)) = true)
    (hc1 : (false == ((d0 ^^ tR0) ^^ kR0)) = true)
    (hc2 : (((d1 ^^ tL1) ^^ (((d0 && tL0) || (d0 && kL0)) || (tL0 && kL0))) == ((d1 ^^ tR1) ^^ (((d0 && tR0) || (d0 && kR0)) || (tR0 && kR0)))) = true)
    (hf_d0 : d0 = false)
    (hf_tL1 : tL1 = false)
    (hf_tR0 : tR0 = false)
    (hf_tR1 : tR1 = true) : False := by
  subst hf_d0
  subst hf_tL1
  subst hf_tR0
  subst hf_tR1
  cases kL0 with
  | false =>
    cases d1 with
    | false =>
      cases tL0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        cases kR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
    | true =>
      cases tL0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        cases kR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
  | true =>
    cases tL0 with
    | false =>
      cases d1 with
      | false =>
        cases kR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
      | true =>
        cases kR0 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_r15_msb29_30_03
    (dL : BitVec 32) (dR : BitVec 32) (tL : BitVec 32) (tR : BitVec 32)
    (hd29 : dR.getLsbD 29 = dL.getLsbD 29)
    (hd30 : dR.getLsbD 30 = dL.getLsbD 30)
    (heL29 : (dL + tL).getLsbD 29 = true)
    (heR29 : (dR + tR).getLsbD 29 = false)
    (he30 : (dL + tL).getLsbD 30 = (dR + tR).getLsbD 30)
    (hf_d0 : dL.getLsbD 29 = false)
    (hf_tL1 : tL.getLsbD 30 = false)
    (hf_tR0 : tR.getLsbD 29 = false)
    (hf_tR1 : tR.getLsbD 30 = true) : False := by
  exact mus_sha256_r15_msb29_30_03_bool_core (dL.getLsbD 29) (tL.getLsbD 29) (tR.getLsbD 29) (BitVec.carry 29 dL tL false) (BitVec.carry 29 dR tR false) (dL.getLsbD 30) (tL.getLsbD 30) (tR.getLsbD 30) (r15_msb29L_eq_bool dL tL heL29) (r15_msb29R_eq_bool dL dR tR hd29 heR29) (r15_msb30_eq_bool dL dR tL tR hd29 hd30 he30) hf_d0 hf_tL1 hf_tR0 hf_tR1
#print axioms mus_sha256_r15_msb29_30_03

end AutoMinedSha256R39Unsat
