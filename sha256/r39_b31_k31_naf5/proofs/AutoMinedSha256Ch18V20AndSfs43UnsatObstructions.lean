/-
  AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean
  Synthesized by unsat_to_lean4_factory_v2.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory v2)

  Frontiers:
    - 1A: SHA-256 R=39 CH18V20 (`r14_elim` T2[11]/A7, xE13[0]=0, R13 ctz(xE12)>=14, w16[13]==dE16[13])
    - 1B: SHA-256 R=39 Stage-5 (`dfs_el9` R10 dCh(E9,E8,E7) & R12 Ch(E11,E10,E9) signed-borrow b->b+1)
    - 1C: SHA-256 43R/44R SFS (`r = K-3` d(S1+Ch)==0 & Ori-E Zero-RHS / Rand-RHS Ch locks)
  Toolchain: leap lean AutoMinedSha256Ch18V20AndSfs43UnsatObstructions.lean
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

namespace AutoMinedSha256Ch18V20Sfs43

/-! ## 1. Pure-Kernel SHA-256 BitVec 32 Primitives & Lifting Lemmas (0 imports) -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- Signed borrow into bit `i` for `(x - y) - z` (`true` = `-1`, `false` = `0`). -/
def diffNegCarryAux : Nat → BitVec 32 → BitVec 32 → BitVec 32 → Bool
  | 0, _, _, _ => false
  | i + 1, x, y, z =>
    let cn := diffNegCarryAux i x y z
    let nx := !x.getLsbD i
    let yi := y.getLsbD i
    let zi := z.getLsbD i
    (cn && (((nx && yi) || (nx && zi)) || (yi && zi))) || ((nx && yi) && zi)

def chDiffNegCarry (i : Nat) (eR fR gR eL fL gL rhs : BitVec 32) : Bool :=
  diffNegCarryAux i (ch32 eR fR gR) (ch32 eL fL gL) rhs

private theorem bool_beq_of_eq {a b : Bool} (h : a = b) : (a == b) = true := by
  subst h; cases a <;> rfl

private theorem atLeastTwo_eq_or (a b c : Bool) :
    a.atLeastTwo b c = (((a && b) || (a && c)) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_assoc_bool (a b c : Bool) : (a ^^ (b ^^ c)) = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem ch32_getLsbD (e f g : BitVec 32) (i : Nat) (hi : i < 32) :
    (ch32 e f g).getLsbD i = ((e.getLsbD i && f.getLsbD i) ^^ ((!e.getLsbD i) && g.getLsbD i)) := by
  simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]

private theorem maj_xor_eq_or (a b c : Bool) :
    (((a && b) ^^ (a && c)) ^^ (b && c)) = (((a && b) || (a && c)) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem maj32_getLsbD (a b c : BitVec 32) (i : Nat) :
    (maj32 a b c).getLsbD i = (((a.getLsbD i && b.getLsbD i) || (a.getLsbD i && c.getLsbD i)) || (b.getLsbD i && c.getLsbD i)) := by
  simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  exact maj_xor_eq_or (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)

private theorem add_getLsbD_flat (x y : BitVec 32) (i : Nat) (hi : i < 32) :
    (x + y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y false) := by
  rw [BitVec.getLsbD_add hi, xor_assoc_bool]

private theorem add_b0_getLsbD (x y : BitVec 32) :
    (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [BitVec.getLsbD_add (by decide : 0 < 32), BitVec.carry_zero, Bool.xor_false]

private theorem carry_succ_flat (x y : BitVec 32) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      (((x.getLsbD i && y.getLsbD i) || (x.getLsbD i && BitVec.carry i x y false)) || (y.getLsbD i && BitVec.carry i x y false)) := by
  rw [BitVec.carry_succ, atLeastTwo_eq_or]

private theorem eq_add_b0_bool (x1 y1 x2 y2 : BitVec 32) (h : x1 + y1 = x2 + y2) :
    ((x1.getLsbD 0 ^^ y1.getLsbD 0) == (x2.getLsbD 0 ^^ y2.getLsbD 0)) = true := by
  have hb := congrArg (fun v => v.getLsbD 0) h
  rw [add_b0_getLsbD, add_b0_getLsbD] at hb
  exact bool_beq_of_eq hb

private theorem eq_add_b1_bool (x1 y1 x2 y2 : BitVec 32) (h : x1 + y1 = x2 + y2) :
    ((x1.getLsbD 1 ^^ y1.getLsbD 1 ^^ (x1.getLsbD 0 && y1.getLsbD 0)) ==
     (x2.getLsbD 1 ^^ y2.getLsbD 1 ^^ (x2.getLsbD 0 && y2.getLsbD 0))) = true := by
  have hb := congrArg (fun v => v.getLsbD 1) h
  rw [add_getLsbD_flat _ _ 1 (by decide : 1 < 32), add_getLsbD_flat _ _ 1 (by decide : 1 < 32),
      BitVec.carry_succ, BitVec.carry_zero, BitVec.carry_succ, BitVec.carry_zero,
      Bool.atLeastTwo_false_right, Bool.atLeastTwo_false_right] at hb
  exact bool_beq_of_eq hb

private theorem sub_eq_add_not_add1 (x y : BitVec 32) : x - y = x + ~~~y + 1#32 := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]

private theorem diffNegCarry_eq_add_carry (x y z : BitVec 32) (h : x = y + z) :
    ∀ i, i < 32 → diffNegCarryAux i x y z = BitVec.carry i y z false := by
  intro i hi
  induction i with
  | zero => simp [diffNegCarryAux, BitVec.carry_zero]
  | succ k ih =>
    have hk : k < 32 := Nat.lt_of_succ_lt hi
    have hprev := ih hk
    have hxk : x.getLsbD k = (y.getLsbD k ^^ z.getLsbD k ^^ BitVec.carry k y z false) := by
      rw [h, add_getLsbD_flat y z k hk]
    simp only [diffNegCarryAux, hprev, hxk, carry_succ_flat]
    cases y.getLsbD k <;> cases z.getLsbD k <;> cases BitVec.carry k y z false <;> rfl

private theorem diff_step_eq_bool (x y z : BitVec 32) (h : x - y = z) (i : Nat) (hi : i < 32) :
    ((x.getLsbD i ^^ y.getLsbD i ^^ z.getLsbD i) == diffNegCarryAux i x y z) = true := by
  have hadd : x = y + z := by
    have h1 := congrArg (fun v => v + y) h
    have h2 : z + y = y + z := BitVec.add_comm z y
    rw [BitVec.sub_add_cancel, h2] at h1
    exact h1
  have hcn := diffNegCarry_eq_add_carry x y z hadd i hi
  have hxi : x.getLsbD i = (y.getLsbD i ^^ z.getLsbD i ^^ BitVec.carry i y z false) := by
    rw [hadd, add_getLsbD_flat y z i hi]
  rw [hcn, hxi]
  cases y.getLsbD i <;> cases z.getLsbD i <;> cases BitVec.carry i y z false <;> rfl

private theorem chdiff_eq0_raw (eR fR gR eL fL gL rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((ch32 eR fR gR).getLsbD i ^^ (ch32 eL fL gL).getLsbD i ^^ rhs.getLsbD i) =
      chDiffNegCarry i eR fR gR eL fL gL rhs := by
  have hb := diff_step_eq_bool (ch32 eR fR gR) (ch32 eL fL gL) rhs h i hi
  exact eq_of_beq hb

private theorem chdiff_eq1_raw (eR fR gR eL fL gL rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((ch32 eR fR gR).getLsbD (i + 1) ^^ (ch32 eL fL gL).getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) =
      ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
        ((((!(ch32 eR fR gR).getLsbD i) && (ch32 eL fL gL).getLsbD i) ||
          ((!(ch32 eR fR gR).getLsbD i) && rhs.getLsbD i)) ||
         ((ch32 eL fL gL).getLsbD i && rhs.getLsbD i))) ||
       (((!(ch32 eR fR gR).getLsbD i) && (ch32 eL fL gL).getLsbD i) && rhs.getLsbD i)) := by
  have hb := diff_step_eq_bool (ch32 eR fR gR) (ch32 eL fL gL) rhs h (i + 1) hi
  simp only [diffNegCarryAux] at hb
  exact eq_of_beq hb

private theorem ch32_of_false (e f g : BitVec 32) (i : Nat) (hi : i < 32) (he : e.getLsbD i = false) :
    (ch32 e f g).getLsbD i = g.getLsbD i := by
  rw [ch32_getLsbD e f g i hi, he]; cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem ch32_of_true (e f g : BitVec 32) (i : Nat) (hi : i < 32) (he : e.getLsbD i = true) :
    (ch32 e f g).getLsbD i = f.getLsbD i := by
  rw [ch32_getLsbD e f g i hi, he]; cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem chdiff_eq0_00_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = false)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((gR.getLsbD i ^^ gL.getLsbD i ^^ rhs.getLsbD i) == chDiffNegCarry i eR fR gR eL fL gL rhs) = true := by
  have hb := chdiff_eq0_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi heR0, ch32_of_false eL fL gL i hi heL0] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq0_01_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD i ^^ gL.getLsbD i ^^ rhs.getLsbD i) == chDiffNegCarry i eR fR gR eL fL gL rhs) = true := by
  have hb := chdiff_eq0_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_true eR fR gR i hi heR0, ch32_of_false eL fL gL i hi heL0] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq0_10_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (heL0 : eL.getLsbD i = true) (heR0 : eR.getLsbD i = false)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((gR.getLsbD i ^^ fL.getLsbD i ^^ rhs.getLsbD i) == chDiffNegCarry i eR fR gR eL fL gL rhs) = true := by
  have hb := chdiff_eq0_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi heR0, ch32_of_true eL fL gL i hi heL0] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq0_11_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i < 32)
    (heL0 : eL.getLsbD i = true) (heR0 : eR.getLsbD i = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD i ^^ fL.getLsbD i ^^ rhs.getLsbD i) == chDiffNegCarry i eR fR gR eL fL gL rhs) = true := by
  have hb := chdiff_eq0_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_true eR fR gR i hi heR0, ch32_of_true eL fL gL i hi heL0] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_0001_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false) (heR1 : eR.getLsbD (i + 1) = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD (i + 1) ^^ gL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!gR.getLsbD i) && gL.getLsbD i) || ((!gR.getLsbD i) && rhs.getLsbD i)) || (gL.getLsbD i && rhs.getLsbD i))) ||
      (((!gR.getLsbD i) && gL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi0 heR0, ch32_of_false eL fL gL i hi0 heL0,
      ch32_of_true eR fR gR (i+1) hi heR1, ch32_of_false eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_0000_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false) (heR1 : eR.getLsbD (i + 1) = false)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((gR.getLsbD (i + 1) ^^ gL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!gR.getLsbD i) && gL.getLsbD i) || ((!gR.getLsbD i) && rhs.getLsbD i)) || (gL.getLsbD i && rhs.getLsbD i))) ||
      (((!gR.getLsbD i) && gL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi0 heR0, ch32_of_false eL fL gL i hi0 heL0,
      ch32_of_false eR fR gR (i+1) hi heR1, ch32_of_false eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_1111_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = true) (heR0 : eR.getLsbD i = true)
    (heL1 : eL.getLsbD (i + 1) = true) (heR1 : eR.getLsbD (i + 1) = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD (i + 1) ^^ fL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!fR.getLsbD i) && fL.getLsbD i) || ((!fR.getLsbD i) && rhs.getLsbD i)) || (fL.getLsbD i && rhs.getLsbD i))) ||
      (((!fR.getLsbD i) && fL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_true eR fR gR i hi0 heR0, ch32_of_true eL fL gL i hi0 heL0,
      ch32_of_true eR fR gR (i+1) hi heR1, ch32_of_true eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_0101_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = true)
    (heL1 : eL.getLsbD (i + 1) = false) (heR1 : eR.getLsbD (i + 1) = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD (i + 1) ^^ gL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!fR.getLsbD i) && gL.getLsbD i) || ((!fR.getLsbD i) && rhs.getLsbD i)) || (gL.getLsbD i && rhs.getLsbD i))) ||
      (((!fR.getLsbD i) && gL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_true eR fR gR i hi0 heR0, ch32_of_false eL fL gL i hi0 heL0,
      ch32_of_true eR fR gR (i+1) hi heR1, ch32_of_false eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_1010_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = true) (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = true) (heR1 : eR.getLsbD (i + 1) = false)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((gR.getLsbD (i + 1) ^^ fL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!gR.getLsbD i) && fL.getLsbD i) || ((!gR.getLsbD i) && rhs.getLsbD i)) || (fL.getLsbD i && rhs.getLsbD i))) ||
      (((!gR.getLsbD i) && fL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi0 heR0, ch32_of_true eL fL gL i hi0 heL0,
      ch32_of_false eR fR gR (i+1) hi heR1, ch32_of_true eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem chdiff_eq1_0011_bool (eL fL gL eR fR gR rhs : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false) (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = true) (heR1 : eR.getLsbD (i + 1) = true)
    (h : ch32 eR fR gR - ch32 eL fL gL = rhs) :
    ((fR.getLsbD (i + 1) ^^ fL.getLsbD (i + 1) ^^ rhs.getLsbD (i + 1)) ==
     ((chDiffNegCarry i eR fR gR eL fL gL rhs &&
       ((((!gR.getLsbD i) && gL.getLsbD i) || ((!gR.getLsbD i) && rhs.getLsbD i)) || (gL.getLsbD i && rhs.getLsbD i))) ||
      (((!gR.getLsbD i) && gL.getLsbD i) && rhs.getLsbD i))) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hb := chdiff_eq1_raw eR fR gR eL fL gL rhs i hi h
  rw [ch32_of_false eR fR gR i hi0 heR0, ch32_of_false eL fL gL i hi0 heL0,
      ch32_of_true eR fR gR (i+1) hi heR1, ch32_of_true eL fL gL (i+1) hi heL1] at hb
  exact bool_beq_of_eq hb

private theorem sub_b0_getLsbD (x y : BitVec 32) :
    (x - y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  have hadd : x = y + (x - y) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD 0) hadd
  rw [add_b0_getLsbD] at hb
  cases hx : x.getLsbD 0 <;> cases hy : y.getLsbD 0 <;> cases hz : (x - y).getLsbD 0 <;>
  first | rfl | (rw [hx, hy, hz] at hb; cases hb)

private theorem r14elim_xe13_0_b0_bool
    (e13L e12L e11L e13R e12R e11R a9L a8L a9R a8R a7 kWord : BitVec 32)
    (hxe13 : e13R.getLsbD 0 = e13L.getLsbD 0)
    (hR14 : (ch32 e13R e12R e11R - ch32 e13L e12L e11L) - (maj32 a9R a8R a7 - maj32 a9L a8L a7) = kWord) :
    (((((e13L.getLsbD 0 && e12R.getLsbD 0) ^^ ((!e13L.getLsbD 0) && e11R.getLsbD 0)) ^^
       ((e13L.getLsbD 0 && e12L.getLsbD 0) ^^ ((!e13L.getLsbD 0) && e11L.getLsbD 0))) ^^
      (maj32 a9R a8R a7 - maj32 a9L a8L a7).getLsbD 0) == kWord.getLsbD 0) = true := by
  have hb := congrArg (fun v => v.getLsbD 0) hR14
  rw [sub_b0_getLsbD, sub_b0_getLsbD,
      ch32_getLsbD e13R e12R e11R 0 (by decide),
      ch32_getLsbD e13L e12L e11L 0 (by decide), hxe13] at hb
  exact bool_beq_of_eq hb

private theorem one32_getLsbD_succ (m : Nat) : (1#32 : BitVec 32).getLsbD (m + 1) = false := by
  change Nat.testBit 1 (m + 1) = false
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by
    have : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le m))
    omega)
  simp [this]

private theorem carry_add1_pair (x y : BitVec 32) :
    ∀ m, m + 1 < 32 →
      (BitVec.carry (m + 1) x y true = (BitVec.carry (m + 1) x y false ^^ BitVec.carry (m + 1) (x + y) 1#32 false)) ∧
      ((BitVec.carry (m + 1) x y false && BitVec.carry (m + 1) (x + y) 1#32 false) = false) := by
  intro m hm
  induction m with
  | zero =>
    have hxy0 : (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := add_b0_getLsbD x y
    have h10 : (1#32 : BitVec 32).getLsbD 0 = true := rfl
    rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
        BitVec.carry_zero, BitVec.carry_zero, BitVec.carry_zero, hxy0, h10]
    cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> decide
  | succ k ih =>
    have hk : k + 1 < 32 := Nat.lt_of_succ_lt hm
    obtain ⟨hxor, hdisj⟩ := ih hk
    have hxy := add_getLsbD_flat x y (k + 1) hk
    rw [BitVec.carry_succ (k + 1) x y true, BitVec.carry_succ (k + 1) x y false,
        BitVec.carry_succ (k + 1) (x + y) 1#32 false, hxy, one32_getLsbD_succ k]
    cases hcx : BitVec.carry (k + 1) x y false <;>
    cases hcy : BitVec.carry (k + 1) (x + y) 1#32 false <;>
    cases hct : BitVec.carry (k + 1) x y true <;>
    cases x.getLsbD (k + 1) <;> cases y.getLsbD (k + 1) <;>
    simp_all

private theorem add_not_add1_getLsbD (wR wL : BitVec 32) (i : Nat) (hi : i < 32) :
    (wR - wL).getLsbD i = ((wR.getLsbD i ^^ (!wL.getLsbD i)) ^^ BitVec.carry i wR (~~~wL) true) := by
  cases i with
  | zero =>
    rw [sub_b0_getLsbD, BitVec.carry_zero]
    cases wR.getLsbD 0 <;> cases wL.getLsbD 0 <;> rfl
  | succ m =>
    rw [sub_eq_add_not_add1, add_getLsbD_flat _ _ (m + 1) hi]
    obtain ⟨hxor, _⟩ := carry_add1_pair wR (~~~wL) m hi
    rw [add_getLsbD_flat wR (~~~wL) (m + 1) hi, BitVec.getLsbD_not, hxor, one32_getLsbD_succ m]
    simp only [hi, decide_true, Bool.true_and]
    cases wR.getLsbD (m + 1) <;> cases wL.getLsbD (m + 1) <;>
    cases BitVec.carry (m + 1) wR (~~~wL) false <;>
    cases BitVec.carry (m + 1) (wR + ~~~wL) 1#32 false <;> decide

private theorem carry_true_of_eq_prefix (wL wR : BitVec 32) (i : Nat) (hi : i < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j) :
    BitVec.carry i wR (~~~wL) true = true := by
  induction i with
  | zero => exact BitVec.carry_zero
  | succ k ih =>
    have hk := Nat.lt_of_succ_lt hi
    have hprev := ih hk (fun j hj => hxlo j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have heqk := hxlo k (Nat.lt_succ_self k)
    rw [BitVec.carry_succ, hprev, BitVec.getLsbD_not, heqk]
    simp only [hk, decide_true, Bool.true_and]
    cases wL.getLsbD k <;> rfl

private theorem w16_dw_b0_true (wL wR : BitVec 32) (i : Nat) (hi : i < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i) :
    (wR - wL).getLsbD i = true := by
  rw [add_not_add1_getLsbD wR wL i hi, carry_true_of_eq_prefix wL wR i hi hxlo, hx1]
  cases wL.getLsbD i <;> rfl

private theorem w16_dw_b1_val (wL wR : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i) :
    (wR - wL).getLsbD (i + 1) = ((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) ^^ wL.getLsbD i) := by
  have hi0 := Nat.lt_of_succ_lt hi
  rw [add_not_add1_getLsbD wR wL (i + 1) hi, BitVec.carry_succ,
      carry_true_of_eq_prefix wL wR i hi0 hxlo, BitVec.getLsbD_not, hx1]
  simp only [hi0, decide_true, Bool.true_and]
  cases wL.getLsbD i <;> cases wL.getLsbD (i + 1) <;> cases wR.getLsbD (i + 1) <;> rfl

private theorem w16_de16_eq0_bool (wL wR dE : BitVec 32) (i : Nat) (hi : i < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i) :
    ((true ^^ (dE - (wR - wL)).getLsbD i ^^ BitVec.carry i (wR - wL) (dE - (wR - wL)) false) == dE.getLsbD i) = true := by
  have hsum : (wR - wL) + (dE - (wR - wL)) = dE := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD i) hsum
  rw [add_getLsbD_flat _ _ i hi, w16_dw_b0_true wL wR i hi hxlo hx1] at hb
  exact bool_beq_of_eq hb

private theorem w16_de16_eq1_bool (wL wR dE : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i) :
    ((((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) ^^ wL.getLsbD i) ^^ (dE - (wR - wL)).getLsbD (i + 1) ^^
      (((true && (dE - (wR - wL)).getLsbD i) || (true && BitVec.carry i (wR - wL) (dE - (wR - wL)) false)) ||
       ((dE - (wR - wL)).getLsbD i && BitVec.carry i (wR - wL) (dE - (wR - wL)) false))) ==
     dE.getLsbD (i + 1)) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hsum : (wR - wL) + (dE - (wR - wL)) = dE := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD (i + 1)) hsum
  rw [add_getLsbD_flat _ _ (i + 1) hi, carry_succ_flat,
      w16_dw_b0_true wL wR i hi0 hxlo hx1, w16_dw_b1_val wL wR i hi hxlo hx1] at hb
  exact bool_beq_of_eq hb

private theorem w16_c0_eq0_bool (wL wR dE : BitVec 32) (i : Nat) (hi : i < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i)
    (hc0 : BitVec.carry i (wR - wL) (dE - (wR - wL)) false = false) :
    (dE.getLsbD i == !(dE - (wR - wL)).getLsbD i) = true := by
  have hsum : (wR - wL) + (dE - (wR - wL)) = dE := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD i) hsum
  rw [add_getLsbD_flat _ _ i hi, w16_dw_b0_true wL wR i hi hxlo hx1, hc0, Bool.xor_false, Bool.true_xor] at hb
  exact bool_beq_of_eq hb.symm

private theorem w16_c0_eq1_bool (wL wR dE : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i)
    (hc0 : BitVec.carry i (wR - wL) (dE - (wR - wL)) false = false) :
    ((((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) ^^ wL.getLsbD i) ^^ (dE - (wR - wL)).getLsbD (i + 1) ^^ (dE - (wR - wL)).getLsbD i) ==
     dE.getLsbD (i + 1)) = true := by
  have hi0 := Nat.lt_of_succ_lt hi
  have hsum : (wR - wL) + (dE - (wR - wL)) = dE := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hb := congrArg (fun v => v.getLsbD (i + 1)) hsum
  rw [add_getLsbD_flat _ _ (i + 1) hi, carry_succ_flat,
      w16_dw_b0_true wL wR i hi0 hxlo hx1, w16_dw_b1_val wL wR i hi hxlo hx1, hc0] at hb
  simp only [Bool.true_and, Bool.and_false, Bool.or_false] at hb
  exact bool_beq_of_eq hb

private theorem s1ch_e0_b0_bool (eL fL gL eR fR gR : BitVec 32)
    (heL0 : eL.getLsbD 0 = false) (heR0 : eR.getLsbD 0 = false)
    (h0 : (S1_32 eL + ch32 eL fL gL).getLsbD 0 = (S1_32 eR + ch32 eR fR gR).getLsbD 0) :
    (((S1_32 eL).getLsbD 0 ^^ gL.getLsbD 0) == ((S1_32 eR).getLsbD 0 ^^ gR.getLsbD 0)) = true := by
  rw [add_b0_getLsbD, add_b0_getLsbD,
      ch32_of_false eL fL gL 0 (by decide) heL0, ch32_of_false eR fR gR 0 (by decide) heR0] at h0
  exact bool_beq_of_eq h0

private theorem s1ch_e0_b1_bool (eL fL gL eR fR gR : BitVec 32)
    (heL0 : eL.getLsbD 0 = false) (heR0 : eR.getLsbD 0 = false)
    (heL1 : eL.getLsbD 1 = false) (heR1 : eR.getLsbD 1 = false)
    (h1 : (S1_32 eL + ch32 eL fL gL).getLsbD 1 = (S1_32 eR + ch32 eR fR gR).getLsbD 1) :
    (((S1_32 eL).getLsbD 1 ^^ gL.getLsbD 1 ^^ ((S1_32 eL).getLsbD 0 && gL.getLsbD 0)) ==
     ((S1_32 eR).getLsbD 1 ^^ gR.getLsbD 1 ^^ ((S1_32 eR).getLsbD 0 && gR.getLsbD 0))) = true := by
  rw [add_getLsbD_flat _ _ 1 (by decide), add_getLsbD_flat _ _ 1 (by decide),
      BitVec.carry_succ, BitVec.carry_zero, BitVec.carry_succ, BitVec.carry_zero,
      Bool.atLeastTwo_false_right, Bool.atLeastTwo_false_right,
      ch32_of_false eL fL gL 1 (by decide) heL1, ch32_of_false eR fR gR 1 (by decide) heR1,
      ch32_of_false eL fL gL 0 (by decide) heL0, ch32_of_false eR fR gR 0 (by decide) heR0] at h1
  exact bool_beq_of_eq h1

private theorem ch_zero_rhs_bit_bool (e f1 g1 f2 g2 : BitVec 32) (i : Nat) (hi : i < 32)
    (hzero : ch32 e f1 g1 - ch32 e f2 g2 = 0) :
    (((e.getLsbD i && f1.getLsbD i) ^^ ((!e.getLsbD i) && g1.getLsbD i)) ==
     ((e.getLsbD i && f2.getLsbD i) ^^ ((!e.getLsbD i) && g2.getLsbD i))) = true := by
  have heq : ch32 e f1 g1 = ch32 e f2 g2 := by
    have := congrArg (fun v => v + ch32 e f2 g2) hzero
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this
  have hb := congrArg (fun v => v.getLsbD i) heq
  rw [ch32_getLsbD e f1 g1 i hi, ch32_getLsbD e f2 g2 i hi] at hb
  exact bool_beq_of_eq hb

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems -/

/-
  Theorem `mus_sha256_r14elim_t211_lr_b01_01` — CH18V20 r14_elim e11L+T2[11]L = e11R+T2[11]R Bit-0→1 Carry Transfer
  Group         : CH18V20 r14_elim T2[11] Carry (0→1)
  MUS Clause    : (eL0 ∨ eL1 ∨ eR0 ∨ eR1 ∨ ¬tL1 ∨ tR1)  [len=6, orbit=1]
  MUS Minimal   : YES (drop eL0 → SAT, drop eL1 → SAT, drop eR0 → SAT, drop eR1 → SAT, drop tR1 → SAT, drop ~tL1 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/493 false negatives (488 dA11=0 39R cores + 5 full live CH18V20 caps)
  Practical Use : Inject into CH18V20 r14_elim CNF (bits 0→1) to unit-propagate e11R[1] directly from (e11L[0..1], T2[11]L/R[0..1]) without expanding the T2[11] adder. Clause: (eL0 ∨ eL1 ∨ eR0 ∨ eR1 ∨ ¬tL1 ∨ tR1) — C99 0-FN guard: `if (!(eL0 || eL1 || eR0 || eR1 || !tL1 || tR1)) continue;` (kills 1.56% per site, orbit=1, BCP unit-props=6/6).
-/
private theorem mus_sha256_r14elim_t211_lr_b01_01_bool_core
    (eL0 : Bool) (tL0 : Bool) (eR0 : Bool) (tR0 : Bool) (eL1 : Bool) (tL1 : Bool) (eR1 : Bool) (tR1 : Bool)
    (hc0 : ((eL0 ^^ tL0) == (eR0 ^^ tR0)) = true)
    (hc1 : (((eL1 ^^ tL1) ^^ (eL0 && tL0)) == ((eR1 ^^ tR1) ^^ (eR0 && tR0))) = true)
    (hf_eL0 : eL0 = false)
    (hf_eL1 : eL1 = false)
    (hf_eR0 : eR0 = false)
    (hf_eR1 : eR1 = false)
    (hf_tL1 : tL1 = true)
    (hf_tR1 : tR1 = false) : False := by
  subst hf_eL0
  subst hf_eL1
  subst hf_eR0
  subst hf_eR1
  subst hf_tL1
  subst hf_tR1
  cases tL0 with
  | false =>
    cases tR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases tR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_r14elim_t211_lr_b01_01
    (e11L : BitVec 32) (t11L : BitVec 32) (e11R : BitVec 32) (t11R : BitVec 32)
    (hsum : e11L + t11L = e11R + t11R)
    (hf_eL0 : e11L.getLsbD 0 = false)
    (hf_eL1 : e11L.getLsbD 1 = false)
    (hf_eR0 : e11R.getLsbD 0 = false)
    (hf_eR1 : e11R.getLsbD 1 = false)
    (hf_tL1 : t11L.getLsbD 1 = true)
    (hf_tR1 : t11R.getLsbD 1 = false) : False := by
  exact mus_sha256_r14elim_t211_lr_b01_01_bool_core (e11L.getLsbD 0) (t11L.getLsbD 0) (e11R.getLsbD 0) (t11R.getLsbD 0) (e11L.getLsbD 1) (t11L.getLsbD 1) (e11R.getLsbD 1) (t11R.getLsbD 1) (eq_add_b0_bool e11L t11L e11R t11R hsum) (eq_add_b1_bool e11L t11L e11R t11R hsum) hf_eL0 hf_eL1 hf_eR0 hf_eR1 hf_tL1 hf_tR1
#print axioms mus_sha256_r14elim_t211_lr_b01_01

/-
  Theorem `mus_sha256_r14elim_t211_lr_b01_02` — CH18V20 r14_elim e11L+T2[11]L = e11R+T2[11]R Bit-0→1 Carry Transfer
  Group         : CH18V20 r14_elim T2[11] Carry (0→1)
  MUS Clause    : (eL0 ∨ ¬eL1 ∨ eR0 ∨ eR1 ∨ tL1 ∨ tR1)  [len=6, orbit=1]
  MUS Minimal   : YES (drop eL0 → SAT, drop eR0 → SAT, drop eR1 → SAT, drop tL1 → SAT, drop tR1 → SAT, drop ~eL1 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/493 false negatives (488 dA11=0 39R cores + 5 full live CH18V20 caps)
  Practical Use : Inject into CH18V20 r14_elim CNF (bits 0→1) to unit-propagate e11R[1] directly from (e11L[0..1], T2[11]L/R[0..1]) without expanding the T2[11] adder. Clause: (eL0 ∨ ¬eL1 ∨ eR0 ∨ eR1 ∨ tL1 ∨ tR1) — C99 0-FN guard: `if (!(eL0 || !eL1 || eR0 || eR1 || tL1 || tR1)) continue;` (kills 1.56% per site, orbit=1, BCP unit-props=6/6).
-/
private theorem mus_sha256_r14elim_t211_lr_b01_02_bool_core
    (eL0 : Bool) (tL0 : Bool) (eR0 : Bool) (tR0 : Bool) (eL1 : Bool) (tL1 : Bool) (eR1 : Bool) (tR1 : Bool)
    (hc0 : ((eL0 ^^ tL0) == (eR0 ^^ tR0)) = true)
    (hc1 : (((eL1 ^^ tL1) ^^ (eL0 && tL0)) == ((eR1 ^^ tR1) ^^ (eR0 && tR0))) = true)
    (hf_eL0 : eL0 = false)
    (hf_eL1 : eL1 = true)
    (hf_eR0 : eR0 = false)
    (hf_eR1 : eR1 = false)
    (hf_tL1 : tL1 = false)
    (hf_tR1 : tR1 = false) : False := by
  subst hf_eL0
  subst hf_eL1
  subst hf_eR0
  subst hf_eR1
  subst hf_tL1
  subst hf_tR1
  cases tL0 with
  | false =>
    cases tR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases tR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_r14elim_t211_lr_b01_02
    (e11L : BitVec 32) (t11L : BitVec 32) (e11R : BitVec 32) (t11R : BitVec 32)
    (hsum : e11L + t11L = e11R + t11R)
    (hf_eL0 : e11L.getLsbD 0 = false)
    (hf_eL1 : e11L.getLsbD 1 = true)
    (hf_eR0 : e11R.getLsbD 0 = false)
    (hf_eR1 : e11R.getLsbD 1 = false)
    (hf_tL1 : t11L.getLsbD 1 = false)
    (hf_tR1 : t11R.getLsbD 1 = false) : False := by
  exact mus_sha256_r14elim_t211_lr_b01_02_bool_core (e11L.getLsbD 0) (t11L.getLsbD 0) (e11R.getLsbD 0) (t11R.getLsbD 0) (e11L.getLsbD 1) (t11L.getLsbD 1) (e11R.getLsbD 1) (t11R.getLsbD 1) (eq_add_b0_bool e11L t11L e11R t11R hsum) (eq_add_b1_bool e11L t11L e11R t11R hsum) hf_eL0 hf_eL1 hf_eR0 hf_eR1 hf_tL1 hf_tR1
#print axioms mus_sha256_r14elim_t211_lr_b01_02

/-
  Theorem `mus_sha256_r14elim_t211_lr_b01_03` — CH18V20 r14_elim e11L+T2[11]L = e11R+T2[11]R Bit-0→1 Carry Transfer
  Group         : CH18V20 r14_elim T2[11] Carry (0→1)
  MUS Clause    : (eL0 ∨ ¬eL1 ∨ eR0 ∨ eR1 ∨ ¬tL1 ∨ ¬tR1)  [len=6, orbit=1]
  MUS Minimal   : YES (drop eL0 → SAT, drop eR0 → SAT, drop eR1 → SAT, drop ~eL1 → SAT, drop ~tL1 → SAT, drop ~tR1 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/493 false negatives (488 dA11=0 39R cores + 5 full live CH18V20 caps)
  Practical Use : Inject into CH18V20 r14_elim CNF (bits 0→1) to unit-propagate e11R[1] directly from (e11L[0..1], T2[11]L/R[0..1]) without expanding the T2[11] adder. Clause: (eL0 ∨ ¬eL1 ∨ eR0 ∨ eR1 ∨ ¬tL1 ∨ ¬tR1) — C99 0-FN guard: `if (!(eL0 || !eL1 || eR0 || eR1 || !tL1 || !tR1)) continue;` (kills 1.56% per site, orbit=1, BCP unit-props=6/6).
-/
private theorem mus_sha256_r14elim_t211_lr_b01_03_bool_core
    (eL0 : Bool) (tL0 : Bool) (eR0 : Bool) (tR0 : Bool) (eL1 : Bool) (tL1 : Bool) (eR1 : Bool) (tR1 : Bool)
    (hc0 : ((eL0 ^^ tL0) == (eR0 ^^ tR0)) = true)
    (hc1 : (((eL1 ^^ tL1) ^^ (eL0 && tL0)) == ((eR1 ^^ tR1) ^^ (eR0 && tR0))) = true)
    (hf_eL0 : eL0 = false)
    (hf_eL1 : eL1 = true)
    (hf_eR0 : eR0 = false)
    (hf_eR1 : eR1 = false)
    (hf_tL1 : tL1 = true)
    (hf_tR1 : tR1 = true) : False := by
  subst hf_eL0
  subst hf_eL1
  subst hf_eR0
  subst hf_eR1
  subst hf_tL1
  subst hf_tR1
  cases tL0 with
  | false =>
    cases tR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases tR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_r14elim_t211_lr_b01_03
    (e11L : BitVec 32) (t11L : BitVec 32) (e11R : BitVec 32) (t11R : BitVec 32)
    (hsum : e11L + t11L = e11R + t11R)
    (hf_eL0 : e11L.getLsbD 0 = false)
    (hf_eL1 : e11L.getLsbD 1 = true)
    (hf_eR0 : e11R.getLsbD 0 = false)
    (hf_eR1 : e11R.getLsbD 1 = false)
    (hf_tL1 : t11L.getLsbD 1 = true)
    (hf_tR1 : t11R.getLsbD 1 = true) : False := by
  exact mus_sha256_r14elim_t211_lr_b01_03_bool_core (e11L.getLsbD 0) (t11L.getLsbD 0) (e11R.getLsbD 0) (t11R.getLsbD 0) (e11L.getLsbD 1) (t11L.getLsbD 1) (e11R.getLsbD 1) (t11R.getLsbD 1) (eq_add_b0_bool e11L t11L e11R t11R hsum) (eq_add_b1_bool e11L t11L e11R t11R hsum) hf_eL0 hf_eL1 hf_eR0 hf_eR1 hf_tL1 hf_tR1
#print axioms mus_sha256_r14elim_t211_lr_b01_03

/-
  Theorem `mus_sha256_r14elim_a7_b01_01` — CH18V20 r14_elim e11L+T2[11]L = A7+A11 Bit-0→1 Carry Transfer
  Group         : CH18V20 r14_elim A7 Carry (0→1)
  MUS Clause    : (a11_1 ∨ a7_0 ∨ a7_1 ∨ eL0 ∨ eL1 ∨ ¬tL1)  [len=6, orbit=1]
  MUS Minimal   : YES (drop a11_1 → SAT, drop a7_0 → SAT, drop a7_1 → SAT, drop eL0 → SAT, drop eL1 → SAT, drop ~tL1 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/493 false negatives (488 dA11=0 39R cores + 5 full live CH18V20 caps)
  Practical Use : Inject into CH18V20 r14_elim CNF (bits 0→1) to unit-propagate A7[1] straight from (e11L[0..1], T2[11]L[0..1], A11[0..1]). Clause: (a11_1 ∨ a7_0 ∨ a7_1 ∨ eL0 ∨ eL1 ∨ ¬tL1) — C99 0-FN guard: `if (!(a11_1 || a7_0 || a7_1 || eL0 || eL1 || !tL1)) continue;` (kills 1.56% per site, orbit=1, BCP unit-props=6/6).
-/
private theorem mus_sha256_r14elim_a7_b01_01_bool_core
    (eL0 : Bool) (tL0 : Bool) (a7_0 : Bool) (a11_0 : Bool) (eL1 : Bool) (tL1 : Bool) (a7_1 : Bool) (a11_1 : Bool)
    (hc0 : ((eL0 ^^ tL0) == (a7_0 ^^ a11_0)) = true)
    (hc1 : (((eL1 ^^ tL1) ^^ (eL0 && tL0)) == ((a7_1 ^^ a11_1) ^^ (a7_0 && a11_0))) = true)
    (hf_a11_1 : a11_1 = false)
    (hf_a7_0 : a7_0 = false)
    (hf_a7_1 : a7_1 = false)
    (hf_eL0 : eL0 = false)
    (hf_eL1 : eL1 = false)
    (hf_tL1 : tL1 = true) : False := by
  subst hf_a11_1
  subst hf_a7_0
  subst hf_a7_1
  subst hf_eL0
  subst hf_eL1
  subst hf_tL1
  cases a11_0 with
  | false =>
    cases tL0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases tL0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_r14elim_a7_b01_01
    (e11L : BitVec 32) (t11L : BitVec 32) (a7 : BitVec 32) (a11 : BitVec 32)
    (hsum : e11L + t11L = a7 + a11)
    (hf_a11_1 : a11.getLsbD 1 = false)
    (hf_a7_0 : a7.getLsbD 0 = false)
    (hf_a7_1 : a7.getLsbD 1 = false)
    (hf_eL0 : e11L.getLsbD 0 = false)
    (hf_eL1 : e11L.getLsbD 1 = false)
    (hf_tL1 : t11L.getLsbD 1 = true) : False := by
  exact mus_sha256_r14elim_a7_b01_01_bool_core (e11L.getLsbD 0) (t11L.getLsbD 0) (a7.getLsbD 0) (a11.getLsbD 0) (e11L.getLsbD 1) (t11L.getLsbD 1) (a7.getLsbD 1) (a11.getLsbD 1) (eq_add_b0_bool e11L t11L a7 a11 hsum) (eq_add_b1_bool e11L t11L a7 a11 hsum) hf_a11_1 hf_a7_0 hf_a7_1 hf_eL0 hf_eL1 hf_tL1
#print axioms mus_sha256_r14elim_a7_b01_01

/-
  Theorem `mus_sha256_r14elim_a7_b01_02` — CH18V20 r14_elim e11L+T2[11]L = A7+A11 Bit-0→1 Carry Transfer
  Group         : CH18V20 r14_elim A7 Carry (0→1)
  MUS Clause    : (a11_1 ∨ a7_0 ∨ a7_1 ∨ eL0 ∨ ¬eL1 ∨ tL1)  [len=6, orbit=1]
  MUS Minimal   : YES (drop a11_1 → SAT, drop a7_0 → SAT, drop a7_1 → SAT, drop eL0 → SAT, drop tL1 → SAT, drop ~eL1 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/493 false negatives (488 dA11=0 39R cores + 5 full live CH18V20 caps)
  Practical Use : Inject into CH18V20 r14_elim CNF (bits 0→1) to unit-propagate A7[1] straight from (e11L[0..1], T2[11]L[0..1], A11[0..1]). Clause: (a11_1 ∨ a7_0 ∨ a7_1 ∨ eL0 ∨ ¬eL1 ∨ tL1) — C99 0-FN guard: `if (!(a11_1 || a7_0 || a7_1 || eL0 || !eL1 || tL1)) continue;` (kills 1.56% per site, orbit=1, BCP unit-props=6/6).
-/
private theorem mus_sha256_r14elim_a7_b01_02_bool_core
    (eL0 : Bool) (tL0 : Bool) (a7_0 : Bool) (a11_0 : Bool) (eL1 : Bool) (tL1 : Bool) (a7_1 : Bool) (a11_1 : Bool)
    (hc0 : ((eL0 ^^ tL0) == (a7_0 ^^ a11_0)) = true)
    (hc1 : (((eL1 ^^ tL1) ^^ (eL0 && tL0)) == ((a7_1 ^^ a11_1) ^^ (a7_0 && a11_0))) = true)
    (hf_a11_1 : a11_1 = false)
    (hf_a7_0 : a7_0 = false)
    (hf_a7_1 : a7_1 = false)
    (hf_eL0 : eL0 = false)
    (hf_eL1 : eL1 = true)
    (hf_tL1 : tL1 = false) : False := by
  subst hf_a11_1
  subst hf_a7_0
  subst hf_a7_1
  subst hf_eL0
  subst hf_eL1
  subst hf_tL1
  cases a11_0 with
  | false =>
    cases tL0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases tL0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_r14elim_a7_b01_02
    (e11L : BitVec 32) (t11L : BitVec 32) (a7 : BitVec 32) (a11 : BitVec 32)
    (hsum : e11L + t11L = a7 + a11)
    (hf_a11_1 : a11.getLsbD 1 = false)
    (hf_a7_0 : a7.getLsbD 0 = false)
    (hf_a7_1 : a7.getLsbD 1 = false)
    (hf_eL0 : e11L.getLsbD 0 = false)
    (hf_eL1 : e11L.getLsbD 1 = true)
    (hf_tL1 : t11L.getLsbD 1 = false) : False := by
  exact mus_sha256_r14elim_a7_b01_02_bool_core (e11L.getLsbD 0) (t11L.getLsbD 0) (a7.getLsbD 0) (a11.getLsbD 0) (e11L.getLsbD 1) (t11L.getLsbD 1) (a7.getLsbD 1) (a11.getLsbD 1) (eq_add_b0_bool e11L t11L a7 a11 hsum) (eq_add_b1_bool e11L t11L a7 a11 hsum) hf_a11_1 hf_a7_0 hf_a7_1 hf_eL0 hf_eL1 hf_tL1
#print axioms mus_sha256_r14elim_a7_b01_02

/-
  Theorem `mus_sha256_r14elim_xe13_0_b0_01` — CH18V20 r14_elim xE13[0]=0 Ch-Mux Bit-0 Lock
  Group         : CH18V20 r14_elim xE13[0]=0 Mux Lock
  MUS Clause    : (dm0 ∨ e11L ∨ e11R ∨ e13 ∨ ¬k0)  [len=5, orbit=1]
  MUS Minimal   : YES (drop dm0 → SAT, drop e11L → SAT, drop e11R → SAT, drop e13 → SAT, drop ~k0 → SAT)
  BCP Power     : 4/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/492 false negatives (488 dA11=0 39R cores (xE13[0]=0) + matching live CH18V20 caps)
  Practical Use : Inject into CH18V20 r14_elim CNF (and closer_v7p5_voltron bit-0 gate) whenever xE13[0]=0 — eliminates inconsistent (e13L, e12, e11) LSB assignments in 1 cycle. Clause: (dm0 ∨ e11L ∨ e11R ∨ e13 ∨ ¬k0) — C99 0-FN guard: `if (!(dm0 || e11L || e11R || e13 || !k0)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=4/5).
-/
private theorem mus_sha256_r14elim_xe13_0_b0_01_bool_core
    (e13 : Bool) (e12L : Bool) (e12R : Bool) (e11L : Bool) (e11R : Bool) (dm0 : Bool) (k0 : Bool)
    (hc0 : (((((e13 && e12R) ^^ ((!e13) && e11R)) ^^ ((e13 && e12L) ^^ ((!e13) && e11L))) ^^ dm0) == k0) = true)
    (hf_dm0 : dm0 = false)
    (hf_e11L : e11L = false)
    (hf_e11R : e11R = false)
    (hf_e13 : e13 = false)
    (hf_k0 : k0 = true) : False := by
  subst hf_dm0
  subst hf_e11L
  subst hf_e11R
  subst hf_e13
  subst hf_k0
  cases e12L with
  | false =>
    cases e12R with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
  | true =>
    cases e12R with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_r14elim_xe13_0_b0_01
    (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (a9L : BitVec 32) (a8L : BitVec 32) (a9R : BitVec 32) (a8R : BitVec 32) (a7 : BitVec 32) (kWord : BitVec 32)
    (hxe13 : e13R.getLsbD 0 = e13L.getLsbD 0)
    (hR14 : (ch32 e13R e12R e11R - ch32 e13L e12L e11L) - (maj32 a9R a8R a7 - maj32 a9L a8L a7) = kWord)
    (hf_dm0 : (maj32 a9R a8R a7 - maj32 a9L a8L a7).getLsbD 0 = false)
    (hf_e11L : e11L.getLsbD 0 = false)
    (hf_e11R : e11R.getLsbD 0 = false)
    (hf_e13 : e13L.getLsbD 0 = false)
    (hf_k0 : kWord.getLsbD 0 = true) : False := by
  exact mus_sha256_r14elim_xe13_0_b0_01_bool_core (e13L.getLsbD 0) (e12L.getLsbD 0) (e12R.getLsbD 0) (e11L.getLsbD 0) (e11R.getLsbD 0) ((maj32 a9R a8R a7 - maj32 a9L a8L a7).getLsbD 0) (kWord.getLsbD 0) (r14elim_xe13_0_b0_bool e13L e12L e11L e13R e12R e11R a9L a8L a9R a8R a7 kWord hxe13 hR14) hf_dm0 hf_e11L hf_e11R hf_e13 hf_k0
#print axioms mus_sha256_r14elim_xe13_0_b0_01

/-
  Theorem `mus_sha256_r14elim_xe13_0_b0_02` — CH18V20 r14_elim xE13[0]=0 Ch-Mux Bit-0 Lock
  Group         : CH18V20 r14_elim xE13[0]=0 Mux Lock
  MUS Clause    : (dm0 ∨ e12L ∨ e12R ∨ ¬e13 ∨ ¬k0)  [len=5, orbit=1]
  MUS Minimal   : YES (drop dm0 → SAT, drop e12L → SAT, drop e12R → SAT, drop ~e13 → SAT, drop ~k0 → SAT)
  BCP Power     : 4/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/492 false negatives (488 dA11=0 39R cores (xE13[0]=0) + matching live CH18V20 caps)
  Practical Use : Inject into CH18V20 r14_elim CNF (and closer_v7p5_voltron bit-0 gate) whenever xE13[0]=0 — eliminates inconsistent (e13L, e12, e11) LSB assignments in 1 cycle. Clause: (dm0 ∨ e12L ∨ e12R ∨ ¬e13 ∨ ¬k0) — C99 0-FN guard: `if (!(dm0 || e12L || e12R || !e13 || !k0)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=4/5).
-/
private theorem mus_sha256_r14elim_xe13_0_b0_02_bool_core
    (e13 : Bool) (e12L : Bool) (e12R : Bool) (e11L : Bool) (e11R : Bool) (dm0 : Bool) (k0 : Bool)
    (hc0 : (((((e13 && e12R) ^^ ((!e13) && e11R)) ^^ ((e13 && e12L) ^^ ((!e13) && e11L))) ^^ dm0) == k0) = true)
    (hf_dm0 : dm0 = false)
    (hf_e12L : e12L = false)
    (hf_e12R : e12R = false)
    (hf_e13 : e13 = true)
    (hf_k0 : k0 = true) : False := by
  subst hf_dm0
  subst hf_e12L
  subst hf_e12R
  subst hf_e13
  subst hf_k0
  cases e11L with
  | false =>
    cases e11R with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
  | true =>
    cases e11R with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_r14elim_xe13_0_b0_02
    (e13L : BitVec 32) (e12L : BitVec 32) (e11L : BitVec 32) (e13R : BitVec 32) (e12R : BitVec 32) (e11R : BitVec 32) (a9L : BitVec 32) (a8L : BitVec 32) (a9R : BitVec 32) (a8R : BitVec 32) (a7 : BitVec 32) (kWord : BitVec 32)
    (hxe13 : e13R.getLsbD 0 = e13L.getLsbD 0)
    (hR14 : (ch32 e13R e12R e11R - ch32 e13L e12L e11L) - (maj32 a9R a8R a7 - maj32 a9L a8L a7) = kWord)
    (hf_dm0 : (maj32 a9R a8R a7 - maj32 a9L a8L a7).getLsbD 0 = false)
    (hf_e12L : e12L.getLsbD 0 = false)
    (hf_e12R : e12R.getLsbD 0 = false)
    (hf_e13 : e13L.getLsbD 0 = true)
    (hf_k0 : kWord.getLsbD 0 = true) : False := by
  exact mus_sha256_r14elim_xe13_0_b0_02_bool_core (e13L.getLsbD 0) (e12L.getLsbD 0) (e12R.getLsbD 0) (e11L.getLsbD 0) (e11R.getLsbD 0) ((maj32 a9R a8R a7 - maj32 a9L a8L a7).getLsbD 0) (kWord.getLsbD 0) (r14elim_xe13_0_b0_bool e13L e12L e11L e13R e12R e11R a9L a8L a9R a8R a7 kWord hxe13 hR14) hf_dm0 hf_e12L hf_e12R hf_e13 hf_k0
#print axioms mus_sha256_r14elim_xe13_0_b0_02

/-
  Theorem `mus_sha256_r13_ctz14_e0001_b13_14_01` — CH18V20 R13 dCh(E12,E11,E10) xE12=0→1 Boundary Lock (E12L=00, E12R=01)
  Group         : CH18V20 R13 ctz(xE12)>=14 Boundary (00→01)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1)  [len=5, orbit=1]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xL1 → SAT, drop ~xR1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/486 false negatives (488 dA11=0 cores (xE12[i..i+1]=01, E12L=00; + 3/3 ctz14 caps))
  Practical Use : Inject at bit 13→14 of CH18V20 ctz14 R13 CNF (when E12L[13..14]=00) to lock signed dCh borrow crossing the ctz14 boundary. Clause: (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || xL1 || !xR1)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_sha256_r13_ctz14_e0001_b13_14_01_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = false)
    (hf_xR1 : xR1 = true) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_r13_ctz14_e0001_b13_14_01
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = true)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = false)
    (hf_xR1 : fR.getLsbD (i + 1) = true) : False := by
  exact mus_sha256_r13_ctz14_e0001_b13_14_01_bool_core (gL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (fR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_00_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0001_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_r13_ctz14_e0001_b13_14_01

/-
  Theorem `mus_sha256_r13_ctz14_e0001_b13_14_02` — CH18V20 R13 dCh(E12,E11,E10) xE12=0→1 Boundary Lock (E12L=00, E12R=01)
  Group         : CH18V20 R13 ctz(xE12)>=14 Boundary (00→01)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1)  [len=5, orbit=1]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xR1 → SAT, drop ~xL1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/486 false negatives (488 dA11=0 cores (xE12[i..i+1]=01, E12L=00; + 3/3 ctz14 caps))
  Practical Use : Inject at bit 13→14 of CH18V20 ctz14 R13 CNF (when E12L[13..14]=00) to lock signed dCh borrow crossing the ctz14 boundary. Clause: (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || !xL1 || xR1)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_sha256_r13_ctz14_e0001_b13_14_02_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = true)
    (hf_xR1 : xR1 = false) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_r13_ctz14_e0001_b13_14_02
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = true)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = true)
    (hf_xR1 : fR.getLsbD (i + 1) = false) : False := by
  exact mus_sha256_r13_ctz14_e0001_b13_14_02_bool_core (gL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (fR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_00_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0001_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_r13_ctz14_e0001_b13_14_02

/-
  Theorem `mus_sha256_w16_de16_b13_cancel_01` — CH18V20 dE16 - dW16 Bit-13→14 Carry-Cancellation Obstruction
  Group         : CH18V20 w16[13]==dE16[13] Cancellation
  MUS Clause    : (de0 ∨ de1 ∨ rem1 ∨ wL0 ∨ xW1)  [len=5, orbit=1]
  MUS Minimal   : YES (drop de0 → SAT, drop de1 → SAT, drop rem1 → SAT, drop wL0 → SAT, drop xW1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/493 false negatives (488 dA11=0 39R cores + 5 full live CH18V20 caps (bit 13→14))
  Practical Use : Inject at bit 13→14 of CH18V20 / SHAMAN R16 CNF to directly link w16L[13], dE16[13..14], and rem=(dE16-dW16)[13..14] without expanding the 32-bit W16 subtractor. Clause: (de0 ∨ de1 ∨ rem1 ∨ wL0 ∨ xW1) — C99 0-FN guard: `if (!(de0 || de1 || rem1 || wL0 || xW1)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_sha256_w16_de16_b13_cancel_01_bool_core
    (wL0 : Bool) (xW1 : Bool) (rem0 : Bool) (c0 : Bool) (de0 : Bool) (rem1 : Bool) (de1 : Bool)
    (hc0 : (((true ^^ rem0) ^^ c0) == de0) = true)
    (hc1 : ((((xW1 ^^ wL0) ^^ rem1) ^^ (((true && rem0) || (true && c0)) || (rem0 && c0))) == de1) = true)
    (hf_de0 : de0 = false)
    (hf_de1 : de1 = false)
    (hf_rem1 : rem1 = false)
    (hf_wL0 : wL0 = false)
    (hf_xW1 : xW1 = false) : False := by
  subst hf_de0
  subst hf_de1
  subst hf_rem1
  subst hf_wL0
  subst hf_xW1
  cases c0 with
  | false =>
    cases rem0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases rem0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_w16_de16_b13_cancel_01
    (wL : BitVec 32) (wR : BitVec 32) (dE : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i)
    (hf_de0 : dE.getLsbD i = false)
    (hf_de1 : dE.getLsbD (i + 1) = false)
    (hf_rem1 : (dE - (wR - wL)).getLsbD (i + 1) = false)
    (hf_wL0 : wL.getLsbD i = false)
    (hf_xW1 : (wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) = false) : False := by
  exact mus_sha256_w16_de16_b13_cancel_01_bool_core (wL.getLsbD i) ((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1))) ((dE - (wR - wL)).getLsbD i) (BitVec.carry i (wR - wL) (dE - (wR - wL)) false) (dE.getLsbD i) ((dE - (wR - wL)).getLsbD (i + 1)) (dE.getLsbD (i + 1)) (w16_de16_eq0_bool wL wR dE i (Nat.lt_of_succ_lt hi) hxlo hx1) (w16_de16_eq1_bool wL wR dE i hi hxlo hx1) hf_de0 hf_de1 hf_rem1 hf_wL0 hf_xW1
#print axioms mus_sha256_w16_de16_b13_cancel_01

/-
  Theorem `mus_sha256_w16_de16_b13_cancel_02` — CH18V20 dE16 - dW16 Bit-13→14 Carry-Cancellation Obstruction
  Group         : CH18V20 w16[13]==dE16[13] Cancellation
  MUS Clause    : (de0 ∨ de1 ∨ rem1 ∨ ¬wL0 ∨ ¬xW1)  [len=5, orbit=1]
  MUS Minimal   : YES (drop de0 → SAT, drop de1 → SAT, drop rem1 → SAT, drop ~wL0 → SAT, drop ~xW1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/493 false negatives (488 dA11=0 39R cores + 5 full live CH18V20 caps (bit 13→14))
  Practical Use : Inject at bit 13→14 of CH18V20 / SHAMAN R16 CNF to directly link w16L[13], dE16[13..14], and rem=(dE16-dW16)[13..14] without expanding the 32-bit W16 subtractor. Clause: (de0 ∨ de1 ∨ rem1 ∨ ¬wL0 ∨ ¬xW1) — C99 0-FN guard: `if (!(de0 || de1 || rem1 || !wL0 || !xW1)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_sha256_w16_de16_b13_cancel_02_bool_core
    (wL0 : Bool) (xW1 : Bool) (rem0 : Bool) (c0 : Bool) (de0 : Bool) (rem1 : Bool) (de1 : Bool)
    (hc0 : (((true ^^ rem0) ^^ c0) == de0) = true)
    (hc1 : ((((xW1 ^^ wL0) ^^ rem1) ^^ (((true && rem0) || (true && c0)) || (rem0 && c0))) == de1) = true)
    (hf_de0 : de0 = false)
    (hf_de1 : de1 = false)
    (hf_rem1 : rem1 = false)
    (hf_wL0 : wL0 = true)
    (hf_xW1 : xW1 = true) : False := by
  subst hf_de0
  subst hf_de1
  subst hf_rem1
  subst hf_wL0
  subst hf_xW1
  cases c0 with
  | false =>
    cases rem0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases rem0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_w16_de16_b13_cancel_02
    (wL : BitVec 32) (wR : BitVec 32) (dE : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i)
    (hf_de0 : dE.getLsbD i = false)
    (hf_de1 : dE.getLsbD (i + 1) = false)
    (hf_rem1 : (dE - (wR - wL)).getLsbD (i + 1) = false)
    (hf_wL0 : wL.getLsbD i = true)
    (hf_xW1 : (wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) = true) : False := by
  exact mus_sha256_w16_de16_b13_cancel_02_bool_core (wL.getLsbD i) ((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1))) ((dE - (wR - wL)).getLsbD i) (BitVec.carry i (wR - wL) (dE - (wR - wL)) false) (dE.getLsbD i) ((dE - (wR - wL)).getLsbD (i + 1)) (dE.getLsbD (i + 1)) (w16_de16_eq0_bool wL wR dE i (Nat.lt_of_succ_lt hi) hxlo hx1) (w16_de16_eq1_bool wL wR dE i hi hxlo hx1) hf_de0 hf_de1 hf_rem1 hf_wL0 hf_xW1
#print axioms mus_sha256_w16_de16_b13_cancel_02

/-
  Theorem `mus_sha256_w16_b13_c0_parity_01` — CH18V20 dE16 - dW16 Zero-Carry-In Bit-13→14 Absorption Clause
  Group         : CH18V20 w16[13] Zero-Carry Parity (13→14)
  MUS Clause    : (de0 ∨ de1 ∨ rem1 ∨ wL0 ∨ xW1)  [len=5, orbit=1]
  MUS Minimal   : YES (drop de0 → SAT, drop de1 → SAT, drop rem1 → SAT, drop wL0 → SAT, drop xW1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/493 false negatives (488 dA11=0 cores + 5 live CH18V20 caps (c13=0 in dW16+rem=dE16))
  Practical Use : Inject at bit 13→14 of CH18V20 R16 CNF (and K31-NAF5 SHAMAN encoders where c13=0): instant unit propagation on w16L[13] from (dE16[13..14], rem[14]). Clause: (de0 ∨ de1 ∨ rem1 ∨ wL0 ∨ xW1) — C99 0-FN guard: `if (!(de0 || de1 || rem1 || wL0 || xW1)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_sha256_w16_b13_c0_parity_01_bool_core
    (wL0 : Bool) (xW1 : Bool) (de0 : Bool) (rem0 : Bool) (rem1 : Bool) (de1 : Bool)
    (hc0 : (de0 == (!rem0)) = true)
    (hc1 : ((((xW1 ^^ wL0) ^^ rem1) ^^ rem0) == de1) = true)
    (hf_de0 : de0 = false)
    (hf_de1 : de1 = false)
    (hf_rem1 : rem1 = false)
    (hf_wL0 : wL0 = false)
    (hf_xW1 : xW1 = false) : False := by
  subst hf_de0
  subst hf_de1
  subst hf_rem1
  subst hf_wL0
  subst hf_xW1
  cases rem0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc1
theorem mus_sha256_w16_b13_c0_parity_01
    (wL : BitVec 32) (wR : BitVec 32) (dE : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i)
    (hc0 : BitVec.carry i (wR - wL) (dE - (wR - wL)) false = false)
    (hf_de0 : dE.getLsbD i = false)
    (hf_de1 : dE.getLsbD (i + 1) = false)
    (hf_rem1 : (dE - (wR - wL)).getLsbD (i + 1) = false)
    (hf_wL0 : wL.getLsbD i = false)
    (hf_xW1 : (wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) = false) : False := by
  exact mus_sha256_w16_b13_c0_parity_01_bool_core (wL.getLsbD i) ((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1))) (dE.getLsbD i) ((dE - (wR - wL)).getLsbD i) ((dE - (wR - wL)).getLsbD (i + 1)) (dE.getLsbD (i + 1)) (w16_c0_eq0_bool wL wR dE i (Nat.lt_of_succ_lt hi) hxlo hx1 hc0) (w16_c0_eq1_bool wL wR dE i hi hxlo hx1 hc0) hf_de0 hf_de1 hf_rem1 hf_wL0 hf_xW1
#print axioms mus_sha256_w16_b13_c0_parity_01

/-
  Theorem `mus_sha256_w16_b13_c0_parity_02` — CH18V20 dE16 - dW16 Zero-Carry-In Bit-13→14 Absorption Clause
  Group         : CH18V20 w16[13] Zero-Carry Parity (13→14)
  MUS Clause    : (de0 ∨ de1 ∨ rem1 ∨ ¬wL0 ∨ ¬xW1)  [len=5, orbit=1]
  MUS Minimal   : YES (drop de0 → SAT, drop de1 → SAT, drop rem1 → SAT, drop ~wL0 → SAT, drop ~xW1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/493 false negatives (488 dA11=0 cores + 5 live CH18V20 caps (c13=0 in dW16+rem=dE16))
  Practical Use : Inject at bit 13→14 of CH18V20 R16 CNF (and K31-NAF5 SHAMAN encoders where c13=0): instant unit propagation on w16L[13] from (dE16[13..14], rem[14]). Clause: (de0 ∨ de1 ∨ rem1 ∨ ¬wL0 ∨ ¬xW1) — C99 0-FN guard: `if (!(de0 || de1 || rem1 || !wL0 || !xW1)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_sha256_w16_b13_c0_parity_02_bool_core
    (wL0 : Bool) (xW1 : Bool) (de0 : Bool) (rem0 : Bool) (rem1 : Bool) (de1 : Bool)
    (hc0 : (de0 == (!rem0)) = true)
    (hc1 : ((((xW1 ^^ wL0) ^^ rem1) ^^ rem0) == de1) = true)
    (hf_de0 : de0 = false)
    (hf_de1 : de1 = false)
    (hf_rem1 : rem1 = false)
    (hf_wL0 : wL0 = true)
    (hf_xW1 : xW1 = true) : False := by
  subst hf_de0
  subst hf_de1
  subst hf_rem1
  subst hf_wL0
  subst hf_xW1
  cases rem0 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc1
theorem mus_sha256_w16_b13_c0_parity_02
    (wL : BitVec 32) (wR : BitVec 32) (dE : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hxlo : ∀ j, j < i → wR.getLsbD j = wL.getLsbD j)
    (hx1 : wR.getLsbD i = !wL.getLsbD i)
    (hc0 : BitVec.carry i (wR - wL) (dE - (wR - wL)) false = false)
    (hf_de0 : dE.getLsbD i = false)
    (hf_de1 : dE.getLsbD (i + 1) = false)
    (hf_rem1 : (dE - (wR - wL)).getLsbD (i + 1) = false)
    (hf_wL0 : wL.getLsbD i = true)
    (hf_xW1 : (wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1)) = true) : False := by
  exact mus_sha256_w16_b13_c0_parity_02_bool_core (wL.getLsbD i) ((wL.getLsbD (i + 1) ^^ wR.getLsbD (i + 1))) (dE.getLsbD i) ((dE - (wR - wL)).getLsbD i) ((dE - (wR - wL)).getLsbD (i + 1)) (dE.getLsbD (i + 1)) (w16_c0_eq0_bool wL wR dE i (Nat.lt_of_succ_lt hi) hxlo hx1 hc0) (w16_c0_eq1_bool wL wR dE i hi hxlo hx1 hc0) hf_de0 hf_de1 hf_rem1 hf_wL0 hf_xW1
#print axioms mus_sha256_w16_b13_c0_parity_02

/-
  Theorem `mus_sha256_s5_r10_e00_2bit_01` — Stage-5 R10 E9L=E9R=00 Signed-Borrow Carry Lock
  Group         : Stage-5 R10 E9=00 Pure-E7 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xL1 → SAT, drop ~xR1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/3082 false negatives (585 verified 39R cores (Stage-5 R10))
  Practical Use : Inject into Stage-5 dfs_el9 R10 (and SHAMAN R10 CNF) at all E9=00 bit pairs for 1-cycle borrow pruning. Clause: (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || xL1 || !xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r10_e00_2bit_01_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = false)
    (hf_xR1 : xR1 = true) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r10_e00_2bit_01
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = false)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = false)
    (hf_xR1 : gR.getLsbD (i + 1) = true) : False := by
  exact mus_sha256_s5_r10_e00_2bit_01_bool_core (gL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (gR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_00_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0000_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r10_e00_2bit_01

/-
  Theorem `mus_sha256_s5_r10_e00_2bit_02` — Stage-5 R10 E9L=E9R=00 Signed-Borrow Carry Lock
  Group         : Stage-5 R10 E9=00 Pure-E7 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xR1 → SAT, drop ~xL1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/3082 false negatives (585 verified 39R cores (Stage-5 R10))
  Practical Use : Inject into Stage-5 dfs_el9 R10 (and SHAMAN R10 CNF) at all E9=00 bit pairs for 1-cycle borrow pruning. Clause: (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || !xL1 || xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r10_e00_2bit_02_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = true)
    (hf_xR1 : xR1 = false) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r10_e00_2bit_02
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = false)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = true)
    (hf_xR1 : gR.getLsbD (i + 1) = false) : False := by
  exact mus_sha256_s5_r10_e00_2bit_02_bool_core (gL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (gR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_00_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0000_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r10_e00_2bit_02

/-
  Theorem `mus_sha256_s5_r10_e11_2bit_01` — Stage-5 R10 E9L=E9R=11 Signed-Borrow Carry Lock
  Group         : Stage-5 R10 E9=11 Pure-E8 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xL1 → SAT, drop ~xR1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/1532 false negatives (585 verified 39R cores (Stage-5 R10))
  Practical Use : Inject into Stage-5 dfs_el9 R10 (and SHAMAN R10 CNF) at all E9=11 bit pairs for 1-cycle borrow pruning. Clause: (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || xL1 || !xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r10_e11_2bit_01_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = false)
    (hf_xR1 : xR1 = true) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r10_e11_2bit_01
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = true)
    (heR0 : eR.getLsbD i = true)
    (heL1 : eL.getLsbD (i + 1) = true)
    (heR1 : eR.getLsbD (i + 1) = true)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : fL.getLsbD (i + 1) = false)
    (hf_xR1 : fR.getLsbD (i + 1) = true) : False := by
  exact mus_sha256_s5_r10_e11_2bit_01_bool_core (fL.getLsbD i) (fR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (fL.getLsbD (i + 1)) (fR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_11_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_1111_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r10_e11_2bit_01

/-
  Theorem `mus_sha256_s5_r10_e11_2bit_02` — Stage-5 R10 E9L=E9R=11 Signed-Borrow Carry Lock
  Group         : Stage-5 R10 E9=11 Pure-E8 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xR1 → SAT, drop ~xL1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/1532 false negatives (585 verified 39R cores (Stage-5 R10))
  Practical Use : Inject into Stage-5 dfs_el9 R10 (and SHAMAN R10 CNF) at all E9=11 bit pairs for 1-cycle borrow pruning. Clause: (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || !xL1 || xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r10_e11_2bit_02_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = true)
    (hf_xR1 : xR1 = false) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r10_e11_2bit_02
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = true)
    (heR0 : eR.getLsbD i = true)
    (heL1 : eL.getLsbD (i + 1) = true)
    (heR1 : eR.getLsbD (i + 1) = true)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : fL.getLsbD (i + 1) = true)
    (hf_xR1 : fR.getLsbD (i + 1) = false) : False := by
  exact mus_sha256_s5_r10_e11_2bit_02_bool_core (fL.getLsbD i) (fR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (fL.getLsbD (i + 1)) (fR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_11_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_1111_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r10_e11_2bit_02

/-
  Theorem `mus_sha256_s5_r12_e11_00_2bit_01` — Stage-5 R12 E11L=E11R=00 Pure-E9 Signed-Borrow Carry Lock
  Group         : Stage-5 R12 E11=00 Pure-E9 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xL1 → SAT, drop ~xR1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/1443 false negatives (585 verified 39R cores (Stage-5 R12))
  Practical Use : Inject into Stage-5 dfs_el9 whenever (E11L|E11R)[b..b+1]=00 — 1-cycle C99/GPU check eliminating dead e9L/e9R borrow transitions. Clause: (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || xL1 || !xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r12_e11_00_2bit_01_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = false)
    (hf_xR1 : xR1 = true) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r12_e11_00_2bit_01
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = false)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = false)
    (hf_xR1 : gR.getLsbD (i + 1) = true) : False := by
  exact mus_sha256_s5_r12_e11_00_2bit_01_bool_core (gL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (gR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_00_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0000_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r12_e11_00_2bit_01

/-
  Theorem `mus_sha256_s5_r12_e11_00_2bit_02` — Stage-5 R12 E11L=E11R=00 Pure-E9 Signed-Borrow Carry Lock
  Group         : Stage-5 R12 E11=00 Pure-E9 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xR1 → SAT, drop ~xL1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/1443 false negatives (585 verified 39R cores (Stage-5 R12))
  Practical Use : Inject into Stage-5 dfs_el9 whenever (E11L|E11R)[b..b+1]=00 — 1-cycle C99/GPU check eliminating dead e9L/e9R borrow transitions. Clause: (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || !xL1 || xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r12_e11_00_2bit_02_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = true)
    (hf_xR1 : xR1 = false) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r12_e11_00_2bit_02
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = false)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = true)
    (hf_xR1 : gR.getLsbD (i + 1) = false) : False := by
  exact mus_sha256_s5_r12_e11_00_2bit_02_bool_core (gL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (gR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_00_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0000_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r12_e11_00_2bit_02

/-
  Theorem `mus_sha256_s5_r12_e11_01_2bit_01` — Stage-5 R12 (E11L,E11R)=(0,1) Cross-Mux Signed-Borrow Lock
  Group         : Stage-5 R12 E11L=0,E11R=1 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xL1 → SAT, drop ~xR1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/1015 false negatives (585 verified 39R cores (Stage-5 R12))
  Practical Use : Inject into Stage-5 dfs_el9_carw12 whenever (E11L,E11R)=(0,1) on (b, b+1) to abort invalid e9L cross-mux borrows before LUT_R11. Clause: (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || xL1 || !xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r12_e11_01_2bit_01_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = false)
    (hf_xR1 : xR1 = true) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r12_e11_01_2bit_01
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = true)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = true)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = false)
    (hf_xR1 : fR.getLsbD (i + 1) = true) : False := by
  exact mus_sha256_s5_r12_e11_01_2bit_01_bool_core (gL.getLsbD i) (fR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (fR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_01_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0101_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r12_e11_01_2bit_01

/-
  Theorem `mus_sha256_s5_r12_e11_01_2bit_02` — Stage-5 R12 (E11L,E11R)=(0,1) Cross-Mux Signed-Borrow Lock
  Group         : Stage-5 R12 E11L=0,E11R=1 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xR1 → SAT, drop ~xL1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/1015 false negatives (585 verified 39R cores (Stage-5 R12))
  Practical Use : Inject into Stage-5 dfs_el9_carw12 whenever (E11L,E11R)=(0,1) on (b, b+1) to abort invalid e9L cross-mux borrows before LUT_R11. Clause: (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || !xL1 || xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r12_e11_01_2bit_02_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = true)
    (hf_xR1 : xR1 = false) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r12_e11_01_2bit_02
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = true)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = true)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = true)
    (hf_xR1 : fR.getLsbD (i + 1) = false) : False := by
  exact mus_sha256_s5_r12_e11_01_2bit_02_bool_core (gL.getLsbD i) (fR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (fR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_01_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0101_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r12_e11_01_2bit_02

/-
  Theorem `mus_sha256_s5_r12_e11_10_2bit_01` — Stage-5 R12 (E11L,E11R)=(1,0) Cross-Mux Signed-Borrow Lock
  Group         : Stage-5 R12 E11L=1,E11R=0 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xL1 → SAT, drop ~xR1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/129 false negatives (585 verified 39R cores (Stage-5 R12))
  Practical Use : Inject into Stage-5 dfs_el9_carw12 whenever (E11L,E11R)=(1,0) on (b, b+1) to abort invalid e9R cross-mux borrows before LUT_R11. Clause: (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || xL1 || !xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r12_e11_10_2bit_01_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = false)
    (hf_xR1 : xR1 = true) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r12_e11_10_2bit_01
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = true)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = true)
    (heR1 : eR.getLsbD (i + 1) = false)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : fL.getLsbD (i + 1) = false)
    (hf_xR1 : gR.getLsbD (i + 1) = true) : False := by
  exact mus_sha256_s5_r12_e11_10_2bit_01_bool_core (fL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (fL.getLsbD (i + 1)) (gR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_10_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_1010_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r12_e11_10_2bit_01

/-
  Theorem `mus_sha256_s5_r12_e11_10_2bit_02` — Stage-5 R12 (E11L,E11R)=(1,0) Cross-Mux Signed-Borrow Lock
  Group         : Stage-5 R12 E11L=1,E11R=0 Borrow (b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xR1 → SAT, drop ~xL1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/129 false negatives (585 verified 39R cores (Stage-5 R12))
  Practical Use : Inject into Stage-5 dfs_el9_carw12 whenever (E11L,E11R)=(1,0) on (b, b+1) to abort invalid e9R cross-mux borrows before LUT_R11. Clause: (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || !xL1 || xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_s5_r12_e11_10_2bit_02_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = true)
    (hf_xR1 : xR1 = false) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_s5_r12_e11_10_2bit_02
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = true)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = true)
    (heR1 : eR.getLsbD (i + 1) = false)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : fL.getLsbD (i + 1) = true)
    (hf_xR1 : gR.getLsbD (i + 1) = false) : False := by
  exact mus_sha256_s5_r12_e11_10_2bit_02_bool_core (fL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (fL.getLsbD (i + 1)) (gR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_10_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_1010_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_s5_r12_e11_10_2bit_02

/-
  Theorem `mus_sha256_sfs43_s1ch_zero_e0_01` — 43R/44R SFS d(S1(E)+Ch(E,F,G))==0 Bit-0→1 Carry Lock (e=00)
  Group         : 43R/44R SFS d(S1+Ch)==0 (e=00, b=0→1)
  MUS Clause    : (gL0 ∨ gL1 ∨ gR1 ∨ sL1 ∨ sR0 ∨ ¬sR1)  [len=6, orbit=2]
  MUS Minimal   : YES (drop gL0 → SAT, drop gL1 → SAT, drop gR1 → SAT, drop sL1 → SAT, drop sR0 → SAT, drop ~sR1 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/94 false negatives (42R SFS witness + 585×6 39R sites (b=0→1, e=00))
  Practical Use : Inject at bit 0→1 in 42R/43R/44R SFS where d(S1+Ch) mod 4 = 0 and eL=eR=00 — kills asymmetric bit-0 carry runs immediately. Clause: (gL0 ∨ gL1 ∨ gR1 ∨ sL1 ∨ sR0 ∨ ¬sR1) — C99 0-FN guard: `if (!(gL0 || gL1 || gR1 || sL1 || sR0 || !sR1)) continue;` (kills 1.56% per site, orbit=2, BCP unit-props=6/6).
-/
private theorem mus_sha256_sfs43_s1ch_zero_e0_01_bool_core
    (sL0 : Bool) (sR0 : Bool) (gL0 : Bool) (gR0 : Bool) (sL1 : Bool) (sR1 : Bool) (gL1 : Bool) (gR1 : Bool)
    (hc0 : ((sL0 ^^ gL0) == (sR0 ^^ gR0)) = true)
    (hc1 : (((sL1 ^^ gL1) ^^ (sL0 && gL0)) == ((sR1 ^^ gR1) ^^ (sR0 && gR0))) = true)
    (hf_gL0 : gL0 = false)
    (hf_gL1 : gL1 = false)
    (hf_gR1 : gR1 = false)
    (hf_sL1 : sL1 = false)
    (hf_sR0 : sR0 = false)
    (hf_sR1 : sR1 = true) : False := by
  subst hf_gL0
  subst hf_gL1
  subst hf_gR1
  subst hf_sL1
  subst hf_sR0
  subst hf_sR1
  cases gR0 with
  | false =>
    cases sL0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases sL0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_sfs43_s1ch_zero_e0_01
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32)
    (heL0 : eL.getLsbD 0 = false)
    (heR0 : eR.getLsbD 0 = false)
    (heL1 : eL.getLsbD 1 = false)
    (heR1 : eR.getLsbD 1 = false)
    (h0 : (S1_32 eL + ch32 eL fL gL).getLsbD 0 = (S1_32 eR + ch32 eR fR gR).getLsbD 0)
    (h1 : (S1_32 eL + ch32 eL fL gL).getLsbD 1 = (S1_32 eR + ch32 eR fR gR).getLsbD 1)
    (hf_gL0 : gL.getLsbD 0 = false)
    (hf_gL1 : gL.getLsbD 1 = false)
    (hf_gR1 : gR.getLsbD 1 = false)
    (hf_sL1 : (S1_32 eL).getLsbD 1 = false)
    (hf_sR0 : (S1_32 eR).getLsbD 0 = false)
    (hf_sR1 : (S1_32 eR).getLsbD 1 = true) : False := by
  exact mus_sha256_sfs43_s1ch_zero_e0_01_bool_core ((S1_32 eL).getLsbD 0) ((S1_32 eR).getLsbD 0) (gL.getLsbD 0) (gR.getLsbD 0) ((S1_32 eL).getLsbD 1) ((S1_32 eR).getLsbD 1) (gL.getLsbD 1) (gR.getLsbD 1) (s1ch_e0_b0_bool eL fL gL eR fR gR heL0 heR0 h0) (s1ch_e0_b1_bool eL fL gL eR fR gR heL0 heR0 heL1 heR1 h1) hf_gL0 hf_gL1 hf_gR1 hf_sL1 hf_sR0 hf_sR1
#print axioms mus_sha256_sfs43_s1ch_zero_e0_01

/-
  Theorem `mus_sha256_sfs43_s1ch_zero_e0_02` — 43R/44R SFS d(S1(E)+Ch(E,F,G))==0 Bit-0→1 Carry Lock (e=00)
  Group         : 43R/44R SFS d(S1+Ch)==0 (e=00, b=0→1)
  MUS Clause    : (gL0 ∨ gL1 ∨ gR1 ∨ ¬sL0 ∨ sL1 ∨ ¬sR1)  [len=6, orbit=2]
  MUS Minimal   : YES (drop gL0 → SAT, drop gL1 → SAT, drop gR1 → SAT, drop sL1 → SAT, drop ~sL0 → SAT, drop ~sR1 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/94 false negatives (42R SFS witness + 585×6 39R sites (b=0→1, e=00))
  Practical Use : Inject at bit 0→1 in 42R/43R/44R SFS where d(S1+Ch) mod 4 = 0 and eL=eR=00 — kills asymmetric bit-0 carry runs immediately. Clause: (gL0 ∨ gL1 ∨ gR1 ∨ ¬sL0 ∨ sL1 ∨ ¬sR1) — C99 0-FN guard: `if (!(gL0 || gL1 || gR1 || !sL0 || sL1 || !sR1)) continue;` (kills 1.56% per site, orbit=2, BCP unit-props=6/6).
-/
private theorem mus_sha256_sfs43_s1ch_zero_e0_02_bool_core
    (sL0 : Bool) (sR0 : Bool) (gL0 : Bool) (gR0 : Bool) (sL1 : Bool) (sR1 : Bool) (gL1 : Bool) (gR1 : Bool)
    (hc0 : ((sL0 ^^ gL0) == (sR0 ^^ gR0)) = true)
    (hc1 : (((sL1 ^^ gL1) ^^ (sL0 && gL0)) == ((sR1 ^^ gR1) ^^ (sR0 && gR0))) = true)
    (hf_gL0 : gL0 = false)
    (hf_gL1 : gL1 = false)
    (hf_gR1 : gR1 = false)
    (hf_sL0 : sL0 = true)
    (hf_sL1 : sL1 = false)
    (hf_sR1 : sR1 = true) : False := by
  subst hf_gL0
  subst hf_gL1
  subst hf_gR1
  subst hf_sL0
  subst hf_sL1
  subst hf_sR1
  cases gR0 with
  | false =>
    cases sR0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases sR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_sfs43_s1ch_zero_e0_02
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32)
    (heL0 : eL.getLsbD 0 = false)
    (heR0 : eR.getLsbD 0 = false)
    (heL1 : eL.getLsbD 1 = false)
    (heR1 : eR.getLsbD 1 = false)
    (h0 : (S1_32 eL + ch32 eL fL gL).getLsbD 0 = (S1_32 eR + ch32 eR fR gR).getLsbD 0)
    (h1 : (S1_32 eL + ch32 eL fL gL).getLsbD 1 = (S1_32 eR + ch32 eR fR gR).getLsbD 1)
    (hf_gL0 : gL.getLsbD 0 = false)
    (hf_gL1 : gL.getLsbD 1 = false)
    (hf_gR1 : gR.getLsbD 1 = false)
    (hf_sL0 : (S1_32 eL).getLsbD 0 = true)
    (hf_sL1 : (S1_32 eL).getLsbD 1 = false)
    (hf_sR1 : (S1_32 eR).getLsbD 1 = true) : False := by
  exact mus_sha256_sfs43_s1ch_zero_e0_02_bool_core ((S1_32 eL).getLsbD 0) ((S1_32 eR).getLsbD 0) (gL.getLsbD 0) (gR.getLsbD 0) ((S1_32 eL).getLsbD 1) ((S1_32 eR).getLsbD 1) (gL.getLsbD 1) (gR.getLsbD 1) (s1ch_e0_b0_bool eL fL gL eR fR gR heL0 heR0 h0) (s1ch_e0_b1_bool eL fL gL eR fR gR heL0 heR0 heL1 heR1 h1) hf_gL0 hf_gL1 hf_gR1 hf_sL0 hf_sL1 hf_sR1
#print axioms mus_sha256_sfs43_s1ch_zero_e0_02

/-
  Theorem `mus_sha256_sfs43_s1ch_zero_e0_03` — 43R/44R SFS d(S1(E)+Ch(E,F,G))==0 Bit-0→1 Carry Lock (e=00)
  Group         : 43R/44R SFS d(S1+Ch)==0 (e=00, b=0→1)
  MUS Clause    : (gL0 ∨ gL1 ∨ gR1 ∨ ¬sL0 ∨ ¬sL1 ∨ sR1)  [len=6, orbit=2]
  MUS Minimal   : YES (drop gL0 → SAT, drop gL1 → SAT, drop gR1 → SAT, drop sR1 → SAT, drop ~sL0 → SAT, drop ~sL1 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/94 false negatives (42R SFS witness + 585×6 39R sites (b=0→1, e=00))
  Practical Use : Inject at bit 0→1 in 42R/43R/44R SFS where d(S1+Ch) mod 4 = 0 and eL=eR=00 — kills asymmetric bit-0 carry runs immediately. Clause: (gL0 ∨ gL1 ∨ gR1 ∨ ¬sL0 ∨ ¬sL1 ∨ sR1) — C99 0-FN guard: `if (!(gL0 || gL1 || gR1 || !sL0 || !sL1 || sR1)) continue;` (kills 1.56% per site, orbit=2, BCP unit-props=6/6).
-/
private theorem mus_sha256_sfs43_s1ch_zero_e0_03_bool_core
    (sL0 : Bool) (sR0 : Bool) (gL0 : Bool) (gR0 : Bool) (sL1 : Bool) (sR1 : Bool) (gL1 : Bool) (gR1 : Bool)
    (hc0 : ((sL0 ^^ gL0) == (sR0 ^^ gR0)) = true)
    (hc1 : (((sL1 ^^ gL1) ^^ (sL0 && gL0)) == ((sR1 ^^ gR1) ^^ (sR0 && gR0))) = true)
    (hf_gL0 : gL0 = false)
    (hf_gL1 : gL1 = false)
    (hf_gR1 : gR1 = false)
    (hf_sL0 : sL0 = true)
    (hf_sL1 : sL1 = true)
    (hf_sR1 : sR1 = false) : False := by
  subst hf_gL0
  subst hf_gL1
  subst hf_gR1
  subst hf_sL0
  subst hf_sL1
  subst hf_sR1
  cases gR0 with
  | false =>
    cases sR0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases sR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_sfs43_s1ch_zero_e0_03
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32)
    (heL0 : eL.getLsbD 0 = false)
    (heR0 : eR.getLsbD 0 = false)
    (heL1 : eL.getLsbD 1 = false)
    (heR1 : eR.getLsbD 1 = false)
    (h0 : (S1_32 eL + ch32 eL fL gL).getLsbD 0 = (S1_32 eR + ch32 eR fR gR).getLsbD 0)
    (h1 : (S1_32 eL + ch32 eL fL gL).getLsbD 1 = (S1_32 eR + ch32 eR fR gR).getLsbD 1)
    (hf_gL0 : gL.getLsbD 0 = false)
    (hf_gL1 : gL.getLsbD 1 = false)
    (hf_gR1 : gR.getLsbD 1 = false)
    (hf_sL0 : (S1_32 eL).getLsbD 0 = true)
    (hf_sL1 : (S1_32 eL).getLsbD 1 = true)
    (hf_sR1 : (S1_32 eR).getLsbD 1 = false) : False := by
  exact mus_sha256_sfs43_s1ch_zero_e0_03_bool_core ((S1_32 eL).getLsbD 0) ((S1_32 eR).getLsbD 0) (gL.getLsbD 0) (gR.getLsbD 0) ((S1_32 eL).getLsbD 1) ((S1_32 eR).getLsbD 1) (gL.getLsbD 1) (gR.getLsbD 1) (s1ch_e0_b0_bool eL fL gL eR fR gR heL0 heR0 h0) (s1ch_e0_b1_bool eL fL gL eR fR gR heL0 heR0 heL1 heR1 h1) hf_gL0 hf_gL1 hf_gR1 hf_sL0 hf_sL1 hf_sR1
#print axioms mus_sha256_sfs43_s1ch_zero_e0_03

/-
  Theorem `mus_sha256_sfs43_ch_zero_rhs_bit_01` — 43R/44R SFS Ori-E Zero-RHS Ch(e,f1,g1)-Ch(e,f2,g2)=0 Bit Lock
  Group         : 43R/44R SFS Ori-E Zero-RHS Ch Lock
  MUS Clause    : (e ∨ g1 ∨ ¬g2)  [len=3, orbit=32]
  MUS Minimal   : YES (drop e → SAT, drop g1 → SAT, drop ~g2 → SAT)
  BCP Power     : 2/3 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 12.50% of naive local assignments per site
  0-FN Check    : 0/16 false negatives (exhaustive valid (e,f1,g1,f2,g2) tuples for Ch(e,f1,g1)-Ch(e,f2,g2)=0)
  Practical Use : Inject at all 32 bit positions of 43R/44R SFS zero-RHS Ch clauses (or C99 inner loops) to force e[i] in 1 BCP step and kill (df[i]&dg[i])=1 dead prefixes. Clause: (e ∨ g1 ∨ ¬g2) — C99 0-FN guard: `if (!(e || g1 || !g2)) continue;` (kills 12.50% per site, orbit=32, BCP unit-props=2/3).
-/
private theorem mus_sha256_sfs43_ch_zero_rhs_bit_01_bool_core
    (e : Bool) (f1 : Bool) (g1 : Bool) (f2 : Bool) (g2 : Bool)
    (hc0 : (((e && f1) ^^ ((!e) && g1)) == ((e && f2) ^^ ((!e) && g2))) = true)
    (hf_e : e = false)
    (hf_g1 : g1 = false)
    (hf_g2 : g2 = true) : False := by
  subst hf_e
  subst hf_g1
  subst hf_g2
  cases f1 with
  | false =>
    cases f2 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
  | true =>
    cases f2 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha256_sfs43_ch_zero_rhs_bit_01
    (e : BitVec 32) (f1 : BitVec 32) (g1 : BitVec 32) (f2 : BitVec 32) (g2 : BitVec 32) (i : Nat)
    (hi : i < 32)
    (hzero : ch32 e f1 g1 - ch32 e f2 g2 = 0)
    (hf_e : e.getLsbD i = false)
    (hf_g1 : g1.getLsbD i = false)
    (hf_g2 : g2.getLsbD i = true) : False := by
  exact mus_sha256_sfs43_ch_zero_rhs_bit_01_bool_core (e.getLsbD i) (f1.getLsbD i) (g1.getLsbD i) (f2.getLsbD i) (g2.getLsbD i) (ch_zero_rhs_bit_bool e f1 g1 f2 g2 i hi hzero) hf_e hf_g1 hf_g2
#print axioms mus_sha256_sfs43_ch_zero_rhs_bit_01

/-
  Theorem `mus_sha256_sfs43_ch_rand_e00_2bit_01` — 43R/44R SFS Ori-E Ch(e,f1,g1)-Ch(e,f2,g2)=Δ Carry Lock (e=00)
  Group         : 43R/44R SFS Ori-E Rand-RHS (e=00, b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xL1 → SAT, drop ~xR1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/215 false negatives (8/8 43R rot25p_e1f7 cores + 42R SFS witness (Ori-E))
  Practical Use : Inject into 43R/44R SFS L1/L2/L3 de-bursting filters wherever e[b..b+1]=00 to prune dead g1/g2 borrow runs in 1 cycle. Clause: (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || xL1 || !xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_sfs43_ch_rand_e00_2bit_01_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = false)
    (hf_xR1 : xR1 = true) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_sfs43_ch_rand_e00_2bit_01
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = false)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = false)
    (hf_xR1 : gR.getLsbD (i + 1) = true) : False := by
  exact mus_sha256_sfs43_ch_rand_e00_2bit_01_bool_core (gL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (gR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_00_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0000_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_sfs43_ch_rand_e00_2bit_01

/-
  Theorem `mus_sha256_sfs43_ch_rand_e00_2bit_02` — 43R/44R SFS Ori-E Ch(e,f1,g1)-Ch(e,f2,g2)=Δ Carry Lock (e=00)
  Group         : 43R/44R SFS Ori-E Rand-RHS (e=00, b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xR1 → SAT, drop ~xL1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/215 false negatives (8/8 43R rot25p_e1f7 cores + 42R SFS witness (Ori-E))
  Practical Use : Inject into 43R/44R SFS L1/L2/L3 de-bursting filters wherever e[b..b+1]=00 to prune dead g1/g2 borrow runs in 1 cycle. Clause: (cn0 ∨ r0 ∨ r1 ∨ ¬xL1 ∨ xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || !xL1 || xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_sfs43_ch_rand_e00_2bit_02_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = true)
    (hf_xR1 : xR1 = false) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_sfs43_ch_rand_e00_2bit_02
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = false)
    (heR1 : eR.getLsbD (i + 1) = false)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : gL.getLsbD (i + 1) = true)
    (hf_xR1 : gR.getLsbD (i + 1) = false) : False := by
  exact mus_sha256_sfs43_ch_rand_e00_2bit_02_bool_core (gL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (gL.getLsbD (i + 1)) (gR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_00_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0000_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_sfs43_ch_rand_e00_2bit_02

/-
  Theorem `mus_sha256_sfs43_ch_rand_e01_2bit_01` — 43R/44R SFS Ori-E Ch(e,f1,g1)-Ch(e,f2,g2)=Δ Carry Lock (e=01)
  Group         : 43R/44R SFS Ori-E Rand-RHS (e=01, b→b+1)
  MUS Clause    : (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1)  [len=5, orbit=31]
  MUS Minimal   : YES (drop cn0 → SAT, drop r0 → SAT, drop r1 → SAT, drop xL1 → SAT, drop ~xR1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/128 false negatives (8/8 43R rot25p_e1f7 cores + 42R SFS witness (Ori-E))
  Practical Use : Inject into 43R/44R SFS L1/L2/L3 de-bursting filters at every e[b..b+1]=01 transition to abort cross-mux borrow contradictions. Clause: (cn0 ∨ r0 ∨ r1 ∨ xL1 ∨ ¬xR1) — C99 0-FN guard: `if (!(cn0 || r0 || r1 || xL1 || !xR1)) continue;` (kills 3.12% per site, orbit=31, BCP unit-props=5/5).
-/
private theorem mus_sha256_sfs43_ch_rand_e01_2bit_01_bool_core
    (xL0 : Bool) (xR0 : Bool) (r0 : Bool) (cn0 : Bool) (xL1 : Bool) (xR1 : Bool) (r1 : Bool)
    (hc0 : (((xR0 ^^ xL0) ^^ r0) == cn0) = true)
    (hc1 : (((xR1 ^^ xL1) ^^ r1) == ((cn0 && ((((!xR0) && xL0) || ((!xR0) && r0)) || (xL0 && r0))) || (((!xR0) && xL0) && r0))) = true)
    (hf_cn0 : cn0 = false)
    (hf_r0 : r0 = false)
    (hf_r1 : r1 = false)
    (hf_xL1 : xL1 = false)
    (hf_xR1 : xR1 = true) : False := by
  subst hf_cn0
  subst hf_r0
  subst hf_r1
  subst hf_xL1
  subst hf_xR1
  cases xL0 with
  | false =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases xR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_sha256_sfs43_ch_rand_e01_2bit_01
    (eL : BitVec 32) (fL : BitVec 32) (gL : BitVec 32) (eR : BitVec 32) (fR : BitVec 32) (gR : BitVec 32) (rhs : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (heL0 : eL.getLsbD i = false)
    (heR0 : eR.getLsbD i = false)
    (heL1 : eL.getLsbD (i + 1) = true)
    (heR1 : eR.getLsbD (i + 1) = true)
    (hdch : ch32 eR fR gR - ch32 eL fL gL = rhs)
    (hf_cn0 : chDiffNegCarry i eR fR gR eL fL gL rhs = false)
    (hf_r0 : rhs.getLsbD i = false)
    (hf_r1 : rhs.getLsbD (i + 1) = false)
    (hf_xL1 : fL.getLsbD (i + 1) = false)
    (hf_xR1 : fR.getLsbD (i + 1) = true) : False := by
  exact mus_sha256_sfs43_ch_rand_e01_2bit_01_bool_core (gL.getLsbD i) (gR.getLsbD i) (rhs.getLsbD i) (chDiffNegCarry i eR fR gR eL fL gL rhs) (fL.getLsbD (i + 1)) (fR.getLsbD (i + 1)) (rhs.getLsbD (i + 1)) (chdiff_eq0_00_bool eL fL gL eR fR gR rhs i (Nat.lt_of_succ_lt hi) heL0 heR0 hdch) (chdiff_eq1_0011_bool eL fL gL eR fR gR rhs i hi heL0 heR0 heL1 heR1 hdch) hf_cn0 hf_r0 hf_r1 hf_xL1 hf_xR1
#print axioms mus_sha256_sfs43_ch_rand_e01_2bit_01

end AutoMinedSha256Ch18V20Sfs43
