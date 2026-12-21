/-
  AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean
  Synthesized by unsat_to_lean4_factory_v2.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory v2)

  Frontiers:
    - 2A: SHA-3-256 r=6 `polar0` quadratic linearization, non-affine `dx=0x10`, adjacent parity,
          `dx ∈ {0x03, 0x05, 0x07, 0x0f}` row-packing, and `chi5Inv` inverse DDT=0 (backward R4→R2!)
    - 2B: BLAKE3 r=3 `G`-rotation seams (`rotr16`, `rotr12`, `rotr8`, `rotr7`), `R0_Col G2/G3`
          zero-diff MSB31 lock, and `R0_Col → R0_Diag D6` shared-`a1` carry lock
  Toolchain: leap lean AutoMinedSha3Polar0AndBlake3R1UnsatObstructions.lean
  Standards: 0 imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 ofReduceBool,
             0 custom axioms, explicit #print axioms on every headline theorem, zero heavy omega.

  Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Lamb (@lamb356)
    - CyberAxe (@Jbenisek)
    - Devon Jonte (devonjonte/hash-collision-frontier)
    - Omer Goldzweig (@omergoldz)
    - Zz-Crypt (SHA-3-256 r=6, PR #1963)
-/

namespace AutoMinedSha3Polar0Blake3R1

/-! ## 1. Pure-Kernel SHA-3 chi_5 / chi_5⁻¹ & BLAKE3 G-Function Primitives (0 imports) -/

def rotr5 (x : BitVec 5) (n : Nat) : BitVec 5 :=
  (x >>> n) ||| (x <<< (5 - n))

def chi5 (a : BitVec 5) : BitVec 5 :=
  a ^^^ ((~~~(rotr5 a 1)) &&& (rotr5 a 2))

def chi5Inv (y : BitVec 5) : BitVec 5 :=
  y ^^^ ((~~~(rotr5 y 1)) &&& (rotr5 y 2 ^^^ ((~~~(rotr5 y 3)) &&& rotr5 y 4)))

theorem chi5Inv_left : ∀ x : BitVec 5, chi5Inv (chi5 x) = x := by decide
theorem chi5Inv_right : ∀ y : BitVec 5, chi5 (chi5Inv y) = y := by decide
#print axioms chi5Inv_left
#print axioms chi5Inv_right

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def b3_a1 (a b mx : BitVec 32) : BitVec 32 := a + b + mx
def b3_d1 (a b d mx : BitVec 32) : BitVec 32 := rotr32 (d ^^^ b3_a1 a b mx) 16
def b3_c1 (a b c d mx : BitVec 32) : BitVec 32 := c + b3_d1 a b d mx
def b3_b1 (a b c d mx : BitVec 32) : BitVec 32 := rotr32 (b ^^^ b3_c1 a b c d mx) 12
def b3_a2 (a b c d mx my : BitVec 32) : BitVec 32 := b3_a1 a b mx + b3_b1 a b c d mx + my
def b3_d2 (a b c d mx my : BitVec 32) : BitVec 32 := rotr32 (b3_d1 a b d mx ^^^ b3_a2 a b c d mx my) 8
def b3_c2 (a b c d mx my : BitVec 32) : BitVec 32 := b3_c1 a b c d mx + b3_d2 a b c d mx my
def b3_b2 (a b c d mx my : BitVec 32) : BitVec 32 := rotr32 (b3_b1 a b c d mx ^^^ b3_c2 a b c d mx my) 7

private theorem bool_beq_of_eq {a b : Bool} (h : a = b) : (a == b) = true := by
  subst h; cases a <;> rfl

private theorem atLeastTwo_eq_or (a b c : Bool) :
    a.atLeastTwo b c = (((a && b) || (a && c)) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_assoc_bool (a b c : Bool) : (a ^^ (b ^^ c)) = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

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

private theorem rotr32_getLsbD (x : BitVec 32) (n i : Nat) (hn : n < 32) (hi : i < 32) :
    (rotr32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  unfold rotr32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i + n < 32
  · have hlt : i < 32 - n := by omega
    rw [Nat.mod_eq_of_lt h]
    simp only [hi, hlt, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, Nat.add_comm n i]
  · have hge : ¬(i < 32 - n) := by omega
    have hge2 : 32 ≤ n + i := by omega
    have hmod : (i + n) % 32 = i - (32 - n) := by omega
    simp [hi, hge, hmod, BitVec.getLsbD_of_ge _ _ hge2]

private theorem rotr5_getLsbD (a : BitVec 5) (n i : Nat) (hn : n < 5) (hi : i < 5) :
    (rotr5 a n).getLsbD i = a.getLsbD ((i + n) % 5) := by
  unfold rotr5
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have hm : (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) := by
    match i, hi with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hnm : (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) := by
    match n, hn with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
  rcases hnm with rfl | rfl | rfl | rfl | rfl <;>
  simp [BitVec.getLsbD_of_ge]

private theorem chi5_getLsbD (a : BitVec 5) (i : Nat) (hi : i < 5) :
    (chi5 a).getLsbD i = (a.getLsbD i ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) := by
  unfold chi5
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      rotr5_getLsbD a 1 i (by decide) hi, rotr5_getLsbD a 2 i (by decide) hi]
  rw [decide_eq_true hi, Bool.true_and]

private theorem chi5Inv_getLsbD (y : BitVec 5) (i : Nat) (hi : i < 5) :
    (chi5Inv y).getLsbD i =
      (y.getLsbD i ^^ ((!y.getLsbD ((i + 1) % 5)) &&
        (y.getLsbD ((i + 2) % 5) ^^ ((!y.getLsbD ((i + 3) % 5)) && y.getLsbD ((i + 4) % 5))))) := by
  unfold chi5Inv
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  rw [rotr5_getLsbD y 1 i (by decide) hi, rotr5_getLsbD y 2 i (by decide) hi,
      rotr5_getLsbD y 3 i (by decide) hi, rotr5_getLsbD y 4 i (by decide) hi]

private theorem chi5_diff_bit_bool (a dx dy : BitVec 5) (i : Nat) (hi : i < 5)
    (hdy : dy = chi5 a ^^^ chi5 (a ^^^ dx)) :
    (dy.getLsbD i ==
     ((a.getLsbD i ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) ^^
      ((a.getLsbD i ^^ dx.getLsbD i) ^^
       ((!(a.getLsbD ((i + 1) % 5) ^^ dx.getLsbD ((i + 1) % 5))) &&
        (a.getLsbD ((i + 2) % 5) ^^ dx.getLsbD ((i + 2) % 5)))))) = true := by
  subst hdy
  rw [BitVec.getLsbD_xor, chi5_getLsbD a i hi, chi5_getLsbD (a ^^^ dx) i hi,
      BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  exact bool_beq_of_eq rfl

private theorem chi5_dx_const_bit_bool (a dx : BitVec 5) (i : Nat) (hi : i < 5) :
    ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD i ==
     ((a.getLsbD i ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) ^^
      ((if dx.getLsbD i then !a.getLsbD i else a.getLsbD i) ^^
       ((!(if dx.getLsbD ((i + 1) % 5) then !a.getLsbD ((i + 1) % 5) else a.getLsbD ((i + 1) % 5))) &&
        (if dx.getLsbD ((i + 2) % 5) then !a.getLsbD ((i + 2) % 5) else a.getLsbD ((i + 2) % 5)))))) = true := by
  have h := chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) i hi rfl
  have hx : ∀ b c : Bool, (b ^^ c) = (if c then !b else b) := by intro b c; cases b <;> cases c <;> rfl
  rw [hx (a.getLsbD i) (dx.getLsbD i),
      hx (a.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 1) % 5)),
      hx (a.getLsbD ((i + 2) % 5)) (dx.getLsbD ((i + 2) % 5))] at h
  exact h

private theorem chi5_diff_mod5_bool (a dx : BitVec 5) (i : Nat) :
    ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) ==
     ((a.getLsbD (i % 5) ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) ^^
      ((a.getLsbD (i % 5) ^^ dx.getLsbD (i % 5)) ^^
       ((!(a.getLsbD ((i + 1) % 5) ^^ dx.getLsbD ((i + 1) % 5))) &&
        (a.getLsbD ((i + 2) % 5) ^^ dx.getLsbD ((i + 2) % 5)))))) = true := by
  have hm : i % 5 < 5 := Nat.mod_lt i (by decide)
  have h := chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) (i % 5) hm rfl
  have hm1 : (i % 5 + 1) % 5 = (i + 1) % 5 := by rw [Nat.mod_add_mod]
  have hm2 : (i % 5 + 2) % 5 = (i + 2) % 5 := by rw [Nat.mod_add_mod]
  rw [hm1, hm2] at h; exact h

private theorem chi5_diff_mod5_succ_bool (a dx : BitVec 5) (i : Nat) :
    ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5) ==
     ((a.getLsbD ((i + 1) % 5) ^^ ((!a.getLsbD ((i + 2) % 5)) && a.getLsbD ((i + 3) % 5))) ^^
      ((a.getLsbD ((i + 1) % 5) ^^ dx.getLsbD ((i + 1) % 5)) ^^
       ((!(a.getLsbD ((i + 2) % 5) ^^ dx.getLsbD ((i + 2) % 5))) &&
        (a.getLsbD ((i + 3) % 5) ^^ dx.getLsbD ((i + 3) % 5)))))) = true := by
  have h := chi5_diff_mod5_bool a dx (i + 1)
  have ha2 : (i + 1 + 1) % 5 = (i + 2) % 5 := by congr 1
  have ha3 : (i + 1 + 2) % 5 = (i + 3) % 5 := by congr 1
  rw [ha2, ha3] at h; exact h

private theorem chi5Inv_diff_bit_bool (y dy dx : BitVec 5) (i : Nat) (hi : i < 5)
    (hdx : chi5Inv y ^^^ chi5Inv (y ^^^ dy) = dx) :
    (dx.getLsbD i ==
     ((y.getLsbD i ^^ ((!y.getLsbD ((i + 1) % 5)) &&
        (y.getLsbD ((i + 2) % 5) ^^ ((!y.getLsbD ((i + 3) % 5)) && y.getLsbD ((i + 4) % 5))))) ^^
      ((y.getLsbD i ^^ dy.getLsbD i) ^^ ((!(y.getLsbD ((i + 1) % 5) ^^ dy.getLsbD ((i + 1) % 5))) &&
        ((y.getLsbD ((i + 2) % 5) ^^ dy.getLsbD ((i + 2) % 5)) ^^
         ((!(y.getLsbD ((i + 3) % 5) ^^ dy.getLsbD ((i + 3) % 5))) &&
          (y.getLsbD ((i + 4) % 5) ^^ dy.getLsbD ((i + 4) % 5)))))))) = true := by
  subst hdx
  rw [BitVec.getLsbD_xor, chi5Inv_getLsbD y i hi, chi5Inv_getLsbD (y ^^^ dy) i hi]
  simp only [BitVec.getLsbD_xor]
  exact bool_beq_of_eq rfl

private theorem b3_add3_b0 (u v m : BitVec 32) :
    (u + v + m).getLsbD 0 = (u.getLsbD 0 ^^ v.getLsbD 0 ^^ m.getLsbD 0) := by
  rw [add_b0_getLsbD, add_b0_getLsbD]

private theorem b3_rot16_seam_cf_bool (a b c d mx : BitVec 32)
    (hc15 : c.getLsbD 15 = false)
    (hk15 : BitVec.carry 15 c (b3_d1 a b d mx) false = false) :
    ((b3_c1 a b c d mx).getLsbD 16 ==
     ((((c.getLsbD 16 ^^ d.getLsbD 0) ^^ a.getLsbD 0) ^^ b.getLsbD 0) ^^ mx.getLsbD 0)) = true := by
  unfold b3_c1
  rw [add_getLsbD_flat _ _ 16 (by decide), carry_succ_flat, hc15, hk15]
  simp only [Bool.false_and, Bool.and_false, Bool.or_false, Bool.xor_false]
  unfold b3_d1 b3_a1
  rw [rotr32_getLsbD _ 16 16 (by decide) (by decide), show (16 + 16) % 32 = 0 from rfl,
      BitVec.getLsbD_xor, b3_add3_b0]
  cases c.getLsbD 16 <;> cases d.getLsbD 0 <;> cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> cases mx.getLsbD 0 <;> rfl

private theorem b3_rot12_seam_cf_bool (a b c d mx my : BitVec 32)
    (hmy20 : my.getLsbD 20 = false)
    (hk20 : (BitVec.carry 20 (b3_a1 a b mx) (b3_b1 a b c d mx) false ^^
             BitVec.carry 20 (b3_a1 a b mx + b3_b1 a b c d mx) my false) = false) :
    ((b3_a2 a b c d mx my).getLsbD 20 ==
     ((((b3_a1 a b mx).getLsbD 20 ^^ b.getLsbD 0) ^^ c.getLsbD 0) ^^ (b3_d1 a b d mx).getLsbD 0)) = true := by
  unfold b3_a2
  rw [add_getLsbD_flat _ _ 20 (by decide), add_getLsbD_flat _ _ 20 (by decide), hmy20]
  have hb20 : (b3_b1 a b c d mx).getLsbD 20 = (b.getLsbD 0 ^^ (c.getLsbD 0 ^^ (b3_d1 a b d mx).getLsbD 0)) := by
    unfold b3_b1 b3_c1
    rw [rotr32_getLsbD _ 12 20 (by decide) (by decide), show (20 + 12) % 32 = 0 from rfl,
        BitVec.getLsbD_xor, add_b0_getLsbD]
  rw [hb20]
  cases (b3_a1 a b mx).getLsbD 20 <;> cases b.getLsbD 0 <;> cases c.getLsbD 0 <;>
  cases (b3_d1 a b d mx).getLsbD 0 <;>
  cases h1 : BitVec.carry 20 (b3_a1 a b mx) (b3_b1 a b c d mx) false <;>
  cases h2 : BitVec.carry 20 (b3_a1 a b mx + b3_b1 a b c d mx) my false <;>
  rw [h1, h2] at hk20 <;> first | rfl | cases hk20

private theorem b3_rot8_seam_cf_bool (a b c d mx my : BitVec 32)
    (hc23 : (b3_c1 a b c d mx).getLsbD 23 = false)
    (hk23 : BitVec.carry 23 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false) :
    ((b3_c2 a b c d mx my).getLsbD 24 ==
     (((((b3_c1 a b c d mx).getLsbD 24 ^^ (b3_d1 a b d mx).getLsbD 0) ^^ (b3_a1 a b mx).getLsbD 0) ^^
       (b3_b1 a b c d mx).getLsbD 0) ^^ my.getLsbD 0)) = true := by
  unfold b3_c2
  rw [add_getLsbD_flat _ _ 24 (by decide), carry_succ_flat, hc23, hk23]
  simp only [Bool.false_and, Bool.and_false, Bool.or_false, Bool.xor_false]
  unfold b3_d2 b3_a2
  rw [rotr32_getLsbD _ 8 24 (by decide) (by decide), show (24 + 8) % 32 = 0 from rfl,
      BitVec.getLsbD_xor, b3_add3_b0]
  cases (b3_c1 a b c d mx).getLsbD 24 <;> cases (b3_d1 a b d mx).getLsbD 0 <;>
  cases (b3_a1 a b mx).getLsbD 0 <;> cases (b3_b1 a b c d mx).getLsbD 0 <;> cases my.getLsbD 0 <;> rfl

private theorem b3_rot7_seam_k0_bool (a b c d mx my : BitVec 32)
    (hk30 : BitVec.carry 30 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false) :
    ((b3_b2 a b c d mx my).getLsbD 24 ==
     ((((b3_b1 a b c d mx).getLsbD 31 ^^ (b3_c1 a b c d mx).getLsbD 31) ^^ (b3_d2 a b c d mx my).getLsbD 31) ^^
      ((b3_c1 a b c d mx).getLsbD 30 && (b3_d2 a b c d mx my).getLsbD 30))) = true := by
  unfold b3_b2 b3_c2
  rw [rotr32_getLsbD _ 7 24 (by decide) (by decide), show (24 + 7) % 32 = 31 from rfl,
      BitVec.getLsbD_xor, add_getLsbD_flat _ _ 31 (by decide), carry_succ_flat, hk30]
  simp only [Bool.and_false, Bool.or_false]
  cases (b3_b1 a b c d mx).getLsbD 31 <;> cases (b3_c1 a b c d mx).getLsbD 31 <;>
  cases (b3_d2 a b c d mx my).getLsbD 31 <;> cases ((b3_c1 a b c d mx).getLsbD 30 && (b3_d2 a b c d mx my).getLsbD 30) <;> rfl

private theorem b3_r0c2c3_msb31_c0k1_bool (a b c d mx : BitVec 32)
    (hc30 : c.getLsbD 30 = false)
    (hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = true) :
    ((b3_c1 a b c d mx).getLsbD 31 ==
     ((((c.getLsbD 31 ^^ d.getLsbD 15) ^^ (b3_a1 a b mx).getLsbD 15) ^^ d.getLsbD 14) ^^ (b3_a1 a b mx).getLsbD 14)) = true := by
  unfold b3_c1
  rw [add_getLsbD_flat _ _ 31 (by decide), carry_succ_flat, hc30, hk30]
  simp only [Bool.false_and, Bool.and_true, Bool.false_or]
  unfold b3_d1
  rw [rotr32_getLsbD _ 16 31 (by decide) (by decide), rotr32_getLsbD _ 16 30 (by decide) (by decide),
      show (31 + 16) % 32 = 15 from rfl, show (30 + 16) % 32 = 14 from rfl,
      BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  cases c.getLsbD 31 <;> cases d.getLsbD 15 <;> cases (b3_a1 a b mx).getLsbD 15 <;>
  cases d.getLsbD 14 <;> cases (b3_a1 a b mx).getLsbD 14 <;> rfl

private theorem b3_r0c2c3_msb31_c0k0_bool (a b c d mx : BitVec 32)
    (hc30 : c.getLsbD 30 = false)
    (hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = false) :
    ((b3_c1 a b c d mx).getLsbD 31 ==
     ((c.getLsbD 31 ^^ d.getLsbD 15) ^^ (b3_a1 a b mx).getLsbD 15)) = true := by
  unfold b3_c1
  rw [add_getLsbD_flat _ _ 31 (by decide), carry_succ_flat, hc30, hk30]
  simp only [Bool.false_and, Bool.and_false, Bool.or_false, Bool.xor_false]
  unfold b3_d1
  rw [rotr32_getLsbD _ 16 31 (by decide) (by decide), show (31 + 16) % 32 = 15 from rfl, BitVec.getLsbD_xor]
  cases c.getLsbD 31 <;> cases d.getLsbD 15 <;> cases (b3_a1 a b mx).getLsbD 15 <;> rfl

private theorem b3_shared_u_eq0_bool (u tL tR : BitVec 32) (i : Nat) (hi : i < 32)
    (h0 : (u + tL).getLsbD i = (u + tR).getLsbD i) :
    (((u.getLsbD i ^^ tL.getLsbD i) ^^ BitVec.carry i u tL false) ==
     ((u.getLsbD i ^^ tR.getLsbD i) ^^ BitVec.carry i u tR false)) = true := by
  rw [add_getLsbD_flat u tL i hi, add_getLsbD_flat u tR i hi] at h0
  exact bool_beq_of_eq h0

private theorem b3_shared_u_eq1_bool (u tL tR : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (h1 : (u + tL).getLsbD (i + 1) = (u + tR).getLsbD (i + 1)) :
    (((u.getLsbD (i + 1) ^^ tL.getLsbD (i + 1)) ^^
       (((u.getLsbD i && tL.getLsbD i) || (u.getLsbD i && BitVec.carry i u tL false)) ||
        (tL.getLsbD i && BitVec.carry i u tL false))) ==
     ((u.getLsbD (i + 1) ^^ tR.getLsbD (i + 1)) ^^
       (((u.getLsbD i && tR.getLsbD i) || (u.getLsbD i && BitVec.carry i u tR false)) ||
        (tR.getLsbD i && BitVec.carry i u tR false)))) = true := by
  rw [add_getLsbD_flat u tL (i + 1) hi, add_getLsbD_flat u tR (i + 1) hi,
      carry_succ_flat u tL i, carry_succ_flat u tR i] at h1
  exact bool_beq_of_eq h1

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems -/

/-
  Theorem `mus_sha3_polar0_quad_lin_b0_01` — SHA-3 polar0 Active-Bit Quadratic Term (¬a1 ∧ a2) Linearization
  Group         : SHA-3 r=6 polar0 Quadratic Linearization
  MUS Clause    : (dx0 ∨ ¬dx1 ∨ dy0 ∨ ¬q0)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx0 → SAT, drop dy0 → SAT, drop ~dx1 → SAT, drop ~q0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32×32=1024 (a, dx) chi_5 polar0 pairs)
  Practical Use : Inject at all 5 cyclic shifts × 320 rows in SHA-3 r=6 joint R0+R1+polar0 SAT/GF(2) models to replace quadratic q0 gates with 1-step linear unit propagation. Clause: (dx0 ∨ ¬dx1 ∨ dy0 ∨ ¬q0) — C99 0-FN guard: `if (!(dx0 || !dx1 || dy0 || !q0)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_polar0_quad_lin_b0_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dy0 : Bool) (q0 : Bool)
    (hc0 : (q0 == ((!a1) && a2)) = true)
    (hc1 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hf_dx0 : dx0 = false)
    (hf_dx1 : dx1 = true)
    (hf_dy0 : dy0 = false)
    (hf_q0 : q0 = true) : False := by
  subst hf_dx0
  subst hf_dx1
  subst hf_dy0
  subst hf_q0
  cases a1 with
  | false =>
    cases a2 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      cases a0 with
      | false =>
        cases dx2 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
      | true =>
        cases dx2 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
  | true =>
    cases a0 with
    | false =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
theorem mus_sha3_polar0_quad_lin_b0_01
    (a : BitVec 5) (dx : BitVec 5) (i : Nat)
    (hf_dx0 : dx.getLsbD (i % 5) = false)
    (hf_dx1 : dx.getLsbD ((i + 1) % 5) = true)
    (hf_dy0 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) = false)
    (hf_q0 : ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5)) = true) : False := by
  exact mus_sha3_polar0_quad_lin_b0_01_bool_core (a.getLsbD (i % 5)) (a.getLsbD ((i + 1) % 5)) (a.getLsbD ((i + 2) % 5)) (dx.getLsbD (i % 5)) (dx.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 2) % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)) (((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) (bool_beq_of_eq rfl) (chi5_diff_mod5_bool a dx i) hf_dx0 hf_dx1 hf_dy0 hf_q0
#print axioms mus_sha3_polar0_quad_lin_b0_01

/-
  Theorem `mus_sha3_polar0_quad_lin_b0_02` — SHA-3 polar0 Active-Bit Quadratic Term (¬a1 ∧ a2) Linearization
  Group         : SHA-3 r=6 polar0 Quadratic Linearization
  MUS Clause    : (dx0 ∨ ¬dx2 ∨ dy0 ∨ ¬q0)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx0 → SAT, drop dy0 → SAT, drop ~dx2 → SAT, drop ~q0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32×32=1024 (a, dx) chi_5 polar0 pairs)
  Practical Use : Inject at all 5 cyclic shifts × 320 rows in SHA-3 r=6 joint R0+R1+polar0 SAT/GF(2) models to replace quadratic q0 gates with 1-step linear unit propagation. Clause: (dx0 ∨ ¬dx2 ∨ dy0 ∨ ¬q0) — C99 0-FN guard: `if (!(dx0 || !dx2 || dy0 || !q0)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_polar0_quad_lin_b0_02_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dy0 : Bool) (q0 : Bool)
    (hc0 : (q0 == ((!a1) && a2)) = true)
    (hc1 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hf_dx0 : dx0 = false)
    (hf_dx2 : dx2 = true)
    (hf_dy0 : dy0 = false)
    (hf_q0 : q0 = true) : False := by
  subst hf_dx0
  subst hf_dx2
  subst hf_dy0
  subst hf_q0
  cases a1 with
  | false =>
    cases a2 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      cases a0 with
      | false =>
        cases dx1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
      | true =>
        cases dx1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
  | true =>
    cases a0 with
    | false =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
theorem mus_sha3_polar0_quad_lin_b0_02
    (a : BitVec 5) (dx : BitVec 5) (i : Nat)
    (hf_dx0 : dx.getLsbD (i % 5) = false)
    (hf_dx2 : dx.getLsbD ((i + 2) % 5) = true)
    (hf_dy0 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) = false)
    (hf_q0 : ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5)) = true) : False := by
  exact mus_sha3_polar0_quad_lin_b0_02_bool_core (a.getLsbD (i % 5)) (a.getLsbD ((i + 1) % 5)) (a.getLsbD ((i + 2) % 5)) (dx.getLsbD (i % 5)) (dx.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 2) % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)) (((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) (bool_beq_of_eq rfl) (chi5_diff_mod5_bool a dx i) hf_dx0 hf_dx2 hf_dy0 hf_q0
#print axioms mus_sha3_polar0_quad_lin_b0_02

/-
  Theorem `mus_sha3_polar0_quad_lin_b0_03` — SHA-3 polar0 Active-Bit Quadratic Term (¬a1 ∧ a2) Linearization
  Group         : SHA-3 r=6 polar0 Quadratic Linearization
  MUS Clause    : (¬dx0 ∨ ¬dx1 ∨ ¬dy0 ∨ ¬q0)  [len=4, orbit=5]
  MUS Minimal   : YES (drop ~dx0 → SAT, drop ~dx1 → SAT, drop ~dy0 → SAT, drop ~q0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32×32=1024 (a, dx) chi_5 polar0 pairs)
  Practical Use : Inject at all 5 cyclic shifts × 320 rows in SHA-3 r=6 joint R0+R1+polar0 SAT/GF(2) models to replace quadratic q0 gates with 1-step linear unit propagation. Clause: (¬dx0 ∨ ¬dx1 ∨ ¬dy0 ∨ ¬q0) — C99 0-FN guard: `if (!(!dx0 || !dx1 || !dy0 || !q0)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_polar0_quad_lin_b0_03_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dy0 : Bool) (q0 : Bool)
    (hc0 : (q0 == ((!a1) && a2)) = true)
    (hc1 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hf_dx0 : dx0 = true)
    (hf_dx1 : dx1 = true)
    (hf_dy0 : dy0 = true)
    (hf_q0 : q0 = true) : False := by
  subst hf_dx0
  subst hf_dx1
  subst hf_dy0
  subst hf_q0
  cases a1 with
  | false =>
    cases a2 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      cases a0 with
      | false =>
        cases dx2 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
      | true =>
        cases dx2 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
  | true =>
    cases a0 with
    | false =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
theorem mus_sha3_polar0_quad_lin_b0_03
    (a : BitVec 5) (dx : BitVec 5) (i : Nat)
    (hf_dx0 : dx.getLsbD (i % 5) = true)
    (hf_dx1 : dx.getLsbD ((i + 1) % 5) = true)
    (hf_dy0 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) = true)
    (hf_q0 : ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5)) = true) : False := by
  exact mus_sha3_polar0_quad_lin_b0_03_bool_core (a.getLsbD (i % 5)) (a.getLsbD ((i + 1) % 5)) (a.getLsbD ((i + 2) % 5)) (dx.getLsbD (i % 5)) (dx.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 2) % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)) (((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) (bool_beq_of_eq rfl) (chi5_diff_mod5_bool a dx i) hf_dx0 hf_dx1 hf_dy0 hf_q0
#print axioms mus_sha3_polar0_quad_lin_b0_03

/-
  Theorem `mus_sha3_polar0_dx10_fiber_01` — SHA-3 polar0 Unique Non-Affine dx=0x10 Fiber Linear Extraction
  Group         : SHA-3 r=6 polar0 Non-Affine dx=0x10 Fiber
  MUS Clause    : (a3 ∨ dy2)  [len=2, orbit=5]
  MUS Minimal   : YES (drop a3 → SAT, drop dy2 → SAT)
  BCP Power     : 2/2 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 25.00% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs for polar0 non-affine dx=0x10 fiber)
  Practical Use : Inject whenever a SHA-3 R1 row hits the unique polar0 non-affine pattern dx=rotr5(0x10, 5-i) — pins a[i+3..4] immediately so polar0 detects non-linearizability in O(1). Clause: (a3 ∨ dy2) — C99 0-FN guard: `if (!(a3 || dy2)) continue;` (kills 25.00% per site, orbit=5, BCP unit-props=2/2).
-/
private theorem mus_sha3_polar0_dx10_fiber_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ (a0 ^^ ((!a1) && a2)))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ (a1 ^^ ((!a2) && a3)))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ (a2 ^^ ((!a3) && (!a4))))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ (a3 ^^ ((!(!a4)) && a0)))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ ((!a4) ^^ ((!a0) && a1)))) = true)
    (hf_a3 : a3 = false)
    (hf_dy2 : dy2 = false) : False := by
  subst hf_a3
  subst hf_dy2
  cases a2 with
  | false =>
    cases a4 with
    | false =>
      exact Bool.noConfusion hc2
    | true =>
      exact Bool.noConfusion hc2
  | true =>
    cases a4 with
    | false =>
      exact Bool.noConfusion hc2
    | true =>
      exact Bool.noConfusion hc2
theorem mus_sha3_polar0_dx10_fiber_01
    (a : BitVec 5)
    (hf_a3 : a.getLsbD 3 = false)
    (hf_dy2 : (chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 2 = false) : False := by
  exact mus_sha3_polar0_dx10_fiber_01_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 4) (chi5_dx_const_bit_bool a 0x10#5 0 (by decide)) (chi5_dx_const_bit_bool a 0x10#5 1 (by decide)) (chi5_dx_const_bit_bool a 0x10#5 2 (by decide)) (chi5_dx_const_bit_bool a 0x10#5 3 (by decide)) (chi5_dx_const_bit_bool a 0x10#5 4 (by decide)) hf_a3 hf_dy2
#print axioms mus_sha3_polar0_dx10_fiber_01

/-
  Theorem `mus_sha3_polar0_dx10_fiber_02` — SHA-3 polar0 Unique Non-Affine dx=0x10 Fiber Linear Extraction
  Group         : SHA-3 r=6 polar0 Non-Affine dx=0x10 Fiber
  MUS Clause    : (¬a3 ∨ ¬dy2)  [len=2, orbit=5]
  MUS Minimal   : YES (drop ~a3 → SAT, drop ~dy2 → SAT)
  BCP Power     : 2/2 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 25.00% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs for polar0 non-affine dx=0x10 fiber)
  Practical Use : Inject whenever a SHA-3 R1 row hits the unique polar0 non-affine pattern dx=rotr5(0x10, 5-i) — pins a[i+3..4] immediately so polar0 detects non-linearizability in O(1). Clause: (¬a3 ∨ ¬dy2) — C99 0-FN guard: `if (!(!a3 || !dy2)) continue;` (kills 25.00% per site, orbit=5, BCP unit-props=2/2).
-/
private theorem mus_sha3_polar0_dx10_fiber_02_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ (a0 ^^ ((!a1) && a2)))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ (a1 ^^ ((!a2) && a3)))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ (a2 ^^ ((!a3) && (!a4))))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ (a3 ^^ ((!(!a4)) && a0)))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ ((!a4) ^^ ((!a0) && a1)))) = true)
    (hf_a3 : a3 = true)
    (hf_dy2 : dy2 = true) : False := by
  subst hf_a3
  subst hf_dy2
  cases a2 with
  | false =>
    cases a4 with
    | false =>
      exact Bool.noConfusion hc2
    | true =>
      exact Bool.noConfusion hc2
  | true =>
    cases a4 with
    | false =>
      exact Bool.noConfusion hc2
    | true =>
      exact Bool.noConfusion hc2
theorem mus_sha3_polar0_dx10_fiber_02
    (a : BitVec 5)
    (hf_a3 : a.getLsbD 3 = true)
    (hf_dy2 : (chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 2 = true) : False := by
  exact mus_sha3_polar0_dx10_fiber_02_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x10#5)).getLsbD 4) (chi5_dx_const_bit_bool a 0x10#5 0 (by decide)) (chi5_dx_const_bit_bool a 0x10#5 1 (by decide)) (chi5_dx_const_bit_bool a 0x10#5 2 (by decide)) (chi5_dx_const_bit_bool a 0x10#5 3 (by decide)) (chi5_dx_const_bit_bool a 0x10#5 4 (by decide)) hf_a3 hf_dy2
#print axioms mus_sha3_polar0_dx10_fiber_02

/-
  Theorem `mus_sha3_polar0_adj_parity_2bit_01` — SHA-3 polar0 Adjacent-Bit Differential Parity (dy[i] ⊕ dy[i+1]) Lock
  Group         : SHA-3 r=6 polar0 Multi-Bit Adjacent Parity
  MUS Clause    : (¬a2 ∨ dx0 ∨ dx2 ∨ ¬s01)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx0 → SAT, drop dx2 → SAT, drop ~a2 → SAT, drop ~s01 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32×32=1024 (a, dx) multi-bit chi_5 parity pairs)
  Practical Use : Inject at all 5 cyclic shifts × 320 rows in SHA-3 r=6 joint R0+R1+polar0 SAT models when a polar0 parity hits two adjacent bits of a chi_5 row. Clause: (¬a2 ∨ dx0 ∨ dx2 ∨ ¬s01) — C99 0-FN guard: `if (!(!a2 || dx0 || dx2 || !s01)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_polar0_adj_parity_2bit_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dy0 : Bool) (dy1 : Bool) (s01 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((a1 ^^ dx1) ^^ ((!(a2 ^^ dx2)) && (a3 ^^ dx3))))) = true)
    (hc2 : (s01 == (dy0 ^^ dy1)) = true)
    (hf_a2 : a2 = true)
    (hf_dx0 : dx0 = false)
    (hf_dx2 : dx2 = false)
    (hf_s01 : s01 = true) : False := by
  subst hf_a2
  subst hf_dx0
  subst hf_dx2
  subst hf_s01
  cases dy1 with
  | false =>
    cases dy0 with
    | false =>
      exact Bool.noConfusion hc2
    | true =>
      cases a1 with
      | false =>
        cases dx1 with
        | false =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases a0 with
          | false =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
          | true =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
      | true =>
        cases dx1 with
        | false =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases a0 with
          | false =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
          | true =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
  | true =>
    cases dy0 with
    | false =>
      cases a1 with
      | false =>
        cases dx1 with
        | false =>
          cases a0 with
          | false =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
          | true =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
        | true =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases dx1 with
        | false =>
          cases a0 with
          | false =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
          | true =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
        | true =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc2
theorem mus_sha3_polar0_adj_parity_2bit_01
    (a : BitVec 5) (dx : BitVec 5) (i : Nat)
    (hf_a2 : a.getLsbD ((i + 2) % 5) = true)
    (hf_dx0 : dx.getLsbD (i % 5) = false)
    (hf_dx2 : dx.getLsbD ((i + 2) % 5) = false)
    (hf_s01 : ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) ^^ (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5)) = true) : False := by
  exact mus_sha3_polar0_adj_parity_2bit_01_bool_core (a.getLsbD (i % 5)) (a.getLsbD ((i + 1) % 5)) (a.getLsbD ((i + 2) % 5)) (a.getLsbD ((i + 3) % 5)) (dx.getLsbD (i % 5)) (dx.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 2) % 5)) (dx.getLsbD ((i + 3) % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5)) (((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) ^^ (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5))) (chi5_diff_mod5_bool a dx i) (chi5_diff_mod5_succ_bool a dx i) (bool_beq_of_eq rfl) hf_a2 hf_dx0 hf_dx2 hf_s01
#print axioms mus_sha3_polar0_adj_parity_2bit_01

/-
  Theorem `mus_sha3_polar0_adj_parity_2bit_02` — SHA-3 polar0 Adjacent-Bit Differential Parity (dy[i] ⊕ dy[i+1]) Lock
  Group         : SHA-3 r=6 polar0 Multi-Bit Adjacent Parity
  MUS Clause    : (¬a2 ∨ ¬dx0 ∨ dx2 ∨ s01)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx2 → SAT, drop s01 → SAT, drop ~a2 → SAT, drop ~dx0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32×32=1024 (a, dx) multi-bit chi_5 parity pairs)
  Practical Use : Inject at all 5 cyclic shifts × 320 rows in SHA-3 r=6 joint R0+R1+polar0 SAT models when a polar0 parity hits two adjacent bits of a chi_5 row. Clause: (¬a2 ∨ ¬dx0 ∨ dx2 ∨ s01) — C99 0-FN guard: `if (!(!a2 || !dx0 || dx2 || s01)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_polar0_adj_parity_2bit_02_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dy0 : Bool) (dy1 : Bool) (s01 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((a1 ^^ dx1) ^^ ((!(a2 ^^ dx2)) && (a3 ^^ dx3))))) = true)
    (hc2 : (s01 == (dy0 ^^ dy1)) = true)
    (hf_a2 : a2 = true)
    (hf_dx0 : dx0 = true)
    (hf_dx2 : dx2 = false)
    (hf_s01 : s01 = false) : False := by
  subst hf_a2
  subst hf_dx0
  subst hf_dx2
  subst hf_s01
  cases dy1 with
  | false =>
    cases dy0 with
    | false =>
      cases a1 with
      | false =>
        cases dx1 with
        | false =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases a0 with
          | false =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
          | true =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
      | true =>
        cases dx1 with
        | false =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases a0 with
          | false =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
          | true =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc2
  | true =>
    cases dy0 with
    | false =>
      exact Bool.noConfusion hc2
    | true =>
      cases a1 with
      | false =>
        cases dx1 with
        | false =>
          cases a0 with
          | false =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
          | true =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
        | true =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases dx1 with
        | false =>
          cases a0 with
          | false =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
          | true =>
            cases a3 with
            | false =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
            | true =>
              cases dx3 with
              | false =>
                exact Bool.noConfusion hc1
              | true =>
                exact Bool.noConfusion hc1
        | true =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
theorem mus_sha3_polar0_adj_parity_2bit_02
    (a : BitVec 5) (dx : BitVec 5) (i : Nat)
    (hf_a2 : a.getLsbD ((i + 2) % 5) = true)
    (hf_dx0 : dx.getLsbD (i % 5) = true)
    (hf_dx2 : dx.getLsbD ((i + 2) % 5) = false)
    (hf_s01 : ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) ^^ (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5)) = false) : False := by
  exact mus_sha3_polar0_adj_parity_2bit_02_bool_core (a.getLsbD (i % 5)) (a.getLsbD ((i + 1) % 5)) (a.getLsbD ((i + 2) % 5)) (a.getLsbD ((i + 3) % 5)) (dx.getLsbD (i % 5)) (dx.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 2) % 5)) (dx.getLsbD ((i + 3) % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5)) (((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) ^^ (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD ((i + 1) % 5))) (chi5_diff_mod5_bool a dx i) (chi5_diff_mod5_succ_bool a dx i) (bool_beq_of_eq rfl) hf_a2 hf_dx0 hf_dx2 hf_s01
#print axioms mus_sha3_polar0_adj_parity_2bit_02

/-
  Theorem `mus_sha3_chi5_dx03_rowpack_01` — SHA-3 chi_5 dx=0x03 Forced-Bit Row-Packing
  Group         : SHA-3 chi_5 dx=0x03 Row-Packing
  MUS Clause    : (dy1)  [len=1, orbit=5]
  MUS Minimal   : YES (drop dy1 → SAT)
  BCP Power     : 0/1 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 50.00% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs for chi_5 dx=0x03)
  Practical Use : Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x03, 5-i) to propagate forced dy units immediately. Clause: (dy1) — C99 0-FN guard: `if (!(dy1)) continue;` (kills 50.00% per site, orbit=5, BCP unit-props=0/1).
-/
private theorem mus_sha3_chi5_dx03_rowpack_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((!a0) ^^ ((!(!a1)) && a2)))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((!a1) ^^ ((!a2) && a3)))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ (a2 ^^ ((!a3) && a4)))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ (a3 ^^ ((!a4) && (!a0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ (a4 ^^ ((!(!a0)) && (!a1))))) = true)
    (hf_dy1 : dy1 = false) : False := by
  subst hf_dy1
  cases a1 with
  | false =>
    cases a2 with
    | false =>
      cases a3 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases a3 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc1
  | true =>
    cases a2 with
    | false =>
      cases a3 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases a3 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc1
theorem mus_sha3_chi5_dx03_rowpack_01
    (a : BitVec 5)
    (hf_dy1 : (chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 1 = false) : False := by
  exact mus_sha3_chi5_dx03_rowpack_01_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 4) (chi5_dx_const_bit_bool a 0x03#5 0 (by decide)) (chi5_dx_const_bit_bool a 0x03#5 1 (by decide)) (chi5_dx_const_bit_bool a 0x03#5 2 (by decide)) (chi5_dx_const_bit_bool a 0x03#5 3 (by decide)) (chi5_dx_const_bit_bool a 0x03#5 4 (by decide)) hf_dy1
#print axioms mus_sha3_chi5_dx03_rowpack_01

/-
  Theorem `mus_sha3_chi5_dx03_rowpack_02` — SHA-3 chi_5 dx=0x03 Forced-Bit Row-Packing
  Group         : SHA-3 chi_5 dx=0x03 Row-Packing
  MUS Clause    : (¬dy2)  [len=1, orbit=5]
  MUS Minimal   : YES (drop ~dy2 → SAT)
  BCP Power     : 0/1 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 50.00% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs for chi_5 dx=0x03)
  Practical Use : Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x03, 5-i) to propagate forced dy units immediately. Clause: (¬dy2) — C99 0-FN guard: `if (!(!dy2)) continue;` (kills 50.00% per site, orbit=5, BCP unit-props=0/1).
-/
private theorem mus_sha3_chi5_dx03_rowpack_02_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((!a0) ^^ ((!(!a1)) && a2)))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((!a1) ^^ ((!a2) && a3)))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ (a2 ^^ ((!a3) && a4)))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ (a3 ^^ ((!a4) && (!a0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ (a4 ^^ ((!(!a0)) && (!a1))))) = true)
    (hf_dy2 : dy2 = true) : False := by
  subst hf_dy2
  cases a2 with
  | false =>
    cases a3 with
    | false =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
    | true =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
  | true =>
    cases a3 with
    | false =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
    | true =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
theorem mus_sha3_chi5_dx03_rowpack_02
    (a : BitVec 5)
    (hf_dy2 : (chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 2 = true) : False := by
  exact mus_sha3_chi5_dx03_rowpack_02_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x03#5)).getLsbD 4) (chi5_dx_const_bit_bool a 0x03#5 0 (by decide)) (chi5_dx_const_bit_bool a 0x03#5 1 (by decide)) (chi5_dx_const_bit_bool a 0x03#5 2 (by decide)) (chi5_dx_const_bit_bool a 0x03#5 3 (by decide)) (chi5_dx_const_bit_bool a 0x03#5 4 (by decide)) hf_dy2
#print axioms mus_sha3_chi5_dx03_rowpack_02

/-
  Theorem `mus_sha3_chi5_dx05_rowpack_01` — SHA-3 chi_5 dx=0x05 Forced-Bit & Parity Row-Packing
  Group         : SHA-3 chi_5 dx=0x05 Row-Packing
  MUS Clause    : (dy2)  [len=1, orbit=5]
  MUS Minimal   : YES (drop dy2 → SAT)
  BCP Power     : 0/1 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 50.00% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs for chi_5 dx=0x05)
  Practical Use : Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x05, 5-i) to propagate dy[2]=1 and dy[0]==dy[4] instantly. Clause: (dy2) — C99 0-FN guard: `if (!(dy2)) continue;` (kills 50.00% per site, orbit=5, BCP unit-props=0/1).
-/
private theorem mus_sha3_chi5_dx05_rowpack_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((!a0) ^^ ((!a1) && (!a2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ (a1 ^^ ((!(!a2)) && a3)))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((!a2) ^^ ((!a3) && a4)))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ (a3 ^^ ((!a4) && (!a0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ (a4 ^^ ((!(!a0)) && a1)))) = true)
    (hf_dy2 : dy2 = false) : False := by
  subst hf_dy2
  cases a2 with
  | false =>
    cases a3 with
    | false =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
    | true =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
  | true =>
    cases a3 with
    | false =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
    | true =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
theorem mus_sha3_chi5_dx05_rowpack_01
    (a : BitVec 5)
    (hf_dy2 : (chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 2 = false) : False := by
  exact mus_sha3_chi5_dx05_rowpack_01_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 4) (chi5_dx_const_bit_bool a 0x05#5 0 (by decide)) (chi5_dx_const_bit_bool a 0x05#5 1 (by decide)) (chi5_dx_const_bit_bool a 0x05#5 2 (by decide)) (chi5_dx_const_bit_bool a 0x05#5 3 (by decide)) (chi5_dx_const_bit_bool a 0x05#5 4 (by decide)) hf_dy2
#print axioms mus_sha3_chi5_dx05_rowpack_01

/-
  Theorem `mus_sha3_chi5_dx05_rowpack_02` — SHA-3 chi_5 dx=0x05 Forced-Bit & Parity Row-Packing
  Group         : SHA-3 chi_5 dx=0x05 Row-Packing
  MUS Clause    : (dy0 ∨ ¬dy4)  [len=2, orbit=5]
  MUS Minimal   : YES (drop dy0 → SAT, drop ~dy4 → SAT)
  BCP Power     : 2/2 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 25.00% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs for chi_5 dx=0x05)
  Practical Use : Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x05, 5-i) to propagate dy[2]=1 and dy[0]==dy[4] instantly. Clause: (dy0 ∨ ¬dy4) — C99 0-FN guard: `if (!(dy0 || !dy4)) continue;` (kills 25.00% per site, orbit=5, BCP unit-props=2/2).
-/
private theorem mus_sha3_chi5_dx05_rowpack_02_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((!a0) ^^ ((!a1) && (!a2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ (a1 ^^ ((!(!a2)) && a3)))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((!a2) ^^ ((!a3) && a4)))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ (a3 ^^ ((!a4) && (!a0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ (a4 ^^ ((!(!a0)) && a1)))) = true)
    (hf_dy0 : dy0 = false)
    (hf_dy4 : dy4 = true) : False := by
  subst hf_dy0
  subst hf_dy4
  cases a0 with
  | false =>
    cases a1 with
    | false =>
      cases a2 with
      | false =>
        cases a4 with
        | false =>
          exact Bool.noConfusion hc4
        | true =>
          exact Bool.noConfusion hc4
      | true =>
        cases a4 with
        | false =>
          exact Bool.noConfusion hc4
        | true =>
          exact Bool.noConfusion hc4
    | true =>
      cases a4 with
      | false =>
        cases a2 with
        | false =>
          exact Bool.noConfusion hc0
        | true =>
          exact Bool.noConfusion hc0
      | true =>
        cases a2 with
        | false =>
          exact Bool.noConfusion hc0
        | true =>
          exact Bool.noConfusion hc0
  | true =>
    cases a1 with
    | false =>
      cases a2 with
      | false =>
        cases a4 with
        | false =>
          exact Bool.noConfusion hc4
        | true =>
          exact Bool.noConfusion hc4
      | true =>
        cases a4 with
        | false =>
          exact Bool.noConfusion hc4
        | true =>
          exact Bool.noConfusion hc4
    | true =>
      cases a4 with
      | false =>
        cases a2 with
        | false =>
          exact Bool.noConfusion hc0
        | true =>
          exact Bool.noConfusion hc0
      | true =>
        cases a2 with
        | false =>
          exact Bool.noConfusion hc0
        | true =>
          exact Bool.noConfusion hc0
theorem mus_sha3_chi5_dx05_rowpack_02
    (a : BitVec 5)
    (hf_dy0 : (chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 0 = false)
    (hf_dy4 : (chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 4 = true) : False := by
  exact mus_sha3_chi5_dx05_rowpack_02_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x05#5)).getLsbD 4) (chi5_dx_const_bit_bool a 0x05#5 0 (by decide)) (chi5_dx_const_bit_bool a 0x05#5 1 (by decide)) (chi5_dx_const_bit_bool a 0x05#5 2 (by decide)) (chi5_dx_const_bit_bool a 0x05#5 3 (by decide)) (chi5_dx_const_bit_bool a 0x05#5 4 (by decide)) hf_dy0 hf_dy4
#print axioms mus_sha3_chi5_dx05_rowpack_02

/-
  Theorem `mus_sha3_chi5_dx07_rowpack_01` — SHA-3 chi_5 dx=0x07 Forced-Bit Row-Packing
  Group         : SHA-3 chi_5 dx=0x07 Row-Packing
  MUS Clause    : (dy2)  [len=1, orbit=5]
  MUS Minimal   : YES (drop dy2 → SAT)
  BCP Power     : 0/1 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 50.00% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs for chi_5 dx=0x07)
  Practical Use : Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x07, 5-i) to fix dy[2]=1 in 0 branches. Clause: (dy2) — C99 0-FN guard: `if (!(dy2)) continue;` (kills 50.00% per site, orbit=5, BCP unit-props=0/1).
-/
private theorem mus_sha3_chi5_dx07_rowpack_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((!a0) ^^ ((!(!a1)) && (!a2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((!a1) ^^ ((!(!a2)) && a3)))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((!a2) ^^ ((!a3) && a4)))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ (a3 ^^ ((!a4) && (!a0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ (a4 ^^ ((!(!a0)) && (!a1))))) = true)
    (hf_dy2 : dy2 = false) : False := by
  subst hf_dy2
  cases a2 with
  | false =>
    cases a3 with
    | false =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
    | true =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
  | true =>
    cases a3 with
    | false =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
    | true =>
      cases a4 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
theorem mus_sha3_chi5_dx07_rowpack_01
    (a : BitVec 5)
    (hf_dy2 : (chi5 a ^^^ chi5 (a ^^^ 0x07#5)).getLsbD 2 = false) : False := by
  exact mus_sha3_chi5_dx07_rowpack_01_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x07#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x07#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x07#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x07#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x07#5)).getLsbD 4) (chi5_dx_const_bit_bool a 0x07#5 0 (by decide)) (chi5_dx_const_bit_bool a 0x07#5 1 (by decide)) (chi5_dx_const_bit_bool a 0x07#5 2 (by decide)) (chi5_dx_const_bit_bool a 0x07#5 3 (by decide)) (chi5_dx_const_bit_bool a 0x07#5 4 (by decide)) hf_dy2
#print axioms mus_sha3_chi5_dx07_rowpack_01

/-
  Theorem `mus_sha3_chi5_dx0f_rowpack_01` — SHA-3 chi_5 dx=0x0f Anti-Parity Row-Packing
  Group         : SHA-3 chi_5 dx=0x0f Row-Packing
  MUS Clause    : (dy2 ∨ dy3)  [len=2, orbit=5]
  MUS Minimal   : YES (drop dy2 → SAT, drop dy3 → SAT)
  BCP Power     : 2/2 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 25.00% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs for chi_5 dx=0x0f)
  Practical Use : Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x0f, 5-i) to prune equal (dy[2], dy[3]) words instantly. Clause: (dy2 ∨ dy3) — C99 0-FN guard: `if (!(dy2 || dy3)) continue;` (kills 25.00% per site, orbit=5, BCP unit-props=2/2).
-/
private theorem mus_sha3_chi5_dx0f_rowpack_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((!a0) ^^ ((!(!a1)) && (!a2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((!a1) ^^ ((!(!a2)) && (!a3))))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((!a2) ^^ ((!(!a3)) && a4)))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ ((!a3) ^^ ((!a4) && (!a0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ (a4 ^^ ((!(!a0)) && (!a1))))) = true)
    (hf_dy2 : dy2 = false)
    (hf_dy3 : dy3 = false) : False := by
  subst hf_dy2
  subst hf_dy3
  cases a3 with
  | false =>
    cases a4 with
    | false =>
      cases a0 with
      | false =>
        cases a2 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
      | true =>
        cases a2 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
    | true =>
      cases a2 with
      | false =>
        cases a0 with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc3
      | true =>
        cases a0 with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc3
  | true =>
    cases a4 with
    | false =>
      cases a0 with
      | false =>
        cases a2 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
      | true =>
        cases a2 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
    | true =>
      cases a2 with
      | false =>
        cases a0 with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc3
      | true =>
        cases a0 with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc3
theorem mus_sha3_chi5_dx0f_rowpack_01
    (a : BitVec 5)
    (hf_dy2 : (chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 2 = false)
    (hf_dy3 : (chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 3 = false) : False := by
  exact mus_sha3_chi5_dx0f_rowpack_01_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 4) (chi5_dx_const_bit_bool a 0x0f#5 0 (by decide)) (chi5_dx_const_bit_bool a 0x0f#5 1 (by decide)) (chi5_dx_const_bit_bool a 0x0f#5 2 (by decide)) (chi5_dx_const_bit_bool a 0x0f#5 3 (by decide)) (chi5_dx_const_bit_bool a 0x0f#5 4 (by decide)) hf_dy2 hf_dy3
#print axioms mus_sha3_chi5_dx0f_rowpack_01

/-
  Theorem `mus_sha3_chi5_dx0f_rowpack_02` — SHA-3 chi_5 dx=0x0f Anti-Parity Row-Packing
  Group         : SHA-3 chi_5 dx=0x0f Row-Packing
  MUS Clause    : (¬dy2 ∨ ¬dy3)  [len=2, orbit=5]
  MUS Minimal   : YES (drop ~dy2 → SAT, drop ~dy3 → SAT)
  BCP Power     : 2/2 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 25.00% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs for chi_5 dx=0x0f)
  Practical Use : Inject all 5 cyclic mod-5 shifts wherever a SHA-3 R1/R2 row has dx=rotr5(0x0f, 5-i) to prune equal (dy[2], dy[3]) words instantly. Clause: (¬dy2 ∨ ¬dy3) — C99 0-FN guard: `if (!(!dy2 || !dy3)) continue;` (kills 25.00% per site, orbit=5, BCP unit-props=2/2).
-/
private theorem mus_sha3_chi5_dx0f_rowpack_02_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((!a0) ^^ ((!(!a1)) && (!a2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((!a1) ^^ ((!(!a2)) && (!a3))))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((!a2) ^^ ((!(!a3)) && a4)))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ ((!a3) ^^ ((!a4) && (!a0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ (a4 ^^ ((!(!a0)) && (!a1))))) = true)
    (hf_dy2 : dy2 = true)
    (hf_dy3 : dy3 = true) : False := by
  subst hf_dy2
  subst hf_dy3
  cases a3 with
  | false =>
    cases a4 with
    | false =>
      cases a0 with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
    | true =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
  | true =>
    cases a4 with
    | false =>
      cases a0 with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
    | true =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc2
theorem mus_sha3_chi5_dx0f_rowpack_02
    (a : BitVec 5)
    (hf_dy2 : (chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 2 = true)
    (hf_dy3 : (chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 3 = true) : False := by
  exact mus_sha3_chi5_dx0f_rowpack_02_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x0f#5)).getLsbD 4) (chi5_dx_const_bit_bool a 0x0f#5 0 (by decide)) (chi5_dx_const_bit_bool a 0x0f#5 1 (by decide)) (chi5_dx_const_bit_bool a 0x0f#5 2 (by decide)) (chi5_dx_const_bit_bool a 0x0f#5 3 (by decide)) (chi5_dx_const_bit_bool a 0x0f#5 4 (by decide)) hf_dy2 hf_dy3
#print axioms mus_sha3_chi5_dx0f_rowpack_02

/-
  Theorem `mus_sha3_chi5_inv_ddt_mus_01` — SHA-3 chi_5⁻¹ Inverse DDT=0 Prime-Implicant Obstruction
  Group         : SHA-3 chi_5⁻¹ Inverse DDT=0 (Backward R4→R2)
  MUS Clause    : (dx0 ∨ ¬dy0 ∨ dy1 ∨ dy2 ∨ dy3 ∨ dy4)  [len=6, orbit=5]
  MUS Minimal   : YES (drop dx0 → SAT, drop dy1 → SAT, drop dy2 → SAT, drop dy3 → SAT, drop dy4 → SAT, drop ~dy0 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32×32=1024 (y, dy) chi_5⁻¹ inverse DDT pairs)
  Practical Use : Inject all 5 cyclic mod-5 shifts per active row into backward SHA-3 r=6/r=7 R4→R3→R2 SAT/C99 solvers to unit-propagate dx[i] straight from single-bit dy weights! Clause: (dx0 ∨ ¬dy0 ∨ dy1 ∨ dy2 ∨ dy3 ∨ dy4) — C99 0-FN guard: `if (!(dx0 || !dy0 || dy1 || dy2 || dy3 || dy4)) continue;` (kills 1.56% per site, orbit=5, BCP unit-props=6/6).
-/
private theorem mus_sha3_chi5_inv_ddt_mus_01_bool_core
    (y0 : Bool) (y1 : Bool) (y2 : Bool) (y3 : Bool) (y4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dx4 : Bool)
    (hc0 : (dx0 == ((y0 ^^ ((!y1) && (y2 ^^ ((!y3) && y4)))) ^^ ((y0 ^^ dy0) ^^ ((!(y1 ^^ dy1)) && ((y2 ^^ dy2) ^^ ((!(y3 ^^ dy3)) && (y4 ^^ dy4))))))) = true)
    (hc1 : (dx1 == ((y1 ^^ ((!y2) && (y3 ^^ ((!y4) && y0)))) ^^ ((y1 ^^ dy1) ^^ ((!(y2 ^^ dy2)) && ((y3 ^^ dy3) ^^ ((!(y4 ^^ dy4)) && (y0 ^^ dy0))))))) = true)
    (hc2 : (dx2 == ((y2 ^^ ((!y3) && (y4 ^^ ((!y0) && y1)))) ^^ ((y2 ^^ dy2) ^^ ((!(y3 ^^ dy3)) && ((y4 ^^ dy4) ^^ ((!(y0 ^^ dy0)) && (y1 ^^ dy1))))))) = true)
    (hc3 : (dx3 == ((y3 ^^ ((!y4) && (y0 ^^ ((!y1) && y2)))) ^^ ((y3 ^^ dy3) ^^ ((!(y4 ^^ dy4)) && ((y0 ^^ dy0) ^^ ((!(y1 ^^ dy1)) && (y2 ^^ dy2))))))) = true)
    (hc4 : (dx4 == ((y4 ^^ ((!y0) && (y1 ^^ ((!y2) && y3)))) ^^ ((y4 ^^ dy4) ^^ ((!(y0 ^^ dy0)) && ((y1 ^^ dy1) ^^ ((!(y2 ^^ dy2)) && (y3 ^^ dy3))))))) = true)
    (hf_dx0 : dx0 = false)
    (hf_dy0 : dy0 = true)
    (hf_dy1 : dy1 = false)
    (hf_dy2 : dy2 = false)
    (hf_dy3 : dy3 = false)
    (hf_dy4 : dy4 = false) : False := by
  subst hf_dx0
  subst hf_dy0
  subst hf_dy1
  subst hf_dy2
  subst hf_dy3
  subst hf_dy4
  cases y0 with
  | false =>
    cases y1 with
    | false =>
      cases y2 with
      | false =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
    | true =>
      cases y2 with
      | false =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
  | true =>
    cases y1 with
    | false =>
      cases y2 with
      | false =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
    | true =>
      cases y2 with
      | false =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
theorem mus_sha3_chi5_inv_ddt_mus_01
    (y : BitVec 5) (dy : BitVec 5) (dx : BitVec 5)
    (hdx : chi5Inv y ^^^ chi5Inv (y ^^^ dy) = dx)
    (hf_dx0 : dx.getLsbD 0 = false)
    (hf_dy0 : dy.getLsbD 0 = true)
    (hf_dy1 : dy.getLsbD 1 = false)
    (hf_dy2 : dy.getLsbD 2 = false)
    (hf_dy3 : dy.getLsbD 3 = false)
    (hf_dy4 : dy.getLsbD 4 = false) : False := by
  exact mus_sha3_chi5_inv_ddt_mus_01_bool_core (y.getLsbD 0) (y.getLsbD 1) (y.getLsbD 2) (y.getLsbD 3) (y.getLsbD 4) (dy.getLsbD 0) (dy.getLsbD 1) (dy.getLsbD 2) (dy.getLsbD 3) (dy.getLsbD 4) (dx.getLsbD 0) (dx.getLsbD 1) (dx.getLsbD 2) (dx.getLsbD 3) (dx.getLsbD 4) (chi5Inv_diff_bit_bool y dy dx 0 (by decide) hdx) (chi5Inv_diff_bit_bool y dy dx 1 (by decide) hdx) (chi5Inv_diff_bit_bool y dy dx 2 (by decide) hdx) (chi5Inv_diff_bit_bool y dy dx 3 (by decide) hdx) (chi5Inv_diff_bit_bool y dy dx 4 (by decide) hdx) hf_dx0 hf_dy0 hf_dy1 hf_dy2 hf_dy3 hf_dy4
#print axioms mus_sha3_chi5_inv_ddt_mus_01

/-
  Theorem `mus_sha3_chi5_inv_ddt_mus_02` — SHA-3 chi_5⁻¹ Inverse DDT=0 Prime-Implicant Obstruction
  Group         : SHA-3 chi_5⁻¹ Inverse DDT=0 (Backward R4→R2)
  MUS Clause    : (¬dx0 ∨ dy0 ∨ dy1 ∨ dy2 ∨ dy3 ∨ dy4)  [len=6, orbit=5]
  MUS Minimal   : YES (drop dy0 → SAT, drop dy1 → SAT, drop dy2 → SAT, drop dy3 → SAT, drop dy4 → SAT, drop ~dx0 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32×32=1024 (y, dy) chi_5⁻¹ inverse DDT pairs)
  Practical Use : Inject all 5 cyclic mod-5 shifts per active row into backward SHA-3 r=6/r=7 R4→R3→R2 SAT/C99 solvers to unit-propagate dx[i] straight from single-bit dy weights! Clause: (¬dx0 ∨ dy0 ∨ dy1 ∨ dy2 ∨ dy3 ∨ dy4) — C99 0-FN guard: `if (!(!dx0 || dy0 || dy1 || dy2 || dy3 || dy4)) continue;` (kills 1.56% per site, orbit=5, BCP unit-props=6/6).
-/
private theorem mus_sha3_chi5_inv_ddt_mus_02_bool_core
    (y0 : Bool) (y1 : Bool) (y2 : Bool) (y3 : Bool) (y4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dx4 : Bool)
    (hc0 : (dx0 == ((y0 ^^ ((!y1) && (y2 ^^ ((!y3) && y4)))) ^^ ((y0 ^^ dy0) ^^ ((!(y1 ^^ dy1)) && ((y2 ^^ dy2) ^^ ((!(y3 ^^ dy3)) && (y4 ^^ dy4))))))) = true)
    (hc1 : (dx1 == ((y1 ^^ ((!y2) && (y3 ^^ ((!y4) && y0)))) ^^ ((y1 ^^ dy1) ^^ ((!(y2 ^^ dy2)) && ((y3 ^^ dy3) ^^ ((!(y4 ^^ dy4)) && (y0 ^^ dy0))))))) = true)
    (hc2 : (dx2 == ((y2 ^^ ((!y3) && (y4 ^^ ((!y0) && y1)))) ^^ ((y2 ^^ dy2) ^^ ((!(y3 ^^ dy3)) && ((y4 ^^ dy4) ^^ ((!(y0 ^^ dy0)) && (y1 ^^ dy1))))))) = true)
    (hc3 : (dx3 == ((y3 ^^ ((!y4) && (y0 ^^ ((!y1) && y2)))) ^^ ((y3 ^^ dy3) ^^ ((!(y4 ^^ dy4)) && ((y0 ^^ dy0) ^^ ((!(y1 ^^ dy1)) && (y2 ^^ dy2))))))) = true)
    (hc4 : (dx4 == ((y4 ^^ ((!y0) && (y1 ^^ ((!y2) && y3)))) ^^ ((y4 ^^ dy4) ^^ ((!(y0 ^^ dy0)) && ((y1 ^^ dy1) ^^ ((!(y2 ^^ dy2)) && (y3 ^^ dy3))))))) = true)
    (hf_dx0 : dx0 = true)
    (hf_dy0 : dy0 = false)
    (hf_dy1 : dy1 = false)
    (hf_dy2 : dy2 = false)
    (hf_dy3 : dy3 = false)
    (hf_dy4 : dy4 = false) : False := by
  subst hf_dx0
  subst hf_dy0
  subst hf_dy1
  subst hf_dy2
  subst hf_dy3
  subst hf_dy4
  cases y0 with
  | false =>
    cases y1 with
    | false =>
      cases y2 with
      | false =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
    | true =>
      cases y2 with
      | false =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
  | true =>
    cases y1 with
    | false =>
      cases y2 with
      | false =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
    | true =>
      cases y2 with
      | false =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases y3 with
        | false =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases y4 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
theorem mus_sha3_chi5_inv_ddt_mus_02
    (y : BitVec 5) (dy : BitVec 5) (dx : BitVec 5)
    (hdx : chi5Inv y ^^^ chi5Inv (y ^^^ dy) = dx)
    (hf_dx0 : dx.getLsbD 0 = true)
    (hf_dy0 : dy.getLsbD 0 = false)
    (hf_dy1 : dy.getLsbD 1 = false)
    (hf_dy2 : dy.getLsbD 2 = false)
    (hf_dy3 : dy.getLsbD 3 = false)
    (hf_dy4 : dy.getLsbD 4 = false) : False := by
  exact mus_sha3_chi5_inv_ddt_mus_02_bool_core (y.getLsbD 0) (y.getLsbD 1) (y.getLsbD 2) (y.getLsbD 3) (y.getLsbD 4) (dy.getLsbD 0) (dy.getLsbD 1) (dy.getLsbD 2) (dy.getLsbD 3) (dy.getLsbD 4) (dx.getLsbD 0) (dx.getLsbD 1) (dx.getLsbD 2) (dx.getLsbD 3) (dx.getLsbD 4) (chi5Inv_diff_bit_bool y dy dx 0 (by decide) hdx) (chi5Inv_diff_bit_bool y dy dx 1 (by decide) hdx) (chi5Inv_diff_bit_bool y dy dx 2 (by decide) hdx) (chi5Inv_diff_bit_bool y dy dx 3 (by decide) hdx) (chi5Inv_diff_bit_bool y dy dx 4 (by decide) hdx) hf_dx0 hf_dy0 hf_dy1 hf_dy2 hf_dy3 hf_dy4
#print axioms mus_sha3_chi5_inv_ddt_mus_02

/-
  Theorem `mus_blake3_rot16_seam_c1_01` — BLAKE3 G-Function rotr16 Carry-Free Seam (a[0],b[0],mx[0],d[0],c[16]→c1[16])
  Group         : BLAKE3 G-ROT16 Seam (a1[0]→c1[16])
  MUS Clause    : (a0 ∨ b0 ∨ c16 ∨ c1_16 ∨ d0 ∨ ¬mx0)  [len=6, orbit=1]
  MUS Minimal   : YES (drop a0 → SAT, drop b0 → SAT, drop c16 → SAT, drop c1_16 → SAT, drop d0 → SAT, drop ~mx0 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/235 false negatives (blake3G calls with c[15]=carry15=0 across 48 H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL encoders whenever c[15]=carry15=0 to propagate c1[16] directly across the rotr16 wrap in 1 BCP step. Clause: (a0 ∨ b0 ∨ c16 ∨ c1_16 ∨ d0 ∨ ¬mx0) — C99 0-FN guard: `if (!(a0 || b0 || c16 || c1_16 || d0 || !mx0)) continue;` (kills 1.56% per site, orbit=1, BCP unit-props=6/6).
-/
private theorem mus_blake3_rot16_seam_c1_01_bool_core
    (a0 : Bool) (b0 : Bool) (mx0 : Bool) (d0 : Bool) (c16 : Bool) (c1_16 : Bool)
    (hc0 : (c1_16 == ((((c16 ^^ d0) ^^ a0) ^^ b0) ^^ mx0)) = true)
    (hf_a0 : a0 = false)
    (hf_b0 : b0 = false)
    (hf_c16 : c16 = false)
    (hf_c1_16 : c1_16 = false)
    (hf_d0 : d0 = false)
    (hf_mx0 : mx0 = true) : False := by
  subst hf_a0
  subst hf_b0
  subst hf_c16
  subst hf_c1_16
  subst hf_d0
  subst hf_mx0
  exact Bool.noConfusion hc0
theorem mus_blake3_rot16_seam_c1_01
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32)
    (hc15 : c.getLsbD 15 = false)
    (hk15 : BitVec.carry 15 c (b3_d1 a b d mx) false = false)
    (hf_a0 : a.getLsbD 0 = false)
    (hf_b0 : b.getLsbD 0 = false)
    (hf_c16 : c.getLsbD 16 = false)
    (hf_c1_16 : (b3_c1 a b c d mx).getLsbD 16 = false)
    (hf_d0 : d.getLsbD 0 = false)
    (hf_mx0 : mx.getLsbD 0 = true) : False := by
  exact mus_blake3_rot16_seam_c1_01_bool_core (a.getLsbD 0) (b.getLsbD 0) (mx.getLsbD 0) (d.getLsbD 0) (c.getLsbD 16) ((b3_c1 a b c d mx).getLsbD 16) (b3_rot16_seam_cf_bool a b c d mx hc15 hk15) hf_a0 hf_b0 hf_c16 hf_c1_16 hf_d0 hf_mx0
#print axioms mus_blake3_rot16_seam_c1_01

/-
  Theorem `mus_blake3_rot16_seam_c1_02` — BLAKE3 G-Function rotr16 Carry-Free Seam (a[0],b[0],mx[0],d[0],c[16]→c1[16])
  Group         : BLAKE3 G-ROT16 Seam (a1[0]→c1[16])
  MUS Clause    : (a0 ∨ b0 ∨ c16 ∨ c1_16 ∨ ¬d0 ∨ mx0)  [len=6, orbit=1]
  MUS Minimal   : YES (drop a0 → SAT, drop b0 → SAT, drop c16 → SAT, drop c1_16 → SAT, drop mx0 → SAT, drop ~d0 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/235 false negatives (blake3G calls with c[15]=carry15=0 across 48 H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL encoders whenever c[15]=carry15=0 to propagate c1[16] directly across the rotr16 wrap in 1 BCP step. Clause: (a0 ∨ b0 ∨ c16 ∨ c1_16 ∨ ¬d0 ∨ mx0) — C99 0-FN guard: `if (!(a0 || b0 || c16 || c1_16 || !d0 || mx0)) continue;` (kills 1.56% per site, orbit=1, BCP unit-props=6/6).
-/
private theorem mus_blake3_rot16_seam_c1_02_bool_core
    (a0 : Bool) (b0 : Bool) (mx0 : Bool) (d0 : Bool) (c16 : Bool) (c1_16 : Bool)
    (hc0 : (c1_16 == ((((c16 ^^ d0) ^^ a0) ^^ b0) ^^ mx0)) = true)
    (hf_a0 : a0 = false)
    (hf_b0 : b0 = false)
    (hf_c16 : c16 = false)
    (hf_c1_16 : c1_16 = false)
    (hf_d0 : d0 = true)
    (hf_mx0 : mx0 = false) : False := by
  subst hf_a0
  subst hf_b0
  subst hf_c16
  subst hf_c1_16
  subst hf_d0
  subst hf_mx0
  exact Bool.noConfusion hc0
theorem mus_blake3_rot16_seam_c1_02
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32)
    (hc15 : c.getLsbD 15 = false)
    (hk15 : BitVec.carry 15 c (b3_d1 a b d mx) false = false)
    (hf_a0 : a.getLsbD 0 = false)
    (hf_b0 : b.getLsbD 0 = false)
    (hf_c16 : c.getLsbD 16 = false)
    (hf_c1_16 : (b3_c1 a b c d mx).getLsbD 16 = false)
    (hf_d0 : d.getLsbD 0 = true)
    (hf_mx0 : mx.getLsbD 0 = false) : False := by
  exact mus_blake3_rot16_seam_c1_02_bool_core (a.getLsbD 0) (b.getLsbD 0) (mx.getLsbD 0) (d.getLsbD 0) (c.getLsbD 16) ((b3_c1 a b c d mx).getLsbD 16) (b3_rot16_seam_cf_bool a b c d mx hc15 hk15) hf_a0 hf_b0 hf_c16 hf_c1_16 hf_d0 hf_mx0
#print axioms mus_blake3_rot16_seam_c1_02

/-
  Theorem `mus_blake3_rot12_seam_a2_01` — BLAKE3 G-Function rotr12 Seam (c[0],d1[0],b[0],a1[20]→a2[20])
  Group         : BLAKE3 G-ROT12 Seam (c1[0]→a2[20])
  MUS Clause    : (a1_20 ∨ a2_20 ∨ b0 ∨ c0 ∨ ¬d1_0)  [len=5, orbit=1]
  MUS Minimal   : YES (drop a1_20 → SAT, drop a2_20 → SAT, drop b0 → SAT, drop c0 → SAT, drop ~d1_0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/196 false negatives (blake3G calls with my[20]=k20=0 across 48 H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL encoders whenever my[20]=net_carry20=0 to propagate a2[20] across the rotr12 wrap in 1 BCP step. Clause: (a1_20 ∨ a2_20 ∨ b0 ∨ c0 ∨ ¬d1_0) — C99 0-FN guard: `if (!(a1_20 || a2_20 || b0 || c0 || !d1_0)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_blake3_rot12_seam_a2_01_bool_core
    (c0 : Bool) (d1_0 : Bool) (b0 : Bool) (a1_20 : Bool) (a2_20 : Bool)
    (hc0 : (a2_20 == (((a1_20 ^^ b0) ^^ c0) ^^ d1_0)) = true)
    (hf_a1_20 : a1_20 = false)
    (hf_a2_20 : a2_20 = false)
    (hf_b0 : b0 = false)
    (hf_c0 : c0 = false)
    (hf_d1_0 : d1_0 = true) : False := by
  subst hf_a1_20
  subst hf_a2_20
  subst hf_b0
  subst hf_c0
  subst hf_d1_0
  exact Bool.noConfusion hc0
theorem mus_blake3_rot12_seam_a2_01
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32) (my : BitVec 32)
    (hmy20 : my.getLsbD 20 = false)
    (hk20 : (BitVec.carry 20 (b3_a1 a b mx) (b3_b1 a b c d mx) false ^^ BitVec.carry 20 (b3_a1 a b mx + b3_b1 a b c d mx) my false) = false)
    (hf_a1_20 : (b3_a1 a b mx).getLsbD 20 = false)
    (hf_a2_20 : (b3_a2 a b c d mx my).getLsbD 20 = false)
    (hf_b0 : b.getLsbD 0 = false)
    (hf_c0 : c.getLsbD 0 = false)
    (hf_d1_0 : (b3_d1 a b d mx).getLsbD 0 = true) : False := by
  exact mus_blake3_rot12_seam_a2_01_bool_core (c.getLsbD 0) ((b3_d1 a b d mx).getLsbD 0) (b.getLsbD 0) ((b3_a1 a b mx).getLsbD 20) ((b3_a2 a b c d mx my).getLsbD 20) (b3_rot12_seam_cf_bool a b c d mx my hmy20 hk20) hf_a1_20 hf_a2_20 hf_b0 hf_c0 hf_d1_0
#print axioms mus_blake3_rot12_seam_a2_01

/-
  Theorem `mus_blake3_rot12_seam_a2_02` — BLAKE3 G-Function rotr12 Seam (c[0],d1[0],b[0],a1[20]→a2[20])
  Group         : BLAKE3 G-ROT12 Seam (c1[0]→a2[20])
  MUS Clause    : (a1_20 ∨ a2_20 ∨ b0 ∨ ¬c0 ∨ d1_0)  [len=5, orbit=1]
  MUS Minimal   : YES (drop a1_20 → SAT, drop a2_20 → SAT, drop b0 → SAT, drop d1_0 → SAT, drop ~c0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/196 false negatives (blake3G calls with my[20]=k20=0 across 48 H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL encoders whenever my[20]=net_carry20=0 to propagate a2[20] across the rotr12 wrap in 1 BCP step. Clause: (a1_20 ∨ a2_20 ∨ b0 ∨ ¬c0 ∨ d1_0) — C99 0-FN guard: `if (!(a1_20 || a2_20 || b0 || !c0 || d1_0)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_blake3_rot12_seam_a2_02_bool_core
    (c0 : Bool) (d1_0 : Bool) (b0 : Bool) (a1_20 : Bool) (a2_20 : Bool)
    (hc0 : (a2_20 == (((a1_20 ^^ b0) ^^ c0) ^^ d1_0)) = true)
    (hf_a1_20 : a1_20 = false)
    (hf_a2_20 : a2_20 = false)
    (hf_b0 : b0 = false)
    (hf_c0 : c0 = true)
    (hf_d1_0 : d1_0 = false) : False := by
  subst hf_a1_20
  subst hf_a2_20
  subst hf_b0
  subst hf_c0
  subst hf_d1_0
  exact Bool.noConfusion hc0
theorem mus_blake3_rot12_seam_a2_02
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32) (my : BitVec 32)
    (hmy20 : my.getLsbD 20 = false)
    (hk20 : (BitVec.carry 20 (b3_a1 a b mx) (b3_b1 a b c d mx) false ^^ BitVec.carry 20 (b3_a1 a b mx + b3_b1 a b c d mx) my false) = false)
    (hf_a1_20 : (b3_a1 a b mx).getLsbD 20 = false)
    (hf_a2_20 : (b3_a2 a b c d mx my).getLsbD 20 = false)
    (hf_b0 : b.getLsbD 0 = false)
    (hf_c0 : c.getLsbD 0 = true)
    (hf_d1_0 : (b3_d1 a b d mx).getLsbD 0 = false) : False := by
  exact mus_blake3_rot12_seam_a2_02_bool_core (c.getLsbD 0) ((b3_d1 a b d mx).getLsbD 0) (b.getLsbD 0) ((b3_a1 a b mx).getLsbD 20) ((b3_a2 a b c d mx my).getLsbD 20) (b3_rot12_seam_cf_bool a b c d mx my hmy20 hk20) hf_a1_20 hf_a2_20 hf_b0 hf_c0 hf_d1_0
#print axioms mus_blake3_rot12_seam_a2_02

/-
  Theorem `mus_blake3_rot8_seam_c2_01` — BLAKE3 G-Function rotr8 Carry-Free Seam (a1[0],b1[0],my[0],d1[0],c1[24]→c2[24])
  Group         : BLAKE3 G-ROT8 Seam (a2[0]→c2[24])
  MUS Clause    : (a1_0 ∨ b1_0 ∨ c1_24 ∨ c2_24 ∨ d1_0 ∨ ¬my0)  [len=6, orbit=1]
  MUS Minimal   : YES (drop a1_0 → SAT, drop b1_0 → SAT, drop c1_24 → SAT, drop c2_24 → SAT, drop d1_0 → SAT, drop ~my0 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/379 false negatives (blake3G calls with c1[23]=carry23=0 across 48 H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL encoders whenever c1[23]=carry23=0 to propagate c2[24] across the rotr8 wrap in 1 BCP step. Clause: (a1_0 ∨ b1_0 ∨ c1_24 ∨ c2_24 ∨ d1_0 ∨ ¬my0) — C99 0-FN guard: `if (!(a1_0 || b1_0 || c1_24 || c2_24 || d1_0 || !my0)) continue;` (kills 1.56% per site, orbit=1, BCP unit-props=6/6).
-/
private theorem mus_blake3_rot8_seam_c2_01_bool_core
    (a1_0 : Bool) (b1_0 : Bool) (my0 : Bool) (d1_0 : Bool) (c1_24 : Bool) (c2_24 : Bool)
    (hc0 : (c2_24 == ((((c1_24 ^^ d1_0) ^^ a1_0) ^^ b1_0) ^^ my0)) = true)
    (hf_a1_0 : a1_0 = false)
    (hf_b1_0 : b1_0 = false)
    (hf_c1_24 : c1_24 = false)
    (hf_c2_24 : c2_24 = false)
    (hf_d1_0 : d1_0 = false)
    (hf_my0 : my0 = true) : False := by
  subst hf_a1_0
  subst hf_b1_0
  subst hf_c1_24
  subst hf_c2_24
  subst hf_d1_0
  subst hf_my0
  exact Bool.noConfusion hc0
theorem mus_blake3_rot8_seam_c2_01
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32) (my : BitVec 32)
    (hc23 : (b3_c1 a b c d mx).getLsbD 23 = false)
    (hk23 : BitVec.carry 23 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false)
    (hf_a1_0 : (b3_a1 a b mx).getLsbD 0 = false)
    (hf_b1_0 : (b3_b1 a b c d mx).getLsbD 0 = false)
    (hf_c1_24 : (b3_c1 a b c d mx).getLsbD 24 = false)
    (hf_c2_24 : (b3_c2 a b c d mx my).getLsbD 24 = false)
    (hf_d1_0 : (b3_d1 a b d mx).getLsbD 0 = false)
    (hf_my0 : my.getLsbD 0 = true) : False := by
  exact mus_blake3_rot8_seam_c2_01_bool_core ((b3_a1 a b mx).getLsbD 0) ((b3_b1 a b c d mx).getLsbD 0) (my.getLsbD 0) ((b3_d1 a b d mx).getLsbD 0) ((b3_c1 a b c d mx).getLsbD 24) ((b3_c2 a b c d mx my).getLsbD 24) (b3_rot8_seam_cf_bool a b c d mx my hc23 hk23) hf_a1_0 hf_b1_0 hf_c1_24 hf_c2_24 hf_d1_0 hf_my0
#print axioms mus_blake3_rot8_seam_c2_01

/-
  Theorem `mus_blake3_rot8_seam_c2_02` — BLAKE3 G-Function rotr8 Carry-Free Seam (a1[0],b1[0],my[0],d1[0],c1[24]→c2[24])
  Group         : BLAKE3 G-ROT8 Seam (a2[0]→c2[24])
  MUS Clause    : (a1_0 ∨ b1_0 ∨ c1_24 ∨ c2_24 ∨ ¬d1_0 ∨ my0)  [len=6, orbit=1]
  MUS Minimal   : YES (drop a1_0 → SAT, drop b1_0 → SAT, drop c1_24 → SAT, drop c2_24 → SAT, drop my0 → SAT, drop ~d1_0 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/379 false negatives (blake3G calls with c1[23]=carry23=0 across 48 H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL encoders whenever c1[23]=carry23=0 to propagate c2[24] across the rotr8 wrap in 1 BCP step. Clause: (a1_0 ∨ b1_0 ∨ c1_24 ∨ c2_24 ∨ ¬d1_0 ∨ my0) — C99 0-FN guard: `if (!(a1_0 || b1_0 || c1_24 || c2_24 || !d1_0 || my0)) continue;` (kills 1.56% per site, orbit=1, BCP unit-props=6/6).
-/
private theorem mus_blake3_rot8_seam_c2_02_bool_core
    (a1_0 : Bool) (b1_0 : Bool) (my0 : Bool) (d1_0 : Bool) (c1_24 : Bool) (c2_24 : Bool)
    (hc0 : (c2_24 == ((((c1_24 ^^ d1_0) ^^ a1_0) ^^ b1_0) ^^ my0)) = true)
    (hf_a1_0 : a1_0 = false)
    (hf_b1_0 : b1_0 = false)
    (hf_c1_24 : c1_24 = false)
    (hf_c2_24 : c2_24 = false)
    (hf_d1_0 : d1_0 = true)
    (hf_my0 : my0 = false) : False := by
  subst hf_a1_0
  subst hf_b1_0
  subst hf_c1_24
  subst hf_c2_24
  subst hf_d1_0
  subst hf_my0
  exact Bool.noConfusion hc0
theorem mus_blake3_rot8_seam_c2_02
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32) (my : BitVec 32)
    (hc23 : (b3_c1 a b c d mx).getLsbD 23 = false)
    (hk23 : BitVec.carry 23 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false)
    (hf_a1_0 : (b3_a1 a b mx).getLsbD 0 = false)
    (hf_b1_0 : (b3_b1 a b c d mx).getLsbD 0 = false)
    (hf_c1_24 : (b3_c1 a b c d mx).getLsbD 24 = false)
    (hf_c2_24 : (b3_c2 a b c d mx my).getLsbD 24 = false)
    (hf_d1_0 : (b3_d1 a b d mx).getLsbD 0 = true)
    (hf_my0 : my.getLsbD 0 = false) : False := by
  exact mus_blake3_rot8_seam_c2_02_bool_core ((b3_a1 a b mx).getLsbD 0) ((b3_b1 a b c d mx).getLsbD 0) (my.getLsbD 0) ((b3_d1 a b d mx).getLsbD 0) ((b3_c1 a b c d mx).getLsbD 24) ((b3_c2 a b c d mx my).getLsbD 24) (b3_rot8_seam_cf_bool a b c d mx my hc23 hk23) hf_a1_0 hf_b1_0 hf_c1_24 hf_c2_24 hf_d1_0 hf_my0
#print axioms mus_blake3_rot8_seam_c2_02

/-
  Theorem `mus_blake3_rot7_seam_b2_24_01` — BLAKE3 G-Function rotr7 Output Seam (c2 Carry30→31 → b2[24])
  Group         : BLAKE3 G-ROT7 Output Seam (30→31→24)
  MUS Clause    : (b1_31 ∨ b2_24 ∨ c1_30 ∨ c1_31 ∨ ¬d2_31)  [len=5, orbit=1]
  MUS Minimal   : YES (drop b1_31 → SAT, drop b2_24 → SAT, drop c1_30 → SAT, drop c1_31 → SAT, drop ~d2_31 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/634 false negatives (blake3G calls with carry30(c1,d2)=0 across 48 H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL encoders whenever carry30(c1,d2)=0 to link c1[30..31], d2[30..31], and b1[31] directly to output b2[24] across rotr7! Clause: (b1_31 ∨ b2_24 ∨ c1_30 ∨ c1_31 ∨ ¬d2_31) — C99 0-FN guard: `if (!(b1_31 || b2_24 || c1_30 || c1_31 || !d2_31)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_blake3_rot7_seam_b2_24_01_bool_core
    (b1_31 : Bool) (c1_31 : Bool) (d2_31 : Bool) (c1_30 : Bool) (d2_30 : Bool) (b2_24 : Bool)
    (hc0 : (b2_24 == (((b1_31 ^^ c1_31) ^^ d2_31) ^^ (c1_30 && d2_30))) = true)
    (hf_b1_31 : b1_31 = false)
    (hf_b2_24 : b2_24 = false)
    (hf_c1_30 : c1_30 = false)
    (hf_c1_31 : c1_31 = false)
    (hf_d2_31 : d2_31 = true) : False := by
  subst hf_b1_31
  subst hf_b2_24
  subst hf_c1_30
  subst hf_c1_31
  subst hf_d2_31
  cases d2_30 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_blake3_rot7_seam_b2_24_01
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32) (my : BitVec 32)
    (hk30 : BitVec.carry 30 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false)
    (hf_b1_31 : (b3_b1 a b c d mx).getLsbD 31 = false)
    (hf_b2_24 : (b3_b2 a b c d mx my).getLsbD 24 = false)
    (hf_c1_30 : (b3_c1 a b c d mx).getLsbD 30 = false)
    (hf_c1_31 : (b3_c1 a b c d mx).getLsbD 31 = false)
    (hf_d2_31 : (b3_d2 a b c d mx my).getLsbD 31 = true) : False := by
  exact mus_blake3_rot7_seam_b2_24_01_bool_core ((b3_b1 a b c d mx).getLsbD 31) ((b3_c1 a b c d mx).getLsbD 31) ((b3_d2 a b c d mx my).getLsbD 31) ((b3_c1 a b c d mx).getLsbD 30) ((b3_d2 a b c d mx my).getLsbD 30) ((b3_b2 a b c d mx my).getLsbD 24) (b3_rot7_seam_k0_bool a b c d mx my hk30) hf_b1_31 hf_b2_24 hf_c1_30 hf_c1_31 hf_d2_31
#print axioms mus_blake3_rot7_seam_b2_24_01

/-
  Theorem `mus_blake3_rot7_seam_b2_24_02` — BLAKE3 G-Function rotr7 Output Seam (c2 Carry30→31 → b2[24])
  Group         : BLAKE3 G-ROT7 Output Seam (30→31→24)
  MUS Clause    : (b1_31 ∨ b2_24 ∨ c1_30 ∨ ¬c1_31 ∨ d2_31)  [len=5, orbit=1]
  MUS Minimal   : YES (drop b1_31 → SAT, drop b2_24 → SAT, drop c1_30 → SAT, drop d2_31 → SAT, drop ~c1_31 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/634 false negatives (blake3G calls with carry30(c1,d2)=0 across 48 H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL encoders whenever carry30(c1,d2)=0 to link c1[30..31], d2[30..31], and b1[31] directly to output b2[24] across rotr7! Clause: (b1_31 ∨ b2_24 ∨ c1_30 ∨ ¬c1_31 ∨ d2_31) — C99 0-FN guard: `if (!(b1_31 || b2_24 || c1_30 || !c1_31 || d2_31)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_blake3_rot7_seam_b2_24_02_bool_core
    (b1_31 : Bool) (c1_31 : Bool) (d2_31 : Bool) (c1_30 : Bool) (d2_30 : Bool) (b2_24 : Bool)
    (hc0 : (b2_24 == (((b1_31 ^^ c1_31) ^^ d2_31) ^^ (c1_30 && d2_30))) = true)
    (hf_b1_31 : b1_31 = false)
    (hf_b2_24 : b2_24 = false)
    (hf_c1_30 : c1_30 = false)
    (hf_c1_31 : c1_31 = true)
    (hf_d2_31 : d2_31 = false) : False := by
  subst hf_b1_31
  subst hf_b2_24
  subst hf_c1_30
  subst hf_c1_31
  subst hf_d2_31
  cases d2_30 with
  | false =>
    exact Bool.noConfusion hc0
  | true =>
    exact Bool.noConfusion hc0
theorem mus_blake3_rot7_seam_b2_24_02
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32) (my : BitVec 32)
    (hk30 : BitVec.carry 30 (b3_c1 a b c d mx) (b3_d2 a b c d mx my) false = false)
    (hf_b1_31 : (b3_b1 a b c d mx).getLsbD 31 = false)
    (hf_b2_24 : (b3_b2 a b c d mx my).getLsbD 24 = false)
    (hf_c1_30 : (b3_c1 a b c d mx).getLsbD 30 = false)
    (hf_c1_31 : (b3_c1 a b c d mx).getLsbD 31 = true)
    (hf_d2_31 : (b3_d2 a b c d mx my).getLsbD 31 = false) : False := by
  exact mus_blake3_rot7_seam_b2_24_02_bool_core ((b3_b1 a b c d mx).getLsbD 31) ((b3_c1 a b c d mx).getLsbD 31) ((b3_d2 a b c d mx my).getLsbD 31) ((b3_c1 a b c d mx).getLsbD 30) ((b3_d2 a b c d mx my).getLsbD 30) ((b3_b2 a b c d mx my).getLsbD 24) (b3_rot7_seam_k0_bool a b c d mx my hk30) hf_b1_31 hf_b2_24 hf_c1_30 hf_c1_31 hf_d2_31
#print axioms mus_blake3_rot7_seam_b2_24_02

/-
  Theorem `mus_blake3_r0c2c3_msb31_k1_01` — BLAKE3 R0_Col G2/G3 (m[4..7]) MSB31 Carry Propagation Lock (c[30]=0, k30=1)
  Group         : BLAKE3 R0_Col G2/G3 MSB31 (c30=0, k30=1)
  MUS Clause    : (a1_14 ∨ a1_15 ∨ c1_31 ∨ c31 ∨ d14 ∨ ¬d15)  [len=6, orbit=2]
  MUS Minimal   : YES (drop a1_14 → SAT, drop a1_15 → SAT, drop c1_31 → SAT, drop c31 → SAT, drop d14 → SAT, drop ~d15 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/70 false negatives (70/96 zero-diff R0_C2/R0_C3 calls (c[30]=0, carry30=1) across 48 H204b witnesses)
  Practical Use : Inject at R0_Col G2 (m[4,5]) & G3 (m[6,7]) in BLAKE3 r=3 CDCL encodings (c[30]=IV[2..3][30]=0!) whenever carry30=1 to couple (d[14], a1[14], c[31], d[15], a1[15]) straight to c1[31]! Clause: (a1_14 ∨ a1_15 ∨ c1_31 ∨ c31 ∨ d14 ∨ ¬d15) — C99 0-FN guard: `if (!(a1_14 || a1_15 || c1_31 || c31 || d14 || !d15)) continue;` (kills 1.56% per site, orbit=2, BCP unit-props=6/6).
-/
private theorem mus_blake3_r0c2c3_msb31_k1_01_bool_core
    (c31 : Bool) (d15 : Bool) (a1_15 : Bool) (d14 : Bool) (a1_14 : Bool) (c1_31 : Bool)
    (hc0 : (c1_31 == ((((c31 ^^ d15) ^^ a1_15) ^^ d14) ^^ a1_14)) = true)
    (hf_a1_14 : a1_14 = false)
    (hf_a1_15 : a1_15 = false)
    (hf_c1_31 : c1_31 = false)
    (hf_c31 : c31 = false)
    (hf_d14 : d14 = false)
    (hf_d15 : d15 = true) : False := by
  subst hf_a1_14
  subst hf_a1_15
  subst hf_c1_31
  subst hf_c31
  subst hf_d14
  subst hf_d15
  exact Bool.noConfusion hc0
theorem mus_blake3_r0c2c3_msb31_k1_01
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32)
    (hc30 : c.getLsbD 30 = false)
    (hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = true)
    (hf_a1_14 : (b3_a1 a b mx).getLsbD 14 = false)
    (hf_a1_15 : (b3_a1 a b mx).getLsbD 15 = false)
    (hf_c1_31 : (b3_c1 a b c d mx).getLsbD 31 = false)
    (hf_c31 : c.getLsbD 31 = false)
    (hf_d14 : d.getLsbD 14 = false)
    (hf_d15 : d.getLsbD 15 = true) : False := by
  exact mus_blake3_r0c2c3_msb31_k1_01_bool_core (c.getLsbD 31) (d.getLsbD 15) ((b3_a1 a b mx).getLsbD 15) (d.getLsbD 14) ((b3_a1 a b mx).getLsbD 14) ((b3_c1 a b c d mx).getLsbD 31) (b3_r0c2c3_msb31_c0k1_bool a b c d mx hc30 hk30) hf_a1_14 hf_a1_15 hf_c1_31 hf_c31 hf_d14 hf_d15
#print axioms mus_blake3_r0c2c3_msb31_k1_01

/-
  Theorem `mus_blake3_r0c2c3_msb31_k1_02` — BLAKE3 R0_Col G2/G3 (m[4..7]) MSB31 Carry Propagation Lock (c[30]=0, k30=1)
  Group         : BLAKE3 R0_Col G2/G3 MSB31 (c30=0, k30=1)
  MUS Clause    : (a1_14 ∨ a1_15 ∨ c1_31 ∨ c31 ∨ ¬d14 ∨ d15)  [len=6, orbit=2]
  MUS Minimal   : YES (drop a1_14 → SAT, drop a1_15 → SAT, drop c1_31 → SAT, drop c31 → SAT, drop d15 → SAT, drop ~d14 → SAT)
  BCP Power     : 6/6 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 1.56% of naive local assignments per site
  0-FN Check    : 0/70 false negatives (70/96 zero-diff R0_C2/R0_C3 calls (c[30]=0, carry30=1) across 48 H204b witnesses)
  Practical Use : Inject at R0_Col G2 (m[4,5]) & G3 (m[6,7]) in BLAKE3 r=3 CDCL encodings (c[30]=IV[2..3][30]=0!) whenever carry30=1 to couple (d[14], a1[14], c[31], d[15], a1[15]) straight to c1[31]! Clause: (a1_14 ∨ a1_15 ∨ c1_31 ∨ c31 ∨ ¬d14 ∨ d15) — C99 0-FN guard: `if (!(a1_14 || a1_15 || c1_31 || c31 || !d14 || d15)) continue;` (kills 1.56% per site, orbit=2, BCP unit-props=6/6).
-/
private theorem mus_blake3_r0c2c3_msb31_k1_02_bool_core
    (c31 : Bool) (d15 : Bool) (a1_15 : Bool) (d14 : Bool) (a1_14 : Bool) (c1_31 : Bool)
    (hc0 : (c1_31 == ((((c31 ^^ d15) ^^ a1_15) ^^ d14) ^^ a1_14)) = true)
    (hf_a1_14 : a1_14 = false)
    (hf_a1_15 : a1_15 = false)
    (hf_c1_31 : c1_31 = false)
    (hf_c31 : c31 = false)
    (hf_d14 : d14 = true)
    (hf_d15 : d15 = false) : False := by
  subst hf_a1_14
  subst hf_a1_15
  subst hf_c1_31
  subst hf_c31
  subst hf_d14
  subst hf_d15
  exact Bool.noConfusion hc0
theorem mus_blake3_r0c2c3_msb31_k1_02
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32)
    (hc30 : c.getLsbD 30 = false)
    (hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = true)
    (hf_a1_14 : (b3_a1 a b mx).getLsbD 14 = false)
    (hf_a1_15 : (b3_a1 a b mx).getLsbD 15 = false)
    (hf_c1_31 : (b3_c1 a b c d mx).getLsbD 31 = false)
    (hf_c31 : c.getLsbD 31 = false)
    (hf_d14 : d.getLsbD 14 = true)
    (hf_d15 : d.getLsbD 15 = false) : False := by
  exact mus_blake3_r0c2c3_msb31_k1_02_bool_core (c.getLsbD 31) (d.getLsbD 15) ((b3_a1 a b mx).getLsbD 15) (d.getLsbD 14) ((b3_a1 a b mx).getLsbD 14) ((b3_c1 a b c d mx).getLsbD 31) (b3_r0c2c3_msb31_c0k1_bool a b c d mx hc30 hk30) hf_a1_14 hf_a1_15 hf_c1_31 hf_c31 hf_d14 hf_d15
#print axioms mus_blake3_r0c2c3_msb31_k1_02

/-
  Theorem `mus_blake3_r0c2c3_msb31_k0_01` — BLAKE3 R0_Col G2/G3 (m[4..7]) MSB31 Carry-0 Lock (c[30]=0, k30=0)
  Group         : BLAKE3 R0_Col G2/G3 MSB31 (c30=0, k30=0)
  MUS Clause    : (a1_15 ∨ c1_31 ∨ c31 ∨ ¬d15)  [len=4, orbit=2]
  MUS Minimal   : YES (drop a1_15 → SAT, drop c1_31 → SAT, drop c31 → SAT, drop ~d15 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/26 false negatives (26/96 zero-diff R0_C2/R0_C3 calls (c[30]=0, carry30=0) across 48 H204b witnesses)
  Practical Use : Inject at R0_Col G2 (m[4,5]) & G3 (m[6,7]) in BLAKE3 r=3 CDCL encodings whenever carry30=0 to force c1[31] = c[31]^d[15]^a1[15] in 1 BCP step. Clause: (a1_15 ∨ c1_31 ∨ c31 ∨ ¬d15) — C99 0-FN guard: `if (!(a1_15 || c1_31 || c31 || !d15)) continue;` (kills 6.25% per site, orbit=2, BCP unit-props=4/4).
-/
private theorem mus_blake3_r0c2c3_msb31_k0_01_bool_core
    (c31 : Bool) (d15 : Bool) (a1_15 : Bool) (c1_31 : Bool)
    (hc0 : (c1_31 == ((c31 ^^ d15) ^^ a1_15)) = true)
    (hf_a1_15 : a1_15 = false)
    (hf_c1_31 : c1_31 = false)
    (hf_c31 : c31 = false)
    (hf_d15 : d15 = true) : False := by
  subst hf_a1_15
  subst hf_c1_31
  subst hf_c31
  subst hf_d15
  exact Bool.noConfusion hc0
theorem mus_blake3_r0c2c3_msb31_k0_01
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32)
    (hc30 : c.getLsbD 30 = false)
    (hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = false)
    (hf_a1_15 : (b3_a1 a b mx).getLsbD 15 = false)
    (hf_c1_31 : (b3_c1 a b c d mx).getLsbD 31 = false)
    (hf_c31 : c.getLsbD 31 = false)
    (hf_d15 : d.getLsbD 15 = true) : False := by
  exact mus_blake3_r0c2c3_msb31_k0_01_bool_core (c.getLsbD 31) (d.getLsbD 15) ((b3_a1 a b mx).getLsbD 15) ((b3_c1 a b c d mx).getLsbD 31) (b3_r0c2c3_msb31_c0k0_bool a b c d mx hc30 hk30) hf_a1_15 hf_c1_31 hf_c31 hf_d15
#print axioms mus_blake3_r0c2c3_msb31_k0_01

/-
  Theorem `mus_blake3_r0c2c3_msb31_k0_02` — BLAKE3 R0_Col G2/G3 (m[4..7]) MSB31 Carry-0 Lock (c[30]=0, k30=0)
  Group         : BLAKE3 R0_Col G2/G3 MSB31 (c30=0, k30=0)
  MUS Clause    : (a1_15 ∨ c1_31 ∨ ¬c31 ∨ d15)  [len=4, orbit=2]
  MUS Minimal   : YES (drop a1_15 → SAT, drop c1_31 → SAT, drop d15 → SAT, drop ~c31 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/26 false negatives (26/96 zero-diff R0_C2/R0_C3 calls (c[30]=0, carry30=0) across 48 H204b witnesses)
  Practical Use : Inject at R0_Col G2 (m[4,5]) & G3 (m[6,7]) in BLAKE3 r=3 CDCL encodings whenever carry30=0 to force c1[31] = c[31]^d[15]^a1[15] in 1 BCP step. Clause: (a1_15 ∨ c1_31 ∨ ¬c31 ∨ d15) — C99 0-FN guard: `if (!(a1_15 || c1_31 || !c31 || d15)) continue;` (kills 6.25% per site, orbit=2, BCP unit-props=4/4).
-/
private theorem mus_blake3_r0c2c3_msb31_k0_02_bool_core
    (c31 : Bool) (d15 : Bool) (a1_15 : Bool) (c1_31 : Bool)
    (hc0 : (c1_31 == ((c31 ^^ d15) ^^ a1_15)) = true)
    (hf_a1_15 : a1_15 = false)
    (hf_c1_31 : c1_31 = false)
    (hf_c31 : c31 = true)
    (hf_d15 : d15 = false) : False := by
  subst hf_a1_15
  subst hf_c1_31
  subst hf_c31
  subst hf_d15
  exact Bool.noConfusion hc0
theorem mus_blake3_r0c2c3_msb31_k0_02
    (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) (d : BitVec 32) (mx : BitVec 32)
    (hc30 : c.getLsbD 30 = false)
    (hk30 : BitVec.carry 30 c (b3_d1 a b d mx) false = false)
    (hf_a1_15 : (b3_a1 a b mx).getLsbD 15 = false)
    (hf_c1_31 : (b3_c1 a b c d mx).getLsbD 31 = false)
    (hf_c31 : c.getLsbD 31 = true)
    (hf_d15 : d.getLsbD 15 = false) : False := by
  exact mus_blake3_r0c2c3_msb31_k0_02_bool_core (c.getLsbD 31) (d.getLsbD 15) ((b3_a1 a b mx).getLsbD 15) ((b3_c1 a b c d mx).getLsbD 31) (b3_r0c2c3_msb31_c0k0_bool a b c d mx hc30 hk30) hf_a1_15 hf_c1_31 hf_c31 hf_d15
#print axioms mus_blake3_r0c2c3_msb31_k0_02

/-
  Theorem `mus_blake3_r0d6_shared_a1_carry_01` — BLAKE3 R0_Col G2/G3→R0_Diag D6 Shared-a1 Zero-Δa2 Carry Lock
  Group         : BLAKE3 R0_Diag D6 Shared-a1 Carry (b→b+1)
  MUS Clause    : (kL0 ∨ kR0 ∨ ¬tL1 ∨ tR1)  [len=4, orbit=31]
  MUS Minimal   : YES (drop kL0 → SAT, drop kR0 → SAT, drop tR1 → SAT, drop ~tL1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1488 false negatives (R0_D6 shared-a1 zero-da2 bit-pair sites across 48 H204b witnesses)
  Practical Use : Inject at R0_Diag D6 (and any BLAKE3 G-step with shared a1, zero Δa2[i..i+1]) to unit-propagate Δ(b1+my) carry across bits i→i+1. Clause: (kL0 ∨ kR0 ∨ ¬tL1 ∨ tR1) — C99 0-FN guard: `if (!(kL0 || kR0 || !tL1 || tR1)) continue;` (kills 6.25% per site, orbit=31, BCP unit-props=4/4).
-/
private theorem mus_blake3_r0d6_shared_a1_carry_01_bool_core
    (u0 : Bool) (tL0 : Bool) (tR0 : Bool) (kL0 : Bool) (kR0 : Bool) (u1 : Bool) (tL1 : Bool) (tR1 : Bool)
    (hc0 : (((u0 ^^ tL0) ^^ kL0) == ((u0 ^^ tR0) ^^ kR0)) = true)
    (hc1 : (((u1 ^^ tL1) ^^ (((u0 && tL0) || (u0 && kL0)) || (tL0 && kL0))) == ((u1 ^^ tR1) ^^ (((u0 && tR0) || (u0 && kR0)) || (tR0 && kR0)))) = true)
    (hf_kL0 : kL0 = false)
    (hf_kR0 : kR0 = false)
    (hf_tL1 : tL1 = true)
    (hf_tR1 : tR1 = false) : False := by
  subst hf_kL0
  subst hf_kR0
  subst hf_tL1
  subst hf_tR1
  cases tL0 with
  | false =>
    cases tR0 with
    | false =>
      cases u0 with
      | false =>
        cases u1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
      | true =>
        cases u1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
    | true =>
      cases u0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
  | true =>
    cases tR0 with
    | false =>
      cases u0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases u0 with
      | false =>
        cases u1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
      | true =>
        cases u1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
theorem mus_blake3_r0d6_shared_a1_carry_01
    (a1 : BitVec 32) (tL : BitVec 32) (tR : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (h0 : (a1 + tL).getLsbD i = (a1 + tR).getLsbD i)
    (h1 : (a1 + tL).getLsbD (i + 1) = (a1 + tR).getLsbD (i + 1))
    (hf_kL0 : BitVec.carry i a1 tL false = false)
    (hf_kR0 : BitVec.carry i a1 tR false = false)
    (hf_tL1 : tL.getLsbD (i + 1) = true)
    (hf_tR1 : tR.getLsbD (i + 1) = false) : False := by
  exact mus_blake3_r0d6_shared_a1_carry_01_bool_core (a1.getLsbD i) (tL.getLsbD i) (tR.getLsbD i) (BitVec.carry i a1 tL false) (BitVec.carry i a1 tR false) (a1.getLsbD (i + 1)) (tL.getLsbD (i + 1)) (tR.getLsbD (i + 1)) (b3_shared_u_eq0_bool a1 tL tR i (Nat.lt_of_succ_lt hi) h0) (b3_shared_u_eq1_bool a1 tL tR i hi h1) hf_kL0 hf_kR0 hf_tL1 hf_tR1
#print axioms mus_blake3_r0d6_shared_a1_carry_01

/-
  Theorem `mus_blake3_r0d6_shared_a1_carry_02` — BLAKE3 R0_Col G2/G3→R0_Diag D6 Shared-a1 Zero-Δa2 Carry Lock
  Group         : BLAKE3 R0_Diag D6 Shared-a1 Carry (b→b+1)
  MUS Clause    : (kL0 ∨ ¬tL0 ∨ tL1 ∨ ¬tR1)  [len=4, orbit=31]
  MUS Minimal   : YES (drop kL0 → SAT, drop tL1 → SAT, drop ~tL0 → SAT, drop ~tR1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1488 false negatives (R0_D6 shared-a1 zero-da2 bit-pair sites across 48 H204b witnesses)
  Practical Use : Inject at R0_Diag D6 (and any BLAKE3 G-step with shared a1, zero Δa2[i..i+1]) to unit-propagate Δ(b1+my) carry across bits i→i+1. Clause: (kL0 ∨ ¬tL0 ∨ tL1 ∨ ¬tR1) — C99 0-FN guard: `if (!(kL0 || !tL0 || tL1 || !tR1)) continue;` (kills 6.25% per site, orbit=31, BCP unit-props=4/4).
-/
private theorem mus_blake3_r0d6_shared_a1_carry_02_bool_core
    (u0 : Bool) (tL0 : Bool) (tR0 : Bool) (kL0 : Bool) (kR0 : Bool) (u1 : Bool) (tL1 : Bool) (tR1 : Bool)
    (hc0 : (((u0 ^^ tL0) ^^ kL0) == ((u0 ^^ tR0) ^^ kR0)) = true)
    (hc1 : (((u1 ^^ tL1) ^^ (((u0 && tL0) || (u0 && kL0)) || (tL0 && kL0))) == ((u1 ^^ tR1) ^^ (((u0 && tR0) || (u0 && kR0)) || (tR0 && kR0)))) = true)
    (hf_kL0 : kL0 = false)
    (hf_tL0 : tL0 = true)
    (hf_tL1 : tL1 = false)
    (hf_tR1 : tR1 = true) : False := by
  subst hf_kL0
  subst hf_tL0
  subst hf_tL1
  subst hf_tR1
  cases kR0 with
  | false =>
    cases tR0 with
    | false =>
      cases u0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases u0 with
      | false =>
        cases u1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
      | true =>
        cases u1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
  | true =>
    cases tR0 with
    | false =>
      cases u0 with
      | false =>
        cases u1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
      | true =>
        cases u1 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc1
    | true =>
      cases u0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
theorem mus_blake3_r0d6_shared_a1_carry_02
    (a1 : BitVec 32) (tL : BitVec 32) (tR : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (h0 : (a1 + tL).getLsbD i = (a1 + tR).getLsbD i)
    (h1 : (a1 + tL).getLsbD (i + 1) = (a1 + tR).getLsbD (i + 1))
    (hf_kL0 : BitVec.carry i a1 tL false = false)
    (hf_tL0 : tL.getLsbD i = true)
    (hf_tL1 : tL.getLsbD (i + 1) = false)
    (hf_tR1 : tR.getLsbD (i + 1) = true) : False := by
  exact mus_blake3_r0d6_shared_a1_carry_02_bool_core (a1.getLsbD i) (tL.getLsbD i) (tR.getLsbD i) (BitVec.carry i a1 tL false) (BitVec.carry i a1 tR false) (a1.getLsbD (i + 1)) (tL.getLsbD (i + 1)) (tR.getLsbD (i + 1)) (b3_shared_u_eq0_bool a1 tL tR i (Nat.lt_of_succ_lt hi) h0) (b3_shared_u_eq1_bool a1 tL tR i hi h1) hf_kL0 hf_tL0 hf_tL1 hf_tR1
#print axioms mus_blake3_r0d6_shared_a1_carry_02

end AutoMinedSha3Polar0Blake3R1
