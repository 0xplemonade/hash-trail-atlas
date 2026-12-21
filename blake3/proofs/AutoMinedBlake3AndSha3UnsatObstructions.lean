/-
  AutoMinedBlake3AndSha3UnsatObstructions.lean
  Synthesized by unsat_to_lean4_factory.py (Automated UNSAT-Miner -> Pure-Kernel Lean 4 Factory)

  Frontiers:
    - BLAKE3 r=3 (G quarter-round add3 carry, rotation boundaries, hw2_k15_j3 R0_C1 / R1_C1 / R1_D4)
    - SHA-3-256 r=6/r=7 (chi_5 DDT=0, affine-coset linearization, 2-row ker(theta), R1 row-packing)
  Toolchain: leap lean AutoMinedBlake3AndSha3UnsatObstructions.lean
  Standards: 0 imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 ofReduceBool,
             0 custom axioms, explicit #print axioms on every headline theorem, zero heavy omega.

  Attribution:
    - Omer Goldzweig (@omergoldz): foundational BLAKE3 3-round {2,3,11,13} collision structure
    - Devon Jonte (devonjonte/hash-collision-frontier): BLAKE3 & SHA-3 frontier benchmarks
    - Zz-Crypt: SHA-3-256 r=6 leader (PR #1963)
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Lamb (@lamb356)
    - CyberAxe (@Jbenisek)
-/

namespace AutoMinedBlake3AndSha3Unsat

/-! ## 1. Pure-Kernel BLAKE3 & SHA-3 Primitives & Lifting Lemmas (0 imports) -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def blake3G (a b c d x y : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b + x
  let d1 := rotr32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := rotr32 (b ^^^ c1) 12
  let a2 := a1 + b1 + y
  let d2 := rotr32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotr32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

def rotr5 (x : BitVec 5) (n : Nat) : BitVec 5 :=
  (x >>> n) ||| (x <<< (5 - n))

def chi5 (a : BitVec 5) : BitVec 5 :=
  a ^^^ ((~~~(rotr5 a 1)) &&& (rotr5 a 2))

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

private theorem carry_succ_flat (x y : BitVec 32) (i : Nat) :
    BitVec.carry (i + 1) x y false =
      (((x.getLsbD i && y.getLsbD i) || (x.getLsbD i && BitVec.carry i x y false)) || (y.getLsbD i && BitVec.carry i x y false)) := by
  rw [BitVec.carry_succ, atLeastTwo_eq_or]

private theorem blake3_add3_hs (a b m c0 s : Bool) (hs : s = ((a ^^ b ^^ m) ^^ c0)) :
    (s == ((a ^^ b ^^ m) ^^ c0)) = true := bool_beq_of_eq hs

private theorem blake3_add3_ho0 (a b m c0 c1 o0 : Bool)
    (ho0 : o0 = (a.atLeastTwo b m ^^ ((a ^^ b ^^ m) && c0) ^^ c1)) :
    (o0 == (((((a && b) || (a && m)) || (b && m)) ^^ ((a ^^ b ^^ m) && c0)) ^^ c1)) = true := by
  rw [atLeastTwo_eq_or] at ho0; exact bool_beq_of_eq ho0

private theorem blake3_add3_ho1 (a b m c0 c1 o1 : Bool)
    (ho1 : o1 = (a.atLeastTwo b m).atLeastTwo ((a ^^ b ^^ m) && c0) c1) :
    (o1 == (((((((a && b) || (a && m)) || (b && m)) && ((a ^^ b ^^ m) && c0)) ||
             ((((a && b) || (a && m)) || (b && m)) && c1)) ||
             (((a ^^ b ^^ m) && c0) && c1)))) = true := by
  rw [atLeastTwo_eq_or, atLeastTwo_eq_or] at ho1; exact bool_beq_of_eq ho1

private theorem add_bit_eq_bool (x y : BitVec 32) (i : Nat) (hi : i < 32) :
    ((x + y).getLsbD i == (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y false)) = true :=
  bool_beq_of_eq (add_getLsbD_flat x y i hi)

private theorem add_bit_shared_r_bool (x yL yR : BitVec 32) (i : Nat) (hi : i < 32) (hy : yR = yL) :
    ((x + yR).getLsbD i == (x.getLsbD i ^^ yL.getLsbD i ^^ BitVec.carry i x yR false)) = true := by
  have h := add_getLsbD_flat x yR i hi; rw [hy] at h ⊢; exact bool_beq_of_eq h

private theorem add_bit_shared_l_bool (xL xR y : BitVec 32) (i : Nat) (hi : i < 32) (hx : xR = xL) :
    ((xR + y).getLsbD i == (xL.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i xR y false)) = true := by
  have h := add_getLsbD_flat xR y i hi; rw [hx] at h ⊢; exact bool_beq_of_eq h

private theorem add_succ_eq_bool (x y : BitVec 32) (i : Nat) (hi : i + 1 < 32) :
    ((x + y).getLsbD (i + 1) ==
     (x.getLsbD (i + 1) ^^ y.getLsbD (i + 1) ^^
      (((x.getLsbD i && y.getLsbD i) || (x.getLsbD i && BitVec.carry i x y false)) ||
       (y.getLsbD i && BitVec.carry i x y false)))) = true := by
  have h := add_getLsbD_flat x y (i + 1) hi; rw [carry_succ_flat] at h; exact bool_beq_of_eq h

private theorem add_succ_shared_r_bool (x yL yR : BitVec 32) (i : Nat) (hi : i + 1 < 32) (hy : yR = yL) :
    ((x + yR).getLsbD (i + 1) ==
     (x.getLsbD (i + 1) ^^ yL.getLsbD (i + 1) ^^
      (((x.getLsbD i && yL.getLsbD i) || (x.getLsbD i && BitVec.carry i x yR false)) ||
       (yL.getLsbD i && BitVec.carry i x yR false)))) = true := by
  have h := add_getLsbD_flat x yR (i + 1) hi
  rw [carry_succ_flat] at h
  have h' : (x + yR).getLsbD (i + 1) =
      (x.getLsbD (i + 1) ^^ yL.getLsbD (i + 1) ^^
       (((x.getLsbD i && yL.getLsbD i) || (x.getLsbD i && BitVec.carry i x yR false)) ||
        (yL.getLsbD i && BitVec.carry i x yR false))) := by
    simpa [hy] using h
  exact bool_beq_of_eq h'

private theorem add_succ_shared_l_bool (xL xR y : BitVec 32) (i : Nat) (hi : i + 1 < 32) (hx : xR = xL) :
    ((xR + y).getLsbD (i + 1) ==
     (xL.getLsbD (i + 1) ^^ y.getLsbD (i + 1) ^^
      (((xL.getLsbD i && y.getLsbD i) || (xL.getLsbD i && BitVec.carry i xR y false)) ||
       (y.getLsbD i && BitVec.carry i xR y false)))) = true := by
  have h := add_getLsbD_flat xR y (i + 1) hi
  rw [carry_succ_flat] at h
  have h' : (xR + y).getLsbD (i + 1) =
      (xL.getLsbD (i + 1) ^^ y.getLsbD (i + 1) ^^
       (((xL.getLsbD i && y.getLsbD i) || (xL.getLsbD i && BitVec.carry i xR y false)) ||
        (y.getLsbD i && BitVec.carry i xR y false))) := by
    simpa [hx] using h
  exact bool_beq_of_eq h'

private theorem add_bit_flip_shared_r_bool (xL xR yL yR : BitVec 32) (i : Nat) (hi : i < 32)
    (hy : yR = yL) (hf : (xR + yR).getLsbD i = !(xL + yL).getLsbD i) :
    ((!(xL + yL).getLsbD i) == (xR.getLsbD i ^^ yL.getLsbD i ^^ BitVec.carry i xR yR false)) = true := by
  rw [← hf]; exact add_bit_shared_r_bool xR yL yR i hi hy

private theorem add_succ_flip_shared_r_bool (xL xR yL yR : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hy : yR = yL) (hf : (xR + yR).getLsbD (i + 1) = !(xL + yL).getLsbD (i + 1)) :
    ((!(xL + yL).getLsbD (i + 1)) ==
     (xR.getLsbD (i + 1) ^^ yL.getLsbD (i + 1) ^^
      (((xR.getLsbD i && yL.getLsbD i) || (xR.getLsbD i && BitVec.carry i xR yR false)) ||
       (yL.getLsbD i && BitVec.carry i xR yR false)))) = true := by
  rw [← hf]; exact add_succ_shared_r_bool xR yL yR i hi hy

private theorem add_eq0_shared_r_bool (xL xR yL yR : BitVec 32) (i : Nat) (hi : i < 32)
    (hy : yR = yL) (heq : (xL + yL).getLsbD i = (xR + yR).getLsbD i) :
    ((xL.getLsbD i ^^ yL.getLsbD i ^^ BitVec.carry i xL yL false) ==
     (xR.getLsbD i ^^ yL.getLsbD i ^^ BitVec.carry i xR yR false)) = true := by
  rw [add_getLsbD_flat xL yL i hi, add_getLsbD_flat xR yR i hi] at heq
  rw [hy] at heq ⊢; exact bool_beq_of_eq heq

private theorem xor_mid_cancel_eq (a b m c1 c2 : Bool) (h : (a ^^ m ^^ c1) = (b ^^ m ^^ c2)) :
    (a ^^ c1) = (b ^^ c2) := by
  cases a <;> cases b <;> cases m <;> cases c1 <;> cases c2 <;> first | rfl | cases h

private theorem xor_mid_cancel_ne (a b m c1 c2 : Bool) (h : (a ^^ m ^^ c1) = !(b ^^ m ^^ c2)) :
    (a ^^ c1) = !(b ^^ c2) := by
  cases a <;> cases b <;> cases m <;> cases c1 <;> cases c2 <;> first | rfl | cases h

private theorem add_ne0_shared_r_bool (xL xR yL yR : BitVec 32) (i : Nat) (hi : i < 32)
    (hy : yR = yL) (hne : (xL + yL).getLsbD i = !(xR + yR).getLsbD i) :
    ((xL.getLsbD i ^^ yL.getLsbD i ^^ BitVec.carry i xL yL false) ==
     !(xR.getLsbD i ^^ yL.getLsbD i ^^ BitVec.carry i xR yR false)) = true := by
  rw [add_getLsbD_flat xL yL i hi, add_getLsbD_flat xR yR i hi] at hne
  rw [hy] at hne ⊢; exact bool_beq_of_eq hne

private theorem add_ne1_shared_r_bool (xL xR yL yR : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hy : yR = yL) (hne : (xL + yL).getLsbD (i + 1) = !(xR + yR).getLsbD (i + 1)) :
    ((xL.getLsbD (i + 1) ^^ (((xL.getLsbD i && yL.getLsbD i) || (xL.getLsbD i && BitVec.carry i xL yL false)) || (yL.getLsbD i && BitVec.carry i xL yL false))) ==
     !(xR.getLsbD (i + 1) ^^ (((xR.getLsbD i && yL.getLsbD i) || (xR.getLsbD i && BitVec.carry i xR yR false)) || (yL.getLsbD i && BitVec.carry i xR yR false)))) = true := by
  rw [add_getLsbD_flat xL yL (i + 1) hi, add_getLsbD_flat xR yR (i + 1) hi,
      carry_succ_flat, carry_succ_flat, hy] at hne
  have h := xor_mid_cancel_ne _ _ _ _ _ hne
  simpa [hy] using bool_beq_of_eq h

private theorem add_eq1_shared_r_bool (xL xR yL yR : BitVec 32) (i : Nat) (hi : i + 1 < 32)
    (hy : yR = yL) (heq : (xL + yL).getLsbD (i + 1) = (xR + yR).getLsbD (i + 1)) :
    ((xL.getLsbD (i + 1) ^^ (((xL.getLsbD i && yL.getLsbD i) || (xL.getLsbD i && BitVec.carry i xL yL false)) || (yL.getLsbD i && BitVec.carry i xL yL false))) ==
     (xR.getLsbD (i + 1) ^^ (((xR.getLsbD i && yL.getLsbD i) || (xR.getLsbD i && BitVec.carry i xR yR false)) || (yL.getLsbD i && BitVec.carry i xR yR false)))) = true := by
  rw [add_getLsbD_flat xL yL (i + 1) hi, add_getLsbD_flat xR yR (i + 1) hi,
      carry_succ_flat, carry_succ_flat, hy] at heq
  have h := xor_mid_cancel_eq _ _ _ _ _ heq
  simpa [hy] using bool_beq_of_eq h

private theorem rotr5_getLsbD (a : BitVec 5) (n i : Nat) (hn : n < 5) (hi : i < 5) :
    (rotr5 a n).getLsbD i = a.getLsbD ((i + n) % 5) := by
  unfold rotr5
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have hmatch : (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) := by
    match i, hi with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hnmatch : (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) := by
    match n, hn with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hmatch with rfl | rfl | rfl | rfl | rfl <;>
  rcases hnmatch with rfl | rfl | rfl | rfl | rfl <;>
  simp [BitVec.getLsbD_of_ge]

private theorem chi5_getLsbD (a : BitVec 5) (i : Nat) (hi : i < 5) :
    (chi5 a).getLsbD i = (a.getLsbD i ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) := by
  unfold chi5
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      rotr5_getLsbD a 1 i (by decide) hi, rotr5_getLsbD a 2 i (by decide) hi]
  have hd : decide (i < 5) = true := decide_eq_true hi
  rw [hd, Bool.true_and]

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
  rw [hm1, hm2] at h
  exact h

private theorem chi5_dx1f_bit_bool (a : BitVec 5) (i : Nat) (hi : i < 5) :
    ((chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD i ==
     ((a.getLsbD i ^^ ((!a.getLsbD ((i + 1) % 5)) && a.getLsbD ((i + 2) % 5))) ^^
      ((!a.getLsbD i) ^^ ((!(!a.getLsbD ((i + 1) % 5))) && (!a.getLsbD ((i + 2) % 5)))))) = true := by
  have h := chi5_diff_bit_bool a 0x1f#5 (chi5 a ^^^ chi5 (a ^^^ 0x1f#5)) i hi rfl
  have hbit : ∀ j, j < 5 → (0x1f#5 : BitVec 5).getLsbD j = true := by
    intro j hj
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [hbit i hi, hbit ((i + 1) % 5) (Nat.mod_lt _ (by decide)),
      hbit ((i + 2) % 5) (Nat.mod_lt _ (by decide)),
      Bool.xor_true, Bool.xor_true, Bool.xor_true] at h
  exact h

/-! ## 2. Auto-Mined Minimal UNSAT Core (MUS) Theorems -/

/-
  Theorem `mus_blake3_add3_carry_mus_01` — BLAKE3 3-Operand Add (a + b + m) Minimal Carry-Transition Obstruction
  Group         : Universal BLAKE3 add3 Carry (G-function)
  MUS Clause    : (a ∨ c1 ∨ ¬o1)  [len=3, orbit=32]
  MUS Minimal   : YES (drop a → SAT, drop c1 → SAT, drop ~o1 → SAT)
  BCP Power     : 3/3 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 12.50% of naive local assignments per site
  0-FN Check    : 0/4608 false negatives (R0_C1/R1_C1/R1_D4 add3 bit-slices across 48 verified H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL/SAT encodings (and C99 ARX DP tables) to propagate carry_out bits (o0, o1) directly from (a, b, m, c_in) without full 3-input adder decomposition. Clause: (a ∨ c1 ∨ ¬o1) — C99 0-FN guard: `if (!(a || c1 || !o1)) continue;` (kills 12.50% per site, orbit=32, BCP unit-props=3/3).
-/
private theorem mus_blake3_add3_carry_mus_01_bool_core
    (a : Bool) (b : Bool) (m : Bool) (c0 : Bool) (c1 : Bool) (s : Bool) (o0 : Bool) (o1 : Bool)
    (hc0 : (!(c0 && c1)) = true)
    (hc1 : (s == (((a ^^ b) ^^ m) ^^ c0)) = true)
    (hc2 : (o0 == (((((a && b) || (a && m)) || (b && m)) ^^ (((a ^^ b) ^^ m) && c0)) ^^ c1)) = true)
    (hc3 : (o1 == ((((((a && b) || (a && m)) || (b && m)) && (((a ^^ b) ^^ m) && c0)) || ((((a && b) || (a && m)) || (b && m)) && c1)) || ((((a ^^ b) ^^ m) && c0) && c1))) = true)
    (hf_a : a = false)
    (hf_c1 : c1 = false)
    (hf_o1 : o1 = true) : False := by
  subst hf_a
  subst hf_c1
  subst hf_o1
  cases b with
  | false =>
    cases c0 with
    | false =>
      cases m with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
    | true =>
      cases m with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
  | true =>
    cases c0 with
    | false =>
      cases m with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
    | true =>
      cases m with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
theorem mus_blake3_add3_carry_mus_01
    (a : Bool) (b : Bool) (m : Bool) (c0 : Bool) (c1 : Bool) (s : Bool) (o0 : Bool) (o1 : Bool)
    (hcv : !(c0 && c1) = true)
    (hs : s = ((a ^^ b ^^ m) ^^ c0))
    (ho0 : o0 = (a.atLeastTwo b m ^^ ((a ^^ b ^^ m) && c0) ^^ c1))
    (ho1 : o1 = (a.atLeastTwo b m).atLeastTwo ((a ^^ b ^^ m) && c0) c1)
    (hf_a : a = false)
    (hf_c1 : c1 = false)
    (hf_o1 : o1 = true) : False := by
  exact mus_blake3_add3_carry_mus_01_bool_core (a) (b) (m) (c0) (c1) (s) (o0) (o1) hcv (blake3_add3_hs a b m c0 s hs) (blake3_add3_ho0 a b m c0 c1 o0 ho0) (blake3_add3_ho1 a b m c0 c1 o1 ho1) hf_a hf_c1 hf_o1
#print axioms mus_blake3_add3_carry_mus_01

/-
  Theorem `mus_blake3_add3_carry_mus_02` — BLAKE3 3-Operand Add (a + b + m) Minimal Carry-Transition Obstruction
  Group         : Universal BLAKE3 add3 Carry (G-function)
  MUS Clause    : (a ∨ ¬c0 ∨ ¬o1)  [len=3, orbit=32]
  MUS Minimal   : YES (drop a → SAT, drop ~c0 → SAT, drop ~o1 → SAT)
  BCP Power     : 3/3 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 12.50% of naive local assignments per site
  0-FN Check    : 0/4608 false negatives (R0_C1/R1_C1/R1_D4 add3 bit-slices across 48 verified H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL/SAT encodings (and C99 ARX DP tables) to propagate carry_out bits (o0, o1) directly from (a, b, m, c_in) without full 3-input adder decomposition. Clause: (a ∨ ¬c0 ∨ ¬o1) — C99 0-FN guard: `if (!(a || !c0 || !o1)) continue;` (kills 12.50% per site, orbit=32, BCP unit-props=3/3).
-/
private theorem mus_blake3_add3_carry_mus_02_bool_core
    (a : Bool) (b : Bool) (m : Bool) (c0 : Bool) (c1 : Bool) (s : Bool) (o0 : Bool) (o1 : Bool)
    (hc0 : (!(c0 && c1)) = true)
    (hc1 : (s == (((a ^^ b) ^^ m) ^^ c0)) = true)
    (hc2 : (o0 == (((((a && b) || (a && m)) || (b && m)) ^^ (((a ^^ b) ^^ m) && c0)) ^^ c1)) = true)
    (hc3 : (o1 == ((((((a && b) || (a && m)) || (b && m)) && (((a ^^ b) ^^ m) && c0)) || ((((a && b) || (a && m)) || (b && m)) && c1)) || ((((a ^^ b) ^^ m) && c0) && c1))) = true)
    (hf_a : a = false)
    (hf_c0 : c0 = true)
    (hf_o1 : o1 = true) : False := by
  subst hf_a
  subst hf_c0
  subst hf_o1
  cases c1 with
  | false =>
    cases b with
    | false =>
      cases m with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
    | true =>
      cases m with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
  | true =>
    exact Bool.noConfusion hc0
theorem mus_blake3_add3_carry_mus_02
    (a : Bool) (b : Bool) (m : Bool) (c0 : Bool) (c1 : Bool) (s : Bool) (o0 : Bool) (o1 : Bool)
    (hcv : !(c0 && c1) = true)
    (hs : s = ((a ^^ b ^^ m) ^^ c0))
    (ho0 : o0 = (a.atLeastTwo b m ^^ ((a ^^ b ^^ m) && c0) ^^ c1))
    (ho1 : o1 = (a.atLeastTwo b m).atLeastTwo ((a ^^ b ^^ m) && c0) c1)
    (hf_a : a = false)
    (hf_c0 : c0 = true)
    (hf_o1 : o1 = true) : False := by
  exact mus_blake3_add3_carry_mus_02_bool_core (a) (b) (m) (c0) (c1) (s) (o0) (o1) hcv (blake3_add3_hs a b m c0 s hs) (blake3_add3_ho0 a b m c0 c1 o0 ho0) (blake3_add3_ho1 a b m c0 c1 o1 ho1) hf_a hf_c0 hf_o1
#print axioms mus_blake3_add3_carry_mus_02

/-
  Theorem `mus_blake3_add3_carry_mus_03` — BLAKE3 3-Operand Add (a + b + m) Minimal Carry-Transition Obstruction
  Group         : Universal BLAKE3 add3 Carry (G-function)
  MUS Clause    : (a ∨ ¬o1 ∨ ¬s)  [len=3, orbit=32]
  MUS Minimal   : YES (drop a → SAT, drop ~o1 → SAT, drop ~s → SAT)
  BCP Power     : 3/3 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 12.50% of naive local assignments per site
  0-FN Check    : 0/4608 false negatives (R0_C1/R1_C1/R1_D4 add3 bit-slices across 48 verified H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL/SAT encodings (and C99 ARX DP tables) to propagate carry_out bits (o0, o1) directly from (a, b, m, c_in) without full 3-input adder decomposition. Clause: (a ∨ ¬o1 ∨ ¬s) — C99 0-FN guard: `if (!(a || !o1 || !s)) continue;` (kills 12.50% per site, orbit=32, BCP unit-props=3/3).
-/
private theorem mus_blake3_add3_carry_mus_03_bool_core
    (a : Bool) (b : Bool) (m : Bool) (c0 : Bool) (c1 : Bool) (s : Bool) (o0 : Bool) (o1 : Bool)
    (hc0 : (!(c0 && c1)) = true)
    (hc1 : (s == (((a ^^ b) ^^ m) ^^ c0)) = true)
    (hc2 : (o0 == (((((a && b) || (a && m)) || (b && m)) ^^ (((a ^^ b) ^^ m) && c0)) ^^ c1)) = true)
    (hc3 : (o1 == ((((((a && b) || (a && m)) || (b && m)) && (((a ^^ b) ^^ m) && c0)) || ((((a && b) || (a && m)) || (b && m)) && c1)) || ((((a ^^ b) ^^ m) && c0) && c1))) = true)
    (hf_a : a = false)
    (hf_o1 : o1 = true)
    (hf_s : s = true) : False := by
  subst hf_a
  subst hf_o1
  subst hf_s
  cases c0 with
  | false =>
    cases b with
    | false =>
      cases m with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        cases c1 with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc3
    | true =>
      cases m with
      | false =>
        cases c1 with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc1
  | true =>
    cases c1 with
    | false =>
      cases b with
      | false =>
        cases m with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc1
      | true =>
        cases m with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          exact Bool.noConfusion hc3
    | true =>
      exact Bool.noConfusion hc0
theorem mus_blake3_add3_carry_mus_03
    (a : Bool) (b : Bool) (m : Bool) (c0 : Bool) (c1 : Bool) (s : Bool) (o0 : Bool) (o1 : Bool)
    (hcv : !(c0 && c1) = true)
    (hs : s = ((a ^^ b ^^ m) ^^ c0))
    (ho0 : o0 = (a.atLeastTwo b m ^^ ((a ^^ b ^^ m) && c0) ^^ c1))
    (ho1 : o1 = (a.atLeastTwo b m).atLeastTwo ((a ^^ b ^^ m) && c0) c1)
    (hf_a : a = false)
    (hf_o1 : o1 = true)
    (hf_s : s = true) : False := by
  exact mus_blake3_add3_carry_mus_03_bool_core (a) (b) (m) (c0) (c1) (s) (o0) (o1) hcv (blake3_add3_hs a b m c0 s hs) (blake3_add3_ho0 a b m c0 c1 o0 ho0) (blake3_add3_ho1 a b m c0 c1 o1 ho1) hf_a hf_o1 hf_s
#print axioms mus_blake3_add3_carry_mus_03

/-
  Theorem `mus_blake3_add3_carry_mus_04` — BLAKE3 3-Operand Add (a + b + m) Minimal Carry-Transition Obstruction
  Group         : Universal BLAKE3 add3 Carry (G-function)
  MUS Clause    : (a ∨ b ∨ ¬o1)  [len=3, orbit=32]
  MUS Minimal   : YES (drop a → SAT, drop b → SAT, drop ~o1 → SAT)
  BCP Power     : 1/3 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 12.50% of naive local assignments per site
  0-FN Check    : 0/4608 false negatives (R0_C1/R1_C1/R1_D4 add3 bit-slices across 48 verified H204b witnesses)
  Practical Use : Inject into BLAKE3 r=3/r=4 CDCL/SAT encodings (and C99 ARX DP tables) to propagate carry_out bits (o0, o1) directly from (a, b, m, c_in) without full 3-input adder decomposition. Clause: (a ∨ b ∨ ¬o1) — C99 0-FN guard: `if (!(a || b || !o1)) continue;` (kills 12.50% per site, orbit=32, BCP unit-props=1/3).
-/
private theorem mus_blake3_add3_carry_mus_04_bool_core
    (a : Bool) (b : Bool) (m : Bool) (c0 : Bool) (c1 : Bool) (s : Bool) (o0 : Bool) (o1 : Bool)
    (hc0 : (!(c0 && c1)) = true)
    (hc1 : (s == (((a ^^ b) ^^ m) ^^ c0)) = true)
    (hc2 : (o0 == (((((a && b) || (a && m)) || (b && m)) ^^ (((a ^^ b) ^^ m) && c0)) ^^ c1)) = true)
    (hc3 : (o1 == ((((((a && b) || (a && m)) || (b && m)) && (((a ^^ b) ^^ m) && c0)) || ((((a && b) || (a && m)) || (b && m)) && c1)) || ((((a ^^ b) ^^ m) && c0) && c1))) = true)
    (hf_a : a = false)
    (hf_b : b = false)
    (hf_o1 : o1 = true) : False := by
  subst hf_a
  subst hf_b
  subst hf_o1
  cases c0 with
  | false =>
    cases c1 with
    | false =>
      cases m with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
    | true =>
      cases m with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
  | true =>
    cases c1 with
    | false =>
      cases m with
      | false =>
        exact Bool.noConfusion hc3
      | true =>
        exact Bool.noConfusion hc3
    | true =>
      exact Bool.noConfusion hc0
theorem mus_blake3_add3_carry_mus_04
    (a : Bool) (b : Bool) (m : Bool) (c0 : Bool) (c1 : Bool) (s : Bool) (o0 : Bool) (o1 : Bool)
    (hcv : !(c0 && c1) = true)
    (hs : s = ((a ^^ b ^^ m) ^^ c0))
    (ho0 : o0 = (a.atLeastTwo b m ^^ ((a ^^ b ^^ m) && c0) ^^ c1))
    (ho1 : o1 = (a.atLeastTwo b m).atLeastTwo ((a ^^ b ^^ m) && c0) c1)
    (hf_a : a = false)
    (hf_b : b = false)
    (hf_o1 : o1 = true) : False := by
  exact mus_blake3_add3_carry_mus_04_bool_core (a) (b) (m) (c0) (c1) (s) (o0) (o1) hcv (blake3_add3_hs a b m c0 s hs) (blake3_add3_ho0 a b m c0 c1 o0 ho0) (blake3_add3_ho1 a b m c0 c1 o1 ho1) hf_a hf_b hf_o1
#print axioms mus_blake3_add3_carry_mus_04

/-
  Theorem `mus_blake3_c2zero_d2zero_carry_01` — BLAKE3 G-Tail (Δd2=0, Δc2[i..i+1]=0) Carry-Lock Obstruction
  Group         : BLAKE3 R1_D4/R0_C2/R1_D5..D7 Zero-Diff Carry
  MUS Clause    : (¬c1L0 ∨ c1L1 ∨ ¬c1R1 ∨ kcL0)  [len=4, orbit=23]
  MUS Minimal   : YES (drop c1L1 → SAT, drop kcL0 → SAT, drop ~c1L0 → SAT, drop ~c1R1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/9984 false negatives (Δd2=0, Δc2[i..i+1]=0 sites across 48 verified H204b witnesses)
  Practical Use : Inject at every adjacent zero-diff bit pair of BLAKE3 G-tail calls (18 pairs in R1_D4, 31 pairs in R0_C2/C3/D7/R1_D5/D6/D7): triggers instant unit propagation of Δc1[i+1]! Clause: (¬c1L0 ∨ c1L1 ∨ ¬c1R1 ∨ kcL0) — C99 0-FN guard: `if (!(!c1L0 || c1L1 || !c1R1 || kcL0)) continue;` (kills 6.25% per site, orbit=23, BCP unit-props=4/4).
-/
private theorem mus_blake3_c2zero_d2zero_carry_01_bool_core
    (c1L0 : Bool) (c1R0 : Bool) (d2_0 : Bool) (kcL0 : Bool) (kcR0 : Bool) (c1L1 : Bool) (c1R1 : Bool)
    (hc0 : (((c1L0 ^^ d2_0) ^^ kcL0) == ((c1R0 ^^ d2_0) ^^ kcR0)) = true)
    (hc1 : ((c1L1 ^^ (((c1L0 && d2_0) || (c1L0 && kcL0)) || (d2_0 && kcL0))) == (c1R1 ^^ (((c1R0 && d2_0) || (c1R0 && kcR0)) || (d2_0 && kcR0)))) = true)
    (hf_c1L0 : c1L0 = true)
    (hf_c1L1 : c1L1 = false)
    (hf_c1R1 : c1R1 = true)
    (hf_kcL0 : kcL0 = false) : False := by
  subst hf_c1L0
  subst hf_c1L1
  subst hf_c1R1
  subst hf_kcL0
  cases c1R0 with
  | false =>
    cases d2_0 with
    | false =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
  | true =>
    cases d2_0 with
    | false =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
theorem mus_blake3_c2zero_d2zero_carry_01
    (c1L : BitVec 32) (c1R : BitVec 32) (d2L : BitVec 32) (d2R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hd2 : d2R = d2L)
    (hc2_0 : (c1L + d2L).getLsbD i = (c1R + d2R).getLsbD i)
    (hc2_1 : (c1L + d2L).getLsbD (i + 1) = (c1R + d2R).getLsbD (i + 1))
    (hf_c1L0 : c1L.getLsbD i = true)
    (hf_c1L1 : c1L.getLsbD (i + 1) = false)
    (hf_c1R1 : c1R.getLsbD (i + 1) = true)
    (hf_kcL0 : BitVec.carry i c1L d2L false = false) : False := by
  exact mus_blake3_c2zero_d2zero_carry_01_bool_core (c1L.getLsbD i) (c1R.getLsbD i) (d2L.getLsbD i) (BitVec.carry i c1L d2L false) (BitVec.carry i c1R d2R false) (c1L.getLsbD (i + 1)) (c1R.getLsbD (i + 1)) (add_eq0_shared_r_bool c1L c1R d2L d2R i (Nat.lt_of_succ_lt hi) hd2 hc2_0) (add_eq1_shared_r_bool c1L c1R d2L d2R i hi hd2 hc2_1) hf_c1L0 hf_c1L1 hf_c1R1 hf_kcL0
#print axioms mus_blake3_c2zero_d2zero_carry_01

/-
  Theorem `mus_blake3_c2zero_d2zero_carry_02` — BLAKE3 G-Tail (Δd2=0, Δc2[i..i+1]=0) Carry-Lock Obstruction
  Group         : BLAKE3 R1_D4/R0_C2/R1_D5..D7 Zero-Diff Carry
  MUS Clause    : (¬c1L0 ∨ c1L1 ∨ ¬c1R1 ∨ ¬kcR0)  [len=4, orbit=23]
  MUS Minimal   : YES (drop c1L1 → SAT, drop ~c1L0 → SAT, drop ~c1R1 → SAT, drop ~kcR0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/9984 false negatives (Δd2=0, Δc2[i..i+1]=0 sites across 48 verified H204b witnesses)
  Practical Use : Inject at every adjacent zero-diff bit pair of BLAKE3 G-tail calls (18 pairs in R1_D4, 31 pairs in R0_C2/C3/D7/R1_D5/D6/D7): triggers instant unit propagation of Δc1[i+1]! Clause: (¬c1L0 ∨ c1L1 ∨ ¬c1R1 ∨ ¬kcR0) — C99 0-FN guard: `if (!(!c1L0 || c1L1 || !c1R1 || !kcR0)) continue;` (kills 6.25% per site, orbit=23, BCP unit-props=4/4).
-/
private theorem mus_blake3_c2zero_d2zero_carry_02_bool_core
    (c1L0 : Bool) (c1R0 : Bool) (d2_0 : Bool) (kcL0 : Bool) (kcR0 : Bool) (c1L1 : Bool) (c1R1 : Bool)
    (hc0 : (((c1L0 ^^ d2_0) ^^ kcL0) == ((c1R0 ^^ d2_0) ^^ kcR0)) = true)
    (hc1 : ((c1L1 ^^ (((c1L0 && d2_0) || (c1L0 && kcL0)) || (d2_0 && kcL0))) == (c1R1 ^^ (((c1R0 && d2_0) || (c1R0 && kcR0)) || (d2_0 && kcR0)))) = true)
    (hf_c1L0 : c1L0 = true)
    (hf_c1L1 : c1L1 = false)
    (hf_c1R1 : c1R1 = true)
    (hf_kcR0 : kcR0 = true) : False := by
  subst hf_c1L0
  subst hf_c1L1
  subst hf_c1R1
  subst hf_kcR0
  cases c1R0 with
  | false =>
    cases d2_0 with
    | false =>
      cases kcL0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases kcL0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
  | true =>
    cases d2_0 with
    | false =>
      cases kcL0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases kcL0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
theorem mus_blake3_c2zero_d2zero_carry_02
    (c1L : BitVec 32) (c1R : BitVec 32) (d2L : BitVec 32) (d2R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hd2 : d2R = d2L)
    (hc2_0 : (c1L + d2L).getLsbD i = (c1R + d2R).getLsbD i)
    (hc2_1 : (c1L + d2L).getLsbD (i + 1) = (c1R + d2R).getLsbD (i + 1))
    (hf_c1L0 : c1L.getLsbD i = true)
    (hf_c1L1 : c1L.getLsbD (i + 1) = false)
    (hf_c1R1 : c1R.getLsbD (i + 1) = true)
    (hf_kcR0 : BitVec.carry i c1R d2R false = true) : False := by
  exact mus_blake3_c2zero_d2zero_carry_02_bool_core (c1L.getLsbD i) (c1R.getLsbD i) (d2L.getLsbD i) (BitVec.carry i c1L d2L false) (BitVec.carry i c1R d2R false) (c1L.getLsbD (i + 1)) (c1R.getLsbD (i + 1)) (add_eq0_shared_r_bool c1L c1R d2L d2R i (Nat.lt_of_succ_lt hi) hd2 hc2_0) (add_eq1_shared_r_bool c1L c1R d2L d2R i hi hd2 hc2_1) hf_c1L0 hf_c1L1 hf_c1R1 hf_kcR0
#print axioms mus_blake3_c2zero_d2zero_carry_02

/-
  Theorem `mus_blake3_c2zero_d2zero_carry_03` — BLAKE3 G-Tail (Δd2=0, Δc2[i..i+1]=0) Carry-Lock Obstruction
  Group         : BLAKE3 R1_D4/R0_C2/R1_D5..D7 Zero-Diff Carry
  MUS Clause    : (¬c1L0 ∨ ¬c1L1 ∨ c1R1 ∨ kcL0)  [len=4, orbit=23]
  MUS Minimal   : YES (drop c1R1 → SAT, drop kcL0 → SAT, drop ~c1L0 → SAT, drop ~c1L1 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/9984 false negatives (Δd2=0, Δc2[i..i+1]=0 sites across 48 verified H204b witnesses)
  Practical Use : Inject at every adjacent zero-diff bit pair of BLAKE3 G-tail calls (18 pairs in R1_D4, 31 pairs in R0_C2/C3/D7/R1_D5/D6/D7): triggers instant unit propagation of Δc1[i+1]! Clause: (¬c1L0 ∨ ¬c1L1 ∨ c1R1 ∨ kcL0) — C99 0-FN guard: `if (!(!c1L0 || !c1L1 || c1R1 || kcL0)) continue;` (kills 6.25% per site, orbit=23, BCP unit-props=4/4).
-/
private theorem mus_blake3_c2zero_d2zero_carry_03_bool_core
    (c1L0 : Bool) (c1R0 : Bool) (d2_0 : Bool) (kcL0 : Bool) (kcR0 : Bool) (c1L1 : Bool) (c1R1 : Bool)
    (hc0 : (((c1L0 ^^ d2_0) ^^ kcL0) == ((c1R0 ^^ d2_0) ^^ kcR0)) = true)
    (hc1 : ((c1L1 ^^ (((c1L0 && d2_0) || (c1L0 && kcL0)) || (d2_0 && kcL0))) == (c1R1 ^^ (((c1R0 && d2_0) || (c1R0 && kcR0)) || (d2_0 && kcR0)))) = true)
    (hf_c1L0 : c1L0 = true)
    (hf_c1L1 : c1L1 = true)
    (hf_c1R1 : c1R1 = false)
    (hf_kcL0 : kcL0 = false) : False := by
  subst hf_c1L0
  subst hf_c1L1
  subst hf_c1R1
  subst hf_kcL0
  cases c1R0 with
  | false =>
    cases d2_0 with
    | false =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
  | true =>
    cases d2_0 with
    | false =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
theorem mus_blake3_c2zero_d2zero_carry_03
    (c1L : BitVec 32) (c1R : BitVec 32) (d2L : BitVec 32) (d2R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hd2 : d2R = d2L)
    (hc2_0 : (c1L + d2L).getLsbD i = (c1R + d2R).getLsbD i)
    (hc2_1 : (c1L + d2L).getLsbD (i + 1) = (c1R + d2R).getLsbD (i + 1))
    (hf_c1L0 : c1L.getLsbD i = true)
    (hf_c1L1 : c1L.getLsbD (i + 1) = true)
    (hf_c1R1 : c1R.getLsbD (i + 1) = false)
    (hf_kcL0 : BitVec.carry i c1L d2L false = false) : False := by
  exact mus_blake3_c2zero_d2zero_carry_03_bool_core (c1L.getLsbD i) (c1R.getLsbD i) (d2L.getLsbD i) (BitVec.carry i c1L d2L false) (BitVec.carry i c1R d2R false) (c1L.getLsbD (i + 1)) (c1R.getLsbD (i + 1)) (add_eq0_shared_r_bool c1L c1R d2L d2R i (Nat.lt_of_succ_lt hi) hd2 hc2_0) (add_eq1_shared_r_bool c1L c1R d2L d2R i hi hd2 hc2_1) hf_c1L0 hf_c1L1 hf_c1R1 hf_kcL0
#print axioms mus_blake3_c2zero_d2zero_carry_03

/-
  Theorem `mus_blake3_r1d4_edge01_carry_01` — BLAKE3 R1_D4 Entry-Edge Carry Lock (Δc2: 0→1, bits 18→19 & 30→31)
  Group         : BLAKE3 R1_D4 Differential Edge (0→1)
  MUS Clause    : (c1L1 ∨ c1R1 ∨ ¬kcL0 ∨ ¬kcR0)  [len=4, orbit=2]
  MUS Minimal   : YES (drop c1L1 → SAT, drop c1R1 → SAT, drop ~kcL0 → SAT, drop ~kcR0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/96 false negatives (BLAKE3 Δd2=0, Δc2 edge (0→1) sites across 48 verified H204b witnesses)
  Practical Use : Inject at entry boundaries 18→19 and 30→31 of BLAKE3 R1_D4 CNF to lock differential c1 carry entering the active 0x83f80000 run. Clause: (c1L1 ∨ c1R1 ∨ ¬kcL0 ∨ ¬kcR0) — C99 0-FN guard: `if (!(c1L1 || c1R1 || !kcL0 || !kcR0)) continue;` (kills 6.25% per site, orbit=2, BCP unit-props=4/4).
-/
private theorem mus_blake3_r1d4_edge01_carry_01_bool_core
    (c1L0 : Bool) (c1R0 : Bool) (d2_0 : Bool) (kcL0 : Bool) (kcR0 : Bool) (c1L1 : Bool) (c1R1 : Bool)
    (hc0 : (((c1L0 ^^ d2_0) ^^ kcL0) == ((c1R0 ^^ d2_0) ^^ kcR0)) = true)
    (hc1 : ((c1L1 ^^ (((c1L0 && d2_0) || (c1L0 && kcL0)) || (d2_0 && kcL0))) == (!(c1R1 ^^ (((c1R0 && d2_0) || (c1R0 && kcR0)) || (d2_0 && kcR0))))) = true)
    (hf_c1L1 : c1L1 = false)
    (hf_c1R1 : c1R1 = false)
    (hf_kcL0 : kcL0 = true)
    (hf_kcR0 : kcR0 = true) : False := by
  subst hf_c1L1
  subst hf_c1R1
  subst hf_kcL0
  subst hf_kcR0
  cases c1L0 with
  | false =>
    cases c1R0 with
    | false =>
      cases d2_0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases d2_0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
  | true =>
    cases c1R0 with
    | false =>
      cases d2_0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases d2_0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc1
theorem mus_blake3_r1d4_edge01_carry_01
    (c1L : BitVec 32) (c1R : BitVec 32) (d2L : BitVec 32) (d2R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hd2 : d2R = d2L)
    (hc2_0 : (c1L + d2L).getLsbD i = (c1R + d2R).getLsbD i)
    (hc2_1 : (c1L + d2L).getLsbD (i + 1) = !(c1R + d2R).getLsbD (i + 1))
    (hf_c1L1 : c1L.getLsbD (i + 1) = false)
    (hf_c1R1 : c1R.getLsbD (i + 1) = false)
    (hf_kcL0 : BitVec.carry i c1L d2L false = true)
    (hf_kcR0 : BitVec.carry i c1R d2R false = true) : False := by
  exact mus_blake3_r1d4_edge01_carry_01_bool_core (c1L.getLsbD i) (c1R.getLsbD i) (d2L.getLsbD i) (BitVec.carry i c1L d2L false) (BitVec.carry i c1R d2R false) (c1L.getLsbD (i + 1)) (c1R.getLsbD (i + 1)) (add_eq0_shared_r_bool c1L c1R d2L d2R i (Nat.lt_of_succ_lt hi) hd2 hc2_0) (add_ne1_shared_r_bool c1L c1R d2L d2R i hi hd2 hc2_1) hf_c1L1 hf_c1R1 hf_kcL0 hf_kcR0
#print axioms mus_blake3_r1d4_edge01_carry_01

/-
  Theorem `mus_blake3_r1d4_edge01_carry_02` — BLAKE3 R1_D4 Entry-Edge Carry Lock (Δc2: 0→1, bits 18→19 & 30→31)
  Group         : BLAKE3 R1_D4 Differential Edge (0→1)
  MUS Clause    : (¬c1L0 ∨ c1L1 ∨ c1R1 ∨ kcL0)  [len=4, orbit=2]
  MUS Minimal   : YES (drop c1L1 → SAT, drop c1R1 → SAT, drop kcL0 → SAT, drop ~c1L0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/96 false negatives (BLAKE3 Δd2=0, Δc2 edge (0→1) sites across 48 verified H204b witnesses)
  Practical Use : Inject at entry boundaries 18→19 and 30→31 of BLAKE3 R1_D4 CNF to lock differential c1 carry entering the active 0x83f80000 run. Clause: (¬c1L0 ∨ c1L1 ∨ c1R1 ∨ kcL0) — C99 0-FN guard: `if (!(!c1L0 || c1L1 || c1R1 || kcL0)) continue;` (kills 6.25% per site, orbit=2, BCP unit-props=4/4).
-/
private theorem mus_blake3_r1d4_edge01_carry_02_bool_core
    (c1L0 : Bool) (c1R0 : Bool) (d2_0 : Bool) (kcL0 : Bool) (kcR0 : Bool) (c1L1 : Bool) (c1R1 : Bool)
    (hc0 : (((c1L0 ^^ d2_0) ^^ kcL0) == ((c1R0 ^^ d2_0) ^^ kcR0)) = true)
    (hc1 : ((c1L1 ^^ (((c1L0 && d2_0) || (c1L0 && kcL0)) || (d2_0 && kcL0))) == (!(c1R1 ^^ (((c1R0 && d2_0) || (c1R0 && kcR0)) || (d2_0 && kcR0))))) = true)
    (hf_c1L0 : c1L0 = true)
    (hf_c1L1 : c1L1 = false)
    (hf_c1R1 : c1R1 = false)
    (hf_kcL0 : kcL0 = false) : False := by
  subst hf_c1L0
  subst hf_c1L1
  subst hf_c1R1
  subst hf_kcL0
  cases c1R0 with
  | false =>
    cases d2_0 with
    | false =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
    | true =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc1
  | true =>
    cases d2_0 with
    | false =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases kcR0 with
      | false =>
        exact Bool.noConfusion hc1
      | true =>
        exact Bool.noConfusion hc0
theorem mus_blake3_r1d4_edge01_carry_02
    (c1L : BitVec 32) (c1R : BitVec 32) (d2L : BitVec 32) (d2R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hd2 : d2R = d2L)
    (hc2_0 : (c1L + d2L).getLsbD i = (c1R + d2R).getLsbD i)
    (hc2_1 : (c1L + d2L).getLsbD (i + 1) = !(c1R + d2R).getLsbD (i + 1))
    (hf_c1L0 : c1L.getLsbD i = true)
    (hf_c1L1 : c1L.getLsbD (i + 1) = false)
    (hf_c1R1 : c1R.getLsbD (i + 1) = false)
    (hf_kcL0 : BitVec.carry i c1L d2L false = false) : False := by
  exact mus_blake3_r1d4_edge01_carry_02_bool_core (c1L.getLsbD i) (c1R.getLsbD i) (d2L.getLsbD i) (BitVec.carry i c1L d2L false) (BitVec.carry i c1R d2R false) (c1L.getLsbD (i + 1)) (c1R.getLsbD (i + 1)) (add_eq0_shared_r_bool c1L c1R d2L d2R i (Nat.lt_of_succ_lt hi) hd2 hc2_0) (add_ne1_shared_r_bool c1L c1R d2L d2R i hi hd2 hc2_1) hf_c1L0 hf_c1L1 hf_c1R1 hf_kcL0
#print axioms mus_blake3_r1d4_edge01_carry_02

/-
  Theorem `mus_blake3_r1d4_edge11_carry_01` — BLAKE3 R1_D4 Active-Run Carry Lock (Δc2: 1→1, bits 19→25)
  Group         : BLAKE3 R1_D4 Differential Edge (1→1)
  MUS Clause    : (c1L1 ∨ c1R1 ∨ ¬d2_0 ∨ ¬kcL0 ∨ ¬kcR0)  [len=5, orbit=6]
  MUS Minimal   : YES (drop c1L1 → SAT, drop c1R1 → SAT, drop ~d2_0 → SAT, drop ~kcL0 → SAT, drop ~kcR0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/288 false negatives (BLAKE3 Δd2=0, Δc2 edge (1→1) sites across 48 verified H204b witnesses)
  Practical Use : Inject at all 6 adjacent active bit pairs (19→20..24→25) of BLAKE3 R1_D4 CNF to kill inconsistent c1 differential carry runs immediately. Clause: (c1L1 ∨ c1R1 ∨ ¬d2_0 ∨ ¬kcL0 ∨ ¬kcR0) — C99 0-FN guard: `if (!(c1L1 || c1R1 || !d2_0 || !kcL0 || !kcR0)) continue;` (kills 3.12% per site, orbit=6, BCP unit-props=5/5).
-/
private theorem mus_blake3_r1d4_edge11_carry_01_bool_core
    (c1L0 : Bool) (c1R0 : Bool) (d2_0 : Bool) (kcL0 : Bool) (kcR0 : Bool) (c1L1 : Bool) (c1R1 : Bool)
    (hc0 : (((c1L0 ^^ d2_0) ^^ kcL0) == (!((c1R0 ^^ d2_0) ^^ kcR0))) = true)
    (hc1 : ((c1L1 ^^ (((c1L0 && d2_0) || (c1L0 && kcL0)) || (d2_0 && kcL0))) == (!(c1R1 ^^ (((c1R0 && d2_0) || (c1R0 && kcR0)) || (d2_0 && kcR0))))) = true)
    (hf_c1L1 : c1L1 = false)
    (hf_c1R1 : c1R1 = false)
    (hf_d2_0 : d2_0 = true)
    (hf_kcL0 : kcL0 = true)
    (hf_kcR0 : kcR0 = true) : False := by
  subst hf_c1L1
  subst hf_c1R1
  subst hf_d2_0
  subst hf_kcL0
  subst hf_kcR0
  cases c1L0 with
  | false =>
    cases c1R0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases c1R0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc1
theorem mus_blake3_r1d4_edge11_carry_01
    (c1L : BitVec 32) (c1R : BitVec 32) (d2L : BitVec 32) (d2R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hd2 : d2R = d2L)
    (hc2_0 : (c1L + d2L).getLsbD i = !(c1R + d2R).getLsbD i)
    (hc2_1 : (c1L + d2L).getLsbD (i + 1) = !(c1R + d2R).getLsbD (i + 1))
    (hf_c1L1 : c1L.getLsbD (i + 1) = false)
    (hf_c1R1 : c1R.getLsbD (i + 1) = false)
    (hf_d2_0 : d2L.getLsbD i = true)
    (hf_kcL0 : BitVec.carry i c1L d2L false = true)
    (hf_kcR0 : BitVec.carry i c1R d2R false = true) : False := by
  exact mus_blake3_r1d4_edge11_carry_01_bool_core (c1L.getLsbD i) (c1R.getLsbD i) (d2L.getLsbD i) (BitVec.carry i c1L d2L false) (BitVec.carry i c1R d2R false) (c1L.getLsbD (i + 1)) (c1R.getLsbD (i + 1)) (add_ne0_shared_r_bool c1L c1R d2L d2R i (Nat.lt_of_succ_lt hi) hd2 hc2_0) (add_ne1_shared_r_bool c1L c1R d2L d2R i hi hd2 hc2_1) hf_c1L1 hf_c1R1 hf_d2_0 hf_kcL0 hf_kcR0
#print axioms mus_blake3_r1d4_edge11_carry_01

/-
  Theorem `mus_blake3_r1d4_edge11_carry_02` — BLAKE3 R1_D4 Active-Run Carry Lock (Δc2: 1→1, bits 19→25)
  Group         : BLAKE3 R1_D4 Differential Edge (1→1)
  MUS Clause    : (¬c1L0 ∨ c1L1 ∨ c1R1 ∨ ¬d2_0 ∨ ¬kcL0)  [len=5, orbit=6]
  MUS Minimal   : YES (drop c1L1 → SAT, drop c1R1 → SAT, drop ~c1L0 → SAT, drop ~d2_0 → SAT, drop ~kcL0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/288 false negatives (BLAKE3 Δd2=0, Δc2 edge (1→1) sites across 48 verified H204b witnesses)
  Practical Use : Inject at all 6 adjacent active bit pairs (19→20..24→25) of BLAKE3 R1_D4 CNF to kill inconsistent c1 differential carry runs immediately. Clause: (¬c1L0 ∨ c1L1 ∨ c1R1 ∨ ¬d2_0 ∨ ¬kcL0) — C99 0-FN guard: `if (!(!c1L0 || c1L1 || c1R1 || !d2_0 || !kcL0)) continue;` (kills 3.12% per site, orbit=6, BCP unit-props=5/5).
-/
private theorem mus_blake3_r1d4_edge11_carry_02_bool_core
    (c1L0 : Bool) (c1R0 : Bool) (d2_0 : Bool) (kcL0 : Bool) (kcR0 : Bool) (c1L1 : Bool) (c1R1 : Bool)
    (hc0 : (((c1L0 ^^ d2_0) ^^ kcL0) == (!((c1R0 ^^ d2_0) ^^ kcR0))) = true)
    (hc1 : ((c1L1 ^^ (((c1L0 && d2_0) || (c1L0 && kcL0)) || (d2_0 && kcL0))) == (!(c1R1 ^^ (((c1R0 && d2_0) || (c1R0 && kcR0)) || (d2_0 && kcR0))))) = true)
    (hf_c1L0 : c1L0 = true)
    (hf_c1L1 : c1L1 = false)
    (hf_c1R1 : c1R1 = false)
    (hf_d2_0 : d2_0 = true)
    (hf_kcL0 : kcL0 = true) : False := by
  subst hf_c1L0
  subst hf_c1L1
  subst hf_c1R1
  subst hf_d2_0
  subst hf_kcL0
  cases c1R0 with
  | false =>
    cases kcR0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases kcR0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc0
theorem mus_blake3_r1d4_edge11_carry_02
    (c1L : BitVec 32) (c1R : BitVec 32) (d2L : BitVec 32) (d2R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hd2 : d2R = d2L)
    (hc2_0 : (c1L + d2L).getLsbD i = !(c1R + d2R).getLsbD i)
    (hc2_1 : (c1L + d2L).getLsbD (i + 1) = !(c1R + d2R).getLsbD (i + 1))
    (hf_c1L0 : c1L.getLsbD i = true)
    (hf_c1L1 : c1L.getLsbD (i + 1) = false)
    (hf_c1R1 : c1R.getLsbD (i + 1) = false)
    (hf_d2_0 : d2L.getLsbD i = true)
    (hf_kcL0 : BitVec.carry i c1L d2L false = true) : False := by
  exact mus_blake3_r1d4_edge11_carry_02_bool_core (c1L.getLsbD i) (c1R.getLsbD i) (d2L.getLsbD i) (BitVec.carry i c1L d2L false) (BitVec.carry i c1R d2R false) (c1L.getLsbD (i + 1)) (c1R.getLsbD (i + 1)) (add_ne0_shared_r_bool c1L c1R d2L d2R i (Nat.lt_of_succ_lt hi) hd2 hc2_0) (add_ne1_shared_r_bool c1L c1R d2L d2R i hi hd2 hc2_1) hf_c1L0 hf_c1L1 hf_c1R1 hf_d2_0 hf_kcL0
#print axioms mus_blake3_r1d4_edge11_carry_02

/-
  Theorem `mus_blake3_r1d4_edge10_carry_01` — BLAKE3 R1_D4 Exit-Edge Carry Lock (Δc2: 1→0, bit 25→26)
  Group         : BLAKE3 R1_D4 Differential Edge (1→0)
  MUS Clause    : (c1L1 ∨ c1R1 ∨ ¬d2_0 ∨ kcL0 ∨ kcR0)  [len=5, orbit=1]
  MUS Minimal   : YES (drop c1L1 → SAT, drop c1R1 → SAT, drop kcL0 → SAT, drop kcR0 → SAT, drop ~d2_0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/48 false negatives (BLAKE3 Δd2=0, Δc2 edge (1→0) sites across 48 verified H204b witnesses)
  Practical Use : Inject at exit boundary 25→26 of BLAKE3 R1_D4 CNF to lock differential c1 carry leaving the active 0x83f80000 run. Clause: (c1L1 ∨ c1R1 ∨ ¬d2_0 ∨ kcL0 ∨ kcR0) — C99 0-FN guard: `if (!(c1L1 || c1R1 || !d2_0 || kcL0 || kcR0)) continue;` (kills 3.12% per site, orbit=1, BCP unit-props=5/5).
-/
private theorem mus_blake3_r1d4_edge10_carry_01_bool_core
    (c1L0 : Bool) (c1R0 : Bool) (d2_0 : Bool) (kcL0 : Bool) (kcR0 : Bool) (c1L1 : Bool) (c1R1 : Bool)
    (hc0 : (((c1L0 ^^ d2_0) ^^ kcL0) == (!((c1R0 ^^ d2_0) ^^ kcR0))) = true)
    (hc1 : ((c1L1 ^^ (((c1L0 && d2_0) || (c1L0 && kcL0)) || (d2_0 && kcL0))) == (c1R1 ^^ (((c1R0 && d2_0) || (c1R0 && kcR0)) || (d2_0 && kcR0)))) = true)
    (hf_c1L1 : c1L1 = false)
    (hf_c1R1 : c1R1 = false)
    (hf_d2_0 : d2_0 = true)
    (hf_kcL0 : kcL0 = false)
    (hf_kcR0 : kcR0 = false) : False := by
  subst hf_c1L1
  subst hf_c1R1
  subst hf_d2_0
  subst hf_kcL0
  subst hf_kcR0
  cases c1L0 with
  | false =>
    cases c1R0 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc1
  | true =>
    cases c1R0 with
    | false =>
      exact Bool.noConfusion hc1
    | true =>
      exact Bool.noConfusion hc0
theorem mus_blake3_r1d4_edge10_carry_01
    (c1L : BitVec 32) (c1R : BitVec 32) (d2L : BitVec 32) (d2R : BitVec 32) (i : Nat)
    (hi : i + 1 < 32)
    (hd2 : d2R = d2L)
    (hc2_0 : (c1L + d2L).getLsbD i = !(c1R + d2R).getLsbD i)
    (hc2_1 : (c1L + d2L).getLsbD (i + 1) = (c1R + d2R).getLsbD (i + 1))
    (hf_c1L1 : c1L.getLsbD (i + 1) = false)
    (hf_c1R1 : c1R.getLsbD (i + 1) = false)
    (hf_d2_0 : d2L.getLsbD i = true)
    (hf_kcL0 : BitVec.carry i c1L d2L false = false)
    (hf_kcR0 : BitVec.carry i c1R d2R false = false) : False := by
  exact mus_blake3_r1d4_edge10_carry_01_bool_core (c1L.getLsbD i) (c1R.getLsbD i) (d2L.getLsbD i) (BitVec.carry i c1L d2L false) (BitVec.carry i c1R d2R false) (c1L.getLsbD (i + 1)) (c1R.getLsbD (i + 1)) (add_ne0_shared_r_bool c1L c1R d2L d2R i (Nat.lt_of_succ_lt hi) hd2 hc2_0) (add_eq1_shared_r_bool c1L c1R d2L d2R i hi hd2 hc2_1) hf_c1L1 hf_c1R1 hf_d2_0 hf_kcL0 hf_kcR0
#print axioms mus_blake3_r1d4_edge10_carry_01

/-
  Theorem `mus_sha3_chi5_ddt_mus_01` — SHA-3 chi_5 Exact DDT=0 Forbidden Differential Pattern
  Group         : SHA-3 chi_5 DDT=0 Minimal Prime Implicants
  MUS Clause    : (dx0 ∨ dx1 ∨ dx2 ∨ ¬dy0)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx0 → SAT, drop dx1 → SAT, drop dx2 → SAT, drop ~dy0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32x32=1024 (a, dx) pairs of chi_5)
  Practical Use : Inject all 5 cyclic mod-5 shifts of this clause per active 5-bit row in SHA-3 r=6/r=7 differential SAT solvers (and C99 v4 DDT pruning) to kill DDT=0 transitions immediately via unit propagation. Clause: (dx0 ∨ dx1 ∨ dx2 ∨ ¬dy0) — C99 0-FN guard: `if (!(dx0 || dx1 || dx2 || !dy0)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_chi5_ddt_mus_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dx4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((a1 ^^ dx1) ^^ ((!(a2 ^^ dx2)) && (a3 ^^ dx3))))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((a2 ^^ dx2) ^^ ((!(a3 ^^ dx3)) && (a4 ^^ dx4))))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ ((a3 ^^ dx3) ^^ ((!(a4 ^^ dx4)) && (a0 ^^ dx0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ ((a4 ^^ dx4) ^^ ((!(a0 ^^ dx0)) && (a1 ^^ dx1))))) = true)
    (hf_dx0 : dx0 = false)
    (hf_dx1 : dx1 = false)
    (hf_dx2 : dx2 = false)
    (hf_dy0 : dy0 = true) : False := by
  subst hf_dx0
  subst hf_dx1
  subst hf_dx2
  subst hf_dy0
  cases a0 with
  | false =>
    cases a1 with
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
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
theorem mus_sha3_chi5_ddt_mus_01
    (a : BitVec 5) (dx : BitVec 5) (dy : BitVec 5)
    (hdy : dy = chi5 a ^^^ chi5 (a ^^^ dx))
    (hf_dx0 : dx.getLsbD 0 = false)
    (hf_dx1 : dx.getLsbD 1 = false)
    (hf_dx2 : dx.getLsbD 2 = false)
    (hf_dy0 : dy.getLsbD 0 = true) : False := by
  exact mus_sha3_chi5_ddt_mus_01_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) (dx.getLsbD 0) (dx.getLsbD 1) (dx.getLsbD 2) (dx.getLsbD 3) (dx.getLsbD 4) (dy.getLsbD 0) (dy.getLsbD 1) (dy.getLsbD 2) (dy.getLsbD 3) (dy.getLsbD 4) (chi5_diff_bit_bool a dx dy 0 (by decide) hdy) (chi5_diff_bit_bool a dx dy 1 (by decide) hdy) (chi5_diff_bit_bool a dx dy 2 (by decide) hdy) (chi5_diff_bit_bool a dx dy 3 (by decide) hdy) (chi5_diff_bit_bool a dx dy 4 (by decide) hdy) hf_dx0 hf_dx1 hf_dx2 hf_dy0
#print axioms mus_sha3_chi5_ddt_mus_01

/-
  Theorem `mus_sha3_chi5_ddt_mus_02` — SHA-3 chi_5 Exact DDT=0 Forbidden Differential Pattern
  Group         : SHA-3 chi_5 DDT=0 Minimal Prime Implicants
  MUS Clause    : (dx0 ∨ dx2 ∨ ¬dy0 ∨ dy1)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx0 → SAT, drop dx2 → SAT, drop dy1 → SAT, drop ~dy0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32x32=1024 (a, dx) pairs of chi_5)
  Practical Use : Inject all 5 cyclic mod-5 shifts of this clause per active 5-bit row in SHA-3 r=6/r=7 differential SAT solvers (and C99 v4 DDT pruning) to kill DDT=0 transitions immediately via unit propagation. Clause: (dx0 ∨ dx2 ∨ ¬dy0 ∨ dy1) — C99 0-FN guard: `if (!(dx0 || dx2 || !dy0 || dy1)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_chi5_ddt_mus_02_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dx4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((a1 ^^ dx1) ^^ ((!(a2 ^^ dx2)) && (a3 ^^ dx3))))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((a2 ^^ dx2) ^^ ((!(a3 ^^ dx3)) && (a4 ^^ dx4))))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ ((a3 ^^ dx3) ^^ ((!(a4 ^^ dx4)) && (a0 ^^ dx0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ ((a4 ^^ dx4) ^^ ((!(a0 ^^ dx0)) && (a1 ^^ dx1))))) = true)
    (hf_dx0 : dx0 = false)
    (hf_dx2 : dx2 = false)
    (hf_dy0 : dy0 = true)
    (hf_dy1 : dy1 = false) : False := by
  subst hf_dx0
  subst hf_dx2
  subst hf_dy0
  subst hf_dy1
  cases a1 with
  | false =>
    cases a2 with
    | false =>
      cases a0 with
      | false =>
        cases a3 with
        | false =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases a3 with
        | false =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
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
    cases a2 with
    | false =>
      cases a0 with
      | false =>
        cases a3 with
        | false =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases a3 with
        | false =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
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
theorem mus_sha3_chi5_ddt_mus_02
    (a : BitVec 5) (dx : BitVec 5) (dy : BitVec 5)
    (hdy : dy = chi5 a ^^^ chi5 (a ^^^ dx))
    (hf_dx0 : dx.getLsbD 0 = false)
    (hf_dx2 : dx.getLsbD 2 = false)
    (hf_dy0 : dy.getLsbD 0 = true)
    (hf_dy1 : dy.getLsbD 1 = false) : False := by
  exact mus_sha3_chi5_ddt_mus_02_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) (dx.getLsbD 0) (dx.getLsbD 1) (dx.getLsbD 2) (dx.getLsbD 3) (dx.getLsbD 4) (dy.getLsbD 0) (dy.getLsbD 1) (dy.getLsbD 2) (dy.getLsbD 3) (dy.getLsbD 4) (chi5_diff_bit_bool a dx dy 0 (by decide) hdy) (chi5_diff_bit_bool a dx dy 1 (by decide) hdy) (chi5_diff_bit_bool a dx dy 2 (by decide) hdy) (chi5_diff_bit_bool a dx dy 3 (by decide) hdy) (chi5_diff_bit_bool a dx dy 4 (by decide) hdy) hf_dx0 hf_dx2 hf_dy0 hf_dy1
#print axioms mus_sha3_chi5_ddt_mus_02

/-
  Theorem `mus_sha3_chi5_ddt_mus_03` — SHA-3 chi_5 Exact DDT=0 Forbidden Differential Pattern
  Group         : SHA-3 chi_5 DDT=0 Minimal Prime Implicants
  MUS Clause    : (¬dx0 ∨ dx1 ∨ dx2 ∨ dy0)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx1 → SAT, drop dx2 → SAT, drop dy0 → SAT, drop ~dx0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32x32=1024 (a, dx) pairs of chi_5)
  Practical Use : Inject all 5 cyclic mod-5 shifts of this clause per active 5-bit row in SHA-3 r=6/r=7 differential SAT solvers (and C99 v4 DDT pruning) to kill DDT=0 transitions immediately via unit propagation. Clause: (¬dx0 ∨ dx1 ∨ dx2 ∨ dy0) — C99 0-FN guard: `if (!(!dx0 || dx1 || dx2 || dy0)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_chi5_ddt_mus_03_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dx4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((a1 ^^ dx1) ^^ ((!(a2 ^^ dx2)) && (a3 ^^ dx3))))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((a2 ^^ dx2) ^^ ((!(a3 ^^ dx3)) && (a4 ^^ dx4))))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ ((a3 ^^ dx3) ^^ ((!(a4 ^^ dx4)) && (a0 ^^ dx0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ ((a4 ^^ dx4) ^^ ((!(a0 ^^ dx0)) && (a1 ^^ dx1))))) = true)
    (hf_dx0 : dx0 = true)
    (hf_dx1 : dx1 = false)
    (hf_dx2 : dx2 = false)
    (hf_dy0 : dy0 = false) : False := by
  subst hf_dx0
  subst hf_dx1
  subst hf_dx2
  subst hf_dy0
  cases a0 with
  | false =>
    cases a1 with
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
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
theorem mus_sha3_chi5_ddt_mus_03
    (a : BitVec 5) (dx : BitVec 5) (dy : BitVec 5)
    (hdy : dy = chi5 a ^^^ chi5 (a ^^^ dx))
    (hf_dx0 : dx.getLsbD 0 = true)
    (hf_dx1 : dx.getLsbD 1 = false)
    (hf_dx2 : dx.getLsbD 2 = false)
    (hf_dy0 : dy.getLsbD 0 = false) : False := by
  exact mus_sha3_chi5_ddt_mus_03_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) (dx.getLsbD 0) (dx.getLsbD 1) (dx.getLsbD 2) (dx.getLsbD 3) (dx.getLsbD 4) (dy.getLsbD 0) (dy.getLsbD 1) (dy.getLsbD 2) (dy.getLsbD 3) (dy.getLsbD 4) (chi5_diff_bit_bool a dx dy 0 (by decide) hdy) (chi5_diff_bit_bool a dx dy 1 (by decide) hdy) (chi5_diff_bit_bool a dx dy 2 (by decide) hdy) (chi5_diff_bit_bool a dx dy 3 (by decide) hdy) (chi5_diff_bit_bool a dx dy 4 (by decide) hdy) hf_dx0 hf_dx1 hf_dx2 hf_dy0
#print axioms mus_sha3_chi5_ddt_mus_03

/-
  Theorem `mus_sha3_chi5_ddt_mus_04` — SHA-3 chi_5 Exact DDT=0 Forbidden Differential Pattern
  Group         : SHA-3 chi_5 DDT=0 Minimal Prime Implicants
  MUS Clause    : (¬dx0 ∨ dx2 ∨ dy0 ∨ dy1)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx2 → SAT, drop dy0 → SAT, drop dy1 → SAT, drop ~dx0 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/1024 false negatives (exhaustive 32x32=1024 (a, dx) pairs of chi_5)
  Practical Use : Inject all 5 cyclic mod-5 shifts of this clause per active 5-bit row in SHA-3 r=6/r=7 differential SAT solvers (and C99 v4 DDT pruning) to kill DDT=0 transitions immediately via unit propagation. Clause: (¬dx0 ∨ dx2 ∨ dy0 ∨ dy1) — C99 0-FN guard: `if (!(!dx0 || dx2 || dy0 || dy1)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_chi5_ddt_mus_04_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dx4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((a1 ^^ dx1) ^^ ((!(a2 ^^ dx2)) && (a3 ^^ dx3))))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((a2 ^^ dx2) ^^ ((!(a3 ^^ dx3)) && (a4 ^^ dx4))))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ ((a3 ^^ dx3) ^^ ((!(a4 ^^ dx4)) && (a0 ^^ dx0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ ((a4 ^^ dx4) ^^ ((!(a0 ^^ dx0)) && (a1 ^^ dx1))))) = true)
    (hf_dx0 : dx0 = true)
    (hf_dx2 : dx2 = false)
    (hf_dy0 : dy0 = false)
    (hf_dy1 : dy1 = false) : False := by
  subst hf_dx0
  subst hf_dx2
  subst hf_dy0
  subst hf_dy1
  cases a1 with
  | false =>
    cases a2 with
    | false =>
      cases a0 with
      | false =>
        cases a3 with
        | false =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases a3 with
        | false =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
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
    cases a2 with
    | false =>
      cases a0 with
      | false =>
        cases a3 with
        | false =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
      | true =>
        cases a3 with
        | false =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases dx1 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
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
theorem mus_sha3_chi5_ddt_mus_04
    (a : BitVec 5) (dx : BitVec 5) (dy : BitVec 5)
    (hdy : dy = chi5 a ^^^ chi5 (a ^^^ dx))
    (hf_dx0 : dx.getLsbD 0 = true)
    (hf_dx2 : dx.getLsbD 2 = false)
    (hf_dy0 : dy.getLsbD 0 = false)
    (hf_dy1 : dy.getLsbD 1 = false) : False := by
  exact mus_sha3_chi5_ddt_mus_04_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) (dx.getLsbD 0) (dx.getLsbD 1) (dx.getLsbD 2) (dx.getLsbD 3) (dx.getLsbD 4) (dy.getLsbD 0) (dy.getLsbD 1) (dy.getLsbD 2) (dy.getLsbD 3) (dy.getLsbD 4) (chi5_diff_bit_bool a dx dy 0 (by decide) hdy) (chi5_diff_bit_bool a dx dy 1 (by decide) hdy) (chi5_diff_bit_bool a dx dy 2 (by decide) hdy) (chi5_diff_bit_bool a dx dy 3 (by decide) hdy) (chi5_diff_bit_bool a dx dy 4 (by decide) hdy) hf_dx0 hf_dx2 hf_dy0 hf_dy1
#print axioms mus_sha3_chi5_ddt_mus_04

/-
  Theorem `mus_sha3_chi5_affine_coset_01` — SHA-3 chi_5 State-to-Differential Affine-Coset Lock
  Group         : SHA-3 chi_5 Affine-Coset Linearization (R0+R1)
  MUS Clause    : (a2 ∨ ¬dx0 ∨ dx2 ∨ dy0)  [len=4, orbit=5]
  MUS Minimal   : YES (drop a2 → SAT, drop dx2 → SAT, drop dy0 → SAT, drop ~dx0 → SAT)
  BCP Power     : 3/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/5120 false negatives (exhaustive 5x1024=5120 (shift, a, dx) triples of chi_5)
  Practical Use : Inject at every (round, lane, bit i) of SHA-3 R0+R1 joint SAT/GF(2) models (5 cyclic shifts x 25 rows = 125 sites per round!) to extract linear equations on state bits a[i+1], a[i+2] directly from (dx, dy). Clause: (a2 ∨ ¬dx0 ∨ dx2 ∨ dy0) — C99 0-FN guard: `if (!(a2 || !dx0 || dx2 || dy0)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=3/4).
-/
private theorem mus_sha3_chi5_affine_coset_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dy0 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hf_a2 : a2 = false)
    (hf_dx0 : dx0 = true)
    (hf_dx2 : dx2 = false)
    (hf_dy0 : dy0 = false) : False := by
  subst hf_a2
  subst hf_dx0
  subst hf_dx2
  subst hf_dy0
  cases a0 with
  | false =>
    cases a1 with
    | false =>
      cases dx1 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases dx1 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
  | true =>
    cases a1 with
    | false =>
      cases dx1 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases dx1 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
theorem mus_sha3_chi5_affine_coset_01
    (a : BitVec 5) (dx : BitVec 5) (i : Nat)
    (hf_a2 : a.getLsbD ((i + 2) % 5) = false)
    (hf_dx0 : dx.getLsbD (i % 5) = true)
    (hf_dx2 : dx.getLsbD ((i + 2) % 5) = false)
    (hf_dy0 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) = false) : False := by
  exact mus_sha3_chi5_affine_coset_01_bool_core (a.getLsbD (i % 5)) (a.getLsbD ((i + 1) % 5)) (a.getLsbD ((i + 2) % 5)) (dx.getLsbD (i % 5)) (dx.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 2) % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)) (chi5_diff_mod5_bool a dx i) hf_a2 hf_dx0 hf_dx2 hf_dy0
#print axioms mus_sha3_chi5_affine_coset_01

/-
  Theorem `mus_sha3_chi5_affine_coset_02` — SHA-3 chi_5 State-to-Differential Affine-Coset Lock
  Group         : SHA-3 chi_5 Affine-Coset Linearization (R0+R1)
  MUS Clause    : (¬a1 ∨ ¬dx0 ∨ dx1 ∨ dy0)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx1 → SAT, drop dy0 → SAT, drop ~a1 → SAT, drop ~dx0 → SAT)
  BCP Power     : 3/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/5120 false negatives (exhaustive 5x1024=5120 (shift, a, dx) triples of chi_5)
  Practical Use : Inject at every (round, lane, bit i) of SHA-3 R0+R1 joint SAT/GF(2) models (5 cyclic shifts x 25 rows = 125 sites per round!) to extract linear equations on state bits a[i+1], a[i+2] directly from (dx, dy). Clause: (¬a1 ∨ ¬dx0 ∨ dx1 ∨ dy0) — C99 0-FN guard: `if (!(!a1 || !dx0 || dx1 || dy0)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=3/4).
-/
private theorem mus_sha3_chi5_affine_coset_02_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dy0 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hf_a1 : a1 = true)
    (hf_dx0 : dx0 = true)
    (hf_dx1 : dx1 = false)
    (hf_dy0 : dy0 = false) : False := by
  subst hf_a1
  subst hf_dx0
  subst hf_dx1
  subst hf_dy0
  cases a0 with
  | false =>
    cases a2 with
    | false =>
      cases dx2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases dx2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
  | true =>
    cases a2 with
    | false =>
      cases dx2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
    | true =>
      cases dx2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        exact Bool.noConfusion hc0
theorem mus_sha3_chi5_affine_coset_02
    (a : BitVec 5) (dx : BitVec 5) (i : Nat)
    (hf_a1 : a.getLsbD ((i + 1) % 5) = true)
    (hf_dx0 : dx.getLsbD (i % 5) = true)
    (hf_dx1 : dx.getLsbD ((i + 1) % 5) = false)
    (hf_dy0 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) = false) : False := by
  exact mus_sha3_chi5_affine_coset_02_bool_core (a.getLsbD (i % 5)) (a.getLsbD ((i + 1) % 5)) (a.getLsbD ((i + 2) % 5)) (dx.getLsbD (i % 5)) (dx.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 2) % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)) (chi5_diff_mod5_bool a dx i) hf_a1 hf_dx0 hf_dx1 hf_dy0
#print axioms mus_sha3_chi5_affine_coset_02

/-
  Theorem `mus_sha3_chi5_affine_coset_03` — SHA-3 chi_5 State-to-Differential Affine-Coset Lock
  Group         : SHA-3 chi_5 Affine-Coset Linearization (R0+R1)
  MUS Clause    : (a1 ∨ a2 ∨ ¬dx0 ∨ ¬dx1 ∨ dy0)  [len=5, orbit=5]
  MUS Minimal   : YES (drop a1 → SAT, drop a2 → SAT, drop dy0 → SAT, drop ~dx0 → SAT, drop ~dx1 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/5120 false negatives (exhaustive 5x1024=5120 (shift, a, dx) triples of chi_5)
  Practical Use : Inject at every (round, lane, bit i) of SHA-3 R0+R1 joint SAT/GF(2) models (5 cyclic shifts x 25 rows = 125 sites per round!) to extract linear equations on state bits a[i+1], a[i+2] directly from (dx, dy). Clause: (a1 ∨ a2 ∨ ¬dx0 ∨ ¬dx1 ∨ dy0) — C99 0-FN guard: `if (!(a1 || a2 || !dx0 || !dx1 || dy0)) continue;` (kills 3.12% per site, orbit=5, BCP unit-props=5/5).
-/
private theorem mus_sha3_chi5_affine_coset_03_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dy0 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hf_a1 : a1 = false)
    (hf_a2 : a2 = false)
    (hf_dx0 : dx0 = true)
    (hf_dx1 : dx1 = true)
    (hf_dy0 : dy0 = false) : False := by
  subst hf_a1
  subst hf_a2
  subst hf_dx0
  subst hf_dx1
  subst hf_dy0
  cases a0 with
  | false =>
    cases dx2 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
  | true =>
    cases dx2 with
    | false =>
      exact Bool.noConfusion hc0
    | true =>
      exact Bool.noConfusion hc0
theorem mus_sha3_chi5_affine_coset_03
    (a : BitVec 5) (dx : BitVec 5) (i : Nat)
    (hf_a1 : a.getLsbD ((i + 1) % 5) = false)
    (hf_a2 : a.getLsbD ((i + 2) % 5) = false)
    (hf_dx0 : dx.getLsbD (i % 5) = true)
    (hf_dx1 : dx.getLsbD ((i + 1) % 5) = true)
    (hf_dy0 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) = false) : False := by
  exact mus_sha3_chi5_affine_coset_03_bool_core (a.getLsbD (i % 5)) (a.getLsbD ((i + 1) % 5)) (a.getLsbD ((i + 2) % 5)) (dx.getLsbD (i % 5)) (dx.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 2) % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)) (chi5_diff_mod5_bool a dx i) hf_a1 hf_a2 hf_dx0 hf_dx1 hf_dy0
#print axioms mus_sha3_chi5_affine_coset_03

/-
  Theorem `mus_sha3_chi5_affine_coset_04` — SHA-3 chi_5 State-to-Differential Affine-Coset Lock
  Group         : SHA-3 chi_5 Affine-Coset Linearization (R0+R1)
  MUS Clause    : (a1 ∨ ¬dx0 ∨ dx1 ∨ ¬dx2 ∨ ¬dy0)  [len=5, orbit=5]
  MUS Minimal   : YES (drop a1 → SAT, drop dx1 → SAT, drop ~dx0 → SAT, drop ~dx2 → SAT, drop ~dy0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/5120 false negatives (exhaustive 5x1024=5120 (shift, a, dx) triples of chi_5)
  Practical Use : Inject at every (round, lane, bit i) of SHA-3 R0+R1 joint SAT/GF(2) models (5 cyclic shifts x 25 rows = 125 sites per round!) to extract linear equations on state bits a[i+1], a[i+2] directly from (dx, dy). Clause: (a1 ∨ ¬dx0 ∨ dx1 ∨ ¬dx2 ∨ ¬dy0) — C99 0-FN guard: `if (!(a1 || !dx0 || dx1 || !dx2 || !dy0)) continue;` (kills 3.12% per site, orbit=5, BCP unit-props=5/5).
-/
private theorem mus_sha3_chi5_affine_coset_04_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dy0 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hf_a1 : a1 = false)
    (hf_dx0 : dx0 = true)
    (hf_dx1 : dx1 = false)
    (hf_dx2 : dx2 = true)
    (hf_dy0 : dy0 = true) : False := by
  subst hf_a1
  subst hf_dx0
  subst hf_dx1
  subst hf_dx2
  subst hf_dy0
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
theorem mus_sha3_chi5_affine_coset_04
    (a : BitVec 5) (dx : BitVec 5) (i : Nat)
    (hf_a1 : a.getLsbD ((i + 1) % 5) = false)
    (hf_dx0 : dx.getLsbD (i % 5) = true)
    (hf_dx1 : dx.getLsbD ((i + 1) % 5) = false)
    (hf_dx2 : dx.getLsbD ((i + 2) % 5) = true)
    (hf_dy0 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5) = true) : False := by
  exact mus_sha3_chi5_affine_coset_04_bool_core (a.getLsbD (i % 5)) (a.getLsbD ((i + 1) % 5)) (a.getLsbD ((i + 2) % 5)) (dx.getLsbD (i % 5)) (dx.getLsbD ((i + 1) % 5)) (dx.getLsbD ((i + 2) % 5)) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD (i % 5)) (chi5_diff_mod5_bool a dx i) hf_a1 hf_dx0 hf_dx1 hf_dx2 hf_dy0
#print axioms mus_sha3_chi5_affine_coset_04

/-
  Theorem `mus_sha3_ker_theta_2row_chi5_01` — SHA-3 2-Row ker(theta) Joint Output Obstruction (dx0 = dx1)
  Group         : SHA-3 2-Row ker(theta) + chi_5 Coupling
  MUS Clause    : (dx0 ∨ dx4 ∨ ¬p3 ∨ q3)  [len=4, orbit=5]
  MUS Minimal   : YES (drop dx0 → SAT, drop dx4 → SAT, drop q3 → SAT, drop ~p3 → SAT)
  BCP Power     : 4/4 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 6.25% of naive local assignments per site
  0-FN Check    : 0/3857 false negatives (exhaustive all reachable (dx, dy0, dy1) 2-row ker(theta) triples)
  Practical Use : Inject on every 2-row ker(theta) column-parity pair in SHA-3 r=6/r=7 R0/R1 differential search: enforces cross-row output parity coupling (e.g. detecting when chi_5 MUST break ker(theta) and trigger θ diffusion!). Clause: (dx0 ∨ dx4 ∨ ¬p3 ∨ q3) — C99 0-FN guard: `if (!(dx0 || dx4 || !p3 || q3)) continue;` (kills 6.25% per site, orbit=5, BCP unit-props=4/4).
-/
private theorem mus_sha3_ker_theta_2row_chi5_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (b0 : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (b4 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dx4 : Bool) (p0 : Bool) (p1 : Bool) (p2 : Bool) (p3 : Bool) (p4 : Bool) (q0 : Bool) (q1 : Bool) (q2 : Bool) (q3 : Bool) (q4 : Bool)
    (hc0 : (p0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hc1 : (q0 == ((b0 ^^ ((!b1) && b2)) ^^ ((b0 ^^ dx0) ^^ ((!(b1 ^^ dx1)) && (b2 ^^ dx2))))) = true)
    (hc2 : (p1 == ((a1 ^^ ((!a2) && a3)) ^^ ((a1 ^^ dx1) ^^ ((!(a2 ^^ dx2)) && (a3 ^^ dx3))))) = true)
    (hc3 : (q1 == ((b1 ^^ ((!b2) && b3)) ^^ ((b1 ^^ dx1) ^^ ((!(b2 ^^ dx2)) && (b3 ^^ dx3))))) = true)
    (hc4 : (p2 == ((a2 ^^ ((!a3) && a4)) ^^ ((a2 ^^ dx2) ^^ ((!(a3 ^^ dx3)) && (a4 ^^ dx4))))) = true)
    (hc5 : (q2 == ((b2 ^^ ((!b3) && b4)) ^^ ((b2 ^^ dx2) ^^ ((!(b3 ^^ dx3)) && (b4 ^^ dx4))))) = true)
    (hc6 : (p3 == ((a3 ^^ ((!a4) && a0)) ^^ ((a3 ^^ dx3) ^^ ((!(a4 ^^ dx4)) && (a0 ^^ dx0))))) = true)
    (hc7 : (q3 == ((b3 ^^ ((!b4) && b0)) ^^ ((b3 ^^ dx3) ^^ ((!(b4 ^^ dx4)) && (b0 ^^ dx0))))) = true)
    (hc8 : (p4 == ((a4 ^^ ((!a0) && a1)) ^^ ((a4 ^^ dx4) ^^ ((!(a0 ^^ dx0)) && (a1 ^^ dx1))))) = true)
    (hc9 : (q4 == ((b4 ^^ ((!b0) && b1)) ^^ ((b4 ^^ dx4) ^^ ((!(b0 ^^ dx0)) && (b1 ^^ dx1))))) = true)
    (hf_dx0 : dx0 = false)
    (hf_dx4 : dx4 = false)
    (hf_p3 : p3 = true)
    (hf_q3 : q3 = false) : False := by
  subst hf_dx0
  subst hf_dx4
  subst hf_p3
  subst hf_q3
  cases dx3 with
  | false =>
    cases a0 with
    | false =>
      cases a3 with
      | false =>
        cases b0 with
        | false =>
          cases b3 with
          | false =>
            cases a4 with
            | false =>
              exact Bool.noConfusion hc6
            | true =>
              exact Bool.noConfusion hc6
          | true =>
            cases a4 with
            | false =>
              exact Bool.noConfusion hc6
            | true =>
              exact Bool.noConfusion hc6
        | true =>
          cases b3 with
          | false =>
            cases b4 with
            | false =>
              cases a4 with
              | false =>
                exact Bool.noConfusion hc6
              | true =>
                exact Bool.noConfusion hc6
            | true =>
              cases a4 with
              | false =>
                exact Bool.noConfusion hc6
              | true =>
                exact Bool.noConfusion hc6
          | true =>
            cases b4 with
            | false =>
              cases a4 with
              | false =>
                exact Bool.noConfusion hc6
              | true =>
                exact Bool.noConfusion hc6
            | true =>
              cases a4 with
              | false =>
                exact Bool.noConfusion hc6
              | true =>
                exact Bool.noConfusion hc6
      | true =>
        cases b0 with
        | false =>
          cases b3 with
          | false =>
            cases a4 with
            | false =>
              exact Bool.noConfusion hc6
            | true =>
              exact Bool.noConfusion hc6
          | true =>
            cases a4 with
            | false =>
              exact Bool.noConfusion hc6
            | true =>
              exact Bool.noConfusion hc6
        | true =>
          cases b3 with
          | false =>
            cases b4 with
            | false =>
              cases a4 with
              | false =>
                exact Bool.noConfusion hc6
              | true =>
                exact Bool.noConfusion hc6
            | true =>
              cases a4 with
              | false =>
                exact Bool.noConfusion hc6
              | true =>
                exact Bool.noConfusion hc6
          | true =>
            cases b4 with
            | false =>
              cases a4 with
              | false =>
                exact Bool.noConfusion hc6
              | true =>
                exact Bool.noConfusion hc6
            | true =>
              cases a4 with
              | false =>
                exact Bool.noConfusion hc6
              | true =>
                exact Bool.noConfusion hc6
    | true =>
      cases a3 with
      | false =>
        cases a4 with
        | false =>
          exact Bool.noConfusion hc6
        | true =>
          exact Bool.noConfusion hc6
      | true =>
        cases a4 with
        | false =>
          exact Bool.noConfusion hc6
        | true =>
          exact Bool.noConfusion hc6
  | true =>
    cases a0 with
    | false =>
      cases a3 with
      | false =>
        cases b0 with
        | false =>
          cases b3 with
          | false =>
            cases a4 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
          | true =>
            cases a4 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
        | true =>
          cases b3 with
          | false =>
            cases b4 with
            | false =>
              exact Bool.noConfusion hc7
            | true =>
              exact Bool.noConfusion hc7
          | true =>
            cases b4 with
            | false =>
              exact Bool.noConfusion hc7
            | true =>
              exact Bool.noConfusion hc7
      | true =>
        cases b0 with
        | false =>
          cases b3 with
          | false =>
            cases a4 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
          | true =>
            cases a4 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
        | true =>
          cases b3 with
          | false =>
            cases b4 with
            | false =>
              exact Bool.noConfusion hc7
            | true =>
              exact Bool.noConfusion hc7
          | true =>
            cases b4 with
            | false =>
              exact Bool.noConfusion hc7
            | true =>
              exact Bool.noConfusion hc7
    | true =>
      cases a3 with
      | false =>
        cases a4 with
        | false =>
          cases b0 with
          | false =>
            cases b3 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
          | true =>
            cases b3 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
        | true =>
          cases b0 with
          | false =>
            cases b3 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
          | true =>
            cases b3 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
      | true =>
        cases a4 with
        | false =>
          cases b0 with
          | false =>
            cases b3 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
          | true =>
            cases b3 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
        | true =>
          cases b0 with
          | false =>
            cases b3 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
          | true =>
            cases b3 with
            | false =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
            | true =>
              cases b4 with
              | false =>
                exact Bool.noConfusion hc7
              | true =>
                exact Bool.noConfusion hc7
theorem mus_sha3_ker_theta_2row_chi5_01
    (a : BitVec 5) (b : BitVec 5) (dx : BitVec 5)
    (hf_dx0 : dx.getLsbD 0 = false)
    (hf_dx4 : dx.getLsbD 4 = false)
    (hf_p3 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 3 = true)
    (hf_q3 : (chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 3 = false) : False := by
  exact mus_sha3_ker_theta_2row_chi5_01_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) (b.getLsbD 0) (b.getLsbD 1) (b.getLsbD 2) (b.getLsbD 3) (b.getLsbD 4) (dx.getLsbD 0) (dx.getLsbD 1) (dx.getLsbD 2) (dx.getLsbD 3) (dx.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 4) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 0) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 1) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 2) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 3) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 4) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 0 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 0 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 1 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 1 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 2 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 2 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 3 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 3 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 4 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 4 (by decide) rfl) hf_dx0 hf_dx4 hf_p3 hf_q3
#print axioms mus_sha3_ker_theta_2row_chi5_01

/-
  Theorem `mus_sha3_ker_theta_2row_chi5_02` — SHA-3 2-Row ker(theta) Joint Output Obstruction (dx0 = dx1)
  Group         : SHA-3 2-Row ker(theta) + chi_5 Coupling
  MUS Clause    : (dx2 ∨ dx3 ∨ p0 ∨ p1 ∨ ¬q0)  [len=5, orbit=5]
  MUS Minimal   : YES (drop dx2 → SAT, drop dx3 → SAT, drop p0 → SAT, drop p1 → SAT, drop ~q0 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/3857 false negatives (exhaustive all reachable (dx, dy0, dy1) 2-row ker(theta) triples)
  Practical Use : Inject on every 2-row ker(theta) column-parity pair in SHA-3 r=6/r=7 R0/R1 differential search: enforces cross-row output parity coupling (e.g. detecting when chi_5 MUST break ker(theta) and trigger θ diffusion!). Clause: (dx2 ∨ dx3 ∨ p0 ∨ p1 ∨ ¬q0) — C99 0-FN guard: `if (!(dx2 || dx3 || p0 || p1 || !q0)) continue;` (kills 3.12% per site, orbit=5, BCP unit-props=5/5).
-/
private theorem mus_sha3_ker_theta_2row_chi5_02_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (b0 : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (b4 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dx4 : Bool) (p0 : Bool) (p1 : Bool) (p2 : Bool) (p3 : Bool) (p4 : Bool) (q0 : Bool) (q1 : Bool) (q2 : Bool) (q3 : Bool) (q4 : Bool)
    (hc0 : (p0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hc1 : (q0 == ((b0 ^^ ((!b1) && b2)) ^^ ((b0 ^^ dx0) ^^ ((!(b1 ^^ dx1)) && (b2 ^^ dx2))))) = true)
    (hc2 : (p1 == ((a1 ^^ ((!a2) && a3)) ^^ ((a1 ^^ dx1) ^^ ((!(a2 ^^ dx2)) && (a3 ^^ dx3))))) = true)
    (hc3 : (q1 == ((b1 ^^ ((!b2) && b3)) ^^ ((b1 ^^ dx1) ^^ ((!(b2 ^^ dx2)) && (b3 ^^ dx3))))) = true)
    (hc4 : (p2 == ((a2 ^^ ((!a3) && a4)) ^^ ((a2 ^^ dx2) ^^ ((!(a3 ^^ dx3)) && (a4 ^^ dx4))))) = true)
    (hc5 : (q2 == ((b2 ^^ ((!b3) && b4)) ^^ ((b2 ^^ dx2) ^^ ((!(b3 ^^ dx3)) && (b4 ^^ dx4))))) = true)
    (hc6 : (p3 == ((a3 ^^ ((!a4) && a0)) ^^ ((a3 ^^ dx3) ^^ ((!(a4 ^^ dx4)) && (a0 ^^ dx0))))) = true)
    (hc7 : (q3 == ((b3 ^^ ((!b4) && b0)) ^^ ((b3 ^^ dx3) ^^ ((!(b4 ^^ dx4)) && (b0 ^^ dx0))))) = true)
    (hc8 : (p4 == ((a4 ^^ ((!a0) && a1)) ^^ ((a4 ^^ dx4) ^^ ((!(a0 ^^ dx0)) && (a1 ^^ dx1))))) = true)
    (hc9 : (q4 == ((b4 ^^ ((!b0) && b1)) ^^ ((b4 ^^ dx4) ^^ ((!(b0 ^^ dx0)) && (b1 ^^ dx1))))) = true)
    (hf_dx2 : dx2 = false)
    (hf_dx3 : dx3 = false)
    (hf_p0 : p0 = false)
    (hf_p1 : p1 = false)
    (hf_q0 : q0 = true) : False := by
  subst hf_dx2
  subst hf_dx3
  subst hf_p0
  subst hf_p1
  subst hf_q0
  cases dx1 with
  | false =>
    cases a1 with
    | false =>
      cases a2 with
      | false =>
        cases a3 with
        | false =>
          cases dx0 with
          | false =>
            cases a0 with
            | false =>
              cases b0 with
              | false =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
              | true =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
            | true =>
              cases b0 with
              | false =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
              | true =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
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
          cases dx0 with
          | false =>
            cases a0 with
            | false =>
              cases b0 with
              | false =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
              | true =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
            | true =>
              cases b0 with
              | false =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
              | true =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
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
        cases dx0 with
        | false =>
          cases a0 with
          | false =>
            cases b0 with
            | false =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
            | true =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
          | true =>
            cases b0 with
            | false =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
            | true =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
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
      cases dx0 with
      | false =>
        cases a0 with
        | false =>
          cases a2 with
          | false =>
            cases a3 with
            | false =>
              cases b0 with
              | false =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
              | true =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
            | true =>
              cases b0 with
              | false =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
              | true =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
          | true =>
            cases b0 with
            | false =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
            | true =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
        | true =>
          cases a2 with
          | false =>
            cases a3 with
            | false =>
              cases b0 with
              | false =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
              | true =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
            | true =>
              cases b0 with
              | false =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
              | true =>
                cases b1 with
                | false =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
                | true =>
                  cases b2 with
                  | false =>
                    exact Bool.noConfusion hc1
                  | true =>
                    exact Bool.noConfusion hc1
          | true =>
            cases b0 with
            | false =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
            | true =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  exact Bool.noConfusion hc1
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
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
  | true =>
    cases a1 with
    | false =>
      cases a2 with
      | false =>
        cases a3 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
      | true =>
        cases dx0 with
        | false =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases a0 with
          | false =>
            cases b0 with
            | false =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
            | true =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
          | true =>
            cases b0 with
            | false =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
            | true =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
    | true =>
      cases a2 with
      | false =>
        cases a3 with
        | false =>
          exact Bool.noConfusion hc2
        | true =>
          exact Bool.noConfusion hc2
      | true =>
        cases dx0 with
        | false =>
          cases a0 with
          | false =>
            exact Bool.noConfusion hc0
          | true =>
            exact Bool.noConfusion hc0
        | true =>
          cases a0 with
          | false =>
            cases b0 with
            | false =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
            | true =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
          | true =>
            cases b0 with
            | false =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
            | true =>
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
              | true =>
                cases b2 with
                | false =>
                  cases a3 with
                  | false =>
                    exact Bool.noConfusion hc2
                  | true =>
                    exact Bool.noConfusion hc2
                | true =>
                  exact Bool.noConfusion hc1
theorem mus_sha3_ker_theta_2row_chi5_02
    (a : BitVec 5) (b : BitVec 5) (dx : BitVec 5)
    (hf_dx2 : dx.getLsbD 2 = false)
    (hf_dx3 : dx.getLsbD 3 = false)
    (hf_p0 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 0 = false)
    (hf_p1 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 1 = false)
    (hf_q0 : (chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 0 = true) : False := by
  exact mus_sha3_ker_theta_2row_chi5_02_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) (b.getLsbD 0) (b.getLsbD 1) (b.getLsbD 2) (b.getLsbD 3) (b.getLsbD 4) (dx.getLsbD 0) (dx.getLsbD 1) (dx.getLsbD 2) (dx.getLsbD 3) (dx.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 4) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 0) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 1) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 2) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 3) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 4) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 0 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 0 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 1 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 1 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 2 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 2 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 3 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 3 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 4 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 4 (by decide) rfl) hf_dx2 hf_dx3 hf_p0 hf_p1 hf_q0
#print axioms mus_sha3_ker_theta_2row_chi5_02

/-
  Theorem `mus_sha3_ker_theta_2row_chi5_03` — SHA-3 2-Row ker(theta) Joint Output Obstruction (dx0 = dx1)
  Group         : SHA-3 2-Row ker(theta) + chi_5 Coupling
  MUS Clause    : (dx2 ∨ dx3 ∨ p0 ∨ ¬q0 ∨ q1)  [len=5, orbit=5]
  MUS Minimal   : YES (drop dx2 → SAT, drop dx3 → SAT, drop p0 → SAT, drop q1 → SAT, drop ~q0 → SAT)
  BCP Power     : 4/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/3857 false negatives (exhaustive all reachable (dx, dy0, dy1) 2-row ker(theta) triples)
  Practical Use : Inject on every 2-row ker(theta) column-parity pair in SHA-3 r=6/r=7 R0/R1 differential search: enforces cross-row output parity coupling (e.g. detecting when chi_5 MUST break ker(theta) and trigger θ diffusion!). Clause: (dx2 ∨ dx3 ∨ p0 ∨ ¬q0 ∨ q1) — C99 0-FN guard: `if (!(dx2 || dx3 || p0 || !q0 || q1)) continue;` (kills 3.12% per site, orbit=5, BCP unit-props=4/5).
-/
private theorem mus_sha3_ker_theta_2row_chi5_03_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (b0 : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (b4 : Bool) (dx0 : Bool) (dx1 : Bool) (dx2 : Bool) (dx3 : Bool) (dx4 : Bool) (p0 : Bool) (p1 : Bool) (p2 : Bool) (p3 : Bool) (p4 : Bool) (q0 : Bool) (q1 : Bool) (q2 : Bool) (q3 : Bool) (q4 : Bool)
    (hc0 : (p0 == ((a0 ^^ ((!a1) && a2)) ^^ ((a0 ^^ dx0) ^^ ((!(a1 ^^ dx1)) && (a2 ^^ dx2))))) = true)
    (hc1 : (q0 == ((b0 ^^ ((!b1) && b2)) ^^ ((b0 ^^ dx0) ^^ ((!(b1 ^^ dx1)) && (b2 ^^ dx2))))) = true)
    (hc2 : (p1 == ((a1 ^^ ((!a2) && a3)) ^^ ((a1 ^^ dx1) ^^ ((!(a2 ^^ dx2)) && (a3 ^^ dx3))))) = true)
    (hc3 : (q1 == ((b1 ^^ ((!b2) && b3)) ^^ ((b1 ^^ dx1) ^^ ((!(b2 ^^ dx2)) && (b3 ^^ dx3))))) = true)
    (hc4 : (p2 == ((a2 ^^ ((!a3) && a4)) ^^ ((a2 ^^ dx2) ^^ ((!(a3 ^^ dx3)) && (a4 ^^ dx4))))) = true)
    (hc5 : (q2 == ((b2 ^^ ((!b3) && b4)) ^^ ((b2 ^^ dx2) ^^ ((!(b3 ^^ dx3)) && (b4 ^^ dx4))))) = true)
    (hc6 : (p3 == ((a3 ^^ ((!a4) && a0)) ^^ ((a3 ^^ dx3) ^^ ((!(a4 ^^ dx4)) && (a0 ^^ dx0))))) = true)
    (hc7 : (q3 == ((b3 ^^ ((!b4) && b0)) ^^ ((b3 ^^ dx3) ^^ ((!(b4 ^^ dx4)) && (b0 ^^ dx0))))) = true)
    (hc8 : (p4 == ((a4 ^^ ((!a0) && a1)) ^^ ((a4 ^^ dx4) ^^ ((!(a0 ^^ dx0)) && (a1 ^^ dx1))))) = true)
    (hc9 : (q4 == ((b4 ^^ ((!b0) && b1)) ^^ ((b4 ^^ dx4) ^^ ((!(b0 ^^ dx0)) && (b1 ^^ dx1))))) = true)
    (hf_dx2 : dx2 = false)
    (hf_dx3 : dx3 = false)
    (hf_p0 : p0 = false)
    (hf_q0 : q0 = true)
    (hf_q1 : q1 = false) : False := by
  subst hf_dx2
  subst hf_dx3
  subst hf_p0
  subst hf_q0
  subst hf_q1
  cases dx1 with
  | false =>
    cases b1 with
    | false =>
      cases b2 with
      | false =>
        cases b3 with
        | false =>
          cases dx0 with
          | false =>
            cases b0 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc1
          | true =>
            cases b0 with
            | false =>
              cases a0 with
              | false =>
                cases a1 with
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
              cases a0 with
              | false =>
                cases a1 with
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
          cases dx0 with
          | false =>
            cases b0 with
            | false =>
              exact Bool.noConfusion hc1
            | true =>
              exact Bool.noConfusion hc1
          | true =>
            cases b0 with
            | false =>
              cases a0 with
              | false =>
                cases a1 with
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
              cases a0 with
              | false =>
                cases a1 with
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
        cases dx0 with
        | false =>
          cases b0 with
          | false =>
            exact Bool.noConfusion hc1
          | true =>
            exact Bool.noConfusion hc1
        | true =>
          cases b0 with
          | false =>
            cases a0 with
            | false =>
              cases a1 with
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
            cases a0 with
            | false =>
              cases a1 with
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
      cases dx0 with
      | false =>
        cases b0 with
        | false =>
          cases b2 with
          | false =>
            exact Bool.noConfusion hc1
          | true =>
            exact Bool.noConfusion hc1
        | true =>
          cases b2 with
          | false =>
            exact Bool.noConfusion hc1
          | true =>
            exact Bool.noConfusion hc1
      | true =>
        cases b0 with
        | false =>
          cases b2 with
          | false =>
            cases b3 with
            | false =>
              cases a0 with
              | false =>
                cases a1 with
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
              cases a0 with
              | false =>
                cases a1 with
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
            cases a0 with
            | false =>
              cases a1 with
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
          cases b2 with
          | false =>
            cases b3 with
            | false =>
              cases a0 with
              | false =>
                cases a1 with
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
              cases a0 with
              | false =>
                cases a1 with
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
            cases a0 with
            | false =>
              cases a1 with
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
    cases b1 with
    | false =>
      cases b2 with
      | false =>
        cases b3 with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc3
      | true =>
        cases dx0 with
        | false =>
          cases b0 with
          | false =>
            cases a0 with
            | false =>
              cases a1 with
              | false =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
              | true =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
            | true =>
              cases a1 with
              | false =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
              | true =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
          | true =>
            cases a0 with
            | false =>
              cases a1 with
              | false =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
              | true =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
            | true =>
              cases a1 with
              | false =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
              | true =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
        | true =>
          cases b0 with
          | false =>
            exact Bool.noConfusion hc1
          | true =>
            exact Bool.noConfusion hc1
    | true =>
      cases b2 with
      | false =>
        cases b3 with
        | false =>
          exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc3
      | true =>
        cases dx0 with
        | false =>
          cases b0 with
          | false =>
            cases a0 with
            | false =>
              cases a1 with
              | false =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
              | true =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
            | true =>
              cases a1 with
              | false =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
              | true =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
          | true =>
            cases a0 with
            | false =>
              cases a1 with
              | false =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
              | true =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
            | true =>
              cases a1 with
              | false =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
              | true =>
                cases a2 with
                | false =>
                  cases b3 with
                  | false =>
                    exact Bool.noConfusion hc3
                  | true =>
                    exact Bool.noConfusion hc3
                | true =>
                  exact Bool.noConfusion hc0
        | true =>
          cases b0 with
          | false =>
            exact Bool.noConfusion hc1
          | true =>
            exact Bool.noConfusion hc1
theorem mus_sha3_ker_theta_2row_chi5_03
    (a : BitVec 5) (b : BitVec 5) (dx : BitVec 5)
    (hf_dx2 : dx.getLsbD 2 = false)
    (hf_dx3 : dx.getLsbD 3 = false)
    (hf_p0 : (chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 0 = false)
    (hf_q0 : (chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 0 = true)
    (hf_q1 : (chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 1 = false) : False := by
  exact mus_sha3_ker_theta_2row_chi5_03_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) (b.getLsbD 0) (b.getLsbD 1) (b.getLsbD 2) (b.getLsbD 3) (b.getLsbD 4) (dx.getLsbD 0) (dx.getLsbD 1) (dx.getLsbD 2) (dx.getLsbD 3) (dx.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ dx)).getLsbD 4) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 0) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 1) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 2) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 3) ((chi5 b ^^^ chi5 (b ^^^ dx)).getLsbD 4) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 0 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 0 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 1 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 1 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 2 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 2 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 3 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 3 (by decide) rfl) (chi5_diff_bit_bool a dx (chi5 a ^^^ chi5 (a ^^^ dx)) 4 (by decide) rfl) (chi5_diff_bit_bool b dx (chi5 b ^^^ chi5 (b ^^^ dx)) 4 (by decide) rfl) hf_dx2 hf_dx3 hf_p0 hf_q0 hf_q1
#print axioms mus_sha3_ker_theta_2row_chi5_03

/-
  Theorem `mus_sha3_chi5_dx1f_rowpack_01` — SHA-3 chi_5 Full-Row (dx = 0x1f) Output Obstruction
  Group         : SHA-3 R1 Row-Packing (dx = 0x1f)
  MUS Clause    : (dy0 ∨ dy1 ∨ dy2 ∨ dy3 ∨ dy4)  [len=5, orbit=5]
  MUS Minimal   : YES (drop dy0 → SAT, drop dy1 → SAT, drop dy2 → SAT, drop dy3 → SAT, drop dy4 → SAT)
  BCP Power     : 5/5 literals unit-propagate in CaDiCaL 1.9.5
  Kill Fraction : 3.12% of naive local assignments per site
  0-FN Check    : 0/32 false negatives (exhaustive 32/32 inputs of chi_5(a) ^ chi_5(a ^ 0x1f))
  Practical Use : Inject whenever a SHA-3 R1/R2 row has full 5-bit activity dx = 0x1f (kills forbidden dy bit combinations instantly in SAT/C99 row-packing DP). Clause: (dy0 ∨ dy1 ∨ dy2 ∨ dy3 ∨ dy4) — C99 0-FN guard: `if (!(dy0 || dy1 || dy2 || dy3 || dy4)) continue;` (kills 3.12% per site, orbit=5, BCP unit-props=5/5).
-/
private theorem mus_sha3_chi5_dx1f_rowpack_01_bool_core
    (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (dy0 : Bool) (dy1 : Bool) (dy2 : Bool) (dy3 : Bool) (dy4 : Bool)
    (hc0 : (dy0 == ((a0 ^^ ((!a1) && a2)) ^^ ((!a0) ^^ ((!(!a1)) && (!a2))))) = true)
    (hc1 : (dy1 == ((a1 ^^ ((!a2) && a3)) ^^ ((!a1) ^^ ((!(!a2)) && (!a3))))) = true)
    (hc2 : (dy2 == ((a2 ^^ ((!a3) && a4)) ^^ ((!a2) ^^ ((!(!a3)) && (!a4))))) = true)
    (hc3 : (dy3 == ((a3 ^^ ((!a4) && a0)) ^^ ((!a3) ^^ ((!(!a4)) && (!a0))))) = true)
    (hc4 : (dy4 == ((a4 ^^ ((!a0) && a1)) ^^ ((!a4) ^^ ((!(!a0)) && (!a1))))) = true)
    (hf_dy0 : dy0 = false)
    (hf_dy1 : dy1 = false)
    (hf_dy2 : dy2 = false)
    (hf_dy3 : dy3 = false)
    (hf_dy4 : dy4 = false) : False := by
  subst hf_dy0
  subst hf_dy1
  subst hf_dy2
  subst hf_dy3
  subst hf_dy4
  cases a0 with
  | false =>
    cases a1 with
    | false =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        cases a3 with
        | false =>
          cases a4 with
          | false =>
            exact Bool.noConfusion hc2
          | true =>
            exact Bool.noConfusion hc4
        | true =>
          exact Bool.noConfusion hc1
    | true =>
      cases a2 with
      | false =>
        cases a3 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          cases a4 with
          | false =>
            exact Bool.noConfusion hc3
          | true =>
            exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc0
  | true =>
    cases a1 with
    | false =>
      cases a2 with
      | false =>
        exact Bool.noConfusion hc0
      | true =>
        cases a3 with
        | false =>
          cases a4 with
          | false =>
            exact Bool.noConfusion hc2
          | true =>
            exact Bool.noConfusion hc3
        | true =>
          exact Bool.noConfusion hc1
    | true =>
      cases a2 with
      | false =>
        cases a3 with
        | false =>
          exact Bool.noConfusion hc1
        | true =>
          cases a4 with
          | false =>
            exact Bool.noConfusion hc4
          | true =>
            exact Bool.noConfusion hc2
      | true =>
        exact Bool.noConfusion hc0
theorem mus_sha3_chi5_dx1f_rowpack_01
    (a : BitVec 5)
    (hf_dy0 : (chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 0 = false)
    (hf_dy1 : (chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 1 = false)
    (hf_dy2 : (chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 2 = false)
    (hf_dy3 : (chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 3 = false)
    (hf_dy4 : (chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 4 = false) : False := by
  exact mus_sha3_chi5_dx1f_rowpack_01_bool_core (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (a.getLsbD 4) ((chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 0) ((chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 1) ((chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 2) ((chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 3) ((chi5 a ^^^ chi5 (a ^^^ 0x1f#5)).getLsbD 4) (chi5_dx1f_bit_bool a 0 (by decide)) (chi5_dx1f_bit_bool a 1 (by decide)) (chi5_dx1f_bit_bool a 2 (by decide)) (chi5_dx1f_bit_bool a 3 (by decide)) (chi5_dx1f_bit_bool a 4 (by decide)) hf_dy0 hf_dy1 hf_dy2 hf_dy3 hf_dy4
#print axioms mus_sha3_chi5_dx1f_rowpack_01

end AutoMinedBlake3AndSha3Unsat
