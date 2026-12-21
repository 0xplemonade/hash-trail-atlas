/-
  Blake3R3Hw2K15J3EscapeProofs.lean — Pure-Kernel Lean 4 Formalization

  Standalone, zero-import, zero-axiom (`0 sorry`, `0 admit`, `0 native_decide`, `0 custom axioms`),
  pure-kernel `BitVec 32` proofs (Lean 4.35.0).

  Proves:
    1. Exact single-`G` state invertibility (`blake3G_inv_left`, `blake3G_inv_right`).
    2. Exact single-`G` algebraic message bijection from `(a, b, c, d)` and `(b2, c2)`
       (`blake3G_recoverMsgFromBC_exact`, `blake3G_recoverMsgFromBC_unique`) —
       enabling 0-SAT deterministic message modification of any single `G` call.
    3. Exact full-I/O message recovery iff (`blake3G_exists_msg_iff`) and uniqueness
       (`blake3G_msg_unique_of_eq`).
    4. Exact `R0_Col G1` `cv[1]`-shift invariance law (`blake3G_cv1_shift_invariance` &
       `blake3G_cv1_pair_invariance`) — proving `cv[1]` alone imposes zero algebraic
       constraint inside `R0_Col G1` because `m[2]` absorbs arbitrary `cv[1]` shifts.
    5. Exact Round-0 16-word bijection (`blake3R0_invert_left`, `blake3R0_invert_right`)
       proving Round 0 has zero search cost for free `m[0..15]`.
    6. Exact single-`G` differential annihilation & dead-trail obstruction theorems:
       - `blake3G_zero_msg_injective` (fixed `mx, my` => `G` is injective on state)
       - `blake3G_only_mx_annihilation_iff` (`Δmy = 0, Δout = 0 <=> Δb = Δc = Δd = 0 ∧ a+x = a'+x'`)
       - `blake3G_only_my_annihilation_iff` (`Δmx = 0, Δout = 0 <=> Δb = Δc = 0 ∧ d^a1 = d'^a1' ∧ a1+y = a1'+y'`)
       - `blake3G_zero_in_single_out_a_dead` (exact obstruction killing ALL `R1_Diag`-inactive
         `{3,4,6}`, `{0,3,4}`, `{0,3}`, `{0,4}`, `{3,6}`, `{4,6}` trails!)
       - `blake3G_prob1_mx_cancel` (universal prob-1 cancellation used by `R2_Col G0` & `R2_Diag G6`).

  Attribution: Credits `@omergoldz` (Omer Goldzweig), Devon Jonte
  (`devonjonte/hash-collision-frontier`), and Hao-Wang-Jiao-Gong (`ePrint 2023/299`);
  atlas coordination credits Dariia Porechna (`@dariolina`, valid Yukon
  `ef0e26f8-c821-488c-9326-8eaf0b223028`), Lamb (`@lamb356`), and CyberAxe (`@Jbenisek`).
-/

namespace Blake3R3Escape

abbrev W := BitVec 32

@[inline] def ror32 (x : W) (r : Nat) : W := BitVec.rotateRight x r
@[inline] def rol32 (x : W) (r : Nat) : W := BitVec.rotateLeft x r

private theorem rol_ror32 (x : W) (r : Nat) : rol32 (ror32 x r) r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol32, ror32, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  have hrm : r % 32 < 32 := Nat.mod_lt r (by decide)
  by_cases h1 : i < r % 32
  · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ (32 - r % 32 + i < 32 - r % 32))]
    have h3 : 32 - r % 32 + i < 32 := by omega
    simp only [h3, decide_true, Bool.true_and]
    congr 1; omega
  · rw [ite_eq_right h1, BitVec.getLsbD_rotateRight]
    have h2 : i - r % 32 < 32 - r % 32 := by omega
    rw [ite_eq_left h2]
    congr 1; omega

private theorem ror_rol32 (x : W) (r : Nat) : ror32 (rol32 x r) r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol32, ror32, BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
  simp only [hi, decide_true, Bool.true_and]
  have hrm : r % 32 < 32 := Nat.mod_lt r (by decide)
  by_cases h1 : i < 32 - r % 32
  · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ (r % 32 + i < r % 32))]
    have h3 : r % 32 + i < 32 := by omega
    simp only [h3, decide_true, Bool.true_and]
    congr 1; omega
  · rw [ite_eq_right h1, BitVec.getLsbD_rotateLeft]
    have h2 : i - (32 - r % 32) < r % 32 := by omega
    rw [ite_eq_left h2]
    congr 1; omega

private theorem xor_cancel_right (x y : W) : (x ^^^ y) ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem xor_cancel_left (x y : W) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem xor_swap_cancel_right (x y : W) : y ^^^ (x ^^^ y) = x := by
  rw [BitVec.xor_comm x y, xor_cancel_left]

private theorem add_sub_cancel32 (x y : W) : (x + y) - y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

private theorem add_sub_cancel_left32 (x y : W) : (x + y) - x = y := by
  rw [BitVec.add_comm x y, add_sub_cancel32]

private theorem sub_add_cancel32 (x y : W) : (x - y) + y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]

private theorem add_sub_cancel_swap32 (x y : W) : x + (y - x) = y := by
  rw [BitVec.add_comm, sub_add_cancel32]

private theorem add_add_sub_cancel32 (a b x : W) : (a + b + x) - b - x = a := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    a + b + x + -b + -x = a + (b + -b) + (x + -x) := by ac_rfl
    _ = a := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]

private theorem add_add_sub_ab (a b x : W) : (a + b + x) - a - b = x := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    a + b + x + -a + -b = x + (a + -a) + (b + -b) := by ac_rfl
    _ = x := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]

private theorem add_sub_add_cancel32 (a b c : W) : a + b + (c - a - b) = c := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    a + b + (c + -a + -b) = c + (a + -a) + (b + -b) := by ac_rfl
    _ = c := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]

private theorem sub_sub_add_add32 (u v z : W) : u - v - z + v + z = u := by
  calc
    u - v - z + v + z = (u - v - z) + z + v := by ac_rfl
    _ = (u - v) + v := by rw [sub_add_cancel32]
    _ = u := by rw [sub_add_cancel32]

private theorem xor_cancel_right_eq {u v w : W} (h : u ^^^ w = v ^^^ w) : u = v := by
  have := congrArg (fun t => t ^^^ w) h
  simp only [xor_cancel_right] at this
  exact this

private theorem xor_cancel_left_eq {u v w : W} (h : w ^^^ u = w ^^^ v) : u = v := by
  have := congrArg (fun t => w ^^^ t) h
  simp only [xor_cancel_left] at this
  exact this

private theorem add_cancel_right_eq {u v w : W} (h : u + w = v + w) : u = v := by
  have := congrArg (fun t => t - w) h
  simp only [add_sub_cancel32] at this
  exact this

private theorem add_cancel_left_eq {u v w : W} (h : w + u = w + v) : u = v := by
  have := congrArg (fun t => t - w) h
  simp only [add_sub_cancel_left32] at this
  exact this

/-- Unmodified BLAKE3 quarter-round `G(a, b, c, d; x, y)`. -/
def blake3G (a b c d x y : W) : W × W × W × W :=
  let a1 := a + b + x
  let d1 := ror32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := ror32 (b ^^^ c1) 12
  let a2 := a1 + b1 + y
  let d2 := ror32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := ror32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Exact inverse of `G` given `(x, y)`. -/
def blake3GInv (a2 b2 c2 d2 x y : W) : W × W × W × W :=
  let b1 := rol32 b2 7 ^^^ c2
  let c1 := c2 - d2
  let d1 := rol32 d2 8 ^^^ a2
  let a1 := a2 - b1 - y
  let b  := rol32 b1 12 ^^^ c1
  let c  := c1 - d1
  let d  := rol32 d1 16 ^^^ a1
  let a  := a1 - b - x
  (a, b, c, d)

/-- Exact message recovery from full input `(a,b,c,d)` and output `(b2,c2)`. -/
def recoverMsgFromBC (a b c d b2 c2 : W) : W × W × W × W :=
  let b1 := rol32 b2 7 ^^^ c2
  let c1 := rol32 b1 12 ^^^ b
  let d1 := c1 - c
  let a1 := rol32 d1 16 ^^^ d
  let x  := a1 - a - b
  let d2 := c2 - c1
  let a2 := rol32 d2 8 ^^^ d1
  let y  := a2 - a1 - b1
  (x, y, a2, d2)

/-- Full-I/O consistency predicate (message-independent invariants on `b` and `c`). -/
def gConsistentIO (b c a2 b2 c2 d2 : W) : Prop :=
  let b1 := rol32 b2 7 ^^^ c2
  let c1 := c2 - d2
  let d1 := rol32 d2 8 ^^^ a2
  (rol32 b1 12 ^^^ c1 = b) ∧ (c1 - d1 = c)

/-- Recover `(x, y)` from full input and output states. -/
def recoverMsgFromIO (a b _c d a2 b2 c2 d2 : W) : W × W :=
  let b1 := rol32 b2 7 ^^^ c2
  let d1 := rol32 d2 8 ^^^ a2
  let a1 := rol32 d1 16 ^^^ d
  (a1 - a - b, a2 - a1 - b1)

/-- Theorem 1a: Left inverse of `blake3G` on state words. -/
theorem blake3G_inv_left (a b c d x y : W) :
    let (a2, b2, c2, d2) := blake3G a b c d x y
    blake3GInv a2 b2 c2 d2 x y = (a, b, c, d) := by
  dsimp only [blake3G, blake3GInv]
  generalize ha1 : a + b + x = a1
  generalize hd1 : ror32 (d ^^^ a1) 16 = d1
  generalize hc1 : c + d1 = c1
  generalize hb1 : ror32 (b ^^^ c1) 12 = b1
  generalize ha2 : a1 + b1 + y = a2
  generalize hd2 : ror32 (d1 ^^^ a2) 8 = d2
  generalize hc2 : c1 + d2 = c2
  generalize hb2 : ror32 (b1 ^^^ c2) 7 = b2
  have hb1_r : rol32 b2 7 ^^^ c2 = b1 := by rw [← hb2, rol_ror32, ← hc2, xor_cancel_right]
  have hc1_r : c2 - d2 = c1 := by rw [← hc2, add_sub_cancel32]
  have hd1_r : rol32 d2 8 ^^^ a2 = d1 := by rw [← hd2, rol_ror32, xor_cancel_right]
  have ha1_r : a2 - b1 - y = a1 := by rw [← ha2, add_add_sub_cancel32]
  have hb_r  : rol32 b1 12 ^^^ c1 = b := by rw [← hb1, rol_ror32, xor_cancel_right]
  have hc_r  : c1 - d1 = c := by rw [← hc1, add_sub_cancel32]
  have hd_r  : rol32 d1 16 ^^^ a1 = d := by rw [← hd1, rol_ror32, xor_cancel_right]
  have ha_r  : a1 - b - x = a := by rw [← ha1, add_add_sub_cancel32]
  simp only [hb1_r, hc1_r, hd1_r, ha1_r, hb_r, hc_r, hd_r, ha_r]

/-- Theorem 1b: Right inverse of `blake3G` on state words. -/
theorem blake3G_inv_right (a2 b2 c2 d2 x y : W) :
    let (a, b, c, d) := blake3GInv a2 b2 c2 d2 x y
    blake3G a b c d x y = (a2, b2, c2, d2) := by
  dsimp only [blake3G, blake3GInv]
  generalize hb1 : rol32 b2 7 ^^^ c2 = b1
  generalize hc1 : c2 - d2 = c1
  generalize hd1 : rol32 d2 8 ^^^ a2 = d1
  generalize ha1 : a2 - b1 - y = a1
  generalize hb  : rol32 b1 12 ^^^ c1 = b
  generalize hc  : c1 - d1 = c
  generalize hd  : rol32 d1 16 ^^^ a1 = d
  generalize ha  : a1 - b - x = a
  have ha1_f : a + b + x = a1 := by rw [← ha, sub_sub_add_add32]
  have hd1_f : ror32 (d ^^^ a1) 16 = d1 := by rw [← hd, xor_cancel_right, ror_rol32]
  have hc1_f : c + d1 = c1 := by rw [← hc, sub_add_cancel32]
  have hb1_f : ror32 (b ^^^ c1) 12 = b1 := by rw [← hb, xor_cancel_right, ror_rol32]
  have ha2_f : a1 + b1 + y = a2 := by rw [← ha1, sub_sub_add_add32]
  have hd2_f : ror32 (d1 ^^^ a2) 8 = d2 := by rw [← hd1, xor_cancel_right, ror_rol32]
  have hc2_f : c1 + d2 = c2 := by rw [← hc1, sub_add_cancel32]
  have hb2_f : ror32 (b1 ^^^ c2) 7 = b2 := by rw [← hb1, xor_cancel_right, ror_rol32]
  simp only [ha1_f, hd1_f, hc1_f, hb1_f, ha2_f, hd2_f, hc2_f, hb2_f]

/-- Theorem 2: Exact bijective recovery of `(x, y, a2, d2)` from `(a, b, c, d)` and `(b2, c2)`. -/
theorem blake3G_recoverMsgFromBC_exact (a b c d x y : W) :
    let (a2, b2, c2, d2) := blake3G a b c d x y
    recoverMsgFromBC a b c d b2 c2 = (x, y, a2, d2) := by
  dsimp only [blake3G, recoverMsgFromBC]
  generalize ha1 : a + b + x = a1
  generalize hd1 : ror32 (d ^^^ a1) 16 = d1
  generalize hc1 : c + d1 = c1
  generalize hb1 : ror32 (b ^^^ c1) 12 = b1
  generalize ha2 : a1 + b1 + y = a2
  generalize hd2 : ror32 (d1 ^^^ a2) 8 = d2
  generalize hc2 : c1 + d2 = c2
  generalize hb2 : ror32 (b1 ^^^ c2) 7 = b2
  have hb1_r : rol32 b2 7 ^^^ c2 = b1 := by rw [← hb2, rol_ror32, xor_cancel_right]
  have hc1_r : rol32 b1 12 ^^^ b = c1 := by rw [← hb1, rol_ror32, BitVec.xor_comm b c1, xor_cancel_right]
  have hd1_r : c1 - c = d1 := by rw [← hc1, add_sub_cancel_left32]
  have ha1_r : rol32 d1 16 ^^^ d = a1 := by rw [← hd1, rol_ror32, BitVec.xor_comm d a1, xor_cancel_right]
  have hx_r  : a1 - a - b = x := by rw [← ha1, add_add_sub_ab]
  have hd2_r : c2 - c1 = d2 := by rw [← hc2, add_sub_cancel_left32]
  have ha2_r : rol32 d2 8 ^^^ d1 = a2 := by rw [← hd2, rol_ror32, BitVec.xor_comm d1 a2, xor_cancel_right]
  have hy_r  : a2 - a1 - b1 = y := by rw [← ha2, add_add_sub_ab]
  simp only [hb1_r, hc1_r, hd1_r, ha1_r, hx_r, hd2_r, ha2_r, hy_r]

/-- Theorem 2b: Uniqueness of `(x, y, a2, d2)` given `(a, b, c, d)` and `(b2, c2)`. -/
theorem blake3G_recoverMsgFromBC_unique (a b c d x y x' y' a2 b2 c2 d2 a2' d2' : W)
    (h1 : blake3G a b c d x y = (a2, b2, c2, d2))
    (h2 : blake3G a b c d x' y' = (a2', b2, c2, d2')) :
    x = x' ∧ y = y' ∧ a2 = a2' ∧ d2 = d2' := by
  have e1 := blake3G_recoverMsgFromBC_exact a b c d x y
  have e2 := blake3G_recoverMsgFromBC_exact a b c d x' y'
  rw [h1] at e1
  rw [h2] at e2
  have eqv : (x, y, a2, d2) = (x', y', a2', d2') := e1.symm.trans e2
  cases eqv
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Helper lemma: reconstructing `blake3G` from `gConsistentIO` and `recoverMsgFromIO`. -/
private theorem blake3G_recoverMsgFromIO_right (a b c d a2 b2 c2 d2 : W)
    (hc_io : gConsistentIO b c a2 b2 c2 d2) :
    let r := recoverMsgFromIO a b c d a2 b2 c2 d2
    blake3G a b c d r.1 r.2 = (a2, b2, c2, d2) := by
  dsimp only [gConsistentIO] at hc_io
  dsimp only [recoverMsgFromIO, blake3G]
  generalize hb1 : rol32 b2 7 ^^^ c2 = b1
  generalize hc1 : c2 - d2 = c1
  generalize hd1 : rol32 d2 8 ^^^ a2 = d1
  generalize ha1 : rol32 d1 16 ^^^ d = a1
  rw [hb1, hc1, hd1] at hc_io
  rcases hc_io with ⟨hb_eq, hc_eq⟩
  have ha1_f : a + b + (a1 - a - b) = a1 := add_sub_add_cancel32 a b a1
  have hd1_f : ror32 (d ^^^ a1) 16 = d1 := by rw [← ha1, xor_swap_cancel_right, ror_rol32]
  have hc1_f : c + d1 = c1 := by rw [← hc_eq, sub_add_cancel32]
  have hb1_f : ror32 (b ^^^ c1) 12 = b1 := by rw [← hb_eq, xor_cancel_right, ror_rol32]
  have ha2_f : a1 + b1 + (a2 - a1 - b1) = a2 := add_sub_add_cancel32 a1 b1 a2
  have hd2_f : ror32 (d1 ^^^ a2) 8 = d2 := by rw [← hd1, xor_cancel_right, ror_rol32]
  have hc2_f : c1 + d2 = c2 := by rw [← hc1, sub_add_cancel32]
  have hb2_f : ror32 (b1 ^^^ c2) 7 = b2 := by rw [← hb1, xor_cancel_right, ror_rol32]
  simp only [ha1_f, hd1_f, hc1_f, hb1_f, ha2_f, hd2_f, hc2_f, hb2_f]

/-- Theorem 3a: Exact existence iff for `(x, y)` given full input & output states. -/
theorem blake3G_exists_msg_iff (a b c d a2 b2 c2 d2 : W) :
    (∃ x y : W, blake3G a b c d x y = (a2, b2, c2, d2)) ↔ gConsistentIO b c a2 b2 c2 d2 := by
  constructor
  · rintro ⟨x, y, h⟩
    have hinv := blake3G_inv_left a b c d x y
    rw [h] at hinv
    dsimp only [blake3GInv] at hinv
    dsimp only [gConsistentIO]
    cases hinv
    exact ⟨rfl, rfl⟩
  · intro hc
    exact ⟨(recoverMsgFromIO a b c d a2 b2 c2 d2).1,
           (recoverMsgFromIO a b c d a2 b2 c2 d2).2,
           blake3G_recoverMsgFromIO_right a b c d a2 b2 c2 d2 hc⟩

/-- Theorem 3b: Uniqueness of `(x, y)` given full input & output states. -/
theorem blake3G_msg_unique_of_eq (a b c d x y x' y' a2 b2 c2 d2 : W)
    (h1 : blake3G a b c d x y = (a2, b2, c2, d2))
    (h2 : blake3G a b c d x' y' = (a2, b2, c2, d2)) :
    x = x' ∧ y = y' := by
  have u := blake3G_recoverMsgFromBC_unique a b c d x y x' y' a2 b2 c2 d2 a2 d2 h1 h2
  exact ⟨u.1, u.2.1⟩

/-- Theorem 4a: `cv[1]`-shift invariance of `blake3G` (`R0_Col G1` absorbs any `cv[1]` shift in `m[2]`). -/
theorem blake3G_cv1_shift_invariance (cv1 cv1' cv5 iv1 ctr1 x y : W) :
    blake3G cv1' cv5 iv1 ctr1 (x + cv1 - cv1') y = blake3G cv1 cv5 iv1 ctr1 x y := by
  dsimp only [blake3G]
  have h : cv1' + cv5 + (x + cv1 - cv1') = cv1 + cv5 + x := by
    rw [BitVec.sub_eq_add_neg]
    calc
      cv1' + cv5 + (x + cv1 + -cv1')
          = (cv1' + -cv1') + (cv1 + cv5 + x) := by ac_rfl
      _   = cv1 + cv5 + x := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [h]

/-- Theorem 4b: Pair-differential `cv[1]`-shift invariance (for any `Δx, Δy`). -/
theorem blake3G_cv1_pair_invariance (cv1 cv1' cv5 iv1 ctr1 x y dx dy : W) :
    blake3G cv1' cv5 iv1 ctr1 (x + cv1 - cv1') y = blake3G cv1 cv5 iv1 ctr1 x y ∧
    blake3G cv1' cv5 iv1 ctr1 ((x + cv1 - cv1') + dx) (y + dy) =
      blake3G cv1 cv5 iv1 ctr1 (x + dx) (y + dy) := by
  constructor
  · exact blake3G_cv1_shift_invariance cv1 cv1' cv5 iv1 ctr1 x y
  · have h : (x + cv1 - cv1') + dx = (x + dx) + cv1 - cv1' := by
      simp only [BitVec.sub_eq_add_neg]
      ac_rfl
    rw [h]
    exact blake3G_cv1_shift_invariance cv1 cv1' cv5 iv1 ctr1 (x + dx) (y + dy)

/-- Theorem 5: Single-`G` exact `mx`-cancellation (`prob 1`, e.g., `R2_Col G0` & `R2_Diag G6`). -/
theorem blake3G_prob1_mx_cancel (a a' b c d x x' y : W)
    (h : a + x = a' + x') :
    blake3G a b c d x y = blake3G a' b c d x' y := by
  dsimp only [blake3G]
  have ha1 : a + b + x = a' + b + x' := by
    calc
      a + b + x = b + (a + x) := by ac_rfl
      _ = b + (a' + x') := by rw [h]
      _ = a' + b + x' := by ac_rfl
  rw [ha1]

/-- Theorem 6a: Fixed-message `G` is injective on all 4 state words. -/
theorem blake3G_zero_msg_injective (a b c d a' b' c' d' x y : W)
    (h : blake3G a b c d x y = blake3G a' b' c' d' x y) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := blake3G_inv_left a b c d x y
  have h2 := blake3G_inv_left a' b' c' d' x y
  rw [h] at h1
  have eqv : (a, b, c, d) = (a', b', c', d') := h1.symm.trans h2
  cases eqv
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 6b: Single-`mx` (`Δmy = 0`) full-output annihilation exact iff. -/
theorem blake3G_only_mx_annihilation_iff (a b c d a' b' c' d' x x' y : W) :
    blake3G a b c d x y = blake3G a' b' c' d' x' y ↔
      (b = b' ∧ c = c' ∧ d = d' ∧ a + x = a' + x') := by
  constructor
  · intro h
    dsimp only [blake3G] at h
    injection h with ha2 hrest
    injection hrest with hb2 hrest2
    injection hrest2 with hc2 hd2
    have hb1 : ror32 (b ^^^ (c + ror32 (d ^^^ (a + b + x)) 16)) 12 =
               ror32 (b' ^^^ (c' + ror32 (d' ^^^ (a' + b' + x')) 16)) 12 := by
      have := congrArg (fun t => rol32 t 7) hb2
      simp only [rol_ror32] at this
      rw [hc2] at this
      exact xor_cancel_right_eq this
    have hc1 : c + ror32 (d ^^^ (a + b + x)) 16 = c' + ror32 (d' ^^^ (a' + b' + x')) 16 := by
      rw [hd2] at hc2
      exact add_cancel_right_eq hc2
    have hd1 : ror32 (d ^^^ (a + b + x)) 16 = ror32 (d' ^^^ (a' + b' + x')) 16 := by
      have := congrArg (fun t => rol32 t 8) hd2
      simp only [rol_ror32] at this
      rw [ha2] at this
      exact xor_cancel_right_eq this
    have ha1 : a + b + x = a' + b' + x' := by
      rw [hb1] at ha2
      have hre : (a + b + x) + (ror32 (b' ^^^ (c' + ror32 (d' ^^^ (a' + b' + x')) 16)) 12 + y) =
                 (a' + b' + x') + (ror32 (b' ^^^ (c' + ror32 (d' ^^^ (a' + b' + x')) 16)) 12 + y) := by
        calc
          (a + b + x) + (_ + y) = (a + b + x) + _ + y := by ac_rfl
          _ = (a' + b' + x') + _ + y := ha2
          _ = (a' + b' + x') + (_ + y) := by ac_rfl
      exact add_cancel_right_eq hre
    have hb : b = b' := by
      have := congrArg (fun t => rol32 t 12) hb1
      simp only [rol_ror32] at this
      rw [hc1] at this
      exact xor_cancel_right_eq this
    have hc : c = c' := by
      rw [hd1] at hc1
      exact add_cancel_right_eq hc1
    have hd : d = d' := by
      have := congrArg (fun t => rol32 t 16) hd1
      simp only [rol_ror32] at this
      rw [ha1] at this
      exact xor_cancel_right_eq this
    have hax : a + x = a' + x' := by
      rw [hb] at ha1
      have hre : (a + x) + b' = (a' + x') + b' := by
        calc
          (a + x) + b' = a + b' + x := by ac_rfl
          _ = a' + b' + x' := ha1
          _ = (a' + x') + b' := by ac_rfl
      exact add_cancel_right_eq hre
    exact ⟨hb, hc, hd, hax⟩
  · rintro ⟨rfl, rfl, rfl, hax⟩
    exact blake3G_prob1_mx_cancel a a' b c d x x' y hax

/-- Theorem 6c: Single-`my` (`Δmx = 0`) full-output annihilation exact iff. -/
theorem blake3G_only_my_annihilation_iff (a b c d a' b' c' d' x y y' : W) :
    blake3G a b c d x y = blake3G a' b' c' d' x y' ↔
      (b = b' ∧ c = c' ∧
        (d ^^^ (a + b + x) = d' ^^^ (a' + b' + x)) ∧
        ((a + b + x) + y = (a' + b' + x) + y')) := by
  constructor
  · intro h
    dsimp only [blake3G] at h
    injection h with ha2 hrest
    injection hrest with hb2 hrest2
    injection hrest2 with hc2 hd2
    have hb1 : ror32 (b ^^^ (c + ror32 (d ^^^ (a + b + x)) 16)) 12 =
               ror32 (b' ^^^ (c' + ror32 (d' ^^^ (a' + b' + x)) 16)) 12 := by
      have := congrArg (fun t => rol32 t 7) hb2
      simp only [rol_ror32] at this
      rw [hc2] at this
      exact xor_cancel_right_eq this
    have hc1 : c + ror32 (d ^^^ (a + b + x)) 16 = c' + ror32 (d' ^^^ (a' + b' + x)) 16 := by
      rw [hd2] at hc2
      exact add_cancel_right_eq hc2
    have hd1 : ror32 (d ^^^ (a + b + x)) 16 = ror32 (d' ^^^ (a' + b' + x)) 16 := by
      have := congrArg (fun t => rol32 t 8) hd2
      simp only [rol_ror32] at this
      rw [ha2] at this
      exact xor_cancel_right_eq this
    have hb : b = b' := by
      have := congrArg (fun t => rol32 t 12) hb1
      simp only [rol_ror32] at this
      rw [hc1] at this
      exact xor_cancel_right_eq this
    have hc : c = c' := by
      rw [hd1] at hc1
      exact add_cancel_right_eq hc1
    have hda : d ^^^ (a + b + x) = d' ^^^ (a' + b' + x) := by
      have := congrArg (fun t => rol32 t 16) hd1
      simp only [rol_ror32] at this
      exact this
    have hay : (a + b + x) + y = (a' + b' + x) + y' := by
      rw [hb1] at ha2
      have hre : ((a + b + x) + y) + ror32 (b' ^^^ (c' + ror32 (d' ^^^ (a' + b' + x)) 16)) 12 =
                 ((a' + b' + x) + y') + ror32 (b' ^^^ (c' + ror32 (d' ^^^ (a' + b' + x)) 16)) 12 := by
        have hswap : ∀ p q r : W, p + q + r = p + r + q := by intros; ac_rfl
        rw [hswap (a + b + x) y _, ha2, hswap (a' + b' + x) _ y']
      exact add_cancel_right_eq hre
    exact ⟨hb, hc, hda, hay⟩
  · rintro ⟨rfl, rfl, hda, hay⟩
    dsimp only [blake3G]
    rw [hda]
    have ha2 : a + b + x + ror32 (b ^^^ (c + ror32 (d' ^^^ (a' + b + x)) 16)) 12 + y =
               a' + b + x + ror32 (b ^^^ (c + ror32 (d' ^^^ (a' + b + x)) 16)) 12 + y' := by
      have hswap : ∀ p q r : W, p + q + r = p + r + q := by intros; ac_rfl
      rw [hswap (a + b + x) _ y, hay, hswap (a' + b + x) y' _]
    rw [ha2]

/-- Theorem 6d: EXACT `R1_Diag`-inactive dead-trail obstruction!
    Proves that for ALL 32-bit states `(a, b, c, d)` and messages `(x, y), (x', y')`:
    if `Δin = 0` and `(Δb2, Δc2, Δd2) = (0, 0, 0)`, then `x = x' ∧ y = y' ∧ a2 = a2'`.
    Immediately kills ALL `R1_Diag`-inactive trails targeting single-word `a2` cancellation
    into `R2_Diag` (e.g., `{3, 4, 6}`, `{0, 3, 4}`, `{0, 3}`, `{0, 4}`, `{3, 6}`, `{4, 6}`!). -/
theorem blake3G_zero_in_single_out_a_dead (a b c d x y x' y' a2 a2' b2 c2 d2 : W)
    (h1 : blake3G a b c d x y = (a2, b2, c2, d2))
    (h2 : blake3G a b c d x' y' = (a2', b2, c2, d2)) :
    x = x' ∧ y = y' ∧ a2 = a2' := by
  dsimp only [blake3G] at h1 h2
  injection h1 with ha1 h1r; injection h1r with hb1 h1r2; injection h1r2 with hc1 hd1
  injection h2 with ha2 h2r; injection h2r with hb2 h2r2; injection h2r2 with hc2 hd2
  have hc1_eq : c + ror32 (d ^^^ (a + b + x)) 16 = c + ror32 (d ^^^ (a + b + x')) 16 := by
    have e1 : c + ror32 (d ^^^ (a + b + x)) 16 = c2 - d2 := by
      rw [← hc1, ← hd1, add_sub_cancel32]
    have e2 : c + ror32 (d ^^^ (a + b + x')) 16 = c2 - d2 := by
      rw [← hc2, ← hd2, add_sub_cancel32]
    exact e1.trans e2.symm
  have hd1_eq : ror32 (d ^^^ (a + b + x)) 16 = ror32 (d ^^^ (a + b + x')) 16 :=
    add_cancel_left_eq hc1_eq
  have hax_eq : a + b + x = a + b + x' := by
    have := congrArg (fun t => rol32 t 16) hd1_eq
    simp only [rol_ror32] at this
    exact xor_cancel_left_eq this
  have hx_eq : x = x' := add_cancel_left_eq hax_eq
  subst hx_eq
  have hd2_eq : ror32 (ror32 (d ^^^ (a + b + x)) 16 ^^^ a2) 8 =
                ror32 (ror32 (d ^^^ (a + b + x)) 16 ^^^ a2') 8 := by
    rw [ha1] at hd1; rw [ha2] at hd2
    exact hd1.trans hd2.symm
  have ha2_eq : a2 = a2' := by
    have := congrArg (fun t => rol32 t 8) hd2_eq
    simp only [rol_ror32] at this
    exact xor_cancel_left_eq this
  have hy_eq : y = y' := by
    have := ha1.trans (ha2_eq.trans ha2.symm)
    exact add_cancel_left_eq this
  exact ⟨rfl, hy_eq, ha2_eq⟩

/-- Full 16-word BLAKE3 state. -/
structure S16 where
  s0 : W
  s1 : W
  s2 : W
  s3 : W
  s4 : W
  s5 : W
  s6 : W
  s7 : W
  s8 : W
  s9 : W
  s10 : W
  s11 : W
  s12 : W
  s13 : W
  s14 : W
  s15 : W
  deriving DecidableEq

/-- Full BLAKE3 Round 0 forward map (Cols G0..G3, then Diags G4..G7). -/
def blake3R0 (v : S16) (m : S16) : S16 :=
  let (a0, b0, c0, d0) := blake3G v.s0 v.s4 v.s8  v.s12 m.s0 m.s1
  let (a1, b1, c1, d1) := blake3G v.s1 v.s5 v.s9  v.s13 m.s2 m.s3
  let (a2, b2, c2, d2) := blake3G v.s2 v.s6 v.s10 v.s14 m.s4 m.s5
  let (a3, b3, c3, d3) := blake3G v.s3 v.s7 v.s11 v.s15 m.s6 m.s7
  let (e0, f5, g10, h15) := blake3G a0 b1 c2 d3 m.s8  m.s9
  let (e1, f6, g11, h12) := blake3G a1 b2 c3 d0 m.s10 m.s11
  let (e2, f7, g8,  h13) := blake3G a2 b3 c0 d1 m.s12 m.s13
  let (e3, f4, g9,  h14) := blake3G a3 b0 c1 d2 m.s14 m.s15
  ⟨e0, e1, e2, e3, f4, f5, f6, f7, g8, g9, g10, g11, h12, h13, h14, h15⟩

/-- Exact closed-form Round-0 inverter: given `init v` and target post-Round-0 state `x`,
    recovers the UNIQUE 16-word message block `m` with `blake3R0 v m = x`. -/
def invertR0 (v x : S16) : S16 :=
  let b1_4 := rol32 x.s5 7 ^^^ x.s10; let c1_4 := x.s10 - x.s15; let d1_4 := rol32 x.s15 8 ^^^ x.s0
  let s5 := rol32 b1_4 12 ^^^ c1_4;   let s10 := c1_4 - d1_4
  let b1_5 := rol32 x.s6 7 ^^^ x.s11; let c1_5 := x.s11 - x.s12; let d1_5 := rol32 x.s12 8 ^^^ x.s1
  let s6 := rol32 b1_5 12 ^^^ c1_5;   let s11 := c1_5 - d1_5
  let b1_6 := rol32 x.s7 7 ^^^ x.s8;  let c1_6 := x.s8 - x.s13;  let d1_6 := rol32 x.s13 8 ^^^ x.s2
  let s7 := rol32 b1_6 12 ^^^ c1_6;   let s8 := c1_6 - d1_6
  let b1_7 := rol32 x.s4 7 ^^^ x.s9;  let c1_7 := x.s9 - x.s14;  let d1_7 := rol32 x.s14 8 ^^^ x.s3
  let s4 := rol32 b1_7 12 ^^^ c1_7;   let s9 := c1_7 - d1_7
  let (m0, m1, s0, s12) := recoverMsgFromBC v.s0 v.s4 v.s8  v.s12 s4 s8
  let (m2, m3, s1, s13) := recoverMsgFromBC v.s1 v.s5 v.s9  v.s13 s5 s9
  let (m4, m5, s2, s14) := recoverMsgFromBC v.s2 v.s6 v.s10 v.s14 s6 s10
  let (m6, m7, s3, s15) := recoverMsgFromBC v.s3 v.s7 v.s11 v.s15 s7 s11
  let (m8,  m9)  := recoverMsgFromIO s0 s5 s10 s15 x.s0 x.s5 x.s10 x.s15
  let (m10, m11) := recoverMsgFromIO s1 s6 s11 s12 x.s1 x.s6 x.s11 x.s12
  let (m12, m13) := recoverMsgFromIO s2 s7 s8  s13 x.s2 x.s7 x.s8  x.s13
  let (m14, m15) := recoverMsgFromIO s3 s4 s9  s14 x.s3 x.s4 x.s9  x.s14
  ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩

/-- Helper: extract `(b, c)` from `blake3G` output (message-independent). -/
private theorem blake3G_mid_bc (a b c d x y : W) :
    let (a2, b2, c2, d2) := blake3G a b c d x y
    let b1 := rol32 b2 7 ^^^ c2
    let c1 := c2 - d2
    let d1 := rol32 d2 8 ^^^ a2
    (rol32 b1 12 ^^^ c1 = b) ∧ (c1 - d1 = c) := by
  have h := blake3G_inv_left a b c d x y
  dsimp only [blake3GInv] at h
  cases hg : blake3G a b c d x y with
  | mk a2 r1 =>
    cases r1 with
    | mk b2 r2 =>
      cases r2 with
      | mk c2 d2 =>
        rw [hg] at h
        dsimp only at h ⊢
        injection h with _ hr1
        injection hr1 with hb hr2
        injection hr2 with hc _
        exact ⟨hb, hc⟩

/-- Helper: `recoverMsgFromIO` inverts `blake3G` on `(x, y)` in O(1) `whnf` work. -/
private theorem blake3G_recoverMsgFromIO_left (a b c d x y a' b' c' d' : W)
    (hg : blake3G a b c d x y = (a', b', c', d')) :
    recoverMsgFromIO a b c d a' b' c' d' = (x, y) := by
  dsimp only [blake3G] at hg
  generalize ha1 : a + b + x = a1 at hg
  generalize hd1 : ror32 (d ^^^ a1) 16 = d1 at hg
  generalize hc1 : c + d1 = c1 at hg
  generalize hb1 : ror32 (b ^^^ c1) 12 = b1 at hg
  generalize ha2 : a1 + b1 + y = a2 at hg
  generalize hd2 : ror32 (d1 ^^^ a2) 8 = d2 at hg
  generalize hc2 : c1 + d2 = c2 at hg
  generalize hb2 : ror32 (b1 ^^^ c2) 7 = b2 at hg
  injection hg with ha' hr1; injection hr1 with hb' hr2; injection hr2 with hc' hd'
  subst ha'; subst hb'; subst hc'; subst hd'
  dsimp only [recoverMsgFromIO]
  have hd1_r : rol32 d2 8 ^^^ a2 = d1 := by rw [← hd2, rol_ror32, xor_cancel_right]
  have hb1_r : rol32 b2 7 ^^^ c2 = b1 := by rw [← hb2, rol_ror32, xor_cancel_right]
  have ha1_r : rol32 d1 16 ^^^ d = a1 := by rw [← hd1, rol_ror32, BitVec.xor_comm d a1, xor_cancel_right]
  rw [hd1_r, ha1_r, hb1_r, ← ha2, ← ha1, add_add_sub_ab, add_add_sub_ab]

/-- Theorem 7a: Exact left-inverse law of `invertR0` — recovers ANY message `m` uniquely! -/
theorem blake3R0_invert_left (v m : S16) :
    invertR0 v (blake3R0 v m) = m := by
  cases v; cases m
  rename_i v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
  dsimp only [blake3R0, invertR0]
  have hbc0 := blake3G_recoverMsgFromBC_exact v0 v4 v8  v12 m0 m1
  have hbc1 := blake3G_recoverMsgFromBC_exact v1 v5 v9  v13 m2 m3
  have hbc2 := blake3G_recoverMsgFromBC_exact v2 v6 v10 v14 m4 m5
  have hbc3 := blake3G_recoverMsgFromBC_exact v3 v7 v11 v15 m6 m7
  rcases h0 : blake3G v0 v4 v8  v12 m0 m1 with ⟨a0, b0, c0, d0⟩
  rcases h1 : blake3G v1 v5 v9  v13 m2 m3 with ⟨a1, b1, c1, d1⟩
  rcases h2 : blake3G v2 v6 v10 v14 m4 m5 with ⟨a2, b2, c2, d2⟩
  rcases h3 : blake3G v3 v7 v11 v15 m6 m7 with ⟨a3, b3, c3, d3⟩
  rw [h0] at hbc0; rw [h1] at hbc1; rw [h2] at hbc2; rw [h3] at hbc3
  have hm4 := blake3G_mid_bc a0 b1 c2 d3 m8  m9
  have hm5 := blake3G_mid_bc a1 b2 c3 d0 m10 m11
  have hm6 := blake3G_mid_bc a2 b3 c0 d1 m12 m13
  have hm7 := blake3G_mid_bc a3 b0 c1 d2 m14 m15
  rcases h4 : blake3G a0 b1 c2 d3 m8  m9  with ⟨e0, f5, g10, h15⟩
  rcases h5 : blake3G a1 b2 c3 d0 m10 m11 with ⟨e1, f6, g11, h12⟩
  rcases h6 : blake3G a2 b3 c0 d1 m12 m13 with ⟨e2, f7, g8,  h13⟩
  rcases h7 : blake3G a3 b0 c1 d2 m14 m15 with ⟨e3, f4, g9,  h14⟩
  rw [h4] at hm4; rw [h5] at hm5; rw [h6] at hm6; rw [h7] at hm7
  dsimp only at hm4 hm5 hm6 hm7 hbc0 hbc1 hbc2 hbc3 ⊢
  rw [hm4.1, hm4.2, hm5.1, hm5.2, hm6.1, hm6.2, hm7.1, hm7.2,
      hbc0, hbc1, hbc2, hbc3,
      blake3G_recoverMsgFromIO_left _ _ _ _ _ _ _ _ _ _ h4,
      blake3G_recoverMsgFromIO_left _ _ _ _ _ _ _ _ _ _ h5,
      blake3G_recoverMsgFromIO_left _ _ _ _ _ _ _ _ _ _ h6,
      blake3G_recoverMsgFromIO_left _ _ _ _ _ _ _ _ _ _ h7]

/-- Theorem 7b: Exact right-inverse law of `invertR0` — EVERY post-Round-0 state `x`
    is hit by `invertR0 v x` for EVERY `v` (proving Round 0 is 100% free!). -/
theorem blake3R0_invert_right (v x : S16) :
    blake3R0 v (invertR0 v x) = x := by
  cases v; cases x
  rename_i v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  dsimp only [invertR0, blake3R0]
  have hbc : ∀ a b c d b2 c2 : W,
      let r := recoverMsgFromBC a b c d b2 c2
      blake3G a b c d r.1 r.2.1 = (r.2.2.1, b2, c2, r.2.2.2) := by
    intro a b c d b2 c2
    dsimp only [recoverMsgFromBC, blake3G]
    generalize hb1 : rol32 b2 7 ^^^ c2 = b1
    generalize hc1 : rol32 b1 12 ^^^ b = c1
    generalize hd1 : c1 - c = d1
    generalize ha1 : rol32 d1 16 ^^^ d = a1
    generalize hd2 : c2 - c1 = d2
    generalize ha2 : rol32 d2 8 ^^^ d1 = a2
    have ha1_f : a + b + (a1 - a - b) = a1 := add_sub_add_cancel32 a b a1
    have hd1_f : ror32 (d ^^^ a1) 16 = d1 := by rw [← ha1, xor_swap_cancel_right, ror_rol32]
    have hc1_f : c + d1 = c1 := by rw [← hd1, add_sub_cancel_swap32]
    have hb1_f : ror32 (b ^^^ c1) 12 = b1 := by rw [← hc1, xor_swap_cancel_right, ror_rol32]
    have ha2_f : a1 + b1 + (a2 - a1 - b1) = a2 := add_sub_add_cancel32 a1 b1 a2
    have hd2_f : ror32 (d1 ^^^ a2) 8 = d2 := by rw [← ha2, xor_swap_cancel_right, ror_rol32]
    have hc2_f : c1 + d2 = c2 := by rw [← hd2, add_sub_cancel_swap32]
    have hb2_f : ror32 (b1 ^^^ c2) 7 = b2 := by rw [← hb1, xor_cancel_right, ror_rol32]
    simp only [ha1_f, hd1_f, hc1_f, hb1_f, ha2_f, hd2_f, hc2_f, hb2_f]
  simp only [hbc]
  rw [blake3G_recoverMsgFromIO_right _ _ _ _ x0 x5 x10 x15 ⟨rfl, rfl⟩,
      blake3G_recoverMsgFromIO_right _ _ _ _ x1 x6 x11 x12 ⟨rfl, rfl⟩,
      blake3G_recoverMsgFromIO_right _ _ _ _ x2 x7 x8  x13 ⟨rfl, rfl⟩,
      blake3G_recoverMsgFromIO_right _ _ _ _ x3 x4 x9  x14 ⟨rfl, rfl⟩]

-- Axiom audits (must print ONLY standard Lean core axioms or empty list!)
#print axioms blake3G_inv_left
#print axioms blake3G_inv_right
#print axioms blake3G_recoverMsgFromBC_exact
#print axioms blake3G_recoverMsgFromBC_unique
#print axioms blake3G_exists_msg_iff
#print axioms blake3G_msg_unique_of_eq
#print axioms blake3G_cv1_shift_invariance
#print axioms blake3G_cv1_pair_invariance
#print axioms blake3G_prob1_mx_cancel
#print axioms blake3G_zero_msg_injective
#print axioms blake3G_only_mx_annihilation_iff
#print axioms blake3G_only_my_annihilation_iff
#print axioms blake3G_zero_in_single_out_a_dead
#print axioms blake3R0_invert_left
#print axioms blake3R0_invert_right

end Blake3R3Escape
