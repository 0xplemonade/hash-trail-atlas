/-!
Pure-kernel Lean 4.35 formalization of the BLAKE3 Quarter-Round `G` algebraic
vorticity, bijectivity, eraser-preimage, MSB dark-fringe, and carry-focusing laws.

Attribution:
  - BLAKE3 differential trail structures (`r3_gold_r2eq0_minr1` MSB dark-fringe routing)
    credit `@omergoldz` & Devon Jonte (`hash-trail-atlas`).
  - Comparative SHA-256 carry-soliton and neutral-shadow structures (`< 2^80` Double-Claw,
    `CH18-V5`, `r40-003`) credit Dariia Porechna (`@dariolina`, valid Yukon submission
    `ef0e26f8-c821-488c-9326-8eaf0b223028`).

All proofs check directly in the Lean 4.35 kernel and `zksecurity/leap` using only
standard kernel foundations (`propext`, `Classical.choice`, `Quot.sound`, or none).
-/

namespace Blake3G_VortexEraserProofs

-- ============================================================================
-- Section 0: Core Types, BLAKE3 Quarter-Round `G`, Inverse `G_inv`, and `G_xor`
-- ============================================================================

/-- 4-word 128-bit Quarter-Round state `(a, b, c, d)` over `BitVec 32`. -/
abbrev State4 := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

/-- Exact BLAKE3 Quarter-Round `G` with rotation schedule `(16, 12, 8, 7)`. -/
def G : State4 → BitVec 32 → BitVec 32 → State4
  | (a, b, c, d), mx, my =>
    let a1 := a + b + mx
    let d1 := (d ^^^ a1).rotateRight 16
    let c1 := c + d1
    let b1 := (b ^^^ c1).rotateRight 12
    let a2 := a1 + b1 + my
    let d2 := (d1 ^^^ a2).rotateRight 8
    let c2 := c1 + d2
    let b2 := (b1 ^^^ c2).rotateRight 7
    (a2, b2, c2, d2)

/-- Uncurried 6-word form `G_words a b c d mx my` of BLAKE3 Quarter-Round `G`. -/
def G_words (a b c d mx my : BitVec 32) : State4 :=
  G (a, b, c, d) mx my

/-- Explicit backward algebraic inverse `G_inv` of BLAKE3 Quarter-Round `G` for fixed `(mx, my)`. -/
def G_inv : State4 → BitVec 32 → BitVec 32 → State4
  | (a2, b2, c2, d2), mx, my =>
    let b1 := b2.rotateLeft 7 ^^^ c2
    let c1 := c2 - d2
    let d1 := d2.rotateLeft 8 ^^^ a2
    let a1 := a2 - my - b1
    let b  := b1.rotateLeft 12 ^^^ c1
    let c  := c1 - d1
    let d  := d1.rotateLeft 16 ^^^ a1
    let a  := a1 - mx - b
    (a, b, c, d)

/-- Zero-carry XOR-linearized Quarter-Round `G_xor` baseline. -/
def G_xor : State4 → BitVec 32 → BitVec 32 → State4
  | (a, b, c, d), mx, my =>
    let a1 := a ^^^ b ^^^ mx
    let d1 := (d ^^^ a1).rotateRight 16
    let c1 := c ^^^ d1
    let b1 := (b ^^^ c1).rotateRight 12
    let a2 := a1 ^^^ b1 ^^^ my
    let d2 := (d1 ^^^ a2).rotateRight 8
    let c2 := c1 ^^^ d2
    let b2 := (b1 ^^^ c2).rotateRight 7
    (a2, b2, c2, d2)

/-- Componentwise XOR difference of two 4-word Quarter-Round states. -/
def state4Xor : State4 → State4 → State4
  | (a1, b1, c1, d1), (a2, b2, c2, d2) =>
    (a1 ^^^ a2, b1 ^^^ b2, c1 ^^^ c2, d1 ^^^ d2)

/-- Recursive Hamming weight over the lowest `n` bits of `x : BitVec 32`. -/
def popcount32Aux (x : BitVec 32) : Nat → Nat
  | 0 => 0
  | n + 1 => popcount32Aux x n + (if x.getLsbD n then 1 else 0)

/-- Exact 32-bit Hamming weight of `x : BitVec 32`. -/
def popcount32 (x : BitVec 32) : Nat :=
  popcount32Aux x 32

/-- Total 128-bit Hamming weight of `state4Xor s1 s2`. -/
def state4DiffHw (s1 s2 : State4) : Nat :=
  let (da, db, dc, dd) := state4Xor s1 s2
  popcount32 da + popcount32 db + popcount32 dc + popcount32 dd

/-- Concrete Rotation-8 MSB-Alignment Vortex witness from `lensA_raw.json`. -/
def rot8WitnessS : State4 :=
  (0x45a7b2e4#32, 0x24c6b37b#32, 0x87fb0709#32, 0xcf845569#32)

/-- Concrete `mx` word for the Rotation-8 witness from `lensA_raw.json`. -/
def rot8WitnessMx : BitVec 32 := 0xce586b31#32

/-- Concrete `my` word for the Rotation-8 witness from `lensA_raw.json`. -/
def rot8WitnessMy : BitVec 32 := 0x59211b32#32

-- ============================================================================
-- Section 1: Pure-Kernel `BitVec 32` Group, Rotation, and Ripple-Carry Helpers
-- ============================================================================

private theorem bv_sub_eq {w : Nat} (x y : BitVec w) : x - y = x + (-y) :=
  BitVec.sub_eq_add_neg x y

private theorem bv_neg_add {w : Nat} (x y : BitVec w) : -(x + y) = (-x) + (-y) := by
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + (-x) = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : (-x) + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_add_sub_cancel {w : Nat} (x y : BitVec w) : x + y - y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_add_cancel {w : Nat} (x y : BitVec w) : x - y + y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_neg_add_self, BitVec.add_zero]

private theorem bv_eq_of_sub_eq_zero {w : Nat} {x y : BitVec w} (h : x - y = 0#w) : x = y := by
  have h1 : x = (x - y) + y := (bv_sub_add_cancel x y).symm
  rw [h1, h, BitVec.zero_add]

private theorem bv_add_left_cancel {w : Nat} {a x y : BitVec w} (h : a + x = a + y) : x = y := by
  have h1 : (a + x) - a = (a + y) - a := congrArg (· - a) h
  have h2 : a + x - a = x := by rw [BitVec.add_comm a x, bv_add_sub_cancel]
  have h3 : a + y - a = y := by rw [BitVec.add_comm a y, bv_add_sub_cancel]
  rw [h2, h3] at h1
  exact h1

private theorem bv_add_right_cancel {w : Nat} {x y a : BitVec w} (h : x + a = y + a) : x = y := by
  have h1 : (x + a) - a = (y + a) - a := congrArg (· - a) h
  rw [bv_add_sub_cancel, bv_add_sub_cancel] at h1
  exact h1

private theorem bv_neg_sub {w : Nat} (x y : BitVec w) : -(x - y) = y - x := by
  apply bv_add_right_cancel (a := x - y)
  rw [bv_neg_add_self]
  rw [bv_sub_eq y x, bv_sub_eq x y]
  have h1 : (y + -x) + (x + -y) = (x + -x) + (y + -y) := by ac_rfl
  rw [h1, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_eq_sub_of_add_eq {w : Nat} {a1L myL a1R myR : BitVec w}
    (h : a1L + myL = a1R + myR) : myR - myL = a1L - a1R := by
  apply bv_add_right_cancel (a := a1R + myL)
  have hL : (myR - myL) + (a1R + myL) = a1R + ((myR - myL) + myL) := by
    simp only [bv_sub_eq]; ac_rfl
  rw [hL, bv_sub_add_cancel, ← h]
  have hR : (a1L - a1R) + (a1R + myL) = ((a1L - a1R) + a1R) + myL := by
    rw [BitVec.add_assoc]
  rw [hR, bv_sub_add_cancel]

private theorem bv_xor_cancel_right {w : Nat} (x y : BitVec w) : (x ^^^ y) ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv_xor_cancel_left {w : Nat} (x y : BitVec w) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem bv_xor_eq_iff {w : Nat} (x y z : BitVec w) : (x ^^^ y = z) ↔ (x = z ^^^ y) := by
  constructor
  · intro h; rw [← h, bv_xor_cancel_right]
  · intro h; rw [h, bv_xor_cancel_right]

private theorem getLsbD_rotateRight_32 (x : BitVec 32) (r i : Nat) (hr : r < 32) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  have hmod : r % 32 = r := Nat.mod_eq_of_lt hr
  simp only [BitVec.getLsbD_rotateRight, hi, hmod, decide_true, Bool.true_and]
  split <;> exact congrArg x.getLsbD (by omega)

private theorem getLsbD_rotateLeft_32 (x : BitVec 32) (r i : Nat) (hr : r < 32) (hi : i < 32) :
    (x.rotateLeft r).getLsbD i = x.getLsbD ((i + 32 - r) % 32) := by
  have hmod : r % 32 = r := Nat.mod_eq_of_lt hr
  simp only [BitVec.getLsbD_rotateLeft, hi, hmod, decide_true, Bool.true_and]
  split <;> exact congrArg x.getLsbD (by omega)

private theorem rotateLeft_rotateRight_32 (x : BitVec 32) (r : Nat) (hr : r < 32) :
    (x.rotateRight r).rotateLeft r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotateLeft_32 _ r i hr hi,
      getLsbD_rotateRight_32 x r ((i + 32 - r) % 32) hr (Nat.mod_lt _ (by omega))]
  exact congrArg x.getLsbD (by omega)

private theorem rotateRight_rotateLeft_32 (x : BitVec 32) (r : Nat) (hr : r < 32) :
    (x.rotateLeft r).rotateRight r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotateRight_32 _ r i hr hi,
      getLsbD_rotateLeft_32 x r ((i + r) % 32) hr (Nat.mod_lt _ (by omega))]
  exact congrArg x.getLsbD (by omega)

private theorem rotateRight_xor_32 (a b : BitVec 32) (r : Nat) :
    (a ^^^ b).rotateRight r = a.rotateRight r ^^^ b.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> simp

private theorem rotateRight_inj_32 {x y : BitVec 32} {r : Nat} (hr : r < 32)
    (h : x.rotateRight r = y.rotateRight r) : x = y := by
  have h1 := congrArg (fun z => z.rotateLeft r) h
  rw [rotateLeft_rotateRight_32 x r hr, rotateLeft_rotateRight_32 y r hr] at h1
  exact h1

private theorem getLsbD_one_shiftLeft_32 (k i : Nat) (hi : i < 32) :
    (1#32 <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
  by_cases hik : i = k
  · subst hik; simp
  · by_cases hlt : i < k
    · simp [hlt, hik]
    · have h1 : ¬ i < k := hlt
      have h2 : i - k ≠ 0 := by omega
      simp [h1, h2, hik]

private theorem carry_one_shiftLeft_of_false (x : BitVec 32) (k : Nat) (hk : k < 32)
    (hx : x.getLsbD k = false) :
    ∀ i : Nat, i ≤ 32 → BitVec.carry i x (1#32 <<< k) false = false
  | 0, _ => by simp [BitVec.carry_zero]
  | i + 1, hi => by
    rw [BitVec.carry_succ, carry_one_shiftLeft_of_false x k hk hx i (by omega)]
    rw [getLsbD_one_shiftLeft_32 k i (by omega)]
    by_cases hik : i = k
    · subst hik; rw [hx]; simp only [decide_true]; rfl
    · simp only [hik, decide_false]; cases x.getLsbD i <;> rfl

private theorem xor_one_shiftLeft_of_false (x : BitVec 32) (k : Nat) (hk : k < 32)
    (hx : x.getLsbD k = false) :
    x ^^^ (1#32 <<< k) = x + (1#32 <<< k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_add, hi,
             carry_one_shiftLeft_of_false x k hk hx i (by omega), Bool.xor_false]

private theorem xor_one_shiftLeft_eq (x : BitVec 32) (k : Nat) (hk : k < 32) :
    x ^^^ (1#32 <<< k) = if x.getLsbD k then x - (1#32 <<< k) else x + (1#32 <<< k) := by
  cases hx : x.getLsbD k
  · simp [xor_one_shiftLeft_of_false x k hk hx]
  · simp only [ite_true]
    let y := x ^^^ (1#32 <<< k)
    have hy : y.getLsbD k = false := by
      simp [y, BitVec.getLsbD_xor, hx, getLsbD_one_shiftLeft_32 k k hk]
    have hadd : y ^^^ (1#32 <<< k) = y + (1#32 <<< k) :=
      xor_one_shiftLeft_of_false y k hk hy
    have hyx : y ^^^ (1#32 <<< k) = x := bv_xor_cancel_right x (1#32 <<< k)
    rw [hyx] at hadd
    have hsub : x - (1#32 <<< k) = y := by
      rw [hadd, bv_add_sub_cancel]
    exact hsub.symm

-- ============================================================================
-- Section 2: State Bijectivity (`G_inv_left`, `G_inv_right`) & Zero Solitons
-- ============================================================================

/-- **State Bijectivity (Left Inverse):** `G_inv (G s mx my) mx my = s` for all `(s, mx, my)`. -/
theorem G_inv_left (s : State4) (mx my : BitVec 32) :
    G_inv (G s mx my) mx my = s := by
  rcases s with ⟨a, b, c, d⟩
  let a1 := a + b + mx
  let d1 := (d ^^^ a1).rotateRight 16
  let c1 := c + d1
  let b1 := (b ^^^ c1).rotateRight 12
  let a2 := a1 + b1 + my
  let d2 := (d1 ^^^ a2).rotateRight 8
  let c2 := c1 + d2
  let b2 := (b1 ^^^ c2).rotateRight 7
  change G_inv (a2, b2, c2, d2) mx my = (a, b, c, d)
  dsimp only [G_inv]
  have e_b1 : b2.rotateLeft 7 ^^^ c2 = b1 := by
    dsimp only [b2]; rw [rotateLeft_rotateRight_32 _ 7 (by omega), bv_xor_cancel_right]
  have e_c1 : c2 - d2 = c1 := by
    dsimp only [c2]; exact bv_add_sub_cancel c1 d2
  have e_d1 : d2.rotateLeft 8 ^^^ a2 = d1 := by
    dsimp only [d2]; rw [rotateLeft_rotateRight_32 _ 8 (by omega), bv_xor_cancel_right]
  rw [e_b1, e_c1, e_d1]
  have e_a1 : a2 - my - b1 = a1 := by
    dsimp only [a2]; rw [bv_add_sub_cancel, bv_add_sub_cancel]
  have e_b : b1.rotateLeft 12 ^^^ c1 = b := by
    dsimp only [b1]; rw [rotateLeft_rotateRight_32 _ 12 (by omega), bv_xor_cancel_right]
  have e_c : c1 - d1 = c := by
    dsimp only [c1]; exact bv_add_sub_cancel c d1
  rw [e_a1, e_b, e_c]
  have e_d : d1.rotateLeft 16 ^^^ a1 = d := by
    dsimp only [d1]; rw [rotateLeft_rotateRight_32 _ 16 (by omega), bv_xor_cancel_right]
  have e_a : a1 - mx - b = a := by
    dsimp only [a1]; rw [bv_add_sub_cancel, bv_add_sub_cancel]
  rw [e_d, e_a]

/-- **State Bijectivity (Right Inverse):** `G (G_inv s mx my) mx my = s` for all `(s, mx, my)`. -/
theorem G_inv_right (s : State4) (mx my : BitVec 32) :
    G (G_inv s mx my) mx my = s := by
  rcases s with ⟨a2, b2, c2, d2⟩
  dsimp only [G, G_inv]
  have ha1 : (a2 - my - (b2.rotateLeft 7 ^^^ c2) - mx -
        ((b2.rotateLeft 7 ^^^ c2).rotateLeft 12 ^^^ (c2 - d2))) +
      ((b2.rotateLeft 7 ^^^ c2).rotateLeft 12 ^^^ (c2 - d2)) + mx =
      a2 - my - (b2.rotateLeft 7 ^^^ c2) := by
    rw [bv_sub_add_cancel, bv_sub_add_cancel]
  rw [ha1]
  have hd1 : (((d2.rotateLeft 8 ^^^ a2).rotateLeft 16 ^^^
        (a2 - my - (b2.rotateLeft 7 ^^^ c2))) ^^^
        (a2 - my - (b2.rotateLeft 7 ^^^ c2))).rotateRight 16 =
      d2.rotateLeft 8 ^^^ a2 := by
    rw [bv_xor_cancel_right, rotateRight_rotateLeft_32 _ 16 (by omega)]
  rw [hd1]
  rw [bv_sub_add_cancel (c2 - d2) (d2.rotateLeft 8 ^^^ a2)]
  have hb1 : (((b2.rotateLeft 7 ^^^ c2).rotateLeft 12 ^^^ (c2 - d2)) ^^^ (c2 - d2)).rotateRight 12 =
      b2.rotateLeft 7 ^^^ c2 := by
    rw [bv_xor_cancel_right, rotateRight_rotateLeft_32 _ 12 (by omega)]
  rw [hb1]
  rw [bv_sub_add_cancel (a2 - my) (b2.rotateLeft 7 ^^^ c2), bv_sub_add_cancel a2 my]
  rw [bv_xor_cancel_right (d2.rotateLeft 8) a2, rotateRight_rotateLeft_32 d2 8 (by omega)]
  rw [bv_sub_add_cancel c2 d2]
  rw [bv_xor_cancel_right (b2.rotateLeft 7) c2, rotateRight_rotateLeft_32 b2 7 (by omega)]

/-- **Exact State Bijectivity (`G(·, mx, my)` Bijection on `State4`):**
    For every fixed `(mx, my)` and target `s' : State4`, there exists a unique preimage `s`. -/
theorem G_state_bijective (mx my : BitVec 32) (s' : State4) :
    (∃ s : State4, G s mx my = s') ∧
    (∀ sL sR : State4, G sL mx my = G sR mx my → sL = sR) := by
  refine ⟨⟨G_inv s' mx my, G_inv_right s' mx my⟩, fun sL sR h => ?_⟩
  have h1 := congrArg (fun z => G_inv z mx my) h
  rw [G_inv_left, G_inv_left] at h1
  exact h1

/-- **Exact State Bijectivity Corollary (`Δm = 0` Soliton Impossibility):**
    For fixed `(mx, my)`, `G · mx my` is injective on `State4`; no distinct state pair
    `(sL ≠ sR)` can collide under identical message words `(mx, my)`. -/
theorem G_no_state_only_soliton (sL sR : State4) (mx my : BitVec 32)
    (h : G sL mx my = G sR mx my) : sL = sR :=
  (G_state_bijective mx my (G sR mx my)).2 sL sR h

-- ============================================================================
-- Section 3: Message Injectivity at `Δs = 0` (`G_msg_injective`)
-- ============================================================================

/-- **Message Injectivity at `Δs = 0`:**
    From identical input states `s`, `G s mx1 my1 = G s mx2 my2 → mx1 = mx2 ∧ my1 = my2`. -/
theorem G_msg_injective (s : State4) (mx1 my1 mx2 my2 : BitVec 32)
    (h : G s mx1 my1 = G s mx2 my2) : mx1 = mx2 ∧ my1 = my2 := by
  rcases s with ⟨a, b, c, d⟩
  dsimp only [G] at h
  injection h with ha2 hrest
  injection hrest with _ hrest2
  injection hrest2 with _ hd2
  have hd1 : (d ^^^ (a + b + mx1)).rotateRight 16 = (d ^^^ (a + b + mx2)).rotateRight 16 := by
    have hrot := congrArg (fun z => z.rotateLeft 8) hd2
    rw [rotateLeft_rotateRight_32 _ 8 (by omega), rotateLeft_rotateRight_32 _ 8 (by omega), ha2] at hrot
    have hxor := congrArg (fun z => z ^^^ (a + b + mx2 + (b ^^^ (c + (d ^^^ (a + b + mx2)).rotateRight 16)).rotateRight 12 + my2)) hrot
    rw [bv_xor_cancel_right, bv_xor_cancel_right] at hxor
    exact hxor
  have hda1 : d ^^^ (a + b + mx1) = d ^^^ (a + b + mx2) :=
    rotateRight_inj_32 (by omega) hd1
  have ha1 : a + b + mx1 = a + b + mx2 := by
    have hx := congrArg (fun z => d ^^^ z) hda1
    rw [bv_xor_cancel_left, bv_xor_cancel_left] at hx
    exact hx
  have hmx : mx1 = mx2 := bv_add_left_cancel ha1
  have hmy : my1 = my2 := by
    rw [ha1] at ha2
    exact bv_add_left_cancel ha2
  exact ⟨hmx, hmy⟩

-- ============================================================================
-- Section 4: Exact Eraser Preimage Necessary & Sufficient Law (`G_eraser_iff`)
-- ============================================================================

/-- **Exact Eraser Preimage Necessary & Sufficient Law:**
    `G (aL, bL, cL, dL) mxL myL = G (aR, bR, cR, dR) mxR myR` holds if and only if
    `bL = bR`, `cL = cR`, `a1L ^^^ a1R = dL ^^^ dR`, and `myR - myL = -(a1R - a1L)`,
    where `a1 = a + b + mx`. -/
theorem G_eraser_iff (aL bL cL dL aR bR cR dR mxL myL mxR myR : BitVec 32) :
    G (aL, bL, cL, dL) mxL myL = G (aR, bR, cR, dR) mxR myR ↔
      bL = bR ∧
      cL = cR ∧
      ((aL + bL + mxL) ^^^ (aR + bR + mxR) = dL ^^^ dR) ∧
      (myR - myL = -((aR + bR + mxR) - (aL + bL + mxL))) := by
  let a1L := aL + bL + mxL
  let a1R := aR + bR + mxR
  let d1L := (dL ^^^ a1L).rotateRight 16
  let d1R := (dR ^^^ a1R).rotateRight 16
  let c1L := cL + d1L
  let c1R := cR + d1R
  let b1L := (bL ^^^ c1L).rotateRight 12
  let b1R := (bR ^^^ c1R).rotateRight 12
  let a2L := a1L + b1L + myL
  let a2R := a1R + b1R + myR
  let d2L := (d1L ^^^ a2L).rotateRight 8
  let d2R := (d1R ^^^ a2R).rotateRight 8
  let c2L := c1L + d2L
  let c2R := c1R + d2R
  let b2L := (b1L ^^^ c2L).rotateRight 7
  let b2R := (b1R ^^^ c2R).rotateRight 7
  change (a2L, b2L, c2L, d2L) = (a2R, b2R, c2R, d2R) ↔
    bL = bR ∧ cL = cR ∧ (a1L ^^^ a1R = dL ^^^ dR) ∧ (myR - myL = -(a1R - a1L))
  constructor
  · intro h
    injection h with ha2 hrest
    injection hrest with hb2 hrest2
    injection hrest2 with hc2 hd2
    have hb1 : b1L = b1R := by
      have h1 := congrArg (fun z => z.rotateLeft 7 ^^^ c2R) hb2
      dsimp only [b2L, b2R] at h1
      rw [rotateLeft_rotateRight_32 _ 7 (by omega),
          rotateLeft_rotateRight_32 _ 7 (by omega),
          hc2, bv_xor_cancel_right, bv_xor_cancel_right] at h1
      exact h1
    have hc1 : c1L = c1R := by
      dsimp only [c2L, c2R] at hc2
      rw [hd2] at hc2
      exact bv_add_right_cancel hc2
    have hd1 : d1L = d1R := by
      have h1 := congrArg (fun z => z.rotateLeft 8 ^^^ a2R) hd2
      dsimp only [d2L, d2R] at h1
      rw [rotateLeft_rotateRight_32 _ 8 (by omega),
          rotateLeft_rotateRight_32 _ 8 (by omega),
          ha2, bv_xor_cancel_right, bv_xor_cancel_right] at h1
      exact h1
    have hb : bL = bR := by
      have h1 := congrArg (fun z => z.rotateLeft 12 ^^^ c1R) hb1
      dsimp only [b1L, b1R] at h1
      rw [rotateLeft_rotateRight_32 _ 12 (by omega),
          rotateLeft_rotateRight_32 _ 12 (by omega),
          hc1, bv_xor_cancel_right, bv_xor_cancel_right] at h1
      exact h1
    have hc : cL = cR := by
      dsimp only [c1L, c1R] at hc1
      rw [hd1] at hc1
      exact bv_add_right_cancel hc1
    have hda : dL ^^^ a1L = dR ^^^ a1R :=
      rotateRight_inj_32 (by omega) hd1
    have ha1_xor : a1L ^^^ a1R = dL ^^^ dR := by
      have h1 := congrArg (fun z => dL ^^^ z ^^^ a1R) hda
      have hL : dL ^^^ (dL ^^^ a1L) ^^^ a1R = a1L ^^^ a1R := by
        rw [bv_xor_cancel_left]
      have hR : dL ^^^ (dR ^^^ a1R) ^^^ a1R = dL ^^^ dR := by
        rw [BitVec.xor_assoc dL (dR ^^^ a1R) a1R, bv_xor_cancel_right]
      rw [hL, hR] at h1
      exact h1
    have hmy : myR - myL = -(a1R - a1L) := by
      dsimp only [a2L, a2R] at ha2
      rw [hb1] at ha2
      have hsum : a1L + myL = a1R + myR := by
        have h1 : (a1L + myL) + b1R = (a1R + myR) + b1R := by
          have eL : a1L + b1R + myL = (a1L + myL) + b1R := by ac_rfl
          have eR : a1R + b1R + myR = (a1R + myR) + b1R := by ac_rfl
          rw [← eL, ← eR]
          exact ha2
        exact bv_add_right_cancel h1
      rw [bv_neg_sub]
      exact bv_sub_eq_sub_of_add_eq hsum
    exact ⟨hb, hc, ha1_xor, hmy⟩
  · rintro ⟨hb, hc, ha1_xor, hmy⟩
    have hda : dL ^^^ a1L = dR ^^^ a1R := by
      have h1 := congrArg (fun z => dR ^^^ z ^^^ a1L) ha1_xor.symm
      have hL : dR ^^^ (dL ^^^ dR) ^^^ a1L = dL ^^^ a1L := by
        have e : dR ^^^ (dL ^^^ dR) = dL := by
          rw [BitVec.xor_comm dL dR, bv_xor_cancel_left]
        rw [e]
      have hR : dR ^^^ (a1L ^^^ a1R) ^^^ a1L = dR ^^^ a1R := by
        have e : (a1L ^^^ a1R) ^^^ a1L = a1R := by
          rw [BitVec.xor_comm a1L a1R, bv_xor_cancel_right]
        rw [BitVec.xor_assoc, e]
      rw [hL, hR] at h1
      exact h1
    have hd1 : d1L = d1R := by dsimp only [d1L, d1R]; rw [hda]
    have hc1 : c1L = c1R := by dsimp only [c1L, c1R]; rw [hc, hd1]
    have hb1 : b1L = b1R := by dsimp only [b1L, b1R]; rw [hb, hc1]
    have hsum : a1L + myL = a1R + myR := by
      rw [bv_neg_sub] at hmy
      have h1 : myR = (a1L - a1R) + myL := by
        rw [← hmy, bv_sub_add_cancel]
      rw [h1]
      rw [bv_sub_eq a1L a1R]
      have hre : a1R + (a1L + -a1R + myL) = (a1L + myL) + (a1R + -a1R) := by ac_rfl
      rw [hre, bv_add_neg_self, BitVec.add_zero]
    have ha2 : a2L = a2R := by
      dsimp only [a2L, a2R]
      rw [hb1]
      have eL : a1L + b1R + myL = (a1L + myL) + b1R := by ac_rfl
      have eR : a1R + b1R + myR = (a1R + myR) + b1R := by ac_rfl
      rw [eL, eR, hsum]
    have hd2 : d2L = d2R := by dsimp only [d2L, d2R]; rw [hd1, ha2]
    have hc2 : c2L = c2R := by dsimp only [c2L, c2R]; rw [hc1, hd2]
    have hb2 : b2L = b2R := by dsimp only [b2L, b2R]; rw [hb1, hc2]
    rw [ha2, hb2, hc2, hd2]

/-- **Eraser Preimage Corollary (`Δb = Δc = 0`):**
    Any Quarter-Round zero-difference erasure forces `bL = bR ∧ cL = cR`. -/
theorem G_eraser_forces_bc_eq (aL bL cL dL aR bR cR dR mxL myL mxR myR : BitVec 32)
    (h : G (aL, bL, cL, dL) mxL myL = G (aR, bR, cR, dR) mxR myR) :
    bL = bR ∧ cL = cR := by
  have hiff := (G_eraser_iff aL bL cL dL aR bR cR dR mxL myL mxR myR).mp h
  exact ⟨hiff.1, hiff.2.1⟩

-- ============================================================================
-- Section 5: Exact `b31` `2-QR` Dark-Fringe `p = 1` Theorem (`xdp = 0`)
-- ============================================================================

/-- **Unconditional MSB Addition-XOR Identity:**
    `x + 0x80000000#32 = x ^^^ 0x80000000#32` for every `x : BitVec 32`. -/
theorem add_msb_eq_xor (x : BitVec 32) :
    x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  have hshift : (1#32 <<< 31) = 0x80000000#32 := rfl
  have h := xor_one_shiftLeft_eq x 31 (by omega)
  rw [hshift] at h
  cases hx : x.getLsbD 31
  · rw [hx] at h; simp at h; exact h.symm
  · rw [hx] at h; simp at h
    have hneg : (-0x80000000#32 : BitVec 32) = 0x80000000#32 := rfl
    rw [bv_sub_eq, hneg] at h
    exact h.symm

/-- **Unconditional Zero-Carry MSB Right-Operand Identity:**
    `c + (d ^^^ 0x80000000#32) = (c + d) ^^^ 0x80000000#32` for all `c, d : BitVec 32`. -/
theorem add_xor_msb_right (c d : BitVec 32) :
    c + (d ^^^ 0x80000000#32) = (c + d) ^^^ 0x80000000#32 := by
  rw [← add_msb_eq_xor d, ← add_msb_eq_xor (c + d), BitVec.add_assoc]

private theorem add_xor_msb_left (c d : BitVec 32) :
    (c ^^^ 0x80000000#32) + d = (c + d) ^^^ 0x80000000#32 := by
  rw [BitVec.add_comm, add_xor_msb_right, BitVec.add_comm]

/-- **Exact `b31` 2-QR `col → diag` Dark-Fringe `p = 1` Theorem:**
    (1) Column QR transition `(0, 0, 2^31, 2^15)` with `Δmy = 2^31` exits with exact
        difference `(2^31, 0, 0, 0)` for ALL `(a, b, c, d, mx, my)`.
    (2) Diagonal QR transition `(2^31, 0, 0, 0)` with `Δmx2 = 2^31` exits with exact
        zero difference `(0, 0, 0, 0)` for ALL `(b2, c2, d2, mx2, my2)`. -/
theorem b31_2qr_col_diag_dark_fringe
    (a b c d mx my b2 c2 d2 mx2 my2 : BitVec 32) :
    let outL1 := G (a, b, c, d) mx my
    let outR1 := G (a, b, c ^^^ 0x80000000#32, d ^^^ 0x00008000#32) mx (my ^^^ 0x80000000#32)
    state4Xor outL1 outR1 = (0x80000000#32, 0#32, 0#32, 0#32) ∧
    G (outR1.1, b2, c2, d2) (mx2 ^^^ 0x80000000#32) my2 =
      G (outL1.1, b2, c2, d2) mx2 my2 := by
  dsimp only [G, state4Xor]
  have hd1 : ((d ^^^ 0x00008000#32) ^^^ (a + b + mx)).rotateRight 16 =
      (d ^^^ (a + b + mx)).rotateRight 16 ^^^ 0x80000000#32 := by
    have hx : (d ^^^ 0x00008000#32) ^^^ (a + b + mx) = (d ^^^ (a + b + mx)) ^^^ 0x00008000#32 := by
      ac_rfl
    rw [hx, rotateRight_xor_32]
    rfl
  rw [hd1]
  have hc1 : (c ^^^ 0x80000000#32) + ((d ^^^ (a + b + mx)).rotateRight 16 ^^^ 0x80000000#32) =
      c + (d ^^^ (a + b + mx)).rotateRight 16 := by
    rw [add_xor_msb_left, add_xor_msb_right, bv_xor_cancel_right]
  rw [hc1]
  have ha2 : a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight 16)).rotateRight 12 +
      (my ^^^ 0x80000000#32) =
      (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight 16)).rotateRight 12 + my) ^^^
        0x80000000#32 := by
    rw [add_xor_msb_right]
  rw [ha2]
  have hd2 : (((d ^^^ (a + b + mx)).rotateRight 16 ^^^ 0x80000000#32) ^^^
      ((a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight 16)).rotateRight 12 + my) ^^^
        0x80000000#32)).rotateRight 8 =
      ((d ^^^ (a + b + mx)).rotateRight 16 ^^^
        (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight 16)).rotateRight 12 + my)).rotateRight 8 := by
    have hx : ((d ^^^ (a + b + mx)).rotateRight 16 ^^^ 0x80000000#32) ^^^
        ((a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight 16)).rotateRight 12 + my) ^^^
          0x80000000#32) =
        ((d ^^^ (a + b + mx)).rotateRight 16 ^^^
          (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight 16)).rotateRight 12 + my)) ^^^
          (0x80000000#32 ^^^ 0x80000000#32) := by ac_rfl
    rw [hx, BitVec.xor_self, BitVec.xor_zero]
  rw [hd2]
  constructor
  · rw [bv_xor_cancel_left, BitVec.xor_self, BitVec.xor_self, BitVec.xor_self]
  · have hdiag : ((a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight 16)).rotateRight 12 + my) ^^^
        0x80000000#32) + b2 + (mx2 ^^^ 0x80000000#32) =
        (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight 16)).rotateRight 12 + my) + b2 + mx2 := by
      rw [add_xor_msb_left, add_xor_msb_left, add_xor_msb_right, bv_xor_cancel_right]
    rw [hdiag]

-- ============================================================================
-- Section 6: Exact `b30` 2-Bit→0 Modular Carry Dark-Fringe Law (`p = 1/2` vs `0%`)
-- ============================================================================

private theorem xor_40000000_eq (x : BitVec 32) :
    x ^^^ 0x40000000#32 =
      if x.getLsbD 30 then x - 0x40000000#32 else x + 0x40000000#32 := by
  have h := xor_one_shiftLeft_eq x 30 (by omega)
  have hs : (1#32 <<< 30) = 0x40000000#32 := rfl
  rw [hs] at h
  exact h

private theorem xor_c0000000_eq (x : BitVec 32) :
    x ^^^ 0xc0000000#32 =
      if x.getLsbD 30 then x + 0x40000000#32 else x - 0x40000000#32 := by
  have hsplit : (0xc0000000#32 : BitVec 32) = 0x40000000#32 ^^^ 0x80000000#32 := rfl
  rw [hsplit, ← BitVec.xor_assoc, ← add_msb_eq_xor (x ^^^ 0x40000000#32), xor_40000000_eq x]
  cases x.getLsbD 30
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc, bv_sub_eq]
    rfl
  · simp only [↓reduceIte, bv_sub_eq, BitVec.add_assoc]
    rfl

/-- **Exact `b30` Step-1 Modular Carry Dark-Fringe Biconditional (`p = 1/2`):**
    `(a ^^^ 0xc0000000#32) + b + (mx ^^^ 0x40000000#32) = a + b + mx` holds
    if and only if `a.getLsbD 30 = mx.getLsbD 30`. -/
theorem b30_step1_carry_dark_fringe_iff (a b mx : BitVec 32) :
    (a ^^^ 0xc0000000#32) + b + (mx ^^^ 0x40000000#32) = a + b + mx ↔
      a.getLsbD 30 = mx.getLsbD 30 := by
  rw [xor_c0000000_eq a, xor_40000000_eq mx]
  cases ha : a.getLsbD 30 <;> cases hm : mx.getLsbD 30 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · constructor
    · intro _; trivial
    · intro _
      rw [bv_sub_eq a 0x40000000#32]
      have hre : a + -0x40000000#32 + b + (mx + 0x40000000#32) =
          (a + b + mx) + (-0x40000000#32 + 0x40000000#32) := by ac_rfl
      rw [hre, bv_neg_add_self, BitVec.add_zero]
  · constructor
    · intro h
      rw [bv_sub_eq a 0x40000000#32, bv_sub_eq mx 0x40000000#32] at h
      have hre : a + -0x40000000#32 + b + (mx + -0x40000000#32) =
          (a + b + mx) + (-0x40000000#32 + -0x40000000#32) := by ac_rfl
      rw [hre] at h
      have hzero : (a + b + mx) + (-0x40000000#32 + -0x40000000#32) = (a + b + mx) + 0#32 := by
        rw [BitVec.add_zero]; exact h
      have hbad : (-0x40000000#32 + -0x40000000#32 : BitVec 32) = 0#32 :=
        bv_add_left_cancel hzero
      have hval : (-0x40000000#32 + -0x40000000#32 : BitVec 32) = 0x80000000#32 := rfl
      rw [hval] at hbad
      cases hbad
    · intro h; cases h
  · constructor
    · intro h
      have hre : a + 0x40000000#32 + b + (mx + 0x40000000#32) =
          (a + b + mx) + (0x40000000#32 + 0x40000000#32) := by ac_rfl
      rw [hre] at h
      have hzero : (a + b + mx) + (0x40000000#32 + 0x40000000#32) = (a + b + mx) + 0#32 := by
        rw [BitVec.add_zero]; exact h
      have hbad : (0x40000000#32 + 0x40000000#32 : BitVec 32) = 0#32 :=
        bv_add_left_cancel hzero
      have hval : (0x40000000#32 + 0x40000000#32 : BitVec 32) = 0x80000000#32 := rfl
      rw [hval] at hbad
      cases hbad
    · intro h; cases h
  · constructor
    · intro _; trivial
    · intro _
      rw [bv_sub_eq mx 0x40000000#32]
      have hre : a + 0x40000000#32 + b + (mx + -0x40000000#32) =
          (a + b + mx) + (0x40000000#32 + -0x40000000#32) := by ac_rfl
      rw [hre, bv_add_neg_self, BitVec.add_zero]

/-- **Exact `b30` Full Quarter-Round `G` Dark-Fringe Biconditional (`p = 1/2`):**
    `G (a ^^^ 0xc0000000#32, b, c, d) (mx ^^^ 0x40000000#32) my = G (a, b, c, d) mx my`
    holds if and only if `a.getLsbD 30 = mx.getLsbD 30`. -/
theorem b30_full_G_dark_fringe_iff (a b c d mx my : BitVec 32) :
    G (a ^^^ 0xc0000000#32, b, c, d) (mx ^^^ 0x40000000#32) my = G (a, b, c, d) mx my ↔
      a.getLsbD 30 = mx.getLsbD 30 := by
  rw [G_eraser_iff]
  rw [BitVec.xor_self (x := d), BitVec.sub_self]
  constructor
  · rintro ⟨_, _, hxor, _⟩
    have ha1 : (a ^^^ 0xc0000000#32) + b + (mx ^^^ 0x40000000#32) = a + b + mx := by
      have h1 := (bv_xor_eq_iff _ _ 0#32).mp hxor
      rw [BitVec.zero_xor] at h1
      exact h1
    exact (b30_step1_carry_dark_fringe_iff a b mx).mp ha1
  · intro hbit
    have ha1 := (b30_step1_carry_dark_fringe_iff a b mx).mpr hbit
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [ha1, BitVec.xor_self]
    · rw [ha1, BitVec.sub_self, BitVec.neg_zero]

/-- **Zero-Carry `G_xor` Non-Erasure Theorem (`0%` Dark Fringe in XOR-BLAKE3):**
    In XOR-linearized BLAKE3, `(d_a, d_mx) = (0xc0000000#32, 0x40000000#32)` NEVER erases,
    neither at Step 1 (`a ^^^ mx`) nor across full `G_xor`. -/
theorem b30_xor_never_erases (a b c d mx my : BitVec 32) :
    ((a ^^^ 0xc0000000#32) ^^^ (mx ^^^ 0x40000000#32) ≠ a ^^^ mx) ∧
    (G_xor (a ^^^ 0xc0000000#32, b, c, d) (mx ^^^ 0x40000000#32) my ≠
      G_xor (a, b, c, d) mx my) := by
  constructor
  · intro h
    have hre : (a ^^^ 0xc0000000#32) ^^^ (mx ^^^ 0x40000000#32) =
        (a ^^^ mx) ^^^ (0xc0000000#32 ^^^ 0x40000000#32) := by ac_rfl
    rw [hre] at h
    have h1 := congrArg (fun z => (a ^^^ mx) ^^^ z) h
    rw [bv_xor_cancel_left, BitVec.xor_self] at h1
    cases h1
  · intro h
    dsimp only [G_xor] at h
    injection h with ha2 hrest
    injection hrest with _ hrest2
    injection hrest2 with _ hd2
    have hd1 : ((d ^^^ ((a ^^^ 0xc0000000#32) ^^^ b ^^^ (mx ^^^ 0x40000000#32))).rotateRight 16) =
        ((d ^^^ (a ^^^ b ^^^ mx)).rotateRight 16) := by
      have hrot := congrArg (fun z => z.rotateLeft 8 ^^^
        (a ^^^ b ^^^ mx ^^^ (b ^^^ (c ^^^ (d ^^^ (a ^^^ b ^^^ mx)).rotateRight 16)).rotateRight 12 ^^^ my)) hd2
      rw [rotateLeft_rotateRight_32 _ 8 (by omega),
          rotateLeft_rotateRight_32 _ 8 (by omega),
          ha2, bv_xor_cancel_right, bv_xor_cancel_right] at hrot
      exact hrot
    have hda := rotateRight_inj_32 (by omega) hd1
    have ha1 := congrArg (fun z => d ^^^ z) hda
    rw [bv_xor_cancel_left, bv_xor_cancel_left] at ha1
    have hre : (a ^^^ 0xc0000000#32) ^^^ b ^^^ (mx ^^^ 0x40000000#32) =
        (a ^^^ b ^^^ mx) ^^^ (0xc0000000#32 ^^^ 0x40000000#32) := by ac_rfl
    rw [hre] at ha1
    have hbad := congrArg (fun z => (a ^^^ b ^^^ mx) ^^^ z) ha1
    rw [bv_xor_cancel_left, BitVec.xor_self] at hbad
    cases hbad

-- ============================================================================
-- Section 7: Rotation-8 MSB-Alignment Vortex (`dmy = 0x00000180#32`)
-- ============================================================================

private theorem xor_80_eq (x : BitVec 32) :
    x ^^^ 0x00000080#32 =
      if x.getLsbD 7 then x - 0x00000080#32 else x + 0x00000080#32 := by
  have h := xor_one_shiftLeft_eq x 7 (by omega)
  have hs : (1#32 <<< 7) = 0x00000080#32 := rfl
  rw [hs] at h
  exact h

private theorem xor_100_eq (x : BitVec 32) :
    x ^^^ 0x00000100#32 =
      if x.getLsbD 8 then x - 0x00000100#32 else x + 0x00000100#32 := by
  have h := xor_one_shiftLeft_eq x 8 (by omega)
  have hs : (1#32 <<< 8) = 0x00000100#32 := rfl
  rw [hs] at h
  exact h

private theorem xor_180_eq (my : BitVec 32) :
    my ^^^ 0x00000180#32 =
      match my.getLsbD 7, my.getLsbD 8 with
      | false, false => my + 0x00000180#32
      | false, true  => my - 0x00000080#32
      | true,  false => my + 0x00000080#32
      | true,  true  => my - 0x00000180#32 := by
  have hsplit : (0x00000180#32 : BitVec 32) = 0x00000080#32 ^^^ 0x00000100#32 := rfl
  rw [hsplit, ← BitVec.xor_assoc, xor_100_eq (my ^^^ 0x00000080#32)]
  have hb8 : (my ^^^ 0x00000080#32).getLsbD 8 = my.getLsbD 8 := by
    simp
  rw [hb8, xor_80_eq my]
  cases my.getLsbD 7 <;> cases my.getLsbD 8 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bv_sub_eq, BitVec.add_assoc] <;> rfl

/-- **Exact Step-5 Carry-Focusing Collapse Law (`0x00000180#32 → 0x00000080#32`):**
    Flipping `my` by `0x00000180#32` (`b7 + b8`) collapses `(u + my) ^^^ (u + (my ^^^ 0x00000180#32))`
    to `0x00000080#32` (`2^7`) if and only if `(my.getLsbD 8 != my.getLsbD 7) = true`
    and `(u + my).getLsbD 7 = my.getLsbD 8` (exact probability `1/2 × 1/2 = 1/4`). -/
theorem rot8_step5_collapse_iff (u my : BitVec 32) :
    (u + my) ^^^ (u + (my ^^^ 0x00000180#32)) = 0x00000080#32 ↔
      (my.getLsbD 8 != my.getLsbD 7) = true ∧ (u + my).getLsbD 7 = my.getLsbD 8 := by
  have heq : ((u + my) ^^^ (u + (my ^^^ 0x00000180#32)) = 0x00000080#32) ↔
      (u + (my ^^^ 0x00000180#32) = (u + my) ^^^ 0x00000080#32) := by
    constructor
    · intro h
      have h1 := congrArg (fun z => (u + my) ^^^ z) h
      rw [bv_xor_cancel_left] at h1
      exact h1
    · intro h
      rw [h, bv_xor_cancel_left]
  rw [heq, xor_180_eq my, xor_80_eq (u + my)]
  cases hm7 : my.getLsbD 7 <;> cases hm8 : my.getLsbD 8 <;> cases hs7 : (u + my).getLsbD 7 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bne]
  · constructor
    · intro h
      rw [← BitVec.add_assoc u my 0x00000180#32] at h
      have hbad := bv_add_left_cancel h
      cases hbad
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h
      rw [← BitVec.add_assoc u my 0x00000180#32, bv_sub_eq (u + my) 0x00000080#32] at h
      have hbad := bv_add_left_cancel h
      cases hbad
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h
      rw [bv_sub_eq my 0x00000080#32, ← BitVec.add_assoc u my (-0x00000080#32)] at h
      have hbad := bv_add_left_cancel h
      cases hbad
    · rintro ⟨_, h⟩; cases h
  · constructor
    · intro _; simp
    · intro _
      rw [bv_sub_eq my 0x00000080#32, bv_sub_eq (u + my) 0x00000080#32, BitVec.add_assoc]
  · constructor
    · intro _; simp
    · intro _
      rw [BitVec.add_assoc]
  · constructor
    · intro h
      rw [← BitVec.add_assoc u my 0x00000080#32, bv_sub_eq (u + my) 0x00000080#32] at h
      have hbad := bv_add_left_cancel h
      cases hbad
    · rintro ⟨_, h⟩; cases h
  · constructor
    · intro h
      rw [bv_sub_eq my 0x00000180#32, ← BitVec.add_assoc u my (-0x00000180#32)] at h
      have hbad := bv_add_left_cancel h
      cases hbad
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h
      rw [bv_sub_eq my 0x00000180#32, ← BitVec.add_assoc u my (-0x00000180#32),
          bv_sub_eq (u + my) 0x00000080#32] at h
      have hbad := bv_add_left_cancel h
      cases hbad
    · rintro ⟨h, _⟩; cases h

/-- **Rotation-8 MSB-Alignment Full-Quarter-Round Vortex Theorem:**
    Under `Δs = 0, Δmx = 0, Δmy = 0x00000180#32`, Step 5 collapses to `Δa5 = 0x00000080#32`,
    Step 6 (`rotr 8`) aligns directly onto `0x80000000#32` (`MSB b31`), Step 7 (`c += d`) incurs
    zero carry loss unconditionally, and full `G` outputs exact 4-bit difference
    `(0x00000080#32, 0x01000000#32, 0x80000000#32, 0x80000000#32)` if and only if
    `(my.getLsbD 8 != my.getLsbD 7) = true ∧ a2L.getLsbD 7 = my.getLsbD 8`. -/
theorem rot8_msb_alignment_vortex_iff (a b c d mx my : BitVec 32) :
    let a1 := a + b + mx
    let d1 := (d ^^^ a1).rotateRight 16
    let c1 := c + d1
    let b1 := (b ^^^ c1).rotateRight 12
    let a2L := a1 + b1 + my
    state4Xor (G (a, b, c, d) mx my) (G (a, b, c, d) mx (my ^^^ 0x00000180#32)) =
      (0x00000080#32, 0x01000000#32, 0x80000000#32, 0x80000000#32) ↔
      (my.getLsbD 8 != my.getLsbD 7) = true ∧ a2L.getLsbD 7 = my.getLsbD 8 := by
  let a1 := a + b + mx
  let d1 := (d ^^^ a1).rotateRight 16
  let c1 := c + d1
  let b1 := (b ^^^ c1).rotateRight 12
  let u := a1 + b1
  dsimp only [G, state4Xor]
  change (u + my ^^^ (u + (my ^^^ 0x00000180#32)),
          (b1 ^^^ (c1 + (d1 ^^^ (u + my)).rotateRight 8)).rotateRight 7 ^^^
            (b1 ^^^ (c1 + (d1 ^^^ (u + (my ^^^ 0x00000180#32))).rotateRight 8)).rotateRight 7,
          (c1 + (d1 ^^^ (u + my)).rotateRight 8) ^^^
            (c1 + (d1 ^^^ (u + (my ^^^ 0x00000180#32))).rotateRight 8),
          (d1 ^^^ (u + my)).rotateRight 8 ^^^
            (d1 ^^^ (u + (my ^^^ 0x00000180#32))).rotateRight 8) =
    (0x00000080#32, 0x01000000#32, 0x80000000#32, 0x80000000#32) ↔
    (my.getLsbD 8 != my.getLsbD 7) = true ∧ (u + my).getLsbD 7 = my.getLsbD 8
  constructor
  · intro h
    injection h with ha5 _
    exact (rot8_step5_collapse_iff u my).mp ha5
  · intro hcond
    have ha5 := (rot8_step5_collapse_iff u my).mpr hcond
    have ha5R : u + (my ^^^ 0x00000180#32) = (u + my) ^^^ 0x00000080#32 := by
      have h1 := congrArg (fun z => (u + my) ^^^ z) ha5
      rw [bv_xor_cancel_left] at h1
      exact h1
    rw [ha5R]
    have hd6 : (d1 ^^^ ((u + my) ^^^ 0x00000080#32)).rotateRight 8 =
        (d1 ^^^ (u + my)).rotateRight 8 ^^^ 0x80000000#32 := by
      rw [← BitVec.xor_assoc d1 (u + my) 0x00000080#32, rotateRight_xor_32]
      rfl
    rw [hd6]
    have hc7 : c1 + ((d1 ^^^ (u + my)).rotateRight 8 ^^^ 0x80000000#32) =
        (c1 + (d1 ^^^ (u + my)).rotateRight 8) ^^^ 0x80000000#32 :=
      add_xor_msb_right c1 _
    rw [hc7]
    have hb8 : (b1 ^^^ ((c1 + (d1 ^^^ (u + my)).rotateRight 8) ^^^ 0x80000000#32)).rotateRight 7 =
        (b1 ^^^ (c1 + (d1 ^^^ (u + my)).rotateRight 8)).rotateRight 7 ^^^ 0x01000000#32 := by
      rw [← BitVec.xor_assoc b1 _ 0x80000000#32, rotateRight_xor_32]
      rfl
    rw [hb8]
    rw [bv_xor_cancel_left, bv_xor_cancel_left, bv_xor_cancel_left, bv_xor_cancel_left]

/-- **Universal XOR-Baseline Weight-8 Law for `dmy = 0x00000180#32`:**
    For EVERY state `s` and message `(mx, my)`, `G_xor` produces exact difference
    `(0x00000180#32, 0x03000000#32, 0x80000001#32, 0x80000001#32)` of Hamming weight `8`. -/
theorem rot8_vortex_xor_diff_and_hw (s : State4) (mx my : BitVec 32) :
    state4Xor (G_xor s mx my) (G_xor s mx (my ^^^ 0x00000180#32)) =
      (0x00000180#32, 0x03000000#32, 0x80000001#32, 0x80000001#32) ∧
    state4DiffHw (G_xor s mx my) (G_xor s mx (my ^^^ 0x00000180#32)) = 8 := by
  have hdiff : state4Xor (G_xor s mx my) (G_xor s mx (my ^^^ 0x00000180#32)) =
      (0x00000180#32, 0x03000000#32, 0x80000001#32, 0x80000001#32) := by
    rcases s with ⟨a, b, c, d⟩
    dsimp only [G_xor, state4Xor]
    let a1 := a ^^^ b ^^^ mx
    let d1 := (d ^^^ a1).rotateRight 16
    let c1 := c ^^^ d1
    let b1 := (b ^^^ c1).rotateRight 12
    change ((a1 ^^^ b1 ^^^ my) ^^^ (a1 ^^^ b1 ^^^ (my ^^^ 0x00000180#32)),
            (b1 ^^^ (c1 ^^^ (d1 ^^^ (a1 ^^^ b1 ^^^ my)).rotateRight 8)).rotateRight 7 ^^^
              (b1 ^^^ (c1 ^^^ (d1 ^^^ (a1 ^^^ b1 ^^^ (my ^^^ 0x00000180#32))).rotateRight 8)).rotateRight 7,
            (c1 ^^^ (d1 ^^^ (a1 ^^^ b1 ^^^ my)).rotateRight 8) ^^^
              (c1 ^^^ (d1 ^^^ (a1 ^^^ b1 ^^^ (my ^^^ 0x00000180#32))).rotateRight 8),
            (d1 ^^^ (a1 ^^^ b1 ^^^ my)).rotateRight 8 ^^^
              (d1 ^^^ (a1 ^^^ b1 ^^^ (my ^^^ 0x00000180#32))).rotateRight 8) =
      (0x00000180#32, 0x03000000#32, 0x80000001#32, 0x80000001#32)
    have ha2 : a1 ^^^ b1 ^^^ (my ^^^ 0x00000180#32) = (a1 ^^^ b1 ^^^ my) ^^^ 0x00000180#32 := by
      ac_rfl
    rw [ha2]
    have hd2 : (d1 ^^^ ((a1 ^^^ b1 ^^^ my) ^^^ 0x00000180#32)).rotateRight 8 =
        (d1 ^^^ (a1 ^^^ b1 ^^^ my)).rotateRight 8 ^^^ 0x80000001#32 := by
      rw [← BitVec.xor_assoc d1 _ 0x00000180#32, rotateRight_xor_32]
      rfl
    rw [hd2]
    have hc2 : c1 ^^^ ((d1 ^^^ (a1 ^^^ b1 ^^^ my)).rotateRight 8 ^^^ 0x80000001#32) =
        (c1 ^^^ (d1 ^^^ (a1 ^^^ b1 ^^^ my)).rotateRight 8) ^^^ 0x80000001#32 := by
      ac_rfl
    rw [hc2]
    have hb2 : (b1 ^^^ ((c1 ^^^ (d1 ^^^ (a1 ^^^ b1 ^^^ my)).rotateRight 8) ^^^ 0x80000001#32)).rotateRight 7 =
        (b1 ^^^ (c1 ^^^ (d1 ^^^ (a1 ^^^ b1 ^^^ my)).rotateRight 8)).rotateRight 7 ^^^ 0x03000000#32 := by
      rw [← BitVec.xor_assoc b1 _ 0x80000001#32, rotateRight_xor_32]
      rfl
    rw [hb2]
    rw [bv_xor_cancel_left, bv_xor_cancel_left, bv_xor_cancel_left, bv_xor_cancel_left]
  refine ⟨hdiff, ?_⟩
  dsimp only [state4DiffHw]
  rw [hdiff]
  rfl

/-- **Concrete `lensA_raw.json` Witness Theorem (`hw = 4` vs `hw_xor = 8`):**
    The bit-exact witness `(rot8WitnessS, rot8WitnessMx, rot8WitnessMy)` with `dmy = 0x00000180#32`
    achieves exact output difference `(0x00000080#32, 0x01000000#32, 0x80000000#32, 0x80000000#32)`
    and `hw = 4` in real modular BLAKE3 `G`, versus `hw_xor = 8` in `G_xor`. -/
theorem rot8_lensA_witness_hw4_vs_xor8 :
    state4Xor (G rot8WitnessS rot8WitnessMx rot8WitnessMy)
      (G rot8WitnessS rot8WitnessMx (rot8WitnessMy ^^^ 0x00000180#32)) =
      (0x00000080#32, 0x01000000#32, 0x80000000#32, 0x80000000#32) ∧
    state4DiffHw (G rot8WitnessS rot8WitnessMx rot8WitnessMy)
      (G rot8WitnessS rot8WitnessMx (rot8WitnessMy ^^^ 0x00000180#32)) = 4 ∧
    state4DiffHw (G_xor rot8WitnessS rot8WitnessMx rot8WitnessMy)
      (G_xor rot8WitnessS rot8WitnessMx (rot8WitnessMy ^^^ 0x00000180#32)) = 8 := by
  exact ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- Section 8: Kernel Foundation Audit (`#print axioms`)
-- ============================================================================

#print axioms G_inv_left
#print axioms G_inv_right
#print axioms G_state_bijective
#print axioms G_no_state_only_soliton
#print axioms G_msg_injective
#print axioms G_eraser_iff
#print axioms G_eraser_forces_bc_eq
#print axioms add_msb_eq_xor
#print axioms add_xor_msb_right
#print axioms b31_2qr_col_diag_dark_fringe
#print axioms b30_step1_carry_dark_fringe_iff
#print axioms b30_full_G_dark_fringe_iff
#print axioms b30_xor_never_erases
#print axioms rot8_step5_collapse_iff
#print axioms rot8_msb_alignment_vortex_iff
#print axioms rot8_vortex_xor_diff_and_hw
#print axioms rot8_lensA_witness_hw4_vs_xor8

end Blake3G_VortexEraserProofs
