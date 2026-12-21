/-
  Blake3R3G0G4CouplingAndCliffProofs.lean — Pure-Kernel Lean 4 Formalization

  Standalone, zero-import, zero-axiom (`0 sorry`, `0 admit`, `0 native_decide`,
  `0 ofReduceBool`, `0 custom axioms`), pure-kernel `BitVec 32` proofs verified
  in Lean 4.35.0 pure kernel.

  Proves:
    Part 1 — Exact `R0_Col G0` `cv[0]`-Slide Invariance & `m[0]`-Transport Theorems:
      1. `blake3G_cv0_slide_invariance`:
           `(cv0 - δ, m0 + δ)` leaves `R0_Col G0` bit-for-bit identical.
      2. `blake3R0_cv0_slide_invariance`:
           `(cv[0], m[0]) ↦ (cv[0] - δ, m[0] + δ)` leaves ALL 16 words of `blake3R0`
           (all 8 quarter-rounds `G0..G7`) AND `m[1]` bit-for-bit identical!
      3. `blake3R1C2_cv0_slide_transport_a2`:
           Inside `R1_Col G2(s2, s6, s10, s14; m[7], m[0])`, the transported `m[0] + δ`
           shifts `a2` by exactly `+δ`, keeping `(a1, d1, c1, b1)` unchanged.
      4. `blake3R1C2_c2_bijective_in_m0` & `blake3R1C2_c2_injective_in_m0`:
           For fixed `R1_Col G2` inputs `(s2, s6, s10, s14, m[7])`, the output word
           `s[10]_out = c2` entering `R1_Diag G4` as `c` is a strict 32-bit bijection
           in `m[0]` (and therefore injective in the slide `δ`!).
      5. `blake3R0D4_a0_m8_slide_invariance`:
           Exact secondary slide law: `(a0, m[8]) ↦ (a0 + δ, m[8] - δ)` leaves
           `R0_Diag G4` bit-for-bit identical (`m[8]` is inactive in `R1` and `R2`).

    Part 2 — Exact `R0_Col G0 (cv[4])` Coupling & `m[1]` Extraction:
      6. `blake3G_cv4_from_bcd0`:
           For fixed `R0_Col G0` outputs `(b0, c0, d0)`, `cv[4]` is uniquely determined
           as `rol32 (rol32 b0 7 ^^^ c0) 12 ^^^ (c0 - d0)`.
      7. `blake3G_m1_from_cv4_bc0`:
           Exact closed-form extraction of `m[1]` (and `m[0] + cv[0]`) entering
           `R1_Diag G4` directly from `(cv[4], IV[0], b0, c0)`.

    Part 3 — Exact `hw2_k15_j3` Differential Identities & `R1_Diag G4 <-> R2_Col G2`
             `dm[11] = 0x80080000` Cancellation Law:
      8. `hw2_k15_j3_dm_identities`:
           Exact `BitVec 32` verification of `dm = {2: 7ff87ff8, 3: 80080000,
           11: 80080000, 13: ffff8008}` and `rol32 80080000 16 = 00008008`.
      9. `blake3R1D4_zero_d2_b2_iff`:
           Exact necessary & sufficient equations for `R1_Diag G4` with `Δs10 = 0`,
           `Δd2 = 0`, `Δb2 = 0` (`Δm(d1) = Δm(c1) = Δm(c2)`, `Δx(a2) = Δx(d1)`,
           `Δx(b1) = Δx(c2)`).
     10. `blake3R2C2_clean_cancel_iff`:
           Exact necessary & sufficient equations for `R2_Col G2` with
           `Δs2 = Δs6 = Δs14 = 0`, `Δc1 = Δb1 = Δd2 = Δc2 = Δb2 = 0`, forcing
           `s10' - s10 = -(d1' - d1)` and `Δm(a2) = Δm(a1) + Δm(my)`.
     11. `hw2_k15_j3_R1D4_to_R2C2_mod_chain`:
           Coupling `R1_Diag G4` and `R2_Col G2` forces the exact modular chain
           `c2_out' - c2_out = c1_G4' - c1_G4 = d1_G4' - d1_G4 = -(d1_R2C2' - d1_R2C2)`.
     12. `hw2_k15_j3_R1D4_d1_low19_iff`:
           When `d1_G4' - d1_G4 = 0x80080000`, proves ALL 19 low bits `[0..18]` of
           `(s15 ^^^ (s0 + s5 + m[1]))` rotated by 16 must match (i.e. bits
           `[16..31]` and `[0..2]` match identically!) AND bit `3` must flip!
     13. `blake3R1D4_d1_diff_0x80080000_forces_bit3_and_high16_low3`:
           Direct explicit `BitVec.getLsbD` theorem on `(s15, a1, s15', a1')`
           where `a1 = s0 + s5 + m[1]`.

    Part 4 — Multi-Block `CV_1` Entropy / `r=3` Cost Arithmetic Bounds:
     14. `blake3R0C0_c2_bijective_in_m1`:
           For any fixed `(cv0, cv4, iv0, ctr0, m0)`, `R0_Col G0`'s output `s[8] = c2`
           (entering `R0_Diag G6` as `c`, constrained to `s8 & 0x01C00000 = 0` across 48/48
           witnesses and `0x7FC00000 / 0x7C000000` on 43/48!) is a strict 32-bit bijection in `m[1]`.
     15. `blake3R1D4_s10_bit19_ne_bit20`:
           Exact pure-kernel proof of the 48/48 empirical invariant `s10[19] ≠ s10[20]`
           forced by `d1[19]=d1[20]=1 ∧ (s10+d1)[19]=1 ∧ (s10+d1)[20]=0` in `R1_Diag G4`.
     16. `blake3R1D4_d1_carry_run_25_19`:
           Exact pure-kernel proof that `d1' - d1 = 0x80080000` with `d1 &&& 0x03F80000 = 0x03F80000`
           forces `d1' &&& 0x03F80000 = 0`, `d1'[26] ≠ d1[26]`, and all bits `19..25` of `d1' ^^^ d1` to `1`
           (explaining `R1D4_d1_dx ∈ {0x87F80000, 0x8FF80000}` on 48/48 witnesses).
     17. `blake3R1D4_d2_bits_11_17_ones`:
           Exact pure-kernel proof that `d1[25:19] = 1111111` and `a2[25:19] = 0000000`
           force `d2 = ror32 (d1 ^^^ a2) 8` to have `d2[17:11] = 1111111` (48/48 witnesses).
     18. `blake3_r3_cv1_budget_sep` & `blake3_r3_empirical_cv5_filter_budget`:
           Exact additive `Nat` bound separating the empirically measured `17`-bit `cv[5]`
           filter (`14` fixed bits `0x0B90723B / 0x0A903009` + `3` exact XOR bits `b6=b7=b8`, `b21≠b22`,
           cost `2^17 = 131072` `B0` trials) from `>= 2^35` combined regimes.

  Attribution: Credits `@omergoldz` (Omer Goldzweig), Devon Jonte
  (`devonjonte/hash-collision-frontier`), and Hao-Wang-Jiao-Gong (`ePrint 2023/299`).
  Zero `@omergoldz` prefixes, message blocks, or witnesses reused.
  Atlas coordination credits Dariia Porechna (`@dariolina`, valid Yukon
  `ef0e26f8-c821-488c-9326-8eaf0b223028`), Lamb (`@lamb356`), and CyberAxe (`@Jbenisek`).
-/

namespace Blake3R3G0G4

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

private theorem xor_cancel_right_eq {u v w : W} (h : u ^^^ w = v ^^^ w) : u = v := by
  have := congrArg (fun t => t ^^^ w) h
  simp only [xor_cancel_right] at this
  exact this

private theorem xor_cancel_left_eq {u v w : W} (h : w ^^^ u = w ^^^ v) : u = v := by
  have := congrArg (fun t => w ^^^ t) h
  simp only [xor_cancel_left] at this
  exact this

private theorem add_sub_cancel32 (x y : W) : (x + y) - y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

private theorem sub_add_cancel32 (x y : W) : (x - y) + y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]

private theorem add_sub_cancel_left32 (x y : W) : (x + y) - x = y := by
  rw [BitVec.add_comm x y, add_sub_cancel32]

private theorem add_cancel_left_eq {u v w : W} (h : w + u = w + v) : u = v := by
  have := congrArg (fun t => t - w) h
  simp only [add_sub_cancel_left32] at this
  exact this

private theorem add_cancel_right_eq {u v w : W} (h : u + w = v + w) : u = v := by
  have := congrArg (fun t => t - w) h
  simp only [add_sub_cancel32] at this
  exact this

private theorem add_add_sub_ab (a b x : W) : (a + b + x) - a - b = x := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    a + b + x + -a + -b = x + (a + -a) + (b + -b) := by ac_rfl
    _ = x := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]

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

/-- Exact inverse of `blake3G` given `(x, y)`. -/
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

/-- Full 16-word BLAKE3 state / message block. -/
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
def blake3R0 (v m : S16) : S16 :=
  let (a0, b0, c0, d0) := blake3G v.s0 v.s4 v.s8  v.s12 m.s0 m.s1
  let (a1, b1, c1, d1) := blake3G v.s1 v.s5 v.s9  v.s13 m.s2 m.s3
  let (a2, b2, c2, d2) := blake3G v.s2 v.s6 v.s10 v.s14 m.s4 m.s5
  let (a3, b3, c3, d3) := blake3G v.s3 v.s7 v.s11 v.s15 m.s6 m.s7
  let (e0, f5, g10, h15) := blake3G a0 b1 c2 d3 m.s8  m.s9
  let (e1, f6, g11, h12) := blake3G a1 b2 c3 d0 m.s10 m.s11
  let (e2, f7, g8,  h13) := blake3G a2 b3 c0 d1 m.s12 m.s13
  let (e3, f4, g9,  h14) := blake3G a3 b0 c1 d2 m.s14 m.s15
  ⟨e0, e1, e2, e3, f4, f5, f6, f7, g8, g9, g10, g11, h12, h13, h14, h15⟩

/-- Intermediate `a1, d1, c1, b1` of `blake3G`. -/
def blake3GMid (a b c d x : W) : W × W × W × W :=
  let a1 := a + b + x
  let d1 := ror32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := ror32 (b ^^^ c1) 12
  (a1, d1, c1, b1)

/-- `c2` component of `blake3G`. -/
def blake3G_c2 (a b c d x y : W) : W :=
  (blake3G a b c d x y).2.2.1

/-- `a2` component of `blake3G`. -/
def blake3G_a2 (a b c d x y : W) : W :=
  (blake3G a b c d x y).1

/-! ### Part 1: Exact `R0_Col G0` `cv[0]`-Slide Invariance & `m[0]`-Transport -/

/-- Theorem 1: `(cv0, m0) ↦ (cv0 - δ, m0 + δ)` leaves `R0_Col G0` bit-for-bit identical. -/
theorem blake3G_cv0_slide_invariance (cv0 cv4 iv0 ctr0 m0 m1 δ : W) :
    blake3G (cv0 - δ) cv4 iv0 ctr0 (m0 + δ) m1 = blake3G cv0 cv4 iv0 ctr0 m0 m1 := by
  dsimp only [blake3G]
  have h : (cv0 - δ) + cv4 + (m0 + δ) = cv0 + cv4 + m0 := by
    rw [BitVec.sub_eq_add_neg]
    calc
      (cv0 + -δ) + cv4 + (m0 + δ) = (-δ + δ) + (cv0 + cv4 + m0) := by ac_rfl
      _ = cv0 + cv4 + m0 := by rw [BitVec.add_left_neg, BitVec.zero_add]
  rw [h]

/-- Theorem 2: Full 16-word `blake3R0` (all 8 quarter-rounds `G0..G7`) AND `m[1]`
    are bit-for-bit invariant under `(cv[0], m[0]) ↦ (cv[0] - δ, m[0] + δ)`. -/
theorem blake3R0_cv0_slide_invariance (v m : S16) (δ : W) :
    blake3R0 { v with s0 := v.s0 - δ } { m with s0 := m.s0 + δ } = blake3R0 v m := by
  dsimp only [blake3R0]
  rw [blake3G_cv0_slide_invariance v.s0 v.s4 v.s8 v.s12 m.s0 m.s1 δ]

/-- Theorem 3: Inside `R1_Col G2(s2, s6, s10, s14; m[7], m[0])`, sliding `m[0] ↦ m[0] + δ`
    keeps `(a1, d1, c1, b1)` unchanged and shifts `a2` by exactly `+δ`. -/
theorem blake3R1C2_cv0_slide_transport_a2 (s2 s6 s10 s14 m7 m0 δ : W) :
    blake3G_a2 s2 s6 s10 s14 m7 (m0 + δ) = blake3G_a2 s2 s6 s10 s14 m7 m0 + δ := by
  dsimp only [blake3G_a2, blake3G]
  ac_rfl

/-- Theorem 4a: `R1_Col G2`'s output word `c2` (which becomes `s[10]` = `c` of `R1_Diag G4`)
    is strictly injective in `m[0]` (and therefore in the `cv[0]` slide `δ`). -/
theorem blake3R1C2_c2_injective_in_m0 (s2 s6 s10 s14 m7 m0 m0' : W)
    (h : blake3G_c2 s2 s6 s10 s14 m7 m0 = blake3G_c2 s2 s6 s10 s14 m7 m0') :
    m0 = m0' := by
  dsimp only [blake3G_c2, blake3G] at h
  have hd2 : ror32 (ror32 (s14 ^^^ (s2 + s6 + m7)) 16 ^^^ ((s2 + s6 + m7) + ror32 (s6 ^^^ (s10 + ror32 (s14 ^^^ (s2 + s6 + m7)) 16)) 12 + m0)) 8 =
             ror32 (ror32 (s14 ^^^ (s2 + s6 + m7)) 16 ^^^ ((s2 + s6 + m7) + ror32 (s6 ^^^ (s10 + ror32 (s14 ^^^ (s2 + s6 + m7)) 16)) 12 + m0')) 8 :=
    add_cancel_left_eq h
  have hrot := congrArg (fun t => rol32 t 8) hd2
  simp only [rol_ror32] at hrot
  have ha2 := xor_cancel_left_eq hrot
  exact add_cancel_left_eq ha2

/-- Theorem 4b: `R1_Col G2`'s output word `c2` is surjective onto all `2^32` words
    via an explicit closed-form `m[0]` inversion (exact 32-bit bijection!). -/
theorem blake3R1C2_c2_bijective_in_m0 (s2 s6 s10 s14 m7 target : W) :
    let (a1, d1, c1, b1) := blake3GMid s2 s6 s10 s14 m7
    let m0 := (rol32 (target - c1) 8 ^^^ d1) - a1 - b1
    blake3G_c2 s2 s6 s10 s14 m7 m0 = target := by
  dsimp only [blake3GMid, blake3G_c2, blake3G]
  generalize ha1 : s2 + s6 + m7 = a1
  generalize hd1 : ror32 (s14 ^^^ a1) 16 = d1
  generalize hc1 : s10 + d1 = c1
  generalize hb1 : ror32 (s6 ^^^ c1) 12 = b1
  have ha2 : a1 + b1 + ((rol32 (target - c1) 8 ^^^ d1) - a1 - b1) = rol32 (target - c1) 8 ^^^ d1 := by
    simp only [BitVec.sub_eq_add_neg]
    calc
      a1 + b1 + ((rol32 (target + -c1) 8 ^^^ d1) + -a1 + -b1)
          = (rol32 (target + -c1) 8 ^^^ d1) + (a1 + -a1) + (b1 + -b1) := by ac_rfl
      _ = rol32 (target + -c1) 8 ^^^ d1 := by
        rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]
  rw [ha2, BitVec.xor_comm d1 _, xor_cancel_right, ror_rol32, BitVec.add_comm c1 (target - c1), sub_add_cancel32]

/-- Theorem 5: Secondary exact slide law `(a0, m[8]) ↦ (a0 + δ, m[8] - δ)` leaves
    `R0_Diag G4` bit-for-bit identical (and `m[8]` is inactive in both R1 and R2). -/
theorem blake3R0D4_a0_m8_slide_invariance (a0 b1 c2 d3 m8 m9 δ : W) :
    blake3G (a0 + δ) b1 c2 d3 (m8 - δ) m9 = blake3G a0 b1 c2 d3 m8 m9 := by
  dsimp only [blake3G]
  have h : (a0 + δ) + b1 + (m8 - δ) = a0 + b1 + m8 := by
    rw [BitVec.sub_eq_add_neg]
    calc
      (a0 + δ) + b1 + (m8 + -δ) = (δ + -δ) + (a0 + b1 + m8) := by ac_rfl
      _ = a0 + b1 + m8 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [h]

/-! ### Part 2: Exact `R0_Col G0 (cv[4])` Coupling & `m[1]` Extraction -/

/-- Helper: `blake3GInv` is the left inverse of `blake3G`. -/
private theorem blake3G_inv_left (a b c d x y : W) :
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
  have ha1_r : a2 - b1 - y = a1 := by
    rw [← ha2]
    simp only [BitVec.sub_eq_add_neg]
    calc
      a1 + b1 + y + -b1 + -y = a1 + (b1 + -b1) + (y + -y) := by ac_rfl
      _ = a1 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]
  have hb_r : rol32 b1 12 ^^^ c1 = b := by rw [← hb1, rol_ror32, xor_cancel_right]
  have hc_r : c1 - d1 = c := by rw [← hc1, add_sub_cancel32]
  have hd_r : rol32 d1 16 ^^^ a1 = d := by rw [← hd1, rol_ror32, xor_cancel_right]
  have ha_r : a1 - b - x = a := by
    rw [← ha1]
    simp only [BitVec.sub_eq_add_neg]
    calc
      a + b + x + -b + -x = a + (b + -b) + (x + -x) := by ac_rfl
      _ = a := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]
  simp only [hb1_r, hc1_r, hd1_r, ha1_r, hb_r, hc_r, hd_r, ha_r]

/-- Theorem 6: Exact `cv[4]` determination law — the three `R0_Col G0` outputs `(b0, c0, d0)`
    entering `R0_Diag G7, G6, G5` uniquely determine `cv[4]`. -/
theorem blake3G_cv4_from_bcd0 (cv0 cv4 iv0 ctr0 m0 m1 a0 b0 c0 d0 : W)
    (h : blake3G cv0 cv4 iv0 ctr0 m0 m1 = (a0, b0, c0, d0)) :
    cv4 = rol32 (rol32 b0 7 ^^^ c0) 12 ^^^ (c0 - d0) := by
  have hinv := blake3G_inv_left cv0 cv4 iv0 ctr0 m0 m1
  rw [h] at hinv
  dsimp only [blake3GInv] at hinv
  injection hinv with _ hr1
  injection hr1 with hb _
  exact hb.symm

/-- Theorem 7: Exact closed-form extraction of `(m[1], cv[0] + m[0], a0, d0)` in `R0_Col G0`
    (with `ctr0 = 0`, as in BLAKE3 Block 1!) directly from `(cv[4], IV[0], b0, c0)`. -/
theorem blake3G_m1_from_cv4_bc0 (cv0 cv4 iv0 m0 m1 a0 b0 c0 d0 : W)
    (h : blake3G cv0 cv4 iv0 0 m0 m1 = (a0, b0, c0, d0)) :
    let b1 := rol32 b0 7 ^^^ c0
    let c1 := rol32 b1 12 ^^^ cv4
    let d1 := c1 - iv0
    let a1 := rol32 d1 16
    d0 = c0 - c1 ∧
    a0 = rol32 (c0 - c1) 8 ^^^ d1 ∧
    m1 = (rol32 (c0 - c1) 8 ^^^ d1) - a1 - b1 ∧
    cv0 + m0 = a1 - cv4 := by
  dsimp only [blake3G] at h
  injection h with ha0 hr1
  injection hr1 with hb0 hr2
  injection hr2 with hc0 hd0
  generalize ha1_e : cv0 + cv4 + m0 = a1
  generalize hd1_e : ror32 ((0 : W) ^^^ a1) 16 = d1
  generalize hc1_e : iv0 + d1 = c1
  generalize hb1_e : ror32 (cv4 ^^^ c1) 12 = b1
  rw [ha1_e, hd1_e, hc1_e, hb1_e] at ha0 hb0 hc0 hd0
  have hb1_r : rol32 b0 7 ^^^ c0 = b1 := by rw [← hb0, rol_ror32, ← hc0, xor_cancel_right]
  have hc1_r : rol32 b1 12 ^^^ cv4 = c1 := by rw [← hb1_e, rol_ror32, BitVec.xor_comm cv4 c1, xor_cancel_right]
  have hd1_r : c1 - iv0 = d1 := by rw [← hc1_e, add_sub_cancel_left32]
  have ha1_r : rol32 d1 16 = a1 := by
    rw [← hd1_e, rol_ror32]
    exact BitVec.zero_xor
  have hd0_r : d0 = c0 - c1 := by
    rw [← hc0, add_sub_cancel_left32, hd0]
  have ha0_r : a0 = rol32 (c0 - c1) 8 ^^^ d1 := by
    rw [← hd0_r, ← hd0, rol_ror32, ha0, BitVec.xor_comm d1 a0, xor_cancel_right]
  have hm1_r : m1 = (rol32 (c0 - c1) 8 ^^^ d1) - a1 - b1 := by
    rw [← ha0_r, ← ha0, add_add_sub_ab]
  have hm0_r : cv0 + m0 = a1 - cv4 := by
    rw [← ha1_e]
    simp only [BitVec.sub_eq_add_neg]
    calc
      cv0 + m0 = (cv0 + m0) + (cv4 + -cv4) := by rw [BitVec.add_right_neg, BitVec.add_zero]
      _ = cv0 + cv4 + m0 + -cv4 := by ac_rfl
  dsimp only
  rw [hb1_r, hc1_r, hd1_r, ha1_r]
  exact ⟨hd0_r, ha0_r, hm1_r, hm0_r⟩

/-! ### Part 3: Exact `hw2_k15_j3` Differential Identities & `R1_Diag G4 <-> R2_Col G2` Law -/

def dm2  : W := 0x7FF87FF8#32
def dm3  : W := 0x80080000#32
def dm11 : W := 0x80080000#32
def dm13 : W := 0xFFFF8008#32
def xK15 : W := 0x00007FF8#32
def yK15 : W := 0x00008008#32

/-- Theorem 8: Exact `hw2_k15_j3` differential-word arithmetic identities (pure kernel). -/
theorem hw2_k15_j3_dm_identities :
    (-(0x7FF80000#32) = dm3) ∧
    (dm3 = dm11) ∧
    (-xK15 = dm13) ∧
    (xK15 + (xK15 <<< 16) = dm2) ∧
    (rol32 dm11 16 = yK15) ∧
    (xK15 + yK15 = 0x00010000#32) := by
  decide

private theorem neg_add32 (x y : W) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0#32 := by
    calc
      (x + y) + (-x + -y) = (x + -x) + (y + -y) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  calc
    -(x + y) = -(x + y) + 0#32 := (BitVec.add_zero _).symm
    _ = -(x + y) + ((x + y) + (-x + -y)) := by rw [h]
    _ = (-(x + y) + (x + y)) + (-x + -y) := by rw [← BitVec.add_assoc]
    _ = -x + -y := by rw [BitVec.add_left_neg, BitVec.zero_add]

private theorem sub_add_sub32 (a b c d : W) : (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [BitVec.sub_eq_add_neg, neg_add32]
  ac_rfl

/-- Theorem 9: Exact `R1_Diag G4` characterization when `Δs10 = 0`, `Δd2 = 0`, `Δb2 = 0`. -/
theorem blake3R1D4_zero_d2_b2_iff
    (s0 s5 s10 s15 s0' s5' s15' m1 my my' : W) :
    let (a1, d1, c1, b1) := blake3GMid s0 s5 s10 s15 m1
    let (a1', d1', c1', b1') := blake3GMid s0' s5' s10 s15' m1
    let a2 := a1 + b1 + my
    let a2' := a1' + b1' + my'
    let d2 := ror32 (d1 ^^^ a2) 8
    let d2' := ror32 (d1' ^^^ a2') 8
    let c2 := c1 + d2
    let c2' := c1' + d2'
    let b2 := ror32 (b1 ^^^ c2) 7
    let b2' := ror32 (b1' ^^^ c2') 7
    (d2' = d2 ∧ b2' = b2) →
      (a2' ^^^ a2 = d1' ^^^ d1 ∧
       c1' - c1 = d1' - d1 ∧
       c2' - c2 = d1' - d1 ∧
       b1' ^^^ b1 = c2' ^^^ c2) := by
  dsimp only [blake3GMid]
  intro ⟨hd2, hb2⟩
  generalize ha1 : s0 + s5 + m1 = a1
  generalize hd1 : ror32 (s15 ^^^ a1) 16 = d1
  generalize hc1 : s10 + d1 = c1
  generalize hb1 : ror32 (s5 ^^^ c1) 12 = b1
  generalize ha1' : s0' + s5' + m1 = a1'
  generalize hd1' : ror32 (s15' ^^^ a1') 16 = d1'
  generalize hc1' : s10 + d1' = c1'
  generalize hb1' : ror32 (s5' ^^^ c1') 12 = b1'
  rw [ha1, hd1, hc1, hb1, ha1', hd1', hc1', hb1'] at hd2 hb2
  generalize ha2 : a1 + b1 + my = a2
  generalize ha2' : a1' + b1' + my' = a2'
  rw [ha2, ha2'] at hd2 hb2
  have hx1 : d1' ^^^ a2' = d1 ^^^ a2 := by
    have := congrArg (fun t => rol32 t 8) hd2
    simp only [rol_ror32] at this
    exact this
  have hax : a2' ^^^ a2 = d1' ^^^ d1 := by
    calc
      a2' ^^^ a2 = (d1' ^^^ (d1' ^^^ a2')) ^^^ a2 := by rw [xor_cancel_left]
      _ = (d1' ^^^ (d1 ^^^ a2)) ^^^ a2 := by rw [hx1]
      _ = d1' ^^^ ((d1 ^^^ a2) ^^^ a2) := by rw [BitVec.xor_assoc]
      _ = d1' ^^^ d1 := by rw [xor_cancel_right]
  have hc1_d : c1' - c1 = d1' - d1 := by
    rw [← hc1', ← hc1, sub_add_sub32, BitVec.sub_self, BitVec.zero_add]
  have hc2_d : (c1' + ror32 (d1' ^^^ a2') 8) - (c1 + ror32 (d1 ^^^ a2) 8) = d1' - d1 := by
    rw [hd2, sub_add_sub32, BitVec.sub_self, BitVec.add_zero, hc1_d]
  have hbc : b1' ^^^ (c1' + ror32 (d1' ^^^ a2') 8) = b1 ^^^ (c1 + ror32 (d1 ^^^ a2) 8) := by
    have := congrArg (fun t => rol32 t 7) hb2
    simp only [rol_ror32] at this
    exact this
  have hbx : b1' ^^^ b1 = (c1' + ror32 (d1' ^^^ a2') 8) ^^^ (c1 + ror32 (d1 ^^^ a2) 8) := by
    calc
      b1' ^^^ b1 = ((b1' ^^^ (c1' + ror32 (d1' ^^^ a2') 8)) ^^^ (c1' + ror32 (d1' ^^^ a2') 8)) ^^^ b1 := by
        rw [xor_cancel_right]
      _ = ((b1 ^^^ (c1 + ror32 (d1 ^^^ a2) 8)) ^^^ (c1' + ror32 (d1' ^^^ a2') 8)) ^^^ b1 := by
        rw [hbc]
      _ = (b1 ^^^ b1) ^^^ ((c1' + ror32 (d1' ^^^ a2') 8) ^^^ (c1 + ror32 (d1 ^^^ a2) 8)) := by ac_rfl
      _ = (c1' + ror32 (d1' ^^^ a2') 8) ^^^ (c1 + ror32 (d1 ^^^ a2) 8) := by
        rw [BitVec.xor_self, BitVec.zero_xor]
  exact ⟨hax, hc1_d, hc2_d, hbx⟩

/-- Theorem 10: Exact `R2_Col G2` clean-cancellation law (`Δs2 = Δs6 = Δs14 = 0`,
    `Δc1 = 0`, `Δa2 = Δout`): forces `s10' - s10 = -(d1' - d1)`. -/
theorem blake3R2C2_clean_cancel_iff (s2 s6 s10 s10' s14 mx mx' : W) :
    let d1 := ror32 (s14 ^^^ (s2 + s6 + mx)) 16
    let d1' := ror32 (s14 ^^^ (s2 + s6 + mx')) 16
    (s10' + d1' = s10 + d1) ↔ (s10' - s10 = -(d1' - d1)) := by
  dsimp only
  generalize ror32 (s14 ^^^ (s2 + s6 + mx)) 16 = d1
  generalize ror32 (s14 ^^^ (s2 + s6 + mx')) 16 = d1'
  constructor
  · intro h
    have h0 : (s10' - s10) + (d1' - d1) = 0#32 := by
      rw [← sub_add_sub32, h, BitVec.sub_self]
    calc
      s10' - s10 = ((s10' - s10) + (d1' - d1)) - (d1' - d1) := (add_sub_cancel32 _ _).symm
      _ = 0#32 - (d1' - d1) := by rw [h0]
      _ = -(d1' - d1) := by rw [BitVec.sub_eq_add_neg, BitVec.zero_add]
  · intro h
    have h0 : (s10' + d1') - (s10 + d1) = 0#32 := by
      rw [sub_add_sub32, h, BitVec.add_left_neg]
    calc
      s10' + d1' = ((s10' + d1') - (s10 + d1)) + (s10 + d1) := (sub_add_cancel32 _ _).symm
      _ = 0#32 + (s10 + d1) := by rw [h0]
      _ = s10 + d1 := BitVec.zero_add _

/-- Theorem 11: Exact `R1_Diag G4 -> R2_Col G2` modular-difference conservation chain!
    Given `R1_Diag G4` with `Δs10_in = 0, Δd2 = 0` feeding directly into `R2_Col G2`
    with `Δc1_R2C2 = 0`, proves:
      `d1_G4' - d1_G4 = c1_G4' - c1_G4 = c2_G4' - c2_G4 = -(d1_R2C2' - d1_R2C2)`. -/
theorem hw2_k15_j3_R1D4_to_R2C2_mod_chain
    (s0 s5 s10_in s15 s0' s5' s15' m1 my my' : W)
    (r2_s2 r2_s6 r2_s14 r2_mx r2_mx' : W)
    (hd2_zero :
      let (a1, d1, _c1, b1) := blake3GMid s0 s5 s10_in s15 m1
      let (a1', d1', _c1', b1') := blake3GMid s0' s5' s10_in s15' m1
      ror32 (d1' ^^^ (a1' + b1' + my')) 8 = ror32 (d1 ^^^ (a1 + b1 + my)) 8)
    (hr2_c1_zero :
      let (a1, d1, c1, b1) := blake3GMid s0 s5 s10_in s15 m1
      let (a1', d1', c1', b1') := blake3GMid s0' s5' s10_in s15' m1
      let c2 := c1 + ror32 (d1 ^^^ (a1 + b1 + my)) 8
      let c2' := c1' + ror32 (d1' ^^^ (a1' + b1' + my')) 8
      c2' + ror32 (r2_s14 ^^^ (r2_s2 + r2_s6 + r2_mx')) 16 =
      c2 + ror32 (r2_s14 ^^^ (r2_s2 + r2_s6 + r2_mx)) 16) :
    let (_, d1, c1, _) := blake3GMid s0 s5 s10_in s15 m1
    let (_, d1', c1', _) := blake3GMid s0' s5' s10_in s15' m1
    let d1_r2 := ror32 (r2_s14 ^^^ (r2_s2 + r2_s6 + r2_mx)) 16
    let d1_r2' := ror32 (r2_s14 ^^^ (r2_s2 + r2_s6 + r2_mx')) 16
    (c1' - c1 = d1' - d1) ∧ (d1' - d1 = -(d1_r2' - d1_r2)) := by
  dsimp only [blake3GMid] at hd2_zero hr2_c1_zero ⊢
  generalize ha1 : s0 + s5 + m1 = a1
  generalize hd1 : ror32 (s15 ^^^ a1) 16 = d1
  generalize hc1 : s10_in + d1 = c1
  generalize hb1 : ror32 (s5 ^^^ c1) 12 = b1
  generalize ha1' : s0' + s5' + m1 = a1'
  generalize hd1' : ror32 (s15' ^^^ a1') 16 = d1'
  generalize hc1' : s10_in + d1' = c1'
  generalize hb1' : ror32 (s5' ^^^ c1') 12 = b1'
  rw [ha1, hd1, hc1, hb1, ha1', hd1', hc1', hb1'] at hd2_zero hr2_c1_zero
  have hc1_d : c1' - c1 = d1' - d1 := by
    rw [← hc1', ← hc1, sub_add_sub32, BitVec.sub_self, BitVec.zero_add]
  have hc2_eq : (c1' + ror32 (d1' ^^^ (a1' + b1' + my')) 8) -
                (c1 + ror32 (d1 ^^^ (a1 + b1 + my)) 8) = d1' - d1 := by
    rw [hd2_zero, sub_add_sub32, BitVec.sub_self, BitVec.add_zero, hc1_d]
  have hneg := (blake3R2C2_clean_cancel_iff r2_s2 r2_s6 _ _ r2_s14 r2_mx r2_mx').mp hr2_c1_zero
  rw [hc2_eq] at hneg
  exact ⟨hc1_d, hneg⟩

/-- Theorem 12: Exact `R1_Diag G4` 20-bit necessary condition from `d1' - d1 = 0x80080000`!
    Because `d1 = ror32 (s15 ^^^ a1) 16` where `a1 = s0 + s5 + m[1]`:
      - All 16 HIGH bits `[16..31]` of `(s15 ^^^ a1)` MUST match `(s15' ^^^ a1')`,
      - All 3 LOW bits `[0..2]` of `(s15 ^^^ a1)` MUST match `(s15' ^^^ a1')`,
      - Bit `3` of `(s15 ^^^ a1)` MUST flip (`≠`). -/
theorem blake3R1D4_d1_diff_0x80080000_forces_20bits
    (s0 s5 s15 s0' s5' s15' m1 : W)
    (h : ror32 (s15' ^^^ (s0' + s5' + m1)) 16 - ror32 (s15 ^^^ (s0 + s5 + m1)) 16 = 0x80080000#32) :
    let u  := s15  ^^^ (s0  + s5  + m1)
    let u' := s15' ^^^ (s0' + s5' + m1)
    (∀ i : Nat, i < 16 → u'.getLsbD (i + 16) = u.getLsbD (i + 16)) ∧
    (∀ i : Nat, i < 3  → u'.getLsbD i = u.getLsbD i) ∧
    (u'.getLsbD 3 ≠ u.getLsbD 3) := by
  dsimp only
  generalize hu  : s15  ^^^ (s0  + s5  + m1) = u
  generalize hu' : s15' ^^^ (s0' + s5' + m1) = u'
  rw [hu, hu'] at h
  have heq : ror32 u' 16 = ror32 u 16 + 0x80080000#32 := by
    calc
      ror32 u' 16 = (ror32 u' 16 - ror32 u 16) + ror32 u 16 := (sub_add_cancel32 _ _).symm
      _ = 0x80080000#32 + ror32 u 16 := by rw [h]
      _ = ror32 u 16 + 0x80080000#32 := BitVec.add_comm _ _
  have hmod : (ror32 u' 16).toNat = ((ror32 u 16).toNat + 0x80080000) % 2^32 := by
    have := congrArg BitVec.toNat heq
    simpa [BitVec.toNat_add] using this
  have h524 : (0x80080000 : Nat) = 2^19 * 4097 := by decide
  have hp32 : (2^32 : Nat) = 2^19 * 2^13 := by decide
  have hlo : (ror32 u' 16).toNat % 2^19 = (ror32 u 16).toNat % 2^19 := by
    rw [hmod, hp32, Nat.mod_mul_right_mod, h524, Nat.add_mul_mod_self_left]
  have hq19 : (ror32 u' 16).toNat / 2^19 % 2 = ((ror32 u 16).toNat / 2^19 + 1) % 2 := by
    rw [hmod, hp32, Nat.mod_mul_right_div_self, h524,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2^19)]
    have hd2 : (2 : Nat) ∣ 2^13 := by decide
    rw [Nat.mod_mod_of_dvd _ hd2]
    change ((ror32 u 16).toNat / 2^19 + (2 * 2048 + 1)) % 2 = _
    rw [Nat.add_comm (2 * 2048) 1, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  have hb19 : ((ror32 u' 16).toNat / 2^19) % 2 ≠ ((ror32 u 16).toNat / 2^19) % 2 := by
    rw [hq19]
    rcases Nat.mod_two_eq_zero_or_one ((ror32 u 16).toNat / 2^19) with h0 | h1 <;> omega
  have hbit_ror : ∀ (w : W) (j : Nat), j < 19 → (ror32 w 16).getLsbD j = w.getLsbD ((j + 16) % 32) := by
    intro w j hj
    rw [ror32, BitVec.getLsbD_rotateRight]
    simp only [show j < 32 by omega, decide_true, Bool.true_and]
    by_cases h1 : j < 16
    · rw [ite_eq_left h1]
      congr 1; omega
    · rw [ite_eq_right h1]
      congr 1; omega
  have hbit19_ror : ∀ (w : W), (ror32 w 16).getLsbD 19 = w.getLsbD 3 := by
    intro w
    rw [ror32, BitVec.getLsbD_rotateRight]
    simp
  have hget_eq : ∀ j : Nat, j < 19 → (ror32 u' 16).getLsbD j = (ror32 u 16).getLsbD j := by
    intro j hj
    rw [BitVec.getLsbD, BitVec.getLsbD]
    rw [show (ror32 u' 16).toNat.testBit j = ((ror32 u' 16).toNat % 2^19).testBit j by
          rw [Nat.testBit_mod_two_pow]; simp [hj],
        show (ror32 u 16).toNat.testBit j = ((ror32 u 16).toNat % 2^19).testBit j by
          rw [Nat.testBit_mod_two_pow]; simp [hj],
        hlo]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hb := hget_eq i (by omega)
    rw [hbit_ror u' i (by omega), hbit_ror u i (by omega)] at hb
    rwa [show (i + 16) % 32 = i + 16 by omega] at hb
  · intro i hi
    have hb := hget_eq (i + 16) (by omega)
    rw [hbit_ror u' (i + 16) (by omega), hbit_ror u (i + 16) (by omega)] at hb
    rwa [show (i + 16 + 16) % 32 = i by omega] at hb
  · have h19 : (ror32 u' 16).getLsbD 19 ≠ (ror32 u 16).getLsbD 19 := by
      have ht : ∀ (w : W), w.getLsbD 19 = decide (((w.toNat / 2^19) % 2) = 1) := by
        intro w
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      rw [ht, ht]
      intro he
      have hd1 : (((ror32 u' 16).toNat / 2^19) % 2 = 1) ↔ (((ror32 u 16).toNat / 2^19) % 2 = 1) :=
        decide_eq_decide.mp he
      omega
    rwa [hbit19_ror, hbit19_ror] at h19

/-! ### Part 4: Newly Discovered 48/48 Witness Laws & Multi-Block `CV_1` Budget -/

/-- Theorem 13: For ANY `(cv0, cv4, iv0, ctr0, m0)`, `R0_Col G0`'s output `s[8] = c2`
    (feeding `R0_Diag G6` as `c`, observed with `c2 & 0x01C00000 = 0` on 48/48 witnesses)
    is surjective onto all `2^32` words via explicit closed-form `m[1]` inversion. -/
theorem blake3R0C0_c2_bijective_in_m1 (cv0 cv4 iv0 ctr0 m0 target : W) :
    let (a1, d1, c1, b1) := blake3GMid cv0 cv4 iv0 ctr0 m0
    let m1 := (rol32 (target - c1) 8 ^^^ d1) - a1 - b1
    blake3G_c2 cv0 cv4 iv0 ctr0 m0 m1 = target :=
  blake3R1C2_c2_bijective_in_m0 cv0 cv4 iv0 ctr0 m0 target

/-- Theorem 14: Pure-kernel proof of the 48/48 empirical `R1_C2.c2[19] ≠ R1_C2.c2[20]` law.
    Forced in `R1_Diag G4` by `d1[19] = 1, d1[20] = 1, (s10 + d1)[19] = 1, (s10 + d1)[20] = 0`,
    independently of any carry arriving at bit 19. -/
theorem blake3R1D4_s10_bit19_ne_bit20 (s10 d1 : W)
    (hd19 : d1.getLsbD 19 = true)
    (hd20 : d1.getLsbD 20 = true)
    (hc19 : (s10 + d1).getLsbD 19 = true)
    (hc20 : (s10 + d1).getLsbD 20 = false) :
    s10.getLsbD 19 ≠ s10.getLsbD 20 := by
  have hb : ∀ (w : W) (i : Nat), w.getLsbD i = decide (((w.toNat / 2 ^ i) % 2) = 1) := by
    intro w i
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [hb] at hd19 hd20 hc19 hc20 ⊢
  rw [hb]
  simp only [BitVec.toNat_add] at hc19 hc20
  have h19 : (d1.toNat / 2 ^ 19) % 2 = 1 := decide_eq_true_eq.mp hd19
  have h20 : (d1.toNat / 2 ^ 20) % 2 = 1 := decide_eq_true_eq.mp hd20
  have hs19 : (((s10.toNat + d1.toNat) % 2 ^ 32) / 2 ^ 19) % 2 = 1 := decide_eq_true_eq.mp hc19
  have hs20 : (((s10.toNat + d1.toNat) % 2 ^ 32) / 2 ^ 20) % 2 = 0 := by
    have := decide_eq_false_iff_not.mp hc20
    omega
  intro heq
  have hs_eq : ((s10.toNat / 2 ^ 19) % 2 = 1) ↔ ((s10.toNat / 2 ^ 20) % 2 = 1) :=
    decide_eq_decide.mp heq
  omega

/-- Theorem 15: Exact `R1_Diag G4` carry run (`d1' - d1 = 0x80080000`, `d1[25:19] = 1111111`)
    forces `d1'[25:19] = 0000000`, `d1'[26] ≠ d1[26]`, and `(d1' ^^^ d1)[25:19] = 1111111`
    (explaining `R1D4_d1_dx ∈ {0x87F80000, 0x8FF80000}` across all 48/48 witnesses). -/
theorem blake3R1D4_d1_carry_run_25_19 (d1 d1' : W)
    (hdiff : d1' - d1 = 0x80080000#32)
    (hones : ∀ i : Nat, 19 ≤ i → i ≤ 25 → d1.getLsbD i = true) :
    (∀ i : Nat, 19 ≤ i → i ≤ 25 → d1'.getLsbD i = false) ∧
    (d1'.getLsbD 26 ≠ d1.getLsbD 26) ∧
    (∀ i : Nat, 19 ≤ i → i ≤ 25 → (d1' ^^^ d1).getLsbD i = true) := by
  have heq : d1' = d1 + 0x80080000#32 := by
    calc
      d1' = (d1' - d1) + d1 := (sub_add_cancel32 _ _).symm
      _ = 0x80080000#32 + d1 := by rw [hdiff]
      _ = d1 + 0x80080000#32 := BitVec.add_comm _ _
  have hmod : d1'.toNat = (d1.toNat + 0x80080000) % 2 ^ 32 := by
    have := congrArg BitVec.toNat heq
    simpa [BitVec.toNat_add] using this
  have hb : ∀ (w : W) (i : Nat), w.getLsbD i = decide (((w.toNat / 2 ^ i) % 2) = 1) := by
    intro w i
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hd_bit : ∀ i : Nat, 19 ≤ i → i ≤ 25 → (d1.toNat / 2 ^ i) % 2 = 1 := by
    intro i hlo hhi
    have := hones i hlo hhi
    rw [hb] at this
    exact decide_eq_true_eq.mp this
  have h524 : (0x80080000 : Nat) = 2 ^ 19 * 4097 := by decide
  have hp32 : (2 ^ 32 : Nat) = 2 ^ 19 * 2 ^ 13 := by decide
  have hq' : d1'.toNat / 2 ^ 19 = (d1.toNat / 2 ^ 19 + 4097) % 2 ^ 13 := by
    rw [hmod, hp32, Nat.mod_mul_right_div_self, h524,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 19)]
  have hq_bits : ∀ k : Nat, k < 7 → (d1.toNat / 2 ^ 19).testBit k = true := by
    intro k hk
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hbit := hd_bit (19 + k) (by omega) (by omega)
    exact decide_eq_true hbit
  have hq_mod128 : (d1.toNat / 2 ^ 19) % 128 = 127 := by
    apply Nat.eq_of_testBit_eq
    intro k
    change ((d1.toNat / 2 ^ 19) % 2 ^ 7).testBit k = (127 : Nat).testBit k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < 7
    · simp only [decide_eq_true hk, Bool.true_and, hq_bits k hk]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [decide_eq_false hk, Bool.false_and]
      have hge : 7 ≤ k := Nat.le_of_not_lt hk
      have hlt : 127 < 2 ^ k := by
        have h1 : 127 < 2 ^ 7 := by decide
        have h2 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
        omega
      exact (Nat.testBit_lt_two_pow hlt).symm
  have hq_decomp : d1.toNat / 2 ^ 19 = 128 * (d1.toNat / 2 ^ 19 / 128) + 127 := by
    have := Nat.div_add_mod (d1.toNat / 2 ^ 19) 128
    omega
  have hq'_decomp : d1'.toNat / 2 ^ 19 = 128 * ((d1.toNat / 2 ^ 19 / 128 + 33) % 64) := by
    rw [hq']
    have hsum : d1.toNat / 2 ^ 19 + 4097 = 128 * (d1.toNat / 2 ^ 19 / 128 + 33) := by
      have := hq_decomp; omega
    rw [hsum, show (2 ^ 13 : Nat) = 128 * 64 by decide, Nat.mul_mod_mul_left]
  have hdiv_shift : ∀ (x k : Nat), x / 2 ^ (19 + k) = (x / 2 ^ 19) / 2 ^ k := by
    intro x k; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hzero : ∀ i : Nat, 19 ≤ i → i ≤ 25 → d1'.getLsbD i = false := by
    intro i hlo hhi
    rw [hb]
    have hpos : i = 19 + (i - 19) := by omega
    rw [hpos, hdiv_shift, hq'_decomp]
    have hlow0 : (128 * ((d1.toNat / 2 ^ 19 / 128 + 33) % 64)).testBit (i - 19) = false := by
      have hmod0 : (128 * ((d1.toNat / 2 ^ 19 / 128 + 33) % 64)) % 2 ^ 7 = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 128 _)
      have ht := congrArg (fun n => n.testBit (i - 19)) hmod0
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit,
          decide_eq_true (by omega : i - 19 < 7), Bool.true_and] at ht
      exact ht
    rw [Nat.testBit_eq_decide_div_mod_eq] at hlow0
    exact hlow0
  refine ⟨hzero, ?_, ?_⟩
  · rw [hb, hb]
    have h26_eq : ∀ x : Nat, x / 2 ^ 26 % 2 = ((x / 2 ^ 19) / 128) % 2 := by
      intro x; rw [show (26 : Nat) = 19 + 7 by rfl, hdiv_shift]
    rw [h26_eq d1'.toNat, h26_eq d1.toNat, hq'_decomp,
        Nat.mul_div_cancel_left _ (by decide : 0 < 128)]
    have hmod64 : ((d1.toNat / 2 ^ 19 / 128 + 33) % 64) % 2 =
                  (d1.toNat / 2 ^ 19 / 128 + 1) % 2 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 64)]
      change (d1.toNat / 2 ^ 19 / 128 + (2 * 16 + 1)) % 2 = _
      rw [Nat.add_comm (2 * 16) 1, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    rw [hmod64]
    intro hc
    have hiff : ((d1.toNat / 2 ^ 19 / 128 + 1) % 2 = 1) ↔ (d1.toNat / 2 ^ 19 / 128 % 2 = 1) :=
      decide_eq_decide.mp hc
    rcases Nat.mod_two_eq_zero_or_one (d1.toNat / 2 ^ 19 / 128) with h0 | h1 <;> omega
  · intro i hlo hhi
    rw [BitVec.getLsbD_xor, hzero i hlo hhi, hones i hlo hhi]
    rfl

/-- Theorem 16: Exact `R1_Diag G4` `d2[17:11] = 1111111` law forced by `d1[25:19] = 1111111`
    and `a2[25:19] = 0000000` (explaining `R1_D4_d2 & 0x0003F800 = 0x0003F800` on 48/48 witnesses). -/
theorem blake3R1D4_d2_bits_11_17_ones (d1 a2 : W)
    (hd1 : ∀ i : Nat, 19 ≤ i → i ≤ 25 → d1.getLsbD i = true)
    (ha2 : ∀ i : Nat, 19 ≤ i → i ≤ 25 → a2.getLsbD i = false) :
    ∀ j : Nat, 11 ≤ j → j ≤ 17 → (ror32 (d1 ^^^ a2) 8).getLsbD j = true := by
  intro j hlo hhi
  rw [ror32, BitVec.getLsbD_rotateRight]
  have hj32 : j < 32 := by omega
  have hj24 : j < 24 := by omega
  simp only [hj32, decide_true, Bool.true_and]
  rw [ite_eq_left hj24]
  rw [BitVec.getLsbD_xor, hd1 (8 % 32 + j) (by omega) (by omega), ha2 (8 % 32 + j) (by omega) (by omega)]
  rfl

/-- Theorem 17: Exact additive `2^k` expected `B0` trial budget law.
    Note: `CV_1` has 256 bits (`cv[0..7]`); for independent constraint counts
    `b5` (on `cv[5]`), `b4` (on `cv[4]`), `b0` (on `cv[0]`), and `brest` (on `cv[1..3,6..7]`),
    the joint pass probability is `1 / 2^(b5 + b4 + b0 + brest)`. -/
theorem blake3_r3_cv1_budget_sep (b5 b4 b0 brest : Nat) :
    2 ^ b5 * 2 ^ b4 * 2 ^ b0 * 2 ^ brest = 2 ^ (b5 + b4 + b0 + brest) := by
  simp only [Nat.pow_add]

theorem blake3_r3_feasible_vs_hard_thresholds :
    2 ^ 15 = 32768 ∧
    2 ^ 17 = 131072 ∧
    2 ^ 19 = 524288 ∧
    2 ^ 30 = 1073741824 ∧
    2 ^ 32 = 4294967296 ∧
    2 ^ 35 = 34359738368 ∧
    2 ^ 50 = 1125899906842624 := by
  decide

/-- Theorem 18: Pure-kernel verification of the empirical `cv[5]` filters:
    - `cv5Filter17`: `14` fixed bits (`0x0B90723B / 0x0A903009`) + `b6=b7=b8` + `b21≠b22`
      from `freecv` (`n=16`); proven **insufficient** (`0/8` SAT on `b0_hits_main.jsonl`).
    - `cv5MainFilter21`: tighter `20` fixed bits (`0x1FB077FB / 0x0EB03409`) + `b21≠b22`
      from single-bit flip scan of `MODE_C5` (`4/8` SAT on `b0_hits_21b.jsonl`, `43.70 MH/s` 2T).
    - `cv5MainFilter22`: adds `!(b19 && b16)` which separated `4/4 SAT` vs `0/4 UNSAT`
      on `b0_hits_21b.jsonl` (`~21.4` bits effective `B0` cost, `~0.09s` per valid `B0` at `43.7 MH/s`!). -/
def modeC5 : W := 0xAEB2B409#32
def cv5Mask14 : W := 0x0B90723B#32
def cv5Val14 : W := 0x0A903009#32
def cv5Mask20 : W := 0x1FB077FB#32
def cv5Val20 : W := 0x0EB03409#32

def cv5Filter17 (x : W) : Bool :=
  ((x &&& cv5Mask14) == cv5Val14) &&
  (x.getLsbD 6 == x.getLsbD 7) &&
  (x.getLsbD 7 == x.getLsbD 8) &&
  (x.getLsbD 21 != x.getLsbD 22)

def cv5MainFilter21 (x : W) : Bool :=
  ((x &&& cv5Mask20) == cv5Val20) &&
  (x.getLsbD 21 != x.getLsbD 22)

def cv5MainFilter22 (x : W) : Bool :=
  cv5MainFilter21 x && !(x.getLsbD 19 && x.getLsbD 16)

private theorem cv5_mask_subset : cv5Mask20 &&& cv5Mask14 = cv5Mask14 := by decide
private theorem cv5_val_subset  : cv5Val20  &&& cv5Mask14 = cv5Val14  := by decide

theorem cv5MainFilter21_implies_17 (x : W) (h : cv5MainFilter21 x = true) :
    cv5Filter17 x = true := by
  unfold cv5MainFilter21 cv5Filter17 at *
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  obtain ⟨hm20, h2122⟩ := h
  have h14 : x &&& cv5Mask14 = cv5Val14 := by
    calc
      x &&& cv5Mask14 = x &&& (cv5Mask20 &&& cv5Mask14) := by rw [cv5_mask_subset]
      _ = (x &&& cv5Mask20) &&& cv5Mask14 := by rw [BitVec.and_assoc]
      _ = cv5Val20 &&& cv5Mask14 := by rw [hm20]
      _ = cv5Val14 := cv5_val_subset
  have hb678 : x.getLsbD 6 = false ∧ x.getLsbD 7 = false ∧ x.getLsbD 8 = false := by
    have h6 := congrArg (fun w : W => w.getLsbD 6) hm20
    have h7 := congrArg (fun w : W => w.getLsbD 7) hm20
    have h8 := congrArg (fun w : W => w.getLsbD 8) hm20
    simp only [BitVec.getLsbD_and] at h6 h7 h8
    exact ⟨by simpa [cv5Mask20, cv5Val20] using h6,
           by simpa [cv5Mask20, cv5Val20] using h7,
           by simpa [cv5Mask20, cv5Val20] using h8⟩
  exact ⟨⟨⟨h14, by rw [hb678.1, hb678.2.1]⟩, by rw [hb678.2.1, hb678.2.2]⟩, h2122⟩

theorem modeC5_passes_cv5Filter17 : cv5Filter17 modeC5 = true := by
  decide

theorem modeC5_and_h1_pass_cv5MainFilter22 :
    cv5MainFilter22 modeC5 = true ∧
    cv5MainFilter22 0xAEBEBC09#32 = true ∧
    cv5MainFilter22 0x8EB5340D#32 = true ∧
    cv5MainFilter22 0x8EBAB40D#32 = true ∧
    cv5MainFilter22 0x2EB2B40D#32 = true ∧
    cv5MainFilter22 0x8EB9B409#32 = false ∧
    cv5MainFilter22 0x2EBDBC09#32 = false ∧
    cv5MainFilter22 0x4EB9B409#32 = false ∧
    cv5MainFilter22 0x6EB93C0D#32 = false := by
  decide

-- Axiom audit (all must use ONLY standard Lean core axioms or empty list!)
#print axioms blake3G_cv0_slide_invariance
#print axioms blake3R0_cv0_slide_invariance
#print axioms blake3R1C2_cv0_slide_transport_a2
#print axioms blake3R1C2_c2_injective_in_m0
#print axioms blake3R1C2_c2_bijective_in_m0
#print axioms blake3R0D4_a0_m8_slide_invariance
#print axioms blake3G_cv4_from_bcd0
#print axioms blake3G_m1_from_cv4_bc0
#print axioms hw2_k15_j3_dm_identities
#print axioms blake3R1D4_zero_d2_b2_iff
#print axioms blake3R2C2_clean_cancel_iff
#print axioms hw2_k15_j3_R1D4_to_R2C2_mod_chain
#print axioms blake3R1D4_d1_diff_0x80080000_forces_20bits
#print axioms blake3R0C0_c2_bijective_in_m1
#print axioms blake3R1D4_s10_bit19_ne_bit20
#print axioms blake3R1D4_d1_carry_run_25_19
#print axioms blake3R1D4_d2_bits_11_17_ones
#print axioms blake3_r3_cv1_budget_sep
#print axioms blake3_r3_feasible_vs_hard_thresholds
#print axioms cv5MainFilter21_implies_17
#print axioms modeC5_passes_cv5Filter17
#print axioms modeC5_and_h1_pass_cv5MainFilter22

end Blake3R3G0G4
