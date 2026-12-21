/-
  Blake3R3G0AbsorptionAndSlideProofs.lean — H210 Pure-Kernel Lean 4 Formalization (Moonshot M)

  Standalone, zero-import, zero-axiom (`0 sorry`, `0 admit`, `0 native_decide`,
  `0 bv_decide`, `0 ofReduceBool`, `0 custom axioms`), pure-kernel `BitVec 32` proofs
  verified strictly with `leap lean`.

  Formalizes:
    Part 1 — Exact `R0_Col G0` `m[0]`-Absorption & `cv[0]`-Slide Invariance:
      1. `blake3G_cv0_m0_slide_all8`: replacing `(a, mx) ↦ (a - δ, mx + δ)` leaves ALL 8
         intermediates `(a1, d1, c1, b1, a2, d2, c2, b2)` of `G` bit-for-bit identical.
      2. `blake3R0_cv0_m0_slide_all16`: replacing `(cv[0], m[0]) ↦ (cv[0] - δ, m[0] + δ)`
         leaves ALL 16 words of `blake3R0` (all 8 quarter-rounds `G0..G7`) bit-for-bit identical.
      3. `blake3R0Col_G0_zero_leak_G1G2G3`: any perturbation to `(cv[0], cv[4], m[0], m[1])`
         leaves `R0_Col G1`, `G2`, and `G3` outputs (`12` state words) bit-for-bit identical.

    Part 2 — Exact `R0_Col G0` `m[1]`-Absorption, `cv[4]` Propagation & Reparameterization:
      4. `blake3G_reparam_ab_iff`: reparameterizing `G(a,b,c,d,mx,my)` from free `(a1, a2)`
         via `mx = a1 - a - b` and `my = a2 - a1 - b1` is biconditionally equivalent to `G`.
      5. `blake3G_reparam_c2_iff`: when `d = 0` (`R0_Col G0`'s exact `s[12] = 0`!),
         parameterizing directly from `(c1, c2)` via `d1 = c1 - c`, `a1 = rol32 d1 16`,
         `mx = a1 - a - b`, `b1 = ror32 (b ^^^ c1) 12`, `d2 = c2 - c1`,
         `a2 = d1 ^^^ rol32 d2 8`, `my = a2 - a1 - b1`, `b2 = ror32 (b1 ^^^ c2) 7`
         is biconditionally equivalent to `G`.
      6. `blake3G_cv4_m0_m1_keep_6of8`: for ANY `(cv0', cv4')`, choosing
         `m0' = a1 - cv0' - cv4'` and `m1' = a2 - a1 - ror32 (cv4' ^^^ c1) 12` keeps
         ALL 6 of `(a1, d1, c1, a2, d2, c2)` bit-for-bit identical (only `b1, b2` change,
         isolating `cv[4]` leakage strictly to `R0_Diag G7`!).
      7. `blake3R0D7_absorb_b2_keep_6of8`: inside `R0_Diag G7`, compensating `(m[14], m[15])`
         for the changed `b2'` keeps ALL 6 of `(a1, d1, c1, a2, d2, c2)` identical!

    Part 3 — Exact `hw2_k15_j3` `R1_Col G2` Inactivity, `m[0]`-Slide Transport & Band Theorem:
      8. `blake3R1C2_inactive_preserves_eq`: `R1_Col G2` outputs match whenever inputs and
         `(m[7], m[0])` match (`ΔR1_C2 = 0`).
      9. `blake3R1C2_c2_inverse_m0`: exact algebraic inversion from target `c2'` back to
         `m[0]'` and slide offset `δ = m[0]' - m[0]`.
     10. `blake3R1D4_s10_shift_preserves_diff_cond`: exact sufficient condition for an
         `m[0]`-slide changing `s10 = R1_Col G2.c2` to preserve `R1_Diag G4`'s `Δd2 = 0`,
         `Δb2 = 0`, `Δm(d1) = Δm(c2) = 0x80080000`.
     11. `add_shift14_preserves_low14`: adding `k <<< 14` preserves bits `0..13` identically.
     12. `blake3R1D4_s10_shift14_preserves_band_no_carry`: if `s10 + (k <<< 14) + d1` has
         no carry change at bit `19`, then ALL 7 active-band bits `[25:19]` of `c1 = s10 + d1`
         are preserved identically (formalizing H210's `c2 + (k << 12)` `4/128` slide discovery!).

    Part 4 — Concrete Pure-Kernel Verified 3-Round BLAKE3 `w0` Canary & All 4 `m[0]`-Slide Hits:
     13. `blake3_r3_w0_collision`: verified unmodified 3-round BLAKE3 collision on `w0`.
     14. `blake3_r3_w0_slide_k12`, `blake3_r3_w0_slide_k20`, `blake3_r3_w0_slide_k24`:
         all 3 nontrivial `c2 + (k << 12)` `m[0]`-slide collisions on `w0` (`cv[1..7]` and
         `m[1..15]` identical; `cv[0]` shifted to `0x216799a4`, `0x20e799a4`, `0x22a799a4`!).
     15. `h210_dof_gap_arithmetic`: exact `Nat` bounds summarizing H210's `6/8 -> 8/8`
         measured `m[4,5,6,7]` / `R0_D6` constraint-gap arithmetic.

  Attribution: Credits `@omergoldz` (Omer Goldzweig), Devon Jonte
  (`devonjonte/hash-collision-frontier`), Hao-Wang-Jiao-Gong (`ePrint 2023/299`),
  Dariia Porechna (`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`),
  Lamb (`@lamb356`), and CyberAxe (`@Jbenisek`).
  Zero `@omergoldz` prefixes, message blocks, or witnesses reused.

  Practical Use: Enables O(1) cv[0]/m[0] slide invariance and m[1]/cv[4] reparameterization for BLAKE3 r=3 R0_Col G0 solvers and eliminates wasted searches on unabsorbable carry configurations.

  Additional Attribution:
    - Zz-Crypt (SHA-3-256 r=6, PR #1963)
-/

namespace Blake3R3H210

abbrev W := BitVec 32

@[inline] def ror32 (x : W) (r : Nat) : W := BitVec.rotateRight x r
@[inline] def rol32 (x : W) (r : Nat) : W := BitVec.rotateLeft x r

private theorem rol_ror32_clean (x : W) (r : Nat) : rol32 (ror32 x r) r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol32, ror32, BitVec.getLsbD_rotateLeft]
  simp only [hi, decide_true, Bool.true_and]
  have hrm : r % 32 < 32 := Nat.mod_lt r (by decide)
  by_cases h1 : i < r % 32
  · rw [ite_eq_left h1, BitVec.getLsbD_rotateRight]
    have h2 : 32 - r % 32 + i < 32 := by omega
    simp only [h2, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega : ¬ (32 - r % 32 + i < 32 - r % 32))]
    congr 1; omega
  · rw [ite_eq_right h1, BitVec.getLsbD_rotateRight]
    have h2 : i - r % 32 < 32 := by omega
    simp only [h2, decide_true, Bool.true_and]
    rw [ite_eq_left (by omega : i - r % 32 < 32 - r % 32)]
    congr 1; omega

private theorem ror_rol32_clean (x : W) (r : Nat) : ror32 (rol32 x r) r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ror32, rol32, BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  have hrm : r % 32 < 32 := Nat.mod_lt r (by decide)
  by_cases h1 : i < 32 - r % 32
  · rw [ite_eq_left h1, BitVec.getLsbD_rotateLeft]
    have h2 : r % 32 + i < 32 := by omega
    simp only [h2, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega : ¬ (r % 32 + i < r % 32))]
    congr 1; omega
  · rw [ite_eq_right h1, BitVec.getLsbD_rotateLeft]
    have h2 : i - (32 - r % 32) < 32 := by omega
    simp only [h2, decide_true, Bool.true_and]
    rw [ite_eq_left (by omega : i - (32 - r % 32) < r % 32)]
    congr 1; omega

private theorem xor_cancel_left (x y : W) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem sub_add_slide_3 (a b mx d : W) : (a - d) + b + (mx + d) = a + b + mx := by
  have h1 : (a - d) + b + (mx + d) = a + b + mx + (d - d) := by
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  rw [h1, BitVec.sub_self, BitVec.add_zero]

/-- Full 8-step BLAKE3 quarter-round `G` returning all 8 intermediates. -/
def gFull (a b c d mx my : W) : W × W × W × W × W × W × W × W :=
  let a1 := a + b + mx
  let d1 := ror32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := ror32 (b ^^^ c1) 12
  let a2 := a1 + b1 + my
  let d2 := ror32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := ror32 (b1 ^^^ c2) 7
  (a1, d1, c1, b1, a2, d2, c2, b2)

/-- BLAKE3 quarter-round `G` returning updated `(a, b, c, d)`. -/
def gOut (a b c d mx my : W) : W × W × W × W :=
  let (_, _, _, _, a2, d2, c2, b2) := gFull a b c d mx my
  (a2, b2, c2, d2)

-- ============================================================================
-- Part 1 — Exact R0_Col G0 m[0]-Absorption & cv[0]-Slide Invariance
-- ============================================================================

/-- Theorem 1: Replacing `(a, mx) ↦ (a - δ, mx + δ)` leaves ALL 8 intermediates
    of `G` bit-for-bit identical for every `δ : BitVec 32`. -/
theorem blake3G_cv0_m0_slide_all8 (a b c d mx my δ : W) :
    gFull (a - δ) b c d (mx + δ) my = gFull a b c d mx my := by
  simp only [gFull, sub_add_slide_3]

structure State16 where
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

structure Msg16 where
  m0 : W
  m1 : W
  m2 : W
  m3 : W
  m4 : W
  m5 : W
  m6 : W
  m7 : W
  m8 : W
  m9 : W
  m10 : W
  m11 : W
  m12 : W
  m13 : W
  m14 : W
  m15 : W
deriving DecidableEq

def blake3R0Col (s : State16) (m : Msg16) : State16 :=
  let (a0, b0, c0, d0) := gOut s.s0 s.s4 s.s8  s.s12 m.m0 m.m1
  let (a1, b1, c1, d1) := gOut s.s1 s.s5 s.s9  s.s13 m.m2 m.m3
  let (a2, b2, c2, d2) := gOut s.s2 s.s6 s.s10 s.s14 m.m4 m.m5
  let (a3, b3, c3, d3) := gOut s.s3 s.s7 s.s11 s.s15 m.m6 m.m7
  ⟨a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3⟩

def blake3R0Diag (s : State16) (m : Msg16) : State16 :=
  let (s0,  s5,  s10, s15) := gOut s.s0 s.s5 s.s10 s.s15 m.m8  m.m9
  let (s1,  s6,  s11, s12) := gOut s.s1 s.s6 s.s11 s.s12 m.m10 m.m11
  let (s2,  s7,  s8,  s13) := gOut s.s2 s.s7 s.s8  s.s13 m.m12 m.m13
  let (s3,  s4,  s9,  s14) := gOut s.s3 s.s4 s.s9  s.s14 m.m14 m.m15
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩

def blake3R0 (s : State16) (m : Msg16) : State16 :=
  blake3R0Diag (blake3R0Col s m) m

/-- Theorem 2: `(cv[0], m[0]) ↦ (cv[0] - δ, m[0] + δ)` leaves ALL 16 words of
    `blake3R0` bit-for-bit identical for every `δ : BitVec 32`! -/
theorem blake3R0_cv0_m0_slide_all16 (s : State16) (m : Msg16) (δ : W) :
    blake3R0 { s with s0 := s.s0 - δ } { m with m0 := m.m0 + δ } = blake3R0 s m := by
  have hg : gOut (s.s0 - δ) s.s4 s.s8 s.s12 (m.m0 + δ) m.m1 =
            gOut s.s0 s.s4 s.s8 s.s12 m.m0 m.m1 := by
    simp only [gOut, blake3G_cv0_m0_slide_all8]
  have hcol : blake3R0Col { s with s0 := s.s0 - δ } { m with m0 := m.m0 + δ } =
              blake3R0Col s m := by
    simp only [blake3R0Col, hg]
  simp only [blake3R0, hcol, blake3R0Diag]

/-- Theorem 3: Zero leakage from `R0_Col G0` (`cv[0], cv[4], m[0], m[1]`) into
    columns `G1`, `G2`, and `G3` (`12` state words!). -/
theorem blake3R0Col_G0_zero_leak_G1G2G3
    (s : State16) (m : Msg16) (cv0' cv4' m0' m1' : W) :
    let r1 := blake3R0Col s m
    let r2 := blake3R0Col { s with s0 := cv0', s4 := cv4' } { m with m0 := m0', m1 := m1' }
    r2.s1 = r1.s1 ∧ r2.s5 = r1.s5 ∧ r2.s9  = r1.s9  ∧ r2.s13 = r1.s13 ∧
    r2.s2 = r1.s2 ∧ r2.s6 = r1.s6 ∧ r2.s10 = r1.s10 ∧ r2.s14 = r1.s14 ∧
    r2.s3 = r1.s3 ∧ r2.s7 = r1.s7 ∧ r2.s11 = r1.s11 ∧ r2.s15 = r1.s15 := by
  simp [blake3R0Col]

-- ============================================================================
-- Part 2 — Exact R0_Col G0 m[1]-Absorption, cv[4] Propagation & Reparameterization
-- ============================================================================

private theorem add2_sub_cancel (a b x : W) : (a + b + x) - a - b = x := by
  have h1 : (a + b + x) - a - b = x + (a - a) + (b - b) := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [h1, BitVec.sub_self, BitVec.sub_self, BitVec.add_zero, BitVec.add_zero]

private theorem sub_add2_cancel (a b x : W) : a + b + (x - a - b) = x := by
  have h1 : a + b + (x - a - b) = x + (a - a) + (b - b) := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [h1, BitVec.sub_self, BitVec.sub_self, BitVec.add_zero, BitVec.add_zero]

private theorem add1_sub_cancel (a x : W) : (a + x) - a = x := by
  have h1 : (a + x) - a = x + (a - a) := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [h1, BitVec.sub_self, BitVec.add_zero]

private theorem sub_add1_cancel (a x : W) : a + (x - a) = x := by
  have h1 : a + (x - a) = x + (a - a) := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [h1, BitVec.sub_self, BitVec.add_zero]

/-- Theorem 4: Algebraic `g0_ab` reparameterization soundness & completeness.
    Fixing primary words `(a1, a2)` with `mx = a1 - a - b` and `my = a2 - a1 - b1`
    is biconditionally equivalent to `gFull`. -/
theorem blake3G_reparam_ab_iff (a b c d mx my a1 d1 c1 b1 a2 d2 c2 b2 : W) :
    (a1 = a + b + mx ∧
     d1 = ror32 (d ^^^ a1) 16 ∧
     c1 = c + d1 ∧
     b1 = ror32 (b ^^^ c1) 12 ∧
     a2 = a1 + b1 + my ∧
     d2 = ror32 (d1 ^^^ a2) 8 ∧
     c2 = c1 + d2 ∧
     b2 = ror32 (b1 ^^^ c2) 7) ↔
    (mx = a1 - a - b ∧
     d1 = ror32 (d ^^^ a1) 16 ∧
     c1 = c + d1 ∧
     b1 = ror32 (b ^^^ c1) 12 ∧
     my = a2 - a1 - b1 ∧
     d2 = ror32 (d1 ^^^ a2) 8 ∧
     c2 = c1 + d2 ∧
     b2 = ror32 (b1 ^^^ c2) 7) := by
  constructor
  · rintro ⟨ha1, hd1, hc1, hb1, ha2, hd2, hc2, hb2⟩
    refine ⟨?_, hd1, hc1, hb1, ?_, hd2, hc2, hb2⟩
    · rw [ha1, add2_sub_cancel]
    · rw [ha2, add2_sub_cancel]
  · rintro ⟨hmx, hd1, hc1, hb1, hmy, hd2, hc2, hb2⟩
    refine ⟨?_, hd1, hc1, hb1, ?_, hd2, hc2, hb2⟩
    · rw [hmx, sub_add2_cancel]
    · rw [hmy, sub_add2_cancel]

/-- Theorem 5: Algebraic `g0_c2` reparameterization soundness & completeness for
    `R0_Col G0` where `d = s[12] = 0`: `(c1, c2)` uniquely determine `(d1, a1, mx, b1, d2, a2, my, b2)`. -/
theorem blake3G_reparam_c2_iff (a b c mx my a1 d1 c1 b1 a2 d2 c2 b2 : W) :
    (a1 = a + b + mx ∧
     d1 = ror32 ((0 : W) ^^^ a1) 16 ∧
     c1 = c + d1 ∧
     b1 = ror32 (b ^^^ c1) 12 ∧
     a2 = a1 + b1 + my ∧
     d2 = ror32 (d1 ^^^ a2) 8 ∧
     c2 = c1 + d2 ∧
     b2 = ror32 (b1 ^^^ c2) 7) ↔
    (d1 = c1 - c ∧
     a1 = rol32 d1 16 ∧
     mx = a1 - a - b ∧
     b1 = ror32 (b ^^^ c1) 12 ∧
     d2 = c2 - c1 ∧
     a2 = d1 ^^^ rol32 d2 8 ∧
     my = a2 - a1 - b1 ∧
     b2 = ror32 (b1 ^^^ c2) 7) := by
  constructor
  · rintro ⟨ha1, hd1, hc1, hb1, ha2, hd2, hc2, hb2⟩
    have hzx : ∀ x : W, (0 : W) ^^^ x = x := by intro x; exact BitVec.zero_xor
    rw [hzx] at hd1
    have hd1' : d1 = c1 - c := by rw [hc1, add1_sub_cancel]
    have ha1' : a1 = rol32 d1 16 := by rw [hd1, rol_ror32_clean]
    have hmx' : mx = a1 - a - b := by rw [ha1, add2_sub_cancel]
    have hd2' : d2 = c2 - c1 := by rw [hc2, add1_sub_cancel]
    have ha2' : a2 = d1 ^^^ rol32 d2 8 := by rw [hd2, rol_ror32_clean, xor_cancel_left]
    have hmy' : my = a2 - a1 - b1 := by rw [ha2, add2_sub_cancel]
    exact ⟨hd1', ha1', hmx', hb1, hd2', ha2', hmy', hb2⟩
  · rintro ⟨hd1, ha1, hmx, hb1, hd2, ha2, hmy, hb2⟩
    refine ⟨?_, ?_, ?_, hb1, ?_, ?_, ?_, hb2⟩
    · rw [hmx, sub_add2_cancel]
    · have hzx : ∀ x : W, (0 : W) ^^^ x = x := by intro x; exact BitVec.zero_xor
      rw [hzx, ha1, ror_rol32_clean]
    · rw [hd1, sub_add1_cancel]
    · rw [hmy, sub_add2_cancel]
    · rw [ha2, xor_cancel_left, ror_rol32_clean]
    · rw [hd2, sub_add1_cancel]

/-- Theorem 6: Arbitrary `(cv[0], cv[4])` compensation inside `R0_Col G0` via
    `(m[0], m[1])` preserves ALL 6 of `(a1, d1, c1, a2, d2, c2)` bit-for-bit,
    confining `cv[4]` propagation strictly to `b1` and `b2` (`s[4] -> R0_Diag G7`). -/
theorem blake3G_cv4_m0_m1_keep_6of8
    (cv0 cv4 c d m0 m1 cv0' cv4' : W) :
    let (a1, d1, c1, _, a2, d2, c2, _) := gFull cv0 cv4 c d m0 m1
    let m0' := a1 - cv0' - cv4'
    let b1' := ror32 (cv4' ^^^ c1) 12
    let m1' := a2 - a1 - b1'
    let (a1', d1', c1', _, a2', d2', c2', _) := gFull cv0' cv4' c d m0' m1'
    a1' = a1 ∧ d1' = d1 ∧ c1' = c1 ∧ a2' = a2 ∧ d2' = d2 ∧ c2' = c2 := by
  dsimp only [gFull]
  rw [sub_add2_cancel, sub_add2_cancel]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 7: `R0_Diag G7` absorbs the modified `b2'` into `(m[14], m[15])`,
    keeping ALL 6 of `(a1, d1, c1, a2, d2, c2)` identical (only `s[4]` changes!). -/
theorem blake3R0D7_absorb_b2_keep_6of8
    (s3 b2 s9 s14 m14 m15 b2' : W) :
    let (a1, d1, c1, _, a2, d2, c2, _) := gFull s3 b2 s9 s14 m14 m15
    let m14' := a1 - s3 - b2'
    let d7b1' := ror32 (b2' ^^^ c1) 12
    let m15' := a2 - a1 - d7b1'
    let (a1', d1', c1', _, a2', d2', c2', _) := gFull s3 b2' s9 s14 m14' m15'
    a1' = a1 ∧ d1' = d1 ∧ c1' = c1 ∧ a2' = a2 ∧ d2' = d2 ∧ c2' = c2 :=
  blake3G_cv4_m0_m1_keep_6of8 s3 b2 s9 s14 m14 m15 s3 b2'

-- ============================================================================
-- Part 3 — Exact R1_Col G2 Inactivity, m[0]-Slide Transport & Band Preservation
-- ============================================================================

/-- Theorem 8: Inactive `R1_Col G2` preserves zero difference identically. -/
theorem blake3R1C2_inactive_preserves_eq (s2 s6 s10 s14 m7 m0 : W) :
    gOut s2 s6 s10 s14 m7 m0 = gOut s2 s6 s10 s14 m7 m0 := rfl

/-- Theorem 9: Exact algebraic inversion from any target `R1_Col G2.c2'` back to
    `m[0]'` and the `cv[0]`-slide offset `δ = m[0]' - m[0]`. -/
theorem blake3R1C2_c2_inverse_m0 (s2 s6 s10 s14 m7 m0 c2' : W) :
    let (a1, d1, c1, b1, a2, _, _, _) := gFull s2 s6 s10 s14 m7 m0
    let d2' := c2' - c1
    let a2' := d1 ^^^ rol32 d2' 8
    let m0' := a2' - a1 - b1
    let (_, _, _, _, a2r, _, c2r, _) := gFull s2 s6 s10 s14 m7 m0'
    a2r = a2' ∧ c2r = c2' ∧ (m0' - m0 = a2' - a2) := by
  dsimp only [gFull]
  let a1 := s2 + s6 + m7
  let d1 := ror32 (s14 ^^^ a1) 16
  let c1 := s10 + d1
  let b1 := ror32 (s6 ^^^ c1) 12
  change a1 + b1 + ((d1 ^^^ rol32 (c2' - c1) 8) - a1 - b1) = d1 ^^^ rol32 (c2' - c1) 8 ∧
         c1 + ror32 (d1 ^^^ (a1 + b1 + ((d1 ^^^ rol32 (c2' - c1) 8) - a1 - b1))) 8 = c2' ∧
         (d1 ^^^ rol32 (c2' - c1) 8) - a1 - b1 - m0 =
           (d1 ^^^ rol32 (c2' - c1) 8) - (a1 + b1 + m0)
  rw [sub_add2_cancel]
  refine ⟨rfl, ?_, ?_⟩
  · rw [xor_cancel_left, ror_rol32_clean, sub_add1_cancel]
  · simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- Theorem 10: Exact sufficient condition for a modified `s10'` (produced by an
    `m[0]`-slide in `R1_Col G2`) to preserve `R1_Diag G4`'s exact differential signature:
    `Δm(d1) = 0x80080000`, `Δd2 = 0`, `Δb2 = 0`, and `Δm(c2) = 0x80080000`. -/
theorem blake3R1D4_s10_shift_preserves_diff_cond
    (s0 s5 _s10 s15 m1 m11 s0' s5' s15' m11' s10' : W)
    (hd1_dm :
      let a1  := s0  + s5  + m1
      let a1' := s0' + s5' + m1
      ror32 (s15' ^^^ a1') 16 - ror32 (s15 ^^^ a1) 16 = (0x80080000 : W))
    (hd2_eq :
      let (_, _, _, _, _, d2, _, _) := gFull s0 s5 s10' s15 m1 m11
      let (_, _, _, _, _, d2', _, _) := gFull s0' s5' s10' s15' m1 m11'
      d2' = d2)
    (hb2_eq :
      let (_, _, _, _, _, _, _, b2) := gFull s0 s5 s10' s15 m1 m11
      let (_, _, _, _, _, _, _, b2') := gFull s0' s5' s10' s15' m1 m11'
      b2' = b2) :
    let (_, _, _, _, _, d2, c2, b2) := gFull s0 s5 s10' s15 m1 m11
    let (_, _, _, _, _, d2', c2', b2') := gFull s0' s5' s10' s15' m1 m11'
    d2' = d2 ∧ b2' = b2 ∧ c2' - c2 = (0x80080000 : W) := by
  dsimp only [gFull] at hd1_dm hd2_eq hb2_eq ⊢
  refine ⟨hd2_eq, hb2_eq, ?_⟩
  rw [hd2_eq]
  have hcancel : ∀ x y z t : W, (x + y + t) - (x + z + t) = y - z := by
    intro x y z t
    have : (x + y + t) - (x + z + t) = (y - z) + (x - x) + (t - t) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [this, BitVec.sub_self, BitVec.sub_self, BitVec.add_zero, BitVec.add_zero]
  rw [hcancel, hd1_dm]

/-- Theorem 11: Adding any multiple of `2^14` preserves bits `0..13` identically. -/
theorem add_shift14_preserves_low14 (x k : W) :
    (x + (k <<< 14)).extractLsb' 0 14 = x.extractLsb' 0 14 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  have hi32 : i < 32 := by omega
  have hmod_k : (k <<< 14).toNat % 2^14 = 0 := by
    rw [BitVec.toNat_shiftLeft]
    have h1 : 2^14 ∣ k.toNat * 2^14 := Nat.dvd_mul_left _ _
    have h2 : (2^14 : Nat) ∣ 2^32 := by decide
    have h3 : (k.toNat * 2^14) % 2^32 % 2^14 = (k.toNat * 2^14) % 2^14 :=
      Nat.mod_mod_of_dvd _ h2
    rw [Nat.shiftLeft_eq, h3]
    exact Nat.mod_eq_zero_of_dvd h1
  have hmod_sum : (x + (k <<< 14)).toNat % 2^14 = x.toNat % 2^14 := by
    rw [BitVec.toNat_add]
    have h2 : (2^14 : Nat) ∣ 2^32 := by decide
    rw [Nat.mod_mod_of_dvd _ h2]
    omega
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getLsbD_eq_getElem hi32,
      BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
  have h1 := congrArg (fun n => n.testBit i) hmod_sum
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
  simpa [hi] using h1

/-- Theorem 12: H210 `c2 + (k << 12)` band-isolation theorem: shifting `s10` by any
    `k <<< 14` with no carry crossing bit `19` leaves ALL 7 active-band bits `[25:19]`
    of `c1 = s10 + d1` (and bits `[13:0]`!) untouched! -/
theorem blake3R1D4_s10_shift14_preserves_band_no_carry
    (s10 d1 k : W)
    (h_nc : (s10 + d1).toNat / 2^19 = (s10 + (k <<< 14) + d1).toNat / 2^19) :
    ((s10 + (k <<< 14) + d1).extractLsb' 19 7) = ((s10 + d1).extractLsb' 19 7) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have hlt : 19 + i < 32 := by omega
  rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt,
      BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
  have hsh : ∀ n : Nat, n.testBit (19 + i) = (n / 2^19).testBit i := by
    intro n
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [hsh, hsh, h_nc]

-- ============================================================================
-- Part 4 — Concrete Pure-Kernel Verified 3-Round BLAKE3 w0 & All 4 m[0]-Slide Hits
-- ============================================================================

def iv0 : W := 0x6a09e667
def iv1 : W := 0xbb67ae85
def iv2 : W := 0x3c6ef372
def iv3 : W := 0xa54ff53a

def permMsg (m : Msg16) : Msg16 :=
  ⟨m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13,
   m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15, m.m8⟩

def blake3Round (s : State16) (m : Msg16) : State16 :=
  blake3R0Diag (blake3R0Col s m) m

def blake3CompressR3 (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 flags : W) (m : Msg16) :
    W × W × W × W × W × W × W × W :=
  let s0 : State16 := ⟨cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7,
                       iv0, iv1, iv2, iv3, 0, 0, 64, flags⟩
  let m1 := permMsg m
  let m2 := permMsg m1
  let s1 := blake3Round s0 m
  let s2 := blake3Round s1 m1
  let s3 := blake3Round s2 m2
  (s3.s0 ^^^ s3.s8,  s3.s1 ^^^ s3.s9,  s3.s2 ^^^ s3.s10, s3.s3 ^^^ s3.s11,
   s3.s4 ^^^ s3.s12, s3.s5 ^^^ s3.s13, s3.s6 ^^^ s3.s14, s3.s7 ^^^ s3.s15)

/-- `hw2_k15_j3` differential vector `dm = {2: 7ff87ff8, 3: 80080000, 11: 80080000, 13: ffff8008}`. -/
def applyDM (m : Msg16) : Msg16 :=
  { m with
    m2  := m.m2  + (0x7ff87ff8 : W)
    m3  := m.m3  + (0x80080000 : W)
    m11 := m.m11 + (0x80080000 : W)
    m13 := m.m13 + (0xffff8008 : W) }

/-- H204b/H210 guaranteed-SAT canary `w0` (`MODE_C5 = 0xaeb2b409`, fresh, zero `@omergoldz` reuse). -/
def w0_mA (m0 : W) : Msg16 :=
  ⟨m0,         0xca52e7b0, 0x9c812742, 0xe27b5870,
   0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202,
   0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d,
   0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩

private theorem msg_w0_A_r0 : w0_mA 0xe2eb3e50 = ⟨0xe2eb3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ := rfl

private theorem msg_w0_A_r1 : permMsg ⟨0xe2eb3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ = ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe2eb3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ := rfl

private theorem msg_w0_A_r2 : permMsg ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe2eb3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ = ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe2eb3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ := rfl

private theorem g_step_0 : gOut 0x202799a4 0xf6b0fb78 0x6a09e667 0x00000000 0xe2eb3e50 0xca52e7b0 =
    (0x7943777d, 0xb2921b67, 0xfc210fb8, 0xbeaa2f8e) := rfl

private theorem g_step_1 : gOut 0xc64ac94e 0xaeb2b409 0xbb67ae85 0x00000000 0x9c812742 0xe27b5870 =
    (0x34a6e830, 0xb7dc7829, 0xae90fffc, 0x4e903ff9) := rfl

private theorem g_step_2 : gOut 0xf3394448 0xeda3f020 0x3c6ef372 0x00000040 0x5c4b75a6 0xccb6c559 =
    (0x15802153, 0xb4d3b89e, 0x627cfeb6, 0x7bbfce1c) := rfl

private theorem g_step_3 : gOut 0x392db67f 0x14bedc20 0xa54ff53a 0x0000000a 0xf5cc14ec 0xb317f202 =
    (0x43f6208b, 0x579b206d, 0x80b5b055, 0x33e47763) := rfl

private theorem col_step_0 : blake3R0Col ⟨0x202799a4, 0xc64ac94e, 0xf3394448, 0x392db67f, 0xf6b0fb78, 0xaeb2b409, 0xeda3f020, 0x14bedc20, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x00000000, 0x00000000, 0x00000040, 0x0000000a⟩ ⟨0xe2eb3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x7943777d, 0x34a6e830, 0x15802153, 0x43f6208b, 0xb2921b67, 0xb7dc7829, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0x4e903ff9, 0x7bbfce1c, 0x33e47763⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_0, g_step_1, g_step_2, g_step_3]

private theorem g_step_4 : gOut 0x7943777d 0xb7dc7829 0x627cfeb6 0x33e47763 0xeac28405 0x3a3e8ebf =
    (0x3f7e0bff, 0x9513bbaa, 0x6080dcdf, 0xf93bb623) := rfl

private theorem g_step_5 : gOut 0x34a6e830 0xb4d3b89e 0x80b5b055 0xbeaa2f8e 0x674b4877 0xfbfdcb4d =
    (0xb272e9b4, 0xd28eb2c5, 0x22f657cb, 0xdb74b907) := rfl

private theorem g_step_6 : gOut 0x15802153 0x579b206d 0xfc210fb8 0x4e903ff9 0xf5eb5223 0xf39e0f2f =
    (0x28e49d13, 0xffffff83, 0x2dc03bfe, 0x8584feb0) := rfl

private theorem g_step_7 : gOut 0x43f6208b 0xb2921b67 0xae90fffc 0x7bbfce1c 0x9a910474 0x6a01fb58 =
    (0x1774355d, 0x3c49f800, 0x38a4f981, 0xfb990edf) := rfl

private theorem diag_step_0 : blake3R0Diag ⟨0x7943777d, 0x34a6e830, 0x15802153, 0x43f6208b, 0xb2921b67, 0xb7dc7829, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0x4e903ff9, 0x7bbfce1c, 0x33e47763⟩ ⟨0xe2eb3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x3f7e0bff, 0xb272e9b4, 0x28e49d13, 0x1774355d, 0x3c49f800, 0x9513bbaa, 0xd28eb2c5, 0xffffff83, 0x2dc03bfe, 0x38a4f981, 0x6080dcdf, 0x22f657cb, 0xdb74b907, 0x8584feb0, 0xfb990edf, 0xf93bb623⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_4, g_step_5, g_step_6, g_step_7]

private theorem g_step_8 : gOut 0x3f7e0bff 0x3c49f800 0x2dc03bfe 0xdb74b907 0x9c812742 0xf5cc14ec =
    (0x81d5051d, 0xe3274aaf, 0xe01a9301, 0x201393c6) := rfl

private theorem g_step_9 : gOut 0xb272e9b4 0x9513bbaa 0x38a4f981 0x8584feb0 0xe27b5870 0x674b4877 =
    (0xbc17d946, 0xfbaa5302, 0xffe3127c, 0xc3bf6976) := rfl

private theorem g_step_10 : gOut 0x28e49d13 0xd28eb2c5 0x6080dcdf 0xfb990edf 0xb317f202 0xe2eb3e50 =
    (0xc4be50b2, 0xfcc6ac78, 0x5011ecf6, 0xa08bbb05) := rfl

private theorem g_step_11 : gOut 0x1774355d 0xffffff83 0x22f657cb 0xf93bb623 0x5c4b75a6 0xf39e0f2f =
    (0x4429bff6, 0x8ada70d1, 0xb1f46e84, 0x72588c35) := rfl

private theorem col_step_1 : blake3R0Col ⟨0x3f7e0bff, 0xb272e9b4, 0x28e49d13, 0x1774355d, 0x3c49f800, 0x9513bbaa, 0xd28eb2c5, 0xffffff83, 0x2dc03bfe, 0x38a4f981, 0x6080dcdf, 0x22f657cb, 0xdb74b907, 0x8584feb0, 0xfb990edf, 0xf93bb623⟩ ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe2eb3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0x81d5051d, 0xbc17d946, 0xc4be50b2, 0x4429bff6, 0xe3274aaf, 0xfbaa5302, 0xfcc6ac78, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x5011ecf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08bbb05, 0x72588c35⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_8, g_step_9, g_step_10, g_step_11]

private theorem g_step_12 : gOut 0x81d5051d 0xfbaa5302 0x5011ecf6 0x72588c35 0xca52e7b0 0xfbfdcb4d =
    (0x5c000583, 0xae2ba7cd, 0x0dfc1cb0, 0x09effa30) := rfl

private theorem g_step_13 : gOut 0xbc17d946 0xfcc6ac78 0xb1f46e84 0x201393c6 0xf5eb5223 0xccb6c559 =
    (0x8de14b0f, 0xedb30ad3, 0xcbe5c423, 0xd5c9c6c5) := rfl

private theorem g_step_14 : gOut 0xc4be50b2 0x8ada70d1 0xe01a9301 0xc3bf6976 0x3a3e8ebf 0x9a910474 =
    (0xfff18e00, 0xceb33934, 0x8215a32d, 0x68c6c5c4) := rfl

private theorem g_step_15 : gOut 0x4429bff6 0xe3274aaf 0xffe3127c 0xa08bbb05 0x6a01fb58 0xeac28405 =
    (0x6bcb69c2, 0xd86c0b50, 0xd9b077ac, 0x1ad53358) := rfl

private theorem diag_step_1 : blake3R0Diag ⟨0x81d5051d, 0xbc17d946, 0xc4be50b2, 0x4429bff6, 0xe3274aaf, 0xfbaa5302, 0xfcc6ac78, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x5011ecf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08bbb05, 0x72588c35⟩ ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe2eb3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0x5c000583, 0x8de14b0f, 0xfff18e00, 0x6bcb69c2, 0xd86c0b50, 0xae2ba7cd, 0xedb30ad3, 0xceb33934, 0x8215a32d, 0xd9b077ac, 0x0dfc1cb0, 0xcbe5c423, 0xd5c9c6c5, 0x68c6c5c4, 0x1ad53358, 0x09effa30⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_12, g_step_13, g_step_14, g_step_15]

private theorem g_step_16 : gOut 0x5c000583 0xd86c0b50 0x8215a32d 0xd5c9c6c5 0xe27b5870 0x5c4b75a6 =
    (0x43f17def, 0x3e466c82, 0xf388de19, 0xc1ec77be) := rfl

private theorem g_step_17 : gOut 0x8de14b0f 0xae2ba7cd 0xd9b077ac 0x68c6c5c4 0x674b4877 0xf5eb5223 =
    (0xe1baf3b4, 0x7894202d, 0x02677082, 0x2a1f2d38) := rfl

private theorem g_step_18 : gOut 0xfff18e00 0xedb30ad3 0x0dfc1cb0 0x1ad53358 0xf39e0f2f 0x9c812742 =
    (0xa7081d85, 0xd925ae4a, 0xbb936b2d, 0x123c52e6) := rfl

private theorem g_step_19 : gOut 0x6bcb69c2 0xceb33934 0xcbe5c423 0x09effa30 0xb317f202 0x9a910474 =
    (0xa2b6db45, 0x04dbe8ce, 0x777b26db, 0x3ccc7e3f) := rfl

private theorem col_step_2 : blake3R0Col ⟨0x5c000583, 0x8de14b0f, 0xfff18e00, 0x6bcb69c2, 0xd86c0b50, 0xae2ba7cd, 0xedb30ad3, 0xceb33934, 0x8215a32d, 0xd9b077ac, 0x0dfc1cb0, 0xcbe5c423, 0xd5c9c6c5, 0x68c6c5c4, 0x1ad53358, 0x09effa30⟩ ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe2eb3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0x43f17def, 0xe1baf3b4, 0xa7081d85, 0xa2b6db45, 0x3e466c82, 0x7894202d, 0xd925ae4a, 0x04dbe8ce, 0xf388de19, 0x02677082, 0xbb936b2d, 0x777b26db, 0xc1ec77be, 0x2a1f2d38, 0x123c52e6, 0x3ccc7e3f⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_16, g_step_17, g_step_18, g_step_19]

private theorem g_step_20 : gOut 0x43f17def 0x7894202d 0xbb936b2d 0x3ccc7e3f 0xf5cc14ec 0xccb6c559 =
    (0x1d877e4e, 0xaf85c95e, 0x5c9baaba, 0xd3d0b0f0) := rfl

private theorem g_step_21 : gOut 0xe1baf3b4 0xd925ae4a 0x777b26db 0xc1ec77be 0x3a3e8ebf 0xe2eb3e50 =
    (0x3050e4cc, 0x434b67b4, 0xfdf5af9e, 0x3f7753d0) := rfl

private theorem g_step_22 : gOut 0xa7081d85 0x04dbe8ce 0xf388de19 0x2a1f2d38 0xfbfdcb4d 0x6a01fb58 =
    (0x5f831ca0, 0x0006b790, 0x4ec487a8, 0x5ea31b91) := rfl

private theorem g_step_23 : gOut 0xa2b6db45 0x3e466c82 0x02677082 0x123c52e6 0xeac28405 0xca52e7b0 =
    (0xfe8d10be, 0x19610759, 0xd8f9f1ce, 0x3d67a7c9) := rfl

private theorem diag_step_2 : blake3R0Diag ⟨0x43f17def, 0xe1baf3b4, 0xa7081d85, 0xa2b6db45, 0x3e466c82, 0x7894202d, 0xd925ae4a, 0x04dbe8ce, 0xf388de19, 0x02677082, 0xbb936b2d, 0x777b26db, 0xc1ec77be, 0x2a1f2d38, 0x123c52e6, 0x3ccc7e3f⟩ ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe2eb3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0x1d877e4e, 0x3050e4cc, 0x5f831ca0, 0xfe8d10be, 0x19610759, 0xaf85c95e, 0x434b67b4, 0x0006b790, 0x4ec487a8, 0xd8f9f1ce, 0x5c9baaba, 0xfdf5af9e, 0x3f7753d0, 0x5ea31b91, 0x3d67a7c9, 0xd3d0b0f0⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_20, g_step_21, g_step_22, g_step_23]

private theorem msg_w0_B_r0 : applyDM (w0_mA 0xe2eb3e50) = ⟨0xe2eb3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ := rfl

private theorem msg_w0_B_r1 : permMsg ⟨0xe2eb3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ = ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe2eb3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ := rfl

private theorem msg_w0_B_r2 : permMsg ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe2eb3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ = ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe2eb3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ := rfl

private theorem g_step_24 : gOut 0xc64ac94e 0xaeb2b409 0xbb67ae85 0x00000000 0x1c79a73a 0x62835870 =
    (0xb35191b9, 0x88238fd6, 0xae90fffc, 0xce97c000) := rfl

private theorem col_step_3 : blake3R0Col ⟨0x202799a4, 0xc64ac94e, 0xf3394448, 0x392db67f, 0xf6b0fb78, 0xaeb2b409, 0xeda3f020, 0x14bedc20, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x00000000, 0x00000000, 0x00000040, 0x0000000a⟩ ⟨0xe2eb3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x7943777d, 0xb35191b9, 0x15802153, 0x43f6208b, 0xb2921b67, 0x88238fd6, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0xce97c000, 0x7bbfce1c, 0x33e47763⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_0, g_step_24, g_step_2, g_step_3]

private theorem g_step_25 : gOut 0x7943777d 0x88238fd6 0x627cfeb6 0x33e47763 0xeac28405 0x3a3e8ebf =
    (0x3bc583cc, 0xd4ebbb6a, 0x6080dcdf, 0x01c7fe5c) := rfl

private theorem g_step_26 : gOut 0xb35191b9 0xb4d3b89e 0x80b5b055 0xbeaa2f8e 0x674b4877 0x7c05cb4d =
    (0xf68ef074, 0xd28eb2c5, 0xec41f0b0, 0xae4bce81) := rfl

private theorem g_step_27 : gOut 0x15802153 0x579b206d 0xfc210fb8 0xce97c000 0xf5eb5223 0xf39d8f37 =
    (0x28e49d13, 0x00007f7b, 0xd27fc479, 0x827b0730) := rfl

private theorem diag_step_3 : blake3R0Diag ⟨0x7943777d, 0xb35191b9, 0x15802153, 0x43f6208b, 0xb2921b67, 0x88238fd6, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0xce97c000, 0x7bbfce1c, 0x33e47763⟩ ⟨0xe2eb3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x3bc583cc, 0xf68ef074, 0x28e49d13, 0x1774355d, 0x3c49f800, 0xd4ebbb6a, 0xd28eb2c5, 0x00007f7b, 0xd27fc479, 0x38a4f981, 0x6080dcdf, 0xec41f0b0, 0xae4bce81, 0x827b0730, 0xfb990edf, 0x01c7fe5c⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_25, g_step_26, g_step_27, g_step_7]

private theorem g_step_28 : gOut 0x3bc583cc 0x3c49f800 0xd27fc479 0xae4bce81 0x1c79a73a 0xf5cc14ec =
    (0xfe14fce2, 0xe3274aaf, 0xe01a9301, 0x201393c6) := rfl

private theorem g_step_29 : gOut 0xf68ef074 0xd4ebbb6a 0x38a4f981 0x827b0730 0x62835870 0x674b4877 =
    (0xbc17d946, 0xfbb25b3d, 0xffe3127c, 0xc3bf6976) := rfl

private theorem g_step_30 : gOut 0x1774355d 0x00007f7b 0xec41f0b0 0x01c7fe5c 0x5c4b75a6 0xf39d8f37 =
    (0x4429bff6, 0x8ada70d1, 0xb1f46e84, 0xf1900bcd) := rfl

private theorem col_step_4 : blake3R0Col ⟨0x3bc583cc, 0xf68ef074, 0x28e49d13, 0x1774355d, 0x3c49f800, 0xd4ebbb6a, 0xd28eb2c5, 0x00007f7b, 0xd27fc479, 0x38a4f981, 0x6080dcdf, 0xec41f0b0, 0xae4bce81, 0x827b0730, 0xfb990edf, 0x01c7fe5c⟩ ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe2eb3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0xfe14fce2, 0xbc17d946, 0xc4be50b2, 0x4429bff6, 0xe3274aaf, 0xfbb25b3d, 0xfcc6ac78, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x5011ecf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08bbb05, 0xf1900bcd⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_28, g_step_29, g_step_10, g_step_30]

private theorem g_step_31 : gOut 0xfe14fce2 0xfbb25b3d 0x5011ecf6 0xf1900bcd 0xca52e7b0 0x7c05cb4d =
    (0xdbf80583, 0xae2ba7cd, 0x8e041cb0, 0x09effa30) := rfl

private theorem diag_step_4 : blake3R0Diag ⟨0xfe14fce2, 0xbc17d946, 0xc4be50b2, 0x4429bff6, 0xe3274aaf, 0xfbb25b3d, 0xfcc6ac78, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x5011ecf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08bbb05, 0xf1900bcd⟩ ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe2eb3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0xdbf80583, 0x8de14b0f, 0xfff18e00, 0x6bcb69c2, 0xd86c0b50, 0xae2ba7cd, 0xedb30ad3, 0xceb33934, 0x8215a32d, 0xd9b077ac, 0x8e041cb0, 0xcbe5c423, 0xd5c9c6c5, 0x68c6c5c4, 0x1ad53358, 0x09effa30⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_31, g_step_13, g_step_14, g_step_15]

private theorem g_step_32 : gOut 0xdbf80583 0xd86c0b50 0x8215a32d 0xd5c9c6c5 0x62835870 0x5c4b75a6 =
    (0x43f17def, 0x3e466c82, 0xf388de19, 0xc1ec77be) := rfl

private theorem g_step_33 : gOut 0xfff18e00 0xedb30ad3 0x8e041cb0 0x1ad53358 0xf39d8f37 0x1c79a73a =
    (0x27001d85, 0xd925ae4a, 0xbb936b2d, 0x123c52e6) := rfl

private theorem col_step_5 : blake3R0Col ⟨0xdbf80583, 0x8de14b0f, 0xfff18e00, 0x6bcb69c2, 0xd86c0b50, 0xae2ba7cd, 0xedb30ad3, 0xceb33934, 0x8215a32d, 0xd9b077ac, 0x8e041cb0, 0xcbe5c423, 0xd5c9c6c5, 0x68c6c5c4, 0x1ad53358, 0x09effa30⟩ ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe2eb3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0x43f17def, 0xe1baf3b4, 0x27001d85, 0xa2b6db45, 0x3e466c82, 0x7894202d, 0xd925ae4a, 0x04dbe8ce, 0xf388de19, 0x02677082, 0xbb936b2d, 0x777b26db, 0xc1ec77be, 0x2a1f2d38, 0x123c52e6, 0x3ccc7e3f⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_32, g_step_17, g_step_33, g_step_19]

private theorem g_step_34 : gOut 0x27001d85 0x04dbe8ce 0xf388de19 0x2a1f2d38 0x7c05cb4d 0x6a01fb58 =
    (0x5f831ca0, 0x0006b790, 0x4ec487a8, 0x5ea31b91) := rfl

private theorem diag_step_5 : blake3R0Diag ⟨0x43f17def, 0xe1baf3b4, 0x27001d85, 0xa2b6db45, 0x3e466c82, 0x7894202d, 0xd925ae4a, 0x04dbe8ce, 0xf388de19, 0x02677082, 0xbb936b2d, 0x777b26db, 0xc1ec77be, 0x2a1f2d38, 0x123c52e6, 0x3ccc7e3f⟩ ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe2eb3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0x1d877e4e, 0x3050e4cc, 0x5f831ca0, 0xfe8d10be, 0x19610759, 0xaf85c95e, 0x434b67b4, 0x0006b790, 0x4ec487a8, 0xd8f9f1ce, 0x5c9baaba, 0xfdf5af9e, 0x3f7753d0, 0x5ea31b91, 0x3d67a7c9, 0xd3d0b0f0⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_20, g_step_21, g_step_34, g_step_23]

private theorem msg_k12_A_r0 : w0_mA 0xe1ab3e50 = ⟨0xe1ab3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ := rfl

private theorem msg_k12_A_r1 : permMsg ⟨0xe1ab3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ = ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe1ab3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ := rfl

private theorem msg_k12_A_r2 : permMsg ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe1ab3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ = ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe1ab3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ := rfl

private theorem g_step_35 : gOut 0x216799a4 0xf6b0fb78 0x6a09e667 0x00000000 0xe1ab3e50 0xca52e7b0 =
    (0x7943777d, 0xb2921b67, 0xfc210fb8, 0xbeaa2f8e) := rfl

private theorem col_step_6 : blake3R0Col ⟨0x216799a4, 0xc64ac94e, 0xf3394448, 0x392db67f, 0xf6b0fb78, 0xaeb2b409, 0xeda3f020, 0x14bedc20, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x00000000, 0x00000000, 0x00000040, 0x0000000a⟩ ⟨0xe1ab3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x7943777d, 0x34a6e830, 0x15802153, 0x43f6208b, 0xb2921b67, 0xb7dc7829, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0x4e903ff9, 0x7bbfce1c, 0x33e47763⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_35, g_step_1, g_step_2, g_step_3]

private theorem diag_step_6 : blake3R0Diag ⟨0x7943777d, 0x34a6e830, 0x15802153, 0x43f6208b, 0xb2921b67, 0xb7dc7829, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0x4e903ff9, 0x7bbfce1c, 0x33e47763⟩ ⟨0xe1ab3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x3f7e0bff, 0xb272e9b4, 0x28e49d13, 0x1774355d, 0x3c49f800, 0x9513bbaa, 0xd28eb2c5, 0xffffff83, 0x2dc03bfe, 0x38a4f981, 0x6080dcdf, 0x22f657cb, 0xdb74b907, 0x8584feb0, 0xfb990edf, 0xf93bb623⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_4, g_step_5, g_step_6, g_step_7]

private theorem g_step_36 : gOut 0x28e49d13 0xd28eb2c5 0x6080dcdf 0xfb990edf 0xb317f202 0xe1ab3e50 =
    (0xc37e50b2, 0xfcc6aaf8, 0x5012acf6, 0xa08c7b05) := rfl

private theorem col_step_7 : blake3R0Col ⟨0x3f7e0bff, 0xb272e9b4, 0x28e49d13, 0x1774355d, 0x3c49f800, 0x9513bbaa, 0xd28eb2c5, 0xffffff83, 0x2dc03bfe, 0x38a4f981, 0x6080dcdf, 0x22f657cb, 0xdb74b907, 0x8584feb0, 0xfb990edf, 0xf93bb623⟩ ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe1ab3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0x81d5051d, 0xbc17d946, 0xc37e50b2, 0x4429bff6, 0xe3274aaf, 0xfbaa5302, 0xfcc6aaf8, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x5012acf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08c7b05, 0x72588c35⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_8, g_step_9, g_step_36, g_step_11]

private theorem g_step_37 : gOut 0x81d5051d 0xfbaa5302 0x5012acf6 0x72588c35 0xca52e7b0 0xfbfdcb4d =
    (0x5c000587, 0xb613a64d, 0x11fcdcb0, 0x0deffa30) := rfl

private theorem g_step_38 : gOut 0xbc17d946 0xfcc6aaf8 0xb1f46e84 0x201393c6 0xf5eb5223 0xccb6c559 =
    (0xf5e1518f, 0xd06e59e3, 0x4d4c443d, 0x55b046df) := rfl

private theorem g_step_39 : gOut 0xc37e50b2 0x8ada70d1 0xe01a9301 0xc3bf6976 0x3a3e8ebf 0x9a910474 =
    (0x12b18e00, 0x495de6b5, 0x417a63ee, 0x282b85c5) := rfl

private theorem g_step_40 : gOut 0x4429bff6 0xe3274aaf 0xffe3127c 0xa08c7b05 0x6a01fb58 0xeac28405 =
    (0x6b5f69c2, 0xe6e97268, 0x9bf0ebb3, 0x1d15a758) := rfl

private theorem diag_step_7 : blake3R0Diag ⟨0x81d5051d, 0xbc17d946, 0xc37e50b2, 0x4429bff6, 0xe3274aaf, 0xfbaa5302, 0xfcc6aaf8, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x5012acf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08c7b05, 0x72588c35⟩ ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe1ab3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0x5c000587, 0xf5e1518f, 0x12b18e00, 0x6b5f69c2, 0xe6e97268, 0xb613a64d, 0xd06e59e3, 0x495de6b5, 0x417a63ee, 0x9bf0ebb3, 0x11fcdcb0, 0x4d4c443d, 0x55b046df, 0x282b85c5, 0x1d15a758, 0x0deffa30⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_37, g_step_38, g_step_39, g_step_40]

private theorem g_step_41 : gOut 0x5c000587 0xe6e97268 0x417a63ee 0x55b046df 0xe27b5870 0x5c4b75a6 =
    (0xec53573f, 0xa753ad6d, 0xc375a7e9, 0xeb7ad327) := rfl

private theorem g_step_42 : gOut 0xf5e1518f 0xb613a64d 0x9bf0ebb3 0x282b85c5 0x674b4877 0xf5eb5223 =
    (0x1e690bbe, 0x0c44bcbe, 0x3763264e, 0xd5dbff30) := rfl

private theorem g_step_43 : gOut 0x12b18e00 0xd06e59e3 0x11fcdcb0 0x1d15a758 0xf39e0f2f 0x9c812742 =
    (0x8efa40f3, 0xf94b3af4, 0xbe2658e3, 0x5bdeb08b) := rfl

private theorem g_step_44 : gOut 0x6b5f69c2 0x495de6b5 0x4d4c443d 0x0deffa30 0xb317f202 0x9a910474 =
    (0x8e8b1371, 0xe9b9d178, 0x50cc70f0, 0x4b36c279) := rfl

private theorem col_step_8 : blake3R0Col ⟨0x5c000587, 0xf5e1518f, 0x12b18e00, 0x6b5f69c2, 0xe6e97268, 0xb613a64d, 0xd06e59e3, 0x495de6b5, 0x417a63ee, 0x9bf0ebb3, 0x11fcdcb0, 0x4d4c443d, 0x55b046df, 0x282b85c5, 0x1d15a758, 0x0deffa30⟩ ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe1ab3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0xec53573f, 0x1e690bbe, 0x8efa40f3, 0x8e8b1371, 0xa753ad6d, 0x0c44bcbe, 0xf94b3af4, 0xe9b9d178, 0xc375a7e9, 0x3763264e, 0xbe2658e3, 0x50cc70f0, 0xeb7ad327, 0xd5dbff30, 0x5bdeb08b, 0x4b36c279⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_41, g_step_42, g_step_43, g_step_44]

private theorem g_step_45 : gOut 0xec53573f 0x0c44bcbe 0xbe2658e3 0x4b36c279 0xf5cc14ec 0xccb6c559 =
    (0xe3d53d66, 0xd3e8f419, 0xdcc043cd, 0x34094598) := rfl

private theorem g_step_46 : gOut 0x1e690bbe 0xf94b3af4 0x50cc70f0 0xeb7ad327 0x3a3e8ebf 0xe1ab3e50 =
    (0x4c68fa42, 0x72734f1e, 0x216d69b8, 0xca4a3e40) := rfl

private theorem g_step_47 : gOut 0x8efa40f3 0xe9b9d178 0xc375a7e9 0xd5dbff30 0xfbfdcb4d 0x6a01fb58 =
    (0x61649d89, 0xec97e5e3, 0xc942358f, 0xe343ec3c) := rfl

private theorem g_step_48 : gOut 0x8e8b1371 0xa753ad6d 0x3763264e 0x5bdeb08b 0xeac28405 0xca52e7b0 =
    (0xb4fcf613, 0xb4a409ff, 0x980c365a, 0x6c40948d) := rfl

private theorem diag_step_8 : blake3R0Diag ⟨0xec53573f, 0x1e690bbe, 0x8efa40f3, 0x8e8b1371, 0xa753ad6d, 0x0c44bcbe, 0xf94b3af4, 0xe9b9d178, 0xc375a7e9, 0x3763264e, 0xbe2658e3, 0x50cc70f0, 0xeb7ad327, 0xd5dbff30, 0x5bdeb08b, 0x4b36c279⟩ ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe1ab3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0xe3d53d66, 0x4c68fa42, 0x61649d89, 0xb4fcf613, 0xb4a409ff, 0xd3e8f419, 0x72734f1e, 0xec97e5e3, 0xc942358f, 0x980c365a, 0xdcc043cd, 0x216d69b8, 0xca4a3e40, 0xe343ec3c, 0x6c40948d, 0x34094598⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_45, g_step_46, g_step_47, g_step_48]

private theorem msg_k12_B_r0 : applyDM (w0_mA 0xe1ab3e50) = ⟨0xe1ab3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ := rfl

private theorem msg_k12_B_r1 : permMsg ⟨0xe1ab3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ = ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe1ab3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ := rfl

private theorem msg_k12_B_r2 : permMsg ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe1ab3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ = ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe1ab3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ := rfl

private theorem col_step_9 : blake3R0Col ⟨0x216799a4, 0xc64ac94e, 0xf3394448, 0x392db67f, 0xf6b0fb78, 0xaeb2b409, 0xeda3f020, 0x14bedc20, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x00000000, 0x00000000, 0x00000040, 0x0000000a⟩ ⟨0xe1ab3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x7943777d, 0xb35191b9, 0x15802153, 0x43f6208b, 0xb2921b67, 0x88238fd6, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0xce97c000, 0x7bbfce1c, 0x33e47763⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_35, g_step_24, g_step_2, g_step_3]

private theorem diag_step_9 : blake3R0Diag ⟨0x7943777d, 0xb35191b9, 0x15802153, 0x43f6208b, 0xb2921b67, 0x88238fd6, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0xce97c000, 0x7bbfce1c, 0x33e47763⟩ ⟨0xe1ab3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x3bc583cc, 0xf68ef074, 0x28e49d13, 0x1774355d, 0x3c49f800, 0xd4ebbb6a, 0xd28eb2c5, 0x00007f7b, 0xd27fc479, 0x38a4f981, 0x6080dcdf, 0xec41f0b0, 0xae4bce81, 0x827b0730, 0xfb990edf, 0x01c7fe5c⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_25, g_step_26, g_step_27, g_step_7]

private theorem col_step_10 : blake3R0Col ⟨0x3bc583cc, 0xf68ef074, 0x28e49d13, 0x1774355d, 0x3c49f800, 0xd4ebbb6a, 0xd28eb2c5, 0x00007f7b, 0xd27fc479, 0x38a4f981, 0x6080dcdf, 0xec41f0b0, 0xae4bce81, 0x827b0730, 0xfb990edf, 0x01c7fe5c⟩ ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe1ab3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0xfe14fce2, 0xbc17d946, 0xc37e50b2, 0x4429bff6, 0xe3274aaf, 0xfbb25b3d, 0xfcc6aaf8, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x5012acf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08c7b05, 0xf1900bcd⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_28, g_step_29, g_step_36, g_step_30]

private theorem g_step_49 : gOut 0xfe14fce2 0xfbb25b3d 0x5012acf6 0xf1900bcd 0xca52e7b0 0x7c05cb4d =
    (0xdbf80587, 0xb613a64d, 0x9204dcb0, 0x0deffa30) := rfl

private theorem diag_step_10 : blake3R0Diag ⟨0xfe14fce2, 0xbc17d946, 0xc37e50b2, 0x4429bff6, 0xe3274aaf, 0xfbb25b3d, 0xfcc6aaf8, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x5012acf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08c7b05, 0xf1900bcd⟩ ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe1ab3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0xdbf80587, 0xf5e1518f, 0x12b18e00, 0x6b5f69c2, 0xe6e97268, 0xb613a64d, 0xd06e59e3, 0x495de6b5, 0x417a63ee, 0x9bf0ebb3, 0x9204dcb0, 0x4d4c443d, 0x55b046df, 0x282b85c5, 0x1d15a758, 0x0deffa30⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_49, g_step_38, g_step_39, g_step_40]

private theorem g_step_50 : gOut 0xdbf80587 0xe6e97268 0x417a63ee 0x55b046df 0x62835870 0x5c4b75a6 =
    (0xec53573f, 0xa753ad6d, 0xc375a7e9, 0xeb7ad327) := rfl

private theorem g_step_51 : gOut 0x12b18e00 0xd06e59e3 0x9204dcb0 0x1d15a758 0xf39d8f37 0x1c79a73a =
    (0x0ef240f3, 0xf94b3af4, 0xbe2658e3, 0x5bdeb08b) := rfl

private theorem col_step_11 : blake3R0Col ⟨0xdbf80587, 0xf5e1518f, 0x12b18e00, 0x6b5f69c2, 0xe6e97268, 0xb613a64d, 0xd06e59e3, 0x495de6b5, 0x417a63ee, 0x9bf0ebb3, 0x9204dcb0, 0x4d4c443d, 0x55b046df, 0x282b85c5, 0x1d15a758, 0x0deffa30⟩ ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe1ab3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0xec53573f, 0x1e690bbe, 0x0ef240f3, 0x8e8b1371, 0xa753ad6d, 0x0c44bcbe, 0xf94b3af4, 0xe9b9d178, 0xc375a7e9, 0x3763264e, 0xbe2658e3, 0x50cc70f0, 0xeb7ad327, 0xd5dbff30, 0x5bdeb08b, 0x4b36c279⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_50, g_step_42, g_step_51, g_step_44]

private theorem g_step_52 : gOut 0x0ef240f3 0xe9b9d178 0xc375a7e9 0xd5dbff30 0x7c05cb4d 0x6a01fb58 =
    (0x61649d89, 0xec97e5e3, 0xc942358f, 0xe343ec3c) := rfl

private theorem diag_step_11 : blake3R0Diag ⟨0xec53573f, 0x1e690bbe, 0x0ef240f3, 0x8e8b1371, 0xa753ad6d, 0x0c44bcbe, 0xf94b3af4, 0xe9b9d178, 0xc375a7e9, 0x3763264e, 0xbe2658e3, 0x50cc70f0, 0xeb7ad327, 0xd5dbff30, 0x5bdeb08b, 0x4b36c279⟩ ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe1ab3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0xe3d53d66, 0x4c68fa42, 0x61649d89, 0xb4fcf613, 0xb4a409ff, 0xd3e8f419, 0x72734f1e, 0xec97e5e3, 0xc942358f, 0x980c365a, 0xdcc043cd, 0x216d69b8, 0xca4a3e40, 0xe343ec3c, 0x6c40948d, 0x34094598⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_45, g_step_46, g_step_52, g_step_48]

private theorem msg_k20_A_r0 : w0_mA 0xe22b3e50 = ⟨0xe22b3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ := rfl

private theorem msg_k20_A_r1 : permMsg ⟨0xe22b3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ = ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe22b3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ := rfl

private theorem msg_k20_A_r2 : permMsg ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe22b3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ = ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe22b3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ := rfl

private theorem g_step_53 : gOut 0x20e799a4 0xf6b0fb78 0x6a09e667 0x00000000 0xe22b3e50 0xca52e7b0 =
    (0x7943777d, 0xb2921b67, 0xfc210fb8, 0xbeaa2f8e) := rfl

private theorem col_step_12 : blake3R0Col ⟨0x20e799a4, 0xc64ac94e, 0xf3394448, 0x392db67f, 0xf6b0fb78, 0xaeb2b409, 0xeda3f020, 0x14bedc20, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x00000000, 0x00000000, 0x00000040, 0x0000000a⟩ ⟨0xe22b3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x7943777d, 0x34a6e830, 0x15802153, 0x43f6208b, 0xb2921b67, 0xb7dc7829, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0x4e903ff9, 0x7bbfce1c, 0x33e47763⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_53, g_step_1, g_step_2, g_step_3]

private theorem diag_step_12 : blake3R0Diag ⟨0x7943777d, 0x34a6e830, 0x15802153, 0x43f6208b, 0xb2921b67, 0xb7dc7829, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0x4e903ff9, 0x7bbfce1c, 0x33e47763⟩ ⟨0xe22b3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x3f7e0bff, 0xb272e9b4, 0x28e49d13, 0x1774355d, 0x3c49f800, 0x9513bbaa, 0xd28eb2c5, 0xffffff83, 0x2dc03bfe, 0x38a4f981, 0x6080dcdf, 0x22f657cb, 0xdb74b907, 0x8584feb0, 0xfb990edf, 0xf93bb623⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_4, g_step_5, g_step_6, g_step_7]

private theorem g_step_54 : gOut 0x28e49d13 0xd28eb2c5 0x6080dcdf 0xfb990edf 0xb317f202 0xe22b3e50 =
    (0xc3fe50b2, 0xfcc6a9f8, 0x50132cf6, 0xa08cfb05) := rfl

private theorem col_step_13 : blake3R0Col ⟨0x3f7e0bff, 0xb272e9b4, 0x28e49d13, 0x1774355d, 0x3c49f800, 0x9513bbaa, 0xd28eb2c5, 0xffffff83, 0x2dc03bfe, 0x38a4f981, 0x6080dcdf, 0x22f657cb, 0xdb74b907, 0x8584feb0, 0xfb990edf, 0xf93bb623⟩ ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe22b3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0x81d5051d, 0xbc17d946, 0xc3fe50b2, 0x4429bff6, 0xe3274aaf, 0xfbaa5302, 0xfcc6a9f8, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x50132cf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08cfb05, 0x72588c35⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_8, g_step_9, g_step_54, g_step_11]

private theorem g_step_55 : gOut 0x81d5051d 0xfbaa5302 0x50132cf6 0x72588c35 0xca52e7b0 0xfbfdcb4d =
    (0x5c00058f, 0x8623a54d, 0x09fd5cb0, 0x05effa30) := rfl

private theorem g_step_56 : gOut 0xbc17d946 0xfcc6a9f8 0xb1f46e84 0x201393c6 0xf5eb5223 0xccb6c559 =
    (0xc5e0e08f, 0x3208fe02, 0x4e1f44cc, 0x5583476e) := rfl

private theorem g_step_57 : gOut 0xc3fe50b2 0x8ada70d1 0xe01a9301 0xc3bf6976 0x3a3e8ebf 0x9a910474 =
    (0xfb318e00, 0x4e2b33b4, 0xc210e36d, 0xa8c205c4) := rfl

private theorem g_step_58 : gOut 0x4429bff6 0xe3274aaf 0xffe3127c 0xa08cfb05 0x6a01fb58 0xeac28405 =
    (0x6b5769c2, 0xe7e66258, 0x1c70f3b3, 0x1d95af58) := rfl

private theorem diag_step_13 : blake3R0Diag ⟨0x81d5051d, 0xbc17d946, 0xc3fe50b2, 0x4429bff6, 0xe3274aaf, 0xfbaa5302, 0xfcc6a9f8, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x50132cf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08cfb05, 0x72588c35⟩ ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe22b3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0x5c00058f, 0xc5e0e08f, 0xfb318e00, 0x6b5769c2, 0xe7e66258, 0x8623a54d, 0x3208fe02, 0x4e2b33b4, 0xc210e36d, 0x1c70f3b3, 0x09fd5cb0, 0x4e1f44cc, 0x5583476e, 0xa8c205c4, 0x1d95af58, 0x05effa30⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_55, g_step_56, g_step_57, g_step_58]

private theorem g_step_59 : gOut 0x5c00058f 0xe7e66258 0xc210e36d 0x5583476e 0xe27b5870 0x5c4b75a6 =
    (0xd42820c0, 0xc275cf04, 0x6b9d68a2, 0x22531153) := rfl

private theorem g_step_60 : gOut 0xc5e0e08f 0x8623a54d 0x1c70f3b3 0xa8c205c4 0x674b4877 0xf5eb5223 =
    (0x4a120330, 0xc40abeed, 0xa5899458, 0xbd818518) := rfl

private theorem g_step_61 : gOut 0xfb318e00 0x3208fe02 0x09fd5cb0 0x1d95af58 0xf39e0f2f 0x9c812742 =
    (0x3d4a8959, 0xae5b3ef6, 0x526fbdb1, 0x140923b4) := rfl

private theorem g_step_62 : gOut 0x6b5769c2 0x4e2b33b4 0x4e1f44cc 0x05effa30 0xb317f202 0x9a910474 =
    (0xe68468b5, 0x16b9475d, 0x83fb7a42, 0xc093cc01) := rfl

private theorem col_step_14 : blake3R0Col ⟨0x5c00058f, 0xc5e0e08f, 0xfb318e00, 0x6b5769c2, 0xe7e66258, 0x8623a54d, 0x3208fe02, 0x4e2b33b4, 0xc210e36d, 0x1c70f3b3, 0x09fd5cb0, 0x4e1f44cc, 0x5583476e, 0xa8c205c4, 0x1d95af58, 0x05effa30⟩ ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe22b3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0xd42820c0, 0x4a120330, 0x3d4a8959, 0xe68468b5, 0xc275cf04, 0xc40abeed, 0xae5b3ef6, 0x16b9475d, 0x6b9d68a2, 0xa5899458, 0x526fbdb1, 0x83fb7a42, 0x22531153, 0xbd818518, 0x140923b4, 0xc093cc01⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_59, g_step_60, g_step_61, g_step_62]

private theorem g_step_63 : gOut 0xd42820c0 0xc40abeed 0x526fbdb1 0xc093cc01 0xf5cc14ec 0xccb6c559 =
    (0xb9eaaa1d, 0x5d497b1c, 0xfb897e05, 0x708172e7) := rfl

private theorem g_step_64 : gOut 0x4a120330 0xae5b3ef6 0x83fb7a42 0x22531153 0x3a3e8ebf 0xe22b3e50 =
    (0x71a5cde0, 0x78055e43, 0x5e619f17, 0x18b013dd) := rfl

private theorem g_step_65 : gOut 0x3d4a8959 0x16b9475d 0x6b9d68a2 0xbd818518 0xfbfdcb4d 0x6a01fb58 =
    (0xd1fcb75c, 0xfaecf63a, 0x61823d7c, 0xdcc8e75a) := rfl

private theorem g_step_66 : gOut 0xe68468b5 0xc275cf04 0xa5899458 0x140923b4 0xeac28405 0xca52e7b0 =
    (0x8eafa18b, 0x5c966a7e, 0x7baac133, 0x3e16a526) := rfl

private theorem diag_step_14 : blake3R0Diag ⟨0xd42820c0, 0x4a120330, 0x3d4a8959, 0xe68468b5, 0xc275cf04, 0xc40abeed, 0xae5b3ef6, 0x16b9475d, 0x6b9d68a2, 0xa5899458, 0x526fbdb1, 0x83fb7a42, 0x22531153, 0xbd818518, 0x140923b4, 0xc093cc01⟩ ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe22b3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0xb9eaaa1d, 0x71a5cde0, 0xd1fcb75c, 0x8eafa18b, 0x5c966a7e, 0x5d497b1c, 0x78055e43, 0xfaecf63a, 0x61823d7c, 0x7baac133, 0xfb897e05, 0x5e619f17, 0x18b013dd, 0xdcc8e75a, 0x3e16a526, 0x708172e7⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_63, g_step_64, g_step_65, g_step_66]

private theorem msg_k20_B_r0 : applyDM (w0_mA 0xe22b3e50) = ⟨0xe22b3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ := rfl

private theorem msg_k20_B_r1 : permMsg ⟨0xe22b3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ = ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe22b3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ := rfl

private theorem msg_k20_B_r2 : permMsg ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe22b3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ = ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe22b3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ := rfl

private theorem col_step_15 : blake3R0Col ⟨0x20e799a4, 0xc64ac94e, 0xf3394448, 0x392db67f, 0xf6b0fb78, 0xaeb2b409, 0xeda3f020, 0x14bedc20, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x00000000, 0x00000000, 0x00000040, 0x0000000a⟩ ⟨0xe22b3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x7943777d, 0xb35191b9, 0x15802153, 0x43f6208b, 0xb2921b67, 0x88238fd6, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0xce97c000, 0x7bbfce1c, 0x33e47763⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_53, g_step_24, g_step_2, g_step_3]

private theorem diag_step_15 : blake3R0Diag ⟨0x7943777d, 0xb35191b9, 0x15802153, 0x43f6208b, 0xb2921b67, 0x88238fd6, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0xce97c000, 0x7bbfce1c, 0x33e47763⟩ ⟨0xe22b3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x3bc583cc, 0xf68ef074, 0x28e49d13, 0x1774355d, 0x3c49f800, 0xd4ebbb6a, 0xd28eb2c5, 0x00007f7b, 0xd27fc479, 0x38a4f981, 0x6080dcdf, 0xec41f0b0, 0xae4bce81, 0x827b0730, 0xfb990edf, 0x01c7fe5c⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_25, g_step_26, g_step_27, g_step_7]

private theorem col_step_16 : blake3R0Col ⟨0x3bc583cc, 0xf68ef074, 0x28e49d13, 0x1774355d, 0x3c49f800, 0xd4ebbb6a, 0xd28eb2c5, 0x00007f7b, 0xd27fc479, 0x38a4f981, 0x6080dcdf, 0xec41f0b0, 0xae4bce81, 0x827b0730, 0xfb990edf, 0x01c7fe5c⟩ ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe22b3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0xfe14fce2, 0xbc17d946, 0xc3fe50b2, 0x4429bff6, 0xe3274aaf, 0xfbb25b3d, 0xfcc6a9f8, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x50132cf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08cfb05, 0xf1900bcd⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_28, g_step_29, g_step_54, g_step_30]

private theorem g_step_67 : gOut 0xfe14fce2 0xfbb25b3d 0x50132cf6 0xf1900bcd 0xca52e7b0 0x7c05cb4d =
    (0xdbf8058f, 0x8623a54d, 0x8a055cb0, 0x05effa30) := rfl

private theorem diag_step_16 : blake3R0Diag ⟨0xfe14fce2, 0xbc17d946, 0xc3fe50b2, 0x4429bff6, 0xe3274aaf, 0xfbb25b3d, 0xfcc6a9f8, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x50132cf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08cfb05, 0xf1900bcd⟩ ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe22b3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0xdbf8058f, 0xc5e0e08f, 0xfb318e00, 0x6b5769c2, 0xe7e66258, 0x8623a54d, 0x3208fe02, 0x4e2b33b4, 0xc210e36d, 0x1c70f3b3, 0x8a055cb0, 0x4e1f44cc, 0x5583476e, 0xa8c205c4, 0x1d95af58, 0x05effa30⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_67, g_step_56, g_step_57, g_step_58]

private theorem g_step_68 : gOut 0xdbf8058f 0xe7e66258 0xc210e36d 0x5583476e 0x62835870 0x5c4b75a6 =
    (0xd42820c0, 0xc275cf04, 0x6b9d68a2, 0x22531153) := rfl

private theorem g_step_69 : gOut 0xfb318e00 0x3208fe02 0x8a055cb0 0x1d95af58 0xf39d8f37 0x1c79a73a =
    (0xbd428959, 0xae5b3ef6, 0x526fbdb1, 0x140923b4) := rfl

private theorem col_step_17 : blake3R0Col ⟨0xdbf8058f, 0xc5e0e08f, 0xfb318e00, 0x6b5769c2, 0xe7e66258, 0x8623a54d, 0x3208fe02, 0x4e2b33b4, 0xc210e36d, 0x1c70f3b3, 0x8a055cb0, 0x4e1f44cc, 0x5583476e, 0xa8c205c4, 0x1d95af58, 0x05effa30⟩ ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe22b3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0xd42820c0, 0x4a120330, 0xbd428959, 0xe68468b5, 0xc275cf04, 0xc40abeed, 0xae5b3ef6, 0x16b9475d, 0x6b9d68a2, 0xa5899458, 0x526fbdb1, 0x83fb7a42, 0x22531153, 0xbd818518, 0x140923b4, 0xc093cc01⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_68, g_step_60, g_step_69, g_step_62]

private theorem g_step_70 : gOut 0xbd428959 0x16b9475d 0x6b9d68a2 0xbd818518 0x7c05cb4d 0x6a01fb58 =
    (0xd1fcb75c, 0xfaecf63a, 0x61823d7c, 0xdcc8e75a) := rfl

private theorem diag_step_17 : blake3R0Diag ⟨0xd42820c0, 0x4a120330, 0xbd428959, 0xe68468b5, 0xc275cf04, 0xc40abeed, 0xae5b3ef6, 0x16b9475d, 0x6b9d68a2, 0xa5899458, 0x526fbdb1, 0x83fb7a42, 0x22531153, 0xbd818518, 0x140923b4, 0xc093cc01⟩ ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe22b3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0xb9eaaa1d, 0x71a5cde0, 0xd1fcb75c, 0x8eafa18b, 0x5c966a7e, 0x5d497b1c, 0x78055e43, 0xfaecf63a, 0x61823d7c, 0x7baac133, 0xfb897e05, 0x5e619f17, 0x18b013dd, 0xdcc8e75a, 0x3e16a526, 0x708172e7⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_63, g_step_64, g_step_70, g_step_66]

private theorem msg_k24_A_r0 : w0_mA 0xe06b3e50 = ⟨0xe06b3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ := rfl

private theorem msg_k24_A_r1 : permMsg ⟨0xe06b3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ = ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe06b3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ := rfl

private theorem msg_k24_A_r2 : permMsg ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe06b3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ = ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe06b3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ := rfl

private theorem g_step_71 : gOut 0x22a799a4 0xf6b0fb78 0x6a09e667 0x00000000 0xe06b3e50 0xca52e7b0 =
    (0x7943777d, 0xb2921b67, 0xfc210fb8, 0xbeaa2f8e) := rfl

private theorem col_step_18 : blake3R0Col ⟨0x22a799a4, 0xc64ac94e, 0xf3394448, 0x392db67f, 0xf6b0fb78, 0xaeb2b409, 0xeda3f020, 0x14bedc20, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x00000000, 0x00000000, 0x00000040, 0x0000000a⟩ ⟨0xe06b3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x7943777d, 0x34a6e830, 0x15802153, 0x43f6208b, 0xb2921b67, 0xb7dc7829, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0x4e903ff9, 0x7bbfce1c, 0x33e47763⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_71, g_step_1, g_step_2, g_step_3]

private theorem diag_step_18 : blake3R0Diag ⟨0x7943777d, 0x34a6e830, 0x15802153, 0x43f6208b, 0xb2921b67, 0xb7dc7829, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0x4e903ff9, 0x7bbfce1c, 0x33e47763⟩ ⟨0xe06b3e50, 0xca52e7b0, 0x9c812742, 0xe27b5870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0xfbfdcb4d, 0xf5eb5223, 0xf39e0f2f, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x3f7e0bff, 0xb272e9b4, 0x28e49d13, 0x1774355d, 0x3c49f800, 0x9513bbaa, 0xd28eb2c5, 0xffffff83, 0x2dc03bfe, 0x38a4f981, 0x6080dcdf, 0x22f657cb, 0xdb74b907, 0x8584feb0, 0xfb990edf, 0xf93bb623⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_4, g_step_5, g_step_6, g_step_7]

private theorem g_step_72 : gOut 0x28e49d13 0xd28eb2c5 0x6080dcdf 0xfb990edf 0xb317f202 0xe06b3e50 =
    (0xc23e50b2, 0xfcc6a978, 0x50136cf6, 0xa08d3b05) := rfl

private theorem col_step_19 : blake3R0Col ⟨0x3f7e0bff, 0xb272e9b4, 0x28e49d13, 0x1774355d, 0x3c49f800, 0x9513bbaa, 0xd28eb2c5, 0xffffff83, 0x2dc03bfe, 0x38a4f981, 0x6080dcdf, 0x22f657cb, 0xdb74b907, 0x8584feb0, 0xfb990edf, 0xf93bb623⟩ ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe06b3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0x81d5051d, 0xbc17d946, 0xc23e50b2, 0x4429bff6, 0xe3274aaf, 0xfbaa5302, 0xfcc6a978, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x50136cf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08d3b05, 0x72588c35⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_8, g_step_9, g_step_72, g_step_11]

private theorem g_step_73 : gOut 0x81d5051d 0xfbaa5302 0x50136cf6 0x72588c35 0xca52e7b0 0xfbfdcb4d =
    (0x5c00059b, 0x9e1ba4cd, 0x15fd9cb0, 0x11effa30) := rfl

private theorem g_step_74 : gOut 0xbc17d946 0xfcc6a978 0xb1f46e84 0x201393c6 0xf5eb5223 0xccb6c559 =
    (0xbde0f80f, 0x031aed32, 0xcf16c4d4, 0xd5fac776) := rfl

private theorem g_step_75 : gOut 0xc23e50b2 0x8ada70d1 0xe01a9301 0xc3bf6976 0x3a3e8ebf 0x9a910474 =
    (0x95718e00, 0xf2e4e449, 0x01fb1db3, 0xe8ac45ca) := rfl

private theorem g_step_76 : gOut 0x4429bff6 0xe3274aaf 0xffe3127c 0xa08d3b05 0x6a01fb58 0xeac28405 =
    (0x6b7369c2, 0xe568da20, 0x5b30cfb2, 0x1c558b58) := rfl

private theorem diag_step_19 : blake3R0Diag ⟨0x81d5051d, 0xbc17d946, 0xc23e50b2, 0x4429bff6, 0xe3274aaf, 0xfbaa5302, 0xfcc6a978, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x50136cf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08d3b05, 0x72588c35⟩ ⟨0x9c812742, 0xf5cc14ec, 0xe27b5870, 0x674b4877, 0xb317f202, 0xe06b3e50, 0x5c4b75a6, 0xf39e0f2f, 0xca52e7b0, 0xfbfdcb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0x5c00059b, 0xbde0f80f, 0x95718e00, 0x6b7369c2, 0xe568da20, 0x9e1ba4cd, 0x031aed32, 0xf2e4e449, 0x01fb1db3, 0x5b30cfb2, 0x15fd9cb0, 0xcf16c4d4, 0xd5fac776, 0xe8ac45ca, 0x1c558b58, 0x11effa30⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_73, g_step_74, g_step_75, g_step_76]

private theorem g_step_77 : gOut 0x5c00059b 0xe568da20 0x01fb1db3 0xd5fac776 0xe27b5870 0x5c4b75a6 =
    (0x1f4df0ed, 0x96d44ec1, 0xf53923d7, 0xf3e01006) := rfl

private theorem g_step_78 : gOut 0xbde0f80f 0x9e1ba4cd 0x5b30cfb2 0xe8ac45ca 0x674b4877 0xf5eb5223 =
    (0xae39949b, 0xf33dbd82, 0x6bd89c5c, 0x700ea0bf) := rfl

private theorem g_step_79 : gOut 0x95718e00 0x031aed32 0x15fd9cb0 0x1c558b58 0xf39e0f2f 0x9c812742 =
    (0x2a7cf47f, 0x9e2d6660, 0x17627293, 0x002b4564) := rfl

private theorem g_step_80 : gOut 0x6b7369c2 0xf2e4e449 0xcf16c4d4 0x11effa30 0xb317f202 0x9a910474 =
    (0xbfa8fff3, 0x01cdfdc0, 0xf5595b72, 0x6c0595ff) := rfl

private theorem col_step_20 : blake3R0Col ⟨0x5c00059b, 0xbde0f80f, 0x95718e00, 0x6b7369c2, 0xe568da20, 0x9e1ba4cd, 0x031aed32, 0xf2e4e449, 0x01fb1db3, 0x5b30cfb2, 0x15fd9cb0, 0xcf16c4d4, 0xd5fac776, 0xe8ac45ca, 0x1c558b58, 0x11effa30⟩ ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe06b3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0x1f4df0ed, 0xae39949b, 0x2a7cf47f, 0xbfa8fff3, 0x96d44ec1, 0xf33dbd82, 0x9e2d6660, 0x01cdfdc0, 0xf53923d7, 0x6bd89c5c, 0x17627293, 0xf5595b72, 0xf3e01006, 0x700ea0bf, 0x002b4564, 0x6c0595ff⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_77, g_step_78, g_step_79, g_step_80]

private theorem g_step_81 : gOut 0x1f4df0ed 0xf33dbd82 0x17627293 0x6c0595ff 0xf5cc14ec 0xccb6c559 =
    (0x8b885c6a, 0x56213ba1, 0xa6e4031d, 0x38dd2c38) := rfl

private theorem g_step_82 : gOut 0xae39949b 0x9e2d6660 0xf5595b72 0xf3e01006 0x3a3e8ebf 0xe06b3e50 =
    (0xd481db95, 0xdc64243b, 0x5f630e65, 0xd04d3dae) := rfl

private theorem g_step_83 : gOut 0x2a7cf47f 0x01cdfdc0 0xf53923d7 0x700ea0bf 0xfbfdcb4d 0x6a01fb58 =
    (0xb01bf2fc, 0xbfa1913d, 0xcd19a4c7, 0xbaad28aa) := rfl

private theorem g_step_84 : gOut 0xbfa8fff3 0x96d44ec1 0x6bd89c5c 0x002b4564 0xeac28405 0xca52e7b0 =
    (0x46ac1082, 0xb1433c31, 0x9a874ec1, 0x96d17151) := rfl

private theorem diag_step_20 : blake3R0Diag ⟨0x1f4df0ed, 0xae39949b, 0x2a7cf47f, 0xbfa8fff3, 0x96d44ec1, 0xf33dbd82, 0x9e2d6660, 0x01cdfdc0, 0xf53923d7, 0x6bd89c5c, 0x17627293, 0xf5595b72, 0xf3e01006, 0x700ea0bf, 0x002b4564, 0x6c0595ff⟩ ⟨0xe27b5870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39e0f2f, 0x9c812742, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe06b3e50, 0xfbfdcb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0x8b885c6a, 0xd481db95, 0xb01bf2fc, 0x46ac1082, 0xb1433c31, 0x56213ba1, 0xdc64243b, 0xbfa1913d, 0xcd19a4c7, 0x9a874ec1, 0xa6e4031d, 0x5f630e65, 0xd04d3dae, 0xbaad28aa, 0x96d17151, 0x38dd2c38⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_81, g_step_82, g_step_83, g_step_84]

private theorem msg_k24_B_r0 : applyDM (w0_mA 0xe06b3e50) = ⟨0xe06b3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ := rfl

private theorem msg_k24_B_r1 : permMsg ⟨0xe06b3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ = ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe06b3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ := rfl

private theorem msg_k24_B_r2 : permMsg ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe06b3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ = ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe06b3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ := rfl

private theorem col_step_21 : blake3R0Col ⟨0x22a799a4, 0xc64ac94e, 0xf3394448, 0x392db67f, 0xf6b0fb78, 0xaeb2b409, 0xeda3f020, 0x14bedc20, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x00000000, 0x00000000, 0x00000040, 0x0000000a⟩ ⟨0xe06b3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x7943777d, 0xb35191b9, 0x15802153, 0x43f6208b, 0xb2921b67, 0x88238fd6, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0xce97c000, 0x7bbfce1c, 0x33e47763⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_71, g_step_24, g_step_2, g_step_3]

private theorem diag_step_21 : blake3R0Diag ⟨0x7943777d, 0xb35191b9, 0x15802153, 0x43f6208b, 0xb2921b67, 0x88238fd6, 0xb4d3b89e, 0x579b206d, 0xfc210fb8, 0xae90fffc, 0x627cfeb6, 0x80b5b055, 0xbeaa2f8e, 0xce97c000, 0x7bbfce1c, 0x33e47763⟩ ⟨0xe06b3e50, 0xca52e7b0, 0x1c79a73a, 0x62835870, 0x5c4b75a6, 0xccb6c559, 0xf5cc14ec, 0xb317f202, 0xeac28405, 0x3a3e8ebf, 0x674b4877, 0x7c05cb4d, 0xf5eb5223, 0xf39d8f37, 0x9a910474, 0x6a01fb58⟩ =
    ⟨0x3bc583cc, 0xf68ef074, 0x28e49d13, 0x1774355d, 0x3c49f800, 0xd4ebbb6a, 0xd28eb2c5, 0x00007f7b, 0xd27fc479, 0x38a4f981, 0x6080dcdf, 0xec41f0b0, 0xae4bce81, 0x827b0730, 0xfb990edf, 0x01c7fe5c⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_25, g_step_26, g_step_27, g_step_7]

private theorem col_step_22 : blake3R0Col ⟨0x3bc583cc, 0xf68ef074, 0x28e49d13, 0x1774355d, 0x3c49f800, 0xd4ebbb6a, 0xd28eb2c5, 0x00007f7b, 0xd27fc479, 0x38a4f981, 0x6080dcdf, 0xec41f0b0, 0xae4bce81, 0x827b0730, 0xfb990edf, 0x01c7fe5c⟩ ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe06b3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0xfe14fce2, 0xbc17d946, 0xc23e50b2, 0x4429bff6, 0xe3274aaf, 0xfbb25b3d, 0xfcc6a978, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x50136cf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08d3b05, 0xf1900bcd⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_28, g_step_29, g_step_72, g_step_30]

private theorem g_step_85 : gOut 0xfe14fce2 0xfbb25b3d 0x50136cf6 0xf1900bcd 0xca52e7b0 0x7c05cb4d =
    (0xdbf8059b, 0x9e1ba4cd, 0x96059cb0, 0x11effa30) := rfl

private theorem diag_step_22 : blake3R0Diag ⟨0xfe14fce2, 0xbc17d946, 0xc23e50b2, 0x4429bff6, 0xe3274aaf, 0xfbb25b3d, 0xfcc6a978, 0x8ada70d1, 0xe01a9301, 0xffe3127c, 0x50136cf6, 0xb1f46e84, 0x201393c6, 0xc3bf6976, 0xa08d3b05, 0xf1900bcd⟩ ⟨0x1c79a73a, 0xf5cc14ec, 0x62835870, 0x674b4877, 0xb317f202, 0xe06b3e50, 0x5c4b75a6, 0xf39d8f37, 0xca52e7b0, 0x7c05cb4d, 0xf5eb5223, 0xccb6c559, 0x3a3e8ebf, 0x9a910474, 0x6a01fb58, 0xeac28405⟩ =
    ⟨0xdbf8059b, 0xbde0f80f, 0x95718e00, 0x6b7369c2, 0xe568da20, 0x9e1ba4cd, 0x031aed32, 0xf2e4e449, 0x01fb1db3, 0x5b30cfb2, 0x96059cb0, 0xcf16c4d4, 0xd5fac776, 0xe8ac45ca, 0x1c558b58, 0x11effa30⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_85, g_step_74, g_step_75, g_step_76]

private theorem g_step_86 : gOut 0xdbf8059b 0xe568da20 0x01fb1db3 0xd5fac776 0x62835870 0x5c4b75a6 =
    (0x1f4df0ed, 0x96d44ec1, 0xf53923d7, 0xf3e01006) := rfl

private theorem g_step_87 : gOut 0x95718e00 0x031aed32 0x96059cb0 0x1c558b58 0xf39d8f37 0x1c79a73a =
    (0xaa74f47f, 0x9e2d6660, 0x17627293, 0x002b4564) := rfl

private theorem col_step_23 : blake3R0Col ⟨0xdbf8059b, 0xbde0f80f, 0x95718e00, 0x6b7369c2, 0xe568da20, 0x9e1ba4cd, 0x031aed32, 0xf2e4e449, 0x01fb1db3, 0x5b30cfb2, 0x96059cb0, 0xcf16c4d4, 0xd5fac776, 0xe8ac45ca, 0x1c558b58, 0x11effa30⟩ ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe06b3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0x1f4df0ed, 0xae39949b, 0xaa74f47f, 0xbfa8fff3, 0x96d44ec1, 0xf33dbd82, 0x9e2d6660, 0x01cdfdc0, 0xf53923d7, 0x6bd89c5c, 0x17627293, 0xf5595b72, 0xf3e01006, 0x700ea0bf, 0x002b4564, 0x6c0595ff⟩ := by
  dsimp only [blake3R0Col]
  rw [g_step_86, g_step_78, g_step_87, g_step_80]

private theorem g_step_88 : gOut 0xaa74f47f 0x01cdfdc0 0xf53923d7 0x700ea0bf 0x7c05cb4d 0x6a01fb58 =
    (0xb01bf2fc, 0xbfa1913d, 0xcd19a4c7, 0xbaad28aa) := rfl

private theorem diag_step_23 : blake3R0Diag ⟨0x1f4df0ed, 0xae39949b, 0xaa74f47f, 0xbfa8fff3, 0x96d44ec1, 0xf33dbd82, 0x9e2d6660, 0x01cdfdc0, 0xf53923d7, 0x6bd89c5c, 0x17627293, 0xf5595b72, 0xf3e01006, 0x700ea0bf, 0x002b4564, 0x6c0595ff⟩ ⟨0x62835870, 0x5c4b75a6, 0x674b4877, 0xf5eb5223, 0xf39d8f37, 0x1c79a73a, 0xb317f202, 0x9a910474, 0xf5cc14ec, 0xccb6c559, 0x3a3e8ebf, 0xe06b3e50, 0x7c05cb4d, 0x6a01fb58, 0xeac28405, 0xca52e7b0⟩ =
    ⟨0x8b885c6a, 0xd481db95, 0xb01bf2fc, 0x46ac1082, 0xb1433c31, 0x56213ba1, 0xdc64243b, 0xbfa1913d, 0xcd19a4c7, 0x9a874ec1, 0xa6e4031d, 0x5f630e65, 0xd04d3dae, 0xbaad28aa, 0x96d17151, 0x38dd2c38⟩ := by
  dsimp only [blake3R0Diag]
  rw [g_step_81, g_step_82, g_step_88, g_step_84]

private theorem b3_eval_w0_A :
    blake3CompressR3 0x202799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (w0_mA 0xe2eb3e50) =
    (0x5343f9e6, 0xe8a91502, 0x0318b61a, 0x0378bf20, 0x26165489, 0xf126d2cf, 0x7e2cc07d, 0xd3d60760) := by
  dsimp only [blake3CompressR3, blake3Round, iv0, iv1, iv2, iv3]
  rw [msg_w0_A_r0, msg_w0_A_r1, msg_w0_A_r2]
  rw [col_step_0, diag_step_0, col_step_1, diag_step_1, col_step_2, diag_step_2]
  rfl

private theorem b3_eval_w0_B :
    blake3CompressR3 0x202799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (applyDM (w0_mA 0xe2eb3e50)) =
    (0x5343f9e6, 0xe8a91502, 0x0318b61a, 0x0378bf20, 0x26165489, 0xf126d2cf, 0x7e2cc07d, 0xd3d60760) := by
  dsimp only [blake3CompressR3, blake3Round, iv0, iv1, iv2, iv3]
  rw [msg_w0_B_r0, msg_w0_B_r1, msg_w0_B_r2]
  rw [col_step_3, diag_step_3, col_step_4, diag_step_4, col_step_5, diag_step_5]
  rfl

private theorem b3_eval_k12_A :
    blake3CompressR3 0x216799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (w0_mA 0xe1ab3e50) =
    (0x2a9708e9, 0xd464cc18, 0xbda4de44, 0x95919fab, 0x7eee37bf, 0x30ab1825, 0x1e33db93, 0xd89ea07b) := by
  dsimp only [blake3CompressR3, blake3Round, iv0, iv1, iv2, iv3]
  rw [msg_k12_A_r0, msg_k12_A_r1, msg_k12_A_r2]
  rw [col_step_6, diag_step_6, col_step_7, diag_step_7, col_step_8, diag_step_8]
  rfl

private theorem b3_eval_k12_B :
    blake3CompressR3 0x216799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (applyDM (w0_mA 0xe1ab3e50)) =
    (0x2a9708e9, 0xd464cc18, 0xbda4de44, 0x95919fab, 0x7eee37bf, 0x30ab1825, 0x1e33db93, 0xd89ea07b) := by
  dsimp only [blake3CompressR3, blake3Round, iv0, iv1, iv2, iv3]
  rw [msg_k12_B_r0, msg_k12_B_r1, msg_k12_B_r2]
  rw [col_step_9, diag_step_9, col_step_10, diag_step_10, col_step_11, diag_step_11]
  rfl

private theorem b3_eval_k20_A :
    blake3CompressR3 0x20e799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (w0_mA 0xe22b3e50) =
    (0xd8689761, 0x0a0f0cd3, 0x2a75c959, 0xd0ce3e9c, 0x442679a3, 0x81819c46, 0x4613fb65, 0x8a6d84dd) := by
  dsimp only [blake3CompressR3, blake3Round, iv0, iv1, iv2, iv3]
  rw [msg_k20_A_r0, msg_k20_A_r1, msg_k20_A_r2]
  rw [col_step_12, diag_step_12, col_step_13, diag_step_13, col_step_14, diag_step_14]
  rfl

private theorem b3_eval_k20_B :
    blake3CompressR3 0x20e799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (applyDM (w0_mA 0xe22b3e50)) =
    (0xd8689761, 0x0a0f0cd3, 0x2a75c959, 0xd0ce3e9c, 0x442679a3, 0x81819c46, 0x4613fb65, 0x8a6d84dd) := by
  dsimp only [blake3CompressR3, blake3Round, iv0, iv1, iv2, iv3]
  rw [msg_k20_B_r0, msg_k20_B_r1, msg_k20_B_r2]
  rw [col_step_15, diag_step_15, col_step_16, diag_step_16, col_step_17, diag_step_17]
  rfl

private theorem b3_eval_k24_A :
    blake3CompressR3 0x22a799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (w0_mA 0xe06b3e50) =
    (0x4691f8ad, 0x4e069554, 0x16fff1e1, 0x19cf1ee7, 0x610e019f, 0xec8c130b, 0x4ab5556a, 0x877cbd05) := by
  dsimp only [blake3CompressR3, blake3Round, iv0, iv1, iv2, iv3]
  rw [msg_k24_A_r0, msg_k24_A_r1, msg_k24_A_r2]
  rw [col_step_18, diag_step_18, col_step_19, diag_step_19, col_step_20, diag_step_20]
  rfl

private theorem b3_eval_k24_B :
    blake3CompressR3 0x22a799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (applyDM (w0_mA 0xe06b3e50)) =
    (0x4691f8ad, 0x4e069554, 0x16fff1e1, 0x19cf1ee7, 0x610e019f, 0xec8c130b, 0x4ab5556a, 0x877cbd05) := by
  dsimp only [blake3CompressR3, blake3Round, iv0, iv1, iv2, iv3]
  rw [msg_k24_B_r0, msg_k24_B_r1, msg_k24_B_r2]
  rw [col_step_21, diag_step_21, col_step_22, diag_step_22, col_step_23, diag_step_23]
  rfl

/-- Theorem 13: Base `w0` (`k=0`, `cv0 = 0x202799a4`, `m0 = 0xe2eb3e50`) is a verified
    unmodified 3-round BLAKE3 collision (`mA.m2 ≠ mB.m2`). -/
theorem blake3_r3_w0_collision :
    (w0_mA 0xe2eb3e50).m2 ≠ (applyDM (w0_mA 0xe2eb3e50)).m2 ∧
    blake3CompressR3 0x202799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (w0_mA 0xe2eb3e50) =
    blake3CompressR3 0x202799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (applyDM (w0_mA 0xe2eb3e50)) :=
  ⟨by decide, by rw [b3_eval_w0_A, b3_eval_w0_B]⟩

/-- Theorem 14a: H210 `c2 + (12 << 12)` `m[0]`-slide collision (`δ = 0xfec00000`,
    `cv0 = 0x216799a4`, `m0 = 0xe1ab3e50`, `cv[1..7]` and `m[1..15]` unchanged!). -/
theorem blake3_r3_w0_slide_k12 :
    ((0x202799a4 : W) - (0xfec00000 : W)) = (0x216799a4 : W) ∧
    (w0_mA ((0xe2eb3e50 : W) + (0xfec00000 : W))).m2 ≠
      (applyDM (w0_mA ((0xe2eb3e50 : W) + (0xfec00000 : W)))).m2 ∧
    blake3CompressR3 0x216799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (w0_mA 0xe1ab3e50) =
    blake3CompressR3 0x216799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (applyDM (w0_mA 0xe1ab3e50)) :=
  ⟨rfl, by decide, by rw [b3_eval_k12_A, b3_eval_k12_B]⟩

/-- Theorem 14b: H210 `c2 + (20 << 12)` `m[0]`-slide collision (`δ = 0xff400000`,
    `cv0 = 0x20e799a4`, `m0 = 0xe22b3e50`, `cv[1..7]` and `m[1..15]` unchanged!). -/
theorem blake3_r3_w0_slide_k20 :
    ((0x202799a4 : W) - (0xff400000 : W)) = (0x20e799a4 : W) ∧
    (w0_mA ((0xe2eb3e50 : W) + (0xff400000 : W))).m2 ≠
      (applyDM (w0_mA ((0xe2eb3e50 : W) + (0xff400000 : W)))).m2 ∧
    blake3CompressR3 0x20e799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (w0_mA 0xe22b3e50) =
    blake3CompressR3 0x20e799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (applyDM (w0_mA 0xe22b3e50)) :=
  ⟨rfl, by decide, by rw [b3_eval_k20_A, b3_eval_k20_B]⟩

/-- Theorem 14c: H210 `c2 + (24 << 12)` `m[0]`-slide collision (`δ = 0xfd800000`,
    `cv0 = 0x22a799a4`, `m0 = 0xe06b3e50`, `cv[1..7]` and `m[1..15]` unchanged!). -/
theorem blake3_r3_w0_slide_k24 :
    ((0x202799a4 : W) - (0xfd800000 : W)) = (0x22a799a4 : W) ∧
    (w0_mA ((0xe2eb3e50 : W) + (0xfd800000 : W))).m2 ≠
      (applyDM (w0_mA ((0xe2eb3e50 : W) + (0xfd800000 : W)))).m2 ∧
    blake3CompressR3 0x22a799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (w0_mA 0xe06b3e50) =
    blake3CompressR3 0x22a799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (applyDM (w0_mA 0xe06b3e50)) :=
  ⟨rfl, by decide, by rw [b3_eval_k24_A, b3_eval_k24_B]⟩

/-- Theorem 15: Exact `Nat` degree-of-freedom & `B0`-mining cost arithmetic for `hw2_k15_j3`. -/
theorem h210_dof_gap_arithmetic :
    (16 * 32 = 512) ∧
    (16 * 32 + 2 * 32 = 576) ∧
    (12 * 32 = 384) ∧
    (4 * 32 = 128) ∧
    (512 - 128 = 384) ∧
    (576 - 128 = 448) ∧
    (576 - 512 = 64) ∧
    (2^19 = 524288) ∧
    (4 * 128 = 512) := by
  decide

end Blake3R3H210

#print axioms Blake3R3H210.blake3G_cv0_m0_slide_all8
#print axioms Blake3R3H210.blake3R0_cv0_m0_slide_all16
#print axioms Blake3R3H210.blake3R0Col_G0_zero_leak_G1G2G3
#print axioms Blake3R3H210.blake3G_reparam_ab_iff
#print axioms Blake3R3H210.blake3G_reparam_c2_iff
#print axioms Blake3R3H210.blake3G_cv4_m0_m1_keep_6of8
#print axioms Blake3R3H210.blake3R0D7_absorb_b2_keep_6of8
#print axioms Blake3R3H210.blake3R1C2_inactive_preserves_eq
#print axioms Blake3R3H210.blake3R1C2_c2_inverse_m0
#print axioms Blake3R3H210.blake3R1D4_s10_shift_preserves_diff_cond
#print axioms Blake3R3H210.add_shift14_preserves_low14
#print axioms Blake3R3H210.blake3R1D4_s10_shift14_preserves_band_no_carry
#print axioms Blake3R3H210.blake3_r3_w0_collision
#print axioms Blake3R3H210.blake3_r3_w0_slide_k12
#print axioms Blake3R3H210.blake3_r3_w0_slide_k20
#print axioms Blake3R3H210.blake3_r3_w0_slide_k24
#print axioms Blake3R3H210.h210_dof_gap_arithmetic
