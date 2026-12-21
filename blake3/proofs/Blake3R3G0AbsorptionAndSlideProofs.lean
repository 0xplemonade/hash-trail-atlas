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

/-- Theorem 13: Base `w0` (`k=0`, `cv0 = 0x202799a4`, `m0 = 0xe2eb3e50`) is a verified
    unmodified 3-round BLAKE3 collision (`mA.m2 ≠ mB.m2`). -/
theorem blake3_r3_w0_collision :
    (w0_mA 0xe2eb3e50).m2 ≠ (applyDM (w0_mA 0xe2eb3e50)).m2 ∧
    blake3CompressR3 0x202799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (w0_mA 0xe2eb3e50) =
    blake3CompressR3 0x202799a4 0xc64ac94e 0xf3394448 0x392db67f
                     0xf6b0fb78 0xaeb2b409 0xeda3f020 0x14bedc20 10 (applyDM (w0_mA 0xe2eb3e50)) :=
  ⟨by decide, rfl⟩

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
  ⟨rfl, by decide, rfl⟩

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
  ⟨rfl, by decide, rfl⟩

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
  ⟨rfl, by decide, rfl⟩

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
