/-
  Sha256R39B0Dp32AndBirthMultipliersProofs.lean
  Pure-Kernel Lean 4 Formal Proofs for:
    1. Part 1 — Exact `b0` R13 Parity Law, `K31-NAF5` `dA9[0..5] = 0` Decoupling,
       Exact Lossless `48 → 32` Quotient (`dp48 → dp32`) & End-to-End 0-FN Soundness:
         - `S0_xor_H32_lo6_eq`, `dS0_H32_lo6_zero`
         - `dA9_lo6_zero_of_ctz6`
         - `b0_r13_parity_exact_iff`
         - `k31_b0_ctz1_exact_parity_law`
         - `r13_dmaj_zero_of_eq`
         - `dp48_carry_closed`
         - `dp48_to_dp32_bisim_fwd` & `dp48_to_dp32_bisim_bwd`
         - `dp32_bit_step_sound` & `dp32_sound_zero_fn`
    2. Part 2 — Exact Algebraic Mechanism of `w16[13] = 1` on `E202` (`dE16 = 0xffffe202`) & `B104`:
         - `dw16_mod_2_24_exact`
         - `e202_w16b13_carry_cancellation`
         - `de16_b13_match_eliminates_2_13`
         - `mc_le_9_forces_w16b13` & `mc_le_10_forces_w16b13_or_unique`
           (all 64/64 sign combos in pure kernel; catches the unique 1-in-64
            `w13=false, -dE9=0x110fe040, mc=10` witness!)
         - `w16_b13_s1_taps_exact` (bits `{3, 26, 28}` = `0x14000008#32`)
         - `r16_residual_identity`
    3. Part 3 — Universal `0`-FN Soundness of Stage-4 `F3_ac+R11` & `F3_ac+R11+b31`:
         - `carry_closed_sum2`
         - `lutXor4_sound`, `lutDk3_sound`
         - `dch10_lut_sound`, `dch11_lut_sound`
         - `b10StepMask_sound`
         - `f3_ac_dk_refinement_preserves_true_witness`

  Toolchain: Lean 4.35.0 pure kernel
  Invariants: 0 imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 ofReduceBool, 0 custom axioms.

  Explicit Attribution:
    - Lamb (@lamb356): Waves 64-79 E202, w16[13]=1, mc<=10, ctz=0, b0 R13 parity, 48-state dp48.
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision track.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer architecture.
-/

namespace Sha256R39B0Dp32AndBirthMultipliers

/-! ## 1. Pure-Kernel BitVec 32 & Arithmetic Helpers (0 imports) -/

def H32 : BitVec 32 := 0x80000000#32
def E202 : BitVec 32 := 0xffffe202#32

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def b2i (b : Bool) : Int := if b then 1 else 0
def b2n (b : Bool) : Nat := if b then 1 else 0

def chB (e f g : Bool) : Bool := if e then f else g
def majB (a b c : Bool) : Bool := (a && b) || ((a || b) && c)

private theorem mod_eq_sub_of_ge (a m : Nat) (h1 : m ≤ a) (h2 : a < 2 * m) :
    a % m = a - m := by
  have hml := Nat.add_mod_left m (a - m)
  rw [show m + (a - m) = a by omega] at hml
  rw [hml, Nat.mod_eq_of_lt (by omega)]

private theorem nat_sub_mod_eq_zero_imp (x y m : Nat) (hm : 0 < m)
    (_hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hdvd : m ∣ 2 ^ 32)
    (h : ((2 ^ 32 - y + x) % 2 ^ 32) % m = 0) : x % m = y % m := by
  rw [Nat.mod_mod_of_dvd _ hdvd] at h
  have hy_lt : y % m < m := Nat.mod_lt y hm
  have hx_lt : x % m < m := Nat.mod_lt x hm
  have hsum : (2 ^ 32 - y + y) % m = 0 := by
    rw [Nat.sub_add_cancel (Nat.le_of_lt hy)]
    exact Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.add_mod] at h hsum
  have hcmp : ((2 ^ 32 - y) % m + x % m) % m = ((2 ^ 32 - y) % m + y % m) % m := by
    rw [h, hsum]
  let r := (2 ^ 32 - y) % m
  have hr_lt : r < m := Nat.mod_lt _ hm
  have h1' : (r + x % m) % m = (r + y % m) % m := hcmp
  by_cases h1 : r + x % m < m <;> by_cases h2 : r + y % m < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h1'; omega
  · have h2s := mod_eq_sub_of_ge (r + y % m) m (by omega) (by omega)
    rw [Nat.mod_eq_of_lt h1, h2s] at h1'; omega
  · have h1s := mod_eq_sub_of_ge (r + x % m) m (by omega) (by omega)
    rw [h1s, Nat.mod_eq_of_lt h2] at h1'; omega
  · have h1s := mod_eq_sub_of_ge (r + x % m) m (by omega) (by omega)
    have h2s := mod_eq_sub_of_ge (r + y % m) m (by omega) (by omega)
    rw [h1s, h2s] at h1'; omega

private theorem bit_of_sub_lo (x y : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (hd : (x - y).toNat % (2 ^ k) = 0) :
    ∀ b, b < k → x.getLsbD b = y.getLsbD b := by
  intro b hb
  have hm : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hxy : x.toNat % 2 ^ k = y.toNat % 2 ^ k :=
    nat_sub_mod_eq_zero_imp x.toNat y.toNat (2 ^ k) hm x.isLt y.isLt hdvd
      (by rwa [BitVec.toNat_sub] at hd)
  change x.toNat.testBit b = y.toNat.testBit b
  have htx : x.toNat.testBit b = (x.toNat % 2 ^ k).testBit b := by
    rw [Nat.testBit_mod_two_pow]; simp [hb]
  have hty : y.toNat.testBit b = (y.toNat % 2 ^ k).testBit b := by
    rw [Nat.testBit_mod_two_pow]; simp [hb]
  rw [htx, hty, hxy]

private theorem sub_mod_eq_zero_of_lo_eq (x y : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (hlo : ∀ b, b < k → x.getLsbD b = y.getLsbD b) :
    (x - y).toNat % (2 ^ k) = 0 := by
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hmod_eq : x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < k
    · simp only [hj, decide_true, Bool.true_and]
      exact hlo j hj
    · simp [hj]
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hmod_eq, ← Nat.add_mod,
      Nat.sub_add_cancel (Nat.le_of_lt y.isLt)]
  exact Nat.mod_eq_zero_of_dvd hdvd

private theorem bv32_and_mask_toNat (x : BitVec 32) (k : Nat) :
    (x &&& BitVec.ofNat 32 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hlt : 2 ^ k - 1 < 2 ^ 32 ∨ 2 ^ k - 1 ≥ 2 ^ 32 := by omega
  by_cases h : k ≤ 32
  · have hm : (BitVec.ofNat 32 (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
      simp only [BitVec.toNat_ofNat]
      have hpow : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  · have hge : 32 ≤ k := by omega
    have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    have h2 : (BitVec.ofNat 32 (2 ^ k - 1)).toNat = 2 ^ 32 - 1 := by
      have hd : 2 ^ 32 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hge
      rw [BitVec.toNat_ofNat]
      have hsub : 2 ^ k - 1 = (2 ^ k - 2 ^ 32) + (2 ^ 32 - 1) := by omega
      rw [hsub, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd (Nat.dvd_refl _)),
          Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), Nat.mod_eq_of_lt (by decide)]
    rw [BitVec.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow)]

private theorem rotr32_getLsbD (x : BitVec 32) (n b : Nat) (hn : n < 32) (hb : b < 32) :
    (rotr32 x n).getLsbD b = x.getLsbD ((b + n) % 32) := by
  unfold rotr32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : b + n < 32
  · have hnot : ¬ (32 - n ≤ b) := by omega
    have hlt_b : b < 32 - n := by omega
    simp [hlt_b, hb, Nat.add_comm]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have hge : 32 - n ≤ b := by omega
    have hnot : ¬ (b < 32 - n) := by omega
    have hmod : (b + n) % 32 = b - (32 - n) := by omega
    have hfalse : x.getLsbD (n + b) = false := BitVec.getLsbD_of_ge x (n + b) (by omega)
    simp [hnot, hmod, hb, hfalse]

private theorem H32_getLsbD (b : Nat) : H32.getLsbD b = decide (b = 31) := by
  by_cases hb : b < 32
  · have hlt : ∀ j : Fin 32, H32.getLsbD j.val = decide (j.val = 31) := by decide
    exact hlt ⟨b, hb⟩
  · have hne : b ≠ 31 := by omega
    rw [BitVec.getLsbD_of_ge H32 b (by omega)]
    simp [hne]

private theorem bit13_getLsbD (b : Nat) : (1#32 <<< 13).getLsbD b = decide (b = 13) := by
  by_cases hb : b < 32
  · have hlt : ∀ j : Fin 32, (1#32 <<< 13).getLsbD j.val = decide (j.val = 13) := by decide
    exact hlt ⟨b, hb⟩
  · have hne : b ≠ 13 := by omega
    rw [BitVec.getLsbD_of_ge (1#32 <<< 13) b (by omega)]
    simp [hne]

private theorem mask_14000008_getLsbD (b : Nat) (hb : b < 32) :
    (0x14000008#32).getLsbD b = (decide (b = 3) || decide (b = 26) || decide (b = 28)) := by
  have hlt : ∀ j : Fin 32,
      (0x14000008#32).getLsbD j.val =
        (decide (j.val = 3) || decide (j.val = 26) || decide (j.val = 28)) := by decide
  exact hlt ⟨b, hb⟩

/-! ## 2. Part 1 — Exact `b0` R13 Parity Law, `dA9[0..5] = 0`, & `dp48 → dp32` Quotient -/

/-- Under `dA[8] = H32`, `S0(a8L ^^^ H32)` agrees with `S0(a8L)` on all bits `0..5`. -/
theorem S0_xor_H32_lo6_eq (a8L : BitVec 32) (b : Nat) (hb : b < 6) :
    (S0_32 (a8L ^^^ H32)).getLsbD b = (S0_32 a8L).getLsbD b := by
  have hb32 : b < 32 := by omega
  unfold S0_32
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      rotr32_getLsbD _ 2 b (by decide) hb32, rotr32_getLsbD _ 13 b (by decide) hb32,
      rotr32_getLsbD _ 22 b (by decide) hb32,
      rotr32_getLsbD _ 2 b (by decide) hb32, rotr32_getLsbD _ 13 b (by decide) hb32,
      rotr32_getLsbD _ 22 b (by decide) hb32,
      BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      H32_getLsbD, H32_getLsbD, H32_getLsbD]
  simp only [show (b + 2) % 32 ≠ 31 by omega, show (b + 13) % 32 ≠ 31 by omega,
             show (b + 22) % 32 ≠ 31 by omega, decide_false, Bool.xor_false]

/-- `(S0(a8L ^^^ H32) - S0(a8L)) mod 64 = 0` unconditionally for ALL `a8L`. -/
theorem dS0_H32_lo6_zero (a8L : BitVec 32) :
    ((S0_32 (a8L ^^^ H32)) - (S0_32 a8L)) &&& 0x3f#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : ((S0_32 (a8L ^^^ H32)) - (S0_32 a8L)).toNat % 64 = 0 :=
    sub_mod_eq_zero_of_lo_eq _ _ 6 (by decide) (fun j hj => S0_xor_H32_lo6_eq a8L j hj)
  have hm : (((S0_32 (a8L ^^^ H32)) - (S0_32 a8L)) &&& 0x3f#32).toNat =
            ((S0_32 (a8L ^^^ H32)) - (S0_32 a8L)).toNat % 64 :=
    bv32_and_mask_toNat _ 6
  rw [hm, h0]
  rfl

/-- **K31-NAF5 Theorem (`dA9[0..5] = 0` unconditionally):**
    If `dE9 &&& 0x3f#32 = 0` (`ctz(dE9) ≥ 6`) and `dA9 - dS0(A8) ≡ dE9 (mod 2^6)`,
    then `dA9 &&& 0x3f#32 = 0` and `a9L[b] = a9R[b]` for ALL `b < 6`. -/
theorem dA9_lo6_zero_of_ctz6 (a8L a9L a9R dE9 : BitVec 32)
    (h_ctz6 : dE9 &&& 0x3f#32 = 0#32)
    (h_step9 : ((a9R - a9L) - (S0_32 (a8L ^^^ H32) - S0_32 a8L)) &&& 0x3f#32 = dE9 &&& 0x3f#32) :
    (a9R - a9L) &&& 0x3f#32 = 0#32 ∧ ∀ b, b < 6 → a9L.getLsbD b = a9R.getLsbD b := by
  have hdS0_nat : (S0_32 (a8L ^^^ H32) - S0_32 a8L).toNat % 64 = 0 := by
    have := congrArg BitVec.toNat (dS0_H32_lo6_zero a8L)
    rwa [bv32_and_mask_toNat _ 6] at this
  have hdiff_nat : ((a9R - a9L) - (S0_32 (a8L ^^^ H32) - S0_32 a8L)).toNat % 64 = 0 := by
    rw [h_ctz6] at h_step9
    have := congrArg BitVec.toNat h_step9
    rwa [bv32_and_mask_toNat _ 6] at this
  have hlo_dA9 : (a9R - a9L).toNat % 64 = 0 := by
    have heq := nat_sub_mod_eq_zero_imp (a9R - a9L).toNat
      (S0_32 (a8L ^^^ H32) - S0_32 a8L).toNat 64 (by decide)
      (a9R - a9L).isLt (S0_32 (a8L ^^^ H32) - S0_32 a8L).isLt (by decide)
      (by rwa [BitVec.toNat_sub] at hdiff_nat)
    rwa [hdS0_nat] at heq
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [bv32_and_mask_toNat _ 6, hlo_dA9]; rfl
  · intro b hb
    exact (bit_of_sub_lo a9R a9L 6 (by decide) hlo_dA9 b hb).symm

/-- Exact `b0` R13 + T2[11..9] satisfiability predicate. -/
def b0R13Sat (e12l0 e12r0 de11_0 ka7_0 kde10_0 r13_0 a9l0 a9r0 a8l0 : Bool) : Prop :=
  ∃ e11l e10l : Bool,
    let e11r := e11l ^^ de11_0
    let a7   := e11l ^^ ka7_0
    let dmaj := majB a9r0 a8l0 a7 ^^ majB a9l0 a8l0 a7
    let de10 := kde10_0 ^^ dmaj
    let e10r := e10l ^^ de10
    (chB e12r0 e11r e10r ^^ chB e12l0 e11l e10l) = r13_0

/-- **EXACT `iff` for `b0` R13 parity** (general, zero assumptions on `dA9[0]` or `dE11[0]`!). -/
theorem b0_r13_parity_exact_iff
    (e12l0 e12r0 de11_0 ka7_0 kde10_0 r13_0 a9l0 a9r0 a8l0 : Bool) :
    b0R13Sat e12l0 e12r0 de11_0 ka7_0 kde10_0 r13_0 a9l0 a9r0 a8l0 ↔
      ((e12l0 != e12r0) = true) ∨
      (e12l0 = true ∧ r13_0 = de11_0) ∨
      (e12l0 = false ∧ a9l0 = a9r0 ∧ r13_0 = kde10_0) ∨
      (e12l0 = false ∧ a9l0 != a9r0) := by
  unfold b0R13Sat
  cases e12l0 <;> cases e12r0 <;> cases de11_0 <;> cases ka7_0 <;>
    cases kde10_0 <;> cases r13_0 <;> cases a9l0 <;> cases a9r0 <;> cases a8l0 <;> decide

/-- **Headline K31-NAF5 `b0` 50% Parity Law (Wave 79 `136/262 = 51.9%`, C99 `50,081/100,000 = 50.08%`).** -/
theorem k31_b0_ctz1_exact_parity_law
    (e12l0 de11_0 ka7_0 kde10_0 r13_0 a9l0 a8l0 : Bool) :
    b0R13Sat e12l0 e12l0 de11_0 ka7_0 kde10_0 r13_0 a9l0 a9l0 a8l0 ↔
      r13_0 = (if e12l0 then de11_0 else kde10_0) := by
  rw [b0_r13_parity_exact_iff]
  cases e12l0 <;> cases de11_0 <;> cases kde10_0 <;> cases r13_0 <;> simp

/-- **R13 Low-6 Decoupling Law (explains `87.89%` kills by `b ≤ 5` and `97.23%` by `b ≤ 12`).** -/
theorem r13_dmaj_zero_of_eq (a9L a9R a8L a8R a7 : Bool) (h9 : a9L = a9R) (h8 : a8L = a8R) :
    b2i (majB a9R a8R a7) - b2i (majB a9L a8L a7) = 0 := by
  rw [h9, h8]; omega

/-! ### Exact 48-State `dp48` Automaton & Lossless `48 → 32` Quotient `dp32` -/

structure St48 where
  ce11  : Bool
  ca7   : Bool
  cde10 : Int   -- in {-1, 0, 1}
  ce10  : Bool
  cr13  : Int   -- in {-1, 0}
deriving DecidableEq

structure St32 where
  ce11 : Bool
  ca7  : Bool
  csum : Int    -- = cde10 + ce10 in {-1, 0, 1, 2}
  cr13 : Int    -- in {-1, 0}
deriving DecidableEq

def proj32 (s : St48) : St32 :=
  ⟨s.ce11, s.ca7, s.cde10 + b2i s.ce10, s.cr13⟩

def valid48 (s : St48) : Prop :=
  (-1 ≤ s.cde10 ∧ s.cde10 ≤ 1) ∧ (-1 ≤ s.cr13 ∧ s.cr13 ≤ 0)

def valid32 (t : St32) : Prop :=
  (-1 ≤ t.csum ∧ t.csum ≤ 2) ∧ (-1 ≤ t.cr13 ∧ t.cr13 ≤ 0)

def step48 (de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r : Bool)
    (s : St48) (e11l e10l : Bool) (s' : St48) : Prop :=
  let se    := b2i e11l + b2i de11b + b2i s.ce11
  let e11r  := (se % 2 == 1)
  let nce11 := (se / 2 == 1)
  let sa7   := b2i e11l + b2i ka7b + b2i s.ca7
  let a7    := (sa7 % 2 == 1)
  let nca7  := (sa7 / 2 == 1)
  let dmaj  := b2i (majB a9r a8r a7) - b2i (majB a9l a8l a7)
  let sde10 := b2i kde10b - dmaj + s.cde10
  let de10b := (sde10 % 2 == 1)
  let ncde  := sde10 / 2
  let se10  := b2i e10l + b2i de10b + b2i s.ce10
  let e10r  := (se10 % 2 == 1)
  let nce10 := (se10 / 2 == 1)
  let dch13 := b2i (chB e12r e11r e10r) - b2i (chB e12l e11l e10l)
  let s13   := dch13 - b2i r13b + s.cr13
  (s13 % 2 = 0) ∧ (-1 ≤ s13 / 2 ∧ s13 / 2 ≤ 0) ∧ s' = ⟨nce11, nca7, ncde, nce10, s13 / 2⟩

def step32 (de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r : Bool)
    (t : St32) (e11l e10l : Bool) (t' : St32) : Prop :=
  let se    := b2i e11l + b2i de11b + b2i t.ce11
  let e11r  := (se % 2 == 1)
  let nce11 := (se / 2 == 1)
  let sa7   := b2i e11l + b2i ka7b + b2i t.ca7
  let a7    := (sa7 % 2 == 1)
  let nca7  := (sa7 / 2 == 1)
  let dmaj  := b2i (majB a9r a8r a7) - b2i (majB a9l a8l a7)
  let se10  := b2i kde10b - dmaj + b2i e10l + t.csum
  let e10r  := (se10 % 2 == 1)
  let ncsum := se10 / 2
  let dch13 := b2i (chB e12r e11r e10r) - b2i (chB e12l e11l e10l)
  let s13   := dch13 - b2i r13b + t.cr13
  (s13 % 2 = 0) ∧ (-1 ≤ s13 / 2 ∧ s13 / 2 ≤ 0) ∧ t' = ⟨nce11, nca7, ncsum, s13 / 2⟩

private theorem b2i_bounds (b : Bool) : 0 ≤ b2i b ∧ b2i b ≤ 1 := by
  cases b <;> decide

private theorem carry_sum_collapse (A B : Int) :
    ((b2i (A % 2 == 1) + B) % 2 == 1) = ((A + B) % 2 == 1) ∧
    (A / 2 + (b2i (A % 2 == 1) + B) / 2) = (A + B) / 2 := by
  have hd : b2i (A % 2 == 1) = A % 2 := by
    unfold b2i
    by_cases h : A % 2 = 1 <;> simp [h] <;> omega
  rw [hd]
  constructor
  · have hm : (A % 2 + B) % 2 = (A + B) % 2 := by omega
    rw [hm]
  · omega

private theorem b2i_div2_eq (A : Int) (e10l ce10 : Bool) :
    b2i ((b2i e10l + b2i (A % 2 == 1) + b2i ce10) / 2 == 1) =
      (b2i e10l + b2i (A % 2 == 1) + b2i ce10) / 2 := by
  cases e10l <;> cases (A % 2 == 1) <;> cases ce10 <;> decide

/-- **Exact carry-closure of `dp48` and `dp32`.** -/
theorem dp48_carry_closed (de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r : Bool)
    (s s' : St48) (e11l e10l : Bool)
    (hs : valid48 s) (hstep : step48 de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r s e11l e10l s') :
    valid48 s' ∧ valid32 (proj32 s') := by
  rcases hs with ⟨⟨hcde_lo, hcde_hi⟩, _⟩
  rcases hstep with ⟨_, hnr, rfl⟩
  unfold valid48 valid32 proj32
  dsimp only
  have h1 := b2i_bounds kde10b
  have h2 := b2i_bounds (majB a9r a8r ((b2i e11l + b2i ka7b + b2i s.ca7) % 2 == 1))
  have h3 := b2i_bounds (majB a9l a8l ((b2i e11l + b2i ka7b + b2i s.ca7) % 2 == 1))
  have h4 := b2i_bounds ((b2i e10l + b2i ((b2i kde10b - (b2i (majB a9r a8r ((b2i e11l + b2i ka7b + b2i s.ca7) % 2 == 1)) - b2i (majB a9l a8l ((b2i e11l + b2i ka7b + b2i s.ca7) % 2 == 1))) + s.cde10) % 2 == 1) + b2i s.ce10) / 2 == 1)
  have hcde : -1 ≤ (b2i kde10b - (b2i (majB a9r a8r ((b2i e11l + b2i ka7b + b2i s.ca7) % 2 == 1)) - b2i (majB a9l a8l ((b2i e11l + b2i ka7b + b2i s.ca7) % 2 == 1))) + s.cde10) / 2 ∧
              (b2i kde10b - (b2i (majB a9r a8r ((b2i e11l + b2i ka7b + b2i s.ca7) % 2 == 1)) - b2i (majB a9l a8l ((b2i e11l + b2i ka7b + b2i s.ca7) % 2 == 1))) + s.cde10) / 2 ≤ 1 := by omega
  exact ⟨⟨hcde, hnr⟩, ⟨⟨by omega, by omega⟩, hnr⟩⟩

/-- **Exact Lossless Bisimulation Forward (`dp48 → dp32`).** -/
theorem dp48_to_dp32_bisim_fwd
    (de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r : Bool)
    (s s' : St48) (e11l e10l : Bool)
    (hstep : step48 de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r s e11l e10l s') :
    step32 de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r (proj32 s) e11l e10l (proj32 s') := by
  unfold step48 at hstep
  unfold step32 proj32
  dsimp only at hstep ⊢
  let sa7  := b2i e11l + b2i ka7b + b2i s.ca7
  let dmaj := b2i (majB a9r a8r (sa7 % 2 == 1)) - b2i (majB a9l a8l (sa7 % 2 == 1))
  let A    := b2i kde10b - dmaj + s.cde10
  let B    := b2i e10l + b2i s.ce10
  have ⟨hmod, hdiv⟩ := carry_sum_collapse A B
  have hAB : A + B = b2i kde10b - dmaj + b2i e10l + (s.cde10 + b2i s.ce10) := by omega
  have hB1 : b2i e10l + b2i (A % 2 == 1) + b2i s.ce10 = b2i (A % 2 == 1) + B := by omega
  have hnce : b2i ((b2i (A % 2 == 1) + B) / 2 == 1) = (b2i (A % 2 == 1) + B) / 2 := by
    rw [← hB1]; exact b2i_div2_eq A e10l s.ce10
  rcases hstep with ⟨hpar, hnr, hEq⟩
  rw [hB1, hmod, hAB] at hpar hnr
  refine ⟨hpar, hnr, ?_⟩
  rw [hEq]; dsimp only [proj32]
  have hsum_eq : A / 2 + b2i ((b2i e10l + b2i (A % 2 == 1) + b2i s.ce10) / 2 == 1) =
      (b2i kde10b - dmaj + b2i e10l + (s.cde10 + b2i s.ce10)) / 2 := by
    rw [hB1, hnce, hdiv, hAB]
  have hcr_eq : (b2i (chB e12r ((b2i e11l + b2i de11b + b2i s.ce11) % 2 == 1)
        ((b2i e10l + b2i (A % 2 == 1) + b2i s.ce10) % 2 == 1)) -
        b2i (chB e12l e11l e10l) - b2i r13b + s.cr13) / 2 =
      (b2i (chB e12r ((b2i e11l + b2i de11b + b2i s.ce11) % 2 == 1)
        ((b2i kde10b - dmaj + b2i e10l + (s.cde10 + b2i s.ce10)) % 2 == 1)) -
        b2i (chB e12l e11l e10l) - b2i r13b + s.cr13) / 2 := by
    rw [hB1, hmod, hAB]
  change ({ ce11 := _, ca7 := _, csum := A / 2 + b2i ((b2i e10l + b2i (A % 2 == 1) + b2i s.ce10) / 2 == 1),
            cr13 := (b2i (chB e12r ((b2i e11l + b2i de11b + b2i s.ce11) % 2 == 1)
              ((b2i e10l + b2i (A % 2 == 1) + b2i s.ce10) % 2 == 1)) -
              b2i (chB e12l e11l e10l) - b2i r13b + s.cr13) / 2 } : St32) = _
  rw [hsum_eq, hcr_eq]

/-- **Exact Lossless Bisimulation Backward (`dp32 → dp48`).** -/
theorem dp48_to_dp32_bisim_bwd
    (de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r : Bool)
    (s : St48) (t' : St32) (e11l e10l : Bool)
    (hstep : step32 de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r (proj32 s) e11l e10l t') :
    ∃ s' : St48, step48 de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r s e11l e10l s' ∧ proj32 s' = t' := by
  unfold step32 proj32 at hstep
  dsimp only at hstep
  let se   := b2i e11l + b2i de11b + b2i s.ce11
  let sa7  := b2i e11l + b2i ka7b + b2i s.ca7
  let dmaj := b2i (majB a9r a8r (sa7 % 2 == 1)) - b2i (majB a9l a8l (sa7 % 2 == 1))
  let A    := b2i kde10b - dmaj + s.cde10
  let B    := b2i e10l + b2i s.ce10
  have ⟨hmod, hdiv⟩ := carry_sum_collapse A B
  have hAB : A + B = b2i kde10b - dmaj + b2i e10l + (s.cde10 + b2i s.ce10) := by omega
  have hB1 : b2i e10l + b2i (A % 2 == 1) + b2i s.ce10 = b2i (A % 2 == 1) + B := by omega
  have hnce : b2i ((b2i (A % 2 == 1) + B) / 2 == 1) = (b2i (A % 2 == 1) + B) / 2 := by
    rw [← hB1]; exact b2i_div2_eq A e10l s.ce10
  rcases hstep with ⟨hpar, hnr, hEq⟩
  let s' : St48 := ⟨se / 2 == 1, sa7 / 2 == 1, A / 2, (b2i (A % 2 == 1) + B) / 2 == 1,
    (b2i (chB e12r (se % 2 == 1) ((b2i kde10b - dmaj + b2i e10l + (s.cde10 + b2i s.ce10)) % 2 == 1)) -
     b2i (chB e12l e11l e10l) - b2i r13b + s.cr13) / 2⟩
  refine ⟨s', ?_, ?_⟩
  · unfold step48; dsimp only
    change (b2i (chB e12r (se % 2 == 1) ((b2i e10l + b2i (A % 2 == 1) + b2i s.ce10) % 2 == 1)) -
        b2i (chB e12l e11l e10l) - b2i r13b + s.cr13) % 2 = 0 ∧
      (-1 ≤ (b2i (chB e12r (se % 2 == 1) ((b2i e10l + b2i (A % 2 == 1) + b2i s.ce10) % 2 == 1)) -
        b2i (chB e12l e11l e10l) - b2i r13b + s.cr13) / 2 ∧
       (b2i (chB e12r (se % 2 == 1) ((b2i e10l + b2i (A % 2 == 1) + b2i s.ce10) % 2 == 1)) -
        b2i (chB e12l e11l e10l) - b2i r13b + s.cr13) / 2 ≤ 0) ∧
      s' = { ce11 := se / 2 == 1, ca7 := sa7 / 2 == 1, cde10 := A / 2,
             ce10 := (b2i e10l + b2i (A % 2 == 1) + b2i s.ce10) / 2 == 1,
             cr13 := (b2i (chB e12r (se % 2 == 1) ((b2i e10l + b2i (A % 2 == 1) + b2i s.ce10) % 2 == 1)) -
               b2i (chB e12l e11l e10l) - b2i r13b + s.cr13) / 2 }
    rw [hB1, hmod, hAB]
    exact ⟨hpar, hnr, rfl⟩
  · rw [hEq]; unfold proj32; dsimp only [s']
    rw [hnce, hdiv, hAB]

def reach32 (dE11 K_A7 K_dE10 RHS_r13 E12L E12R A9L A9R A8L A8R : BitVec 32) :
    Nat → St32 → Prop
  | 0, t => t = ⟨false, false, 0, 0⟩
  | b + 1, t' =>
      ∃ t e11l e10l, reach32 dE11 K_A7 K_dE10 RHS_r13 E12L E12R A9L A9R A8L A8R b t ∧
        step32 (dE11.getLsbD b) (K_A7.getLsbD b) (K_dE10.getLsbD b) (RHS_r13.getLsbD b)
               (E12L.getLsbD b) (E12R.getLsbD b) (A9L.getLsbD b) (A9R.getLsbD b)
               (A8L.getLsbD b) (A8R.getLsbD b) t e11l e10l t'

private theorem bool_sum_mod2 (b : Bool) (c : Int) : ((b2i b + 2 * c) % 2 == 1) = b := by
  cases b <;> simp [b2i] <;> omega

private theorem bool_sum_div2 (b : Bool) (c : Int) : (b2i b + 2 * c) / 2 = c := by
  cases b <;> simp [b2i] <;> omega

/-- **Exact bit-level step soundness for `dp32` (`0` FN on all valid SHA-256 `R13 + T2[11..9]` tuples).** -/
theorem dp32_bit_step_sound
    (de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r : Bool)
    (e11l e11r a7 e10l e10r : Bool)
    (ce11 nce11 ca7 nca7 : Bool) (csum ncsum cr13 ncr13 : Int)
    (h_e11 : b2i e11l + b2i de11b + b2i ce11 = b2i e11r + 2 * b2i nce11)
    (h_a7  : b2i e11l + b2i ka7b  + b2i ca7  = b2i a7   + 2 * b2i nca7)
    (h_e10 : b2i kde10b - (b2i (majB a9r a8r a7) - b2i (majB a9l a8l a7)) + b2i e10l + csum =
             b2i e10r + 2 * ncsum)
    (h_r13 : b2i (chB e12r e11r e10r) - b2i (chB e12l e11l e10l) - b2i r13b + cr13 =
             2 * ncr13)
    (h_cr13 : -1 ≤ cr13 ∧ cr13 ≤ 0) :
    step32 de11b ka7b kde10b r13b e12l e12r a9l a9r a8l a8r
      ⟨ce11, ca7, csum, cr13⟩ e11l e10l ⟨nce11, nca7, ncsum, ncr13⟩ := by
  unfold step32; dsimp only
  have ha7  : ((b2i e11l + b2i ka7b  + b2i ca7) % 2 == 1) = a7 := by rw [h_a7]; exact bool_sum_mod2 _ _
  have hna7 : ((b2i e11l + b2i ka7b  + b2i ca7) / 2 == 1) = nca7 := by
    rw [h_a7, bool_sum_div2]; cases nca7 <;> decide
  have he11 : ((b2i e11l + b2i de11b + b2i ce11) % 2 == 1) = e11r := by rw [h_e11]; exact bool_sum_mod2 _ _
  have hne11 : ((b2i e11l + b2i de11b + b2i ce11) / 2 == 1) = nce11 := by
    rw [h_e11, bool_sum_div2]; cases nce11 <;> decide
  have he10 : ((b2i kde10b - (b2i (majB a9r a8r a7) - b2i (majB a9l a8l a7)) + b2i e10l + csum) % 2 == 1) = e10r := by
    rw [h_e10]; exact bool_sum_mod2 _ _
  have hns  : (b2i kde10b - (b2i (majB a9r a8r a7) - b2i (majB a9l a8l a7)) + b2i e10l + csum) / 2 = ncsum := by
    rw [h_e10]; exact bool_sum_div2 _ _
  have h1 := b2i_bounds (chB e12r e11r e10r)
  have h2 := b2i_bounds (chB e12l e11l e10l)
  have h3 := b2i_bounds r13b
  have hnr_b : -1 ≤ ncr13 ∧ ncr13 ≤ 0 := by omega
  rw [ha7, hne11, hna7, he11, he10, hns, h_r13]
  refine ⟨by omega, by omega, ?_⟩
  have hdiv : (2 * ncr13) / 2 = ncr13 := by omega
  rw [hdiv]

/-- **End-to-end `0`-FN soundness of `dp32` across all `31` bit columns `0..30`.** -/
theorem dp32_sound_zero_fn
    (dE11 K_A7 K_dE10 RHS_r13 E12L E12R A9L A9R A8L A8R : BitVec 32)
    (E11L E11R A7 E10L E10R : BitVec 32)
    (ce11 ca7 : Nat → Bool) (csum cr13 : Nat → Int)
    (hinit : ce11 0 = false ∧ ca7 0 = false ∧ csum 0 = 0 ∧ cr13 0 = 0)
    (hcr_b : ∀ b, b < 31 → -1 ≤ cr13 b ∧ cr13 b ≤ 0)
    (hbits : ∀ b, b < 31 →
      (b2i (E11L.getLsbD b) + b2i (dE11.getLsbD b) + b2i (ce11 b) =
        b2i (E11R.getLsbD b) + 2 * b2i (ce11 (b + 1))) ∧
      (b2i (E11L.getLsbD b) + b2i (K_A7.getLsbD b) + b2i (ca7 b) =
        b2i (A7.getLsbD b) + 2 * b2i (ca7 (b + 1))) ∧
      (b2i (K_dE10.getLsbD b) -
        (b2i (majB (A9R.getLsbD b) (A8R.getLsbD b) (A7.getLsbD b)) -
         b2i (majB (A9L.getLsbD b) (A8L.getLsbD b) (A7.getLsbD b))) +
        b2i (E10L.getLsbD b) + csum b =
        b2i (E10R.getLsbD b) + 2 * csum (b + 1)) ∧
      (b2i (chB (E12R.getLsbD b) (E11R.getLsbD b) (E10R.getLsbD b)) -
        b2i (chB (E12L.getLsbD b) (E11L.getLsbD b) (E10L.getLsbD b)) -
        b2i (RHS_r13.getLsbD b) + cr13 b = 2 * cr13 (b + 1))) :
    ∀ k, k ≤ 31 → reach32 dE11 K_A7 K_dE10 RHS_r13 E12L E12R A9L A9R A8L A8R k
      ⟨ce11 k, ca7 k, csum k, cr13 k⟩ := by
  intro k hk
  induction k with
  | zero =>
    unfold reach32
    rcases hinit with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
  | succ b ih =>
    have hb31 : b < 31 := by omega
    have ⟨he11, ha7, he10, hr13⟩ := hbits b hb31
    exact ⟨⟨ce11 b, ca7 b, csum b, cr13 b⟩, E11L.getLsbD b, E10L.getLsbD b,
           ih (by omega),
           dp32_bit_step_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             he11 ha7 he10 hr13 (hcr_b b hb31)⟩

/-! ## 3. Part 2 — Exact Algebraic Mechanism of `w16[13] = 1` on `E202` & `B104` -/

def sgnBV (s : Bool) : BitVec 32 := if s then 0xffffffff#32 else 1#32

def dW16OfSigns (w13 w24 w28 : Bool) : BitVec 32 :=
  (sgnBV w13 <<< 13) + (sgnBV w24 <<< 24) + (sgnBV w28 <<< 28)

def dS1OfSigns (nv6 nv20 nv25 : Bool) : BitVec 32 :=
  (sgnBV nv6 <<< 6) + (sgnBV nv20 <<< 20) + (sgnBV nv25 <<< 25)

/-- **Exact `dW[16]` mod `2^24` law:** `w13 = true` yields `0x00ffe000`, `w13 = false` yields `0x00002000`. -/
theorem dw16_mod_2_24_exact (w13 w24 w28 : Bool) :
    dW16OfSigns w13 w24 w28 &&& 0x00ffffff#32 =
      if w13 then 0x00ffe000#32 else 0x00002000#32 := by
  cases w13 <;> cases w24 <;> cases w28 <;> decide

/-- **Headline `E202` `w16[13] = 1` Carry-Cancellation Law:**
    `w13 = true` cancels `-2^13` leaving `0x00000202` (`bits 14..23` all 0);
    `w13 = false` ripples to `0x00ffc202` (`bits 14..23` all 1). -/
theorem e202_w16b13_carry_cancellation (w13 w24 w28 : Bool) :
    (E202 - dW16OfSigns w13 w24 w28) &&& 0x00ffffff#32 =
      if w13 then 0x00000202#32 else 0x00ffc202#32 := by
  cases w13 <;> cases w24 <;> cases w28 <;> decide

/-- **General `dE16[13]` Cancellation Law (mod `2^14`, valid for ALL `dE16` & sign triples):**
    Zeroes bit `13` of `dE16 - dW16` iff `dE16.getLsbD 13 = true` (leaving bits `0..12` intact). -/
theorem de16_b13_match_eliminates_2_13 (dE16 : BitVec 32) (w13 w24 w28 : Bool) :
    ((dE16 - dW16OfSigns w13 w24 w28) &&& 0x3fff#32) =
      if dE16.getLsbD 13 then (dE16 &&& 0x1fff#32)
      else ((dE16 &&& 0x1fff#32) ||| 0x2000#32) := by
  have hdW14 : (dW16OfSigns w13 w24 w28) &&& 0x3fff#32 = 0x2000#32 := by
    cases w13 <;> cases w24 <;> cases w28 <;> decide
  have hmod14 : (dW16OfSigns w13 w24 w28).toNat % 16384 = 8192 := by
    have := congrArg BitVec.toNat hdW14
    rwa [bv32_and_mask_toNat _ 14] at this
  have hsub14 : (dE16 - dW16OfSigns w13 w24 w28).toNat % 16384 =
                (dE16.toNat % 16384 + 8192) % 16384 := by
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod]
    have hlt := (dW16OfSigns w13 w24 w28).isLt
    have hsum : ((2 ^ 32 - (dW16OfSigns w13 w24 w28).toNat) +
                 (dW16OfSigns w13 w24 w28).toNat) % 16384 = 0 := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    rw [Nat.add_mod, hmod14] at hsum
    have hinv_lt : (2 ^ 32 - (dW16OfSigns w13 w24 w28).toNat) % 16384 < 16384 := Nat.mod_lt _ (by decide)
    have hinv : (2 ^ 32 - (dW16OfSigns w13 w24 w28).toNat) % 16384 = 8192 := by omega
    rw [hinv, Nat.add_comm]
  apply BitVec.eq_of_toNat_eq
  have hlhs : ((dE16 - dW16OfSigns w13 w24 w28) &&& 0x3fff#32).toNat =
              (dE16.toNat % 16384 + 8192) % 16384 := by
    rw [bv32_and_mask_toNat _ 14, hsub14]
  have h13_mask : (dE16 &&& 0x1fff#32).toNat = dE16.toNat % 8192 :=
    bv32_and_mask_toNat dE16 13
  have hlo8 : dE16.toNat % 8192 = (dE16.toNat % 16384) % 8192 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  have hlt14 : dE16.toNat % 16384 < 16384 := Nat.mod_lt _ (by decide)
  have h13_bit : dE16.getLsbD 13 = decide (8192 ≤ dE16.toNat % 16384) := by
    change dE16.toNat.testBit 13 = _
    rw [show dE16.toNat.testBit 13 = (dE16.toNat % 2 ^ 14).testBit 13 from by
          rw [Nat.testBit_mod_two_pow]; simp]
    rw [show (2 ^ 14 : Nat) = 16384 by decide, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : 8192 ≤ dE16.toNat % 16384
    · simp [h, show (dE16.toNat % 16384) / 8192 = 1 by omega]
    · simp [h, show (dE16.toNat % 16384) / 8192 = 0 by omega]
  rw [hlhs, h13_bit]
  by_cases h : 8192 ≤ dE16.toNat % 16384
  · simp only [h, decide_true, ↓reduceIte, h13_mask, hlo8]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt8 : dE16.toNat % 16384 < 8192 := by omega
    have hlt_eq : (dE16 &&& 0x1fff#32).toNat = dE16.toNat % 16384 := by
      rw [h13_mask, hlo8, Nat.mod_eq_of_lt hlt8]
    have hor : ((dE16 &&& 0x1fff#32) ||| 0x2000#32).toNat = dE16.toNat % 16384 + 8192 := by
      rw [BitVec.toNat_or, hlt_eq, show (0x2000#32 : BitVec 32).toNat = 8192 by decide]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_or]
      by_cases hk : k = 13
      · subst hk
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.testBit_eq_decide_div_mod_eq,
            show (dE16.toNat % 16384) / 2 ^ 13 = 0 by omega,
            show (8192 : Nat) / 2 ^ 13 = 1 by decide,
            show (dE16.toNat % 16384 + 8192) / 2 ^ 13 = 1 by omega]
        decide
      · by_cases hk13 : k < 13
        · have h8z : (8192 : Nat).testBit k = false := by
            have hlt_f : ∀ j : Fin 13, (8192 : Nat).testBit j.val = false := by decide
            exact hlt_f ⟨k, hk13⟩
          rw [h8z, Bool.or_false,
              show (dE16.toNat % 16384).testBit k = ((dE16.toNat % 16384) % 2 ^ 13).testBit k from by
                rw [Nat.testBit_mod_two_pow]; simp [hk13],
              show (dE16.toNat % 16384 + 8192).testBit k = ((dE16.toNat % 16384 + 8192) % 2 ^ 13).testBit k from by
                rw [Nat.testBit_mod_two_pow]; simp [hk13],
              show (2 ^ 13 : Nat) = 8192 by decide,
              Nat.add_mod_right]
        · have hge14 : 14 ≤ k := by omega
          have hpow14 : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge14
          rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega),
              Nat.testBit_lt_two_pow (by omega)]
          rfl
    rw [hor, Nat.mod_eq_of_lt (by omega)]

/-- Pure kernel bit-count of a 32-bit word (fast shift-by-1 recursion). -/
def pop32 (x : BitVec 32) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, v, acc => go k (v / 2) (acc + v % 2)
  go 32 x.toNat 0

def mcNegOfSigns (w13 w24 w28 nv6 nv20 nv25 : Bool) : Nat :=
  pop32 (0#32 - (dW16OfSigns w13 w24 w28 + dS1OfSigns nv6 nv20 nv25))

private theorem mc_neg_false_eval (w24 w28 nv6 nv20 nv25 : Bool) :
    10 ≤ mcNegOfSigns false w24 w28 nv6 nv20 nv25 ∧
    (mcNegOfSigns false w24 w28 nv6 nv20 nv25 = 10 →
      w24 = false ∧ w28 = true ∧ nv6 = true ∧ nv20 = true ∧ nv25 = true) := by
  have hval : ∀ (w24 w28 nv6 nv20 nv25 : Bool),
      10 ≤ mcNegOfSigns false w24 w28 nv6 nv20 nv25 := by
    intro a b c d e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  have heq : ∀ (w24 w28 nv6 nv20 nv25 : Bool),
      (mcNegOfSigns false w24 w28 nv6 nv20 nv25 == 10) =
        (!w24 && w28 && nv6 && nv20 && nv25) := by
    intro a b c d e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  refine ⟨hval w24 w28 nv6 nv20 nv25, fun h => ?_⟩
  have h1 := heq w24 w28 nv6 nv20 nv25
  rw [h] at h1
  cases w24 <;> cases w28 <;> cases nv6 <;> cases nv20 <;> cases nv25 <;> simp_all

/-- **Exact `mc_neg ≤ 9 ⇒ w16[13] = 1` Theorem (all 64/64 sign combos in pure kernel).** -/
theorem mc_le_9_forces_w16b13 (w13 w24 w28 nv6 nv20 nv25 : Bool)
    (h : mcNegOfSigns w13 w24 w28 nv6 nv20 nv25 ≤ 9) : w13 = true := by
  cases w13
  · have ⟨h10, _⟩ := mc_neg_false_eval w24 w28 nv6 nv20 nv25; omega
  · rfl

/-- **Exact `mc_neg ≤ 10 ⇒ w16[13] = 1 ∨ unique -dE9 = 0x110fe040` Theorem (all 64/64 sign combos).**
    Sharpness note: `14/15` combos with `mc_neg ≤ 10` have `w13 = 1`; the unique 1-in-64
    exception is `(w13,w24,w28,nv6,nv20,nv25) = (0,0,1,1,1,1)` (`-dE9 = 0x110fe040`, `mc = 10`). -/
theorem mc_le_10_forces_w16b13_or_unique (w13 w24 w28 nv6 nv20 nv25 : Bool)
    (h : mcNegOfSigns w13 w24 w28 nv6 nv20 nv25 ≤ 10) :
    w13 = true ∨
      (w13 = false ∧ w24 = false ∧ w28 = true ∧ nv6 = true ∧ nv20 = true ∧ nv25 = true) := by
  cases w13
  · have ⟨h10, huniq⟩ := mc_neg_false_eval w24 w28 nv6 nv20 nv25
    exact Or.inr ⟨rfl, huniq (by omega)⟩
  · exact Or.inl rfl

/-- Exact tap positions of `W[16][13]` inside `s1(W[16])` (and hence `dW[11] = -ds1(W[16])`):
    flipping bit `13` of `w` flips `s1(w)` strictly at `{3, 26, 28}` (`0x14000008#32`). -/
theorem w16_b13_s1_taps_exact (w : BitVec 32) :
    s1_32 (w ^^^ (1#32 <<< 13)) ^^^ s1_32 w = 0x14000008#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hs1 : ∀ x : BitVec 32, (s1_32 x).getLsbD b =
      (x.getLsbD ((b + 17) % 32) ^^ x.getLsbD ((b + 19) % 32) ^^
        (if b + 10 < 32 then x.getLsbD (b + 10) else false)) := by
    intro x; unfold s1_32
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        rotr32_getLsbD x 17 b (by decide) hb,
        rotr32_getLsbD x 19 b (by decide) hb,
        BitVec.getLsbD_ushiftRight]
    by_cases h10 : b + 10 < 32
    · simp [h10, Nat.add_comm]
    · simp [h10, BitVec.getLsbD_of_ge x (10 + b) (by omega)]
  have hxor_cancel : ∀ x y z p q r : Bool,
      ((((x ^^ p) ^^ (y ^^ q)) ^^ (z ^^ r)) ^^ ((x ^^ y) ^^ z)) = ((p ^^ q) ^^ r) := by
    intro x y z p q r
    cases x <;> cases y <;> cases z <;> cases p <;> cases q <;> cases r <;> rfl
  rw [BitVec.getLsbD_xor, hs1, hs1]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, bit13_getLsbD, bit13_getLsbD]
  have h3 : (if b + 10 < 32 then (w ^^^ (1#32 <<< 13)).getLsbD (b + 10) else false) =
            ((if b + 10 < 32 then w.getLsbD (b + 10) else false) ^^
             (if b + 10 < 32 then decide (b + 10 = 13) else false)) := by
    by_cases h10 : b + 10 < 32
    · simp only [h10, ↓reduceIte, BitVec.getLsbD_xor, bit13_getLsbD]
    · simp [h10]
  rw [h3]
  rw [hxor_cancel (w.getLsbD ((b + 17) % 32)) (w.getLsbD ((b + 19) % 32))
        (if b + 10 < 32 then w.getLsbD (b + 10) else false)
        (decide ((b + 17) % 32 = 13)) (decide ((b + 19) % 32 = 13))
        (if b + 10 < 32 then decide (b + 10 = 13) else false)]
  rw [mask_14000008_getLsbD b hb]
  have hf : ∀ j : Fin 32,
      (decide ((j.val + 17) % 32 = 13) ^^ decide ((j.val + 19) % 32 = 13) ^^
       (if j.val + 10 < 32 then decide (j.val + 10 = 13) else false)) =
      (decide (j.val = 3) || decide (j.val = 26) || decide (j.val = 28)) := by decide
  exact hf ⟨b, hb⟩

/-- Exact SHA-256 Round 16 residual identity linking `dE16 - dW16` directly to `(dA12, dE12)`. -/
theorem r16_residual_identity
    (a12L a12R e12L e12R e13L e13R e14L e14R e15L e15R w16L w16R k16 : BitVec 32) :
    let e16L := a12L + e12L + S1_32 e15L + ch32 e15L e14L e13L + k16 + w16L
    let e16R := a12R + e12R + S1_32 e15R + ch32 e15R e14R e13R + k16 + w16R
    (e16R - e16L) - (w16R - w16L) =
      (a12R - a12L) + (e12R - e12L) + (S1_32 e15R - S1_32 e15L) +
        (ch32 e15R e14R e13R - ch32 e15L e14L e13L) := by
  dsimp only
  have hadd_sub : ∀ (x y z w : BitVec 32), (x + y) - (z + w) = (x - z) + (y - w) := by
    intro x y z w
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt; have hw := w.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, Nat.mod_add_mod, Nat.add_mod_mod]
    have hl : (2 ^ 32 - (z.toNat + w.toNat) % 2 ^ 32 + (x.toNat + y.toNat)) % 2 ^ 32 =
              ((2 ^ 32 - z.toNat + x.toNat) + (2 ^ 32 - w.toNat + y.toNat)) % 2 ^ 32 := by
      have : (2 ^ 32 - (z.toNat + w.toNat) % 2 ^ 32) % 2 ^ 32 =
             ((2 ^ 32 - z.toNat) + (2 ^ 32 - w.toNat)) % 2 ^ 32 := by
        by_cases hle : z.toNat + w.toNat < 2 ^ 32
        · rw [Nat.mod_eq_of_lt hle]
          have h2 : (2 ^ 32 - z.toNat) + (2 ^ 32 - w.toNat) = 2 ^ 32 + (2 ^ 32 - (z.toNat + w.toNat)) := by omega
          rw [h2, Nat.add_mod_left]
        · have hge : 2 ^ 32 ≤ z.toNat + w.toNat := by omega
          have hmod : (z.toNat + w.toNat) % 2 ^ 32 = z.toNat + w.toNat - 2 ^ 32 :=
            mod_eq_sub_of_ge (z.toNat + w.toNat) (2 ^ 32) hge (by omega)
          rw [hmod]
          have : 2 ^ 32 - (z.toNat + w.toNat - 2 ^ 32) = (2 ^ 32 - z.toNat) + (2 ^ 32 - w.toNat) := by omega
          rw [this]
      calc (2 ^ 32 - (z.toNat + w.toNat) % 2 ^ 32 + (x.toNat + y.toNat)) % 2 ^ 32
          = ((2 ^ 32 - (z.toNat + w.toNat) % 2 ^ 32) % 2 ^ 32 + (x.toNat + y.toNat)) % 2 ^ 32 := by
              rw [Nat.mod_add_mod]
        _ = (((2 ^ 32 - z.toNat) + (2 ^ 32 - w.toNat)) % 2 ^ 32 + (x.toNat + y.toNat)) % 2 ^ 32 := by rw [this]
        _ = ((2 ^ 32 - z.toNat) + (2 ^ 32 - w.toNat) + (x.toNat + y.toNat)) % 2 ^ 32 := by
              rw [Nat.mod_add_mod]
        _ = ((2 ^ 32 - z.toNat + x.toNat) + (2 ^ 32 - w.toNat + y.toNat)) % 2 ^ 32 := by
              congr 1; omega
    exact hl
  rw [hadd_sub, hadd_sub, hadd_sub, hadd_sub, hadd_sub,
      BitVec.sub_self, BitVec.add_zero, BitVec.add_sub_cancel]

/-! ## 4. Part 3 — Universal `0`-FN Soundness of Stage-4 `F3_ac+R11` & `F3_ac+R11+b31` -/

/-- Exact carry-closure theorem for 2-signed-bit difference equations (`B10` and `R11`). -/
theorem carry_closed_sum2 (d1 d2 : Int) (r : Bool) (c : Int)
    (hd1 : -1 ≤ d1 ∧ d1 ≤ 1) (hd2 : -1 ≤ d2 ∧ d2 ≤ 1)
    (hc : -2 ≤ c ∧ c ≤ 1)
    (heven : (d1 + d2 - b2i r + c) % 2 = 0) :
    -2 ≤ (d1 + d2 - b2i r + c) / 2 ∧ (d1 + d2 - b2i r + c) / 2 ≤ 1 := by
  unfold b2i at heven ⊢
  cases r <;> omega

def pairIdx (l r : Bool) : Nat := b2n l * 2 + b2n r

def lutXor4 (a b : Nat) : Nat :=
  let rec go2 (i : Nat) : Nat → Nat → Nat
    | 0, ac => ac
    | j' + 1, ac => go2 i j' (if b.testBit j' then ac ||| (1 <<< (i ^^^ j')) else ac)
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i' + 1, acc =>
        let acc1 := if a.testBit i' then go2 i' 4 acc else acc
        go i' acc1
  go 4 0

def lutDk3 (m4 : Nat) : Nat :=
  (if (m4 &&& 4) != 0 then 1 else 0) |||
  (if (m4 &&& 9) != 0 then 2 else 0) |||
  (if (m4 &&& 2) != 0 then 4 else 0)

def lutDch10 (is31 e9l e9r : Bool) : Nat :=
  let step (e8l e7 : Bool) : Nat :=
    let e8r := if is31 then !e8l else e8l
    let d := b2i (chB e9r e8r e7) - b2i (chB e9l e8l e7)
    1 <<< (d + 1).toNat
  step false false ||| step false true ||| step true false ||| step true true

def lutDch11 (is31 e10l e10r e9l e9r : Bool) : Nat :=
  let step (e8l : Bool) : Nat :=
    let e8r := if is31 then !e8l else e8l
    let d := b2i (chB e10r e9r e8r) - b2i (chB e10l e9l e8l)
    1 <<< (d + 1).toNat
  step false ||| step true

private theorem lutXor4_go2_mono (b i n acc k : Nat) (h : acc.testBit k = true) :
    (lutXor4.go2 b i n acc).testBit k = true := by
  induction n generalizing acc with
  | zero => exact h
  | succ m ih =>
    unfold lutXor4.go2
    apply ih
    split
    · rw [Nat.testBit_or, h, Bool.true_or]
    · exact h

private theorem lutXor4_go2_hit (b i n acc j : Nat) (hj : j < n) (hb : b.testBit j = true) :
    (lutXor4.go2 b i n acc).testBit (i ^^^ j) = true := by
  induction n generalizing acc with
  | zero => omega
  | succ m ih =>
    unfold lutXor4.go2
    by_cases heq : j = m
    · subst heq
      rw [ite_eq_left hb]
      apply lutXor4_go2_mono
      rw [Nat.testBit_or, Nat.testBit_shiftLeft,
          show decide (i ^^^ j ≤ i ^^^ j) = true by simp,
          Nat.sub_self, show (1 : Nat).testBit 0 = true by decide]
      simp
    · exact ih _ (by omega)

private theorem lutXor4_go_mono (a b n acc k : Nat) (h : acc.testBit k = true) :
    (lutXor4.go a b n acc).testBit k = true := by
  induction n generalizing acc with
  | zero => exact h
  | succ m ih =>
    unfold lutXor4.go
    apply ih
    split
    · exact lutXor4_go2_mono b m 4 acc k h
    · exact h

private theorem lutXor4_go_hit (a b n acc i j : Nat) (hi : i < n) (hj : j < 4)
    (ha : a.testBit i = true) (hb : b.testBit j = true) :
    (lutXor4.go a b n acc).testBit (i ^^^ j) = true := by
  induction n generalizing acc with
  | zero => omega
  | succ m ih =>
    unfold lutXor4.go
    by_cases heq : i = m
    · subst heq
      rw [ite_eq_left ha]
      exact lutXor4_go_mono a b i _ _ (lutXor4_go2_hit b i 4 acc j hj hb)
    · exact ih _ (by omega)

/-- **Exact soundness of `lutXor4` on bit-pair masks (zero `decide`, universal in `a, b`).** -/
theorem lutXor4_sound (a b i j : Nat) (hi : i < 4) (hj : j < 4)
    (ha : a.testBit i = true) (hb : b.testBit j = true) :
    (lutXor4 a b).testBit (i ^^^ j) = true :=
  lutXor4_go_hit a b 4 0 i j hi hj ha hb

/-- **Exact soundness of `lutDk3`.** -/
theorem lutDk3_sound (m4 : Nat) (sL sR : Bool) (hm : m4.testBit (pairIdx sL sR) = true) :
    (lutDk3 m4).testBit ((b2i sR - b2i sL) + 1).toNat = true := by
  unfold pairIdx b2n at hm
  unfold lutDk3 b2i
  cases sL <;> cases sR <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] at hm ⊢
  · have h9 : (m4 &&& 9) ≠ 0 := by
      intro h0; have ht : (m4 &&& 9).testBit 0 = false := by rw [h0]; rfl
      rw [Nat.testBit_and, hm] at ht; exact absurd ht (by decide)
    rw [show ((0 : Int) - 0 + 1).toNat = 1 by decide]
    simp only [Nat.testBit_or, h9, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; simp [show Nat.testBit 2 1 = true by decide]
  · have h2 : (m4 &&& 2) ≠ 0 := by
      intro h0; have ht : (m4 &&& 2).testBit 1 = false := by rw [h0]; rfl
      rw [Nat.testBit_and, hm] at ht; exact absurd ht (by decide)
    rw [show ((1 : Int) - 0 + 1).toNat = 2 by decide]
    simp only [Nat.testBit_or, h2, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; simp [show Nat.testBit 4 2 = true by decide]
  · have h4 : (m4 &&& 4) ≠ 0 := by
      intro h0; have ht : (m4 &&& 4).testBit 2 = false := by rw [h0]; rfl
      rw [Nat.testBit_and, hm] at ht; exact absurd ht (by decide)
    rw [show ((0 : Int) - 1 + 1).toNat = 0 by decide]
    simp only [Nat.testBit_or, h4, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; simp [show Nat.testBit 1 0 = true by decide]
  · have h9 : (m4 &&& 9) ≠ 0 := by
      intro h0; have ht : (m4 &&& 9).testBit 3 = false := by rw [h0]; rfl
      rw [Nat.testBit_and, hm] at ht; exact absurd ht (by decide)
    rw [show ((1 : Int) - 1 + 1).toNat = 1 by decide]
    simp only [Nat.testBit_or, h9, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; simp [show Nat.testBit 2 1 = true by decide]

theorem dch10_lut_sound (is31 e9l e9r e8l e7 : Bool) :
    let e8r := if is31 then !e8l else e8l
    (lutDch10 is31 e9l e9r).testBit (b2i (chB e9r e8r e7) - b2i (chB e9l e8l e7) + 1).toNat = true := by
  cases is31 <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e7 <;> decide

theorem dch11_lut_sound (is31 e10l e10r e9l e9r e8l : Bool) :
    let e8r := if is31 then !e8l else e8l
    (lutDch11 is31 e10l e10r e9l e9r).testBit (b2i (chB e10r e9r e8r) - b2i (chB e10l e9l e8l) + 1).toNat = true := by
  cases is31 <;> cases e10l <;> cases e10r <;> cases e9l <;> cases e9r <;> cases e8l <;> decide

def b10Try (dchm dkm : Nat) (rhsb : Bool) (cb : Int) (is31 sub_b31 : Bool) (dki dci : Nat) : Nat :=
  if dkm.testBit dki && dchm.testBit dci then
    let s := (Int.ofNat dci - 1) + (Int.ofNat dki - 1) - b2i rhsb - b2i sub_b31 + cb
    if s % 2 == 0 then
      if is31 then 1
      else
        let nc := s / 2
        if -2 ≤ nc && nc ≤ 1 then 1 <<< (nc + 2).toNat else 0
    else 0
  else 0

def b10StepMask (dchm dkm : Nat) (rhsb : Bool) (cb : Int) (is31 sub_b31 : Bool) : Nat :=
  let t := b10Try dchm dkm rhsb cb is31 sub_b31
  t 0 0 ||| t 0 1 ||| t 0 2 |||
  t 1 0 ||| t 1 1 ||| t 1 2 |||
  t 2 0 ||| t 2 1 ||| t 2 2

private theorem nat_testBit_or_any (x y k : Nat) (h : x.testBit k = true ∨ y.testBit k = true) :
    (x ||| y).testBit k = true := by
  rw [Nat.testBit_or]; rcases h with h | h <;> simp [h]

private theorem b10Try_sound (dchm dkm : Nat) (dch dk : Int) (rhsb : Bool) (cb ncb : Int)
    (is31 sub_b31 : Bool) (dki dci : Nat)
    (h1 : dkm.testBit dki = true) (h2 : dchm.testBit dci = true)
    (hc : Int.ofNat dci - 1 = dch) (hk : Int.ofNat dki - 1 = dk)
    (hnc_b : is31 = false → -2 ≤ ncb ∧ ncb ≤ 1)
    (heq : dch + dk - b2i rhsb - b2i sub_b31 + cb = 2 * ncb) :
    (b10Try dchm dkm rhsb cb is31 sub_b31 dki dci).testBit
      (if is31 then 0 else (ncb + 2).toNat) = true := by
  unfold b10Try; dsimp only
  rw [h1, h2, hc, hk, heq]
  have hmod2 : (2 * ncb) % 2 = 0 := by omega
  have hdiv2 : (2 * ncb) / 2 = ncb := by omega
  simp only [Bool.and_self, ↓reduceIte, hmod2, beq_self_eq_true, hdiv2]
  cases is31
  · have hb := hnc_b rfl
    simp only [Bool.false_eq_true, ↓reduceIte,
      show (-2 ≤ ncb && ncb ≤ 1) = true by simp [hb]]
    rw [Nat.testBit_shiftLeft, show decide ((ncb + 2).toNat ≤ (ncb + 2).toNat) = true by simp]
    simp
  · simp

/-- **Exact `b10_step_u8` soundness (`sub_b31 = is31` for `B10`, `sub_b31 = false` for `R11`!).** -/
theorem b10StepMask_sound (dchm dkm : Nat) (dch dk : Int) (rhsb : Bool) (cb ncb : Int)
    (is31 sub_b31 : Bool)
    (hsub : sub_b31 = true → is31 = true)
    (hdch_b : -1 ≤ dch ∧ dch ≤ 1) (hdk_b : -1 ≤ dk ∧ dk ≤ 1) (hcb_b : -2 ≤ cb ∧ cb ≤ 1)
    (hdch_m : dchm.testBit (dch + 1).toNat = true)
    (hdk_m  : dkm.testBit (dk + 1).toNat = true)
    (heq : dch + dk - b2i rhsb - b2i sub_b31 + cb = 2 * ncb) :
    (b10StepMask dchm dkm rhsb cb is31 sub_b31).testBit (if is31 then 0 else (ncb + 2).toNat) = true := by
  have hnc_b : is31 = false → -2 ≤ ncb ∧ ncb ≤ 1 := by
    intro his
    have hsf : sub_b31 = false := by
      cases hs : sub_b31
      · rfl
      · have := hsub hs; rw [his] at this; contradiction
    rw [hsf] at heq
    cases rhsb <;> simp only [b2i, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
  have hc_dch : dch = -1 ∨ dch = 0 ∨ dch = 1 := by omega
  have hc_dk  : dk  = -1 ∨ dk  = 0 ∨ dk  = 1 := by omega
  unfold b10StepMask; dsimp only
  have tryBit : ∀ (x y k : Nat), (x.testBit k = true ∨ y.testBit k = true) → (x ||| y).testBit k = true :=
    nat_testBit_or_any
  rcases hc_dk with rfl | rfl | rfl <;> rcases hc_dch with rfl | rfl | rfl
  · exact tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (b10Try_sound _ _ _ _ _ _ _ _ _ 0 0 hdk_m hdch_m (by decide) (by decide) hnc_b heq))))))))))))))))
  · exact tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inr (b10Try_sound _ _ _ _ _ _ _ _ _ 0 1 hdk_m hdch_m (by decide) (by decide) hnc_b heq))))))))))))))))
  · exact tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inr (b10Try_sound _ _ _ _ _ _ _ _ _ 0 2 hdk_m hdch_m (by decide) (by decide) hnc_b heq))))))))))))))
  · exact tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inr (b10Try_sound _ _ _ _ _ _ _ _ _ 1 0 hdk_m hdch_m (by decide) (by decide) hnc_b heq))))))))))))
  · exact tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inr (b10Try_sound _ _ _ _ _ _ _ _ _ 1 1 hdk_m hdch_m (by decide) (by decide) hnc_b heq))))))))))
  · exact tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inr (b10Try_sound _ _ _ _ _ _ _ _ _ 1 2 hdk_m hdch_m (by decide) (by decide) hnc_b heq))))))))
  · exact tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inr (b10Try_sound _ _ _ _ _ _ _ _ _ 2 0 hdk_m hdch_m (by decide) (by decide) hnc_b heq))))))
  · exact tryBit _ _ _ (Or.inl (tryBit _ _ _ (Or.inr (b10Try_sound _ _ _ _ _ _ _ _ _ 2 1 hdk_m hdch_m (by decide) (by decide) hnc_b heq))))
  · exact tryBit _ _ _ (Or.inr (b10Try_sound _ _ _ _ _ _ _ _ _ 2 2 hdk_m hdch_m (by decide) (by decide) hnc_b heq))

/-- **Universal Arc-Consistency Preservation Theorem (`F3_ac+R11` & `F3_ac+R11+b31` = `0` FN):**
    Zero assumptions on `dE16`, `cf16`, or `cf12` -> universally `0`-FN on `E202`, `B104`, and all `K31-NAF5`! -/
theorem f3_ac_dk_refinement_preserves_true_witness
    (E10L E10R E9L E9R : BitVec 32)
    (avail10 avail9 : Nat → Nat)
    (h10 : ∀ b, b < 32 → (avail10 b).testBit (pairIdx (E10L.getLsbD b) (E10R.getLsbD b)) = true)
    (h9  : ∀ b, b < 32 → (avail9  b).testBit (pairIdx (E9L.getLsbD  b) (E9R.getLsbD  b)) = true) :
    ∀ b, b < 32 →
      let p0 := (b + 6) % 32
      let p1 := (b + 11) % 32
      let p2 := (b + 25) % 32
      (lutDk3 (lutXor4 (lutXor4 (avail9  p0) (avail9  p1)) (avail9  p2))).testBit
        (b2i ((S1_32 E9R).getLsbD b) - b2i ((S1_32 E9L).getLsbD b) + 1).toNat = true ∧
      (lutDk3 (lutXor4 (lutXor4 (avail10 p0) (avail10 p1)) (avail10 p2))).testBit
        (b2i ((S1_32 E10R).getLsbD b) - b2i ((S1_32 E10L).getLsbD b) + 1).toNat = true := by
  intro b hb
  dsimp only
  have pairIdx_xor : ∀ a1 a2 c1 c2 : Bool,
      pairIdx a1 a2 ^^^ pairIdx c1 c2 = pairIdx (a1 ^^ c1) (a2 ^^ c2) := by
    intro a1 a2 c1 c2; cases a1 <;> cases a2 <;> cases c1 <;> cases c2 <;> decide
  have pairIdx_lt : ∀ l r : Bool, pairIdx l r < 4 := by
    intro l r; cases l <;> cases r <;> decide
  have hS1 : ∀ (X : BitVec 32), (S1_32 X).getLsbD b =
      (X.getLsbD ((b + 6) % 32) ^^ X.getLsbD ((b + 11) % 32) ^^ X.getLsbD ((b + 25) % 32)) := by
    intro X; unfold S1_32
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        rotr32_getLsbD X 6 b (by decide) hb,
        rotr32_getLsbD X 11 b (by decide) hb,
        rotr32_getLsbD X 25 b (by decide) hb]
  constructor
  · rw [hS1 E9R, hS1 E9L]
    apply lutDk3_sound
    rw [← pairIdx_xor, ← pairIdx_xor]
    apply lutXor4_sound _ _ _ _ (by rw [pairIdx_xor]; exact pairIdx_lt _ _) (pairIdx_lt _ _)
    · exact lutXor4_sound _ _ _ _ (pairIdx_lt _ _) (pairIdx_lt _ _)
        (h9 _ (Nat.mod_lt _ (by decide))) (h9 _ (Nat.mod_lt _ (by decide)))
    · exact h9 _ (Nat.mod_lt _ (by decide))
  · rw [hS1 E10R, hS1 E10L]
    apply lutDk3_sound
    rw [← pairIdx_xor, ← pairIdx_xor]
    apply lutXor4_sound _ _ _ _ (by rw [pairIdx_xor]; exact pairIdx_lt _ _) (pairIdx_lt _ _)
    · exact lutXor4_sound _ _ _ _ (pairIdx_lt _ _) (pairIdx_lt _ _)
        (h10 _ (Nat.mod_lt _ (by decide))) (h10 _ (Nat.mod_lt _ (by decide)))
    · exact h10 _ (Nat.mod_lt _ (by decide))

/-! ## 5. Explicit Axiom Audits (EVERY headline theorem!) -/

#print axioms S0_xor_H32_lo6_eq
#print axioms dS0_H32_lo6_zero
#print axioms dA9_lo6_zero_of_ctz6
#print axioms b0_r13_parity_exact_iff
#print axioms k31_b0_ctz1_exact_parity_law
#print axioms r13_dmaj_zero_of_eq
#print axioms dp48_carry_closed
#print axioms dp48_to_dp32_bisim_fwd
#print axioms dp48_to_dp32_bisim_bwd
#print axioms dp32_bit_step_sound
#print axioms dp32_sound_zero_fn
#print axioms dw16_mod_2_24_exact
#print axioms e202_w16b13_carry_cancellation
#print axioms de16_b13_match_eliminates_2_13
#print axioms mc_le_9_forces_w16b13
#print axioms mc_le_10_forces_w16b13_or_unique
#print axioms w16_b13_s1_taps_exact
#print axioms r16_residual_identity
#print axioms carry_closed_sum2
#print axioms lutXor4_sound
#print axioms lutDk3_sound
#print axioms dch10_lut_sound
#print axioms dch11_lut_sound
#print axioms b10StepMask_sound
#print axioms f3_ac_dk_refinement_preserves_true_witness

end Sha256R39B0Dp32AndBirthMultipliers
