/-!
# Sha256Blake3FormalClosures

Pure-kernel Lean 4 (core library only: no imports, no Mathlib): six exact `BitVec 32` closures, three about SHA-256
(`A`, `B`, `C`) and three about the BLAKE3 quarter-round `G` and one BLAKE3 round (`D`, `E`, `F`).  Every proof is
closed by the kernel, and the `#print axioms` block at the end of the namespace reports only the standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

What is proved
  A  `shared_front_forces_canonical_A9_E9_H`: for two solutions `(E9, A9)`, `(E9', A9')` of the SHA-256 step-9
     relation `A9 - E9 = Sigma0 A8 + Maj A8 A7 A6 - A5` with the same front `(A4 .. A8, E8, K9)`, the condition
     `CBASE (E9') = CBASE (E9) ^^^ 2^31` forces `E9' = E9 ^^^ 2^31` and `A9' = A9 ^^^ 2^31`, where
     `CBASE A4 A5 E8 E9 K9 = E9 - 2 * A5 + Sigma0 A4 - Sigma1 E8 - K9`.  Supporting facts: `xor_msb`
     (`x ^^^ 2^31 = x + 2^31`).
  B  `f0_twin_bit31_inverts_sigma0_three_bits`: if `C' = C` and `C' + F0' = (C + F0) ^^^ 2^31`, then
     `F0' = F0 ^^^ 2^31`; and for all `x`, `sigma0 (x ^^^ 2^31) = sigma0 x ^^^ 0x11002000` (three bits).
     Supporting facts: `sigma0_xor`, `sigma0_msb`.
  C  `d9_s89elim_27_locked_adjacent_pairs`: for `D9 = (+-2^9) + (+-2^18) + (+-2^29) + (m31 ? 2^31 : 0)`,
     `D9 &&& 0x3ff = 0x200`, bits `10 .. 17` equal the complement of bit `18`, and bits `19 .. 28` equal the
     complement of bit `29`.
  D  `arx_r0_absorption_forces_cv4_7_eq_and_m_subset_0246`: for one BLAKE3 round on two 16-word states with equal
     words `8 .. 15` and equal message words `9, 11, 13, 15`, equal round outputs force `cv[4 .. 7]` equal, message
     words `1, 3, 5, 7, 8 .. 15` equal, and `mB i - mA i = sA j - sB j` for `(i, j) in {(0, 0), (2, 1), (4, 2),
     (6, 3)}`.  Supporting lemmas: `blakeG_output_eq_rigid`, `blakeG_rigidity`, `blakeG_column_rigid`,
     `round_eq_diag`.
  E  `blakeG_d_slot_erasure_exact` (via `blakeG_d_slot_erasure_core`): for any `a b c dA dB mxA myA`, with
     `a1A = a + b + mxA`, `a1B = a1A ^^^ dA ^^^ dB`, `mxB = a1B - a - b`, `myB = myA + a1A - a1B`, the `G`
     outputs for `(a, b, c, dB, mxB, myB)` and `(a, b, c, dA, mxA, myA)` are equal.
  F  `blakeG_zero_da2_odd_mx_forces_a1_low16_all_ones`: for identical `(a, b, c, d, my)` and `mx' = mx + 1`, equal
     first-output words force the low 16 bits of `a + b + mx` to be all ones.  `F_low16_ones_not_sufficient`: that
     condition is necessary but not sufficient (explicit witness).  Supporting facts: `loweq_iff`, `succ_high_eq`.

Credits: Dariia Porechna (`@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`; the `b = 31`
Double-Claw line of work), Devon Jonte (`b = 30 -> b = 31` insight and BLAKE3 work), Li et al. (ePrint 2026/1120;
Table 23), Lamb (`@lamb356`), Cyberaxe (`@Jbenisek`), and `@omergoldz` (BLAKE3 work).
-/
namespace Sha256Blake3FormalClosures

/-! ## 0. Generic `BitVec 32` helpers -/

private theorem lit31 (i : Nat) : (0x80000000#32).getLsbD i = decide (i = 31) := by
  have : (0x80000000#32) = BitVec.ofNat 32 (2^31) := by decide
  rw [this, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : i = 31 <;> by_cases h2 : i < 32 <;> simp_all <;> omega

private theorem lit7f (i : Nat) : (0x7fffffff#32).getLsbD i = decide (i < 31) := by
  have : (0x7fffffff#32) = BitVec.ofNat 32 (2^31 - 1) := by decide
  rw [this, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 31 <;> by_cases h2 : i < 32 <;> simp_all <;> omega

/-- Adding the top bit is the same as xor-ing the top bit (`x ^^^ 2^31 = x + 2^31`). -/
theorem xor_msb (x : BitVec 32) : x ^^^ 0x80000000#32 = x + 0x80000000#32 := by
  have key : ∀ y : BitVec 32, y.getLsbD 31 = false →
      y ^^^ 0x80000000#32 = y + 0x80000000#32 := by
    intro y hy
    have hy' : y &&& 0x80000000#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, lit31, BitVec.getLsbD_zero]
      by_cases h : i = 31 <;> simp_all
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ hy']
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_xor, lit31]
    by_cases h : i = 31 <;> simp_all
  by_cases h : x.getLsbD 31 = false
  · exact key x h
  · have h' : x.getLsbD 31 = true := by simpa using h
    obtain ⟨y, hy⟩ : ∃ y, y = x &&& 0x7fffffff#32 := ⟨_, rfl⟩
    have hy31 : y.getLsbD 31 = false := by simp [hy]
    have hx : x = y ^^^ 0x80000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hy, BitVec.getLsbD_xor, lit31]
      by_cases h2 : i = 31
      · subst h2; simp_all
      · simp_all
        intro _
        have := lit7f i
        rw [BitVec.getLsbD_eq_getElem hi] at this
        rw [this]
        simp; omega
    rw [hx, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, key y hy31]
    bv_omega

private theorem xor_cancel_right {x y z : BitVec 32} (h : x ^^^ z = y ^^^ z) : x = y := by
  have := congrArg (· ^^^ z) h
  simpa [BitVec.xor_assoc] using this

private theorem xor_cancel_left' {x y z : BitVec 32} (h : z ^^^ x = z ^^^ y) : x = y := by
  have := congrArg (z ^^^ ·) h
  simpa [← BitVec.xor_assoc] using this

private theorem rr_xor (x y : BitVec 32) (k : Nat) :
    (x ^^^ y).rotateRight k = x.rotateRight k ^^^ y.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  by_cases c : i < 32 - k % 32
  · simp [c]
  · simp [c, Bool.and_xor_distrib_left]

private theorem rr_rr (x : BitVec 32) (k j : Nat) (hk : 0 < k) (hj : 0 < j) (hkj : k + j = 32) :
    (x.rotateRight k).rotateRight j = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight]
  have e1 : k % 32 = k := Nat.mod_eq_of_lt (by omega)
  have e2 : j % 32 = j := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2]
  by_cases c : i < k
  · have c1 : i < 32 - j := by omega
    have c2 : ¬ (j + i < 32 - k) := by omega
    have c3 : j + i < 32 := by omega
    have e3 : j + i - (32 - k) = i := by omega
    simp [c1, c2, c3, e3]
  · have c1 : ¬ i < 32 - j := by omega
    have c2 : i - (32 - j) < 32 - k := by omega
    have c3 : i - (32 - j) < 32 := by omega
    have e5 : k + (i - (32 - j)) = i := by omega
    simp [c1, c2, e5, hi]

/-- Right-rotation is injective (rotation by `k`, with complement `j = 32 - k`). -/
private theorem rr_inj (x y : BitVec 32) (k j : Nat) (hk : 0 < k) (hj : 0 < j) (hkj : k + j = 32)
    (h : x.rotateRight k = y.rotateRight k) : x = y := by
  have := congrArg (fun z => z.rotateRight j) h
  simpa only [rr_rr _ k j hk hj hkj] using this

/-! ## Theorem A -/

def Sigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def Sigma1 (x : BitVec 32) : BitVec 32 := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def Maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- `C_BASE(A4, A5, E8, E9, K9) := E9 - 2·A5 + Σ0(A4) - Σ1(E8) - K9`. -/
def CBASE (A4 A5 E8 E9 K9 : BitVec 32) : BitVec 32 :=
  E9 - (A5 + A5) + Sigma0 A4 - Sigma1 E8 - K9

/-- Step-9 relation: `A9 - E9 = Σ0(A8) + Maj(A8,A7,A6) - A5`. -/
def Step9 (A5 A6 A7 A8 A9 E9 : BitVec 32) : Prop :=
  A9 - E9 = Sigma0 A8 + Maj A8 A7 A6 - A5

theorem shared_front_forces_canonical_A9_E9_H
    (A4 A5 A6 A7 A8 E8 K9 E9 A9 E9' A9' : BitVec 32)
    (h9 : Step9 A5 A6 A7 A8 A9 E9)
    (h9' : Step9 A5 A6 A7 A8 A9' E9')
    (hC : CBASE A4 A5 E8 E9' K9 = CBASE A4 A5 E8 E9 K9 ^^^ 0x80000000#32) :
    E9' = E9 ^^^ 0x80000000#32 ∧ A9' = A9 ^^^ 0x80000000#32 := by
  unfold CBASE at hC
  unfold Step9 at h9 h9'
  rw [xor_msb] at hC ⊢
  rw [xor_msb]
  have hE : E9' = E9 + 0x80000000#32 := by
    generalize Sigma0 A4 = s0 at hC
    generalize Sigma1 E8 = s1 at hC
    bv_omega
  refine ⟨hE, ?_⟩
  generalize Sigma0 A8 = s8 at h9 h9'
  generalize Maj A8 A7 A6 = mj at h9 h9'
  bv_omega

/-! ## Theorem B -/

def sigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

theorem sigma0_xor (x y : BitVec 32) : sigma0 (x ^^^ y) = sigma0 x ^^^ sigma0 y := by
  unfold sigma0
  rw [rr_xor, rr_xor, BitVec.ushiftRight_xor_distrib]
  ac_rfl

theorem sigma0_msb : sigma0 0x80000000#32 = 0x11002000#32 := by decide

theorem f0_twin_bit31_inverts_sigma0_three_bits :
    (∀ C C' F0 F0' : BitVec 32, C' = C →
        C' + F0' = (C + F0) ^^^ 0x80000000#32 → F0' = F0 ^^^ 0x80000000#32) ∧
    (∀ x : BitVec 32, sigma0 (x ^^^ 0x80000000#32) = sigma0 x ^^^ 0x11002000#32) := by
  refine ⟨?_, ?_⟩
  · intro C C' F0 F0' hC h
    rw [xor_msb] at h ⊢
    subst hC
    bv_omega
  · intro x
    rw [sigma0_xor, sigma0_msb]

/-! ## Theorem C -/

def D9 (s9 s18 s29 m31 : Bool) : BitVec 32 :=
  (if s9 then 0x200#32 else -0x200#32) + (if s18 then 0x40000#32 else -0x40000#32) +
  (if s29 then 0x20000000#32 else -0x20000000#32) + (if m31 then 0x80000000#32 else 0#32)

theorem d9_s89elim_27_locked_adjacent_pairs (s9 s18 s29 m31 : Bool) :
    (D9 s9 s18 s29 m31 &&& 0x3ff#32 = 0x200#32) ∧
    (∀ i, 10 ≤ i → i ≤ 17 → (D9 s9 s18 s29 m31).getLsbD i = !(D9 s9 s18 s29 m31).getLsbD 18) ∧
    (∀ i, 19 ≤ i → i ≤ 28 → (D9 s9 s18 s29 m31).getLsbD i = !(D9 s9 s18 s29 m31).getLsbD 29) := by
  have key : ∀ s9 s18 s29 m31 : Bool,
      (D9 s9 s18 s29 m31 &&& 0x3ff#32 = 0x200#32) ∧
      (∀ i, i < 32 → 10 ≤ i → i ≤ 17 →
          (D9 s9 s18 s29 m31).getLsbD i = !(D9 s9 s18 s29 m31).getLsbD 18) ∧
      (∀ i, i < 32 → 19 ≤ i → i ≤ 28 →
          (D9 s9 s18 s29 m31).getLsbD i = !(D9 s9 s18 s29 m31).getLsbD 29) := by
    decide
  obtain ⟨k1, k2, k3⟩ := key s9 s18 s29 m31
  exact ⟨k1, fun i h1 h2 => k2 i (by omega) h1 h2, fun i h1 h2 => k3 i (by omega) h1 h2⟩


/-! ## BLAKE3 quarter-round `G` and one round -/

@[ext] structure Q where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32

/-- Standard BLAKE3 quarter-round (rotations 16, 12, 8, 7). -/
def blakeG (a b c d mx my : BitVec 32) : Q :=
  let a1 := a + b + mx
  let d1 := (d ^^^ a1).rotateRight 16
  let c1 := c + d1
  let b1 := (b ^^^ c1).rotateRight 12
  let a2 := a1 + b1 + my
  let d2 := (d1 ^^^ a2).rotateRight 8
  let c2 := c1 + d2
  let b2 := (b1 ^^^ c2).rotateRight 7
  ⟨a2, b2, c2, d2⟩

/-- All intermediate values of `blakeG`, as equations over abstract names. -/
private theorem blakeG_trace (a b c d mx my : BitVec 32) :
    ∃ a1 d1 c1 b1 : BitVec 32,
      a1 = a + b + mx ∧ d1 = (d ^^^ a1).rotateRight 16 ∧ c1 = c + d1 ∧
      b1 = (b ^^^ c1).rotateRight 12 ∧
      (blakeG a b c d mx my).a = a1 + b1 + my ∧
      (blakeG a b c d mx my).d = (d1 ^^^ (blakeG a b c d mx my).a).rotateRight 8 ∧
      (blakeG a b c d mx my).c = c1 + (blakeG a b c d mx my).d ∧
      (blakeG a b c d mx my).b = (b1 ^^^ (blakeG a b c d mx my).c).rotateRight 7 :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-G rigidity (general output-equality lemma): equal outputs and equal `my` force
`b = b'`, `c = c'`, `d = d'` and `a + mx = a' + mx'`. -/
theorem blakeG_output_eq_rigid
    {a b c d mx my a' b' c' d' mx' my' : BitVec 32}
    (h : blakeG a b c d mx my = blakeG a' b' c' d' mx' my') (hm : my = my') :
    b = b' ∧ c = c' ∧ d = d' ∧ a + mx = a' + mx' := by
  obtain ⟨a1, d1, c1, b1, e1, e2, e3, e4, e5, e6, e7, e8⟩ := blakeG_trace a b c d mx my
  obtain ⟨a1', d1', c1', b1', e1', e2', e3', e4', e5', e6', e7', e8'⟩ :=
    blakeG_trace a' b' c' d' mx' my'
  have hA := congrArg Q.a h
  have hB := congrArg Q.b h
  have hC := congrArg Q.c h
  have hD := congrArg Q.d h
  -- b1
  have hb1 : b1 = b1' := by
    have h1 : (b1 ^^^ (blakeG a b c d mx my).c).rotateRight 7
        = (b1' ^^^ (blakeG a' b' c' d' mx' my').c).rotateRight 7 := by
      rw [← e8, ← e8']; exact hB
    have h2 := rr_inj _ _ 7 25 (by omega) (by omega) (by omega) h1
    rw [hC] at h2
    exact xor_cancel_right h2
  -- c1
  have hc1 : c1 = c1' := by bv_omega
  -- d1
  have hd1 : d1 = d1' := by
    have h1 : (d1 ^^^ (blakeG a b c d mx my).a).rotateRight 8
        = (d1' ^^^ (blakeG a' b' c' d' mx' my').a).rotateRight 8 := by
      rw [← e6, ← e6']; exact hD
    have h2 := rr_inj _ _ 8 24 (by omega) (by omega) (by omega) h1
    rw [hA] at h2
    exact xor_cancel_right h2
  -- a1
  have ha1 : a1 = a1' := by bv_omega
  have hcc : c = c' := by bv_omega
  have hdd : d = d' := by
    have h1 : (d ^^^ a1).rotateRight 16 = (d' ^^^ a1').rotateRight 16 := by
      rw [← e2, ← e2']; exact hd1
    have h2 := rr_inj _ _ 16 16 (by omega) (by omega) (by omega) h1
    rw [ha1] at h2
    exact xor_cancel_right h2
  have hbb : b = b' := by
    have h1 : (b ^^^ c1).rotateRight 12 = (b' ^^^ c1').rotateRight 12 := by
      rw [← e4, ← e4']; exact hb1
    have h2 := rr_inj _ _ 12 20 (by omega) (by omega) (by omega) h1
    rw [hc1] at h2
    exact xor_cancel_right h2
  refine ⟨hbb, hcc, hdd, ?_⟩
  subst hbb
  bv_omega

/-- The single-G rigidity lemma as specified: shared `my`, `c`, `d`. -/
theorem blakeG_rigidity
    {a b c d mx my a' b' c' d' mx' my' : BitVec 32}
    (h : blakeG a b c d mx my = blakeG a' b' c' d' mx' my')
    (hm : my = my') (_hc : c = c') (_hd : d = d') :
    b = b' ∧ a' + mx' = a + mx := by
  obtain ⟨hb, -, -, ha⟩ := blakeG_output_eq_rigid h hm
  exact ⟨hb, ha.symm⟩

/-- Column-side rigidity: shared `c`, `d` inputs, equal `b,c,d` outputs force equal `b`, `my`,
equal `a + mx` and equal `a`-output. -/
theorem blakeG_column_rigid
    {a b c d mx my a' b' c' d' mx' my' : BitVec 32}
    (hc : c = c') (hd : d = d')
    (hB : (blakeG a b c d mx my).b = (blakeG a' b' c' d' mx' my').b)
    (hC : (blakeG a b c d mx my).c = (blakeG a' b' c' d' mx' my').c)
    (hD : (blakeG a b c d mx my).d = (blakeG a' b' c' d' mx' my').d) :
    b = b' ∧ my = my' ∧ a + mx = a' + mx' ∧
      (blakeG a b c d mx my).a = (blakeG a' b' c' d' mx' my').a := by
  obtain ⟨a1, d1, c1, b1, e1, e2, e3, e4, e5, e6, e7, e8⟩ := blakeG_trace a b c d mx my
  obtain ⟨a1', d1', c1', b1', e1', e2', e3', e4', e5', e6', e7', e8'⟩ :=
    blakeG_trace a' b' c' d' mx' my'
  have hb1 : b1 = b1' := by
    have h1 : (b1 ^^^ (blakeG a b c d mx my).c).rotateRight 7
        = (b1' ^^^ (blakeG a' b' c' d' mx' my').c).rotateRight 7 := by
      rw [← e8, ← e8']; exact hB
    have h2 := rr_inj _ _ 7 25 (by omega) (by omega) (by omega) h1
    rw [hC] at h2
    exact xor_cancel_right h2
  have hc1 : c1 = c1' := by bv_omega
  have hd1 : d1 = d1' := by bv_omega
  have hA : (blakeG a b c d mx my).a = (blakeG a' b' c' d' mx' my').a := by
    have h1 : (d1 ^^^ (blakeG a b c d mx my).a).rotateRight 8
        = (d1' ^^^ (blakeG a' b' c' d' mx' my').a).rotateRight 8 := by
      rw [← e6, ← e6']; exact hD
    have h2 := rr_inj _ _ 8 24 (by omega) (by omega) (by omega) h1
    rw [hd1] at h2
    exact xor_cancel_left' h2
  have ha1 : a1 = a1' := by
    have h1 : (d ^^^ a1).rotateRight 16 = (d' ^^^ a1').rotateRight 16 := by
      rw [← e2, ← e2']; exact hd1
    have h2 := rr_inj _ _ 16 16 (by omega) (by omega) (by omega) h1
    rw [hd] at h2
    exact xor_cancel_left' h2
  have hmy : my = my' := by bv_omega
  have hbb : b = b' := by
    have h1 : (b ^^^ c1).rotateRight 12 = (b' ^^^ c1').rotateRight 12 := by
      rw [← e4, ← e4']; exact hb1
    have h2 := rr_inj _ _ 12 20 (by omega) (by omega) (by omega) h1
    rw [hc1] at h2
    exact xor_cancel_right h2
  refine ⟨hbb, hmy, ?_, hA⟩
  subst hbb
  bv_omega


/-- Columns of a BLAKE3 round on a 16-word state `s` and message `m`. -/
def col0 (s m : Fin 16 → BitVec 32) : Q := blakeG (s 0) (s 4) (s 8) (s 12) (m 0) (m 1)
def col1 (s m : Fin 16 → BitVec 32) : Q := blakeG (s 1) (s 5) (s 9) (s 13) (m 2) (m 3)
def col2 (s m : Fin 16 → BitVec 32) : Q := blakeG (s 2) (s 6) (s 10) (s 14) (m 4) (m 5)
def col3 (s m : Fin 16 → BitVec 32) : Q := blakeG (s 3) (s 7) (s 11) (s 15) (m 6) (m 7)

/-- Diagonals: `G(0,5,10,15; m8,m9)`, `G(1,6,11,12; m10,m11)`,
`G(2,7,8,13; m12,m13)`, `G(3,4,9,14; m14,m15)`. -/
def dg0 (s m : Fin 16 → BitVec 32) : Q :=
  blakeG (col0 s m).a (col1 s m).b (col2 s m).c (col3 s m).d (m 8) (m 9)
def dg1 (s m : Fin 16 → BitVec 32) : Q :=
  blakeG (col1 s m).a (col2 s m).b (col3 s m).c (col0 s m).d (m 10) (m 11)
def dg2 (s m : Fin 16 → BitVec 32) : Q :=
  blakeG (col2 s m).a (col3 s m).b (col0 s m).c (col1 s m).d (m 12) (m 13)
def dg3 (s m : Fin 16 → BitVec 32) : Q :=
  blakeG (col3 s m).a (col0 s m).b (col1 s m).c (col2 s m).d (m 14) (m 15)

/-- One BLAKE3 round: 4 column `G`s followed by 4 diagonal `G`s; output state indexed 0..15. -/
def b3Round (s m : Fin 16 → BitVec 32) : Fin 16 → BitVec 32
  | ⟨0, _⟩ => (dg0 s m).a
  | ⟨1, _⟩ => (dg1 s m).a
  | ⟨2, _⟩ => (dg2 s m).a
  | ⟨3, _⟩ => (dg3 s m).a
  | ⟨4, _⟩ => (dg3 s m).b
  | ⟨5, _⟩ => (dg0 s m).b
  | ⟨6, _⟩ => (dg1 s m).b
  | ⟨7, _⟩ => (dg2 s m).b
  | ⟨8, _⟩ => (dg2 s m).c
  | ⟨9, _⟩ => (dg3 s m).c
  | ⟨10, _⟩ => (dg0 s m).c
  | ⟨11, _⟩ => (dg1 s m).c
  | ⟨12, _⟩ => (dg1 s m).d
  | ⟨13, _⟩ => (dg2 s m).d
  | ⟨14, _⟩ => (dg3 s m).d
  | ⟨15, _⟩ => (dg0 s m).d
  | ⟨n + 16, h⟩ => absurd h (by omega)

/-- Equal round outputs give equal diagonal `G` outputs. -/
theorem round_eq_diag {sA sB mA mB : Fin 16 → BitVec 32} (h : b3Round sA mA = b3Round sB mB) :
    dg0 sA mA = dg0 sB mB ∧ dg1 sA mA = dg1 sB mB ∧ dg2 sA mA = dg2 sB mB ∧
    dg3 sA mA = dg3 sB mB := by
  have o0 := congrFun h 0
  have o1 := congrFun h 1
  have o2 := congrFun h 2
  have o3 := congrFun h 3
  have o4 := congrFun h 4
  have o5 := congrFun h 5
  have o6 := congrFun h 6
  have o7 := congrFun h 7
  have o8 := congrFun h 8
  have o9 := congrFun h 9
  have o10 := congrFun h 10
  have o11 := congrFun h 11
  have o12 := congrFun h 12
  have o13 := congrFun h 13
  have o14 := congrFun h 14
  have o15 := congrFun h 15
  simp only [b3Round] at o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15
  exact ⟨Q.ext o0 o5 o10 o15, Q.ext o1 o6 o11 o12, Q.ext o2 o7 o8 o13, Q.ext o3 o4 o9 o14⟩

theorem arx_r0_absorption_forces_cv4_7_eq_and_m_subset_0246
    (sA sB mA mB : Fin 16 → BitVec 32)
    (h8 : sA 8 = sB 8) (h9 : sA 9 = sB 9) (h10 : sA 10 = sB 10) (h11 : sA 11 = sB 11)
    (h12 : sA 12 = sB 12) (h13 : sA 13 = sB 13) (h14 : sA 14 = sB 14) (h15 : sA 15 = sB 15)
    (m9 : mA 9 = mB 9) (m11 : mA 11 = mB 11) (m13 : mA 13 = mB 13) (m15 : mA 15 = mB 15)
    (h : b3Round sA mA = b3Round sB mB) :
    -- (1) all 128 bits of cv[4..7] collide
    (sA 4 = sB 4 ∧ sA 5 = sB 5 ∧ sA 6 = sB 6 ∧ sA 7 = sB 7) ∧
    -- (2) the 12 forced-equal message words
    (mA 1 = mB 1 ∧ mA 3 = mB 3 ∧ mA 5 = mB 5 ∧ mA 7 = mB 7 ∧ mA 8 = mB 8 ∧ mA 9 = mB 9 ∧
     mA 10 = mB 10 ∧ mA 11 = mB 11 ∧ mA 12 = mB 12 ∧ mA 13 = mB 13 ∧ mA 14 = mB 14 ∧
     mA 15 = mB 15) ∧
    -- (3) only m0,m2,m4,m6 may differ, and exactly by the cv[0..3] difference
    (mB 0 - mA 0 = sA 0 - sB 0 ∧ mB 2 - mA 2 = sA 1 - sB 1 ∧
     mB 4 - mA 4 = sA 2 - sB 2 ∧ mB 6 - mA 6 = sA 3 - sB 3) := by
  obtain ⟨d0, d1, d2, d3⟩ := round_eq_diag h
  obtain ⟨b0r, c0r, e0r, a0r⟩ := blakeG_output_eq_rigid d0 m9
  obtain ⟨b1r, c1r, e1r, a1r⟩ := blakeG_output_eq_rigid d1 m11
  obtain ⟨b2r, c2r, e2r, a2r⟩ := blakeG_output_eq_rigid d2 m13
  obtain ⟨b3r, c3r, e3r, a3r⟩ := blakeG_output_eq_rigid d3 m15
  -- dg0 inputs (col0.a, col1.b, col2.c, col3.d); dg1 (col1.a, col2.b, col3.c, col0.d);
  -- dg2 (col2.a, col3.b, col0.c, col1.d);          dg3 (col3.a, col0.b, col1.c, col2.d)
  obtain ⟨cb0, cmy0, cax0, ca0⟩ : sA 4 = sB 4 ∧ mA 1 = mB 1 ∧ sA 0 + mA 0 = sB 0 + mB 0 ∧
      (col0 sA mA).a = (col0 sB mB).a := blakeG_column_rigid h8 h12 b3r c2r e1r
  obtain ⟨cb1, cmy1, cax1, ca1⟩ : sA 5 = sB 5 ∧ mA 3 = mB 3 ∧ sA 1 + mA 2 = sB 1 + mB 2 ∧
      (col1 sA mA).a = (col1 sB mB).a := blakeG_column_rigid h9 h13 b0r c3r e2r
  obtain ⟨cb2, cmy2, cax2, ca2⟩ : sA 6 = sB 6 ∧ mA 5 = mB 5 ∧ sA 2 + mA 4 = sB 2 + mB 4 ∧
      (col2 sA mA).a = (col2 sB mB).a := blakeG_column_rigid h10 h14 b1r c0r e3r
  obtain ⟨cb3, cmy3, cax3, ca3⟩ : sA 7 = sB 7 ∧ mA 7 = mB 7 ∧ sA 3 + mA 6 = sB 3 + mB 6 ∧
      (col3 sA mA).a = (col3 sB mB).a := blakeG_column_rigid h11 h15 b2r c1r e0r
  rw [ca0] at a0r
  rw [ca1] at a1r
  rw [ca2] at a2r
  rw [ca3] at a3r
  refine ⟨⟨cb0, cb1, cb2, cb3⟩, ⟨cmy0, cmy1, cmy2, cmy3, ?_, m9, ?_, m11, ?_, m13, ?_, m15⟩,
    ?_, ?_, ?_, ?_⟩
  · bv_omega
  · bv_omega
  · bv_omega
  · bv_omega
  · bv_omega
  · bv_omega
  · bv_omega
  · bv_omega

/-! ## Theorem E -/

private theorem xor_slide (a1A dA dB : BitVec 32) : dB ^^^ (a1A ^^^ dA ^^^ dB) = dA ^^^ a1A := by
  have : dB ^^^ (a1A ^^^ dA ^^^ dB) = (dB ^^^ dB) ^^^ (a1A ^^^ dA) := by ac_rfl
  rw [this, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_comm]

private theorem erasure_arith1 (a b mxB a1B : BitVec 32) (hmx : mxB = a1B - a - b) :
    a + b + mxB = a1B := by
  rw [hmx]; bv_omega

private theorem erasure_arith2 (a1B b1 myB a1 myA a1A : BitVec 32) (hmy : myB = myA + a1A - a1B)
    (hA1 : a1A = a1) : a1B + b1 + myB = a1 + b1 + myA := by
  rw [hmy, ← hA1]; bv_omega

theorem blakeG_d_slot_erasure_core (a b c dA dB mxA myA a1A a1B mxB myB : BitVec 32)
    (hA : a1A = a + b + mxA) (hx : dB ^^^ a1B = dA ^^^ a1A)
    (hmx : mxB = a1B - a - b) (hmy : myB = myA + a1A - a1B) :
    blakeG a b c dB mxB myB = blakeG a b c dA mxA myA := by
  obtain ⟨a1, d1, c1, b1, e1, e2, e3, e4, e5, e6, e7, e8⟩ := blakeG_trace a b c dA mxA myA
  obtain ⟨a1', d1', c1', b1', e1', e2', e3', e4', e5', e6', e7', e8'⟩ :=
    blakeG_trace a b c dB mxB myB
  have hA1 : a1A = a1 := by rw [hA, e1]
  have x1 : a1' = a1B := by rw [e1']; exact erasure_arith1 a b mxB a1B hmx
  have x2 : d1' = d1 := by rw [e2', e2, x1, hx, hA1]
  have x3 : c1' = c1 := by rw [e3', e3, x2]
  have x4 : b1' = b1 := by rw [e4', e4, x3]
  have x5 : (blakeG a b c dB mxB myB).a = (blakeG a b c dA mxA myA).a := by
    rw [e5, e5', x1, x4]; exact erasure_arith2 a1B b1 myB a1 myA a1A hmy hA1
  have x6 : (blakeG a b c dB mxB myB).d = (blakeG a b c dA mxA myA).d := by
    rw [e6, e6', x2, x5]
  have x7 : (blakeG a b c dB mxB myB).c = (blakeG a b c dA mxA myA).c := by
    rw [e7, e7', x3, x6]
  have x8 : (blakeG a b c dB mxB myB).b = (blakeG a b c dA mxA myA).b := by
    rw [e8, e8', x4, x7]
  exact Q.ext x5 x8 x7 x6

theorem blakeG_d_slot_erasure_exact (a b c dA dB mxA myA : BitVec 32) :
    let a1A := a + b + mxA
    let a1B := a1A ^^^ dA ^^^ dB
    let mxB := a1B - a - b
    let myB := myA + a1A - a1B
    blakeG a b c dB mxB myB = blakeG a b c dA mxA myA := by
  intro a1A a1B mxB myB
  exact blakeG_d_slot_erasure_core a b c dA dB mxA myA a1A a1B mxB myB rfl
    (xor_slide a1A dA dB) rfl rfl

/-! ## Theorem F -/

theorem loweq_iff (x y : BitVec 32) (n : Nat) :
    (∀ j, j < n → x.getLsbD j = y.getLsbD j) ↔ x.toNat % 2 ^ n = y.toNat % 2 ^ n := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < n
    · simp only [hj, decide_true, Bool.true_and]
      rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
      exact h j hj
    · simp [hj]
  · intro h j hj
    have := congrArg (fun z => z.testBit j) h
    simp only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] at this
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat] at this
    exact this

/-- Adding 1 does not touch bits ≥ 16 unless the low 16 bits are all ones. -/
theorem succ_high_eq (x : BitVec 32) (h : x &&& 0xffff#32 ≠ 0xffff#32) :
    ∀ j, 16 ≤ j → x.getLsbD j = (x + 1#32).getLsbD j := by
  have hn : x.toNat % 65536 ≠ 65535 := by
    intro hh; apply h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    show x.toNat &&& 65535 = 65535
    rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact hh
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = 16 + k := ⟨j - 16, by omega⟩
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, BitVec.toNat_add,
    ← Nat.testBit_shiftRight, ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have h1 : (1#32).toNat = 1 := rfl
  rw [h1]
  congr 1
  omega

/-- **Theorem F** (exact statement, a *necessary* condition).
For identical `(a,b,c,d,my)` and `mxB = mxA + 1` (Δ⁺mx = +1): if the second-add outputs agree
(`Δa2 = 0`) then the low 16 bits of `a1A = a + b + mxA` are all ones.
Corner case handled: when the low 16 bits of `a1A` are all ones, `a1A + 1` carries into bit 16, the
carry-free argument (bits 16..31 of `a1` unchanged ⇒ low 16 bits of `d1`, `c1` unchanged ⇒ low 4 bits
of `b1` unchanged ⇒ `b1B = b1A - 1` impossible) no longer applies, so nothing is claimed there.
The condition is necessary only, NOT sufficient: see `F_low16_ones_not_sufficient`. -/
theorem blakeG_zero_da2_odd_mx_forces_a1_low16_all_ones (a b c d mxA my : BitVec 32)
    (h : (blakeG a b c d mxA my).a = (blakeG a b c d (mxA + 1#32) my).a) :
    (a + b + mxA) &&& 0xffff#32 = 0xffff#32 := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨a1, d1, c1, b1, e1, e2, e3, e4, e5, e6, e7, e8⟩ := blakeG_trace a b c d mxA my
  obtain ⟨a1', d1', c1', b1', e1', e2', e3', e4', e5', e6', e7', e8'⟩ :=
    blakeG_trace a b c d (mxA + 1#32) my
  have ha1 : a1' = a1 + 1#32 := by rw [e1', e1]; bv_omega
  have hne' : a1 &&& 0xffff#32 ≠ 0xffff#32 := by rw [e1]; exact hne
  have hhi := succ_high_eq a1 hne'
  -- d1 and d1' agree on bits 0..15
  have hd1 : ∀ j, j < 16 → d1.getLsbD j = d1'.getLsbD j := by
    intro j hj
    rw [e2, e2', BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateRight]
    have hc : j < 32 - 16 % 32 := by omega
    simp only [hc, ↓reduceIte]
    have := hhi (16 % 32 + j) (by omega)
    rw [← ha1] at this
    simp only [BitVec.getLsbD_xor, this]
  -- c1 and c1' agree on bits 0..15
  have hc1 : ∀ j, j < 16 → c1.getLsbD j = c1'.getLsbD j := by
    have hm := (loweq_iff d1 d1' 16).1 hd1
    apply (loweq_iff c1 c1' 16).2
    rw [e3, e3', BitVec.toNat_add, BitVec.toNat_add]
    omega
  -- b1 and b1' agree on bits 0..3
  have hb1 : ∀ j, j < 4 → b1.getLsbD j = b1'.getLsbD j := by
    intro j hj
    rw [e4, e4', BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateRight]
    have hc : j < 32 - 12 % 32 := by omega
    simp only [hc, ↓reduceIte]
    have := hc1 (12 % 32 + j) (by omega)
    simp only [BitVec.getLsbD_xor, this]
  have hm := (loweq_iff b1 b1' 4).1 hb1
  -- Δa2 = 0 forces b1 = b1' + 1, contradicting the low 4 bits
  rw [e5, e5'] at h
  have hb : b1 = b1' + 1#32 := by
    rw [ha1] at h
    bv_omega
  have hbn := congrArg BitVec.toNat hb
  rw [BitVec.toNat_add] at hbn
  have h1 : (1#32).toNat = 1 := rfl
  rw [h1] at hbn
  have hx := b1'.isLt
  omega

/-- Necessity is strict: the all-ones low-16 condition does not by itself give `Δa2 = 0`. -/
theorem F_low16_ones_not_sufficient :
    ∃ a b c d mxA my : BitVec 32, (a + b + mxA) &&& 0xffff#32 = 0xffff#32 ∧
      (blakeG a b c d mxA my).a ≠ (blakeG a b c d (mxA + 1#32) my).a :=
  ⟨0, 0, 0, 0, 0xffff#32, 0, by decide, by decide⟩

-- ============================================================================
-- Axiom report (one line per public theorem; checked by the corpus verifier)
-- ============================================================================

#print axioms xor_msb
#print axioms shared_front_forces_canonical_A9_E9_H
#print axioms sigma0_xor
#print axioms sigma0_msb
#print axioms f0_twin_bit31_inverts_sigma0_three_bits
#print axioms d9_s89elim_27_locked_adjacent_pairs
#print axioms blakeG_output_eq_rigid
#print axioms blakeG_rigidity
#print axioms blakeG_column_rigid
#print axioms round_eq_diag
#print axioms arx_r0_absorption_forces_cv4_7_eq_and_m_subset_0246
#print axioms blakeG_d_slot_erasure_core
#print axioms blakeG_d_slot_erasure_exact
#print axioms loweq_iff
#print axioms succ_high_eq
#print axioms blakeG_zero_da2_odd_mx_forces_a1_low16_all_ones
#print axioms F_low16_ones_not_sufficient

end Sha256Blake3FormalClosures
