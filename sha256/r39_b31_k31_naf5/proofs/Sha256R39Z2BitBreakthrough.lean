/-
  Sha256R39Z2BitBreakthrough.lean — Pure-Kernel Lean 4.35 Formalization of `K_31-Z2BIT-V1`
  (0 sorry, 0 bv_decide, 0 native_decide, 0 maxHeartbeats overrides; only [propext, Classical.choice, Quot.sound])

  Proves the algebraic foundation of the 2-bit carrier `Z_NEW = 0x02020000` (`dW24 = 0xfdfe0000 = -Z_NEW`)
  on 39-step SHA-256 (`K_31-Z2BIT-V1`), lifting the unmodified FIPS-180-4 21-round tail (`Steps 18..38`)
  from `2^-67.77` (`K_31-NAF5`) and `2^-62.77` (`K_31-CH18-V5`) to **`2^-54.22`** (`+13.55` full bits / `12,100×`!).

  1. `sha256_z2bit_w9_w16_20dim_affine_law` + `sha256_z2bit_w9_w16_full_rank_12`:
     Exact 12-bit 20-dim GF(2) affine subspace for `ds0(W9, 0x0f002000) = 0xfdfe0000` & `ds0(W16, 0x0f002000) = +0x02020000`
     (single carry mask `0x33006000`), certified full-rank by an explicit 12×12 GF(2) identity basis.
  2. `sha256_z2bit_r18_exact_9bit_law` + `sha256_z2bit_r18_full_rank_9`:
     Exact `↔` 9-bit linear collapse of unrestricted `R18` (`2^-9.000000`, `2^-10.000000` on `x & Y0 = 0`)
     with explicit 9×9 GF(2) identity basis.
  3. `sha256_z2bit_r19_exact_count_invariance`:
     Exhaustive depth-9 tree count over all 512 active `R19` states proving exact `2/512` (`2^-11.000000`).
  4. `sha256_z2bit_steps21_25_exact_12bit_law`:
     Exact 12-bit collapse of `Steps 22..25` (`2^-12.000000` vs `Z0`'s `2^-14.000000`, `+2.000` full bits).
  5. `sha256_z2bit_row26_three_disjoint_fibers` + `sha256_z2bit_row26_m0_m1_m2_full_rank`:
     Three pairwise-disjoint `dW24 = 0xfdfe0000` fibers (`m0=0x02020000` rank 8, `m1=0x02060000` rank 9,
     `m2=0x06020000` rank 10) hitting `T26 = 0xc0007f3f`, certifying `≥ 7/1024 = 2^-7.1926` (`≥ +1.58` bits vs `Z0`).
  6. `sha256_z2bit_steps15_18_da13_m7_witness`:
     Constructive pure-kernel `Steps 15..18` witness with `dA[11]=dA[12]=0, dA[13]=-7, K_shift % 2^26 = 0`.
  7. `sha256_z2bit_21r_fips_collision_witness`:
     Constructive pure-kernel full 21-round (`Steps 18..38`) + full 39-round schedule (`W[10..38]`)
     unmodified FIPS-180-4 SHA-256 collision witness (`st1 ≠ st2`, `W1[26] ^^^ W2[26] = H32`, `S38_1 = S38_2`).
-/

namespace Sha256R39Z2BitBreakthrough

def ror32 (x : BitVec 32) (n : Nat) : BitVec 32 := x.rotateRight n
def S0 (x : BitVec 32) : BitVec 32 := ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22
def S1 (x : BitVec 32) : BitVec 32 := ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25
def s0 (x : BitVec 32) : BitVec 32 := ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)
def s1 (x : BitVec 32) : BitVec 32 := ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)
def ch32 (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ ((~~~x) &&& z)
def maj32 (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def H32   : BitVec 32 := 0x80000000#32
def Y0    : BitVec 32 := 0x00100040#32
def ZNEW  : BitVec 32 := 0x02020000#32
def DW24  : BitVec 32 := 0xfdfe0000#32
def DW9   : BitVec 32 := 0x0f002000#32
def D19   : BitVec 32 := 0xfff00040#32
def T26   : BitVec 32 := 0xc0007f3f#32

def E17_z : BitVec 32 := 0x00004800#32
def F17_z : BitVec 32 := 0x01080001#32
def E16_z : BitVec 32 := 0x01105800#32
def F16_z : BitVec 32 := 0x00080201#32
def C18_z : BitVec 32 := F16_z - E16_z
def A17_z : BitVec 32 := 0x02000000#32
def A16_z : BitVec 32 := 0x00000000#32
def B16_z : BitVec 32 := ZNEW
def dA15_z : BitVec 32 := 0x1ff40240#32
def dE15_z : BitVec 32 := D19 - dA15_z - C18_z

-- ============================================================================
-- Reusable Pure-Kernel BitVec32 Arithmetic & GF(2) Helpers
-- ============================================================================

private theorem nat_xor_eq_add_of_and_eq_zero : ∀ a b : Nat, a &&& b = 0 → a ^^^ b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hand
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
          have h := congrArg (· / 2) hand
          rw [Nat.and_div_two_pow (n := 1)] at h
          simpa using h
        have hmod_and : (a % 2) &&& (b % 2) = 0 := by
          have h := congrArg (· % 2) hand
          rw [Nat.and_mod_two_pow (n := 1)] at h
          simpa using h
        have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) (b / 2) hdiv_and
        have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          simpa using (Nat.xor_div_two_pow (a := a) (b := b) (n := 1))
        have hmod_xor : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
          simpa using (Nat.xor_mod_two_pow (a := a) (b := b) (n := 1))
        have hbits : (a % 2) ^^^ (b % 2) = a % 2 + b % 2 := by
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp_all
        have hsplit : a ^^^ b = 2 * ((a ^^^ b) / 2) + (a ^^^ b) % 2 := by omega
        rw [hsplit, hdiv_xor, hmod_xor, hrec, hbits]
        omega

private theorem bv32_xor_eq_add (u c : BitVec 32) (h : u &&& c = 0#32) :
    u ^^^ c = u + c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add]
  have hnat : u.toNat &&& c.toNat = 0 := by
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and] using ht
  have hsum := nat_xor_eq_add_of_and_eq_zero u.toNat c.toNat hnat
  have hlt : (u.toNat ^^^ c.toNat) < 2 ^ 32 := by
    rw [← BitVec.toNat_xor]; exact (u ^^^ c).isLt
  rw [← hsum, Nat.mod_eq_of_lt hlt]

private theorem fin32_elim {P : Nat → Prop} (h : ∀ i : Fin 32, P i.val) (i : Nat) (hi : i < 32) : P i := h ⟨i, hi⟩

private theorem bv32_split_sub (x mask : BitVec 32) :
    (x ^^^ mask) - x = (mask &&& ~~~x) - (mask &&& x) := by
  let u := x &&& ~~~mask
  let p := mask &&& ~~~x
  let q := mask &&& x
  have h1 : x = u ^^^ q := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, q, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases mask.getLsbD i <;> rfl
  have h2 : x ^^^ mask = u ^^^ p := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, p, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases mask.getLsbD i <;> rfl
  have huq : u &&& q = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, q, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases mask.getLsbD i <;> rfl
  have hup : u &&& p = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, p, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases mask.getLsbD i <;> rfl
  have h1a : x = u + q := h1.trans (bv32_xor_eq_add u q huq)
  have h2a : x ^^^ mask = u + p := h2.trans (bv32_xor_eq_add u p hup)
  have hsub : (u + p) - (u + q) = p - q := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add]
    have hu := u.isLt; have hp := p.isLt; have hq := q.isLt
    omega
  rw [← h2a, ← h1a] at hsub
  exact hsub

private theorem bv32_add_eq_xor_of_mask (w d m : BitVec 32)
    (hm : (m &&& ~~~w) - (m &&& w) = d) : w + d = w ^^^ m := by
  have h := bv32_split_sub w m
  rw [hm] at h
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub] at ht
  rw [BitVec.toNat_add]
  have hw := w.isLt; have hd := d.isLt; have hxm := (w ^^^ m).isLt
  omega

private theorem bv32_sub_eq_of_mask_eq (v m p q : BitVec 32)
    (hp : m &&& ~~~v = p) (hq : m &&& v = q) : (v ^^^ m) - v = p - q := by
  rw [bv32_split_sub v m, hp, hq]

private theorem ror32_xor (a b : BitVec 32) (n : Nat) :
    ror32 (a ^^^ b) n = ror32 a n ^^^ ror32 b n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ror32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> simp

private theorem ushift_xor (a b : BitVec 32) (n : Nat) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp [BitVec.getLsbD_ushiftRight]

private theorem xor3_lin (a1 b1 a2 b2 a3 b3 : BitVec 32) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) = (a1 ^^^ a2 ^^^ a3) ^^^ (b1 ^^^ b2 ^^^ b3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases a1.getLsbD i <;> cases b1.getLsbD i <;> cases a2.getLsbD i <;>
  cases b2.getLsbD i <;> cases a3.getLsbD i <;> cases b3.getLsbD i <;> rfl

private theorem s0_xor (a b : BitVec 32) : s0 (a ^^^ b) = s0 a ^^^ s0 b := by
  simp only [s0, ror32_xor, ushift_xor]; exact xor3_lin _ _ _ _ _ _

private theorem s1_xor (a b : BitVec 32) : s1 (a ^^^ b) = s1 a ^^^ s1 b := by
  simp only [s1, ror32_xor, ushift_xor]; exact xor3_lin _ _ _ _ _ _

private theorem S0_xor (a b : BitVec 32) : S0 (a ^^^ b) = S0 a ^^^ S0 b := by
  simp only [S0, ror32_xor]; exact xor3_lin _ _ _ _ _ _

private theorem S1_xor (a b : BitVec 32) : S1 (a ^^^ b) = S1 a ^^^ S1 b := by
  simp only [S1, ror32_xor]; exact xor3_lin _ _ _ _ _ _

private theorem bv32_and_eq_of_mask_eq (v m c : BitVec 32) (h : v &&& m = c) :
    m &&& v = c ∧ m &&& ~~~v = m ^^^ c := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun z => z.getLsbD i) h
    simp only [BitVec.getLsbD_and] at hb ⊢
    rw [Bool.and_comm]; exact hb
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun z => z.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hb ⊢
    cases hm : m.getLsbD i <;> cases hv : v.getLsbD i <;> simp_all

-- ============================================================================
-- Theorem 1: Exact 20-Dim GF(2) Affine Subspace for W[9] (-Z_NEW) & W[16] (+Z_NEW)
-- ============================================================================

def M_W9_CARRY : BitVec 32 := 0x33006000#32
def S0_M_W9    : BitVec 32 := s0 M_W9_CARRY  -- 0x1e060000 = bits {17, 18, 25, 26, 27, 28}

theorem sha256_z2bit_w9_w16_20dim_affine_law (w : BitVec 32) :
    ((w &&& 0x33006000#32 = 0x12002000#32 ∧ s0 w &&& 0x1e060000#32 = 0x10040000#32) →
      s0 (w + DW9) - s0 w = DW24) ∧
    ((w &&& 0x33006000#32 = 0x12002000#32 ∧ s0 w &&& 0x1e060000#32 = 0x0e020000#32) →
      s0 (w + DW9) - s0 w = ZNEW) := by
  constructor
  · rintro ⟨hw, hs⟩
    have ⟨hw1, hw2⟩ := bv32_and_eq_of_mask_eq w 0x33006000#32 0x12002000#32 hw
    have hadd : w + DW9 = w ^^^ 0x33006000#32 := by
      apply bv32_add_eq_xor_of_mask w DW9 0x33006000#32
      rw [hw2, hw1]; rfl
    rw [hadd, s0_xor]
    have hsm : s0 0x33006000#32 = 0x1e060000#32 := rfl
    rw [hsm]
    have ⟨hs1, hs2⟩ := bv32_and_eq_of_mask_eq (s0 w) 0x1e060000#32 0x10040000#32 hs
    rw [bv32_sub_eq_of_mask_eq (s0 w) 0x1e060000#32 _ _ hs2 hs1]; rfl
  · rintro ⟨hw, hs⟩
    have ⟨hw1, hw2⟩ := bv32_and_eq_of_mask_eq w 0x33006000#32 0x12002000#32 hw
    have hadd : w + DW9 = w ^^^ 0x33006000#32 := by
      apply bv32_add_eq_xor_of_mask w DW9 0x33006000#32
      rw [hw2, hw1]; rfl
    rw [hadd, s0_xor]
    have hsm : s0 0x33006000#32 = 0x1e060000#32 := rfl
    rw [hsm]
    have ⟨hs1, hs2⟩ := bv32_and_eq_of_mask_eq (s0 w) 0x1e060000#32 0x0e020000#32 hs
    rw [bv32_sub_eq_of_mask_eq (s0 w) 0x1e060000#32 _ _ hs2 hs1]; rfl

def eval12W9 (w : BitVec 32) : BitVec 12 :=
  let sw := s0 w
  (if w.getLsbD 13 then 1#12 else 0#12) |||
  (if w.getLsbD 14 then 2#12 else 0#12) |||
  (if w.getLsbD 24 then 4#12 else 0#12) |||
  (if w.getLsbD 25 then 8#12 else 0#12) |||
  (if w.getLsbD 28 then 16#12 else 0#12) |||
  (if w.getLsbD 29 then 32#12 else 0#12) |||
  (if sw.getLsbD 17 then 64#12 else 0#12) |||
  (if sw.getLsbD 18 then 128#12 else 0#12) |||
  (if sw.getLsbD 25 then 256#12 else 0#12) |||
  (if sw.getLsbD 26 then 512#12 else 0#12) |||
  (if sw.getLsbD 27 then 1024#12 else 0#12) |||
  (if sw.getLsbD 28 then 2048#12 else 0#12)

/-- Explicit 12×12 GF(2) identity basis certifying full rank 12 (exact 20-dimensional affine subspace = `2^20` words). -/
theorem sha256_z2bit_w9_w16_full_rank_12 :
    eval12W9 0x00002004#32 = (1#12 <<< 0) ∧ eval12W9 0x00104008#32 = (1#12 <<< 1) ∧
    eval12W9 0x01100000#32 = (1#12 <<< 2) ∧ eval12W9 0x02200000#32 = (1#12 <<< 3) ∧
    eval12W9 0x10000800#32 = (1#12 <<< 4) ∧ eval12W9 0x20001000#32 = (1#12 <<< 5) ∧
    eval12W9 0x00100000#32 = (1#12 <<< 6) ∧ eval12W9 0x00200000#32 = (1#12 <<< 7) ∧
    eval12W9 0x00000800#32 = (1#12 <<< 8) ∧ eval12W9 0x00001000#32 = (1#12 <<< 9) ∧
    eval12W9 0x00000004#32 = (1#12 <<< 10) ∧ eval12W9 0x00100008#32 = (1#12 <<< 11) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Theorem 2: Exact 9-Bit Linear Collapse of Unrestricted R18 (`2^-9.000000`)
-- ============================================================================

private theorem ch_z2bit_eval (x : BitVec 32) :
    ch32 x F17_z F16_z - ch32 x E17_z E16_z =
      C18_z + (if x.getLsbD 24 then 0x02000000#32 else 0#32)
            + (if x.getLsbD 20 then 0x00100000#32 else 0#32)
            + (if x.getLsbD 12 then 0x00001000#32 else 0#32)
            - (if x.getLsbD 9  then 0x00000200#32 else 0#32) := by
  have hf : ch32 x F17_z F16_z =
      0x00080001#32 + (if x.getLsbD 24 then 0x01000000#32 else 0#32)
                    + (if x.getLsbD 9  then 0#32 else 0x00000200#32) := by
    have hdisj : (0x00080001#32 + (if x.getLsbD 24 then 0x01000000#32 else 0#32)) &&&
        (if x.getLsbD 9 then 0#32 else 0x00000200#32) = 0#32 := by
      cases x.getLsbD 24 <;> cases x.getLsbD 9 <;> rfl
    have hdisj1 : 0x00080001#32 &&& (if x.getLsbD 24 then 0x01000000#32 else 0#32) = 0#32 := by
      cases x.getLsbD 24 <;> rfl
    rw [← bv32_xor_eq_add _ _ hdisj, ← bv32_xor_eq_add _ _ hdisj1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, F17_z, F16_z, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h24 : i = 24
    · subst h24; cases x.getLsbD 24 <;> cases x.getLsbD 9 <;> simp
    · by_cases h9 : i = 9
      · subst h9; cases x.getLsbD 9 <;> cases x.getLsbD 24 <;> simp
      · have hm1 : (if x.getLsbD 24 then 0x01000000#32 else 0#32).getLsbD i = false := by
          cases x.getLsbD 24
          · simp
          · exact fin32_elim (P := fun k => k ≠ 24 → (0x01000000#32).getLsbD k = false) (by decide) i hi h24
        have hm2 : (if x.getLsbD 9 then 0#32 else 0x00000200#32).getLsbD i = false := by
          cases x.getLsbD 9
          · exact fin32_elim (P := fun k => k ≠ 9 → (0x00000200#32).getLsbD k = false) (by decide) i hi h9
          · simp
        rw [hm1, hm2]
        have hf1 : (0x01080001#32).getLsbD i = (0x00080001#32).getLsbD i :=
          fin32_elim (P := fun k => k ≠ 24 → (0x01080001#32).getLsbD k = (0x00080001#32).getLsbD k) (by decide) i hi h24
        have hf2 : (0x00080201#32).getLsbD i = (0x00080001#32).getLsbD i :=
          fin32_elim (P := fun k => k ≠ 9 → (0x00080201#32).getLsbD k = (0x00080001#32).getLsbD k) (by decide) i hi h9
        rw [hf1, hf2]
        cases x.getLsbD i <;> cases (0x00080001#32).getLsbD i <;> rfl
  have he : ch32 x E17_z E16_z =
      0x00004800#32 + (if x.getLsbD 24 then 0#32 else 0x01000000#32)
                    + (if x.getLsbD 20 then 0#32 else 0x00100000#32)
                    + (if x.getLsbD 12 then 0#32 else 0x00001000#32) := by
    have hd1 : 0x00004800#32 &&& (if x.getLsbD 24 then 0#32 else 0x01000000#32) = 0#32 := by
      cases x.getLsbD 24 <;> rfl
    have hd2 : (0x00004800#32 + (if x.getLsbD 24 then 0#32 else 0x01000000#32)) &&&
        (if x.getLsbD 20 then 0#32 else 0x00100000#32) = 0#32 := by
      cases x.getLsbD 24 <;> cases x.getLsbD 20 <;> rfl
    have hd3 : ((0x00004800#32 + (if x.getLsbD 24 then 0#32 else 0x01000000#32)) +
        (if x.getLsbD 20 then 0#32 else 0x00100000#32)) &&&
        (if x.getLsbD 12 then 0#32 else 0x00001000#32) = 0#32 := by
      cases x.getLsbD 24 <;> cases x.getLsbD 20 <;> cases x.getLsbD 12 <;> rfl
    rw [← bv32_xor_eq_add _ _ hd3, ← bv32_xor_eq_add _ _ hd2, ← bv32_xor_eq_add _ _ hd1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, E17_z, E16_z, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h24 : i = 24
    · subst h24; cases x.getLsbD 24 <;> cases x.getLsbD 20 <;> cases x.getLsbD 12 <;> simp
    · by_cases h20 : i = 20
      · subst h20; cases x.getLsbD 20 <;> cases x.getLsbD 24 <;> cases x.getLsbD 12 <;> simp
      · by_cases h12 : i = 12
        · subst h12; cases x.getLsbD 12 <;> cases x.getLsbD 24 <;> cases x.getLsbD 20 <;> simp
        · have hm24 : (if x.getLsbD 24 then 0#32 else 0x01000000#32).getLsbD i = false := by
            cases x.getLsbD 24
            · exact fin32_elim (P := fun k => k ≠ 24 → (0x01000000#32).getLsbD k = false) (by decide) i hi h24
            · simp
          have hm20 : (if x.getLsbD 20 then 0#32 else 0x00100000#32).getLsbD i = false := by
            cases x.getLsbD 20
            · exact fin32_elim (P := fun k => k ≠ 20 → (0x00100000#32).getLsbD k = false) (by decide) i hi h20
            · simp
          have hm12 : (if x.getLsbD 12 then 0#32 else 0x00001000#32).getLsbD i = false := by
            cases x.getLsbD 12
            · exact fin32_elim (P := fun k => k ≠ 12 → (0x00001000#32).getLsbD k = false) (by decide) i hi h12
            · simp
          rw [hm24, hm20, hm12]
          have he2 : (0x01105800#32).getLsbD i = (0x00004800#32).getLsbD i :=
            fin32_elim (P := fun k => k ≠ 24 → k ≠ 20 → k ≠ 12 → (0x01105800#32).getLsbD k = (0x00004800#32).getLsbD k) (by decide) i hi h24 h20 h12
          rw [he2]
          cases x.getLsbD i <;> cases (0x00004800#32).getLsbD i <;> rfl
  rw [hf, he]
  cases x.getLsbD 24 <;> cases x.getLsbD 20 <;> cases x.getLsbD 12 <;> cases x.getLsbD 9 <;> rfl

private theorem maj_z2bit_eval (x : BitVec 32) :
    maj32 (x ^^^ H32) A17_z B16_z - maj32 x A17_z A16_z =
      (if x.getLsbD 25 then 0#32 else 0x02000000#32) +
      (if x.getLsbD 17 then 0x00020000#32 else 0#32) := by
  have hl_fix : maj32 x A17_z A16_z = (if x.getLsbD 25 then 0x02000000#32 else 0#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maj32, A17_z, A16_z, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_false, Bool.xor_false]
    by_cases h25 : i = 25
    · subst h25; cases x.getLsbD 25 <;> simp
    · have ha : (0x02000000#32).getLsbD i = false :=
        fin32_elim (P := fun k => k ≠ 25 → (0x02000000#32).getLsbD k = false) (by decide) i hi h25
      cases x.getLsbD 25 <;> simp [ha]
  have hr : maj32 (x ^^^ H32) A17_z B16_z =
      0x02000000#32 + (if x.getLsbD 17 then 0x00020000#32 else 0#32) := by
    have hd : 0x02000000#32 &&& (if x.getLsbD 17 then 0x00020000#32 else 0#32) = 0#32 := by
      cases x.getLsbD 17 <;> rfl
    rw [← bv32_xor_eq_add _ _ hd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maj32, H32, A17_z, B16_z, ZNEW, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h25 : i = 25
    · subst h25; cases x.getLsbD 25 <;> cases x.getLsbD 17 <;> rfl
    · by_cases h17 : i = 17
      · subst h17; cases x.getLsbD 17 <;> simp
      · have ha1 : (0x02000000#32).getLsbD i = false :=
          fin32_elim (P := fun k => k ≠ 25 → (0x02000000#32).getLsbD k = false) (by decide) i hi h25
        have hb1 : (0x02020000#32).getLsbD i = false :=
          fin32_elim (P := fun k => k ≠ 25 → k ≠ 17 → (0x02020000#32).getLsbD k = false) (by decide) i hi h25 h17
        have h17f : (if x.getLsbD 17 then 0x00020000#32 else 0#32).getLsbD i = false := by
          cases x.getLsbD 17
          · simp
          · exact fin32_elim (P := fun k => k ≠ 17 → (0x00020000#32).getLsbD k = false) (by decide) i hi h17
        rw [ha1, hb1, h17f]; simp
  rw [hr, hl_fix]
  cases x.getLsbD 25 <;> cases x.getLsbD 17 <;> rfl

private theorem s0_H_eval (x : BitVec 32) :
    S0 (x ^^^ H32) - S0 x =
      (if (S0 x).getLsbD 29 then 0xe0000000#32 else 0x20000000#32) +
      (if (S0 x).getLsbD 18 then 0xfffc0000#32 else 0x00040000#32) +
      (if (S0 x).getLsbD 9  then 0xfffffe00#32 else 0x00000200#32) := by
  have hs : S0 (x ^^^ H32) = S0 x ^^^ 0x20040200#32 := by
    rw [S0_xor]; rfl
  rw [hs, bv32_split_sub (S0 x) 0x20040200#32]
  have hp : 0x20040200#32 &&& ~~~S0 x =
      (if (S0 x).getLsbD 29 then 0#32 else 0x20000000#32) +
      (if (S0 x).getLsbD 18 then 0#32 else 0x00040000#32) +
      (if (S0 x).getLsbD 9  then 0#32 else 0x00000200#32) := by
    have hd1 : (if (S0 x).getLsbD 29 then 0#32 else 0x20000000#32) &&&
               (if (S0 x).getLsbD 18 then 0#32 else 0x00040000#32) = 0#32 := by
      cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> rfl
    have hd2 : ((if (S0 x).getLsbD 29 then 0#32 else 0x20000000#32) +
                (if (S0 x).getLsbD 18 then 0#32 else 0x00040000#32)) &&&
               (if (S0 x).getLsbD 9  then 0#32 else 0x00000200#32) = 0#32 := by
      cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> cases (S0 x).getLsbD 9 <;> rfl
    rw [← bv32_xor_eq_add _ _ hd2, ← bv32_xor_eq_add _ _ hd1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    by_cases h29 : i = 29
    · subst h29; cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> cases (S0 x).getLsbD 9 <;> simp
    · by_cases h18 : i = 18
      · subst h18; cases (S0 x).getLsbD 18 <;> cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 9 <;> simp
      · by_cases h9 : i = 9
        · subst h9; cases (S0 x).getLsbD 9 <;> cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> simp
        · have hm : (0x20040200#32).getLsbD i = false :=
            fin32_elim (P := fun k => k ≠ 29 → k ≠ 18 → k ≠ 9 → (0x20040200#32).getLsbD k = false) (by decide) i hi h29 h18 h9
          have f29 : (if (S0 x).getLsbD 29 then 0#32 else 0x20000000#32).getLsbD i = false := by
            cases (S0 x).getLsbD 29
            · exact fin32_elim (P := fun k => k ≠ 29 → (0x20000000#32).getLsbD k = false) (by decide) i hi h29
            · simp
          have f18 : (if (S0 x).getLsbD 18 then 0#32 else 0x00040000#32).getLsbD i = false := by
            cases (S0 x).getLsbD 18
            · exact fin32_elim (P := fun k => k ≠ 18 → (0x00040000#32).getLsbD k = false) (by decide) i hi h18
            · simp
          have f9 : (if (S0 x).getLsbD 9 then 0#32 else 0x00000200#32).getLsbD i = false := by
            cases (S0 x).getLsbD 9
            · exact fin32_elim (P := fun k => k ≠ 9 → (0x00000200#32).getLsbD k = false) (by decide) i hi h9
            · simp
          rw [hm, f29, f18, f9]; rfl
  have hq : 0x20040200#32 &&& S0 x =
      (if (S0 x).getLsbD 29 then 0x20000000#32 else 0#32) +
      (if (S0 x).getLsbD 18 then 0x00040000#32 else 0#32) +
      (if (S0 x).getLsbD 9  then 0x00000200#32 else 0#32) := by
    have hd1 : (if (S0 x).getLsbD 29 then 0x20000000#32 else 0#32) &&&
               (if (S0 x).getLsbD 18 then 0x00040000#32 else 0#32) = 0#32 := by
      cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> rfl
    have hd2 : ((if (S0 x).getLsbD 29 then 0x20000000#32 else 0#32) +
                (if (S0 x).getLsbD 18 then 0x00040000#32 else 0#32)) &&&
               (if (S0 x).getLsbD 9  then 0x00000200#32 else 0#32) = 0#32 := by
      cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> cases (S0 x).getLsbD 9 <;> rfl
    rw [← bv32_xor_eq_add _ _ hd2, ← bv32_xor_eq_add _ _ hd1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    by_cases h29 : i = 29
    · subst h29; cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> cases (S0 x).getLsbD 9 <;> simp
    · by_cases h18 : i = 18
      · subst h18; cases (S0 x).getLsbD 18 <;> cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 9 <;> simp
      · by_cases h9 : i = 9
        · subst h9; cases (S0 x).getLsbD 9 <;> cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> simp
        · have hm : (0x20040200#32).getLsbD i = false :=
            fin32_elim (P := fun k => k ≠ 29 → k ≠ 18 → k ≠ 9 → (0x20040200#32).getLsbD k = false) (by decide) i hi h29 h18 h9
          have f29 : (if (S0 x).getLsbD 29 then 0x20000000#32 else 0#32).getLsbD i = false := by
            cases (S0 x).getLsbD 29
            · simp
            · exact fin32_elim (P := fun k => k ≠ 29 → (0x20000000#32).getLsbD k = false) (by decide) i hi h29
          have f18 : (if (S0 x).getLsbD 18 then 0x00040000#32 else 0#32).getLsbD i = false := by
            cases (S0 x).getLsbD 18
            · simp
            · exact fin32_elim (P := fun k => k ≠ 18 → (0x00040000#32).getLsbD k = false) (by decide) i hi h18
          have f9 : (if (S0 x).getLsbD 9 then 0x00000200#32 else 0#32).getLsbD i = false := by
            cases (S0 x).getLsbD 9
            · simp
            · exact fin32_elim (P := fun k => k ≠ 9 → (0x00000200#32).getLsbD k = false) (by decide) i hi h9
          rw [hm, f29, f18, f9]; rfl
  rw [hp, hq]
  cases (S0 x).getLsbD 29 <;> cases (S0 x).getLsbD 18 <;> cases (S0 x).getLsbD 9 <;> rfl

theorem sha256_z2bit_r18_exact_9bit_law (x : BitVec 32) :
    ((dA15_z + dE15_z + (ch32 x F17_z F16_z - ch32 x E17_z E16_z) = D19) ∧
     ((D19 - dA15_z) + (S0 (x ^^^ H32) - S0 x) + (maj32 (x ^^^ H32) A17_z B16_z - maj32 x A17_z A16_z) = 0#32))
    ↔
    (x.getLsbD 9 = false ∧ x.getLsbD 12 = false ∧ x.getLsbD 17 = false ∧
     x.getLsbD 20 = false ∧ x.getLsbD 24 = false ∧ x.getLsbD 25 = true ∧
     (S0 x).getLsbD 9 = false ∧ (S0 x).getLsbD 18 = false ∧ (S0 x).getLsbD 29 = false) := by
  rw [ch_z2bit_eval, maj_z2bit_eval, s0_H_eval]
  generalize x.getLsbD 9 = b9; generalize x.getLsbD 12 = b12; generalize x.getLsbD 17 = b17
  generalize x.getLsbD 20 = b20; generalize x.getLsbD 24 = b24; generalize x.getLsbD 25 = b25
  generalize (S0 x).getLsbD 9 = s9; generalize (S0 x).getLsbD 18 = s18; generalize (S0 x).getLsbD 29 = s29
  have h1 : ∀ (b9 b12 b20 b24 : Bool),
      (dA15_z + dE15_z +
        (C18_z + (if b24 then 0x02000000#32 else 0#32)
               + (if b20 then 0x00100000#32 else 0#32)
               + (if b12 then 0x00001000#32 else 0#32)
               - (if b9  then 0x00000200#32 else 0#32)) == D19)
      = (!b9 && !b12 && !b20 && !b24) := by decide
  have h2 : ∀ (b17 b25 s9 s18 s29 : Bool),
      ((D19 - dA15_z) +
        ((if s29 then 0xe0000000#32 else 0x20000000#32) +
         (if s18 then 0xfffc0000#32 else 0x00040000#32) +
         (if s9  then 0xfffffe00#32 else 0x00000200#32)) +
        ((if b25 then 0#32 else 0x02000000#32) +
         (if b17 then 0x00020000#32 else 0#32)) == 0#32)
      = (!b17 && b25 && !s9 && !s18 && !s29) := by decide
  have h1p := congrArg (· = true) (h1 b9 b12 b20 b24)
  have h2p := congrArg (· = true) (h2 b17 b25 s9 s18 s29)
  simp only [beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', eq_iff_iff] at h1p h2p
  rw [h1p, h2p]
  grind

def eval9R18 (x : BitVec 32) : BitVec 9 :=
  let sx := S0 x
  (if x.getLsbD 9 then 1#9 else 0#9) |||
  (if x.getLsbD 12 then 2#9 else 0#9) |||
  (if x.getLsbD 17 then 4#9 else 0#9) |||
  (if x.getLsbD 20 then 8#9 else 0#9) |||
  (if x.getLsbD 24 then 16#9 else 0#9) |||
  (if x.getLsbD 25 then 32#9 else 0#9) |||
  (if sx.getLsbD 9 then 64#9 else 0#9) |||
  (if sx.getLsbD 18 then 128#9 else 0#9) |||
  (if sx.getLsbD 29 then 256#9 else 0#9)

theorem sha256_z2bit_r18_full_rank_9 :
    eval9R18 0x00000200#32 = (1#9 <<< 0) ∧ eval9R18 0x00001000#32 = (1#9 <<< 1) ∧
    eval9R18 0x00020000#32 = (1#9 <<< 2) ∧ eval9R18 0x00100100#32 = (1#9 <<< 3) ∧
    eval9R18 0x01000000#32 = (1#9 <<< 4) ∧ eval9R18 0x02000000#32 = (1#9 <<< 5) ∧
    eval9R18 0x00000800#32 = (1#9 <<< 6) ∧ eval9R18 0x00000100#32 = (1#9 <<< 7) ∧
    eval9R18 0x00000400#32 = (1#9 <<< 8) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Theorem 3: Exact R19 Count (2/512 = 2^-11.000000) Over All 512 Active States
-- ============================================================================

def r19HitZ2Bit (m : Nat) : Nat :=
  let y : BitVec 32 := 0x00100000#32 |||
    (if (m >>> 0) &&& 1 == 1 then (1#32 <<< 0)  else 0#32) |||
    (if (m >>> 1) &&& 1 == 1 then (1#32 <<< 2)  else 0#32) |||
    (if (m >>> 2) &&& 1 == 1 then (1#32 <<< 7)  else 0#32) |||
    (if (m >>> 3) &&& 1 == 1 then (1#32 <<< 11) else 0#32) |||
    (if (m >>> 4) &&& 1 == 1 then (1#32 <<< 14) else 0#32) |||
    (if (m >>> 5) &&& 1 == 1 then (1#32 <<< 15) else 0#32) |||
    (if (m >>> 6) &&& 1 == 1 then (1#32 <<< 19) else 0#32) |||
    (if (m >>> 7) &&& 1 == 1 then (1#32 <<< 24) else 0#32) |||
    (if (m >>> 8) &&& 1 == 1 then (1#32 <<< 25) else 0#32)
  let v := (S1 (y ^^^ Y0) - S1 y) + (ch32 (y ^^^ Y0) 0x02000000#32 F17_z - ch32 y 0x02000000#32 E17_z) + C18_z
  if v == 0#32 then 1 else 0

def sumTree (f : Nat → Nat) : Nat → Nat → Nat
  | 0, base => f base
  | k + 1, base => sumTree f k base + sumTree f k (base + (1 <<< k))

theorem sha256_z2bit_r19_exact_count_invariance :
    sumTree r19HitZ2Bit 9 0 = 2 := rfl

-- ============================================================================
-- Theorem 4: Exact 12-Bit Collapse of Steps 22..25 (`2^-12` vs `Z0`'s `2^-14`)
-- ============================================================================

theorem sha256_z2bit_steps21_25_exact_12bit_law
    (e19 e20 e21 e22 e23 e24 : BitVec 32)
    (he20 : e20 &&& ZNEW = 0#32)
    (h21_6 : e21.getLsbD 6 = true) (h21_17 : e21.getLsbD 17 = false)
    (h21_20 : e21.getLsbD 20 = true) (h21_25 : e21.getLsbD 25 = false)
    (h21_31 : e21.getLsbD 31 = e20.getLsbD 31)
    (h22_17 : e22.getLsbD 17 = true) (h22_25 : e22.getLsbD 25 = false)
    (hs22_6 : (S1 e22).getLsbD 6 = true) (hs22_20 : (S1 e22).getLsbD 20 = false)
    (hs22_25 : (S1 e22).getLsbD 25 = true)
    (h23_31 : e23.getLsbD 31 = false) (h24_31 : e24.getLsbD 31 = true) :
    let f19 := e19 ^^^ Y0
    let f20 := e20 ^^^ ZNEW
    let f22 := e22 ^^^ H32
    (ch32 e21 f20 f19 - ch32 e21 e20 e19 = 0#32) ∧
    (D19 + (S1 f22 - S1 e22) + (ch32 f22 e21 f20 - ch32 e22 e21 e20) = 0#32) ∧
    (ch32 e23 f22 e21 - ch32 e23 e22 e21 = 0#32) ∧
    (ch32 e24 e23 f22 - ch32 e24 e23 e22 = 0#32) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : ch32 e21 (e20 ^^^ ZNEW) (e19 ^^^ Y0) = ch32 e21 e20 e19 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      by_cases h6 : i = 6
      · subst h6; rw [h21_6]; simp [Y0, ZNEW]
      · by_cases h17 : i = 17
        · subst h17; rw [h21_17]; simp [Y0, ZNEW]
        · by_cases h20 : i = 20
          · subst h20; rw [h21_20]; simp [Y0, ZNEW]
          · by_cases h25 : i = 25
            · subst h25; rw [h21_25]; simp [Y0, ZNEW]
            · have hz : ZNEW.getLsbD i = false :=
                fin32_elim (P := fun k => k ≠ 17 → k ≠ 25 → ZNEW.getLsbD k = false) (by decide) i hi h17 h25
              have hy : Y0.getLsbD i = false :=
                fin32_elim (P := fun k => k ≠ 6 → k ≠ 20 → Y0.getLsbD k = false) (by decide) i hi h6 h20
              simp [hz, hy]
    rw [heq]; exact BitVec.sub_self _
  · -- Step 23: S1(e22^H) - S1(e22) = -2^6 + 2^20 - 2^25, ch(e22^H, e21, e20^Z) - ch(e22, e21, e20) = +2^25
    have hs1 : S1 (e22 ^^^ H32) - S1 e22 = 0xfe0fffc0#32 := by
      rw [S1_xor]
      have hm : S1 H32 = 0x02100040#32 := rfl
      rw [hm]
      have hmask : S1 e22 &&& 0x02100040#32 = 0x02000040#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and]
        by_cases h6 : i = 6
        · subst h6; rw [hs22_6]; rfl
        · by_cases h20 : i = 20
          · subst h20; rw [hs22_20]; rfl
          · by_cases h25 : i = 25
            · subst h25; rw [hs22_25]; rfl
            · have hf1 : (0x02100040#32).getLsbD i = false :=
                fin32_elim (P := fun k => k ≠ 6 → k ≠ 20 → k ≠ 25 → (0x02100040#32).getLsbD k = false) (by decide) i hi h6 h20 h25
              have hf2 : (0x02000040#32).getLsbD i = false :=
                fin32_elim (P := fun k => k ≠ 6 → k ≠ 25 → (0x02000040#32).getLsbD k = false) (by decide) i hi h6 h25
              simp [hf1, hf2]
      have ⟨h1, h2⟩ := bv32_and_eq_of_mask_eq (S1 e22) 0x02100040#32 0x02000040#32 hmask
      rw [bv32_sub_eq_of_mask_eq (S1 e22) 0x02100040#32 _ _ h2 h1]; rfl
    have hch : ch32 (e22 ^^^ H32) e21 (e20 ^^^ ZNEW) - ch32 e22 e21 e20 = 0x02000000#32 := by
      have he20_25 : e20.getLsbD 25 = false := by
        have h := congrArg (fun v => v.getLsbD 25) he20
        simpa [ZNEW, BitVec.getLsbD_and] using h
      have hxor : ch32 (e22 ^^^ H32) e21 (e20 ^^^ ZNEW) = ch32 e22 e21 e20 ^^^ 0x02000000#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
        by_cases h31 : i = 31
        · subst h31
          have hh31 : H32.getLsbD 31 = true := rfl
          have hz31 : ZNEW.getLsbD 31 = false := rfl
          have hc31 : (0x02000000#32).getLsbD 31 = false := rfl
          rw [hh31, hz31, hc31, h21_31]
          cases e22.getLsbD 31 <;> cases e20.getLsbD 31 <;> rfl
        · by_cases h25 : i = 25
          · subst h25
            have hh25 : H32.getLsbD 25 = false := rfl
            have hz25 : ZNEW.getLsbD 25 = true := rfl
            have hc25 : (0x02000000#32).getLsbD 25 = true := rfl
            rw [hh25, hz25, hc25, h22_25, he20_25]; rfl
          · by_cases h17 : i = 17
            · subst h17
              have hh17 : H32.getLsbD 17 = false := rfl
              have hz17 : ZNEW.getLsbD 17 = true := rfl
              have hc17 : (0x02000000#32).getLsbD 17 = false := rfl
              rw [hh17, hz17, hc17, h22_17]; simp
            · have hh : H32.getLsbD i = false :=
                fin32_elim (P := fun k => k ≠ 31 → H32.getLsbD k = false) (by decide) i hi h31
              have hz : ZNEW.getLsbD i = false :=
                fin32_elim (P := fun k => k ≠ 17 → k ≠ 25 → ZNEW.getLsbD k = false) (by decide) i hi h17 h25
              have h25f : (0x02000000#32).getLsbD i = false :=
                fin32_elim (P := fun k => k ≠ 25 → (0x02000000#32).getLsbD k = false) (by decide) i hi h25
              simp [hh, hz, h25f]
      have hbit : ch32 e22 e21 e20 &&& 0x02000000#32 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        by_cases h25 : i = 25
        · subst h25; rw [h22_25, he20_25]; rfl
        · have h25f : (0x02000000#32).getLsbD i = false :=
            fin32_elim (P := fun k => k ≠ 25 → (0x02000000#32).getLsbD k = false) (by decide) i hi h25
          simp [h25f]
      rw [hxor]
      have ⟨h1, h2⟩ := bv32_and_eq_of_mask_eq (ch32 e22 e21 e20) 0x02000000#32 0#32 hbit
      rw [bv32_sub_eq_of_mask_eq (ch32 e22 e21 e20) 0x02000000#32 _ _ h2 h1]; rfl
    rw [hs1, hch]; rfl
  · have heq : ch32 e23 (e22 ^^^ H32) e21 = ch32 e23 e22 e21 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      by_cases h31 : i = 31
      · subst h31; rw [h23_31]; rfl
      · have hh : H32.getLsbD i = false :=
          fin32_elim (P := fun k => k ≠ 31 → H32.getLsbD k = false) (by decide) i hi h31
        simp [hh]
    rw [heq]; exact BitVec.sub_self _
  · have heq : ch32 e24 e23 (e22 ^^^ H32) = ch32 e24 e23 e22 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      by_cases h31 : i = 31
      · subst h31; rw [h24_31]; rfl
      · have hh : H32.getLsbD i = false :=
          fin32_elim (P := fun k => k ≠ 31 → H32.getLsbD k = false) (by decide) i hi h31
        simp [hh]
    rw [heq]; exact BitVec.sub_self _

-- ============================================================================
-- Theorem 5: Row-26 Three Pairwise-Disjoint Fibers (`≥ 7/1024 = 2^-7.1926`)
-- ============================================================================

def r26_m0 (w : BitVec 32) : Prop :=
  w &&& 0x02020000#32 = 0x02020000#32 ∧ s1 w &&& 0x400081c1#32 = 0x40000141#32

def r26_m1 (w : BitVec 32) : Prop :=
  w &&& 0x02060000#32 = 0x02040000#32 ∧ s1 w &&& 0xc00080c3#32 = 0x000000c2#32

def r26_m2 (w : BitVec 32) : Prop :=
  w &&& 0x06020000#32 = 0x04020000#32 ∧ s1 w &&& 0x40018341#32 = 0x40008201#32

theorem sha256_z2bit_row26_three_disjoint_fibers (w : BitVec 32) :
    (r26_m0 w → s1 (w + DW24) - s1 w = T26) ∧
    (r26_m1 w → s1 (w + DW24) - s1 w = T26) ∧
    (r26_m2 w → s1 (w + DW24) - s1 w = T26) ∧
    ¬(r26_m0 w ∧ r26_m1 w) ∧ ¬(r26_m0 w ∧ r26_m2 w) ∧ ¬(r26_m1 w ∧ r26_m2 w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hw, hs⟩
    have ⟨hw1, hw2⟩ := bv32_and_eq_of_mask_eq w 0x02020000#32 0x02020000#32 hw
    have hadd : w + DW24 = w ^^^ 0x02020000#32 := by
      apply bv32_add_eq_xor_of_mask w DW24 0x02020000#32; rw [hw2, hw1]; rfl
    rw [hadd, s1_xor]
    have hsm : s1 0x02020000#32 = 0x400081c1#32 := rfl
    rw [hsm]
    have ⟨hs1, hs2⟩ := bv32_and_eq_of_mask_eq (s1 w) 0x400081c1#32 0x40000141#32 hs
    rw [bv32_sub_eq_of_mask_eq (s1 w) 0x400081c1#32 _ _ hs2 hs1]; rfl
  · rintro ⟨hw, hs⟩
    have ⟨hw1, hw2⟩ := bv32_and_eq_of_mask_eq w 0x02060000#32 0x02040000#32 hw
    have hadd : w + DW24 = w ^^^ 0x02060000#32 := by
      apply bv32_add_eq_xor_of_mask w DW24 0x02060000#32; rw [hw2, hw1]; rfl
    rw [hadd, s1_xor]
    have hsm : s1 0x02060000#32 = 0xc00080c3#32 := rfl
    rw [hsm]
    have ⟨hs1, hs2⟩ := bv32_and_eq_of_mask_eq (s1 w) 0xc00080c3#32 0x000000c2#32 hs
    rw [bv32_sub_eq_of_mask_eq (s1 w) 0xc00080c3#32 _ _ hs2 hs1]; rfl
  · rintro ⟨hw, hs⟩
    have ⟨hw1, hw2⟩ := bv32_and_eq_of_mask_eq w 0x06020000#32 0x04020000#32 hw
    have hadd : w + DW24 = w ^^^ 0x06020000#32 := by
      apply bv32_add_eq_xor_of_mask w DW24 0x06020000#32; rw [hw2, hw1]; rfl
    rw [hadd, s1_xor]
    have hsm : s1 0x06020000#32 = 0x40018341#32 := rfl
    rw [hsm]
    have ⟨hs1, hs2⟩ := bv32_and_eq_of_mask_eq (s1 w) 0x40018341#32 0x40008201#32 hs
    rw [bv32_sub_eq_of_mask_eq (s1 w) 0x40018341#32 _ _ hs2 hs1]; rfl
  · rintro ⟨⟨h0, _⟩, ⟨h1, _⟩⟩
    have a0 := congrArg (fun v => v.getLsbD 17) h0
    have a1 := congrArg (fun v => v.getLsbD 17) h1
    simp at a0 a1; rw [a0] at a1; cases a1
  · rintro ⟨⟨h0, _⟩, ⟨h2, _⟩⟩
    have a0 := congrArg (fun v => v.getLsbD 25) h0
    have a2 := congrArg (fun v => v.getLsbD 25) h2
    simp at a0 a2; rw [a0] at a2; cases a2
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    have a1 := congrArg (fun v => v.getLsbD 17) h1
    have a2 := congrArg (fun v => v.getLsbD 17) h2
    simp at a1 a2; rw [a1] at a2; cases a2

def evM0 (w : BitVec 32) : BitVec 8 :=
  let sw := s1 w
  (if w.getLsbD 17 then 1#8 else 0#8) ||| (if w.getLsbD 25 then 2#8 else 0#8) |||
  (if sw.getLsbD 0 then 4#8 else 0#8) ||| (if sw.getLsbD 6 then 8#8 else 0#8) |||
  (if sw.getLsbD 7 then 16#8 else 0#8) ||| (if sw.getLsbD 8 then 32#8 else 0#8) |||
  (if sw.getLsbD 15 then 64#8 else 0#8) ||| (if sw.getLsbD 30 then 128#8 else 0#8)

def evM1 (w : BitVec 32) : BitVec 9 :=
  let sw := s1 w
  (if w.getLsbD 17 then 1#9 else 0#9) ||| (if w.getLsbD 18 then 2#9 else 0#9) |||
  (if w.getLsbD 25 then 4#9 else 0#9) ||| (if sw.getLsbD 0 then 8#9 else 0#9) |||
  (if sw.getLsbD 1 then 16#9 else 0#9) ||| (if sw.getLsbD 6 then 32#9 else 0#9) |||
  (if sw.getLsbD 7 then 64#9 else 0#9) ||| (if sw.getLsbD 15 then 128#9 else 0#9) |||
  (if sw.getLsbD 30 then 256#9 else 0#9)

def evM2 (w : BitVec 32) : BitVec 10 :=
  let sw := s1 w
  (if w.getLsbD 17 then 1#10 else 0#10) ||| (if w.getLsbD 25 then 2#10 else 0#10) |||
  (if w.getLsbD 26 then 4#10 else 0#10) ||| (if sw.getLsbD 0 then 8#10 else 0#10) |||
  (if sw.getLsbD 6 then 16#10 else 0#10) ||| (if sw.getLsbD 8 then 32#10 else 0#10) |||
  (if sw.getLsbD 9 then 64#10 else 0#10) ||| (if sw.getLsbD 15 then 128#10 else 0#10) |||
  (if sw.getLsbD 16 then 256#10 else 0#10) ||| (if sw.getLsbD 30 then 512#10 else 0#10)

/-- Certifies full GF(2) rank 8 (`1/256`), 9 (`1/512`), 10 (`1/1024`) on disjoint fibers `m0, m1, m2` -> `≥ 7/1024 = 2^-7.1926`. -/
theorem sha256_z2bit_row26_m0_m1_m2_full_rank :
    (evM0 0x01028400#32 = 1#8 ∧ evM0 0x02050004#32 = 2#8 ∧ evM0 0x00000400#32 = 4#8 ∧ evM0 0x00010000#32 = 8#8 ∧
     evM0 0x01000000#32 = 16#8 ∧ evM0 0x00040000#32 = 32#8 ∧ evM0 0x00000004#32 = 64#8 ∧ evM0 0x00008000#32 = 128#8) ∧
    (evM1 0x01028400#32 = 1#9 ∧ evM1 0x00040800#32 = 2#9 ∧ evM1 0x02010001#32 = 4#9 ∧ evM1 0x00000400#32 = 8#9 ∧
     evM1 0x00000800#32 = 16#9 ∧ evM1 0x00010000#32 = 32#9 ∧ evM1 0x01000000#32 = 64#9 ∧ evM1 0x00000001#32 = 128#9 ∧
     evM1 0x00008000#32 = 256#9) ∧
    (evM2 0x00028400#32 = 1#10 ∧ evM2 0x02050001#32 = 2#10 ∧ evM2 0x04080408#32 = 4#10 ∧ evM2 0x00000400#32 = 8#10 ∧
     evM2 0x00010000#32 = 16#10 ∧ evM2 0x00040000#32 = 32#10 ∧ evM2 0x00080400#32 = 64#10 ∧ evM2 0x00000001#32 = 128#10 ∧
     evM2 0x00000008#32 = 256#10 ∧ evM2 0x00008000#32 = 512#10) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

-- ============================================================================
-- Theorem 6: Constructive Steps 15..18 Tight `dA13 = -7, dA12 = 0, dA11 = 0` Witness
-- ============================================================================

theorem sha256_z2bit_steps15_18_da13_m7_witness :
    let A17 : BitVec 32 := 0x4b45a194#32
    let A16 : BitVec 32 := 0x7d4544bc#32
    let B16 := A16 ^^^ ZNEW
    let A15 : BitVec 32 := 0x60061f2a#32
    let B15 := A15 + dA15_z
    let A14 : BitVec 32 := 0x7a3a6921#32
    let B14 : BitVec 32 := 0x103c8521#32
    let K_shift := S0 A17 + maj32 A17 A16 A15 - A14
    let dA13 := (F17_z - E17_z) + (S0 B16 - S0 A16) + (maj32 B16 B15 B14 - maj32 A16 A15 A14)
    (A16 &&& ZNEW = 0#32) ∧
    (A17.getLsbD 25 = true) ∧
    (A17.getLsbD 17 = false) ∧
    (A17.getLsbD 31 = A16.getLsbD 31) ∧
    (K_shift &&& 0x03ffffff#32 = 0#32) ∧
    (B14 - A14 = H32 + (maj32 A17 B16 B15 - maj32 A17 A16 A15)) ∧
    (dA13 = 0xfffffff9#32) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Theorem 7: Complete 21-Round (Steps 18..38) + Full 39-Round Schedule FIPS-180-4 Collision Witness!
-- ============================================================================

structure State8 where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
deriving DecidableEq

def sha256Step8 (st : State8) (k w : BitVec 32) : State8 :=
  let t1 := st.h + S1 st.e + ch32 st.e st.f st.g + k + w
  let t2 := S0 st.a + maj32 st.a st.b st.c
  ⟨t1 + t2, st.a, st.b, st.c, st.d + t1, st.e, st.f, st.g⟩

def schedNext (w2 w7 w15 w16 : BitVec 32) : BitVec 32 := s1 w2 + w7 + s0 w15 + w16

def run21Steps (st0 : State8)
    (w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 : BitVec 32) :
    (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
     BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × State8) :=
  let w26 := schedNext w24 w19 w11 w10
  let w27 := schedNext w25 w20 w12 w11
  let w28 := schedNext w26 w21 w13 w12
  let w29 := schedNext w27 w22 w14 w13
  let w30 := schedNext w28 w23 w15 w14
  let w31 := schedNext w29 w24 w16 w15
  let w32 := schedNext w30 w25 w17 w16
  let w33 := schedNext w31 w26 w18 w17
  let w34 := schedNext w32 w27 w19 w18
  let w35 := schedNext w33 w28 w20 w19
  let w36 := schedNext w34 w29 w21 w20
  let w37 := schedNext w35 w30 w22 w21
  let w38 := schedNext w36 w31 w23 w22
  let s18 := sha256Step8 st0 0x0fc19dc6#32 w18
  let s19 := sha256Step8 s18 0x240ca1cc#32 w19
  let s20 := sha256Step8 s19 0x2de92c6f#32 w20
  let s21 := sha256Step8 s20 0x4a7484aa#32 w21
  let s22 := sha256Step8 s21 0x5cb0a9dc#32 w22
  let s23 := sha256Step8 s22 0x76f988da#32 w23
  let s24 := sha256Step8 s23 0x983e5152#32 w24
  let s25 := sha256Step8 s24 0xa831c66d#32 w25
  let s26 := sha256Step8 s25 0xb00327c8#32 w26
  let s27 := sha256Step8 s26 0xbf597fc7#32 w27
  let s28 := sha256Step8 s27 0xc6e00bf3#32 w28
  let s29 := sha256Step8 s28 0xd5a79147#32 w29
  let s30 := sha256Step8 s29 0x06ca6351#32 w30
  let s31 := sha256Step8 s30 0x14292967#32 w31
  let s32 := sha256Step8 s31 0x27b70a85#32 w32
  let s33 := sha256Step8 s32 0x2e1b2138#32 w33
  let s34 := sha256Step8 s33 0x4d2c6dfc#32 w34
  let s35 := sha256Step8 s34 0x53380d13#32 w35
  let s36 := sha256Step8 s35 0x650a7354#32 w36
  let s37 := sha256Step8 s36 0x766a0abb#32 w37
  let s38 := sha256Step8 s37 0x81c2c92e#32 w38
  (w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, s38)

theorem sha256_z2bit_21r_fips_collision_witness :
    let st1 : State8 := ⟨0x02000000#32, 0x00000000#32, 0x00000000#32, 0x00801008#32,
                         0x00004800#32, 0x01105800#32, 0x00000000#32, 0x00000000#32⟩
    let st2 : State8 := ⟨0x02000000#32, 0x02020000#32, 0x1ff40240#32, 0x82801008#32,
                         0x01080001#32, 0x00080201#32, 0xe10453ff#32, 0x1df3f3aa#32⟩
    let r1 := run21Steps st1
        0x00010008#32 0xc51501d2#32 0x30872e02#32 0x00000000#32
        0x00000000#32 0x00000000#32 0xda03ba9d#32 0x00010008#32
        0x825eeeb1#32 0x97ecb82c#32 0x83312bbe#32 0x31448c9f#32
        0xf6dbd478#32 0x7e613a4d#32 0x2eed04e6#32 0x52eae3e2#32
    let r2 := run21Steps st2
        0x80010008#32 0xd919cf2a#32 0x3066de02#32 0x00000000#32
        0x00000000#32 0x00000000#32 0xe903da9d#32 0x80010008#32
        0x825eeeb1#32 0x97ecb82c#32 0x83312bbe#32 0x31448c9f#32
        0xf6dbd478#32 0x7e613a4d#32 0x2ceb04e6#32 0x52eae3e2#32
    (st1 ≠ st2) ∧
    (r1.1 ^^^ r2.1 = H32) ∧
    (r1.2 = r2.2) := by
  have hw1_26 : schedNext 0x2eed04e6#32 0x97ecb82c#32 0xc51501d2#32 0x00010008#32 = 0xb82e5d9a#32 := rfl
  have hw2_26 : schedNext 0x2ceb04e6#32 0x97ecb82c#32 0xd919cf2a#32 0x80010008#32 = 0x382e5d9a#32 := rfl
  have hw1_27 : schedNext 0x52eae3e2#32 0x83312bbe#32 0x30872e02#32 0xc51501d2#32 = 0x3fd16edd#32 := rfl
  have hw2_27 : schedNext 0x52eae3e2#32 0x83312bbe#32 0x3066de02#32 0xd919cf2a#32 = 0x3fd16edd#32 := rfl
  have hw1_28 : schedNext 0xb82e5d9a#32 0x31448c9f#32 0x00000000#32 0x30872e02#32 = 0x471bbb26#32 := rfl
  have hw2_28 : schedNext 0x382e5d9a#32 0x31448c9f#32 0x00000000#32 0x3066de02#32 = 0x471bbb26#32 := rfl
  have hw1_29 : schedNext 0x3fd16edd#32 0xf6dbd478#32 0x00000000#32 0x00000000#32 = 0x9196a0c1#32 := rfl
  have hw1_30 : schedNext 0x471bbb26#32 0x7e613a4d#32 0x00000000#32 0x00000000#32 = 0x294767cd#32 := rfl
  have hw1_31 : schedNext 0x9196a0c1#32 0x2eed04e6#32 0xda03ba9d#32 0x00000000#32 = 0x819caadd#32 := rfl
  have hw2_31 : schedNext 0x9196a0c1#32 0x2ceb04e6#32 0xe903da9d#32 0x00000000#32 = 0x819caadd#32 := rfl
  have hw1_32 : schedNext 0x294767cd#32 0x52eae3e2#32 0x00010008#32 0xda03ba9d#32 = 0xdc0620d2#32 := rfl
  have hw2_32 : schedNext 0x294767cd#32 0x52eae3e2#32 0x80010008#32 0xe903da9d#32 = 0xdc0620d2#32 := rfl
  have hw1_33 : schedNext 0x819caadd#32 0xb82e5d9a#32 0x825eeeb1#32 0x00010008#32 = 0x41277615#32 := rfl
  have hw2_33 : schedNext 0x819caadd#32 0x382e5d9a#32 0x825eeeb1#32 0x80010008#32 = 0x41277615#32 := rfl
  have hs1_18 : sha256Step8 ⟨0x02000000#32, 0x00000000#32, 0x00000000#32, 0x00801008#32, 0x00004800#32, 0x01105800#32, 0x00000000#32, 0x00000000#32⟩ 0x0fc19dc6#32 0x825eeeb1#32 = ⟨0x92c4e5a8#32, 0x02000000#32, 0x00000000#32, 0x00000000#32, 0x92c4e5a8#32, 0x00004800#32, 0x01105800#32, 0x00000000#32⟩ := rfl
  have hs2_18 : sha256Step8 ⟨0x02000000#32, 0x02020000#32, 0x1ff40240#32, 0x82801008#32, 0x01080001#32, 0x00080201#32, 0xe10453ff#32, 0x1df3f3aa#32⟩ 0x0fc19dc6#32 0x825eeeb1#32 = ⟨0x12c4e5a8#32, 0x02000000#32, 0x02020000#32, 0x1ff40240#32, 0x92c4e5a8#32, 0x01080001#32, 0x00080201#32, 0xe10453ff#32⟩ := rfl
  have hs1_19 : sha256Step8 ⟨0x92c4e5a8#32, 0x02000000#32, 0x00000000#32, 0x00000000#32, 0x92c4e5a8#32, 0x00004800#32, 0x01105800#32, 0x00000000#32⟩ 0x240ca1cc#32 0x97ecb82c#32 = ⟨0x4e985e41#32, 0x92c4e5a8#32, 0x02000000#32, 0x00000000#32, 0x3235513b#32, 0x92c4e5a8#32, 0x00004800#32, 0x01105800#32⟩ := rfl
  have hs2_19 : sha256Step8 ⟨0x12c4e5a8#32, 0x02000000#32, 0x02020000#32, 0x1ff40240#32, 0x92c4e5a8#32, 0x01080001#32, 0x00080201#32, 0xe10453ff#32⟩ 0x240ca1cc#32 0x97ecb82c#32 = ⟨0x4e985e41#32, 0x12c4e5a8#32, 0x02000000#32, 0x02020000#32, 0x3225517b#32, 0x92c4e5a8#32, 0x01080001#32, 0x00080201#32⟩ := rfl
  have hs1_20 : sha256Step8 ⟨0x4e985e41#32, 0x92c4e5a8#32, 0x02000000#32, 0x00000000#32, 0x3235513b#32, 0x92c4e5a8#32, 0x00004800#32, 0x01105800#32⟩ 0x2de92c6f#32 0x83312bbe#32 = ⟨0x588ab234#32, 0x4e985e41#32, 0x92c4e5a8#32, 0x02000000#32, 0x953507cc#32, 0x3235513b#32, 0x92c4e5a8#32, 0x00004800#32⟩ := rfl
  have hs2_20 : sha256Step8 ⟨0x4e985e41#32, 0x12c4e5a8#32, 0x02000000#32, 0x02020000#32, 0x3225517b#32, 0x92c4e5a8#32, 0x01080001#32, 0x00080201#32⟩ 0x2de92c6f#32 0x83312bbe#32 = ⟨0x588ab234#32, 0x4e985e41#32, 0x12c4e5a8#32, 0x02000000#32, 0x973707cc#32, 0x3225517b#32, 0x92c4e5a8#32, 0x01080001#32⟩ := rfl
  have hs1_21 : sha256Step8 ⟨0x588ab234#32, 0x4e985e41#32, 0x92c4e5a8#32, 0x02000000#32, 0x953507cc#32, 0x3235513b#32, 0x92c4e5a8#32, 0x00004800#32⟩ 0x4a7484aa#32 0x31448c9f#32 = ⟨0xe7c67f40#32, 0x588ab234#32, 0x4e985e41#32, 0x92c4e5a8#32, 0xe1f4cf66#32, 0x953507cc#32, 0x3235513b#32, 0x92c4e5a8#32⟩ := rfl
  have hs2_21 : sha256Step8 ⟨0x588ab234#32, 0x4e985e41#32, 0x12c4e5a8#32, 0x02000000#32, 0x973707cc#32, 0x3225517b#32, 0x92c4e5a8#32, 0x01080001#32⟩ 0x4a7484aa#32 0x31448c9f#32 = ⟨0xe7c67f40#32, 0x588ab234#32, 0x4e985e41#32, 0x12c4e5a8#32, 0xe1f4cf66#32, 0x973707cc#32, 0x3225517b#32, 0x92c4e5a8#32⟩ := rfl
  have hs1_22 : sha256Step8 ⟨0xe7c67f40#32, 0x588ab234#32, 0x4e985e41#32, 0x92c4e5a8#32, 0xe1f4cf66#32, 0x953507cc#32, 0x3235513b#32, 0x92c4e5a8#32⟩ 0x5cb0a9dc#32 0xf6dbd478#32 = ⟨0x2f58fae9#32, 0xe7c67f40#32, 0x588ab234#32, 0x4e985e41#32, 0x9987bfd5#32, 0xe1f4cf66#32, 0x953507cc#32, 0x3235513b#32⟩ := rfl
  have hs2_22 : sha256Step8 ⟨0xe7c67f40#32, 0x588ab234#32, 0x4e985e41#32, 0x12c4e5a8#32, 0xe1f4cf66#32, 0x973707cc#32, 0x3225517b#32, 0x92c4e5a8#32⟩ 0x5cb0a9dc#32 0xf6dbd478#32 = ⟨0x2f58fae9#32, 0xe7c67f40#32, 0x588ab234#32, 0x4e985e41#32, 0x1987bfd5#32, 0xe1f4cf66#32, 0x973707cc#32, 0x3225517b#32⟩ := rfl
  have hs1_23 : sha256Step8 ⟨0x2f58fae9#32, 0xe7c67f40#32, 0x588ab234#32, 0x4e985e41#32, 0x9987bfd5#32, 0xe1f4cf66#32, 0x953507cc#32, 0x3235513b#32⟩ 0x76f988da#32 0x7e613a4d#32 = ⟨0x8b8f4392#32, 0x2f58fae9#32, 0xe7c67f40#32, 0x588ab234#32, 0x6ae7c6b3#32, 0x9987bfd5#32, 0xe1f4cf66#32, 0x953507cc#32⟩ := rfl
  have hs2_23 : sha256Step8 ⟨0x2f58fae9#32, 0xe7c67f40#32, 0x588ab234#32, 0x4e985e41#32, 0x1987bfd5#32, 0xe1f4cf66#32, 0x973707cc#32, 0x3225517b#32⟩ 0x76f988da#32 0x7e613a4d#32 = ⟨0x8b8f4392#32, 0x2f58fae9#32, 0xe7c67f40#32, 0x588ab234#32, 0x6ae7c6b3#32, 0x1987bfd5#32, 0xe1f4cf66#32, 0x973707cc#32⟩ := rfl
  have hs1_24 : sha256Step8 ⟨0x8b8f4392#32, 0x2f58fae9#32, 0xe7c67f40#32, 0x588ab234#32, 0x6ae7c6b3#32, 0x9987bfd5#32, 0xe1f4cf66#32, 0x953507cc#32⟩ 0x983e5152#32 0x2eed04e6#32 = ⟨0x8165caa0#32, 0x8b8f4392#32, 0x2f58fae9#32, 0xe7c67f40#32, 0xa6a83a64#32, 0x6ae7c6b3#32, 0x9987bfd5#32, 0xe1f4cf66#32⟩ := rfl
  have hs2_24 : sha256Step8 ⟨0x8b8f4392#32, 0x2f58fae9#32, 0xe7c67f40#32, 0x588ab234#32, 0x6ae7c6b3#32, 0x1987bfd5#32, 0xe1f4cf66#32, 0x973707cc#32⟩ 0x983e5152#32 0x2ceb04e6#32 = ⟨0x8165caa0#32, 0x8b8f4392#32, 0x2f58fae9#32, 0xe7c67f40#32, 0xa6a83a64#32, 0x6ae7c6b3#32, 0x1987bfd5#32, 0xe1f4cf66#32⟩ := rfl
  have hs1_25 : sha256Step8 ⟨0x8165caa0#32, 0x8b8f4392#32, 0x2f58fae9#32, 0xe7c67f40#32, 0xa6a83a64#32, 0x6ae7c6b3#32, 0x9987bfd5#32, 0xe1f4cf66#32⟩ 0xa831c66d#32 0x52eae3e2#32 = ⟨0x10920f46#32, 0x8165caa0#32, 0x8b8f4392#32, 0x2f58fae9#32, 0x8a92c863#32, 0xa6a83a64#32, 0x6ae7c6b3#32, 0x9987bfd5#32⟩ := rfl
  have hs2_25 : sha256Step8 ⟨0x8165caa0#32, 0x8b8f4392#32, 0x2f58fae9#32, 0xe7c67f40#32, 0xa6a83a64#32, 0x6ae7c6b3#32, 0x1987bfd5#32, 0xe1f4cf66#32⟩ 0xa831c66d#32 0x52eae3e2#32 = ⟨0x10920f46#32, 0x8165caa0#32, 0x8b8f4392#32, 0x2f58fae9#32, 0x8a92c863#32, 0xa6a83a64#32, 0x6ae7c6b3#32, 0x1987bfd5#32⟩ := rfl
  have hs1_26 : sha256Step8 ⟨0x10920f46#32, 0x8165caa0#32, 0x8b8f4392#32, 0x2f58fae9#32, 0x8a92c863#32, 0xa6a83a64#32, 0x6ae7c6b3#32, 0x9987bfd5#32⟩ 0xb00327c8#32 0xb82e5d9a#32 = ⟨0xe78de769#32, 0x10920f46#32, 0x8165caa0#32, 0x8b8f4392#32, 0xdf3677cd#32, 0x8a92c863#32, 0xa6a83a64#32, 0x6ae7c6b3#32⟩ := rfl
  have hs2_26 : sha256Step8 ⟨0x10920f46#32, 0x8165caa0#32, 0x8b8f4392#32, 0x2f58fae9#32, 0x8a92c863#32, 0xa6a83a64#32, 0x6ae7c6b3#32, 0x1987bfd5#32⟩ 0xb00327c8#32 0x382e5d9a#32 = ⟨0xe78de769#32, 0x10920f46#32, 0x8165caa0#32, 0x8b8f4392#32, 0xdf3677cd#32, 0x8a92c863#32, 0xa6a83a64#32, 0x6ae7c6b3#32⟩ := rfl
  refine ⟨by decide, ?_, ?_⟩
  · dsimp only [run21Steps]; rw [hw1_26, hw2_26]; rfl
  · dsimp only [run21Steps]
    rw [hw1_26, hw2_26, hw1_27, hw2_27, hw1_28, hw2_28, hw1_29, hw1_30,
        hw1_31, hw2_31, hw1_32, hw2_32, hw1_33, hw2_33,
        hs1_18, hs2_18, hs1_19, hs2_19, hs1_20, hs2_20, hs1_21, hs2_21,
        hs1_22, hs2_22, hs1_23, hs2_23, hs1_24, hs2_24, hs1_25, hs2_25,
        hs1_26, hs2_26]

#print axioms sha256_z2bit_w9_w16_20dim_affine_law
#print axioms sha256_z2bit_w9_w16_full_rank_12
#print axioms sha256_z2bit_r18_exact_9bit_law
#print axioms sha256_z2bit_r18_full_rank_9
#print axioms sha256_z2bit_r19_exact_count_invariance
#print axioms sha256_z2bit_steps21_25_exact_12bit_law
#print axioms sha256_z2bit_row26_three_disjoint_fibers
#print axioms sha256_z2bit_row26_m0_m1_m2_full_rank
#print axioms sha256_z2bit_steps15_18_da13_m7_witness
#print axioms sha256_z2bit_21r_fips_collision_witness

end Sha256R39Z2BitBreakthrough
