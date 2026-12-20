/-!
# Sha256ChMajBitmaskBijectionProofs

Pure-kernel Lean 4 formalization (zero imports, core library only — zero Mathlib,
zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`,
zero `Lean.ofReduceBool`, zero `bv_omega`) of the universal **4-op shift-free
bitmask equivalence, exact `PDEP`/`PEXT` scatter bijection, exact cardinality,
and zero-bias Rao-Blackwellization theorems** for:

1. **SHA-256 `Ch(e, f, g) = (e &&& f) ^^^ (~~~e &&& g)`** (`BitVec 32` & arbitrary `BitVec n`):
   - Free-`e` exact 4-op equivalence (`ok_fast22` & universal `Ch`), plus additive shift `e = w + base`.
   - Free-`f` and free-`g` exact 4-op equivalences.
   - Modular-subtraction `ΔCh = 0` coincidence, general `eR = eL + d` characterization,
     and exact lowest-set-bit `ΔCh = c` prefilter (`ch_diff_eq_const_lowbits_mask`).
2. **Polymorphic `BitVec n` `PDEP`/`PEXT` Scatter Bijection, Exact Cardinality & Rao-Blackwellization**:
   - Structural LSB-first definitions `pdep`, `pext`, `popcount` (matching x86 BMI2 `_pdep_u32`/`_pext_u32`
     bit-for-bit on `BitVec 32` and `BitVec 64`).
   - Full two-sided bijection between `Fin (2 ^ (n - popcount M))` and
     `{ w : BitVec n // ((w + base) ^^^ v) &&& M = 0#n }`.
   - Exact cardinality `2 ^ (n - popcount M)` and exact **Rao-Blackwellization soundness theorem**
     for ANY indicator `P : BitVec n → Bool` (formally proving zero bias and exact
     `2 ^ popcount M` compute/variance reduction for `P5a` & `B_pre = 2^78`).
   - Specialized `BitVec 32` `Ch` (`ch_pdep_bijection`, `ch_solution_card`, `ch_rao_blackwell_sound`)
     and `Maj` (`maj_pdep_bijection`, `maj_solution_card`, `maj_rao_blackwell_sound`) theorems.
3. **SHA-256 `Maj(a, b, c) = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)`** (`BitVec 32` & arbitrary `BitVec n`):
   - Universal free-`a` exact 4-op equivalence with `U = (bL ^^^ cL) ^^^ (bR ^^^ cR)`,
     `V = (bL &&& cL) ^^^ (bR &&& cR)`.
   - Additive shift `a = w + base`, exact cardinality, `PDEP` bijection, Rao-Blackwellization.
   - Symmetric free-`b` and free-`c` corollaries.
   - 1-line **CyberAxe `FUSE` `r = tp+5`** corollary: `maj a b cL = maj a b cR ↔ ((a ^^^ b) &&& (cL ^^^ cR)) = 0#32`.
4. **Joint `Ch + Maj` Same-Word Theorem & Exact Counterexample**:
   - Same-base (`base_e = base_a`) exact mask intersection (`m1 ||| m2`, cardinality `2^(n - popcount (m1 ||| m2))`).
   - Shifted-base (`base_e ≠ base_a`) bit-0 carry-free constraint AND formal proof that the joint
     solution set cardinality is **not** always a power of 2 (concrete witness with `3` solutions
     on `BitVec 3` and `3 * 2^29` solutions on `BitVec 32`, proving single-mask `PDEP` fails when `Δ ≠ 0`).
5. **Keccak / SHA-3 `χ` (`a ^^^ (~~~b &&& c)` on `BitVec 64`)**:
   - Exact 4-op equivalences for free `b`, free `c`, and free `a`.
   - Exact cardinality `2^(64 - popcount dc)` (free `b`) / `2^(64 - popcount db)` (free `c`),
     `PDEP`/`PEXT` bijection, and Rao-Blackwellization (instantiating the polymorphic `BitVec n` layer).
   - Note: In full FIPS-202 `χ_5`, adjacent lanes in a 5-lane row share state (`b_x = a_{x+1}`,
     `c_x = a_{x+2}`), so independent free-`b`/`c` masks apply to single-lane/decoupled constraints
     (or across non-adjacent differentials), not simultaneously across all 5 lanes of one row.

Every public theorem (`67` total: `48` headline + `19` public helper theorems) is paired 1:1 with `#print axioms` at the end of the file.

Attributions:
- **Dariia Porechna (`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)**
- **CyberAxe (`@Jbenisek`, `Jbenisek/sha256-42r-sfs-collision`)**
- **Lamb (`@lamb356`)**
- **Devon Jonte (`devonjonte/hash-collision-frontier`)**
- **`@omergoldz` (Omer Goldzweig)**
-/
namespace Sha256ChMajBitmaskBijectionProofs

-- ============================================================================
-- Section 0: Core Primitives & Generic BitVec Helpers
-- ============================================================================

/-- Bitwise choice function `Ch(e, f, g) = (e &&& f) ^^^ (~~~e &&& g)`. -/
def ch {n : Nat} (e f g : BitVec n) : BitVec n :=
  (e &&& f) ^^^ (~~~e &&& g)

/-- Bitwise majority function `Maj(a, b, c) = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)`. -/
def maj {n : Nat} (a b c : BitVec n) : BitVec n :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- Keccak `χ` lane primitive `a ^^^ (~~~b &&& c)` (used at `n = 64`). -/
def keccakChi {n : Nat} (a b c : BitVec n) : BitVec n :=
  a ^^^ (~~~b &&& c)

/-- Direct affine parametrization `(u &&& ~~~m) ||| (v &&& m)`. -/
def maskedParam {n : Nat} (m v u : BitVec n) : BitVec n :=
  (u &&& ~~~m) ||| (v &&& m)

/-- Prepend a least-significant bit `b` to `hi : BitVec n` to form `BitVec (n + 1)`. -/
def consLsb {n : Nat} (b : Bool) (hi : BitVec n) : BitVec (n + 1) :=
  BitVec.ofNat (n + 1) (hi.toNat * 2 + if b then 1 else 0)

/-- Drop the least-significant bit of `x : BitVec (n + 1)`. -/
def tailLsb {n : Nat} (x : BitVec (n + 1)) : BitVec n :=
  BitVec.ofNat n (x.toNat / 2)

/-- Drop the most-significant bit of `x : BitVec (n + 1)`. -/
def dropMsb {n : Nat} (x : BitVec (n + 1)) : BitVec n :=
  BitVec.ofNat n x.toNat

theorem toNat_consLsb {n : Nat} (b : Bool) (hi : BitVec n) :
    (consLsb b hi).toNat = hi.toNat * 2 + (if b then 1 else 0) := by
  unfold consLsb
  have hhi : hi.toNat < 2 ^ n := hi.isLt
  have hlt : hi.toNat * 2 + (if b then 1 else 0) < 2 ^ (n + 1) := by
    cases b <;> simp [Nat.pow_succ] <;> omega
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem getLsbD_consLsb_zero {n : Nat} (b : Bool) (hi : BitVec n) :
    (consLsb b hi).getLsbD 0 = b := by
  simp only [BitVec.getLsbD, toNat_consLsb, Nat.testBit_zero]
  cases b <;> simp <;> omega

theorem getLsbD_consLsb_succ {n : Nat} (b : Bool) (hi : BitVec n) (i : Nat) :
    (consLsb b hi).getLsbD (i + 1) = hi.getLsbD i := by
  simp only [BitVec.getLsbD, toNat_consLsb, Nat.testBit_succ]
  have hdiv : (hi.toNat * 2 + (if b then 1 else 0)) / 2 = hi.toNat := by
    cases b <;> simp <;> omega
  rw [hdiv]

theorem tailLsb_consLsb {n : Nat} (b : Bool) (hi : BitVec n) :
    tailLsb (consLsb b hi) = hi := by
  apply BitVec.eq_of_toNat_eq
  simp only [tailLsb, BitVec.toNat_ofNat, toNat_consLsb]
  have hdiv : (hi.toNat * 2 + (if b then 1 else 0)) / 2 = hi.toNat := by
    cases b <;> simp <;> omega
  rw [hdiv, Nat.mod_eq_of_lt hi.isLt]

theorem getLsbD_tailLsb {n : Nat} (x : BitVec (n + 1)) (i : Nat) (_hi : i < n) :
    (tailLsb x).getLsbD i = x.getLsbD (i + 1) := by
  simp only [BitVec.getLsbD, tailLsb, BitVec.toNat_ofNat, Nat.testBit_succ]
  have hlt : x.toNat / 2 < 2 ^ n := by
    have hx := x.isLt
    rw [Nat.pow_succ] at hx
    omega
  rw [Nat.mod_eq_of_lt hlt]

theorem consLsb_getLsbD_tailLsb {n : Nat} (x : BitVec (n + 1)) :
    consLsb (x.getLsbD 0) (tailLsb x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  cases i with
  | zero => exact getLsbD_consLsb_zero _ _
  | succ k =>
    rw [getLsbD_consLsb_succ]
    exact getLsbD_tailLsb x k (by omega)

theorem bv0_eq_zero (x : BitVec 0) : x = 0#0 := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  omega

private theorem bit_eq_of_bv_eq {n : Nat} {x y : BitVec n} (h : x = y) (i : Nat) :
    x.getLsbD i = y.getLsbD i :=
  congrArg (fun z => z.getLsbD i) h

private theorem getLsbD_sub_eq_zero_iff {n : Nat} (a b : BitVec n) :
    a - b = 0#n ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun z => z + b) h
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this
  · intro h; subst h; exact BitVec.sub_self a

private theorem bit_xor_eq {n : Nat} (a b : BitVec n) (i : Nat) :
    (a ^^^ b).getLsbD i = (a.getLsbD i ^^ b.getLsbD i) :=
  BitVec.getLsbD_xor

private theorem bit_and_eq {n : Nat} (a b : BitVec n) (i : Nat) :
    (a &&& b).getLsbD i = (a.getLsbD i && b.getLsbD i) :=
  BitVec.getLsbD_and

private theorem bit_or_eq {n : Nat} (a b : BitVec n) (i : Nat) :
    (a ||| b).getLsbD i = (a.getLsbD i || b.getLsbD i) :=
  BitVec.getLsbD_or

private theorem bit_not_eq {n : Nat} (a : BitVec n) {i : Nat} (hi : i < n) :
    (~~~a).getLsbD i = !a.getLsbD i := by
  simp [hi]

private theorem bit_zero_eq {n : Nat} (i : Nat) :
    (0#n).getLsbD i = false := by
  simp

private theorem bit_ch_eq {n : Nat} (e f g : BitVec n) {i : Nat} (hi : i < n) :
    (ch e f g).getLsbD i = ((e.getLsbD i && f.getLsbD i) ^^ (!e.getLsbD i && g.getLsbD i)) := by
  rw [ch, bit_xor_eq, bit_and_eq, bit_and_eq, bit_not_eq e hi]

private theorem bit_maj_eq {n : Nat} (a b c : BitVec n) (i : Nat) :
    (maj a b c).getLsbD i =
      ((a.getLsbD i && b.getLsbD i) ^^ (a.getLsbD i && c.getLsbD i) ^^ (b.getLsbD i && c.getLsbD i)) := by
  rw [maj, bit_xor_eq, bit_xor_eq, bit_and_eq, bit_and_eq, bit_and_eq]

private theorem bit_kchi_eq {n : Nat} (a b c : BitVec n) {i : Nat} (hi : i < n) :
    (keccakChi a b c).getLsbD i = (a.getLsbD i ^^ (!b.getLsbD i && c.getLsbD i)) := by
  rw [keccakChi, bit_xor_eq, bit_and_eq, bit_not_eq b hi]

private theorem tailLsb_not {n : Nat} (m : BitVec (n + 1)) :
    tailLsb (~~~m) = ~~~tailLsb m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_tailLsb _ i hi, bit_not_eq m (by omega),
      bit_not_eq (tailLsb m) hi, getLsbD_tailLsb m i hi]

-- ============================================================================
-- Section 0B: Exact Boolean Truth-Table Kernel Lemmas (Instant `decide`)
-- ============================================================================

private theorem bool_ch_free_e_iff (e fL gL fR gR : Bool) :
    ((e && fL) ^^ (!e && gL)) = ((e && fR) ^^ (!e && gR)) ↔
      ((fL ^^ fR) && (gL ^^ gR)) = false ∧
      ((e ^^ (gL ^^ gR)) && ((fL ^^ fR) || (gL ^^ gR))) = false := by
  revert e fL gL fR gR; decide

private theorem bool_ch_free_f_iff (eL eR f gL gR : Bool) :
    ((eL && f) ^^ (!eL && gL)) = ((eR && f) ^^ (!eR && gR)) ↔
      (((!eL && gL) ^^ (!eR && gR)) && !(eL ^^ eR)) = false ∧
      ((f ^^ ((!eL && gL) ^^ (!eR && gR))) && (eL ^^ eR)) = false := by
  revert eL eR f gL gR; decide

private theorem bool_ch_free_g_iff (eL eR fL fR g : Bool) :
    ((eL && fL) ^^ (!eL && g)) = ((eR && fR) ^^ (!eR && g)) ↔
      (((eL && fL) ^^ (eR && fR)) && !(eL ^^ eR)) = false ∧
      ((g ^^ ((eL && fL) ^^ (eR && fR))) && (eL ^^ eR)) = false := by
  revert eL eR fL fR g; decide

private theorem bool_ch_same_fg_iff (eL eR f g : Bool) :
    ((eL && f) ^^ (!eL && g)) = ((eR && f) ^^ (!eR && g)) ↔
      ((eL ^^ eR) && (f ^^ g)) = false := by
  revert eL eR f g; decide

private theorem bool_maj_free_a_iff (a bL cL bR cR : Bool) :
    ((a && bL) ^^ (a && cL) ^^ (bL && cL)) = ((a && bR) ^^ (a && cR) ^^ (bR && cR)) ↔
      (((bL && cL) ^^ (bR && cR)) && !((bL ^^ cL) ^^ (bR ^^ cR))) = false ∧
      ((a ^^ ((bL && cL) ^^ (bR && cR))) && ((bL ^^ cL) ^^ (bR ^^ cR))) = false := by
  revert a bL cL bR cR; decide

private theorem bool_mask_inter_iff (x v1 m1 v2 m2 : Bool) :
    (((x ^^ v1) && m1) = false ∧ ((x ^^ v2) && m2) = false) ↔
      (((v1 ^^ v2) && (m1 && m2)) = false ∧
       ((x ^^ ((v1 && m1) || (v2 && m2))) && (m1 || m2)) = false) := by
  revert x v1 m1 v2 m2; decide

private theorem bool_kchi_free_b_iff (aL b cL aR cR : Bool) :
    (aL ^^ (!b && cL)) = (aR ^^ (!b && cR)) ↔
      ((aL ^^ aR) && !(cL ^^ cR)) = false ∧
      ((b ^^ !(aL ^^ aR)) && (cL ^^ cR)) = false := by
  revert aL b cL aR cR; decide

private theorem bool_kchi_free_c_iff (aL bL c aR bR : Bool) :
    (aL ^^ (!bL && c)) = (aR ^^ (!bR && c)) ↔
      ((aL ^^ aR) && !(bL ^^ bR)) = false ∧
      ((c ^^ (aL ^^ aR)) && (bL ^^ bR)) = false := by
  revert aL bL c aR bR; decide

private theorem bool_xor_and_zero_iff (e v m : Bool) :
    ((e ^^ v) && m) = false ↔ (e && m) = (v && m) := by
  revert e v m; decide

private theorem bool_mask_sol_iff_param (e v m : Bool) :
    ((e ^^ v) && m) = false ↔ e = ((e && !m) || (v && m)) := by
  revert e v m; decide

-- ============================================================================
-- Section 1: Universal `Ch` Exact 4-Op Equivalence Theorems
-- ============================================================================

/-- **Theorem 1.1 (Universal `Ch` Free-`e` 4-Op Equivalence, arbitrary width `n`).**
    `ch e fL gL = ch e fR gR ↔ (df &&& dg = 0) ∧ (((e ^^^ dg) &&& (df ||| dg)) = 0)`
    where `df = fL ^^^ fR`, `dg = gL ^^^ gR`. -/
theorem ch_eq_iff_mask_gen {n : Nat} (e fL gL fR gR : BitVec n) :
    ch e fL gL = ch e fR gR ↔
      ((fL ^^^ fR) &&& (gL ^^^ gR) = 0#n) ∧
      (((e ^^^ (gL ^^^ gR)) &&& ((fL ^^^ fR) ||| (gL ^^^ gR))) = 0#n) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq]
      exact ((bool_ch_free_e_iff _ _ _ _ _).mp hb).1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_or_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq]
      exact ((bool_ch_free_e_iff _ _ _ _ _).mp hb).2
  · rintro ⟨hdisj, hmask⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := bit_eq_of_bv_eq hdisj i
    have h2 := bit_eq_of_bv_eq hmask i
    rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq] at h1
    rw [bit_and_eq, bit_xor_eq, bit_or_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq] at h2
    rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi]
    exact (bool_ch_free_e_iff _ _ _ _ _).mpr ⟨h1, h2⟩

/-- **Theorem 1.2 (`Ch` Free-`e` Exact 4-Op Equivalence on `BitVec 32`, `ok_fast22`).** -/
theorem ch_eq_iff_mask (e fL gL fR gR : BitVec 32) :
    ch e fL gL = ch e fR gR ↔
      ((fL ^^^ fR) &&& (gL ^^^ gR) = 0#32) ∧
      (((e ^^^ (gL ^^^ gR)) &&& ((fL ^^^ fR) ||| (gL ^^^ gR))) = 0#32) :=
  ch_eq_iff_mask_gen e fL gL fR gR

/-- **Theorem 1.3 (Additive-Shift Corollary: `e = w + base`, e.g. `w21 + e21_base`).** -/
theorem ch_add_eq_iff_mask (w base fL gL fR gR : BitVec 32) :
    ch (w + base) fL gL = ch (w + base) fR gR ↔
      ((fL ^^^ fR) &&& (gL ^^^ gR) = 0#32) ∧
      ((((w + base) ^^^ (gL ^^^ gR)) &&& ((fL ^^^ fR) ||| (gL ^^^ gR))) = 0#32) :=
  ch_eq_iff_mask (w + base) fL gL fR gR

/-- Equivalence between mask form `((e ^^^ v) &&& m) = 0` and `(e &&& m) = (v &&& m)`. -/
theorem xor_and_eq_zero_iff_and_eq {n : Nat} (e v m : BitVec n) :
    ((e ^^^ v) &&& m = 0#n) ↔ (e &&& m = v &&& m) := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hb := bit_eq_of_bv_eq h i
    rw [bit_and_eq, bit_xor_eq, bit_zero_eq] at hb
    rw [bit_and_eq, bit_and_eq]
    exact (bool_xor_and_zero_iff _ _ _).mp hb
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hb := bit_eq_of_bv_eq h i
    rw [bit_and_eq, bit_and_eq] at hb
    rw [bit_and_eq, bit_xor_eq, bit_zero_eq]
    exact (bool_xor_and_zero_iff _ _ _).mpr hb

/-- **Theorem 1.4 (`Ch` Free-`f` Exact 4-Op Equivalence on `BitVec 32`).** -/
theorem ch_free_f_eq_iff_mask (eL eR f gL gR : BitVec 32) :
    ch eL f gL = ch eR f gR ↔
      ((((~~~eL &&& gL) ^^^ (~~~eR &&& gR)) &&& ~~~(eL ^^^ eR)) = 0#32) ∧
      (((f ^^^ ((~~~eL &&& gL) ^^^ (~~~eR &&& gR))) &&& (eL ^^^ eR)) = 0#32) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
          bit_not_eq eL hi, bit_not_eq eR hi, bit_not_eq _ hi, bit_xor_eq, bit_zero_eq]
      exact ((bool_ch_free_f_iff _ _ _ _ _).mp hb).1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
          bit_not_eq eL hi, bit_not_eq eR hi, bit_xor_eq, bit_zero_eq]
      exact ((bool_ch_free_f_iff _ _ _ _ _).mp hb).2
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb1 := bit_eq_of_bv_eq h1 i
    have hb2 := bit_eq_of_bv_eq h2 i
    rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
        bit_not_eq eL hi, bit_not_eq eR hi, bit_not_eq _ hi, bit_xor_eq, bit_zero_eq] at hb1
    rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
        bit_not_eq eL hi, bit_not_eq eR hi, bit_xor_eq, bit_zero_eq] at hb2
    rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi]
    exact (bool_ch_free_f_iff _ _ _ _ _).mpr ⟨hb1, hb2⟩

/-- Symmetry identity `ch e f g = ch (~~~e) g f`. -/
theorem ch_flip_swap {n : Nat} (e f g : BitVec n) :
    ch e f g = ch (~~~e) g f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi, bit_not_eq e hi]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

/-- **Theorem 1.5 (`Ch` Free-`g` Exact 4-Op Equivalence on `BitVec 32`).** -/
theorem ch_free_g_eq_iff_mask (eL eR fL fR g : BitVec 32) :
    ch eL fL g = ch eR fR g ↔
      ((((eL &&& fL) ^^^ (eR &&& fR)) &&& ~~~(eL ^^^ eR)) = 0#32) ∧
      (((g ^^^ ((eL &&& fL) ^^^ (eR &&& fR))) &&& (eL ^^^ eR)) = 0#32) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
          bit_not_eq _ hi, bit_xor_eq, bit_zero_eq]
      exact ((bool_ch_free_g_iff _ _ _ _ _).mp hb).1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
          bit_xor_eq, bit_zero_eq]
      exact ((bool_ch_free_g_iff _ _ _ _ _).mp hb).2
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb1 := bit_eq_of_bv_eq h1 i
    have hb2 := bit_eq_of_bv_eq h2 i
    rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
        bit_not_eq _ hi, bit_xor_eq, bit_zero_eq] at hb1
    rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
        bit_xor_eq, bit_zero_eq] at hb2
    rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi]
    exact (bool_ch_free_g_iff _ _ _ _ _).mpr ⟨hb1, hb2⟩

/-- **Theorem 1.6 (Modular-Subtraction `ΔCh = 0` Coincidence).** -/
theorem ch_sub_eq_zero_iff (e fL gL fR gR : BitVec 32) :
    ch e fL gL - ch e fR gR = 0#32 ↔
      ((fL ^^^ fR) &&& (gL ^^^ gR) = 0#32) ∧
      (((e ^^^ (gL ^^^ gR)) &&& ((fL ^^^ fR) ||| (gL ^^^ gR))) = 0#32) := by
  rw [getLsbD_sub_eq_zero_iff]
  exact ch_eq_iff_mask e fL gL fR gR

/-- **Theorem 1.7 (`Ch` Under `eR = eL + d`, Equal `f, g` — e.g. `FUSE` `r = K-3`).** -/
theorem ch_shift_same_fg_eq_iff (eL d f g : BitVec 32) :
    ch eL f g = ch (eL + d) f g ↔
      ((eL ^^^ (eL + d)) &&& (f ^^^ g)) = 0#32 := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := bit_eq_of_bv_eq h i
    rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi] at hb
    rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq]
    exact (bool_ch_same_fg_iff _ _ _ _).mp hb
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := bit_eq_of_bv_eq h i
    rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq] at hb
    rw [bit_ch_eq _ _ _ hi, bit_ch_eq _ _ _ hi]
    exact (bool_ch_same_fg_iff _ _ _ _).mpr hb

/-- **Theorem 1.8 (Exact Failure Dichotomy for `eR = eL + d`).** -/
theorem ch_shift_same_fg_ne_iff (eL d f g : BitVec 32) :
    ch eL f g ≠ ch (eL + d) f g ↔
      ((eL ^^^ (eL + d)) &&& (f ^^^ g)) ≠ 0#32 := by
  have h := ch_shift_same_fg_eq_iff eL d f g
  exact ⟨fun hne hz => hne (h.mpr hz), fun hne heq => hne (h.mp heq)⟩

/-- **Theorem 1.9 (`ΔCh = c` Carry-Free Low-Bit Prefilter for Arbitrary `c`).** -/
theorem ch_diff_eq_const_lowbits_mask (e fL gL fR gR c : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (heq : ch e fL gL - ch e fR gR = c)
    (hcz : ∀ i, i < k → c.getLsbD i = false) :
    ∀ i, i < k →
      (((fL ^^^ fR) &&& (gL ^^^ gR)).getLsbD i = false) ∧
      ((((e ^^^ (gL ^^^ gR)) &&& ((fL ^^^ fR) ||| (gL ^^^ gR))).getLsbD i) = false) := by
  have hmod : (ch e fL gL).toNat % 2 ^ k = (ch e fR gR).toNat % 2 ^ k := by
    have hadd : ch e fL gL = ch e fR gR + c := by
      have := congrArg (fun z => z + ch e fR gR) heq
      simp only [BitVec.sub_add_cancel] at this
      rwa [BitVec.add_comm] at this
    have hc_mod : c.toNat % 2 ^ k = 0 := by
      have hbv : BitVec.ofNat k c.toNat = 0#k := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have htb : (BitVec.ofNat k c.toNat).getLsbD i = c.getLsbD i := by
          simp [BitVec.getLsbD, Nat.testBit_mod_two_pow, hi]
        rw [htb, bit_zero_eq]
        exact hcz i hi
      have := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat] using this
    have hpow : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
    have ht : (ch e fL gL).toNat = ((ch e fR gR).toNat + c.toNat) % 2 ^ 32 := by
      rw [hadd]; simp [BitVec.toNat_add]
    rw [ht, Nat.mod_mod_of_dvd _ hpow, Nat.add_mod, hc_mod, Nat.add_zero, Nat.mod_mod]
  intro i hi
  have hi32 : i < 32 := by omega
  have hb : (ch e fL gL).getLsbD i = (ch e fR gR).getLsbD i := by
    have hbv : BitVec.ofNat k (ch e fL gL).toNat = BitVec.ofNat k (ch e fR gR).toNat := by
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.toNat_ofNat] using hmod
    have h1 := bit_eq_of_bv_eq hbv i
    have htL : (BitVec.ofNat k (ch e fL gL).toNat).getLsbD i = (ch e fL gL).getLsbD i := by
      simp [BitVec.getLsbD, Nat.testBit_mod_two_pow, hi]
    have htR : (BitVec.ofNat k (ch e fR gR).toNat).getLsbD i = (ch e fR gR).getLsbD i := by
      simp [BitVec.getLsbD, Nat.testBit_mod_two_pow, hi]
    rw [htL, htR] at h1
    exact h1
  rw [bit_ch_eq _ _ _ hi32, bit_ch_eq _ _ _ hi32] at hb
  rw [bit_and_eq, bit_xor_eq, bit_xor_eq,
      bit_and_eq, bit_xor_eq, bit_or_eq, bit_xor_eq, bit_xor_eq]
  exact (bool_ch_free_e_iff _ _ _ _ _).mp hb

private theorem testBit_zero_eq_mod_two (n : Nat) :
    n.testBit 0 = decide (n % 2 = 1) := by
  rw [Nat.testBit_zero]

/-- **Theorem 1.10 (`ΔCh = c` Bit-0 Exact Carry-Free Prefilter).** -/
theorem ch_sub_getLsbD_zero (e fL gL fR gR : BitVec 32) :
    (ch e fL gL - ch e fR gR).getLsbD 0 =
      ((ch e fL gL).getLsbD 0 ^^ (ch e fR gR).getLsbD 0) := by
  simp only [BitVec.getLsbD, BitVec.toNat_sub, testBit_zero_eq_mod_two]
  have hB := (ch e fR gR).isLt
  have hmod : ((2 ^ 32 - (ch e fR gR).toNat + (ch e fL gL).toNat) % 2 ^ 32) % 2 =
              ((ch e fL gL).toNat % 2 + (ch e fR gR).toNat % 2) % 2 := by
    have hpow : 2 ∣ 2 ^ 32 := by decide
    rw [Nat.mod_mod_of_dvd _ hpow]
    omega
  rw [hmod]
  have ha := Nat.mod_two_eq_zero_or_one (ch e fL gL).toNat
  have hb := Nat.mod_two_eq_zero_or_one (ch e fR gR).toNat
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide

-- ============================================================================
-- Section 2: Exact Polymorphic `BitVec n` `PDEP` / `PEXT` Scatter Bijection
-- ============================================================================

/-- Exact population count of `m : BitVec n` by structural LSB recursion. -/
def popcount : {n : Nat} → BitVec n → Nat
  | 0, _ => 0
  | _ + 1, m => (if m.getLsbD 0 then 1 else 0) + popcount (tailLsb m)

/-- Exact `popcount (~~~m) + popcount m = n` identity for all `n : Nat`. -/
theorem popcount_not_add : ∀ {n : Nat} (m : BitVec n),
    popcount (~~~m) + popcount m = n
  | 0, _ => rfl
  | n + 1, m => by
    simp only [popcount, bit_not_eq m (by omega : 0 < n + 1), tailLsb_not]
    have ih := popcount_not_add (tailLsb m)
    cases m.getLsbD 0 <;> simp <;> omega

theorem popcount_not {n : Nat} (m : BitVec n) :
    popcount (~~~m) = n - popcount m := by
  have h := popcount_not_add m
  omega

/-- Exact bit-scatter (`PDEP`, matching Intel BMI2 `_pdep_u32` / `_pdep_u64`). -/
def pdep : {n : Nat} → (src mask : BitVec n) → BitVec n
  | 0, _, _ => 0#0
  | _ + 1, src, mask =>
    if mask.getLsbD 0 then
      consLsb (src.getLsbD 0) (pdep (tailLsb src) (tailLsb mask))
    else
      consLsb false (pdep (dropMsb src) (tailLsb mask))

/-- Exact bit-extract (`PEXT`, matching Intel BMI2 `_pext_u32` / `_pext_u64`). -/
def pext : {n : Nat} → (x mask : BitVec n) → BitVec n
  | 0, _, _ => 0#0
  | _ + 1, x, mask =>
    if mask.getLsbD 0 then
      consLsb (x.getLsbD 0) (pext (tailLsb x) (tailLsb mask))
    else
      BitVec.ofNat _ (pext (tailLsb x) (tailLsb mask)).toNat

/-- **Lemma 2.1 (`pdep` clears all bits outside `mask`).** -/
theorem pdep_and_not_mask : ∀ {n : Nat} (src mask : BitVec n),
    pdep src mask &&& ~~~mask = 0#n
  | 0, _, _ => bv0_eq_zero _
  | n + 1, src, mask => by
    simp only [pdep]
    cases hm : mask.getLsbD 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [bit_and_eq, bit_not_eq mask hi, bit_zero_eq]
      cases i with
      | zero => rw [getLsbD_consLsb_zero]; rfl
      | succ k =>
        have hk : k < n := by omega
        rw [getLsbD_consLsb_succ]
        have ih := bit_eq_of_bv_eq (pdep_and_not_mask (dropMsb src) (tailLsb mask)) k
        rw [bit_and_eq, bit_not_eq (tailLsb mask) hk, getLsbD_tailLsb mask k hk, bit_zero_eq] at ih
        exact ih
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [bit_and_eq, bit_not_eq mask hi, bit_zero_eq]
      cases i with
      | zero => rw [getLsbD_consLsb_zero, hm]; simp
      | succ k =>
        have hk : k < n := by omega
        rw [getLsbD_consLsb_succ]
        have ih := bit_eq_of_bv_eq (pdep_and_not_mask (tailLsb src) (tailLsb mask)) k
        rw [bit_and_eq, bit_not_eq (tailLsb mask) hk, getLsbD_tailLsb mask k hk, bit_zero_eq] at ih
        exact ih

/-- **Lemma 2.2 (`pext` is strictly bounded by `2 ^ popcount mask`).** -/
theorem pext_lt_pow_popcount : ∀ {n : Nat} (x mask : BitVec n),
    (pext x mask).toNat < 2 ^ popcount mask
  | 0, _, _ => by simp [pext, popcount]
  | n + 1, x, mask => by
    simp only [pext, popcount]
    cases hm : mask.getLsbD 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have ih := pext_lt_pow_popcount (tailLsb x) (tailLsb mask)
      have hlt_n : (pext (tailLsb x) (tailLsb mask)).toNat < 2 ^ (n + 1) := by
        have := (pext (tailLsb x) (tailLsb mask)).isLt
        rw [Nat.pow_succ]; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_n, Nat.zero_add]
      exact ih
    · have ih := pext_lt_pow_popcount (tailLsb x) (tailLsb mask)
      rw [toNat_consLsb, Nat.pow_add, Nat.pow_one]
      cases x.getLsbD 0 <;> simp <;> omega

private theorem dropMsb_ofNat_toNat {n : Nat} (y : BitVec n) :
    dropMsb (BitVec.ofNat (n + 1) y.toNat) = y := by
  apply BitVec.eq_of_toNat_eq
  have hy1 : y.toNat < 2 ^ (n + 1) := by have := y.isLt; rw [Nat.pow_succ]; omega
  simp [dropMsb, Nat.mod_eq_of_lt hy1]

/-- **Theorem 2.3 (`pext (pdep src mask) mask = src` for all `src < 2 ^ popcount mask`).** -/
theorem pext_pdep_eq : ∀ {n : Nat} (src mask : BitVec n),
    src.toNat < 2 ^ popcount mask →
    pext (pdep src mask) mask = src
  | 0, src, _, _ => by rw [bv0_eq_zero src]; rfl
  | n + 1, src, mask, hlt => by
    simp only [pdep, pext, popcount] at hlt ⊢
    cases hm : mask.getLsbD 0
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlt ⊢
      rw [tailLsb_consLsb]
      have hdrop_eq : (dropMsb src).toNat = src.toNat := by
        simp only [dropMsb, BitVec.toNat_ofNat]
        have hpop : popcount (tailLsb mask) ≤ n := by
          have := popcount_not_add (tailLsb mask); omega
        have h2 : 2 ^ popcount (tailLsb mask) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hpop
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt h2)
      have ih := pext_pdep_eq (dropMsb src) (tailLsb mask) (by rwa [hdrop_eq])
      rw [ih]
      apply BitVec.eq_of_toNat_eq
      have hlt_n1 : (dropMsb src).toNat < 2 ^ (n + 1) := by
        have := (dropMsb src).isLt; rw [Nat.pow_succ]; omega
      simp [hdrop_eq]
    · simp only [hm, ↓reduceIte] at hlt ⊢
      rw [getLsbD_consLsb_zero, tailLsb_consLsb]
      have ht_lt : (tailLsb src).toNat < 2 ^ popcount (tailLsb mask) := by
        simp only [tailLsb, BitVec.toNat_ofNat]
        have hdiv : src.toNat / 2 < 2 ^ popcount (tailLsb mask) := by
          rw [Nat.pow_add, Nat.pow_one] at hlt
          omega
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hdiv
      have ih := pext_pdep_eq (tailLsb src) (tailLsb mask) ht_lt
      rw [ih]
      exact consLsb_getLsbD_tailLsb src

/-- **Theorem 2.4 (`pdep (pext x mask) mask = x &&& mask` for ALL `x, mask : BitVec n`).** -/
theorem pdep_pext_eq : ∀ {n : Nat} (x mask : BitVec n),
    pdep (pext x mask) mask = x &&& mask
  | 0, x, mask => by rw [bv0_eq_zero x, bv0_eq_zero mask]; rfl
  | n + 1, x, mask => by
    simp only [pdep, pext]
    cases hm : mask.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [dropMsb_ofNat_toNat]
      rw [pdep_pext_eq (tailLsb x) (tailLsb mask)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero => rw [getLsbD_consLsb_zero, bit_and_eq, hm]; simp
      | succ k =>
        have hk : k < n := by omega
        rw [getLsbD_consLsb_succ, bit_and_eq, bit_and_eq,
            getLsbD_tailLsb x k hk, getLsbD_tailLsb mask k hk]
    · simp only [↓reduceIte]
      rw [getLsbD_consLsb_zero, tailLsb_consLsb]
      rw [pdep_pext_eq (tailLsb x) (tailLsb mask)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero => rw [getLsbD_consLsb_zero, bit_and_eq, hm]; simp
      | succ k =>
        have hk : k < n := by omega
        rw [getLsbD_consLsb_succ, bit_and_eq, bit_and_eq,
            getLsbD_tailLsb x k hk, getLsbD_tailLsb mask k hk]

/-- **Theorem 2.5 (Exact Parametrization of `((e ^^^ v) &&& m) = 0#n`).** -/
theorem mask_sol_iff_maskedParam {n : Nat} (e v m : BitVec n) :
    ((e ^^^ v) &&& m = 0#n) ↔ e = maskedParam m v e := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := bit_eq_of_bv_eq h i
    rw [bit_and_eq, bit_xor_eq, bit_zero_eq] at hb
    rw [maskedParam, bit_or_eq, bit_and_eq, bit_and_eq, bit_not_eq m hi]
    exact (bool_mask_sol_iff_param _ _ _).mp hb
  · intro he
    rw [he]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [maskedParam, bit_and_eq, bit_xor_eq, bit_or_eq, bit_and_eq, bit_and_eq,
        bit_not_eq m hi, bit_zero_eq]
    cases e.getLsbD i <;> cases v.getLsbD i <;> cases m.getLsbD i <;> rfl

/-- Converse: for ALL `u : BitVec n`, `maskedParam m v u` satisfies the mask. -/
theorem maskedParam_solves {n : Nat} (m v u : BitVec n) :
    ((maskedParam m v u ^^^ v) &&& m) = 0#n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [maskedParam, bit_and_eq, bit_xor_eq, bit_or_eq, bit_and_eq, bit_and_eq,
      bit_not_eq m hi, bit_zero_eq]
  cases u.getLsbD i <;> cases v.getLsbD i <;> cases m.getLsbD i <;> rfl

/-- `PDEP`-based shifted mask parametrization `(pdep u (~~~m) ||| (v &&& m)) - base`. -/
def maskPdepParam {n : Nat} (base m v u : BitVec n) : BitVec n :=
  (pdep u (~~~m) ||| (v &&& m)) - base

/-- Inverse extraction `pext (w + base) (~~~m)`. -/
def maskPextParam {n : Nat} (base m w : BitVec n) : BitVec n :=
  pext (w + base) (~~~m)

/-- **Theorem 2.6 (`maskPdepParam` solves the shifted mask equation for ALL `u`).** -/
theorem maskPdepParam_solves {n : Nat} (base m v u : BitVec n) :
    (((maskPdepParam base m v u + base) ^^^ v) &&& m) = 0#n := by
  simp only [maskPdepParam, BitVec.sub_add_cancel]
  have hp0 := pdep_and_not_mask u (~~~m)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hp := bit_eq_of_bv_eq hp0 i
  rw [bit_and_eq, bit_not_eq (~~~m) hi, bit_not_eq m hi, Bool.not_not, bit_zero_eq] at hp
  rw [bit_and_eq, bit_xor_eq, bit_or_eq, bit_and_eq, bit_zero_eq]
  cases h1 : (pdep u (~~~m)).getLsbD i <;> cases h2 : v.getLsbD i <;> cases h3 : m.getLsbD i <;>
    simp_all

private theorem pext_or_disjoint : ∀ {k : Nat} (a b c : BitVec k),
    b &&& c = 0#k → pext (a ||| b) c = pext a c
  | 0, _, _, _, _ => bv0_eq_zero _
  | k + 1, a, b, c, hbc => by
    have htb : tailLsb b &&& tailLsb c = 0#k := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq hbc (i + 1)
      rw [bit_and_eq, bit_zero_eq] at hb
      rw [bit_and_eq, getLsbD_tailLsb b i hi, getLsbD_tailLsb c i hi, bit_zero_eq]
      exact hb
    have hta : tailLsb (a ||| b) = tailLsb a ||| tailLsb b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_tailLsb _ i hi, bit_or_eq, bit_or_eq,
          getLsbD_tailLsb a i hi, getLsbD_tailLsb b i hi]
    simp only [pext]
    cases hc : c.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hta, pext_or_disjoint (tailLsb a) (tailLsb b) (tailLsb c) htb]
    · simp only [↓reduceIte]
      have hb0 : b.getLsbD 0 = false := by
        have := bit_eq_of_bv_eq hbc 0
        rw [bit_and_eq, hc, bit_zero_eq, Bool.and_true] at this
        exact this
      rw [bit_or_eq, hb0, Bool.or_false, hta, pext_or_disjoint (tailLsb a) (tailLsb b) (tailLsb c) htb]

/-- **Theorem 2.7 (Strict `PDEP`/`PEXT` Bijection for Shifted Affine Mask Sets, arbitrary `n`).** -/
theorem mask_pdep_bijection_gen {n : Nat} (base m v : BitVec n) :
    (∀ u : BitVec n, (((maskPdepParam base m v u + base) ^^^ v) &&& m) = 0#n) ∧
    (∀ w : BitVec n, (maskPextParam base m w).toNat < 2 ^ (n - popcount m)) ∧
    (∀ u : BitVec n, u.toNat < 2 ^ (n - popcount m) →
      maskPextParam base m (maskPdepParam base m v u) = u) ∧
    (∀ w : BitVec n, (((w + base) ^^^ v) &&& m) = 0#n →
      maskPdepParam base m v (maskPextParam base m w) = w) := by
  refine ⟨fun u => maskPdepParam_solves base m v u, ?_, ?_, ?_⟩
  · intro w
    rw [← popcount_not m]
    exact pext_lt_pow_popcount (w + base) (~~~m)
  · intro u hu
    simp only [maskPextParam, maskPdepParam, BitVec.sub_add_cancel]
    have hdisj : (v &&& m) &&& ~~~m = 0#n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [bit_and_eq, bit_and_eq, bit_not_eq m hi, bit_zero_eq]
      cases v.getLsbD i <;> cases m.getLsbD i <;> rfl
    rw [pext_or_disjoint _ _ _ hdisj]
    exact pext_pdep_eq u (~~~m) (by rwa [popcount_not])
  · intro w hw
    simp only [maskPdepParam, maskPextParam, pdep_pext_eq]
    have heq : ((w + base) &&& ~~~m) ||| (v &&& m) = w + base :=
      ((mask_sol_iff_maskedParam (w + base) v m).mp hw).symm
    rw [heq, BitVec.add_sub_cancel]

-- ============================================================================
-- Section 2B: Exact Sum, Cardinality & Rao-Blackwellization Over All 2^n Inputs
-- ============================================================================

/-- Exact sum of `f : BitVec n → Nat` across all `2^n` elements of `BitVec n`. -/
def sumBV : (n : Nat) → (BitVec n → Nat) → Nat
  | 0, f => f 0#0
  | n + 1, f => sumBV n (fun hi => f (consLsb false hi)) + sumBV n (fun hi => f (consLsb true hi))

/-- Exact sum of `f : Fin k → Nat` across `0 .. k - 1`. -/
def sumFin : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩

theorem sumBV_congr : ∀ {n : Nat} {f g : BitVec n → Nat},
    (∀ x, f x = g x) → sumBV n f = sumBV n g
  | 0, _, _, h => h 0#0
  | _ + 1, _, _, h => by
    simp only [sumBV]
    rw [sumBV_congr (fun hi => h (consLsb false hi)),
        sumBV_congr (fun hi => h (consLsb true hi))]

theorem sumBV_add : ∀ {n : Nat} (f g : BitVec n → Nat),
    sumBV n (fun x => f x + g x) = sumBV n f + sumBV n g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumBV]
    rw [sumBV_add (fun hi => f (consLsb false hi)),
        sumBV_add (fun hi => f (consLsb true hi))]
    omega

theorem sumBV_one : ∀ (n : Nat), sumBV n (fun _ => 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp only [sumBV, sumBV_one n, Nat.pow_succ]; omega

theorem sumBV_zero : ∀ (n : Nat), sumBV n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp only [sumBV, sumBV_zero n]

private theorem consLsb_false_add_one {n : Nat} (hi : BitVec n) :
    consLsb false hi + 1#(n + 1) = consLsb true hi := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 1 % 2 ^ (n + 1) = 1 := Nat.mod_eq_of_lt (by have := hi.isLt; rw [Nat.pow_succ]; omega)
  have hlt : hi.toNat * 2 + 1 < 2 ^ (n + 1) := by have := hi.isLt; rw [Nat.pow_succ]; omega
  simp only [BitVec.toNat_add, toNat_consLsb, BitVec.toNat_ofNat, Bool.false_eq_true, ↓reduceIte,
             Nat.add_zero, h1, Nat.mod_eq_of_lt hlt]

private theorem consLsb_true_add_one {n : Nat} (hi : BitVec n) :
    consLsb true hi + 1#(n + 1) = consLsb false (hi + 1#n) := by
  apply BitVec.eq_of_toNat_eq
  have hhi : hi.toNat < 2 ^ n := hi.isLt
  by_cases hn : n = 0
  · subst hn
    have hhi0 : hi.toNat = 0 := by omega
    simp [hhi0, toNat_consLsb, BitVec.toNat_add, BitVec.toNat_ofNat]
  · have h2n : 2 ^ n ≥ 2 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ n by omega)
      simpa using this
    have h1 : 1 % 2 ^ (n + 1) = 1 := Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)
    have h1n : 1 % 2 ^ n = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [BitVec.toNat_add, toNat_consLsb, BitVec.toNat_ofNat, ↓reduceIte,
               Bool.false_eq_true, Nat.add_zero, h1, h1n]
    by_cases hlast : hi.toNat + 1 = 2 ^ n
    · have hm1 : (hi.toNat + 1) % 2 ^ n = 0 := by rw [hlast]; simp
      have hm2 : (hi.toNat * 2 + 1 + 1) % 2 ^ (n + 1) = 0 := by
        have : hi.toNat * 2 + 1 + 1 = 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        rw [this]; simp
      rw [hm1, hm2]
    · have hm1 : (hi.toNat + 1) % 2 ^ n = hi.toNat + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (hi.toNat * 2 + 1 + 1) % 2 ^ (n + 1) = (hi.toNat + 1) * 2 := by
        have : hi.toNat * 2 + 1 + 1 = (hi.toNat + 1) * 2 := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)
      rw [hm1, hm2]

theorem sumBV_add_one : ∀ {n : Nat} (f : BitVec n → Nat),
    sumBV n (fun w => f (w + 1#n)) = sumBV n f
  | 0, f => by simp [sumBV]
  | _ + 1, f => by
    simp only [sumBV]
    have hL : sumBV _ (fun hi => f (consLsb false hi + 1#(_ + 1))) =
              sumBV _ (fun hi => f (consLsb true hi)) :=
      sumBV_congr (fun hi => by rw [consLsb_false_add_one])
    have hR : sumBV _ (fun hi => f (consLsb true hi + 1#(_ + 1))) =
              sumBV _ (fun hi => f (consLsb false hi)) := by
      calc sumBV _ (fun hi => f (consLsb true hi + 1#(_ + 1)))
          = sumBV _ (fun hi => f (consLsb false (hi + 1#_))) :=
            sumBV_congr (fun hi => by rw [consLsb_true_add_one])
        _ = sumBV _ (fun hi => f (consLsb false hi)) :=
            sumBV_add_one (fun hi => f (consLsb false hi))
    rw [hL, hR, Nat.add_comm]

theorem sumBV_add_ofNat {n : Nat} (f : BitVec n → Nat) : ∀ k : Nat,
    sumBV n (fun w => f (w + BitVec.ofNat n k)) = sumBV n f
  | 0 => sumBV_congr (fun w => by simp)
  | k + 1 => by
    calc sumBV n (fun w => f (w + BitVec.ofNat n (k + 1)))
        = sumBV n (fun w => f ((w + 1#n) + BitVec.ofNat n k)) :=
          sumBV_congr (fun w => by
            congr 1
            rw [BitVec.add_assoc, BitVec.add_comm 1#n]
            congr 1
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod])
      _ = sumBV n (fun w => f (w + BitVec.ofNat n k)) :=
          sumBV_add_one (fun w => f (w + BitVec.ofNat n k))
      _ = sumBV n f := sumBV_add_ofNat f k

/-- **Lemma 2.8 (Shift Invariance: `sumBV n (fun w => f (w + base)) = sumBV n f`).** -/
theorem sumBV_add_const {n : Nat} (base : BitVec n) (f : BitVec n → Nat) :
    sumBV n (fun w => f (w + base)) = sumBV n f := by
  have hb : base = BitVec.ofNat n base.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [hb]
  exact sumBV_add_ofNat f base.toNat

/-- Sum over the exact free-bit range `0 .. 2 ^ (n - popcount m) - 1`, matching
    `PDEP` enumeration `u ↦ pdep u (~~~m) ||| (v &&& m)` identically. -/
def sumFree : (n : Nat) → (m : BitVec n) → (BitVec n → Nat) → Nat
  | 0, _, f => f 0#0
  | n + 1, m, f =>
    if m.getLsbD 0 then
      sumFree n (tailLsb m) (fun hi => f (consLsb false hi))
    else
      sumFree n (tailLsb m) (fun hi => f (consLsb false hi)) +
      sumFree n (tailLsb m) (fun hi => f (consLsb true hi))

theorem sumFree_congr : ∀ {n : Nat} {m : BitVec n} {f g : BitVec n → Nat},
    (∀ x, f x = g x) → sumFree n m f = sumFree n m g
  | 0, _, _, _, h => h 0#0
  | _ + 1, m, _, _, h => by
    simp only [sumFree]
    cases m.getLsbD 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [sumFree_congr (fun hi => h (consLsb false hi)),
          sumFree_congr (fun hi => h (consLsb true hi))]
    · exact sumFree_congr (fun hi => h (consLsb false hi))

theorem sumFree_one : ∀ {n : Nat} (m : BitVec n),
    sumFree n m (fun _ => 1) = 2 ^ (n - popcount m)
  | 0, _ => rfl
  | n + 1, m => by
    simp only [sumFree, popcount]
    have hpop : popcount (tailLsb m) ≤ n := by
      have := popcount_not_add (tailLsb m); omega
    cases m.getLsbD 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [sumFree_one (tailLsb m)]
      have hsub : n + 1 - (0 + popcount (tailLsb m)) = (n - popcount (tailLsb m)) + 1 := by omega
      rw [hsub, Nat.pow_succ]; omega
    · rw [sumFree_one (tailLsb m)]
      have hsub : n + 1 - (1 + popcount (tailLsb m)) = n - popcount (tailLsb m) := by omega
      rw [hsub]

private theorem sumFin_split_even_odd (k : Nat) (g : Nat → Nat) :
    sumFin (2 * k) (fun i => g i.val) =
      sumFin k (fun j => g (2 * j.val)) + sumFin k (fun j => g (2 * j.val + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : sumFin (2 * (k + 1)) (fun i => g i.val) =
                 sumFin (2 * k) (fun i => g i.val) + g (2 * k) + g (2 * k + 1) := by
      have : ∀ m : Nat, sumFin (m + 2) (fun i => g i.val) =
                        sumFin m (fun i => g i.val) + g m + g (m + 1) := fun m => by
        simp [sumFin, Nat.add_assoc]
      have heq : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [heq]; exact this (2 * k)
    rw [hstep, ih]
    simp only [sumFin]
    omega

theorem sumFin_congr {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i = g i) :
    sumFin k f = sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, by omega⟩), h ⟨k, by omega⟩]

private theorem pdep_ofNat_even_odd {n : Nat} (m : BitVec (n + 1)) (hm : m.getLsbD 0 = false)
    (b : Bool) (j : Nat) (hj : j < 2 ^ n) :
    pdep (BitVec.ofNat (n + 1) (2 * j + if b then 1 else 0)) (~~~m) =
      consLsb b (pdep (BitVec.ofNat n j) (~~~tailLsb m)) := by
  have hnot0 : (~~~m).getLsbD 0 = true := by rw [bit_not_eq m (by omega), hm]; rfl
  have hlt : 2 * j + (if b then 1 else 0) < 2 ^ (n + 1) := by
    cases b <;> simp [Nat.pow_succ] <;> omega
  have hbit0 : (BitVec.ofNat (n + 1) (2 * j + if b then 1 else 0)).getLsbD 0 = b := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, testBit_zero_eq_mod_two]
    cases b <;> simp <;> omega
  have htail : tailLsb (BitVec.ofNat (n + 1) (2 * j + if b then 1 else 0)) = BitVec.ofNat n j := by
    apply BitVec.eq_of_toNat_eq
    simp only [tailLsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hdiv : (2 * j + if b then 1 else 0) / 2 = j := by cases b <;> simp <;> omega
    rw [hdiv, Nat.mod_eq_of_lt hj]
  simp only [pdep, hnot0, ↓reduceIte, hbit0, htail, tailLsb_not]

private theorem pdep_ofNat_skip {n : Nat} (m : BitVec (n + 1)) (hm : m.getLsbD 0 = true)
    (j : Nat) (hj : j < 2 ^ n) :
    pdep (BitVec.ofNat (n + 1) j) (~~~m) =
      consLsb false (pdep (BitVec.ofNat n j) (~~~tailLsb m)) := by
  have hnot0 : (~~~m).getLsbD 0 = false := by rw [bit_not_eq m (by omega), hm]; rfl
  have hlt : j < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
  have hdrop : dropMsb (BitVec.ofNat (n + 1) j) = BitVec.ofNat n j := by
    apply BitVec.eq_of_toNat_eq
    simp [dropMsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hj]
  simp only [pdep, hnot0, Bool.false_eq_true, ↓reduceIte, hdrop, tailLsb_not]

private theorem consLsb_or_vm_false {n : Nat} (m v hi : BitVec n) (v0 b : Bool) :
    consLsb b hi ||| (consLsb v0 v &&& consLsb false m) = consLsb b (hi ||| (v &&& m)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  cases i with
  | zero => rw [bit_or_eq, bit_and_eq, getLsbD_consLsb_zero, getLsbD_consLsb_zero,
                getLsbD_consLsb_zero, getLsbD_consLsb_zero]; simp
  | succ k => rw [bit_or_eq, bit_and_eq, getLsbD_consLsb_succ, getLsbD_consLsb_succ,
                  getLsbD_consLsb_succ, getLsbD_consLsb_succ, bit_or_eq, bit_and_eq]

private theorem consLsb_or_vm_true {n : Nat} (m v hi : BitVec n) (v0 : Bool) :
    consLsb false hi ||| (consLsb v0 v &&& consLsb true m) = consLsb v0 (hi ||| (v &&& m)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  cases i with
  | zero => rw [bit_or_eq, bit_and_eq, getLsbD_consLsb_zero, getLsbD_consLsb_zero,
                getLsbD_consLsb_zero, getLsbD_consLsb_zero]; simp
  | succ k => rw [bit_or_eq, bit_and_eq, getLsbD_consLsb_succ, getLsbD_consLsb_succ,
                  getLsbD_consLsb_succ, getLsbD_consLsb_succ, bit_or_eq, bit_and_eq]

private theorem consLsb_or_vm_false_of {n : Nat} (m v : BitVec (n + 1))
    (hm0 : m.getLsbD 0 = false) (hi : BitVec n) (b : Bool) :
    consLsb b hi ||| (v &&& m) = consLsb b (hi ||| (tailLsb v &&& tailLsb m)) := by
  have hm_eq := (consLsb_getLsbD_tailLsb m).symm
  have hv_eq := (consLsb_getLsbD_tailLsb v).symm
  rw [hm0] at hm_eq
  have h1 := consLsb_or_vm_false (tailLsb m) (tailLsb v) hi (v.getLsbD 0) b
  rw [← hm_eq, ← hv_eq] at h1
  exact h1

private theorem consLsb_or_vm_true_of {n : Nat} (m v : BitVec (n + 1))
    (hm0 : m.getLsbD 0 = true) (hi : BitVec n) :
    consLsb false hi ||| (v &&& m) = consLsb (v.getLsbD 0) (hi ||| (tailLsb v &&& tailLsb m)) := by
  have hm_eq := (consLsb_getLsbD_tailLsb m).symm
  have hv_eq := (consLsb_getLsbD_tailLsb v).symm
  rw [hm0] at hm_eq
  have h1 := consLsb_or_vm_true (tailLsb m) (tailLsb v) hi (v.getLsbD 0)
  rw [← hm_eq, ← hv_eq] at h1
  exact h1

/-- **Theorem 2.9 (`sumFree` Equals `sumFin (2 ^ (n - popcount m))` Over `u < 2^(n - popcount m)`).** -/
theorem sumFree_eq_sumFin_pdep : ∀ {n : Nat} (m v : BitVec n) (Q : BitVec n → Nat),
    sumFree n m (fun t => Q (t ||| (v &&& m))) =
      sumFin (2 ^ (n - popcount m))
        (fun u => Q (pdep (BitVec.ofNat n u.val) (~~~m) ||| (v &&& m)))
  | 0, m, v, Q => by
    have hm : m = 0#0 := bv0_eq_zero m
    have hv : v = 0#0 := bv0_eq_zero v
    subst hm; subst hv
    simp [sumFree, popcount, sumFin, pdep]
  | n + 1, m, v, Q => by
    simp only [sumFree, popcount]
    have hpop_le : popcount (tailLsb m) ≤ n := by
      have := popcount_not_add (tailLsb m); omega
    have hpow_le : 2 ^ (n - popcount (tailLsb m)) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le n _)
    cases hm : m.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : n + 1 - (0 + popcount (tailLsb m)) = (n - popcount (tailLsb m)) + 1 := by omega
      have hsub' : n + 1 - ((if false = true then 1 else 0) + popcount (tailLsb m)) = (n - popcount (tailLsb m)) + 1 := hsub
      rw [hsub', Nat.pow_succ, Nat.mul_comm]
      rw [sumFin_split_even_odd (2 ^ (n - popcount (tailLsb m)))
          (fun u => Q (pdep (BitVec.ofNat (n + 1) u) (~~~m) ||| (v &&& m)))]
      have hbr : ∀ b : Bool,
          sumFree n (tailLsb m) (fun hi => Q (consLsb b hi ||| (v &&& m))) =
          sumFin (2 ^ (n - popcount (tailLsb m)))
            (fun j => Q (pdep (BitVec.ofNat (n + 1) (2 * j.val + if b then 1 else 0)) (~~~m) ||| (v &&& m))) := by
        intro b
        have h1 : sumFree n (tailLsb m) (fun hi => Q (consLsb b hi ||| (v &&& m))) =
                  sumFree n (tailLsb m) (fun hi => Q (consLsb b (hi ||| (tailLsb v &&& tailLsb m)))) :=
          sumFree_congr (fun hi => by rw [consLsb_or_vm_false_of m v hm hi b])
        rw [h1, sumFree_eq_sumFin_pdep (tailLsb m) (tailLsb v) (fun t => Q (consLsb b t))]
        apply sumFin_congr; intro j
        have hj : j.val < 2 ^ n := Nat.lt_of_lt_of_le j.isLt hpow_le
        rw [pdep_ofNat_even_odd m hm b j.val hj, consLsb_or_vm_false_of m v hm _ b]
      have h0 := hbr false
      have h1 := hbr true
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0
      simp only [↓reduceIte] at h1
      rw [h0, h1]
    · simp only [↓reduceIte]
      have hsub : n + 1 - (1 + popcount (tailLsb m)) = n - popcount (tailLsb m) := by omega
      have hsub' : n + 1 - ((if true = true then 1 else 0) + popcount (tailLsb m)) = n - popcount (tailLsb m) := hsub
      rw [hsub']
      have h1 : sumFree n (tailLsb m) (fun hi => Q (consLsb false hi ||| (v &&& m))) =
                sumFree n (tailLsb m) (fun hi => Q (consLsb (v.getLsbD 0) (hi ||| (tailLsb v &&& tailLsb m)))) :=
        sumFree_congr (fun hi => by rw [consLsb_or_vm_true_of m v hm hi])
      rw [h1, sumFree_eq_sumFin_pdep (tailLsb m) (tailLsb v) (fun t => Q (consLsb (v.getLsbD 0) t))]
      apply sumFin_congr; intro j
      have hj : j.val < 2 ^ n := Nat.lt_of_lt_of_le j.isLt hpow_le
      rw [pdep_ofNat_skip m hm j.val hj, consLsb_or_vm_true_of m v hm _]

private theorem mask_split_bool {n : Nat} (m v : BitVec (n + 1)) (b : Bool) (hi : BitVec n) :
    (((consLsb b hi ^^^ v) &&& m) == 0#(n + 1)) =
      (((b != v.getLsbD 0) && m.getLsbD 0) == false &&
       (((hi ^^^ tailLsb v) &&& tailLsb m) == 0#n)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro hz
    constructor
    · have h0 := bit_eq_of_bv_eq hz 0
      rw [bit_and_eq, bit_xor_eq, getLsbD_consLsb_zero, bit_zero_eq] at h0
      cases hb : b <;> cases hv : v.getLsbD 0 <;> cases hm : m.getLsbD 0 <;> simp_all
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      have h1 := bit_eq_of_bv_eq hz (k + 1)
      rw [bit_and_eq, bit_xor_eq, getLsbD_consLsb_succ, bit_zero_eq] at h1
      rw [bit_and_eq, bit_xor_eq, getLsbD_tailLsb v k hk, getLsbD_tailLsb m k hk, bit_zero_eq]
      exact h1
  · rintro ⟨hbit0, hrest⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    cases i with
    | zero =>
      rw [bit_and_eq, bit_xor_eq, getLsbD_consLsb_zero, bit_zero_eq]
      cases hb : b <;> cases hv : v.getLsbD 0 <;> cases hm : m.getLsbD 0 <;> simp_all
    | succ k =>
      have hk : k < n := by omega
      have h1 := bit_eq_of_bv_eq hrest k
      rw [bit_and_eq, bit_xor_eq, getLsbD_tailLsb v k hk, getLsbD_tailLsb m k hk, bit_zero_eq] at h1
      rw [bit_and_eq, bit_xor_eq, getLsbD_consLsb_succ, bit_zero_eq]
      exact h1

/-- **Theorem 2.10 (Exact Zero-Bias Rao-Blackwellization Theorem, arbitrary `n`).** -/
theorem sumBV_mask_rao_blackwell : ∀ {n : Nat} (m v : BitVec n) (Q : BitVec n → Nat),
    sumBV n (fun e => if ((e ^^^ v) &&& m) == 0#n then Q e else 0) =
      sumFree n m (fun t => Q (t ||| (v &&& m)))
  | 0, m, v, Q => by
    have hm : m = 0#0 := bv0_eq_zero m
    have hv : v = 0#0 := bv0_eq_zero v
    subst hm; subst hv
    simp [sumBV, sumFree]
  | n + 1, m, v, Q => by
    simp only [sumBV, sumFree]
    cases hm0 : m.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hL : sumBV n (fun hi => if ((consLsb false hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb false hi) else 0) =
                sumFree n (tailLsb m) (fun hi => Q (consLsb false (hi ||| (tailLsb v &&& tailLsb m)))) := by
        have hc : sumBV n (fun hi => if ((consLsb false hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb false hi) else 0) =
                  sumBV n (fun hi => if ((hi ^^^ tailLsb v) &&& tailLsb m) == 0#n then Q (consLsb false hi) else 0) :=
          sumBV_congr (fun hi => by rw [mask_split_bool m v false hi, hm0]; simp only [Bool.and_false, beq_self_eq_true, Bool.true_and])
        exact hc.trans (sumBV_mask_rao_blackwell (tailLsb m) (tailLsb v) (fun t => Q (consLsb false t)))
      have hR : sumBV n (fun hi => if ((consLsb true hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb true hi) else 0) =
                sumFree n (tailLsb m) (fun hi => Q (consLsb true (hi ||| (tailLsb v &&& tailLsb m)))) := by
        have hc : sumBV n (fun hi => if ((consLsb true hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb true hi) else 0) =
                  sumBV n (fun hi => if ((hi ^^^ tailLsb v) &&& tailLsb m) == 0#n then Q (consLsb true hi) else 0) :=
          sumBV_congr (fun hi => by rw [mask_split_bool m v true hi, hm0]; simp only [Bool.and_false, beq_self_eq_true, Bool.true_and])
        exact hc.trans (sumBV_mask_rao_blackwell (tailLsb m) (tailLsb v) (fun t => Q (consLsb true t)))
      rw [hL, hR]
      have hcl : sumFree n (tailLsb m) (fun hi => Q (consLsb false (hi ||| (tailLsb v &&& tailLsb m)))) =
                 sumFree n (tailLsb m) (fun hi => Q (consLsb false hi ||| (v &&& m))) :=
        sumFree_congr (fun hi => by rw [consLsb_or_vm_false_of m v hm0 hi false])
      have hcr : sumFree n (tailLsb m) (fun hi => Q (consLsb true (hi ||| (tailLsb v &&& tailLsb m)))) =
                 sumFree n (tailLsb m) (fun hi => Q (consLsb true hi ||| (v &&& m))) :=
        sumFree_congr (fun hi => by rw [consLsb_or_vm_false_of m v hm0 hi true])
      rw [hcl, hcr]
    · simp only [↓reduceIte]
      cases hv0 : v.getLsbD 0
      · have hL : sumBV n (fun hi => if ((consLsb false hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb false hi) else 0) =
                  sumFree n (tailLsb m) (fun hi => Q (consLsb false (hi ||| (tailLsb v &&& tailLsb m)))) := by
          have hc : sumBV n (fun hi => if ((consLsb false hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb false hi) else 0) =
                    sumBV n (fun hi => if ((hi ^^^ tailLsb v) &&& tailLsb m) == 0#n then Q (consLsb false hi) else 0) :=
            sumBV_congr (fun hi => by rw [mask_split_bool m v false hi, hm0, hv0]; simp only [bne_self_eq_false, Bool.false_and, beq_self_eq_true, Bool.true_and])
          exact hc.trans (sumBV_mask_rao_blackwell (tailLsb m) (tailLsb v) (fun t => Q (consLsb false t)))
        have hR : sumBV n (fun hi => if ((consLsb true hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb true hi) else 0) = 0 := by
          have hc : sumBV n (fun hi => if ((consLsb true hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb true hi) else 0) =
                    sumBV n (fun _ => 0) :=
            sumBV_congr (fun hi => by rw [mask_split_bool m v true hi, hm0, hv0]; simp)
          exact hc.trans (sumBV_zero n)
        rw [hL, hR, Nat.add_zero]
        exact sumFree_congr (fun hi => by rw [consLsb_or_vm_true_of m v hm0 hi, hv0])
      · have hL : sumBV n (fun hi => if ((consLsb false hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb false hi) else 0) = 0 := by
          have hc : sumBV n (fun hi => if ((consLsb false hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb false hi) else 0) =
                    sumBV n (fun _ => 0) :=
            sumBV_congr (fun hi => by rw [mask_split_bool m v false hi, hm0, hv0]; simp)
          exact hc.trans (sumBV_zero n)
        have hR : sumBV n (fun hi => if ((consLsb true hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb true hi) else 0) =
                  sumFree n (tailLsb m) (fun hi => Q (consLsb true (hi ||| (tailLsb v &&& tailLsb m)))) := by
          have hc : sumBV n (fun hi => if ((consLsb true hi ^^^ v) &&& m) == 0#(n + 1) then Q (consLsb true hi) else 0) =
                    sumBV n (fun hi => if ((hi ^^^ tailLsb v) &&& tailLsb m) == 0#n then Q (consLsb true hi) else 0) :=
            sumBV_congr (fun hi => by rw [mask_split_bool m v true hi, hm0, hv0]; simp only [bne_self_eq_false, Bool.false_and, beq_self_eq_true, Bool.true_and])
          exact hc.trans (sumBV_mask_rao_blackwell (tailLsb m) (tailLsb v) (fun t => Q (consLsb true t)))
        rw [hL, hR, Nat.zero_add]
        exact sumFree_congr (fun hi => by rw [consLsb_or_vm_true_of m v hm0 hi, hv0])

/-- **Theorem 2.11 (Exact Shifted-Mask `PDEP` Rao-Blackwellization Theorem, arbitrary `n`).** -/
theorem sumBV_shifted_mask_pdep_rao_blackwell {n : Nat} (base m v : BitVec n) (P : BitVec n → Bool) :
    sumBV n (fun w => if ((((w + base) ^^^ v) &&& m) == 0#n) && P w then 1 else 0) =
      sumFin (2 ^ (n - popcount m))
        (fun u => if P (maskPdepParam base m v (BitVec.ofNat n u.val)) then 1 else 0) := by
  have h1 : sumBV n (fun w => if ((((w + base) ^^^ v) &&& m) == 0#n) && P w then 1 else 0) =
            sumBV n (fun e => if ((e ^^^ v) &&& m) == 0#n then (if P (e - base) then 1 else 0) else 0) := by
    rw [← sumBV_add_const base (fun e => if ((e ^^^ v) &&& m) == 0#n then (if P (e - base) then 1 else 0) else 0)]
    apply sumBV_congr; intro w
    simp only [BitVec.add_sub_cancel]
    cases (((w + base) ^^^ v) &&& m) == 0#n <;> cases P w <;> rfl
  rw [h1, sumBV_mask_rao_blackwell m v (fun e => if P (e - base) then 1 else 0)]
  exact sumFree_eq_sumFin_pdep m v (fun e => if P (e - base) then 1 else 0)

/-- **Theorem 2.12 (Exact Shifted-Mask Cardinality `2 ^ (n - popcount m)`, arbitrary `n`).** -/
theorem sumBV_shifted_mask_card {n : Nat} (base m v : BitVec n) :
    sumBV n (fun w => if (((w + base) ^^^ v) &&& m) == 0#n then 1 else 0) =
      2 ^ (n - popcount m) := by
  have h1 : sumBV n (fun w => if (((w + base) ^^^ v) &&& m) == 0#n then 1 else 0) =
            sumBV n (fun e => if ((e ^^^ v) &&& m) == 0#n then 1 else 0) :=
    sumBV_add_const base (fun e => if ((e ^^^ v) &&& m) == 0#n then 1 else 0)
  rw [h1, sumBV_mask_rao_blackwell m v (fun _ => 1), sumFree_one]

/-- **Theorem 2.13 (`Ch` `PDEP`/`PEXT` Bijection on `BitVec 32`).** -/
theorem ch_pdep_bijection (base fL gL fR gR : BitVec 32)
    (hdisj : ((fL ^^^ fR) &&& (gL ^^^ gR)) = 0#32) :
    let m := (fL ^^^ fR) ||| (gL ^^^ gR)
    let v := gL ^^^ gR
    (∀ u : BitVec 32, ch (maskPdepParam base m v u + base) fL gL =
                      ch (maskPdepParam base m v u + base) fR gR) ∧
    (∀ w : BitVec 32, (maskPextParam base m w).toNat < 2 ^ (32 - popcount m)) ∧
    (∀ u : BitVec 32, u.toNat < 2 ^ (32 - popcount m) →
      maskPextParam base m (maskPdepParam base m v u) = u) ∧
    (∀ w : BitVec 32, ch (w + base) fL gL = ch (w + base) fR gR →
      maskPdepParam base m v (maskPextParam base m w) = w) := by
  intro m v
  have hbij := mask_pdep_bijection_gen base m v
  refine ⟨?_, hbij.2.1, hbij.2.2.1, ?_⟩
  · intro u; exact (ch_add_eq_iff_mask _ base fL gL fR gR).mpr ⟨hdisj, hbij.1 u⟩
  · intro w hw; exact hbij.2.2.2 w ((ch_add_eq_iff_mask w base fL gL fR gR).mp hw).2

/-- **Theorem 2.14 (`Ch` Exact Solution-Set Cardinality on `BitVec 32`).** -/
theorem ch_solution_card (base fL gL fR gR : BitVec 32) :
    sumBV 32 (fun w => if ch (w + base) fL gL == ch (w + base) fR gR then 1 else 0) =
      if ((fL ^^^ fR) &&& (gL ^^^ gR)) == 0#32 then
        2 ^ (32 - popcount ((fL ^^^ fR) ||| (gL ^^^ gR)))
      else 0 := by
  cases hd : (((fL ^^^ fR) &&& (gL ^^^ gR)) == 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : ((fL ^^^ fR) &&& (gL ^^^ gR)) ≠ 0#32 := by intro h; simp [h] at hd
    rw [sumBV_congr (fun w => by
      have hnw : (ch (w + base) fL gL == ch (w + base) fR gR) = false := by
        cases hc : (ch (w + base) fL gL == ch (w + base) fR gR)
        · rfl
        · exfalso; exact hne ((ch_add_eq_iff_mask w base fL gL fR gR).mp (beq_iff_eq.mp hc)).1
      rw [hnw])]
    exact sumBV_zero 32
  · simp only [↓reduceIte]
    have hdeq : ((fL ^^^ fR) &&& (gL ^^^ gR)) = 0#32 := beq_iff_eq.mp hd
    rw [sumBV_congr (fun w => by
      have hiff : (ch (w + base) fL gL == ch (w + base) fR gR) =
                  ((((w + base) ^^^ (gL ^^^ gR)) &&& ((fL ^^^ fR) ||| (gL ^^^ gR))) == 0#32) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        rw [ch_add_eq_iff_mask]; exact ⟨fun h => h.2, fun h => ⟨hdeq, h⟩⟩
      rw [hiff])]
    exact sumBV_shifted_mask_card base ((fL ^^^ fR) ||| (gL ^^^ gR)) (gL ^^^ gR)

/-- **Theorem 2.15 (`Ch` Zero-Bias Rao-Blackwellization Soundness Theorem, `BitVec 32`).** -/
theorem ch_rao_blackwell_sound (base fL gL fR gR : BitVec 32) (P : BitVec 32 → Bool) :
    sumBV 32 (fun w => if (ch (w + base) fL gL == ch (w + base) fR gR) && P w then 1 else 0) =
      if ((fL ^^^ fR) &&& (gL ^^^ gR)) == 0#32 then
        sumFin (2 ^ (32 - popcount ((fL ^^^ fR) ||| (gL ^^^ gR))))
          (fun u =>
            if P (maskPdepParam base ((fL ^^^ fR) ||| (gL ^^^ gR)) (gL ^^^ gR) (BitVec.ofNat 32 u.val))
            then 1 else 0)
      else 0 := by
  cases hd : (((fL ^^^ fR) &&& (gL ^^^ gR)) == 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : ((fL ^^^ fR) &&& (gL ^^^ gR)) ≠ 0#32 := by intro h; simp [h] at hd
    rw [sumBV_congr (fun w => by
      have hnw : (ch (w + base) fL gL == ch (w + base) fR gR) = false := by
        cases hc : (ch (w + base) fL gL == ch (w + base) fR gR)
        · rfl
        · exfalso; exact hne ((ch_add_eq_iff_mask w base fL gL fR gR).mp (beq_iff_eq.mp hc)).1
      rw [hnw])]
    exact sumBV_zero 32
  · simp only [↓reduceIte]
    have hdeq : ((fL ^^^ fR) &&& (gL ^^^ gR)) = 0#32 := beq_iff_eq.mp hd
    rw [sumBV_congr (fun w => by
      have hiff : (ch (w + base) fL gL == ch (w + base) fR gR) =
                  ((((w + base) ^^^ (gL ^^^ gR)) &&& ((fL ^^^ fR) ||| (gL ^^^ gR))) == 0#32) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        rw [ch_add_eq_iff_mask]; exact ⟨fun h => h.2, fun h => ⟨hdeq, h⟩⟩
      rw [hiff])]
    exact sumBV_shifted_mask_pdep_rao_blackwell base ((fL ^^^ fR) ||| (gL ^^^ gR)) (gL ^^^ gR) P

-- ============================================================================
-- Section 3: Universal `Maj` Exact 4-Op Equivalence, Bijection & `FUSE` `r=tp+5`
-- ============================================================================

/-- **Theorem 3.1 (Universal `Maj` Free-`a` 4-Op Equivalence, arbitrary width `n`).** -/
theorem maj_eq_iff_mask_gen {n : Nat} (a bL cL bR cR : BitVec n) :
    maj a bL cL = maj a bR cR ↔
      ((((bL &&& cL) ^^^ (bR &&& cR)) &&& ~~~((bL ^^^ cL) ^^^ (bR ^^^ cR))) = 0#n) ∧
      (((a ^^^ ((bL &&& cL) ^^^ (bR &&& cR))) &&& ((bL ^^^ cL) ^^^ (bR ^^^ cR))) = 0#n) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_maj_eq, bit_maj_eq] at hb
      rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
          bit_not_eq _ hi, bit_xor_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq]
      exact ((bool_maj_free_a_iff _ _ _ _ _).mp hb).1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hb := bit_eq_of_bv_eq h i
      rw [bit_maj_eq, bit_maj_eq] at hb
      rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
          bit_xor_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq]
      exact ((bool_maj_free_a_iff _ _ _ _ _).mp hb).2
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb1 := bit_eq_of_bv_eq h1 i
    have hb2 := bit_eq_of_bv_eq h2 i
    rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
        bit_not_eq _ hi, bit_xor_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq] at hb1
    rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
        bit_xor_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq] at hb2
    rw [bit_maj_eq, bit_maj_eq]
    exact (bool_maj_free_a_iff _ _ _ _ _).mpr ⟨hb1, hb2⟩

/-- **Theorem 3.2 (`Maj` Free-`a` 4-Op Equivalence on `BitVec 32`).** -/
theorem maj_eq_iff_mask (a bL cL bR cR : BitVec 32) :
    maj a bL cL = maj a bR cR ↔
      ((((bL &&& cL) ^^^ (bR &&& cR)) &&& ~~~((bL ^^^ cL) ^^^ (bR ^^^ cR))) = 0#32) ∧
      (((a ^^^ ((bL &&& cL) ^^^ (bR &&& cR))) &&& ((bL ^^^ cL) ^^^ (bR ^^^ cR))) = 0#32) :=
  maj_eq_iff_mask_gen a bL cL bR cR

/-- **Theorem 3.3 (`Maj` Additive-Shift Corollary: `a = w + base`).** -/
theorem maj_add_eq_iff_mask (w base bL cL bR cR : BitVec 32) :
    maj (w + base) bL cL = maj (w + base) bR cR ↔
      ((((bL &&& cL) ^^^ (bR &&& cR)) &&& ~~~((bL ^^^ cL) ^^^ (bR ^^^ cR))) = 0#32) ∧
      ((((w + base) ^^^ ((bL &&& cL) ^^^ (bR &&& cR))) &&& ((bL ^^^ cL) ^^^ (bR ^^^ cR))) = 0#32) :=
  maj_eq_iff_mask (w + base) bL cL bR cR

theorem maj_swap_ab {n : Nat} (a b c : BitVec n) : maj a b c = maj b a c := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [bit_maj_eq, bit_maj_eq]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem maj_swap_ac {n : Nat} (a b c : BitVec n) : maj a b c = maj c b a := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [bit_maj_eq, bit_maj_eq]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- **Theorem 3.4 (`Maj` Symmetric Free-`b` and Free-`c` Equivalences).** -/
theorem maj_free_b_eq_iff_mask (aL b cL aR cR : BitVec 32) :
    maj aL b cL = maj aR b cR ↔
      ((((aL &&& cL) ^^^ (aR &&& cR)) &&& ~~~((aL ^^^ cL) ^^^ (aR ^^^ cR))) = 0#32) ∧
      (((b ^^^ ((aL &&& cL) ^^^ (aR &&& cR))) &&& ((aL ^^^ cL) ^^^ (aR ^^^ cR))) = 0#32) := by
  rw [maj_swap_ab aL b cL, maj_swap_ab aR b cR]
  exact maj_eq_iff_mask b aL cL aR cR

theorem maj_free_c_eq_iff_mask (aL bL c aR bR : BitVec 32) :
    maj aL bL c = maj aR bR c ↔
      ((((bL &&& aL) ^^^ (bR &&& aR)) &&& ~~~((bL ^^^ aL) ^^^ (bR ^^^ aR))) = 0#32) ∧
      (((c ^^^ ((bL &&& aL) ^^^ (bR &&& aR))) &&& ((bL ^^^ aL) ^^^ (bR ^^^ aR))) = 0#32) := by
  rw [maj_swap_ac aL bL c, maj_swap_ac aR bR c]
  exact maj_eq_iff_mask c bL aL bR aR

/-- **Theorem 3.5 (`Maj` `PDEP`/`PEXT` Bijection on `BitVec 32`).** -/
theorem maj_pdep_bijection (base bL cL bR cR : BitVec 32)
    (hcons : (((bL &&& cL) ^^^ (bR &&& cR)) &&& ~~~((bL ^^^ cL) ^^^ (bR ^^^ cR))) = 0#32) :
    let U := (bL ^^^ cL) ^^^ (bR ^^^ cR)
    let V := (bL &&& cL) ^^^ (bR &&& cR)
    (∀ u : BitVec 32, maj (maskPdepParam base U V u + base) bL cL =
                      maj (maskPdepParam base U V u + base) bR cR) ∧
    (∀ w : BitVec 32, (maskPextParam base U w).toNat < 2 ^ (32 - popcount U)) ∧
    (∀ u : BitVec 32, u.toNat < 2 ^ (32 - popcount U) →
      maskPextParam base U (maskPdepParam base U V u) = u) ∧
    (∀ w : BitVec 32, maj (w + base) bL cL = maj (w + base) bR cR →
      maskPdepParam base U V (maskPextParam base U w) = w) := by
  intro U V
  have hbij := mask_pdep_bijection_gen base U V
  refine ⟨?_, hbij.2.1, hbij.2.2.1, ?_⟩
  · intro u; exact (maj_add_eq_iff_mask _ base bL cL bR cR).mpr ⟨hcons, hbij.1 u⟩
  · intro w hw; exact hbij.2.2.2 w ((maj_add_eq_iff_mask w base bL cL bR cR).mp hw).2

/-- **Theorem 3.6 (`Maj` Exact Cardinality & Rao-Blackwellization on `BitVec 32`).** -/
theorem maj_solution_card (base bL cL bR cR : BitVec 32) :
    let U := (bL ^^^ cL) ^^^ (bR ^^^ cR)
    let V := (bL &&& cL) ^^^ (bR &&& cR)
    sumBV 32 (fun w => if maj (w + base) bL cL == maj (w + base) bR cR then 1 else 0) =
      if (V &&& ~~~U) == 0#32 then 2 ^ (32 - popcount U) else 0 := by
  intro U V
  cases hd : ((V &&& ~~~U) == 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : (V &&& ~~~U) ≠ 0#32 := by intro h; simp [h] at hd
    rw [sumBV_congr (fun w => by
      have hnw : (maj (w + base) bL cL == maj (w + base) bR cR) = false := by
        cases hm : (maj (w + base) bL cL == maj (w + base) bR cR)
        · rfl
        · exfalso; exact hne ((maj_add_eq_iff_mask w base bL cL bR cR).mp (beq_iff_eq.mp hm)).1
      rw [hnw])]
    exact sumBV_zero 32
  · simp only [↓reduceIte]
    have hceq : (V &&& ~~~U) = 0#32 := beq_iff_eq.mp hd
    rw [sumBV_congr (fun w => by
      have hiff : (maj (w + base) bL cL == maj (w + base) bR cR) =
                  ((((w + base) ^^^ V) &&& U) == 0#32) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        rw [maj_add_eq_iff_mask]; exact ⟨fun h => h.2, fun h => ⟨hceq, h⟩⟩
      rw [hiff])]
    exact sumBV_shifted_mask_card base U V

theorem maj_rao_blackwell_sound (base bL cL bR cR : BitVec 32) (P : BitVec 32 → Bool) :
    let U := (bL ^^^ cL) ^^^ (bR ^^^ cR)
    let V := (bL &&& cL) ^^^ (bR &&& cR)
    sumBV 32 (fun w => if (maj (w + base) bL cL == maj (w + base) bR cR) && P w then 1 else 0) =
      if (V &&& ~~~U) == 0#32 then
        sumFin (2 ^ (32 - popcount U))
          (fun u => if P (maskPdepParam base U V (BitVec.ofNat 32 u.val)) then 1 else 0)
      else 0 := by
  intro U V
  cases hd : ((V &&& ~~~U) == 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : (V &&& ~~~U) ≠ 0#32 := by intro h; simp [h] at hd
    rw [sumBV_congr (fun w => by
      have hnw : (maj (w + base) bL cL == maj (w + base) bR cR) = false := by
        cases hm : (maj (w + base) bL cL == maj (w + base) bR cR)
        · rfl
        · exfalso; exact hne ((maj_add_eq_iff_mask w base bL cL bR cR).mp (beq_iff_eq.mp hm)).1
      rw [hnw])]
    exact sumBV_zero 32
  · simp only [↓reduceIte]
    have hceq : (V &&& ~~~U) = 0#32 := beq_iff_eq.mp hd
    rw [sumBV_congr (fun w => by
      have hiff : (maj (w + base) bL cL == maj (w + base) bR cR) =
                  ((((w + base) ^^^ V) &&& U) == 0#32) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        rw [maj_add_eq_iff_mask]; exact ⟨fun h => h.2, fun h => ⟨hceq, h⟩⟩
      rw [hiff])]
    exact sumBV_shifted_mask_pdep_rao_blackwell base U V P

/-- **Theorem 3.7 (CyberAxe `FUSE` `r = tp+5` 1-Line Corollary).**
    `maj a b cL = maj a b cR ↔ ((a ^^^ b) &&& (cL ^^^ cR)) = 0#32` (`((A21 ^^^ A19) &&& xE) = 0`). -/
theorem maj_fuse_rtp5_eq_iff (a b cL cR : BitVec 32) :
    maj a b cL = maj a b cR ↔ ((a ^^^ b) &&& (cL ^^^ cR)) = 0#32 := by
  rw [maj_eq_iff_mask]
  have h1 : (((b &&& cL) ^^^ (b &&& cR)) &&& ~~~((b ^^^ cL) ^^^ (b ^^^ cR))) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
        bit_not_eq _ hi, bit_xor_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq]
    cases b.getLsbD i <;> cases cL.getLsbD i <;> cases cR.getLsbD i <;> rfl
  have h2 : ((a ^^^ ((b &&& cL) ^^^ (b &&& cR))) &&& ((b ^^^ cL) ^^^ (b ^^^ cR))) =
            ((a ^^^ b) &&& (cL ^^^ cR)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_and_eq, bit_and_eq,
        bit_xor_eq, bit_xor_eq, bit_xor_eq, bit_and_eq, bit_xor_eq, bit_xor_eq]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases cL.getLsbD i <;> cases cR.getLsbD i <;> rfl
  simp [h1, h2]

-- ============================================================================
-- Section 4: Joint `Ch + Maj` Same-Word Theorem & Non-Power-of-2 Obstruction
-- ============================================================================

/-- **Theorem 4.1 (Exact Intersection of Two Same-Base Bitmasks, arbitrary `n`).** -/
theorem mask_inter_iff {n : Nat} (x v1 m1 v2 m2 : BitVec n) :
    ((((x ^^^ v1) &&& m1) = 0#n) ∧ (((x ^^^ v2) &&& m2) = 0#n)) ↔
      (((v1 ^^^ v2) &&& (m1 &&& m2)) = 0#n) ∧
      (((x ^^^ ((v1 &&& m1) ||| (v2 &&& m2))) &&& (m1 ||| m2)) = 0#n) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have b1 := bit_eq_of_bv_eq h1 i
      have b2 := bit_eq_of_bv_eq h2 i
      rw [bit_and_eq, bit_xor_eq, bit_zero_eq] at b1 b2
      rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_zero_eq]
      exact ((bool_mask_inter_iff _ _ _ _ _).mp ⟨b1, b2⟩).1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have b1 := bit_eq_of_bv_eq h1 i
      have b2 := bit_eq_of_bv_eq h2 i
      rw [bit_and_eq, bit_xor_eq, bit_zero_eq] at b1 b2
      rw [bit_and_eq, bit_xor_eq, bit_or_eq, bit_and_eq, bit_and_eq, bit_or_eq, bit_zero_eq]
      exact ((bool_mask_inter_iff _ _ _ _ _).mp ⟨b1, b2⟩).2
  · rintro ⟨hc, hm⟩
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have bc := bit_eq_of_bv_eq hc i
      have bm := bit_eq_of_bv_eq hm i
      rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_zero_eq] at bc
      rw [bit_and_eq, bit_xor_eq, bit_or_eq, bit_and_eq, bit_and_eq, bit_or_eq, bit_zero_eq] at bm
      rw [bit_and_eq, bit_xor_eq, bit_zero_eq]
      exact ((bool_mask_inter_iff _ _ _ _ _).mpr ⟨bc, bm⟩).1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have bc := bit_eq_of_bv_eq hc i
      have bm := bit_eq_of_bv_eq hm i
      rw [bit_and_eq, bit_xor_eq, bit_and_eq, bit_zero_eq] at bc
      rw [bit_and_eq, bit_xor_eq, bit_or_eq, bit_and_eq, bit_and_eq, bit_or_eq, bit_zero_eq] at bm
      rw [bit_and_eq, bit_xor_eq, bit_zero_eq]
      exact ((bool_mask_inter_iff _ _ _ _ _).mpr ⟨bc, bm⟩).2

/-- **Theorem 4.2 (Joint `Ch + Maj` Same-Base Exact 4-Op Merge).** -/
theorem ch_maj_same_base_eq_iff (w base fL gL fR gR bL cL bR cR : BitVec 32) :
    let m1 := (fL ^^^ fR) ||| (gL ^^^ gR)
    let v1 := gL ^^^ gR
    let m2 := (bL ^^^ cL) ^^^ (bR ^^^ cR)
    let v2 := (bL &&& cL) ^^^ (bR &&& cR)
    (ch (w + base) fL gL = ch (w + base) fR gR ∧
     maj (w + base) bL cL = maj (w + base) bR cR) ↔
      ((fL ^^^ fR) &&& (gL ^^^ gR) = 0#32) ∧
      (v2 &&& ~~~m2 = 0#32) ∧
      ((v1 ^^^ v2) &&& (m1 &&& m2) = 0#32) ∧
      ((((w + base) ^^^ ((v1 &&& m1) ||| (v2 &&& m2))) &&& (m1 ||| m2)) = 0#32) := by
  intro m1 v1 m2 v2
  rw [ch_add_eq_iff_mask, maj_add_eq_iff_mask]
  constructor
  · rintro ⟨⟨hd, h1⟩, ⟨hc, h2⟩⟩
    have ⟨hi1, hi2⟩ := (mask_inter_iff (w + base) v1 m1 v2 m2).mp ⟨h1, h2⟩
    exact ⟨hd, hc, hi1, hi2⟩
  · rintro ⟨hd, hc, hi1, hi2⟩
    have ⟨h1, h2⟩ := (mask_inter_iff (w + base) v1 m1 v2 m2).mpr ⟨hi1, hi2⟩
    exact ⟨⟨hd, h1⟩, ⟨hc, h2⟩⟩

/-- **Theorem 4.3 (Shifted-Base `base_e ≠ base_a` Exact Bit-0 Carry-Free Constraint).** -/
theorem joint_shifted_lsb_constraint (x Δ v1 m1 v2 m2 : BitVec 32)
    (h1 : ((x ^^^ v1) &&& m1) = 0#32)
    (h2 : (((x + Δ) ^^^ v2) &&& m2) = 0#32) :
    (((v1 ^^^ v2 ^^^ Δ) &&& (m1 &&& m2)).getLsbD 0) = false := by
  have hx0 : (x + Δ).getLsbD 0 = (x.getLsbD 0 ^^ Δ.getLsbD 0) := by
    simp only [BitVec.getLsbD, BitVec.toNat_add, testBit_zero_eq_mod_two]
    have hpow : 2 ∣ 2 ^ 32 := by decide
    rw [Nat.mod_mod_of_dvd _ hpow]
    have ha := Nat.mod_two_eq_zero_or_one x.toNat
    have hb := Nat.mod_two_eq_zero_or_one Δ.toNat
    rw [Nat.add_mod]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
  have b1 := bit_eq_of_bv_eq h1 0
  have b2 := bit_eq_of_bv_eq h2 0
  rw [bit_and_eq, bit_xor_eq, bit_zero_eq] at b1
  rw [bit_and_eq, bit_xor_eq, hx0, bit_zero_eq] at b2
  rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_and_eq]
  have aux : ∀ x0 d0 v10 m10 v20 m20 : Bool,
      ((x0 ^^ v10) && m10) = false →
      (((x0 ^^ d0) ^^ v20) && m20) = false →
      (((v10 ^^ v20) ^^ d0) && (m10 && m20)) = false := by decide
  exact aux _ _ _ _ _ _ b1 b2

/-- **Theorem 4.4 (Formal Obstruction: Shifted `Ch + Maj` Joint Solution Count ≠ Power of 2).**
    Constraining `x` by `m1 = 0b100, v1 = 0b000` AND `x + 0b011` by `m2 = 0b100, v2 = 0b100`
    on `BitVec 3` yields EXACTLY **3** solutions (`{001, 010, 011}`), proving NO single
    fixed-bitmask `PDEP` parametrization exists when `base_a ≠ base_e`. -/
theorem joint_shifted_count_3_not_pow2 :
    sumBV 3 (fun x =>
      if (((x ^^^ 0#3) &&& 4#3) == 0#3) && ((((x + 3#3) ^^^ 4#3) &&& 4#3) == 0#3)
      then 1 else 0) = 3 ∧
    ¬ (∃ k : Nat, 3 = 2 ^ k) := by
  constructor
  · rfl
  · rintro ⟨k, hk⟩
    match k with
    | 0 => simp at hk
    | 1 => simp at hk
    | n + 2 =>
      have h4 : 2 ^ (n + 2) ≥ 4 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 2 ≤ n + 2 by omega)
        simpa using this
      omega

-- ============================================================================
-- Section 5: Keccak / SHA-3 `χ` Exact 4-Op Equivalence & `BitVec 64` Bijection
-- ============================================================================

/-- **Theorem 5.1 (Keccak `χ` Free-`b` Exact 4-Op Equivalence on `BitVec 64`).** -/
theorem keccak_chi64_free_b_eq_iff (aL b cL aR cR : BitVec 64) :
    keccakChi aL b cL = keccakChi aR b cR ↔
      (((aL ^^^ aR) &&& ~~~(cL ^^^ cR)) = 0#64) ∧
      (((b ^^^ ~~~(aL ^^^ aR)) &&& (cL ^^^ cR)) = 0#64) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_kchi_eq _ _ _ hi, bit_kchi_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_not_eq _ hi, bit_xor_eq, bit_zero_eq]
      exact ((bool_kchi_free_b_iff _ _ _ _ _).mp hb).1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_kchi_eq _ _ _ hi, bit_kchi_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_not_eq _ hi, bit_xor_eq, bit_xor_eq, bit_zero_eq]
      exact ((bool_kchi_free_b_iff _ _ _ _ _).mp hb).2
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb1 := bit_eq_of_bv_eq h1 i
    have hb2 := bit_eq_of_bv_eq h2 i
    rw [bit_and_eq, bit_xor_eq, bit_not_eq _ hi, bit_xor_eq, bit_zero_eq] at hb1
    rw [bit_and_eq, bit_xor_eq, bit_not_eq _ hi, bit_xor_eq, bit_xor_eq, bit_zero_eq] at hb2
    rw [bit_kchi_eq _ _ _ hi, bit_kchi_eq _ _ _ hi]
    exact (bool_kchi_free_b_iff _ _ _ _ _).mpr ⟨hb1, hb2⟩

/-- **Theorem 5.2 (Keccak `χ` Free-`c` Exact 4-Op Equivalence on `BitVec 64`).** -/
theorem keccak_chi64_free_c_eq_iff (aL bL c aR bR : BitVec 64) :
    keccakChi aL bL c = keccakChi aR bR c ↔
      (((aL ^^^ aR) &&& ~~~(bL ^^^ bR)) = 0#64) ∧
      (((c ^^^ (aL ^^^ aR)) &&& (bL ^^^ bR)) = 0#64) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_kchi_eq _ _ _ hi, bit_kchi_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_not_eq _ hi, bit_xor_eq, bit_zero_eq]
      exact ((bool_kchi_free_c_iff _ _ _ _ _).mp hb).1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := bit_eq_of_bv_eq h i
      rw [bit_kchi_eq _ _ _ hi, bit_kchi_eq _ _ _ hi] at hb
      rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq]
      exact ((bool_kchi_free_c_iff _ _ _ _ _).mp hb).2
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb1 := bit_eq_of_bv_eq h1 i
    have hb2 := bit_eq_of_bv_eq h2 i
    rw [bit_and_eq, bit_xor_eq, bit_not_eq _ hi, bit_xor_eq, bit_zero_eq] at hb1
    rw [bit_and_eq, bit_xor_eq, bit_xor_eq, bit_xor_eq, bit_zero_eq] at hb2
    rw [bit_kchi_eq _ _ _ hi, bit_kchi_eq _ _ _ hi]
    exact (bool_kchi_free_c_iff _ _ _ _ _).mpr ⟨hb1, hb2⟩

/-- **Theorem 5.3 (Keccak `χ` Free-`a` Trivial Cancellation on `BitVec 64`).** -/
theorem keccak_chi64_free_a_eq_iff (a bL cL bR cR : BitVec 64) :
    keccakChi a bL cL = keccakChi a bR cR ↔ (~~~bL &&& cL) = (~~~bR &&& cR) := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := bit_eq_of_bv_eq h i
    rw [bit_kchi_eq _ _ _ hi, bit_kchi_eq _ _ _ hi] at hb
    rw [bit_and_eq, bit_and_eq, bit_not_eq bL hi, bit_not_eq bR hi]
    have hx : ∀ x y z : Bool, (x ^^ y) = (x ^^ z) → y = z := by decide
    exact hx _ _ _ hb
  · intro h; simp only [keccakChi, h]

/-- **Theorem 5.4 (Keccak `χ` `BitVec 64` `PDEP`/`PEXT` Bijection — Free `b`).** -/
theorem keccak_chi64_free_b_pdep_bijection (aL cL aR cR : BitVec 64)
    (hcons : ((aL ^^^ aR) &&& ~~~(cL ^^^ cR)) = 0#64) :
    let dc := cL ^^^ cR
    let vb := ~~~(aL ^^^ aR)
    (∀ u : BitVec 64, keccakChi aL (maskPdepParam 0#64 dc vb u) cL =
                      keccakChi aR (maskPdepParam 0#64 dc vb u) cR) ∧
    (∀ b : BitVec 64, (maskPextParam 0#64 dc b).toNat < 2 ^ (64 - popcount dc)) ∧
    (∀ u : BitVec 64, u.toNat < 2 ^ (64 - popcount dc) →
      maskPextParam 0#64 dc (maskPdepParam 0#64 dc vb u) = u) ∧
    (∀ b : BitVec 64, keccakChi aL b cL = keccakChi aR b cR →
      maskPdepParam 0#64 dc vb (maskPextParam 0#64 dc b) = b) := by
  intro dc vb
  have hbij := mask_pdep_bijection_gen 0#64 dc vb
  refine ⟨?_, hbij.2.1, hbij.2.2.1, ?_⟩
  · intro u
    have h0 := hbij.1 u; simp only [BitVec.add_zero] at h0
    exact (keccak_chi64_free_b_eq_iff aL _ cL aR cR).mpr ⟨hcons, h0⟩
  · intro b hb
    exact hbij.2.2.2 b (by
      simpa [BitVec.add_zero] using ((keccak_chi64_free_b_eq_iff aL b cL aR cR).mp hb).2)

/-- **Theorem 5.5 (Keccak `χ` `BitVec 64` Exact Cardinality — Free `b` & Free `c`).** -/
theorem keccak_chi64_free_b_card (aL cL aR cR : BitVec 64) :
    let da := aL ^^^ aR
    let dc := cL ^^^ cR
    sumBV 64 (fun b => if keccakChi aL b cL == keccakChi aR b cR then 1 else 0) =
      if (da &&& ~~~dc) == 0#64 then 2 ^ (64 - popcount dc) else 0 := by
  intro da dc
  cases hd : ((da &&& ~~~dc) == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : (da &&& ~~~dc) ≠ 0#64 := by intro h; simp [h] at hd
    rw [sumBV_congr (fun b => by
      have hnw : (keccakChi aL b cL == keccakChi aR b cR) = false := by
        cases hc : (keccakChi aL b cL == keccakChi aR b cR)
        · rfl
        · exfalso; exact hne ((keccak_chi64_free_b_eq_iff aL b cL aR cR).mp (beq_iff_eq.mp hc)).1
      rw [hnw])]
    exact sumBV_zero 64
  · simp only [↓reduceIte]
    have hceq : (da &&& ~~~dc) = 0#64 := beq_iff_eq.mp hd
    rw [sumBV_congr (fun b => by
      have hiff : (keccakChi aL b cL == keccakChi aR b cR) =
                  (((b ^^^ ~~~da) &&& dc) == 0#64) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        rw [keccak_chi64_free_b_eq_iff]; exact ⟨fun h => h.2, fun h => ⟨hceq, h⟩⟩
      rw [hiff])]
    simpa [BitVec.add_zero] using sumBV_shifted_mask_card 0#64 dc (~~~da)

theorem keccak_chi64_free_c_card (aL bL aR bR : BitVec 64) :
    let da := aL ^^^ aR
    let db := bL ^^^ bR
    sumBV 64 (fun c => if keccakChi aL bL c == keccakChi aR bR c then 1 else 0) =
      if (da &&& ~~~db) == 0#64 then 2 ^ (64 - popcount db) else 0 := by
  intro da db
  cases hd : ((da &&& ~~~db) == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : (da &&& ~~~db) ≠ 0#64 := by intro h; simp [h] at hd
    rw [sumBV_congr (fun c => by
      have hnw : (keccakChi aL bL c == keccakChi aR bR c) = false := by
        cases hc : (keccakChi aL bL c == keccakChi aR bR c)
        · rfl
        · exfalso; exact hne ((keccak_chi64_free_c_eq_iff aL bL c aR bR).mp (beq_iff_eq.mp hc)).1
      rw [hnw])]
    exact sumBV_zero 64
  · simp only [↓reduceIte]
    have hceq : (da &&& ~~~db) = 0#64 := beq_iff_eq.mp hd
    rw [sumBV_congr (fun c => by
      have hiff : (keccakChi aL bL c == keccakChi aR bR c) =
                  (((c ^^^ da) &&& db) == 0#64) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        rw [keccak_chi64_free_c_eq_iff]; exact ⟨fun h => h.2, fun h => ⟨hceq, h⟩⟩
      rw [hiff])]
    simpa [BitVec.add_zero] using sumBV_shifted_mask_card 0#64 db da

-- ============================================================================
-- Axiom Verification (strictly subset of {propext, Classical.choice, Quot.sound})
-- ============================================================================

#print axioms toNat_consLsb
#print axioms getLsbD_consLsb_zero
#print axioms getLsbD_consLsb_succ
#print axioms tailLsb_consLsb
#print axioms getLsbD_tailLsb
#print axioms consLsb_getLsbD_tailLsb
#print axioms bv0_eq_zero
#print axioms ch_eq_iff_mask_gen
#print axioms ch_eq_iff_mask
#print axioms ch_add_eq_iff_mask
#print axioms xor_and_eq_zero_iff_and_eq
#print axioms ch_free_f_eq_iff_mask
#print axioms ch_flip_swap
#print axioms ch_free_g_eq_iff_mask
#print axioms ch_sub_eq_zero_iff
#print axioms ch_shift_same_fg_eq_iff
#print axioms ch_shift_same_fg_ne_iff
#print axioms ch_diff_eq_const_lowbits_mask
#print axioms ch_sub_getLsbD_zero
#print axioms popcount_not
#print axioms popcount_not_add
#print axioms pdep_and_not_mask
#print axioms pext_lt_pow_popcount
#print axioms pext_pdep_eq
#print axioms pdep_pext_eq
#print axioms mask_sol_iff_maskedParam
#print axioms maskedParam_solves
#print axioms maskPdepParam_solves
#print axioms mask_pdep_bijection_gen
#print axioms sumBV_congr
#print axioms sumBV_add
#print axioms sumBV_one
#print axioms sumBV_zero
#print axioms sumBV_add_one
#print axioms sumBV_add_ofNat
#print axioms sumBV_add_const
#print axioms sumFree_congr
#print axioms sumFree_one
#print axioms sumFin_congr
#print axioms sumFree_eq_sumFin_pdep
#print axioms sumBV_mask_rao_blackwell
#print axioms sumBV_shifted_mask_pdep_rao_blackwell
#print axioms sumBV_shifted_mask_card
#print axioms ch_pdep_bijection
#print axioms ch_solution_card
#print axioms ch_rao_blackwell_sound
#print axioms maj_swap_ab
#print axioms maj_swap_ac
#print axioms maj_eq_iff_mask_gen
#print axioms maj_eq_iff_mask
#print axioms maj_add_eq_iff_mask
#print axioms maj_free_b_eq_iff_mask
#print axioms maj_free_c_eq_iff_mask
#print axioms maj_pdep_bijection
#print axioms maj_solution_card
#print axioms maj_rao_blackwell_sound
#print axioms maj_fuse_rtp5_eq_iff
#print axioms mask_inter_iff
#print axioms ch_maj_same_base_eq_iff
#print axioms joint_shifted_lsb_constraint
#print axioms joint_shifted_count_3_not_pow2
#print axioms keccak_chi64_free_b_eq_iff
#print axioms keccak_chi64_free_c_eq_iff
#print axioms keccak_chi64_free_a_eq_iff
#print axioms keccak_chi64_free_b_pdep_bijection
#print axioms keccak_chi64_free_b_card
#print axioms keccak_chi64_free_c_card

end Sha256ChMajBitmaskBijectionProofs
