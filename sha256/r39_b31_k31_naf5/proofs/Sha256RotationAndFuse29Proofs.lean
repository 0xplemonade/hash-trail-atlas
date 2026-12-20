/-!
# Sha256RotationAndFuse29Proofs

Pure-kernel Lean 4 (core library only: `BitVec`, no imports).  Every public theorem is closed by kernel evaluation
(`decide`) on concrete constants, by an explicit GF(2)-linearity lift from the 32 unit vectors, or by direct
bit-vector and natural-number arithmetic.  The `#print axioms` block at the end of the namespace reports only the
standard Lean axioms.

## Part A: cyclic rotation by one position (`b = 30 -> b = 31`)

* `rotl1 x = x + x + (x >>> 31)` and `rotl1 y - rotl1 x = 2 * (y - x) + (msb y - msb x)`: the modular difference
  doubles exactly when the top bits agree.
* The exact defect of rotation against the message-schedule maps, for ALL words `x`:
  `sigma1 (rotl1 x) ^^^ rotl1 (sigma1 x) = [x_9] * 1 ^^^ [x_31] * 2^22` (the `>>> 10` truncation is the only way
  rotation breaks `sigma1`), and `sigma0 (rotl1 x) ^^^ rotl1 (sigma0 x) = [x_2] * 1 ^^^ [x_31] * 2^29`;
  `Sigma0` and `Sigma1` commute with `rotl1` exactly; each of `sigma0, sigma1` commutes iff its two defect bits are
  clear.
* Signed-digit rows `(p, n)` (value `p - n`) of Table 23 (`b = 30`, right minus left) against the `b = 31` core
  differences.  The seven words `W8, W9, W10, W16, W17, W24, W26` transport exactly (`2 * dW_T23 = dW_core`); the
  four words `W8, W10, W17, W26` collapse their `+-2^30` digit onto the self-inverse top digit `0x80000000`.
  `W11` and `W12` do NOT transport (the residuals `0xdff81100` and `-2^13` are proved), and `W11` is the only row
  whose support meets the `sigma` defect bits 2 and 9.  The `W26` constant used for the core is the skeleton value
  `0x80000000`, forced by the closure `dW17 + dW26 = 0`; the partial `b = 31` witness (checked only through step 18)
  carries an incidental `dW26 = 0x00030000`, which is not used here.

## Part B: FUSE-29 (`R = 42`) kernels under a zero-carry cost model

* `DK1 = 0x01fc0fc0 = rotl1 DK0 = 2 * DK0` with `DK0 = 0x00fe07e0 = +2^24 - 2^17 + 2^11 - 2^5`.
* The model `dW11 = DK - ds0(W12)` with `ds0(W12)` one of the eight zero-carry values `+-2^27 +- 2^25 +- 2^17`.  For
  the `rot = 1` kernel the branches `0x09fe0000` and `0xf9fe0000` give `dW11 = 0xf7fe0fc0` and `0x07fe0fc0`: both are
  non-adjacent forms with the digit-position mask `0x08021040`, whose `sigma0` image `0x05004428` has weight 6 (three
  cancellations, at positions 9, 20, 31).  The `rot = 0` kernel gives `dW11 = 0xfb0007e0` with mask `0x05000820`
  and a `sigma0` image `0x42a20054` of weight 8 (two cancellations).
* The proxy cost (non-adjacent digits plus weight of the `sigma0` image) of all eight branches is tabulated for both
  kernels; the cheapest `rot = 1` branches cost 10, the cheapest `rot = 0` branches cost 12.

## Part C: seam analysis of the rejoin mask `0x01060860`

* For every mask and rotation, rotating by `r` puts bits 31 and 0 of the result in the mask exactly when the mask has
  the cyclically adjacent pair at `31 - r % 32`.  For the hw-6 rejoin mask (bits `{5, 6, 11, 17, 18, 24}`) and its
  `Sigma1` image `0x0f0008e0` (bits `{5, 6, 7, 11, 24, 25, 26, 27}`) the broken rotations are exactly
  `{5, 6, 7, 14, 25, 26}`: 12 of the 64 `(rotation, sign)` rows are broken and 52 are wrap-free.
* An exact carry-chain criterion for an additive kick `d` to produce the XOR difference `m` (`(e + d) ^^^ e = m` for
  some `e`).  With it, for the digit-rotated kernels the pair-level realisation fails for exactly `rot` in
  `{14, 26}` (4 rows, by a low-bit obstruction); the other 60 rows are realised.

## Part D: counting over-constraint of the `R = 42` fixed-base core

* 11 fixed words of 16 leave 5 free words, 160 bits, against 256 state bits: `2^160 < 2^256`.  No map from 160 bits
  to 256 bits is onto, and any list of distinct reachable targets has at most `2^160` entries.

## Part E: branch-free outer driver of the v8.7 engine

* The three ternary returns become `select32`; its mask-blend and XOR-mux forms equal the ternary for all inputs; the
  8-way mux tree reads slot `4 * b2 + 2 * b1 + b0`.  `add256` adds modulo `2^256`, `uorder256_lt` is the numeric
  order, and the outer window loop runs exactly `G` windows for a bound `G` (`0x44ce5d3cfa52a926` for the locked bound).

## What is NOT proved

* The exact enumeration counts of the full 32-bit `dW11` sweep are not reproduced; only the proxy cost model is
  evaluated.  The proxy has two cheapest branches for `rot = 0` (`0x05fe0000` and `0xf5fe0000`), so the proxy alone
  does not show that `rot = 0` has a single best branch.
* The dynamic-programming counts behind "52 of 64 rows wrap-free" are not reproduced; only the seam criterion, the
  list of broken rotations and the pair-level realisability are.  For `rot` in `{5, 6, 7, 25}` the breakage is the seam
  split of the `Sigma1` image; no impossibility is claimed for them.
* Part D is a counting bound on reachable targets for arbitrary maps; it does not decide any particular structured
  system of equations.
* Part E models one-bit flags as `Bool` and proves the arithmetic of the select, the counter and the comparison, not
  the body of a search window.

Credits: Dariia Porechna (`@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`; the `b = 31`
Double-Claw line of work), Devon Jonte (`b = 30 -> b = 31` insight and BLAKE3 work), Li et al. (ePrint 2026/1120;
Table 23), Lamb (`@lamb356`), Cyberaxe (`@Jbenisek`), and `@omergoldz` (BLAKE3 work).
-/
namespace Sha256RotationAndFuse29Proofs

/-- A 32-bit word. -/
abbrev W32 := BitVec 32

/-- Rotation to the right. -/
def rotr (x : W32) (n : Nat) : W32 := x.rotateRight n
/-- Rotation by one position toward the high end (cyclic). -/
def rotl1 (x : W32) : W32 := x.rotateLeft 1
/-- The SHA-256 message-schedule function `sigma0`. -/
def sigma0 (x : W32) : W32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
/-- The SHA-256 message-schedule function `sigma1`. -/
def sigma1 (x : W32) : W32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
/-- The SHA-256 round function `Sigma0`. -/
def Sigma0 (x : W32) : W32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
/-- The SHA-256 round function `Sigma1`. -/
def Sigma1 (x : W32) : W32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

private theorem rotr_xor (x y : W32) (n : Nat) : rotr (x ^^^ y) n = rotr x n ^^^ rotr y n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rotr, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  by_cases h : i < 32 - n % 32 <;> simp [h, hi]

private theorem rotl1_xor (x y : W32) : rotl1 (x ^^^ y) = rotl1 x ^^^ rotl1 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rotl1, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor]
  by_cases h : i < 1 % 32 <;> simp [h, hi]

private theorem rotl1_and (x y : W32) : rotl1 (x &&& y) = rotl1 x &&& rotl1 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rotl1, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_and]
  by_cases h : i < 1 % 32 <;> simp [h, hi]

private theorem rotl1_zero : rotl1 0#32 = 0#32 := by decide

private theorem sigma0_xor (x y : W32) : sigma0 (x ^^^ y) = sigma0 x ^^^ sigma0 y := by
  simp only [sigma0, rotr_xor, BitVec.ushiftRight_xor_distrib]; ac_rfl
private theorem sigma1_xor (x y : W32) : sigma1 (x ^^^ y) = sigma1 x ^^^ sigma1 y := by
  simp only [sigma1, rotr_xor, BitVec.ushiftRight_xor_distrib]; ac_rfl
private theorem Sigma0_xor (x y : W32) : Sigma0 (x ^^^ y) = Sigma0 x ^^^ Sigma0 y := by
  simp only [Sigma0, rotr_xor]; ac_rfl
private theorem Sigma1_xor (x y : W32) : Sigma1 (x ^^^ y) = Sigma1 x ^^^ Sigma1 y := by
  simp only [Sigma1, rotr_xor]; ac_rfl

-- GF(2) linearity lift: two xor-linear maps that agree on the 32 unit vectors agree everywhere.
private def lowBits (x : W32) : Nat → W32
  | 0 => 0#32
  | n + 1 => lowBits x n ^^^ (if x.getLsbD n then BitVec.twoPow 32 n else 0#32)

private theorem lowBits_getLsbD (x : W32) (n i : Nat) :
    (lowBits x n).getLsbD i = (decide (i < n) && decide (i < 32) && x.getLsbD i) := by
  induction n with
  | zero => simp [lowBits]
  | succ n ih =>
    simp only [lowBits, BitVec.getLsbD_xor, ih]
    by_cases hx : x.getLsbD n = true
    · by_cases h1 : i < n
      · have hne : n ≠ i := by omega
        simp [hx, BitVec.getLsbD_twoPow, h1, hne, show i < n + 1 by omega]
      · by_cases h2 : i = n
        · subst h2; simp [hx, BitVec.getLsbD_twoPow]
        · have h3 : ¬ i < n + 1 := by omega
          have h4 : n ≠ i := fun h => h2 h.symm
          simp [hx, BitVec.getLsbD_twoPow, h1, h3, h4]
    · have hxf : x.getLsbD n = false := Bool.eq_false_iff.mpr hx
      by_cases h1 : i < n
      · simp [hxf, h1, show i < n + 1 by omega]
      · by_cases h2 : i = n
        · subst h2; simp [hxf]
        · have h3 : ¬ i < n + 1 := by omega
          simp [hxf, h1, h3]

private theorem lowBits_32 (x : W32) : lowBits x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [lowBits_getLsbD]
  simp [hi]

private theorem gf2_lin_eq_of_basis (f g : W32 → W32)
    (hf0 : f 0#32 = 0#32) (hg0 : g 0#32 = 0#32)
    (hfx : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hgx : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hbasis : ∀ i : Fin 32, f (BitVec.twoPow 32 i.val) = g (BitVec.twoPow 32 i.val)) :
    ∀ x : W32, f x = g x := by
  intro x
  rw [← lowBits_32 x]
  suffices ∀ n ≤ 32, f (lowBits x n) = g (lowBits x n) from this 32 (Nat.le_refl 32)
  intro n hn
  induction n with
  | zero => simp [lowBits, hf0, hg0]
  | succ k ih =>
    simp only [lowBits, hfx, hgx, ih (by omega)]
    by_cases hx : x.getLsbD k = true
    · simp only [hx, ↓reduceIte, hbasis ⟨k, by omega⟩]
    · simp only [Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte, hf0, hg0]

/-- bit-selected constant: `c` if bit `i` of `x` is set, else `0`. -/
def pick (x : W32) (i : Nat) (c : W32) : W32 := if x.getLsbD i then c else 0#32

private theorem pick_xor (a b : W32) (i : Nat) (c : W32) :
    pick (a ^^^ b) i c = pick a i c ^^^ pick b i c := by
  simp only [pick, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> simp

/-- Exact defect of `sigma1` against rotation by one position, for every word: bit 0 is set iff bit 9 of `x` is set,
and bit 22 is flipped iff bit 31 of `x` is set. -/
theorem sigma1_rotl1_defect (x : W32) :
    sigma1 (rotl1 x) ^^^ rotl1 (sigma1 x) = pick x 9 1#32 ^^^ pick x 31 0x00400000#32 := by
  refine gf2_lin_eq_of_basis (fun x => sigma1 (rotl1 x) ^^^ rotl1 (sigma1 x))
    (fun x => pick x 9 1#32 ^^^ pick x 31 0x00400000#32) (by decide) (by decide)
    (fun a b => ?_) (fun a b => ?_) (by decide) x
  · simp only [rotl1_xor, sigma1_xor]; ac_rfl
  · simp only [pick_xor]; ac_rfl

/-- Exact defect of `sigma0` against rotation by one position, for every word: bit 0 is set iff bit 2 of `x` is set,
and bit 29 is flipped iff bit 31 of `x` is set. -/
theorem sigma0_rotl1_defect (x : W32) :
    sigma0 (rotl1 x) ^^^ rotl1 (sigma0 x) = pick x 2 1#32 ^^^ pick x 31 0x20000000#32 := by
  refine gf2_lin_eq_of_basis (fun x => sigma0 (rotl1 x) ^^^ rotl1 (sigma0 x))
    (fun x => pick x 2 1#32 ^^^ pick x 31 0x20000000#32) (by decide) (by decide)
    (fun a b => ?_) (fun a b => ?_) (by decide) x
  · simp only [rotl1_xor, sigma0_xor]; ac_rfl
  · simp only [pick_xor]; ac_rfl

/-- `Sigma0` commutes exactly with rotation by one position (all three of its terms are rotations). -/
theorem Sigma0_rotl1 (x : W32) : Sigma0 (rotl1 x) = rotl1 (Sigma0 x) := by
  refine gf2_lin_eq_of_basis (fun x => Sigma0 (rotl1 x)) (fun x => rotl1 (Sigma0 x))
    (by decide) (by decide) (fun a b => ?_) (fun a b => ?_) (by decide) x
  · simp only [rotl1_xor, Sigma0_xor]
  · simp only [Sigma0_xor, rotl1_xor]

/-- `Sigma1` commutes exactly with rotation by one position. -/
theorem Sigma1_rotl1 (x : W32) : Sigma1 (rotl1 x) = rotl1 (Sigma1 x) := by
  refine gf2_lin_eq_of_basis (fun x => Sigma1 (rotl1 x)) (fun x => rotl1 (Sigma1 x))
    (by decide) (by decide) (fun a b => ?_) (fun a b => ?_) (by decide) x
  · simp only [rotl1_xor, Sigma1_xor]
  · simp only [Sigma1_xor, rotl1_xor]


-- ============================================================================
-- Rotation by one position is `x + x + msb x`; exact doubling of modular differences
-- ============================================================================

/-- Rotation by one position is `x + x` plus the old top bit. -/
theorem rotl1_eq_add (x : W32) : rotl1 x = x + x + (x >>> 31) := by
  have hdisj : (x <<< 1) &&& (x >>> 31) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases h0 : i = 0
    · subst h0; simp
    · have h1 : x.getLsbD (31 + i) = false := by
        apply BitVec.getLsbD_of_ge; omega
      simp [h1]
  have hshl : x <<< 1 = x + x := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
    omega
  have h := BitVec.add_eq_or_of_and_eq_zero _ _ hdisj
  rw [rotl1, BitVec.rotateLeft_def]
  simp only [show (1 : Nat) % 32 = 1 from rfl, show 32 - 1 % 32 = 31 from rfl]
  rw [← h, hshl]

private theorem two_mul_eq_add (z : W32) : 2#32 * z = z + z := by
  apply BitVec.eq_of_toNat_eq
  have hz := z.isLt
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The exact error term of rotation on modular differences:
`rotl1 y - rotl1 x = 2 * (y - x) + (msb y - msb x)`. -/
theorem rotl1_sub_rotl1 (x y : W32) :
    rotl1 y - rotl1 x = 2#32 * (y - x) + ((y >>> 31) - (x >>> 31)) := by
  rw [rotl1_eq_add, rotl1_eq_add, two_mul_eq_add]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have hx31 : (x >>> 31).toNat < 2 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hy31 : (y >>> 31).toNat < 2 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

private theorem ushr31_eq_of_msb_eq (x y : W32) (h : y.getLsbD 31 = x.getLsbD 31) :
    (y >>> 31) = (x >>> 31) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  by_cases h0 : i = 0
  · subst h0; simpa using h
  · have h1 : x.getLsbD (31 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have h2 : y.getLsbD (31 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    rw [h1, h2]

/-- If the top bit of two words agrees, rotation by one position doubles their modular difference exactly. -/
theorem rotl1_double_of_msb_eq (x y : W32) (h : y.getLsbD 31 = x.getLsbD 31) :
    rotl1 y - rotl1 x = 2#32 * (y - x) := by
  rw [rotl1_sub_rotl1, ushr31_eq_of_msb_eq x y h]
  simp

-- ============================================================================
-- Signed-digit difference rows and their exact transport under rotation by one position
-- ============================================================================

private theorem xor_eq_add_of_and_eq_zero (a b : W32) (h : a &&& b = 0#32) : a ^^^ b = a + b := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h' := congrArg (fun z => z.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

private theorem xor_eq_sub_of_subset (y n : W32) (h : y &&& n = n) : y ^^^ n = y - n := by
  have h1 : (y ^^^ n) &&& n = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h' := congrArg (fun z => z.getLsbD i) h
    simp only [BitVec.getLsbD_and] at h'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases hy : y.getLsbD i <;> cases hn : n.getLsbD i <;> simp_all
  have h2 : y = (y ^^^ n) + n := by
    rw [← xor_eq_add_of_and_eq_zero _ _ h1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have h3 : y - n = ((y ^^^ n) + n) - n := by rw [← h2]
  rw [h3, BitVec.add_sub_cancel]

/-- A signed-digit difference row: `p` marks bits that go `0 -> 1`, `n` marks bits that go `1 -> 0`. -/
structure Row where
  p : W32
  n : W32
deriving DecidableEq

/-- The modular difference of a row. -/
def Row.val (r : Row) : W32 := r.p - r.n

/-- The row rotated by one position (every digit moves one position up, the top digit wraps to bit 0). -/
def Row.rot1 (r : Row) : Row := ⟨rotl1 r.p, rotl1 r.n⟩

/-- `x` fits the row: `p` marks bits that are clear in `x`, `n` marks bits that are set in `x`, and `p`, `n` are disjoint. -/
def Row.valid (r : Row) (x : W32) : Prop :=
  x &&& r.p = 0#32 ∧ x &&& r.n = r.n ∧ r.p &&& r.n = 0#32

/-- The word reached from `x` by applying the row. -/
def Row.apply (r : Row) (x : W32) : W32 := (x ^^^ r.p) ^^^ r.n

/-- Pair-level meaning of a row: if `x` fits the row, the modular difference `apply x - x` is `p - n`. -/
theorem Row.apply_sub (r : Row) (x : W32) (h : r.valid x) : r.apply x - x = r.val := by
  obtain ⟨hp, hn, hd⟩ := h
  have hpx : x &&& r.p = 0#32 := hp
  have hsub : (x ^^^ r.p) &&& r.n = r.n := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun z => z.getLsbD i) hn
    have h2 := congrArg (fun z => z.getLsbD i) hd
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h1 h2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases hx : x.getLsbD i <;> cases hq : r.p.getLsbD i <;> cases hm : r.n.getLsbD i <;> simp_all
  rw [Row.apply, xor_eq_sub_of_subset _ _ hsub, xor_eq_add_of_and_eq_zero _ _ hpx, Row.val]
  bv_omega

/-- Rotation by one position maps a row that `x` fits to a row that the rotated word fits. -/
theorem Row.valid_rot1 (r : Row) (x : W32) (h : r.valid x) : r.rot1.valid (rotl1 x) := by
  obtain ⟨hp, hn, hd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [Row.rot1]; rw [← rotl1_and, hp, rotl1_zero]
  · simp only [Row.rot1]; rw [← rotl1_and, hn]
  · simp only [Row.rot1]; rw [← rotl1_and, hd, rotl1_zero]

/-- Applying the rotated row to the rotated word is the rotation of applying the row. -/
theorem Row.apply_rot1 (r : Row) (x : W32) : r.rot1.apply (rotl1 x) = rotl1 (r.apply x) := by
  simp only [Row.rot1, Row.apply, rotl1_xor]

/-- The top bit is untouched by a row whose digits avoid bit 31. -/
theorem Row.apply_msb (r : Row) (x : W32) (hp : r.p.getLsbD 31 = false) (hn : r.n.getLsbD 31 = false) :
    (r.apply x).getLsbD 31 = x.getLsbD 31 := by
  simp only [Row.apply, BitVec.getLsbD_xor, hp, hn]
  simp

/-- A row with bit 31 clear in both masks has its value exactly doubled by rotation by one position. -/
theorem Row.rot1_val_of_msb_clear (r : Row) (hp : r.p.getLsbD 31 = false) (hn : r.n.getLsbD 31 = false) :
    r.rot1.val = 2#32 * r.val := by
  have h := rotl1_double_of_msb_eq r.n r.p (by rw [hp, hn])
  simpa [Row.rot1, Row.val] using h

/-- Exact transport of a realized difference: if `x` fits a row with bit 31 clear, then rotating both
`x` and `apply x` by one position doubles their modular difference, and the rotated pair realizes the rotated row. -/
theorem Row.transport (r : Row) (x : W32) (h : r.valid x)
    (hp : r.p.getLsbD 31 = false) (hn : r.n.getLsbD 31 = false) :
    rotl1 (r.apply x) - rotl1 x = 2#32 * (r.apply x - x) ∧
    rotl1 (r.apply x) - rotl1 x = r.rot1.val ∧
    r.rot1.valid (rotl1 x) := by
  refine ⟨?_, ?_, Row.valid_rot1 r x h⟩
  · exact rotl1_double_of_msb_eq x (r.apply x) (Row.apply_msb r x hp hn)
  · rw [← Row.apply_rot1, Row.apply_sub _ _ (Row.valid_rot1 r x h)]

/-- `sigma1` commutes with rotation by one position exactly on the words with bits 9 and 31 clear
(and only there); the failure is the two-bit defect of `sigma1_rotl1_defect`. -/
theorem sigma1_rotl1_comm_iff (x : W32) :
    sigma1 (rotl1 x) = rotl1 (sigma1 x) ↔ (x.getLsbD 9 = false ∧ x.getLsbD 31 = false) := by
  have h := sigma1_rotl1_defect x
  constructor
  · intro heq
    rw [heq, BitVec.xor_self] at h
    cases h9 : x.getLsbD 9 <;> cases h31 : x.getLsbD 31
    · exact ⟨rfl, rfl⟩
    · exfalso; simp only [pick, h9, h31] at h; exact absurd h (by decide)
    · exfalso; simp only [pick, h9, h31] at h; exact absurd h (by decide)
    · exfalso; simp only [pick, h9, h31] at h; exact absurd h (by decide)
  · rintro ⟨h9, h31⟩
    simp only [pick, h9, h31] at h
    simpa using h

/-- `sigma0` commutes with rotation by one position exactly on the words with bits 2 and 31 clear (and only there). -/
theorem sigma0_rotl1_comm_iff (x : W32) :
    sigma0 (rotl1 x) = rotl1 (sigma0 x) ↔ (x.getLsbD 2 = false ∧ x.getLsbD 31 = false) := by
  have h := sigma0_rotl1_defect x
  constructor
  · intro heq
    rw [heq, BitVec.xor_self] at h
    cases h2 : x.getLsbD 2 <;> cases h31 : x.getLsbD 31
    · exact ⟨rfl, rfl⟩
    · exfalso; simp only [pick, h2, h31] at h; exact absurd h (by decide)
    · exfalso; simp only [pick, h2, h31] at h; exact absurd h (by decide)
    · exfalso; simp only [pick, h2, h31] at h; exact absurd h (by decide)
  · rintro ⟨h2, h31⟩
    simp only [pick, h2, h31] at h
    simpa using h

-- ============================================================================
-- Table 23 (`b = 30`) to the `b = 31` core: seven words transport exactly, `W11` and `W12` do not
-- ============================================================================

/-- Table 23 signed-digit rows (right minus left); `p` = `u` digits, `n` = `n` digits. -/
def t23W8  : Row := ⟨0x40000000#32, 0x00000000#32⟩
def t23W9  : Row := ⟨0x00001000#32, 0x08800000#32⟩
def t23W10 : Row := ⟨0x00000000#32, 0x40000000#32⟩
def t23W11 : Row := ⟨0x06020004#32, 0x00002330#32⟩
def t23W12 : Row := ⟨0x00000000#32, 0x00101800#32⟩
def t23W16 : Row := t23W9
def t23W17 : Row := t23W10
def t23W24 : Row := ⟨0x03010000#32, 0x00000000#32⟩
def t23W26 : Row := t23W8

/-- Modular message differences of the `b = 31` core (the skeleton value for `W26`, see the module header). -/
def v81W8  : W32 := 0x80000000#32
def v81W9  : W32 := 0xef002000#32
def v81W10 : W32 := 0x80000000#32
def v81W11 : W32 := 0xebfbcaa8#32
def v81W12 : W32 := 0xffdfb000#32
def v81W16 : W32 := 0xef002000#32
def v81W17 : W32 := 0x80000000#32
def v81W24 : W32 := 0x06020000#32
def v81W26 : W32 := 0x80000000#32

/-- The row has bit 31 clear in both masks, and its rotation has value `v`, which is twice its own value. -/
def Transports (t : Row) (v : W32) : Prop :=
  t.p.getLsbD 31 = false ∧ t.n.getLsbD 31 = false ∧ t.rot1.val = v ∧ v = 2#32 * t.val

instance (t : Row) (v : W32) : Decidable (Transports t v) := by
  unfold Transports; infer_instance

/-- The values `p - n` of the nine Table 23 rows. -/
theorem t23_row_values :
    t23W8.val = 0x40000000#32 ∧ t23W9.val = 0xf7801000#32 ∧ t23W10.val = 0xc0000000#32 ∧
    t23W11.val = 0x0601dcd4#32 ∧ t23W12.val = 0xffefe800#32 ∧ t23W16.val = 0xf7801000#32 ∧
    t23W17.val = 0xc0000000#32 ∧ t23W24.val = 0x03010000#32 ∧ t23W26.val = 0x40000000#32 := by
  decide

/-- Exact transport of seven message-schedule differences from `b = 30` to `b = 31`:
`W8, W9, W10, W16, W17, W24, W26` rotate to the `b = 31` differences, and each rotated value is twice the old one. -/
theorem cyclic_transport_seven_words :
    Transports t23W8 v81W8 ∧ Transports t23W9 v81W9 ∧ Transports t23W10 v81W10 ∧
    Transports t23W16 v81W16 ∧ Transports t23W17 v81W17 ∧ Transports t23W24 v81W24 ∧
    Transports t23W26 v81W26 := by
  decide

/-- The four words whose Table 23 difference is `+-2^30` land on the self-inverse top-bit difference
`0x80000000`: the sign of the digit disappears, since `-2^31 = 2^31` modulo `2^32`. -/
theorem msb_collapse_four_words :
    (t23W8.rot1.p = 0x80000000#32 ∧ t23W8.rot1.n = 0#32) ∧
    (t23W26.rot1.p = 0x80000000#32 ∧ t23W26.rot1.n = 0#32) ∧
    (t23W10.rot1.p = 0#32 ∧ t23W10.rot1.n = 0x80000000#32) ∧
    (t23W17.rot1.p = 0#32 ∧ t23W17.rot1.n = 0x80000000#32) ∧
    t23W8.rot1.val = 0x80000000#32 ∧ t23W26.rot1.val = 0x80000000#32 ∧
    t23W10.rot1.val = 0x80000000#32 ∧ t23W17.rot1.val = 0x80000000#32 ∧
    (-(0x80000000#32 : W32) = 0x80000000#32) ∧ (0x80000000#32 + 0x80000000#32 : W32) = 0#32 := by
  decide

/-- Flipping the top bit changes the value by exactly `2^31` modulo `2^32`, for every word (see `msb_add_eq_xor`). -/
theorem msb_flip_diff (x : W32) : (x ^^^ 0x80000000#32) - x = 0x80000000#32 := by
  by_cases h : x.getLsbD 31 = true
  · have hs : x &&& 0x80000000#32 = 0x80000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases hi31 : i = 31
      · subst hi31; simp [h]
      · have : (0x80000000#32).getLsbD i = false := by
          revert i; decide
        simp [this]
    rw [xor_eq_sub_of_subset x _ hs]
    bv_omega
  · have hf : x.getLsbD 31 = false := by simpa using h
    have hs : x &&& 0x80000000#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi31 : i = 31
      · subst hi31; rw [hf]; simp
      · have : (0x80000000#32).getLsbD i = false := by
          revert i; decide
        simp [this]
    rw [xor_eq_add_of_and_eq_zero x _ hs]
    bv_omega

/-- The closure relation `dW17 + dW26 = 0` holds for Table 23 and for the `b = 31` skeleton; doubling preserves it. -/
theorem w17_w26_closure :
    t23W17.val + t23W26.val = 0#32 ∧ v81W17 + v81W26 = 0#32 := by
  decide

/-- `W11` and `W12` do NOT transport: twice the Table 23 value differs from the `b = 31` value by exactly
`0xdff81100` (`W11`) and `-2^13` (`W12`). -/
theorem w11_w12_do_not_transport :
    (2#32 * t23W11.val ≠ v81W11 ∧ v81W11 - 2#32 * t23W11.val = 0xdff81100#32) ∧
    (2#32 * t23W12.val ≠ v81W12 ∧ v81W12 - 2#32 * t23W12.val = 0xffffe000#32 ∧
      0xffffe000#32 = -(0x00002000#32 : W32)) := by
  decide

/-- The XOR support of a row. -/
def Row.support (r : Row) : W32 := r.p ||| r.n

/-- Zero-carry `sigma` transport: the nine Table 23 supports; `sigma0` and `sigma1` commute with rotation by one
position on every one of them except `W11`, whose support contains bit 2 and bit 9. -/
theorem zero_carry_sigma_transport_table :
    (List.all [t23W8, t23W9, t23W10, t23W12, t23W16, t23W17, t23W24, t23W26] (fun t =>
      decide (sigma0 (rotl1 t.support) = rotl1 (sigma0 t.support) ∧
              sigma1 (rotl1 t.support) = rotl1 (sigma1 t.support)))) = true ∧
    (sigma0 (rotl1 t23W11.support) ≠ rotl1 (sigma0 t23W11.support) ∧
     sigma1 (rotl1 t23W11.support) ≠ rotl1 (sigma1 t23W11.support)) ∧
    t23W11.support = 0x06022334#32 := by
  decide

/-- The only Table 23 rows with bit 2 or bit 9 in their support are the `W11` row (bits 2 and 9). -/
theorem defect_bits_only_in_w11 :
    (List.all [t23W8, t23W9, t23W10, t23W12, t23W16, t23W17, t23W24, t23W26] (fun t =>
      !(t.support.getLsbD 2) && !(t.support.getLsbD 9) && !(t.support.getLsbD 31))) = true ∧
    (t23W11.support.getLsbD 2 = true ∧ t23W11.support.getLsbD 9 = true) := by
  decide

-- ============================================================================
-- FUSE-29 (`R = 42`): the `rot = 1` kick kernel against the `rot = 0` kernel (zero-carry cost model)
-- ============================================================================

/-- Hamming weight of a 32-bit word. -/
def hw (x : W32) : Nat := (List.range 32).countP (fun i => x.getLsbD i)

/-- Positions (increasing) of the set bits of a mask. -/
def bitsOf (m : W32) : List Nat := (List.range 32).filter (fun i => m.getLsbD i)

/-- Non-adjacent form of an integer, least significant digit first (Reitwiesner), with a fuel bound. -/
def nafDigits : Nat → Int → List Int
  | 0, _ => []
  | fuel + 1, v =>
    if v = 0 then []
    else if v % 2 = 0 then 0 :: nafDigits fuel (v / 2)
    else
      let z : Int := 2 - v % 4
      z :: nafDigits fuel ((v - z) / 2)

/-- Collect the positions of the `+1` digits and of the `-1` digits of a digit list into two masks. -/
def digitMasks : List Int → Nat → W32 → W32 → W32 × W32
  | [], _, p, n => (p, n)
  | d :: ds, i, p, n =>
    if d = 1 then digitMasks ds (i + 1) (p ||| BitVec.twoPow 32 i) n
    else if d = -1 then digitMasks ds (i + 1) p (n ||| BitVec.twoPow 32 i)
    else digitMasks ds (i + 1) p n

/-- The non-adjacent signed-digit row of the signed value of a 32-bit word. -/
def nafRow (w : W32) : Row :=
  ⟨(digitMasks (nafDigits 34 w.toInt) 0 0#32 0#32).1, (digitMasks (nafDigits 34 w.toInt) 0 0#32 0#32).2⟩

/-- Number of nonzero digits of the non-adjacent form. -/
def nafWeight (w : W32) : Nat := hw (nafRow w).support

/-- XOR support (digit positions) of the non-adjacent form. -/
def nafSupport (w : W32) : W32 := (nafRow w).support

/-- Zero-carry cost of a `dW[11]` value: digits of its non-adjacent form plus the weight of the `sigma0` image
of the digit-position mask. -/
def zcCost (w : W32) : Nat := nafWeight w + hw (sigma0 (nafSupport w))

/-- A row is a non-adjacent representation of `w`: value `w`, disjoint masks, no two adjacent digit positions. -/
def NafOf (w : W32) : Prop :=
  (nafRow w).val = w ∧ (nafRow w).p &&& (nafRow w).n = 0#32 ∧
    (nafRow w).support &&& ((nafRow w).support <<< 1) = 0#32

instance (w : W32) : Decidable (NafOf w) := by unfold NafOf; infer_instance

/-- Kick kernels: `DK0` (CyberAxe's `rot = 0` kernel) and `DK1` (the `rot = 1` kernel). -/
def DK0 : W32 := 0x00fe07e0#32
def DK1 : W32 := 0x01fc0fc0#32

/-- The `rot = 1` kernel is both the one-position rotation and the doubling of the `rot = 0` kernel, and both are
the stated four-digit signed sums. -/
theorem fuse29_kernel_rot1 :
    DK1 = rotl1 DK0 ∧ DK1 = 2#32 * DK0 ∧
    DK0 = BitVec.twoPow 32 24 - BitVec.twoPow 32 17 + BitVec.twoPow 32 11 - BitVec.twoPow 32 5 ∧
    DK1 = BitVec.twoPow 32 25 - BitVec.twoPow 32 18 + BitVec.twoPow 32 12 - BitVec.twoPow 32 6 := by
  decide

/-- Signed power of two: `+2^k` (sign `true`) or `-2^k`. -/
def sgnPow (s : Bool) (k : Nat) : W32 := if s then BitVec.twoPow 32 k else -(BitVec.twoPow 32 k)

/-- The eight zero-carry values `+-2^27 +- 2^25 +- 2^17` of `ds0(W[12])`. -/
def ds0Branch (a b c : Bool) : W32 := sgnPow a 27 + sgnPow b 25 + sgnPow c 17

/-- Model equation behind the kernel table: `dW[11] = DK - ds0(W[12])`. -/
def dW11Of (DK : W32) (a b c : Bool) : W32 := DK - ds0Branch a b c

/-- The eight sign choices of `ds0(W12)`, in the order used by the cost tables. -/
def branches : List (Bool × Bool × Bool) :=
  [(true, true, true), (true, true, false), (true, false, true), (true, false, false),
   (false, true, true), (false, true, false), (false, false, true), (false, false, false)]

/-- Branch values and the resulting `dW11` of the two cheapest `rot = 1` branches and of the `0x05fe0000`
`rot = 0` branch. -/
theorem fuse29_branch_values :
    ds0Branch true true false = 0x09fe0000#32 ∧ ds0Branch false true false = 0xf9fe0000#32 ∧
    ds0Branch true false false = 0x05fe0000#32 ∧
    dW11Of DK1 true true false = 0xf7fe0fc0#32 ∧ dW11Of DK1 false true false = 0x07fe0fc0#32 ∧
    dW11Of DK0 true false false = 0xfb0007e0#32 := by
  decide

/-- Reproduces the `dW[11]` column of the kernel table of the `R = 42` sweep for five `(rot, sign)` rows. -/
theorem fuse29_table_dW11_rows :
    (0x01fc0fc0#32 - 0x09fe0000#32 = 0xf7fe0fc0#32) ∧
    (0xfe03f040#32 - 0x06020000#32 = 0xf801f040#32) ∧
    (0x00fe07e0#32 - 0x05fe0000#32 = 0xfb0007e0#32) ∧
    (0x007f03f0#32 - 0x09fe0000#32 = 0xf68103f0#32) ∧
    (0xe07e0010#32 - 0x09fe0000#32 = 0xd6800010#32) := by
  decide

/-- The digit cancellation behind the `rot = 1` advantage: `+2^25` cancels against `ds0`, `-2^18 + 2^17 = -2^17`, so
`dW[11] = -2^27 - 2^17 + 2^12 - 2^6` (four digits). -/
theorem fuse29_rot1_digit_cancellation :
    DK1 - ds0Branch true true false =
      -(BitVec.twoPow 32 27) - BitVec.twoPow 32 17 + BitVec.twoPow 32 12 - BitVec.twoPow 32 6 ∧
    DK1 - ds0Branch false true false =
      BitVec.twoPow 32 27 - BitVec.twoPow 32 17 + BitVec.twoPow 32 12 - BitVec.twoPow 32 6 ∧
    DK0 - ds0Branch true false false =
      -(BitVec.twoPow 32 26) - BitVec.twoPow 32 24 + BitVec.twoPow 32 11 - BitVec.twoPow 32 5 := by
  decide

/-- The three `dW[11]` values are non-adjacent forms with the listed rows, and the two `rot = 1` branches share
one digit-position mask (they differ only in the sign of the `2^27` digit). -/
theorem fuse29_naf_rows :
    NafOf 0xf7fe0fc0#32 ∧ NafOf 0x07fe0fc0#32 ∧ NafOf 0xfb0007e0#32 ∧
    nafRow 0xf7fe0fc0#32 = ⟨0x00001000#32, 0x08020040#32⟩ ∧
    nafRow 0x07fe0fc0#32 = ⟨0x08001000#32, 0x00020040#32⟩ ∧
    nafRow 0xfb0007e0#32 = ⟨0x00000800#32, 0x05000020#32⟩ ∧
    nafSupport 0xf7fe0fc0#32 = 0x08021040#32 ∧ nafSupport 0x07fe0fc0#32 = 0x08021040#32 ∧
    nafSupport 0xfb0007e0#32 = 0x05000820#32 := by
  decide

/-- `sigma0` of the digit-position mask: weight 6 for `rot = 1` (bits `3, 5, 10, 14, 24, 26`), weight 8 for `rot = 0`. -/
theorem fuse29_sigma0_supports :
    sigma0 0x08021040#32 = 0x05004428#32 ∧ hw (sigma0 0x08021040#32) = 6 ∧
    sigma0 0x05000820#32 = 0x42a20054#32 ∧ hw (sigma0 0x05000820#32) = 8 ∧
    hw 0x08021040#32 = 4 ∧ hw 0x05000820#32 = 4 := by
  decide

/-- The `sigma0` images as bit sets: `{3, 5, 10, 14, 24, 26}` (weight 6) for `rot = 1` and `{2, 4, 6, 17, 21, 23, 25, 30}`
(weight 8) for `rot = 0`. -/
theorem fuse29_sigma0_support_bits :
    bitsOf (sigma0 0x08021040#32) = [3, 5, 10, 14, 24, 26] ∧
    bitsOf (sigma0 0x05000820#32) = [2, 4, 6, 17, 21, 23, 25, 30] := by
  decide

/-- Overlaps of the three `sigma0` terms (`R7`, `R18`, `>> 3`) of a mask. -/
def cancelSet (m : W32) : W32 :=
  (rotr m 7 &&& rotr m 18) ||| (rotr m 7 &&& (m >>> 3)) ||| (rotr m 18 &&& (m >>> 3))

/-- Cancellation bookkeeping: the `rot = 1` mask cancels in three positions (`9, 20, 31`), the `rot = 0` mask in two
(`8, 19`); no position is covered three times and nothing is lost to the `>> 3` truncation, so the weight of the
`sigma0` image is `12 - 2 * (number of cancellations)`. -/
theorem fuse29_sigma0_cancellations :
    cancelSet 0x08021040#32 = 0x80100200#32 ∧ hw (cancelSet 0x08021040#32) = 3 ∧
    cancelSet 0x05000820#32 = 0x00080100#32 ∧ hw (cancelSet 0x05000820#32) = 2 ∧
    (rotr 0x08021040#32 7 &&& rotr 0x08021040#32 18 &&& (0x08021040#32 >>> 3) = 0#32) ∧
    (rotr 0x05000820#32 7 &&& rotr 0x05000820#32 18 &&& (0x05000820#32 >>> 3) = 0#32) ∧
    (0x08021040#32 &&& 7#32 = 0#32) ∧ (0x05000820#32 &&& 7#32 = 0#32) ∧
    hw (sigma0 0x08021040#32) + 2 * hw (cancelSet 0x08021040#32) = 12 ∧
    hw (sigma0 0x05000820#32) + 2 * hw (cancelSet 0x05000820#32) = 12 := by
  decide

/-- Zero-carry cost of all eight `ds0(W[12])` branches (order of `branches`):
`rot = 1` has its minimum `10` at exactly the two branches `0x09fe0000` and `0xf9fe0000`; `rot = 0` has minimum `12`
at the two branches `0x05fe0000` and `0xf5fe0000`.  All other branches cost at least `14` (`rot = 1`) and `16` (`rot = 0`). -/
theorem fuse29_cost_tables :
    branches.map (fun b => zcCost (dW11Of DK1 b.1 b.2.1 b.2.2)) = [14, 10, 18, 14, 14, 10, 20, 16] ∧
    branches.map (fun b => zcCost (dW11Of DK0 b.1 b.2.1 b.2.2)) = [20, 16, 16, 12, 20, 16, 16, 12] := by
  decide

/-- Proxy costs of the cheapest `dW11` values: 10 for the two `rot = 1` values, 12 for two `rot = 0` values (the
branches `0x05fe0000` and `0xf5fe0000`). -/
theorem fuse29_zero_carry_gap :
    zcCost 0xf7fe0fc0#32 = 10 ∧ zcCost 0x07fe0fc0#32 = 10 ∧ zcCost 0xfb0007e0#32 = 12 ∧ zcCost 0x0b0007e0#32 = 12 := by
  decide

-- ============================================================================
-- Seam analysis of the hw-6 rejoin mask: which cyclic rotations break an adjacent pair?
-- ============================================================================

/-- Cyclically adjacent set-bit pairs `(i, i + 1 mod 32)` of a mask, listed by their lower position `i`. -/
def adjPairs (m : W32) : List Nat :=
  (List.range 32).filter (fun i => m.getLsbD i && m.getLsbD ((i + 1) % 32))

/-- Cyclic rotation of a mask toward the high end by `r` positions. -/
def rotlN (m : W32) (r : Nat) : W32 := m.rotateLeft r

/-- After rotating `m` by `r`, bits 31 and 0 are both set: a pair of set bits has been put astride the 31|0 seam. -/
def seamPair (m : W32) (r : Nat) : Bool := (rotlN m r).getLsbD 31 && (rotlN m r).getLsbD 0

/-- The hw-6 rejoin mask of the `R = 42` kernel table; its set bits are `{5, 6, 11, 17, 18, 24}`. -/
def Mrejoin : W32 := 0x01060860#32

/-- Positions covered by at least two of the three rotations of `Sigma1`; they cancel in the XOR. -/
def cancelSet3 (m : W32) : W32 :=
  (rotr m 6 &&& rotr m 11) ||| (rotr m 6 &&& rotr m 25) ||| (rotr m 11 &&& rotr m 25)

/-- The rotation `r` breaks the rejoin structure when it puts an adjacent pair of the rejoin mask, or of its `Sigma1`
image, across the seam. -/
def brokenRot (r : Nat) : Bool := seamPair Mrejoin r || seamPair (Sigma1 Mrejoin) r

/-- Number of linearly adjacent set-bit pairs (no wrap-around). -/
def linAdj (m : W32) : Nat := hw (m &&& (m <<< 1))

/-- Structure of the rejoin mask and of its `Sigma1` image: weights 6 and 8, five cancellations at `{0, 12, 13, 18, 31}`
(no position is covered three times, so the weight is `3 * 6 - 2 * 5`), adjacent pairs `(5,6), (17,18)` of the mask and
`(5,6), (6,7), (24,25), (25,26), (26,27)` of the image. -/
theorem rejoin_mask_structure :
    bitsOf Mrejoin = [5, 6, 11, 17, 18, 24] ∧ hw Mrejoin = 6 ∧
    Sigma1 Mrejoin = 0x0f0008e0#32 ∧ bitsOf (Sigma1 Mrejoin) = [5, 6, 7, 11, 24, 25, 26, 27] ∧
    hw (Sigma1 Mrejoin) = 8 ∧
    bitsOf (cancelSet3 Mrejoin) = [0, 12, 13, 18, 31] ∧
    (rotr Mrejoin 6 &&& rotr Mrejoin 11 &&& rotr Mrejoin 25 = 0#32) ∧
    hw (Sigma1 Mrejoin) + 2 * hw (cancelSet3 Mrejoin) = 3 * hw Mrejoin ∧
    adjPairs Mrejoin = [5, 17] ∧ adjPairs (Sigma1 Mrejoin) = [5, 6, 24, 25, 26] := by
  decide

/-- Exact seam criterion, for every mask and every rotation: rotating by `r` puts bits `31` and `0` of the result in the
mask exactly when the original mask has the cyclically adjacent pair at `31 - r % 32` and `(32 - r % 32) % 32`. -/
theorem seamPair_iff (m : W32) (r : Nat) :
    seamPair m r = (m.getLsbD (31 - r % 32) && m.getLsbD ((32 - r % 32) % 32)) := by
  have hk : r % 32 < 32 := Nat.mod_lt _ (by decide)
  simp only [seamPair, rotlN, BitVec.getLsbD_rotateLeft]
  by_cases h0 : r % 32 = 0
  · simp [h0]
  · have hpos : 0 < r % 32 := Nat.pos_of_ne_zero h0
    have h31 : ¬ (31 < r % 32) := by omega
    have e : (32 - r % 32) % 32 = 32 - r % 32 := Nat.mod_eq_of_lt (by omega)
    simp [h31, hpos, e]

/-- The seam criterion in terms of adjacent pairs: rotation `r` straddles the seam exactly when the pair at
`31 - r % 32` is one of the cyclically adjacent set-bit pairs of the mask. -/
theorem seamPair_iff_adjPair (m : W32) (r : Nat) :
    seamPair m r = true ↔ (31 - r % 32) ∈ adjPairs m := by
  have hk : r % 32 < 32 := Nat.mod_lt _ (by decide)
  have e : (31 - r % 32 + 1) % 32 = (32 - r % 32) % 32 := by omega
  rw [seamPair_iff]
  simp only [adjPairs, List.mem_filter, List.mem_range, e]
  constructor
  · intro h; exact ⟨by omega, h⟩
  · intro h; exact h.2

/-- The six broken rotations: the rejoin mask alone is split by `r = 14` and `r = 26`, its `Sigma1` image by
`r = 5, 6, 7, 25, 26`; together `r in {5, 6, 7, 14, 25, 26}`. -/
theorem rejoin_seam_sets :
    (List.range 32).filter (fun r => seamPair Mrejoin r) = [14, 26] ∧
    (List.range 32).filter (fun r => seamPair (Sigma1 Mrejoin) r) = [5, 6, 7, 25, 26] ∧
    (List.range 32).filter (fun r => brokenRot r) = [5, 6, 7, 14, 25, 26] := by
  decide

/-- Counting the `(rotation, sign)` rows: 6 broken rotations give 12 broken rows, and the other 26 rotations give 52
wrap-free rows, out of `32 * 2 = 64`. -/
theorem rejoin_broken_counts :
    ((List.range 32).filter (fun r => brokenRot r)).length = 6 ∧
    ((List.range 32).filter (fun r => !brokenRot r)).length = 26 ∧
    (6 * 2 = 12 ∧ 26 * 2 = 52 ∧ 12 + 52 = 32 * 2) := by
  decide

/-- Meaning of "wrap-free": a rotation keeps every adjacent pair of the rejoin mask and of its `Sigma1` image
adjacent in the linear sense unless it straddles the seam, in which case exactly one pair is lost. -/
theorem rejoin_rotation_adjacent_pairs :
    ∀ r, r < 32 →
      (linAdj (rotlN Mrejoin r) + (if seamPair Mrejoin r then 1 else 0) = linAdj Mrejoin ∧
       linAdj (rotlN (Sigma1 Mrejoin) r) + (if seamPair (Sigma1 Mrejoin) r then 1 else 0) =
         linAdj (Sigma1 Mrejoin)) := by
  decide

/-- `Sigma1` of the rotated rejoin mask is the rotated `Sigma1` image, for all 32 rotations, so the seam analysis of the
image is the seam analysis of the rotated image. -/
theorem rejoin_sigma1_rotation :
    ∀ r, r < 32 → Sigma1 (rotlN Mrejoin r) = rotlN (Sigma1 Mrejoin) r := by
  decide

-- ----------------------------------------------------------------------------
-- When does an additive kick produce a given XOR difference?  (carry chain, exact)
-- ----------------------------------------------------------------------------

private theorem xor_add_bit (e d : W32) (i : Nat) (hi : i < 32) :
    ((e + d) ^^^ e).getLsbD i = (d.getLsbD i ^^ BitVec.carry i e d false) := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi]
  cases e.getLsbD i <;> cases d.getLsbD i <;> cases BitVec.carry i e d false <;> rfl

/-- No carry enters bit 0: the low bit of the XOR difference of a kick is the low bit of the kick. -/
theorem add_xor_bit0 (e d : W32) : ((e + d) ^^^ e).getLsbD 0 = d.getLsbD 0 := by
  rw [xor_add_bit e d 0 (by decide), BitVec.carry_zero]
  simp

/-- The additive kick `d` is realised with XOR difference `m`: some word `e` has `(e + d) ^^^ e = m`. -/
def Realizes (d m : W32) : Prop := ∃ e : W32, (e + d) ^^^ e = m

/-- Necessary condition: a kick and the XOR difference it produces have the same low bit. -/
theorem realizes_bit0 {d m : W32} (h : Realizes d m) : d.getLsbD 0 = m.getLsbD 0 := by
  obtain ⟨e, he⟩ := h
  rw [← he, add_xor_bit0]

/-- Exact carry-chain criterion for a kick `d` to produce the XOR difference `m`: the low bits agree, and wherever
`m` has a zero at position `i < 31`, the carry out of bit `i` is forced to equal `d_i`, which constrains bit `i + 1`
of `m` and `d`. -/
theorem realizes_iff (d m : W32) :
    Realizes d m ↔ (m.getLsbD 0 = d.getLsbD 0 ∧
      ∀ i, i < 31 → m.getLsbD i = false → (m.getLsbD (i + 1) ^^ d.getLsbD (i + 1)) = d.getLsbD i) := by
  constructor
  · rintro ⟨e, he⟩
    have hbit : ∀ i, i < 32 → m.getLsbD i = (d.getLsbD i ^^ BitVec.carry i e d false) := by
      intro i hi
      rw [← he]
      exact xor_add_bit e d i hi
    refine ⟨?_, ?_⟩
    · rw [hbit 0 (by decide), BitVec.carry_zero]
      simp
    · intro i hi hm
      have h1 := hbit i (by omega)
      have h2 := hbit (i + 1) (by omega)
      rw [BitVec.carry_succ] at h2
      revert h1 h2 hm
      generalize m.getLsbD i = y
      generalize m.getLsbD (i + 1) = z
      generalize d.getLsbD i = b
      generalize d.getLsbD (i + 1) = x
      generalize e.getLsbD i = a
      generalize BitVec.carry i e d false = c
      exact (by decide : ∀ a b c x y z : Bool, y = false → y = (b ^^ c) →
        z = (x ^^ Bool.atLeastTwo a b c) → (z ^^ x) = b) a b c x y z
  · rintro ⟨h0, hstep⟩
    let E : W32 := m &&& ((m >>> 1) ^^^ (d >>> 1))
    have hEbit : ∀ i, E.getLsbD i = (m.getLsbD i && (m.getLsbD (1 + i) ^^ d.getLsbD (1 + i))) := by
      intro i
      simp only [E, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
    have hcar : ∀ i, i < 32 → BitVec.carry i E d false = (m.getLsbD i ^^ d.getLsbD i) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [BitVec.carry_zero, h0]
        simp
      | succ k ih =>
        intro hk
        have hk' : k < 31 := by omega
        have e1 : 1 + k = k + 1 := Nat.add_comm 1 k
        rw [BitVec.carry_succ, ih (by omega), hEbit k, e1]
        have hs := hstep k hk'
        revert hs
        generalize m.getLsbD k = a
        generalize d.getLsbD k = b
        generalize m.getLsbD (k + 1) = p
        generalize d.getLsbD (k + 1) = q
        exact (by decide : ∀ a b p q : Bool, (a = false → (p ^^ q) = b) →
          Bool.atLeastTwo (a && (p ^^ q)) b (a ^^ b) = (p ^^ q)) a b p q
    refine ⟨E, ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [xor_add_bit E d i hi, hcar i hi]
    cases m.getLsbD i <;> cases d.getLsbD i <;> rfl

/-- Digit rotation of the kernel: the four signed digits `+2^24 - 2^17 + 2^11 - 2^5` of `DK0` move to the positions
`(k + rot) % 32`; the sign `false` negates.  This is not a bit rotation of the value when a digit wraps. -/
def DKrot (rot : Nat) (s : Bool) : W32 :=
  let v := BitVec.twoPow 32 ((24 + rot) % 32) - BitVec.twoPow 32 ((17 + rot) % 32) +
    BitVec.twoPow 32 ((11 + rot) % 32) - BitVec.twoPow 32 ((5 + rot) % 32)
  if s then v else -v

/-- The digit-rotated kernels of the sweep reproduce the kernel table values (`rot = 0, 1, 31, 12`), and the digit
rotation differs from the bit rotation of the value for `rot = 12` (a digit wraps). -/
theorem digit_rotated_kernels :
    DKrot 0 true = DK0 ∧ DKrot 1 true = DK1 ∧ DKrot 1 false = 0xfe03f040#32 ∧
    DKrot 31 true = 0x007f03f0#32 ∧ DKrot 12 true = 0xe07e0010#32 ∧
    rotlN DK0 12 = 0xe07e000f#32 ∧ DKrot 12 true ≠ rotlN DK0 12 := by
  decide

/-- Unrotated rejoin: both signs of `DK0` produce the XOR difference `0x01060860`, with witnesses `0x00040040` (kick
`+DK0`) and `0x01020820` (kick `-DK0`). -/
theorem rejoin_realizable_unrotated :
    Realizes (DKrot 0 true) Mrejoin ∧ Realizes (DKrot 0 false) Mrejoin := by
  exact ⟨⟨0x00040040#32, by decide⟩, ⟨0x01020820#32, by decide⟩⟩

/-- Hard obstruction: for `rot = 14` and `rot = 26` and either sign, the rotated rejoin mask has its low bit set while
the digit-rotated kernel does not, so no word realises it. -/
theorem rejoin_bit0_obstruction (s : Bool) :
    ¬ Realizes (DKrot 14 s) (rotlN Mrejoin 14) ∧ ¬ Realizes (DKrot 26 s) (rotlN Mrejoin 26) := by
  have key : ∀ r, ¬ ((DKrot r s).getLsbD 0 = (rotlN Mrejoin r).getLsbD 0) →
      ¬ Realizes (DKrot r s) (rotlN Mrejoin r) := fun r h hr => h (realizes_bit0 hr)
  cases s
  · exact ⟨key 14 (by decide), key 26 (by decide)⟩
  · exact ⟨key 14 (by decide), key 26 (by decide)⟩

/-- Pair-level realisability of all 64 `(rot, sign)` rows: the rotated kernel produces the rotated rejoin mask exactly
for the 60 rows with `rot` not in `{14, 26}`.  The remaining broken rotations `{5, 6, 7, 25}` are not excluded at this
level; their breakage is the seam split of the `Sigma1` image above. -/
theorem rejoin_pair_realizability_by_rotation :
    ∀ r, r < 32 → ∀ s : Bool,
      (Realizes (DKrot r s) (rotlN Mrejoin r) ↔ (r ≠ 14 ∧ r ≠ 26)) := by
  simp only [realizes_iff]
  decide

/-- Adding the top digit `2^31` is the same as flipping bit 31, so the top digit carries nowhere. -/
theorem msb_add_eq_xor (x : W32) : x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  have h := msb_flip_diff x
  calc x + 0x80000000#32 = 0x80000000#32 + x := BitVec.add_comm _ _
    _ = ((x ^^^ 0x80000000#32) - x) + x := by rw [h]
    _ = x ^^^ 0x80000000#32 := BitVec.sub_add_cancel _ _

-- ============================================================================
-- R = 42 fixed-base core: counting over-constraint (160 free bits against 256 state bits)
-- ============================================================================

/-- Counting bound for an arbitrary map: a list of pairwise distinct values that all lie in the image of
`f : BitVec a -> BitVec b` has at most `2^a` entries. -/
theorem image_count_le {a b : Nat} (f : BitVec a → BitVec b) (L : List (BitVec b))
    (hL : L.Nodup) (hmem : ∀ y ∈ L, ∃ x, f x = y) : L.length ≤ 2 ^ a := by
  classical
  let g : BitVec b → BitVec a := fun y => if h : ∃ x, f x = y then Classical.choose h else 0#a
  have hg : ∀ y ∈ L, f (g y) = y := by
    intro y hy
    have h := hmem y hy
    simp only [g, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hnodup : (L.map g).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hL
    intro y1 y2 h1 h2 hne heq
    apply hne
    rw [← hg y1 h1, ← hg y2 h2, heq]
  have hsub : L.map g ⊆ (List.finRange (2 ^ a)).map (fun i => BitVec.ofFin i) := by
    intro x _
    rw [List.mem_map]
    exact ⟨x.toFin, List.mem_finRange _, BitVec.ofFin_toFin x⟩
  have hle := hnodup.length_le_of_subset hsub
  simpa using hle

/-- A map from fewer bits to more bits is never onto. -/
theorem not_surjective_of_lt {a b : Nat} (hab : a < b) (f : BitVec a → BitVec b) :
    ¬ Function.Surjective f := by
  intro hs
  have hnd : ((List.finRange (2 ^ b)).map (fun i => BitVec.ofFin i)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ (List.nodup_finRange (2 ^ b))
    intro i j hij heq
    exact hij (congrArg BitVec.toFin heq)
  have hcount := image_count_le f ((List.finRange (2 ^ b)).map (fun i => BitVec.ofFin i)) hnd
    (fun y _ => hs y)
  have hlen : ((List.finRange (2 ^ b)).map (fun i => BitVec.ofFin i)).length = 2 ^ b := by simp
  have hlt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
  omega

/-- The bit budget of the `R = 42` fixed-base core: 11 of 16 message words fixed leave 5 free words, that is 160 free
bits, against the 8 state words, that is 256 bits; `2^160 * 2^96 = 2^256`. -/
theorem r42_core_bit_budget :
    16 - 11 = 5 ∧ 5 * 32 = 160 ∧ 8 * 32 = 256 ∧ 160 < 256 ∧ 256 - 160 = 96 ∧
    2 ^ 160 < 2 ^ 256 ∧ 2 ^ 160 * 2 ^ 96 = 2 ^ 256 := by
  decide

/-- Counting over-constraint: no map from the 160 free bits to the 256 state bits is onto. -/
theorem r42_core_not_surjective (f : BitVec 160 → BitVec 256) : ¬ Function.Surjective f :=
  not_surjective_of_lt (by decide) f

/-- Density bound: for any map from 160 free bits to 256 state bits, any list of pairwise distinct reachable targets
`L` satisfies `|L| * 2^96 <= 2^256`, that is at most a `2^-96` fraction of the targets is reachable.  This is a bound on
reachable targets, not a statement about any particular structured system of equations. -/
theorem r42_core_target_density (f : BitVec 160 → BitVec 256) (L : List (BitVec 256))
    (hL : L.Nodup) (hmem : ∀ y ∈ L, ∃ x, f x = y) : L.length * 2 ^ 96 ≤ 2 ^ 256 := by
  have h := image_count_le f L hL hmem
  have h2 : L.length * 2 ^ 96 ≤ 2 ^ 160 * 2 ^ 96 := Nat.mul_le_mul_right _ h
  have h3 : (2 : Nat) ^ 160 * 2 ^ 96 = 2 ^ 256 := by decide
  omega

-- ============================================================================
-- Branch-free outer driver of the v8.7 engine: select32, the 8-way mux tree, add256, uorder256_lt
-- ============================================================================

/-- A 64-bit limb. -/
abbrev W64 := BitVec 64

/-- Reference semantics of the former ternary `s ? a : b` on 32-bit words (`s` is a one-bit flag). -/
def select32 (s : Bool) (a b : W32) : W32 := if s then a else b

/-- Broadcast of a one-bit flag to a full word: `0 - bit`. -/
def b32 (s : Bool) : W32 := 0#32 - (if s then 1#32 else 0#32)

/-- Mask-blend form of the select: `(a & m) | (b & ~m)` with `m = b32 s`. -/
def select32m (s : Bool) (a b : W32) : W32 := (a &&& b32 s) ||| (b &&& ~~~(b32 s))

/-- XOR-mux form of the select: `b ^ (m & (a ^ b))` with `m = b32 s`. -/
def select32x (s : Bool) (a b : W32) : W32 := b ^^^ (b32 s &&& (a ^^^ b))

private theorem b32_true : b32 true = BitVec.allOnes 32 := by decide
private theorem b32_false : b32 false = 0#32 := by decide

/-- The broadcast mask is all ones or all zeros. -/
theorem b32_values : b32 true = 0xffffffff#32 ∧ b32 false = 0#32 := by decide

private theorem select32m_eq (s : Bool) (a b : W32) : select32m s a b = select32 s a b := by
  cases s
  · simp only [select32, select32m, b32_false, BitVec.and_zero, BitVec.not_zero, BitVec.and_allOnes,
      BitVec.zero_or]
    simp
  · simp only [select32, select32m, b32_true, BitVec.and_allOnes, BitVec.not_allOnes, BitVec.and_zero,
      BitVec.or_zero]
    simp

private theorem select32x_eq (s : Bool) (a b : W32) : select32x s a b = select32 s a b := by
  cases s
  · simp only [select32, select32x, b32_false, BitVec.zero_and, BitVec.xor_zero]
    simp
  · simp only [select32, select32x, b32_true, BitVec.allOnes_and]
    simp
    rw [BitVec.xor_comm a b, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The three branch-free forms of the select agree with the ternary for every flag and every pair of words. -/
theorem select32_forms (s : Bool) (a b : W32) :
    select32m s a b = select32 s a b ∧ select32x s a b = select32 s a b :=
  ⟨select32m_eq s a b, select32x_eq s a b⟩

/-- The 8-way mux tree of the engine (`SEL8_32`):
`select32(b2, select32(b1, select32(b0, v7, v6), select32(b0, v5, v4)),
              select32(b1, select32(b0, v3, v2), select32(b0, v1, v0)))`. -/
def sel8 (b2 b1 b0 : Bool) (v : Nat → W32) : W32 :=
  select32 b2 (select32 b1 (select32 b0 (v 7) (v 6)) (select32 b0 (v 5) (v 4)))
    (select32 b1 (select32 b0 (v 3) (v 2)) (select32 b0 (v 1) (v 0)))

/-- The same tree with every select replaced by its mask-blend form. -/
def sel8m (b2 b1 b0 : Bool) (v : Nat → W32) : W32 :=
  select32m b2 (select32m b1 (select32m b0 (v 7) (v 6)) (select32m b0 (v 5) (v 4)))
    (select32m b1 (select32m b0 (v 3) (v 2)) (select32m b0 (v 1) (v 0)))

/-- The mux tree reads slot `4 * b2 + 2 * b1 + b0`, in both its ternary and its mask-blend form. -/
theorem sel8_eq_index (b2 b1 b0 : Bool) (v : Nat → W32) :
    sel8 b2 b1 b0 v = v (4 * b2.toNat + 2 * b1.toNat + b0.toNat) ∧
    sel8m b2 b1 b0 v = v (4 * b2.toNat + 2 * b1.toNat + b0.toNat) := by
  simp only [sel8m, select32m_eq]
  cases b2 <;> cases b1 <;> cases b0 <;> exact ⟨rfl, rfl⟩

/-- Return codes of the search driver. -/
def v86Found : W32 := 1#32
def v86CapAbort : W32 := 3#32

/-- The three former `STOP_IS_FOUND ? V86_FOUND : V86_CAP_ABORT` returns become one select. -/
def driverReturn (stopIsFound : Bool) : W32 := select32 stopIsFound v86Found v86CapAbort

/-- The driver returns 1 exactly when the stop flag is set and 3 otherwise; both mask forms agree. -/
theorem driver_return_cases :
    driverReturn true = 1#32 ∧ driverReturn false = 3#32 ∧
    (∀ s, driverReturn s = 1#32 ∨ driverReturn s = 3#32) ∧
    (∀ s, select32m s v86Found v86CapAbort = driverReturn s ∧
      select32x s v86Found v86CapAbort = driverReturn s) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro s; cases s
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro s
    exact select32_forms s v86Found v86CapAbort

/-- A 256-bit counter as four 64-bit limbs, least significant first. -/
structure U256 where
  w0 : W64
  w1 : W64
  w2 : W64
  w3 : W64
  deriving DecidableEq

/-- Numeric value of a 256-bit counter. -/
def U256.val (a : U256) : Nat :=
  a.w0.toNat + 2 ^ 64 * (a.w1.toNat + 2 ^ 64 * (a.w2.toNat + 2 ^ 64 * a.w3.toNat))

/-- The zero counter. -/
def U256.zero : U256 := ⟨0#64, 0#64, 0#64, 0#64⟩

/-- Carry flag `(u64)(s < a)` of a 64-bit limb addition `s = a + imm`. -/
def carryFlag (s a : W64) : W64 := if s < a then 1#64 else 0#64

/-- `add256(a, imm)`: add a 64-bit immediate and ripple the carries through four limbs. -/
def add256 (a : U256) (imm : W64) : U256 :=
  let s0 := a.w0 + imm
  let c0 := carryFlag s0 a.w0
  let s1 := a.w1 + c0
  let c1 := carryFlag s1 a.w1
  let s2 := a.w2 + c1
  let c2 := carryFlag s2 a.w2
  let s3 := a.w3 + c2
  ⟨s0, s1, s2, s3⟩

private theorem carryFlag_le (s a : W64) : (carryFlag s a).toNat ≤ 1 := by
  unfold carryFlag
  split <;> simp

private theorem limb_add (x y : W64) :
    (x + y).toNat + 2 ^ 64 * (carryFlag (x + y) x).toNat = x.toNat + y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  unfold carryFlag
  split
  · rename_i h
    rw [BitVec.lt_def, BitVec.toNat_add] at h
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  · rename_i h
    rw [BitVec.lt_def, BitVec.toNat_add] at h
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega

/-- A 256-bit counter is below `2^256`. -/
theorem U256.val_lt (a : U256) : a.val < 2 ^ 256 := by
  have h0 := a.w0.isLt
  have h1 := a.w1.isLt
  have h2 := a.w2.isLt
  have h3 := a.w3.isLt
  unfold U256.val
  omega

/-- `add256` adds the immediate to the 256-bit value, modulo `2^256`. -/
theorem add256_val (a : U256) (imm : W64) : (add256 a imm).val = (a.val + imm.toNat) % 2 ^ 256 := by
  obtain ⟨w0, w1, w2, w3⟩ := a
  have e0 := limb_add w0 imm
  have e1 := limb_add w1 (carryFlag (w0 + imm) w0)
  have e2 := limb_add w2 (carryFlag (w1 + carryFlag (w0 + imm) w0) w1)
  have e3 := limb_add w3 (carryFlag (w2 + carryFlag (w1 + carryFlag (w0 + imm) w0) w1)
    w2)
  have b0 := carryFlag_le (w0 + imm) w0
  have b1 := carryFlag_le (w1 + carryFlag (w0 + imm) w0) w1
  have b2 := carryFlag_le (w2 + carryFlag (w1 + carryFlag (w0 + imm) w0) w1) w2
  have b3 := carryFlag_le (w3 + carryFlag (w2 + carryFlag (w1 + carryFlag (w0 + imm) w0) w1) w2) w3
  have l0 := (w0 + imm).isLt
  have l1 := (w1 + carryFlag (w0 + imm) w0).isLt
  have l2 := (w2 + carryFlag (w1 + carryFlag (w0 + imm) w0) w1).isLt
  have l3 := (w3 + carryFlag (w2 + carryFlag (w1 + carryFlag (w0 + imm) w0) w1) w2).isLt
  have i0 := w0.isLt
  have i1 := w1.isLt
  have i2 := w2.isLt
  have i3 := w3.isLt
  have im := imm.isLt
  simp only [add256, U256.val]
  omega

/-- Select on one-bit flags (the `select1` of the engine). -/
def select1 (s a b : Bool) : Bool := if s then a else b

/-- `uorder256_lt(a, b)`: lexicographic comparison of the limbs from the top, with `select1` instead of branches. -/
def uorder256_lt (a b : U256) : Bool :=
  let n3 := a.w3 != b.w3
  let l3 := decide (a.w3 < b.w3)
  let n2 := a.w2 != b.w2
  let l2 := decide (a.w2 < b.w2)
  let n1 := a.w1 != b.w1
  let l1 := decide (a.w1 < b.w1)
  let l0 := decide (a.w0 < b.w0)
  select1 n3 l3 (select1 n2 l2 (select1 n1 l1 l0))

private theorem bne_toNat (x y : W64) : (x != y) = decide (x.toNat ≠ y.toNat) := by
  by_cases h : x = y
  · subst h; simp
  · have h' : x.toNat ≠ y.toNat := fun h'' => h (BitVec.eq_of_toNat_eq h'')
    simp [h, h']

private theorem lt_toNat (x y : W64) : decide (x < y) = decide (x.toNat < y.toNat) := by
  simp [BitVec.lt_def]

/-- The limb-wise lexicographic test is exactly the numeric order of the 256-bit values. -/
theorem uorder256_lt_iff (a b : U256) : uorder256_lt a b = true ↔ a.val < b.val := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  have ha0 := a0.isLt
  have ha1 := a1.isLt
  have ha2 := a2.isLt
  have ha3 := a3.isLt
  have hb0 := b0.isLt
  have hb1 := b1.isLt
  have hb2 := b2.isLt
  have hb3 := b3.isLt
  simp only [uorder256_lt, select1, bne_toNat, lt_toNat, U256.val]
  by_cases h3 : a3.toNat = b3.toNat
  · by_cases h2 : a2.toNat = b2.toNat
    · by_cases h1 : a1.toNat = b1.toNat
      · simp [h3, h2, h1] <;> omega
      · simp [h3, h2, h1] <;> omega
    · simp [h3, h2] <;> omega
  · simp [h3] <;> omega

/-- `uorder256_lt` is a strict order. -/
theorem uorder256_lt_strict_order (a b c : U256) :
    uorder256_lt a a = false ∧ (uorder256_lt a b = true → uorder256_lt b a = false) ∧
    (uorder256_lt a b = true → uorder256_lt b c = true → uorder256_lt a c = true) := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : uorder256_lt a a
    · rfl
    · have := (uorder256_lt_iff a a).mp h; omega
  · intro h
    cases h2 : uorder256_lt b a
    · rfl
    · have h1 := (uorder256_lt_iff a b).mp h
      have h3 := (uorder256_lt_iff b a).mp h2
      omega
  · intro h1 h2
    exact (uorder256_lt_iff a c).mpr (by
      have := (uorder256_lt_iff a b).mp h1
      have := (uorder256_lt_iff b c).mp h2
      omega)

/-- The window counter after `k` iterations of `win = add256(win, 1)` starting from zero. -/
def winAfter : Nat → U256
  | 0 => U256.zero
  | k + 1 => add256 (winAfter k) 1#64

/-- The counter increments by exactly one per iteration while it stays below the bound. -/
theorem winAfter_val (k : Nat) (hk : k < 2 ^ 256) : (winAfter k).val = k := by
  induction k with
  | zero => simp [winAfter, U256.zero, U256.val]
  | succ k ih =>
    have h1 : (winAfter k).val = k := ih (by omega)
    simp only [winAfter]
    rw [add256_val, h1]
    have h2 : (1#64).toNat = 1 := by decide
    rw [h2]
    exact Nat.mod_eq_of_lt (by omega)

/-- The locked outer window bound of the engine: only the lowest limb is non-zero. -/
def windowBound : U256 := ⟨0x44ce5d3cfa52a926#64, 0#64, 0#64, 0#64⟩

/-- The outer loop `while (uorder256_lt(win, G)) { ...; win = add256(win, 1); }` runs its test true on iterations
`0 .. G - 1` and false at iteration `G`, so a run without a hit executes exactly `G` windows; for the locked bound,
`G = 0x44ce5d3cfa52a926`. -/
theorem window_loop_runs_exactly (G : U256) :
    (∀ k, k < G.val → uorder256_lt (winAfter k) G = true) ∧ uorder256_lt (winAfter G.val) G = false := by
  have hG := G.val_lt
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [uorder256_lt_iff, winAfter_val k (by omega)]
    exact hk
  · cases h : uorder256_lt (winAfter G.val) G
    · rfl
    · have h1 := (uorder256_lt_iff _ _).mp h
      rw [winAfter_val G.val hG] at h1
      omega

/-- The locked bound is `0x44ce5d3cfa52a926`. -/
theorem windowBound_val : windowBound.val = 0x44ce5d3cfa52a926 := by decide

-- ============================================================================
-- Axiom report (one line per public theorem; checked by the corpus verifier)
-- ============================================================================

#print axioms sigma1_rotl1_defect
#print axioms sigma0_rotl1_defect
#print axioms Sigma0_rotl1
#print axioms Sigma1_rotl1
#print axioms rotl1_eq_add
#print axioms rotl1_sub_rotl1
#print axioms rotl1_double_of_msb_eq
#print axioms Row.apply_sub
#print axioms Row.valid_rot1
#print axioms Row.apply_rot1
#print axioms Row.apply_msb
#print axioms Row.rot1_val_of_msb_clear
#print axioms Row.transport
#print axioms sigma1_rotl1_comm_iff
#print axioms sigma0_rotl1_comm_iff
#print axioms t23_row_values
#print axioms cyclic_transport_seven_words
#print axioms msb_collapse_four_words
#print axioms msb_flip_diff
#print axioms w17_w26_closure
#print axioms w11_w12_do_not_transport
#print axioms zero_carry_sigma_transport_table
#print axioms defect_bits_only_in_w11
#print axioms fuse29_kernel_rot1
#print axioms fuse29_branch_values
#print axioms fuse29_table_dW11_rows
#print axioms fuse29_rot1_digit_cancellation
#print axioms fuse29_naf_rows
#print axioms fuse29_sigma0_supports
#print axioms fuse29_sigma0_support_bits
#print axioms fuse29_sigma0_cancellations
#print axioms fuse29_cost_tables
#print axioms fuse29_zero_carry_gap
#print axioms rejoin_mask_structure
#print axioms seamPair_iff
#print axioms seamPair_iff_adjPair
#print axioms rejoin_seam_sets
#print axioms rejoin_broken_counts
#print axioms rejoin_rotation_adjacent_pairs
#print axioms rejoin_sigma1_rotation
#print axioms add_xor_bit0
#print axioms realizes_bit0
#print axioms realizes_iff
#print axioms digit_rotated_kernels
#print axioms rejoin_realizable_unrotated
#print axioms rejoin_bit0_obstruction
#print axioms rejoin_pair_realizability_by_rotation
#print axioms msb_add_eq_xor
#print axioms image_count_le
#print axioms not_surjective_of_lt
#print axioms r42_core_bit_budget
#print axioms r42_core_not_surjective
#print axioms r42_core_target_density
#print axioms b32_values
#print axioms select32_forms
#print axioms sel8_eq_index
#print axioms driver_return_cases
#print axioms U256.val_lt
#print axioms add256_val
#print axioms uorder256_lt_iff
#print axioms uorder256_lt_strict_order
#print axioms winAfter_val
#print axioms window_loop_runs_exactly
#print axioms windowBound_val

end Sha256RotationAndFuse29Proofs
