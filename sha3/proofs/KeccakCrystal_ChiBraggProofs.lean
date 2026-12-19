/-!
Pure-kernel Lean 4.35 formalization of FIPS-202 `Keccak-f[1600]` 3D crystal dislocation,
`χ_5` nonlinear healing census, `θ`-kernel $k_y = 0$ equatorial Bragg systematic extinction,
and `ρ`/`π` double-kernel screw-dislocation Burgers-loop census.

Attribution:
  - Comparative SHA-256 `< 2^80` Double-Claw, `CH18-V5`, and `r40-003` trail structures
    credit Dariia Porechna (`@dariolina`, valid Yukon submission
    `ef0e26f8-c821-488c-9326-8eaf0b223028`).
  - Comparative BLAKE3 differential trail benchmarks credit `@omergoldz` & Devon Jonte
    (`hash-trail-atlas`).

All proofs check directly in the Lean 4.35 kernel and `zksecurity/leap` using only
standard kernel foundations (`propext`, `Classical.choice`, `Quot.sound`, or none).
-/

namespace KeccakCrystal_ChiBraggProofs

-- ============================================================================
-- Section 1: Exact `BitVec 5` `chi5` Bijectivity & Dislocation-Healing Census
-- ============================================================================

/-- Cyclic row shift bringing bit `(x + 1) mod 5` into bit `x`. -/
def rot1 (a : BitVec 5) : BitVec 5 :=
  a.rotateRight 1

/-- Cyclic row shift bringing bit `(x + 2) mod 5` into bit `x`. -/
def rot2 (a : BitVec 5) : BitVec 5 :=
  a.rotateRight 2

/-- Exact FIPS-202 5-bit nonlinear row S-box `χ_5(a) = a ⊕ ((¬rot1 a) ∧ rot2 a)`. -/
def chi5 (a : BitVec 5) : BitVec 5 :=
  a ^^^ ((~~~rot1 a) &&& rot2 a)

/-- Explicit algebraic degree-3 inverse `χ_5⁻¹` on `BitVec 5`. -/
def chi5_inv (y : BitVec 5) : BitVec 5 :=
  y ^^^ ((~~~rot1 y) &&& (rot2 y ^^^ ((~~~(y.rotateRight 3)) &&& (y.rotateRight 4))))

/-- Exact 5-bit Hamming weight of `a : BitVec 5`. -/
def popcount5 (a : BitVec 5) : Nat :=
  (if a.getLsbD 0 then 1 else 0) +
  (if a.getLsbD 1 then 1 else 0) +
  (if a.getLsbD 2 then 1 else 0) +
  (if a.getLsbD 3 then 1 else 0) +
  (if a.getLsbD 4 then 1 else 0)

private theorem chi5_inv_left_fin :
    ∀ f : Fin 32, chi5_inv (chi5 (BitVec.ofFin f)) = BitVec.ofFin f := by
  decide

private theorem chi5_inv_right_fin :
    ∀ f : Fin 32, chi5 (chi5_inv (BitVec.ofFin f)) = BitVec.ofFin f := by
  decide

/-- **Left Inverse of `χ_5`:** `chi5_inv (chi5 a) = a` for every `a : BitVec 5`. -/
theorem chi5_inv_left (a : BitVec 5) : chi5_inv (chi5 a) = a := by
  cases a with
  | ofFin f => exact chi5_inv_left_fin f

/-- **Right Inverse of `χ_5`:** `chi5 (chi5_inv y) = y` for every `y : BitVec 5`. -/
theorem chi5_inv_right (y : BitVec 5) : chi5 (chi5_inv y) = y := by
  cases y with
  | ofFin f => exact chi5_inv_right_fin f

/-- **Exact FIPS-202 Bit-Coordinate Agreement of `chi5`:**
    Bit `x` of `chi5 a` equals `a[x] ⊕ ((¬a[(x+1) mod 5]) ∧ a[(x+2) mod 5])`. -/
theorem chi5_getLsbD_spec :
    ∀ (f : Fin 32) (x : Fin 5),
      let a : BitVec 5 := BitVec.ofFin f
      (chi5 a).getLsbD x.val =
        xor (a.getLsbD x.val)
          ((!a.getLsbD ((x.val + 1) % 5)) &&
           a.getLsbD ((x.val + 2) % 5)) := by
  decide

/-- **Exact `χ_5` Bijectivity & Universal Zero-Absorption Impossibility:**
    `chi5` is injective and surjective on `BitVec 5`, and no non-zero row perturbation
    `da ≠ 0#5` ever maps to `0#5` output difference. -/
theorem chi5_bijective :
    (∀ a b : BitVec 5, chi5 a = chi5 b → a = b) ∧
    (∀ y : BitVec 5, ∃ a : BitVec 5, chi5 a = y) ∧
    (∀ a da : BitVec 5, da ≠ 0#5 → chi5 a ^^^ chi5 (a ^^^ da) ≠ 0#5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have h1 := congrArg chi5_inv hab
    rw [chi5_inv_left, chi5_inv_left] at h1
    exact h1
  · intro y
    exact ⟨chi5_inv y, chi5_inv_right y⟩
  · intro a da hda hzero
    have heq : chi5 a = chi5 (a ^^^ da) := by
      have h1 := congrArg (fun z => chi5 a ^^^ z) hzero
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at h1
      exact h1.symm
    have h2 := congrArg chi5_inv heq
    rw [chi5_inv_left, chi5_inv_left] at h2
    have h3 := congrArg (fun z => a ^^^ z) h2
    rw [BitVec.xor_self, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h3
    exact hda h3.symm

/-- Structural sum over `f : Fin 32` indexed by `n = 0..31`. -/
def sumFin32Aux (g : Fin 32 → Nat) : (n : Nat) → n ≤ 32 → Nat
  | 0, _ => 0
  | n + 1, hn => sumFin32Aux g n (by omega) + g ⟨n, hn⟩

/-- Sum `g f` across all `f : Fin 32`. -/
def sumFin32 (g : Fin 32 → Nat) : Nat :=
  sumFin32Aux g 32 (by omega)

/-- Count non-zero `(da ≠ 0#5, a)` `χ_5` transitions over `Fin 32 × Fin 32` satisfying `pred`. -/
def countChi5Transitions (pred : BitVec 5 → BitVec 5 → BitVec 5 → Bool) : Nat :=
  sumFin32 (fun fda =>
    let da := BitVec.ofFin fda
    if da == 0#5 then 0
    else sumFin32 (fun fa =>
      let a := BitVec.ofFin fa
      let dout := chi5 a ^^^ chi5 (a ^^^ da)
      if pred da a dout then 1 else 0))

/-- Exact `(inHw → outHw)` transition count across all 992 non-zero `χ_5` pairs. -/
def chi5WeightTransitionCount (inHw outHw : Nat) : Nat :=
  countChi5Transitions (fun da _ dout => (popcount5 da == inHw) && (popcount5 dout == outHw))

/-- Total non-zero `χ_5` transitions having input Hamming weight `inHw`. -/
def chi5InputWeightTotal (inHw : Nat) : Nat :=
  countChi5Transitions (fun da _ _ => popcount5 da == inHw)

/-- **Exhaustive 992-Transition Zero-Absorption Census:**
    Across all `31 × 32 = 992` non-zero `(da, a)` transitions over `Fin 32`,
    exactly `0` transitions produce `dout = 0#5`. -/
theorem chi5_992_zero_absorption_census :
    countChi5Transitions (fun _ _ _ => true) = 992 ∧
    countChi5Transitions (fun _ _ dout => dout == 0#5) = 0 := by
  decide

/-- **Exact `χ_5` `1 → 1` Self-Trapping Census (`40 / 160 = 1 / 4`):** -/
theorem chi5_census_1_to_1 :
    chi5WeightTransitionCount 1 1 = 40 ∧
    chi5InputWeightTotal 1 = 160 ∧
    40 * 4 = 160 := by
  decide

/-- **Exact `χ_5` `2 → 1` Dislocation-Healing Census (`40 / 320 = 1 / 8`):** -/
theorem chi5_census_2_to_1 :
    chi5WeightTransitionCount 2 1 = 40 ∧
    chi5InputWeightTotal 2 = 320 ∧
    40 * 8 = 320 := by
  decide

/-- **Exact `χ_5` `3 → 1` Dislocation-Healing Census (`50 / 320 = 5 / 32`):** -/
theorem chi5_census_3_to_1 :
    chi5WeightTransitionCount 3 1 = 50 ∧
    chi5InputWeightTotal 3 = 320 ∧
    50 * 32 = 5 * 320 := by
  decide

/-- **Exact `χ_5` `4 → 1` Dislocation-Healing Census (`20 / 160 = 1 / 8`):** -/
theorem chi5_census_4_to_1 :
    chi5WeightTransitionCount 4 1 = 20 ∧
    chi5InputWeightTotal 4 = 160 ∧
    20 * 8 = 160 := by
  decide

/-- **Exact `χ_5` `5 → 1` Full-Row Collapse Law (`10 / 32 = 5 / 16 > 1 / 4`):**
    For the full 5-atom row difference `da = 0b11111#5`, exactly `10` of the `32` row states
    collapse to output Hamming weight `1` (`5/16 = 31.25% > 25%`). -/
theorem chi5_census_5_to_1 :
    chi5WeightTransitionCount 5 1 = 10 ∧
    chi5InputWeightTotal 5 = 32 ∧
    sumFin32 (fun fa =>
      let a := BitVec.ofFin fa
      if popcount5 (chi5 a ^^^ chi5 (a ^^^ 0b11111#5)) == 1 then 1 else 0) = 10 ∧
    10 * 16 = 5 * 32 ∧
    10 * 4 > 32 := by
  decide

-- ============================================================================
-- Section 2: Exact `θ`-Kernel & $k_y = 0$ Equatorial Bragg Extinction Theorem
-- ============================================================================

/-- 1600-bit `Keccak-f[1600]` state `A[x][y]` as a `5 × 5` grid of `BitVec 64` `z`-lanes. -/
abbrev KeccakState := Fin 5 → Fin 5 → BitVec 64

/-- FIPS-202 column parity sheet `C[x] = A[x,0] ⊕ A[x,1] ⊕ A[x,2] ⊕ A[x,3] ⊕ A[x,4]`. -/
def thetaC (A : KeccakState) (x : Fin 5) : BitVec 64 :=
  A x 0 ^^^ A x 1 ^^^ A x 2 ^^^ A x 3 ^^^ A x 4

/-- FIPS-202 `θ`-effect lane `D[x] = C[(x + 4) mod 5] ⊕ ROTL¹(C[(x + 1) mod 5])`. -/
def thetaD (A : KeccakState) (x : Fin 5) : BitVec 64 :=
  thetaC A ⟨(x.val + 4) % 5, Nat.mod_lt _ (by omega)⟩ ^^^
    (thetaC A ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩).rotateLeft 1

/-- Exact FIPS-202 linear `θ` map on `KeccakState`. -/
def theta (A : KeccakState) : KeccakState :=
  fun x y => A x y ^^^ thetaD A x

/-- Column-parity kernel `ker(θ)`: every column-parity sheet `thetaC A x` vanishes. -/
def inKerTheta (A : KeccakState) : Prop :=
  ∀ x : Fin 5, thetaC A x = 0#64

/-- **Kernel Bypass Property:** Every `A ∈ ker(θ)` is fixed identically by `theta`. -/
theorem theta_eq_self_of_inKerTheta (A : KeccakState) (h : inKerTheta A) :
    theta A = A := by
  funext x y
  dsimp only [theta, thetaD]
  rw [h ⟨(x.val + 4) % 5, Nat.mod_lt _ (by omega)⟩,
      h ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩]
  have hr : (0#64 : BitVec 64).rotateLeft 1 = 0#64 := rfl
  rw [hr, BitVec.xor_zero, BitVec.xor_zero]

/-- Pack the 5 bits `(A x 0)[z] .. (A x 4)[z]` of column `(x, z)` into a `BitVec 5`. -/
def packColumn5 (b0 b1 b2 b3 b4 : Bool) : BitVec 5 :=
  (if b0 then 0b00001#5 else 0#5) |||
  (if b1 then 0b00010#5 else 0#5) |||
  (if b2 then 0b00100#5 else 0#5) |||
  (if b3 then 0b01000#5 else 0#5) |||
  (if b4 then 0b10000#5 else 0#5)

/-- Extract the 5-atom vertical column `(x, z)` along `y = 0..4` from `A : KeccakState`. -/
def colSlice (A : KeccakState) (x : Fin 5) (z : Fin 64) : BitVec 5 :=
  packColumn5
    ((A x 0).getLsbD z.val)
    ((A x 1).getLsbD z.val)
    ((A x 2).getLsbD z.val)
    ((A x 3).getLsbD z.val)
    ((A x 4).getLsbD z.val)

private theorem packColumn5_xor_iff_even (b0 b1 b2 b3 b4 : Bool) :
    (xor (xor (xor (xor b0 b1) b2) b3) b4 = false) ↔
      popcount5 (packColumn5 b0 b1 b2 b3 b4) % 2 = 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- **Exact `θ`-Kernel Column-Parity Characterization:**
    A state difference `A` lies in `ker(θ)` if and only if every `(x, z)` column
    has even active atom count (`popcount5 (colSlice A x z) % 2 = 0`). -/
theorem inKerTheta_iff_even_column_parity (A : KeccakState) :
    inKerTheta A ↔ ∀ (x : Fin 5) (z : Fin 64), popcount5 (colSlice A x z) % 2 = 0 := by
  constructor
  · intro h x z
    have hx := congrArg (fun w => w.getLsbD z.val) (h x)
    dsimp only [thetaC] at hx
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hx
    dsimp only [colSlice]
    exact (packColumn5_xor_iff_even _ _ _ _ _).mp hx
  · intro h x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hz := h x ⟨i, hi⟩
    dsimp only [colSlice] at hz
    have hxor := (packColumn5_xor_iff_even _ _ _ _ _).mpr hz
    dsimp only [thetaC]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    exact hxor

/-- Number of active atoms strictly below index `k` (`0 ≤ y < k`) in `col : BitVec 5`. -/
def activePrefixCount (col : BitVec 5) : Nat → Nat
  | 0 => 0
  | k + 1 => activePrefixCount col k + (if col.getLsbD k then 1 else 0)

/-- Alternating-dipole column spin assignment (`±1` on active atoms in ascending `y` order,
    `0` on inactive atoms). -/
def altDipoleSpin (col : BitVec 5) (y : Fin 5) : Int :=
  if col.getLsbD y.val then
    if activePrefixCount col y.val % 2 == 0 then (1 : Int) else (-1 : Int)
  else
    (0 : Int)

/-- Single-column $k_y = 0$ reciprocal structure-factor sum `∑_{y=0}^4 spin(y)`. -/
def colSpinKy0Sum (col : BitVec 5) : Int :=
  altDipoleSpin col 0 + altDipoleSpin col 1 + altDipoleSpin col 2 +
  altDipoleSpin col 3 + altDipoleSpin col 4

/-- Full 3D crystal dipole spin field `spin(x, y, z)` on `5 × 5 × 64`. -/
def crystalSpin (A : KeccakState) (x y : Fin 5) (z : Fin 64) : Int :=
  altDipoleSpin (colSlice A x z) y

/-- Vertical $k_y = 0$ projection `∑_{y=0}^4 spin(x, y, z)` at column `(x, z)`. -/
def crystalKy0Sum (A : KeccakState) (x : Fin 5) (z : Fin 64) : Int :=
  crystalSpin A x 0 z + crystalSpin A x 1 z + crystalSpin A x 2 z +
  crystalSpin A x 3 z + crystalSpin A x 4 z

private theorem altDipoleSpin_support_fin :
    ∀ (f : Fin 32) (y : Fin 5),
      let col := BitVec.ofFin f
      ((col.getLsbD y.val = true) → (altDipoleSpin col y = 1 ∨ altDipoleSpin col y = -1)) ∧
      ((col.getLsbD y.val = false) → altDipoleSpin col y = 0) := by
  decide

/-- **Unit Dipole Spin Support Law:**
    `altDipoleSpin` assigns `±1` on every active bit and `0` on every inactive bit. -/
theorem altDipoleSpin_pm1_on_active (col : BitVec 5) (y : Fin 5) :
    (col.getLsbD y.val = true → altDipoleSpin col y = 1 ∨ altDipoleSpin col y = -1) ∧
    (col.getLsbD y.val = false → altDipoleSpin col y = 0) := by
  cases col with
  | ofFin f => exact altDipoleSpin_support_fin f y

private theorem colSpinKy0Sum_iff_fin :
    ∀ f : Fin 32,
      colSpinKy0Sum (BitVec.ofFin f) = 0 ↔ popcount5 (BitVec.ofFin f) % 2 = 0 := by
  decide

/-- **Single-Column Bragg Extinction Law:**
    An alternating-dipole 5-atom column has `∑_y spin(y) = 0` iff its active atom count is even. -/
theorem colSpinKy0Sum_eq_zero_iff_even (col : BitVec 5) :
    colSpinKy0Sum col = 0 ↔ popcount5 col % 2 = 0 := by
  cases col with
  | ofFin f => exact colSpinKy0Sum_iff_fin f

/-- **Exact 3D $k_y = 0$ Equatorial Bragg Systematic Extinction Theorem:**
    Across the entire `5 × 5 × 64` Keccak crystal, the $k_y = 0$ vertical spin sums
    `∑_y spin(x, y, z)` vanish identically for all `(x, z)` if and only if `A ∈ ker(θ)`. -/
theorem ky0_bragg_extinction_iff_inKerTheta (A : KeccakState) :
    (∀ (x : Fin 5) (z : Fin 64), crystalKy0Sum A x z = 0) ↔ inKerTheta A := by
  rw [inKerTheta_iff_even_column_parity]
  constructor
  · intro h x z
    exact (colSpinKy0Sum_eq_zero_iff_even (colSlice A x z)).mp (h x z)
  · intro h x z
    exact (colSpinKy0Sum_eq_zero_iff_even (colSlice A x z)).mpr (h x z)

-- ============================================================================
-- Section 3: Exact FIPS-202 `ρ` Double-Kernel Screw-Dislocation Census
-- ============================================================================

/-- Official FIPS-202 `Keccak-f[1600]` `ρ(x, y)` lane rotation table on `Nat` indices `0..4`. -/
def rhoOffsetNat : Nat → Nat → Nat
  | 0, 0 => 0  | 0, 1 => 36 | 0, 2 => 3  | 0, 3 => 41 | 0, 4 => 18
  | 1, 0 => 1  | 1, 1 => 44 | 1, 2 => 10 | 1, 3 => 45 | 1, 4 => 2
  | 2, 0 => 62 | 2, 1 => 6  | 2, 2 => 43 | 2, 3 => 15 | 2, 4 => 61
  | 3, 0 => 28 | 3, 1 => 55 | 3, 2 => 25 | 3, 3 => 21 | 3, 4 => 56
  | 4, 0 => 27 | 4, 1 => 20 | 4, 2 => 39 | 4, 3 => 8  | 4, 4 => 14
  | _, _ => 0

/-- Official FIPS-202 `Keccak-f[1600]` `ρ(x, y)` lane rotation offsets (`0..63`) on `Fin 5`. -/
def rhoOffset (x y : Fin 5) : Nat :=
  rhoOffsetNat x.val y.val

/-- Official FIPS-202 `π(x, y) = (y, (2x + 3y) mod 5)` coordinate permutation. -/
def piCoord (x y : Fin 5) : Fin 5 × Fin 5 :=
  (y, ⟨(2 * x.val + 3 * y.val) % 5, Nat.mod_lt _ (by omega)⟩)

/-- Exact inverse coordinate map `π⁻¹(X, Y) = ((X + 3Y) mod 5, X)`. -/
def piInvCoord (X Y : Fin 5) : Fin 5 × Fin 5 :=
  (⟨(X.val + 3 * Y.val) % 5, Nat.mod_lt _ (by omega)⟩, X)

/-- **Exact Bijectivity of FIPS-202 `π` Coordinate Map on `Fin 5 × Fin 5`:** -/
theorem piCoord_bijective :
    (∀ x y : Fin 5, piInvCoord (piCoord x y).1 (piCoord x y).2 = (x, y)) ∧
    (∀ X Y : Fin 5, piCoord (piInvCoord X Y).1 (piInvCoord X Y).2 = (X, Y)) := by
  decide

/-- Official FIPS-202 `ρ` transformation on `KeccakState`. -/
def rho (A : KeccakState) : KeccakState :=
  fun x y => (A x y).rotateLeft (rhoOffset x y)

/-- Official FIPS-202 `π` lane permutation on `KeccakState` (`B[y, (2x+3y) mod 5] = A[x, y]`). -/
def pi (A : KeccakState) : KeccakState :=
  fun X Y =>
    let src := piInvCoord X Y
    A src.1 src.2

/-- 4-atom Burgers screw-dislocation closure test on `(x1 ≠ x2, y1 ≠ y2)`:
    `((ρ(x1,y1) - ρ(x2,y1)) + (ρ(x2,y2) - ρ(x1,y2))) ≡ 0 (mod 64)`. -/
def is4AtomDoubleKernelCycle (x1 x2 y1 y2 : Fin 5) : Bool :=
  (x1 != x2) && (y1 != y2) &&
  ((((rhoOffset x1 y1 + 64 - rhoOffset x2 y1) +
     (rhoOffset x2 y2 + 64 - rhoOffset x1 y2)) % 64) == 0)

/-- Ordered list of all 5 elements of `Fin 5`. -/
def fin5All : List (Fin 5) :=
  [0, 1, 2, 3, 4]

/-- Exhaustive count of directed 4-atom double-kernel cycles across `(Fin 5)^4`. -/
def count4AtomDirectedCycles : Nat :=
  fin5All.foldr (fun x1 acc1 =>
    fin5All.foldr (fun x2 acc2 =>
      fin5All.foldr (fun y1 acc3 =>
        fin5All.foldr (fun y2 acc4 =>
          (if is4AtomDoubleKernelCycle x1 x2 y1 y2 then 1 else 0) + acc4) 0 + acc3) 0 + acc2) 0 + acc1) 0

/-- **Theorem `no_4atom_double_kernel`:**
    ZERO 4-atom double-kernel Burgers cycles exist anywhere in FIPS-202 `Keccak-f[1600]`. -/
theorem no_4atom_double_kernel :
    count4AtomDirectedCycles = 0 ∧
    (∀ x1 x2 y1 y2 : Fin 5, is4AtomDoubleKernelCycle x1 x2 y1 y2 = false) := by
  exact ⟨rfl, by decide⟩

/-- Direct balanced 5-point `Nat` sum `f 0 + f 1 + f 2 + f 3 + f 4` (tree depth 3). -/
def sum5Nat (f : Nat → Nat) : Nat :=
  (f 0 + f 1) + (f 2 + (f 3 + f 4))

/-- 6-atom Burgers screw-dislocation closure test on `Nat` coordinates `0..4`:
    `((ρ(x1,y1) - ρ(x2,y1)) + (ρ(x2,y2) - ρ(x3,y2)) + (ρ(x3,y3) - ρ(x1,y3))) ≡ 0 (mod 64)`. -/
def is6AtomDoubleKernelNat (x1 x2 x3 y1 y2 y3 : Nat) : Bool :=
  (x1 != x2) && (x2 != x3) && (x1 != x3) &&
  (y1 != y2) && (y2 != y3) && (y1 != y3) &&
  ((((rhoOffsetNat x1 y1 + 64 - rhoOffsetNat x2 y1) +
     (rhoOffsetNat x2 y2 + 64 - rhoOffsetNat x3 y2) +
     (rhoOffsetNat x3 y3 + 64 - rhoOffsetNat x1 y3)) % 64) == 0)

/-- 6-atom Burgers screw-dislocation closure test on distinct columns `(x1, x2, x3)`
    and distinct rows `(y1, y2, y3)` in `Fin 5`. -/
def is6AtomDoubleKernelCycle (x1 x2 x3 y1 y2 y3 : Fin 5) : Bool :=
  is6AtomDoubleKernelNat x1.val x2.val x3.val y1.val y2.val y3.val

/-- Total ordered triples of pairwise-distinct indices in `0..4` (`5 × 4 × 3 = 60`). -/
def countDistinctTriples5 : Nat :=
  sum5Nat (fun a =>
    sum5Nat (fun b =>
      if a == b then 0
      else sum5Nat (fun c =>
        if a == c || b == c then 0 else 1)))

/-- Exhaustive count of directed 6-atom minimal double-kernel cycles modulo `z`-translation. -/
def count6AtomDirectedCycles : Nat :=
  sum5Nat (fun x1 =>
    sum5Nat (fun x2 =>
      if x1 == x2 then 0
      else sum5Nat (fun x3 =>
        if x1 == x3 || x2 == x3 then 0
        else sum5Nat (fun y1 =>
          sum5Nat (fun y2 =>
            if y1 == y2 then 0
            else sum5Nat (fun y3 =>
              if y1 == y3 || y2 == y3 then 0
              else if is6AtomDoubleKernelNat x1 x2 x3 y1 y2 y3 then 1 else 0))))))

/-- Canonical undirected 6-atom double-kernel cycle families (`x1 < x2 < x3` breaks the
    3 cyclic vertex shifts and 2 traversal orientations uniquely: `6` directed cycles each). -/
def count6AtomUndirectedFamilies : Nat :=
  sum5Nat (fun x1 =>
    sum5Nat (fun x2 =>
      if !decide (x1 < x2) then 0
      else sum5Nat (fun x3 =>
        if !decide (x2 < x3) then 0
        else sum5Nat (fun y1 =>
          sum5Nat (fun y2 =>
            if y1 == y2 then 0
            else sum5Nat (fun y3 =>
              if y1 == y3 || y2 == y3 then 0
              else if is6AtomDoubleKernelNat x1 x2 x3 y1 y2 y3 then 1 else 0))))))

/-- **Theorem `count_6atom_double_kernel`:**
    Exactly `48` directed 6-atom minimal double-kernel cycles exist modulo `z`-translation,
    partitioning into `8` canonical undirected families (`8 × 6 = 48`) and `8 × 64 = 512`
    minimal 6-atom double-kernel vortices across `z ∈ Fin 64`. -/
theorem count_6atom_double_kernel :
    countDistinctTriples5 = 60 ∧
    count6AtomDirectedCycles = 48 ∧
    count6AtomUndirectedFamilies = 8 ∧
    count6AtomUndirectedFamilies * 6 = 48 ∧
    count6AtomUndirectedFamilies * 64 = 512 ∧
    (∀ x1 x2 x3 y1 y2 y3 : Fin 5,
      is6AtomDoubleKernelCycle x1 x2 x3 y1 y2 y3 =
        is6AtomDoubleKernelNat x1.val x2.val x3.val y1.val y2.val y3.val) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl⟩

/-- Single-atom 1600-bit basis state with bit `(x0, y0, z0)` set to `1`. -/
def atomState (x0 y0 : Fin 5) (z0 : Nat) : KeccakState :=
  fun x y => if (x == x0) && (y == y0) then (1#64 <<< z0) else 0#64

/-- Bitwise XOR of two 1600-bit `KeccakState`s. -/
def xorState (A B : KeccakState) : KeccakState :=
  fun x y => A x y ^^^ B x y

/-- Explicit 6-atom Burgers vortex `(0,0,0)+(0,1,0), (1,0,63)+(1,2,63), (2,1,30)+(2,2,30)`. -/
def concrete6AtomVortex : KeccakState :=
  xorState (atomState 0 0 0)
    (xorState (atomState 0 1 0)
      (xorState (atomState 1 0 63)
        (xorState (atomState 1 2 63)
          (xorState (atomState 2 1 30) (atomState 2 2 30)))))

/-- Recursive 64-bit Hamming weight helper. -/
def popcount64Aux (w : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => popcount64Aux w n + (if w.getLsbD n then 1 else 0)

/-- Fast 64-bit lane Hamming weight (short-circuiting zero lanes). -/
def popcount64 (w : BitVec 64) : Nat :=
  if w == 0#64 then 0 else popcount64Aux w 64

/-- Full 1600-bit `KeccakState` Hamming weight across all 25 lanes. -/
def keccakStateHw (A : KeccakState) : Nat :=
  fin5All.foldl (fun acc x =>
    fin5All.foldl (fun acc y => acc + popcount64 (A x y)) acc) 0

private theorem concrete_vortex_ker_r0 :
    ∀ x : Fin 5, thetaC concrete6AtomVortex x = 0#64 := by
  decide

private theorem concrete_vortex_ker_r1 :
    ∀ x : Fin 5, thetaC (pi (rho concrete6AtomVortex)) x = 0#64 := by
  decide

/-- **Theorem `concrete_6atom_vortex_double_kernel`:**
    The explicit 6-atom Burgers loop `(0,0,0)+(0,1,0), (1,0,63)+(1,2,63), (2,1,30)+(2,2,30)`
    has exact weight `6`, satisfies the screw-dislocation closure
    `(0 - 1) + (10 - 43) + (6 - 36) = -64 ≡ 0 (mod 64)`, and satisfies BOTH
    `ΔA ∈ ker(θ)` AND `π(ρ(ΔA)) ∈ ker(θ)`. -/
theorem concrete_6atom_vortex_double_kernel :
    (rhoOffset 0 0 = 0 ∧ rhoOffset 1 0 = 1 ∧
     rhoOffset 1 2 = 10 ∧ rhoOffset 2 2 = 43 ∧
     rhoOffset 2 1 = 6 ∧ rhoOffset 0 1 = 36) ∧
    (((0 : Int) - 1) + (10 - 43) + (6 - 36) = -64 ∧
     (((0 : Int) - 1) + (10 - 43) + (6 - 36)) % 64 = 0) ∧
    keccakStateHw concrete6AtomVortex = 6 ∧
    keccakStateHw (pi (rho concrete6AtomVortex)) = 6 ∧
    inKerTheta concrete6AtomVortex ∧
    inKerTheta (pi (rho concrete6AtomVortex)) ∧
    theta concrete6AtomVortex = concrete6AtomVortex ∧
    theta (pi (rho concrete6AtomVortex)) = pi (rho concrete6AtomVortex) := by
  refine ⟨?_, ?_, ?_, ?_, concrete_vortex_ker_r0, concrete_vortex_ker_r1,
          theta_eq_self_of_inKerTheta _ concrete_vortex_ker_r0,
          theta_eq_self_of_inKerTheta _ concrete_vortex_ker_r1⟩
  · decide
  · decide
  · decide
  · decide

-- ============================================================================
-- Section 4: Kernel Foundation Audit (`#print axioms`)
-- ============================================================================

#print axioms chi5_inv_left
#print axioms chi5_inv_right
#print axioms chi5_getLsbD_spec
#print axioms chi5_bijective
#print axioms chi5_992_zero_absorption_census
#print axioms chi5_census_1_to_1
#print axioms chi5_census_2_to_1
#print axioms chi5_census_3_to_1
#print axioms chi5_census_4_to_1
#print axioms chi5_census_5_to_1
#print axioms theta_eq_self_of_inKerTheta
#print axioms inKerTheta_iff_even_column_parity
#print axioms altDipoleSpin_pm1_on_active
#print axioms colSpinKy0Sum_eq_zero_iff_even
#print axioms ky0_bragg_extinction_iff_inKerTheta
#print axioms piCoord_bijective
#print axioms no_4atom_double_kernel
#print axioms count_6atom_double_kernel
#print axioms concrete_6atom_vortex_double_kernel

end KeccakCrystal_ChiBraggProofs
