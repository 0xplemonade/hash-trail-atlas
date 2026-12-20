/-!
# Sha256R39WeirdLeanSistersAndLoopholes

Pure-kernel Lean 4 (core library only: `BitVec`, no imports): sister theorems and boundary cases around the
hash-trail-atlas Lean corpus.  Each claim is closed by kernel evaluation (`decide +kernel`) on unit vectors plus an
explicit GF(2)-linearity lift, or by direct bit-vector arguments.  The `#print axioms` block at the end of the
namespace reports only the standard Lean axioms.

* Part A (operator sisters).  Commutator table of the four SHA-256 word maps `sigma0, sigma1, Sigma0, Sigma1`
  (`[f, g] x = f (g x) ^^^ g (f x)`): `[Sigma0, Sigma1] = 0`; `[sigma0, Sigma0]^2 = [sigma0, Sigma1]^2 = 0` with
  the first power nonzero (index exactly 2); `[sigma1, Sigma1]^5 = 0` with the fourth power nonzero (index
  exactly 5); `[sigma1, Sigma0]` is NOT nilpotent (`C^5 = C` and the vector `0x1008` is fixed); `[sigma0, sigma1]^4 = 0`
  for SHA-256 (index exactly 4) and the SHA-512 sister `[sigma0, sigma1]^3 = 0` (index exactly 3), where `2^63` is
  not in the kernel of the commutator (for SHA-256, `2^31` is).
* Part B (tightness of the Step-21 odd-parity law).  Three concrete closed Step-21 configurations with even `dE17`
  show that each of the three side hypotheses (`E19` bit 0 does not flip, `xE20[25] = 1`, `dE18 = 0`) cannot be
  dropped, including the bit-0-sealed mask `0x01084800` (`S = 10`).  The law itself is not re-proved here.
* Part C (tightness of the Step-18 `dE14` low-bit obstruction).  Flipping one low bit in any one of
  `A16, A15, E16, E15` gives a concrete configuration with `dE14 = 0 mod 16` for the `0x01084801` mask; the
  real-core mask `0x01053803` reaches `dE14 = 0 mod 64` with all four registers in agreement.
* Part D (echo/commutator duality in the message schedule).  The linear schedule response of a single-word pulse
  at `(W14 -> W31)`, `(W15 -> W32)`, `(W0 -> W33)` equals the commutator `[sigma0, sigma1]`; the strong echo zeros
  `(W0 -> W25, W29)`, `(W14 -> W23, W27)`, `(W15 -> W24, W28)`; consequently `H = 2^31` gives a zero response at
  words `31, 32, 33` for those three pulses.

Credits: Dariia Porechna (`@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`; the `b = 31`
Double-Claw line of work), Devon Jonte (`b = 30 -> b = 31` insight and BLAKE3 work), Li et al. (ePrint 2026/1120;
Table 23), Lamb (`@lamb356`), Cyberaxe (`@Jbenisek`), and `@omergoldz` (BLAKE3 work).
-/
namespace Sha256R39WeirdLeanSistersAndLoopholes
open BitVec

abbrev B := BitVec 32

/-! ## width-generic linear infrastructure -/

def unitN {n : Nat} (i : Nat) : BitVec n := (1#n) <<< i

theorem rotr_lin {n : Nat} (x y : BitVec n) (r : Nat) :
    (x ^^^ y).rotateRight r = x.rotateRight r ^^^ y.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  by_cases h : i < n - r % n <;>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, h,
      ite_true, ite_false, decide_true, Bool.true_and]

def IsLin {n : Nat} (f : BitVec n → BitVec n) : Prop := ∀ x y, f (x ^^^ y) = f x ^^^ f y

private theorem IsLin.comp {n : Nat} {f g : BitVec n → BitVec n} (hf : IsLin f) (hg : IsLin g) :
    IsLin (fun x => f (g x)) := by
  intro x y
  show f (g (x ^^^ y)) = f (g x) ^^^ f (g y)
  rw [hg x y, hf]

private theorem IsLin.add {n : Nat} {f g : BitVec n → BitVec n} (hf : IsLin f) (hg : IsLin g) :
    IsLin (fun x => f x ^^^ g x) := by
  intro x y; simp only [hf x y, hg x y]; ac_rfl

def prefixBitsN {n : Nat} (x : BitVec n) : Nat → BitVec n
  | 0 => 0#n
  | k+1 => prefixBitsN x k ^^^ (if x.getLsbD k then unitN k else 0#n)

private theorem unitN_get {n : Nat} (k i : Nat) (hi : i < n) :
    (unitN (n := n) k).getLsbD i = decide (i = k) := by
  by_cases h : i < k
  · simp [unitN, h, hi, Nat.ne_of_lt h]
  · have hh : i - k = 0 ↔ i = k := by omega
    have hn : 0 < n := by omega
    simp only [unitN, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hi, h, hn,
      hh, decide_true, decide_false, Bool.not_false, Bool.true_and] <;> rfl

private theorem prefixN_get {n : Nat} (x : BitVec n) (i : Nat) (hi : i < n) (k : Nat) :
    (prefixBitsN x k).getLsbD i = if i < k then x.getLsbD i else false := by
  induction k with
  | zero => simp [prefixBitsN]
  | succ k ih =>
    rw [prefixBitsN, BitVec.getLsbD_xor, ih]
    by_cases h : i = k
    · subst i
      cases he : x.getLsbD k <;> simp [unitN_get k k hi]
    · have hlt : i < k + 1 ↔ i < k := by omega
      cases he : x.getLsbD k <;> simp [unitN_get k i hi, h, hlt]

/-- A linear map is determined by its values on the unit vectors. -/
theorem lin_ext_basis {n : Nat} (f g : BitVec n → BitVec n) (hf : IsLin f) (hg : IsLin g)
    (basis : ∀ i : Fin n, f (unitN i.val) = g (unitN i.val)) (x : BitVec n) : f x = g x := by
  have full : prefixBitsN x n = x := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [prefixN_get x i hi]
    simp [hi]
  have z : ∀ h : BitVec n → BitVec n, IsLin h → h 0#n = 0#n := by
    intro h hh
    have hz := hh (0#n) (0#n)
    rw [BitVec.xor_self, BitVec.xor_self] at hz
    exact hz
  have go : ∀ k : Nat, k ≤ n → f (prefixBitsN x k) = g (prefixBitsN x k) := by
    intro k hk
    induction k with
    | zero => show f 0#n = g 0#n; rw [z f hf, z g hg]
    | succ k ih =>
      rw [prefixBitsN, hf, hg, ih (by omega)]
      have hb := basis ⟨k, by omega⟩
      change f (unitN k) = g (unitN k) at hb
      cases h : x.getLsbD k <;> simp [hb, z f hf, z g hg]
  rw [← full]
  exact go n (Nat.le_refl n)

/-! ## the four SHA-256 word maps -/

def sg0 (x : B) : B := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
def sg1 (x : B) : B := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)
def Sg0 (x : B) : B := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def Sg1 (x : B) : B := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

private theorem sg0_lin : IsLin sg0 := by
  intro x y; simp only [sg0, rotr_lin, BitVec.ushiftRight_xor_distrib]; ac_rfl
private theorem sg1_lin : IsLin sg1 := by
  intro x y; simp only [sg1, rotr_lin, BitVec.ushiftRight_xor_distrib]; ac_rfl
private theorem Sg0_lin : IsLin Sg0 := by
  intro x y; simp only [Sg0, rotr_lin]; ac_rfl
private theorem Sg1_lin : IsLin Sg1 := by
  intro x y; simp only [Sg1, rotr_lin]; ac_rfl

/-- commutator of two word maps over GF(2): `[f,g] x = f (g x) ⊕ g (f x)` -/
def comm (f g : B → B) (x : B) : B := f (g x) ^^^ g (f x)

theorem comm_lin {f g : B → B} (hf : IsLin f) (hg : IsLin g) : IsLin (comm f g) := by
  intro x y
  unfold comm
  rw [hg x y, hf (g x) (g y), hf x y, hg (f x) (f y)]
  ac_rfl


/-! ## the commutator table (SHA-256), exhaustively verified on the 32 unit vectors -/

def unit32 (i : Nat) : B := unitN i

/-- `[Σ0, Σ1] = 0`: the two big-sigma circulants commute. -/
theorem comm_Sg0_Sg1_zero (x : B) : comm Sg0 Sg1 x = 0#32 := by
  have h := lin_ext_basis (comm Sg0 Sg1) (fun _ => 0#32) (comm_lin Sg0_lin Sg1_lin)
    (fun _ _ => by simp) (by decide +kernel) x
  exact h


/-- iterate a word map `k` times -/
def iter (C : B → B) : Nat → B → B
  | 0, x => x
  | k+1, x => C (iter C k x)

private theorem iter_lin {C : B → B} (hC : IsLin C) : ∀ k, IsLin (iter C k)
  | 0 => fun _ _ => rfl
  | k+1 => fun x y => by
      show C (iter C k (x ^^^ y)) = C (iter C k x) ^^^ C (iter C k y)
      rw [iter_lin hC k x y, hC]

private theorem zero_lin : IsLin (fun _ : B => 0#32) := fun _ _ => by simp

/-- generic: a linear map that vanishes on the 32 unit vectors vanishes. -/
private theorem lin_zero_of_basis (f : B → B) (hf : IsLin f)
    (basis : ∀ i : Fin 32, f (unitN i.val) = 0#32) (x : B) : f x = 0#32 :=
  lin_ext_basis f (fun _ => 0#32) hf zero_lin basis x

/-- generic: two linear maps agreeing on the unit vectors agree. -/
private theorem lin_eq_of_basis (f g : B → B) (hf : IsLin f) (hg : IsLin g)
    (basis : ∀ i : Fin 32, f (unitN i.val) = g (unitN i.val)) (x : B) : f x = g x :=
  lin_ext_basis f g hf hg basis x

/-! ### [σ0, σ1] (re-proved in this framework; the corpus' `comm_nilpotent` / `comm_cube_witness`) -/
abbrev C01 := comm sg0 sg1
private theorem C01_lin : IsLin C01 := comm_lin sg0_lin sg1_lin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem comm_s0_s1_pow4 (x : B) : iter C01 4 x = 0#32 :=
  lin_zero_of_basis _ (iter_lin C01_lin 4) (by decide +kernel) x
theorem comm_s0_s1_pow3_ne : iter C01 3 (unitN 0) ≠ 0#32 := by decide +kernel

/-! ### [σ0, Σ0]  and  [σ0, Σ1] : nilpotent of index exactly 2  (new sisters) -/
abbrev C0S0 := comm sg0 Sg0
abbrev C0S1 := comm sg0 Sg1
private theorem C0S0_lin : IsLin C0S0 := comm_lin sg0_lin Sg0_lin
private theorem C0S1_lin : IsLin C0S1 := comm_lin sg0_lin Sg1_lin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem comm_s0_S0_sq (x : B) : iter C0S0 2 x = 0#32 :=
  lin_zero_of_basis _ (iter_lin C0S0_lin 2) (by decide +kernel) x
theorem comm_s0_S0_ne : C0S0 (unitN 0) ≠ 0#32 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem comm_s0_S1_sq (x : B) : iter C0S1 2 x = 0#32 :=
  lin_zero_of_basis _ (iter_lin C0S1_lin 2) (by decide +kernel) x
theorem comm_s0_S1_ne : C0S1 (unitN 0) ≠ 0#32 := by decide +kernel

/-! ### [σ1, Σ1] : nilpotent of index exactly 5 (new sister; the σ0σ1 commutator has index 4) -/
abbrev C1S1 := comm sg1 Sg1
private theorem C1S1_lin : IsLin C1S1 := comm_lin sg1_lin Sg1_lin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem comm_s1_S1_pow5 (x : B) : iter C1S1 5 x = 0#32 :=
  lin_zero_of_basis _ (iter_lin C1S1_lin 5) (by decide +kernel) x
theorem comm_s1_S1_pow4_ne : iter C1S1 4 (unitN 6) ≠ 0#32 := by decide +kernel

/-! ### [σ1, Σ0] : NOT nilpotent.  `C^5 = C`, and `C` has a fixed vector. -/
abbrev C1S0 := comm sg1 Sg0
private theorem C1S0_lin : IsLin C1S0 := comm_lin sg1_lin Sg0_lin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem comm_s1_S0_pow5_eq (x : B) : iter C1S0 5 x = C1S0 x :=
  lin_eq_of_basis _ _ (iter_lin C1S0_lin 5) C1S0_lin (by decide +kernel) x

theorem comm_s1_S0_fixed : C1S0 0x00001008#32 = 0x00001008#32 := by decide +kernel
theorem comm_s1_S0_fixed_ne : (0x00001008#32 : B) ≠ 0#32 := by decide

/-- consequently `[σ1,Σ0]` is not nilpotent: `C^k v = v ≠ 0` for every `k`. -/
theorem comm_s1_S0_not_nilpotent : ∀ k : Nat, iter C1S0 k 0x00001008#32 = 0x00001008#32 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => show C1S0 (iter C1S0 k 0x00001008#32) = _; rw [ih]; exact comm_s1_S0_fixed


/-! ## SHA-512 sister of the σ0/σ1 commutator (64-bit words) -/

abbrev B64 := BitVec 64

def sg0_512 (x : B64) : B64 := x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ (x >>> 7)
def sg1_512 (x : B64) : B64 := x.rotateRight 19 ^^^ x.rotateRight 61 ^^^ (x >>> 6)

private theorem sg0_512_lin : IsLin sg0_512 := by
  intro x y; simp only [sg0_512, rotr_lin, BitVec.ushiftRight_xor_distrib]; ac_rfl
private theorem sg1_512_lin : IsLin sg1_512 := by
  intro x y; simp only [sg1_512, rotr_lin, BitVec.ushiftRight_xor_distrib]; ac_rfl

def comm64 (f g : B64 → B64) (x : B64) : B64 := f (g x) ^^^ g (f x)

private theorem comm64_lin {f g : B64 → B64} (hf : IsLin f) (hg : IsLin g) : IsLin (comm64 f g) := by
  intro x y
  unfold comm64
  rw [hg x y, hf (g x) (g y), hf x y, hg (f x) (f y)]
  ac_rfl

def iter64 (C : B64 → B64) : Nat → B64 → B64
  | 0, x => x
  | k+1, x => C (iter64 C k x)

private theorem iter64_lin {C : B64 → B64} (hC : IsLin C) : ∀ k, IsLin (iter64 C k)
  | 0 => fun _ _ => rfl
  | k+1 => fun x y => by
      show C (iter64 C k (x ^^^ y)) = C (iter64 C k x) ^^^ C (iter64 C k y)
      rw [iter64_lin hC k x y, hC]

private theorem zero64_lin : IsLin (fun _ : B64 => 0#64) := fun _ _ => by simp

abbrev C512 := comm64 sg0_512 sg1_512
private theorem C512_lin : IsLin C512 := comm64_lin sg0_512_lin sg1_512_lin

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
/-- SHA-512: `[σ0,σ1]` is nilpotent of index exactly 3 (SHA-256: exactly 4). -/
theorem comm512_pow3 (x : B64) : iter64 C512 3 x = 0#64 :=
  lin_ext_basis _ (fun _ => 0#64) (iter64_lin C512_lin 3) zero64_lin (by decide +kernel) x
theorem comm512_pow2_ne : iter64 C512 2 (unitN 4) ≠ 0#64 := by decide +kernel

/-- SHA-512: the top bit `2^63` (the carry-free 'H' of the width) is NOT in the commutator kernel
    (in SHA-256 `2^31` is), but `2^60` is; and `{63, 9}` is. -/
theorem comm512_top_bit_not_in_kernel : C512 (unitN 63) ≠ 0#64 := by decide +kernel
theorem comm512_bit60_in_kernel : C512 (unitN 60) = 0#64 := by decide +kernel
theorem comm512_top_plus_bit9_in_kernel : C512 (unitN 63 ^^^ unitN 9) = 0#64 := by decide +kernel
/-- and the SHA-256 contrast: `2^31` is in the kernel of `[σ0,σ1]`. -/
theorem comm256_top_bit_in_kernel : C01 (unitN 31) = 0#32 := by decide +kernel


/-! ===========================================================================
## Part B — tightness of Wild19's Step-21 odd-parity law

Wild19 (`step21_odd_parity_forces_de17_odd`) states: if `E20R = E20L + 0xf9fe0000`, `xE20[25] = 1`,
`dE18 = 0`, **E19's bit 0 does not flip**, and the Step-21 closure holds, then `dE17` is odd.
Each of the three side hypotheses cannot be dropped:
dropping any ONE of them gives a concrete closed Step-21 configuration with EVEN `dE17`.
=========================================================================== -/

def ch (x y z : B) : B := (x &&& y) ^^^ ((~~~x) &&& z)
def DNEGZ : B := 0xf9fe0000#32

/-- the Step-21 closure equation `dE17 + dΣ1(E20) + dCh(E20,E19,E18) = 0` -/
def Step21 (E20L E19L E19R E18L E18R E17L E17R : B) : Prop :=
  (E17R - E17L) + (Sg1 (E20L + DNEGZ) - Sg1 E20L) +
    (ch (E20L + DNEGZ) E19R E18R - ch E20L E19L E18L) = 0#32

/-- sanity: the family's own NAF5 closure exists (`dE19 = 0xfff00040`, `xE17 = 0x01084801`, odd `dE17`). -/
theorem step21_family_naf5_witness :
    ((0x5f5fa9cb#32 + DNEGZ) ^^^ 0x5f5fa9cb#32 = 0x06020000#32) ∧
    ((0x4b77771b#32 + 0xfff00040#32) ^^^ 0x4b77771b#32 = 0x00100040#32) ∧
    ((0x00084801#32 + 0x00f7b7ff#32) ^^^ 0x00084801#32 = 0x01084801#32) ∧
    Step21 0x5f5fa9cb#32 0x4b77771b#32 (0x4b77771b#32 + 0xfff00040#32) 0x6b52b959#32 0x6b52b959#32
      0x00084801#32 (0x00084801#32 + 0x00f7b7ff#32) := by
  unfold Step21 ch DNEGZ Sg1; decide +kernel

/-- (i) the hypothesis "E19 bit 0 inactive" is necessary: with `dE19 = 0xfff00041`
    (`xE19 = 0x00100041`) there is a closed Step-21 configuration with `xE20[25] = 1`,
    `dE18 = 0`, and EVEN `dE17 = 0x00f83800` whose xor-mask is `0x01084800`
    (the bit-0-sealed sibling of the NAF5 mask `0x01084801`, still `S = 10`). -/
theorem odd_law_needs_e19_bit0_inactive :
    ((0x66b7617d#32 + DNEGZ) ^^^ 0x66b7617d#32).getLsbD 25 = true ∧
    (0x21df180c#32 + 0xfff00041#32) ^^^ 0x21df180c#32 = 0x00100041#32 ∧
    Step21 0x66b7617d#32 0x21df180c#32 (0x21df180c#32 + 0xfff00041#32) 0xf8af0653#32 0xf8af0653#32
      0x00080800#32 (0x00080800#32 + 0x00f83800#32) ∧
    (0x00080800#32 + 0x00f83800#32) ^^^ 0x00080800#32 = 0x01084800#32 ∧
    ((0x00080800#32 + 0x00f83800#32) - 0x00080800#32).getLsbD 0 = false := by
  unfold Step21 ch DNEGZ Sg1; decide +kernel

/-- (ii) the hypothesis `xE20[25] = 1` is necessary: with `E20L & 0x01fe0000 = 0`
    (so `xE20[25] = 0`), family `dE19 = 0xfff00040` (`xE19 = 0x00100040`), `dE18 = 0`, there is a
    closed Step-21 configuration with EVEN `dE17`. -/
theorem odd_law_needs_xE20_bit25 :
    (0x66011b69#32 &&& 0x01fe0000#32 = 0#32) ∧
    ((0x66011b69#32 + DNEGZ) ^^^ 0x66011b69#32).getLsbD 25 = false ∧
    (0x61790134#32 + 0xfff00040#32) ^^^ 0x61790134#32 = 0x00100040#32 ∧
    Step21 0x66011b69#32 0x61790134#32 (0x61790134#32 + 0xfff00040#32) 0x333824fe#32 0x333824fe#32
      0#32 0xa02fb99c#32 ∧
    (0xa02fb99c#32 - 0#32).getLsbD 0 = false := by
  unfold Step21 ch DNEGZ Sg1; decide +kernel

/-- (iii) the hypothesis `dE18 = 0` is necessary: with `E18R = E18L ^ 1`, `xE20[25] = 1`,
    family `dE19 = 0xfff00040` (`xE19 = 0x00100040`), there is a closed Step-21 configuration
    with EVEN `dE17`. -/
theorem odd_law_needs_dE18_zero :
    ((0x221c4e00#32 + DNEGZ) ^^^ 0x221c4e00#32).getLsbD 25 = true ∧
    (0x6210b784#32 + 0xfff00040#32) ^^^ 0x6210b784#32 = 0x00100040#32 ∧
    (0x87e355b2#32 ^^^ 0x87e355b3#32 = 1#32) ∧
    Step21 0x221c4e00#32 0x6210b784#32 (0x6210b784#32 + 0xfff00040#32) 0x87e355b2#32 0x87e355b3#32
      0#32 0x25684820#32 ∧
    (0x25684820#32 - 0#32).getLsbD 0 = false := by
  unfold Step21 ch DNEGZ Sg1; decide +kernel


/-! ===========================================================================
## Part C — the Step-18 `dE14 ≢ 0` low-bit obstruction is exactly as tight as its hypotheses

`sha256_k31_y0_step18_zE14_impossible` (SparseK31Laws): if `A16,A15,E16,E15` agree (L vs R) on bits
`0..3` and `(xE17 & 0xe) = 0`, `S1(xE17) & 0xf = 0x9` (true for the NAF5 mask `0x01084801`), then
`dE14 mod 16 ∈ {6,..,10}`.  Letting ONE of the four registers flip ONE low bit (bit 3) removes the
obstruction at the mod-16 level; and for the "real core" mask `xE17 = 0x01053803` (S = 26) the
all-agree configuration already reaches `dE14 ≡ 0 (mod 64)`.
=========================================================================== -/

def maj (x y z : B) : B := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def H32 : B := 0x80000000#32

/-- Step-18: `dE14 = -(dMaj18 + H + dΣ1(E17) + dCh(E17,E16,E15))`. -/
def dE14 (A17 A16L A16R A15L A15R E17L E17R E16L E16R E15L E15R : B) : B :=
  -(((maj A17 A16R A15R - maj A17 A16L A15L) + H32) + (Sg1 E17R - Sg1 E17L) +
    (ch E17R E16R E15R - ch E17L E16L E15L))

/-- escape through `E16`: only bit 3 of `E16` flips; everything else as in the obstruction theorem. -/
theorem zE14_mod16_escape_E16 :
    let E17L : B := 0xf2284f9f#32; let E17R : B := 0xf320079e#32
    let A17 : B := 0x981c438b#32; let A16 : B := 0x428b58a0#32; let A15 : B := 0xba6380bd#32
    let E16L : B := 0x08ff733f#32; let E16R : B := 0x08ff7337#32; let E15 : B := 0x3ddd3458#32
    (E17L ^^^ E17R = 0x01084801#32) ∧ ((E17L ^^^ E17R) &&& 0xe#32 = 0#32) ∧
    (Sg1 (E17L ^^^ E17R) &&& 0xf#32 = 0x9#32) ∧
    (E16L &&& 0x7#32 = E16R &&& 0x7#32) ∧ (E16L &&& 0x8#32 ≠ E16R &&& 0x8#32) ∧
    (dE14 A17 A16 A16 A15 A15 E17L E17R E16L E16R E15 E15 &&& 0xf#32 = 0#32) := by
  unfold dE14 maj ch Sg1 H32; decide +kernel

/-- escape through `E15`. -/
theorem zE14_mod16_escape_E15 :
    let E17L : B := 0xeafafa55#32; let E17R : B := 0xebf2b254#32
    let A17 : B := 0x3a878c7a#32; let A16 : B := 0xcf3f78aa#32; let A15 : B := 0xb8a93044#32
    let E16 : B := 0x60f38634#32; let E15L : B := 0x45e27a17#32; let E15R : B := 0x45e27a1f#32
    (E17L ^^^ E17R = 0x01084801#32) ∧ ((E17L ^^^ E17R) &&& 0xe#32 = 0#32) ∧
    (Sg1 (E17L ^^^ E17R) &&& 0xf#32 = 0x9#32) ∧
    (E15L &&& 0x7#32 = E15R &&& 0x7#32) ∧ (E15L &&& 0x8#32 ≠ E15R &&& 0x8#32) ∧
    (dE14 A17 A16 A16 A15 A15 E17L E17R E16 E16 E15L E15R &&& 0xf#32 = 0#32) := by
  unfold dE14 maj ch Sg1 H32; decide +kernel

/-- escape through `A16`. -/
theorem zE14_mod16_escape_A16 :
    let E17L : B := 0xa21bfe5b#32; let E17R : B := 0xa313b65a#32
    let A17 : B := 0x5cfc3f49#32; let A16L : B := 0xa75bf5a4#32; let A16R : B := 0xa75bf5ac#32
    let A15 : B := 0xaa1830a3#32; let E16 : B := 0x01c0aa1e#32; let E15 : B := 0xfc573ef5#32
    (E17L ^^^ E17R = 0x01084801#32) ∧ ((E17L ^^^ E17R) &&& 0xe#32 = 0#32) ∧
    (Sg1 (E17L ^^^ E17R) &&& 0xf#32 = 0x9#32) ∧
    (A16L &&& 0x7#32 = A16R &&& 0x7#32) ∧ (A16L &&& 0x8#32 ≠ A16R &&& 0x8#32) ∧
    (dE14 A17 A16L A16R A15 A15 E17L E17R E16 E16 E15 E15 &&& 0xf#32 = 0#32) := by
  unfold dE14 maj ch Sg1 H32; decide +kernel

/-- escape through `A15`. -/
theorem zE14_mod16_escape_A15 :
    let E17L : B := 0x0219d9c7#32; let E17R : B := 0x031191c6#32
    let A17 : B := 0xe731fede#32; let A16 : B := 0x08082f26#32
    let A15L : B := 0x6be3d628#32; let A15R : B := 0x6be3d620#32
    let E16 : B := 0x5cb04172#32; let E15 : B := 0x4d048897#32
    (E17L ^^^ E17R = 0x01084801#32) ∧ ((E17L ^^^ E17R) &&& 0xe#32 = 0#32) ∧
    (Sg1 (E17L ^^^ E17R) &&& 0xf#32 = 0x9#32) ∧
    (A15L &&& 0x7#32 = A15R &&& 0x7#32) ∧ (A15L &&& 0x8#32 ≠ A15R &&& 0x8#32) ∧
    (dE14 A17 A16 A16 A15L A15R E17L E17R E16 E16 E15 E15 &&& 0xf#32 = 0#32) := by
  unfold dE14 maj ch Sg1 H32; decide +kernel

/-- the obstruction is specific to the NAF5-type masks: for the real-core mask `0x01053803`
    the all-agree configuration reaches `dE14 ≡ 0 (mod 64)`. -/
theorem zE14_real_mask_mod64_reachable :
    let E17L : B := 0xa6233255#32; let E17R : B := 0xa7260a56#32
    let A17 : B := 0x0d464138#32; let A16 : B := 0xe6a16a3b#32; let A15 : B := 0x2827688d#32
    let E16 : B := 0x1cfb10f6#32; let E15 : B := 0x5f2dd97f#32
    (E17L ^^^ E17R = 0x01053803#32) ∧
    (dE14 A17 A16 A16 A15 A15 E17L E17R E16 E16 E15 E15 &&& 0x3f#32 = 0#32) := by
  unfold dE14 maj ch Sg1 H32; decide +kernel


/-! ===========================================================================
## Part D — echo / commutator duality in the message schedule

Single-word pulse `d` at message word `W_j` (`j < 16`), all other first-block differences `0`;
`pj{j}t{t} d` is the xor-linear schedule response at word `t` of
`W_t = σ1 W_{t-2} ⊕ W_{t-7} ⊕ σ0 W_{t-15} ⊕ W_{t-16}`.
New facts: the response at `(j,t) = (14,31), (15,32), (0,33)` IS the commutator `[σ0,σ1]`
(so the pulses with an extra dark word there are exactly the commutator kernel, which contains
`H = 2^31`), plus the non-trivial strong echo zeros `(0,25) (0,29) (14,23) (14,27) (15,24) (15,28)`.
=========================================================================== -/

private theorem sg1_xor (x y : B) : sg1 (x ^^^ y) = sg1 x ^^^ sg1 y := sg1_lin x y
private theorem sg0_xor (x y : B) : sg0 (x ^^^ y) = sg0 x ^^^ sg0 y := sg0_lin x y

def pj14t14 (d : B) : B := d
private theorem pj14t14_xor (x y : B) : pj14t14 (x ^^^ y) = pj14t14 x ^^^ pj14t14 y := rfl
private theorem pj14t14_lin : IsLin pj14t14 := pj14t14_xor
def pj14t16 (d : B) : B := sg1 (pj14t14 d)
private theorem pj14t16_xor (x y : B) : pj14t16 (x ^^^ y) = pj14t16 x ^^^ pj14t16 y := by
  simp only [pj14t16, pj14t14_xor, sg1_xor]
  try ac_rfl
private theorem pj14t16_lin : IsLin pj14t16 := pj14t16_xor
def pj14t17 (_d : B) : B := 0#32
private theorem pj14t17_xor (x y : B) : pj14t17 (x ^^^ y) = pj14t17 x ^^^ pj14t17 y := by
  simp [pj14t17]
private theorem pj14t17_lin : IsLin pj14t17 := pj14t17_xor
def pj14t18 (d : B) : B := sg1 (pj14t16 d)
private theorem pj14t18_xor (x y : B) : pj14t18 (x ^^^ y) = pj14t18 x ^^^ pj14t18 y := by
  simp only [pj14t18, pj14t16_xor, sg1_xor]
  try ac_rfl
private theorem pj14t18_lin : IsLin pj14t18 := pj14t18_xor
def pj14t19 (d : B) : B := sg1 (pj14t17 d)
private theorem pj14t19_xor (x y : B) : pj14t19 (x ^^^ y) = pj14t19 x ^^^ pj14t19 y := by
  simp only [pj14t19, pj14t17_xor, sg1_xor]
  try ac_rfl
private theorem pj14t19_lin : IsLin pj14t19 := pj14t19_xor
def pj14t20 (d : B) : B := sg1 (pj14t18 d)
private theorem pj14t20_xor (x y : B) : pj14t20 (x ^^^ y) = pj14t20 x ^^^ pj14t20 y := by
  simp only [pj14t20, pj14t18_xor, sg1_xor]
  try ac_rfl
private theorem pj14t20_lin : IsLin pj14t20 := pj14t20_xor
def pj14t21 (d : B) : B := sg1 (pj14t19 d) ^^^ pj14t14 d
private theorem pj14t21_xor (x y : B) : pj14t21 (x ^^^ y) = pj14t21 x ^^^ pj14t21 y := by
  simp only [pj14t21, pj14t19_xor, pj14t14_xor, sg1_xor]
  try ac_rfl
private theorem pj14t21_lin : IsLin pj14t21 := pj14t21_xor
def pj14t22 (d : B) : B := sg1 (pj14t20 d)
private theorem pj14t22_xor (x y : B) : pj14t22 (x ^^^ y) = pj14t22 x ^^^ pj14t22 y := by
  simp only [pj14t22, pj14t20_xor, sg1_xor]
  try ac_rfl
private theorem pj14t22_lin : IsLin pj14t22 := pj14t22_xor
def pj14t23 (d : B) : B := sg1 (pj14t21 d) ^^^ pj14t16 d
private theorem pj14t23_xor (x y : B) : pj14t23 (x ^^^ y) = pj14t23 x ^^^ pj14t23 y := by
  simp only [pj14t23, pj14t21_xor, pj14t16_xor, sg1_xor]
  try ac_rfl
private theorem pj14t23_lin : IsLin pj14t23 := pj14t23_xor
def pj14t24 (d : B) : B := sg1 (pj14t22 d) ^^^ pj14t17 d
private theorem pj14t24_xor (x y : B) : pj14t24 (x ^^^ y) = pj14t24 x ^^^ pj14t24 y := by
  simp only [pj14t24, pj14t22_xor, pj14t17_xor, sg1_xor]
  try ac_rfl
private theorem pj14t24_lin : IsLin pj14t24 := pj14t24_xor
def pj14t25 (d : B) : B := sg1 (pj14t23 d) ^^^ pj14t18 d
private theorem pj14t25_xor (x y : B) : pj14t25 (x ^^^ y) = pj14t25 x ^^^ pj14t25 y := by
  simp only [pj14t25, pj14t23_xor, pj14t18_xor, sg1_xor]
  try ac_rfl
private theorem pj14t25_lin : IsLin pj14t25 := pj14t25_xor
def pj14t26 (d : B) : B := sg1 (pj14t24 d) ^^^ pj14t19 d
private theorem pj14t26_xor (x y : B) : pj14t26 (x ^^^ y) = pj14t26 x ^^^ pj14t26 y := by
  simp only [pj14t26, pj14t24_xor, pj14t19_xor, sg1_xor]
  try ac_rfl
private theorem pj14t26_lin : IsLin pj14t26 := pj14t26_xor
def pj14t27 (d : B) : B := sg1 (pj14t25 d) ^^^ pj14t20 d
private theorem pj14t27_xor (x y : B) : pj14t27 (x ^^^ y) = pj14t27 x ^^^ pj14t27 y := by
  simp only [pj14t27, pj14t25_xor, pj14t20_xor, sg1_xor]
  try ac_rfl
private theorem pj14t27_lin : IsLin pj14t27 := pj14t27_xor
def pj14t28 (d : B) : B := sg1 (pj14t26 d) ^^^ pj14t21 d
private theorem pj14t28_xor (x y : B) : pj14t28 (x ^^^ y) = pj14t28 x ^^^ pj14t28 y := by
  simp only [pj14t28, pj14t26_xor, pj14t21_xor, sg1_xor]
  try ac_rfl
private theorem pj14t28_lin : IsLin pj14t28 := pj14t28_xor
def pj14t29 (d : B) : B := sg1 (pj14t27 d) ^^^ pj14t22 d ^^^ sg0 (pj14t14 d)
private theorem pj14t29_xor (x y : B) : pj14t29 (x ^^^ y) = pj14t29 x ^^^ pj14t29 y := by
  simp only [pj14t29, pj14t27_xor, pj14t22_xor, pj14t14_xor, sg1_xor, sg0_xor]
  try ac_rfl
private theorem pj14t29_lin : IsLin pj14t29 := pj14t29_xor
def pj14t30 (d : B) : B := sg1 (pj14t28 d) ^^^ pj14t23 d ^^^ pj14t14 d
private theorem pj14t30_xor (x y : B) : pj14t30 (x ^^^ y) = pj14t30 x ^^^ pj14t30 y := by
  simp only [pj14t30, pj14t28_xor, pj14t23_xor, pj14t14_xor, sg1_xor]
  try ac_rfl
private theorem pj14t30_lin : IsLin pj14t30 := pj14t30_xor
def pj14t31 (d : B) : B := sg1 (pj14t29 d) ^^^ pj14t24 d ^^^ sg0 (pj14t16 d)
private theorem pj14t31_xor (x y : B) : pj14t31 (x ^^^ y) = pj14t31 x ^^^ pj14t31 y := by
  simp only [pj14t31, pj14t29_xor, pj14t24_xor, pj14t16_xor, sg1_xor, sg0_xor]
  try ac_rfl
private theorem pj14t31_lin : IsLin pj14t31 := pj14t31_xor

def pj15t15 (d : B) : B := d
private theorem pj15t15_xor (x y : B) : pj15t15 (x ^^^ y) = pj15t15 x ^^^ pj15t15 y := rfl
private theorem pj15t15_lin : IsLin pj15t15 := pj15t15_xor
def pj15t16 (_d : B) : B := 0#32
private theorem pj15t16_xor (x y : B) : pj15t16 (x ^^^ y) = pj15t16 x ^^^ pj15t16 y := by
  simp [pj15t16]
private theorem pj15t16_lin : IsLin pj15t16 := pj15t16_xor
def pj15t17 (d : B) : B := sg1 (pj15t15 d)
private theorem pj15t17_xor (x y : B) : pj15t17 (x ^^^ y) = pj15t17 x ^^^ pj15t17 y := by
  simp only [pj15t17, pj15t15_xor, sg1_xor]
  try ac_rfl
private theorem pj15t17_lin : IsLin pj15t17 := pj15t17_xor
def pj15t18 (d : B) : B := sg1 (pj15t16 d)
private theorem pj15t18_xor (x y : B) : pj15t18 (x ^^^ y) = pj15t18 x ^^^ pj15t18 y := by
  simp only [pj15t18, pj15t16_xor, sg1_xor]
  try ac_rfl
private theorem pj15t18_lin : IsLin pj15t18 := pj15t18_xor
def pj15t19 (d : B) : B := sg1 (pj15t17 d)
private theorem pj15t19_xor (x y : B) : pj15t19 (x ^^^ y) = pj15t19 x ^^^ pj15t19 y := by
  simp only [pj15t19, pj15t17_xor, sg1_xor]
  try ac_rfl
private theorem pj15t19_lin : IsLin pj15t19 := pj15t19_xor
def pj15t20 (d : B) : B := sg1 (pj15t18 d)
private theorem pj15t20_xor (x y : B) : pj15t20 (x ^^^ y) = pj15t20 x ^^^ pj15t20 y := by
  simp only [pj15t20, pj15t18_xor, sg1_xor]
  try ac_rfl
private theorem pj15t20_lin : IsLin pj15t20 := pj15t20_xor
def pj15t21 (d : B) : B := sg1 (pj15t19 d)
private theorem pj15t21_xor (x y : B) : pj15t21 (x ^^^ y) = pj15t21 x ^^^ pj15t21 y := by
  simp only [pj15t21, pj15t19_xor, sg1_xor]
  try ac_rfl
private theorem pj15t21_lin : IsLin pj15t21 := pj15t21_xor
def pj15t22 (d : B) : B := sg1 (pj15t20 d) ^^^ pj15t15 d
private theorem pj15t22_xor (x y : B) : pj15t22 (x ^^^ y) = pj15t22 x ^^^ pj15t22 y := by
  simp only [pj15t22, pj15t20_xor, pj15t15_xor, sg1_xor]
  try ac_rfl
private theorem pj15t22_lin : IsLin pj15t22 := pj15t22_xor
def pj15t23 (d : B) : B := sg1 (pj15t21 d) ^^^ pj15t16 d
private theorem pj15t23_xor (x y : B) : pj15t23 (x ^^^ y) = pj15t23 x ^^^ pj15t23 y := by
  simp only [pj15t23, pj15t21_xor, pj15t16_xor, sg1_xor]
  try ac_rfl
private theorem pj15t23_lin : IsLin pj15t23 := pj15t23_xor
def pj15t24 (d : B) : B := sg1 (pj15t22 d) ^^^ pj15t17 d
private theorem pj15t24_xor (x y : B) : pj15t24 (x ^^^ y) = pj15t24 x ^^^ pj15t24 y := by
  simp only [pj15t24, pj15t22_xor, pj15t17_xor, sg1_xor]
  try ac_rfl
private theorem pj15t24_lin : IsLin pj15t24 := pj15t24_xor
def pj15t25 (d : B) : B := sg1 (pj15t23 d) ^^^ pj15t18 d
private theorem pj15t25_xor (x y : B) : pj15t25 (x ^^^ y) = pj15t25 x ^^^ pj15t25 y := by
  simp only [pj15t25, pj15t23_xor, pj15t18_xor, sg1_xor]
  try ac_rfl
private theorem pj15t25_lin : IsLin pj15t25 := pj15t25_xor
def pj15t26 (d : B) : B := sg1 (pj15t24 d) ^^^ pj15t19 d
private theorem pj15t26_xor (x y : B) : pj15t26 (x ^^^ y) = pj15t26 x ^^^ pj15t26 y := by
  simp only [pj15t26, pj15t24_xor, pj15t19_xor, sg1_xor]
  try ac_rfl
private theorem pj15t26_lin : IsLin pj15t26 := pj15t26_xor
def pj15t27 (d : B) : B := sg1 (pj15t25 d) ^^^ pj15t20 d
private theorem pj15t27_xor (x y : B) : pj15t27 (x ^^^ y) = pj15t27 x ^^^ pj15t27 y := by
  simp only [pj15t27, pj15t25_xor, pj15t20_xor, sg1_xor]
  try ac_rfl
private theorem pj15t27_lin : IsLin pj15t27 := pj15t27_xor
def pj15t28 (d : B) : B := sg1 (pj15t26 d) ^^^ pj15t21 d
private theorem pj15t28_xor (x y : B) : pj15t28 (x ^^^ y) = pj15t28 x ^^^ pj15t28 y := by
  simp only [pj15t28, pj15t26_xor, pj15t21_xor, sg1_xor]
  try ac_rfl
private theorem pj15t28_lin : IsLin pj15t28 := pj15t28_xor
def pj15t29 (d : B) : B := sg1 (pj15t27 d) ^^^ pj15t22 d
private theorem pj15t29_xor (x y : B) : pj15t29 (x ^^^ y) = pj15t29 x ^^^ pj15t29 y := by
  simp only [pj15t29, pj15t27_xor, pj15t22_xor, sg1_xor]
  try ac_rfl
private theorem pj15t29_lin : IsLin pj15t29 := pj15t29_xor
def pj15t30 (d : B) : B := sg1 (pj15t28 d) ^^^ pj15t23 d ^^^ sg0 (pj15t15 d)
private theorem pj15t30_xor (x y : B) : pj15t30 (x ^^^ y) = pj15t30 x ^^^ pj15t30 y := by
  simp only [pj15t30, pj15t28_xor, pj15t23_xor, pj15t15_xor, sg1_xor, sg0_xor]
  try ac_rfl
private theorem pj15t30_lin : IsLin pj15t30 := pj15t30_xor
def pj15t31 (d : B) : B := sg1 (pj15t29 d) ^^^ pj15t24 d ^^^ sg0 (pj15t16 d) ^^^ pj15t15 d
private theorem pj15t31_xor (x y : B) : pj15t31 (x ^^^ y) = pj15t31 x ^^^ pj15t31 y := by
  simp only [pj15t31, pj15t29_xor, pj15t24_xor, pj15t16_xor, pj15t15_xor, sg1_xor, sg0_xor]
  try ac_rfl
private theorem pj15t31_lin : IsLin pj15t31 := pj15t31_xor
def pj15t32 (d : B) : B := sg1 (pj15t30 d) ^^^ pj15t25 d ^^^ sg0 (pj15t17 d) ^^^ pj15t16 d
private theorem pj15t32_xor (x y : B) : pj15t32 (x ^^^ y) = pj15t32 x ^^^ pj15t32 y := by
  simp only [pj15t32, pj15t30_xor, pj15t25_xor, pj15t17_xor, pj15t16_xor, sg1_xor, sg0_xor]
  try ac_rfl
private theorem pj15t32_lin : IsLin pj15t32 := pj15t32_xor

def pj0t0 (d : B) : B := d
private theorem pj0t0_xor (x y : B) : pj0t0 (x ^^^ y) = pj0t0 x ^^^ pj0t0 y := rfl
private theorem pj0t0_lin : IsLin pj0t0 := pj0t0_xor
def pj0t16 (d : B) : B := pj0t0 d
private theorem pj0t16_xor (x y : B) : pj0t16 (x ^^^ y) = pj0t16 x ^^^ pj0t16 y := by
  simp only [pj0t16, pj0t0_xor]
  try ac_rfl
private theorem pj0t16_lin : IsLin pj0t16 := pj0t16_xor
def pj0t17 (_d : B) : B := 0#32
private theorem pj0t17_xor (x y : B) : pj0t17 (x ^^^ y) = pj0t17 x ^^^ pj0t17 y := by
  simp [pj0t17]
private theorem pj0t17_lin : IsLin pj0t17 := pj0t17_xor
def pj0t18 (d : B) : B := sg1 (pj0t16 d)
private theorem pj0t18_xor (x y : B) : pj0t18 (x ^^^ y) = pj0t18 x ^^^ pj0t18 y := by
  simp only [pj0t18, pj0t16_xor, sg1_xor]
  try ac_rfl
private theorem pj0t18_lin : IsLin pj0t18 := pj0t18_xor
def pj0t19 (d : B) : B := sg1 (pj0t17 d)
private theorem pj0t19_xor (x y : B) : pj0t19 (x ^^^ y) = pj0t19 x ^^^ pj0t19 y := by
  simp only [pj0t19, pj0t17_xor, sg1_xor]
  try ac_rfl
private theorem pj0t19_lin : IsLin pj0t19 := pj0t19_xor
def pj0t20 (d : B) : B := sg1 (pj0t18 d)
private theorem pj0t20_xor (x y : B) : pj0t20 (x ^^^ y) = pj0t20 x ^^^ pj0t20 y := by
  simp only [pj0t20, pj0t18_xor, sg1_xor]
  try ac_rfl
private theorem pj0t20_lin : IsLin pj0t20 := pj0t20_xor
def pj0t21 (d : B) : B := sg1 (pj0t19 d)
private theorem pj0t21_xor (x y : B) : pj0t21 (x ^^^ y) = pj0t21 x ^^^ pj0t21 y := by
  simp only [pj0t21, pj0t19_xor, sg1_xor]
  try ac_rfl
private theorem pj0t21_lin : IsLin pj0t21 := pj0t21_xor
def pj0t22 (d : B) : B := sg1 (pj0t20 d)
private theorem pj0t22_xor (x y : B) : pj0t22 (x ^^^ y) = pj0t22 x ^^^ pj0t22 y := by
  simp only [pj0t22, pj0t20_xor, sg1_xor]
  try ac_rfl
private theorem pj0t22_lin : IsLin pj0t22 := pj0t22_xor
def pj0t23 (d : B) : B := sg1 (pj0t21 d) ^^^ pj0t16 d
private theorem pj0t23_xor (x y : B) : pj0t23 (x ^^^ y) = pj0t23 x ^^^ pj0t23 y := by
  simp only [pj0t23, pj0t21_xor, pj0t16_xor, sg1_xor]
  try ac_rfl
private theorem pj0t23_lin : IsLin pj0t23 := pj0t23_xor
def pj0t24 (d : B) : B := sg1 (pj0t22 d) ^^^ pj0t17 d
private theorem pj0t24_xor (x y : B) : pj0t24 (x ^^^ y) = pj0t24 x ^^^ pj0t24 y := by
  simp only [pj0t24, pj0t22_xor, pj0t17_xor, sg1_xor]
  try ac_rfl
private theorem pj0t24_lin : IsLin pj0t24 := pj0t24_xor
def pj0t25 (d : B) : B := sg1 (pj0t23 d) ^^^ pj0t18 d
private theorem pj0t25_xor (x y : B) : pj0t25 (x ^^^ y) = pj0t25 x ^^^ pj0t25 y := by
  simp only [pj0t25, pj0t23_xor, pj0t18_xor, sg1_xor]
  try ac_rfl
private theorem pj0t25_lin : IsLin pj0t25 := pj0t25_xor
def pj0t26 (d : B) : B := sg1 (pj0t24 d) ^^^ pj0t19 d
private theorem pj0t26_xor (x y : B) : pj0t26 (x ^^^ y) = pj0t26 x ^^^ pj0t26 y := by
  simp only [pj0t26, pj0t24_xor, pj0t19_xor, sg1_xor]
  try ac_rfl
private theorem pj0t26_lin : IsLin pj0t26 := pj0t26_xor
def pj0t27 (d : B) : B := sg1 (pj0t25 d) ^^^ pj0t20 d
private theorem pj0t27_xor (x y : B) : pj0t27 (x ^^^ y) = pj0t27 x ^^^ pj0t27 y := by
  simp only [pj0t27, pj0t25_xor, pj0t20_xor, sg1_xor]
  try ac_rfl
private theorem pj0t27_lin : IsLin pj0t27 := pj0t27_xor
def pj0t28 (d : B) : B := sg1 (pj0t26 d) ^^^ pj0t21 d
private theorem pj0t28_xor (x y : B) : pj0t28 (x ^^^ y) = pj0t28 x ^^^ pj0t28 y := by
  simp only [pj0t28, pj0t26_xor, pj0t21_xor, sg1_xor]
  try ac_rfl
private theorem pj0t28_lin : IsLin pj0t28 := pj0t28_xor
def pj0t29 (d : B) : B := sg1 (pj0t27 d) ^^^ pj0t22 d
private theorem pj0t29_xor (x y : B) : pj0t29 (x ^^^ y) = pj0t29 x ^^^ pj0t29 y := by
  simp only [pj0t29, pj0t27_xor, pj0t22_xor, sg1_xor]
  try ac_rfl
private theorem pj0t29_lin : IsLin pj0t29 := pj0t29_xor
def pj0t30 (d : B) : B := sg1 (pj0t28 d) ^^^ pj0t23 d
private theorem pj0t30_xor (x y : B) : pj0t30 (x ^^^ y) = pj0t30 x ^^^ pj0t30 y := by
  simp only [pj0t30, pj0t28_xor, pj0t23_xor, sg1_xor]
  try ac_rfl
private theorem pj0t30_lin : IsLin pj0t30 := pj0t30_xor
def pj0t31 (d : B) : B := sg1 (pj0t29 d) ^^^ pj0t24 d ^^^ sg0 (pj0t16 d)
private theorem pj0t31_xor (x y : B) : pj0t31 (x ^^^ y) = pj0t31 x ^^^ pj0t31 y := by
  simp only [pj0t31, pj0t29_xor, pj0t24_xor, pj0t16_xor, sg1_xor, sg0_xor]
  try ac_rfl
private theorem pj0t31_lin : IsLin pj0t31 := pj0t31_xor
def pj0t32 (d : B) : B := sg1 (pj0t30 d) ^^^ pj0t25 d ^^^ sg0 (pj0t17 d) ^^^ pj0t16 d
private theorem pj0t32_xor (x y : B) : pj0t32 (x ^^^ y) = pj0t32 x ^^^ pj0t32 y := by
  simp only [pj0t32, pj0t30_xor, pj0t25_xor, pj0t17_xor, pj0t16_xor, sg1_xor, sg0_xor]
  try ac_rfl
private theorem pj0t32_lin : IsLin pj0t32 := pj0t32_xor
def pj0t33 (d : B) : B := sg1 (pj0t31 d) ^^^ pj0t26 d ^^^ sg0 (pj0t18 d) ^^^ pj0t17 d
private theorem pj0t33_xor (x y : B) : pj0t33 (x ^^^ y) = pj0t33 x ^^^ pj0t33 y := by
  simp only [pj0t33, pj0t31_xor, pj0t26_xor, pj0t18_xor, pj0t17_xor, sg1_xor, sg0_xor]
  try ac_rfl
private theorem pj0t33_lin : IsLin pj0t33 := pj0t33_xor

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem echo_W14_to_W31_is_commutator (d : B) : pj14t31 d = C01 d :=
  lin_eq_of_basis _ _ pj14t31_lin C01_lin (by decide +kernel) d

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem echo_W15_to_W32_is_commutator (d : B) : pj15t32 d = C01 d :=
  lin_eq_of_basis _ _ pj15t32_lin C01_lin (by decide +kernel) d

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem echo_W0_to_W33_is_commutator (d : B) : pj0t33 d = C01 d :=
  lin_eq_of_basis _ _ pj0t33_lin C01_lin (by decide +kernel) d

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem echo_zero_W14_W23 (d : B) : pj14t23 d = 0#32 :=
  lin_zero_of_basis _ pj14t23_lin (by decide +kernel) d
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem echo_zero_W14_W27 (d : B) : pj14t27 d = 0#32 :=
  lin_zero_of_basis _ pj14t27_lin (by decide +kernel) d
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem echo_zero_W15_W24 (d : B) : pj15t24 d = 0#32 :=
  lin_zero_of_basis _ pj15t24_lin (by decide +kernel) d
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem echo_zero_W15_W28 (d : B) : pj15t28 d = 0#32 :=
  lin_zero_of_basis _ pj15t28_lin (by decide +kernel) d
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem echo_zero_W0_W25 (d : B) : pj0t25 d = 0#32 :=
  lin_zero_of_basis _ pj0t25_lin (by decide +kernel) d
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem echo_zero_W0_W29 (d : B) : pj0t29 d = 0#32 :=
  lin_zero_of_basis _ pj0t29_lin (by decide +kernel) d

/-- consequence: `H = 2^31` (indeed any of the four bits 28..31) gives a dark word at 31/32/33. -/
theorem echo_H_dark_words :
    pj14t31 (unitN 31) = 0#32 ∧ pj15t32 (unitN 31) = 0#32 ∧ pj0t33 (unitN 31) = 0#32 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [echo_W14_to_W31_is_commutator]; exact comm256_top_bit_in_kernel
  · rw [echo_W15_to_W32_is_commutator]; exact comm256_top_bit_in_kernel
  · rw [echo_W0_to_W33_is_commutator]; exact comm256_top_bit_in_kernel

-- ============================================================================
-- Axiom report (one line per public theorem; checked by the corpus verifier)
-- ============================================================================

#print axioms rotr_lin
#print axioms lin_ext_basis
#print axioms comm_lin
#print axioms comm_Sg0_Sg1_zero
#print axioms comm_s0_s1_pow4
#print axioms comm_s0_s1_pow3_ne
#print axioms comm_s0_S0_sq
#print axioms comm_s0_S0_ne
#print axioms comm_s0_S1_sq
#print axioms comm_s0_S1_ne
#print axioms comm_s1_S1_pow5
#print axioms comm_s1_S1_pow4_ne
#print axioms comm_s1_S0_pow5_eq
#print axioms comm_s1_S0_fixed
#print axioms comm_s1_S0_fixed_ne
#print axioms comm_s1_S0_not_nilpotent
#print axioms comm512_pow3
#print axioms comm512_pow2_ne
#print axioms comm512_top_bit_not_in_kernel
#print axioms comm512_bit60_in_kernel
#print axioms comm512_top_plus_bit9_in_kernel
#print axioms comm256_top_bit_in_kernel
#print axioms step21_family_naf5_witness
#print axioms odd_law_needs_e19_bit0_inactive
#print axioms odd_law_needs_xE20_bit25
#print axioms odd_law_needs_dE18_zero
#print axioms zE14_mod16_escape_E16
#print axioms zE14_mod16_escape_E15
#print axioms zE14_mod16_escape_A16
#print axioms zE14_mod16_escape_A15
#print axioms zE14_real_mask_mod64_reachable
#print axioms echo_W14_to_W31_is_commutator
#print axioms echo_W15_to_W32_is_commutator
#print axioms echo_W0_to_W33_is_commutator
#print axioms echo_zero_W14_W23
#print axioms echo_zero_W14_W27
#print axioms echo_zero_W15_W24
#print axioms echo_zero_W15_W28
#print axioms echo_zero_W0_W25
#print axioms echo_zero_W0_W29
#print axioms echo_H_dark_words

end Sha256R39WeirdLeanSistersAndLoopholes
