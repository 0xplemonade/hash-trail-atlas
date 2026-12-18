/-
Wild14_E6W_ZeroWordLaws.lean
Pure-kernel Lean 4.35 formalization of the `E6W` (6-Word + Step-8/9/18 Bijectively Eliminated)
Zero-Word Collapse & Back-Boundary Theorems on `b = 31` (`K_31-CF3` / `LAMB_0108`):

Theorems formalized (100% universal over all `BitVec 32` words):
  1. `e6w_step18_diff_iff` & `e6w_step18_bijective_recovery`:
     Under `dA[17] = 0` and `dW[18] = 0`, two-lane SHA-256 Step 18 satisfies
     `E18R = E18L` and `A18R - A18L = 0x80000000#32` IF AND ONLY IF the two
     `W18`/`A18`/`E18`/`S0_18`-free difference equations (`EW18_diff` and `AE18_diff`) hold;
     and for EVERY chosen `w18 : W32`, `(E18, A18L, A18R)` are uniquely recovered.
  2. `b31_zA10_11_zE11_step11_collapse`, `b31_zA10_11_zE11_step12_collapse`,
     & `b31_zA10_11_zE11_step15_vanishing`:
     When `dA[10] = dA[11] = dE[11] = 0`:
       - Step 11: universal `dMaj11 = maj32 A10 A9R A8R - maj32 A10 A9L A8L = 0#32`,
         and at every bit `i < 32` where `A9` flips and `A8` is equal, `A10[i] = A8[i]`.
       - Step 12: `dS1(E11) = 0#32`, `A8R + E8R = A8L + E8L`, and
         `E12R - E12L = (ch32 E11 E10R E9R - ch32 E11 E10L E9L) + 0xffdfd000#32`.
       - Step 15: `A11` and `E11` vanish identically from both `E15R - E15L` and `A15R - A15L`.
  3. `b31_all12k_step18_dA14_mod64_zero` & `b31_all12k_ze14_step18_carry_chain_and_e17_xor`:
     - Universally on `ALL12K` / `ALL110K` (for BOTH `xA16 ∈ {0x06020000, 0x0a020000}`):
       `(A14R - A14L) &&& 0x3f#32 = 0#32` and `(A14R ^^^ A14L) &&& 0x3f#32 = 0#32`.
     - Under `ALL12K + zE14` (`E14R = E14L`):
       `(S1 E17R - S1 E17L).toNat % 64 ∈ {23, 25, 39, 41}` (`±23, ±25 mod 64`),
       which FORCES:
         (a) 5-bit mandatory `E[15]` carry-chain: `E15L.getLsbD b = E16L.getLsbD 0` for all `b < 5`,
         (b) full 6-bit active XOR mask: `(E15R ^^^ E15L) &&& 0x3f#32 = 0x3f#32`, and
         (c) mandatory bit-5/4 inequality: `(E17L.getLsbD 5 ^^ E17L.getLsbD 4) = true`.
  4. `b31_dual_xa16_std_sound`, `b31_dual_xa16_alt_sound`, `b31_dual_xa16_exact_hw3_iff`,
     & `b31_dual_xa16_step19_maj_zero_cost`:
     - BOTH `u={26,25,17}` (`xA16 = 0x06020000#32`) AND `u={27,17}, n={25}` (`xA16 = 0x0a020000#32`)
       satisfy `AR16 - AL16 = 0xf9fe0000#32` (`= -0x06020000#32`) with identical Hamming weight 3!
     - Exact `↔` classification: `popcount32 ((AL16 + 0xf9fe0000#32) ^^^ AL16) = 3` holds
       IF AND ONLY IF `(AL16 + 0xf9fe0000#32) ^^^ AL16 ∈ {0x06020000#32, 0x0a020000#32}`,
       doubling the `hw=3` `A[16]` space from `2^29` to `2^30` with identical 4-bit Step-19
       `dMaj19 = 0` condition (zero extra tail cost!).
  5. `b31_all110k_step17_dA13_odd_and_zA13_unsat` (bonus discovery from census):
     Universally on `M05`, `ALL12K`, AND `ALL110K`, for BOTH `hw=3` `xA[16] ∈ {0x06020000, 0x0a020000}`,
     `(A13R ^^^ A13L).getLsbD 0 = true` (pure-unit clause `[dA[13][0]]`), proving `zA13` is
     universally UNSAT!

Verification policy:
  - Pure Lean 4.35 kernel proofs ONLY (NO sorry, NO bv_decide, NO native_decide,
    NO custom axioms, NO maxRecDepth overrides).
  - Checked via `#print axioms` on every public theorem.
-/

namespace Wild14E6WZeroWordLaws

abbrev W32 := BitVec 32

-- ============================================================================
-- Exact FIPS-180-4 SHA-256 32-bit Primitives (Pure Kernel)
-- ============================================================================

def ror32 (x : W32) (n : Nat) : W32 :=
  BitVec.rotateRight x n

def S0 (x : W32) : W32 :=
  ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22

def S1 (x : W32) : W32 :=
  ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25

def ch32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) + popcountAux k (n / 2)

def popcount32 (x : W32) : Nat :=
  popcountAux 32 x.toNat

structure ShaState where
  a : W32
  b : W32
  c : W32
  d : W32
  e : W32
  f : W32
  g : W32
  h : W32
  deriving DecidableEq, Repr

def shaStep (s : ShaState) (k w : W32) : ShaState :=
  let t1 := s.h + S1 s.e + ch32 s.e s.f s.g + k + w
  let t2 := S0 s.a + maj32 s.a s.b s.c
  { a := t1 + t2
    b := s.a
    c := s.b
    d := s.c
    e := s.d + t1
    f := s.e
    g := s.f
    h := s.g }

-- ============================================================================
-- Core Pure-Kernel BitVec 32 Ring & Bitwise Helpers
-- ============================================================================

private theorem w32_add_comm (a b : W32) : a + b = b + a := BitVec.add_comm a b
private theorem w32_add_assoc (a b c : W32) : a + b + c = a + (b + c) := BitVec.add_assoc a b c
private theorem w32_sub_eq (a b : W32) : a - b = a + (-b) := BitVec.sub_eq_add_neg a b

private theorem w32_add_neg_self (b : W32) : b + (-b) = 0#32 := by
  rw [← w32_sub_eq, BitVec.sub_self]

private theorem w32_sub_add_cancel (a b : W32) : (a - b) + b = a := by
  rw [w32_sub_eq, w32_add_assoc, w32_add_comm (-b) b, w32_add_neg_self, BitVec.add_zero]

private theorem w32_add_sub_cancel_right (a b : W32) : (a + b) - b = a := by
  rw [w32_sub_eq, w32_add_assoc, w32_add_neg_self, BitVec.add_zero]

private theorem w32_add_sub_cancel_left (a b : W32) : (a + b) - a = b := by
  rw [w32_add_comm, w32_add_sub_cancel_right]

private theorem w32_sub_add_sub (a b c d : W32) : (a + c) - (b + d) = (a - b) + (c - d) := by
  rw [w32_sub_eq, BitVec.neg_add, w32_sub_eq (-b) d, w32_sub_eq a b, w32_sub_eq c d]
  rw [w32_add_assoc, ← w32_add_assoc c (-b) (-d), w32_add_comm c (-b),
      w32_add_assoc (-b) c (-d), ← w32_add_assoc a (-b)]

private theorem w32_add_sub_add_right (a b c : W32) : (a + c) - (b + c) = a - b := by
  rw [w32_sub_add_sub, BitVec.sub_self, BitVec.add_zero]

private theorem w32_add_sub_add_left (c a b : W32) : (c + a) - (c + b) = a - b := by
  rw [w32_sub_add_sub, BitVec.sub_self, BitVec.zero_add]

private theorem w32_add_left_cancel {c a b : W32} (h : c + a = c + b) : a = b := by
  have h1 := congrArg (fun x => x - c) h
  simpa only [w32_add_sub_cancel_left] using h1

private theorem w32_add_right_cancel {c a b : W32} (h : a + c = b + c) : a = b := by
  have h1 := congrArg (fun x => x - c) h
  simpa only [w32_add_sub_cancel_right] using h1

private theorem w32_msb_add_self : (0x80000000#32 : W32) + 0x80000000#32 = 0#32 := by decide

private theorem ror32_getLsbD (x : W32) (n i : Nat) (hi : i < 32) :
    (ror32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  have hm : (i + n) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hm]
  simp only [ror32, BitVec.getElem_rotateRight]
  split <;> (congr 1; omega)

private theorem S0_xor (x y : W32) : S0 (x ^^^ y) = S0 x ^^^ S0 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [S0, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi]
  cases x.getLsbD ((i + 2) % 32) <;> cases y.getLsbD ((i + 2) % 32) <;>
  cases x.getLsbD ((i + 13) % 32) <;> cases y.getLsbD ((i + 13) % 32) <;>
  cases x.getLsbD ((i + 22) % 32) <;> cases y.getLsbD ((i + 22) % 32) <;> rfl

private theorem S1_xor (x y : W32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [S1, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi]
  cases x.getLsbD ((i + 6) % 32) <;> cases y.getLsbD ((i + 6) % 32) <;>
  cases x.getLsbD ((i + 11) % 32) <;> cases y.getLsbD ((i + 11) % 32) <;>
  cases x.getLsbD ((i + 25) % 32) <;> cases y.getLsbD ((i + 25) % 32) <;> rfl

private theorem pow2_17 : (2 ^ 17 : Nat) = 131072 := by
  have h8 : (2 ^ 8 : Nat) = 256 := rfl
  have h16 : (2 ^ 16 : Nat) = 65536 := by rw [show 16 = 8 + 8 from rfl, Nat.pow_add, h8]
  rw [Nat.pow_succ, h16]

private theorem pow2_25 : (2 ^ 25 : Nat) = 33554432 := by
  have h8 : (2 ^ 8 : Nat) = 256 := rfl
  rw [show 25 = 17 + 8 from rfl, Nat.pow_add, pow2_17, h8]

private theorem pow2_30 : (2 ^ 30 : Nat) = 1073741824 := by
  have h5 : (2 ^ 5 : Nat) = 32 := rfl
  rw [show 30 = 25 + 5 from rfl, Nat.pow_add, pow2_25, h5]

private theorem pow2_31 : (2 ^ 31 : Nat) = 2147483648 := by rw [Nat.pow_succ, pow2_30]
private theorem pow2_32 : (2 ^ 32 : Nat) = 4294967296 := by rw [Nat.pow_succ, pow2_31]

private theorem w32_ofNat_toNat (n : Nat) (h : n < 4294967296) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, pow2_32]; exact Nat.mod_eq_of_lt h

private theorem w32_toNat_msb : (0x80000000#32 : W32).toNat = 2147483648 :=
  w32_ofNat_toNat 2147483648 (by omega)

private theorem w32_toNat_3f : (0x3f#32 : W32).toNat = 63 :=
  w32_ofNat_toNat 63 (by omega)

private theorem w32_toNat_f9fe : (0xf9fe0000#32 : W32).toNat = 4194172928 :=
  w32_ofNat_toNat 4194172928 (by omega)

private theorem w32_toNat_0602 : (0x06020000#32 : W32).toNat = 100794368 :=
  w32_ofNat_toNat 100794368 (by omega)

private theorem w32_toNat_0a02 : (0x0a020000#32 : W32).toNat = 167903232 :=
  w32_ofNat_toNat 167903232 (by omega)

private theorem w32_xor_msb_eq_add_msb (x : W32) : x ^^^ 0x80000000#32 = x + 0x80000000#32 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  rw [pow2_32] at hlt
  have hq : x.toNat / 2147483648 = 0 ∨ x.toNat / 2147483648 = 1 := by omega
  have hadd : (x + 0x80000000#32).toNat = (x.toNat + 2147483648) % 4294967296 := by
    rw [BitVec.toNat_add, w32_toNat_msb, pow2_32]
  have hxor : (x ^^^ 0x80000000#32).toNat = x.toNat ^^^ 2147483648 := by
    rw [BitVec.toNat_xor, w32_toNat_msb]
  rw [hadd, hxor]
  have hdiv : (x.toNat ^^^ 2147483648) / 2 ^ 31 = (x.toNat / 2 ^ 31) ^^^ (2147483648 / 2 ^ 31) :=
    Nat.xor_div_two_pow
  have hmod : (x.toNat ^^^ 2147483648) % 2 ^ 31 = (x.toNat % 2 ^ 31) ^^^ (2147483648 % 2 ^ 31) :=
    Nat.xor_mod_two_pow
  rw [pow2_31] at hdiv hmod
  have h21 : (2147483648 : Nat) / 2147483648 = 1 := by omega
  have h20 : (2147483648 : Nat) % 2147483648 = 0 := by omega
  rw [h21] at hdiv
  rw [h20, Nat.xor_zero] at hmod
  have hrecon : x.toNat ^^^ 2147483648 = 2147483648 * ((x.toNat ^^^ 2147483648) / 2147483648) +
      (x.toNat ^^^ 2147483648) % 2147483648 := by omega
  rw [hrecon, hdiv, hmod]
  rcases hq with h0 | h1
  · rw [h0]; change 2147483648 * 1 + x.toNat % 2147483648 = _; omega
  · rw [h1]; change 2147483648 * 0 + x.toNat % 2147483648 = _; omega

-- ============================================================================
-- THEOREM 1: E6W Step-18 Bijective Elimination (W18, A18, E18, S0_18 Eliminated!)
-- ============================================================================

/-- Exact Step-18 `EW` difference equation (`W18`, `E18`, `k18` completely eliminated). -/
def EW18_diff (a14L a14R e14L e14R e17L e17R e16L e16R e15L e15R : W32) : Prop :=
  a14R + e14R + S1 e17R + ch32 e17R e16R e15R =
    a14L + e14L + S1 e17L + ch32 e17L e16L e15L

/-- Exact Step-18 `AE` difference equation (`A18`, `E18`, `S0_18` completely eliminated). -/
def AE18_diff (a17 a16L a16R a15L a15R a14L a14R : W32) : Prop :=
  a14R + maj32 a17 a16L a15L = a14L + maj32 a17 a16R a15R + 0x80000000#32

private theorem step18_e_rearrange (d h s1 ch k w : W32) :
    d + (h + s1 + ch + k + w) = (d + h + s1 + ch) + (k + w) := by
  rw [w32_add_assoc (h + s1 + ch) k w]
  rw [← w32_add_assoc d (h + s1 + ch) (k + w)]
  rw [← w32_add_assoc d (h + s1) ch, ← w32_add_assoc d h s1]

/-- **Theorem 1a (`e6w_step18_diff_iff`)**:
    For ANY common `a17`, `k18`, `w18` and arbitrary left/right Step-17 state words,
    SHA-256 Step 18 satisfies `E18R = E18L` and `A18R - A18L = 0x80000000#32`
    IF AND ONLY IF `EW18_diff` and `AE18_diff` hold! -/
theorem e6w_step18_diff_iff
    (a17 a16L a16R a15L a15R a14L a14R : W32)
    (e17L e17R e16L e16R e15L e15R e14L e14R : W32)
    (k18 w18 : W32) :
    let s17L : ShaState := { a := a17, b := a16L, c := a15L, d := a14L, e := e17L, f := e16L, g := e15L, h := e14L }
    let s17R : ShaState := { a := a17, b := a16R, c := a15R, d := a14R, e := e17R, f := e16R, g := e15R, h := e14R }
    let s18L := shaStep s17L k18 w18
    let s18R := shaStep s17R k18 w18
    (s18R.e = s18L.e ∧ s18R.a - s18L.a = 0x80000000#32) ↔
      (EW18_diff a14L a14R e14L e14R e17L e17R e16L e16R e15L e15R ∧
       AE18_diff a17 a16L a16R a15L a15R a14L a14R) := by
  dsimp only [shaStep, EW18_diff, AE18_diff]
  have he_iff :
      a14R + (e14R + S1 e17R + ch32 e17R e16R e15R + k18 + w18) =
      a14L + (e14L + S1 e17L + ch32 e17L e16L e15L + k18 + w18) ↔
      a14R + e14R + S1 e17R + ch32 e17R e16R e15R =
      a14L + e14L + S1 e17L + ch32 e17L e16L e15L := by
    rw [step18_e_rearrange, step18_e_rearrange]
    exact ⟨w32_add_right_cancel, fun h => congrArg (· + (k18 + w18)) h⟩
  generalize ht1L : e14L + S1 e17L + ch32 e17L e16L e15L + k18 + w18 = t1L at he_iff ⊢
  generalize ht1R : e14R + S1 e17R + ch32 e17R e16R e15R + k18 + w18 = t1R at he_iff ⊢
  generalize hmL : maj32 a17 a16L a15L = mL
  generalize hmR : maj32 a17 a16R a15R = mR
  constructor
  · rintro ⟨he, ha⟩
    refine ⟨he_iff.mp he, ?_⟩
    have ht1 : t1R - t1L = a14L - a14R := by
      have h1 : (a14R + t1R) - (a14R + t1L) = (a14L + t1L) - (a14R + t1L) := by rw [he]
      rw [w32_add_sub_add_left, w32_add_sub_add_right] at h1
      exact h1
    rw [w32_sub_add_sub, ht1, w32_add_sub_add_left, ← w32_sub_add_sub] at ha
    have h3 : a14L + mR = 0x80000000#32 + (a14R + mL) := by
      have htmp := congrArg (· + (a14R + mL)) ha
      simpa only [w32_sub_add_cancel] using htmp
    have h4 := congrArg (· + 0x80000000#32) h3
    rw [w32_add_comm 0x80000000#32 (a14R + mL), w32_add_assoc (a14R + mL) 0x80000000#32 0x80000000#32,
        w32_msb_add_self, BitVec.add_zero] at h4
    exact h4.symm
  · rintro ⟨hew, hae⟩
    have he : a14R + t1R = a14L + t1L := he_iff.mpr hew
    refine ⟨he, ?_⟩
    have ht1 : t1R - t1L = a14L - a14R := by
      have h1 : (a14R + t1R) - (a14R + t1L) = (a14L + t1L) - (a14R + t1L) := by rw [he]
      rw [w32_add_sub_add_left, w32_add_sub_add_right] at h1
      exact h1
    rw [w32_sub_add_sub, ht1, w32_add_sub_add_left, ← w32_sub_add_sub]
    have h3 := congrArg (· + 0x80000000#32) hae
    rw [w32_add_assoc (a14L + mR) 0x80000000#32 0x80000000#32, w32_msb_add_self, BitVec.add_zero] at h3
    rw [← h3, w32_add_sub_cancel_left]

/-- **Theorem 1b (`e6w_step18_bijective_recovery`)**:
    Given `EW18_diff` and `AE18_diff`, for EVERY choice of `w18 : W32` there exists a UNIQUE
    triple `(e18, a18L, a18R)` matching both SHA-256 Step-18 lanes with `e18R = e18L = e18`
    and `a18R - a18L = 0x80000000#32`, with explicit closed-form recovery formulas. -/
theorem e6w_step18_bijective_recovery
    (a17 a16L a16R a15L a15R a14L a14R : W32)
    (e17L e17R e16L e16R e15L e15R e14L e14R : W32)
    (k18 w18 : W32)
    (hew : EW18_diff a14L a14R e14L e14R e17L e17R e16L e16R e15L e15R)
    (hae : AE18_diff a17 a16L a16R a15L a15R a14L a14R) :
    let s17L : ShaState := { a := a17, b := a16L, c := a15L, d := a14L, e := e17L, f := e16L, g := e15L, h := e14L }
    let s17R : ShaState := { a := a17, b := a16R, c := a15R, d := a14R, e := e17R, f := e16R, g := e15R, h := e14R }
    let s18L := shaStep s17L k18 w18
    let s18R := shaStep s17R k18 w18
    let e18_rec  := a14L + e14L + S1 e17L + ch32 e17L e16L e15L + k18 + w18
    let a18L_rec := e18_rec + S0 a17 + maj32 a17 a16L a15L - a14L
    let a18R_rec := a18L_rec + 0x80000000#32
    (s18L.e = e18_rec ∧ s18R.e = e18_rec ∧ s18L.a = a18L_rec ∧ s18R.a = a18R_rec) ∧
    (∀ e18 a18L a18R : W32,
      s18L.e = e18 → s18R.e = e18 → s18L.a = a18L → s18R.a = a18R →
      e18 = e18_rec ∧ a18L = a18L_rec ∧ a18R = a18R_rec) := by
  have hiff := (e6w_step18_diff_iff a17 a16L a16R a15L a15R a14L a14R
    e17L e17R e16L e16R e15L e15R e14L e14R k18 w18).mpr ⟨hew, hae⟩
  rcases hiff with ⟨he_eq, ha_diff⟩
  have heL : (shaStep { a := a17, b := a16L, c := a15L, d := a14L, e := e17L, f := e16L, g := e15L, h := e14L } k18 w18).e =
      a14L + e14L + S1 e17L + ch32 e17L e16L e15L + k18 + w18 := by
    dsimp only [shaStep]
    rw [step18_e_rearrange, ← w32_add_assoc]
  have heR : (shaStep { a := a17, b := a16R, c := a15R, d := a14R, e := e17R, f := e16R, g := e15R, h := e14R } k18 w18).e =
      a14L + e14L + S1 e17L + ch32 e17L e16L e15L + k18 + w18 := by
    rw [he_eq, heL]
  have haL : (shaStep { a := a17, b := a16L, c := a15L, d := a14L, e := e17L, f := e16L, g := e15L, h := e14L } k18 w18).a =
      (a14L + e14L + S1 e17L + ch32 e17L e16L e15L + k18 + w18) + S0 a17 + maj32 a17 a16L a15L - a14L := by
    rw [← heL]
    dsimp only [shaStep]
    generalize e14L + S1 e17L + ch32 e17L e16L e15L + k18 + w18 = t1
    rw [w32_add_assoc (a14L + t1) (S0 a17) (maj32 a17 a16L a15L),
        w32_add_assoc a14L t1 (S0 a17 + maj32 a17 a16L a15L),
        w32_add_sub_cancel_left]
  have haR : (shaStep { a := a17, b := a16R, c := a15R, d := a14R, e := e17R, f := e16R, g := e15R, h := e14R } k18 w18).a =
      ((a14L + e14L + S1 e17L + ch32 e17L e16L e15L + k18 + w18) + S0 a17 + maj32 a17 a16L a15L - a14L) + 0x80000000#32 := by
    have htmp := congrArg (· + (shaStep { a := a17, b := a16L, c := a15L, d := a14L, e := e17L, f := e16L, g := e15L, h := e14L } k18 w18).a) ha_diff
    rw [w32_sub_add_cancel, w32_add_comm] at htmp
    rw [htmp, haL]
  refine ⟨⟨heL, heR, haL, haR⟩, ?_⟩
  intro e18 a18L a18R h1 _ h3 h4
  exact ⟨h1.symm.trans heL, h3.symm.trans haL, h4.symm.trans haR⟩

-- ============================================================================
-- THEOREM 2: `zA10_11 + zE11` Step-11 / Step-12 / Step-15 Collapse Laws
-- ============================================================================

/-- **Theorem 2a (`b31_zA10_11_zE11_step11_collapse`)**:
    Whenever `dA[10] = 0`, `dA[11] = 0`, `dE[11] = 0` (with common `A[7]`):
      1. `maj32 a10 a9R a8R = maj32 a10 a9L a8L` (universal `dMaj11 = 0`!),
      2. `S1 e11 - S1 e11 = 0#32` (`dS1(E11) = 0`),
      3. At every bit `i < 32` where `a9` flips and `a8` is equal, `a10[i] = a8L[i]`. -/
theorem b31_zA10_11_zE11_step11_collapse
    (a11 a10 a9L a9R a8L a8R a7 e11 : W32)
    (hAE_L : a11 + a7 = e11 + (S0 a10 + maj32 a10 a9L a8L))
    (hAE_R : a11 + a7 = e11 + (S0 a10 + maj32 a10 a9R a8R)) :
    (maj32 a10 a9R a8R = maj32 a10 a9L a8L) ∧
    (maj32 a10 a9R a8R - maj32 a10 a9L a8L = 0#32) ∧
    (S1 e11 - S1 e11 = 0#32) ∧
    (∀ i, i < 32 → a9R.getLsbD i ≠ a9L.getLsbD i → a8R.getLsbD i = a8L.getLsbD i →
      a10.getLsbD i = a8L.getLsbD i) := by
  have h1 : S0 a10 + maj32 a10 a9R a8R = S0 a10 + maj32 a10 a9L a8L :=
    w32_add_left_cancel (hAE_R.symm.trans hAE_L)
  have hmaj : maj32 a10 a9R a8R = maj32 a10 a9L a8L := w32_add_left_cancel h1
  refine ⟨hmaj, by rw [hmaj, BitVec.sub_self], BitVec.sub_self _, ?_⟩
  intro i hi ha9 ha8
  have hmi := congrArg (fun v => v.getLsbD i) hmaj
  simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha8] at hmi
  cases h10 : a10.getLsbD i <;> cases h8 : a8L.getLsbD i <;>
  cases h9L : a9L.getLsbD i <;> cases h9R : a9R.getLsbD i <;> simp_all

/-- **Theorem 2b (`b31_zA10_11_zE11_step12_collapse`)**:
    Under `b = 31` (`A8R = A8L ^^^ 2^31`, `E8R = E8L ^^^ 2^31`, `W12R = W12L + 0xffdfd000#32`)
    and `zE11` (`E11R = E11L = e11`):
      `dS1(E11) = 0#32`, `A8R + E8R = A8L + E8L`, and
      `E12R - E12L = (ch32 e11 e10R e9R - ch32 e11 e10L e9L) + 0xffdfd000#32`. -/
theorem b31_zA10_11_zE11_step12_collapse
    (a8L e8L e11 e10L e10R e9L e9R k12 w12L : W32) :
    let a8R  := a8L ^^^ 0x80000000#32
    let e8R  := e8L ^^^ 0x80000000#32
    let w12R := w12L + 0xffdfd000#32
    let e12L := a8L + (e8L + S1 e11 + ch32 e11 e10L e9L + k12 + w12L)
    let e12R := a8R + (e8R + S1 e11 + ch32 e11 e10R e9R + k12 + w12R)
    (S1 e11 - S1 e11 = 0#32) ∧
    (a8R + e8R = a8L + e8L) ∧
    (e12R - e12L = (ch32 e11 e10R e9R - ch32 e11 e10L e9L) + 0xffdfd000#32) := by
  have hae8 : (a8L ^^^ 0x80000000#32) + (e8L ^^^ 0x80000000#32) = a8L + e8L := by
    rw [w32_xor_msb_eq_add_msb, w32_xor_msb_eq_add_msb]
    rw [w32_add_assoc, ← w32_add_assoc 0x80000000#32 e8L 0x80000000#32,
        w32_add_comm 0x80000000#32 e8L, w32_add_assoc e8L 0x80000000#32 0x80000000#32,
        w32_msb_add_self, BitVec.add_zero]
  refine ⟨BitVec.sub_self _, hae8, ?_⟩
  have hL : a8L + (e8L + S1 e11 + ch32 e11 e10L e9L + k12 + w12L) =
      ((a8L + e8L + S1 e11) + (k12 + w12L)) + ch32 e11 e10L e9L := by
    rw [step18_e_rearrange, w32_add_assoc (a8L + e8L + S1 e11) (ch32 e11 e10L e9L) (k12 + w12L),
        w32_add_comm (ch32 e11 e10L e9L) (k12 + w12L), ← w32_add_assoc]
  have hR : (a8L ^^^ 0x80000000#32) + ((e8L ^^^ 0x80000000#32) + S1 e11 + ch32 e11 e10R e9R + k12 + (w12L + 0xffdfd000#32)) =
      ((a8L + e8L + S1 e11) + (k12 + w12L)) + (ch32 e11 e10R e9R + 0xffdfd000#32) := by
    rw [step18_e_rearrange, hae8, ← w32_add_assoc k12 w12L 0xffdfd000#32]
    rw [w32_add_assoc (a8L + e8L + S1 e11) (ch32 e11 e10R e9R) (k12 + w12L + 0xffdfd000#32),
        w32_add_comm (ch32 e11 e10R e9R) (k12 + w12L + 0xffdfd000#32)]
    rw [w32_add_assoc (k12 + w12L) 0xffdfd000#32 (ch32 e11 e10R e9R),
        w32_add_comm 0xffdfd000#32 (ch32 e11 e10R e9R), ← w32_add_assoc]
  rw [hL, hR, w32_add_sub_add_left]
  rw [w32_sub_eq, w32_add_comm (ch32 e11 e10R e9R) 0xffdfd000#32, w32_add_assoc,
      w32_add_comm 0xffdfd000#32, ← w32_sub_eq]

/-- **Theorem 2c (`b31_zA10_11_zE11_step15_vanishing`)**:
    When `dA[11] = dE[11] = dW[15] = 0`, both `A[11]` and `E[11]` vanish completely from
    the Step-15 `E` and `A` difference equations! -/
theorem b31_zA10_11_zE11_step15_vanishing
    (a14L a14R a13L a13R a12L a12R a11 : W32)
    (e14L e14R e13L e13R e12L e12R e11 : W32)
    (k15 w15 : W32) :
    let s14L : ShaState := { a := a14L, b := a13L, c := a12L, d := a11, e := e14L, f := e13L, g := e12L, h := e11 }
    let s14R : ShaState := { a := a14R, b := a13R, c := a12R, d := a11, e := e14R, f := e13R, g := e12R, h := e11 }
    let s15L := shaStep s14L k15 w15
    let s15R := shaStep s14R k15 w15
    (s15R.e - s15L.e =
      (S1 e14R - S1 e14L) + (ch32 e14R e13R e12R - ch32 e14L e13L e12L)) ∧
    (s15R.a - s15L.a =
      (s15R.e - s15L.e) + (S0 a14R - S0 a14L) + (maj32 a14R a13R a12R - maj32 a14L a13L a12L)) := by
  dsimp only [shaStep]
  have ht1 : (e11 + S1 e14R + ch32 e14R e13R e12R + k15 + w15) -
             (e11 + S1 e14L + ch32 e14L e13L e12L + k15 + w15) =
      (S1 e14R - S1 e14L) + (ch32 e14R e13R e12R - ch32 e14L e13L e12L) := by
    rw [w32_add_sub_add_right, w32_add_sub_add_right, w32_sub_add_sub, w32_add_sub_add_left]
  have he : (a11 + (e11 + S1 e14R + ch32 e14R e13R e12R + k15 + w15)) -
            (a11 + (e11 + S1 e14L + ch32 e14L e13L e12L + k15 + w15)) =
      (S1 e14R - S1 e14L) + (ch32 e14R e13R e12R - ch32 e14L e13L e12L) := by
    rw [w32_add_sub_add_left, ht1]
  refine ⟨he, ?_⟩
  rw [he, w32_sub_add_sub, ht1, w32_sub_add_sub, ← w32_add_assoc]

-- ============================================================================
-- THEOREM 3: ALL12K + zE14 Step-18 Mandatory 5-Bit E[15] Carry-Chain & E17[5] != E17[4]
-- ============================================================================

private theorem w32_toNat_mod64_eq_and3f (x : W32) :
    (x &&& 0x3f#32).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and, w32_toNat_3f, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem w32_and3f_zero_iff_mod64 (x : W32) :
    (x &&& 0x3f#32) = 0#32 ↔ x.toNat % 64 = 0 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [w32_toNat_mod64_eq_and3f] at hn
    exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [w32_toNat_mod64_eq_and3f]
    exact h

private theorem w32_add_mod64 (a b : W32) :
    (a + b).toNat % 64 = (a.toNat % 64 + b.toNat % 64) % 64 := by
  have hlt : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := by simp [BitVec.toNat_add]
  have hd : 64 ∣ 2 ^ 32 := by rw [pow2_32]; decide
  rw [hlt, Nat.mod_mod_of_dvd _ hd, Nat.add_mod]

private theorem w32_sub_mod64 (a b : W32) :
    (a - b).toNat % 64 = (a.toNat % 64 + 64 - b.toNat % 64) % 64 := by
  have h1 : (a - b + b).toNat % 64 = a.toNat % 64 := by rw [w32_sub_add_cancel]
  rw [w32_add_mod64] at h1
  have ha : a.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hb : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hsub : (a - b).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  omega

private theorem w32_getLsbD_toNat_div (x : W32) (k : Nat) :
    (if x.getLsbD k then 1 else 0) = (x.toNat / 2 ^ k) % 2 := by
  change (if x.toNat.testBit k then 1 else 0) = _
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases h : (x.toNat / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem w32_getLsbD_mod64_div (x : W32) (k : Nat) (hk : k < 6) :
    (if x.getLsbD k then 1 else 0) = ((x.toNat % 64) / 2 ^ k) % 2 := by
  rw [w32_getLsbD_toNat_div]
  have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem w32_mod64_eq_iff_getLsbD (a b : W32) :
    a.toNat % 64 = b.toNat % 64 ↔ ∀ i, i < 6 → a.getLsbD i = b.getLsbD i := by
  have hmod : ∀ x : W32, (x &&& 0x3f#32).toNat = x.toNat % 64 := w32_toNat_mod64_eq_and3f
  constructor
  · intro h i hi
    have heq : (a &&& 0x3f#32) = (b &&& 0x3f#32) := by
      apply BitVec.eq_of_toNat_eq; rw [hmod, hmod, h]
    have hbit := congrArg (fun v => v.getLsbD i) heq
    have hm : (0x3f#32 : W32).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simpa only [BitVec.getLsbD_and, hm, Bool.and_true] using hbit
  · intro h
    have heq : (a &&& 0x3f#32) = (b &&& 0x3f#32) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases h6 : i < 6
      · rw [h i h6]
      · have hm : (0x3f#32 : W32).getLsbD i = false := by
          change (63 : Nat).testBit i = false
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)
          rw [Nat.div_eq_of_lt (by omega)]; rfl
        rw [hm, Bool.and_false, Bool.and_false]
    have hn := congrArg BitVec.toNat heq
    rw [hmod, hmod] at hn
    exact hn

private theorem w32_toNat_mod64_bits (x : W32) :
    x.toNat % 64 =
      (if x.getLsbD 0 then 1 else 0) +
      (if x.getLsbD 1 then 2 else 0) +
      (if x.getLsbD 2 then 4 else 0) +
      (if x.getLsbD 3 then 8 else 0) +
      (if x.getLsbD 4 then 16 else 0) +
      (if x.getLsbD 5 then 32 else 0) := by
  have h0 : (if x.getLsbD 0 then 1 else 0) = (x.toNat % 64) % 2 := by
    have := w32_getLsbD_mod64_div x 0 (by decide); simpa using this
  have h1 : (if x.getLsbD 1 then 1 else 0) = ((x.toNat % 64) / 2) % 2 := w32_getLsbD_mod64_div x 1 (by decide)
  have h2 : (if x.getLsbD 2 then 1 else 0) = ((x.toNat % 64) / 4) % 2 := w32_getLsbD_mod64_div x 2 (by decide)
  have h3 : (if x.getLsbD 3 then 1 else 0) = ((x.toNat % 64) / 8) % 2 := w32_getLsbD_mod64_div x 3 (by decide)
  have h4 : (if x.getLsbD 4 then 1 else 0) = ((x.toNat % 64) / 16) % 2 := w32_getLsbD_mod64_div x 4 (by decide)
  have h5 : (if x.getLsbD 5 then 1 else 0) = ((x.toNat % 64) / 32) % 2 := w32_getLsbD_mod64_div x 5 (by decide)
  have f1 : (if x.getLsbD 1 then 2 else 0) = 2 * ((x.toNat % 64) / 2 % 2) := by
    cases hx : x.getLsbD 1 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega
  have f2 : (if x.getLsbD 2 then 4 else 0) = 4 * ((x.toNat % 64) / 4 % 2) := by
    cases hx : x.getLsbD 2 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> omega
  have f3 : (if x.getLsbD 3 then 8 else 0) = 8 * ((x.toNat % 64) / 8 % 2) := by
    cases hx : x.getLsbD 3 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega
  have f4 : (if x.getLsbD 4 then 16 else 0) = 16 * ((x.toNat % 64) / 16 % 2) := by
    cases hx : x.getLsbD 4 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at h4 ⊢ <;> omega
  have f5 : (if x.getLsbD 5 then 32 else 0) = 32 * ((x.toNat % 64) / 32 % 2) := by
    cases hx : x.getLsbD 5 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at h5 ⊢ <;> omega
  rw [h0, f1, f2, f3, f4, f5]
  have hlt : x.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  omega

/-- **Theorem 3a (`b31_all12k_step18_dA14_mod64_zero`)**:
    Universally on `ALL12K` / `ALL110K` (for BOTH `xA16 = 0x06020000` and `xA16 = 0x0a020000`,
    and EVEN WITHOUT `zE14`!): whenever `AE18_diff` holds with `(a16R ^^^ a16L) &&& 0x3f = 0`
    and `(a15R - a15L) &&& 0x3f = 0`, we have `(a14R - a14L) % 64 = 0`,
    `(a14R - a14L) &&& 0x3f#32 = 0#32`, and `(a14R ^^^ a14L) &&& 0x3f#32 = 0#32`! -/
theorem b31_all12k_step18_dA14_mod64_zero
    (a17 a16L a16R a15L a15R a14L a14R : W32)
    (hae  : AE18_diff a17 a16L a16R a15L a15R a14L a14R)
    (ha16 : (a16R ^^^ a16L) &&& 0x3f#32 = 0#32)
    (ha15 : (a15R - a15L) &&& 0x3f#32 = 0#32) :
    ((a14R - a14L).toNat % 64 = 0) ∧
    ((a14R - a14L) &&& 0x3f#32 = 0#32) ∧
    ((a14R ^^^ a14L) &&& 0x3f#32 = 0#32) := by
  have h15_mod : a15R.toNat % 64 = a15L.toNat % 64 := by
    have h0 := (w32_and3f_zero_iff_mod64 (a15R - a15L)).mp ha15
    rw [w32_sub_mod64] at h0
    have hR : a15R.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hL : a15L.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    omega
  have h15_bits : ∀ i, i < 6 → a15R.getLsbD i = a15L.getLsbD i :=
    (w32_mod64_eq_iff_getLsbD a15R a15L).mp h15_mod
  have h16_bits : ∀ i, i < 6 → a16R.getLsbD i = a16L.getLsbD i := by
    intro i hi
    have h0 := congrArg (fun v => v.getLsbD i) ha16
    have hm : (0x3f#32 : W32).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hm, Bool.and_true] at h0
    cases hR : a16R.getLsbD i <;> cases hL : a16L.getLsbD i <;> simp_all
  have hmaj_bits : ∀ i, i < 6 → (maj32 a17 a16R a15R).getLsbD i = (maj32 a17 a16L a15L).getLsbD i := by
    intro i hi
    simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, h16_bits i hi, h15_bits i hi]
  have hmaj_mod : (maj32 a17 a16R a15R).toNat % 64 = (maj32 a17 a16L a15L).toNat % 64 :=
    (w32_mod64_eq_iff_getLsbD _ _).mpr hmaj_bits
  have hmod_ae := congrArg (fun v : W32 => v.toNat % 64) hae
  rw [w32_add_mod64, w32_add_mod64, w32_add_mod64] at hmod_ae
  have hmsb : (0x80000000#32 : W32).toNat % 64 = 0 := by rw [w32_toNat_msb]
  rw [hmsb, hmaj_mod] at hmod_ae
  have h14_eq : a14R.toNat % 64 = a14L.toNat % 64 := by
    have hR : a14R.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hL : a14L.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hM : (maj32 a17 a16L a15L).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    omega
  have h14_sub : (a14R - a14L).toNat % 64 = 0 := by
    rw [w32_sub_mod64, h14_eq]; omega
  refine ⟨h14_sub, (w32_and3f_zero_iff_mod64 _).mpr h14_sub, ?_⟩
  have h14_bits := (w32_mod64_eq_iff_getLsbD a14R a14L).mp h14_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  by_cases h6 : i < 6
  · rw [h14_bits i h6, Bool.xor_self, Bool.false_and]
  · have hm : (0x3f#32 : W32).getLsbD i = false := by
      change (63 : Nat).testBit i = false
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    rw [hm, Bool.and_false]

private theorem S1_all12k_mask : S1 0x01084801#32 = 0x800000a9#32 := by decide

private theorem s1_diff_mod64_all12k (e17L e17R : W32)
    (he17 : e17R ^^^ e17L = 0x01084801#32) :
    let d := (S1 e17R - S1 e17L).toNat % 64
    d = 23 ∨ d = 25 ∨ d = 39 ∨ d = 41 := by
  have hS1x : S1 e17R ^^^ S1 e17L = 0x800000a9#32 := by
    rw [← S1_xor, he17, S1_all12k_mask]
  have hbit : ∀ i, i < 6 → (S1 e17R).getLsbD i = ((S1 e17L).getLsbD i ^^ (0x800000a9#32 : W32).getLsbD i) := by
    intro i hi
    have h0 := congrArg (fun v => v.getLsbD i) hS1x
    simp only [BitVec.getLsbD_xor] at h0
    cases hR : (S1 e17R).getLsbD i <;> cases hL : (S1 e17L).getLsbD i <;>
    cases hM : (0x800000a9#32 : W32).getLsbD i <;> simp_all
  have b0 := hbit 0 (by decide); have b1 := hbit 1 (by decide); have b2 := hbit 2 (by decide)
  have b3 := hbit 3 (by decide); have b4 := hbit 4 (by decide); have b5 := hbit 5 (by decide)
  have m0 : (0x800000a9#32 : W32).getLsbD 0 = true  := rfl
  have m1 : (0x800000a9#32 : W32).getLsbD 1 = false := rfl
  have m2 : (0x800000a9#32 : W32).getLsbD 2 = false := rfl
  have m3 : (0x800000a9#32 : W32).getLsbD 3 = true  := rfl
  have m4 : (0x800000a9#32 : W32).getLsbD 4 = false := rfl
  have m5 : (0x800000a9#32 : W32).getLsbD 5 = true  := rfl
  rw [m0] at b0; rw [m1, Bool.xor_false] at b1; rw [m2, Bool.xor_false] at b2
  rw [m3] at b3; rw [m4, Bool.xor_false] at b4; rw [m5] at b5
  dsimp only
  rw [w32_sub_mod64, w32_toNat_mod64_bits (S1 e17R), w32_toNat_mod64_bits (S1 e17L),
      b0, b1, b2, b3, b4, b5]
  generalize (if (S1 e17L).getLsbD 1 then 2 else 0) = v1
  generalize (if (S1 e17L).getLsbD 2 then 4 else 0) = v2
  generalize (if (S1 e17L).getLsbD 4 then 16 else 0) = v4
  cases (S1 e17L).getLsbD 0 <;> cases (S1 e17L).getLsbD 3 <;> cases (S1 e17L).getLsbD 5 <;>
  simp only [Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem mod64_bad_range (D : Int)
    (hbad : (-17 ≤ D ∧ D ≤ 17) ∨ (47 ≤ D ∧ D ≤ 63) ∨ (-63 ≤ D ∧ D ≤ -47)) :
    ¬(D % 64 = 23 ∨ D % 64 = 25 ∨ D % 64 = 39 ∨ D % 64 = 41) := by
  omega

/-- Pure algebraic 6-bit core proof for `ALL12K + zE14` Step-18:
    NO brute-force case trees; splits only on `e15_lo6 % 32` (4 branches) + `omega`! -/
private theorem mod64_ch_core_algebraic
    (e17_4 e17_5 : Bool) (e16_0 : Bool)
    (d0 d1 d2 d3 d4 d5 : Int)
    (e15L_6 e15R_6 : Nat)
    (_hLlt : e15L_6 < 64)
    (hR_eq : e15R_6 = (e15L_6 + if e16_0 then 1 else 63) % 64)
    (hd0 : -1 ≤ d0 ∧ d0 ≤ 1)
    (hd1 : d1 = 0 ∨ d1 = 2 * (((e15R_6 / 2) % 2 : Int) - ((e15L_6 / 2) % 2 : Int)))
    (hd2 : d2 = 0 ∨ d2 = 4 * (((e15R_6 / 4) % 2 : Int) - ((e15L_6 / 4) % 2 : Int)))
    (hd3 : d3 = 0 ∨ d3 = 8 * (((e15R_6 / 8) % 2 : Int) - ((e15L_6 / 8) % 2 : Int)))
    (hd4 : d4 = if e17_4 then 0 else 16 * (((e15R_6 / 16) % 2 : Int) - ((e15L_6 / 16) % 2 : Int)))
    (hd5 : d5 = if e17_5 then 0 else 32 * (((e15R_6 / 32) % 2 : Int) - ((e15L_6 / 32) % 2 : Int)))
    (hD : let D : Int := d0 + d1 + d2 + d3 + d4 + d5
          D % 64 = 23 ∨ D % 64 = 25 ∨ D % 64 = 39 ∨ D % 64 = 41) :
    (e15L_6 % 32 = if e16_0 then 31 else 0) ∧ ((e17_5 ^^ e17_4) = true) := by
  dsimp only at hD
  have h1_rng : -2 ≤ d1 ∧ d1 ≤ 2 := by clear hD hR_eq; rcases hd1 with h | h <;> omega
  have h2_rng : -4 ≤ d2 ∧ d2 ≤ 4 := by clear hD hR_eq; rcases hd2 with h | h <;> omega
  have h3_rng : -8 ≤ d3 ∧ d3 ≤ 8 := by clear hD hR_eq; rcases hd3 with h | h <;> omega
  cases e16_0
  · simp only [Bool.false_eq_true, ↓reduceIte] at hR_eq ⊢
    by_cases h0 : e15L_6 % 32 = 0
    · refine ⟨h0, ?_⟩
      have h1pos : 0 ≤ d1 ∧ d1 ≤ 2 := by clear hD hd2 hd3 hd4 hd5; rcases hd1 with h | h <;> omega
      have h2pos : 0 ≤ d2 ∧ d2 ≤ 4 := by clear hD hd1 hd3 hd4 hd5; rcases hd2 with h | h <;> omega
      have h3pos : 0 ≤ d3 ∧ d3 ≤ 8 := by clear hD hd1 hd2 hd4 hd5; rcases hd3 with h | h <;> omega
      cases e17_5 <;> cases e17_4
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd4 hd5
        have h4 : d4 = 16 := by clear hD hd1 hd2 hd3 hd5; omega
        have h5 : d5 = 32 ∨ d5 = -32 := by clear hD hd1 hd2 hd3 hd4; omega
        exact False.elim (mod64_bad_range (d0 + d1 + d2 + d3 + d4 + d5) (by rcases h5 with h5 | h5 <;> omega) hD)
      · rfl
      · rfl
      · simp only [↓reduceIte] at hd4 hd5
        exact False.elim (mod64_bad_range (d0 + d1 + d2 + d3 + d4 + d5) (by omega) hD)
    · exfalso
      by_cases h16 : e15L_6 % 32 = 16
      · have h5 : d5 = 0 := by clear hD hd1 hd2 hd3 hd4; cases e17_5 <;> simp at hd5 <;> omega
        have h4 : d4 = 0 ∨ d4 = -16 := by clear hD hd1 hd2 hd3 hd5; cases e17_4 <;> simp at hd4 <;> omega
        have h1pos : 0 ≤ d1 ∧ d1 ≤ 2 := by clear hD hd2 hd3 hd4 hd5; rcases hd1 with h | h <;> omega
        have h2pos : 0 ≤ d2 ∧ d2 ≤ 4 := by clear hD hd1 hd3 hd4 hd5; rcases hd2 with h | h <;> omega
        have h3pos : 0 ≤ d3 ∧ d3 ≤ 8 := by clear hD hd1 hd2 hd4 hd5; rcases hd3 with h | h <;> omega
        exact mod64_bad_range (d0 + d1 + d2 + d3 + d4 + d5) (by rcases h4 with h4 | h4 <;> omega) hD
      · have h4 : d4 = 0 := by clear hD hd1 hd2 hd3 hd5; cases e17_4 <;> simp at hd4 <;> omega
        have h5 : d5 = 0 := by clear hD hd1 hd2 hd3 hd4; cases e17_5 <;> simp at hd5 <;> omega
        exact mod64_bad_range (d0 + d1 + d2 + d3 + d4 + d5) (by omega) hD
  · simp only [↓reduceIte] at hR_eq ⊢
    by_cases h31 : e15L_6 % 32 = 31
    · refine ⟨h31, ?_⟩
      have h1neg : -2 ≤ d1 ∧ d1 ≤ 0 := by clear hD hd2 hd3 hd4 hd5; rcases hd1 with h | h <;> omega
      have h2neg : -4 ≤ d2 ∧ d2 ≤ 0 := by clear hD hd1 hd3 hd4 hd5; rcases hd2 with h | h <;> omega
      have h3neg : -8 ≤ d3 ∧ d3 ≤ 0 := by clear hD hd1 hd2 hd4 hd5; rcases hd3 with h | h <;> omega
      cases e17_5 <;> cases e17_4
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd4 hd5
        have h4 : d4 = -16 := by clear hD hd1 hd2 hd3 hd5; omega
        have h5 : d5 = 32 ∨ d5 = -32 := by clear hD hd1 hd2 hd3 hd4; omega
        exact False.elim (mod64_bad_range (d0 + d1 + d2 + d3 + d4 + d5) (by rcases h5 with h5 | h5 <;> omega) hD)
      · rfl
      · rfl
      · simp only [↓reduceIte] at hd4 hd5
        exact False.elim (mod64_bad_range (d0 + d1 + d2 + d3 + d4 + d5) (by omega) hD)
    · exfalso
      by_cases h15 : e15L_6 % 32 = 15
      · have h5 : d5 = 0 := by clear hD hd1 hd2 hd3 hd4; cases e17_5 <;> simp at hd5 <;> omega
        have h4 : d4 = 0 ∨ d4 = 16 := by clear hD hd1 hd2 hd3 hd5; cases e17_4 <;> simp at hd4 <;> omega
        have h1neg : -2 ≤ d1 ∧ d1 ≤ 0 := by clear hD hd2 hd3 hd4 hd5; rcases hd1 with h | h <;> omega
        have h2neg : -4 ≤ d2 ∧ d2 ≤ 0 := by clear hD hd1 hd3 hd4 hd5; rcases hd2 with h | h <;> omega
        have h3neg : -8 ≤ d3 ∧ d3 ≤ 0 := by clear hD hd1 hd2 hd4 hd5; rcases hd3 with h | h <;> omega
        exact mod64_bad_range (d0 + d1 + d2 + d3 + d4 + d5) (by rcases h4 with h4 | h4 <;> omega) hD
      · have h4 : d4 = 0 := by clear hD hd1 hd2 hd3 hd5; cases e17_4 <;> simp at hd4 <;> omega
        have h5 : d5 = 0 := by clear hD hd1 hd2 hd3 hd4; cases e17_5 <;> simp at hd5 <;> omega
        exact mod64_bad_range (d0 + d1 + d2 + d3 + d4 + d5) (by omega) hD

/-- **Theorem 3b (`b31_all12k_ze14_step18_carry_chain_and_e17_xor`)**:
    Under `ALL12K` (`xE17 = 0x01084801`, `xE16 = 0x00006201`, `dE15 + dE16 + dS0 = 0` with `dS0 % 64 = 0`,
    `dA15 % 64 = 0`, `xA16 &&& 0x3f = 0`) AND `zE14` (`e14R = e14L`) in Step 18 (`AE18_diff ∧ EW18_diff`):
      1. `(a14R - a14L).toNat % 64 = 0`,
      2. `(S1 e17R - S1 e17L).toNat % 64 ∈ {23, 25, 39, 41}` (`±23, ±25 mod 64`),
      3. Mandatory 5-bit `E[15]` carry-chain: `∀ b < 5, e15L.getLsbD b = e16L.getLsbD 0`,
      4. Full 6-bit active XOR: `(e15R ^^^ e15L) &&& 0x3f#32 = 0x3f#32`,
      5. Mandatory bit-5/4 inequality: `(e17L.getLsbD 5 ^^ e17L.getLsbD 4) = true`! -/
theorem b31_all12k_ze14_step18_carry_chain_and_e17_xor
    (a17 a16L a16R a15L a15R a14L a14R : W32)
    (e17L e17R e16L e16R e15L e15R e14 dS0 : W32)
    (hae  : AE18_diff a17 a16L a16R a15L a15R a14L a14R)
    (hew  : EW18_diff a14L a14R e14 e14 e17L e17R e16L e16R e15L e15R)
    (ha16 : (a16R ^^^ a16L) &&& 0x3f#32 = 0#32)
    (ha15 : (a15R - a15L) &&& 0x3f#32 = 0#32)
    (he17 : e17R ^^^ e17L = 0x01084801#32)
    (he16 : e16R ^^^ e16L = 0x00006201#32)
    (he15 : (e15R - e15L) + (e16R - e16L) + dS0 = 0#32)
    (hS0  : dS0 &&& 0x3f#32 = 0#32) :
    ((a14R - a14L).toNat % 64 = 0) ∧
    (let ds := (S1 e17R - S1 e17L).toNat % 64; ds = 23 ∨ ds = 25 ∨ ds = 39 ∨ ds = 41) ∧
    (∀ b, b < 5 → e15L.getLsbD b = e16L.getLsbD 0) ∧
    ((e15R ^^^ e15L) &&& 0x3f#32 = 0x3f#32) ∧
    ((e17L.getLsbD 5 ^^ e17L.getLsbD 4) = true) := by
  have ha14 := (b31_all12k_step18_dA14_mod64_zero a17 a16L a16R a15L a15R a14L a14R hae ha16 ha15).1
  have hds1 := s1_diff_mod64_all12k e17L e17R he17
  have hch_s1_mod : ((S1 e17R - S1 e17L).toNat % 64 + (ch32 e17R e16R e15R - ch32 e17L e16L e15L).toNat % 64) % 64 = 0 := by
    have hsum : (a14R - a14L) + (S1 e17R - S1 e17L) + (ch32 e17R e16R e15R - ch32 e17L e16L e15L) = 0#32 := by
      have hsub : (a14R + e14 + S1 e17R + ch32 e17R e16R e15R) -
                  (a14L + e14 + S1 e17L + ch32 e17L e16L e15L) = 0#32 := by
        rw [hew, BitVec.sub_self]
      rw [w32_sub_add_sub, w32_sub_add_sub, w32_add_sub_add_right] at hsub
      exact hsub
    have hm := congrArg (fun v : W32 => v.toNat % 64) hsum
    rw [w32_add_mod64, w32_add_mod64, ha14] at hm
    simpa using hm
  have hdCh_vals :
      let dCh := ((ch32 e17R e16R e15R).toNat % 64 + 64 - (ch32 e17L e16L e15L).toNat % 64) % 64
      dCh = 23 ∨ dCh = 25 ∨ dCh = 39 ∨ dCh = 41 := by
    dsimp only at hds1 ⊢
    rcases hds1 with h | h | h | h <;> rw [h, w32_sub_mod64] at hch_s1_mod <;> omega
  have h17_b : ∀ i, i < 6 → e17R.getLsbD i = (if i = 0 then !e17L.getLsbD 0 else e17L.getLsbD i) := by
    intro i hi
    have h0 := congrArg (fun v => v.getLsbD i) he17
    simp only [BitVec.getLsbD_xor] at h0
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · have hm : (0x01084801#32 : W32).getLsbD 0 = true := rfl
      rw [hm] at h0; cases hL : e17L.getLsbD 0 <;> cases hR : e17R.getLsbD 0 <;> simp_all
    · have hm : (0x01084801#32 : W32).getLsbD 1 = false := rfl
      rw [hm] at h0; cases hL : e17L.getLsbD 1 <;> cases hR : e17R.getLsbD 1 <;> simp_all
    · have hm : (0x01084801#32 : W32).getLsbD 2 = false := rfl
      rw [hm] at h0; cases hL : e17L.getLsbD 2 <;> cases hR : e17R.getLsbD 2 <;> simp_all
    · have hm : (0x01084801#32 : W32).getLsbD 3 = false := rfl
      rw [hm] at h0; cases hL : e17L.getLsbD 3 <;> cases hR : e17R.getLsbD 3 <;> simp_all
    · have hm : (0x01084801#32 : W32).getLsbD 4 = false := rfl
      rw [hm] at h0; cases hL : e17L.getLsbD 4 <;> cases hR : e17R.getLsbD 4 <;> simp_all
    · have hm : (0x01084801#32 : W32).getLsbD 5 = false := rfl
      rw [hm] at h0; cases hL : e17L.getLsbD 5 <;> cases hR : e17R.getLsbD 5 <;> simp_all
  have h16_b : ∀ i, i < 6 → e16R.getLsbD i = (if i = 0 then !e16L.getLsbD 0 else e16L.getLsbD i) := by
    intro i hi
    have h0 := congrArg (fun v => v.getLsbD i) he16
    simp only [BitVec.getLsbD_xor] at h0
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · have hm : (0x00006201#32 : W32).getLsbD 0 = true := rfl
      rw [hm] at h0; cases hL : e16L.getLsbD 0 <;> cases hR : e16R.getLsbD 0 <;> simp_all
    · have hm : (0x00006201#32 : W32).getLsbD 1 = false := rfl
      rw [hm] at h0; cases hL : e16L.getLsbD 1 <;> cases hR : e16R.getLsbD 1 <;> simp_all
    · have hm : (0x00006201#32 : W32).getLsbD 2 = false := rfl
      rw [hm] at h0; cases hL : e16L.getLsbD 2 <;> cases hR : e16R.getLsbD 2 <;> simp_all
    · have hm : (0x00006201#32 : W32).getLsbD 3 = false := rfl
      rw [hm] at h0; cases hL : e16L.getLsbD 3 <;> cases hR : e16R.getLsbD 3 <;> simp_all
    · have hm : (0x00006201#32 : W32).getLsbD 4 = false := rfl
      rw [hm] at h0; cases hL : e16L.getLsbD 4 <;> cases hR : e16R.getLsbD 4 <;> simp_all
    · have hm : (0x00006201#32 : W32).getLsbD 5 = false := rfl
      rw [hm] at h0; cases hL : e16L.getLsbD 5 <;> cases hR : e16R.getLsbD 5 <;> simp_all
  have h16_diff : (e16R - e16L).toNat % 64 = if e16L.getLsbD 0 then 63 else 1 := by
    rw [w32_sub_mod64, w32_toNat_mod64_bits e16R, w32_toNat_mod64_bits e16L,
        h16_b 0 (by decide), h16_b 1 (by decide), h16_b 2 (by decide),
        h16_b 3 (by decide), h16_b 4 (by decide), h16_b 5 (by decide)]
    simp only [↓reduceIte, show (1 = 0) = False from by decide, show (2 = 0) = False from by decide,
               show (3 = 0) = False from by decide, show (4 = 0) = False from by decide,
               show (5 = 0) = False from by decide]
    generalize (if e16L.getLsbD 1 then 2 else 0) = w1
    generalize (if e16L.getLsbD 2 then 4 else 0) = w2
    generalize (if e16L.getLsbD 3 then 8 else 0) = w3
    generalize (if e16L.getLsbD 4 then 16 else 0) = w4
    generalize (if e16L.getLsbD 5 then 32 else 0) = w5
    cases e16L.getLsbD 0 <;> simp <;> omega
  have h15_rel : e15R.toNat % 64 = (e15L.toNat % 64 + if e16L.getLsbD 0 then 1 else 63) % 64 := by
    have hS0m := (w32_and3f_zero_iff_mod64 dS0).mp hS0
    have hm := congrArg (fun v : W32 => v.toNat % 64) he15
    rw [w32_add_mod64, w32_add_mod64, hS0m, h16_diff, w32_sub_mod64, BitVec.toNat_zero] at hm
    have hL : e15L.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hR : e15R.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    cases h160 : e16L.getLsbD 0 <;> simp only [h160, Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;> omega
  -- Connect bit-level ch32 diff to Int d0..d5
  have hch_bits : ∀ (x y z : W32) (i : Nat), i < 32 →
      (ch32 x y z).getLsbD i = ((x.getLsbD i && y.getLsbD i) ^^ (!x.getLsbD i && z.getLsbD i)) := by
    intro x y z i hi
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  have hstep_b : ∀ (x y zL zR : Bool) (w : Int),
      ((if ((x && y) ^^ (!x && zR)) then w else 0) -
       (if ((x && y) ^^ (!x && zL)) then w else 0)) =
      (if x then 0 else w * ((if zR then (1 : Int) else 0) - (if zL then (1 : Int) else 0))) := by
    intro x y zL zR w
    cases x <;> cases y <;> cases zL <;> cases zR <;> simp
  have hbit_int : ∀ (u : W32) (k : Nat), k < 6 →
      (if u.getLsbD k then (1 : Int) else 0) = Int.ofNat (((u.toNat % 64) / 2 ^ k) % 2) := by
    intro u k hk
    have h := w32_getLsbD_mod64_div u k hk
    cases hu : u.getLsbD k <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> rw [← h] <;> rfl
  let d0 : Int := (if (ch32 e17R e16R e15R).getLsbD 0 then 1 else 0) -
                  (if (ch32 e17L e16L e15L).getLsbD 0 then 1 else 0)
  let d1 : Int := (if (ch32 e17R e16R e15R).getLsbD 1 then 2 else 0) -
                  (if (ch32 e17L e16L e15L).getLsbD 1 then 2 else 0)
  let d2 : Int := (if (ch32 e17R e16R e15R).getLsbD 2 then 4 else 0) -
                  (if (ch32 e17L e16L e15L).getLsbD 2 then 4 else 0)
  let d3 : Int := (if (ch32 e17R e16R e15R).getLsbD 3 then 8 else 0) -
                  (if (ch32 e17L e16L e15L).getLsbD 3 then 8 else 0)
  let d4 : Int := (if (ch32 e17R e16R e15R).getLsbD 4 then 16 else 0) -
                  (if (ch32 e17L e16L e15L).getLsbD 4 then 16 else 0)
  let d5 : Int := (if (ch32 e17R e16R e15R).getLsbD 5 then 32 else 0) -
                  (if (ch32 e17L e16L e15L).getLsbD 5 then 32 else 0)
  have hd0 : -1 ≤ d0 ∧ d0 ≤ 1 := by
    dsimp only [d0]
    cases (ch32 e17R e16R e15R).getLsbD 0 <;> cases (ch32 e17L e16L e15L).getLsbD 0 <;> decide
  have hd1_eq : d1 = if e17L.getLsbD 1 then 0 else 2 * ((((e15R.toNat % 64) / 2) % 2 : Int) - (((e15L.toNat % 64) / 2) % 2 : Int)) := by
    dsimp only [d1]
    rw [hch_bits _ _ _ 1 (by decide), hch_bits _ _ _ 1 (by decide), h17_b 1 (by decide), h16_b 1 (by decide)]
    simp only [show (1 = 0) = False from by decide, ↓reduceIte]
    rw [hstep_b _ _ _ _ 2, hbit_int e15R 1 (by decide), hbit_int e15L 1 (by decide)]; rfl
  have hd2_eq : d2 = if e17L.getLsbD 2 then 0 else 4 * ((((e15R.toNat % 64) / 4) % 2 : Int) - (((e15L.toNat % 64) / 4) % 2 : Int)) := by
    dsimp only [d2]
    rw [hch_bits _ _ _ 2 (by decide), hch_bits _ _ _ 2 (by decide), h17_b 2 (by decide), h16_b 2 (by decide)]
    simp only [show (2 = 0) = False from by decide, ↓reduceIte]
    rw [hstep_b _ _ _ _ 4, hbit_int e15R 2 (by decide), hbit_int e15L 2 (by decide)]; rfl
  have hd3_eq : d3 = if e17L.getLsbD 3 then 0 else 8 * ((((e15R.toNat % 64) / 8) % 2 : Int) - (((e15L.toNat % 64) / 8) % 2 : Int)) := by
    dsimp only [d3]
    rw [hch_bits _ _ _ 3 (by decide), hch_bits _ _ _ 3 (by decide), h17_b 3 (by decide), h16_b 3 (by decide)]
    simp only [show (3 = 0) = False from by decide, ↓reduceIte]
    rw [hstep_b _ _ _ _ 8, hbit_int e15R 3 (by decide), hbit_int e15L 3 (by decide)]; rfl
  have hd4_eq : d4 = if e17L.getLsbD 4 then 0 else 16 * ((((e15R.toNat % 64) / 16) % 2 : Int) - (((e15L.toNat % 64) / 16) % 2 : Int)) := by
    dsimp only [d4]
    rw [hch_bits _ _ _ 4 (by decide), hch_bits _ _ _ 4 (by decide), h17_b 4 (by decide), h16_b 4 (by decide)]
    simp only [show (4 = 0) = False from by decide, ↓reduceIte]
    rw [hstep_b _ _ _ _ 16, hbit_int e15R 4 (by decide), hbit_int e15L 4 (by decide)]; rfl
  have hd5_eq : d5 = if e17L.getLsbD 5 then 0 else 32 * ((((e15R.toNat % 64) / 32) % 2 : Int) - (((e15L.toNat % 64) / 32) % 2 : Int)) := by
    dsimp only [d5]
    rw [hch_bits _ _ _ 5 (by decide), hch_bits _ _ _ 5 (by decide), h17_b 5 (by decide), h16_b 5 (by decide)]
    simp only [show (5 = 0) = False from by decide, ↓reduceIte]
    rw [hstep_b _ _ _ _ 32, hbit_int e15R 5 (by decide), hbit_int e15L 5 (by decide)]; rfl
  have hD_mod : let D : Int := d0 + d1 + d2 + d3 + d4 + d5
                D % 64 = 23 ∨ D % 64 = 25 ∨ D % 64 = 39 ∨ D % 64 = 41 := by
    have hite : ∀ (b : Bool) (k : Nat), ((if b then k else 0 : Nat) : Int) = if b then (k : Int) else 0 := by
      intro b k; cases b <;> rfl
    have hadd_i : ∀ (a b : Nat), ((a + b : Nat) : Int) = (a : Int) + (b : Int) := fun _ _ => rfl
    have hbits_int : ∀ (w : W32), ((w.toNat % 64 : Nat) : Int) =
        (if w.getLsbD 0 then (1 : Int) else 0) + (if w.getLsbD 1 then (2 : Int) else 0) +
        (if w.getLsbD 2 then (4 : Int) else 0) + (if w.getLsbD 3 then (8 : Int) else 0) +
        (if w.getLsbD 4 then (16 : Int) else 0) + (if w.getLsbD 5 then (32 : Int) else 0) := by
      intro w
      have hw := congrArg (fun n : Nat => (n : Int)) (w32_toNat_mod64_bits w)
      simp only [hadd_i, hite] at hw
      exact hw
    have hDiff : d0 + d1 + d2 + d3 + d4 + d5 =
        ((ch32 e17R e16R e15R).toNat % 64 : Nat) - ((ch32 e17L e16L e15L).toNat % 64 : Nat) := by
      dsimp only [d0, d1, d2, d3, d4, d5]
      rw [hbits_int (ch32 e17R e16R e15R), hbits_int (ch32 e17L e16L e15L)]
      generalize (if (ch32 e17R e16R e15R).getLsbD 0 then (1 : Int) else 0) = r0
      generalize (if (ch32 e17R e16R e15R).getLsbD 1 then (2 : Int) else 0) = r1
      generalize (if (ch32 e17R e16R e15R).getLsbD 2 then (4 : Int) else 0) = r2
      generalize (if (ch32 e17R e16R e15R).getLsbD 3 then (8 : Int) else 0) = r3
      generalize (if (ch32 e17R e16R e15R).getLsbD 4 then (16 : Int) else 0) = r4
      generalize (if (ch32 e17R e16R e15R).getLsbD 5 then (32 : Int) else 0) = r5
      generalize (if (ch32 e17L e16L e15L).getLsbD 0 then (1 : Int) else 0) = l0
      generalize (if (ch32 e17L e16L e15L).getLsbD 1 then (2 : Int) else 0) = l1
      generalize (if (ch32 e17L e16L e15L).getLsbD 2 then (4 : Int) else 0) = l2
      generalize (if (ch32 e17L e16L e15L).getLsbD 3 then (8 : Int) else 0) = l3
      generalize (if (ch32 e17L e16L e15L).getLsbD 4 then (16 : Int) else 0) = l4
      generalize (if (ch32 e17L e16L e15L).getLsbD 5 then (32 : Int) else 0) = l5
      omega
    dsimp only at hdCh_vals ⊢
    rw [hDiff]
    have hRlt : (ch32 e17R e16R e15R).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hLlt : (ch32 e17L e16L e15L).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hnat_to_int : ∀ cR cL : Nat, cR < 64 → cL < 64 →
        ((cR + 64 - cL) % 64 = 23 ∨ (cR + 64 - cL) % 64 = 25 ∨ (cR + 64 - cL) % 64 = 39 ∨ (cR + 64 - cL) % 64 = 41) →
        ((cR : Int) - (cL : Int)) % 64 = 23 ∨ ((cR : Int) - (cL : Int)) % 64 = 25 ∨
        ((cR : Int) - (cL : Int)) % 64 = 39 ∨ ((cR : Int) - (cL : Int)) % 64 = 41 := by
      intro cR cL hR hL hc
      clear hRlt hLlt hDiff hbits_int hadd_i hite hdCh_vals hae hew ha16 ha15 he17 he16 he15 hS0 ha14 hds1 hch_s1_mod h17_b h16_b h16_diff h15_rel hch_bits hstep_b hbit_int hd0 hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq
      omega
    exact hnat_to_int _ _ hRlt hLlt hdCh_vals
  have hd1_or : d1 = 0 ∨ d1 = 2 * ((((e15R.toNat % 64) / 2) % 2 : Int) - (((e15L.toNat % 64) / 2) % 2 : Int)) := by
    cases h : e17L.getLsbD 1
    · right; rw [h] at hd1_eq; exact hd1_eq
    · left; rw [h] at hd1_eq; exact hd1_eq
  have hd2_or : d2 = 0 ∨ d2 = 4 * ((((e15R.toNat % 64) / 4) % 2 : Int) - (((e15L.toNat % 64) / 4) % 2 : Int)) := by
    cases h : e17L.getLsbD 2
    · right; rw [h] at hd2_eq; exact hd2_eq
    · left; rw [h] at hd2_eq; exact hd2_eq
  have hd3_or : d3 = 0 ∨ d3 = 8 * ((((e15R.toNat % 64) / 8) % 2 : Int) - (((e15L.toNat % 64) / 8) % 2 : Int)) := by
    cases h : e17L.getLsbD 3
    · right; rw [h] at hd3_eq; exact hd3_eq
    · left; rw [h] at hd3_eq; exact hd3_eq
  have hcore := mod64_ch_core_algebraic (e17L.getLsbD 4) (e17L.getLsbD 5) (e16L.getLsbD 0)
    d0 d1 d2 d3 d4 d5 (e15L.toNat % 64) (e15R.toNat % 64) (Nat.mod_lt _ (by decide)) h15_rel hd0
    hd1_or hd2_or hd3_or hd4_eq hd5_eq hD_mod
  rcases hcore with ⟨h15_mod32, h17_xor⟩
  have h15_lt : e15L.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have h15_cases :
      (e16L.getLsbD 0 = false ∧ ((e15L.toNat % 64 = 0 ∧ e15R.toNat % 64 = 63) ∨
                                 (e15L.toNat % 64 = 32 ∧ e15R.toNat % 64 = 31))) ∨
      (e16L.getLsbD 0 = true ∧ ((e15L.toNat % 64 = 31 ∧ e15R.toNat % 64 = 32) ∨
                                (e15L.toNat % 64 = 63 ∧ e15R.toNat % 64 = 0))) := by
    cases h160 : e16L.getLsbD 0
    · left; refine ⟨rfl, ?_⟩
      simp only [h160, Bool.false_eq_true, ↓reduceIte] at h15_mod32 h15_rel
      clear h160 hae hew ha16 ha15 he17 he16 he15 hS0 ha14 hds1 hch_s1_mod hdCh_vals h17_b h16_b h16_diff hch_bits hstep_b hbit_int hd0 hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq hD_mod hd1_or hd2_or hd3_or h17_xor
      omega
    · right; refine ⟨rfl, ?_⟩
      simp only [h160, ↓reduceIte] at h15_mod32 h15_rel
      clear h160 hae hew ha16 ha15 he17 he16 he15 hS0 ha14 hds1 hch_s1_mod hdCh_vals h17_b h16_b h16_diff hch_bits hstep_b hbit_int hd0 hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq hD_mod hd1_or hd2_or hd3_or h17_xor
      omega
  have hbit_from_mod64 : ∀ (u : W32) (k v : Nat), k < 6 → u.toNat % 64 = v →
      u.getLsbD k = decide ((v / 2 ^ k) % 2 = 1) := by
    intro u k v hk hv
    have h := w32_getLsbD_mod64_div u k hk
    rw [hv] at h
    cases hu : u.getLsbD k
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      rw [← h]; rfl
    · simp only [hu, ↓reduceIte] at h
      rw [← h]; rfl
  have h15_bits_eq : ∀ b, b < 5 → e15L.getLsbD b = e16L.getLsbD 0 := by
    intro b hb
    have hb5 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases h15_cases with ⟨hb0, ⟨hL0, _⟩ | ⟨hL32, _⟩⟩ | ⟨hb0, ⟨hL31, _⟩ | ⟨hL63, _⟩⟩
    · rw [hb0, hbit_from_mod64 e15L b 0 (by omega) hL0]; rcases hb5 with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [hb0, hbit_from_mod64 e15L b 32 (by omega) hL32]; rcases hb5 with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [hb0, hbit_from_mod64 e15L b 31 (by omega) hL31]; rcases hb5 with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [hb0, hbit_from_mod64 e15L b 63 (by omega) hL63]; rcases hb5 with rfl | rfl | rfl | rfl | rfl <;> rfl
  have h15_xor_lo6 : (e15R ^^^ e15L) &&& 0x3f#32 = 0x3f#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    by_cases h6 : i < 6
    · have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      have hm : (0x3f#32 : W32).getLsbD i = true := by
        rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hm, Bool.and_true]
      rcases h15_cases with ⟨_, ⟨hL, hR⟩ | ⟨hL, hR⟩⟩ | ⟨_, ⟨hL, hR⟩ | ⟨hL, hR⟩⟩ <;>
      · rw [hbit_from_mod64 e15R i _ h6 hR, hbit_from_mod64 e15L i _ h6 hL]
        rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hm : (0x3f#32 : W32).getLsbD i = false := by
        change (63 : Nat).testBit i = false
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)
        rw [Nat.div_eq_of_lt (by omega)]; rfl
      rw [hm, Bool.and_false]
  exact ⟨ha14, hds1, h15_bits_eq, h15_xor_lo6, h17_xor⟩

-- ============================================================================
-- THEOREM 4: Dual `hw = 3` `xA[16]` Law (0x06020000 and 0x0a020000)
-- ============================================================================

private theorem popcountAux_add (k m n : Nat) :
    popcountAux (k + m) n = popcountAux k n + popcountAux m (n / 2 ^ k) := by
  induction k generalizing n with
  | zero => simp [popcountAux]
  | succ k ih =>
    have h1 : k + 1 + m = (k + m) + 1 := by omega
    rw [h1, popcountAux, ih (n / 2), Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]
    simp only [popcountAux]
    exact (Nat.add_assoc _ _ _).symm

private theorem popcountAux_mod (k n : Nat) :
    popcountAux k (n % 2 ^ k) = popcountAux k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [popcountAux]
    have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod2 : (n % (2 * 2 ^ k)) % 2 = n % 2 := Nat.mod_mod_of_dvd n (Nat.dvd_mul_right 2 (2 ^ k))
    have hdiv2 : (n % (2 * 2 ^ k)) / 2 = (n / 2) % 2 ^ k := by
      rw [Nat.mul_comm, Nat.mod_mul_left_div_self]
    rw [h2k, hmod2, hdiv2, ih (n / 2)]

private theorem popcountAux_zero (k : Nat) : popcountAux k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popcountAux, ih]

private theorem popcountAux_pos_of_ne_zero (k n : Nat) (h0 : n ≠ 0) (hlt : n < 2 ^ k) :
    1 ≤ popcountAux k n := by
  induction k generalizing n with
  | zero => simp at hlt; omega
  | succ k ih =>
    simp only [popcountAux]
    by_cases hodd : n % 2 = 1
    · omega
    · have hdiv_ne : n / 2 ≠ 0 := by omega
      have hdiv_lt : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
      have := ih (n / 2) hdiv_ne hdiv_lt
      omega

private theorem popcount32_split_17_8_7 (x : W32) :
    popcount32 x =
      popcountAux 17 (x.toNat % 131072) +
      popcountAux 8 ((x.toNat / 131072) % 256) +
      popcountAux 7 (x.toNat / 33554432) := by
  unfold popcount32
  have hsplit1 : popcountAux 32 x.toNat = popcountAux 17 x.toNat + popcountAux 15 (x.toNat / 2 ^ 17) :=
    popcountAux_add 17 15 x.toNat
  have hsplit2 : popcountAux 15 (x.toNat / 2 ^ 17) =
      popcountAux 8 (x.toNat / 2 ^ 17) + popcountAux 7 ((x.toNat / 2 ^ 17) / 2 ^ 8) :=
    popcountAux_add 8 7 (x.toNat / 2 ^ 17)
  rw [hsplit1, hsplit2, ← popcountAux_mod 17 x.toNat, ← popcountAux_mod 8 (x.toNat / 2 ^ 17)]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, pow2_17, show (2 ^ 8 : Nat) = 256 from rfl,
      show (2 ^ (17 + 8) : Nat) = 33554432 from pow2_25]
  omega

private theorem xa16_xor_split (a : W32) :
    let b := a + 0xf9fe0000#32
    let x := b ^^^ a
    let mid8 := (a.toNat / 131072) % 256
    let hi7  := a.toNat / 33554432
    (x.toNat % 131072 = 0) ∧
    ((x.toNat / 131072) % 256 = ((mid8 + 255) % 256) ^^^ mid8) ∧
    (x.toNat / 33554432 = ((hi7 + (if mid8 = 0 then 124 else 125)) % 128) ^^^ hi7) := by
  have ha_lt : a.toNat < 4294967296 := by rw [← pow2_32]; exact a.isLt
  have hadd : (a + 0xf9fe0000#32).toNat = (a.toNat + 4194172928) % 4294967296 := by
    rw [BitVec.toNat_add, w32_toNat_f9fe, pow2_32]
  have hxor : ((a + 0xf9fe0000#32) ^^^ a).toNat = ((a + 0xf9fe0000#32).toNat) ^^^ a.toNat :=
    BitVec.toNat_xor _ _
  let lo17 := a.toNat % 131072
  let mid8 := (a.toNat / 131072) % 256
  let hi7  := a.toNat / 33554432
  have hlo : lo17 < 131072 := Nat.mod_lt _ (by decide)
  have hmid : mid8 < 256 := Nat.mod_lt _ (by decide)
  have hhi : hi7 < 128 := by omega
  have hdecomp : a.toNat = lo17 + 131072 * mid8 + 33554432 * hi7 := by omega
  have hb_lo : (a + 0xf9fe0000#32).toNat % 131072 = lo17 := by rw [hadd, hdecomp]; omega
  have hb_mid : ((a + 0xf9fe0000#32).toNat / 131072) % 256 = (mid8 + 255) % 256 := by
    rw [hadd, hdecomp]; omega
  have hb_hi : (a + 0xf9fe0000#32).toNat / 33554432 =
      (hi7 + (if mid8 = 0 then 124 else 125)) % 128 := by
    rw [hadd, hdecomp]
    by_cases hm0 : mid8 = 0
    · simp only [hm0, ↓reduceIte]; omega
    · simp only [hm0, ↓reduceIte]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hxor, ← pow2_17, Nat.xor_mod_two_pow, pow2_17, hb_lo, Nat.xor_self]
  · rw [hxor, ← pow2_17, Nat.xor_div_two_pow, show (256 : Nat) = 2 ^ 8 from rfl,
        Nat.xor_mod_two_pow, pow2_17, show (2 ^ 8 : Nat) = 256 from rfl, hb_mid]
  · rw [hxor, ← pow2_25, Nat.xor_div_two_pow, pow2_25, hb_hi]

private theorem nat_xor_eq_zero_imp_eq {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  have h1 : (a ^^^ b) ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) h
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
  exact h1

private theorem nat_xor_split_pow (k a b : Nat) :
    a ^^^ b = 2 ^ k * ((a / 2 ^ k) ^^^ (b / 2 ^ k)) + ((a % 2 ^ k) ^^^ (b % 2 ^ k)) := by
  have hd : (a ^^^ b) / 2 ^ k = (a / 2 ^ k) ^^^ (b / 2 ^ k) := Nat.xor_div_two_pow
  have hm : (a ^^^ b) % 2 ^ k = (a % 2 ^ k) ^^^ (b % 2 ^ k) := Nat.xor_mod_two_pow
  rw [← hd, ← hm]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have := Nat.div_add_mod (a ^^^ b) (2 ^ k)
  omega

/-- Pure algebraic (0 `decide` on `Fin 256`!) characterization of `mid8` carry-popcount! -/
private theorem mid8_hw1_algebraic (m : Nat) (hm : m < 256) :
    (m = 0 → popcountAux 8 (((m + 255) % 256) ^^^ m) = 8) ∧
    (m % 2 = 1 → ((m + 255) % 256) ^^^ m = 1 ∧ popcountAux 8 (((m + 255) % 256) ^^^ m) = 1) ∧
    (m % 2 = 0 → popcountAux 8 (((m + 255) % 256) ^^^ m) ≥ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0; subst h0; rfl
  · intro hodd
    have hsub : (m + 255) % 256 = m - 1 := by omega
    rw [hsub]
    have hx : (m - 1) ^^^ m = 1 := by
      have hs := nat_xor_split_pow 1 (m - 1) m
      have hd : (m - 1) / 2 = m / 2 := by omega
      have hm1 : (m - 1) % 2 = 0 := by omega
      simp only [Nat.pow_one] at hs
      rw [hd, Nat.xor_self, hm1, hodd] at hs
      simpa using hs
    exact ⟨hx, by rw [hx]; rfl⟩
  · intro hev
    by_cases h0 : m = 0
    · subst h0; decide
    · have hsub : (m + 255) % 256 = m - 1 := by omega
      rw [hsub]
      have hx_mod : ((m - 1) ^^^ m) % 2 = 1 := by
        have h := @Nat.xor_mod_two_pow (m - 1) m 1
        simp only [Nat.pow_one] at h
        rw [h, show (m - 1) % 2 = 1 by omega, hev]; rfl
      have hx_div_ne : ((m - 1) ^^^ m) / 2 ≠ 0 := by
        have h := @Nat.xor_div_two_pow (m - 1) m 1
        simp only [Nat.pow_one] at h
        rw [h]
        intro hz
        have heq : (m - 1) / 2 = m / 2 := nat_xor_eq_zero_imp_eq hz
        omega
      have hx_div_lt : ((m - 1) ^^^ m) / 2 < 2 ^ 7 := by
        have h := @Nat.xor_div_two_pow (m - 1) m 1
        simp only [Nat.pow_one] at h
        rw [h]
        exact Nat.xor_lt_two_pow (by omega) (by omega)
      have hge1 := popcountAux_pos_of_ne_zero 7 (((m - 1) ^^^ m) / 2) hx_div_ne hx_div_lt
      simp only [popcountAux, hx_mod]
      omega

/-- Pure algebraic (0 `decide` on `Fin 128`!) characterization of `hi7` carry-popcount!
    Splits ONLY on `h % 8 ∈ {0..7}`! -/
private theorem hi7_hw2_algebraic (h : Nat) (hh : h < 128) :
    let x := ((h + 125) % 128) ^^^ h
    (popcountAux 7 x ≥ 2) ∧
    (popcountAux 7 x = 2 ↔ (x = 3 ∨ x = 5)) ∧
    (x = 3 ↔ h % 4 = 3) ∧
    (x = 5 ↔ (h % 2 = 0 ∧ (h / 4) % 2 = 1)) := by
  dsimp only
  have hsplit := nat_xor_split_pow 3 ((h + 125) % 128) h
  have hpop := popcountAux_add 3 4 (((h + 125) % 128) ^^^ h)
  have hd3 : (((h + 125) % 128) ^^^ h) / 8 = (((h + 125) % 128) / 8) ^^^ (h / 8) :=
    @Nat.xor_div_two_pow ((h + 125) % 128) h 3
  have hm3 : (((h + 125) % 128) ^^^ h) % 8 = (((h + 125) % 128) % 8) ^^^ (h % 8) :=
    @Nat.xor_mod_two_pow ((h + 125) % 128) h 3
  have hpop7 : popcountAux 7 (((h + 125) % 128) ^^^ h) =
      popcountAux 3 ((((h + 125) % 128) % 8) ^^^ (h % 8)) +
      popcountAux 4 ((((h + 125) % 128) / 8) ^^^ (h / 8)) := by
    rw [show (7 : Nat) = 3 + 4 from rfl, hpop, ← popcountAux_mod 3,
        show (2 ^ 3 : Nat) = 8 from rfl, hm3, hd3]
  have hr : h % 8 = 0 ∨ h % 8 = 1 ∨ h % 8 = 2 ∨ h % 8 = 3 ∨
            h % 8 = 4 ∨ h % 8 = 5 ∨ h % 8 = 6 ∨ h % 8 = 7 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7
  · -- r = 0: borrows from q = h/8! low3 = 5^0 = 5 (hw=2), high4 >= 1 => total >= 3!
    have hq_ne : (((h + 125) % 128) / 8) ^^^ (h / 8) ≠ 0 := by
      intro hz; have := nat_xor_eq_zero_imp_eq hz; omega
    have hq_lt : (((h + 125) % 128) / 8) ^^^ (h / 8) < 2 ^ 4 :=
      Nat.xor_lt_two_pow (by omega) (by omega)
    have hge1 := popcountAux_pos_of_ne_zero 4 _ hq_ne hq_lt
    have hm_val : (((h + 125) % 128) % 8) ^^^ (h % 8) = 5 := by
      rw [show (h + 125) % 128 % 8 = 5 by omega, hr0]; rfl
    have hlow2 : popcountAux 3 ((((h + 125) % 128) % 8) ^^^ (h % 8)) = 2 := by rw [hm_val]; rfl
    have hx_gt : ((h + 125) % 128) ^^^ h ≥ 8 := by rw [hsplit, show (2 ^ 3 : Nat) = 8 from rfl]; omega
    rw [hpop7, hlow2]
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · -- r = 1: borrows from q! low3 = 6^1 = 7 (hw=3), high4 >= 1 => total >= 4!
    have hq_ne : (((h + 125) % 128) / 8) ^^^ (h / 8) ≠ 0 := by
      intro hz; have := nat_xor_eq_zero_imp_eq hz; omega
    have hq_lt : (((h + 125) % 128) / 8) ^^^ (h / 8) < 2 ^ 4 :=
      Nat.xor_lt_two_pow (by omega) (by omega)
    have hge1 := popcountAux_pos_of_ne_zero 4 _ hq_ne hq_lt
    have hm_val : (((h + 125) % 128) % 8) ^^^ (h % 8) = 7 := by
      rw [show (h + 125) % 128 % 8 = 6 by omega, hr1]; rfl
    have hlow3 : popcountAux 3 ((((h + 125) % 128) % 8) ^^^ (h % 8)) = 3 := by rw [hm_val]; rfl
    have hx_gt : ((h + 125) % 128) ^^^ h ≥ 8 := by rw [hsplit, show (2 ^ 3 : Nat) = 8 from rfl]; omega
    rw [hpop7, hlow3]
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · -- r = 2: borrows from q! low3 = 7^2 = 5 (hw=2), high4 >= 1 => total >= 3!
    have hq_ne : (((h + 125) % 128) / 8) ^^^ (h / 8) ≠ 0 := by
      intro hz; have := nat_xor_eq_zero_imp_eq hz; omega
    have hq_lt : (((h + 125) % 128) / 8) ^^^ (h / 8) < 2 ^ 4 :=
      Nat.xor_lt_two_pow (by omega) (by omega)
    have hge1 := popcountAux_pos_of_ne_zero 4 _ hq_ne hq_lt
    have hm_val : (((h + 125) % 128) % 8) ^^^ (h % 8) = 5 := by
      rw [show (h + 125) % 128 % 8 = 7 by omega, hr2]; rfl
    have hlow2 : popcountAux 3 ((((h + 125) % 128) % 8) ^^^ (h % 8)) = 2 := by rw [hm_val]; rfl
    have hx_gt : ((h + 125) % 128) ^^^ h ≥ 8 := by rw [hsplit, show (2 ^ 3 : Nat) = 8 from rfl]; omega
    rw [hpop7, hlow2]
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · -- r = 3: no borrow! x = 0^3 = 3!
    have hx : ((h + 125) % 128) ^^^ h = 3 := by
      rw [hsplit, show (h + 125) % 128 / 8 = h / 8 by omega, Nat.xor_self,
          show (h + 125) % 128 % 8 = 0 by omega, hr3]; rfl
    rw [hx]; refine ⟨by decide, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩, ⟨fun _ => by omega, fun _ => rfl⟩, ⟨by omega, by omega⟩⟩
  · -- r = 4: no borrow! x = 1^4 = 5!
    have hx : ((h + 125) % 128) ^^^ h = 5 := by
      rw [hsplit, show (h + 125) % 128 / 8 = h / 8 by omega, Nat.xor_self,
          show (h + 125) % 128 % 8 = 1 by omega, hr4]; rfl
    rw [hx]; refine ⟨by decide, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩, ⟨by omega, by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩
  · -- r = 5: no borrow! x = 2^5 = 7 (hw=3)!
    have hx : ((h + 125) % 128) ^^^ h = 7 := by
      rw [hsplit, show (h + 125) % 128 / 8 = h / 8 by omega, Nat.xor_self,
          show (h + 125) % 128 % 8 = 2 by omega, hr5]; rfl
    rw [hx]; refine ⟨by decide, ⟨by decide, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · -- r = 6: no borrow! x = 3^6 = 5!
    have hx : ((h + 125) % 128) ^^^ h = 5 := by
      rw [hsplit, show (h + 125) % 128 / 8 = h / 8 by omega, Nat.xor_self,
          show (h + 125) % 128 % 8 = 3 by omega, hr6]; rfl
    rw [hx]; refine ⟨by decide, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩, ⟨by omega, by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩
  · -- r = 7: no borrow! x = 4^7 = 3!
    have hx : ((h + 125) % 128) ^^^ h = 3 := by
      rw [hsplit, show (h + 125) % 128 / 8 = h / 8 by omega, Nat.xor_self,
          show (h + 125) % 128 % 8 = 4 by omega, hr7]; rfl
    rw [hx]; refine ⟨by decide, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩, ⟨fun _ => by omega, fun _ => rfl⟩, ⟨by omega, by omega⟩⟩

private theorem w32_getLsbD_17_25_26_27 (a : W32) :
    (a.getLsbD 17 = decide (((a.toNat / 131072) % 256) % 2 = 1)) ∧
    (a.getLsbD 25 = decide ((a.toNat / 33554432) % 2 = 1)) ∧
    (a.getLsbD 26 = decide (((a.toNat / 33554432) / 2) % 2 = 1)) ∧
    (a.getLsbD 27 = decide (((a.toNat / 33554432) / 4) % 2 = 1)) := by
  have hb : ∀ k : Nat, a.getLsbD k = decide ((a.toNat / 2 ^ k) % 2 = 1) := by
    intro k
    change a.toNat.testBit k = _
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    cases h : (a.toNat / 2 ^ k) % 2 with
    | zero => rfl
    | succ m => have hm : m = 0 := by omega
                subst hm; rfl
  have h26 : (2 ^ 26 : Nat) = 33554432 * 2 := by rw [Nat.pow_succ, pow2_25]
  have h27 : (2 ^ 27 : Nat) = 33554432 * 4 := by rw [Nat.pow_succ, h26, Nat.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb 17, pow2_17, show ((a.toNat / 131072) % 256) % 2 = (a.toNat / 131072) % 2 by omega]
  · rw [hb 25, pow2_25]
  · rw [hb 26, h26, ← Nat.div_div_eq_div_mul]
  · rw [hb 27, h27, ← Nat.div_div_eq_div_mul]

/-- **Theorem 4a (`b31_dual_xa16_std_sound`)**:
    Standard `u = {26, 25, 17}` (`xA16 = 0x06020000#32`): whenever `a16L` has bits
    `{26, 25, 17}` all `true`, `a16R := a16L ^^^ 0x06020000#32` satisfies
    `a16R - a16L = 0xf9fe0000#32` (`= -0x06020000#32`) with `popcount32 (a16R ^^^ a16L) = 3`. -/
theorem b31_dual_xa16_std_sound (a16L : W32)
    (h26 : a16L.getLsbD 26 = true) (h25 : a16L.getLsbD 25 = true) (h17 : a16L.getLsbD 17 = true) :
    let a16R := a16L ^^^ 0x06020000#32
    (a16R - a16L = 0xf9fe0000#32) ∧
    (a16R ^^^ a16L = 0x06020000#32) ∧
    (popcount32 (a16R ^^^ a16L) = 3) := by
  have hsp := xa16_xor_split a16L
  have hbits := w32_getLsbD_17_25_26_27 a16L
  rw [h17] at hbits; rw [h25] at hbits; rw [h26] at hbits
  have hm1 : ((a16L.toNat / 131072) % 256) % 2 = 1 := of_decide_eq_true hbits.1.symm
  have hh25 : (a16L.toNat / 33554432) % 2 = 1 := of_decide_eq_true hbits.2.1.symm
  have hh26 : ((a16L.toNat / 33554432) / 2) % 2 = 1 := of_decide_eq_true hbits.2.2.1.symm
  have hhi_lt : a16L.toNat / 33554432 < 128 := by
    have := a16L.isLt; rw [pow2_32] at this; omega
  have hmid_lt : (a16L.toNat / 131072) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hm_ne : (a16L.toNat / 131072) % 256 ≠ 0 := by omega
  have hmid1 := (mid8_hw1_algebraic _ hmid_lt).2.1 hm1
  have hhi3 := (hi7_hw2_algebraic _ hhi_lt).2.2.1.mpr (by omega)
  have hxor_eq : (a16L + 0xf9fe0000#32) ^^^ a16L = 0x06020000#32 := by
    apply BitVec.eq_of_toNat_eq
    have hlo0 := hsp.1
    have hmid_x := hsp.2.1
    have hhi_x := hsp.2.2
    simp only [hm_ne, ↓reduceIte] at hhi_x
    rw [hmid1.1] at hmid_x
    rw [hhi3] at hhi_x
    have hxlt : ((a16L + 0xf9fe0000#32) ^^^ a16L).toNat < 4294967296 := by
      rw [← pow2_32]; exact ((a16L + 0xf9fe0000#32) ^^^ a16L).isLt
    rw [w32_toNat_0602]
    omega
  have hR_eq : a16L ^^^ 0x06020000#32 = a16L + 0xf9fe0000#32 := by
    rw [← hxor_eq, BitVec.xor_comm, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hR_eq, w32_add_sub_cancel_left]
  · rw [BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rw [BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]; unfold popcount32; rw [w32_toNat_0602]; rfl

/-- **Theorem 4b (`b31_dual_xa16_alt_sound`)**:
    Alternate `u = {27, 17}, n = {25}` (`xA16 = 0x0a020000#32`): whenever `a16L` has
    `bit 27 = true`, `bit 25 = false`, `bit 17 = true` (bit 26 FREE!), `a16R := a16L ^^^ 0x0a020000#32`
    satisfies `a16R - a16L = 0xf9fe0000#32` (`= -0x06020000#32`) with `popcount32 (a16R ^^^ a16L) = 3`. -/
theorem b31_dual_xa16_alt_sound (a16L : W32)
    (h27 : a16L.getLsbD 27 = true) (h25 : a16L.getLsbD 25 = false) (h17 : a16L.getLsbD 17 = true) :
    let a16R := a16L ^^^ 0x0a020000#32
    (a16R - a16L = 0xf9fe0000#32) ∧
    (a16R ^^^ a16L = 0x0a020000#32) ∧
    (popcount32 (a16R ^^^ a16L) = 3) := by
  have hsp := xa16_xor_split a16L
  have hbits := w32_getLsbD_17_25_26_27 a16L
  rw [h17] at hbits; rw [h25] at hbits; rw [h27] at hbits
  have hm1 : ((a16L.toNat / 131072) % 256) % 2 = 1 := of_decide_eq_true hbits.1.symm
  have hh25 : (a16L.toNat / 33554432) % 2 = 0 := by
    have hne : (a16L.toNat / 33554432) % 2 ≠ 1 := of_decide_eq_false hbits.2.1.symm
    omega
  have hh27 : ((a16L.toNat / 33554432) / 4) % 2 = 1 := of_decide_eq_true hbits.2.2.2.symm
  have hhi_lt : a16L.toNat / 33554432 < 128 := by
    have := a16L.isLt; rw [pow2_32] at this; omega
  have hmid_lt : (a16L.toNat / 131072) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hm_ne : (a16L.toNat / 131072) % 256 ≠ 0 := by omega
  have hmid1 := (mid8_hw1_algebraic _ hmid_lt).2.1 hm1
  have hhi5 := (hi7_hw2_algebraic _ hhi_lt).2.2.2.mpr ⟨hh25, hh27⟩
  have hxor_eq : (a16L + 0xf9fe0000#32) ^^^ a16L = 0x0a020000#32 := by
    apply BitVec.eq_of_toNat_eq
    have hlo0 := hsp.1
    have hmid_x := hsp.2.1
    have hhi_x := hsp.2.2
    simp only [hm_ne, ↓reduceIte] at hhi_x
    rw [hmid1.1] at hmid_x
    rw [hhi5] at hhi_x
    have hxlt : ((a16L + 0xf9fe0000#32) ^^^ a16L).toNat < 4294967296 := by
      rw [← pow2_32]; exact ((a16L + 0xf9fe0000#32) ^^^ a16L).isLt
    rw [w32_toNat_0a02]
    omega
  have hR_eq : a16L ^^^ 0x0a020000#32 = a16L + 0xf9fe0000#32 := by
    rw [← hxor_eq, BitVec.xor_comm, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hR_eq, w32_add_sub_cancel_left]
  · rw [BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rw [BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]; unfold popcount32; rw [w32_toNat_0a02]; rfl

/-- **Theorem 4c (`b31_dual_xa16_exact_hw3_iff`)**:
    Exact `↔` classification of ALL `hw = 3` representations of `AR16 - AL16 = 0xf9fe0000#32`:
    For EVERY `a16L : W32`, `popcount32 ((a16L + 0xf9fe0000#32) ^^^ a16L) = 3` holds
    IF AND ONLY IF `(a16L + 0xf9fe0000#32) ^^^ a16L ∈ {0x06020000#32, 0x0a020000#32}`,
    IF AND ONLY IF `a16L[17] = true` and `((a16L[25]=true ∧ a16L[26]=true) ∨ (a16L[25]=false ∧ a16L[27]=true))`! -/
theorem b31_dual_xa16_exact_hw3_iff (a16L : W32) :
    let x := (a16L + 0xf9fe0000#32) ^^^ a16L
    (popcount32 x = 3 ↔ (x = 0x06020000#32 ∨ x = 0x0a020000#32)) ∧
    ((x = 0x06020000#32 ∨ x = 0x0a020000#32) ↔
      (a16L.getLsbD 17 = true ∧
       ((a16L.getLsbD 25 = true ∧ a16L.getLsbD 26 = true) ∨
        (a16L.getLsbD 25 = false ∧ a16L.getLsbD 27 = true)))) := by
  have hsp := xa16_xor_split a16L
  have hbits := w32_getLsbD_17_25_26_27 a16L
  dsimp only at hsp ⊢
  have hmid_lt : (a16L.toNat / 131072) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hhi_lt : a16L.toNat / 33554432 < 128 := by have := a16L.isLt; rw [pow2_32] at this; omega
  have hpop := popcount32_split_17_8_7 ((a16L + 0xf9fe0000#32) ^^^ a16L)
  rw [hsp.1, popcountAux_zero, Nat.zero_add, hsp.2.1, hsp.2.2] at hpop
  have hm_prop := mid8_hw1_algebraic ((a16L.toNat / 131072) % 256) hmid_lt
  have hh_prop := hi7_hw2_algebraic (a16L.toNat / 33554432) hhi_lt
  have hx_lt : ((a16L + 0xf9fe0000#32) ^^^ a16L).toNat < 4294967296 := by
    rw [← pow2_32]; exact ((a16L + 0xf9fe0000#32) ^^^ a16L).isLt
  constructor
  · constructor
    · intro hp3
      by_cases hm0 : (a16L.toNat / 131072) % 256 = 0
      · have h8 := hm_prop.1 hm0; omega
      · simp only [hm0, ↓reduceIte] at hpop
        by_cases hodd : ((a16L.toNat / 131072) % 256) % 2 = 1
        · have h1 := hm_prop.2.1 hodd
          have hhi2 : popcountAux 7 (((a16L.toNat / 33554432 + 125) % 128) ^^^ (a16L.toNat / 33554432)) = 2 := by omega
          have h35 := hh_prop.2.1.mp hhi2
          have hx_hi := hsp.2.2
          simp only [hm0, ↓reduceIte] at hx_hi
          have hx_mid := hsp.2.1
          rw [h1.1] at hx_mid
          have hx_lo := hsp.1
          rcases h35 with h3 | h5
          · left; apply BitVec.eq_of_toNat_eq; rw [h3] at hx_hi; rw [w32_toNat_0602]; omega
          · right; apply BitVec.eq_of_toNat_eq; rw [h5] at hx_hi; rw [w32_toNat_0a02]; omega
        · have hev : ((a16L.toNat / 131072) % 256) % 2 = 0 := by omega
          have hge2 := hm_prop.2.2 hev
          have hhge2 := hh_prop.1
          omega
    · rintro (h | h)
      · rw [h]; unfold popcount32; rw [w32_toNat_0602]; rfl
      · rw [h]; unfold popcount32; rw [w32_toNat_0a02]; rfl
  · constructor
    · intro h35
      have hmid_eq : (((a16L + 0xf9fe0000#32) ^^^ a16L).toNat / 131072) % 256 = 1 := by
        rcases h35 with h | h
        · rw [h, w32_toNat_0602]
        · rw [h, w32_toNat_0a02]
      have hm_ne : (a16L.toNat / 131072) % 256 ≠ 0 := by
        intro hm0
        have hmid_x := hsp.2.1
        rw [hm0] at hmid_x
        change (((a16L + 0xf9fe0000#32) ^^^ a16L).toNat / 131072) % 256 = 255 at hmid_x
        omega
      have hodd : ((a16L.toNat / 131072) % 256) % 2 = 1 := by
        by_cases h1 : ((a16L.toNat / 131072) % 256) % 2 = 1
        · exact h1
        · exfalso
          have hev : ((a16L.toNat / 131072) % 256) % 2 = 0 := by omega
          have hge2 := hm_prop.2.2 hev
          have hmid_x := hsp.2.1
          rw [hmid_eq] at hmid_x
          rw [← hmid_x] at hge2
          have hpop1 : popcountAux 8 1 = 1 := rfl
          omega
      have h17 : a16L.getLsbD 17 = true := by rw [hbits.1, hodd]; rfl
      refine ⟨h17, ?_⟩
      have hx_hi := hsp.2.2
      simp only [hm_ne, ↓reduceIte] at hx_hi
      rcases h35 with h | h
      · left
        have h3 : ((a16L.toNat / 33554432 + 125) % 128) ^^^ (a16L.toNat / 33554432) = 3 := by
          rw [← hx_hi, h, w32_toNat_0602]
        have hmod4 := hh_prop.2.2.1.mp h3
        constructor
        · rw [hbits.2.1]; exact decide_eq_true (by omega)
        · rw [hbits.2.2.1]; exact decide_eq_true (by omega)
      · right
        have h5 : ((a16L.toNat / 33554432 + 125) % 128) ^^^ (a16L.toNat / 33554432) = 5 := by
          rw [← hx_hi, h, w32_toNat_0a02]
        have h27 := hh_prop.2.2.2.mp h5
        constructor
        · rw [hbits.2.1]; exact decide_eq_false (by omega)
        · rw [hbits.2.2.2]; exact decide_eq_true h27.2
    · rintro ⟨h17, ⟨h25, h26⟩ | ⟨h25, h27⟩⟩
      · left
        have hs := b31_dual_xa16_std_sound a16L h26 h25 h17
        have hR : a16L + 0xf9fe0000#32 = a16L ^^^ 0x06020000#32 := by
          have := congrArg (· + a16L) hs.1
          rw [w32_sub_add_cancel, w32_add_comm] at this
          exact this.symm
        change (a16L + 0xf9fe0000#32) ^^^ a16L = 0x06020000#32
        rw [hR]; exact hs.2.1
      · right
        have hs := b31_dual_xa16_alt_sound a16L h27 h25 h17
        have hR : a16L + 0xf9fe0000#32 = a16L ^^^ 0x0a020000#32 := by
          have := congrArg (· + a16L) hs.1
          rw [w32_sub_add_cancel, w32_add_comm] at this
          exact this.symm
        change (a16L + 0xf9fe0000#32) ^^^ a16L = 0x0a020000#32
        rw [hR]; exact hs.2.1

/-- **Theorem 4d (`b31_dual_xa16_step19_maj_zero_cost`)**:
    In Step 19 (`dA[18] = 0x80000000#32`, `dA[17] = 0`), BOTH `xA[16] = 0x06020000#32` and
    `xA[16] = 0x0a020000#32` yield `maj32 A18R A17 A16R = maj32 A18L A17 A16L` under
    EXACTLY 4 bit-equality conditions (`A17[31] = A16L[31]` plus `A18L[b] = A17[b]` on the 3 bits of `xA[16]`),
    so unlocking `0x0a020000#32` has ZERO extra Step-19..38 tail cost! -/
theorem b31_dual_xa16_step19_maj_zero_cost
    (a18L a17 a16L : W32)
    (h31 : a17.getLsbD 31 = a16L.getLsbD 31) :
    ((a18L.getLsbD 26 = a17.getLsbD 26 ∧ a18L.getLsbD 25 = a17.getLsbD 25 ∧ a18L.getLsbD 17 = a17.getLsbD 17) →
      maj32 (a18L ^^^ 0x80000000#32) a17 (a16L ^^^ 0x06020000#32) = maj32 a18L a17 a16L) ∧
    ((a18L.getLsbD 27 = a17.getLsbD 27 ∧ a18L.getLsbD 25 = a17.getLsbD 25 ∧ a18L.getLsbD 17 = a17.getLsbD 17) →
      maj32 (a18L ^^^ 0x80000000#32) a17 (a16L ^^^ 0x0a020000#32) = maj32 a18L a17 a16L) := by
  have hgen : ∀ (m : W32),
      m.getLsbD 31 = false →
      (∀ i, i < 32 → m.getLsbD i = true → a18L.getLsbD i = a17.getLsbD i) →
      maj32 (a18L ^^^ 0x80000000#32) a17 (a16L ^^^ m) = maj32 a18L a17 a16L := by
    intro m hm31 hall
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h31i : i = 31
    · subst h31i
      have hmsb : (0x80000000#32 : W32).getLsbD 31 = true := rfl
      rw [hmsb, hm31, h31]
      cases a18L.getLsbD 31 <;> cases a16L.getLsbD 31 <;> rfl
    · have hmsb : (0x80000000#32 : W32).getLsbD i = false := by
        change (2147483648 : Nat).testBit i = false
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
        have hq : 2 ^ 31 / 2 ^ i = 2 ^ (31 - i) := Nat.pow_div (by omega) (by decide)
        rw [← pow2_31, hq]
        have hge1 : 31 - i = (30 - i) + 1 := by omega
        rw [hge1, Nat.pow_succ, Nat.mul_mod_left]; rfl
      rw [hmsb, Bool.xor_false]
      cases hmi : m.getLsbD i
      · simp
      · have heq := hall i hi hmi
        rw [heq]
        cases a17.getLsbD i <;> cases a16L.getLsbD i <;> rfl
  constructor
  · rintro ⟨h26, h25, h17⟩
    apply hgen 0x06020000#32 rfl
    intro i hi hmi
    have : ∀ j : Fin 32, (0x06020000#32 : W32).getLsbD j.val = true → j.val = 17 ∨ j.val = 25 ∨ j.val = 26 := by decide
    rcases this ⟨i, hi⟩ hmi with rfl | rfl | rfl <;> assumption
  · rintro ⟨h27, h25, h17⟩
    apply hgen 0x0a020000#32 rfl
    intro i hi hmi
    have : ∀ j : Fin 32, (0x0a020000#32 : W32).getLsbD j.val = true → j.val = 17 ∨ j.val = 25 ∨ j.val = 27 := by decide
    rcases this ⟨i, hi⟩ hmi with rfl | rfl | rfl <;> assumption

-- ============================================================================
-- THEOREM 5 (BONUS DISCOVERY FROM CENSUS): Universal `dA[13][0] = 1` & `zA13` UNSAT!
-- ============================================================================

private theorem w32_add_mod2 (a b : W32) : (a + b).toNat % 2 = (a.toNat % 2 + b.toNat % 2) % 2 := by
  have hlt : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := by simp [BitVec.toNat_add]
  have hd : 2 ∣ 2 ^ 32 := by rw [pow2_32]; decide
  rw [hlt, Nat.mod_mod_of_dvd _ hd, Nat.add_mod]

private theorem w32_getLsbD0_eq_mod2 (x : W32) :
    (if x.getLsbD 0 then 1 else 0) = x.toNat % 2 := by
  have := w32_getLsbD_toNat_div x 0; simpa using this

/-- **Theorem 5 (`b31_all110k_step17_dA13_odd_and_zA13_unsat`)**:
    Universally on `M05`, `ALL12K`, AND `ALL110K`, for BOTH `xA[16] ∈ {0x06020000, 0x0a020000}`:
    the Step-17 AE equation combined with Step-18 `AE18_diff` FORCES
    `A13R.getLsbD 0 = !A13L.getLsbD 0` (pure unit clause `[dA[13][0]]`!),
    proving `zA13` (`A13R = A13L`) is universally UNSAT! -/
theorem b31_all110k_step17_dA13_odd_and_zA13_unsat
    (a17 a16L a16R a15L a15R a14L a14R a13L a13R e17L e17R : W32)
    (hae17_L : a17 + a13L = e17L + (S0 a16L + maj32 a16L a15L a14L))
    (hae17_R : a17 + a13R = e17R + (S0 a16R + maj32 a16R a15R a14R))
    (hae18   : AE18_diff a17 a16L a16R a15L a15R a14L a14R)
    (ha16    : a16R ^^^ a16L = 0x06020000#32 ∨ a16R ^^^ a16L = 0x0a020000#32)
    (ha15    : (a15R - a15L) &&& 0x3f#32 = 0#32)
    (he17_b0 : (e17R ^^^ e17L).getLsbD 0 = true) :
    ((a13R ^^^ a13L).getLsbD 0 = true) ∧ (a13R ≠ a13L) := by
  have ha16_lo6 : (a16R ^^^ a16L) &&& 0x3f#32 = 0#32 := by
    rcases ha16 with h | h <;> (rw [h]; decide)
  have ha14_lo6 := (b31_all12k_step18_dA14_mod64_zero a17 a16L a16R a15L a15R a14L a14R hae18 ha16_lo6 ha15).2.2
  have hS0_b0 : (S0 a16R ^^^ S0 a16L).getLsbD 0 = false := by
    rw [← S0_xor]
    rcases ha16 with h | h <;> (rw [h]; decide)
  have h16_b0 : a16R.getLsbD 0 = a16L.getLsbD 0 := by
    have h0 := congrArg (fun v => v.getLsbD 0) ha16_lo6
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h0
    have hm : (0x3f#32 : W32).getLsbD 0 = true := rfl
    rw [hm, Bool.and_true] at h0
    cases hR : a16R.getLsbD 0 <;> cases hL : a16L.getLsbD 0 <;> simp_all
  have h15_b0 : a15R.getLsbD 0 = a15L.getLsbD 0 := by
    have h0 := (w32_and3f_zero_iff_mod64 (a15R - a15L)).mp ha15
    rw [w32_sub_mod64] at h0
    have hR : a15R.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hL : a15L.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hmod : a15R.toNat % 64 = a15L.toNat % 64 := by omega
    exact (w32_mod64_eq_iff_getLsbD a15R a15L).mp hmod 0 (by decide)
  have h14_b0 : a14R.getLsbD 0 = a14L.getLsbD 0 := by
    have h0 := congrArg (fun v => v.getLsbD 0) ha14_lo6
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h0
    have hm : (0x3f#32 : W32).getLsbD 0 = true := rfl
    rw [hm, Bool.and_true] at h0
    cases hR : a14R.getLsbD 0 <;> cases hL : a14L.getLsbD 0 <;> simp_all
  have hmaj_b0 : (maj32 a16R a15R a14R).getLsbD 0 = (maj32 a16L a15L a14L).getLsbD 0 := by
    simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, h16_b0, h15_b0, h14_b0]
  have hS0_eq : (S0 a16R).getLsbD 0 = (S0 a16L).getLsbD 0 := by
    simp only [BitVec.getLsbD_xor] at hS0_b0
    cases hR : (S0 a16R).getLsbD 0 <;> cases hL : (S0 a16L).getLsbD 0 <;> simp_all
  have hmL := congrArg (fun v : W32 => v.toNat % 2) hae17_L
  have hmR := congrArg (fun v : W32 => v.toNat % 2) hae17_R
  rw [w32_add_mod2, w32_add_mod2, w32_add_mod2] at hmL hmR
  rw [← w32_getLsbD0_eq_mod2 a17, ← w32_getLsbD0_eq_mod2 a13L, ← w32_getLsbD0_eq_mod2 e17L,
      ← w32_getLsbD0_eq_mod2 (S0 a16L), ← w32_getLsbD0_eq_mod2 (maj32 a16L a15L a14L)] at hmL
  rw [← w32_getLsbD0_eq_mod2 a17, ← w32_getLsbD0_eq_mod2 a13R, ← w32_getLsbD0_eq_mod2 e17R,
      ← w32_getLsbD0_eq_mod2 (S0 a16R), ← w32_getLsbD0_eq_mod2 (maj32 a16R a15R a14R)] at hmR
  rw [hS0_eq, hmaj_b0] at hmR
  simp only [BitVec.getLsbD_xor] at he17_b0 ⊢
  have hodd : (a13R.getLsbD 0 ^^ a13L.getLsbD 0) = true := by
    generalize (if a17.getLsbD 0 then 1 else 0) = v17 at hmL hmR
    generalize (if (S0 a16L).getLsbD 0 then 1 else 0) = vS at hmL hmR
    generalize (if (maj32 a16L a15L a14L).getLsbD 0 then 1 else 0) = vM at hmL hmR
    cases hL : a13L.getLsbD 0 <;> cases hR : a13R.getLsbD 0 <;>
    cases heL : e17L.getLsbD 0 <;> cases heR : e17R.getLsbD 0 <;>
    simp only [hL, hR, heL, heR, Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] at he17_b0 hmL hmR ⊢
    all_goals first | rfl | exact Bool.noConfusion he17_b0 | (have := hmL.symm.trans hmR; omega)
  refine ⟨hodd, ?_⟩
  intro heq
  rw [heq, Bool.xor_self] at hodd
  exact Bool.noConfusion hodd

end Wild14E6WZeroWordLaws

-- ============================================================================
-- Strict Pure-Kernel Axiom Audit on EVERY Public Theorem
-- ============================================================================
#print axioms Wild14E6WZeroWordLaws.e6w_step18_diff_iff
#print axioms Wild14E6WZeroWordLaws.e6w_step18_bijective_recovery
#print axioms Wild14E6WZeroWordLaws.b31_zA10_11_zE11_step11_collapse
#print axioms Wild14E6WZeroWordLaws.b31_zA10_11_zE11_step12_collapse
#print axioms Wild14E6WZeroWordLaws.b31_zA10_11_zE11_step15_vanishing
#print axioms Wild14E6WZeroWordLaws.b31_all12k_step18_dA14_mod64_zero
#print axioms Wild14E6WZeroWordLaws.b31_all12k_ze14_step18_carry_chain_and_e17_xor
#print axioms Wild14E6WZeroWordLaws.b31_dual_xa16_std_sound
#print axioms Wild14E6WZeroWordLaws.b31_dual_xa16_alt_sound
#print axioms Wild14E6WZeroWordLaws.b31_dual_xa16_exact_hw3_iff
#print axioms Wild14E6WZeroWordLaws.b31_dual_xa16_step19_maj_zero_cost
#print axioms Wild14E6WZeroWordLaws.b31_all110k_step17_dA13_odd_and_zA13_unsat
