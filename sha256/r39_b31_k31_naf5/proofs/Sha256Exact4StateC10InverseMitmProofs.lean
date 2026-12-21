/-
  Lamb6StateInverseMitmProofs.lean
  H186 — Pure-Kernel Lean 4 Proofs for Lamb (@lamb356)'s Wave 74B–75A
         Inner 6-State (bw, ce) (E8L, WL[12]) Inverse-MITM Telescope

  Toolchain: standalone pure-kernel Lean 4 (zero external imports)
  Invariants: 0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 custom axioms, 0 ofReduceBool.

  Explicit Attribution:
    - Lamb (@lamb356): Wave 74B–75A (E8L, WL[12]) Inverse-MITM Telescope (dW18 == T = 0),
      6-state (bw, ce) carry-range catch (ce in {-1, 0, +1}, ctz = 1 completeness),
      and non-separability of the global additive split.
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision track.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer architecture.
-/

namespace Sha256Exact4StateC10InverseMitm

/-! ## 1. Pure-Kernel BitVec 32 SHA-256 Definitions (0 imports) -/

def H32 : BitVec 32 := 0x80000000#32

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

/-- Exact `dW18` expression as a function of `E8L` (with `E8R = E8L ^^^ H32`):
    `dW18 = dE11 - dS1(E10) + ds1_16 - (ch(E10R, E9R, E8L ^ H32) - ch(E10L, E9L, E8L))`. -/
def dW18_expr (dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L : BitVec 32) : BitVec 32 :=
  dE11 - dS1_10 + ds1_16 - (ch32 E10R E9R (E8L ^^^ H32) - ch32 E10L E9L E8L)

/-- Base term `R` independent of `E8L`. -/
def R_base (dE11 dS1_10 ds1_16 E10L E10R E9L E9R : BitVec 32) : BitVec 32 :=
  dE11 - dS1_10 + ds1_16 - ((E10R &&& E9R) - (E10L &&& E9L))

/-- Split form of `dW18` separating the `E8L`-independent base `R` from the `E8L`-dependent term. -/
def dW18_split (dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L : BitVec 32) : BitVec 32 :=
  R_base dE11 dS1_10 ds1_16 E10L E10R E9L E9R -
    ((~~~E10R &&& (E8L ^^^ H32)) - (~~~E10L &&& E8L))

/-- Exact `exists_e7` predicate for Step 10 (`rhs10 = dE10 - dS1(E9) - H32`). -/
def exists_e7 (rhs10 E9L E9R E8L : BitVec 32) : Prop :=
  ∃ e7 : BitVec 32, ch32 E9R (E8L ^^^ H32) e7 - ch32 E9L E8L e7 = rhs10

/-- Split 3-term target `U_e7(E8L) = rhs10 - (E9R & (E8L ^ H32)) + (E9L & E8L)`. -/
def U_e7 (rhs10 E9L E9R E8L : BitVec 32) : BitVec 32 :=
  rhs10 - (E9R &&& (E8L ^^^ H32)) + (E9L &&& E8L)

/-! ## 2. Basic BitVec 32 Ring & Elementary Bit Helpers -/

private theorem bv32_add_neg (a : BitVec 32) : a + (-a) = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv32_neg_add (a : BitVec 32) : (-a) + a = 0#32 := by
  rw [BitVec.add_comm, bv32_add_neg]

private theorem bv32_neg_add_distrib (a b : BitVec 32) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0#32 := by
    rw [BitVec.add_assoc, ← BitVec.add_assoc b (-a) (-b),
        BitVec.add_comm b (-a), BitVec.add_assoc (-a) b (-b),
        bv32_add_neg, BitVec.add_zero, bv32_add_neg]
  calc -(a + b) = -(a + b) + 0#32 := (BitVec.add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := by rw [← BitVec.add_assoc]
    _ = (-a) + (-b) := by rw [bv32_neg_add, BitVec.zero_add]

private theorem bv32_sub_cancel_add (a b : BitVec 32) : (a - b) + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv32_neg_add, BitVec.add_zero]

private theorem bv32_add_sub_cancel_left (a b : BitVec 32) : (a + b) - a = b := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm a b, BitVec.add_assoc, bv32_add_neg, BitVec.add_zero]

private theorem bv32_sub_add_distrib (a b c d : BitVec 32) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib]
  rw [BitVec.add_assoc, ← BitVec.add_assoc b (-c) (-d),
      BitVec.add_comm b (-c), BitVec.add_assoc (-c) b (-d), ← BitVec.add_assoc]

private theorem bv32_sub_eq_iff (a b c : BitVec 32) : a - b = c ↔ b = a - c := by
  constructor
  · intro h
    rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
        BitVec.neg_neg, ← BitVec.add_assoc, bv32_add_neg, BitVec.zero_add]
  · intro h
    rw [h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
        BitVec.neg_neg, ← BitVec.add_assoc, bv32_add_neg, BitVec.zero_add]

def bInt (b : Bool) : Int := if b then 1 else 0

private theorem testBit_zero_eq_decide (a : Nat) : a.testBit 0 = decide (a % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_zero]
  cases Nat.mod_two_eq_zero_or_one a with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem testBit_zero_eq_mod (a : Nat) : bInt (a.testBit 0) = ((a % 2 : Nat) : Int) := by
  rw [testBit_zero_eq_decide]
  cases Nat.mod_two_eq_zero_or_one a with
  | inl h => simp [h, bInt]
  | inr h => simp [h, bInt]

private theorem nat_and_div2 (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((a &&& b) / 2 ^ 1).testBit i = ((a / 2 ^ 1) &&& (b / 2 ^ 1)).testBit i
  rw [Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem nat_xor_div2 (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((a ^^^ b) / 2 ^ 1).testBit i = ((a / 2 ^ 1) ^^^ (b / 2 ^ 1)).testBit i
  rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem nat_and_mod2 (a b : Nat) : (a &&& b) % 2 = (a % 2) * (b % 2) := by
  have h0 : (a &&& b).testBit 0 = (a.testBit 0 && b.testBit 0) := Nat.testBit_and a b 0
  rw [testBit_zero_eq_decide, testBit_zero_eq_decide, testBit_zero_eq_decide] at h0
  cases Nat.mod_two_eq_zero_or_one a with
  | inl h1 =>
      cases Nat.mod_two_eq_zero_or_one b with
      | inl h2 =>
          cases Nat.mod_two_eq_zero_or_one (a &&& b) with
          | inl hc => simp [h1, h2, hc]
          | inr hc => simp [h1, h2, hc] at h0
      | inr h2 =>
          cases Nat.mod_two_eq_zero_or_one (a &&& b) with
          | inl hc => simp [h1, h2, hc]
          | inr hc => simp [h1, h2, hc] at h0
  | inr h1 =>
      cases Nat.mod_two_eq_zero_or_one b with
      | inl h2 =>
          cases Nat.mod_two_eq_zero_or_one (a &&& b) with
          | inl hc => simp [h1, h2, hc]
          | inr hc => simp [h1, h2, hc] at h0
      | inr h2 =>
          cases Nat.mod_two_eq_zero_or_one (a &&& b) with
          | inl hc => simp [h1, h2, hc] at h0
          | inr hc => simp [h1, h2, hc]

private theorem nat_xor_mod2 (a b : Nat) : (a ^^^ b) % 2 = (a + b) % 2 := by
  have h0 : (a ^^^ b).testBit 0 = xor (a.testBit 0) (b.testBit 0) := Nat.testBit_xor a b 0
  rw [testBit_zero_eq_decide, testBit_zero_eq_decide, testBit_zero_eq_decide] at h0
  cases Nat.mod_two_eq_zero_or_one a with
  | inl h1 =>
      cases Nat.mod_two_eq_zero_or_one b with
      | inl h2 =>
          cases Nat.mod_two_eq_zero_or_one (a ^^^ b) with
          | inl hc => simp [hc]; omega
          | inr hc => simp [h1, h2, hc] at h0
      | inr h2 =>
          cases Nat.mod_two_eq_zero_or_one (a ^^^ b) with
          | inl hc => simp [h1, h2, hc] at h0
          | inr hc => simp [hc]; omega
  | inr h1 =>
      cases Nat.mod_two_eq_zero_or_one b with
      | inl h2 =>
          cases Nat.mod_two_eq_zero_or_one (a ^^^ b) with
          | inl hc => simp [h1, h2, hc] at h0
          | inr hc => simp [hc]; omega
      | inr h2 =>
          cases Nat.mod_two_eq_zero_or_one (a ^^^ b) with
          | inl hc => simp [hc]; omega
          | inr hc => simp [h1, h2, hc] at h0

private theorem testBit_zero_and_eq (a b : Nat) :
    bInt (a.testBit 0 && b.testBit 0) = (((a &&& b) % 2 : Nat) : Int) := by
  have h0 : (a &&& b).testBit 0 = (a.testBit 0 && b.testBit 0) := Nat.testBit_and a b 0
  rw [← h0]
  exact testBit_zero_eq_mod (a &&& b)

private theorem testBit_zero_and_bool (a b : Nat) :
    (a &&& b).testBit 0 = (a.testBit 0 && b.testBit 0) :=
  Nat.testBit_and a b 0

/-- Disjoint bit-positions turn XOR into addition (proved by elementary `Nat` bit induction). -/
private theorem nat_add_eq_xor_of_and_zero : ∀ (k a b : Nat),
    a < 2 ^ k → b < 2 ^ k → (a &&& b) = 0 → a + b = a ^^^ b
  | 0, a, b, ha, hb, _ => by
      simp only [Nat.pow_zero] at ha hb
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; rfl
  | k + 1, a, b, ha, hb, hand => by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have ha2 : a / 2 < 2 ^ k := by omega
      have hb2 : b / 2 < 2 ^ k := by omega
      have hand_div : (a / 2) &&& (b / 2) = 0 := by
        rw [← nat_and_div2, hand]
      have ih := nat_add_eq_xor_of_and_zero k (a / 2) (b / 2) ha2 hb2 hand_div
      have hlsb_mul : (a % 2) * (b % 2) = 0 := by
        rw [← nat_and_mod2, hand]
      have hmod_ab : (a + b) % 2 = (a ^^^ b) % 2 := (nat_xor_mod2 a b).symm
      have hdiv_ab : (a + b) / 2 = (a ^^^ b) / 2 := by
        rw [nat_xor_div2, ← ih]
        cases Nat.mod_two_eq_zero_or_one a with
        | inl h1 =>
            cases Nat.mod_two_eq_zero_or_one b with
            | inl h2 => omega
            | inr h2 => omega
        | inr h1 =>
            cases Nat.mod_two_eq_zero_or_one b with
            | inl h2 => omega
            | inr h2 => simp [h1, h2] at hlsb_mul
      omega

theorem bv32_xor_eq_add_of_and_zero (a b : BitVec 32) (h : a &&& b = 0#32) :
    a ^^^ b = a + b := by
  apply BitVec.eq_of_toNat_eq
  have hand : a.toNat &&& b.toNat = 0 := by
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and] using this
  have hsum := nat_add_eq_xor_of_and_zero 32 a.toNat b.toNat a.isLt b.isLt hand
  simp only [BitVec.toNat_xor, BitVec.toNat_add]
  have hlt : a.toNat ^^^ b.toNat < 2 ^ 32 := Nat.xor_lt_two_pow a.isLt b.isLt
  rw [← hsum]
  omega

/-- Exact identity: `ch32 e f g = (e &&& f) + (~~~e &&& g)` (disjoint bit positions). -/
theorem ch32_eq_add (e f g : BitVec 32) :
    ch32 e f g = (e &&& f) + (~~~e &&& g) := by
  unfold ch32
  apply bv32_xor_eq_add_of_and_zero
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> simp [hi]

/-- Exact algebraic split of `dW18`:
    `dW18_expr = (dE11 - dS1_10 + ds1_16 - ((E10R & E9R) - (E10L & E9L))) - ((~E10R & (E8L ^ H32)) - (~E10L & E8L))`. -/
theorem dW18_eq_split (dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L : BitVec 32) :
    dW18_expr dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L =
    dW18_split dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L := by
  unfold dW18_expr dW18_split R_base
  rw [ch32_eq_add E10R E9R (E8L ^^^ H32), ch32_eq_add E10L E9L E8L]
  rw [bv32_sub_add_distrib]
  simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib, BitVec.add_assoc]

/-- Exact algebraic equivalence for Step 10 `exists_e7` in 3-term `U_e7` form. -/
theorem ch32_step10_iff_U_e7 (rhs10 E9L E9R E8L E7 : BitVec 32) :
    (ch32 E9R (E8L ^^^ H32) E7 - ch32 E9L E8L E7 = rhs10) ↔
    ((~~~E9R &&& E7) - (~~~E9L &&& E7) = U_e7 rhs10 E9L E9R E8L) := by
  unfold U_e7
  rw [ch32_eq_add E9R (E8L ^^^ H32) E7, ch32_eq_add E9L E8L E7, bv32_sub_add_distrib]
  let p : BitVec 32 := (E9R &&& (E8L ^^^ H32)) - (E9L &&& E8L)
  let q : BitVec 32 := (~~~E9R &&& E7) - (~~~E9L &&& E7)
  have hU : rhs10 - (E9R &&& (E8L ^^^ H32)) + (E9L &&& E8L) = rhs10 - p := by
    simp only [p, BitVec.sub_eq_add_neg, bv32_neg_add_distrib, BitVec.neg_neg, BitVec.add_assoc]
  change (p + q = rhs10) ↔ (q = rhs10 - (E9R &&& (E8L ^^^ H32)) + (E9L &&& E8L))
  rw [hU]
  constructor
  · intro h
    have : (p + q) - p = rhs10 - p := by rw [h]
    rwa [bv32_add_sub_cancel_left] at this
  · intro h
    rw [h, BitVec.add_comm, bv32_sub_cancel_add]

theorem exists_e7_iff_U_e7 (rhs10 E9L E9R E8L : BitVec 32) :
    exists_e7 rhs10 E9L E9R E8L ↔
    ∃ e7 : BitVec 32, (~~~E9R &&& e7) - (~~~E9L &&& e7) = U_e7 rhs10 E9L E9R E8L := by
  unfold exists_e7
  exact exists_congr (fun e7 => ch32_step10_iff_U_e7 rhs10 E9L E9R E8L e7)

/-! ## 3. Exact Single-Bit Borrow Dynamics (`bw ∈ {0, 1}`) for `dW18 == T` -/

/-- Single-bit transition for `x - y - bw ≡ d (mod 2)` returning next borrow `nbw ∈ {0, 1}`. -/
def bwStep (xb yb db bw : Bool) : Option Bool :=
  let v : Int := bInt xb - bInt yb - bInt bw
  if (v.emod 2 == bInt db) then some (decide (v < 0)) else none

/-- Fundamental single-bit borrow equation over `ℤ`. -/
theorem bwStep_iff (xb yb db bw nbw : Bool) :
    bwStep xb yb db bw = some nbw ↔
    bInt xb - bInt yb - bInt bw = bInt db - 2 * bInt nbw := by
  cases xb <;> cases yb <;> cases db <;> cases bw <;> cases nbw <;> decide

/-- Bitwise subtraction borrow recurrence over `n` LSBs. -/
def bwRunN : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _ => true
  | n + 1, x, y, d, bw =>
      match bwStep (x.testBit 0) (y.testBit 0) (d.testBit 0) bw with
      | some nbw => bwRunN n (x / 2) (y / 2) (d / 2) nbw
      | none => false

private theorem int_pow2_succ (n : Nat) : (2 : Int) ^ (n + 1) = 2 * (2 : Int) ^ n := by
  rw [Int.pow_succ, Int.mul_comm]

private theorem int_pow2_pos (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [int_pow2_succ]; omega

private theorem int_pow2_eq_nat (n : Nat) : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [int_pow2_succ, Nat.pow_succ, Int.natCast_mul, ih]
      simp [Int.mul_comm]

private theorem int_emod_one_eq_zero (z : Int) : z.emod 1 = 0 := by
  change z % 1 = 0
  exact Int.emod_one z

private theorem int_emod2_cases (z : Int) : z.emod 2 = 0 ∨ z.emod 2 = 1 := by
  have h0 : 0 ≤ z.emod 2 := Int.emod_nonneg z (by omega)
  have h1 : z.emod 2 < 2 := Int.emod_lt_of_pos z (by omega)
  omega

private theorem int_add_2mul_emod2 (a b : Int) : (a + 2 * b).emod 2 = a.emod 2 :=
  Int.add_mul_emod_self_left a 2 b

private theorem int_fdiv2_add_emod2 (v : Int) : 2 * (v.fdiv 2) + v.emod 2 = v := by
  cases v with
  | ofNat n =>
      cases n with
      | zero => decide
      | succ k =>
          have hf : (Int.ofNat (k + 1)).fdiv 2 = Int.ofNat ((k + 1) / 2) := rfl
          have he : (Int.ofNat (k + 1)).emod 2 = Int.ofNat ((k + 1) % 2) := rfl
          rw [hf, he]
          exact congrArg Int.ofNat (Nat.div_add_mod (k + 1) 2)
  | negSucc n =>
      have hf : (Int.negSucc n).fdiv 2 = Int.negSucc (n / 2) := rfl
      have hdiv_e : (Int.negSucc n) / 2 = Int.negSucc (n / 2) := rfl
      have hmod_e : (Int.negSucc n).emod 2 = (Int.negSucc n) - 2 * Int.negSucc (n / 2) := by
        change (Int.negSucc n) % 2 = _
        rw [Int.emod_def, hdiv_e]
      rw [hf, hmod_e]
      omega

/-- Exact `n`-bit soundness & completeness for the borrow state machine (`bw ∈ {0, 1}`). -/
theorem bwRunN_iff : ∀ (n x y d : Nat) (bw : Bool),
    bwRunN n x y d bw = true ↔
    ((x : Int) - (y : Int) - bInt bw).emod (2 ^ n : Int) = (d : Int).emod (2 ^ n : Int)
  | 0, x, y, d, bw => by
      change true = true ↔ ((x : Int) - (y : Int) - bInt bw).emod 1 = (d : Int).emod 1
      rw [int_emod_one_eq_zero, int_emod_one_eq_zero]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1, x, y, d, bw => by
      simp only [bwRunN]
      have hx0 := testBit_zero_eq_mod x
      have hy0 := testBit_zero_eq_mod y
      have hd0 := testBit_zero_eq_mod d
      have hpow := int_pow2_succ n
      have hpos := int_pow2_pos n
      constructor
      · intro h
        split at h
        · rename_i nbw hstep
          have hbit := (bwStep_iff _ _ _ _ _).mp hstep
          have ih := (bwRunN_iff n (x / 2) (y / 2) (d / 2) nbw).mp h
          have heq : (x : Int) - (y : Int) - bInt bw - (d : Int) =
              2 * ((x / 2 : Int) - (y / 2 : Int) - bInt nbw - (d / 2 : Int)) := by
            have hx := Nat.div_add_mod x 2
            have hy := Nat.div_add_mod y 2
            have hd := Nat.div_add_mod d 2
            omega
          have hdvd : (2 : Int) ^ n ∣ ((x / 2 : Int) - (y / 2 : Int) - bInt nbw - (d / 2 : Int)) :=
            Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ih)
          have hdvd2 : (2 : Int) ^ (n + 1) ∣ ((x : Int) - (y : Int) - bInt bw - (d : Int)) := by
            rw [hpow, heq]
            exact Int.mul_dvd_mul_left 2 hdvd
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd2)
        · contradiction
      · intro h
        have hdvd2 : (2 : Int) ^ (n + 1) ∣ ((x : Int) - (y : Int) - bInt bw - (d : Int)) :=
          Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
        have hmod2 : ((x : Int) - (y : Int) - bInt bw - (d : Int)).emod 2 = 0 := by
          have : (2 : Int) ∣ (2 : Int) ^ (n + 1) := by rw [hpow]; exact Int.dvd_mul_right 2 _
          exact Int.emod_eq_zero_of_dvd (Int.dvd_trans this hdvd2)
        let nbw : Bool := decide (bInt (x.testBit 0) - bInt (y.testBit 0) - bInt bw < 0)
        have hstep : bwStep (x.testBit 0) (y.testBit 0) (d.testBit 0) bw = some nbw := by
          unfold bwStep
          have hcond : (bInt (x.testBit 0) - bInt (y.testBit 0) - bInt bw).emod 2 = bInt (d.testBit 0) := by
            rw [hx0, hy0, hd0]
            have hlin : (x : Int) - (y : Int) - bInt bw - (d : Int) =
                (((x % 2 : Nat) : Int) - ((y % 2 : Nat) : Int) - bInt bw - ((d % 2 : Nat) : Int)) +
                2 * ((x / 2 : Int) - (y / 2 : Int) - (d / 2 : Int)) := by
              have hx := Nat.div_add_mod x 2; have hy := Nat.div_add_mod y 2; have hd := Nat.div_add_mod d 2; omega
            have hm2_d : (((x % 2 : Nat) : Int) - ((y % 2 : Nat) : Int) - bInt bw - ((d % 2 : Nat) : Int)).emod 2 = 0 := by
              rw [hlin, int_add_2mul_emod2] at hmod2
              exact hmod2
            have hm_lo := Nat.mod_two_eq_zero_or_one x
            have hm_ly := Nat.mod_two_eq_zero_or_one y
            have hm_ld := Nat.mod_two_eq_zero_or_one d
            rcases hm_lo with hxo | hxo <;> rcases hm_ly with hyo | hyo <;> rcases hm_ld with hdo | hdo <;>
              cases bw <;> (simp only [hxo, hyo, hdo, bInt, Bool.false_eq_true, ↓reduceIte] at hm2_d ⊢; first | decide | (exfalso; revert hm2_d; decide))
          simp only [hcond, BEq.rfl, ↓reduceIte, nbw]
        rw [hstep]
        have hbit := (bwStep_iff _ _ _ _ _).mp hstep
        have heq : (x : Int) - (y : Int) - bInt bw - (d : Int) =
            2 * ((x / 2 : Int) - (y / 2 : Int) - bInt nbw - (d / 2 : Int)) := by
          have hx := Nat.div_add_mod x 2
          have hy := Nat.div_add_mod y 2
          have hd := Nat.div_add_mod d 2
          omega
        have hdvd : (2 : Int) ^ n ∣ ((x / 2 : Int) - (y / 2 : Int) - bInt nbw - (d / 2 : Int)) := by
          rw [hpow, heq] at hdvd2
          exact (Int.mul_dvd_mul_iff_left (by omega : (2 : Int) ≠ 0)).mp hdvd2
        exact (bwRunN_iff n (x / 2) (y / 2) (d / 2) nbw).mpr
          (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd))

/-- 32-bit specialization: `bwRunN 32` is sound and complete for `BitVec 32` subtraction `x - y = d`. -/
theorem bwRun32_iff_bv32_sub (x y d : BitVec 32) :
    bwRunN 32 x.toNat y.toNat d.toNat false = true ↔ x - y = d := by
  rw [bwRunN_iff 32 x.toNat y.toNat d.toNat false]
  simp only [bInt, Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
  have hpow : (2 : Int) ^ 32 = (4294967296 : Int) := by decide
  rw [hpow]
  have hx : x.toNat < 4294967296 := x.isLt
  have hy : y.toNat < 4294967296 := y.isLt
  have hd : d.toNat < 4294967296 := d.isLt
  have hsub : (x - y).toNat = (4294967296 - y.toNat + x.toNat) % 4294967296 := by
    rw [BitVec.toNat_sub]
  have hshift : ((x.toNat : Int) - (y.toNat : Int)).emod 4294967296 =
      (((4294967296 - y.toNat + x.toNat) % 4294967296 : Nat) : Int) := by
    have h1 : (x.toNat : Int) - (y.toNat : Int) = ((4294967296 - y.toNat + x.toNat : Nat) : Int) - 4294967296 := by omega
    rw [h1]
    change (((4294967296 - y.toNat + x.toNat : Nat) : Int) - 4294967296) % 4294967296 = _
    rw [Int.sub_emod_right]
    exact (Int.natCast_emod _ _).symm
  have hd_mod : (d.toNat : Int).emod 4294967296 = (d.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hshift, hd_mod]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hsub]; omega
  · intro h
    subst h
    rw [hsub]

/-- Exact `dW18 == T` borrow characterization (corollary `T = 0#32` for `mod_naf == 0`). -/
theorem dw18_target_bw_iff (dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L T : BitVec 32) :
    bwRunN 32
      (~~~E10R &&& (E8L ^^^ H32)).toNat
      (~~~E10L &&& E8L).toNat
      (R_base dE11 dS1_10 ds1_16 E10L E10R E9L E9R - T).toNat
      false = true ↔
    dW18_expr dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L = T := by
  rw [bwRun32_iff_bv32_sub, dW18_eq_split, dW18_split]
  exact (bv32_sub_eq_iff (R_base dE11 dS1_10 ds1_16 E10L E10R E9L E9R)
                         ((~~~E10R &&& (E8L ^^^ H32)) - (~~~E10L &&& E8L)) T).symm

theorem dw18_zero_bw_iff (dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L : BitVec 32) :
    bwRunN 32
      (~~~E10R &&& (E8L ^^^ H32)).toNat
      (~~~E10L &&& E8L).toNat
      (R_base dE11 dS1_10 ds1_16 E10L E10R E9L E9R).toNat
      false = true ↔
    dW18_expr dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L = 0#32 := by
  have h := dw18_target_bw_iff dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L 0#32
  simpa [BitVec.sub_zero] using h

/-! ## 4. Exact 3-Term Carry Range Theorem (`ce ∈ {-1, 0, +1}`) & Exact 6-State `(bw, ce)` -/

inductive Ce3
  | neg1
  | zero
  | pos1
  deriving DecidableEq, Repr

def Ce3.toInt : Ce3 → Int
  | .neg1 => -1
  | .zero => 0
  | .pos1 => 1

/-- Exact 6-state `(bw, ce)` type with `bw ∈ {0, 1}` and `ce ∈ {-1, 0, +1}`. -/
abbrev St6 := Bool × Ce3

/-- Exact bijection proving `|St6| = 6`. -/
def st6ToFin : St6 → Fin 6
  | (false, .neg1) => ⟨0, by omega⟩
  | (false, .zero) => ⟨1, by omega⟩
  | (false, .pos1) => ⟨2, by omega⟩
  | (true,  .neg1) => ⟨3, by omega⟩
  | (true,  .zero) => ⟨4, by omega⟩
  | (true,  .pos1) => ⟨5, by omega⟩

def finToSt6 : Fin 6 → St6
  | ⟨0, _⟩ => (false, .neg1)
  | ⟨1, _⟩ => (false, .zero)
  | ⟨2, _⟩ => (false, .pos1)
  | ⟨3, _⟩ => (true,  .neg1)
  | ⟨4, _⟩ => (true,  .zero)
  | ⟨5, _⟩ => (true,  .pos1)

theorem st6_bijection_left (s : St6) : finToSt6 (st6ToFin s) = s := by
  rcases s with ⟨bw, ce⟩
  cases bw <;> cases ce <;> rfl

theorem st6_bijection_right (i : Fin 6) : st6ToFin (finToSt6 i) = i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl

/-- Single-bit step for the 3-term carry equation `U_e7 = rhs10 - (e9R & e8R) + (e9L & e8L)`:
    `v = rb - (e9r && e8r) + (e9l && e8l) + ce = ub + 2 * nce` (Euclidean division). -/
def ceStepInt (rb e9r e8r e9l e8l : Bool) (ce : Int) : Bool × Int :=
  let v : Int := bInt rb - bInt (e9r && e8r) + bInt (e9l && e8l) + ce
  (decide (v.emod 2 = 1), v.fdiv 2)

/-- Fundamental single-bit 3-term carry identity over `ℤ`. -/
theorem ceStepInt_eq (rb e9r e8r e9l e8l : Bool) (ce : Int) :
    let (ub, nce) := ceStepInt rb e9r e8r e9l e8l ce
    bInt rb - bInt (e9r && e8r) + bInt (e9l && e8l) + ce = bInt ub + 2 * nce := by
  unfold ceStepInt
  have hdiv : 2 * ((bInt rb - bInt (e9r && e8r) + bInt (e9l && e8l) + ce).fdiv 2) +
              (bInt rb - bInt (e9r && e8r) + bInt (e9l && e8l) + ce).emod 2 =
              bInt rb - bInt (e9r && e8r) + bInt (e9l && e8l) + ce :=
    int_fdiv2_add_emod2 _
  have hmod := int_emod2_cases (bInt rb - bInt (e9r && e8r) + bInt (e9l && e8l) + ce)
  rcases hmod with h0 | h1
  · dsimp only
    have h0' : (decide ((bInt rb - bInt (e9r && e8r) + bInt (e9l && e8l) + ce).emod 2 = 1)) = false := by
      rw [h0]; decide
    rw [h0', show bInt false = 0 from rfl]; omega
  · dsimp only
    have h1' : (decide ((bInt rb - bInt (e9r && e8r) + bInt (e9l && e8l) + ce).emod 2 = 1)) = true := by
      rw [h1]; decide
    rw [h1', show bInt true = 1 from rfl]; omega

/-- EXACT carry range closure: `ce ∈ {-1, 0, +1}` is strictly closed under every bit transition! -/
theorem ce_range_closed (rb e9r e8r e9l e8l : Bool) (ce : Int) (hce : -1 ≤ ce ∧ ce ≤ 1) :
    -1 ≤ (ceStepInt rb e9r e8r e9l e8l ce).2 ∧ (ceStepInt rb e9r e8r e9l e8l ce).2 ≤ 1 := by
  rcases (by omega : ce = -1 ∨ ce = 0 ∨ ce = 1) with rfl | rfl | rfl <;>
    cases rb <;> cases e9r <;> cases e8r <;> cases e9l <;> cases e8l <;> decide

/-- Exact closed single-bit step on `Ce3`. -/
def ceStep3 (rb e9r e8r e9l e8l : Bool) (ce : Ce3) : Bool × Ce3 :=
  let v : Int := bInt rb - bInt (e9r && e8r) + bInt (e9l && e8l) + ce.toInt
  let ub := decide (v.emod 2 = 1)
  let nce := match v.fdiv 2 with
    | -1 => Ce3.neg1
    |  1 => Ce3.pos1
    |  _ => Ce3.zero
  (ub, nce)

theorem ceStep3_eq_ceStepInt (rb e9r e8r e9l e8l : Bool) (ce : Ce3) :
    ((ceStep3 rb e9r e8r e9l e8l ce).1, (ceStep3 rb e9r e8r e9l e8l ce).2.toInt) =
    ceStepInt rb e9r e8r e9l e8l ce.toInt := by
  cases rb <;> cases e9r <;> cases e8r <;> cases e9l <;> cases e8l <;> cases ce <;> decide

/-- Combined 6-state `(bw, ce)` single-bit transition (always stays inside `St6`!). -/
def st6Step (nl nr db rb e9l e9r e8l e8r : Bool) (st : St6) : Option (Bool × St6) :=
  match bwStep (nr && e8r) (nl && e8l) db st.1 with
  | some nbw =>
      let (ub, nce) := ceStep3 rb e9r e8r e9l e8l st.2
      some (ub, (nbw, nce))
  | none => none

/-- Exact reachability: ALL 6 states `(bw, ce) ∈ {false, true} × {-1, 0, +1}` are reachable
    from the initial state `(false, zero)` in a single valid bit transition! -/
theorem st6_all_six_reachable :
    ∀ s : St6, ∃ (nl nr db rb e9l e9r e8l e8r ub : Bool),
      st6Step nl nr db rb e9l e9r e8l e8r (false, .zero) = some (ub, s) := by
  intro s
  rcases s with ⟨bw, ce⟩
  cases bw <;> cases ce
  · exact ⟨false, false, false, false, false, true,  false, true,  true,  by decide⟩
  · exact ⟨false, false, false, false, false, false, false, false, false, by decide⟩
  · exact ⟨false, false, false, true,  true,  false, true,  true,  false, by decide⟩
  · exact ⟨true,  false, true,  false, false, true,  true,  true,  true,  by decide⟩
  · exact ⟨true,  false, true,  false, false, false, true,  false, false, by decide⟩
  · exact ⟨true,  false, true,  true,  true,  false, true,  true,  false, by decide⟩

/-- `n`-bit 3-term carry recurrence producing the exact word `U_e7` modulo `2^n`. -/
def ceWordN : Nat → Nat → Nat → Nat → Nat → Nat → Int → Nat
  | 0, _, _, _, _, _, _ => 0
  | n + 1, r, e9r, e8r, e9l, e8l, ce =>
      let (ub, nce) := ceStepInt (r.testBit 0) (e9r.testBit 0) (e8r.testBit 0) (e9l.testBit 0) (e8l.testBit 0) ce
      (if ub then 1 else 0) + 2 * ceWordN n (r / 2) (e9r / 2) (e8r / 2) (e9l / 2) (e8l / 2) nce

/-- Exact `n`-bit theorem: `ceWordN` equals `(r - (e9r & e8r) + (e9l & e8l) + ce)` modulo `2^n`! -/
theorem ceWordN_mod_eq : ∀ (n r e9r e8r e9l e8l : Nat) (ce : Int),
    (ceWordN n r e9r e8r e9l e8l ce : Int) =
    ((r : Int) - ((e9r &&& e8r : Nat) : Int) + ((e9l &&& e8l : Nat) : Int) + ce).emod (2 ^ n : Int)
  | 0, r, e9r, e8r, e9l, e8l, ce => by
      change (0 : Int) = ((r : Int) - ((e9r &&& e8r : Nat) : Int) + ((e9l &&& e8l : Nat) : Int) + ce).emod 1
      rw [int_emod_one_eq_zero]
  | n + 1, r, e9r, e8r, e9l, e8l, ce => by
      simp only [ceWordN]
      have hstep := ceStepInt_eq (r.testBit 0) (e9r.testBit 0) (e8r.testBit 0) (e9l.testBit 0) (e8l.testBit 0) ce
      let p := ceStepInt (r.testBit 0) (e9r.testBit 0) (e8r.testBit 0) (e9l.testBit 0) (e8l.testBit 0) ce
      have ih := ceWordN_mod_eq n (r / 2) (e9r / 2) (e8r / 2) (e9l / 2) (e8l / 2) p.2
      have hbit_r := testBit_zero_eq_mod r
      have hbit_ar := testBit_zero_and_eq e9r e8r
      have hbit_al := testBit_zero_and_eq e9l e8l
      have hdr := Nat.div_add_mod r 2
      have hdar := Nat.div_add_mod (e9r &&& e8r) 2
      have hdal := Nat.div_add_mod (e9l &&& e8l) 2
      have handr := nat_and_div2 e9r e8r
      have handl := nat_and_div2 e9l e8l
      have hstep' : bInt (r.testBit 0) - bInt (e9r.testBit 0 && e8r.testBit 0) +
                    bInt (e9l.testBit 0 && e8l.testBit 0) + ce = bInt p.1 + 2 * p.2 := hstep
      have hsum_eq :
          (r : Int) - ((e9r &&& e8r : Nat) : Int) + ((e9l &&& e8l : Nat) : Int) + ce =
          bInt p.1 + 2 * ((r / 2 : Int) - (((e9r / 2) &&& (e8r / 2) : Nat) : Int) +
                          (((e9l / 2) &&& (e8l / 2) : Nat) : Int) + p.2) := by
        omega
      have hpos := int_pow2_pos n
      have hpow := int_pow2_succ n
      have hb_range : (0 : Int) ≤ bInt p.1 ∧ bInt p.1 ≤ 1 := by
        cases p.1 <;> simp [bInt]
      have hcast : (((if p.1 then 1 else 0) + 2 * ceWordN n (r / 2) (e9r / 2) (e8r / 2) (e9l / 2) (e8l / 2) p.2 : Nat) : Int) =
          bInt p.1 + 2 * (ceWordN n (r / 2) (e9r / 2) (e8r / 2) (e9l / 2) (e8l / 2) p.2 : Int) := by
        cases p.1 <;> simp [bInt] <;> omega
      rw [hcast, ih, hsum_eq, hpow]
      let q : Int := (r / 2 : Int) - (((e9r / 2) &&& (e8r / 2) : Nat) : Int) +
                     (((e9l / 2) &&& (e8l / 2) : Nat) : Int) + p.2
      have hqm : 0 ≤ q.emod (2 ^ n : Int) ∧ q.emod (2 ^ n : Int) < (2 : Int) ^ n :=
        ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hpos⟩
      have hdiv : q = (2 : Int) ^ n * (q.ediv (2 ^ n : Int)) + q.emod (2 ^ n : Int) :=
        (Int.mul_ediv_add_emod q (2 ^ n : Int)).symm
      change bInt p.1 + 2 * q.emod (2 ^ n : Int) = (bInt p.1 + 2 * q).emod (2 * (2 ^ n : Int))
      have hcalc : (bInt p.1 + 2 * q) = (bInt p.1 + 2 * q.emod (2 ^ n : Int)) + (2 * (2 ^ n : Int)) * q.ediv (2 ^ n : Int) := by
        conv => lhs; rw [hdiv]
        rw [Int.mul_add, ← Int.mul_assoc, Int.add_comm ((2 * (2 ^ n : Int)) * q.ediv (2 ^ n : Int)), ← Int.add_assoc]
      have hadd_mul : ∀ a b c : Int, (a + b * c).emod b = a.emod b :=
        fun a b c => Int.add_mul_emod_self_left a b c
      rw [hcalc, hadd_mul]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

/-! ## 5. Exact 4-State Incompleteness Theorem (`ce ∈ {-1, 0}` drops valid 32-bit solutions!) -/

/-- Check whether `ce` stays strictly inside `{-1, 0}` (the buggy 4-state restriction). -/
def ce4OnlyRun : Nat → Nat → Nat → Nat → Nat → Nat → Int → Bool
  | 0, _, _, _, _, _, _ => true
  | n + 1, r, e9r, e8r, e9l, e8l, ce =>
      let (_, nce) := ceStepInt (r.testBit 0) (e9r.testBit 0) (e8r.testBit 0) (e9l.testBit 0) (e8l.testBit 0) ce
      if nce == -1 || nce == 0 then
        ce4OnlyRun n (r / 2) (e9r / 2) (e8r / 2) (e9l / 2) (e8l / 2) nce
      else false

/-- Concrete 32-bit valid witness where `dW18 == 0` AND `exists_e7` holds, YET `ce_1 = +1`!
    Reproduces Lamb's catch: any 4-state `(bw, ce)` DP restricting `ce ∈ {-1, 0}`
    drops valid solutions requiring `ce = +1`! -/
theorem four_state_ce_incomplete :
    let dE11 : BitVec 32 := H32
    let dS1_10 : BitVec 32 := 0#32
    let ds1_16 : BitVec 32 := 0#32
    let E10L : BitVec 32 := 0#32
    let E10R : BitVec 32 := 0#32
    let E9L : BitVec 32 := 1#32
    let E9R : BitVec 32 := 0#32
    let E8L : BitVec 32 := 1#32
    let E7  : BitVec 32 := 0#32
    let rhs10 : BitVec 32 := 0xffffffff#32
    dW18_expr dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L = 0#32 ∧
    (ch32 E9R (E8L ^^^ H32) E7 - ch32 E9L E8L E7 = rhs10) ∧
    (ceStepInt (rhs10.toNat.testBit 0) (E9R.toNat.testBit 0) ((E8L ^^^ H32).toNat.testBit 0)
               (E9L.toNat.testBit 0) (E8L.toNat.testBit 0) 0).2 = 1 ∧
    ce4OnlyRun 32 rhs10.toNat E9R.toNat (E8L ^^^ H32).toNat E9L.toNat E8L.toNat 0 = false := by
  decide

/-! ## 6. Exact `exists_e7` Coupling:
       - 6-State `(bw, ce)` Completeness (`0` FN)
       - 8-State `(bw, ce, b10)` Invariant `ce + b10 ∈ {0, 1}` (`0` FN & `0` FP)
       - 4-State `(bw, c10)` Exact Quotient (`c10 = -(ce + b10) ∈ {-1, 0}`, `0` FN & `0` FP)
       - Honesty Witness: unrefined 6-state `(bw, ce)` without `b10` admits FP! -/

/-- Exact single-bit transition for `exists_e7` borrow `b10 ∈ {0, 1}` given `u_b`:
    solves `((~e9r - ~e9l) * e7b) - b10 ≡ u_b (mod 2)` with `nb10 = [lhs < 0]`. -/
def b10Step (e9l e9r ub b10 : Bool) : Option Bool :=
  if e9l == e9r then
    if b10 == ub then some b10 else none
  else if b10 == ub then
    some b10
  else
    some (decide (!e9l && e9r))

theorem b10Step_iff_exists_e7b (e9l e9r ub b10 nb10 : Bool) :
    b10Step e9l e9r ub b10 = some nb10 ↔
    ∃ e7b : Bool,
      bInt (!e9r && e7b) - bInt (!e9l && e7b) - bInt b10 = bInt ub - 2 * bInt nb10 := by
  cases e9l <;> cases e9r <;> cases ub <;> cases b10 <;> cases nb10 <;> decide

/-- Exact `n`-bit `b10` existence checker against word `u`. -/
def b10RunN : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _ => true
  | n + 1, e9l, e9r, u, b10 =>
      match b10Step (e9l.testBit 0) (e9r.testBit 0) (u.testBit 0) b10 with
      | some nb10 => b10RunN n (e9l / 2) (e9r / 2) (u / 2) nb10
      | none => false

/-- Helper: complement-masked value mod 2 and div 2. -/
private theorem mask_mod_eq (n x : Nat) :
    ((2 ^ (n + 1) - 1) - (x % 2 ^ (n + 1))) % 2 = 1 - x % 2 := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  have hlt : x % 2 ^ (n + 1) < 2 ^ (n + 1) := Nat.mod_lt x (by omega)
  have hmod : (x % 2 ^ (n + 1)) % 2 = x % 2 := by
    rw [hp1, Nat.mod_mul_right_mod]
  have h1 := Nat.div_add_mod (x % 2 ^ (n + 1)) 2
  have h2 := Nat.mod_two_eq_zero_or_one x
  have h3 : 2 ^ (n + 1) - 1 - x % 2 ^ (n + 1) = (1 - x % 2) + 2 * (2 ^ n - 1 - (x % 2 ^ (n + 1)) / 2) := by omega
  rw [h3]; omega

private theorem mask_div_eq (n x : Nat) :
    ((2 ^ (n + 1) - 1) - (x % 2 ^ (n + 1))) / 2 = (2 ^ n - 1) - ((x / 2) % 2 ^ n) := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  have hm : x % 2 ^ (n + 1) = 2 * ((x / 2) % 2 ^ n) + x % 2 := by
    rw [hp1]
    have h1 := Nat.div_add_mod x (2 * 2 ^ n)
    have h2 := Nat.div_add_mod x 2
    have h3 := Nat.div_add_mod (x / 2) (2 ^ n)
    have h4 : x / (2 * 2 ^ n) = (x / 2) / 2 ^ n := by rw [Nat.div_div_eq_div_mul]
    rw [h4] at h1
    have hmul : 2 * 2 ^ n * ((x / 2) / 2 ^ n) = 2 * (2 ^ n * ((x / 2) / 2 ^ n)) := by
      rw [Nat.mul_assoc]
    omega
  have hx2 : x % 2 < 2 := Nat.mod_lt x (by omega)
  have hxhi : (x / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt _ hp
  have heq : 2 ^ (n + 1) - 1 - x % 2 ^ (n + 1) = (1 - x % 2) + 2 * (2 ^ n - 1 - (x / 2) % 2 ^ n) := by omega
  rw [heq]; omega

/-- Exact `n`-bit soundness & completeness for `b10RunN` vs `∃ e7 < 2^n`. -/
theorem b10RunN_iff : ∀ (n e9l e9r u : Nat) (b10 : Bool),
    b10RunN n e9l e9r u b10 = true ↔
    ∃ e7 : Nat, e7 < 2 ^ n ∧
      ((((((2 ^ n - 1) - (e9r % 2 ^ n)) &&& e7) : Nat) : Int) -
       (((((2 ^ n - 1) - (e9l % 2 ^ n)) &&& e7) : Nat) : Int) -
       bInt b10).emod (2 ^ n : Int) = (u : Int).emod (2 ^ n : Int)
  | 0, _, _, _, _ => by
      change true = true ↔ ∃ e7, e7 < 1 ∧ _
      refine ⟨fun _ => ⟨0, by omega, ?_⟩, fun _ => rfl⟩
      rw [show (2 : Int) ^ 0 = 1 from rfl, int_emod_one_eq_zero, int_emod_one_eq_zero]
  | n + 1, e9l, e9r, u, b10 => by
      simp only [b10RunN]
      have hpowN := int_pow2_succ n
      have hpowNat : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      have ht_not : ∀ (x : Nat) (e7b : Bool),
          (((2 ^ (n + 1) - 1) - (x % 2 ^ (n + 1))) % 2) * (if e7b then 1 else 0) =
          (bInt (!(x.testBit 0) && e7b)).toNat := by
        intro x e7b
        rw [mask_mod_eq n x, testBit_zero_eq_decide x]
        cases e7b <;> cases Nat.mod_two_eq_zero_or_one x with
        | inl h => simp [h, bInt]
        | inr h => simp [h, bInt]
      constructor
      · intro h
        split at h
        · rename_i nb10 hstep
          obtain ⟨e7b, he7b⟩ := (b10Step_iff_exists_e7b _ _ _ _ _).mp hstep
          obtain ⟨e7_hi, he7_lt, hih⟩ := (b10RunN_iff n (e9l / 2) (e9r / 2) (u / 2) nb10).mp h
          let e7 := (if e7b then 1 else 0) + 2 * e7_hi
          refine ⟨e7, ?_, ?_⟩
          · cases e7b <;> simp [e7] <;> omega
          · have he7d : e7 / 2 = e7_hi := by cases e7b <;> simp [e7] <;> omega
            have he7m : e7 % 2 = if e7b then 1 else 0 := by cases e7b <;> simp [e7] <;> omega
            have hmr_d := nat_and_div2 ((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) e7
            have hml_d := nat_and_div2 ((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) e7
            rw [mask_div_eq n e9r, he7d] at hmr_d
            rw [mask_div_eq n e9l, he7d] at hml_d
            have htr : (((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7) % 2 =
                (bInt (!(e9r.testBit 0) && e7b)).toNat := by
              rw [nat_and_mod2, he7m]; exact ht_not e9r e7b
            have htl : (((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7) % 2 =
                (bInt (!(e9l.testBit 0) && e7b)).toNat := by
              rw [nat_and_mod2, he7m]; exact ht_not e9l e7b
            have hdr := Nat.div_add_mod (((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7) 2
            have hdl := Nat.div_add_mod (((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7) 2
            have hdu := Nat.div_add_mod u 2
            have hu0 := testBit_zero_eq_mod u
            have hnn1 : (bInt (!(e9r.testBit 0) && e7b)).toNat = bInt (!(e9r.testBit 0) && e7b) := by
              cases (!(e9r.testBit 0) && e7b) <;> rfl
            have hnn2 : (bInt (!(e9l.testBit 0) && e7b)).toNat = bInt (!(e9l.testBit 0) && e7b) := by
              cases (!(e9l.testBit 0) && e7b) <;> rfl
            have heq :
                ((((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
                ((((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
                bInt b10 - (u : Int) =
                2 * (((((2 ^ n - 1) - ((e9r / 2) % 2 ^ n)) &&& e7_hi : Nat) : Int) -
                     ((((2 ^ n - 1) - ((e9l / 2) % 2 ^ n)) &&& e7_hi : Nat) : Int) -
                     bInt nb10 - (u / 2 : Int)) := by
              omega
            have hdvd : (2 : Int) ^ n ∣
                (((((2 ^ n - 1) - ((e9r / 2) % 2 ^ n)) &&& e7_hi : Nat) : Int) -
                 ((((2 ^ n - 1) - ((e9l / 2) % 2 ^ n)) &&& e7_hi : Nat) : Int) -
                 bInt nb10 - (u / 2 : Int)) :=
              Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hih)
            have hdvd2 : (2 : Int) ^ (n + 1) ∣
                ((((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
                ((((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
                bInt b10 - (u : Int) := by
              rw [hpowN, heq]
              exact Int.mul_dvd_mul_left 2 hdvd
            exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd2)
        · contradiction
      · intro ⟨e7, he7_lt, he7_eq⟩
        let e7b : Bool := e7.testBit 0
        have he7m : e7 % 2 = if e7b then 1 else 0 := by
          have := testBit_zero_eq_decide e7
          cases Nat.mod_two_eq_zero_or_one e7 with
          | inl h => simp [e7b, this, h]
          | inr h => simp [e7b, this, h]
        have hmr_d := nat_and_div2 ((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) e7
        have hml_d := nat_and_div2 ((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) e7
        rw [mask_div_eq n e9r] at hmr_d
        rw [mask_div_eq n e9l] at hml_d
        have htr : (((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7) % 2 =
            (bInt (!(e9r.testBit 0) && e7b)).toNat := by
          rw [nat_and_mod2, he7m]; exact ht_not e9r e7b
        have htl : (((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7) % 2 =
            (bInt (!(e9l.testBit 0) && e7b)).toNat := by
          rw [nat_and_mod2, he7m]; exact ht_not e9l e7b
        have hnn1 : ((bInt (!(e9r.testBit 0) && e7b)).toNat : Int) = bInt (!(e9r.testBit 0) && e7b) := by
          cases (!(e9r.testBit 0) && e7b) <;> rfl
        have hnn2 : ((bInt (!(e9l.testBit 0) && e7b)).toNat : Int) = bInt (!(e9l.testBit 0) && e7b) := by
          cases (!(e9l.testBit 0) && e7b) <;> rfl
        let nb10 : Bool := decide (bInt (!(e9r.testBit 0) && e7b) - bInt (!(e9l.testBit 0) && e7b) - bInt b10 < 0)
        have hdvd2 : (2 : Int) ^ (n + 1) ∣
            ((((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
            ((((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
            bInt b10 - (u : Int) :=
          Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he7_eq)
        have hmod2 :
            (((((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
             ((((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
             bInt b10 - (u : Int)).emod 2 = 0 := by
          have : (2 : Int) ∣ (2 : Int) ^ (n + 1) := by rw [hpowN]; exact Int.dvd_mul_right 2 _
          exact Int.emod_eq_zero_of_dvd (Int.dvd_trans this hdvd2)
        have hdr := Nat.div_add_mod (((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7) 2
        have hdl := Nat.div_add_mod (((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7) 2
        have hdu := Nat.div_add_mod u 2
        have hu0 := testBit_zero_eq_mod u
        have hbit : bInt (!(e9r.testBit 0) && e7b) - bInt (!(e9l.testBit 0) && e7b) - bInt b10 =
            bInt (u.testBit 0) - 2 * bInt nb10 := by
          have hpar : (bInt (!(e9r.testBit 0) && e7b) - bInt (!(e9l.testBit 0) && e7b) - bInt b10 - bInt (u.testBit 0)).emod 2 = 0 := by
            have hlin :
                ((((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
                ((((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
                bInt b10 - (u : Int) =
                (bInt (!(e9r.testBit 0) && e7b) - bInt (!(e9l.testBit 0) && e7b) - bInt b10 - bInt (u.testBit 0)) +
                2 * ((((((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7) / 2 : Nat) : Int) -
                     (((((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7) / 2 : Nat) : Int) - (u / 2 : Int)) := by
              omega
            rw [hlin, int_add_2mul_emod2] at hmod2
            exact hmod2
          cases h1 : (!(e9r.testBit 0) && e7b) <;> cases h2 : (!(e9l.testBit 0) && e7b) <;>
            cases b10 <;> cases htu : u.testBit 0 <;>
            (simp only [bInt, nb10, h1, h2, htu, Bool.false_eq_true, ↓reduceIte] at hpar ⊢;
             first | decide | omega | (exfalso; revert hpar; decide))
        have hstep : b10Step (e9l.testBit 0) (e9r.testBit 0) (u.testBit 0) b10 = some nb10 :=
          (b10Step_iff_exists_e7b _ _ _ _ _).mpr ⟨e7b, hbit⟩
        rw [hstep]
        have heq :
            ((((2 ^ (n + 1) - 1) - (e9r % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
            ((((2 ^ (n + 1) - 1) - (e9l % 2 ^ (n + 1))) &&& e7 : Nat) : Int) -
            bInt b10 - (u : Int) =
            2 * (((((2 ^ n - 1) - ((e9r / 2) % 2 ^ n)) &&& (e7 / 2) : Nat) : Int) -
                 ((((2 ^ n - 1) - ((e9l / 2) % 2 ^ n)) &&& (e7 / 2) : Nat) : Int) -
                 bInt nb10 - (u / 2 : Int)) := by
          omega
        have hdvd : (2 : Int) ^ n ∣
            (((((2 ^ n - 1) - ((e9r / 2) % 2 ^ n)) &&& (e7 / 2) : Nat) : Int) -
             ((((2 ^ n - 1) - ((e9l / 2) % 2 ^ n)) &&& (e7 / 2) : Nat) : Int) -
             bInt nb10 - (u / 2 : Int)) := by
          rw [hpowN, heq] at hdvd2
          exact (Int.mul_dvd_mul_iff_left (by omega : (2 : Int) ≠ 0)).mp hdvd2
        exact (b10RunN_iff n (e9l / 2) (e9r / 2) (u / 2) nb10).mpr
          ⟨e7 / 2, by omega, Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)⟩

private theorem bv32_sub_int_emod (a b : Nat) (_ha : a < 4294967296) (hb : b < 4294967296) :
    (((4294967296 - b + a) % 4294967296 : Nat) : Int) = ((a : Int) - (b : Int)).emod 4294967296 := by
  have h1 : (a : Int) - (b : Int) = ((4294967296 - b + a : Nat) : Int) - 4294967296 := by omega
  rw [h1]
  change _ = (((4294967296 - b + a : Nat) : Int) - 4294967296) % 4294967296
  rw [Int.sub_emod_right]
  exact Int.natCast_emod _ _

/-- Exact 32-bit `b10RunN` iff `exists_e7`! -/
theorem b10Run32_iff_exists_e7 (rhs10 E9L E9R E8L : BitVec 32) :
    b10RunN 32 E9L.toNat E9R.toNat (U_e7 rhs10 E9L E9R E8L).toNat false = true ↔
    exists_e7 rhs10 E9L E9R E8L := by
  rw [exists_e7_iff_U_e7, b10RunN_iff]
  have hpow : (2 : Int) ^ 32 = (4294967296 : Int) := by decide
  have hnot : ∀ x : BitVec 32, (~~~x).toNat = (2 ^ 32 - 1) - (x.toNat % 2 ^ 32) := by
    intro x
    rw [BitVec.toNat_not, Nat.mod_eq_of_lt x.isLt]
  have hu : (U_e7 rhs10 E9L E9R E8L).toNat < 4294967296 := (U_e7 rhs10 E9L E9R E8L).isLt
  have hu_mod : ((U_e7 rhs10 E9L E9R E8L).toNat : Int).emod 4294967296 = ((U_e7 rhs10 E9L E9R E8L).toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  constructor
  · intro ⟨e7, he7_lt, heq⟩
    refine ⟨BitVec.ofNat 32 e7, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have he7n : (BitVec.ofNat 32 e7).toNat = e7 := by simp [Nat.mod_eq_of_lt he7_lt]
    rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_and, he7n, hnot E9R, hnot E9L]
    simp only [bInt, Bool.false_eq_true, ↓reduceIte, Int.sub_zero] at heq
    rw [hpow, hu_mod] at heq
    have hr_lt : (((2 ^ 32 - 1) - (E9R.toNat % 2 ^ 32)) &&& e7) < 4294967296 :=
      Nat.lt_of_le_of_lt Nat.and_le_right he7_lt
    have hl_lt : (((2 ^ 32 - 1) - (E9L.toNat % 2 ^ 32)) &&& e7) < 4294967296 :=
      Nat.lt_of_le_of_lt Nat.and_le_right he7_lt
    have hs := bv32_sub_int_emod _ _ hr_lt hl_lt
    omega
  · intro ⟨e7, heq⟩
    refine ⟨e7.toNat, e7.isLt, ?_⟩
    simp only [bInt, Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
    rw [← hnot E9R, ← hnot E9L, hpow, hu_mod]
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_and] at ht
    have hr_lt : (~~~E9R).toNat &&& e7.toNat < 4294967296 :=
      Nat.lt_of_le_of_lt Nat.and_le_right e7.isLt
    have hl_lt : (~~~E9L).toNat &&& e7.toNat < 4294967296 :=
      Nat.lt_of_le_of_lt Nat.and_le_right e7.isLt
    have hs := bv32_sub_int_emod _ _ hr_lt hl_lt
    omega

/-- Exact combined `(ce, b10)` step for 8-state `(bw, ce, b10)` refinement. -/
def cebStep (rb e9l e9r e8l e8r : Bool) (ce : Ce3) (b10 : Bool) : Option (Ce3 × Bool) :=
  let (ub, nce) := ceStep3 rb e9r e8r e9l e8l ce
  match b10Step e9l e9r ub b10 with
  | some nb10 => some (nce, nb10)
  | none => none

/-- Exact invariant: `ce + b10 ∈ {0, 1}` is strictly preserved by every valid transition!
    Thus out of `3 × 2 = 6` pairs `(ce, b10)`, ONLY `4` pairs are reachable:
    `(-1, true), (0, false), (0, true), (+1, false)` — yielding EXACTLY `8` states `(bw, ce, b10)`! -/
theorem ce_b10_invariant_closed (rb e9l e9r e8l e8r : Bool) (ce nce : Ce3) (b10 nb10 : Bool)
    (hinv : ce.toInt + bInt b10 = 0 ∨ ce.toInt + bInt b10 = 1)
    (hstep : cebStep rb e9l e9r e8l e8r ce b10 = some (nce, nb10)) :
    nce.toInt + bInt nb10 = 0 ∨ nce.toInt + bInt nb10 = 1 := by
  cases ce <;> cases b10
  · exfalso; simp [Ce3.toInt, bInt] at hinv
  · revert hstep; cases rb <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> cases nce <;> cases nb10 <;> decide
  · revert hstep; cases rb <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> cases nce <;> cases nb10 <;> decide
  · revert hstep; cases rb <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> cases nce <;> cases nb10 <;> decide
  · revert hstep; cases rb <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> cases nce <;> cases nb10 <;> decide
  · exfalso; simp [Ce3.toInt, bInt] at hinv

/-- Exact quotient map `(ce, b10) ↦ c10 := -(ce + b10) ∈ {-1, 0}`. -/
def c10Step (rb e9l e9r e8l e8r : Bool) (c10 : Int) : Option Int :=
  let s0 : Int := bInt (if e9r then e8r else false) - bInt (if e9l then e8l else false) - bInt rb + c10
  let s1 : Int := bInt (if e9r then e8r else true)  - bInt (if e9l then e8l else true)  - bInt rb + c10
  if (s0.emod 2 = 0) && (s0.fdiv 2 = -1 || s0.fdiv 2 = 0) then some (s0.fdiv 2)
  else if (s1.emod 2 = 0) && (s1.fdiv 2 = -1 || s1.fdiv 2 = 0) then some (s1.fdiv 2)
  else none

/-- Exact bisimulation theorem: on all valid `(ce, b10)` pairs (`ce + b10 ∈ {0, 1}`),
    `cebStep` and `c10Step` (with quotient `c10 = -(ce + b10) ∈ {-1, 0}`) agree identically! -/
theorem cebStep_bisim_c10Step (rb e9l e9r e8l e8r : Bool) (ce : Ce3) (b10 : Bool)
    (hinv : ce.toInt + bInt b10 = 0 ∨ ce.toInt + bInt b10 = 1) :
    (cebStep rb e9l e9r e8l e8r ce b10).map (fun p => -(p.1.toInt + bInt p.2)) =
    c10Step rb e9l e9r e8l e8r (-(ce.toInt + bInt b10)) := by
  cases ce <;> cases b10
  · exfalso; simp [Ce3.toInt, bInt] at hinv
  · cases rb <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> decide
  · cases rb <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> decide
  · cases rb <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> decide
  · cases rb <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> decide
  · exfalso; simp [Ce3.toInt, bInt] at hinv

/-- `n`-bit runners for 6-state `(bw, ce)`, 8-state `(bw, ce, b10)`, and 4-state `(bw, c10)` quotient. -/
def cebRunW : Nat → Nat → Nat → Nat → Nat → Nat → Ce3 → Bool → Bool
  | 0, _, _, _, _, _, _, _ => true
  | n + 1, r, e9l, e9r, e8l, e8r, ce, b10 =>
      match cebStep (r.testBit 0) (e9l.testBit 0) (e9r.testBit 0) (e8l.testBit 0) (e8r.testBit 0) ce b10 with
      | some (nce, nb10) => cebRunW n (r / 2) (e9l / 2) (e9r / 2) (e8l / 2) (e8r / 2) nce nb10
      | none => false

theorem cebRunW_iff_b10_ceWordN : ∀ (n r e9l e9r e8l e8r : Nat) (ce : Ce3) (b10 : Bool),
    cebRunW n r e9l e9r e8l e8r ce b10 =
    b10RunN n e9l e9r (ceWordN n r e9r e8r e9l e8l ce.toInt) b10
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, r, e9l, e9r, e8l, e8r, ce, b10 => by
      simp only [cebRunW, cebStep, ceWordN, b10RunN]
      have hce_eq := ceStep3_eq_ceStepInt (r.testBit 0) (e9r.testBit 0) (e8r.testBit 0)
                                          (e9l.testBit 0) (e8l.testBit 0) ce
      let p3 := ceStep3 (r.testBit 0) (e9r.testBit 0) (e8r.testBit 0) (e9l.testBit 0) (e8l.testBit 0) ce
      let pI := ceStepInt (r.testBit 0) (e9r.testBit 0) (e8r.testBit 0) (e9l.testBit 0) (e8l.testBit 0) ce.toInt
      have h1 : p3.1 = pI.1 := congrArg Prod.fst hce_eq
      have h2 : p3.2.toInt = pI.2 := congrArg Prod.snd hce_eq
      let w_hi := ceWordN n (r / 2) (e9r / 2) (e8r / 2) (e9l / 2) (e8l / 2) pI.2
      have htb : ((if pI.1 then 1 else 0) + 2 * w_hi).testBit 0 = p3.1 := by
        rw [h1, testBit_zero_eq_decide]
        cases pI.1 <;> simp <;> omega
      have hdv : ((if pI.1 then 1 else 0) + 2 * w_hi) / 2 = w_hi := by
        cases pI.1 <;> simp <;> omega
      rw [htb, hdv]
      cases hb : b10Step (e9l.testBit 0) (e9r.testBit 0) p3.1 b10 with
      | none => rfl
      | some nb10 =>
          show cebRunW n (r / 2) (e9l / 2) (e9r / 2) (e8l / 2) (e8r / 2) p3.2 nb10 =
               b10RunN n (e9l / 2) (e9r / 2) (ceWordN n (r / 2) (e9r / 2) (e8r / 2) (e9l / 2) (e8l / 2) pI.2) nb10
          rw [← h2]
          exact cebRunW_iff_b10_ceWordN n (r / 2) (e9l / 2) (e9r / 2) (e8l / 2) (e8r / 2) p3.2 nb10

def st6RunW : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → St6 → Bool
  | 0, _, _, _, _, _, _, _, _, _ => true
  | n + 1, nl, nr, d, r, e9l, e9r, e8l, e8r, st =>
      match st6Step (nl.testBit 0) (nr.testBit 0) (d.testBit 0) (r.testBit 0)
                    (e9l.testBit 0) (e9r.testBit 0) (e8l.testBit 0) (e8r.testBit 0) st with
      | some (_, nst) => st6RunW n (nl / 2) (nr / 2) (d / 2) (r / 2) (e9l / 2) (e9r / 2) (e8l / 2) (e8r / 2) nst
      | none => false

def st8RunW : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Bool × Ce3 × Bool) → Bool
  | 0, _, _, _, _, _, _, _, _, _ => true
  | n + 1, nl, nr, d, r, e9l, e9r, e8l, e8r, (bw, ce, b10) =>
      match bwStep (nr.testBit 0 && e8r.testBit 0) (nl.testBit 0 && e8l.testBit 0) (d.testBit 0) bw,
            cebStep (r.testBit 0) (e9l.testBit 0) (e9r.testBit 0) (e8l.testBit 0) (e8r.testBit 0) ce b10 with
      | some nbw, some (nce, nb10) =>
          st8RunW n (nl / 2) (nr / 2) (d / 2) (r / 2) (e9l / 2) (e9r / 2) (e8l / 2) (e8r / 2) (nbw, nce, nb10)
      | _, _ => false

def st4C10RunW : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Bool × Int) → Bool
  | 0, _, _, _, _, _, _, _, _, _ => true
  | n + 1, nl, nr, d, r, e9l, e9r, e8l, e8r, (bw, c10) =>
      match bwStep (nr.testBit 0 && e8r.testBit 0) (nl.testBit 0 && e8l.testBit 0) (d.testBit 0) bw,
            c10Step (r.testBit 0) (e9l.testBit 0) (e9r.testBit 0) (e8l.testBit 0) (e8r.testBit 0) c10 with
      | some nbw, some nc10 =>
          st4C10RunW n (nl / 2) (nr / 2) (d / 2) (r / 2) (e9l / 2) (e9r / 2) (e8l / 2) (e8r / 2) (nbw, nc10)
      | _, _ => false

theorem st8RunW_eq_bw_and_ceb : ∀ (n nl nr d r e9l e9r e8l e8r : Nat) (bw : Bool) (ce : Ce3) (b10 : Bool),
    st8RunW n nl nr d r e9l e9r e8l e8r (bw, ce, b10) =
    (bwRunN n (nr &&& e8r) (nl &&& e8l) d bw && cebRunW n r e9l e9r e8l e8r ce b10)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, nl, nr, d, r, e9l, e9r, e8l, e8r, bw, ce, b10 => by
      simp only [st8RunW, bwRunN, cebRunW]
      rw [testBit_zero_and_bool nr e8r, testBit_zero_and_bool nl e8l, nat_and_div2 nr e8r, nat_and_div2 nl e8l]
      cases hbw : bwStep (nr.testBit 0 && e8r.testBit 0) (nl.testBit 0 && e8l.testBit 0) (d.testBit 0) bw with
      | none => simp
      | some nbw =>
          cases hcb : cebStep (r.testBit 0) (e9l.testBit 0) (e9r.testBit 0) (e8l.testBit 0) (e8r.testBit 0) ce b10 with
          | none => simp
          | some p =>
              rcases p with ⟨nce, nb10⟩
              simp only
              exact st8RunW_eq_bw_and_ceb n (nl / 2) (nr / 2) (d / 2) (r / 2) (e9l / 2) (e9r / 2)
                                          (e8l / 2) (e8r / 2) nbw nce nb10

theorem st8RunW_imp_st6RunW : ∀ (n nl nr d r e9l e9r e8l e8r : Nat) (bw : Bool) (ce : Ce3) (b10 : Bool),
    st8RunW n nl nr d r e9l e9r e8l e8r (bw, ce, b10) = true →
    st6RunW n nl nr d r e9l e9r e8l e8r (bw, ce) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, nl, nr, d, r, e9l, e9r, e8l, e8r, bw, ce, b10, h => by
      simp only [st8RunW] at h
      simp only [st6RunW, st6Step]
      cases hbw : bwStep (nr.testBit 0 && e8r.testBit 0) (nl.testBit 0 && e8l.testBit 0) (d.testBit 0) bw with
      | none => rw [hbw] at h; contradiction
      | some nbw =>
          rw [hbw] at h
          cases hcb : cebStep (r.testBit 0) (e9l.testBit 0) (e9r.testBit 0)
                              (e8l.testBit 0) (e8r.testBit 0) ce b10 with
          | none => rw [hcb] at h; contradiction
          | some p =>
              rcases p with ⟨nce, nb10⟩
              rw [hcb] at h
              dsimp only at h
              unfold cebStep at hcb
              let p3 := ceStep3 (r.testBit 0) (e9r.testBit 0) (e8r.testBit 0) (e9l.testBit 0) (e8l.testBit 0) ce
              cases hb10 : b10Step (e9l.testBit 0) (e9r.testBit 0) p3.1 b10 with
              | none =>
                  change (match b10Step (e9l.testBit 0) (e9r.testBit 0) p3.1 b10 with
                          | some nb10 => some (p3.2, nb10)
                          | none => none) = some (nce, nb10) at hcb
                  rw [hb10] at hcb
                  contradiction
              | some nb10' =>
                  change (match b10Step (e9l.testBit 0) (e9r.testBit 0) p3.1 b10 with
                          | some nb10 => some (p3.2, nb10)
                          | none => none) = some (nce, nb10) at hcb
                  rw [hb10] at hcb
                  injection hcb with hpair
                  have hnce : p3.2 = nce := congrArg Prod.fst hpair
                  have hnb : nb10' = nb10 := congrArg Prod.snd hpair
                  dsimp only
                  rw [show (ceStep3 (r.testBit 0) (e9r.testBit 0) (e8r.testBit 0) (e9l.testBit 0) (e8l.testBit 0) ce).2 = nce from hnce]
                  rw [← hnb] at h
                  exact st8RunW_imp_st6RunW n (nl / 2) (nr / 2) (d / 2) (r / 2) (e9l / 2) (e9r / 2)
                                            (e8l / 2) (e8r / 2) nbw nce nb10' h

theorem st8RunW_iff_st4C10RunW : ∀ (n nl nr d r e9l e9r e8l e8r : Nat) (bw : Bool) (ce : Ce3) (b10 : Bool),
    (ce.toInt + bInt b10 = 0 ∨ ce.toInt + bInt b10 = 1) →
    st8RunW n nl nr d r e9l e9r e8l e8r (bw, ce, b10) =
    st4C10RunW n nl nr d r e9l e9r e8l e8r (bw, -(ce.toInt + bInt b10))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, nl, nr, d, r, e9l, e9r, e8l, e8r, bw, ce, b10, hinv => by
      simp only [st8RunW, st4C10RunW]
      cases hbw : bwStep (nr.testBit 0 && e8r.testBit 0) (nl.testBit 0 && e8l.testBit 0) (d.testBit 0) bw with
      | none => rfl
      | some nbw =>
          have hbis := cebStep_bisim_c10Step (r.testBit 0) (e9l.testBit 0) (e9r.testBit 0)
                                              (e8l.testBit 0) (e8r.testBit 0) ce b10 hinv
          cases hce : cebStep (r.testBit 0) (e9l.testBit 0) (e9r.testBit 0)
                              (e8l.testBit 0) (e8r.testBit 0) ce b10 with
          | none =>
              rw [hce] at hbis; dsimp only [Option.map] at hbis
              rw [← hbis]
          | some p =>
              rcases p with ⟨nce, nb10⟩
              rw [hce] at hbis; dsimp only [Option.map] at hbis
              rw [← hbis]
              have hinv' := ce_b10_invariant_closed (r.testBit 0) (e9l.testBit 0) (e9r.testBit 0)
                                                    (e8l.testBit 0) (e8r.testBit 0) ce nce b10 nb10 hinv hce
              exact st8RunW_iff_st4C10RunW n (nl / 2) (nr / 2) (d / 2) (r / 2) (e9l / 2) (e9r / 2)
                                           (e8l / 2) (e8r / 2) nbw nce nb10 hinv'

/-- Helper: `2^32` addition/subtraction exact `Int.emod` bridge. -/
private theorem bv32_add_sub_emod (r a b : BitVec 32) :
    ((r - a + b).toNat : Int) = ((r.toNat : Int) - (a.toNat : Int) + (b.toNat : Int)).emod 4294967296 := by
  have hr : r.toNat < 4294967296 := r.isLt
  have ha : a.toNat < 4294967296 := a.isLt
  have hb : b.toNat < 4294967296 := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  have h1 : (r.toNat : Int) - (a.toNat : Int) + (b.toNat : Int) =
      (((4294967296 - a.toNat + r.toNat) % 4294967296 + b.toNat : Nat) : Int) +
      4294967296 * (((4294967296 - a.toNat + r.toNat) / 4294967296 : Nat) : Int) - 4294967296 := by
    have := Nat.div_add_mod (4294967296 - a.toNat + r.toNat) 4294967296
    omega
  rw [h1]
  change _ = ((((4294967296 - a.toNat + r.toNat) % 4294967296 + b.toNat : Nat) : Int) +
              4294967296 * (((4294967296 - a.toNat + r.toNat) / 4294967296 : Nat) : Int) - 4294967296) % 4294967296
  rw [Int.sub_emod_right, Int.add_mul_emod_self_left]
  exact Int.natCast_emod _ _

/-- **Main Theorem A (EXACT 8-state `(bw, ce, b10)` 0-FN / 0-FP Soundness & Completeness):**
    For any `E8L` and target `T` (in particular `T = 0#32` for `mod_naf == 0`),
    the 8-state `(bw, ce, b10)` DP (whose reachable states satisfy `ce ∈ {-1, 0, +1}`,
    `b10 ∈ {0, 1}`, and `ce + b10 ∈ {0, 1}`) accepts `E8L` IF AND ONLY IF
    `dW18 == T` AND `∃ e7, ch32 E9R (E8L ^ H32) e7 - ch32 E9L E8L e7 = rhs10`! -/
theorem main_8state_sound_and_complete
    (dE11 dS1_10 ds1_16 E10L E10R E9L E9R rhs10 E8L T : BitVec 32) :
    st8RunW 32
      (~~~E10L).toNat (~~~E10R).toNat
      (R_base dE11 dS1_10 ds1_16 E10L E10R E9L E9R - T).toNat
      rhs10.toNat E9L.toNat E9R.toNat E8L.toNat (E8L ^^^ H32).toNat
      (false, .zero, false) = true ↔
    (dW18_expr dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L = T ∧
     exists_e7 rhs10 E9L E9R E8L) := by
  rw [st8RunW_eq_bw_and_ceb, Bool.and_eq_true, cebRunW_iff_b10_ceWordN]
  have hceW :
      ceWordN 32 rhs10.toNat E9R.toNat (E8L ^^^ H32).toNat E9L.toNat E8L.toNat (Ce3.zero.toInt) =
      (U_e7 rhs10 E9L E9R E8L).toNat := by
    have h := ceWordN_mod_eq 32 rhs10.toNat E9R.toNat (E8L ^^^ H32).toNat E9L.toNat E8L.toNat 0
    simp only [Ce3.toInt, Int.add_zero] at h ⊢
    have hpow : (2 : Int) ^ 32 = (4294967296 : Int) := by decide
    rw [hpow] at h
    have hU := bv32_add_sub_emod rhs10 (E9R &&& (E8L ^^^ H32)) (E9L &&& E8L)
    change ((U_e7 rhs10 E9L E9R E8L).toNat : Int) = _ at hU
    rw [BitVec.toNat_and, BitVec.toNat_and] at hU
    omega
  rw [hceW]
  have hbw_andL : (~~~E10L).toNat &&& E8L.toNat = (~~~E10L &&& E8L).toNat := (BitVec.toNat_and _ _).symm
  have hbw_andR : (~~~E10R).toNat &&& (E8L ^^^ H32).toNat = (~~~E10R &&& (E8L ^^^ H32)).toNat := (BitVec.toNat_and _ _).symm
  rw [hbw_andL, hbw_andR, dw18_target_bw_iff, b10Run32_iff_exists_e7]

/-- **Main Theorem B (6-State `(bw, ce)` Completeness, `0` FN):**
    Every valid solution `(dW18 == T ∧ exists_e7)` is accepted by the 6-state `(bw, ce)` DP! -/
theorem main_6state_complete_zero_fn
    (dE11 dS1_10 ds1_16 E10L E10R E9L E9R rhs10 E8L T : BitVec 32)
    (h : dW18_expr dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L = T ∧
         exists_e7 rhs10 E9L E9R E8L) :
    st6RunW 32
      (~~~E10L).toNat (~~~E10R).toNat
      (R_base dE11 dS1_10 ds1_16 E10L E10R E9L E9R - T).toNat
      rhs10.toNat E9L.toNat E9R.toNat E8L.toNat (E8L ^^^ H32).toNat
      (false, .zero) = true :=
  st8RunW_imp_st6RunW _ _ _ _ _ _ _ _ _ _ _ _
    ((main_8state_sound_and_complete dE11 dS1_10 ds1_16 E10L E10R E9L E9R rhs10 E8L T).mpr h)

/-- **Main Theorem D (4-State `(bw, c10)` Exact Quotient Soundness & Completeness, `0` FN / `0` FP):**
    Quotienting the 8-state `(bw, ce, b10)` automaton via `c10 = -(ce + b10) ∈ {-1, 0}` gives
    a 4-state DP identically equivalent to `dW18 == T ∧ exists_e7`! -/
theorem main_4state_c10_sound_and_complete
    (dE11 dS1_10 ds1_16 E10L E10R E9L E9R rhs10 E8L T : BitVec 32) :
    st4C10RunW 32
      (~~~E10L).toNat (~~~E10R).toNat
      (R_base dE11 dS1_10 ds1_16 E10L E10R E9L E9R - T).toNat
      rhs10.toNat E9L.toNat E9R.toNat E8L.toNat (E8L ^^^ H32).toNat
      (false, 0) = true ↔
    (dW18_expr dE11 dS1_10 ds1_16 E10L E10R E9L E9R E8L = T ∧
     exists_e7 rhs10 E9L E9R E8L) := by
  have heq := st8RunW_iff_st4C10RunW 32
    (~~~E10L).toNat (~~~E10R).toNat
    (R_base dE11 dS1_10 ds1_16 E10L E10R E9L E9R - T).toNat
    rhs10.toNat E9L.toNat E9R.toNat E8L.toNat (E8L ^^^ H32).toNat
    false .zero false (Or.inl rfl)
  simp only [Ce3.toInt, bInt, Bool.false_eq_true, ↓reduceIte, Int.add_zero, Int.neg_zero] at heq
  rw [← heq]
  exact main_8state_sound_and_complete dE11 dS1_10 ds1_16 E10L E10R E9L E9R rhs10 E8L T

/-- **Honesty Theorem C (Why `b10` or quotient `c10` is needed for `0` FP):**
    For `E9L = E9R = 0`, `E8L = 0`, `rhs10 = 1`:
    unrefined 6-state `(bw, ce)` (ignoring `b10`) accepts the tuple (`ce` stays `0 ∈ {-1, 0, +1}`),
    yet `¬ exists_e7 1#32 0#32 0#32 0#32`! -/
theorem six_state_without_b10_has_fp :
    st6RunW 32
      (~~~0#32).toNat (~~~0#32).toNat
      (R_base H32 0#32 0#32 0#32 0#32 0#32 0#32).toNat
      (1#32).toNat (0#32).toNat (0#32).toNat (0#32).toNat (0#32 ^^^ H32).toNat
      (false, .zero) = true ∧
    ¬ exists_e7 1#32 0#32 0#32 0#32 := by
  constructor
  · decide
  · intro ⟨e7, he7⟩
    unfold ch32 at he7
    have h : ((0#32 &&& (0#32 ^^^ H32)) ^^^ (~~~0#32 &&& e7)) - ((0#32 &&& 0#32) ^^^ (~~~0#32 &&& e7)) = 0#32 := by
      simp [BitVec.sub_self]
    rw [h] at he7
    exact (by decide : (0#32 : BitVec 32) ≠ 1#32) he7

/-! ## 7. Failure of the Global Additive Split `F(upper) + G(lower) == 0` -/

/-- Exact `mod 2^2` slice of the `dW18` interaction term `-((~E10R & E8) - (~E10L & E8))`
    at `E10L = 0`, splitting `upper = E10R ∈ BitVec 2` and `lower = E8 ∈ BitVec 2`. -/
def dw18_slice_mod4 (e10r e8 : BitVec 2) : BitVec 2 :=
  0#2 - (((~~~e10r) &&& e8) - ((~~~0#2) &&& e8))

/-- Explicit non-zero mixed partial at `mod 2^2`: `f(1,1) - f(1,0) - f(0,1) + f(0,0) = 1#2 ≠ 0#2`! -/
theorem mixed_partial_mod4_eq_one :
    dw18_slice_mod4 1#2 1#2 - dw18_slice_mod4 1#2 0#2 -
      dw18_slice_mod4 0#2 1#2 + dw18_slice_mod4 0#2 0#2 = 1#2 := by
  decide

/-- No additive split `F(upper) + G(lower) = dw18_slice_mod4 upper lower` exists mod `2^2`. -/
theorem global_additive_split_fails_mod4 :
    ¬ ∃ F G : BitVec 2 → BitVec 2, ∀ u l : BitVec 2, dw18_slice_mod4 u l = F u + G l := by
  intro ⟨F, G, hFG⟩
  have h00 : dw18_slice_mod4 0#2 0#2 = F 0#2 + G 0#2 := hFG 0#2 0#2
  have h01 : dw18_slice_mod4 0#2 1#2 = F 0#2 + G 1#2 := hFG 0#2 1#2
  have h10 : dw18_slice_mod4 1#2 0#2 = F 1#2 + G 0#2 := hFG 1#2 0#2
  have h11 : dw18_slice_mod4 1#2 1#2 = F 1#2 + G 1#2 := hFG 1#2 1#2
  have hv00 : dw18_slice_mod4 0#2 0#2 = 0#2 := by decide
  have hv01 : dw18_slice_mod4 0#2 1#2 = 0#2 := by decide
  have hv10 : dw18_slice_mod4 1#2 0#2 = 0#2 := by decide
  have hv11 : dw18_slice_mod4 1#2 1#2 = 1#2 := by decide
  have : (F 1#2 + G 1#2) = (F 1#2 + G 0#2) + (F 0#2 + G 1#2) - (F 0#2 + G 0#2) := by
    have ha := (F 0#2).isLt; have hb := (F 1#2).isLt; have hc := (G 0#2).isLt; have hd := (G 1#2).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    omega
  rw [← h11, ← h10, ← h01, ← h00, hv11, hv10, hv01, hv00] at this
  exact (by decide : (1#2 : BitVec 2) ≠ 0#2 + 0#2 - 0#2) this

/-- Even the zero-set version `f(u, l) == 0 ↔ F(u) + G(l) == 0 (mod 2^2)` fails! -/
theorem global_additive_split_zero_set_fails_mod4 :
    ¬ ∃ F G : BitVec 2 → BitVec 2, ∀ u l : BitVec 2,
        dw18_slice_mod4 u l = 0#2 ↔ F u + G l = 0#2 := by
  intro ⟨F, G, hFG⟩
  have h00 : F 0#2 + G 0#2 = 0#2 := (hFG 0#2 0#2).mp (by decide)
  have h01 : F 0#2 + G 1#2 = 0#2 := (hFG 0#2 1#2).mp (by decide)
  have h10 : F 1#2 + G 0#2 = 0#2 := (hFG 1#2 0#2).mp (by decide)
  have h11 : F 1#2 + G 1#2 = 0#2 := by
    have ha := (F 0#2).isLt; have hb := (F 1#2).isLt; have hc := (G 0#2).isLt; have hd := (G 1#2).isLt
    apply BitVec.eq_of_toNat_eq
    have t00 := congrArg BitVec.toNat h00
    have t01 := congrArg BitVec.toNat h01
    have t10 := congrArg BitVec.toNat h10
    simp only [BitVec.toNat_add, BitVec.toNat_zero] at t00 t01 t10 ⊢
    omega
  have hz : dw18_slice_mod4 1#2 1#2 = 0#2 := (hFG 1#2 1#2).mpr h11
  exact (by decide : dw18_slice_mod4 1#2 1#2 ≠ 0#2) hz

/-- Lift to full `BitVec 32` `dW18_expr`: no additive split `F(E10R) + G(E8L) == 0` exists mod `2^32`! -/
theorem global_additive_split_fails_mod32 :
    ¬ ∃ F G : BitVec 32 → BitVec 32, ∀ E10R E8L : BitVec 32,
        dW18_expr H32 0#32 0#32 0#32 E10R 0#32 0#32 E8L = 0#32 ↔ F E10R + G E8L = 0#32 := by
  intro ⟨F, G, hFG⟩
  have h00 : F 0#32 + G 0#32 = 0#32 := (hFG 0#32 0#32).mp (by decide)
  have h01 : F 0#32 + G 1#32 = 0#32 := (hFG 0#32 1#32).mp (by decide)
  have h10 : F 1#32 + G 0#32 = 0#32 := (hFG 1#32 0#32).mp (by decide)
  have h11 : F 1#32 + G 1#32 = 0#32 := by
    have ha := (F 0#32).isLt; have hb := (F 1#32).isLt; have hc := (G 0#32).isLt; have hd := (G 1#32).isLt
    apply BitVec.eq_of_toNat_eq
    have t00 := congrArg BitVec.toNat h00
    have t01 := congrArg BitVec.toNat h01
    have t10 := congrArg BitVec.toNat h10
    simp only [BitVec.toNat_add, BitVec.toNat_zero] at t00 t01 t10 ⊢
    omega
  have hz : dW18_expr H32 0#32 0#32 0#32 1#32 0#32 0#32 1#32 = 0#32 := (hFG 1#32 1#32).mpr h11
  exact (by decide : dW18_expr H32 0#32 0#32 0#32 1#32 0#32 0#32 1#32 ≠ 0#32) hz

/-- Carry-coupled mixed partial of `dW18(W12L)` (via `E8L = C12L - W12L`) at `mod 2^3`:
    `u ∈ {0, 1}`, `l ∈ {0, 2}`, `C12L = 0`, `~E10L = 0`, `~E10R = 2` gives mixed partial `4#3 ≠ 0#3`! -/
def dw18_w12_mod8 (w : BitVec 3) : BitVec 3 :=
  0#3 - ((2#3 &&& (0#3 - w)) - (0#3 &&& (0#3 - w)))

theorem dw18_w12_mixed_partial_mod8 :
    dw18_w12_mod8 (1#3 ||| 2#3) - dw18_w12_mod8 1#3 -
      dw18_w12_mod8 2#3 + dw18_w12_mod8 0#3 = 4#3 := by
  decide

/-! ## 8. Axiom Audit (must show standard axioms only — NO sorryAx, NO ofReduceBool!) -/

#print axioms dW18_eq_split
#print axioms exists_e7_iff_U_e7
#print axioms dw18_target_bw_iff
#print axioms dw18_zero_bw_iff
#print axioms ce_range_closed
#print axioms st6_bijection_left
#print axioms st6_all_six_reachable
#print axioms ceWordN_mod_eq
#print axioms four_state_ce_incomplete
#print axioms b10Run32_iff_exists_e7
#print axioms ce_b10_invariant_closed
#print axioms cebStep_bisim_c10Step
#print axioms main_8state_sound_and_complete
#print axioms main_6state_complete_zero_fn
#print axioms main_4state_c10_sound_and_complete
#print axioms six_state_without_b10_has_fp
#print axioms global_additive_split_fails_mod4
#print axioms global_additive_split_zero_set_fails_mod4
#print axioms global_additive_split_fails_mod32
#print axioms dw18_w12_mixed_partial_mod8

end Sha256Exact4StateC10InverseMitm

-- Complete public helper axiom audit
#print axioms Sha256Exact4StateC10InverseMitm.bv32_xor_eq_add_of_and_zero
#print axioms Sha256Exact4StateC10InverseMitm.ch32_eq_add
#print axioms Sha256Exact4StateC10InverseMitm.ch32_step10_iff_U_e7
#print axioms Sha256Exact4StateC10InverseMitm.bwStep_iff
#print axioms Sha256Exact4StateC10InverseMitm.bwRunN_iff
#print axioms Sha256Exact4StateC10InverseMitm.bwRun32_iff_bv32_sub
#print axioms Sha256Exact4StateC10InverseMitm.st6_bijection_right
#print axioms Sha256Exact4StateC10InverseMitm.ceStepInt_eq
#print axioms Sha256Exact4StateC10InverseMitm.ceStep3_eq_ceStepInt
#print axioms Sha256Exact4StateC10InverseMitm.b10Step_iff_exists_e7b
#print axioms Sha256Exact4StateC10InverseMitm.b10RunN_iff
#print axioms Sha256Exact4StateC10InverseMitm.cebRunW_iff_b10_ceWordN
#print axioms Sha256Exact4StateC10InverseMitm.st8RunW_eq_bw_and_ceb
#print axioms Sha256Exact4StateC10InverseMitm.st8RunW_imp_st6RunW
#print axioms Sha256Exact4StateC10InverseMitm.st8RunW_iff_st4C10RunW
#print axioms Sha256Exact4StateC10InverseMitm.mixed_partial_mod4_eq_one
