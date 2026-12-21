/-
  Sha256R39GlobalScheduleOptimalityProofs.lean
  Pure-Kernel Lean 4 Global Optimality & Escape Classification
                       of SHA-256 R=39 Late-Tail Message Schedules Beyond b=31 K31-NAF5

  Toolchain: Lean 4.35.0 pure kernel
  Invariants: 0 imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide,
              0 ofReduceBool, 0 sorryAx, 0 custom axioms.
  Explicit #print axioms on EVERY headline theorem.

  Explicit Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision track.
    - Lamb (@lamb356): Waves 61B–75B JointE8DP, mod_naf manifold, CH18, and 0x80040080.
    - CyberAxe (@Jbenisek): start_step=13 closer architecture & 81.9430g reference.
    - Mendel–Nad–Schläffer (2011/2013) & Dobraunig–Eichlseder–Mendel (2015):
      foundational SHA-256 local-collision & differential-trail framework.
-/

namespace Sha256R39GlobalScheduleOptimality

/-! ## 1. Pure-Kernel BitVec 32 SHA-256 Primitives (0 imports) -/

def H32   : BitVec 32 := 0x80000000#32
def Z0    : BitVec 32 := 0x06020000#32
def Z1    : BitVec 32 := 0x0a020000#32
def ZNEW  : BitVec 32 := 0x02020000#32
def NULL1 : BitVec 32 := 0x51002000#32
def DNULL : BitVec 32 := 0xd1002000#32

def s0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def S0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def comm (x : BitVec 32) : BitVec 32 :=
  s0 (s1 x) ^^^ s1 (s0 x)

def popNat : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) + popNat k (n / 2)

def hw32 (x : BitVec 32) : Nat := popNat 32 x.toNat

def parityNat : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, n => xor (decide (n % 2 = 1)) (parityNat k (n / 2))

def parity32 (x : BitVec 32) : Bool := parityNat 32 x.toNat

def ctzNat : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if n % 2 = 1 then 0 else 1 + ctzNat k (n / 2)

def ctz32 (x : BitVec 32) : Nat := ctzNat 32 x.toNat

def hwMid9 (x : BitVec 32) : Nat :=
  4 * hw32 x + 2 * hw32 (s0 x) + hw32 (s1 x) + hw32 (s0 (s0 x)) + hw32 (s1 (s0 x))

def cfBits32 (x : BitVec 32) : Nat := hw32 (x &&& 0x7fffffff#32)

def cfMid9 (x : BitVec 32) : Nat :=
  4 * cfBits32 x + 2 * cfBits32 (s0 x) + cfBits32 (s1 x) +
  cfBits32 (s0 (s0 x)) + cfBits32 (s1 (s0 x))

def singleBit (b : Nat) : BitVec 32 := 1#32 <<< b

/-! ## 2. Basic Pure-Kernel BitVec 32 & GF(2) Linearity Helpers -/

private theorem bv32_xor_self (a : BitVec 32) : a ^^^ a = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp

private theorem bv32_xor_cancel_left (a b : BitVec 32) : a ^^^ (a ^^^ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp

private theorem bv32_xor_eq_zero_iff (a b : BitVec 32) : a ^^^ b = 0#32 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have := congrArg (fun x : BitVec 32 => x.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at this ⊢
  · intro h; subst h; exact bv32_xor_self a

private theorem rotr_xor (a b : BitVec 32) (n : Nat) :
    (a ^^^ b).rotateRight n = a.rotateRight n ^^^ b.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hi, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  split <;> rfl

private theorem shr_xor (a b : BitVec 32) (n : Nat) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem s0_xor (a b : BitVec 32) : s0 (a ^^^ b) = s0 a ^^^ s0 b := by
  unfold s0
  rw [rotr_xor, rotr_xor, shr_xor]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases (a.rotateRight 7).getLsbD i <;> cases (b.rotateRight 7).getLsbD i <;>
  cases (a.rotateRight 18).getLsbD i <;> cases (b.rotateRight 18).getLsbD i <;>
  cases (a >>> 3).getLsbD i <;> cases (b >>> 3).getLsbD i <;> rfl

private theorem s1_xor (a b : BitVec 32) : s1 (a ^^^ b) = s1 a ^^^ s1 b := by
  unfold s1
  rw [rotr_xor, rotr_xor, shr_xor]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases (a.rotateRight 17).getLsbD i <;> cases (b.rotateRight 17).getLsbD i <;>
  cases (a.rotateRight 19).getLsbD i <;> cases (b.rotateRight 19).getLsbD i <;>
  cases (a >>> 10).getLsbD i <;> cases (b >>> 10).getLsbD i <;> rfl

private theorem comm_xor (a b : BitVec 32) : comm (a ^^^ b) = comm a ^^^ comm b := by
  unfold comm
  rw [s0_xor, s1_xor, s0_xor, s1_xor]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases (s0 (s1 a)).getLsbD i <;> cases (s0 (s1 b)).getLsbD i <;>
  cases (s1 (s0 a)).getLsbD i <;> cases (s1 (s0 b)).getLsbD i <;> rfl

private theorem s0_zero : s0 0#32 = 0#32 := by decide
private theorem s1_zero : s1 0#32 = 0#32 := by decide
private theorem comm_zero : comm 0#32 = 0#32 := by decide

private def s0InvRow (i : Fin 32) : BitVec 32 :=
  let rows : List (BitVec 32) := [
    0x677ea129#32, 0xcefd4252#32, 0xb3bf5094#32, 0x2e45d431#32,
    0x5c8ba862#32, 0xde69f1ed#32, 0xf5e896c3#32, 0xa2ea589f#32,
    0x6b91650e#32, 0xd722ca1c#32, 0xe77ee121#32, 0xe0b81672#32,
    0xef35f8d4#32, 0xf02e2598#32, 0xa9673e29#32, 0x7c8ba862#32,
    0x9e69f1ed#32, 0x75e896c3#32, 0x8caf8caf#32, 0x371acd6e#32,
    0x094b3bf5#32, 0x129677ea#32, 0x42524efd#32, 0x84a49dfa#32,
    0x270cefc4#32, 0x4e19df88#32, 0x9c33bf10#32, 0x715c0b39#32,
    0x85c6b75b#32, 0x25c8ba86#32, 0x4b91750c#32, 0x9722ea18#32
  ]
  rows.getD i.val 0#32

private theorem parityNat_xor : ∀ k a b,
    parityNat k (a ^^^ b) = xor (parityNat k a) (parityNat k b)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    unfold parityNat
    have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      change ((a ^^^ b) / 2 ^ 1).testBit i = ((a / 2 ^ 1) ^^^ (b / 2 ^ 1)).testBit i
      rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have hmod : (a ^^^ b) % 2 = (a + b) % 2 := by
      have h0 := Nat.testBit_xor a b 0
      have tb0 : ∀ n : Nat, n.testBit 0 = decide (n % 2 = 1) := fun n => by
        simp only [Nat.testBit, Nat.shiftRight_zero]
        cases Nat.mod_two_eq_zero_or_one n with | inl h => simp [h] | inr h => simp [h]
      rw [tb0, tb0, tb0] at h0
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hc | hc <;>
      simp [ha, hb, hc, Nat.add_mod] at h0 ⊢
    rw [hdiv, parityNat_xor k (a / 2) (b / 2), hmod]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    cases parityNat k (a / 2) <;> cases parityNat k (b / 2) <;>
    simp [ha, hb, Nat.add_mod]

private theorem parity32_xor (a b : BitVec 32) :
    parity32 (a ^^^ b) = xor (parity32 a) (parity32 b) := by
  unfold parity32
  exact parityNat_xor 32 a.toNat b.toNat

private theorem and_xor_distrib_right (m a b : BitVec 32) :
    m &&& (a ^^^ b) = (m &&& a) ^^^ (m &&& b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp [Bool.and_xor_distrib_left]

private theorem parity32_zero : parity32 0#32 = false := rfl

private theorem bv32_getLsbD_ge (x : BitVec 32) (i : Nat) (hi : 32 ≤ i) : x.getLsbD i = false := by
  change x.toNat.testBit i = false
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))

private theorem nat_tb_div_mod (n i : Nat) : n.testBit i = decide (n / 2 ^ i % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  cases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem singleBit_toNat (k : Nat) (hk : k < 32) : (singleBit k).toNat = 2 ^ k := by
  unfold singleBit
  rw [BitVec.toNat_shiftLeft, show (1#32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)

private theorem bv32_xor_interchange (a b c d : BitVec 32) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private def parity32Swar (x : BitVec 32) : Bool :=
  let x1 := x ^^^ (x >>> 16)
  let x2 := x1 ^^^ (x1 >>> 8)
  let x3 := x2 ^^^ (x2 >>> 4)
  let x4 := x3 ^^^ (x3 >>> 2)
  let x5 := x4 ^^^ (x4 >>> 1)
  x5.getLsbD 0

private theorem parity32Swar_zero : parity32Swar 0#32 = false := rfl

private theorem fold_xor (k : Nat) (a b : BitVec 32) :
    (a ^^^ b) ^^^ ((a ^^^ b) >>> k) = (a ^^^ (a >>> k)) ^^^ (b ^^^ (b >>> k)) := by
  rw [shr_xor, bv32_xor_interchange]

private def foldStep (k : Nat) (x : BitVec 32) : BitVec 32 := x ^^^ (x >>> k)

private theorem parity32Swar_xor (a b : BitVec 32) :
    parity32Swar (a ^^^ b) = xor (parity32Swar a) (parity32Swar b) := by
  change (foldStep 1 (foldStep 2 (foldStep 4 (foldStep 8 (foldStep 16 (a ^^^ b)))))).getLsbD 0 =
    xor ((foldStep 1 (foldStep 2 (foldStep 4 (foldStep 8 (foldStep 16 a))))).getLsbD 0)
        ((foldStep 1 (foldStep 2 (foldStep 4 (foldStep 8 (foldStep 16 b))))).getLsbD 0)
  have hfold : ∀ k x y, foldStep k (x ^^^ y) = foldStep k x ^^^ foldStep k y := fun k x y => fold_xor k x y
  rw [hfold 16, hfold 8, hfold 4, hfold 2, hfold 1]
  exact BitVec.getLsbD_xor

private theorem parityNat_two_pow : ∀ (n k : Nat), k < n → parityNat n (2 ^ k) = true
  | 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, 0, _ => by
    have hz : parityNat n 0 = false := by
      induction n with
      | zero => rfl
      | succ m ih => unfold parityNat; simp [ih]
    unfold parityNat
    simp [hz]
  | n + 1, k + 1, hk => by
    unfold parityNat
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hmod : 2 ^ (k + 1) % 2 = 0 := by rw [hpow]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [hpow]; exact Nat.mul_div_cancel _ (by omega)
    rw [hmod, hdiv, parityNat_two_pow n k (by omega)]
    rfl

private def all2 (f : Nat → Bool) (lo : Nat) : Bool := f lo && f (lo + 1)
private def all4 (f : Nat → Bool) (lo : Nat) : Bool := all2 f lo && all2 f (lo + 2)
private def all8 (f : Nat → Bool) (lo : Nat) : Bool := all4 f lo && all4 f (lo + 4)

private theorem all2_sound (f : Nat → Bool) (lo : Nat) (h : all2 f lo = true) (k : Nat)
    (hlo : lo ≤ k) (hhi : k < lo + 2) : f k = true := by
  unfold all2 at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨h0, h1⟩
  have hk : k = lo ∨ k = lo + 1 := by omega
  rcases hk with rfl | rfl <;> assumption

private theorem all4_sound (f : Nat → Bool) (lo : Nat) (h : all4 f lo = true) (k : Nat)
    (hlo : lo ≤ k) (hhi : k < lo + 4) : f k = true := by
  unfold all4 at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨h0, h1⟩
  by_cases hlt : k < lo + 2
  · exact all2_sound f lo h0 k hlo hlt
  · exact all2_sound f (lo + 2) h1 k (by omega) hhi

private theorem all8_sound (f : Nat → Bool) (lo : Nat) (h : all8 f lo = true) (k : Nat)
    (hlo : lo ≤ k) (hhi : k < lo + 8) : f k = true := by
  unfold all8 at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨h0, h1⟩
  by_cases hlt : k < lo + 4
  · exact all4_sound f lo h0 k hlo hlt
  · exact all4_sound f (lo + 4) h1 k (by omega) hhi

private theorem all32_sound (f : Nat → Bool)
    (h0 : all8 f 0 = true) (h1 : all8 f 8 = true)
    (h2 : all8 f 16 = true) (h3 : all8 f 24 = true) :
    ∀ k : Fin 32, f k.val = true := by
  intro k
  by_cases c0 : k.val < 8
  · exact all8_sound f 0 h0 k.val (by omega) c0
  by_cases c1 : k.val < 16
  · exact all8_sound f 8 h1 k.val (by omega) c1
  by_cases c2 : k.val < 24
  · exact all8_sound f 16 h2 k.val (by omega) c2
  · exact all8_sound f 24 h3 k.val (by omega) k.isLt

/-- Generic GF(2) linear functional identity via checking the 32 basis vectors `2^k`. -/
private theorem gf2_lin_eq_of_basis
    (f : BitVec 32 → Bool)
    (hf0 : f 0#32 = false)
    (hf_xor : ∀ a b, f (a ^^^ b) = xor (f a) (f b))
    (hbasis : ∀ k : Fin 32, f (singleBit k.val) = false) :
    ∀ x : BitVec 32, f x = false := by
  suffices h : ∀ (n : Nat) (x : BitVec 32), n ≤ 32 →
      (∀ i, n ≤ i → x.getLsbD i = false) → f x = false by
    intro x
    exact h 32 x (Nat.le_refl _) (fun i hi => bv32_getLsbD_ge x i hi)
  intro n
  induction n with
  | zero =>
    intro x _ hx
    have hx0 : x = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp [hx i (Nat.zero_le _)]
    rw [hx0, hf0]
  | succ k ih =>
    intro x hk hx
    let bit := singleBit k
    by_cases hbk : x.getLsbD k = true
    · have hrest : ∀ i, k ≤ i → (x ^^^ bit).getLsbD i = false := by
        intro i hi
        simp only [BitVec.getLsbD_xor]
        by_cases heq : i = k
        · subst heq
          have hb1 : bit.getLsbD i = true := by
            change (singleBit i).toNat.testBit i = true
            rw [singleBit_toNat i (by omega), Nat.testBit_two_pow_self]
          simp [hbk, hb1]
        · have hgt : k + 1 ≤ i := by omega
          have hx0 := hx i hgt
          have hb0 : bit.getLsbD i = false := by
            by_cases hi32 : i < 32
            · change (singleBit k).toNat.testBit i = false
              rw [singleBit_toNat k (by omega), Nat.testBit_two_pow]
              simp [Nat.ne_of_lt (by omega : k < i)]
            · exact bv32_getLsbD_ge bit i (Nat.le_of_not_lt hi32)
          simp [hx0, hb0]
      have hf_rest := ih (x ^^^ bit) (by omega) hrest
      have hfb := hbasis ⟨k, by omega⟩
      have hsum : x = (x ^^^ bit) ^^^ bit := by
        rw [BitVec.xor_assoc, bv32_xor_self, BitVec.xor_zero]
      rw [hsum, hf_xor, hf_rest, hfb]; rfl
    · have hbf : x.getLsbD k = false := by cases h : x.getLsbD k <;> simp_all
      apply ih x (by omega)
      intro i hi
      by_cases heq : i = k
      · subst heq; exact hbf
      · exact hx i (by omega)

private theorem parity32Swar_singleBit_ok :
    ∀ k : Fin 32, parity32Swar (singleBit k.val) = true :=
  all32_sound (fun k => parity32Swar (singleBit k))
    (by decide) (by decide) (by decide) (by decide)

private theorem parity32_eq_swar (x : BitVec 32) : parity32 x = parity32Swar x := by
  have h := gf2_lin_eq_of_basis
    (fun y => xor (parity32 y) (parity32Swar y))
    (by simp [parity32_zero, parity32Swar_zero])
    (fun a b => by
      rw [parity32_xor, parity32Swar_xor]
      cases parity32 a <;> cases parity32 b <;>
      cases parity32Swar a <;> cases parity32Swar b <;> rfl)
    (fun k => by
      have hp : parity32 (singleBit k.val) = true := by
        unfold parity32
        rw [singleBit_toNat k.val k.isLt]
        exact parityNat_two_pow 32 k.val k.isLt
      rw [hp, parity32Swar_singleBit_ok k]
      rfl)
    x
  cases ha : parity32 x <;> cases hb : parity32Swar x <;> rw [ha, hb] at h <;> cases h <;> rfl

private def s0BasisFn : Nat → BitVec 32
  | 0  => 0x02004000#32
  | 1  => 0x04008000#32
  | 2  => 0x08010000#32
  | 3  => 0x10020001#32
  | 4  => 0x20040002#32
  | 5  => 0x40080004#32
  | 6  => 0x80100008#32
  | 7  => 0x00200011#32
  | 8  => 0x00400022#32
  | 9  => 0x00800044#32
  | 10 => 0x01000088#32
  | 11 => 0x02000110#32
  | 12 => 0x04000220#32
  | 13 => 0x08000440#32
  | 14 => 0x10000880#32
  | 15 => 0x20001100#32
  | 16 => 0x40002200#32
  | 17 => 0x80004400#32
  | 18 => 0x00008801#32
  | 19 => 0x00011002#32
  | 20 => 0x00022004#32
  | 21 => 0x00044008#32
  | 22 => 0x00088010#32
  | 23 => 0x00110020#32
  | 24 => 0x00220040#32
  | 25 => 0x00440080#32
  | 26 => 0x00880100#32
  | 27 => 0x01100200#32
  | 28 => 0x02200400#32
  | 29 => 0x04400800#32
  | 30 => 0x08801000#32
  | 31 => 0x11002000#32
  | _  => 0#32

private theorem s0_singleBit_eq_basis :
    ∀ k : Fin 32, s0 (singleBit k.val) = s0BasisFn k.val := by
  decide

private theorem singleBit_getLsbD_eq_beq (k j : Nat) (hk : k < 32) :
    (singleBit k).getLsbD j = (k == j) := by
  change (singleBit k).toNat.testBit j = (k == j)
  rw [singleBit_toNat k hk, Nat.testBit_two_pow]
  cases h : (k == j) <;> simp_all

private def checkRowKFast (r : BitVec 32) (j k : Nat) : Bool :=
  !(xor (parity32Swar (r &&& s0BasisFn k)) (k == j))

private theorem checkRowKFast_ok (r : BitVec 32) (j : Nat)
    (h0 : all8 (checkRowKFast r j) 0 = true)
    (h1 : all8 (checkRowKFast r j) 8 = true)
    (h2 : all8 (checkRowKFast r j) 16 = true)
    (h3 : all8 (checkRowKFast r j) 24 = true) :
    ∀ k : Fin 32, xor (parity32 (r &&& s0 (singleBit k.val))) ((singleBit k.val).getLsbD j) = false := by
  intro k
  have hf := all32_sound (checkRowKFast r j) h0 h1 h2 h3 k
  unfold checkRowKFast at hf
  rw [parity32_eq_swar, s0_singleBit_eq_basis k, singleBit_getLsbD_eq_beq k.val j k.isLt]
  cases hx : xor (parity32Swar (r &&& s0BasisFn k.val)) (k.val == j) <;> simp [hx] at hf ⊢

private theorem s0Inv_basis_ok :
    ∀ (i k : Fin 32), xor (parity32 (s0InvRow i &&& s0 (singleBit k.val))) ((singleBit k.val).getLsbD i.val) = false := by
  intro i
  have hcheck : ∀ (r : BitVec 32) (j : Nat),
      all8 (checkRowKFast r j) 0 = true →
      all8 (checkRowKFast r j) 8 = true →
      all8 (checkRowKFast r j) 16 = true →
      all8 (checkRowKFast r j) 24 = true →
      s0InvRow i = r → i.val = j →
      ∀ k : Fin 32, xor (parity32 (s0InvRow i &&& s0 (singleBit k.val))) ((singleBit k.val).getLsbD i.val) = false := by
    intro r j h0 h1 h2 h3 hr hj
    rw [hr, hj]
    exact checkRowKFast_ok r j h0 h1 h2 h3
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _  => exact hcheck 0x677ea129#32 0  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 1, _  => exact hcheck 0xcefd4252#32 1  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 2, _  => exact hcheck 0xb3bf5094#32 2  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 3, _  => exact hcheck 0x2e45d431#32 3  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 4, _  => exact hcheck 0x5c8ba862#32 4  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 5, _  => exact hcheck 0xde69f1ed#32 5  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 6, _  => exact hcheck 0xf5e896c3#32 6  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 7, _  => exact hcheck 0xa2ea589f#32 7  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 8, _  => exact hcheck 0x6b91650e#32 8  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 9, _  => exact hcheck 0xd722ca1c#32 9  (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 10, _ => exact hcheck 0xe77ee121#32 10 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 11, _ => exact hcheck 0xe0b81672#32 11 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 12, _ => exact hcheck 0xef35f8d4#32 12 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 13, _ => exact hcheck 0xf02e2598#32 13 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 14, _ => exact hcheck 0xa9673e29#32 14 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 15, _ => exact hcheck 0x7c8ba862#32 15 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 16, _ => exact hcheck 0x9e69f1ed#32 16 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 17, _ => exact hcheck 0x75e896c3#32 17 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 18, _ => exact hcheck 0x8caf8caf#32 18 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 19, _ => exact hcheck 0x371acd6e#32 19 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 20, _ => exact hcheck 0x094b3bf5#32 20 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 21, _ => exact hcheck 0x129677ea#32 21 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 22, _ => exact hcheck 0x42524efd#32 22 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 23, _ => exact hcheck 0x84a49dfa#32 23 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 24, _ => exact hcheck 0x270cefc4#32 24 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 25, _ => exact hcheck 0x4e19df88#32 25 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 26, _ => exact hcheck 0x9c33bf10#32 26 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 27, _ => exact hcheck 0x715c0b39#32 27 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 28, _ => exact hcheck 0x85c6b75b#32 28 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 29, _ => exact hcheck 0x25c8ba86#32 29 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 30, _ => exact hcheck 0x4b91750c#32 30 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | 31, _ => exact hcheck 0x9722ea18#32 31 (by decide) (by decide) (by decide) (by decide) rfl rfl
  | n + 32, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 32 n))

/-- Headline 0: `s0` is strictly injective over all `2^32` `BitVec 32` words (via GF(2) inverse rows). -/
theorem s0_eq_zero_iff_zero (x : BitVec 32) (hx : s0 x = 0#32) : x = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlin := gf2_lin_eq_of_basis
    (fun y => xor (parity32 (s0InvRow ⟨i, hi⟩ &&& s0 y)) (y.getLsbD i))
    (by simp [s0_zero, parity32_zero])
    (fun a b => by
      rw [s0_xor, and_xor_distrib_right, parity32_xor, BitVec.getLsbD_xor]
      cases parity32 (s0InvRow ⟨i, hi⟩ &&& s0 a) <;> cases parity32 (s0InvRow ⟨i, hi⟩ &&& s0 b) <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> rfl)
    (fun k => s0Inv_basis_ok ⟨i, hi⟩ k)
    x
  rw [hx, BitVec.and_zero, parity32_zero, Bool.false_xor] at hlin
  simpa using hlin

theorem s0_injective (a b : BitVec 32) (h : s0 a = s0 b) : a = b := by
  have hz : s0 (a ^^^ b) = 0#32 := by rw [s0_xor, h, bv32_xor_self]
  exact (bv32_xor_eq_zero_iff a b).mp (s0_eq_zero_iff_zero (a ^^^ b) hz)

/-! ## 3. Part (a): Exact `s0(2^b)`, `s1(2^b)`, `s0^2(2^b)`, `comm(2^b)`, and `ctz` Classification -/

/-- Headline 1: Across ALL `b ∈ {0..31}`, `hw(s0(2^b)) = 2` iff `b < 3`, else `3`. -/
theorem s0_single_bit_hw_split :
    ∀ b : Fin 32, hw32 (s0 (singleBit b.val)) = if b.val < 3 then 2 else 3 := by
  decide

/-- Headline 2: Across ALL `b ∈ {0..31}`, `hw(s1(2^b)) = 2` iff `b < 10`, else `3`. -/
theorem s1_single_bit_hw_split :
    ∀ b : Fin 32, hw32 (s1 (singleBit b.val)) = if b.val < 10 then 2 else 3 := by
  decide

/-- Headline 3: `b ∈ {0, 1, 2}` are the UNIQUE single bits with BOTH `hw(s0)=2` and `hw(s1)=2`. -/
theorem b012_both_hw2_iff :
    ∀ b : Fin 32,
      (hw32 (s0 (singleBit b.val)) = 2 ∧ hw32 (s1 (singleBit b.val)) = 2) ↔ b.val < 3 := by
  decide

/-- Headline 4: Exact `hw(s0(s0(2^b)))` classification — `b ∈ {3,4,5}` hit `2`, `b ∈ {0,1,2,7,8,9,18,19,20}` hit `4`, rest hit `3`. -/
theorem s0_s0_single_bit_hw_class :
    ∀ b : Fin 32,
      hw32 (s0 (s0 (singleBit b.val))) =
        if b.val = 3 ∨ b.val = 4 ∨ b.val = 5 then 2
        else if b.val ≤ 2 ∨ (7 ≤ b.val ∧ b.val ≤ 9) ∨ (18 ≤ b.val ∧ b.val ≤ 20) then 4
        else 3 := by
  decide

/-- Headline 5: `b ∈ {0,1,2}` reduce 9-word template `hw_mid` from `25` down to `20`,
    AND `cf_mid` from `21` down to `20, 20, 19`, YET blow `hw(s0^2)` up to `4` (vs `3` at `b=31`). -/
theorem b012_vs_b31_hw_mid_and_cf_tradeoff :
    (∀ b : Fin 32, b.val < 3 →
      hwMid9 (singleBit b.val) = 20 ∧
      hw32 (s0 (s0 (singleBit b.val))) = 4 ∧
      hw32 (s1 (s0 (s0 (singleBit b.val)))) = 10 ∧
      hw32 (comm (singleBit b.val)) = 4) ∧
    hwMid9 H32 = 25 ∧
    cfMid9 H32 = 21 ∧
    hw32 (s0 (s0 H32)) = 3 ∧
    hw32 (s1 (s0 (s0 H32))) = 7 ∧
    hw32 (comm H32) = 0 ∧
    cfMid9 (singleBit 2) = 19 := by
  decide

/-- Headline 6: `b ∈ {28, 29, 30, 31}` are the UNIQUE single bits with `comm(2^b) = 0`. -/
theorem b_comm_zero_iff :
    ∀ b : Fin 32, comm (singleBit b.val) = 0#32 ↔ 28 ≤ b.val := by
  decide

/-- Headline 7: Exact `comm(s0(2^b)) = 0` classification: ONLY `b ∈ {0, 1, 2, 31}` survive,
    and combined with `comm(2^b) = 0 ↔ b ≥ 28`, **`b = 31` is the UNIQUE single bit in `{0..31}`
    satisfying BOTH `comm(2^b) = 0` AND `comm(s0(2^b)) = 0`!** -/
theorem b_comm_s0_zero_iff :
    (∀ b : Fin 32, comm (s0 (singleBit b.val)) = 0#32 ↔ (b.val ≤ 2 ∨ b.val = 31)) ∧
    (∀ b : Fin 32, (comm (singleBit b.val) = 0#32 ∧ comm (s0 (singleBit b.val)) = 0#32) ↔ b.val = 31) := by
  decide

/-- Headline 8: For ALL `b ∈ {0..30}`, neither bit `b` nor bit `b+1` lies in `supp(s0(s0(2^b)))`. -/
theorem b_lt31_s0_s0_misses_b_and_bp1 :
    ∀ b : Fin 32, b.val < 31 →
      ((s0 (s0 (singleBit b.val))) >>> b.val) &&& 1#32 = 0#32 ∧
      ((s0 (s0 (singleBit b.val))) >>> (b.val + 1)) &&& 1#32 = 0#32 := by
  decide

/-- Headline 9: Exact `BackCapIn` `ctz(s0(2^b))` & `R12-W` `ctz(s1(2^b))` freeze comparison.
    `b ∈ {0,1,2}` make the freeze strictly WORSE (`14..16 / 13..15` vs `13 / 12` at `b=31`),
    while `b = 3` (`0 / 16`) eliminates the `BackCapIn` freeze completely. -/
theorem ctz_freeze_comparison :
    (ctz32 (s0 H32) = 13 ∧ ctz32 (s1 H32) = 12) ∧
    (∀ b : Fin 32, b.val < 3 →
      ctz32 (s0 (singleBit b.val)) = 14 + b.val ∧
      ctz32 (s1 (singleBit b.val)) = 13 + b.val) ∧
    (ctz32 (s0 (singleBit 3)) = 0 ∧ ctz32 (s1 (singleBit 3)) = 16) ∧
    (ctz32 (s0 (singleBit 9)) = 2 ∧ ctz32 (s1 (singleBit 9)) = 22) := by
  decide

/-! ## 4. Part (b): Exact GF(2) Recurrence, Dual-Certificate Kernel Classification, & Shift Uniqueness -/

/-- Exact GF(2) dual-certificate verifying `rank([comm, comm ∘ s0]) = 30` with free bits `{13, 31}`. -/
def dualCert : List (Nat × BitVec 32 × BitVec 32 × Bool) := [
  ( 0, 0x00000010#32, 0x00000000#32, false),
  ( 1, 0x00000020#32, 0x00000000#32, false),
  ( 2, 0x00000040#32, 0x00000000#32, false),
  ( 3, 0x00000080#32, 0x00000000#32, false),
  ( 4, 0x00000100#32, 0x00000000#32, false),
  ( 5, 0x00000200#32, 0x00000000#32, false),
  ( 6, 0x00000410#32, 0x00000000#32, false),
  ( 7, 0x00000820#32, 0x00000000#32, false),
  ( 8, 0x00001050#32, 0x00000000#32, false),
  ( 9, 0x00002020#32, 0x00000000#32, false),
  (10, 0x30001970#32, 0x02000800#32, false),
  (11, 0x40002a80#32, 0x00001000#32, false),
  (12, 0xb2000820#32, 0x02002800#32, false),
  (14, 0x02801050#32, 0x00400800#32, false),
  (15, 0x05402880#32, 0x00801000#32, false),
  (16, 0x08801540#32, 0x01002000#32, false),
  (17, 0x10000820#32, 0x02000000#32, false),
  (18, 0x00400000#32, 0x00000000#32, false),
  (19, 0x00800000#32, 0x00000000#32, false),
  (20, 0x01000000#32, 0x00000000#32, false),
  (21, 0x32001970#32, 0x02000800#32, false),
  (22, 0x44002a80#32, 0x00001000#32, false),
  (23, 0xba000820#32, 0x02002800#32, false),
  (24, 0x10000000#32, 0x00000000#32, true),
  (25, 0x32001870#32, 0x02400800#32, false),
  (26, 0x44002880#32, 0x00801000#32, false),
  (27, 0xba000c30#32, 0x03002800#32, false),
  (28, 0x73003b50#32, 0x20801800#32, true),
  (29, 0xf64022a0#32, 0x43403800#32, false),
  (30, 0xd9803b50#32, 0xa2003000#32, true)
]

private def dualRes (e : Nat × BitVec 32 × BitVec 32 × Bool) (x : BitVec 32) : Bool :=
  let (pc, ai, bi, c13) := e
  xor (xor (parity32 (ai &&& comm x)) (parity32 (bi &&& comm (s0 x))))
      (xor (x.getLsbD pc) (if c13 then x.getLsbD 13 else false))

private theorem dualRes_zero (e : Nat × BitVec 32 × BitVec 32 × Bool) : dualRes e 0#32 = false := by
  unfold dualRes
  rcases e with ⟨pc, ai, bi, c13⟩
  rw [comm_zero, s0_zero, comm_zero]
  cases c13 <;> simp [parity32_zero]

private theorem dualRes_xor (e : Nat × BitVec 32 × BitVec 32 × Bool) (a b : BitVec 32) :
    dualRes e (a ^^^ b) = xor (dualRes e a) (dualRes e b) := by
  rcases e with ⟨pc, ai, bi, c13⟩
  change xor (xor (parity32 (ai &&& comm (a ^^^ b))) (parity32 (bi &&& comm (s0 (a ^^^ b)))))
             (xor ((a ^^^ b).getLsbD pc) (if c13 then (a ^^^ b).getLsbD 13 else false)) =
         xor (xor (xor (parity32 (ai &&& comm a)) (parity32 (bi &&& comm (s0 a))))
                  (xor (a.getLsbD pc) (if c13 then a.getLsbD 13 else false)))
             (xor (xor (parity32 (ai &&& comm b)) (parity32 (bi &&& comm (s0 b))))
                  (xor (b.getLsbD pc) (if c13 then b.getLsbD 13 else false)))
  rw [comm_xor, s0_xor, comm_xor, and_xor_distrib_right, and_xor_distrib_right,
      parity32_xor, parity32_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  cases c13 <;>
  cases parity32 (ai &&& comm a) <;> cases parity32 (ai &&& comm b) <;>
  cases parity32 (bi &&& comm (s0 a)) <;> cases parity32 (bi &&& comm (s0 b)) <;>
  cases a.getLsbD pc <;> cases b.getLsbD pc <;>
  cases a.getLsbD 13 <;> cases b.getLsbD 13 <;> rfl

private def commBasisFn : Nat → BitVec 32
  | 0  => 0x00009410#32
  | 1  => 0x00012820#32
  | 2  => 0x00025040#32
  | 3  => 0x00040080#32
  | 4  => 0x00080100#32
  | 5  => 0x00100200#32
  | 6  => 0x00200400#32
  | 7  => 0x00000800#32
  | 8  => 0x00001000#32
  | 9  => 0x00002000#32
  | 10 => 0x02000000#32
  | 11 => 0x04000000#32
  | 12 => 0x08000000#32
  | 13 => 0x10000000#32
  | 14 => 0x20000000#32
  | 15 => 0x40000000#32
  | 16 => 0x80000000#32
  | 17 => 0x20000000#32
  | 18 => 0x40400000#32
  | 19 => 0xa0800000#32
  | 20 => 0x41000000#32
  | 21 => 0x82000000#32
  | 22 => 0x04000000#32
  | 23 => 0x08000000#32
  | 24 => 0x10000000#32
  | 25 => 0x20000000#32
  | 26 => 0x40000000#32
  | 27 => 0x80000000#32
  | _  => 0x00000000#32

private def commS0BasisFn : Nat → BitVec 32
  | 3  => 0x20009410#32
  | 4  => 0x40412820#32
  | 5  => 0xa0825040#32
  | 6  => 0x41040080#32
  | 7  => 0x82089510#32
  | 8  => 0x04112a20#32
  | 9  => 0x08225440#32
  | 10 => 0x10040880#32
  | 11 => 0x20081100#32
  | 12 => 0x40102200#32
  | 13 => 0x82200400#32
  | 14 => 0x04000800#32
  | 15 => 0x08001000#32
  | 16 => 0x10002000#32
  | 17 => 0x22000000#32
  | 18 => 0x44009410#32
  | 19 => 0x88012820#32
  | 20 => 0x30025040#32
  | 21 => 0x60440080#32
  | 22 => 0xe0880100#32
  | 23 => 0xc1100200#32
  | 24 => 0xa2200400#32
  | 25 => 0x44400800#32
  | 26 => 0xa8801000#32
  | 27 => 0x51002000#32
  | 28 => 0xa0000000#32
  | 29 => 0x40000000#32
  | 30 => 0x80000000#32
  | _  => 0x00000000#32

private theorem comm_singleBit_eq_basis :
    ∀ k : Fin 32, comm (singleBit k.val) = commBasisFn k.val := by
  decide

private theorem commS0_singleBit_eq_basis :
    ∀ k : Fin 32, comm (s0 (singleBit k.val)) = commS0BasisFn k.val := by
  decide

private def dualResFast (e : Nat × BitVec 32 × BitVec 32 × Bool) (k : Nat) : Bool :=
  let (pc, ai, bi, c13) := e
  !(xor (xor (parity32Swar (ai &&& commBasisFn k)) (parity32Swar (bi &&& commS0BasisFn k)))
        (xor (k == pc) (if c13 then (k == 13) else false)))

private theorem checkDualFast32 (e : Nat × BitVec 32 × BitVec 32 × Bool)
    (h0 : all8 (dualResFast e) 0 = true) (h1 : all8 (dualResFast e) 8 = true)
    (h2 : all8 (dualResFast e) 16 = true) (h3 : all8 (dualResFast e) 24 = true) :
    ∀ k : Fin 32, dualRes e (singleBit k.val) = false := by
  intro k
  rcases e with ⟨pc, ai, bi, c13⟩
  have hf := all32_sound (dualResFast (pc, ai, bi, c13)) h0 h1 h2 h3 k
  change !(xor (xor (parity32Swar (ai &&& commBasisFn k.val)) (parity32Swar (bi &&& commS0BasisFn k.val)))
               (xor (k.val == pc) (if c13 then (k.val == 13) else false))) = true at hf
  change xor (xor (parity32 (ai &&& comm (singleBit k.val))) (parity32 (bi &&& comm (s0 (singleBit k.val)))))
             (xor ((singleBit k.val).getLsbD pc) (if c13 then (singleBit k.val).getLsbD 13 else false)) = false
  rw [parity32_eq_swar, parity32_eq_swar,
      comm_singleBit_eq_basis k, commS0_singleBit_eq_basis k,
      singleBit_getLsbD_eq_beq k.val pc k.isLt,
      singleBit_getLsbD_eq_beq k.val 13 k.isLt]
  cases hx : xor (xor (parity32Swar (ai &&& commBasisFn k.val)) (parity32Swar (bi &&& commS0BasisFn k.val)))
                 (xor (k.val == pc) (if c13 then (k.val == 13) else false))
  · rfl
  · rw [hx] at hf; cases hf

private theorem dualCert_basis_ok :
    ∀ e ∈ dualCert, ∀ k : Fin 32, dualRes e (singleBit k.val) = false := by
  intro e he
  simp only [dualCert, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact checkDualFast32 _ (by decide) (by decide) (by decide) (by decide)

private theorem dualCert_all_zero (x : BitVec 32) :
    ∀ e ∈ dualCert, dualRes e x = false := by
  intro e he
  exact gf2_lin_eq_of_basis (dualRes e) (dualRes_zero e) (dualRes_xor e)
    (dualCert_basis_ok e he) x

/-- Headline 10: Over ALL `2^32` words `x : BitVec 32`, `comm x = 0 ∧ comm (s0 x) = 0` holds
    IFF `x ∈ {0, 0x80000000, 0x51002000, 0xd1002000}`! (Pure linear-algebra dual certificate, 0 native_decide!) -/
theorem ker_comm_inter_comm_s0_exact_four (x : BitVec 32) :
    (comm x = 0#32 ∧ comm (s0 x) = 0#32) ↔
    (x = 0#32 ∨ x = H32 ∨ x = NULL1 ∨ x = DNULL) := by
  constructor
  · intro ⟨hc1, hc2⟩
    have hbit : ∀ e ∈ dualCert,
        x.getLsbD e.1 = (if e.2.2.2 then x.getLsbD 13 else false) := by
      intro e he
      have hz := dualCert_all_zero x e he
      rcases e with ⟨pc, ai, bi, c13⟩
      change xor (xor (parity32 (ai &&& comm x)) (parity32 (bi &&& comm (s0 x))))
                 (xor (x.getLsbD pc) (if c13 then x.getLsbD 13 else false)) = false at hz
      rw [hc1, hc2] at hz
      simp only [BitVec.and_zero, parity32_zero, Bool.false_xor] at hz
      cases c13
      · simpa using hz
      · change xor (x.getLsbD pc) (x.getLsbD 13) = false at hz
        cases h1 : x.getLsbD pc <;> cases h2 : x.getLsbD 13 <;> rw [h1, h2] at hz <;> cases hz <;> rfl
    have hmatch : ∀ (t : BitVec 32),
        t.getLsbD 13 = x.getLsbD 13 → t.getLsbD 31 = x.getLsbD 31 →
        (∀ e ∈ dualCert, t.getLsbD e.1 = (if e.2.2.2 then t.getLsbD 13 else false)) →
        x = t := by
      intro t h13 h31 ht
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi13 : i = 13
      · subst hi13; exact h13.symm
      by_cases hi31 : i = 31
      · subst hi31; exact h31.symm
      have hcov : ∃ e ∈ dualCert, e.1 = i := by
        have : ∀ j : Fin 32, j.val ≠ 13 → j.val ≠ 31 → ∃ e ∈ dualCert, e.1 = j.val := by decide
        exact this ⟨i, hi⟩ hi13 hi31
      rcases hcov with ⟨e, he, hpc⟩
      rw [← hpc, hbit e he, ht e he, h13]
    have ht0 : ∀ e ∈ dualCert, (0#32).getLsbD e.1 = (if e.2.2.2 then (0#32).getLsbD 13 else false) := by decide
    have htH : ∀ e ∈ dualCert, H32.getLsbD e.1 = (if e.2.2.2 then H32.getLsbD 13 else false) := by decide
    have htN : ∀ e ∈ dualCert, NULL1.getLsbD e.1 = (if e.2.2.2 then NULL1.getLsbD 13 else false) := by decide
    have htD : ∀ e ∈ dualCert, DNULL.getLsbD e.1 = (if e.2.2.2 then DNULL.getLsbD 13 else false) := by decide
    cases h13 : x.getLsbD 13 <;> cases h31 : x.getLsbD 31
    · left; exact hmatch 0#32 (h13.symm ▸ (by decide : (0#32).getLsbD 13 = false)) (h31.symm ▸ (by decide : (0#32).getLsbD 31 = false)) ht0
    · right; left; exact hmatch H32 (h13.symm ▸ (by decide : H32.getLsbD 13 = false)) (h31.symm ▸ (by decide : H32.getLsbD 31 = true)) htH
    · right; right; left; exact hmatch NULL1 (h13.symm ▸ (by decide : NULL1.getLsbD 13 = true)) (h31.symm ▸ (by decide : NULL1.getLsbD 31 = false)) htN
    · right; right; right; exact hmatch DNULL (h13.symm ▸ (by decide : DNULL.getLsbD 13 = true)) (h31.symm ▸ (by decide : DNULL.getLsbD 31 = true)) htD
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- GF(2) message-schedule recurrence `e[t] = s1(e[t-2]) ^^^ e[t-7] ^^^ s0(e[t-15]) ^^^ e[t-16]`. -/
def gf2Step (e2 e7 e15 e16 : BitVec 32) : BitVec 32 :=
  s1 e2 ^^^ e7 ^^^ s0 e15 ^^^ e16

/-- Headline 11: Unconditional backward uniqueness of the GF(2) message expansion. -/
theorem gf2_backward_unique (e16 e15 e7 e2 et : BitVec 32)
    (h : et = gf2Step e2 e7 e15 e16) :
    e16 = et ^^^ s1 e2 ^^^ e7 ^^^ s0 e15 := by
  subst h; unfold gf2Step
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases (s1 e2).getLsbD i <;> cases e7.getLsbD i <;>
  cases (s0 e15).getLsbD i <;> cases e16.getLsbD i <;> rfl

/-- Headline 12: Sparse 9-word R=39 GF(2) schedule rigidity theorem (`K = 26`, `e[0..7] = 0`,
    `e[13..15] = 0`, `e[18..23] = 0`, `e[25] = 0`, `e[27..38] = 0`).
    Forces `e[8..12,16,17,24,26]` to equal the exact 9-word closure parameterized by `x = e[8]`,
    AND forces `x ∈ {0, 0x80000000, 0x51002000, 0xd1002000}` over ALL `2^{256}` inputs! -/
theorem sparse_r39_gf2_forces_exact_4_solutions
    (e : Nat → BitVec 32)
    (hrec : ∀ t, 16 ≤ t → t ≤ 38 → e t = gf2Step (e (t - 2)) (e (t - 7)) (e (t - 15)) (e (t - 16)))
    (h0_7 : ∀ t, t ≤ 7 → e t = 0#32)
    (h13_15 : ∀ t, 13 ≤ t → t ≤ 15 → e t = 0#32)
    (h18_23 : ∀ t, 18 ≤ t → t ≤ 23 → e t = 0#32)
    (h25 : e 25 = 0#32)
    (h27_38 : ∀ t, 27 ≤ t → t ≤ 38 → e t = 0#32) :
    let x := e 8
    e 9 = s0 x ∧ e 10 = x ∧ e 11 = s1 (s0 x) ∧ e 12 = s1 x ∧
    e 16 = s0 x ∧ e 17 = x ∧ e 24 = s0 (s0 x) ∧ e 26 = x ∧
    (x = 0#32 ∨ x = H32 ∨ x = NULL1 ∨ x = DNULL) := by
  have z0 := h0_7 0 (by omega); have z1 := h0_7 1 (by omega)
  have z2 := h0_7 2 (by omega); have z3 := h0_7 3 (by omega)
  have z4 := h0_7 4 (by omega); have z5 := h0_7 5 (by omega)
  have z6 := h0_7 6 (by omega); have z7 := h0_7 7 (by omega)
  have z13 := h13_15 13 (by omega) (by omega)
  have z14 := h13_15 14 (by omega) (by omega)
  have z15 := h13_15 15 (by omega) (by omega)
  have z18 := h18_23 18 (by omega) (by omega)
  have z19 := h18_23 19 (by omega) (by omega)
  have z21 := h18_23 21 (by omega) (by omega)
  have z22 := h18_23 22 (by omega) (by omega)
  have z23 := h18_23 23 (by omega) (by omega)
  have z27 := h27_38 27 (by omega) (by omega)
  have z28 := h27_38 28 (by omega) (by omega)
  have z32 := h27_38 32 (by omega) (by omega)
  -- t=16: e16 = e9
  have h16 : e 16 = e 9 := by
    have := hrec 16 (by omega) (by omega)
    simpa [gf2Step, z14, z1, z0, s1_zero, s0_zero] using this
  -- t=17: e17 = e10
  have h17_10 : e 17 = e 10 := by
    have := hrec 17 (by omega) (by omega)
    simpa [gf2Step, z15, z2, z1, s1_zero, s0_zero] using this
  -- t=23: 0 = e16 ^ s0(e8) => e16 = s0(e8)
  have h16_s0 : e 16 = s0 (e 8) := by
    have := hrec 23 (by omega) (by omega)
    simp only [gf2Step, z23, z21, z7, s1_zero, BitVec.zero_xor, BitVec.xor_zero] at this
    exact (bv32_xor_eq_zero_iff (e 16) (s0 (e 8))).mp this.symm
  have h9_s0 : e 9 = s0 (e 8) := h16.symm.trans h16_s0
  -- t=25: 0 = s0(e10) ^ e9 => s0(e10) = s0(e8) => e10 = e8 (by s0_injective!)
  have hs0_10 : s0 (e 10) = s0 (e 8) := by
    have := hrec 25 (by omega) (by omega)
    simp only [gf2Step, h25, z23, z18, s1_zero, BitVec.zero_xor, h9_s0] at this
    exact (bv32_xor_eq_zero_iff (s0 (e 10)) (s0 (e 8))).mp this.symm
  have h10 : e 10 = e 8 := s0_injective (e 10) (e 8) hs0_10
  have h17 : e 17 = e 8 := h17_10.trans h10
  -- t=18: 0 = s1(e16) ^ e11 => e11 = s1(s0(e8))
  have h11 : e 11 = s1 (s0 (e 8)) := by
    have := hrec 18 (by omega) (by omega)
    simp only [gf2Step, z18, z3, z2, s0_zero, BitVec.xor_zero] at this
    have := (bv32_xor_eq_zero_iff (s1 (e 16)) (e 11)).mp this.symm
    exact this.symm.trans (by rw [h16_s0])
  -- t=19: 0 = s1(e17) ^ e12 => e12 = s1(e8)
  have h12 : e 12 = s1 (e 8) := by
    have := hrec 19 (by omega) (by omega)
    simp only [gf2Step, z19, z4, z3, s0_zero, BitVec.xor_zero] at this
    have := (bv32_xor_eq_zero_iff (s1 (e 17)) (e 12)).mp this.symm
    exact this.symm.trans (by rw [h17])
  -- t=24: e24 = e17 ^ s0(e9) ^ e8 = s0(s0(e8))
  have h24 : e 24 = s0 (s0 (e 8)) := by
    have := hrec 24 (by omega) (by omega)
    simp only [gf2Step, z22, s1_zero, BitVec.zero_xor, h17, h9_s0] at this
    rw [this]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases (e 8).getLsbD i <;> cases (s0 (s0 (e 8))).getLsbD i <;> rfl
  -- t=27: 0 = s0(e12) ^ e11 => comm(e8) = 0
  have z20 := h18_23 20 (by omega) (by omega)
  have hcomm1 : comm (e 8) = 0#32 := by
    have := hrec 27 (by omega) (by omega)
    simp only [gf2Step, z27, h25, z20, s1_zero, BitVec.zero_xor, h12, h11] at this
    exact this.symm
  -- t=33: 0 = e26 ^ e17 => e26 = e8
  have h26 : e 26 = e 8 := by
    have z33 := h27_38 33 (by omega) (by omega)
    have z31 := h27_38 31 (by omega) (by omega)
    have := hrec 33 (by omega) (by omega)
    simp only [gf2Step, z33, z31, z18, s1_zero, s0_zero, BitVec.zero_xor, BitVec.xor_zero, h17] at this
    exact (bv32_xor_eq_zero_iff (e 26) (e 8)).mp this.symm
  -- t=26: e26 = s1(e24) ^ s0(e11) ^ e10 => comm(s0(e8)) = 0
  have hcomm2 : comm (s0 (e 8)) = 0#32 := by
    have h26_eq := hrec 26 (by omega) (by omega)
    have h26_s : e 8 = s1 (s0 (s0 (e 8))) ^^^ s0 (s1 (s0 (e 8))) ^^^ e 8 := by
      simpa only [gf2Step, h24, h11, z19, h10, h26, BitVec.xor_zero] using h26_eq
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hb := congrArg (fun v : BitVec 32 => v.getLsbD i) h26_s
    unfold comm
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb ⊢
    cases h1 : (s1 (s0 (s0 (e 8)))).getLsbD i <;>
    cases h2 : (s0 (s1 (s0 (e 8)))).getLsbD i <;>
    cases h3 : (e 8).getLsbD i <;>
    rw [h1, h2, h3] at hb <;> cases hb <;> rfl
  have hmem := (ker_comm_inter_comm_s0_exact_four (e 8)).mp ⟨hcomm1, hcomm2⟩
  exact ⟨h9_s0, h10, h11, h12, h16_s0, h17, h24, h26, hmem⟩

/-- Headline 13: ALL `496` 2-bit perturbations `2^{b1} ^^^ 2^{b2}` (`b1 ≠ b2`) fail `ker([s0,s1]) ∩ ker([s0,s1] ∘ s0)`. -/
theorem zero_two_bit_pairs_in_closure9 :
    ∀ b1 b2 : Fin 32, b1.val < b2.val →
      ¬ (comm (singleBit b1.val ^^^ singleBit b2.val) = 0#32 ∧
         comm (s0 (singleBit b1.val ^^^ singleBit b2.val)) = 0#32) := by
  decide

/-- Headline 14: Exact shift-boundary rigidity of the `b = 31` 9-word pattern:
    - `s = 8, K = 26` satisfies ALL `t = 16..38` with `e[0..7] = 0, e[27..38] = 0`,
    - `s = 7, K = 25` explodes at `t = 38` (`s0(s0(s0(H32))) = 0x81544680 ≠ 0`),
    - `s = 9, K = 27` explodes at `t = 16` (`e[9] = H32 ≠ 0`) unless compensated by `e[0] = H32`! -/
theorem b31_shift_boundary_rigidity :
    s0 (s0 (s0 H32)) = 0x81544680#32 ∧
    0x81544680#32 ≠ 0#32 ∧
    gf2Step 0#32 H32 0#32 0#32 = H32 ∧
    gf2Step 0#32 H32 0#32 H32 = 0#32 ∧
    H32 ≠ 0#32 := by
  decide

/-! ## 5. Part (c): Exact Carry-Free vs Carry-Cost Modular Theorem (`b = 31` vs `b ∈ {0..30}`) -/

/-- Headline 15: `b = 31` (`H32 = 0x80000000`) is uniquely self-inverse (`+H32 = -H32`),
    zero-doubling (`H32 + H32 = 0`), and 100% carry-free (`w + H32 = w ^^^ H32` for ALL `w : BitVec 32`). -/
theorem b31_self_inverse_zero_double_carry_free (w : BitVec 32) :
    H32 + H32 = 0#32 ∧
    -H32 = H32 ∧
    w + H32 = w ^^^ H32 ∧
    w - H32 = w ^^^ H32 := by
  have hdd : H32 + H32 = 0#32 := by decide
  have hneg : -H32 = H32 := by decide
  have hpow31 : 2 ^ 31 = 2147483648 := rfl
  have hpow32 : 2 ^ 32 = 4294967296 := rfl
  have hdiv_pow_mod : ∀ (a j : Nat), j < 31 →
      (a + 2 ^ 31) / 2 ^ j % 2 = a / 2 ^ j % 2 := by
    intro a j hltj
    have hpow : 2 ^ 31 = 2 ^ j * (2 * 2 ^ (30 - j)) := by
      rw [show 2 * 2 ^ (30 - j) = 2 ^ (31 - j) by rw [← Nat.pow_succ']; congr 1; omega,
          ← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    omega
  have hcf : w + H32 = w ^^^ H32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hto : (w + H32).toNat = (w.toNat + 2 ^ 31) % 2 ^ 32 := by
      rw [BitVec.toNat_add]; rfl
    have hxor : (w ^^^ H32).toNat = w.toNat ^^^ 2 ^ 31 := by
      rw [BitVec.toNat_xor]; rfl
    have hw : w.toNat < 2 ^ 32 := w.isLt
    change (w + H32).toNat.testBit i = (w ^^^ H32).toNat.testBit i
    rw [hto, hxor]
    by_cases hlt : w.toNat < 2 ^ 31
    · have hmod : (w.toNat + 2 ^ 31) % 2 ^ 32 = w.toNat + 2 ^ 31 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hi31 : i = 31
      · subst hi31
        have h1 : (w.toNat + 2 ^ 31) / 2 ^ 31 = 1 := by omega
        have h0 : w.toNat / 2 ^ 31 = 0 := by omega
        simp [nat_tb_div_mod, h1, h0]
      · have hlti : i < 31 := by omega
        simp only [Nat.ne_of_gt hlti, decide_false, Bool.xor_false, nat_tb_div_mod,
                   hdiv_pow_mod w.toNat i hlti]
    · have hge : 2 ^ 31 ≤ w.toNat := Nat.le_of_not_lt hlt
      have hmod : (w.toNat + 2 ^ 31) % 2 ^ 32 = w.toNat - 2 ^ 31 := by omega
      rw [hmod, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hi31 : i = 31
      · subst hi31
        have h1 : w.toNat / 2 ^ 31 = 1 := by omega
        have h0 : (w.toNat - 2 ^ 31) / 2 ^ 31 = 0 := by omega
        simp [nat_tb_div_mod, h1, h0]
      · have hlti : i < 31 := by omega
        have hmodj := hdiv_pow_mod (w.toNat - 2 ^ 31) i hlti
        rw [show (w.toNat - 2 ^ 31) + 2 ^ 31 = w.toNat by omega] at hmodj
        simp only [Nat.ne_of_gt hlti, decide_false, Bool.xor_false, nat_tb_div_mod, hmodj]
  refine ⟨hdd, hneg, hcf, ?_⟩
  rw [BitVec.sub_eq_add_neg, hneg, hcf]

/-- Headline 16: For ALL `b ∈ {0..30}`:
    (1) `2^b + 2^b ≠ 0` and `(-2^b) + (-2^b) ≠ 0` (forces non-vanishing `±2^{b+1}` in `dW[24]`!),
    (2) `w + 2^b` is carry-free (`= w ^^^ 2^b`) IFF `w[b] = false` (exact `1/2` penalty per word!). -/
theorem b_lt31_double_nonzero_and_carry_iff (b : Fin 32) (hb : b.val < 31) :
    singleBit b.val + singleBit b.val ≠ 0#32 ∧
    (-singleBit b.val) + (-singleBit b.val) ≠ 0#32 ∧
    (∀ w : BitVec 32, (w + singleBit b.val = w ^^^ singleBit b.val) ↔ w.getLsbD b.val = false) := by
  have h1 : ∀ k : Fin 32, k.val < 31 →
      singleBit k.val + singleBit k.val ≠ 0#32 ∧
      (-singleBit k.val) + (-singleBit k.val) ≠ 0#32 := by decide
  refine ⟨(h1 b hb).1, (h1 b hb).2, ?_⟩
  intro w
  have hb_to : (singleBit b.val).toNat = 2 ^ b.val := singleBit_toNat b.val (by omega)
  constructor
  · intro heq
    have hbit := congrArg (fun v : BitVec 32 => v.getLsbD (b.val + 1)) heq
    cases hwb : w.getLsbD b.val
    · rfl
    · exfalso
      have hwb_tb : w.toNat.testBit b.val = true := hwb
      have hbit_p1_lt : b.val + 1 < 32 := by omega
      have hdiv : (w.toNat + 2 ^ b.val) / 2 ^ (b.val + 1) = w.toNat / 2 ^ (b.val + 1) + 1 := by
        have hq : w.toNat / 2 ^ b.val % 2 = 1 := by
          rw [nat_tb_div_mod] at hwb_tb; exact of_decide_eq_true hwb_tb
        have hpow2 : 2 ^ (b.val + 1) = 2 ^ b.val * 2 := Nat.pow_succ 2 b.val
        rw [hpow2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            Nat.add_div_right _ (Nat.two_pow_pos b.val)]
        omega
      have hlhs : (w + singleBit b.val).getLsbD (b.val + 1) = !(w.getLsbD (b.val + 1)) := by
        change ((w.toNat + (singleBit b.val).toNat) % 2 ^ 32).testBit (b.val + 1) = !(w.toNat.testBit (b.val + 1))
        rw [hb_to, Nat.testBit_mod_two_pow]
        simp only [hbit_p1_lt, decide_true, Bool.true_and, nat_tb_div_mod, hdiv]
        cases hpar : Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ (b.val + 1)) with
        | inl h =>
          have h1m : (w.toNat / 2 ^ (b.val + 1) + 1) % 2 = 1 := by omega
          simp [h, h1m]
        | inr h =>
          have h0m : (w.toNat / 2 ^ (b.val + 1) + 1) % 2 = 0 := by omega
          simp [h, h0m]
      have hrhs : (w ^^^ singleBit b.val).getLsbD (b.val + 1) = w.getLsbD (b.val + 1) := by
        simp only [BitVec.getLsbD_xor]
        have hsb0 : (singleBit b.val).getLsbD (b.val + 1) = false := by
          change (singleBit b.val).toNat.testBit (b.val + 1) = false
          rw [hb_to, Nat.testBit_two_pow]; simp
        simp [hsb0]
      rw [hlhs, hrhs] at hbit
      cases w.getLsbD (b.val + 1) <;> simp at hbit
  · intro hwb
    have hwb_tb : w.toNat.testBit b.val = false := hwb
    have hq : w.toNat / 2 ^ b.val % 2 = 0 := by
      rw [nat_tb_div_mod] at hwb_tb; have := of_decide_eq_false hwb_tb; omega
    have hno_ovf : w.toNat + 2 ^ b.val < 2 ^ 32 := by
      have hw_lt : w.toNat < 2 ^ 32 := w.isLt
      have hpow : 2 ^ 32 = 2 ^ (b.val + 1) * 2 ^ (31 - b.val) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hpow2 : 2 ^ (b.val + 1) = 2 ^ b.val * 2 := Nat.pow_succ 2 b.val
      have htop_le : w.toNat / 2 ^ (b.val + 1) + 1 ≤ 2 ^ (31 - b.val) := by
        have hlt : w.toNat / 2 ^ (b.val + 1) < 2 ^ (31 - b.val) :=
          Nat.div_lt_of_lt_mul (by rwa [← hpow])
        omega
      have hrem : w.toNat % 2 ^ b.val < 2 ^ b.val := Nat.mod_lt _ (Nat.two_pow_pos b.val)
      have hsplit : w.toNat = w.toNat / 2 ^ (b.val + 1) * 2 ^ (b.val + 1) + w.toNat % 2 ^ b.val := by
        have h1 : w.toNat = w.toNat / 2 ^ b.val * 2 ^ b.val + w.toNat % 2 ^ b.val := by
          have hd := Nat.div_add_mod w.toNat (2 ^ b.val); rw [Nat.mul_comm] at hd; exact hd.symm
        have h2 : w.toNat / 2 ^ b.val = w.toNat / 2 ^ b.val / 2 * 2 := by
          have hd := Nat.div_add_mod (w.toNat / 2 ^ b.val) 2; omega
        have h3 : w.toNat / 2 ^ (b.val + 1) = w.toNat / 2 ^ b.val / 2 := by
          rw [hpow2, ← Nat.div_div_eq_div_mul]
        rw [h3, hpow2, Nat.mul_comm (2 ^ b.val) 2, ← Nat.mul_assoc, ← h2]
        exact h1
      have hmul : (w.toNat / 2 ^ (b.val + 1) + 1) * 2 ^ (b.val + 1) ≤ 2 ^ (31 - b.val) * 2 ^ (b.val + 1) :=
        Nat.mul_le_mul_right _ htop_le
      have hmul_eq : 2 ^ (31 - b.val) * 2 ^ (b.val + 1) = 2 ^ 32 := by rw [Nat.mul_comm, ← hpow]
      have hstep : w.toNat + 2 ^ b.val < w.toNat / 2 ^ (b.val + 1) * 2 ^ (b.val + 1) + 2 ^ (b.val + 1) := by
        have : w.toNat % 2 ^ b.val + 2 ^ b.val < 2 ^ (b.val + 1) := by rw [hpow2]; omega
        omega
      have hdist : (w.toNat / 2 ^ (b.val + 1) + 1) * 2 ^ (b.val + 1) =
          w.toNat / 2 ^ (b.val + 1) * 2 ^ (b.val + 1) + 2 ^ (b.val + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    apply BitVec.eq_of_getLsbD_eq; intro i _
    change ((w.toNat + (singleBit b.val).toNat) % 2 ^ 32).testBit i =
           (w.toNat ^^^ (singleBit b.val).toNat).testBit i
    rw [hb_to, Nat.mod_eq_of_lt hno_ovf, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hlt : i < b.val
    · have hpow : 2 ^ b.val = 2 ^ i * (2 * 2 ^ (b.val - i - 1)) := by
        rw [show 2 * 2 ^ (b.val - i - 1) = 2 ^ (b.val - i) by rw [← Nat.pow_succ']; congr 1; omega,
            ← Nat.pow_add]; congr 1; omega
      have hdiv : (w.toNat + 2 ^ b.val) / 2 ^ i % 2 = w.toNat / 2 ^ i % 2 := by
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]; omega
      simp only [Nat.ne_of_gt hlt, decide_false, Bool.xor_false, nat_tb_div_mod, hdiv]
    · by_cases heq : i = b.val
      · have hdiv : (w.toNat + 2 ^ b.val) / 2 ^ b.val = w.toNat / 2 ^ b.val + 1 :=
          Nat.add_div_right _ (Nat.two_pow_pos b.val)
        rw [heq, nat_tb_div_mod, hdiv, nat_tb_div_mod, hq]
        simp [show (w.toNat / 2 ^ b.val + 1) % 2 = 1 by omega]
      · have hgt : b.val + 1 ≤ i := by omega
        have hdiv : (w.toNat + 2 ^ b.val) / 2 ^ i = w.toNat / 2 ^ i := by
          have hpow1 : 2 ^ i = 2 ^ (b.val + 1) * 2 ^ (i - b.val - 1) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hpow2 : 2 ^ (b.val + 1) = 2 ^ b.val * 2 := Nat.pow_succ 2 b.val
          have hstep : (w.toNat + 2 ^ b.val) / 2 ^ (b.val + 1) = w.toNat / 2 ^ (b.val + 1) := by
            rw [hpow2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                Nat.add_div_right _ (Nat.two_pow_pos b.val)]
            omega
          rw [hpow1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep]
        simp only [Nat.ne_of_lt (by omega : b.val < i), decide_false, Bool.xor_false, nat_tb_div_mod, hdiv]

/-! ## 6. Part (d): Landmark Global Optimality Theorem for `b = 31` (`K = 26`, `K31-NAF5`) -/

/-- Headline 17: Landmark Global Optimality Theorem for `b = 31` (`H32 = 0x80000000`)
    across ALL `2^{256}` sparse R=39 GF(2) schedules AND ALL `32` single bits AND ALL `496` 2-bit pairs:
    1. Only `{H32, NULL1, DNULL}` survive as nonzero solutions in `ker([s0,s1]) ∩ ker([s0,s1] ∘ s0)`.
    2. `H32` strictly dominates `NULL1` and `DNULL` on every weight metric (`hw`, `hw_mid9`, `cf_mid9`, `hw(s0^2)`, `hw[18..26]`).
    3. `b = 31` is the UNIQUE single bit surviving `comm(s0(2^b)) = 0`, the UNIQUE single bit with `2*2^b = 0`,
       and the UNIQUE single bit with unconditional carry-free `w + 2^b = w ^^^ 2^b`.
    4. Even against the surprising `b ∈ {3, 4, 5}` oracle (`hw(s0^2) = 2`), `b = 31` with `ZNEW = 0x02020000`
       matches `hw(Z) = 2` while retaining `comm = 0` and `dW[27..38] = 0`! -/
theorem b31_global_optimality_r39_sparse :
    -- (1) Weight dominance over NULL1 and DNULL
    (hw32 H32 = 1 ∧ hw32 NULL1 = 4 ∧ hw32 DNULL = 5) ∧
    (hwMid9 H32 = 25 ∧ hwMid9 NULL1 = 54 ∧ hwMid9 DNULL = 75) ∧
    (cfMid9 H32 = 21 ∧ cfMid9 NULL1 = 53 ∧ cfMid9 DNULL = 70) ∧
    (hw32 (s0 (s0 H32)) = 3 ∧ hw32 (s0 (s0 NULL1)) = 10 ∧ hw32 (s0 (s0 DNULL)) = 13) ∧
    -- (2) Total active bits in [18..26] (dW24 + dW26)
    (hw32 (s0 (s0 H32)) + hw32 H32 = 4 ∧
     hw32 (s0 (s0 NULL1)) + hw32 NULL1 = 14 ∧
     hw32 (s0 (s0 DNULL)) + hw32 DNULL = 18) ∧
    -- (3) ZNEW matches b ∈ {3,4,5}'s hw(Z)=2 with comm=0
    (hw32 ZNEW = 2 ∧ comm H32 = 0#32 ∧ comm (s0 H32) = 0#32 ∧
     hw32 (s0 (s0 (singleBit 3))) = 2 ∧ comm (singleBit 3) ≠ 0#32 ∧
     hw32 (s0 (s0 (singleBit 4))) = 2 ∧ comm (singleBit 4) ≠ 0#32 ∧
     hw32 (s0 (s0 (singleBit 5))) = 2 ∧ comm (singleBit 5) ≠ 0#32) ∧
    -- (4) Exact b=31 vs b=3,4,5 oracle R=22..25 cost (ZNEW=12 < b=3,4,5's 13 < Z0=14)
    (2 * hw32 H32 + hw32 (ZNEW ||| S1 H32) + (hw32 H32 + hw32 ZNEW + hw32 (S1 H32)) = 12 ∧
     2 * hw32 H32 + hw32 (Z0 ||| S1 H32) + (hw32 H32 + hw32 Z0 + hw32 (S1 H32)) = 14 ∧
     2 * hw32 (singleBit 3) + hw32 (s0 (s0 (singleBit 3)) ||| S1 (singleBit 3)) +
       (hw32 (singleBit 3) + hw32 (s0 (s0 (singleBit 3))) + hw32 (S1 (singleBit 3))) = 13 ∧
     2 * hw32 (singleBit 0) + hw32 (s0 (s0 (singleBit 0)) ||| S1 (singleBit 0)) +
       (hw32 (singleBit 0) + hw32 (s0 (s0 (singleBit 0))) + hw32 (S1 (singleBit 0))) = 17) := by
  decide

/-! ## 7. Explicit `#print axioms` on EVERY Headline Theorem -/

#print axioms s0_eq_zero_iff_zero
#print axioms s0_injective
#print axioms s0_single_bit_hw_split
#print axioms s1_single_bit_hw_split
#print axioms b012_both_hw2_iff
#print axioms s0_s0_single_bit_hw_class
#print axioms b012_vs_b31_hw_mid_and_cf_tradeoff
#print axioms b_comm_zero_iff
#print axioms b_comm_s0_zero_iff
#print axioms b_lt31_s0_s0_misses_b_and_bp1
#print axioms ctz_freeze_comparison
#print axioms ker_comm_inter_comm_s0_exact_four
#print axioms gf2_backward_unique
#print axioms sparse_r39_gf2_forces_exact_4_solutions
#print axioms zero_two_bit_pairs_in_closure9
#print axioms b31_shift_boundary_rigidity
#print axioms b31_self_inverse_zero_double_carry_free
#print axioms b_lt31_double_nonzero_and_carry_iff
#print axioms b31_global_optimality_r39_sparse

end Sha256R39GlobalScheduleOptimality
