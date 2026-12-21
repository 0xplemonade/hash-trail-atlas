/-
  Sha256ModNaf1Dw27ObstructionProofs.lean
  Pure-Kernel Lean 4 Formal Proofs for SHA-256 R=39
  `mod_naf == 1` (`dW[27] = ±2^k`, incl. `k = 31` `0x80000000` and `k < 10` 2-bit `s1`)
  and `mod_naf == 2` Algebraic Propagation, Support Obstruction & Collision-Endpoint Laws.

  Toolchain: Lean 4.35.0 pure kernel
  Invariants: 0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 ofReduceBool, 0 custom axioms.

  Explicit Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision track.
    - Lamb (@lamb356): Waves 61B–75B JointE8DP, mod_naf manifold, XOR4, 6-state Inverse-MITM.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer architecture.
-/

namespace Sha256ModNaf1Dw27Obstruction

/-! ## 1. Pure-Kernel BitVec 32 FIPS-180-4 SHA-256 Primitives (0 imports) -/

def H32 : BitVec 32 := 0x80000000#32
def Z0  : BitVec 32 := 0x06020000#32

def S0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def s0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- Popcount of a `BitVec 32`. -/
def pop32 (x : BitVec 32) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | n + 1 => go n (acc + if x.getLsbD n then 1 else 0)
  go 32 0

/-- True iff no two `1`-bits of `x` are cyclically adjacent modulo 32. -/
def noAdjCyclic32 (x : BitVec 32) : Bool :=
  (x &&& x.rotateRight 1) == 0#32

/-- Single unmodified FIPS-180-4 SHA-256 compression round state. -/
structure ShaState where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32

def shaStep (st : ShaState) (kt wt : BitVec 32) : ShaState :=
  let t1 := st.h + S1 st.e + ch32 st.e st.f st.g + kt + wt
  let t2 := S0 st.a + maj32 st.a st.b st.c
  { a := t1 + t2
  , b := st.a
  , c := st.b
  , d := st.c
  , e := st.d + t1
  , f := st.e
  , g := st.f
  , h := st.g }

/-- FIPS-180-4 message-schedule expansion predicate for index `t >= 16`. -/
def msgRec (w : Nat → BitVec 32) (t : Nat) : Prop :=
  w t = s1 (w (t - 2)) + w (t - 7) + s0 (w (t - 15)) + w (t - 16)

/-- GF(2)-linearized message-schedule expansion predicate for index `t >= 16`. -/
def msgRecGF2 (w : Nat → BitVec 32) (t : Nat) : Prop :=
  w t = s1 (w (t - 2)) ^^^ w (t - 7) ^^^ s0 (w (t - 15)) ^^^ w (t - 16)

/-- Difference `wR - wL` modulo `2^32`. -/
def dw (wL wR : Nat → BitVec 32) (t : Nat) : BitVec 32 := wR t - wL t

/-! ## 2. Basic Pure-Core BitVec 32 Helpers -/

private theorem bv32_add_neg (a : BitVec 32) : a + (-a) = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv32_sub_cancel_add (a b : BitVec 32) : (a - b) + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-b) b, bv32_add_neg, BitVec.add_zero]

private theorem bv32_add_left_cancel (a b c : BitVec 32) (h : a + b = a + c) : b = c := by
  have := congrArg (fun x => x + (-a)) h
  simpa [BitVec.add_comm a b, BitVec.add_comm a c, BitVec.add_assoc, bv32_add_neg, BitVec.add_zero] using this

private theorem bv32_sub_eq_zero_iff (a b : BitVec 32) : a - b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun x => x + b) h
    simpa [bv32_sub_cancel_add, BitVec.zero_add] using this
  · intro h; rw [h, BitVec.sub_self]

/-! ## 3. Linearity & Exact GF(2) Bijectivity of `s1` (Pure Kernel!) -/

private theorem bool_xor3_distr (a b c d e f : Bool) :
    (((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) = (((a ^^ c) ^^ e) ^^ ((b ^^ d) ^^ f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem s1_xor (x y : BitVec 32) : s1 (x ^^^ y) = s1 x ^^^ s1 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [s1, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  split <;> split <;> exact bool_xor3_distr _ _ _ _ _ _

private theorem s1_zero : s1 0#32 = 0#32 := rfl

private theorem s0_xor (x y : BitVec 32) : s0 (x ^^^ y) = s0 x ^^^ s0 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [s0, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  split <;> split <;> exact bool_xor3_distr _ _ _ _ _ _

private theorem s0_zero : s0 0#32 = 0#32 := rfl

/-- Explicit 32-column GF(2) inverse of `s1`. -/
def invS1Col : Nat → BitVec 32
  | 0  => 0x2ccfffed#32 | 1  => 0x75500037#32 | 2  => 0xeaa0006e#32 | 3  => 0x589d5570#32
  | 4  => 0xb13aaae0#32 | 5  => 0xc367ff81#32 | 6  => 0x27dd5543#32 | 7  => 0x4fbaaa86#32
  | 8  => 0xb3baaae1#32 | 9  => 0xc667ff83#32 | 10 => 0x2ddd5547#32 | 11 => 0x5bbaaa8e#32
  | 12 => 0x9bbaaaf1#32 | 13 => 0x9667ffa3#32 | 14 => 0x8ddd5507#32 | 15 => 0x9667ffa2#32
  | 16 => 0x8ddd5505#32 | 17 => 0x9667ffa6#32 | 18 => 0x8ddd550d#32 | 19 => 0x9667ffb6#32
  | 20 => 0x8ddd552d#32 | 21 => 0x9667fff6#32 | 22 => 0x8ddd55ad#32 | 23 => 0x9667fef6#32
  | 24 => 0x8ddd57ad#32 | 25 => 0xbaa8051b#32 | 26 => 0xf88d5f9a#32 | 27 => 0x50081575#32
  | 28 => 0xa0102aea#32 | 29 => 0xe132ff95#32 | 30 => 0x6377556b#32 | 31 => 0xc6eeaad6#32
  | _  => 0#32

private def invS1Go (y : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 => invS1Go y n ^^^ (if y.getLsbD n then invS1Col n else 0#32)

def invS1 (y : BitVec 32) : BitVec 32 := invS1Go y 32

/-- Pure-core helper: prove `∀ i < 32, P i` without Mathlib's `interval_cases`. -/
private theorem all_lt32 (P : Nat → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) :
    ∀ i, i < 32 → P i := by
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20 | 21 => exact h21 | 22 => exact h22 | 23 => exact h23
  | 24 => exact h24 | 25 => exact h25 | 26 => exact h26 | 27 => exact h27
  | 28 => exact h28 | 29 => exact h29 | 30 => exact h30 | 31 => exact h31
  | n + 32 => omega

private theorem invS1Go_xor (x y : BitVec 32) (n : Nat) :
    invS1Go (x ^^^ y) n = invS1Go x n ^^^ invS1Go y n := by
  induction n with
  | zero => simp [invS1Go]
  | succ k ih =>
    simp only [invS1Go, ih, BitVec.getLsbD_xor]
    cases x.getLsbD k <;> cases y.getLsbD k <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
      simp only [BitVec.getLsbD_xor, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
                 Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_zero] <;>
      cases (invS1Go x k).getLsbD i <;> cases (invS1Go y k).getLsbD i <;>
      cases (invS1Col k).getLsbD i <;> rfl

private theorem invS1_xor (x y : BitVec 32) : invS1 (x ^^^ y) = invS1 x ^^^ invS1 y :=
  invS1Go_xor x y 32

private theorem invS1_zero : invS1 0#32 = 0#32 := rfl

private theorem invS1_s1_basis : ∀ i, i < 32 → invS1 (s1 (1#32 <<< i)) = 1#32 <<< i :=
  all_lt32 (fun i => invS1 (s1 (1#32 <<< i)) = 1#32 <<< i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def prefixMask (x : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 => prefixMask x n ^^^ (if x.getLsbD n then (1#32 <<< n) else 0#32)

private theorem prefixMask_getLsbD (x : BitVec 32) (n j : Nat) (hj : j < 32) :
    (prefixMask x n).getLsbD j = (decide (j < n) && x.getLsbD j) := by
  induction n with
  | zero => simp [prefixMask]
  | succ k ih =>
    simp only [prefixMask, BitVec.getLsbD_xor, ih]
    by_cases hjk : j = k
    · subst hjk
      simp only [Nat.lt_irrefl, decide_false, Bool.false_and,
                 Nat.lt_succ_self, decide_true, Bool.true_and, Bool.false_xor]
      cases hx : x.getLsbD j with
      | false => simp [BitVec.getLsbD_zero]
      | true => simp [hj]
    · have hlt : decide (j < k + 1) = decide (j < k) := by
        by_cases h : j < k
        · simp [h, Nat.lt_trans h (Nat.lt_succ_self k)]
        · have h' : ¬ (j < k + 1) := by omega
          simp [h, h']
      rw [hlt]
      cases hx : x.getLsbD k with
      | false => simp [BitVec.getLsbD_zero]
      | true =>
        simp only [ite_true, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
        by_cases hlt' : j < k
        · simp [hlt']
        · have hge : k ≤ j := Nat.le_of_not_lt hlt'
          have hpos : 0 < j - k := by omega
          have h1 : (1#32 : BitVec 32).getLsbD (j - k) = false := by
            have hd : (1 : Nat).testBit (j - k) = false := by
              cases hk' : j - k with
              | zero => omega
              | succ m =>
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
                have hzero : 1 / (2 ^ m * 2) = 0 := by
                  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                  exact Nat.div_eq_of_lt (by omega)
                simp [hzero]
            exact hd
          simp [h1]

private theorem prefixMask_32 (x : BitVec 32) : prefixMask x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [prefixMask_getLsbD x 32 j hj, decide_eq_true hj, Bool.true_and]

private theorem invS1_s1_prefix (x : BitVec 32) (n : Nat) (hn : n ≤ 32) :
    invS1 (s1 (prefixMask x n)) = prefixMask x n := by
  induction n with
  | zero => simp [prefixMask, s1_zero, invS1_zero]
  | succ k ih =>
    simp only [prefixMask, s1_xor, invS1_xor, ih (by omega)]
    cases hx : x.getLsbD k with
    | false => simp [s1_zero, invS1_zero]
    | true => simp [invS1_s1_basis k (by omega)]

/-- Headline Theorem 1: `invS1` is a left inverse to `s1` on ALL `2^32` words. -/
theorem invS1_s1 (x : BitVec 32) : invS1 (s1 x) = x := by
  have := invS1_s1_prefix x 32 (Nat.le_refl 32)
  rwa [prefixMask_32] at this

/-- Headline Theorem 2: `s1` is unconditionally injective (hence bijective) on `BitVec 32`. -/
theorem s1_injective (x y : BitVec 32) (h : s1 x = s1 y) : x = y := by
  have := congrArg invS1 h
  rwa [invS1_s1, invS1_s1] at this

private theorem s1_diff_ne_zero (x y : BitVec 32) (hxy : x ≠ y) : s1 y - s1 x ≠ 0#32 := by
  intro hz
  have heq : s1 y = s1 x := (bv32_sub_eq_zero_iff (s1 y) (s1 x)).mp hz
  exact hxy (s1_injective x y heq.symm)

/-! ## 4. Single-Bit `s1` Split, `k = 31` Zero-Carry, & `dW[36] ≡ 0 (mod 2^13)` -/

/-- Headline Theorem 3: Exact Hamming weight split of `s1(2^k)` across all `k < 32`:
    `hw = 2` for `k < 10` (`>> 10` shifts out), `hw = 3` for `10 ≤ k < 32`. -/
theorem s1_single_bit_hw_split : ∀ k, k < 32 →
    pop32 (s1 (1#32 <<< k)) = (if k < 10 then 2 else 3) :=
  all_lt32 (fun k => pop32 (s1 (1#32 <<< k)) = (if k < 10 then 2 else 3))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact `s1` iteration chain for `k = 31` (`0x80000000`). -/
theorem k31_s1_chain :
    s1 H32 = 0x00205000#32 ∧
    s1 (s1 H32) = 0x22000800#32 ∧
    s1 (s1 (s1 H32)) = 0x05089542#32 ∧
    s1 (s1 (s1 (s1 H32))) = 0x58080000#32 ∧
    s1 (s1 (s1 (s1 (s1 H32)))) = 0x00162505#32 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Headline Theorem 4: For `k = 31` (`H32 = 0x80000000`), addition and subtraction equal XOR
    unconditionally (zero carry!), and `s1(w + H32) ^^^ s1(w) = 0x00205000` for ALL `w`. -/
theorem k31_zero_carry_exact (w : BitVec 32) :
    w + H32 = w ^^^ H32 ∧
    w - H32 = w + H32 ∧
    s1 (w + H32) ^^^ s1 w = 0x00205000#32 := by
  have hadd : w + H32 = w ^^^ H32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hw : w.toNat < 4294967296 := w.isLt
    have hto : (w + H32).toNat = (w.toNat + 2147483648) % 4294967296 := by
      rw [BitVec.toNat_add]; rfl
    have htx : (w ^^^ H32).toNat = w.toNat ^^^ 2147483648 := by
      rw [BitVec.toNat_xor]; rfl
    change (w + H32).toNat.testBit i = (w ^^^ H32).toNat.testBit i
    rw [hto, htx]
    generalize w.toNat = n at hw ⊢
    by_cases h31 : i = 31
    · subst h31
      rw [Nat.testBit_xor, show (2147483648 : Nat).testBit 31 = true from rfl]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      by_cases hge : n ≥ 2147483648
      · have hq1 : n / 2 ^ 31 = 1 := by omega
        have hq2 : (n + 2147483648) % 4294967296 / 2 ^ 31 = 0 := by omega
        simp [hq1, hq2]
      · have hq1 : n / 2 ^ 31 = 0 := by omega
        have hq2 : (n + 2147483648) % 4294967296 / 2 ^ 31 = 1 := by omega
        simp [hq1, hq2]
    · have hlt : i < 31 := by omega
      rw [Nat.testBit_xor]
      have h0 : (2147483648 : Nat).testBit i = false := by
        rw [show (2147483648 : Nat) = 2 ^ 31 by rfl, Nat.testBit_two_pow]
        exact decide_eq_false (by omega)
      rw [h0, Bool.xor_false]
      have hmod : ((n + 2147483648) % 4294967296) % 2 ^ 31 = n % 2 ^ 31 := by
        change ((n + 2147483648) % 4294967296) % 2147483648 = n % 2147483648
        omega
      have htm := congrArg (fun m => m.testBit i) hmod
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htm
      simpa [hlt] using htm
  have hsub : w - H32 = w + H32 := by
    have hneg : -H32 = H32 := by rfl
    rw [BitVec.sub_eq_add_neg, hneg]
  have hs1 : s1 (w + H32) ^^^ s1 w = 0x00205000#32 := by
    rw [hadd, s1_xor, BitVec.xor_comm (s1 w), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rfl
  exact ⟨hadd, hsub, hs1⟩

private theorem mask_00205000_low12 : ∀ j, j < 12 → (0x00205000#32 : BitVec 32).getLsbD j = false :=
  fun j hj => by
    change (0x00205000 : Nat).testBit j = false
    have h1 : ((0x00205000 : Nat) % 2 ^ 12).testBit j = (0x00205000 : Nat).testBit j := by
      rw [Nat.testBit_mod_two_pow]; simp [hj]
    rw [← h1, show (0x00205000 : Nat) % 2 ^ 12 = 0 from rfl, Nat.zero_testBit]

private theorem ds1_H32_mod8192 (w : BitVec 32) :
    (s1 (w + H32) - s1 w).toNat % 8192 = 4096 := by
  have hx := (k31_zero_carry_exact w).2.2
  have ha := (s1 (w + H32)).isLt
  have hb := (s1 w).isLt
  have hlo : (s1 w).toNat % 4096 = (s1 (w + H32)).toNat % 4096 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (4096 : Nat) = 2 ^ 12 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 12
    · simp only [hi, decide_true, Bool.true_and]
      have hbi := congrArg (fun z : BitVec 32 => z.getLsbD i) hx
      simp only [BitVec.getLsbD_xor] at hbi
      rw [mask_00205000_low12 i hi] at hbi
      have : (s1 (w + H32)).getLsbD i = (s1 w).getLsbD i := by
        cases h1 : (s1 (w + H32)).getLsbD i <;> cases h2 : (s1 w).getLsbD i <;> simp [h1, h2] at hbi ⊢
      exact this.symm
    · simp [hi]
  have hpa : (s1 (w + H32)).toNat / 4096 % 2 ≠ (s1 w).toNat / 4096 % 2 := by
    have hbi := congrArg (fun z : BitVec 32 => z.getLsbD 12) hx
    simp only [BitVec.getLsbD_xor] at hbi
    have h1 : (0x00205000#32 : BitVec 32).getLsbD 12 = true := rfl
    rw [h1] at hbi
    have hne : (s1 (w + H32)).toNat.testBit 12 ≠ (s1 w).toNat.testBit 12 := by
      change (s1 (w + H32)).getLsbD 12 ≠ (s1 w).getLsbD 12
      intro heq
      rw [heq, Bool.xor_self] at hbi
      exact Bool.false_ne_true hbi
    intro heq
    apply hne
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    simp [heq]
  have hdiff_nat : (s1 (w + H32) - s1 w).toNat = (4294967296 - (s1 w).toNat + (s1 (w + H32)).toNat) % 4294967296 := by
    rw [BitVec.toNat_sub]
  rw [hdiff_nat]
  generalize (s1 (w + H32)).toNat = a at ha hlo hpa ⊢
  generalize (s1 w).toNat = b at hb hlo hpa ⊢
  omega

/-- Headline Theorem 5: For `k = 31` (`dW[27] = dW[34] = H32`), `dW[36] = ds1(W[34]) + dW[29]`
    is unconditionally divisible by `2^13 = 8192` (`dW[36] &&& 0x1fff = 0`) for ALL `w27, w34`. -/
theorem case1b_k31_dw36_mult_8192 (w27 w34 : BitVec 32) :
    ((s1 (w34 + H32) - s1 w34) + (s1 (w27 + H32) - s1 w27)) &&& 0x00001fff#32 = 0#32 := by
  have hm1 := ds1_H32_mod8192 w34
  have hm2 := ds1_H32_mod8192 w27
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add]
  change (((s1 (w34 + H32) - s1 w34).toNat + (s1 (w27 + H32) - s1 w27).toNat) % 4294967296 &&& 8191) = 0
  rw [show (8191 : Nat) = 2 ^ 13 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  generalize (s1 (w34 + H32) - s1 w34).toNat = x at hm1 ⊢
  generalize (s1 (w27 + H32) - s1 w27).toNat = y at hm2 ⊢
  omega

/-! ## 5. Unconditional Message-Schedule Explosion Theorems (Case 1 & Case 1b) -/

private theorem dw_rec (wL wR : Nat → BitVec 32) (t : Nat)
    (hL : msgRec wL t) (hR : msgRec wR t) :
    dw wL wR t = (s1 (wR (t - 2)) - s1 (wL (t - 2))) + dw wL wR (t - 7) +
                 (s0 (wR (t - 15)) - s0 (wL (t - 15))) + dw wL wR (t - 16) := by
  simp only [dw]
  rw [hL, hR]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- Headline Theorem 6 (Mechanism 1 — `mod_naf ∈ {1, 2}` hits):
    Whenever `dW[18] ≠ 0` (covering ALL `±2^k` and `±2^k1 ± 2^k2`!), under the standard `b=31`
    schedule (`dW[4..7]=dW[13]=dW[15]=dW[23]=0`, `ds0(W[10]) = -dW[9]`), unmodified FIPS-180-4
    UNCONDITIONALLY forces `dW[20] ≠ 0`, `dW[22] ≠ 0`, and `dW[25] = dW[18] ≠ 0`
    regardless of carries! -/
theorem case1_dw18_nonzero_explodes_w20_w22_w25
    (wL wR : Nat → BitVec 32)
    (hmL20 : msgRec wL 20) (hmR20 : msgRec wR 20)
    (hmL22 : msgRec wL 22) (hmR22 : msgRec wR 22)
    (hmL25 : msgRec wL 25) (hmR25 : msgRec wR 25)
    (hd4 : dw wL wR 4 = 0#32) (hd5 : dw wL wR 5 = 0#32)
    (hd6 : dw wL wR 6 = 0#32) (hd7 : dw wL wR 7 = 0#32)
    (hd13 : dw wL wR 13 = 0#32) (hd15 : dw wL wR 15 = 0#32)
    (hd23 : dw wL wR 23 = 0#32)
    (hds0_10 : s0 (wR 10) - s0 (wL 10) = -dw wL wR 9)
    (hd18 : dw wL wR 18 ≠ 0#32) :
    dw wL wR 20 ≠ 0#32 ∧ dw wL wR 22 ≠ 0#32 ∧
    dw wL wR 25 = dw wL wR 18 ∧ dw wL wR 25 ≠ 0#32 := by
  have heq4 : wR 4 = wL 4 := (bv32_sub_eq_zero_iff _ _).mp hd4
  have heq5 : wR 5 = wL 5 := (bv32_sub_eq_zero_iff _ _).mp hd5
  have heq6 : wR 6 = wL 6 := (bv32_sub_eq_zero_iff _ _).mp hd6
  have heq7 : wR 7 = wL 7 := (bv32_sub_eq_zero_iff _ _).mp hd7
  have hw20 : dw wL wR 20 = s1 (wR 18) - s1 (wL 18) := by
    have h := dw_rec wL wR 20 hmL20 hmR20
    simpa [heq5, hd13, hd4] using h
  have h18ne : wL 18 ≠ wR 18 := fun heq => hd18 ((bv32_sub_eq_zero_iff _ _).mpr heq.symm)
  have hd20 : dw wL wR 20 ≠ 0#32 := by
    rw [hw20]; exact s1_diff_ne_zero (wL 18) (wR 18) h18ne
  have hw22 : dw wL wR 22 = s1 (wR 20) - s1 (wL 20) := by
    have h := dw_rec wL wR 22 hmL22 hmR22
    simpa [heq7, hd15, hd6] using h
  have h20ne : wL 20 ≠ wR 20 := fun heq => hd20 ((bv32_sub_eq_zero_iff _ _).mpr heq.symm)
  have hd22 : dw wL wR 22 ≠ 0#32 := by
    rw [hw22]; exact s1_diff_ne_zero (wL 20) (wR 20) h20ne
  have hw25 : dw wL wR 25 = dw wL wR 18 := by
    have h := dw_rec wL wR 25 hmL25 hmR25
    simp only [hds0_10] at h
    have hcancel : (s1 (wR 23) - s1 (wL 23)) = 0#32 := by
      have : wR 23 = wL 23 := (bv32_sub_eq_zero_iff _ _).mp hd23
      rw [this, BitVec.sub_self]
    rw [hcancel, BitVec.zero_add] at h
    rw [h, BitVec.add_assoc, BitVec.add_comm (-dw wL wR 9) (dw wL wR 9), bv32_add_neg, BitVec.add_zero]
  exact ⟨hd20, hd22, hw25, by rwa [hw25]⟩

/-- Count of nonzero `dW[t]` words in `t ∈ [27..38]`. -/
def nzCount27_38 (wL wR : Nat → BitVec 32) : Nat :=
  (if dw wL wR 27 != 0#32 then 1 else 0) + (if dw wL wR 28 != 0#32 then 1 else 0) +
  (if dw wL wR 29 != 0#32 then 1 else 0) + (if dw wL wR 30 != 0#32 then 1 else 0) +
  (if dw wL wR 31 != 0#32 then 1 else 0) + (if dw wL wR 32 != 0#32 then 1 else 0) +
  (if dw wL wR 33 != 0#32 then 1 else 0) + (if dw wL wR 34 != 0#32 then 1 else 0) +
  (if dw wL wR 35 != 0#32 then 1 else 0) + (if dw wL wR 36 != 0#32 then 1 else 0) +
  (if dw wL wR 37 != 0#32 then 1 else 0) + (if dw wL wR 38 != 0#32 then 1 else 0)

/-- Headline Theorem 7 (Mechanism 1b — Isolated `dW[27] ≠ 0`, `b=31` baseline `W[13..26]`):
    Unconditionally forces `{27, 29, 31, 33, 34, 35, 37}` nonzero AND `(36 ≠ 0 ∨ 38 ≠ 0)`
    (with `dW[36] = 0 → dW[38] = dW[31] ≠ 0`), hence **≥ 8 of 12** words in `W[27..38]`
    are nonzero for ALL `wL, wR` and ALL carry patterns! -/
theorem case1b_dw27_nonzero_forces_8_active_words
    (wL wR : Nat → BitVec 32)
    (hmL : ∀ t, 29 ≤ t → t ≤ 38 → msgRec wL t)
    (hmR : ∀ t, 29 ≤ t → t ≤ 38 → msgRec wR t)
    (hd13 : dw wL wR 13 = 0#32) (hd14 : dw wL wR 14 = 0#32) (hd15 : dw wL wR 15 = 0#32)
    (hd18 : dw wL wR 18 = 0#32) (hd19 : dw wL wR 19 = 0#32) (hd20 : dw wL wR 20 = 0#32)
    (hd21 : dw wL wR 21 = 0#32) (hd22 : dw wL wR 22 = 0#32) (hd23 : dw wL wR 23 = 0#32)
    (hd28 : dw wL wR 28 = 0#32) (hd30 : dw wL wR 30 = 0#32) (hd32 : dw wL wR 32 = 0#32)
    (h_c31 : dw wL wR 24 + (s0 (wR 16) - s0 (wL 16)) = 0#32)
    (h_c33 : dw wL wR 26 + dw wL wR 17 = 0#32)
    (hd27 : dw wL wR 27 ≠ 0#32) :
    dw wL wR 29 ≠ 0#32 ∧
    dw wL wR 31 ≠ 0#32 ∧
    dw wL wR 33 ≠ 0#32 ∧
    dw wL wR 34 = dw wL wR 27 ∧
    dw wL wR 34 ≠ 0#32 ∧
    dw wL wR 35 ≠ 0#32 ∧
    dw wL wR 37 ≠ 0#32 ∧
    (dw wL wR 36 = 0#32 → dw wL wR 38 = dw wL wR 31 ∧ dw wL wR 38 ≠ 0#32) ∧
    (dw wL wR 36 ≠ 0#32 ∨ dw wL wR 38 ≠ 0#32) ∧
    nzCount27_38 wL wR ≥ 8 := by
  have hz : ∀ t, dw wL wR t = 0#32 → wR t = wL t := fun t h => (bv32_sub_eq_zero_iff _ _).mp h
  have hstep : ∀ t, 29 ≤ t → t ≤ 38 →
      dw wL wR t = (s1 (wR (t - 2)) - s1 (wL (t - 2))) + dw wL wR (t - 7) +
                   (s0 (wR (t - 15)) - s0 (wL (t - 15))) + dw wL wR (t - 16) :=
    fun t h1 h2 => dw_rec wL wR t (hmL t h1 h2) (hmR t h1 h2)
  have ne_of_dw : ∀ t, dw wL wR t ≠ 0#32 → wL t ≠ wR t :=
    fun t h heq => h ((bv32_sub_eq_zero_iff _ _).mpr heq.symm)
  have hw29 : dw wL wR 29 = s1 (wR 27) - s1 (wL 27) := by
    have h := hstep 29 (by omega) (by omega)
    simpa [hz 14 hd14, hd22, hd13] using h
  have hd29 : dw wL wR 29 ≠ 0#32 := by rw [hw29]; exact s1_diff_ne_zero _ _ (ne_of_dw 27 hd27)
  have hw31 : dw wL wR 31 = s1 (wR 29) - s1 (wL 29) := by
    have h := hstep 31 (by omega) (by omega)
    simp only [hd15, BitVec.add_zero] at h
    rw [h, BitVec.add_assoc, h_c31, BitVec.add_zero]
  have hd31 : dw wL wR 31 ≠ 0#32 := by rw [hw31]; exact s1_diff_ne_zero _ _ (ne_of_dw 29 hd29)
  have hw33 : dw wL wR 33 = s1 (wR 31) - s1 (wL 31) := by
    have h := hstep 33 (by omega) (by omega)
    simp only [hz 18 hd18, BitVec.sub_self, BitVec.add_zero] at h
    rw [h, BitVec.add_assoc, h_c33, BitVec.add_zero]
  have hd33 : dw wL wR 33 ≠ 0#32 := by rw [hw33]; exact s1_diff_ne_zero _ _ (ne_of_dw 31 hd31)
  have hw34 : dw wL wR 34 = dw wL wR 27 := by
    have h := hstep 34 (by omega) (by omega)
    simpa [hz 32 hd32, hz 19 hd19, hd18] using h
  have hd34 : dw wL wR 34 ≠ 0#32 := by rwa [hw34]
  have hw35 : dw wL wR 35 = s1 (wR 33) - s1 (wL 33) := by
    have h := hstep 35 (by omega) (by omega)
    simpa [hz 20 hd20, hd28, hd19] using h
  have hd35 : dw wL wR 35 ≠ 0#32 := by rw [hw35]; exact s1_diff_ne_zero _ _ (ne_of_dw 33 hd33)
  have hw37 : dw wL wR 37 = s1 (wR 35) - s1 (wL 35) := by
    have h := hstep 37 (by omega) (by omega)
    simpa [hz 22 hd22, hd30, hd21] using h
  have hd37 : dw wL wR 37 ≠ 0#32 := by rw [hw37]; exact s1_diff_ne_zero _ _ (ne_of_dw 35 hd35)
  have hw38 : dw wL wR 38 = (s1 (wR 36) - s1 (wL 36)) + dw wL wR 31 := by
    have h := hstep 38 (by omega) (by omega)
    simpa [hz 23 hd23, hd22] using h
  have h36_imp : dw wL wR 36 = 0#32 → dw wL wR 38 = dw wL wR 31 ∧ dw wL wR 38 ≠ 0#32 := by
    intro h36
    have heq38 : dw wL wR 38 = dw wL wR 31 := by
      simpa [hz 36 h36] using hw38
    exact ⟨heq38, by rwa [heq38]⟩
  have h36_or_38 : dw wL wR 36 ≠ 0#32 ∨ dw wL wR 38 ≠ 0#32 := by
    by_cases h36 : dw wL wR 36 = 0#32
    · exact Or.inr (h36_imp h36).2
    · exact Or.inl h36
  have hcnt : nzCount27_38 wL wR ≥ 8 := by
    have b_ne : ∀ t, dw wL wR t ≠ 0#32 → (if (dw wL wR t != 0#32) = true then 1 else 0) = 1 := by
      intro t h; simp [bne_iff_ne, h]
    unfold nzCount27_38
    rw [b_ne 27 hd27, b_ne 29 hd29, b_ne 31 hd31, b_ne 33 hd33, b_ne 34 hd34, b_ne 35 hd35, b_ne 37 hd37]
    cases h36_or_38 with
    | inl h36 => rw [b_ne 36 h36]; omega
    | inr h38 => rw [b_ne 38 h38]; omega
  exact ⟨hd29, hd31, hd33, hw34, hd34, hd35, hd37, h36_imp, h36_or_38, hcnt⟩

/-! ## 6. Exact `R=27..38` Collision-Endpoint Identities (Unmodified FIPS-180-4!) -/

/-- Run `n` consecutive unmodified FIPS-180-4 rounds starting at round index `base`. -/
def shaRun (s0 : ShaState) (K W : Nat → BitVec 32) (base : Nat) : Nat → ShaState
  | 0 => s0
  | n + 1 => shaStep (shaRun s0 K W base n) (K (base + n)) (W (base + n))

private theorem bv32_add_right_cancel (a b c : BitVec 32) (h : a + c = b + c) : a = b :=
  bv32_add_left_cancel c a b (by rwa [BitVec.add_comm c a, BitVec.add_comm c b])

private theorem bv32_sub_cancel_right (a b c : BitVec 32) : (a + c) - (b + c) = a - b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  have hz : c + -c = 0#32 := bv32_add_neg c
  calc a + c + (-b + -c) = (a + -b) + (c + -c) := by ac_rfl
    _ = a + -b := by rw [hz, BitVec.add_zero]

private theorem bv32_sub_cancel_left (c a b : BitVec 32) : (c + a) - (c + b) = a - b := by
  rw [BitVec.add_comm c a, BitVec.add_comm c b]; exact bv32_sub_cancel_right a b c

private theorem bv32_sub_add_cancel_eq (a b c d : BitVec 32) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem bv32_eq_neg_sub_of_add_eq (a b c d : BitVec 32) (h : a + b = c + d) :
    a - c = -(b - d) := by
  have hs : (a + b) - (c + d) = 0#32 := by rw [h, BitVec.sub_self]
  rw [bv32_sub_add_cancel_eq] at hs
  have := congrArg (fun x => x + -(b - d)) hs
  simpa [BitVec.add_assoc, bv32_add_neg, BitVec.add_zero, BitVec.zero_add] using this

/-- Headline Theorem 8: Any 12-round SHA-256 transition from `State[26]_L = State[26]_R`
    to `State[39]_L = State[39]_R` (unmodified FIPS-180-4) unconditionally satisfies:
    1. `dA[27] = dW[27]` and `dE[27] = dW[27]`,
    2. `dA[31..38] = 0` and `dE[35..38] = 0`,
    3. **`dE[34] = -dW[38]` and `dA[30] = -dW[38]`**,
    4. `dE[33] + dCh(E36,E35,E34) + dW[37] = 0`,
    5. `dE[32] + dCh(E35,E34,E33) + dW[36] = 0`,
    6. **`dA[28] = dE[32] + dMaj(A31, A30, A29)`**. -/
theorem r27_38_collision_endpoint_laws
    (s26 : ShaState)
    (K W_L W_R : Nat → BitVec 32)
    (hcoll : shaRun s26 K W_L 27 12 = shaRun s26 K W_R 27 12) :
    let sL := shaRun s26 K W_L 27
    let sR := shaRun s26 K W_R 27
    let dA := fun t => (sR t).a - (sL t).a
    let dE := fun t => (sR t).e - (sL t).e
    dA 1 = W_R 27 - W_L 27 ∧
    dE 1 = W_R 27 - W_L 27 ∧
    dA 8 = 0#32 ∧ dA 7 = 0#32 ∧ dA 6 = 0#32 ∧ dA 5 = 0#32 ∧
    dE 8 = -(W_R 38 - W_L 38) ∧
    dA 4 = -(W_R 38 - W_L 38) ∧
    dE 7 + (ch32 (sR 10).e (sR 9).e (sR 8).e - ch32 (sL 10).e (sL 9).e (sL 8).e) + (W_R 37 - W_L 37) = 0#32 ∧
    dE 6 + (ch32 (sR 9).e (sR 8).e (sR 7).e - ch32 (sL 9).e (sL 8).e (sL 7).e) + (W_R 36 - W_L 36) = 0#32 ∧
    dA 2 = dE 6 + (maj32 (sR 5).a (sR 4).a (sR 3).a - maj32 (sL 5).a (sL 4).a (sL 3).a) := by
  intro sL sR dA dE
  have hdA1 : dA 1 = W_R 27 - W_L 27 := by
    change ((s26.h + S1 s26.e + ch32 s26.e s26.f s26.g + K 27 + W_R 27) + (S0 s26.a + maj32 s26.a s26.b s26.c)) -
           ((s26.h + S1 s26.e + ch32 s26.e s26.f s26.g + K 27 + W_L 27) + (S0 s26.a + maj32 s26.a s26.b s26.c)) = W_R 27 - W_L 27
    rw [bv32_sub_cancel_right, bv32_sub_cancel_left]
  have hdE1 : dE 1 = W_R 27 - W_L 27 := by
    change (s26.d + (s26.h + S1 s26.e + ch32 s26.e s26.f s26.g + K 27 + W_R 27)) -
           (s26.d + (s26.h + S1 s26.e + ch32 s26.e s26.f s26.g + K 27 + W_L 27)) = W_R 27 - W_L 27
    rw [bv32_sub_cancel_left, bv32_sub_cancel_left]
  have ha12 : (sR 12).a = (sL 12).a := (congrArg ShaState.a hcoll).symm
  have ha11 : (sR 11).a = (sL 11).a := by
    have := (congrArg ShaState.b hcoll).symm; simpa [sL, sR, shaRun, shaStep] using this
  have ha10 : (sR 10).a = (sL 10).a := by
    have := (congrArg ShaState.c hcoll).symm; simpa [sL, sR, shaRun, shaStep] using this
  have ha9  : (sR 9).a  = (sL 9).a  := by
    have := (congrArg ShaState.d hcoll).symm; simpa [sL, sR, shaRun, shaStep] using this
  have he12 : (sR 12).e = (sL 12).e := (congrArg ShaState.e hcoll).symm
  have he11 : (sR 11).e = (sL 11).e := by
    have := (congrArg ShaState.f hcoll).symm; simpa [sL, sR, shaRun, shaStep] using this
  have he10 : (sR 10).e = (sL 10).e := by
    have := (congrArg ShaState.g hcoll).symm; simpa [sL, sR, shaRun, shaStep] using this
  have he9  : (sR 9).e  = (sL 9).e  := by
    have := (congrArg ShaState.h hcoll).symm; simpa [sL, sR, shaRun, shaStep] using this
  have hback : ∀ n, (sR (n + 1)).a = (sL (n + 1)).a →
      (sR n).a = (sL n).a → (sR n).b = (sL n).b → (sR n).c = (sL n).c →
      (sR (n + 1)).e = (sL (n + 1)).e →
      ((sR n).h + S1 (sR n).e + ch32 (sR n).e (sR n).f (sR n).g + K (27 + n) + W_R (27 + n) =
       (sL n).h + S1 (sL n).e + ch32 (sL n).e (sL n).f (sL n).g + K (27 + n) + W_L (27 + n)) ∧
      (sR n).d = (sL n).d := by
    intro n han1 ha hb hc hen1
    have ht1 : (sR n).h + S1 (sR n).e + ch32 (sR n).e (sR n).f (sR n).g + K (27 + n) + W_R (27 + n) =
               (sL n).h + S1 (sL n).e + ch32 (sL n).e (sL n).f (sL n).g + K (27 + n) + W_L (27 + n) := by
      have h' : ((sR n).h + S1 (sR n).e + ch32 (sR n).e (sR n).f (sR n).g + K (27 + n) + W_R (27 + n)) +
                (S0 (sR n).a + maj32 (sR n).a (sR n).b (sR n).c) =
                ((sL n).h + S1 (sL n).e + ch32 (sL n).e (sL n).f (sL n).g + K (27 + n) + W_L (27 + n)) +
                (S0 (sL n).a + maj32 (sL n).a (sL n).b (sL n).c) := han1
      rw [ha, hb, hc] at h'
      exact bv32_add_right_cancel _ _ _ h'
    have hd' : (sR n).d = (sL n).d := by
      have he' : (sR n).d + ((sR n).h + S1 (sR n).e + ch32 (sR n).e (sR n).f (sR n).g + K (27 + n) + W_R (27 + n)) =
                 (sL n).d + ((sL n).h + S1 (sL n).e + ch32 (sL n).e (sL n).f (sL n).g + K (27 + n) + W_L (27 + n)) := hen1
      rw [ht1] at he'
      exact bv32_add_right_cancel _ _ _ he'
    exact ⟨ht1, hd'⟩
  have ⟨ht1_11, hd11⟩ := hback 11 ha12 ha11 (by simpa [sL, sR, shaRun, shaStep] using ha10) (by simpa [sL, sR, shaRun, shaStep] using ha9) he12
  have ha8 : (sR 8).a = (sL 8).a := by simpa [sL, sR, shaRun, shaStep] using hd11
  have ⟨ht1_10, hd10⟩ := hback 10 ha11 ha10 (by simpa [sL, sR, shaRun, shaStep] using ha9) (by simpa [sL, sR, shaRun, shaStep] using ha8) he11
  have ha7 : (sR 7).a = (sL 7).a := by simpa [sL, sR, shaRun, shaStep] using hd10
  have ⟨ht1_9, hd9⟩ := hback 9 ha10 ha9 (by simpa [sL, sR, shaRun, shaStep] using ha8) (by simpa [sL, sR, shaRun, shaStep] using ha7) he10
  have ha6 : (sR 6).a = (sL 6).a := by simpa [sL, sR, shaRun, shaStep] using hd9
  have ⟨_, hd8⟩ := hback 8 ha9 ha8 (by simpa [sL, sR, shaRun, shaStep] using ha7) (by simpa [sL, sR, shaRun, shaStep] using ha6) he9
  have ha5 : (sR 5).a = (sL 5).a := by simpa [sL, sR, shaRun, shaStep] using hd8
  have hdE8 : dE 8 = -(W_R 38 - W_L 38) := by
    have h' : (sR 8).e + S1 (sR 11).e + ch32 (sR 11).e (sR 10).e (sR 9).e + K 38 + W_R 38 =
              (sL 8).e + S1 (sL 11).e + ch32 (sL 11).e (sL 10).e (sL 9).e + K 38 + W_L 38 := by
      simpa [sL, sR, shaRun, shaStep] using ht1_11
    rw [he11, he10, he9] at h'
    have hsum : (sR 8).e + W_R 38 = (sL 8).e + W_L 38 := by
      apply bv32_add_right_cancel _ _ (S1 (sL 11).e + ch32 (sL 11).e (sL 10).e (sL 9).e + K 38)
      calc (sR 8).e + W_R 38 + (S1 (sL 11).e + ch32 (sL 11).e (sL 10).e (sL 9).e + K 38)
          = (sR 8).e + S1 (sL 11).e + ch32 (sL 11).e (sL 10).e (sL 9).e + K 38 + W_R 38 := by ac_rfl
        _ = (sL 8).e + S1 (sL 11).e + ch32 (sL 11).e (sL 10).e (sL 9).e + K 38 + W_L 38 := h'
        _ = (sL 8).e + W_L 38 + (S1 (sL 11).e + ch32 (sL 11).e (sL 10).e (sL 9).e + K 38) := by ac_rfl
    exact bv32_eq_neg_sub_of_add_eq _ _ _ _ hsum
  have hdA4 : dA 4 = -(W_R 38 - W_L 38) := by
    have ht1_7 : ((sR 7).h + S1 (sR 7).e + ch32 (sR 7).e (sR 7).f (sR 7).g + K 34 + W_R 34) =
                 ((sL 7).h + S1 (sL 7).e + ch32 (sL 7).e (sL 7).f (sL 7).g + K 34 + W_L 34) := by
      have h' : ((sR 7).h + S1 (sR 7).e + ch32 (sR 7).e (sR 7).f (sR 7).g + K 34 + W_R 34) +
                (S0 (sR 7).a + maj32 (sR 7).a (sR 7).b (sR 7).c) =
                ((sL 7).h + S1 (sL 7).e + ch32 (sL 7).e (sL 7).f (sL 7).g + K 34 + W_L 34) +
                (S0 (sL 7).a + maj32 (sL 7).a (sL 7).b (sL 7).c) := ha8
      have h7b : (sR 7).b = (sL 7).b := by simpa [sL, sR, shaRun, shaStep] using ha6
      have h7c : (sR 7).c = (sL 7).c := by simpa [sL, sR, shaRun, shaStep] using ha5
      rw [ha7, h7b, h7c] at h'
      exact bv32_add_right_cancel _ _ _ h'
    have he8_eq : dE 8 = dA 4 := by
      change ((sR 7).d + ((sR 7).h + S1 (sR 7).e + ch32 (sR 7).e (sR 7).f (sR 7).g + K 34 + W_R 34)) -
             ((sL 7).d + ((sL 7).h + S1 (sL 7).e + ch32 (sL 7).e (sL 7).f (sL 7).g + K 34 + W_L 34)) =
             (sR 4).a - (sL 4).a
      rw [ht1_7, bv32_sub_cancel_right]
      have h7dR : (sR 7).d = (sR 4).a := rfl
      have h7dL : (sL 7).d = (sL 4).a := rfl
      rw [h7dR, h7dL]
    rw [← he8_eq]; exact hdE8
  have hdE7 : dE 7 + (ch32 (sR 10).e (sR 9).e (sR 8).e - ch32 (sL 10).e (sL 9).e (sL 8).e) + (W_R 37 - W_L 37) = 0#32 := by
    have h' : (sR 7).e + S1 (sR 10).e + ch32 (sR 10).e (sR 9).e (sR 8).e + K 37 + W_R 37 =
              (sL 7).e + S1 (sL 10).e + ch32 (sL 10).e (sL 9).e (sL 8).e + K 37 + W_L 37 := by
      simpa [sL, sR, shaRun, shaStep] using ht1_10
    have hsum : ((sR 7).e + ch32 (sR 10).e (sR 9).e (sR 8).e + W_R 37) =
                ((sL 7).e + ch32 (sL 10).e (sL 9).e (sL 8).e + W_L 37) := by
      apply bv32_add_right_cancel _ _ (S1 (sL 10).e + K 37)
      calc (sR 7).e + ch32 (sR 10).e (sR 9).e (sR 8).e + W_R 37 + (S1 (sL 10).e + K 37)
          = (sR 7).e + S1 (sL 10).e + ch32 (sR 10).e (sR 9).e (sR 8).e + K 37 + W_R 37 := by ac_rfl
        _ = (sR 7).e + S1 (sR 10).e + ch32 (sR 10).e (sR 9).e (sR 8).e + K 37 + W_R 37 := by rw [he10]
        _ = (sL 7).e + S1 (sL 10).e + ch32 (sL 10).e (sL 9).e (sL 8).e + K 37 + W_L 37 := h'
        _ = (sL 7).e + ch32 (sL 10).e (sL 9).e (sL 8).e + W_L 37 + (S1 (sL 10).e + K 37) := by ac_rfl
    have hz : ((sR 7).e + ch32 (sR 10).e (sR 9).e (sR 8).e + W_R 37) -
              ((sL 7).e + ch32 (sL 10).e (sL 9).e (sL 8).e + W_L 37) = 0#32 := by rw [hsum, BitVec.sub_self]
    rw [bv32_sub_add_cancel_eq, bv32_sub_add_cancel_eq] at hz
    exact hz
  have hdE6 : dE 6 + (ch32 (sR 9).e (sR 8).e (sR 7).e - ch32 (sL 9).e (sL 8).e (sL 7).e) + (W_R 36 - W_L 36) = 0#32 := by
    have h' : (sR 6).e + S1 (sR 9).e + ch32 (sR 9).e (sR 8).e (sR 7).e + K 36 + W_R 36 =
              (sL 6).e + S1 (sL 9).e + ch32 (sL 9).e (sL 8).e (sL 7).e + K 36 + W_L 36 := by
      simpa [sL, sR, shaRun, shaStep] using ht1_9
    have hsum : ((sR 6).e + ch32 (sR 9).e (sR 8).e (sR 7).e + W_R 36) =
                ((sL 6).e + ch32 (sL 9).e (sL 8).e (sL 7).e + W_L 36) := by
      apply bv32_add_right_cancel _ _ (S1 (sL 9).e + K 36)
      calc (sR 6).e + ch32 (sR 9).e (sR 8).e (sR 7).e + W_R 36 + (S1 (sL 9).e + K 36)
          = (sR 6).e + S1 (sL 9).e + ch32 (sR 9).e (sR 8).e (sR 7).e + K 36 + W_R 36 := by ac_rfl
        _ = (sR 6).e + S1 (sR 9).e + ch32 (sR 9).e (sR 8).e (sR 7).e + K 36 + W_R 36 := by rw [he9]
        _ = (sL 6).e + S1 (sL 9).e + ch32 (sL 9).e (sL 8).e (sL 7).e + K 36 + W_L 36 := h'
        _ = (sL 6).e + ch32 (sL 9).e (sL 8).e (sL 7).e + W_L 36 + (S1 (sL 9).e + K 36) := by ac_rfl
    have hz : ((sR 6).e + ch32 (sR 9).e (sR 8).e (sR 7).e + W_R 36) -
              ((sL 6).e + ch32 (sL 9).e (sL 8).e (sL 7).e + W_L 36) = 0#32 := by rw [hsum, BitVec.sub_self]
    rw [bv32_sub_add_cancel_eq, bv32_sub_add_cancel_eq] at hz
    exact hz
  have hdA2 : dA 2 = dE 6 + (maj32 (sR 5).a (sR 4).a (sR 3).a - maj32 (sL 5).a (sL 4).a (sL 3).a) := by
    let t1R := (sR 5).h + S1 (sR 5).e + ch32 (sR 5).e (sR 5).f (sR 5).g + K 32 + W_R 32
    let t1L := (sL 5).h + S1 (sL 5).e + ch32 (sL 5).e (sL 5).f (sL 5).g + K 32 + W_L 32
    have h6_eq : (t1R + (S0 (sR 5).a + maj32 (sR 5).a (sR 4).a (sR 3).a)) -
                 (t1L + (S0 (sL 5).a + maj32 (sL 5).a (sL 4).a (sL 3).a)) = 0#32 := by
      have : (sR 6).a = (sL 6).a := ha6
      exact (bv32_sub_eq_zero_iff _ _).mpr this
    rw [ha5, bv32_sub_add_cancel_eq, bv32_sub_cancel_left] at h6_eq
    have hdE6_eq : dE 6 = dA 2 + (t1R - t1L) := by
      change ((sR 2).a + t1R) - ((sL 2).a + t1L) = ((sR 2).a - (sL 2).a) + (t1R - t1L)
      exact bv32_sub_add_cancel_eq _ _ _ _
    have hsum : dE 6 + (maj32 (sR 5).a (sR 4).a (sR 3).a - maj32 (sL 5).a (sL 4).a (sL 3).a) = dA 2 := by
      rw [hdE6_eq, BitVec.add_assoc, ha5, h6_eq, BitVec.add_zero]
    exact hsum.symm
  exact ⟨hdA1, hdE1,
    (bv32_sub_eq_zero_iff _ _).mpr ha8,
    (bv32_sub_eq_zero_iff _ _).mpr ha7,
    (bv32_sub_eq_zero_iff _ _).mpr ha6,
    (bv32_sub_eq_zero_iff _ _).mpr ha5,
    hdE8, hdA4, hdE7, hdE6, hdA2⟩

/-- Baseline sufficiency: when `dW[27..38] = 0`, `State[26]_L = State[26]_R` trivially
    yields `State[39]_L = State[39]_R` with probability `1`. -/
theorem dw27_zero_tail_trivial_collision
    (s26 : ShaState) (K W_L W_R : Nat → BitVec 32)
    (hzero : ∀ i, i < 12 → W_R (27 + i) = W_L (27 + i)) :
    shaRun s26 K W_L 27 12 = shaRun s26 K W_R 27 12 := by
  have hgen : ∀ n, n ≤ 12 → shaRun s26 K W_L 27 n = shaRun s26 K W_R 27 n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [shaRun]
      rw [ih (by omega), hzero m (by omega)]
  exact hgen 12 (Nat.le_refl 12)

/-! ## 7. Round-28 Diffusion & Support Obstruction Across ALL `k < 32` -/

/-- Headline Theorem 9: For ALL `k < 32`, `S1(2^k)`, `S0(2^k)`, and `2^k` occupy
    7 pairwise-distinct, cyclically non-adjacent bit positions (exact `hw(S1^S0) = 6`). -/
theorem round28_seven_disjoint_nonadjacent_bits : ∀ k, k < 32 →
    (S1 (1#32 <<< k) &&& S0 (1#32 <<< k) = 0#32) ∧
    ((S1 (1#32 <<< k) ||| S0 (1#32 <<< k)) &&& (1#32 <<< k) = 0#32) ∧
    pop32 (S1 (1#32 <<< k) ^^^ S0 (1#32 <<< k)) = 6 ∧
    noAdjCyclic32 (S1 (1#32 <<< k) ||| S0 (1#32 <<< k) ||| (1#32 <<< k)) = true :=
  all_lt32 (fun k =>
      (S1 (1#32 <<< k) &&& S0 (1#32 <<< k) = 0#32) ∧
      ((S1 (1#32 <<< k) ||| S0 (1#32 <<< k)) &&& (1#32 <<< k) = 0#32) ∧
      pop32 (S1 (1#32 <<< k) ^^^ S0 (1#32 <<< k)) = 6 ∧
      noAdjCyclic32 (S1 (1#32 <<< k) ||| S0 (1#32 <<< k) ||| (1#32 <<< k)) = true)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Headline Theorem 10: In the carry-free `c = 0, dW[36] = 0` regime, for ALL `k < 32`,
    `dA[28]_base = S1(2^k) ^^^ S0(2^k)` has strictly nonzero support outside
    `supp(dW[38] | dW[37]) = s1^2(2^k) | s1^5(2^k)` (forcing carry chains!). -/
theorem case1b_c0_da28_missing_bits_all32 : ∀ k, k < 32 →
    let x := 1#32 <<< k
    let x38 := s1 (s1 x)
    let x37 := s1 (s1 (s1 (s1 (s1 x))))
    ((S1 x ^^^ S0 x) &&& ~~~(x38 ||| x37)) ≠ 0#32 :=
  all_lt32 (fun k =>
      let x := 1#32 <<< k
      let x38 := s1 (s1 x)
      let x37 := s1 (s1 (s1 (s1 (s1 x))))
      ((S1 x ^^^ S0 x) &&& ~~~(x38 ||| x37)) ≠ 0#32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## 8. Case 2 Syzygy Obstruction (`W[13]` Cancel Identity & `[s0, s1]` Commutator) -/

/-- Headline Theorem 11a: In GF(2) message expansion from `e[13]` alone (`e[0..12]=e[14..15]=0`),
    `e[29] = e[13]` identically (and `e[20] = e[27] = e[13]`, `e[22] = s1(e[13])`).
    Thus canceling `dW[29]` via `W[13]` injects `dW[20] = dW[27] = dW[29] = ds1(W[27])`! -/
theorem case2_e13_cancels_w29_identity
    (e : Nat → BitVec 32)
    (hrec : ∀ t, 16 ≤ t → t ≤ 29 → msgRecGF2 e t)
    (h0_12 : ∀ t, t ≤ 12 → e t = 0#32)
    (h14 : e 14 = 0#32) (h15 : e 15 = 0#32) :
    e 20 = e 13 ∧ e 22 = s1 (e 13) ∧ e 27 = e 13 ∧ e 29 = e 13 := by
  have he16 : e 16 = 0#32 := by have := hrec 16 (by omega) (by omega); simp [msgRecGF2, h14, h0_12 1 (by omega), h0_12 0 (by omega), h0_12 9 (by omega), s1_zero, s0_zero] at this; exact this
  have he17 : e 17 = 0#32 := by have := hrec 17 (by omega) (by omega); simp [msgRecGF2, h15, h0_12 2 (by omega), h0_12 1 (by omega), h0_12 10 (by omega), s1_zero, s0_zero] at this; exact this
  have he18 : e 18 = 0#32 := by have := hrec 18 (by omega) (by omega); simp [msgRecGF2, he16, h0_12 3 (by omega), h0_12 2 (by omega), h0_12 11 (by omega), s1_zero, s0_zero] at this; exact this
  have he19 : e 19 = 0#32 := by have := hrec 19 (by omega) (by omega); simp [msgRecGF2, he17, h0_12 4 (by omega), h0_12 3 (by omega), h0_12 12 (by omega), s1_zero, s0_zero] at this; exact this
  have he20 : e 20 = e 13 := by have := hrec 20 (by omega) (by omega); simp [msgRecGF2, he18, h0_12 5 (by omega), h0_12 4 (by omega), s1_zero, s0_zero] at this; exact this
  have he21 : e 21 = 0#32 := by have := hrec 21 (by omega) (by omega); simp [msgRecGF2, he19, h14, h0_12 6 (by omega), h0_12 5 (by omega), s1_zero, s0_zero] at this; exact this
  have he22 : e 22 = s1 (e 13) := by have := hrec 22 (by omega) (by omega); simp [msgRecGF2, he20, h15, h0_12 7 (by omega), h0_12 6 (by omega), s0_zero] at this; exact this
  have he25 : e 25 = 0#32 := by
    have he23 : e 23 = 0#32 := by have := hrec 23 (by omega) (by omega); simp [msgRecGF2, he21, he16, h0_12 8 (by omega), h0_12 7 (by omega), s1_zero, s0_zero] at this; exact this
    have := hrec 25 (by omega) (by omega)
    simp [msgRecGF2, he23, he18, h0_12 10 (by omega), h0_12 9 (by omega), s1_zero, s0_zero] at this
    exact this
  have he27 : e 27 = e 13 := by
    have := hrec 27 (by omega) (by omega)
    simp [msgRecGF2, he25, he20, h0_12 12 (by omega), h0_12 11 (by omega), s1_zero, s0_zero] at this
    exact this
  have he29 : e 29 = e 13 := by
    have := hrec 29 (by omega) (by omega)
    simp [msgRecGF2, he27, he22, h14, s0_zero, BitVec.xor_self, BitVec.zero_xor] at this
    exact this
  exact ⟨he20, he22, he27, he29⟩

/-- Headline Theorem 11b: Exact single-bit `[s0, s1]` commutator vanishing characterization
    (`b ∈ {28, 29, 30, 31}`) plus the non-single-bit null vector `0x51002000`. -/
theorem case2_single_bit_comm_s0_s1_iff : ∀ b, b < 32 →
    (s0 (s1 (1#32 <<< b)) = s1 (s0 (1#32 <<< b)) ↔ 28 ≤ b) :=
  all_lt32 (fun b => s0 (s1 (1#32 <<< b)) = s1 (s0 (1#32 <<< b)) ↔ 28 ≤ b)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem case2_null1_comm_s0_s1 :
    let x := 0x51002000#32
    s0 (s1 x) = s1 (s0 x) ∧ s0 (s1 x) = 0x4a00a195#32 := by
  decide

/-! ## 9. Axiom Audit (must be standard Lean axioms ONLY — zero sorryAx / ofReduceBool) -/

#print axioms invS1_s1
#print axioms s1_injective
#print axioms s1_single_bit_hw_split
#print axioms k31_s1_chain
#print axioms k31_zero_carry_exact
#print axioms case1b_k31_dw36_mult_8192
#print axioms case1_dw18_nonzero_explodes_w20_w22_w25
#print axioms case1b_dw27_nonzero_forces_8_active_words
#print axioms r27_38_collision_endpoint_laws
#print axioms dw27_zero_tail_trivial_collision
#print axioms round28_seven_disjoint_nonadjacent_bits
#print axioms case1b_c0_da28_missing_bits_all32
#print axioms case2_e13_cancels_w29_identity
#print axioms case2_single_bit_comm_s0_s1_iff
#print axioms case2_null1_comm_s0_s1

end Sha256ModNaf1Dw27Obstruction
