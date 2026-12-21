/-
  LambW64XorAndSoundnessProofs.lean
  H171 — Pure-Kernel Lean 4 Proofs for Lamb's Waves 64–69 R=39 (K31-NAF5) Claims
  Toolchain: standalone pure-kernel Lean 4 (zero external imports)
  Invariants: 0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 custom axioms, 0 ofReduceBool.

  Attributions:
    - Lamb (@lamb356): Waves 64–69 s14=-s12 XOR identity, ds0(W16)/ds0(W17)/r18_E_eq checks,
      CH18V8, m5_a17 LNS, GPU s3a atomicOr/__popc.
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 framework.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer architecture.
-/

namespace Sha256S14NegS12Xor4AndDs0

/-! ## Common Pure-Kernel BitVec 32 Definitions (0 imports) -/

def H32 : BitVec 32 := 0x80000000#32
def Z0  : BitVec 32 := 0x06020000#32
def NEG_Z0 : BitVec 32 := 0xf9fe0000#32
def S1_FLIP_MASK : BitVec 32 := 0x00205000#32

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- Signed coefficient in {-1, +1} of bit `i` in `dW12 = -(s1(W17L ^ H32) - s1(W17L))`.
    When `y[i] = 1`, flipping bit `i` maps `1 -> 0`, so `-(y' - y) = +1`.
    When `y[i] = 0`, flipping bit `i` maps `0 -> 1`, so `-(y' - y) = -1`. -/
def sgnInt (y : BitVec 32) (i : Nat) : Int :=
  if y.getLsbD i then 1 else -1

def sgn32 (y : BitVec 32) (i : Nat) : BitVec 32 :=
  if y.getLsbD i then 1#32 else 0xffffffff#32

def w17Xor4 (w : BitVec 32) : Bool :=
  Bool.xor (w.getLsbD 1)
    (Bool.xor (w.getLsbD 22)
      (Bool.xor (w.getLsbD 24) (w.getLsbD 29)))

def dW12OfW17 (w17L : BitVec 32) : BitVec 32 :=
  0#32 - (s1_32 (w17L ^^^ H32) - s1_32 w17L)

def ds0 (w d : BitVec 32) : BitVec 32 :=
  s0_32 (w + d) - s0_32 w

def msgSchedStep (w2 w7 w15 w16 : BitVec 32) : BitVec 32 :=
  s1_32 w2 + w7 + s0_32 w15 + w16

def shaT1 (h e f g k w : BitVec 32) : BitVec 32 :=
  h + S1_32 e + ch32 e f g + k + w

def shaT2 (a b c : BitVec 32) : BitVec 32 :=
  S0_32 a + maj32 a b c

def shaRoundAE (a b c d e f g h k w : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t1 := shaT1 h e f g k w
  let t2 := shaT2 a b c
  (t1 + t2, d + t1)

/-! ## Fast Pure-Kernel Ring Helpers for `BitVec 32` (instant, 0 custom axioms!) -/

private theorem bv32_add_neg (a : BitVec 32) : a + (-a) = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv32_neg_add (a : BitVec 32) : (-a) + a = 0#32 := by
  rw [BitVec.add_comm, bv32_add_neg]

private theorem bv32_add_sub_cancel_iff (a b c : BitVec 32) :
    (a + b = c) ↔ (b = c - a) := by
  constructor
  · intro h
    calc b = b + (a + (-a)) := by rw [bv32_add_neg, BitVec.add_zero]
      _ = (a + b) + (-a) := by rw [← BitVec.add_assoc, BitVec.add_comm b a]
      _ = c - a := by rw [h, ← BitVec.sub_eq_add_neg]
  · intro h
    rw [h, BitVec.sub_eq_add_neg, ← BitVec.add_assoc,
        BitVec.add_comm a c, BitVec.add_assoc, bv32_add_neg, BitVec.add_zero]

private theorem bv32_sub_zero_iff (x y : BitVec 32) :
    x - y = 0#32 ↔ x = y := by
  constructor
  · intro h
    have h1 := (bv32_add_sub_cancel_iff (-y) x 0#32).mp (by
      rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, h])
    rw [h1, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_neg]
  · intro h; subst h; exact BitVec.sub_self x

private theorem bv32_neg_add_distrib (a b : BitVec 32) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0#32 := by
    rw [BitVec.add_assoc, ← BitVec.add_assoc b (-a) (-b),
        BitVec.add_comm b (-a), BitVec.add_assoc (-a) b (-b),
        bv32_add_neg, BitVec.add_zero, bv32_add_neg]
  have h1 := (bv32_add_sub_cancel_iff (a + b) ((-a) + (-b)) 0#32).mp h
  rw [BitVec.sub_eq_add_neg, BitVec.zero_add] at h1
  exact h1.symm

private theorem bv32_sub_add_cancel (a b : BitVec 32) : (a - b) + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv32_neg_add, BitVec.add_zero]

private theorem bv32_add_sub_add_sub (a b c d : BitVec 32) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
      BitVec.sub_eq_add_neg a c, BitVec.sub_eq_add_neg b d,
      BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.add_assoc b (-c) (-d), BitVec.add_comm b (-c),
      BitVec.add_assoc (-c) b (-d), ← BitVec.add_assoc]

private theorem bv32_telescope3 (y y1 y2 y3 : BitVec 32) :
    0#32 - (y3 - y) = (y - y1) + (y1 - y2) + (y2 - y3) := by
  have h1 : (y - y1) + (y1 - y2) = y - y2 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        ← BitVec.add_assoc (-y1) y1 (-y2), bv32_neg_add, BitVec.zero_add,
        ← BitVec.sub_eq_add_neg]
  have h2 : (y - y2) + (y2 - y3) = y - y3 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        ← BitVec.add_assoc (-y2) y2 (-y3), bv32_neg_add, BitVec.zero_add,
        ← BitVec.sub_eq_add_neg]
  rw [h1, h2, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.sub_eq_add_neg,
      bv32_neg_add_distrib, BitVec.neg_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg]

/-! ## Pure-Kernel Bit-Level Lemmas for `rotr32` and `s1_32` -/

private theorem bv32_getLsbD_of_ge (x : BitVec 32) (m : Nat) (hm : 32 ≤ m) :
    x.getLsbD m = false := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x.toNat < 2 ^ m := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hm)
  rw [Nat.div_eq_of_lt hlt]
  rfl

private theorem rotr32_getLsbD (x : BitVec 32) (n i : Nat) (hi : i < 32) (hn : n < 32) :
    (rotr32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  unfold rotr32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i + n < 32
  · have hlt : i < 32 - n := by omega
    have hmod : (n + i) % 32 = n + i := Nat.mod_eq_of_lt (by omega)
    rw [show (i + n) % 32 = n + i by rw [Nat.add_comm, hmod]]
    simp [hlt]
  · have hnlt : ¬ (i < 32 - n) := by omega
    have hoob : x.getLsbD (n + i) = false := bv32_getLsbD_of_ge x (n + i) (by omega)
    have hmod : (i + n) % 32 = i - (32 - n) := by
      have : i + n = 32 + (i - (32 - n)) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hoob]
    simp [hi, hnlt]

private theorem rotr32_xor (x y : BitVec 32) (n : Nat) (hn : n < 32) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold rotr32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - n
  · simp [h]
  · rw [bv32_getLsbD_of_ge x (n + i) (by omega),
        bv32_getLsbD_of_ge y (n + i) (by omega)]
    simp [h]

private theorem ushiftRight_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem s1_32_xor (x y : BitVec 32) :
    s1_32 (x ^^^ y) = s1_32 x ^^^ s1_32 y := by
  unfold s1_32
  rw [rotr32_xor x y 17 (by omega), rotr32_xor x y 19 (by omega), ushiftRight_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rotr32 x 17).getLsbD i <;> cases (rotr32 y 17).getLsbD i <;>
  cases (rotr32 x 19).getLsbD i <;> cases (rotr32 y 19).getLsbD i <;>
  cases (x >>> 10).getLsbD i <;> cases (y >>> 10).getLsbD i <;> rfl

theorem s1_H32_eq : s1_32 H32 = S1_FLIP_MASK := rfl

/-- Flipping bit 31 of `W[17]` unconditionally XORs `s1(W[17])` by `0x00205000 = 2^21 | 2^14 | 2^12`. -/
theorem s1_flip_bit31 (w : BitVec 32) :
    s1_32 (w ^^^ H32) = s1_32 w ^^^ S1_FLIP_MASK := by
  rw [s1_32_xor, s1_H32_eq]

/-! ## Part 1 — Exact `dW12 = s21*2^21 + s14*2^14 + s12*2^12` & `s14 = -s12 ↔ xor4 = 1` (0 Carry Exceptions!) -/

private theorem two_pow_pos' (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Exact arithmetic identity for flipping a single bit `k < 32` in a 32-bit word:
    `y - (y ^^^ 2^k) = (if y[k] then +2^k else -2^k) (mod 2^32)`.
    Zero carry/borrow crosses out of bit `k`! -/
private theorem single_bit_xor_sub (y : BitVec 32) (k : Nat) (hk : k < 32) :
    y - (y ^^^ (1#32 <<< k)) =
      if y.getLsbD k then (1#32 <<< k) else 0#32 - (1#32 <<< k) := by
  have hlt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hk
  have hmask_nat : (1#32 <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (1 * 2 ^ k) % 2 ^ 32 = 2 ^ k
    rw [Nat.one_mul, Nat.mod_eq_of_lt hlt]
  have hpow_pos : 0 < 2 ^ k := two_pow_pos' k
  have hbit : y.getLsbD k = decide ((y.toNat / 2 ^ k) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hxor_bit : ∀ i, (y.toNat ^^^ 2 ^ k).testBit i =
      Bool.xor (y.toNat.testBit i) (decide (i = k)) := by
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : k = i
    · subst h; simp
    · have hne : i ≠ k := fun he => h he.symm
      simp [h, hne]
  have hmod_lt : y.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpow_pos
  have hdiv_add : y.toNat = 2 ^ k * (y.toNat / 2 ^ k) + y.toNat % 2 ^ k :=
    (Nat.div_add_mod y.toNat (2 ^ k)).symm
  have hq_decomp : y.toNat / 2 ^ k = 2 * (y.toNat / 2 ^ k / 2) + (y.toNat / 2 ^ k) % 2 :=
    (Nat.div_add_mod (y.toNat / 2 ^ k) 2).symm
  have hdiv_pow_k : ∀ q, (q * 2 ^ k + y.toNat % 2 ^ k) / 2 ^ k = q := by
    intro q
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hmod_lt, Nat.zero_add]
  have hdiv_eq_of_same_parity : ∀ (a b i : Nat), k < i →
      (a = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k) →
      (b = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) →
      a / 2 ^ i = b / 2 ^ i := by
    intro a b i hki ha hb
    have h2 : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hd2 : 2 ∣ 2 ^ (i - k) := by
      have : i - k = 1 + (i - k - 1) := by omega
      rw [this, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 2 _
    rcases hd2 with ⟨t, ht⟩
    rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ha, hb, Nat.mul_comm (2 ^ k), Nat.mul_comm (2 ^ k),
        hdiv_pow_k, hdiv_pow_k, ht, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  have hlow_mod : ∀ (a b i : Nat), i < k →
      a = b + 2 ^ k → a / 2 ^ i % 2 = b / 2 ^ i % 2 := by
    intro a b i hik hab
    have hm2 : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rcases hm2 with ⟨m2, hm2⟩
    have hpos_i : 0 < 2 ^ i := two_pow_pos' i
    rw [hab, hm2, Nat.pow_succ, Nat.mul_assoc,
        show 2 ^ i * (2 * m2) = (2 * m2) * 2 ^ i from Nat.mul_comm _ _,
        Nat.add_mul_div_right _ _ hpos_i,
        Nat.mul_comm 2 m2, Nat.add_mul_mod_self_right]
  by_cases hb : y.getLsbD k = true
  · have hq1 : (y.toNat / 2 ^ k) % 2 = 1 := by rw [hbit] at hb; exact of_decide_eq_true hb
    have hq_y : y.toNat / 2 ^ k = 2 * (y.toNat / 2 ^ k / 2) + 1 := by omega
    have hy_decomp : y.toNat = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k := by
      have := hdiv_add; rw [hq_y] at this; exact this
    have hy_ge : 2 ^ k ≤ y.toNat := by
      have htmp : 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + 2 ^ k := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hy_decomp, htmp]; omega
    have hsub_decomp :
        y.toNat - 2 ^ k = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k := by
      have htmp : 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + 2 ^ k := by
        rw [Nat.mul_add, Nat.mul_one]
      have h1 : y.toNat = (2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) + 2 ^ k := by
        calc y.toNat = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k := hy_decomp
          _ = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + 2 ^ k + y.toNat % 2 ^ k := by rw [htmp]
          _ = (2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) + 2 ^ k := by omega
      exact Nat.sub_eq_of_eq_add h1
    have hsub_nat : (y ^^^ (1#32 <<< k)).toNat = y.toNat - 2 ^ k := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [BitVec.toNat_xor, hmask_nat, hxor_bit]
      by_cases hi_lt : i < k
      · have hne : i ≠ k := by omega
        simp only [hne, decide_false, Bool.xor_false]
        have hm := hlow_mod y.toNat (y.toNat - 2 ^ k) i hi_lt (by omega)
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hm]
      · by_cases hi_eq : i = k
        · subst hi_eq
          have htb1 : y.toNat.testBit i = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hq1]; rfl
          have hsub_div : (y.toNat - 2 ^ i) / 2 ^ i = 2 * (y.toNat / 2 ^ i / 2) := by
            rw [hsub_decomp, Nat.mul_comm (2 ^ i), hdiv_pow_k]
          have htb0 : (y.toNat - 2 ^ i).testBit i = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hsub_div]; simp
          rw [htb1, htb0]; simp
        · have hne : i ≠ k := hi_eq
          simp only [hne, decide_false, Bool.xor_false]
          have hd := hdiv_eq_of_same_parity y.toNat (y.toNat - 2 ^ k) i (by omega) hy_decomp hsub_decomp
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hd]
    have hxor_eq : y ^^^ (1#32 <<< k) = y - (1#32 <<< k) := by
      apply BitVec.eq_of_toNat_eq
      rw [hsub_nat, BitVec.toNat_sub, hmask_nat]
      have hly := y.isLt
      rw [show 2 ^ 32 - 2 ^ k + y.toNat = 2 ^ 32 + (y.toNat - 2 ^ k) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hb, show (if true = true then (1#32 <<< k) else 0#32 - (1#32 <<< k)) = (1#32 <<< k) from rfl,
        hxor_eq, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        bv32_neg_add_distrib, BitVec.neg_neg, ← BitVec.add_assoc,
        bv32_add_neg, BitVec.zero_add]
  · have hb_f : y.getLsbD k = false := by
      cases h : y.getLsbD k
      · rfl
      · exact absurd h hb
    have hq0 : (y.toNat / 2 ^ k) % 2 = 0 := by rw [hbit] at hb_f; have := of_decide_eq_false hb_f; omega
    have hq_y : y.toNat / 2 ^ k = 2 * (y.toNat / 2 ^ k / 2) := by omega
    have hy_decomp : y.toNat = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k := by
      have := hdiv_add; rw [hq_y] at this; exact this
    have hadd_decomp :
        y.toNat + 2 ^ k = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k := by
      have htmp : 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + 2 ^ k := by
        rw [Nat.mul_add, Nat.mul_one]
      calc y.toNat + 2 ^ k
          = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k + 2 ^ k := by
              exact congrArg (· + 2 ^ k) hy_decomp
        _ = (2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + 2 ^ k) + y.toNat % 2 ^ k := by omega
        _ = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k := by rw [← htmp]
    have hsum_lt : y.toNat + 2 ^ k < 2 ^ 32 := by
      have h2 : 2 ^ 32 = 2 ^ (k + 1) * 2 ^ (32 - (k + 1)) := by rw [← Nat.pow_add]; congr 1; omega
      have hdiv_hi : y.toNat / 2 ^ k / 2 < 2 ^ (32 - (k + 1)) := by
        have h1 : y.toNat / 2 ^ k / 2 = y.toNat / 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
        rw [h1]
        exact Nat.div_lt_of_lt_mul (h2 ▸ y.isLt)
      have hmul_hi : 2 ^ (k + 1) * (y.toNat / 2 ^ k / 2 + 1) ≤ 2 ^ 32 := by
        rw [h2]; exact Nat.mul_le_mul_left _ hdiv_hi
      have hrew : 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) = 2 ^ (k + 1) * (y.toNat / 2 ^ k / 2) + 2 ^ k := by
        calc 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1)
            = (2 ^ k * 2) * (y.toNat / 2 ^ k / 2) + 2 ^ k := by
                rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
          _ = 2 ^ (k + 1) * (y.toNat / 2 ^ k / 2) + 2 ^ k := by rw [← Nat.pow_succ]
      rw [hadd_decomp, hrew]
      rw [Nat.mul_add, Nat.mul_one] at hmul_hi
      have hpow_s : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have hadd_nat : (y ^^^ (1#32 <<< k)).toNat = y.toNat + 2 ^ k := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [BitVec.toNat_xor, hmask_nat, hxor_bit]
      by_cases hi_lt : i < k
      · have hne : i ≠ k := by omega
        simp only [hne, decide_false, Bool.xor_false]
        have hm := hlow_mod (y.toNat + 2 ^ k) y.toNat i hi_lt rfl
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hm]
      · by_cases hi_eq : i = k
        · subst hi_eq
          have htb0 : y.toNat.testBit i = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hq0]; rfl
          have hadd_div : (y.toNat + 2 ^ i) / 2 ^ i = 2 * (y.toNat / 2 ^ i / 2) + 1 := by
            rw [hadd_decomp, Nat.mul_comm (2 ^ i), hdiv_pow_k]
          have htb1 : (y.toNat + 2 ^ i).testBit i = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hadd_div]; simp
          rw [htb0, htb1]; simp
        · have hne : i ≠ k := hi_eq
          simp only [hne, decide_false, Bool.xor_false]
          have hd := hdiv_eq_of_same_parity (y.toNat + 2 ^ k) y.toNat i (by omega) hadd_decomp hy_decomp
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hd.symm]
    have hxor_eq : y ^^^ (1#32 <<< k) = y + (1#32 <<< k) := by
      apply BitVec.eq_of_toNat_eq
      rw [hadd_nat, BitVec.toNat_add, hmask_nat]
      exact (Nat.mod_eq_of_lt hsum_lt).symm
    rw [hb_f, show (if false = true then (1#32 <<< k) else 0#32 - (1#32 <<< k)) = 0#32 - (1#32 <<< k) from rfl,
        hxor_eq, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        bv32_neg_add_distrib, ← BitVec.add_assoc,
        bv32_add_neg, BitVec.zero_add]

private theorem getLsbD_xor_bit_ne (y : BitVec 32) (k i : Nat) (hne : i ≠ k) :
    (y ^^^ (1#32 <<< k)).getLsbD i = y.getLsbD i := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  by_cases hi : i < 32
  · by_cases hle : k ≤ i
    · have hgt1 : 1 < 2 ^ (i - k) := by
        have : 1 ≤ i - k := by omega
        have := Nat.pow_le_pow_right (by omega : 0 < 2) this
        omega
      have h1 : (1#32 : BitVec 32).getLsbD (i - k) = false := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (1#32 : BitVec 32).toNat / 2 ^ (i - k) = 0 := Nat.div_eq_of_lt hgt1
        rw [hdiv]; rfl
      simp [hi, h1]
    · simp [hi, show i < k by omega]
  · simp [hi]

private theorem xor_mask_chain_21_14_12 (y : BitVec 32) :
    y ^^^ S1_FLIP_MASK = ((y ^^^ (1#32 <<< 21)) ^^^ (1#32 <<< 14)) ^^^ (1#32 <<< 12) := by
  have hm : S1_FLIP_MASK = ((1#32 <<< 21) ^^^ (1#32 <<< 14)) ^^^ (1#32 <<< 12) := rfl
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases y.getLsbD i <;>
  cases (1#32 <<< 21 : BitVec 32).getLsbD i <;>
  cases (1#32 <<< 14 : BitVec 32).getLsbD i <;>
  cases (1#32 <<< 12 : BitVec 32).getLsbD i <;> rfl

/-- Exact carry-free decomposition of `dW12 = -(s1(W17L ^ 0x80000000) - s1(W17L))`
    for ALL `2^32` values of `w17L` (ZERO carry exceptions!). -/
theorem dW12_exact_decomp (w17L : BitVec 32) :
    dW12OfW17 w17L =
      sgn32 (s1_32 w17L) 21 * 0x00200000#32 +
      sgn32 (s1_32 w17L) 14 * 0x00004000#32 +
      sgn32 (s1_32 w17L) 12 * 0x00001000#32 := by
  unfold dW12OfW17
  rw [s1_flip_bit31]
  let y := s1_32 w17L
  let y1 := y ^^^ (1#32 <<< 21)
  let y2 := y1 ^^^ (1#32 <<< 14)
  let y3 := y2 ^^^ (1#32 <<< 12)
  change 0#32 - ((y ^^^ S1_FLIP_MASK) - y) =
    sgn32 y 21 * 0x00200000#32 + sgn32 y 14 * 0x00004000#32 + sgn32 y 12 * 0x00001000#32
  rw [xor_mask_chain_21_14_12 y, bv32_telescope3 y y1 y2 y3]
  have hs1 := single_bit_xor_sub y 21 (by omega)
  have hs2 := single_bit_xor_sub y1 14 (by omega)
  have hs3 := single_bit_xor_sub y2 12 (by omega)
  have hb14 : y1.getLsbD 14 = y.getLsbD 14 := getLsbD_xor_bit_ne y 21 14 (by omega)
  have hb12 : y2.getLsbD 12 = y.getLsbD 12 := by
    rw [show y2 = y1 ^^^ (1#32 <<< 14) from rfl, getLsbD_xor_bit_ne y1 14 12 (by omega),
        show y1 = y ^^^ (1#32 <<< 21) from rfl, getLsbD_xor_bit_ne y 21 12 (by omega)]
  have hterm : ∀ (b : Bool) (c : BitVec 32),
      (if b then c else 0#32 - c) = (if b then 1#32 else 0xffffffff#32) * c := by
    intro b c
    cases b
    · apply BitVec.eq_of_toNat_eq
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_mul]
      change (4294967296 - c.toNat + 0) % 4294967296 = (4294967295 * c.toNat) % 4294967296
      rw [Nat.add_zero]
      by_cases hcz : c.toNat = 0
      · rw [hcz]
      · have hc := c.isLt
        have hmul : 4294967295 * c.toNat = 4294967296 * (c.toNat - 1) + (4294967296 - c.toNat) := by
          have : 4294967295 * c.toNat + c.toNat = 4294967296 * c.toNat := by
            rw [← Nat.succ_mul]
          have : 4294967296 * c.toNat = 4294967296 * (c.toNat - 1) + 4294967296 := by
            have hc1 : c.toNat = (c.toNat - 1) + 1 := by omega
            calc 4294967296 * c.toNat = 4294967296 * ((c.toNat - 1) + 1) := by rw [← hc1]
              _ = 4294967296 * (c.toNat - 1) + 4294967296 := by rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hmul, Nat.mul_add_mod]
    · apply BitVec.eq_of_toNat_eq
      simp only [↓reduceIte, BitVec.toNat_mul]
      change c.toNat = (1 * c.toNat) % 4294967296
      rw [Nat.one_mul, Nat.mod_eq_of_lt c.isLt]
  rw [show y - y1 = if y.getLsbD 21 then (1#32 <<< 21) else 0#32 - (1#32 <<< 21) from hs1,
      show y1 - y2 = if y1.getLsbD 14 then (1#32 <<< 14) else 0#32 - (1#32 <<< 14) from hs2,
      show y2 - y3 = if y2.getLsbD 12 then (1#32 <<< 12) else 0#32 - (1#32 <<< 12) from hs3,
      hb14, hb12,
      show (1#32 <<< 21 : BitVec 32) = 0x00200000#32 from rfl,
      show (1#32 <<< 14 : BitVec 32) = 0x00004000#32 from rfl,
      show (1#32 <<< 12 : BitVec 32) = 0x00001000#32 from rfl,
      hterm, hterm, hterm]
  unfold sgn32
  rfl

theorem s1_bit12_eq (w : BitVec 32) :
    (s1_32 w).getLsbD 12 =
      Bool.xor (w.getLsbD 29) (Bool.xor (w.getLsbD 31) (w.getLsbD 22)) := by
  unfold s1_32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  rw [rotr32_getLsbD w 17 12 (by omega) (by omega),
      rotr32_getLsbD w 19 12 (by omega) (by omega)]
  change Bool.xor (Bool.xor (w.getLsbD 29) (w.getLsbD 31)) (w.getLsbD 22) =
         Bool.xor (w.getLsbD 29) (Bool.xor (w.getLsbD 31) (w.getLsbD 22))
  cases w.getLsbD 29 <;> cases w.getLsbD 31 <;> cases w.getLsbD 22 <;> rfl

theorem s1_bit14_eq (w : BitVec 32) :
    (s1_32 w).getLsbD 14 =
      Bool.xor (w.getLsbD 31) (Bool.xor (w.getLsbD 1) (w.getLsbD 24)) := by
  unfold s1_32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  rw [rotr32_getLsbD w 17 14 (by omega) (by omega),
      rotr32_getLsbD w 19 14 (by omega) (by omega)]
  change Bool.xor (Bool.xor (w.getLsbD 31) (w.getLsbD 1)) (w.getLsbD 24) =
         Bool.xor (w.getLsbD 31) (Bool.xor (w.getLsbD 1) (w.getLsbD 24))
  cases w.getLsbD 31 <;> cases w.getLsbD 1 <;> cases w.getLsbD 24 <;> rfl

/-- Bit 31 of `W[17]` cancels identically in `s1(W[17])[12] ^ s1(W[17])[14]`. -/
theorem s1_bit14_xor_bit12_eq_w17Xor4 (w17L : BitVec 32) :
    Bool.xor ((s1_32 w17L).getLsbD 14) ((s1_32 w17L).getLsbD 12) = w17Xor4 w17L := by
  unfold w17Xor4
  rw [s1_bit14_eq, s1_bit12_eq]
  cases w17L.getLsbD 1 <;> cases w17L.getLsbD 22 <;>
  cases w17L.getLsbD 24 <;> cases w17L.getLsbD 29 <;>
  cases w17L.getLsbD 31 <;> rfl

/-- Headline Theorem (Lamb Wave 64):
    `s14 = -s12 ↔ WL[17][1] ^ WL[17][22] ^ WL[17][24] ^ WL[17][29] == 1`.
    Holds UNCONDITIONALLY for ALL `2^32` values of `w17L` — ZERO carry exceptions! -/
theorem lamb_w64_s14_neg_s12_iff (w17L : BitVec 32) :
    sgnInt (s1_32 w17L) 14 = -sgnInt (s1_32 w17L) 12 ↔ w17Xor4 w17L = true := by
  rw [← s1_bit14_xor_bit12_eq_w17Xor4]
  unfold sgnInt
  cases (s1_32 w17L).getLsbD 14 <;> cases (s1_32 w17L).getLsbD 12 <;> decide

/-- Lower pair `s14 * 2^14 + s12 * 2^12` is in `{+0x3000, -0x3000}` iff `w17Xor4 w17L = true`. -/
theorem lamb_w64_low_pair_mag_iff (w17L : BitVec 32) :
    let lo := sgnInt (s1_32 w17L) 14 * 16384 + sgnInt (s1_32 w17L) 12 * 4096
    (lo = 12288 ∨ lo = -12288) ↔ w17Xor4 w17L = true := by
  intro lo
  dsimp only [lo]
  rw [← s1_bit14_xor_bit12_eq_w17Xor4]
  unfold sgnInt
  cases (s1_32 w17L).getLsbD 14 <;> cases (s1_32 w17L).getLsbD 12 <;> decide

theorem w17Xor4_flip_bit1 (w : BitVec 32) :
    w17Xor4 (w ^^^ (1#32 <<< 1)) = !(w17Xor4 w) := by
  unfold w17Xor4
  have h1 : (w ^^^ (1#32 <<< 1)).getLsbD 1 = !(w.getLsbD 1) := by
    rw [BitVec.getLsbD_xor]; change Bool.xor (w.getLsbD 1) true = !(w.getLsbD 1); cases w.getLsbD 1 <;> rfl
  rw [h1,
      getLsbD_xor_bit_ne w 1 22 (by omega),
      getLsbD_xor_bit_ne w 1 24 (by omega),
      getLsbD_xor_bit_ne w 1 29 (by omega)]
  cases w.getLsbD 1 <;> cases w.getLsbD 22 <;> cases w.getLsbD 24 <;> cases w.getLsbD 29 <;> rfl

/-- Real witness from kat190324 win001 (`0x4034517d`): `xor4=false`, `dW12 = -2^21 - 2^14 - 2^12 = 0xffdfb000`.
    Flipping bit 1 (`0x4034517f`): `xor4=true`, `s14=+1, s12=-1`, `dW12 = -2^21 + 2^14 - 2^12 = 0xffe03000`. -/
theorem kat_win001_s14_eq_s12 :
    w17Xor4 0x4034517d#32 = false ∧ dW12OfW17 0x4034517d#32 = 0xffdfb000#32 := by
  decide

theorem kat_win001_flip1_s14_neg_s12 :
    w17Xor4 0x4034517f#32 = true ∧ dW12OfW17 0x4034517f#32 = 0xffe03000#32 := by
  decide

/-! ## Part 2 — Soundness of Verifier Check 1: `ds0(W[16] - d12) == 0xf9fe0000` (`dW31 == 0`) -/

private theorem msg_diff_two (c wA_r wA_l wB_r wB_l : BitVec 32) :
    ((c + wA_r) + wB_r) - ((c + wA_l) + wB_l) = (wA_r - wA_l) + (wB_r - wB_l) := by
  rw [bv32_add_sub_add_sub, bv32_add_sub_add_sub, BitVec.sub_self, BitVec.zero_add]

theorem lamb_w64_dW31_zero_iff
    (w29L w29R w24L w24R w16L w16R w15L w15R : BitVec 32)
    (hq29 : w29R = w29L) (hq15 : w15R = w15L) (hd24 : w24R - w24L = Z0) :
    msgSchedStep w29R w24R w16R w15R - msgSchedStep w29L w24L w16L w15L = 0#32 ↔
    s0_32 w16R - s0_32 w16L = NEG_Z0 := by
  rw [hq29, hq15]
  unfold msgSchedStep
  have hdiff :
      (s1_32 w29L + w24R + s0_32 w16R + w15L) -
      (s1_32 w29L + w24L + s0_32 w16L + w15L) =
      (w24R - w24L) + (s0_32 w16R - s0_32 w16L) := by
    rw [bv32_add_sub_add_sub, BitVec.sub_self, BitVec.add_zero, msg_diff_two]
  rw [hdiff, hd24]
  constructor
  · intro h
    have h1 := (bv32_add_sub_cancel_iff Z0 (s0_32 w16R - s0_32 w16L) 0#32).mp h
    rw [h1]; decide
  · intro h; rw [h]; decide

theorem lamb_w64_ds0_w16_minus_d12_iff
    (w29L w29R w24L w24R w16R d12 w15L w15R : BitVec 32)
    (hq29 : w29R = w29L) (hq15 : w15R = w15L) (hd24 : w24R - w24L = Z0) :
    msgSchedStep w29R w24R w16R w15R - msgSchedStep w29L w24L (w16R - d12) w15L = 0#32 ↔
    ds0 (w16R - d12) d12 = NEG_Z0 := by
  unfold ds0; rw [bv32_sub_add_cancel]
  exact lamb_w64_dW31_zero_iff w29L w29R w24L w24R (w16R - d12) w16R w15L w15R hq29 hq15 hd24

/-! ## Part 3 — Soundness of Verifier Check 2: `ds0(W[17] - d13) == -dW16` (`dW32 == 0`) -/

theorem lamb_w64_dW32_zero_iff
    (w30L w30R w25L w25R w17L w17R w16L w16R : BitVec 32)
    (hq30 : w30R = w30L) (hq25 : w25R = w25L) :
    msgSchedStep w30R w25R w17R w16R - msgSchedStep w30L w25L w17L w16L = 0#32 ↔
    s0_32 w17R - s0_32 w17L = 0#32 - (w16R - w16L) := by
  rw [hq30, hq25]
  unfold msgSchedStep
  have hdiff :
      (s1_32 w30L + w25L + s0_32 w17R + w16R) -
      (s1_32 w30L + w25L + s0_32 w17L + w16L) =
      (w16R - w16L) + (s0_32 w17R - s0_32 w17L) := by
    rw [bv32_add_sub_add_sub, bv32_add_sub_add_sub, bv32_add_sub_add_sub,
        BitVec.sub_self, BitVec.sub_self, BitVec.zero_add, BitVec.zero_add, BitVec.add_comm]
  rw [hdiff]
  exact bv32_add_sub_cancel_iff (w16R - w16L) (s0_32 w17R - s0_32 w17L) 0#32

theorem lamb_w64_ds0_w17_minus_d13_iff
    (w30L w30R w25L w25R w17R d13 w16L w16R : BitVec 32)
    (hq30 : w30R = w30L) (hq25 : w25R = w25L) :
    msgSchedStep w30R w25R w17R w16R - msgSchedStep w30L w25L (w17R - d13) w16L = 0#32 ↔
    ds0 (w17R - d13) d13 = 0#32 - (w16R - w16L) := by
  unfold ds0; rw [bv32_sub_add_cancel]
  exact lamb_w64_dW32_zero_iff w30L w30R w25L w25R (w17R - d13) w17R w16L w16R hq30 hq25

/-! ## Part 4 — Soundness & Zero-Trust Label Check for `r18_E_eq` (Round 18 Using `E[14]`) -/

private theorem t1_diff_eq
    (e14L e14R e17L e17R e16L e16R e15L e15R k18 w18 : BitVec 32) :
    shaT1 e14R e17R e16R e15R k18 w18 - shaT1 e14L e17L e16L e15L k18 w18 =
    (e14R - e14L) + (S1_32 e17R - S1_32 e17L) + (ch32 e17R e16R e15R - ch32 e17L e16L e15L) := by
  unfold shaT1
  rw [bv32_add_sub_add_sub, BitVec.sub_self, BitVec.add_zero,
      bv32_add_sub_add_sub, BitVec.sub_self, BitVec.add_zero,
      bv32_add_sub_add_sub, bv32_add_sub_add_sub]

private theorem t2_diff_eq (a17 a16L a16R a15L a15R : BitVec 32) :
    shaT2 a17 a16R a15R - shaT2 a17 a16L a15L =
    maj32 a17 a16R a15R - maj32 a17 a16L a15L := by
  unfold shaT2
  rw [bv32_add_sub_add_sub, BitVec.sub_self, BitVec.zero_add]

theorem lamb_w64_r18_E_eq_k31_naf5_iff
    (a17 a16L a16R a15L a15R a14L a14R
     e17L e17R e16L e16R e15L e15R e14L e14R k18 w18 : BitVec 32)
    (hda14 : a14R - a14L = (maj32 a17 a16R a15R - maj32 a17 a16L a15L) - H32) :
    ((shaRoundAE a17 a16R a15R a14R e17R e16R e15R e14R k18 w18).2 =
     (shaRoundAE a17 a16L a15L a14L e17L e16L e15L e14L k18 w18).2 ∧
     (shaRoundAE a17 a16R a15R a14R e17R e16R e15R e14R k18 w18).1 -
     (shaRoundAE a17 a16L a15L a14L e17L e16L e15L e14L k18 w18).1 = H32) ↔
    (e14R - e14L) + (S1_32 e17R - S1_32 e17L) + (ch32 e17R e16R e15R - ch32 e17L e16L e15L) =
      0#32 - (a14R - a14L) := by
  dsimp only [shaRoundAE]
  have he_sub : (a14R + shaT1 e14R e17R e16R e15R k18 w18) -
                (a14L + shaT1 e14L e17L e16L e15L k18 w18) =
                (a14R - a14L) +
                ((e14R - e14L) + (S1_32 e17R - S1_32 e17L) + (ch32 e17R e16R e15R - ch32 e17L e16L e15L)) := by
    rw [bv32_add_sub_add_sub, t1_diff_eq]
  have ha_sub : (shaT1 e14R e17R e16R e15R k18 w18 + shaT2 a17 a16R a15R) -
                (shaT1 e14L e17L e16L e15L k18 w18 + shaT2 a17 a16L a15L) =
                ((e14R - e14L) + (S1_32 e17R - S1_32 e17L) + (ch32 e17R e16R e15R - ch32 e17L e16L e15L)) +
                (maj32 a17 a16R a15R - maj32 a17 a16L a15L) := by
    rw [bv32_add_sub_add_sub, t1_diff_eq, t2_diff_eq]
  constructor
  · intro ⟨he, _⟩
    exact (bv32_add_sub_cancel_iff _ _ 0#32).mp (by rw [← he_sub]; exact (bv32_sub_zero_iff _ _).mpr he)
  · intro hd
    constructor
    · apply (bv32_sub_zero_iff _ _).mp
      rw [he_sub, hd, BitVec.sub_eq_add_neg 0#32, BitVec.zero_add, bv32_add_neg]
    · rw [ha_sub, hd, hda14,
          BitVec.sub_eq_add_neg 0#32, BitVec.zero_add,
          BitVec.sub_eq_add_neg _ H32, bv32_neg_add_distrib, BitVec.neg_neg,
          BitVec.add_assoc, BitVec.add_comm H32, ← BitVec.add_assoc,
          bv32_neg_add, BitVec.zero_add]

theorem lamb_w64_r18_swapped_label_iff
    (a17 a16L a16R a15L a15R a14L a14R
     e17L e17R e16L e16R e15L e15R e14L e14R k18 w18 : BitVec 32)
    (hda14 : a14R - a14L = (maj32 a17 a16R a15R - maj32 a17 a16L a15L) - H32) :
    ((shaRoundAE a17 a16R a15R a14R e17R e16R e15R e14R k18 w18).1 =
     (shaRoundAE a17 a16L a15L a14L e17L e16L e15L e14L k18 w18).1 ∧
     (shaRoundAE a17 a16R a15R a14R e17R e16R e15R e14R k18 w18).2 -
     (shaRoundAE a17 a16L a15L a14L e17L e16L e15L e14L k18 w18).2 = H32) ↔
    (e14R - e14L) + (S1_32 e17R - S1_32 e17L) + (ch32 e17R e16R e15R - ch32 e17L e16L e15L) =
      0#32 - (maj32 a17 a16R a15R - maj32 a17 a16L a15L) := by
  dsimp only [shaRoundAE]
  have ha_sub : (shaT1 e14R e17R e16R e15R k18 w18 + shaT2 a17 a16R a15R) -
                (shaT1 e14L e17L e16L e15L k18 w18 + shaT2 a17 a16L a15L) =
                (maj32 a17 a16R a15R - maj32 a17 a16L a15L) +
                ((e14R - e14L) + (S1_32 e17R - S1_32 e17L) + (ch32 e17R e16R e15R - ch32 e17L e16L e15L)) := by
    rw [bv32_add_sub_add_sub, t1_diff_eq, t2_diff_eq, BitVec.add_comm]
  have he_sub : (a14R + shaT1 e14R e17R e16R e15R k18 w18) -
                (a14L + shaT1 e14L e17L e16L e15L k18 w18) =
                (a14R - a14L) +
                ((e14R - e14L) + (S1_32 e17R - S1_32 e17L) + (ch32 e17R e16R e15R - ch32 e17L e16L e15L)) := by
    rw [bv32_add_sub_add_sub, t1_diff_eq]
  constructor
  · intro ⟨ha, _⟩
    exact (bv32_add_sub_cancel_iff _ _ 0#32).mp (by rw [← ha_sub]; exact (bv32_sub_zero_iff _ _).mpr ha)
  · intro hd
    constructor
    · apply (bv32_sub_zero_iff _ _).mp
      rw [ha_sub, hd, BitVec.sub_eq_add_neg 0#32, BitVec.zero_add, bv32_add_neg]
    · rw [he_sub, hd, hda14,
          BitVec.sub_eq_add_neg 0#32, BitVec.zero_add,
          BitVec.sub_eq_add_neg _ H32,
          BitVec.add_assoc, BitVec.add_comm (-H32), ← BitVec.add_assoc,
          bv32_add_neg, BitVec.zero_add]
      decide

theorem lamb_w64_r18_std_vs_swapped_disjoint (a18L a18R e18L e18R : BitVec 32) :
    ¬ ((e18R = e18L ∧ a18R - a18L = H32) ∧ (a18R = a18L ∧ e18R - e18L = H32)) := by
  intro ⟨⟨_, haH⟩, ⟨ha0, _⟩⟩
  rw [ha0, BitVec.sub_self] at haH
  exact absurd haH.symm (by decide)

end Sha256S14NegS12Xor4AndDs0

#print axioms Sha256S14NegS12Xor4AndDs0.s1_flip_bit31
#print axioms Sha256S14NegS12Xor4AndDs0.dW12_exact_decomp
#print axioms Sha256S14NegS12Xor4AndDs0.s1_bit12_eq
#print axioms Sha256S14NegS12Xor4AndDs0.s1_bit14_eq
#print axioms Sha256S14NegS12Xor4AndDs0.s1_bit14_xor_bit12_eq_w17Xor4
#print axioms Sha256S14NegS12Xor4AndDs0.lamb_w64_s14_neg_s12_iff
#print axioms Sha256S14NegS12Xor4AndDs0.lamb_w64_low_pair_mag_iff
#print axioms Sha256S14NegS12Xor4AndDs0.w17Xor4_flip_bit1
#print axioms Sha256S14NegS12Xor4AndDs0.kat_win001_s14_eq_s12
#print axioms Sha256S14NegS12Xor4AndDs0.kat_win001_flip1_s14_neg_s12
#print axioms Sha256S14NegS12Xor4AndDs0.lamb_w64_dW31_zero_iff
#print axioms Sha256S14NegS12Xor4AndDs0.lamb_w64_ds0_w16_minus_d12_iff
#print axioms Sha256S14NegS12Xor4AndDs0.lamb_w64_dW32_zero_iff
#print axioms Sha256S14NegS12Xor4AndDs0.lamb_w64_ds0_w17_minus_d13_iff
#print axioms Sha256S14NegS12Xor4AndDs0.lamb_w64_r18_E_eq_k31_naf5_iff
#print axioms Sha256S14NegS12Xor4AndDs0.lamb_w64_r18_swapped_label_iff
#print axioms Sha256S14NegS12Xor4AndDs0.lamb_w64_r18_std_vs_swapped_disjoint

-- Complete public helper axiom audit
#print axioms Sha256S14NegS12Xor4AndDs0.s1_H32_eq
