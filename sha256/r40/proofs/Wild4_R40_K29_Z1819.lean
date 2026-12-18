/-
  Wild4_R40_K29_Z1819.lean
  Pure-kernel Lean 4 formalization for WILD RESEARCH MISSION #4:
    1. Exact r40-003 k ∈ {29, 30, 31} double-s1 Frobenius cancellation & commutator laws
       ([s1, s0], s1^2 = R2 ^ R6 ^ S20 ^ [R17, S10] ^ [R19, S10],
        hz3 = [s1, s0](s0(2^k)) = -(2<<k) iff k ∈ {29, 30, 31},
        and k = 31 MSB collapse Δs1(W[17]) = Δs0(W[13])).
    2. Exact s1 bijectivity, double-s1^-1 bijection (W[21] <-> (W[26], g24)),
       exact W[28] (h30/h35) fiber boolean characterization (2^28 carry-free + 2^24 carried = 17 * 2^24),
       and unlocked 40-round gauge-5 schedule lift theorem.
    3. Universal mod-2^k backward propagation through Steps 17..28 without Z1819 pre-assumptions,
       exact dE[21] (15 constant bits mod 2^29) and dA[17] (10 constant bits mod 2^29, mod 16 = 0xb),
       refutation of A[17]=0 on r40_003_k29_f40, constructive NAF minima (NAF(dA17)=5, NAF(dE21)=8),
       Z1819 Ch_23/Ch_24 exact bitwise lock theorem & Ch_25 collapse, and concrete 11-round (18..28)
       FIPS-180-4 S_29=0 witness with unlocked W[28] and open nonzero dE[22] = +2^29.

  Pure Lean 4 kernel only:
    - Zero external imports
    - Zero sorry / admit / axioms
    - Zero bv_decide / native_decide
    - Zero maxRecDepth / maxHeartbeats overrides
-/

namespace Wild4R40K29Z1819

/-! ## Section 1: SHA-256 Primitives (`BitVec 32`), Algebraic Ring Helpers, and Round Semantics -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  x.rotateRight n

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ (~~~e &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def comm (f g : BitVec 32 → BitVec 32) (x : BitVec 32) : BitVec 32 :=
  f (g x) ^^^ g (f x)

def K40 : Nat → BitVec 32
  |  0 => 0x428a2f98#32 |  1 => 0x71374491#32 |  2 => 0xb5c0fbcf#32 |  3 => 0xe9b5dba5#32
  |  4 => 0x3956c25b#32 |  5 => 0x59f111f1#32 |  6 => 0x923f82a4#32 |  7 => 0xab1c5ed5#32
  |  8 => 0xd807aa98#32 |  9 => 0x12835b01#32 | 10 => 0x243185be#32 | 11 => 0x550c7dc3#32
  | 12 => 0x72be5d74#32 | 13 => 0x80deb1fe#32 | 14 => 0x9bdc06a7#32 | 15 => 0xc19bf174#32
  | 16 => 0xe49b69c1#32 | 17 => 0xefbe4786#32 | 18 => 0x0fc19dc6#32 | 19 => 0x240ca1cc#32
  | 20 => 0x2de92c6f#32 | 21 => 0x4a7484aa#32 | 22 => 0x5cb0a9dc#32 | 23 => 0x76f988da#32
  | 24 => 0x983e5152#32 | 25 => 0xa831c66d#32 | 26 => 0xb00327c8#32 | 27 => 0xbf597fc7#32
  | 28 => 0xc6e00bf3#32 | 29 => 0xd5a79147#32 | 30 => 0x06ca6351#32 | 31 => 0x14292967#32
  | 32 => 0x27b70a85#32 | 33 => 0x2e1b2138#32 | 34 => 0x4d2c6dfc#32 | 35 => 0x53380d13#32
  | 36 => 0x650a7354#32 | 37 => 0x766a0abb#32 | 38 => 0x81c2c92e#32 | 39 => 0x92722c85#32
  |  _ => 0#32

def popNatAux : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => popNatAux n (x / 2) + x % 2

def popcount32 (x : BitVec 32) : Nat := popNatAux 32 x.toNat

structure Sha2Trace (W : Nat → BitVec 32) where
  A : Nat → BitVec 32
  E : Nat → BitVec 32
  ew_eq : ∀ t, 1 ≤ t →
    E t = A (t - 4) + E (t - 4) + S1 (E (t - 1)) + ch32 (E (t - 1)) (E (t - 2)) (E (t - 3)) + K40 t + W t
  a_eq : ∀ t, 1 ≤ t →
    A t = E (t - 4) + S1 (E (t - 1)) + ch32 (E (t - 1)) (E (t - 2)) (E (t - 3)) + K40 t + W t
          + S0 (A (t - 1)) + maj32 (A (t - 1)) (A (t - 2)) (A (t - 3))

theorem bv32_add_neg_self (x : BitVec 32) : x + -x = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

theorem bv32_neg_add_self (x : BitVec 32) : -x + x = 0#32 := by
  rw [BitVec.add_comm, bv32_add_neg_self]

theorem bv32_pair_diff (a1 b1 a2 b2 : BitVec 32) : (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

theorem bv32_sub_diff (a1 b1 a2 b2 : BitVec 32) : (a1 - b1) - (a2 - b2) = (a1 - a2) - (b1 - b2) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem bv32_add_cancel_right (a b c : BitVec 32) : (a + c) - (b + c) = a - b := by
  rw [bv32_pair_diff, BitVec.sub_self, BitVec.add_zero]

theorem bv32_sub_eq_iff_add {w : Nat} (a b c : BitVec w) : a - b = c ↔ a = c + b := by
  have hc : b + -b = 0#w := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
  constructor <;> intro h
  · rw [← h, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-b) b, hc, BitVec.add_zero]
  · rw [h, BitVec.sub_eq_add_neg, BitVec.add_assoc, hc, BitVec.add_zero]

theorem bv32_neg_eq_sub_neg {w : Nat} (x : BitVec w) : 0#w - x = -x := by
  rw [BitVec.sub_eq_add_neg, BitVec.zero_add]

theorem bv32_sub_swap {w : Nat} (x y z : BitVec w) : x - y = z ↔ y = x - z := by
  constructor <;> intro h
  · rw [bv32_sub_eq_iff_add] at h
    rw [eq_comm, bv32_sub_eq_iff_add, h, BitVec.add_comm]
  · have h' : x - z = y := h.symm
    rw [bv32_sub_eq_iff_add] at h'
    rw [bv32_sub_eq_iff_add, h', BitVec.add_comm]

theorem bv32_diff_cancel_mid (a b c : BitVec 32) : (a - c) - (b - c) = a - b := by
  have hc := bv32_add_neg_self c
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc a + -c + (-b + c) = (a + -b) + (c + -c) := by ac_rfl
    _ = a + -b := by rw [hc, BitVec.add_zero]

theorem bv32_zero_eq_add_sub (a b c : BitVec 32) (h : 0#32 = a + (b - c)) : a = c - b := by
  have ha : a + (b - c) = 0#32 := h.symm
  have hc := bv32_add_neg_self c
  have hb := bv32_add_neg_self b
  simp only [BitVec.sub_eq_add_neg] at ha ⊢
  calc a = a + (b + -b) + (c + -c) := by rw [hb, hc, BitVec.add_zero, BitVec.add_zero]
    _ = (a + (b + -c)) + (c + -b) := by ac_rfl
    _ = c + -b := by rw [ha, BitVec.zero_add]

theorem bv32_zero_eq_add_three (a b c d : BitVec 32) (h : 0#32 = a + b + c + d) :
    a = (-d - b) - c := by
  have ha : a + b + c + d = 0#32 := h.symm
  have hb := bv32_add_neg_self b
  have hc := bv32_add_neg_self c
  have hd := bv32_add_neg_self d
  simp only [BitVec.sub_eq_add_neg]
  calc a = a + (b + -b) + (c + -c) + (d + -d) := by rw [hb, hc, hd, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
    _ = (a + b + c + d) + (-d + -b + -c) := by ac_rfl
    _ = -d + -b + -c := by rw [ha, BitVec.zero_add]

theorem bv_getLsbD_ge {w i : Nat} (x : BitVec w) (hi : w ≤ i) : x.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : x.toNat < 2 ^ w := x.isLt
  have h2 : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hdiv : x.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h1 h2)
  simp [hdiv]

theorem bv_getLsbD_eq_decide {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = decide ((x.toNat / 2 ^ i) % 2 = 1) := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2 ^ i) with h | h <;> simp [h]

theorem nat_div_mod29_bit (x i : Nat) (hi : i < 29) :
    (x / 2 ^ i) % 2 = ((x % 2 ^ 29) / 2 ^ i) % 2 := by
  have hp : 2 ^ i * 2 ^ (29 - i) = 2 ^ 29 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
  have hpos : 0 < 2 ^ (29 - i) := Nat.pow_pos (by omega)
  have hq : x = 2 ^ 29 * (x / 2 ^ 29) + x % 2 ^ 29 := (Nat.div_add_mod x (2 ^ 29)).symm
  have hdiv : x / 2 ^ i = (x / 2 ^ 29) * 2 ^ (29 - i) + (x % 2 ^ 29) / 2 ^ i := by
    calc
      x / 2 ^ i = (2 ^ 29 * (x / 2 ^ 29) + x % 2 ^ 29) / 2 ^ i := by rw [← hq]
      _ = (2 ^ i * (2 ^ (29 - i) * (x / 2 ^ 29)) + x % 2 ^ 29) / 2 ^ i := by
        rw [← hp]; congr 2; rw [Nat.mul_assoc]
      _ = 2 ^ (29 - i) * (x / 2 ^ 29) + (x % 2 ^ 29) / 2 ^ i := by
        rw [Nat.mul_add_div (Nat.pow_pos (by omega))]
      _ = (x / 2 ^ 29) * 2 ^ (29 - i) + (x % 2 ^ 29) / 2 ^ i := by
        rw [Nat.mul_comm]
  have h2d : 2 ∣ 2 ^ (29 - i) := ⟨2 ^ (28 - i), by rw [← Nat.pow_succ']; congr 1; omega⟩
  obtain ⟨t, ht⟩ := h2d
  rw [hdiv, ht, Nat.mul_comm (x / 2 ^ 29), Nat.mul_assoc]
  omega

theorem bv32_sub_toNat_mod29 (x y : BitVec 32) :
    ((x - y).toNat : Int) % (2 ^ 29 : Int) = ((x.toNat : Int) - (y.toNat : Int)) % (2 ^ 29 : Int) := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt; have hy := y.isLt
  have hdiv : ((2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32) % 2 ^ 29 = (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 29 :=
    Nat.mod_mod_of_dvd _ ⟨8, by decide⟩
  omega

theorem bv32_add_toNat_mod29 (x y : BitVec 32) :
    ((x + y).toNat : Int) % (2 ^ 29 : Int) = ((x.toNat : Int) + (y.toNat : Int)) % (2 ^ 29 : Int) := by
  rw [BitVec.toNat_add]
  have hdiv : ((x.toNat + y.toNat) % 2 ^ 32) % 2 ^ 29 = (x.toNat + y.toNat) % 2 ^ 29 :=
    Nat.mod_mod_of_dvd _ ⟨8, by decide⟩
  omega

theorem bv_ew_diff (a1 e1 s1v c1 k w1 a2 e2 s2v c2 w2 : BitVec 32) :
    (a1 + e1 + s1v + c1 + k + w1) - (a2 + e2 + s2v + c2 + k + w2) =
      (a1 - a2) + (e1 - e2) + (s1v - s2v) + (c1 - c2) + (w1 - w2) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  have hk := bv32_add_neg_self k
  calc a1 + e1 + s1v + c1 + k + w1 + (-a2 + -e2 + -s2v + -c2 + -k + -w2)
      = (a1 + -a2) + (e1 + -e2) + (s1v + -s2v) + (c1 + -c2) + (w1 + -w2) + (k + -k) := by ac_rfl
    _ = (a1 + -a2) + (e1 + -e2) + (s1v + -s2v) + (c1 + -c2) + (w1 + -w2) := by rw [hk, BitVec.add_zero]

theorem bv_ae_diff (a1 s1v m1 a2 s2v m2 : BitVec 32) :
    (a1 - s1v - m1) - (a2 - s2v - m2) = (a1 - a2) - (s1v - s2v) - (m1 - m2) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem trace_ae_elim {W : Nat → BitVec 32} (T : Sha2Trace W) (t : Nat) (ht : 1 ≤ t) :
    T.E t - T.A t = T.A (t - 4) - S0 (T.A (t - 1)) - maj32 (T.A (t - 1)) (T.A (t - 2)) (T.A (t - 3)) := by
  rw [T.ew_eq t ht, T.a_eq t ht]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  have h1 : T.E (t - 4) + -T.E (t - 4) = 0#32 := bv32_add_neg_self _
  have h2 : S1 (T.E (t - 1)) + -S1 (T.E (t - 1)) = 0#32 := bv32_add_neg_self _
  have h3 : ch32 (T.E (t - 1)) (T.E (t - 2)) (T.E (t - 3)) + -ch32 (T.E (t - 1)) (T.E (t - 2)) (T.E (t - 3)) = 0#32 := bv32_add_neg_self _
  have h4 : K40 t + -K40 t = 0#32 := bv32_add_neg_self _
  have h5 : W t + -W t = 0#32 := bv32_add_neg_self _
  calc _ = T.A (t - 4) + -S0 (T.A (t - 1)) + -maj32 (T.A (t - 1)) (T.A (t - 2)) (T.A (t - 3)) +
        (T.E (t - 4) + -T.E (t - 4)) + (S1 (T.E (t - 1)) + -S1 (T.E (t - 1))) +
        (ch32 (T.E (t - 1)) (T.E (t - 2)) (T.E (t - 3)) + -ch32 (T.E (t - 1)) (T.E (t - 2)) (T.E (t - 3))) +
        (K40 t + -K40 t) + (W t + -W t) := by ac_rfl
    _ = _ := by rw [h1, h2, h3, h4, h5]; simp only [BitVec.add_zero]

/-! ## Section 2: `XorLinear` Kernel, Frobenius `s1^2` Collapse & `k ≥ 29` Thresholds -/

def R2  (x : BitVec 32) : BitVec 32 := rotr32 x 2
def R6  (x : BitVec 32) : BitVec 32 := rotr32 x 6
def R17 (x : BitVec 32) : BitVec 32 := rotr32 x 17
def R19 (x : BitVec 32) : BitVec 32 := rotr32 x 19
def S10 (x : BitVec 32) : BitVec 32 := x >>> 10
def S20 (x : BitVec 32) : BitVec 32 := x >>> 20

structure XorLinear (f : BitVec 32 → BitVec 32) : Prop where
  map_zero : f 0#32 = 0#32
  map_xor  : ∀ a b : BitVec 32, f (a ^^^ b) = f a ^^^ f b

def basisPrefixXor : Nat → BitVec 32 → BitVec 32
  | 0, _ => 0#32
  | n + 1, x => basisPrefixXor n x ^^^ (if x.getLsbD n then (1#32 <<< n) else 0#32)

theorem basisPrefixXor_getLsbD (n : Nat) (x : BitVec 32) (i : Nat) (hi : i < 32) :
    (basisPrefixXor n x).getLsbD i = (decide (i < n) && x.getLsbD i) := by
  induction n generalizing i with
  | zero => simp [basisPrefixXor]
  | succ n ih =>
      simp only [basisPrefixXor, BitVec.getLsbD_xor, ih i hi]
      by_cases hxn : x.getLsbD n = true
      · simp [hxn, BitVec.getLsbD_shiftLeft]
        by_cases hin : i < n
        · have hlt : i < n + 1 := Nat.lt_succ_of_lt hin
          simp [hin, hlt, hi]
        · by_cases hie : i = n
          · subst hie; simp [hin, hxn, hi]
          · have hgt : n < i := Nat.lt_of_le_of_ne (Nat.not_lt.mp hin) (Ne.symm hie)
            have hn1 : ¬ (i < n + 1) := by omega
            simp [hin, hn1, hi, show i - n ≠ 0 by omega]
      · have hxf : x.getLsbD n = false := Bool.eq_false_iff.mpr hxn
        simp [hxf]
        by_cases hin : i < n
        · simp [hin, Nat.lt_succ_of_lt hin]
        · by_cases hie : i = n
          · subst hie; simp [hin, hxf]
          · have hn1 : ¬ (i < n + 1) := by omega
            simp [hin, hn1]

theorem basisPrefixXor_32 (x : BitVec 32) : basisPrefixXor 32 x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [basisPrefixXor_getLsbD 32 x i hi]
  simp [hi]

theorem xorLinear_apply_basisPrefix {f g : BitVec 32 → BitVec 32}
    (hf : XorLinear f) (hg : XorLinear g)
    (n : Nat) (hn : n ≤ 32) (x : BitVec 32)
    (hbasis : ∀ k : Fin 32, f (1#32 <<< k.val) = g (1#32 <<< k.val)) :
    f (basisPrefixXor n x) = g (basisPrefixXor n x) := by
  induction n with
  | zero => simp [basisPrefixXor, hf.map_zero, hg.map_zero]
  | succ n ih =>
      have hn' : n ≤ 32 := Nat.le_of_lt hn
      simp only [basisPrefixXor, hf.map_xor, hg.map_xor, ih hn']
      by_cases hxn : x.getLsbD n = true
      · simp [hxn, hbasis ⟨n, hn⟩]
      · have hxf : x.getLsbD n = false := Bool.eq_false_iff.mpr hxn
        simp [hxf, hf.map_zero, hg.map_zero]

theorem xorLinear_eq_of_basis {f g : BitVec 32 → BitVec 32}
    (hf : XorLinear f) (hg : XorLinear g)
    (hbasis : ∀ k : Fin 32, f (1#32 <<< k.val) = g (1#32 <<< k.val)) :
    ∀ x : BitVec 32, f x = g x := by
  intro x
  rw [← basisPrefixXor_32 x]
  exact xorLinear_apply_basisPrefix hf hg 32 (Nat.le_refl 32) x hbasis

theorem xl_id : XorLinear (fun x : BitVec 32 => x) where
  map_zero := rfl
  map_xor _ _ := rfl

theorem xl_rotr (n : Nat) : XorLinear (fun x => rotr32 x n) where
  map_zero := by apply BitVec.eq_of_getLsbD_eq; intro i _; simp [rotr32, BitVec.getLsbD_rotateRight]
  map_xor a b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [rotr32, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    by_cases hlt : i < 32 - n % 32
    · simp [hlt]
    · simp [hlt]

theorem xl_ushiftRight (n : Nat) : XorLinear (fun x => x >>> n) where
  map_zero := by apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  map_xor a b := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

theorem xl_xor {f g : BitVec 32 → BitVec 32} (hf : XorLinear f) (hg : XorLinear g) :
    XorLinear (fun x => f x ^^^ g x) where
  map_zero := by simp [hf.map_zero, hg.map_zero]
  map_xor a b := by
    simp only [hf.map_xor, hg.map_xor]
    rw [BitVec.xor_assoc, BitVec.xor_assoc]
    congr 1
    rw [← BitVec.xor_assoc, BitVec.xor_comm (f b) (g a), BitVec.xor_assoc]

theorem xl_comp {f g : BitVec 32 → BitVec 32} (hf : XorLinear f) (hg : XorLinear g) :
    XorLinear (fun x => f (g x)) where
  map_zero := by simp [hg.map_zero, hf.map_zero]
  map_xor a b := by simp [hg.map_xor, hf.map_xor]

theorem xl_s0 : XorLinear s0 := xl_xor (xl_xor (xl_rotr 7) (xl_rotr 18)) (xl_ushiftRight 3)
theorem xl_s1 : XorLinear s1 := xl_xor (xl_xor (xl_rotr 17) (xl_rotr 19)) (xl_ushiftRight 10)
theorem xl_S0 : XorLinear S0 := xl_xor (xl_xor (xl_rotr 2) (xl_rotr 13)) (xl_rotr 22)
theorem xl_S1 : XorLinear S1 := xl_xor (xl_xor (xl_rotr 6) (xl_rotr 11)) (xl_rotr 25)

/-- Characteristic-2 Frobenius cancellation: `[R17, R19] x = 0` for all `x : BitVec 32`. -/
theorem frobenius_r17_r19_cancel : ∀ x : BitVec 32, comm R17 R19 x = 0#32 := by
  have h1 : XorLinear (comm R17 R19) :=
    xl_xor (xl_comp (xl_rotr 17) (xl_rotr 19)) (xl_comp (xl_rotr 19) (xl_rotr 17))
  have h2 : XorLinear (fun _ => 0#32) := ⟨rfl, fun _ _ => by simp⟩
  exact xorLinear_eq_of_basis h1 h2 (by decide)

/-- Universal double-`s1` identity on all `x : BitVec 32`:
    `s1 (s1 x) = R2 x ^^^ R6 x ^^^ S20 x ^^^ comm R17 S10 x ^^^ comm R19 S10 x`. -/
theorem s1_s1_exact_commutator :
    ∀ x : BitVec 32,
      s1 (s1 x) = R2 x ^^^ R6 x ^^^ S20 x ^^^ comm R17 S10 x ^^^ comm R19 S10 x := by
  have h1 : XorLinear (fun x => s1 (s1 x)) := xl_comp xl_s1 xl_s1
  have h2 : XorLinear (fun x => R2 x ^^^ R6 x ^^^ S20 x ^^^ comm R17 S10 x ^^^ comm R19 S10 x) :=
    xl_xor (xl_xor (xl_xor (xl_xor (xl_rotr 2) (xl_rotr 6)) (xl_ushiftRight 20))
      (xl_xor (xl_comp (xl_rotr 17) (xl_ushiftRight 10)) (xl_comp (xl_ushiftRight 10) (xl_rotr 17))))
      (xl_xor (xl_comp (xl_rotr 19) (xl_ushiftRight 10)) (xl_comp (xl_ushiftRight 10) (xl_rotr 19)))
  exact xorLinear_eq_of_basis h1 h2 (by decide)

theorem comm_s1_s0_unit_iff :
    ∀ k : Nat, k < 32 → (comm s1 s0 (1#32 <<< k) = 0#32 ↔ 28 ≤ k) := by
  have hfin : ∀ k : Fin 32, comm s1 s0 (1#32 <<< k.val) = 0#32 ↔ 28 ≤ k.val := by decide
  intro k hk; exact hfin ⟨k, hk⟩

theorem comm_r17_s10_unit_iff :
    ∀ k : Nat, k < 32 → (comm R17 S10 (1#32 <<< k) = 0#32 ↔ (27 ≤ k) ∨ (10 ≤ k ∧ k < 17)) := by
  have hfin : ∀ k : Fin 32, comm R17 S10 (1#32 <<< k.val) = 0#32 ↔ (27 ≤ k.val) ∨ (10 ≤ k.val ∧ k.val < 17) := by decide
  intro k hk; exact hfin ⟨k, hk⟩

theorem comm_r19_s10_unit_iff :
    ∀ k : Nat, k < 32 → (comm R19 S10 (1#32 <<< k) = 0#32 ↔ (29 ≤ k) ∨ (10 ≤ k ∧ k < 19)) := by
  have hfin : ∀ k : Fin 32, comm R19 S10 (1#32 <<< k.val) = 0#32 ↔ (29 ≤ k.val) ∨ (10 ≤ k.val ∧ k.val < 19) := by decide
  intro k hk; exact hfin ⟨k, hk⟩

theorem s1_s1_unit_shift_iff :
    ∀ k : Nat, k < 32 →
      (s1 (s1 (1#32 <<< k)) = ((1#32 <<< k) >>> 2) ^^^ ((1#32 <<< k) >>> 6) ^^^ ((1#32 <<< k) >>> 20) ↔
        (29 ≤ k) ∨ (10 ≤ k ∧ k < 17)) := by
  have hfin : ∀ k : Fin 32,
      (s1 (s1 (1#32 <<< k.val)) = ((1#32 <<< k.val) >>> 2) ^^^ ((1#32 <<< k.val) >>> 6) ^^^ ((1#32 <<< k.val) >>> 20) ↔
        (29 ≤ k.val) ∨ (10 ≤ k.val ∧ k.val < 17)) := by decide
  intro k hk; exact hfin ⟨k, hk⟩

/-- Exact Frobenius + zero-wraparound threshold `k ∈ {29, 30, 31}`. -/
theorem s1_s1_threshold_ge29 :
    ∀ k : Nat, k < 32 →
      ((s1 (s1 (1#32 <<< k)) = ((1#32 <<< k) >>> 2) ^^^ ((1#32 <<< k) >>> 6) ^^^ ((1#32 <<< k) >>> 20) ∧
        ((1#32 <<< k) >>> 20) ≠ 0#32) ↔ 29 ≤ k) := by
  have hfin : ∀ k : Fin 32,
      ((s1 (s1 (1#32 <<< k.val)) = ((1#32 <<< k.val) >>> 2) ^^^ ((1#32 <<< k.val) >>> 6) ^^^ ((1#32 <<< k.val) >>> 20) ∧
        ((1#32 <<< k.val) >>> 20) ≠ 0#32) ↔ 29 ≤ k.val) := by decide
  intro k hk; exact hfin ⟨k, hk⟩

/-- Weight collapse at `k ≥ 29`: `hw(s1(s1(2^k)))`: `4 → 3` and `hw(s0(s1(s1(2^k))))`: `10 → 7`
    via `SHR_3(2^{k-6}) = ROTR_7(2^{k-2}) = 2^{k-9}`. -/
theorem s0_s1_s1_hw_drop_k29_31 :
    ∀ k : Nat, k < 32 →
      ((29 ≤ k ∧ popcount32 (s1 (s1 (1#32 <<< k))) = 3 ∧ popcount32 (s0 (s1 (s1 (1#32 <<< k)))) = 7) ∨
       (k = 28 ∧ popcount32 (s1 (s1 (1#32 <<< k))) = 4 ∧ popcount32 (s0 (s1 (s1 (1#32 <<< k)))) = 10) ∨
       (k < 28)) := by
  have hfin : ∀ k : Fin 32,
      ((29 ≤ k.val ∧ popcount32 (s1 (s1 (1#32 <<< k.val))) = 3 ∧ popcount32 (s0 (s1 (s1 (1#32 <<< k.val)))) = 7) ∨
       (k.val = 28 ∧ popcount32 (s1 (s1 (1#32 <<< k.val))) = 4 ∧ popcount32 (s0 (s1 (s1 (1#32 <<< k.val)))) = 10) ∨
       (k.val < 28)) := by decide
  intro k hk; exact hfin ⟨k, hk⟩

/-- Exact `hz3` commutator theorem: `[s1, s0](s0(2^k)) = 2 << k` iff `k ∈ {29, 30, 31}`. -/
theorem hz3_commutator_iff :
    ∀ k : Nat, k < 32 →
      (comm s1 s0 (s0 (1#32 <<< k)) = (2#32 <<< k) ↔ 29 ≤ k) := by
  have hfin : ∀ k : Fin 32, comm s1 s0 (s0 (1#32 <<< k.val)) = (2#32 <<< k.val) ↔ 29 ≤ k.val := by decide
  intro k hk; exact hfin ⟨k, hk⟩

/-- Exact `k = 31` MSB collapse in `hz3`: `[s1, s0](s0(2^31)) = 0` and `-(2 << 31) = 0`,
    verified against concrete `r40_003_k29_f40` and `best_k31_f6x42` schedules. -/
theorem hz3_k31_msb_collapse :
    comm s1 s0 (s0 (1#32 <<< 31)) = 0#32 ∧ (-(2#32 <<< 31) = 0#32) ∧
    ((s1 0x70d87f79#32 - s1 0x6e6a00b9#32) - (s0 0x06f21522#32 - s0 0x07f305a8#32) = -(2#32 <<< 29)) ∧
    ((s1 0xbcb9fdb2#32 - s1 0xc67402b2#32) - (s0 0xcae5874c#32 - s0 0xcee1c564#32) = 0#32) := by
  decide

/-! ## Section 3: `s1` Bijectivity, Double-`s1⁻¹` Gauge Map, `W[28]` Fiber & Gauge-5 40R Lift -/

def s1InvCol : Nat → BitVec 32
  |  0 => 0x2ccfffed#32 |  1 => 0x75500037#32 |  2 => 0xeaa0006e#32 |  3 => 0x589d5570#32
  |  4 => 0xb13aaae0#32 |  5 => 0xc367ff81#32 |  6 => 0x27dd5543#32 |  7 => 0x4fbaaa86#32
  |  8 => 0xb3baaae1#32 |  9 => 0xc667ff83#32 | 10 => 0x2ddd5547#32 | 11 => 0x5bbaaa8e#32
  | 12 => 0x9bbaaaf1#32 | 13 => 0x9667ffa3#32 | 14 => 0x8ddd5507#32 | 15 => 0x9667ffa2#32
  | 16 => 0x8ddd5505#32 | 17 => 0x9667ffa6#32 | 18 => 0x8ddd550d#32 | 19 => 0x9667ffb6#32
  | 20 => 0x8ddd552d#32 | 21 => 0x9667fff6#32 | 22 => 0x8ddd55ad#32 | 23 => 0x9667fef6#32
  | 24 => 0x8ddd57ad#32 | 25 => 0xbaa8051b#32 | 26 => 0xf88d5f9a#32 | 27 => 0x50081575#32
  | 28 => 0xa0102aea#32 | 29 => 0xe132ff95#32 | 30 => 0x6377556b#32 | 31 => 0xc6eeaad6#32
  |  _ => 0#32

def s1InvAux : Nat → BitVec 32 → BitVec 32
  | 0, _ => 0#32
  | n + 1, y => s1InvAux n y ^^^ (if y.getLsbD n then s1InvCol n else 0#32)

def s1Inv (y : BitVec 32) : BitVec 32 := s1InvAux 32 y

theorem xl_s1InvAux (n : Nat) : XorLinear (s1InvAux n) where
  map_zero := by
    induction n with
    | zero => simp [s1InvAux]
    | succ n ih => simp [s1InvAux, ih]
  map_xor a b := by
    induction n with
    | zero => simp [s1InvAux]
    | succ n ih =>
        simp only [s1InvAux, ih, BitVec.getLsbD_xor]
        have hc : ∀ x y z : BitVec 32, (x ^^^ z) ^^^ (y ^^^ z) = x ^^^ y := by
          intro x y z; apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
          cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
        cases ha : a.getLsbD n <;> cases hb : b.getLsbD n
        · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
        · simp only [Bool.xor_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
          exact BitVec.xor_assoc _ _ _
        · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
          rw [BitVec.xor_assoc, BitVec.xor_comm (s1InvAux n b) (s1InvCol n), ← BitVec.xor_assoc]
        · simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
          exact (hc (s1InvAux n a) (s1InvAux n b) (s1InvCol n)).symm

theorem xl_s1Inv : XorLinear s1Inv := xl_s1InvAux 32

theorem s1_s1Inv (y : BitVec 32) : s1 (s1Inv y) = y :=
  xorLinear_eq_of_basis (xl_comp xl_s1 xl_s1Inv) xl_id (by decide) y

theorem s1Inv_s1 (x : BitVec 32) : s1Inv (s1 x) = x :=
  xorLinear_eq_of_basis (xl_comp xl_s1Inv xl_s1) xl_id (by decide) x

def w21ToG24 (c21 c26 w21 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let w26 := s1Inv (c21 - w21)
  let g24 := s1Inv (w26 - c26)
  (w26, g24)

def g24ToW21 (c21 c26 g24 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let w26 := s1 g24 + c26
  let w21 := c21 - s1 w26
  (w26, w21)

/-- Exact double-`s1^-1` bijection `W[21] ↔ (W[26], g24)` when `W[28]` is locked onto core `C`. -/
theorem w21_g24_bijection (c21 c26 w21 g24 : BitVec 32) :
    (g24ToW21 c21 c26 g24).2 = w21 ↔ (w21ToG24 c21 c26 w21).2 = g24 := by
  simp only [g24ToW21, w21ToG24]
  constructor
  · intro h
    have h1 : s1 (s1 g24 + c26) = c21 - w21 := (bv32_sub_swap c21 (s1 (s1 g24 + c26)) w21).mp h
    rw [← h1, s1Inv_s1]
    have h2 : s1 g24 + c26 - c26 = s1 g24 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv32_add_neg_self, BitVec.add_zero]
    rw [h2, s1Inv_s1]
  · intro h
    have h1 : s1 g24 = s1Inv (c21 - w21) - c26 := by rw [← h, s1_s1Inv]
    have h2 : s1 g24 + c26 = s1Inv (c21 - w21) := ((bv32_sub_eq_iff_add (s1Inv (c21 - w21)) c26 (s1 g24)).mp h1.symm).symm
    rw [h2, s1_s1Inv]
    exact (bv32_sub_swap c21 (c21 - w21) w21).mpr rfl

def isW28Fiber (w28L : BitVec 32) : Prop :=
  s1 w28L - s1 (w28L - 0x20000000#32) = 0x00080c00#32

def isW28FiberBool (w28L : BitVec 32) : Prop :=
  (w28L.getLsbD 29 = true ∧
    (s1 w28L).getLsbD 19 = true ∧ (s1 w28L).getLsbD 12 = true ∧ (s1 w28L).getLsbD 10 = false) ∨
  (w28L.getLsbD 29 = false ∧ w28L.getLsbD 30 = true ∧
    (s1 w28L).getLsbD 20 = true ∧ (s1 w28L).getLsbD 19 = false ∧
    (s1 w28L).getLsbD 13 = true ∧ (s1 w28L).getLsbD 12 = false ∧
    (s1 w28L).getLsbD 11 = false ∧ (s1 w28L).getLsbD 10 = true)

theorem xor_eq_add_of_and_zero {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) :
    x ^^^ y = x + y := by
  have hcarry : ∀ i : Nat, BitVec.carry i x y false = false := by
    intro i
    induction i with
    | zero => exact BitVec.carry_zero
    | succ i ih =>
        rw [BitVec.carry_succ, ih]
        have hi : (x &&& y).getLsbD i = false := by rw [h]; simp
        rw [BitVec.getLsbD_and] at hi
        cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all [Bool.atLeastTwo]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, hcarry i]
  simp

theorem agreeLow_add {w k : Nat} {aL aR bL bR : BitVec w}
    (ha : ∀ i, i < k → aL.getLsbD i = aR.getLsbD i)
    (hb : ∀ i, i < k → bL.getLsbD i = bR.getLsbD i) :
    ∀ i, i < k → (aL + bL).getLsbD i = (aR + bR).getLsbD i := by
  have hcar : ∀ i, i ≤ k → BitVec.carry i aL bL false = BitVec.carry i aR bR false := by
    intro i hi
    induction i with
    | zero => rw [BitVec.carry_zero, BitVec.carry_zero]
    | succ i ih =>
        rw [BitVec.carry_succ, BitVec.carry_succ, ih (Nat.le_of_lt hi)]
        rw [ha i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)]
        rw [hb i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)]
  intro i hi
  by_cases hiw : i < w
  · rw [BitVec.getLsbD_add hiw, BitVec.getLsbD_add hiw, ha i hi, hb i hi, hcar i (Nat.le_of_lt hi)]
  · rw [bv_getLsbD_ge (aL + bL) (Nat.le_of_not_lt hiw), bv_getLsbD_ge (aR + bR) (Nat.le_of_not_lt hiw)]

theorem agreeLow_sub_zero_iff_eq {w k : Nat} (x y : BitVec w) :
    (∀ i, i < k → (x - y).getLsbD i = false) ↔ (∀ i, i < k → x.getLsbD i = y.getLsbD i) := by
  constructor
  · intro hsub i hi
    have h1 := agreeLow_add (aL := x - y) (aR := 0#w) (bL := y) (bR := y)
      (fun j hj => by rw [hsub j hj]; simp) (fun _ _ => rfl) i hi
    have hxy : (x - y) + y = x := BitVec.sub_add_cancel x y
    have h0y : 0#w + y = y := BitVec.zero_add y
    rwa [hxy, h0y] at h1
  · intro hxy i hi
    have hind : ∀ m, m ≤ k →
        (∀ j, j < m → (x - y).getLsbD j = false) ∧ BitVec.carry m y (x - y) false = false := by
      intro m hm
      induction m with
      | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), BitVec.carry_zero⟩
      | succ m ih =>
          obtain ⟨ihb, ihc⟩ := ih (Nat.le_of_lt hm)
          have hadd_eq : y + (x - y) = x := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
          by_cases hmw : m < w
          · have hm_bit : (y + (x - y)).getLsbD m = x.getLsbD m := by rw [hadd_eq]
            rw [BitVec.getLsbD_add hmw, ihc, hxy m hm] at hm_bit
            have hxy_m : (x - y).getLsbD m = false := by
              cases hy : y.getLsbD m <;> cases hsm : (x - y).getLsbD m <;> simp_all
            have hcar_succ : BitVec.carry (m + 1) y (x - y) false = false := by
              rw [BitVec.carry_succ, ihc, hxy_m]; cases y.getLsbD m <;> rfl
            exact ⟨fun j hj => if hjm : j = m then hjm ▸ hxy_m else ihb j (by omega), hcar_succ⟩
          · have hxy_m : (x - y).getLsbD m = false := bv_getLsbD_ge (x - y) (Nat.le_of_not_lt hmw)
            have hcar_succ : BitVec.carry (m + 1) y (x - y) false = false := by
              rw [BitVec.carry_succ, ihc, hxy_m]; cases y.getLsbD m <;> rfl
            exact ⟨fun j hj => if hjm : j = m then hjm ▸ hxy_m else ihb j (by omega), hcar_succ⟩
    exact (hind k (Nat.le_refl k)).1 i hi

theorem agreeLow_sub {w k : Nat} {aL aR bL bR : BitVec w}
    (ha : ∀ i, i < k → aL.getLsbD i = aR.getLsbD i)
    (hb : ∀ i, i < k → bL.getLsbD i = bR.getLsbD i) :
    ∀ i, i < k → (aL - bL).getLsbD i = (aR - bR).getLsbD i := by
  have h0 : ∀ i, i < k → ((aL - bL) - (aR - bR)).getLsbD i = false := by
    have heq : (aL - bL) - (aR - bR) = (aL - aR) - (bL - bR) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have ha0 := (agreeLow_sub_zero_iff_eq aL aR).mpr ha
    have hb0 := (agreeLow_sub_zero_iff_eq bL bR).mpr hb
    have hdiff : ∀ i, i < k → (aL - aR).getLsbD i = (bL - bR).getLsbD i :=
      fun i hi => by rw [ha0 i hi, hb0 i hi]
    intro i hi
    rw [heq]
    exact (agreeLow_sub_zero_iff_eq (aL - aR) (bL - bR)).mpr hdiff i hi
  exact (agreeLow_sub_zero_iff_eq (aL - bL) (aR - bR)).mp h0

theorem agreeLow_neg {w k : Nat} {aL aR : BitVec w}
    (ha : ∀ i, i < k → aL.getLsbD i = aR.getLsbD i) :
    ∀ i, i < k → (-aL).getLsbD i = (-aR).getLsbD i := by
  intro i hi
  rw [← bv32_neg_eq_sub_neg aL, ← bv32_neg_eq_sub_neg aR]
  exact agreeLow_sub (fun _ _ => rfl) ha i hi

theorem agreeLow_neg_pow2 (x y : BitVec 32) (k : Nat)
    (hdiff : x - y = -(1#32 <<< k)) :
    ∀ i, i < k → x.getLsbD i = y.getLsbD i := by
  apply (agreeLow_sub_zero_iff_eq x y).mp
  intro i hi
  rw [hdiff]
  have h0 : ∀ j, j < k → (1#32 <<< k).getLsbD j = (0#32).getLsbD j := by
    intro j hj; simp [BitVec.getLsbD_shiftLeft]; intro _ hkj; omega
  have hneg := agreeLow_neg h0 i hi
  have hnz : -(0#32) = 0#32 := by decide
  rw [hnz] at hneg
  rwa [show (0#32).getLsbD i = false by simp] at hneg

theorem top3_diff_sub_2_29 (w28L : BitVec 32) :
    let w28R := w28L - 0x20000000#32
    let b29 := w28L.getLsbD 29
    let b30 := w28L.getLsbD 30
    w28R = w28L ^^^ (if b29 then 0x20000000#32 else if b30 then 0x60000000#32 else 0xe0000000#32) := by
  intro w28R b29 b30
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlow : ∀ j, j < 29 → (w28L - w28R).getLsbD j = false := by
    intro j hj
    have hdiff : w28L - w28R = 0x20000000#32 := by
      dsimp [w28R]
      calc w28L - (w28L - 0x20000000#32)
          = (w28L + -w28L) + 0x20000000#32 := by simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
        _ = 0x20000000#32 := by rw [bv32_add_neg_self, BitVec.zero_add]
    rw [hdiff]
    have hd : ∀ k : Fin 29, (0x20000000#32).getLsbD k.val = false := by decide
    exact hd ⟨j, hj⟩
  have heq_low := (agreeLow_sub_zero_iff_eq w28L w28R).mp hlow
  by_cases hi29 : i < 29
  · have hm : (if b29 then 0x20000000#32 else if b30 then 0x60000000#32 else 0xe0000000#32).getLsbD i = false := by
      have hfin : ∀ j : Fin 29,
          (0x20000000#32).getLsbD j.val = false ∧
          (0x60000000#32).getLsbD j.val = false ∧
          (0xe0000000#32).getLsbD j.val = false := by decide
      cases b29 <;> cases b30 <;> simp [hfin ⟨i, hi29⟩]
    rw [BitVec.getLsbD_xor, hm, Bool.xor_false, (heq_low i hi29).symm]
  · have hhi : i = 29 ∨ i = 30 ∨ i = 31 := by omega
    have hsub_toNat : w28R.toNat = (2^32 - 2^29 + w28L.toNat) % 2^32 :=
      BitVec.toNat_sub w28L 0x20000000#32
    let q := w28L.toNat / 2^29
    have hq : q < 8 := by have := w28L.isLt; omega
    have h_div : w28R.toNat / 2^29 = (q + 7) % 8 := by
      have := w28L.isLt; omega
    have hbit_L : ∀ j, j < 3 → w28L.getLsbD (29 + j) = decide ((q / 2^j) % 2 = 1) := by
      intro j _; rw [bv_getLsbD_eq_decide, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hbit_R : ∀ j, j < 3 → w28R.getLsbD (29 + j) = decide ((((q + 7) % 8) / 2^j) % 2 = 1) := by
      intro j _; rw [bv_getLsbD_eq_decide, Nat.pow_add, ← Nat.div_div_eq_div_mul, h_div]
    have h20_29 : (0x20000000#32).getLsbD 29 = true := by decide
    have h20_30 : (0x20000000#32).getLsbD 30 = false := by decide
    have h20_31 : (0x20000000#32).getLsbD 31 = false := by decide
    have h60_29 : (0x60000000#32).getLsbD 29 = true := by decide
    have h60_30 : (0x60000000#32).getLsbD 30 = true := by decide
    have h60_31 : (0x60000000#32).getLsbD 31 = false := by decide
    have he0_29 : (0xe0000000#32).getLsbD 29 = true := by decide
    have he0_30 : (0xe0000000#32).getLsbD 30 = true := by decide
    have he0_31 : (0xe0000000#32).getLsbD 31 = true := by decide
    have hb29 : b29 = decide (q % 2 = 1) := by
      have h := hbit_L 0 (by omega); simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h; exact h
    have hb30 : b30 = decide ((q / 2) % 2 = 1) := by
      have h := hbit_L 1 (by omega); simp only [Nat.pow_one] at h; exact h
    rcases hhi with rfl | rfl | rfl
    · rw [BitVec.getLsbD_xor, show (29 : Nat) = 29 + 0 by rfl, hbit_R 0 (by omega), hbit_L 0 (by omega)]
      simp only [Nat.pow_zero, Nat.div_one]
      rw [apply_ite (fun v : BitVec 32 => v.getLsbD 29), apply_ite (fun v : BitVec 32 => v.getLsbD 29)]
      rw [hb29, hb30, h20_29, h60_29, he0_29]
      have hchk : ∀ qv : Fin 8,
          decide ((qv.val + 7) % 8 % 2 = 1) =
            (decide (qv.val % 2 = 1) ^^
             (if decide (qv.val % 2 = 1) then true else if decide (qv.val / 2 % 2 = 1) then true else true)) := by decide
      exact hchk ⟨q, hq⟩
    · rw [BitVec.getLsbD_xor, show (30 : Nat) = 29 + 1 by rfl, hbit_R 1 (by omega), hbit_L 1 (by omega)]
      simp only [Nat.pow_one]
      rw [apply_ite (fun v : BitVec 32 => v.getLsbD 30), apply_ite (fun v : BitVec 32 => v.getLsbD 30)]
      rw [hb29, hb30, h20_30, h60_30, he0_30]
      have hchk : ∀ qv : Fin 8,
          decide (((qv.val + 7) % 8) / 2 % 2 = 1) =
            (decide (qv.val / 2 % 2 = 1) ^^
             (if decide (qv.val % 2 = 1) then false else if decide (qv.val / 2 % 2 = 1) then true else true)) := by decide
      exact hchk ⟨q, hq⟩
    · rw [BitVec.getLsbD_xor, show (31 : Nat) = 29 + 2 by rfl, hbit_R 2 (by omega), hbit_L 2 (by omega)]
      rw [apply_ite (fun v : BitVec 32 => v.getLsbD 31), apply_ite (fun v : BitVec 32 => v.getLsbD 31)]
      rw [hb29, hb30, h20_31, h60_31, he0_31]
      have hchk : ∀ qv : Fin 8,
          decide (((qv.val + 7) % 8) / 4 % 2 = 1) =
            (decide (qv.val / 4 % 2 = 1) ^^
             (if decide (qv.val % 2 = 1) then false else if decide (qv.val / 2 % 2 = 1) then false else true)) := by decide
      exact hchk ⟨q, hq⟩

theorem top3_diff_add_2_29 (xL : BitVec 32) :
    let xR := xL + 0x20000000#32
    let b29 := xL.getLsbD 29
    let b30 := xL.getLsbD 30
    xR = xL ^^^ (if b29 && b30 then 0xe0000000#32 else if b29 then 0x60000000#32 else 0x20000000#32) := by
  intro xR b29 b30
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlow : ∀ j, j < 29 → (xL - xR).getLsbD j = false := by
    intro j hj
    have hdiff : xL - xR = 0xe0000000#32 := by
      dsimp [xR]
      calc xL - (xL + 0x20000000#32)
          = (xL + -xL) + -0x20000000#32 := by simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
        _ = 0xe0000000#32 := by rw [bv32_add_neg_self, BitVec.zero_add]; decide
    rw [hdiff]
    have hd : ∀ k : Fin 29, (0xe0000000#32).getLsbD k.val = false := by decide
    exact hd ⟨j, hj⟩
  have heq_low := (agreeLow_sub_zero_iff_eq xL xR).mp hlow
  by_cases hi29 : i < 29
  · have hm : (if b29 && b30 then 0xe0000000#32 else if b29 then 0x60000000#32 else 0x20000000#32).getLsbD i = false := by
      have hfin : ∀ j : Fin 29,
          (0x20000000#32).getLsbD j.val = false ∧
          (0x60000000#32).getLsbD j.val = false ∧
          (0xe0000000#32).getLsbD j.val = false := by decide
      cases b29 <;> cases b30 <;> simp [hfin ⟨i, hi29⟩]
    rw [BitVec.getLsbD_xor, hm, Bool.xor_false, (heq_low i hi29).symm]
  · have hhi : i = 29 ∨ i = 30 ∨ i = 31 := by omega
    have hadd_toNat : xR.toNat = (xL.toNat + 2^29) % 2^32 :=
      BitVec.toNat_add xL 0x20000000#32
    let q := xL.toNat / 2^29
    have hq : q < 8 := by have := xL.isLt; omega
    have h_div : xR.toNat / 2^29 = (q + 1) % 8 := by
      have := xL.isLt; omega
    have hbit_L : ∀ j, j < 3 → xL.getLsbD (29 + j) = decide ((q / 2^j) % 2 = 1) := by
      intro j _; rw [bv_getLsbD_eq_decide, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hbit_R : ∀ j, j < 3 → xR.getLsbD (29 + j) = decide ((((q + 1) % 8) / 2^j) % 2 = 1) := by
      intro j _; rw [bv_getLsbD_eq_decide, Nat.pow_add, ← Nat.div_div_eq_div_mul, h_div]
    have h20_29 : (0x20000000#32).getLsbD 29 = true := by decide
    have h20_30 : (0x20000000#32).getLsbD 30 = false := by decide
    have h20_31 : (0x20000000#32).getLsbD 31 = false := by decide
    have h60_29 : (0x60000000#32).getLsbD 29 = true := by decide
    have h60_30 : (0x60000000#32).getLsbD 30 = true := by decide
    have h60_31 : (0x60000000#32).getLsbD 31 = false := by decide
    have he0_29 : (0xe0000000#32).getLsbD 29 = true := by decide
    have he0_30 : (0xe0000000#32).getLsbD 30 = true := by decide
    have he0_31 : (0xe0000000#32).getLsbD 31 = true := by decide
    have hb29 : b29 = decide (q % 2 = 1) := by
      have h := hbit_L 0 (by omega); simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h; exact h
    have hb30 : b30 = decide ((q / 2) % 2 = 1) := by
      have h := hbit_L 1 (by omega); simp only [Nat.pow_one] at h; exact h
    rcases hhi with rfl | rfl | rfl
    · rw [BitVec.getLsbD_xor, show (29 : Nat) = 29 + 0 by rfl, hbit_R 0 (by omega), hbit_L 0 (by omega)]
      simp only [Nat.pow_zero, Nat.div_one]
      rw [apply_ite (fun v : BitVec 32 => v.getLsbD 29), apply_ite (fun v : BitVec 32 => v.getLsbD 29)]
      rw [hb29, hb30, h20_29, h60_29, he0_29]
      have hchk : ∀ qv : Fin 8,
          decide ((qv.val + 1) % 8 % 2 = 1) =
            (decide (qv.val % 2 = 1) ^^
             (if decide (qv.val % 2 = 1) && decide (qv.val / 2 % 2 = 1) then true
              else if decide (qv.val % 2 = 1) then true else true)) := by decide
      exact hchk ⟨q, hq⟩
    · rw [BitVec.getLsbD_xor, show (30 : Nat) = 29 + 1 by rfl, hbit_R 1 (by omega), hbit_L 1 (by omega)]
      simp only [Nat.pow_one]
      rw [apply_ite (fun v : BitVec 32 => v.getLsbD 30), apply_ite (fun v : BitVec 32 => v.getLsbD 30)]
      rw [hb29, hb30, h20_30, h60_30, he0_30]
      have hchk : ∀ qv : Fin 8,
          decide (((qv.val + 1) % 8) / 2 % 2 = 1) =
            (decide (qv.val / 2 % 2 = 1) ^^
             (if decide (qv.val % 2 = 1) && decide (qv.val / 2 % 2 = 1) then true
              else if decide (qv.val % 2 = 1) then true else false)) := by decide
      exact hchk ⟨q, hq⟩
    · rw [BitVec.getLsbD_xor, show (31 : Nat) = 29 + 2 by rfl, hbit_R 2 (by omega), hbit_L 2 (by omega)]
      rw [apply_ite (fun v : BitVec 32 => v.getLsbD 31), apply_ite (fun v : BitVec 32 => v.getLsbD 31)]
      rw [hb29, hb30, h20_31, h60_31, he0_31]
      have hchk : ∀ qv : Fin 8,
          decide (((qv.val + 1) % 8) / 4 % 2 = 1) =
            (decide (qv.val / 4 % 2 = 1) ^^
             (if decide (qv.val % 2 = 1) && decide (qv.val / 2 % 2 = 1) then true
              else if decide (qv.val % 2 = 1) then false else false)) := by decide
      exact hchk ⟨q, hq⟩

def packW28 (b10 b11 b12 b13 b14 b19 b20 b21 : Bool) : BitVec 32 :=
  (if b10 then 1#32 <<< 10 else 0#32) ^^^
  (if b11 then 1#32 <<< 11 else 0#32) ^^^
  (if b12 then 1#32 <<< 12 else 0#32) ^^^
  (if b13 then 1#32 <<< 13 else 0#32) ^^^
  (if b14 then 1#32 <<< 14 else 0#32) ^^^
  (if b19 then 1#32 <<< 19 else 0#32) ^^^
  (if b20 then 1#32 <<< 20 else 0#32) ^^^
  (if b21 then 1#32 <<< 21 else 0#32)

theorem packW28_eq_and (s : BitVec 32) :
    s &&& 0x00387c00#32 =
      packW28 (s.getLsbD 10) (s.getLsbD 11) (s.getLsbD 12) (s.getLsbD 13)
              (s.getLsbD 14) (s.getLsbD 19) (s.getLsbD 20) (s.getLsbD 21) := by
  let M : BitVec 32 := 0x00387c00#32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  have hsingle : ∀ (c : Nat) (b : Bool),
      (if b then (1#32 <<< c) else 0#32).getLsbD i = (decide (i = c) && b) := by
    intro c b; cases b
    · simp
    · simp only [↓reduceIte]
      rw [BitVec.getLsbD_shiftLeft]
      by_cases hic : i = c
      · subst hic; simp [hi]
      · by_cases hci : c ≤ i
        · simp [hi, hic, show i - c ≠ 0 by omega]
        · simp [hi, hic, hci]
  have hbits : (packW28 (s.getLsbD 10) (s.getLsbD 11) (s.getLsbD 12) (s.getLsbD 13)
                        (s.getLsbD 14) (s.getLsbD 19) (s.getLsbD 20) (s.getLsbD 21)).getLsbD i =
      ((if i = 10 then s.getLsbD 10 else false) ^^
       (if i = 11 then s.getLsbD 11 else false) ^^
       (if i = 12 then s.getLsbD 12 else false) ^^
       (if i = 13 then s.getLsbD 13 else false) ^^
       (if i = 14 then s.getLsbD 14 else false) ^^
       (if i = 19 then s.getLsbD 19 else false) ^^
       (if i = 20 then s.getLsbD 20 else false) ^^
       (if i = 21 then s.getLsbD 21 else false)) := by
    simp only [packW28, BitVec.getLsbD_xor, hsingle]
    simp
  rw [hbits]
  have hM : M.getLsbD i = (decide (i = 10) || decide (i = 11) || decide (i = 12) || decide (i = 13) ||
                           decide (i = 14) || decide (i = 19) || decide (i = 20) || decide (i = 21)) := by
    have hfin : ∀ j : Fin 32, M.getLsbD j.val =
        (decide (j.val = 10) || decide (j.val = 11) || decide (j.val = 12) || decide (j.val = 13) ||
         decide (j.val = 14) || decide (j.val = 19) || decide (j.val = 20) || decide (j.val = 21)) := by decide
    exact hfin ⟨i, hi⟩
  rw [hM]
  by_cases h10 : i = 10; · subst h10; simp
  by_cases h11 : i = 11; · subst h11; simp
  by_cases h12 : i = 12; · subst h12; simp
  by_cases h13 : i = 13; · subst h13; simp
  by_cases h14 : i = 14; · subst h14; simp
  by_cases h19 : i = 19; · subst h19; simp
  by_cases h20 : i = 20; · subst h20; simp
  by_cases h21 : i = 21; · subst h21; simp
  simp [h10, h11, h12, h13, h14, h19, h20, h21]

theorem mask_sub_xor_elim (x m M : BitVec 32) (hm : m &&& ~~~M = 0#32) :
    x - (x ^^^ m) = (x &&& M) - ((x &&& M) ^^^ m) := by
  have hdisj1 : (x &&& ~~~M) &&& (x &&& M) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    cases M.getLsbD i <;> cases x.getLsbD i <;> simp
  have hm_impl : ∀ i, i < 32 → M.getLsbD i = false → m.getLsbD i = false := by
    intro i hi hMf
    have hmi : (m &&& ~~~M).getLsbD i = false := by rw [hm]; simp
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hMf] at hmi
    have hd : decide (i < 32) = true := decide_eq_true hi
    rw [hd] at hmi
    cases h : m.getLsbD i <;> simp_all
  have hdisj2 : (x &&& ~~~M) &&& ((x &&& M) ^^^ m) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    cases hMi : M.getLsbD i
    · have hmf := hm_impl i hi hMi; rw [hmf]; simp
    · simp
  have hs1 : x = (x &&& ~~~M) + (x &&& M) := by
    rw [← xor_eq_add_of_and_zero _ _ hdisj1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases M.getLsbD i <;> cases x.getLsbD i <;> simp
  have hs2 : x ^^^ m = (x &&& ~~~M) + ((x &&& M) ^^^ m) := by
    rw [← xor_eq_add_of_and_zero _ _ hdisj2]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases hMi : M.getLsbD i
    · have hmf := hm_impl i hi hMi; rw [hmf]; cases x.getLsbD i <;> simp
    · cases x.getLsbD i <;> cases m.getLsbD i <;> simp
  have hsub : ((x &&& ~~~M) + (x &&& M)) - ((x &&& ~~~M) + ((x &&& M) ^^^ m)) = x - (x ^^^ m) := by
    rw [← hs1, ← hs2]
  rw [← hsub, bv32_pair_diff, BitVec.sub_self, BitVec.zero_add]

def bits5Fin (b0 b1 b2 b3 b4 : Bool) : Fin 32 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0), by
   cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩

def bits3Fin (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0), by
   cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

def packFin (a : Fin 32) (b : Fin 8) : BitVec 32 :=
  packW28 (decide (a.val % 2 = 1)) (decide ((a.val / 2) % 2 = 1))
          (decide ((a.val / 4) % 2 = 1)) (decide ((a.val / 8) % 2 = 1))
          (decide ((a.val / 16) % 2 = 1))
          (decide (b.val % 2 = 1)) (decide ((b.val / 2) % 2 = 1))
          (decide ((b.val / 4) % 2 = 1))

theorem bits5Fin_props (x0 x1 x2 x3 x4 : Bool) :
    let a := bits5Fin x0 x1 x2 x3 x4
    decide (a.val % 2 = 1) = x0 ∧ decide ((a.val / 2) % 2 = 1) = x1 ∧
    decide ((a.val / 4) % 2 = 1) = x2 ∧ decide ((a.val / 8) % 2 = 1) = x3 ∧
    decide ((a.val / 16) % 2 = 1) = x4 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> decide

theorem bits3Fin_props (y0 y1 y2 : Bool) :
    let b := bits3Fin y0 y1 y2
    decide (b.val % 2 = 1) = y0 ∧ decide ((b.val / 2) % 2 = 1) = y1 ∧
    decide ((b.val / 4) % 2 = 1) = y2 := by
  cases y0 <;> cases y1 <;> cases y2 <;> decide

theorem packW28_eq_packFin (b10 b11 b12 b13 b14 b19 b20 b21 : Bool) :
    packW28 b10 b11 b12 b13 b14 b19 b20 b21 =
      packFin (bits5Fin b10 b11 b12 b13 b14) (bits3Fin b19 b20 b21) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := bits5Fin_props b10 b11 b12 b13 b14
  obtain ⟨f0, f1, f2⟩ := bits3Fin_props b19 b20 b21
  dsimp [packFin]; rw [e0, e1, e2, e3, e4, f0, f1, f2]

/-- Exact Boolean characterization of the `2^{28.087}` (`17 * 2^24`) `W[28]` `h30/h35` fiber! -/
theorem w28_fiber_exact_iff (w28L : BitVec 32) :
    isW28Fiber w28L ↔ isW28FiberBool w28L := by
  dsimp [isW28Fiber, isW28FiberBool]
  have hw := top3_diff_sub_2_29 w28L
  dsimp at hw
  rw [hw, xl_s1.map_xor]
  have hm1 : s1 0x20000000#32 &&& ~~~0x00387c00#32 = 0#32 := by decide
  have hm2 : s1 0x60000000#32 &&& ~~~0x00387c00#32 = 0#32 := by decide
  have hm3 : s1 0xe0000000#32 &&& ~~~0x00387c00#32 = 0#32 := by decide
  have hp := packW28_eq_and (s1 w28L)
  obtain ⟨e0, e1, e2, e3, _⟩ := bits5Fin_props
    ((s1 w28L).getLsbD 10) ((s1 w28L).getLsbD 11) ((s1 w28L).getLsbD 12)
    ((s1 w28L).getLsbD 13) ((s1 w28L).getLsbD 14)
  obtain ⟨f0, f1, _⟩ := bits3Fin_props
    ((s1 w28L).getLsbD 19) ((s1 w28L).getLsbD 20) ((s1 w28L).getLsbD 21)
  let a := bits5Fin ((s1 w28L).getLsbD 10) ((s1 w28L).getLsbD 11) ((s1 w28L).getLsbD 12)
                    ((s1 w28L).getLsbD 13) ((s1 w28L).getLsbD 14)
  let b := bits3Fin ((s1 w28L).getLsbD 19) ((s1 w28L).getLsbD 20) ((s1 w28L).getLsbD 21)
  cases hb29 : w28L.getLsbD 29
  · cases hb30 : w28L.getLsbD 30
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mask_sub_xor_elim (s1 w28L) _ 0x00387c00#32 hm3, hp, packW28_eq_packFin]
      have hdec : ∀ (av : Fin 32) (bv : Fin 8),
          (packFin av bv - (packFin av bv ^^^ s1 0xe0000000#32) = 0x00080c00#32) ↔ False := by decide
      simp [hdec]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mask_sub_xor_elim (s1 w28L) _ 0x00387c00#32 hm2, hp, packW28_eq_packFin]
      have hdec : ∀ (av : Fin 32) (bv : Fin 8),
          (packFin av bv - (packFin av bv ^^^ s1 0x60000000#32) = 0x00080c00#32) ↔
          (decide ((bv.val / 2) % 2 = 1) = true ∧ decide (bv.val % 2 = 1) = false ∧
           decide ((av.val / 8) % 2 = 1) = true ∧ decide ((av.val / 4) % 2 = 1) = false ∧
           decide ((av.val / 2) % 2 = 1) = false ∧ decide (av.val % 2 = 1) = true) := by decide
      rw [hdec a b, e0, e1, e2, e3, f0, f1]
      simp
  · simp only [↓reduceIte]
    rw [mask_sub_xor_elim (s1 w28L) _ 0x00387c00#32 hm1, hp, packW28_eq_packFin]
    have hdec : ∀ (av : Fin 32) (bv : Fin 8),
        (packFin av bv - (packFin av bv ^^^ s1 0x20000000#32) = 0x00080c00#32) ↔
        (decide (bv.val % 2 = 1) = true ∧ decide ((av.val / 4) % 2 = 1) = true ∧
         decide (av.val % 2 = 1) = false) := by decide
    rw [hdec a b, e0, e2, f0]
    simp

def k29_wL_base : Nat → BitVec 32
  |  9 => 0xe9e078fe#32 | 10 => 0x13e279c9#32 | 11 => 0xa3833c12#32 | 12 => 0x2fbfc9b0#32
  | 13 => 0x06f21522#32 | 14 => 0xc840933d#32 | 15 => 0x00000000#32 | 16 => 0x3b719816#32
  | 17 => 0x70d87f79#32 | 18 => 0x9015eaa9#32 | 19 => 0x1dd73ab9#32
  |  _ => 0#32

def k29_wR_base : Nat → BitVec 32
  |  9 => 0xe9607700#32 | 10 => 0x1173fb09#32 | 11 => 0xa7434412#32 | 12 => 0x3fbf69a0#32
  | 13 => 0x07f305a8#32 | 14 => 0xc8489f3d#32 | 15 => 0x00000000#32 | 16 => 0x3b719816#32
  | 17 => 0x6e6a00b9#32 | 18 => 0x93d5f2a9#32 | 19 => 0x3dd73ab9#32
  |  _ => 0#32

def k29_c23 : BitVec 32 := 0xf9ae2e50#32 - 0xe9e078fe#32 - s0 0x13e279c9#32 - 0x9015eaa9#32
def k29_w23_pin : BitVec 32 := s1Inv k29_c23
def k29_c26 : BitVec 32 := 0x1dd73ab9#32 + s0 0xa3833c12#32 + 0x13e279c9#32
def k29_c21_base : BitVec 32 := 0#32 - s0 0x06f21522#32 - 0x2fbfc9b0#32

def k29Middle24 (base : Nat → BitVec 32) (g20 g22 g24 w28L : BitVec 32) (t : Nat) : BitVec 32 :=
  match t with
  | 20 => g20
  | 21 => w28L + k29_c21_base - s1 (s1 g24 + k29_c26)
  | 22 => g22
  | 23 => k29_w23_pin
  | 24 => g24
  | _  => base t

def schedB8 (m : Nat → BitVec 32) : BitVec 32 := m 24 - s1 (m 22) - m 17 - s0 (m 9)
def schedB7 (m : Nat → BitVec 32) : BitVec 32 := m 23 - s1 (m 21) - m 16 - s0 (schedB8 m)
def schedB6 (m : Nat → BitVec 32) : BitVec 32 := m 22 - s1 (m 20) - m 15 - s0 (schedB7 m)
def schedB5 (m : Nat → BitVec 32) : BitVec 32 := m 21 - s1 (m 19) - m 14 - s0 (schedB6 m)
def schedB4 (m : Nat → BitVec 32) : BitVec 32 := m 20 - s1 (m 18) - m 13 - s0 (schedB5 m)
def schedB3 (m : Nat → BitVec 32) : BitVec 32 := m 19 - s1 (m 17) - m 12 - s0 (schedB4 m)
def schedB2 (m : Nat → BitVec 32) : BitVec 32 := m 18 - s1 (m 16) - m 11 - s0 (schedB3 m)
def schedB1 (m : Nat → BitVec 32) : BitVec 32 := m 17 - s1 (m 15) - m 10 - s0 (schedB2 m)
def schedB0 (m : Nat → BitVec 32) : BitVec 32 := m 16 - s1 (m 14) - m 9  - s0 (schedB1 m)

def schedBackAux (m : Nat → BitVec 32) (t : Nat) : BitVec 32 :=
  match t with
  | 0 => schedB0 m | 1 => schedB1 m | 2 => schedB2 m | 3 => schedB3 m | 4 => schedB4 m
  | 5 => schedB5 m | 6 => schedB6 m | 7 => schedB7 m | 8 => schedB8 m | _ => m t

def schedF25 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedBackAux m 23) + schedBackAux m 18 + s0 (schedBackAux m 10) + schedBackAux m 9
def schedF26 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedBackAux m 24) + schedBackAux m 19 + s0 (schedBackAux m 11) + schedBackAux m 10
def schedF27 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF25 m) + schedBackAux m 20 + s0 (schedBackAux m 12) + schedBackAux m 11
def schedF28 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF26 m) + schedBackAux m 21 + s0 (schedBackAux m 13) + schedBackAux m 12
def schedF29 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF27 m) + schedBackAux m 22 + s0 (schedBackAux m 14) + schedBackAux m 13
def schedF30 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF28 m) + schedBackAux m 23 + s0 (schedBackAux m 15) + schedBackAux m 14
def schedF31 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF29 m) + schedBackAux m 24 + s0 (schedBackAux m 16) + schedBackAux m 15
def schedF32 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF30 m) + schedF25 m + s0 (schedBackAux m 17) + schedBackAux m 16
def schedF33 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF31 m) + schedF26 m + s0 (schedBackAux m 18) + schedBackAux m 17
def schedF34 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF32 m) + schedF27 m + s0 (schedBackAux m 19) + schedBackAux m 18
def schedF35 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF33 m) + schedF28 m + s0 (schedBackAux m 20) + schedBackAux m 19
def schedF36 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF34 m) + schedF29 m + s0 (schedBackAux m 21) + schedBackAux m 20
def schedF37 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF35 m) + schedF30 m + s0 (schedBackAux m 22) + schedBackAux m 21
def schedF38 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF36 m) + schedF31 m + s0 (schedBackAux m 23) + schedBackAux m 22
def schedF39 (m : Nat → BitVec 32) : BitVec 32 := s1 (schedF37 m) + schedF32 m + s0 (schedBackAux m 24) + schedBackAux m 23

def schedFullAux (m : Nat → BitVec 32) : Nat → BitVec 32
  | 25 => schedF25 m | 26 => schedF26 m | 27 => schedF27 m | 28 => schedF28 m | 29 => schedF29 m
  | 30 => schedF30 m | 31 => schedF31 m | 32 => schedF32 m | 33 => schedF33 m | 34 => schedF34 m
  | 35 => schedF35 m | 36 => schedF36 m | 37 => schedF37 m | 38 => schedF38 m | 39 => schedF39 m
  | t  => schedBackAux m t

theorem schedFullAux_step (m : Nat → BitVec 32) (t : Nat) (ht1 : 25 ≤ t) (ht2 : t < 40) :
    schedFullAux m t =
      s1 (schedFullAux m (t - 2)) + schedFullAux m (t - 7) + s0 (schedFullAux m (t - 15)) + schedFullAux m (t - 16) := by
  rcases (by omega : t=25 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=29 ∨ t=30 ∨ t=31 ∨ t=32 ∨ t=33 ∨ t=34 ∨ t=35 ∨ t=36 ∨ t=37 ∨ t=38 ∨ t=39) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem schedFullAux_lt25 (m : Nat → BitVec 32) (t : Nat) (ht : t < 25) :
    schedFullAux m t = schedBackAux m t := by
  simp only [schedFullAux]; split <;> first | omega | rfl

private theorem hb2_cancel (x y1 y2 z1 z2 : BitVec 32) (hy : y1 + z1 = y2 + z2) :
    x - y1 - z1 = x - y2 - z2 := by
  simp only [BitVec.sub_eq_add_neg]
  have h1 : x + -y1 + -z1 = x + -(y1 + z1) := by simp only [BitVec.neg_add, BitVec.sub_eq_add_neg]; ac_rfl
  have h2 : x + -y2 + -z2 = x + -(y2 + z2) := by simp only [BitVec.neg_add, BitVec.sub_eq_add_neg]; ac_rfl
  rw [h1, hy, ← h2]

private theorem hb3_cancel (x y1 y2 z1 z2 w : BitVec 32) (hy : y1 + z1 = y2 + z2) :
    x - y1 - z1 - w = x - y2 - z2 - w := by
  simp only [BitVec.sub_eq_add_neg]
  have h1 : x + -y1 + -z1 + -w = x + -(y1 + z1) + -w := by
    simp only [BitVec.neg_add, BitVec.sub_eq_add_neg]; ac_rfl
  have h2 : x + -y2 + -z2 + -w = x + -(y2 + z2) + -w := by
    simp only [BitVec.neg_add, BitVec.sub_eq_add_neg]; ac_rfl
  rw [h1, hy, ← h2]

private theorem unlocked_w28_back_lt9 (g20 g22 g24 w28L : BitVec 32) :
    let mL := k29Middle24 k29_wL_base g20 g22 g24 w28L
    let mR := k29Middle24 k29_wR_base g20 g22 g24 w28L
    ∀ t, t < 9 → schedFullAux mL t = schedFullAux mR t := by
  intro mL mR
  have h8b : schedB8 mL = schedB8 mR := by
    simp only [schedB8, mL, mR, k29Middle24, k29_wL_base, k29_wR_base]
    have hc : (0x70d87f79#32 + s0 0xe9e078fe#32 : BitVec 32) = 0x6e6a00b9#32 + s0 0xe9607700#32 := by decide
    exact hb2_cancel (g24 - s1 g22) _ _ _ _ hc
  have h7b : schedB7 mL = schedB7 mR := by
    simp only [schedB7, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, h8b]
  have h6b : schedB6 mL = schedB6 mR := by
    simp only [schedB6, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, h7b]
  have h5b : schedB5 mL = schedB5 mR := by
    have hc : (s1 0x1dd73ab9#32 + 0xc840933d#32 : BitVec 32) = s1 0x3dd73ab9#32 + 0xc8489f3d#32 := by decide
    simp only [schedB5, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, h6b]
    exact hb3_cancel _ _ _ _ _ _ hc
  have h4b : schedB4 mL = schedB4 mR := by
    have hc : (s1 0x9015eaa9#32 + 0x06f21522#32 : BitVec 32) = s1 0x93d5f2a9#32 + 0x07f305a8#32 := by decide
    simp only [schedB4, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, h5b]
    exact hb3_cancel _ _ _ _ _ _ hc
  have h3b : schedB3 mL = schedB3 mR := by
    have hc : (0x1dd73ab9#32 - s1 0x70d87f79#32 - 0x2fbfc9b0#32 : BitVec 32) = 0x3dd73ab9#32 - s1 0x6e6a00b9#32 - 0x3fbf69a0#32 := by decide
    simp only [schedB3, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, h4b, hc]
  have h2b : schedB2 mL = schedB2 mR := by
    have hc : (0x9015eaa9#32 - s1 0x3b719816#32 - 0xa3833c12#32 : BitVec 32) = 0x93d5f2a9#32 - s1 0x3b719816#32 - 0xa7434412#32 := by decide
    simp only [schedB2, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, h3b, hc]
  have h1b : schedB1 mL = schedB1 mR := by
    have hc : (0x70d87f79#32 - s1 0x00000000#32 - 0x13e279c9#32 : BitVec 32) = 0x6e6a00b9#32 - s1 0x00000000#32 - 0x1173fb09#32 := by decide
    simp only [schedB1, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, h2b, hc]
  have h0b : schedB0 mL = schedB0 mR := by
    have hc : (0x3b719816#32 - s1 0xc840933d#32 - 0xe9e078fe#32 : BitVec 32) = 0x3b719816#32 - s1 0xc8489f3d#32 - 0xe9607700#32 := by decide
    simp only [schedB0, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, h1b, hc]
  intro t ht
  rcases (by omega : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0b
  · exact h1b
  · exact h2b
  · exact h3b
  · exact h4b
  · exact h5b
  · exact h6b
  · exact h7b
  · exact h8b

/-- Complete unlocked-`W[28]` 40-round gauge-5 lift theorem on `r40_003_k29_f40`. -/
theorem unlocked_w28_gauge_lift_40r (g20 g22 g24 w28L : BitVec 32) (hw28 : isW28Fiber w28L) :
    let mL := k29Middle24 k29_wL_base g20 g22 g24 w28L
    let mR := k29Middle24 k29_wR_base g20 g22 g24 w28L
    let WL := schedFullAux mL
    let WR := schedFullAux mR
    (∀ t, t < 9 → WL t = WR t) ∧
    (WL 25 = 0xf9ae2e50#32 ∧ WR 25 = 0xdd9341eb#32) ∧
    (WL 26 = WR 26 ∧ WL 27 = WR 27) ∧
    (WL 28 = w28L ∧ WR 28 = w28L - 0x20000000#32) ∧
    (∀ t, 29 ≤ t → t < 40 → WL t = WR t) := by
  intro mL mR WL WR
  have hlt9 : ∀ t, t < 9 → WL t = WR t := unlocked_w28_back_lt9 g20 g22 g24 w28L
  have hw23 : s1 k29_w23_pin = k29_c23 := s1_s1Inv k29_c23
  have hc25R : k29_c23 + 0x93d5f2a9#32 + s0 0x1173fb09#32 + 0xe9607700#32 = 0xdd9341eb#32 := by decide
  have hc25L : k29_c23 + 0x9015eaa9#32 + s0 0x13e279c9#32 + 0xe9e078fe#32 = 0xf9ae2e50#32 := by decide
  have hc26R : 0x3dd73ab9#32 + s0 0xa7434412#32 + 0x1173fb09#32 = k29_c26 := by decide
  have hc27_eq : s1 0xf9ae2e50#32 + s0 0x2fbfc9b0#32 + 0xa3833c12#32 =
                 s1 0xdd9341eb#32 + s0 0x3fbf69a0#32 + 0xa7434412#32 := by decide
  have hc28L : s0 0x06f21522#32 + 0x2fbfc9b0#32 + k29_c21_base = 0#32 := by decide
  have hc28R : s0 0x07f305a8#32 + 0x3fbf69a0#32 + k29_c21_base = 0xe0000000#32 := by decide
  have hc29_eq : s0 0xc840933d#32 + 0x06f21522#32 = s0 0xc8489f3d#32 + 0x07f305a8#32 := by decide
  have hc32_eq : 0xf9ae2e50#32 + s0 0x70d87f79#32 = 0xdd9341eb#32 + s0 0x6e6a00b9#32 := by decide
  have hc33_eq : s0 0x9015eaa9#32 + 0x70d87f79#32 = s0 0x93d5f2a9#32 + 0x6e6a00b9#32 := by decide
  have hc34_eq : s0 0x1dd73ab9#32 + 0x9015eaa9#32 = s0 0x3dd73ab9#32 + 0x93d5f2a9#32 := by decide
  have h25L : WL 25 = 0xf9ae2e50#32 := by
    simp only [WL, schedFullAux, schedF25, schedBackAux, mL, k29Middle24, k29_wL_base, hw23]; exact hc25L
  have h25R : WR 25 = 0xdd9341eb#32 := by
    simp only [WR, schedFullAux, schedF25, schedBackAux, mR, k29Middle24, k29_wR_base, hw23]; exact hc25R
  have hs26L : schedF26 mL = s1 g24 + k29_c26 := by
    simp only [schedF26, schedBackAux, mL, k29Middle24, k29_wL_base]; dsimp [k29_c26]; ac_rfl
  have h26 : WL 26 = WR 26 := by
    simp only [WL, WR, schedFullAux, schedF26, schedBackAux, mL, mR, k29Middle24, k29_wL_base, k29_wR_base]
    have hR : s1 g24 + 0x3dd73ab9#32 + s0 0xa7434412#32 + 0x1173fb09#32 =
        s1 g24 + (0x3dd73ab9#32 + s0 0xa7434412#32 + 0x1173fb09#32) := by ac_rfl
    have hL : s1 g24 + 0x1dd73ab9#32 + s0 0xa3833c12#32 + 0x13e279c9#32 = s1 g24 + k29_c26 := by
      dsimp [k29_c26]; ac_rfl
    rw [hR, hL, hc26R]
  have h27 : WL 27 = WR 27 := by
    change schedF27 mL = schedF27 mR
    simp only [schedF27, schedBackAux, mL, mR, k29Middle24, k29_wL_base, k29_wR_base]
    rw [show schedF25 mL = 0xf9ae2e50#32 from h25L, show schedF25 mR = 0xdd9341eb#32 from h25R]
    calc s1 0xf9ae2e50#32 + g20 + s0 0x2fbfc9b0#32 + 0xa3833c12#32
        = (s1 0xf9ae2e50#32 + s0 0x2fbfc9b0#32 + 0xa3833c12#32) + g20 := by ac_rfl
      _ = (s1 0xdd9341eb#32 + s0 0x3fbf69a0#32 + 0xa7434412#32) + g20 := by rw [hc27_eq]
      _ = s1 0xdd9341eb#32 + g20 + s0 0x3fbf69a0#32 + 0xa7434412#32 := by ac_rfl
  have h28L : WL 28 = w28L := by
    change schedF28 mL = w28L
    simp only [schedF28, schedBackAux, mL, k29Middle24, k29_wL_base, hs26L]
    simp only [BitVec.sub_eq_add_neg]
    have hz := bv32_add_neg_self (s1 (s1 g24 + k29_c26))
    calc s1 (s1 g24 + k29_c26) + (w28L + k29_c21_base + -s1 (s1 g24 + k29_c26)) + s0 0x06f21522#32 + 0x2fbfc9b0#32
        = w28L + (s0 0x06f21522#32 + 0x2fbfc9b0#32 + k29_c21_base) + (s1 (s1 g24 + k29_c26) + -s1 (s1 g24 + k29_c26)) := by ac_rfl
      _ = w28L := by rw [hc28L, hz, BitVec.add_zero, BitVec.add_zero]
  have h28R : WR 28 = w28L - 0x20000000#32 := by
    change schedF28 mR = w28L - 0x20000000#32
    have hs26R : schedF26 mR = s1 g24 + k29_c26 := (show schedF26 mL = schedF26 mR from h26).symm.trans hs26L
    simp only [schedF28, schedBackAux, mR, k29Middle24, k29_wR_base, hs26R]
    simp only [BitVec.sub_eq_add_neg]
    have hz := bv32_add_neg_self (s1 (s1 g24 + k29_c26))
    have heq : (0xe0000000#32 : BitVec 32) = -(0x20000000#32) := by decide
    calc s1 (s1 g24 + k29_c26) + (w28L + k29_c21_base + -s1 (s1 g24 + k29_c26)) + s0 0x07f305a8#32 + 0x3fbf69a0#32
        = w28L + (s0 0x07f305a8#32 + 0x3fbf69a0#32 + k29_c21_base) + (s1 (s1 g24 + k29_c26) + -s1 (s1 g24 + k29_c26)) := by ac_rfl
      _ = w28L + -(0x20000000#32) := by rw [hc28R, heq, hz, BitVec.add_zero]
  have h29 : WL 29 = WR 29 := by
    change schedF29 mL = schedF29 mR
    simp only [schedF29, schedBackAux, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, show schedF27 mL = schedF27 mR from h27]
    calc s1 (schedF27 mR) + g22 + s0 0xc840933d#32 + 0x06f21522#32
        = s1 (schedF27 mR) + g22 + (s0 0xc840933d#32 + 0x06f21522#32) := by ac_rfl
      _ = s1 (schedF27 mR) + g22 + (s0 0xc8489f3d#32 + 0x07f305a8#32) := by rw [hc29_eq]
      _ = s1 (schedF27 mR) + g22 + s0 0xc8489f3d#32 + 0x07f305a8#32 := by ac_rfl
  have h30 : WL 30 = WR 30 := by
    change schedF30 mL = schedF30 mR
    simp only [schedF30, schedBackAux, mL, mR, k29Middle24, k29_wL_base, k29_wR_base,
               show schedF28 mL = w28L from h28L, show schedF28 mR = w28L - 0x20000000#32 from h28R]
    have hcs1 : s1 w28L + 0xc840933d#32 = s1 (w28L - 0x20000000#32) + 0xc8489f3d#32 := by
      have hh : s1 w28L = 0x00080c00#32 + s1 (w28L - 0x20000000#32) := (bv32_sub_eq_iff_add _ _ _).mp hw28
      have hc : (0x00080c00#32 + 0xc840933d#32 : BitVec 32) = 0xc8489f3d#32 := by decide
      rw [hh]
      calc 0x00080c00#32 + s1 (w28L - 0x20000000#32) + 0xc840933d#32
          = s1 (w28L - 0x20000000#32) + (0x00080c00#32 + 0xc840933d#32) := by ac_rfl
        _ = s1 (w28L - 0x20000000#32) + 0xc8489f3d#32 := by rw [hc]
    calc s1 w28L + k29_w23_pin + s0 0x00000000#32 + 0xc840933d#32
        = (s1 w28L + 0xc840933d#32) + k29_w23_pin + s0 0x00000000#32 := by ac_rfl
      _ = (s1 (w28L - 0x20000000#32) + 0xc8489f3d#32) + k29_w23_pin + s0 0x00000000#32 := by rw [hcs1]
      _ = s1 (w28L - 0x20000000#32) + k29_w23_pin + s0 0x00000000#32 + 0xc8489f3d#32 := by ac_rfl
  have h31 : WL 31 = WR 31 := by
    change schedF31 mL = schedF31 mR
    simp only [schedF31, schedBackAux, mL, mR, k29Middle24, k29_wL_base, k29_wR_base, show schedF29 mL = schedF29 mR from h29]
  have hadd_mid : ∀ (u a1 b1 a2 b2 c : BitVec 32), a1 + b1 = a2 + b2 → u + a1 + b1 + c = u + a2 + b2 + c := by
    intro u a1 b1 a2 b2 c h; rw [BitVec.add_assoc u a1 b1, h, ← BitVec.add_assoc u a2 b2]
  have hadd_end : ∀ (u v a1 b1 a2 b2 : BitVec 32), a1 + b1 = a2 + b2 → u + v + a1 + b1 = u + v + a2 + b2 := by
    intro u v a1 b1 a2 b2 h; rw [BitVec.add_assoc (u + v) a1 b1, h, ← BitVec.add_assoc (u + v) a2 b2]
  have h32 : WL 32 = WR 32 := by
    change schedF32 mL = schedF32 mR
    simp only [schedF32, schedBackAux, mL, mR, k29Middle24, k29_wL_base, k29_wR_base,
               show schedF30 mL = schedF30 mR from h30, show schedF25 mL = 0xf9ae2e50#32 from h25L, show schedF25 mR = 0xdd9341eb#32 from h25R]
    exact hadd_mid (s1 (schedF30 mR)) _ _ _ _ 0x3b719816#32 hc32_eq
  have h33 : WL 33 = WR 33 := by
    change schedF33 mL = schedF33 mR
    simp only [schedF33, schedBackAux, mL, mR, k29Middle24, k29_wL_base, k29_wR_base,
               show schedF31 mL = schedF31 mR from h31, show schedF26 mL = schedF26 mR from h26]
    exact hadd_end (s1 (schedF31 mR)) (schedF26 mR) _ _ _ _ hc33_eq
  have h34 : WL 34 = WR 34 := by
    change schedF34 mL = schedF34 mR
    simp only [schedF34, schedBackAux, mL, mR, k29Middle24, k29_wL_base, k29_wR_base,
               show schedF32 mL = schedF32 mR from h32, show schedF27 mL = schedF27 mR from h27]
    exact hadd_end (s1 (schedF32 mR)) (schedF27 mR) _ _ _ _ hc34_eq
  have h35 : WL 35 = WR 35 := by
    change schedF35 mL = schedF35 mR
    simp only [schedF35, schedBackAux, mL, mR, k29Middle24, k29_wL_base, k29_wR_base,
               show schedF33 mL = schedF33 mR from h33, show schedF28 mL = w28L from h28L, show schedF28 mR = w28L - 0x20000000#32 from h28R]
    have h19_eq : (0x1dd73ab9#32 : BitVec 32) = -0x20000000#32 + 0x3dd73ab9#32 := by decide
    have hrot : ∀ (u w s c : BitVec 32), u + w + s + (-0x20000000#32 + c) = u + (w - 0x20000000#32) + s + c := by
      intro u w s c; simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [h19_eq]; exact hrot (s1 (schedF33 mR)) w28L (s0 g20) 0x3dd73ab9#32
  have h36 : WL 36 = WR 36 := by
    change schedF36 mL = schedF36 mR
    simp only [schedF36, schedBackAux, mL, mR, k29Middle24,
               show schedF34 mL = schedF34 mR from h34, show schedF29 mL = schedF29 mR from h29]
  have h37 : WL 37 = WR 37 := by
    change schedF37 mL = schedF37 mR
    simp only [schedF37, schedBackAux, mL, mR, k29Middle24,
               show schedF35 mL = schedF35 mR from h35, show schedF30 mL = schedF30 mR from h30]
  have h38 : WL 38 = WR 38 := by
    change schedF38 mL = schedF38 mR
    simp only [schedF38, schedBackAux, mL, mR, k29Middle24,
               show schedF36 mL = schedF36 mR from h36, show schedF31 mL = schedF31 mR from h31]
  have h39 : WL 39 = WR 39 := by
    change schedF39 mL = schedF39 mR
    simp only [schedF39, schedBackAux, mL, mR, k29Middle24,
               show schedF37 mL = schedF37 mR from h37, show schedF32 mL = schedF32 mR from h32]
  refine ⟨hlt9, ⟨h25L, h25R⟩, ⟨h26, h27⟩, ⟨h28L, h28R⟩, fun t ht1 ht2 => ?_⟩
  rcases (by omega : t=29 ∨ t=30 ∨ t=31 ∨ t=32 ∨ t=33 ∨ t=34 ∨ t=35 ∨ t=36 ∨ t=37 ∨ t=38 ∨ t=39) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39

/-! ## Section 4: Universal `Z1819` Backward Invariants, Constant-Bit Collapses, `Ch` Bit-Locks & Witness -/

theorem agreeLow_ch {k : Nat} {eL eR fL fR gL gR : BitVec 32}
    (he : ∀ i, i < k → eL.getLsbD i = eR.getLsbD i)
    (hf : ∀ i, i < k → fL.getLsbD i = fR.getLsbD i)
    (hg : ∀ i, i < k → gL.getLsbD i = gR.getLsbD i) :
    ∀ i, i < k → (ch32 eL fL gL).getLsbD i = (ch32 eR fR gR).getLsbD i := by
  intro i hi
  simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  rw [he i hi, hf i hi, hg i hi]

theorem agreeLow_maj {k : Nat} {aL aR bL bR cL cR : BitVec 32}
    (ha : ∀ i, i < k → aL.getLsbD i = aR.getLsbD i)
    (hb : ∀ i, i < k → bL.getLsbD i = bR.getLsbD i)
    (hc : ∀ i, i < k → cL.getLsbD i = cR.getLsbD i) :
    ∀ i, i < k → (maj32 aL bL cL).getLsbD i = (maj32 aR bR cR).getLsbD i := by
  intro i hi
  simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  rw [ha i hi, hb i hi, hc i hi]

/-- Universal `r40-003(k)` tail backward propagation WITHOUT assuming `A_L 18 = A_R 18` or `A_L 19 = A_R 19`
    or `E_L 22 = E_R 22` or `E_L 23 = E_R 23` beforehand! -/
theorem tail_backward_lowk_invariants {WL WR : Nat → BitVec 32}
    (L : Sha2Trace WL) (R : Sha2Trace WR) (k : Nat)
    (hw26 : WL 26 = WR 26) (hw27 : WL 27 = WR 27) (hw28 : WL 28 - WR 28 = (1#32 <<< k))
    (hA21 : L.A 21 = R.A 21) (hA22 : L.A 22 = R.A 22) (hA23 : L.A 23 = R.A 23) (hA24 : L.A 24 = R.A 24)
    (hE25 : L.E 25 = R.E 25) (hE26 : L.E 26 = R.E 26) (hE27 : L.E 27 = R.E 27) (hE28 : L.E 28 = R.E 28) :
    (L.E 24 - R.E 24 = -(1#32 <<< k)) ∧
    (L.A 20 - R.A 20 = -(1#32 <<< k)) ∧
    (∀ i, i < k → (L.E 23).getLsbD i = (R.E 23).getLsbD i) ∧
    (∀ i, i < k → (L.E 22).getLsbD i = (R.E 22).getLsbD i) ∧
    (∀ i, i < k → (L.A 19).getLsbD i = (R.A 19).getLsbD i) ∧
    (∀ i, i < k → (L.A 18).getLsbD i = (R.A 18).getLsbD i) ∧
    (∀ i, i < k → (L.E 21 - R.E 21).getLsbD i =
      (-(WL 25 - WR 25) - (S1 (L.E 24) - S1 (R.E 24))).getLsbD i) ∧
    (∀ i, i < k → (L.A 17 - R.A 17).getLsbD i =
      (-(WL 25 - WR 25) + (S0 (L.A 20) - S0 (R.A 20)) - (S1 (L.E 24) - S1 (R.E 24))).getLsbD i) := by
  have hE24 : L.E 24 - R.E 24 = -(1#32 <<< k) := by
    have he28 := bv_ew_diff (L.A 24) (L.E 24) (S1 (L.E 27)) (ch32 (L.E 27) (L.E 26) (L.E 25)) (K40 28) (WL 28)
                            (R.A 24) (R.E 24) (S1 (R.E 27)) (ch32 (R.E 27) (R.E 26) (R.E 25)) (WR 28)
    have hL := L.ew_eq 28 (by omega); have hR := R.ew_eq 28 (by omega)
    simp only [Nat.reduceSub] at hL hR
    rw [← hL, ← hR, hE28, hA24, hE27, hE26, hE25, hw28] at he28
    simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at he28
    rw [← bv32_neg_eq_sub_neg]
    exact ((bv32_sub_eq_iff_add 0#32 (1#32 <<< k) (L.E 24 - R.E 24)).mpr he28).symm
  have hA20 : L.A 20 - R.A 20 = -(1#32 <<< k) := by
    have haeL := trace_ae_elim L 24 (by omega); have haeR := trace_ae_elim R 24 (by omega)
    simp only [Nat.reduceSub] at haeL haeR
    have hdiff := bv_ae_diff (L.A 20) (S0 (L.A 23)) (maj32 (L.A 23) (L.A 22) (L.A 21))
                             (R.A 20) (S0 (R.A 23)) (maj32 (R.A 23) (R.A 22) (R.A 21))
    rw [← haeL, ← haeR, hA24, hA23, hA22, hA21, bv32_diff_cancel_mid] at hdiff
    simp only [BitVec.sub_self, BitVec.sub_zero] at hdiff
    exact hdiff.symm.trans hE24
  have lowE24 : ∀ i, i < k → (L.E 24).getLsbD i = (R.E 24).getLsbD i := agreeLow_neg_pow2 _ _ k hE24
  have lowA20 : ∀ i, i < k → (L.A 20).getLsbD i = (R.A 20).getLsbD i := agreeLow_neg_pow2 _ _ k hA20
  have lowE23 : ∀ i, i < k → (L.E 23).getLsbD i = (R.E 23).getLsbD i := by
    have he27 := bv_ew_diff (L.A 23) (L.E 23) (S1 (L.E 26)) (ch32 (L.E 26) (L.E 25) (L.E 24)) (K40 27) (WL 27)
                            (R.A 23) (R.E 23) (S1 (R.E 26)) (ch32 (R.E 26) (R.E 25) (R.E 24)) (WR 27)
    have hL := L.ew_eq 27 (by omega); have hR := R.ew_eq 27 (by omega)
    simp only [Nat.reduceSub] at hL hR
    rw [← hL, ← hR, hE27, hA23, hE26, hE25, hw27] at he27
    simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at he27
    have heq : L.E 23 - R.E 23 = ch32 (R.E 26) (R.E 25) (R.E 24) - ch32 (R.E 26) (R.E 25) (L.E 24) :=
      bv32_zero_eq_add_sub _ _ _ he27
    have hch := agreeLow_ch (k := k) (eL := R.E 26) (eR := R.E 26) (fL := R.E 25) (fR := R.E 25)
      (fun _ _ => rfl) (fun _ _ => rfl) lowE24
    have hsub0 : ∀ j, j < k → (L.E 23 - R.E 23).getLsbD j = false := by
      intro j hj; rw [heq]; exact (agreeLow_sub_zero_iff_eq _ _).mpr (fun a ha => (hch a ha).symm) j hj
    exact (agreeLow_sub_zero_iff_eq _ _).mp hsub0
  have lowE22 : ∀ i, i < k → (L.E 22).getLsbD i = (R.E 22).getLsbD i := by
    have he26 := bv_ew_diff (L.A 22) (L.E 22) (S1 (L.E 25)) (ch32 (L.E 25) (L.E 24) (L.E 23)) (K40 26) (WL 26)
                            (R.A 22) (R.E 22) (S1 (R.E 25)) (ch32 (R.E 25) (R.E 24) (R.E 23)) (WR 26)
    have hL := L.ew_eq 26 (by omega); have hR := R.ew_eq 26 (by omega)
    simp only [Nat.reduceSub] at hL hR
    rw [← hL, ← hR, hE26, hA22, hE25, hw26] at he26
    simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at he26
    have heq : L.E 22 - R.E 22 = ch32 (R.E 25) (R.E 24) (R.E 23) - ch32 (R.E 25) (L.E 24) (L.E 23) :=
      bv32_zero_eq_add_sub _ _ _ he26
    have hch := agreeLow_ch (k := k) (eL := R.E 25) (eR := R.E 25) (fun _ _ => rfl) lowE24 lowE23
    have hsub0 : ∀ j, j < k → (L.E 22 - R.E 22).getLsbD j = false := by
      intro j hj; rw [heq]; exact (agreeLow_sub_zero_iff_eq _ _).mpr (fun a ha => (hch a ha).symm) j hj
    exact (agreeLow_sub_zero_iff_eq _ _).mp hsub0
  have lowA19 : ∀ i, i < k → (L.A 19).getLsbD i = (R.A 19).getLsbD i := by
    have haeL := trace_ae_elim L 23 (by omega); have haeR := trace_ae_elim R 23 (by omega)
    simp only [Nat.reduceSub] at haeL haeR
    have hdiff := bv_ae_diff (L.A 19) (S0 (L.A 22)) (maj32 (L.A 22) (L.A 21) (L.A 20))
                             (R.A 19) (S0 (R.A 22)) (maj32 (R.A 22) (R.A 21) (R.A 20))
    rw [← haeL, ← haeR, hA23, hA22, hA21, bv32_diff_cancel_mid] at hdiff
    simp only [BitVec.sub_self, BitVec.sub_zero] at hdiff
    have heq : L.A 19 - R.A 19 = (L.E 23 - R.E 23) + (maj32 (R.A 22) (R.A 21) (L.A 20) - maj32 (R.A 22) (R.A 21) (R.A 20)) :=
      (bv32_sub_eq_iff_add _ _ _).mp hdiff.symm
    have hmaj := agreeLow_maj (k := k) (aL := R.A 22) (aR := R.A 22) (bL := R.A 21) (bR := R.A 21)
      (fun _ _ => rfl) (fun _ _ => rfl) lowA20
    have hmaj0 : ∀ j, j < k → (maj32 (R.A 22) (R.A 21) (L.A 20) - maj32 (R.A 22) (R.A 21) (R.A 20)).getLsbD j = (0#32).getLsbD j := by
      intro j hj; rw [((agreeLow_sub_zero_iff_eq _ _).mpr hmaj) j hj]; simp
    have hsub0 : ∀ j, j < k → (L.A 19 - R.A 19).getLsbD j = false := by
      intro j hj; rw [heq]
      have hE23_0 : ∀ a, a < k → (L.E 23 - R.E 23).getLsbD a = (0#32).getLsbD a := by
        intro a ha; rw [(agreeLow_sub_zero_iff_eq _ _).mpr lowE23 a ha]; simp
      have h1 := agreeLow_add hE23_0 hmaj0 j hj
      simpa using h1
    exact (agreeLow_sub_zero_iff_eq _ _).mp hsub0
  have lowA18 : ∀ i, i < k → (L.A 18).getLsbD i = (R.A 18).getLsbD i := by
    have haeL := trace_ae_elim L 22 (by omega); have haeR := trace_ae_elim R 22 (by omega)
    simp only [Nat.reduceSub] at haeL haeR
    have hdiff := bv_ae_diff (L.A 18) (S0 (L.A 21)) (maj32 (L.A 21) (L.A 20) (L.A 19))
                             (R.A 18) (S0 (R.A 21)) (maj32 (R.A 21) (R.A 20) (R.A 19))
    rw [← haeL, ← haeR, hA22, hA21, bv32_diff_cancel_mid] at hdiff
    simp only [BitVec.sub_self, BitVec.sub_zero] at hdiff
    have heq : L.A 18 - R.A 18 = (L.E 22 - R.E 22) + (maj32 (R.A 21) (L.A 20) (L.A 19) - maj32 (R.A 21) (R.A 20) (R.A 19)) :=
      (bv32_sub_eq_iff_add _ _ _).mp hdiff.symm
    have hmaj := agreeLow_maj (k := k) (aL := R.A 21) (aR := R.A 21) (fun _ _ => rfl) lowA20 lowA19
    have hmaj0 : ∀ j, j < k → (maj32 (R.A 21) (L.A 20) (L.A 19) - maj32 (R.A 21) (R.A 20) (R.A 19)).getLsbD j = (0#32).getLsbD j := by
      intro j hj; rw [((agreeLow_sub_zero_iff_eq _ _).mpr hmaj) j hj]; simp
    have hsub0 : ∀ j, j < k → (L.A 18 - R.A 18).getLsbD j = false := by
      intro j hj; rw [heq]
      have hE22_0 : ∀ a, a < k → (L.E 22 - R.E 22).getLsbD a = (0#32).getLsbD a := by
        intro a ha; rw [(agreeLow_sub_zero_iff_eq _ _).mpr lowE22 a ha]; simp
      have h1 := agreeLow_add hE22_0 hmaj0 j hj
      simpa using h1
    exact (agreeLow_sub_zero_iff_eq _ _).mp hsub0
  have lowE21 : ∀ i, i < k → (L.E 21 - R.E 21).getLsbD i =
      (-(WL 25 - WR 25) - (S1 (L.E 24) - S1 (R.E 24))).getLsbD i := by
    have he25 := bv_ew_diff (L.A 21) (L.E 21) (S1 (L.E 24)) (ch32 (L.E 24) (L.E 23) (L.E 22)) (K40 25) (WL 25)
                            (R.A 21) (R.E 21) (S1 (R.E 24)) (ch32 (R.E 24) (R.E 23) (R.E 22)) (WR 25)
    have hL := L.ew_eq 25 (by omega); have hR := R.ew_eq 25 (by omega)
    simp only [Nat.reduceSub] at hL hR
    rw [← hL, ← hR, hE25, hA21] at he25
    simp only [BitVec.sub_self, BitVec.zero_add] at he25
    have heq : L.E 21 - R.E 21 =
        (-(WL 25 - WR 25) - (S1 (L.E 24) - S1 (R.E 24))) -
        (ch32 (L.E 24) (L.E 23) (L.E 22) - ch32 (R.E 24) (R.E 23) (R.E 22)) :=
      bv32_zero_eq_add_three _ _ _ _ he25
    have hch := agreeLow_ch lowE24 lowE23 lowE22
    have hch0 : ∀ j, j < k → (ch32 (L.E 24) (L.E 23) (L.E 22) - ch32 (R.E 24) (R.E 23) (R.E 22)).getLsbD j = (0#32).getLsbD j := by
      intro j hj; rw [((agreeLow_sub_zero_iff_eq _ _).mpr hch) j hj]; simp
    intro i hi; rw [heq]
    have hsub := agreeLow_sub (aL := -(WL 25 - WR 25) - (S1 (L.E 24) - S1 (R.E 24)))
      (aR := -(WL 25 - WR 25) - (S1 (L.E 24) - S1 (R.E 24)))
      (fun _ _ => rfl) hch0 i hi
    simpa [BitVec.sub_zero] using hsub
  have lowA17 : ∀ i, i < k → (L.A 17 - R.A 17).getLsbD i =
      (-(WL 25 - WR 25) + (S0 (L.A 20) - S0 (R.A 20)) - (S1 (L.E 24) - S1 (R.E 24))).getLsbD i := by
    have haeL := trace_ae_elim L 21 (by omega); have haeR := trace_ae_elim R 21 (by omega)
    simp only [Nat.reduceSub] at haeL haeR
    have hdiff := bv_ae_diff (L.A 17) (S0 (L.A 20)) (maj32 (L.A 20) (L.A 19) (L.A 18))
                             (R.A 17) (S0 (R.A 20)) (maj32 (R.A 20) (R.A 19) (R.A 18))
    rw [← haeL, ← haeR, hA21, bv32_diff_cancel_mid] at hdiff
    have heq1 : L.A 17 - R.A 17 - (S0 (L.A 20) - S0 (R.A 20)) =
        (L.E 21 - R.E 21) + (maj32 (L.A 20) (L.A 19) (L.A 18) - maj32 (R.A 20) (R.A 19) (R.A 18)) :=
      (bv32_sub_eq_iff_add _ _ _).mp hdiff.symm
    have heq : L.A 17 - R.A 17 =
        (L.E 21 - R.E 21) + (S0 (L.A 20) - S0 (R.A 20)) +
        (maj32 (L.A 20) (L.A 19) (L.A 18) - maj32 (R.A 20) (R.A 19) (R.A 18)) := by
      have hh := (bv32_sub_eq_iff_add _ _ _).mp heq1
      rw [hh]; ac_rfl
    have hmaj := agreeLow_maj lowA20 lowA19 lowA18
    have hmaj0 : ∀ j, j < k → (maj32 (L.A 20) (L.A 19) (L.A 18) - maj32 (R.A 20) (R.A 19) (R.A 18)).getLsbD j = (0#32).getLsbD j := by
      intro j hj; rw [((agreeLow_sub_zero_iff_eq _ _).mpr hmaj) j hj]; simp
    intro i hi; rw [heq]
    have h1 := agreeLow_add lowE21 (fun (_ : Nat) (_ : _ < k) => (rfl : (S0 (L.A 20) - S0 (R.A 20)).getLsbD _ = _))
    have h2 := agreeLow_add h1 hmaj0 i hi
    have hsum : (-(WL 25 - WR 25) - (S1 (L.E 24) - S1 (R.E 24))) + (S0 (L.A 20) - S0 (R.A 20)) + 0#32 =
                (-(WL 25 - WR 25) + (S0 (L.A 20) - S0 (R.A 20)) - (S1 (L.E 24) - S1 (R.E 24))) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_zero]; ac_rfl
    rwa [hsum] at h2
  exact ⟨hE24, hA20, lowE23, lowE22, lowA19, lowA18, lowE21, lowA17⟩

/-! ### Constant-Bit Masks via Odd 3-Bit Block Decomposition (`omega` Interval Arithmetic) -/

theorem blk3_diff_odd_bound (b dx : BitVec 3) (hdx : dx = 1#3 ∨ dx = 3#3 ∨ dx = 7#3) :
    ∃ m : Int, ((b.toNat : Int) - ((b ^^^ dx).toNat : Int)) = 2 * m + 1 ∧ -4 ≤ m ∧ m ≤ 3 := by
  have hfin : ∀ bv dxv : Fin 8, dxv.val = 1 ∨ dxv.val = 3 ∨ dxv.val = 7 →
      let d : Int := (bv.val : Int) - ((bv.val ^^^ dxv.val) : Int)
      (d = -7 ∨ d = -5 ∨ d = -3 ∨ d = -1 ∨ d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) := by decide
  have hdx' : dx.toNat = 1 ∨ dx.toNat = 3 ∨ dx.toNat = 7 := by
    rcases hdx with rfl | rfl | rfl <;> decide
  have hd := hfin ⟨b.toNat, b.isLt⟩ ⟨dx.toNat, dx.isLt⟩ hdx'
  dsimp at hd
  rw [← BitVec.toNat_xor] at hd
  rcases hd with h | h | h | h | h | h | h | h
  · exact ⟨-4, by omega, by omega, by omega⟩
  · exact ⟨-3, by omega, by omega, by omega⟩
  · exact ⟨-2, by omega, by omega, by omega⟩
  · exact ⟨-1, by omega, by omega, by omega⟩
  · exact ⟨0, by omega, by omega, by omega⟩
  · exact ⟨1, by omega, by omega, by omega⟩
  · exact ⟨2, by omega, by omega, by omega⟩
  · exact ⟨3, by omega, by omega, by omega⟩

theorem bitvec_block3_shift_toNat (s : BitVec 32) (sh : Nat) (hsh : sh + 3 ≤ 32) :
    let u := s &&& (7#32 <<< sh)
    let b : BitVec 3 := (s >>> sh).setWidth 3
    u = b.setWidth 32 <<< sh ∧ u.toNat = b.toNat * 2^sh := by
  intro u b
  have hu_eq : u = b.setWidth 32 <<< sh := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, b, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
               BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases hsi : sh ≤ i
    · have h32 : i - sh < 32 := by omega
      have hnlt : decide (i < sh) = false := decide_eq_false (by omega)
      by_cases hlt : i - sh < 3
      · have hb1 : (7#32).getLsbD (i - sh) = true := by
          rcases (by omega : i - sh = 0 ∨ i - sh = 1 ∨ i - sh = 2) with h | h | h <;> rw [h] <;> decide
        simp [hnlt, hlt, hb1, h32, show sh + (i - sh) = i by omega]
      · have hb0 : (7#32).getLsbD (i - sh) = false := by
          have hfin : ∀ j : Fin 32, ¬ j.val < 3 → (7#32).getLsbD j.val = false := by decide
          exact hfin ⟨i - sh, by omega⟩ hlt
        simp [hnlt, hlt, hb0]
    · have hlt_sh : i < sh := Nat.lt_of_not_le hsi
      simp [hlt_sh]
  refine ⟨hu_eq, ?_⟩
  rw [hu_eq, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have hb_lt : b.toNat < 8 := b.isLt
  have hmod : b.toNat % 2^32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have hpow : b.toNat <<< sh = b.toNat * 2^sh := Nat.shiftLeft_eq _ _
  have hle : b.toNat * 2^sh < 2^32 := by
    have hp : 2^sh * 8 ≤ 2^32 := by
      rw [show (8 : Nat) = 2^3 by rfl, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) hsh
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb_lt (Nat.pow_pos (by omega))) (by omega)
  rw [hmod, hpow, Nat.mod_eq_of_lt hle]

theorem three_block_diff_int (s : BitVec 32) (dx : BitVec 3)
    (hdx : dx = 1#3 ∨ dx = 3#3 ∨ dx = 7#3)
    (sh1 sh2 sh3 : Nat) (h1 : sh1 + 3 ≤ 32) (h2 : sh2 + 3 ≤ 32) (h3 : sh3 + 3 ≤ 32)
    (h12 : (7#32 <<< sh1) &&& (7#32 <<< sh2) = 0#32)
    (h13 : (7#32 <<< sh1) &&& (7#32 <<< sh3) = 0#32)
    (h23 : (7#32 <<< sh2) &&& (7#32 <<< sh3) = 0#32) :
    let m := (dx.setWidth 32 <<< sh1) ^^^ (dx.setWidth 32 <<< sh2) ^^^ (dx.setWidth 32 <<< sh3)
    ∃ m1 m2 m3 : Int,
      -4 ≤ m1 ∧ m1 ≤ 3 ∧ -4 ≤ m2 ∧ m2 ≤ 3 ∧ -4 ≤ m3 ∧ m3 ≤ 3 ∧
      ((s - (s ^^^ m)).toNat : Int) % (2^29 : Int) =
        ((2 * m1 + 1) * (2^sh1 : Int) + (2 * m2 + 1) * (2^sh2 : Int) + (2 * m3 + 1) * (2^sh3 : Int)) % (2^29 : Int) := by
  intro m
  let M : BitVec 32 := (7#32 <<< sh1) ^^^ (7#32 <<< sh2) ^^^ (7#32 <<< sh3)
  have hmM : m &&& ~~~M = 0#32 := by
    have hm_sub : ∀ i, i < 32 → m.getLsbD i = true → M.getLsbD i = true := by
      intro i hi hmi
      have hsh : ∀ (sh : Nat), (BitVec.setWidth 32 dx <<< sh).getLsbD i = true →
          (7#32 <<< sh).getLsbD i = true := by
        intro sh hgi
        rw [BitVec.getLsbD_shiftLeft] at hgi ⊢
        simp only [hi, decide_true, Bool.true_and] at hgi ⊢
        rcases Bool.and_eq_true_iff.mp hgi with ⟨hcond, hdx_i⟩
        refine Bool.and_eq_true_iff.mpr ⟨hcond, ?_⟩
        rw [BitVec.getLsbD_setWidth] at hdx_i
        rcases Bool.and_eq_true_iff.mp hdx_i with ⟨_, hdx_b⟩
        have hlt : i - sh < 3 := by
          cases Nat.lt_or_ge (i - sh) 3 with
          | inl h => exact h
          | inr hge =>
            have hbf := bv_getLsbD_ge dx hge
            rw [hbf] at hdx_b; exact absurd hdx_b (by decide)
        have h7 : ∀ j : Fin 3, (7#32).getLsbD j.val = true := by decide
        exact h7 ⟨i - sh, hlt⟩
      simp only [m, M, BitVec.getLsbD_xor] at hmi ⊢
      have hd12 := congrArg (fun x => x.getLsbD i) h12
      have hd13 := congrArg (fun x => x.getLsbD i) h13
      have hd23 := congrArg (fun x => x.getLsbD i) h23
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd12 hd13 hd23
      cases hx1 : (BitVec.setWidth 32 dx <<< sh1).getLsbD i
      · cases hx2 : (BitVec.setWidth 32 dx <<< sh2).getLsbD i
        · have hx3 : (BitVec.setWidth 32 dx <<< sh3).getLsbD i = true := by
            rw [hx1, hx2] at hmi; simpa using hmi
          have hy3 := hsh sh3 hx3
          have hy1 : (7#32 <<< sh1).getLsbD i = false := by
            rw [hy3] at hd13; cases h : (7#32 <<< sh1).getLsbD i <;> simp_all
          have hy2 : (7#32 <<< sh2).getLsbD i = false := by
            rw [hy3] at hd23; cases h : (7#32 <<< sh2).getLsbD i <;> simp_all
          rw [hy1, hy2, hy3]; rfl
        · have hy2 := hsh sh2 hx2
          have hy1 : (7#32 <<< sh1).getLsbD i = false := by
            rw [hy2] at hd12; cases h : (7#32 <<< sh1).getLsbD i <;> simp_all
          have hy3 : (7#32 <<< sh3).getLsbD i = false := by
            rw [hy2] at hd23; cases h : (7#32 <<< sh3).getLsbD i <;> simp_all
          rw [hy1, hy2, hy3]; rfl
      · have hy1 := hsh sh1 hx1
        have hy2 : (7#32 <<< sh2).getLsbD i = false := by
          rw [hy1] at hd12; cases h : (7#32 <<< sh2).getLsbD i <;> simp_all
        have hy3 : (7#32 <<< sh3).getLsbD i = false := by
          rw [hy1] at hd13; cases h : (7#32 <<< sh3).getLsbD i <;> simp_all
        rw [hy1, hy2, hy3]; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    cases hm_i : m.getLsbD i
    · simp
    · rw [hm_sub i hi hm_i]; simp
  rw [mask_sub_xor_elim s m M hmM]
  let b1 : BitVec 3 := (s >>> sh1).setWidth 3
  let b2 : BitVec 3 := (s >>> sh2).setWidth 3
  let b3 : BitVec 3 := (s >>> sh3).setWidth 3
  obtain ⟨m1, hm1_eq, hm1_lo, hm1_hi⟩ := blk3_diff_odd_bound b1 dx hdx
  obtain ⟨m2, hm2_eq, hm2_lo, hm2_hi⟩ := blk3_diff_odd_bound b2 dx hdx
  obtain ⟨m3, hm3_eq, hm3_lo, hm3_hi⟩ := blk3_diff_odd_bound b3 dx hdx
  refine ⟨m1, m2, m3, hm1_lo, hm1_hi, hm2_lo, hm2_hi, hm3_lo, hm3_hi, ?_⟩
  have hsM : s &&& M = (b1.setWidth 32 <<< sh1) + (b2.setWidth 32 <<< sh2) + (b3.setWidth 32 <<< sh3) := by
    have hb1 := (bitvec_block3_shift_toNat s sh1 h1).1
    have hb2 := (bitvec_block3_shift_toNat s sh2 h2).1
    have hb3 := (bitvec_block3_shift_toNat s sh3 h3).1
    have ha12 : (s &&& (7#32 <<< sh1)) &&& (s &&& (7#32 <<< sh2)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have h12i := congrArg (fun x => x.getLsbD i) h12
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h12i
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases h7a : (7#32 <<< sh1).getLsbD i <;> cases h7b : (7#32 <<< sh2).getLsbD i <;> simp [h7a, h7b] at h12i ⊢
    have ha123 : ((s &&& (7#32 <<< sh1)) ^^^ (s &&& (7#32 <<< sh2))) &&& (s &&& (7#32 <<< sh3)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have h13i := congrArg (fun x => x.getLsbD i) h13
      have h23i := congrArg (fun x => x.getLsbD i) h23
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h13i h23i
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases h7a : (7#32 <<< sh1).getLsbD i <;> cases h7b : (7#32 <<< sh2).getLsbD i <;>
      cases h7c : (7#32 <<< sh3).getLsbD i <;> simp [h7a, h7b, h7c] at h13i h23i ⊢
    have hxor : s &&& M = ((s &&& (7#32 <<< sh1)) ^^^ (s &&& (7#32 <<< sh2))) ^^^ (s &&& (7#32 <<< sh3)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [M, BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases (s.getLsbD i) <;> cases ((7#32 <<< sh1).getLsbD i) <;> cases ((7#32 <<< sh2).getLsbD i) <;> cases ((7#32 <<< sh3).getLsbD i) <;> simp
    rw [hxor, xor_eq_add_of_and_zero _ _ ha123, xor_eq_add_of_and_zero _ _ ha12, ← hb1, ← hb2, ← hb3]
  have hsMx : (s &&& M) ^^^ m =
      ((b1 ^^^ dx).setWidth 32 <<< sh1) + ((b2 ^^^ dx).setWidth 32 <<< sh2) + ((b3 ^^^ dx).setWidth 32 <<< sh3) := by
    have hdx_sub : ∀ (b : BitVec 3) (sh : Nat),
        (b.setWidth 32 <<< sh) ^^^ (dx.setWidth 32 <<< sh) = ((b ^^^ dx).setWidth 32 <<< sh) := by
      intro b sh; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      cases decide (i < sh) <;> cases decide (i - sh < 32) <;>
      cases b.getLsbD (i - sh) <;> cases dx.getLsbD (i - sh) <;> rfl
    have hx_split : (s &&& M) ^^^ m =
        (((b1 ^^^ dx).setWidth 32 <<< sh1) ^^^ ((b2 ^^^ dx).setWidth 32 <<< sh2)) ^^^ ((b3 ^^^ dx).setWidth 32 <<< sh3) := by
      have hb1 := (bitvec_block3_shift_toNat s sh1 h1).1
      have hb2 := (bitvec_block3_shift_toNat s sh2 h2).1
      have hb3 := (bitvec_block3_shift_toNat s sh3 h3).1
      have hxor : s &&& M = ((s &&& (7#32 <<< sh1)) ^^^ (s &&& (7#32 <<< sh2))) ^^^ (s &&& (7#32 <<< sh3)) := by
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [M, BitVec.getLsbD_and, BitVec.getLsbD_xor]
        cases (s.getLsbD i) <;> cases ((7#32 <<< sh1).getLsbD i) <;> cases ((7#32 <<< sh2).getLsbD i) <;> cases ((7#32 <<< sh3).getLsbD i) <;> simp
      rw [hxor, hb1, hb2, hb3]
      simp only [m]
      rw [← hdx_sub b1 sh1, ← hdx_sub b2 sh2, ← hdx_sub b3 sh3]
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
      cases ((b1.setWidth 32 <<< sh1).getLsbD i) <;> cases ((b2.setWidth 32 <<< sh2).getLsbD i) <;>
      cases ((b3.setWidth 32 <<< sh3).getLsbD i) <;> cases ((dx.setWidth 32 <<< sh1).getLsbD i) <;>
      cases ((dx.setWidth 32 <<< sh2).getLsbD i) <;> cases ((dx.setWidth 32 <<< sh3).getLsbD i) <;> simp
    have hdisj_b : ∀ (x y : BitVec 3) (sa sb : Nat),
        (7#32 <<< sa) &&& (7#32 <<< sb) = 0#32 →
        (x.setWidth 32 <<< sa) &&& (y.setWidth 32 <<< sb) = 0#32 := by
      intro x y sa sb hab; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h12i := congrArg (fun z => z.getLsbD i) hab
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero] at h12i
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
      have hi32 : decide (i < 32) = true := decide_eq_true hi
      rw [hi32, Bool.true_and] at h12i ⊢
      have h7 : ∀ j : Nat, j < 3 → (7#32).getLsbD j = true := by
        intro j hj; rcases (by omega : j=0∨j=1∨j=2) with rfl|rfl|rfl <;> decide
      by_cases hsa : sa ≤ i
      · have hna : decide (i < sa) = false := decide_eq_false (by omega)
        have h32a : decide (i - sa < 32) = true := decide_eq_true (by omega)
        by_cases hsb : sb ≤ i
        · have hnb : decide (i < sb) = false := decide_eq_false (by omega)
          have h32b : decide (i - sb < 32) = true := decide_eq_true (by omega)
          rw [hna, hnb] at h12i ⊢
          simp only [Bool.not_false, Bool.true_and, h32a, h32b] at h12i ⊢
          by_cases ha3 : i - sa < 3
          · by_cases hb3 : i - sb < 3
            · rw [h7 _ ha3, h7 _ hb3] at h12i; simp at h12i
            · rw [bv_getLsbD_ge y (Nat.not_lt.mp hb3)]; simp
          · rw [bv_getLsbD_ge x (Nat.not_lt.mp ha3)]; simp
        · have htb : decide (i < sb) = true := decide_eq_true (by omega)
          simp [htb]
      · have hta : decide (i < sa) = true := decide_eq_true (by omega)
        simp [hta]
    have ha12 := hdisj_b (b1 ^^^ dx) (b2 ^^^ dx) sh1 sh2 h12
    have ha13 := hdisj_b (b1 ^^^ dx) (b3 ^^^ dx) sh1 sh3 h13
    have ha23 := hdisj_b (b2 ^^^ dx) (b3 ^^^ dx) sh2 sh3 h23
    have ha123 : (((b1 ^^^ dx).setWidth 32 <<< sh1) ^^^ ((b2 ^^^ dx).setWidth 32 <<< sh2)) &&&
        ((b3 ^^^ dx).setWidth 32 <<< sh3) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have h13i := congrArg (fun z => z.getLsbD i) ha13
      have h23i := congrArg (fun z => z.getLsbD i) ha23
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h13i h23i
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
      cases h1v : ((b1 ^^^ dx).setWidth 32 <<< sh1).getLsbD i <;>
      cases h2v : ((b2 ^^^ dx).setWidth 32 <<< sh2).getLsbD i <;>
      cases h3v : ((b3 ^^^ dx).setWidth 32 <<< sh3).getLsbD i <;>
      · try rw [h1v] at h13i
        try rw [h2v] at h23i
        try rw [h3v] at h13i h23i
        simp_all
    rw [hx_split, xor_eq_add_of_and_zero _ _ ha123, xor_eq_add_of_and_zero _ _ ha12]
  rw [hsMx, hsM]
  have hsh_toNat : ∀ (v : BitVec 3) (sh : Nat), sh + 3 ≤ 32 → (v.setWidth 32 <<< sh).toNat = v.toNat * 2^sh := by
    intro v sh hsh
    have hv : v.toNat < 8 := v.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show v.toNat < 2^32 by omega), Nat.shiftLeft_eq]
    have hp : 8 * 2^sh ≤ 2^32 := by
      rw [Nat.mul_comm, show (8 : Nat) = 2^3 by rfl, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) hsh
    have hlt : v.toNat * 2^sh < 8 * 2^sh := Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos (by omega))
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hp)
  have hb_sub : ∀ x y : BitVec 32, ((x - y).toNat : Int) % (2^29 : Int) = ((x.toNat : Int) - (y.toNat : Int)) % (2^29 : Int) :=
    bv32_sub_toNat_mod29
  have htriple_mod : ∀ (u1 u2 u3 : BitVec 3),
      (((((u1.setWidth 32 <<< sh1).toNat + (u2.setWidth 32 <<< sh2).toNat) % 2^32 +
          (u3.setWidth 32 <<< sh3).toNat) % 2^32 : Nat) : Int) % (2^29 : Int) =
      ((u1.toNat : Int) * (2^sh1 : Int) + (u2.toNat : Int) * (2^sh2 : Int) + (u3.toNat : Int) * (2^sh3 : Int)) % (2^29 : Int) := by
    intro u1 u2 u3
    rw [hsh_toNat u1 sh1 h1, hsh_toNat u2 sh2 h2, hsh_toNat u3 sh3 h3]
    have hnat : ((u1.toNat * 2^sh1 + u2.toNat * 2^sh2) % 2^32 + u3.toNat * 2^sh3) % 2^32 % 2^29 =
        (u1.toNat * 2^sh1 + u2.toNat * 2^sh2 + u3.toNat * 2^sh3) % 2^29 := by
      have hd : 2^29 ∣ 2^32 := ⟨8, by decide⟩
      rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]
    have hcast : (((u1.toNat * 2^sh1 + u2.toNat * 2^sh2 + u3.toNat * 2^sh3 : Nat) : Int)) =
        (u1.toNat : Int) * (2^sh1 : Int) + (u2.toNat : Int) * (2^sh2 : Int) + (u3.toNat : Int) * (2^sh3 : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; rfl
    have h29 : (2^29 : Int) = ((2^29 : Nat) : Int) := by decide
    rw [h29, ← Int.natCast_emod, hnat, Int.natCast_emod, hcast]
  rw [hb_sub]
  simp only [BitVec.toNat_add]
  rw [Int.sub_emod, htriple_mod b1 b2 b3, htriple_mod (b1 ^^^ dx) (b2 ^^^ dx) (b3 ^^^ dx), ← Int.sub_emod]
  have hlin : ∀ (a1 a2 a3 c1 c2 c3 d1 d2 d3 : Int),
      (a1 * d1 + a2 * d2 + a3 * d3) - (c1 * d1 + c2 * d2 + c3 * d3) =
        (a1 - c1) * d1 + (a2 - c2) * d2 + (a3 - c3) * d3 := by
    intro a1 a2 a3 c1 c2 c3 d1 d2 d3; simp only [Int.sub_mul]; omega
  rw [hlin, hm1_eq, hm2_eq, hm3_eq]

theorem dS1_mod29_int_form (eL : BitVec 32) :
    ∃ m4 m18 m23 : Int,
      -4 ≤ m4 ∧ m4 ≤ 3 ∧ -4 ≤ m18 ∧ m18 ≤ 3 ∧ -4 ≤ m23 ∧ m23 ≤ 3 ∧
      ((S1 eL - S1 (eL + 0x20000000#32)).toNat : Int) % (2^29 : Int) =
        ((2 * m4 + 1) * 16 + (2 * m18 + 1) * 262144 + (2 * m23 + 1) * 8388608) % (2^29 : Int) := by
  have he := top3_diff_add_2_29 eL; dsimp at he
  rw [he, xl_S1.map_xor]
  have hm1 : S1 0x20000000#32 = ((1#3).setWidth 32 <<< 4) ^^^ ((1#3).setWidth 32 <<< 18) ^^^ ((1#3).setWidth 32 <<< 23) := by decide
  have hm2 : S1 0x60000000#32 = ((3#3).setWidth 32 <<< 4) ^^^ ((3#3).setWidth 32 <<< 18) ^^^ ((3#3).setWidth 32 <<< 23) := by decide
  have hm3 : S1 0xe0000000#32 = ((7#3).setWidth 32 <<< 4) ^^^ ((7#3).setWidth 32 <<< 18) ^^^ ((7#3).setWidth 32 <<< 23) := by decide
  have hd12 : (7#32 <<< 4) &&& (7#32 <<< 18) = 0#32 := by decide
  have hd13 : (7#32 <<< 4) &&& (7#32 <<< 23) = 0#32 := by decide
  have hd23 : (7#32 <<< 18) &&& (7#32 <<< 23) = 0#32 := by decide
  cases eL.getLsbD 29 <;> cases eL.getLsbD 30 <;>
    simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · rw [hm1]; exact three_block_diff_int (S1 eL) 1#3 (Or.inl rfl) 4 18 23 (by omega) (by omega) (by omega) hd12 hd13 hd23
  · rw [hm1]; exact three_block_diff_int (S1 eL) 1#3 (Or.inl rfl) 4 18 23 (by omega) (by omega) (by omega) hd12 hd13 hd23
  · rw [hm2]; exact three_block_diff_int (S1 eL) 3#3 (Or.inr (Or.inl rfl)) 4 18 23 (by omega) (by omega) (by omega) hd12 hd13 hd23
  · rw [hm3]; exact three_block_diff_int (S1 eL) 7#3 (Or.inr (Or.inr rfl)) 4 18 23 (by omega) (by omega) (by omega) hd12 hd13 hd23

theorem dS0_mod29_int_form (aL : BitVec 32) :
    ∃ n7 n16 n27 : Int,
      -4 ≤ n7 ∧ n7 ≤ 3 ∧ -4 ≤ n16 ∧ n16 ≤ 3 ∧ -4 ≤ n27 ∧ n27 ≤ 3 ∧
      ((S0 aL - S0 (aL + 0x20000000#32)).toNat : Int) % (2^29 : Int) =
        ((2 * n7 + 1) * 128 + (2 * n16 + 1) * 65536 + (2 * n27 + 1) * 134217728) % (2^29 : Int) := by
  have ha := top3_diff_add_2_29 aL; dsimp at ha
  rw [ha, xl_S0.map_xor]
  have hm1 : S0 0x20000000#32 = ((1#3).setWidth 32 <<< 7) ^^^ ((1#3).setWidth 32 <<< 16) ^^^ ((1#3).setWidth 32 <<< 27) := by decide
  have hm2 : S0 0x60000000#32 = ((3#3).setWidth 32 <<< 7) ^^^ ((3#3).setWidth 32 <<< 16) ^^^ ((3#3).setWidth 32 <<< 27) := by decide
  have hm3 : S0 0xe0000000#32 = ((7#3).setWidth 32 <<< 7) ^^^ ((7#3).setWidth 32 <<< 16) ^^^ ((7#3).setWidth 32 <<< 27) := by decide
  have hd12 : (7#32 <<< 7) &&& (7#32 <<< 16) = 0#32 := by decide
  have hd13 : (7#32 <<< 7) &&& (7#32 <<< 27) = 0#32 := by decide
  have hd23 : (7#32 <<< 16) &&& (7#32 <<< 27) = 0#32 := by decide
  cases aL.getLsbD 29 <;> cases aL.getLsbD 30 <;>
    simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · rw [hm1]; exact three_block_diff_int (S0 aL) 1#3 (Or.inl rfl) 7 16 27 (by omega) (by omega) (by omega) hd12 hd13 hd23
  · rw [hm1]; exact three_block_diff_int (S0 aL) 1#3 (Or.inl rfl) 7 16 27 (by omega) (by omega) (by omega) hd12 hd13 hd23
  · rw [hm2]; exact three_block_diff_int (S0 aL) 3#3 (Or.inr (Or.inl rfl)) 7 16 27 (by omega) (by omega) (by omega) hd12 hd13 hd23
  · rw [hm3]; exact three_block_diff_int (S0 aL) 7#3 (Or.inr (Or.inr rfl)) 7 16 27 (by omega) (by omega) (by omega) hd12 hd13 hd23

theorem mask_lt29_eq_of_agreeLow29 (x y mask : BitVec 32)
    (hm : mask.toNat < 2^29) (hxy : ∀ i, i < 29 → x.getLsbD i = y.getLsbD i) :
    x &&& mask = y &&& mask := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases hi29 : i < 29
  · rw [hxy i hi29]
  · have hmf : mask.getLsbD i = false := by
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 2^29 ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
      have hz : mask.toNat / 2^i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hm hp)
      simp [hz]
    simp [hmf]

theorem bv32_eq_add_2_29_of_sub_neg {x y : BitVec 32} (h : x - y = -(1#32 <<< 29)) :
    y = x + 0x20000000#32 := by
  have h0 : -(1#32 <<< 29) = -0x20000000#32 := by decide
  have hx : x = -0x20000000#32 + y := (bv32_sub_eq_iff_add x y (-0x20000000#32)).mp (h.trans h0)
  have hy := congrArg (· + 0x20000000#32) hx
  rw [BitVec.add_comm (-0x20000000#32) y, BitVec.add_assoc, BitVec.add_comm (-0x20000000#32) 0x20000000#32] at hy
  have hz' : 0x20000000#32 + (-0x20000000#32 : BitVec 32) = 0#32 := by decide
  rw [hz', BitVec.add_zero] at hy
  exact hy.symm

private theorem bit_of_div_mod (N k m j v : Nat) (h : (N / 2^k) % 2^m = v) (hj : j < m) :
    (N / 2^(k + j)) % 2 = (v / 2^j) % 2 := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hpow : 2^m = 2^(m - j) * 2^j := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
  have h2 : 2 ∣ 2^(m - j) :=
    ⟨2^(m - j - 1), by
      have hm : (m - j - 1) + 1 = m - j := by omega
      rw [← hm]; exact Nat.pow_succ'⟩
  have hdiv : ((N / 2^k) % (2^(m - j) * 2^j)) / 2^j = ((N / 2^k) / 2^j) % 2^(m - j) :=
    Nat.mod_mul_left_div_self (N / 2^k) (2^j) (2^(m - j))
  rw [← h, hpow, hdiv, Nat.mod_mod_of_dvd _ h2]

private theorem qr_props_dE21 (N : Nat) (Q R : Int)
    (hN : (N : Int) = 524288 * Q + R) (hQ0 : 0 ≤ Q) (hQ1 : Q < 256)
    (hR0 : 70443 ≤ R) (hR1 : R ≤ 70667) (hRm : R % 16 = 11) (hRd : (R / 16) % 2 = 0) :
    N % 16 = 11 ∧ (N / 16) % 2 = 0 ∧ (N / 2048) % 256 = 34 ∧ (N / 134217728) % 4 = 0 := by
  have h0 : N % 16 = 11 := by clear hQ0 hQ1 hR0 hR1 hRd; omega
  have h4 : (N / 16) % 2 = 0 := by clear hQ0 hQ1 hR0 hR1 hRm; omega
  have h11 : (N / 2048) % 256 = 34 := by clear hQ0 hQ1 hRm hRd; omega
  have h27 : (N / 134217728) % 4 = 0 := by
    have hlt : N < 134217728 := by clear hRm hRd; omega
    rw [Nat.div_eq_of_lt hlt]
  exact ⟨h0, h4, h11, h27⟩

/-- Exact 15-constant-bit invariant on `dE[21]` across ALL `E[24]` with `dE[24] = -2^29`:
    `(-dW[25] - dS1(E[24])) &&& 0x1807f81f = 0x0001100b`! -/
theorem dE21_const15_invariant (eL eR : BitVec 32) (he : eL - eR = -(1#32 <<< 29)) :
    ((-0x1c1aec65#32 - (S1 eL - S1 eR)) &&& 0x1807f81f#32 = 0x0001100b#32) := by
  have heR : eR = eL + 0x20000000#32 := bv32_eq_add_2_29_of_sub_neg he
  rw [heR]
  obtain ⟨m4, m18, m23, hm4l, hm4h, hm18l, hm18h, hm23l, hm23h, hds1⟩ := dS1_mod29_int_form eL
  let rhs : BitVec 32 := -0x1c1aec65#32 - (S1 eL - S1 (eL + 0x20000000#32))
  have hrhs_mod : ((rhs.toNat % 2^29 : Nat) : Int) =
      (65344411 - (2 * m4 + 1) * 16 - (2 * m18 + 1) * 262144 - (2 * m23 + 1) * 8388608) := by
    have hdw : ((-0x1c1aec65#32).toNat : Int) % (2^29 : Int) = (65344411 : Int) % (2^29 : Int) := by decide
    have hsub : (rhs.toNat : Int) % (2^29 : Int) =
        (((-0x1c1aec65#32).toNat : Int) - ((S1 eL - S1 (eL + 0x20000000#32)).toNat : Int)) % (2^29 : Int) :=
      bv32_sub_toNat_mod29 (-0x1c1aec65#32) (S1 eL - S1 (eL + 0x20000000#32))
    rw [Int.sub_emod, hdw, hds1, ← Int.sub_emod] at hsub
    have hRmod : (65344411 - ((2 * m4 + 1) * 16 + (2 * m18 + 1) * 262144 + (2 * m23 + 1) * 8388608)) % (2^29 : Int) =
        65344411 - (2 * m4 + 1) * 16 - (2 * m18 + 1) * 262144 - (2 * m23 + 1) * 8388608 := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [hRmod] at hsub
    exact (Int.natCast_emod rhs.toNat (2^29)).trans hsub
  have hN : ∃ N : Nat, N = rhs.toNat % 2^29 ∧
      N % 16 = 11 ∧ (N / 16) % 2 = 0 ∧ (N / 2048) % 256 = 34 ∧ (N / 134217728) % 4 = 0 := by
    have hQ : 0 ≤ (124 - m18 - 16 * (2 * m23 + 1) : Int) ∧ (124 - m18 - 16 * (2 * m23 + 1) : Int) < 256 := by omega
    have hR : 70443 ≤ (70555 - (2 * m4 + 1) * 16 : Int) ∧ (70555 - (2 * m4 + 1) * 16 : Int) ≤ 70667 := by omega
    have hRm : (70555 - (2 * m4 + 1) * 16 : Int) % 16 = 11 := by clear hds1 hrhs_mod hQ hR; omega
    have hRd : ((70555 - (2 * m4 + 1) * 16 : Int) / 16) % 2 = 0 := by clear hds1 hrhs_mod hQ hR hRm; omega
    have hEq : ((rhs.toNat % 2^29 : Nat) : Int) =
        524288 * (124 - m18 - 16 * (2 * m23 + 1)) + (70555 - (2 * m4 + 1) * 16) := by
      clear hQ hR hRm hRd; omega
    exact ⟨rhs.toNat % 2^29, rfl, qr_props_dE21 _ _ _ hEq hQ.1 hQ.2 hR.1 hR.2 hRm hRd⟩
  obtain ⟨N, hNeq, hN0, hN4, hN11, hN27⟩ := hN
  clear hrhs_mod hds1 hm4l hm4h hm18l hm18h hm23l hm23h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  by_cases hi29 : i < 29
  · have hbit_rhs : rhs.getLsbD i = decide ((N / 2^i) % 2 = 1) := by
      rw [hNeq, bv_getLsbD_eq_decide, nat_div_mod29_bit rhs.toNat i hi29]
    have hmask : (0x1807f81f#32).getLsbD i = true →
        decide ((N / 2^i) % 2 = 1) = (0x0001100b#32).getLsbD i := by
      intro hm
      have hidx : i < 4 ∨ i = 4 ∨ (11 ≤ i ∧ i < 19) ∨ i = 27 ∨ i = 28 := by
        have hfin : ∀ j : Fin 29, (0x1807f81f#32).getLsbD j.val = true →
            j.val < 4 ∨ j.val = 4 ∨ (11 ≤ j.val ∧ j.val < 19) ∨ j.val = 27 ∨ j.val = 28 := by decide
        exact hfin ⟨i, hi29⟩ hm
      rcases hidx with hlt4 | rfl | ⟨h11a, h11b⟩ | rfl | rfl
      · have hd4 : (N / 2^i) % 2 = (11 / 2^i) % 2 := by
          simpa using bit_of_div_mod N 0 4 i 11 (by simpa using hN0) hlt4
        rw [hd4]
        have hfin4 : ∀ j : Fin 4, decide ((11 / 2^j.val) % 2 = 1) = (0x0001100b#32).getLsbD j.val := by decide
        exact hfin4 ⟨i, hlt4⟩
      · have hval : (0x0001100b#32).getLsbD 4 = false := by decide
        rw [hval]; simp [show (2^4 : Nat) = 16 by rfl, hN4]
      · have hd8 : (N / 2^i) % 2 = (34 / 2^(i - 11)) % 2 := by
          have hb := bit_of_div_mod N 11 8 (i - 11) 34 (by simpa using hN11) (by omega)
          simpa [show 11 + (i - 11) = i by omega] using hb
        rw [hd8]
        have hfin8 : ∀ j : Fin 8, decide ((34 / 2^j.val) % 2 = 1) = (0x0001100b#32).getLsbD (11 + j.val) := by decide
        have hres := hfin8 ⟨i - 11, by omega⟩
        simpa [show 11 + (i - 11) = i by omega] using hres
      · have hval : (0x0001100b#32).getLsbD 27 = false := by decide
        have hb : (N / 2^27) % 2 = 0 := by
          simpa using bit_of_div_mod N 27 2 0 0 (by simpa using hN27) (by omega)
        rw [hval, hb]; rfl
      · have hval : (0x0001100b#32).getLsbD 28 = false := by decide
        have hb : (N / 2^28) % 2 = 0 := by
          simpa using bit_of_div_mod N 27 2 1 0 (by simpa using hN27) (by omega)
        rw [hval, hb]; rfl
    cases hm : (0x1807f81f#32).getLsbD i
    · have hv : (0x0001100b#32).getLsbD i = false := by
        have hfin : ∀ j : Fin 29, (0x1807f81f#32).getLsbD j.val = false → (0x0001100b#32).getLsbD j.val = false := by decide
        exact hfin ⟨i, hi29⟩ hm
      simp [hv]
    · simp only [Bool.and_true]; change rhs.getLsbD i = (0x0001100b#32).getLsbD i; rw [hbit_rhs]; exact hmask hm
  · have hfin : ∀ j : Fin 32, 29 ≤ j.val →
        (0x1807f81f#32).getLsbD j.val = false ∧ (0x0001100b#32).getLsbD j.val = false := by decide
    have hj := hfin ⟨i, hi⟩ (Nat.le_of_not_lt hi29)
    simp [hj.1, hj.2]

private theorem qr_props_dA17 (L Q R : Int)
    (hL : L = 131072 * Q + R) (hR0 : 0 ≤ R) (hR1 : R < 8192)
    (hRm : R % 16 = 11) (hRd : (R / 16) % 2 = 0) :
    L % 16 = 11 ∧ (L / 16) % 2 = 0 ∧ (L / 8192) % 16 = 0 := by
  have h0 : L % 16 = 11 := by clear hR0 hR1 hRd; omega
  have h4 : (L / 16) % 2 = 0 := by clear hR0 hR1 hRm; omega
  have h13 : (L / 8192) % 16 = 0 := by clear hRm hRd; omega
  exact ⟨h0, h4, h13⟩

private theorem add_c_props_dA17 (N : Nat) (L c : Int)
    (hNL : (N : Int) = L + c) (hL0 : 0 ≤ L) (hL1 : L < 134217728)
    (hc : c = 134217728 ∨ c = 402653184)
    (hp0 : L % 16 = 11) (hp4 : (L / 16) % 2 = 0) (hp13 : (L / 8192) % 16 = 0) :
    N % 16 = 11 ∧ (N / 16) % 2 = 0 ∧ (N / 8192) % 16 = 0 ∧ (N / 134217728) % 2 = 1 := by
  rcases hc with rfl | rfl
  · refine ⟨by clear hL0 hL1 hp4 hp13; omega,
            by clear hL0 hL1 hp0 hp13; omega,
            by clear hL0 hL1 hp0 hp4; omega,
            by clear hp0 hp4 hp13; omega⟩
  · refine ⟨by clear hL0 hL1 hp4 hp13; omega,
            by clear hL0 hL1 hp0 hp13; omega,
            by clear hL0 hL1 hp0 hp4; omega,
            by clear hp0 hp4 hp13; omega⟩

private theorem hc27_helper (lo27 n27 : Int)
    (h0 : 0 ≤ lo27) (h1 : lo27 < 134217728) (hnL : -4 ≤ n27) (hnH : n27 ≤ 3) :
    ∃ c : Int, (c = 134217728 ∨ c = 402653184) ∧
      (lo27 + (2 * n27 + 1) * 134217728) % (2^29 : Int) = lo27 + c := by
  have hn : n27 = -4 ∨ n27 = -3 ∨ n27 = -2 ∨ n27 = -1 ∨ n27 = 0 ∨ n27 = 1 ∨ n27 = 2 ∨ n27 = 3 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨134217728, Or.inl rfl, by omega⟩
  · refine ⟨402653184, Or.inr rfl, by omega⟩
  · refine ⟨134217728, Or.inl rfl, by omega⟩
  · refine ⟨402653184, Or.inr rfl, by omega⟩
  · refine ⟨134217728, Or.inl rfl, by omega⟩
  · refine ⟨402653184, Or.inr rfl, by omega⟩
  · refine ⟨134217728, Or.inl rfl, by omega⟩
  · refine ⟨402653184, Or.inr rfl, by omega⟩

private theorem r_props_dA17 (n7 m4 : Int) (hn7l : -4 ≤ n7) (hn7h : n7 ≤ 3) (hm4l : -4 ≤ m4) (hm4h : m4 ≤ 3) :
    let R := 5019 + (2 * n7 + 1) * 128 - (2 * m4 + 1) * 16
    0 ≤ R ∧ R < 8192 ∧ R % 16 = 11 ∧ (R / 16) % 2 = 0 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Exact 10-constant-bit invariant on `dA[17]` across ALL `(A[20], E[24])`:
    `(-dW[25] + dS0(A[20]) - dS1(E[24])) &&& 0x0801e01f = 0x0800000b`! -/
theorem dA17_const10_invariant (aL aR eL eR : BitVec 32)
    (ha : aL - aR = -(1#32 <<< 29)) (he : eL - eR = -(1#32 <<< 29)) :
    ((-0x1c1aec65#32 + (S0 aL - S0 aR) - (S1 eL - S1 eR)) &&& 0x0801e01f#32 = 0x0800000b#32) := by
  have haR : aR = aL + 0x20000000#32 := bv32_eq_add_2_29_of_sub_neg ha
  have heR : eR = eL + 0x20000000#32 := bv32_eq_add_2_29_of_sub_neg he
  rw [haR, heR]
  obtain ⟨n7, n16, n27, hn7l, hn7h, hn16l, hn16h, hn27l, hn27h, hds0⟩ := dS0_mod29_int_form aL
  obtain ⟨m4, m18, m23, hm4l, hm4h, hm18l, hm18h, hm23l, hm23h, hds1⟩ := dS1_mod29_int_form eL
  let rhs : BitVec 32 := -0x1c1aec65#32 + (S0 aL - S0 (aL + 0x20000000#32)) - (S1 eL - S1 (eL + 0x20000000#32))
  let lo27 : Int := 65344411 + (2 * n7 + 1) * 128 + (2 * n16 + 1) * 65536 -
      (2 * m4 + 1) * 16 - (2 * m18 + 1) * 262144 - (2 * m23 + 1) * 8388608
  have hlo27_bounds : 0 ≤ lo27 ∧ lo27 < 134217728 := by dsimp [lo27]; clear hds0 hds1; omega
  have hrhs_mod : ((rhs.toNat % 2^29 : Nat) : Int) = (lo27 + (2 * n27 + 1) * 134217728) % (2^29 : Int) := by
    have hdw : ((-0x1c1aec65#32).toNat : Int) % (2^29 : Int) = (65344411 : Int) % (2^29 : Int) := by decide
    have hsub : (rhs.toNat : Int) % (2^29 : Int) =
        (((-0x1c1aec65#32).toNat : Int) + ((S0 aL - S0 (aL + 0x20000000#32)).toNat : Int) -
          ((S1 eL - S1 (eL + 0x20000000#32)).toNat : Int)) % (2^29 : Int) := by
      have hs1 := bv32_sub_toNat_mod29 (-0x1c1aec65#32 + (S0 aL - S0 (aL + 0x20000000#32))) (S1 eL - S1 (eL + 0x20000000#32))
      have ha1 := bv32_add_toNat_mod29 (-0x1c1aec65#32) (S0 aL - S0 (aL + 0x20000000#32))
      change ((-0x1c1aec65#32 + (S0 aL - S0 (aL + 0x20000000#32)) - (S1 eL - S1 (eL + 0x20000000#32))).toNat : Int) % (2^29 : Int) = _
      rw [hs1, Int.sub_emod, ha1, ← Int.sub_emod]
    rw [Int.sub_emod, Int.add_emod, hdw, hds0, hds1, ← Int.add_emod, ← Int.sub_emod] at hsub
    have hEq : 65344411 + ((2 * n7 + 1) * 128 + (2 * n16 + 1) * 65536 + (2 * n27 + 1) * 134217728) -
        ((2 * m4 + 1) * 16 + (2 * m18 + 1) * 262144 + (2 * m23 + 1) * 8388608) =
        lo27 + (2 * n27 + 1) * 134217728 := by dsimp [lo27]; clear hds0 hds1 hsub hlo27_bounds; omega
    rw [hEq] at hsub
    exact (Int.natCast_emod rhs.toNat (2^29)).trans hsub
  obtain ⟨c, hc_val, hc_mod⟩ := hc27_helper lo27 n27 hlo27_bounds.1 hlo27_bounds.2 hn27l hn27h
  have hc_eq : ((rhs.toNat % 2^29 : Nat) : Int) = lo27 + c := hrhs_mod.trans hc_mod
  obtain ⟨hR0, hR1, hRm, hRd⟩ := r_props_dA17 n7 m4 hn7l hn7h hm4l hm4h
  have hLeq : lo27 = 131072 * (499 + n16 - 2 * (2 * m18 + 1) - 64 * (2 * m23 + 1)) +
      (5019 + (2 * n7 + 1) * 128 - (2 * m4 + 1) * 16) := by
    dsimp [lo27]; clear hds0 hds1 hrhs_mod hc_mod hc_eq hlo27_bounds hR0 hR1 hRm hRd; omega
  have hlo_props : lo27 % 16 = 11 ∧ (lo27 / 16) % 2 = 0 ∧ (lo27 / 8192) % 16 = 0 :=
    qr_props_dA17 lo27 _ _ hLeq hR0 hR1 hRm hRd
  have hN : ∃ N : Nat, N = rhs.toNat % 2^29 ∧
      N % 16 = 11 ∧ (N / 16) % 2 = 0 ∧ (N / 8192) % 16 = 0 ∧ (N / 134217728) % 2 = 1 :=
    ⟨rhs.toNat % 2^29, rfl, add_c_props_dA17 _ lo27 c hc_eq hlo27_bounds.1 hlo27_bounds.2 hc_val hlo_props.1 hlo_props.2.1 hlo_props.2.2⟩
  obtain ⟨N, hNeq, hN0, hN4, hN13, hN27⟩ := hN
  clear hrhs_mod hds0 hds1 hc_mod hc_eq hLeq hR0 hR1 hRm hRd hlo_props hlo27_bounds hn7l hn7h hn16l hn16h hn27l hn27h hm4l hm4h hm18l hm18h hm23l hm23h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  by_cases hi29 : i < 29
  · have hbit_rhs : rhs.getLsbD i = decide ((N / 2^i) % 2 = 1) := by
      rw [hNeq, bv_getLsbD_eq_decide, nat_div_mod29_bit rhs.toNat i hi29]
    have hmask : (0x0801e01f#32).getLsbD i = true →
        decide ((N / 2^i) % 2 = 1) = (0x0800000b#32).getLsbD i := by
      intro hm
      have hidx : i < 4 ∨ i = 4 ∨ (13 ≤ i ∧ i < 17) ∨ i = 27 := by
        have hfin : ∀ j : Fin 29, (0x0801e01f#32).getLsbD j.val = true →
            j.val < 4 ∨ j.val = 4 ∨ (13 ≤ j.val ∧ j.val < 17) ∨ j.val = 27 := by decide
        exact hfin ⟨i, hi29⟩ hm
      rcases hidx with hlt4 | rfl | ⟨h13a, h13b⟩ | rfl
      · have hd4 : (N / 2^i) % 2 = (11 / 2^i) % 2 := by
          simpa using bit_of_div_mod N 0 4 i 11 (by simpa using hN0) hlt4
        rw [hd4]
        have hfin4 : ∀ j : Fin 4, decide ((11 / 2^j.val) % 2 = 1) = (0x0800000b#32).getLsbD j.val := by decide
        exact hfin4 ⟨i, hlt4⟩
      · have hval : (0x0800000b#32).getLsbD 4 = false := by decide
        rw [hval]; simp [show (2^4 : Nat) = 16 by rfl, hN4]
      · have hd0 : (N / 2^i) % 2 = 0 := by
          have hb := bit_of_div_mod N 13 4 (i - 13) 0 (by simpa using hN13) (by omega)
          simpa [show 13 + (i - 13) = i by omega] using hb
        have hval : (0x0800000b#32).getLsbD i = false := by
          rcases (by omega : i=13∨i=14∨i=15∨i=16) with rfl|rfl|rfl|rfl <;> decide
        rw [hval, hd0]; rfl
      · have hval : (0x0800000b#32).getLsbD 27 = true := by decide
        rw [hval]; simp [show (2^27 : Nat) = 134217728 by rfl, hN27]
    cases hm : (0x0801e01f#32).getLsbD i
    · have hv : (0x0800000b#32).getLsbD i = false := by
        have hfin : ∀ j : Fin 29, (0x0801e01f#32).getLsbD j.val = false → (0x0800000b#32).getLsbD j.val = false := by decide
        exact hfin ⟨i, hi29⟩ hm
      simp [hv]
    · simp only [Bool.and_true]; change rhs.getLsbD i = (0x0800000b#32).getLsbD i; rw [hbit_rhs]; exact hmask hm
  · have hfin : ∀ j : Fin 32, 29 ≤ j.val →
        (0x0801e01f#32).getLsbD j.val = false ∧ (0x0800000b#32).getLsbD j.val = false := by decide
    have hj := hfin ⟨i, hi⟩ (Nat.le_of_not_lt hi29)
    simp [hj.1, hj.2]

/-- Immediate `A[17]=0` refutation (`Z17_19` UNSAT) on `r40_003_k29_f40`:
    ANY collision closing `A[21..28] = E[25..28] = 0` CANNOT have `A_L[17] = A_R[17]`! -/
theorem zA17_impossible_on_k29_f40 {WL WR : Nat → BitVec 32}
    (L : Sha2Trace WL) (R : Sha2Trace WR)
    (hw25L : WL 25 = 0xf9ae2e50#32) (hw25R : WR 25 = 0xdd9341eb#32)
    (hw26 : WL 26 = WR 26) (hw27 : WL 27 = WR 27) (hw28 : WL 28 - WR 28 = (1#32 <<< 29))
    (hA21 : L.A 21 = R.A 21) (hA22 : L.A 22 = R.A 22) (hA23 : L.A 23 = R.A 23) (hA24 : L.A 24 = R.A 24)
    (hE25 : L.E 25 = R.E 25) (hE26 : L.E 26 = R.E 26) (hE27 : L.E 27 = R.E 27) (hE28 : L.E 28 = R.E 28) :
    ((L.E 21 - R.E 21) &&& 0x1807f81f#32 = 0x0001100b#32) ∧
    ((L.A 17 - R.A 17) &&& 0x0801e01f#32 = 0x0800000b#32) ∧
    (L.A 17 ≠ R.A 17) := by
  obtain ⟨hE24, hA20, _, _, _, _, hlowE21, hlowA17⟩ :=
    tail_backward_lowk_invariants L R 29 hw26 hw27 hw28 hA21 hA22 hA23 hA24 hE25 hE26 hE27 hE28
  have hdw25 : WL 25 - WR 25 = 0x1c1aec65#32 := by rw [hw25L, hw25R]; decide
  rw [hdw25] at hlowE21 hlowA17
  have he21_rhs := dE21_const15_invariant (L.E 24) (R.E 24) hE24
  have ha17_rhs := dA17_const10_invariant (L.A 20) (R.A 20) (L.E 24) (R.E 24) hA20 hE24
  have he21 : (L.E 21 - R.E 21) &&& 0x1807f81f#32 = 0x0001100b#32 := by
    rw [mask_lt29_eq_of_agreeLow29 _ _ 0x1807f81f#32 (by decide) hlowE21]; exact he21_rhs
  have ha17 : (L.A 17 - R.A 17) &&& 0x0801e01f#32 = 0x0800000b#32 := by
    rw [mask_lt29_eq_of_agreeLow29 _ _ 0x0801e01f#32 (by decide) hlowA17]; exact ha17_rhs
  refine ⟨he21, ha17, ?_⟩
  intro heq
  rw [heq] at ha17
  have hz : (R.A 17 - R.A 17) &&& 0x0801e01f#32 = 0#32 := by
    rw [BitVec.sub_self]; decide
  rw [hz] at ha17
  exact absurd ha17 (by decide)

/-- Constructive minimum-NAF witnesses: `NAF(dA[17]) = 5` (`0xff80100b`) and `NAF(dE[21]) = 8` (`0xe081140b`). -/
theorem min_naf_witnesses :
    let e21_wL : BitVec 32 := 0x6761a376#32
    let e21_d  : BitVec 32 := -0x1c1aec65#32 - (S1 e21_wL - S1 (e21_wL + 0x20000000#32))
    let a17_aL : BitVec 32 := 0xf84a27b3#32
    let a17_eL : BitVec 32 := 0x7e62aa44#32
    let a17_d  : BitVec 32 := -0x1c1aec65#32 + (S0 a17_aL - S0 (a17_aL + 0x20000000#32)) -
        (S1 a17_eL - S1 (a17_eL + 0x20000000#32))
    (e21_d &&& 0x1fffffff#32 = 0x0081140b#32) ∧
    (a17_d &&& 0x1fffffff#32 = 0x1f80100b#32) ∧
    (popcount32 (0x0081140b#32) = 7) := by
  decide

/-! ### `Z1819` (`dA[18]=dA[19]=0`) Exact Stage-2 Laws & `Ch_23/Ch_24` Bitwise Locks -/

/-- `g20 = W[20]` cancels identically in Round 20 `dA[20]`. -/
theorem g20_cancels_r20 (a16L e16L e19L e18L e17L a19L a18L a17L : BitVec 32)
    (a16R e16R e19R e18R e17R a19R a18R a17R w20 : BitVec 32) :
    let a20 (w : BitVec 32) (_a4 e4 e1 e2 e3 a1 a2 a3 : BitVec 32) :=
      e4 + S1 e1 + ch32 e1 e2 e3 + K40 20 + w + S0 a1 + maj32 a1 a2 a3
    a20 w20 a16L e16L e19L e18L e17L a19L a18L a17L -
      a20 w20 a16R e16R e19R e18R e17R a19R a18R a17R =
    a20 0#32 a16L e16L e19L e18L e17L a19L a18L a17L -
      a20 0#32 a16R e16R e19R e18R e17R a19R a18R a17R := by
  dsimp
  have hw := bv32_add_neg_self w20
  simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add]
  have hre :
      e16L + S1 e19L + ch32 e19L e18L e17L + K40 20 + w20 + S0 a19L + maj32 a19L a18L a17L +
        (-e16R + -S1 e19R + -ch32 e19R e18R e17R + -K40 20 + -w20 + -S0 a19R + -maj32 a19R a18R a17R) =
      (e16L + S1 e19L + ch32 e19L e18L e17L + K40 20 + S0 a19L + maj32 a19L a18L a17L +
        (-e16R + -S1 e19R + -ch32 e19R e18R e17R + -K40 20 + -S0 a19R + -maj32 a19R a18R a17R)) + (w20 + -w20) := by
    ac_rfl
  rw [hre, hw, BitVec.add_zero]

/-- Exact `Z1819` (`dA[18]=dA[19]=0`) Round 22 & Round 23 `Maj` expressions for `dE[22]`, `dE[23]`. -/
theorem z1819_r22_r23_maj_formulas {WL WR : Nat → BitVec 32}
    (L : Sha2Trace WL) (R : Sha2Trace WR)
    (hA18 : L.A 18 = R.A 18) (hA19 : L.A 19 = R.A 19)
    (hA21 : L.A 21 = R.A 21) (hA22 : L.A 22 = R.A 22) (hA23 : L.A 23 = R.A 23) :
    (L.E 22 - R.E 22 = maj32 (R.A 21) (R.A 20) (R.A 19) - maj32 (L.A 21) (L.A 20) (L.A 19)) ∧
    (L.E 23 - R.E 23 = maj32 (R.A 22) (R.A 21) (R.A 20) - maj32 (L.A 22) (L.A 21) (L.A 20)) := by
  have hae22L := trace_ae_elim L 22 (by omega); have hae22R := trace_ae_elim R 22 (by omega)
  have hae23L := trace_ae_elim L 23 (by omega); have hae23R := trace_ae_elim R 23 (by omega)
  simp only [Nat.reduceSub] at hae22L hae22R hae23L hae23R
  constructor
  · have hd := bv_ae_diff (L.A 18) (S0 (L.A 21)) (maj32 (L.A 21) (L.A 20) (L.A 19))
                          (R.A 18) (S0 (R.A 21)) (maj32 (R.A 21) (R.A 20) (R.A 19))
    rw [← hae22L, ← hae22R, hA18, hA21, hA22, bv32_diff_cancel_mid] at hd
    simp only [BitVec.sub_self, BitVec.zero_sub] at hd
    rw [hd, hA21]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  · have hd := bv_ae_diff (L.A 19) (S0 (L.A 22)) (maj32 (L.A 22) (L.A 21) (L.A 20))
                          (R.A 19) (S0 (R.A 22)) (maj32 (R.A 22) (R.A 21) (R.A 20))
    rw [← hae23L, ← hae23R, hA19, hA21, hA22, hA23, bv32_diff_cancel_mid] at hd
    simp only [BitVec.sub_self, BitVec.zero_sub] at hd
    rw [hd, hA21, hA22]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- Exact 32-bit `Ch_23` & `Ch_24` bitwise lock theorems (`K_31-CH18-V5` analogue in `Z1819`):
    Under zero-`E[19,20,22,23]`, `E[22]` is forced `0` and `E[23]` is forced `1`
    at EVERY active bit of `E_L[21] ^^^ E_R[21]`, collapsing `Ch_25` at those bits to `E[24]`. -/
theorem ch24_bitwise_lock (e23 e22 e21L e21R : BitVec 32) :
    (ch32 e23 e22 e21L = ch32 e23 e22 e21R) ↔ (~~~e23 &&& (e21L ^^^ e21R) = 0#32) := by
  constructor
  · intro heq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun x => x.getLsbD i) heq
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hbit ⊢
    cases he3 : e23.getLsbD i <;> cases he2 : e22.getLsbD i <;> cases h1 : e21L.getLsbD i <;> cases h2 : e21R.getLsbD i <;> simp_all
  · intro heq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun x => x.getLsbD i) heq
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hbit ⊢
    cases he3 : e23.getLsbD i <;> cases he2 : e22.getLsbD i <;> cases h1 : e21L.getLsbD i <;> cases h2 : e21R.getLsbD i <;> simp_all

theorem ch23_bitwise_lock (e22 e21L e21R e20 : BitVec 32) :
    (ch32 e22 e21L e20 = ch32 e22 e21R e20) ↔ (e22 &&& (e21L ^^^ e21R) = 0#32) := by
  constructor
  · intro heq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun x => x.getLsbD i) heq
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hbit ⊢
    cases he2 : e22.getLsbD i <;> cases h1 : e21L.getLsbD i <;> cases h2 : e21R.getLsbD i <;> cases h0 : e20.getLsbD i <;> simp_all
  · intro heq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun x => x.getLsbD i) heq
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hbit ⊢
    cases he2 : e22.getLsbD i <;> cases h1 : e21L.getLsbD i <;> cases h2 : e21R.getLsbD i <;> cases h0 : e20.getLsbD i <;> simp_all

theorem ch25_bit_collapse_on_lock (e24 e23 e22 e21L e21R : BitVec 32)
    (h23 : e22 &&& (e21L ^^^ e21R) = 0#32)
    (h24 : ~~~e23 &&& (e21L ^^^ e21R) = 0#32) :
    (ch32 e24 e23 e22 &&& (e21L ^^^ e21R)) = (e24 &&& (e21L ^^^ e21R)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have b23 := congrArg (fun x => x.getLsbD i) h23
  have b24 := congrArg (fun x => x.getLsbD i) h24
  simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at b23 b24 ⊢
  cases he4 : e24.getLsbD i <;> cases he3 : e23.getLsbD i <;> cases he2 : e22.getLsbD i <;>
  cases hx : (e21L.getLsbD i ^^ e21R.getLsbD i) <;> simp_all

/-! ### Concrete Verified 11-Round (`18..28`) `Z1819` Witness (`openE_u28`) + `Ch` Bit-Lock Witness -/

def witA_L : Nat → BitVec 32
  | 14 => 0xfbfef13a#32 | 15 => 0x008f12fb#32 | 16 => 0xa7396b01#32 | 17 => 0xb9ff8d1b#32
  | 18 => 0x1d366999#32 | 19 => 0x35b19287#32 | 20 => 0x20cc0114#32 | 21 => 0xcceb751a#32
  | 22 => 0xc8071a2d#32 | 23 => 0x2dc3b4c3#32 | 24 => 0x899ea995#32
  |  _ => 0#32

def witA_R : Nat → BitVec 32
  | 14 => 0x70677f87#32 | 15 => 0xae304fc7#32 | 16 => 0xbb177213#32 | 17 => 0x10ad79f0#32
  | 18 => 0x1d366999#32 | 19 => 0x35b19287#32 | 20 => 0x40cc0114#32 | 21 => 0xcceb751a#32
  | 22 => 0xc8071a2d#32 | 23 => 0x2dc3b4c3#32 | 24 => 0x899ea995#32
  |  _ => 0#32

def witE_L : Nat → BitVec 32
  | 14 => 0x8f4dcb6f#32 | 15 => 0x1c5ed8ce#32 | 16 => 0xd12967ed#32 | 17 => 0x9290aa8b#32
  | 18 => 0xfee00d5b#32 | 19 => 0xa6de24c8#32 | 20 => 0xeb2e0c7f#32 | 21 => 0x20a0a9fa#32
  | 22 => 0x0a1ba182#32 | 23 => 0xdb9f049b#32 | 24 => 0x79ece704#32
  |  _ => 0#32

def witE_R : Nat → BitVec 32
  | 14 => 0xfa638cf0#32 | 15 => 0x2a7d68f8#32 | 16 => 0x3977cd79#32 | 17 => 0x6f3c2af7#32
  | 18 => 0x551c51f8#32 | 19 => 0xf887511c#32 | 20 => 0x470e239b#32 | 21 => 0x9f4f964f#32
  | 22 => 0xea1ba182#32 | 23 => 0xdb9f049b#32 | 24 => 0x99ece704#32
  |  _ => 0#32

def witW_L : Nat → BitVec 32
  | 18 => 0x9015eaa9#32 | 19 => 0x1dd73ab9#32 | 20 => 0xb983b7d3#32 | 21 => 0xeb76065d#32
  | 22 => 0x63440896#32 | 23 => 0x7137297c#32 | 24 => 0x77e19c1e#32 | 25 => 0xf9ae2e50#32
  | 26 => 0x2d7e8b07#32 | 27 => 0xc7a78998#32 | 28 => 0x71b923f1#32
  |  _ => 0#32

def witW_R : Nat → BitVec 32
  | 18 => 0x93d5f2a9#32 | 19 => 0x3dd73ab9#32 | 20 => 0xb983b7d3#32 | 21 => 0xeb76065d#32
  | 22 => 0x63440896#32 | 23 => 0x7137297c#32 | 24 => 0x77e19c1e#32 | 25 => 0xdd9341eb#32
  | 26 => 0x2d7e8b07#32 | 27 => 0xc7a78998#32 | 28 => 0x51b923f1#32
  |  _ => 0#32

structure ShaState8 where
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  e1 : BitVec 32
  e2 : BitVec 32
  e3 : BitVec 32
  e4 : BitVec 32
  deriving DecidableEq

def stepShaState (st : ShaState8) (K W : BitVec 32) : ShaState8 :=
  let t1 := st.e4 + S1 st.e1 + ch32 st.e1 st.e2 st.e3 + K + W
  let t2 := S0 st.a1 + maj32 st.a1 st.a2 st.a3
  ⟨t1 + t2, st.a1, st.a2, st.a3, st.a4 + t1, st.e1, st.e2, st.e3⟩

def runSteps (A E W : Nat → BitVec 32) (s_lo n : Nat) : ShaState8 :=
  let init : ShaState8 := ⟨A (s_lo - 1), A (s_lo - 2), A (s_lo - 3), A (s_lo - 4),
                           E (s_lo - 1), E (s_lo - 2), E (s_lo - 3), E (s_lo - 4)⟩
  (List.range n).foldl (fun st j => stepShaState st (K40 (s_lo + j)) (W (s_lo + j))) init

/-- Concrete machine-checked 11-round (`18..28`) FIPS-180-4 SHA-256 `S_29 = 0` collision witness
    on `r40_003_k29_f40` with `Z1819`, unlocked `W[28] = 0x71b923f1 ≠ 0xee4ae552`,
    and open nonzero `dE[22] = +2^29`. -/
theorem witness_openE_u28_verified :
    runSteps witA_L witE_L witW_L 18 11 = runSteps witA_R witE_R witW_R 18 11 ∧
    witA_L 18 = witA_R 18 ∧ witA_L 19 = witA_R 19 ∧
    witE_L 22 - witE_R 22 = 0x20000000#32 ∧
    witW_L 28 ≠ 0xee4ae552#32 ∧
    isW28Fiber (witW_L 28) := by
  let stL17 : ShaState8 := ⟨0xb9ff8d1b#32, 0xa7396b01#32, 0x008f12fb#32, 0xfbfef13a#32, 0x9290aa8b#32, 0xd12967ed#32, 0x1c5ed8ce#32, 0x8f4dcb6f#32⟩
  let stR17 : ShaState8 := ⟨0x10ad79f0#32, 0xbb177213#32, 0xae304fc7#32, 0x70677f87#32, 0x6f3c2af7#32, 0x3977cd79#32, 0x2a7d68f8#32, 0xfa638cf0#32⟩
  let stL18 : ShaState8 := ⟨0x1d366999#32, 0xb9ff8d1b#32, 0xa7396b01#32, 0x008f12fb#32, 0xfee00d5b#32, 0x9290aa8b#32, 0xd12967ed#32, 0x1c5ed8ce#32⟩
  let stR18 : ShaState8 := ⟨0x1d366999#32, 0x10ad79f0#32, 0xbb177213#32, 0xae304fc7#32, 0x551c51f8#32, 0x6f3c2af7#32, 0x3977cd79#32, 0x2a7d68f8#32⟩
  let stL19 : ShaState8 := ⟨0x35b19287#32, 0x1d366999#32, 0xb9ff8d1b#32, 0xa7396b01#32, 0xa6de24c8#32, 0xfee00d5b#32, 0x9290aa8b#32, 0xd12967ed#32⟩
  let stR19 : ShaState8 := ⟨0x35b19287#32, 0x1d366999#32, 0x10ad79f0#32, 0xbb177213#32, 0xf887511c#32, 0x551c51f8#32, 0x6f3c2af7#32, 0x3977cd79#32⟩
  let stL20 : ShaState8 := ⟨0x20cc0114#32, 0x35b19287#32, 0x1d366999#32, 0xb9ff8d1b#32, 0xeb2e0c7f#32, 0xa6de24c8#32, 0xfee00d5b#32, 0x9290aa8b#32⟩
  let stR20 : ShaState8 := ⟨0x40cc0114#32, 0x35b19287#32, 0x1d366999#32, 0x10ad79f0#32, 0x470e239b#32, 0xf887511c#32, 0x551c51f8#32, 0x6f3c2af7#32⟩
  let stL21 : ShaState8 := ⟨0xcceb751a#32, 0x20cc0114#32, 0x35b19287#32, 0x1d366999#32, 0x20a0a9fa#32, 0xeb2e0c7f#32, 0xa6de24c8#32, 0xfee00d5b#32⟩
  let stR21 : ShaState8 := ⟨0xcceb751a#32, 0x40cc0114#32, 0x35b19287#32, 0x1d366999#32, 0x9f4f964f#32, 0x470e239b#32, 0xf887511c#32, 0x551c51f8#32⟩
  let stL22 : ShaState8 := ⟨0xc8071a2d#32, 0xcceb751a#32, 0x20cc0114#32, 0x35b19287#32, 0x0a1ba182#32, 0x20a0a9fa#32, 0xeb2e0c7f#32, 0xa6de24c8#32⟩
  let stR22 : ShaState8 := ⟨0xc8071a2d#32, 0xcceb751a#32, 0x40cc0114#32, 0x35b19287#32, 0xea1ba182#32, 0x9f4f964f#32, 0x470e239b#32, 0xf887511c#32⟩
  let stL23 : ShaState8 := ⟨0x2dc3b4c3#32, 0xc8071a2d#32, 0xcceb751a#32, 0x20cc0114#32, 0xdb9f049b#32, 0x0a1ba182#32, 0x20a0a9fa#32, 0xeb2e0c7f#32⟩
  let stR23 : ShaState8 := ⟨0x2dc3b4c3#32, 0xc8071a2d#32, 0xcceb751a#32, 0x40cc0114#32, 0xdb9f049b#32, 0xea1ba182#32, 0x9f4f964f#32, 0x470e239b#32⟩
  let stL24 : ShaState8 := ⟨0x899ea995#32, 0x2dc3b4c3#32, 0xc8071a2d#32, 0xcceb751a#32, 0x79ece704#32, 0xdb9f049b#32, 0x0a1ba182#32, 0x20a0a9fa#32⟩
  let stR24 : ShaState8 := ⟨0x899ea995#32, 0x2dc3b4c3#32, 0xc8071a2d#32, 0xcceb751a#32, 0x99ece704#32, 0xdb9f049b#32, 0xea1ba182#32, 0x9f4f964f#32⟩
  let stL25 : ShaState8 := ⟨0x033018b0#32, 0x899ea995#32, 0x2dc3b4c3#32, 0xc8071a2d#32, 0xf226248f#32, 0x79ece704#32, 0xdb9f049b#32, 0x0a1ba182#32⟩
  let stR25 : ShaState8 := ⟨0x033018b0#32, 0x899ea995#32, 0x2dc3b4c3#32, 0xc8071a2d#32, 0xf226248f#32, 0x99ece704#32, 0xdb9f049b#32, 0xea1ba182#32⟩
  let stL26 : ShaState8 := ⟨0x2d40ac45#32, 0x033018b0#32, 0x899ea995#32, 0x2dc3b4c3#32, 0xe6862e41#32, 0xf226248f#32, 0x79ece704#32, 0xdb9f049b#32⟩
  let stR26 : ShaState8 := ⟨0x2d40ac45#32, 0x033018b0#32, 0x899ea995#32, 0x2dc3b4c3#32, 0xe6862e41#32, 0xf226248f#32, 0x99ece704#32, 0xdb9f049b#32⟩
  let stL27 : ShaState8 := ⟨0x1f99d9c4#32, 0x2d40ac45#32, 0x033018b0#32, 0x899ea995#32, 0x18849051#32, 0xe6862e41#32, 0xf226248f#32, 0x79ece704#32⟩
  let stR27 : ShaState8 := ⟨0x1f99d9c4#32, 0x2d40ac45#32, 0x033018b0#32, 0x899ea995#32, 0x18849051#32, 0xe6862e41#32, 0xf226248f#32, 0x99ece704#32⟩
  let st28  : ShaState8 := ⟨0x5ee7999b#32, 0x1f99d9c4#32, 0x2d40ac45#32, 0x033018b0#32, 0x2ad40fab#32, 0x18849051#32, 0xe6862e41#32, 0xf226248f#32⟩
  have hL18 : stepShaState stL17 (K40 18) (witW_L 18) = stL18 := by decide
  have hL19 : stepShaState stL18 (K40 19) (witW_L 19) = stL19 := by decide
  have hL20 : stepShaState stL19 (K40 20) (witW_L 20) = stL20 := by decide
  have hL21 : stepShaState stL20 (K40 21) (witW_L 21) = stL21 := by decide
  have hL22 : stepShaState stL21 (K40 22) (witW_L 22) = stL22 := by decide
  have hL23 : stepShaState stL22 (K40 23) (witW_L 23) = stL23 := by decide
  have hL24 : stepShaState stL23 (K40 24) (witW_L 24) = stL24 := by decide
  have hL25 : stepShaState stL24 (K40 25) (witW_L 25) = stL25 := by decide
  have hL26 : stepShaState stL25 (K40 26) (witW_L 26) = stL26 := by decide
  have hL27 : stepShaState stL26 (K40 27) (witW_L 27) = stL27 := by decide
  have hL28 : stepShaState stL27 (K40 28) (witW_L 28) = st28  := by decide
  have hR18 : stepShaState stR17 (K40 18) (witW_R 18) = stR18 := by decide
  have hR19 : stepShaState stR18 (K40 19) (witW_R 19) = stR19 := by decide
  have hR20 : stepShaState stR19 (K40 20) (witW_R 20) = stR20 := by decide
  have hR21 : stepShaState stR20 (K40 21) (witW_R 21) = stR21 := by decide
  have hR22 : stepShaState stR21 (K40 22) (witW_R 22) = stR22 := by decide
  have hR23 : stepShaState stR22 (K40 23) (witW_R 23) = stR23 := by decide
  have hR24 : stepShaState stR23 (K40 24) (witW_R 24) = stR24 := by decide
  have hR25 : stepShaState stR24 (K40 25) (witW_R 25) = stR25 := by decide
  have hR26 : stepShaState stR25 (K40 26) (witW_R 26) = stR26 := by decide
  have hR27 : stepShaState stR26 (K40 27) (witW_R 27) = stR27 := by decide
  have hR28 : stepShaState stR27 (K40 28) (witW_R 28) = st28  := by decide
  have hrng : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
  have hrunL : runSteps witA_L witE_L witW_L 18 11 = st28 := by
    unfold runSteps
    rw [hrng]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
    have hinitL : (⟨witA_L 17, witA_L 16, witA_L 15, witA_L 14, witE_L 17, witE_L 16, witE_L 15, witE_L 14⟩ : ShaState8) = stL17 := rfl
    rw [hinitL, hL18, hL19, hL20, hL21, hL22, hL23, hL24, hL25, hL26, hL27, hL28]
  have hrunR : runSteps witA_R witE_R witW_R 18 11 = st28 := by
    unfold runSteps
    rw [hrng]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
    have hinitR : (⟨witA_R 17, witA_R 16, witA_R 15, witA_R 14, witE_R 17, witE_R 16, witE_R 15, witE_R 14⟩ : ShaState8) = stR17 := rfl
    rw [hinitR, hR18, hR19, hR20, hR21, hR22, hR23, hR24, hR25, hR26, hR27, hR28]
  refine ⟨hrunL.trans hrunR.symm, by decide, by decide, by decide, by decide, by unfold isW28Fiber; decide⟩

/-- Lifted 40-round schedule consistency of `witness_openE_u28_verified` (applying `unlocked_w28_gauge_lift_40r`). -/
theorem witness_openE_u28_sched_40r :
    let mL := k29Middle24 k29_wL_base (witW_L 20) (witW_L 22) (witW_L 24) (witW_L 28)
    let mR := k29Middle24 k29_wR_base (witW_L 20) (witW_L 22) (witW_L 24) (witW_L 28)
    schedFullAux mL 21 = witW_L 21 ∧
    schedFullAux mL 26 = witW_L 26 ∧
    schedFullAux mL 27 = witW_L 27 ∧
    (∀ t, t < 9 → schedFullAux mL t = schedFullAux mR t) ∧
    (∀ t, 29 ≤ t → t < 40 → schedFullAux mL t = schedFullAux mR t) := by
  have hfib : isW28Fiber (witW_L 28) := by unfold isW28Fiber; decide
  obtain ⟨hlt9, ⟨h25L, _⟩, _, _, hgt29⟩ :=
    unlocked_w28_gauge_lift_40r (witW_L 20) (witW_L 22) (witW_L 24) (witW_L 28) hfib
  have h27 : schedFullAux (k29Middle24 k29_wL_base (witW_L 20) (witW_L 22) (witW_L 24) (witW_L 28)) 27 = witW_L 27 := by
    change schedF27 (k29Middle24 k29_wL_base (witW_L 20) (witW_L 22) (witW_L 24) (witW_L 28)) = witW_L 27
    unfold schedF27
    rw [show schedF25 (k29Middle24 k29_wL_base (witW_L 20) (witW_L 22) (witW_L 24) (witW_L 28)) = 0xf9ae2e50#32 from h25L]
    decide
  refine ⟨by decide, by decide, h27, hlt9, hgt29⟩

/-- Concrete `zE18_20_lock22_23` witness verifying the exact 23-bit `Ch_23/Ch_24` bit-lock! -/
theorem witness_zE18_20_lock22_23_bitlock :
    let e21L : BitVec 32 := 0xc080fa8d#32
    let e21R : BitVec 32 := 0xbfffe6e2#32
    let e22  : BitVec 32 := 0x0000e190#32
    let e23  : BitVec 32 := 0xff7f1cef#32
    popcount32 (e21L ^^^ e21R) = 23 ∧
    (e22 &&& (e21L ^^^ e21R) = 0#32) ∧
    (~~~e23 &&& (e21L ^^^ e21R) = 0#32) := by
  decide

/-! ## Section 5: Standard Axiom Footprint Verification -/

#print axioms frobenius_r17_r19_cancel
#print axioms s1_s1_exact_commutator
#print axioms comm_s1_s0_unit_iff
#print axioms s1_s1_threshold_ge29
#print axioms s0_s1_s1_hw_drop_k29_31
#print axioms hz3_commutator_iff
#print axioms hz3_k31_msb_collapse
#print axioms s1_s1Inv
#print axioms s1Inv_s1
#print axioms w21_g24_bijection
#print axioms w28_fiber_exact_iff
#print axioms unlocked_w28_gauge_lift_40r
#print axioms tail_backward_lowk_invariants
#print axioms dE21_const15_invariant
#print axioms dA17_const10_invariant
#print axioms zA17_impossible_on_k29_f40
#print axioms min_naf_witnesses
#print axioms g20_cancels_r20
#print axioms z1819_r22_r23_maj_formulas
#print axioms ch24_bitwise_lock
#print axioms ch23_bitwise_lock
#print axioms ch25_bit_collapse_on_lock
#print axioms witness_openE_u28_verified
#print axioms witness_openE_u28_sched_40r
#print axioms witness_zE18_20_lock22_23_bitlock

end Wild4R40K29Z1819

-- Complete direct axiom audit for all helper lemmas/theorems:
#print axioms Wild4R40K29Z1819.bv32_add_neg_self
#print axioms Wild4R40K29Z1819.bv32_neg_add_self
#print axioms Wild4R40K29Z1819.bv32_pair_diff
#print axioms Wild4R40K29Z1819.bv32_sub_diff
#print axioms Wild4R40K29Z1819.bv32_add_cancel_right
#print axioms Wild4R40K29Z1819.bv32_sub_eq_iff_add
#print axioms Wild4R40K29Z1819.bv32_neg_eq_sub_neg
#print axioms Wild4R40K29Z1819.bv32_sub_swap
#print axioms Wild4R40K29Z1819.bv32_diff_cancel_mid
#print axioms Wild4R40K29Z1819.bv32_zero_eq_add_sub
#print axioms Wild4R40K29Z1819.bv32_zero_eq_add_three
#print axioms Wild4R40K29Z1819.bv_getLsbD_ge
#print axioms Wild4R40K29Z1819.bv_getLsbD_eq_decide
#print axioms Wild4R40K29Z1819.nat_div_mod29_bit
#print axioms Wild4R40K29Z1819.bv32_sub_toNat_mod29
#print axioms Wild4R40K29Z1819.bv32_add_toNat_mod29
#print axioms Wild4R40K29Z1819.bv_ew_diff
#print axioms Wild4R40K29Z1819.bv_ae_diff
#print axioms Wild4R40K29Z1819.trace_ae_elim
#print axioms Wild4R40K29Z1819.basisPrefixXor_getLsbD
#print axioms Wild4R40K29Z1819.basisPrefixXor_32
#print axioms Wild4R40K29Z1819.xorLinear_apply_basisPrefix
#print axioms Wild4R40K29Z1819.xorLinear_eq_of_basis
#print axioms Wild4R40K29Z1819.xl_id
#print axioms Wild4R40K29Z1819.xl_rotr
#print axioms Wild4R40K29Z1819.xl_ushiftRight
#print axioms Wild4R40K29Z1819.xl_xor
#print axioms Wild4R40K29Z1819.xl_comp
#print axioms Wild4R40K29Z1819.xl_s0
#print axioms Wild4R40K29Z1819.xl_s1
#print axioms Wild4R40K29Z1819.xl_S0
#print axioms Wild4R40K29Z1819.xl_S1
#print axioms Wild4R40K29Z1819.comm_r17_s10_unit_iff
#print axioms Wild4R40K29Z1819.comm_r19_s10_unit_iff
#print axioms Wild4R40K29Z1819.s1_s1_unit_shift_iff
#print axioms Wild4R40K29Z1819.xl_s1InvAux
#print axioms Wild4R40K29Z1819.xl_s1Inv
#print axioms Wild4R40K29Z1819.xor_eq_add_of_and_zero
#print axioms Wild4R40K29Z1819.agreeLow_add
#print axioms Wild4R40K29Z1819.agreeLow_sub_zero_iff_eq
#print axioms Wild4R40K29Z1819.agreeLow_sub
#print axioms Wild4R40K29Z1819.agreeLow_neg
#print axioms Wild4R40K29Z1819.agreeLow_neg_pow2
#print axioms Wild4R40K29Z1819.top3_diff_sub_2_29
#print axioms Wild4R40K29Z1819.top3_diff_add_2_29
#print axioms Wild4R40K29Z1819.packW28_eq_and
#print axioms Wild4R40K29Z1819.mask_sub_xor_elim
#print axioms Wild4R40K29Z1819.bits5Fin_props
#print axioms Wild4R40K29Z1819.bits3Fin_props
#print axioms Wild4R40K29Z1819.packW28_eq_packFin
#print axioms Wild4R40K29Z1819.schedFullAux_step
#print axioms Wild4R40K29Z1819.schedFullAux_lt25
#print axioms Wild4R40K29Z1819.agreeLow_ch
#print axioms Wild4R40K29Z1819.agreeLow_maj
#print axioms Wild4R40K29Z1819.blk3_diff_odd_bound
#print axioms Wild4R40K29Z1819.bitvec_block3_shift_toNat
#print axioms Wild4R40K29Z1819.three_block_diff_int
#print axioms Wild4R40K29Z1819.dS1_mod29_int_form
#print axioms Wild4R40K29Z1819.dS0_mod29_int_form
#print axioms Wild4R40K29Z1819.mask_lt29_eq_of_agreeLow29
#print axioms Wild4R40K29Z1819.bv32_eq_add_2_29_of_sub_neg
