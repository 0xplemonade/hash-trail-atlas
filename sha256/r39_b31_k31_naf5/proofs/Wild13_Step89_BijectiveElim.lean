/-
Wild13_Step89_BijectiveElim.lean
Pure-kernel Lean 4.35 formalization of the Step-8 + Step-9 Bijective Elimination Theorem,
Step-12 MSB Cancellation, Concrete S89ELIM W8/W9 Schedule Exactness, Step-10 W10/E6
Constructive Anti-Borrow Elimination, and Step-11 `zA10_11` `dE[11]` / `dMaj11` Support Laws
on `b = 31` (`K_31-CF3` / `LAMB_0108` / `S89ELIM`):

Theorems formalized (100% universal over all `BitVec 32` words):
  1. `b31_step8_9_bijective_elimination` (plus `b31_step8_9_bijective_elimination_8bit_parity`):
     For ANY common `(A6, A7, E6, E7)`, `A8R = A8L ^^^ 0x80000000`, `E8R = E8L ^^^ 0x80000000`,
     `(A9L, A9R, E9L, E9R)` satisfying the exact 8-bit Step-9 parity/difference laws, and
     ANY `(W8, W9)` with `W8R = W8 ^^^ 0x80000000`, `W9R = W9 + 0xef002000`:
     there exist UNIQUE common `(A5, E5, A4, E4)` satisfying BOTH lanes of SHA-256
     Steps 8 and 9 identically!
  2. `b31_step12_a8_e8_cancel`:
     `0x80000000#32 + 0x80000000#32 = 0#32`, so in Step 12 `A8R + E8R = A8L + E8L` and
     `dE[12]` is completely independent of `(A[8], E[8])`.
  3. `b31_s89elim_w8_w9_schedule_exact`:
     Concrete `w8_fix = 0x4bc9afd3#32` and `w9_fix = 0x71359d55#32` satisfy
     `s0(w8_fix ^^^ 2^31) - s0(w8_fix) = -0xef002000` (exact `t=23` cancellation) and
     `s0(w9_fix + 0xef002000) - s0(w9_fix) = 0x06020000` (exact `t=24` `dW24`),
     plus all GF(2) `EQS_K31_CF3[8..9]` equations.
  4. `b31_step10_w10_e6_elimination`:
     For ANY `S_base : BitVec 32` and ANY target MSB `want : Bool`, the constructive
     bit-30 anti-borrow witness `W10` satisfies all 3 `EQS_K31_CF3[10]` parities
     (`[16,20,31]=1`, `[10,27,31]=0`, `[3,14,31]=0`), exact `s0(W10 ^^^ 2^31) - s0(W10) = -0xef002000`,
     AND `((S_base - W10).getLsbD 31) = want`!
  5. `b31_step11_zA10_11_dE11_support`:
     Whenever `dA[10] = 0` and `dA[11] = 0`:
       - `E11R - E11L = -(maj(A10, A9R, A8R) - maj(A10, A9L, A8L))`,
       - Universally for ALL `b = 31` executions, `(E11R - E11L) &&& 0x3f = 0` and
         `(E11R ^^^ E11L) &&& 0x3f = 0` (low 6 bits identically 0!),
       - On `Wild11 S12` (`xA9 = 0x110c2240`), `dMaj11 := maj(A10,A9R,A8R) ^^^ maj(A10,A9L,A8L)`
         can ONLY have nonzero bits inside `{31, 28, 24, 19, 18, 13, 9, 6}` (24 shared bits!).

Verification policy:
  - Pure Lean 4.35 kernel proofs ONLY (NO sorry, NO bv_decide, NO native_decide,
    NO custom axioms, NO maxRecDepth overrides).
  - Checked via `#print axioms` on every public theorem.
-/

namespace Wild13Step89BijectiveElim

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

def s0_32 (x : W32) : W32 :=
  ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)

def ch32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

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
-- Core Pure-Kernel BitVec 32 Arithmetic & Bitwise Helpers
-- ============================================================================

private theorem w32_add_comm (a b : W32) : a + b = b + a := BitVec.add_comm a b
private theorem w32_add_assoc (a b c : W32) : a + b + c = a + (b + c) := BitVec.add_assoc a b c
private theorem w32_sub_eq (a b : W32) : a - b = a + (-b) := BitVec.sub_eq_add_neg a b

private theorem w32_add_neg_self (b : W32) : b + (-b) = 0#32 := by
  rw [← w32_sub_eq, BitVec.sub_self]

private theorem w32_sub_add_cancel (a b : W32) : (a - b) + b = a := by
  rw [w32_sub_eq, w32_add_assoc, w32_add_comm (-b) b, w32_add_neg_self, BitVec.add_zero]

private theorem w32_add_sub_cancel_left (a b : W32) : (a + b) - a = b := by
  rw [w32_sub_eq, w32_add_comm a b, w32_add_assoc, w32_add_neg_self, BitVec.add_zero]

private theorem w32_add_sub_cancel_right (a b : W32) : (a + b) - b = a := by
  rw [w32_sub_eq, w32_add_assoc, w32_add_neg_self, BitVec.add_zero]

private theorem w32_sub_add_sub (a b c d : W32) : (a + c) - (b + d) = (a - b) + (c - d) := by
  rw [w32_sub_eq, BitVec.neg_add, w32_sub_eq (-b) d, w32_sub_eq a b, w32_sub_eq c d]
  rw [w32_add_assoc, ← w32_add_assoc c (-b) (-d), w32_add_comm c (-b),
      w32_add_assoc (-b) c (-d), ← w32_add_assoc a (-b)]

private theorem w32_add_sub_add_left (c a b : W32) : (c + a) - (c + b) = a - b := by
  rw [w32_sub_add_sub, BitVec.sub_self, BitVec.zero_add]

private theorem w32_add_sub_add_right (a b c : W32) : (a + c) - (b + c) = a - b := by
  rw [w32_sub_add_sub, BitVec.sub_self, BitVec.add_zero]

private theorem w32_eq_of_sub_eq {a b c : W32} (h : a - c = b - c) : a = b := by
  have h1 := congrArg (· + c) h
  simpa only [w32_sub_add_cancel] using h1

private theorem pow2_8  : (2 ^ 8  : Nat) = 256        := rfl
private theorem pow2_16 : (2 ^ 16 : Nat) = 65536      := by rw [show 16 = 8 + 8 from rfl, Nat.pow_add, pow2_8]
private theorem pow2_30 : (2 ^ 30 : Nat) = 1073741824 := by
  have h14 : (2 ^ 14 : Nat) = 16384 := by rw [show 14 = 8 + 6 from rfl, Nat.pow_add, pow2_8]
  rw [show 30 = 16 + 14 from rfl, Nat.pow_add, pow2_16, h14]
private theorem pow2_31 : (2 ^ 31 : Nat) = 2147483648 := by rw [Nat.pow_succ, pow2_30]
private theorem pow2_32 : (2 ^ 32 : Nat) = 4294967296 := by rw [Nat.pow_succ, pow2_31]

private theorem nat_testBit_eq_one_mod2 (n i : Nat) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases h : (n / 2 ^ i) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem w32_getLsbD_iff_div_mod (x : W32) (i : Nat) :
    x.getLsbD i = decide ((x.toNat / 2 ^ i) % 2 = 1) := by
  change x.toNat.testBit i = _
  exact nat_testBit_eq_one_mod2 x.toNat i

private theorem ror32_getLsbD (x : W32) (n i : Nat) (hi : i < 32) :
    (ror32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  have hm : (i + n) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hm]
  simp only [ror32, BitVec.getElem_rotateRight]
  split <;> (congr 1; omega)

private theorem S1_xor (x y : W32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [S1, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi]
  cases x.getLsbD ((i + 6) % 32) <;> cases y.getLsbD ((i + 6) % 32) <;>
  cases x.getLsbD ((i + 11) % 32) <;> cases y.getLsbD ((i + 11) % 32) <;>
  cases x.getLsbD ((i + 25) % 32) <;> cases y.getLsbD ((i + 25) % 32) <;> rfl

private theorem S0_xor (x y : W32) : S0 (x ^^^ y) = S0 x ^^^ S0 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [S0, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi]
  cases x.getLsbD ((i + 2) % 32) <;> cases y.getLsbD ((i + 2) % 32) <;>
  cases x.getLsbD ((i + 13) % 32) <;> cases y.getLsbD ((i + 13) % 32) <;>
  cases x.getLsbD ((i + 22) % 32) <;> cases y.getLsbD ((i + 22) % 32) <;> rfl

private theorem testBit_add_two_pow_lt (y k i : Nat) (hi : i < k) :
    (y + 2 ^ k).testBit i = y.testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hk : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - 1 - i)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1; omega
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  rw [hk, Nat.add_mul_div_left _ _ hpos]
  have hmod : (y / 2 ^ i + 2 * 2 ^ (k - 1 - i)) % 2 = (y / 2 ^ i) % 2 := by omega
  rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, hmod]

private theorem w32_xor_single_bit_false (y : W32) (k : Nat) (hk : k < 32)
    (hbit : y.getLsbD k = false) :
    y ^^^ (1#32 <<< k) = y + (1#32 <<< k) := by
  have hp_lt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk
  have hsh : (1#32 <<< k).toNat = 2 ^ k := by
    simp only [BitVec.toNat_shiftLeft]
    have h1 : (1#32).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt hp_lt
  have hdiv0 : (y.toNat / 2 ^ k) % 2 = 0 := by
    rw [w32_getLsbD_iff_div_mod] at hbit
    have hne : (y.toNat / 2 ^ k) % 2 ≠ 1 := by
      intro h1; rw [h1] at hbit; exact Bool.noConfusion hbit
    omega
  have hpos_k : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hpos_k1 : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
  have h2k1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hq : y.toNat / 2 ^ k = 2 * (y.toNat / 2 ^ (k + 1)) := by
    rw [h2k1, ← Nat.div_div_eq_div_mul]; omega
  have hrem : y.toNat % 2 ^ (k + 1) = y.toNat % 2 ^ k := by
    have h1 := Nat.div_add_mod y.toNat (2 ^ k)
    have h2 := Nat.div_add_mod y.toNat (2 ^ (k + 1))
    rw [hq] at h1
    have h3 : 2 ^ k * (2 * (y.toNat / 2 ^ (k + 1))) = 2 ^ (k + 1) * (y.toNat / 2 ^ (k + 1)) := by
      rw [h2k1, ← Nat.mul_assoc]
    omega
  have hlt_rem : y.toNat % 2 ^ (k + 1) < 2 ^ k := by
    rw [hrem]; exact Nat.mod_lt _ hpos_k
  have hlt_sum : y.toNat + 2 ^ k < 2 ^ 32 := by
    have hdiv_lt : y.toNat / 2 ^ (k + 1) < 2 ^ (32 - (k + 1)) := by
      have hmul : 2 ^ (k + 1) * 2 ^ (32 - (k + 1)) = 2 ^ 32 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hy := y.isLt
      rw [← hmul] at hy
      exact Nat.div_lt_of_lt_mul hy
    have h2 := Nat.div_add_mod y.toNat (2 ^ (k + 1))
    have hmul : 2 ^ (k + 1) * 2 ^ (32 - (k + 1)) = 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hstep : 2 ^ (k + 1) * (y.toNat / 2 ^ (k + 1) + 1) ≤ 2 ^ 32 := by
      rw [← hmul]
      exact Nat.mul_le_mul_left _ hdiv_lt
    have h3 : y.toNat + 2 ^ k < 2 ^ (k + 1) * (y.toNat / 2 ^ (k + 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hrem_plus : y.toNat % 2 ^ (k + 1) + 2 ^ k < 2 ^ (k + 1) := by omega
      omega
    exact Nat.lt_of_lt_of_le h3 hstep
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add, hsh, Nat.mod_eq_of_lt hlt_sum]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hik : i = k
  · subst hik
    have h1 : y.toNat.testBit i = false := hbit
    have h2 : (2 ^ i).testBit i = true := by rw [Nat.testBit_two_pow]; simp
    have h3 : (y.toNat + 2 ^ i).testBit i = true := by
      rw [nat_testBit_eq_one_mod2]
      have hdiv : (y.toNat + 2 ^ i) / 2 ^ i = y.toNat / 2 ^ i + 1 := by
        have hmul : y.toNat + 2 ^ i = y.toNat + 2 ^ i * 1 := by omega
        rw [hmul, Nat.add_mul_div_left _ _ hpos_k]
      rw [hdiv]
      have : (y.toNat / 2 ^ i + 1) % 2 = 1 := by omega
      rw [this]; rfl
    rw [h1, h2, h3]; rfl
  · have h2 : (2 ^ k).testBit i = false := by
      rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hik)
    rw [h2, Bool.xor_false]
    by_cases hlt : i < k
    · exact (testBit_add_two_pow_lt y.toNat k i hlt).symm
    · have hgt : k + 1 ≤ i := by omega
      have hpow_split : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv_eq : (y.toNat + 2 ^ k) / 2 ^ (k + 1) = y.toNat / 2 ^ (k + 1) := by
        have hdecomp := Nat.div_add_mod y.toNat (2 ^ (k + 1))
        have hr_lt : y.toNat % 2 ^ (k + 1) + 2 ^ k < 2 ^ (k + 1) := by omega
        have heq : y.toNat + 2 ^ k =
            (y.toNat % 2 ^ (k + 1) + 2 ^ k) + 2 ^ (k + 1) * (y.toNat / 2 ^ (k + 1)) := by omega
        rw [heq, Nat.add_mul_div_left _ _ hpos_k1, Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      rw [nat_testBit_eq_one_mod2, nat_testBit_eq_one_mod2, hpow_split,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]

private theorem w32_xor_single_bit_eq_add_or_sub (y : W32) (k : Nat) (hk : k < 32) :
    y ^^^ (1#32 <<< k) = if y.getLsbD k then y - (1#32 <<< k) else y + (1#32 <<< k) := by
  cases h : y.getLsbD k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact w32_xor_single_bit_false y k hk h
  · simp only [↓reduceIte]
    let z := y ^^^ (1#32 <<< k)
    have hz_bit : z.getLsbD k = false := by
      simp only [z, BitVec.getLsbD_xor, h, BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and,
                 Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self]
      rfl
    have hzx : z ^^^ (1#32 <<< k) = y := by
      simp only [z, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hadd := w32_xor_single_bit_false z k hk hz_bit
    rw [hzx] at hadd
    have hsub := congrArg (· - (1#32 <<< k)) hadd
    simpa [w32_add_sub_cancel_right] using hsub.symm

private theorem b31_bit31_add_eq_xor (x : W32) :
    x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  have hconst : (1#32 <<< 31) = 0x80000000#32 := by decide
  have hneg : -(0x80000000#32) = 0x80000000#32 := by decide
  have h := w32_xor_single_bit_eq_add_or_sub x 31 (by decide)
  rw [hconst] at h
  cases x.getLsbD 31 <;> simp [w32_sub_eq, hneg] at h <;> exact h.symm

private theorem bit31_const_getLsbD (i : Nat) (hi : i < 32) :
    (0x80000000#32).getLsbD i = decide (i = 31) := by
  by_cases h31 : i = 31
  · subst h31; decide
  · have hlt : i < 31 := by omega
    rw [decide_eq_false h31, w32_getLsbD_iff_div_mod]
    have h80 : (0x80000000#32).toNat = 2 ^ 31 := by
      change (BitVec.ofNat 32 2147483648).toNat = 2 ^ 31
      rw [BitVec.toNat_ofNat, pow2_32, pow2_31]
    rw [h80]
    have hpow : 2 ^ 31 = 2 ^ i * (2 * 2 ^ (30 - i)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    rw [hpow, Nat.mul_div_right _ hpos]
    have hmod : (2 * 2 ^ (30 - i)) % 2 = 0 := by omega
    rw [hmod]; rfl

private theorem w32_xor_three_bits_sub (y : W32) (k1 k2 k3 : Nat)
    (hk1 : k1 < 32) (hk2 : k2 < 32) (hk3 : k3 < 32)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) :
    (((y ^^^ (1#32 <<< k1)) ^^^ (1#32 <<< k2)) ^^^ (1#32 <<< k3)) - y =
      (if y.getLsbD k1 then -(1#32 <<< k1) else (1#32 <<< k1)) +
      (if y.getLsbD k2 then -(1#32 <<< k2) else (1#32 <<< k2)) +
      (if y.getLsbD k3 then -(1#32 <<< k3) else (1#32 <<< k3)) := by
  let y1 := y ^^^ (1#32 <<< k1)
  let y2 := y1 ^^^ (1#32 <<< k2)
  have hbit_ne : ∀ (a b : Nat), a < 32 → a ≠ b → ((1#32 <<< b).getLsbD a) = false := by
    intro a b ha hne
    simp only [BitVec.getLsbD_shiftLeft, ha, decide_true, Bool.true_and]
    by_cases hlt : a < b
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
      have hpos : 0 < a - b := by omega
      change ((1 : Nat).testBit (a - b)) = false
      rw [nat_testBit_eq_one_mod2]
      have hge2 : 2 ≤ 2 ^ (a - b) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos
        simpa using this
      have hdiv : 1 / 2 ^ (a - b) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]; rfl
  have hy1_k2 : y1.getLsbD k2 = y.getLsbD k2 := by
    simp only [y1, BitVec.getLsbD_xor, hbit_ne k2 k1 hk2 (Ne.symm h12), Bool.xor_false]
  have hy2_k3 : y2.getLsbD k3 = y.getLsbD k3 := by
    simp only [y2, y1, BitVec.getLsbD_xor,
               hbit_ne k3 k1 hk3 (Ne.symm h13),
               hbit_ne k3 k2 hk3 (Ne.symm h23), Bool.xor_false]
  have step1 : y1 = y + (if y.getLsbD k1 then -(1#32 <<< k1) else (1#32 <<< k1)) := by
    have h := w32_xor_single_bit_eq_add_or_sub y k1 hk1
    cases hb : y.getLsbD k1 <;> simp [y1, hb, w32_sub_eq] at h ⊢ <;> exact h
  have step2 : y2 = y1 + (if y.getLsbD k2 then -(1#32 <<< k2) else (1#32 <<< k2)) := by
    have h := w32_xor_single_bit_eq_add_or_sub y1 k2 hk2
    rw [hy1_k2] at h
    cases hb : y.getLsbD k2 <;> simp [y2, hb, w32_sub_eq] at h ⊢ <;> exact h
  have step3 : y2 ^^^ (1#32 <<< k3) = y2 + (if y.getLsbD k3 then -(1#32 <<< k3) else (1#32 <<< k3)) := by
    have h := w32_xor_single_bit_eq_add_or_sub y2 k3 hk3
    rw [hy2_k3] at h
    cases hb : y.getLsbD k3 <;> simp [hb, w32_sub_eq] at h ⊢ <;> exact h
  change (y2 ^^^ (1#32 <<< k3)) - y = _
  rw [step3, step2, step1, w32_add_assoc, w32_add_assoc, w32_add_sub_cancel_left, ← w32_add_assoc]

private theorem step9_s1_exact (x : W32) :
    S1 (x ^^^ 0x80000000#32) - S1 x =
      (if (S1 x).getLsbD 25 then -(1#32 <<< 25) else (1#32 <<< 25)) +
      (if (S1 x).getLsbD 20 then -(1#32 <<< 20) else (1#32 <<< 20)) +
      (if (S1 x).getLsbD 6  then -(1#32 <<< 6)  else (1#32 <<< 6)) := by
  have hm : S1 0x80000000#32 = ((1#32 <<< 25) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 6) := by decide
  rw [S1_xor, hm]
  have hre : S1 x ^^^ (((1#32 <<< 25) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 6)) =
             (((S1 x ^^^ (1#32 <<< 25)) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 6)) := by
    simp only [BitVec.xor_assoc]
  rw [hre]
  exact w32_xor_three_bits_sub (S1 x) 25 20 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem step9_s0_exact (x : W32) :
    S0 (x ^^^ 0x80000000#32) - S0 x =
      (if (S0 x).getLsbD 29 then -(1#32 <<< 29) else (1#32 <<< 29)) +
      (if (S0 x).getLsbD 18 then -(1#32 <<< 18) else (1#32 <<< 18)) +
      (if (S0 x).getLsbD 9  then -(1#32 <<< 9)  else (1#32 <<< 9)) := by
  have hm : S0 0x80000000#32 = ((1#32 <<< 29) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 9) := by decide
  rw [S0_xor, hm]
  have hre : S0 x ^^^ (((1#32 <<< 29) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 9)) =
             (((S0 x ^^^ (1#32 <<< 29)) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 9)) := by
    simp only [BitVec.xor_assoc]
  rw [hre]
  exact w32_xor_three_bits_sub (S0 x) 29 18 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem step9_ch_exact (x y z : W32) :
    ch32 (x ^^^ 0x80000000#32) y z - ch32 x y z =
      if (y.getLsbD 31 ^^ z.getLsbD 31) then 0x80000000#32 else 0#32 := by
  have hxor : ch32 (x ^^^ 0x80000000#32) y z =
              if (y.getLsbD 31 ^^ z.getLsbD 31) then ch32 x y z ^^^ 0x80000000#32
              else ch32 x y z := by
    cases h : (y.getLsbD 31 ^^ z.getLsbD 31)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 hi, decide_true, Bool.true_and, bit31_const_getLsbD i hi]
      by_cases h31 : i = 31
      · subst h31
        cases hx : x.getLsbD 31 <;> cases hy : y.getLsbD 31 <;> cases hz : z.getLsbD 31 <;>
        simp_all
      · simp [h31]
    · simp only [↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 hi, decide_true, Bool.true_and, bit31_const_getLsbD i hi]
      by_cases h31 : i = 31
      · subst h31
        cases hx : x.getLsbD 31 <;> cases hy : y.getLsbD 31 <;> cases hz : z.getLsbD 31 <;>
        simp_all
      · simp [h31]
  rw [hxor]
  split
  · rw [← b31_bit31_add_eq_xor, w32_add_sub_cancel_left]
  · exact BitVec.sub_self _

private theorem step9_maj_exact (x y z : W32) :
    maj32 (x ^^^ 0x80000000#32) y z - maj32 x y z =
      if (y.getLsbD 31 ^^ z.getLsbD 31) then 0x80000000#32 else 0#32 := by
  have hxor : maj32 (x ^^^ 0x80000000#32) y z =
              if (y.getLsbD 31 ^^ z.getLsbD 31) then maj32 x y z ^^^ 0x80000000#32
              else maj32 x y z := by
    cases h : (y.getLsbD 31 ^^ z.getLsbD 31)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, bit31_const_getLsbD i hi]
      by_cases h31 : i = 31
      · subst h31
        cases hx : x.getLsbD 31 <;> cases hy : y.getLsbD 31 <;> cases hz : z.getLsbD 31 <;>
        simp_all
      · simp [h31]
    · simp only [↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, bit31_const_getLsbD i hi]
      by_cases h31 : i = 31
      · subst h31
        cases hx : x.getLsbD 31 <;> cases hy : y.getLsbD 31 <;> cases hz : z.getLsbD 31 <;>
        simp_all
      · simp [h31]
  rw [hxor]
  split
  · rw [← b31_bit31_add_eq_xor, w32_add_sub_cancel_left]
  · exact BitVec.sub_self _

-- ============================================================================
-- Theorem 1: Step-8 + Step-9 Bijective Elimination Theorem (Universal!)
-- ============================================================================

/--
**Theorem 1 (`b31_step8_9_bijective_elimination`)**:
For ANY common `(A6, A7, E6, E7)`, `A8R = A8L ^^^ 0x80000000`, `E8R = E8L ^^^ 0x80000000`,
`(A9L, A9R, E9L, E9R)` satisfying the exact Step-9 difference laws:
  - `E9R - E9L = (S1 E8R - S1 E8L) + (ch32 E8R E7 E6 - ch32 E8L E7 E6) + 0xef002000`
  - `(A9R - A9L) - (E9R - E9L) = (S0 A8R - S0 A8L) + (maj32 A8R A7 A6 - maj32 A8L A7 A6)`
and ANY `(W8, W9)` with `W8R = W8 ^^^ 0x80000000`, `W9R = W9 + 0xef002000`:
there exist UNIQUE common `(A5, E5, A4, E4)` such that BOTH lanes of SHA-256 Steps 8 and 9
produce `(A8L, A8R, E8L, E8R)` and `(A9L, A9R, E9L, E9R)` identically!
-/
private theorem shaStep_a (s : ShaState) (k w : W32) :
    (shaStep s k w).a = (s.h + S1 s.e + ch32 s.e s.f s.g + k + w) + (S0 s.a + maj32 s.a s.b s.c) := rfl

private theorem shaStep_e (s : ShaState) (k w : W32) :
    (shaStep s k w).e = s.d + (s.h + S1 s.e + ch32 s.e s.f s.g + k + w) := rfl

def Step89Match (A6 A7 E6 E7 A8L A8R E8L E8R A9L A9R E9L E9R K8 K9 W8 W8R W9 W9R : W32)
    (p : W32 × W32 × W32 × W32) : Prop :=
  let (A5, E5, A4, E4) := p
  let s7  : ShaState := { a := A7, b := A6, c := A5, d := A4, e := E7, f := E6, g := E5, h := E4 }
  let s8L := shaStep s7 K8 W8
  let s8R := shaStep s7 K8 W8R
  let s9L := shaStep s8L K9 W9
  let s9R := shaStep s8R K9 W9R
  s8L.a = A8L ∧ s8R.a = A8R ∧ s8L.e = E8L ∧ s8R.e = E8R ∧
  s9L.a = A9L ∧ s9R.a = A9R ∧ s9L.e = E9L ∧ s9R.e = E9R

theorem b31_step8_9_bijective_elimination
    (A6 A7 E6 E7 A8L A8R E8L E8R A9L A9R E9L E9R K8 K9 W8 W8R W9 W9R : W32)
    (hA8 : A8R = A8L ^^^ 0x80000000#32)
    (hE8 : E8R = E8L ^^^ 0x80000000#32)
    (hW8 : W8R = W8 ^^^ 0x80000000#32)
    (hW9 : W9R = W9 + 0xef002000#32)
    (hE9 : E9R - E9L = (S1 E8R - S1 E8L) + (ch32 E8R E7 E6 - ch32 E8L E7 E6) + 0xef002000#32)
    (hA9 : (A9R - A9L) - (E9R - E9L) = (S0 A8R - S0 A8L) + (maj32 A8R A7 A6 - maj32 A8L A7 A6)) :
    ∃ p : W32 × W32 × W32 × W32,
      Step89Match A6 A7 E6 E7 A8L A8R E8L E8R A9L A9R E9L E9R K8 K9 W8 W8R W9 W9R p ∧
      ∀ p', Step89Match A6 A7 E6 E7 A8L A8R E8L E8R A9L A9R E9L E9R K8 K9 W8 W8R W9 W9R p' → p' = p := by
  let T2_9L := S0 A8L + maj32 A8L A7 A6
  let T1_9L := A9L - T2_9L
  let A5_0  := E9L - T1_9L
  let E5_0  := T1_9L - (S1 E8L + ch32 E8L E7 E6 + K9 + W9)
  let T2_8L := S0 A7 + maj32 A7 A6 A5_0
  let T1_8L := A8L - T2_8L
  let A4_0  := E8L - T1_8L
  let E4_0  := T1_8L - (S1 E7 + ch32 E7 E6 E5_0 + K8 + W8)
  refine ⟨(A5_0, E5_0, A4_0, E4_0), ?_, ?_⟩
  · -- Existence: verify all 8 Step-8 and Step-9 L/R equations
    unfold Step89Match
    dsimp only
    let s7  : ShaState := { a := A7, b := A6, c := A5_0, d := A4_0, e := E7, f := E6, g := E5_0, h := E4_0 }
    let s8L := shaStep s7 K8 W8
    let s8R := shaStep s7 K8 W8R
    let s9L := shaStep s8L K9 W9
    let s9R := shaStep s8R K9 W9R
    have ht1_8L : E4_0 + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8 = T1_8L := by
      have hre : E4_0 + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8 =
                 E4_0 + (S1 E7 + ch32 E7 E6 E5_0 + K8 + W8) := by ac_rfl
      rw [hre]
      exact w32_sub_add_cancel T1_8L _
    have hs8La : s8L.a = A8L := by
      change (E4_0 + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8) + T2_8L = A8L
      rw [ht1_8L]
      exact w32_sub_add_cancel A8L T2_8L
    have hs8Le : s8L.e = E8L := by
      change A4_0 + (E4_0 + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8) = E8L
      rw [ht1_8L]
      exact w32_sub_add_cancel E8L T1_8L
    have hW8_add : W8R = W8 + 0x80000000#32 := by rw [hW8, b31_bit31_add_eq_xor]
    have ht1_8R : E4_0 + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8R = T1_8L + 0x80000000#32 := by
      rw [hW8_add, ← w32_add_assoc, ht1_8L]
    have hs8Ra : s8R.a = A8R := by
      change (E4_0 + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8R) + T2_8L = A8R
      rw [ht1_8R]
      have hre : (T1_8L + 0x80000000#32) + T2_8L = (T1_8L + T2_8L) + 0x80000000#32 := by ac_rfl
      rw [hre, w32_sub_add_cancel, b31_bit31_add_eq_xor, ← hA8]
    have hs8Re : s8R.e = E8R := by
      change A4_0 + (E4_0 + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8R) = E8R
      rw [ht1_8R, ← w32_add_assoc, w32_sub_add_cancel, b31_bit31_add_eq_xor, ← hE8]
    have ht1_9L : E5_0 + S1 E8L + ch32 E8L E7 E6 + K9 + W9 = T1_9L := by
      have hre : E5_0 + S1 E8L + ch32 E8L E7 E6 + K9 + W9 =
                 E5_0 + (S1 E8L + ch32 E8L E7 E6 + K9 + W9) := by ac_rfl
      rw [hre]
      exact w32_sub_add_cancel T1_9L _
    have hs9La : s9L.a = A9L := by
      change (shaStep s8L K9 W9).a = A9L
      rw [shaStep_a, hs8La, hs8Le]
      change (E5_0 + S1 E8L + ch32 E8L E7 E6 + K9 + W9) + T2_9L = A9L
      rw [ht1_9L]
      exact w32_sub_add_cancel A9L T2_9L
    have hs9Le : s9L.e = E9L := by
      change (shaStep s8L K9 W9).e = E9L
      rw [shaStep_e, hs8Le]
      change A5_0 + (E5_0 + S1 E8L + ch32 E8L E7 E6 + K9 + W9) = E9L
      rw [ht1_9L]
      exact w32_sub_add_cancel E9L T1_9L
    have ht1_9_diff :
        (E5_0 + S1 E8R + ch32 E8R E7 E6 + K9 + W9R) -
        (E5_0 + S1 E8L + ch32 E8L E7 E6 + K9 + W9) = E9R - E9L := by
      rw [hW9, hE9]
      let C := E5_0 + K9 + W9
      have hL : E5_0 + S1 E8L + ch32 E8L E7 E6 + K9 + W9 = C + (S1 E8L + ch32 E8L E7 E6) := by
        dsimp only [C]; ac_rfl
      have hR : E5_0 + S1 E8R + ch32 E8R E7 E6 + K9 + (W9 + 0xef002000#32) =
                C + ((S1 E8R + ch32 E8R E7 E6) + 0xef002000#32) := by
        dsimp only [C]; ac_rfl
      rw [hL, hR, w32_add_sub_add_left]
      have h3 : (S1 E8R + ch32 E8R E7 E6 + 0xef002000#32) - (S1 E8L + ch32 E8L E7 E6) =
                ((S1 E8R + ch32 E8R E7 E6) - (S1 E8L + ch32 E8L E7 E6)) + 0xef002000#32 := by
        rw [w32_sub_eq, w32_sub_eq]; ac_rfl
      rw [h3, w32_sub_add_sub]
    have hs9Re : s9R.e = E9R := by
      have hdiff : (shaStep s8R K9 W9R).e - (shaStep s8L K9 W9).e = E9R - E9L := by
        rw [shaStep_e s8R, shaStep_e s8L, hs8Re, hs8Le]
        change (A5_0 + (E5_0 + S1 E8R + ch32 E8R E7 E6 + K9 + W9R)) -
               (A5_0 + (E5_0 + S1 E8L + ch32 E8L E7 E6 + K9 + W9)) = E9R - E9L
        rw [w32_add_sub_add_left, ht1_9_diff]
      change s9R.e - s9L.e = E9R - E9L at hdiff
      rw [hs9Le] at hdiff
      exact w32_eq_of_sub_eq hdiff
    have hs9Ra : s9R.a = A9R := by
      have hdiff :
          ((shaStep s8R K9 W9R).a - (shaStep s8L K9 W9).a) -
          ((shaStep s8R K9 W9R).e - (shaStep s8L K9 W9).e) =
          (A9R - A9L) - (E9R - E9L) := by
        rw [shaStep_a s8R, shaStep_a s8L, shaStep_e s8R, shaStep_e s8L, hs8Ra, hs8La, hs8Re, hs8Le]
        change ((E5_0 + S1 E8R + ch32 E8R E7 E6 + K9 + W9R + (S0 A8R + maj32 A8R A7 A6)) -
                (E5_0 + S1 E8L + ch32 E8L E7 E6 + K9 + W9  + (S0 A8L + maj32 A8L A7 A6))) -
               ((A5_0 + (E5_0 + S1 E8R + ch32 E8R E7 E6 + K9 + W9R)) -
                (A5_0 + (E5_0 + S1 E8L + ch32 E8L E7 E6 + K9 + W9))) =
               (A9R - A9L) - (E9R - E9L)
        rw [w32_add_sub_add_left, w32_sub_add_sub, w32_add_sub_cancel_left, w32_sub_add_sub, hA9]
      change (s9R.a - s9L.a) - (s9R.e - s9L.e) = (A9R - A9L) - (E9R - E9L) at hdiff
      rw [hs9La, hs9Re, hs9Le] at hdiff
      exact w32_eq_of_sub_eq (w32_eq_of_sub_eq hdiff)
    exact ⟨hs8La, hs8Ra, hs8Le, hs8Re, hs9La, hs9Ra, hs9Le, hs9Re⟩
  · -- Uniqueness: even the 4 L-lane equations uniquely determine (A5, E5, A4, E4)
    rintro ⟨A5', E5', A4', E4'⟩ hmatch
    unfold Step89Match at hmatch
    rcases hmatch with ⟨hs8La, _, hs8Le, _, hs9La, _, hs9Le, _⟩
    let s7' : ShaState := { a := A7, b := A6, c := A5', d := A4', e := E7, f := E6, g := E5', h := E4' }
    let s8L' := shaStep s7' K8 W8
    have hs9La' : (E5' + S1 E8L + ch32 E8L E7 E6 + K9 + W9) + T2_9L = A9L := by
      change (shaStep s8L' K9 W9).a = A9L at hs9La
      rw [shaStep_a] at hs9La
      have ha : s8L'.a = A8L := hs8La
      have he : s8L'.e = E8L := hs8Le
      rw [ha, he] at hs9La
      exact hs9La
    have hs9Le' : A5' + (E5' + S1 E8L + ch32 E8L E7 E6 + K9 + W9) = E9L := by
      change (shaStep s8L' K9 W9).e = E9L at hs9Le
      rw [shaStep_e] at hs9Le
      have he : s8L'.e = E8L := hs8Le
      rw [he] at hs9Le
      exact hs9Le
    have ht1_9' : E5' + S1 E8L + ch32 E8L E7 E6 + K9 + W9 = T1_9L := by
      have h1 := congrArg (· - T2_9L) hs9La'
      simpa only [T2_9L, T1_9L, w32_add_sub_cancel_right] using h1
    have hA5 : A5' = A5_0 := by
      have h1 := congrArg (· - T1_9L) hs9Le'
      rw [ht1_9', w32_add_sub_cancel_right] at h1
      exact h1
    have hE5 : E5' = E5_0 := by
      have hre : E5' + S1 E8L + ch32 E8L E7 E6 + K9 + W9 =
                 E5' + (S1 E8L + ch32 E8L E7 E6 + K9 + W9) := by ac_rfl
      rw [hre] at ht1_9'
      have h1 := congrArg (· - (S1 E8L + ch32 E8L E7 E6 + K9 + W9)) ht1_9'
      simpa only [E5_0, w32_add_sub_cancel_right] using h1
    subst hA5; subst hE5
    have hs8La' : (E4' + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8) + T2_8L = A8L := hs8La
    have hs8Le' : A4' + (E4' + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8) = E8L := hs8Le
    have ht1_8' : E4' + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8 = T1_8L := by
      have h1 := congrArg (· - T2_8L) hs8La'
      simpa only [T2_8L, T1_8L, w32_add_sub_cancel_right] using h1
    have hA4 : A4' = A4_0 := by
      have h1 := congrArg (· - T1_8L) hs8Le'
      rw [ht1_8', w32_add_sub_cancel_right] at h1
      exact h1
    have hE4 : E4' = E4_0 := by
      have hre : E4' + S1 E7 + ch32 E7 E6 E5_0 + K8 + W8 =
                 E4' + (S1 E7 + ch32 E7 E6 E5_0 + K8 + W8) := by ac_rfl
      rw [hre] at ht1_8'
      have h1 := congrArg (· - (S1 E7 + ch32 E7 E6 E5_0 + K8 + W8)) ht1_8'
      simpa only [E4_0, w32_add_sub_cancel_right] using h1
    subst hA4; subst hE4
    rfl

/--
Explicit 8-bit Step-9 Parity-Law Equivalence Corollary (matches `build_pure12k_s89elim.py`!):
Expresses the Step-9 difference laws directly in terms of the 8 single-bit parities on
`(A6, A7, A8L, E6, E7, E8L)`:
  `s25_neg = E8L[31]^^E8L[4]^^E8L[18]`, `s20_neg = E8L[26]^^E8L[31]^^E8L[13]`,
  `s6_neg  = E8L[12]^^E8L[17]^^E8L[31]`, `c31     = E7[31]^^E6[31]`,
  `t29_neg = A8L[31]^^A8L[10]^^A8L[19]`, `t18_neg = A8L[20]^^A8L[31]^^A8L[8]`,
  `t9_neg  = A8L[11]^^A8L[22]^^A8L[31]`, `m31     = A7[31]^^A6[31]`.
-/
theorem b31_step8_9_bijective_elimination_8bit_parity
    (A6 A7 E6 E7 A8L E8L A9L A9R E9L E9R K8 K9 W8 W9 : W32)
    (hE9 : E9R - E9L =
      (if (E8L.getLsbD 31 ^^ E8L.getLsbD 4  ^^ E8L.getLsbD 18) then -(1#32 <<< 25) else (1#32 <<< 25)) +
      (if (E8L.getLsbD 26 ^^ E8L.getLsbD 31 ^^ E8L.getLsbD 13) then -(1#32 <<< 20) else (1#32 <<< 20)) +
      (if (E8L.getLsbD 12 ^^ E8L.getLsbD 17 ^^ E8L.getLsbD 31) then -(1#32 <<< 6)  else (1#32 <<< 6))  +
      (if (E7.getLsbD 31  ^^ E6.getLsbD 31)                    then 0x80000000#32  else 0#32) +
      0xef002000#32)
    (hA9 : (A9R - A9L) - (E9R - E9L) =
      (if (A8L.getLsbD 31 ^^ A8L.getLsbD 10 ^^ A8L.getLsbD 19) then -(1#32 <<< 29) else (1#32 <<< 29)) +
      (if (A8L.getLsbD 20 ^^ A8L.getLsbD 31 ^^ A8L.getLsbD 8)  then -(1#32 <<< 18) else (1#32 <<< 18)) +
      (if (A8L.getLsbD 11 ^^ A8L.getLsbD 22 ^^ A8L.getLsbD 31) then -(1#32 <<< 9)  else (1#32 <<< 9))  +
      (if (A7.getLsbD 31  ^^ A6.getLsbD 31)                    then 0x80000000#32  else 0#32)) :
    ∃ p : W32 × W32 × W32 × W32,
      Step89Match A6 A7 E6 E7 A8L (A8L ^^^ 0x80000000#32) E8L (E8L ^^^ 0x80000000#32)
        A9L A9R E9L E9R K8 K9 W8 (W8 ^^^ 0x80000000#32) W9 (W9 + 0xef002000#32) p ∧
      ∀ p', Step89Match A6 A7 E6 E7 A8L (A8L ^^^ 0x80000000#32) E8L (E8L ^^^ 0x80000000#32)
        A9L A9R E9L E9R K8 K9 W8 (W8 ^^^ 0x80000000#32) W9 (W9 + 0xef002000#32) p' → p' = p := by
  have hs1_25 : (S1 E8L).getLsbD 25 = (E8L.getLsbD 31 ^^ E8L.getLsbD 4 ^^ E8L.getLsbD 18) := by
    simp only [S1, BitVec.getLsbD_xor,
               ror32_getLsbD _ 6 25 (by decide), ror32_getLsbD _ 11 25 (by decide),
               ror32_getLsbD _ 25 25 (by decide)]
  have hs1_20 : (S1 E8L).getLsbD 20 = (E8L.getLsbD 26 ^^ E8L.getLsbD 31 ^^ E8L.getLsbD 13) := by
    simp only [S1, BitVec.getLsbD_xor,
               ror32_getLsbD _ 6 20 (by decide), ror32_getLsbD _ 11 20 (by decide),
               ror32_getLsbD _ 25 20 (by decide)]
  have hs1_6 : (S1 E8L).getLsbD 6 = (E8L.getLsbD 12 ^^ E8L.getLsbD 17 ^^ E8L.getLsbD 31) := by
    simp only [S1, BitVec.getLsbD_xor,
               ror32_getLsbD _ 6 6 (by decide), ror32_getLsbD _ 11 6 (by decide),
               ror32_getLsbD _ 25 6 (by decide)]
  have hs0_29 : (S0 A8L).getLsbD 29 = (A8L.getLsbD 31 ^^ A8L.getLsbD 10 ^^ A8L.getLsbD 19) := by
    simp only [S0, BitVec.getLsbD_xor,
               ror32_getLsbD _ 2 29 (by decide), ror32_getLsbD _ 13 29 (by decide),
               ror32_getLsbD _ 22 29 (by decide)]
  have hs0_18 : (S0 A8L).getLsbD 18 = (A8L.getLsbD 20 ^^ A8L.getLsbD 31 ^^ A8L.getLsbD 8) := by
    simp only [S0, BitVec.getLsbD_xor,
               ror32_getLsbD _ 2 18 (by decide), ror32_getLsbD _ 13 18 (by decide),
               ror32_getLsbD _ 22 18 (by decide)]
  have hs0_9 : (S0 A8L).getLsbD 9 = (A8L.getLsbD 11 ^^ A8L.getLsbD 22 ^^ A8L.getLsbD 31) := by
    simp only [S0, BitVec.getLsbD_xor,
               ror32_getLsbD _ 2 9 (by decide), ror32_getLsbD _ 13 9 (by decide),
               ror32_getLsbD _ 22 9 (by decide)]
  apply b31_step8_9_bijective_elimination A6 A7 E6 E7 A8L (A8L ^^^ 0x80000000#32)
    E8L (E8L ^^^ 0x80000000#32) A9L A9R E9L E9R K8 K9 W8 (W8 ^^^ 0x80000000#32)
    W9 (W9 + 0xef002000#32) rfl rfl rfl rfl
  · rw [step9_s1_exact, step9_ch_exact, hs1_25, hs1_20, hs1_6]
    exact hE9
  · rw [step9_s0_exact, step9_maj_exact, hs0_29, hs0_18, hs0_9]
    exact hA9

-- ============================================================================
-- Theorem 2: Step-12 Exact `(dA[8], dE[8])` MSB Cancellation (`2^31 + 2^31 = 0`)
-- ============================================================================

/--
**Theorem 2 (`b31_step12_a8_e8_cancel`)**:
`0x80000000#32 + 0x80000000#32 = 0#32`, hence whenever `A8R = A8L ^^^ 0x80000000` (`s11.d`)
and `E8R = E8L ^^^ 0x80000000` (`s11.h`), we have `s11R.d + s11R.h = s11L.d + s11L.h` and
Step 12's `dE[12]` is completely independent of `(A[8], E[8])`!
-/
theorem b31_step12_a8_e8_cancel
    (s11L s11R : ShaState) (K12 w12L w12R : W32)
    (hA8 : s11R.d = s11L.d ^^^ 0x80000000#32)
    (hE8 : s11R.h = s11L.h ^^^ 0x80000000#32) :
    0x80000000#32 + 0x80000000#32 = 0#32 ∧
    s11R.d + s11R.h = s11L.d + s11L.h ∧
    (shaStep s11R K12 w12R).e - (shaStep s11L K12 w12L).e =
      (S1 s11R.e - S1 s11L.e) +
      (ch32 s11R.e s11R.f s11R.g - ch32 s11L.e s11L.f s11L.g) +
      (w12R - w12L) := by
  have hzero : 0x80000000#32 + 0x80000000#32 = 0#32 := by decide
  have hsum : s11R.d + s11R.h = s11L.d + s11L.h := by
    rw [hA8, hE8, ← b31_bit31_add_eq_xor, ← b31_bit31_add_eq_xor]
    have hre : (s11L.d + 0x80000000#32) + (s11L.h + 0x80000000#32) =
               (s11L.d + s11L.h) + (0x80000000#32 + 0x80000000#32) := by ac_rfl
    rw [hre, hzero, BitVec.add_zero]
  refine ⟨hzero, hsum, ?_⟩
  dsimp only [shaStep]
  let C := (s11L.d + s11L.h) + K12
  have hL : s11L.d + (s11L.h + S1 s11L.e + ch32 s11L.e s11L.f s11L.g + K12 + w12L) =
            C + (S1 s11L.e + ch32 s11L.e s11L.f s11L.g + w12L) := by
    dsimp only [C]; ac_rfl
  have hR : s11R.d + (s11R.h + S1 s11R.e + ch32 s11R.e s11R.f s11R.g + K12 + w12R) =
            C + (S1 s11R.e + ch32 s11R.e s11R.f s11R.g + w12R) := by
    have h1 : s11R.d + (s11R.h + S1 s11R.e + ch32 s11R.e s11R.f s11R.g + K12 + w12R) =
              ((s11R.d + s11R.h) + K12) + (S1 s11R.e + ch32 s11R.e s11R.f s11R.g + w12R) := by
      ac_rfl
    rw [h1, hsum]
  rw [hL, hR, w32_add_sub_add_left, w32_sub_add_sub, w32_sub_add_sub]

-- ============================================================================
-- Theorem 3: Concrete S89ELIM `w8_fix` / `w9_fix` Schedule Exactness
-- ============================================================================

def w8_fix : W32 := 0x4bc9afd3#32
def w9_fix : W32 := 0x71359d55#32

/--
**Theorem 3 (`b31_s89elim_w8_w9_schedule_exact`)**:
Concrete `w8_fix = 0x4bc9afd3#32` and `w9_fix = 0x71359d55#32` satisfy:
  - `t = 23` exact cancellation: `s0(w8_fix ^^^ 2^31) - s0(w8_fix) = -0xef002000`,
  - `t = 24` exact `dW24`: `s0(w9_fix + 0xef002000) - s0(w9_fix) = 0x06020000`,
  - plus all GF(2) schedule parities `EQS_K31_CF3[8]` and `EQS_K31_CF3[9]`.
-/
theorem b31_s89elim_w8_w9_schedule_exact :
    s0_32 (w8_fix ^^^ 0x80000000#32) - s0_32 w8_fix = -(0xef002000#32) ∧
    s0_32 (w8_fix ^^^ 0x80000000#32) - s0_32 w8_fix + 0xef002000#32 = 0#32 ∧
    s0_32 (w9_fix + 0xef002000#32) - s0_32 w9_fix = 0x06020000#32 ∧
    ((w8_fix.getLsbD 16 ^^ w8_fix.getLsbD 20 ^^ w8_fix.getLsbD 31) = true) ∧
    ((w8_fix.getLsbD 10 ^^ w8_fix.getLsbD 27 ^^ w8_fix.getLsbD 31) = false) ∧
    ((w8_fix.getLsbD 3  ^^ w8_fix.getLsbD 14 ^^ w8_fix.getLsbD 31) = false) ∧
    (w9_fix.getLsbD 13 = false) ∧ (w9_fix.getLsbD 24 = true) ∧ (w9_fix.getLsbD 28 = true) ∧
    ((w9_fix.getLsbD 3 ^^ w9_fix.getLsbD 20 ^^ w9_fix.getLsbD 24) = false) ∧
    ((w9_fix.getLsbD 0 ^^ w9_fix.getLsbD 11 ^^ w9_fix.getLsbD 28) = true) ∧
    ((w9_fix.getLsbD 2 ^^ w9_fix.getLsbD 13 ^^ w9_fix.getLsbD 30) = false) := by
  decide

-- ============================================================================
-- Theorem 4: Step-10 `W10` / `E6` Constructive Bit-30 Anti-Borrow Elimination
-- ============================================================================

/--
Constructive bit-30 anti-borrow formula for `W10`:
  - Bit 30 is set to `!S_base[30]`, making `borrow31(S_base - W10)` identically equal to
    `!S_base[30]` regardless of bits `0..29` of `S_base`!
  - Bit 31 is chosen as `S_base[31] ^^ want ^^ !S_base[30]` (using base constant
    `0x80000408` for `w31 = true` and `0x00010000` for `w31 = false`), satisfying all 3
    `EQS_K31_CF3[10]` parities AND forcing `(S_base - W10)[31] = want`!
-/
def w10_anti_borrow (S_base : W32) (want : Bool) : W32 :=
  let b30 := S_base.getLsbD 30
  let w31 := S_base.getLsbD 31 ^^ want ^^ (!b30)
  (if w31 then 0x80000408#32 else 0x00010000#32) ^^^ (if b30 then 0#32 else 0x40000000#32)

private theorem w32_getLsbD_31_eq_decide (x : W32) :
    x.getLsbD 31 = decide (2147483648 ≤ x.toNat) := by
  rw [w32_getLsbD_iff_div_mod, pow2_31]
  have hx : x.toNat < 4294967296 := by rw [← pow2_32]; exact x.isLt
  by_cases h : 2147483648 ≤ x.toNat
  · have hdiv : x.toNat / 2147483648 = 1 := by omega
    rw [hdiv, decide_eq_true h]; rfl
  · have hdiv : x.toNat / 2147483648 = 0 := by omega
    rw [hdiv, decide_eq_false h]; rfl

private theorem w32_getLsbD_30_eq_decide (x : W32) :
    x.getLsbD 30 = decide (1073741824 ≤ x.toNat % 2147483648) := by
  rw [w32_getLsbD_iff_div_mod, pow2_30]
  have hx : x.toNat < 4294967296 := by rw [← pow2_32]; exact x.isLt
  by_cases h : 1073741824 ≤ x.toNat % 2147483648
  · have hmod : (x.toNat / 1073741824) % 2 = 1 := by omega
    rw [hmod, decide_eq_true h]; rfl
  · have hmod : (x.toNat / 1073741824) % 2 = 0 := by omega
    rw [hmod, decide_eq_false h]; rfl

private theorem w32_sub_toNat_eq (x c : W32) :
    (x - c).toNat = (4294967296 - c.toNat + x.toNat) % 4294967296 := by
  rw [BitVec.toNat_sub, pow2_32]

/--
**Theorem 4 (`b31_step10_w10_e6_elimination`)**:
For ANY `S_base : BitVec 32` and ANY target MSB `want : Bool`, there exists `W10 : BitVec 32`
(explicitly given by `w10_anti_borrow S_base want`) satisfying:
  1. All 3 `EQS_K31_CF3[10]` parities (`[16,20,31]=1`, `[10,27,31]=0`, `[3,14,31]=0`),
  2. Exact `t = 25` schedule equation `s0(W10 ^^^ 0x80000000) - s0(W10) = -0xef002000`, AND
  3. `((S_base - W10).getLsbD 31) = want`!
-/
theorem b31_step10_w10_e6_elimination (S_base : W32) (want : Bool) :
    ∃ W10 : W32,
      ((W10.getLsbD 16 ^^ W10.getLsbD 20 ^^ W10.getLsbD 31) = true) ∧
      ((W10.getLsbD 10 ^^ W10.getLsbD 27 ^^ W10.getLsbD 31) = false) ∧
      ((W10.getLsbD 3  ^^ W10.getLsbD 14 ^^ W10.getLsbD 31) = false) ∧
      (s0_32 (W10 ^^^ 0x80000000#32) - s0_32 W10 = -(0xef002000#32)) ∧
      ((S_base - W10).getLsbD 31 = want) := by
  refine ⟨w10_anti_borrow S_base want, ?_⟩
  have hlt : S_base.toNat < 4294967296 := by rw [← pow2_32]; exact S_base.isLt
  have h31 := w32_getLsbD_31_eq_decide S_base
  have h30 := w32_getLsbD_30_eq_decide S_base
  have hc0 : (0x00010000#32).toNat = 65536      := by decide
  have hc1 : (0x80000408#32).toNat = 2147484680 := by decide
  have hc2 : (0x40010000#32).toNat = 1073807360 := by decide
  have hc3 : (0xc0000408#32).toNat = 3221226504 := by decide
  have hx0 : (0x00010000#32 ^^^ 0#32) = 0x00010000#32 := by decide
  have hx1 : (0x80000408#32 ^^^ 0#32) = 0x80000408#32 := by decide
  have hx2 : (0x00010000#32 ^^^ 0x40000000#32) = 0x40010000#32 := by decide
  have hx3 : (0x80000408#32 ^^^ 0x40000000#32) = 0xc0000408#32 := by decide
  cases hb30 : S_base.getLsbD 30 <;> cases hb31 : S_base.getLsbD 31 <;> cases want
  · -- b30=false, b31=false, want=false => w31=true, W10 = 0xc0000408
    rw [hb30] at h30; rw [hb31] at h31
    have hlo : S_base.toNat < 1073741824 := by
      have h1 : ¬ (2147483648 ≤ S_base.toNat) := of_decide_eq_false h31.symm
      have h2 : ¬ (1073741824 ≤ S_base.toNat % 2147483648) := of_decide_eq_false h30.symm
      omega
    simp only [w10_anti_borrow, hb30, hb31, Bool.false_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hx3]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [w32_getLsbD_31_eq_decide, w32_sub_toNat_eq, hc3]
    exact decide_eq_false (by omega)
  · -- b30=false, b31=false, want=true => w31=false, W10 = 0x40010000
    rw [hb30] at h30; rw [hb31] at h31
    have hlo : S_base.toNat < 1073741824 := by
      have h1 : ¬ (2147483648 ≤ S_base.toNat) := of_decide_eq_false h31.symm
      have h2 : ¬ (1073741824 ≤ S_base.toNat % 2147483648) := of_decide_eq_false h30.symm
      omega
    simp only [w10_anti_borrow, hb30, hb31, Bool.false_xor, Bool.not_false, Bool.xor_self,
               Bool.false_eq_true, ↓reduceIte, hx2]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [w32_getLsbD_31_eq_decide, w32_sub_toNat_eq, hc2]
    exact decide_eq_true (by omega)
  · -- b30=false, b31=true, want=false => w31=false, W10 = 0x40010000
    rw [hb30] at h30; rw [hb31] at h31
    have hmid : 2147483648 ≤ S_base.toNat ∧ S_base.toNat < 3221225472 := by
      have h1 : 2147483648 ≤ S_base.toNat := of_decide_eq_true h31.symm
      have h2 : ¬ (1073741824 ≤ S_base.toNat % 2147483648) := of_decide_eq_false h30.symm
      omega
    simp only [w10_anti_borrow, hb30, hb31, Bool.xor_false, Bool.not_false, Bool.xor_self,
               Bool.false_eq_true, ↓reduceIte, hx2]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [w32_getLsbD_31_eq_decide, w32_sub_toNat_eq, hc2]
    exact decide_eq_false (by omega)
  · -- b30=false, b31=true, want=true => w31=true, W10 = 0xc0000408
    rw [hb30] at h30; rw [hb31] at h31
    have hmid : 2147483648 ≤ S_base.toNat ∧ S_base.toNat < 3221225472 := by
      have h1 : 2147483648 ≤ S_base.toNat := of_decide_eq_true h31.symm
      have h2 : ¬ (1073741824 ≤ S_base.toNat % 2147483648) := of_decide_eq_false h30.symm
      omega
    simp only [w10_anti_borrow, hb30, hb31, Bool.xor_self, Bool.false_xor, Bool.not_false,
               Bool.false_eq_true, ↓reduceIte, hx3]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [w32_getLsbD_31_eq_decide, w32_sub_toNat_eq, hc3]
    exact decide_eq_true (by omega)
  · -- b30=true, b31=false, want=false => w31=false, W10 = 0x00010000
    rw [hb30] at h30; rw [hb31] at h31
    have hmid : 1073741824 ≤ S_base.toNat ∧ S_base.toNat < 2147483648 := by
      have h1 : ¬ (2147483648 ≤ S_base.toNat) := of_decide_eq_false h31.symm
      have h2 : 1073741824 ≤ S_base.toNat % 2147483648 := of_decide_eq_true h30.symm
      omega
    simp only [w10_anti_borrow, hb30, hb31, Bool.false_xor, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte, hx0]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [w32_getLsbD_31_eq_decide, w32_sub_toNat_eq, hc0]
    exact decide_eq_false (by omega)
  · -- b30=true, b31=false, want=true => w31=true, W10 = 0x80000408
    rw [hb30] at h30; rw [hb31] at h31
    have hmid : 1073741824 ≤ S_base.toNat ∧ S_base.toNat < 2147483648 := by
      have h1 : ¬ (2147483648 ≤ S_base.toNat) := of_decide_eq_false h31.symm
      have h2 : 1073741824 ≤ S_base.toNat % 2147483648 := of_decide_eq_true h30.symm
      omega
    simp only [w10_anti_borrow, hb30, hb31, Bool.false_xor, Bool.not_true, Bool.xor_false,
               ↓reduceIte, hx1]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [w32_getLsbD_31_eq_decide, w32_sub_toNat_eq, hc1]
    exact decide_eq_true (by omega)
  · -- b30=true, b31=true, want=false => w31=true, W10 = 0x80000408
    rw [hb30] at h30; rw [hb31] at h31
    have hhi : 3221225472 ≤ S_base.toNat := by
      have h1 : 2147483648 ≤ S_base.toNat := of_decide_eq_true h31.symm
      have h2 : 1073741824 ≤ S_base.toNat % 2147483648 := of_decide_eq_true h30.symm
      omega
    simp only [w10_anti_borrow, hb30, hb31, Bool.xor_false, Bool.not_true, ↓reduceIte, hx1]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [w32_getLsbD_31_eq_decide, w32_sub_toNat_eq, hc1]
    exact decide_eq_false (by omega)
  · -- b30=true, b31=true, want=true => w31=false, W10 = 0x00010000
    rw [hb30] at h30; rw [hb31] at h31
    have hhi : 3221225472 ≤ S_base.toNat := by
      have h1 : 2147483648 ≤ S_base.toNat := of_decide_eq_true h31.symm
      have h2 : 1073741824 ≤ S_base.toNat % 2147483648 := of_decide_eq_true h30.symm
      omega
    simp only [w10_anti_borrow, hb30, hb31, Bool.xor_self, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte, hx0]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [w32_getLsbD_31_eq_decide, w32_sub_toNat_eq, hc0]
    exact decide_eq_true (by omega)

-- ============================================================================
-- Theorem 5: Step-11 `zA10_11` Exact `dE[11]` & `dMaj11` Support Laws
-- ============================================================================

private theorem b31_step8_exact_diff_local
    (s : ShaState) (K8 w8L w8R : W32)
    (hw8 : w8R - w8L = 0x80000000#32) :
    let s8L := shaStep s K8 w8L
    let s8R := shaStep s K8 w8R
    s8R.e = s8L.e ^^^ 0x80000000#32 ∧
    s8R.a = s8L.a ^^^ 0x80000000#32 ∧
    s8R.b = s8L.b ∧ s8R.c = s8L.c ∧ s8R.d = s8L.d ∧
    s8R.f = s8L.f ∧ s8R.g = s8L.g ∧ s8R.h = s8L.h := by
  intro s8L s8R
  have hde : s8R.e - s8L.e = 0x80000000#32 := by
    dsimp only [s8L, s8R, shaStep]
    rw [w32_add_sub_add_left, w32_add_sub_add_left, hw8]
  have hda : s8R.a - s8L.a = 0x80000000#32 := by
    dsimp only [s8L, s8R, shaStep]
    rw [w32_add_sub_add_right, w32_add_sub_add_left, hw8]
  have he_xor : s8R.e = s8L.e ^^^ 0x80000000#32 := by
    rw [← b31_bit31_add_eq_xor, ← hde, w32_add_comm, w32_sub_add_cancel]
  have ha_xor : s8R.a = s8L.a ^^^ 0x80000000#32 := by
    rw [← b31_bit31_add_eq_xor, ← hda, w32_add_comm, w32_sub_add_cancel]
  exact ⟨he_xor, ha_xor, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem w32_and_3f_eq_zero_iff_mod64 (x : W32) :
    x &&& 0x3f#32 = 0#32 ↔ x.toNat % 64 = 0 := by
  have h2 : (x &&& 0x3f#32).toNat = x.toNat % 64 := by
    have h3f : (0x3f#32).toNat = 2 ^ 6 - 1 := by decide
    rw [BitVec.toNat_and, h3f, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [h2] at h1
    exact h1
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [h2, h]; rfl

private theorem sub_low6_zero_iff_xor_low6_zero (x y : W32) :
    (x - y) &&& 0x3f#32 = 0#32 ↔ (x ^^^ y) &&& 0x3f#32 = 0#32 := by
  have hsub_mod : (x - y) &&& 0x3f#32 = 0#32 ↔ x.toNat % 64 = y.toNat % 64 := by
    rw [w32_and_3f_eq_zero_iff_mod64, w32_sub_toNat_eq]
    have hx : x.toNat < 4294967296 := by rw [← pow2_32]; exact x.isLt
    have hy : y.toNat < 4294967296 := by rw [← pow2_32]; exact y.isLt
    omega
  rw [hsub_mod]
  constructor
  · intro hmod
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt6 : i < 6
    · have hidx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (0x3f#32).getLsbD 0 = true by decide, Bool.and_true, BitVec.getLsbD_xor,
            w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod]
        have heq : (x.toNat / 1) % 2 = (y.toNat / 1) % 2 := by omega
        change (decide ((x.toNat / 1) % 2 = 1) ^^ decide ((y.toNat / 1) % 2 = 1)) = false
        rw [heq]; cases decide ((y.toNat / 1) % 2 = 1) <;> rfl
      · rw [show (0x3f#32).getLsbD 1 = true by decide, Bool.and_true, BitVec.getLsbD_xor,
            w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod]
        have heq : (x.toNat / 2) % 2 = (y.toNat / 2) % 2 := by omega
        change (decide ((x.toNat / 2) % 2 = 1) ^^ decide ((y.toNat / 2) % 2 = 1)) = false
        rw [heq]; cases decide ((y.toNat / 2) % 2 = 1) <;> rfl
      · rw [show (0x3f#32).getLsbD 2 = true by decide, Bool.and_true, BitVec.getLsbD_xor,
            w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod]
        have heq : (x.toNat / 4) % 2 = (y.toNat / 4) % 2 := by omega
        change (decide ((x.toNat / 4) % 2 = 1) ^^ decide ((y.toNat / 4) % 2 = 1)) = false
        rw [heq]; cases decide ((y.toNat / 4) % 2 = 1) <;> rfl
      · rw [show (0x3f#32).getLsbD 3 = true by decide, Bool.and_true, BitVec.getLsbD_xor,
            w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod]
        have heq : (x.toNat / 8) % 2 = (y.toNat / 8) % 2 := by omega
        change (decide ((x.toNat / 8) % 2 = 1) ^^ decide ((y.toNat / 8) % 2 = 1)) = false
        rw [heq]; cases decide ((y.toNat / 8) % 2 = 1) <;> rfl
      · rw [show (0x3f#32).getLsbD 4 = true by decide, Bool.and_true, BitVec.getLsbD_xor,
            w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod]
        have heq : (x.toNat / 16) % 2 = (y.toNat / 16) % 2 := by omega
        change (decide ((x.toNat / 16) % 2 = 1) ^^ decide ((y.toNat / 16) % 2 = 1)) = false
        rw [heq]; cases decide ((y.toNat / 16) % 2 = 1) <;> rfl
      · rw [show (0x3f#32).getLsbD 5 = true by decide, Bool.and_true, BitVec.getLsbD_xor,
            w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod]
        have heq : (x.toNat / 32) % 2 = (y.toNat / 32) % 2 := by omega
        change (decide ((x.toNat / 32) % 2 = 1) ^^ decide ((y.toNat / 32) % 2 = 1)) = false
        rw [heq]; cases decide ((y.toNat / 32) % 2 = 1) <;> rfl
    · have hmask : (0x3f#32).getLsbD i = false := by
        rw [w32_getLsbD_iff_div_mod]
        have hle : 64 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 6 ≤ i by omega)
          simpa using this
        have hdiv : (0x3f#32).toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by change 63 < 2 ^ i; omega)
        rw [hdiv]; rfl
      rw [hmask, Bool.and_false]
  · intro hxor
    have hbit : ∀ k, k < 6 → (x.toNat / 2 ^ k) % 2 = (y.toNat / 2 ^ k) % 2 := by
      intro k hk
      have h1 := congrArg (fun u => u.getLsbD k) hxor
      have hm : (0x3f#32).getLsbD k = true := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm, Bool.and_true, BitVec.getLsbD_xor,
          w32_getLsbD_iff_div_mod, w32_getLsbD_iff_div_mod] at h1
      have hx : (x.toNat / 2 ^ k) % 2 = 0 ∨ (x.toNat / 2 ^ k) % 2 = 1 := by omega
      have hy : (y.toNat / 2 ^ k) % 2 = 0 ∨ (y.toNat / 2 ^ k) % 2 = 1 := by omega
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at h1 ⊢ <;>
      first | rfl | exact Bool.noConfusion h1
    have b0 := hbit 0 (by decide)
    have b1 := hbit 1 (by decide)
    have b2 := hbit 2 (by decide)
    have b3 := hbit 3 (by decide)
    have b4 := hbit 4 (by decide)
    have b5 := hbit 5 (by decide)
    omega

private theorem maj32_xor_support_mask (a yR yL zR zL : W32) :
    (maj32 a yR zR ^^^ maj32 a yL zL) &&& (~~~((yR ^^^ yL) ||| (zR ^^^ zL))) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [maj32, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
             BitVec.getLsbD_xor, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases yR.getLsbD i <;> cases yL.getLsbD i <;>
  cases zR.getLsbD i <;> cases zL.getLsbD i <;> rfl

private theorem neg_low6_zero (x : W32) (h : x &&& 0x3f#32 = 0#32) :
    (-x) &&& 0x3f#32 = 0#32 := by
  rw [w32_and_3f_eq_zero_iff_mod64] at h ⊢
  rw [BitVec.toNat_neg, pow2_32]
  have hx : x.toNat < 4294967296 := by rw [← pow2_32]; exact x.isLt
  omega

private theorem step9_a9_diff_aux (s8L s8R : ShaState) (K9 w9L w9R : W32)
    (he8 : s8R.e = s8L.e ^^^ 0x80000000#32)
    (ha8 : s8R.a = s8L.a ^^^ 0x80000000#32)
    (hb8 : s8R.b = s8L.b) (hc8 : s8R.c = s8L.c)
    (hf8 : s8R.f = s8L.f) (hg8 : s8R.g = s8L.g) (hh8 : s8R.h = s8L.h)
    (hw9 : w9R - w9L = 0xef002000#32) :
    (shaStep s8R K9 w9R).a - (shaStep s8L K9 w9L).a =
      (S1 (s8L.e ^^^ 0x80000000#32) - S1 s8L.e) +
      (ch32 (s8L.e ^^^ 0x80000000#32) s8L.f s8L.g - ch32 s8L.e s8L.f s8L.g) +
      0xef002000#32 +
      ((S0 (s8L.a ^^^ 0x80000000#32) - S0 s8L.a) +
       (maj32 (s8L.a ^^^ 0x80000000#32) s8L.b s8L.c - maj32 s8L.a s8L.b s8L.c)) := by
  rw [shaStep_a, shaStep_a, he8, ha8, hb8, hc8, hf8, hg8, hh8]
  rw [w32_sub_add_sub, w32_sub_add_sub, hw9, w32_add_sub_add_right,
      w32_sub_add_sub, w32_add_sub_add_left, w32_sub_add_sub]

private theorem step9_a9_low6_zero
    (s : ShaState) (K8 K9 w8L w8R w9L w9R : W32)
    (hw8 : w8R - w8L = 0x80000000#32)
    (hw9 : w9R - w9L = 0xef002000#32) :
    let s9L := shaStep (shaStep s K8 w8L) K9 w9L
    let s9R := shaStep (shaStep s K8 w8R) K9 w9R
    (s9R.a ^^^ s9L.a) &&& 0x3f#32 = 0#32 := by
  intro s9L s9R
  rw [← sub_low6_zero_iff_xor_low6_zero]
  have h8 := b31_step8_exact_diff_local s K8 w8L w8R hw8
  rcases h8 with ⟨he8, ha8, hb8, hc8, _, hf8, hg8, hh8⟩
  let s8L := shaStep s K8 w8L
  have hA9_diff := step9_a9_diff_aux (shaStep s K8 w8L) (shaStep s K8 w8R) K9 w9L w9R
    he8 ha8 hb8 hc8 hf8 hg8 hh8 hw9
  change (shaStep (shaStep s K8 w8R) K9 w9R).a - (shaStep (shaStep s K8 w8L) K9 w9L).a = _ at hA9_diff
  dsimp only [s9L, s9R]
  rw [hA9_diff, step9_s1_exact, step9_ch_exact, step9_s0_exact, step9_maj_exact]
  rw [w32_and_3f_eq_zero_iff_mod64]
  have hmod_add : ∀ a b : W32, a.toNat % 64 = 0 → b.toNat % 64 = 0 → (a + b).toNat % 64 = 0 := by
    intro a b ha hb
    rw [BitVec.toNat_add, pow2_32]
    omega
  have m_s1 :
      ((if (S1 s8L.e).getLsbD 25 then -(1#32 <<< 25) else (1#32 <<< 25)) +
       (if (S1 s8L.e).getLsbD 20 then -(1#32 <<< 20) else (1#32 <<< 20)) +
       (if (S1 s8L.e).getLsbD 6  then -(1#32 <<< 6)  else (1#32 <<< 6))).toNat % 64 = 0 := by
    cases (S1 s8L.e).getLsbD 25 <;> cases (S1 s8L.e).getLsbD 20 <;> cases (S1 s8L.e).getLsbD 6 <;> decide
  have m_ch :
      (if (s8L.f.getLsbD 31 ^^ s8L.g.getLsbD 31) then 0x80000000#32 else 0#32).toNat % 64 = 0 := by
    cases (s8L.f.getLsbD 31 ^^ s8L.g.getLsbD 31) <;> decide
  have m_w9 : (0xef002000#32).toNat % 64 = 0 := by decide
  have m_s0 :
      ((if (S0 s8L.a).getLsbD 29 then -(1#32 <<< 29) else (1#32 <<< 29)) +
       (if (S0 s8L.a).getLsbD 18 then -(1#32 <<< 18) else (1#32 <<< 18)) +
       (if (S0 s8L.a).getLsbD 9  then -(1#32 <<< 9)  else (1#32 <<< 9))).toNat % 64 = 0 := by
    cases (S0 s8L.a).getLsbD 29 <;> cases (S0 s8L.a).getLsbD 18 <;> cases (S0 s8L.a).getLsbD 9 <;> decide
  have m_mj :
      (if (s8L.b.getLsbD 31 ^^ s8L.c.getLsbD 31) then 0x80000000#32 else 0#32).toNat % 64 = 0 := by
    cases (s8L.b.getLsbD 31 ^^ s8L.c.getLsbD 31) <;> decide
  exact hmod_add _ _ (hmod_add _ _ (hmod_add _ _ m_s1 m_ch) m_w9) (hmod_add _ _ m_s0 m_mj)

/--
**Theorem 5 (`b31_step11_zA10_11_dE11_support`)**:
Whenever `dA[10] = 0` (`s10R.a = s10L.a`) and `dA[11] = 0` (`s11R.a = s11L.a`) on `b = 31`
(`dW8 = 0x80000000`, `dW9 = 0xef002000`):
  1. Exact modular identity:
       `s11R.e - s11L.e = -(maj32 s10L.a s9R.a s8R.a - maj32 s10L.a s9L.a s8L.a)`
  2. Universal low-6-bit vanishing (for ALL `b = 31` executions with `dA[10] = dA[11] = 0`):
       `(s11R.e - s11L.e) &&& 0x3f = 0` AND `(s11R.e ^^^ s11L.e) &&& 0x3f = 0`
     (so `EL[11][0..5] = ER[11][0..5]` unconditionally!)
  3. On `Wild11 S12` (`s9R.a ^^^ s9L.a = 0x110c2240`):
     `dMaj11 := maj32 s10L.a s9R.a s8R.a ^^^ maj32 s10L.a s9L.a s8L.a` vanishes outside
     `0x910c2240`, i.e. `dMaj11 &&& (~~~0x910c2240#32) = 0#32`, and every nonzero bit `i < 32`
     of `dMaj11` lies in `[31, 28, 24, 19, 18, 13, 9, 6]` (24 shared bits of `Maj_11`!).
-/
theorem b31_step11_zA10_11_dE11_support
    (s : ShaState) (K8 K9 K10 K11 w8L w8R w9L w9R w10L w10R w11L w11R : W32)
    (hw8 : w8R - w8L = 0x80000000#32)
    (hw9 : w9R - w9L = 0xef002000#32)
    (hA10 : (shaStep (shaStep (shaStep s K8 w8R) K9 w9R) K10 w10R).a =
            (shaStep (shaStep (shaStep s K8 w8L) K9 w9L) K10 w10L).a)
    (hA11 : (shaStep (shaStep (shaStep (shaStep s K8 w8R) K9 w9R) K10 w10R) K11 w11R).a =
            (shaStep (shaStep (shaStep (shaStep s K8 w8L) K9 w9L) K10 w10L) K11 w11L).a) :
    let s8L  := shaStep s K8 w8L
    let s8R  := shaStep s K8 w8R
    let s9L  := shaStep s8L K9 w9L
    let s9R  := shaStep s8R K9 w9R
    let s10L := shaStep s9L K10 w10L
    let s10R := shaStep s9R K10 w10R
    let s11L := shaStep s10L K11 w11L
    let s11R := shaStep s10R K11 w11R
    let dMaj11 := maj32 s10L.a s9R.a s8R.a ^^^ maj32 s10L.a s9L.a s8L.a
    (s11R.e - s11L.e = -(maj32 s10L.a s9R.a s8R.a - maj32 s10L.a s9L.a s8L.a)) ∧
    ((s11R.e - s11L.e) &&& 0x3f#32 = 0#32) ∧
    ((s11R.e ^^^ s11L.e) &&& 0x3f#32 = 0#32) ∧
    (s9R.a ^^^ s9L.a = 0x110c2240#32 →
      dMaj11 &&& (~~~0x910c2240#32) = 0#32 ∧
      ∀ i : Nat, i < 32 → dMaj11.getLsbD i = true → i ∈ [31, 28, 24, 19, 18, 13, 9, 6]) := by
  intro s8L s8R s9L s9R s10L s10R s11L s11R dMaj11
  have h8 := b31_step8_exact_diff_local s K8 w8L w8R hw8
  rcases h8 with ⟨_, ha8, hb8, _, _, _, _, _⟩
  -- Step 11 AE identity: A11 + A7 = E11 + S0(A10) + Maj(A10, A9, A8)
  have hAE_L : s11L.a + s.a = s11L.e + (S0 s10L.a + maj32 s10L.a s9L.a s8L.a) := by
    dsimp only [s11L, s10L, s9L, s8L, shaStep]
    ac_rfl
  have hAE_R : s11R.a + s.a = s11R.e + (S0 s10R.a + maj32 s10R.a s9R.a s8R.a) := by
    dsimp only [s11R, s10R, s9R, s8R, shaStep]
    ac_rfl
  have hE11_eq : s11R.e - s11L.e = -(maj32 s10L.a s9R.a s8R.a - maj32 s10L.a s9L.a s8L.a) := by
    have hdiff : (s11R.a + s.a) - (s11L.a + s.a) = 0#32 := by
      rw [hA11, BitVec.sub_self]
    rw [hAE_R, hAE_L, hA10, w32_sub_add_sub, w32_add_sub_add_left] at hdiff
    have h1 := congrArg (· - (maj32 s10L.a s9R.a s8R.a - maj32 s10L.a s9L.a s8L.a)) hdiff
    rw [w32_add_sub_cancel_right] at h1
    rw [h1, w32_sub_eq, BitVec.zero_add]
  -- Universal low-6-bit vanishing of dMaj11 and dE11
  have hA9_lo6 : (s9R.a ^^^ s9L.a) &&& 0x3f#32 = 0#32 :=
    step9_a9_low6_zero s K8 K9 w8L w8R w9L w9R hw8 hw9
  have hA8_xor : s8R.a ^^^ s8L.a = 0x80000000#32 := by
    rw [ha8, BitVec.xor_comm s8L.a, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hMaj_xor_lo6 : dMaj11 &&& 0x3f#32 = 0#32 := by
    have hsup := maj32_xor_support_mask s10L.a s9R.a s9L.a s8R.a s8L.a
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt6 : i < 6
    · have hA9_i : (s9R.a ^^^ s9L.a).getLsbD i = false := by
        have h1 := congrArg (fun u => u.getLsbD i) hA9_lo6
        have hm : (0x3f#32).getLsbD i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm, Bool.and_true] at h1
        exact h1
      have hA8_i : (s8R.a ^^^ s8L.a).getLsbD i = false := by
        rw [hA8_xor, bit31_const_getLsbD i hi, decide_eq_false (by omega)]
      have hsup_i := congrArg (fun u => u.getLsbD i) hsup
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_zero,
                 hi, decide_true, hA9_i, hA8_i, Bool.or_false,
                 Bool.not_false, Bool.and_true] at hsup_i
      change dMaj11.getLsbD i = false at hsup_i
      rw [hsup_i, Bool.false_and]
    · have hmask : (0x3f#32).getLsbD i = false := by
        rw [w32_getLsbD_iff_div_mod]
        have hle : 64 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 6 ≤ i by omega)
          simpa using this
        have hdiv : (0x3f#32).toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by change 63 < 2 ^ i; omega)
        rw [hdiv]; rfl
      rw [hmask, Bool.and_false]
  have hMaj_sub_lo6 : (maj32 s10L.a s9R.a s8R.a - maj32 s10L.a s9L.a s8L.a) &&& 0x3f#32 = 0#32 :=
    (sub_low6_zero_iff_xor_low6_zero _ _).2 hMaj_xor_lo6
  have hE11_sub_lo6 : (s11R.e - s11L.e) &&& 0x3f#32 = 0#32 := by
    rw [hE11_eq]
    exact neg_low6_zero _ hMaj_sub_lo6
  have hE11_xor_lo6 : (s11R.e ^^^ s11L.e) &&& 0x3f#32 = 0#32 :=
    (sub_low6_zero_iff_xor_low6_zero _ _).1 hE11_sub_lo6
  refine ⟨hE11_eq, hE11_sub_lo6, hE11_xor_lo6, ?_⟩
  -- Wild11 S12 specialization: xA9 = 0x110c2240 => dMaj11 support subset of {31,28,24,19,18,13,9,6}
  intro hxA9
  have hmask : dMaj11 &&& (~~~0x910c2240#32) = 0#32 := by
    have hsup := maj32_xor_support_mask s10L.a s9R.a s9L.a s8R.a s8L.a
    rw [hxA9, hA8_xor] at hsup
    have hor : (0x110c2240#32 ||| 0x80000000#32) = 0x910c2240#32 := by decide
    rw [hor] at hsup
    exact hsup
  refine ⟨hmask, ?_⟩
  intro i hi hbit
  have h1 := congrArg (fun u => u.getLsbD i) hmask
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hbit, Bool.true_and,
      BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and] at h1
  have hpos : (0x910c2240#32).getLsbD i = true := by
    cases hc : (0x910c2240#32).getLsbD i
    · rw [hc] at h1; exact Bool.noConfusion h1
    · rfl
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
                i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
                i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (exfalso; exact absurd hpos (by decide)) | decide

-- ============================================================================
-- Axiom Audit on EVERY Public Theorem
-- ============================================================================

#print axioms b31_step8_9_bijective_elimination
#print axioms b31_step8_9_bijective_elimination_8bit_parity
#print axioms b31_step12_a8_e8_cancel
#print axioms b31_s89elim_w8_w9_schedule_exact
#print axioms b31_step10_w10_e6_elimination
#print axioms b31_step11_zA10_11_dE11_support

end Wild13Step89BijectiveElim
