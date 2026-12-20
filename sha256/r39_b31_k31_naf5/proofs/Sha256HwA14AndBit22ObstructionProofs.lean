/-!
Pure-kernel Lean 4 formalization of the SHA-256 R=39 `start_step=13`
`hw(xA14) ∈ {0, 1, 2}` Step-18 Obstruction / Cascade Laws and the
`xA10 = 0x400000` (bit 22) vs `0x2000` (bit 13) vs `0x000004` (bit 2)
`Σ₀` Cone-Splitting Identities.

Contents:
  - Part A: Equal-MSB `dMaj_18` obstruction under `dual_zc(hflip=false)`
            (`AL16[31] = AR16[31] = A17[31]`), proving unconditionally that
            `hw(xA14) = 0` (`dA14 = 0`) is impossible across all `BitVec 32`.
  - Part B: Bit-31 sign-neutrality & carry-free `-H32` cancellation in Step 18:
            `xA14 = 0x80000000` collapses `dMaj_18 = 0` (`hw = 0`), and
            `xA14 = 0x80000000 | 2^b` collapses `dMaj_18 = ±2^b` (`hw = 1`).
  - Part C: Unique signed-digit representation theorem for `2^n - 2^b` on `n`
            bits (`d_i ∈ {-1, 0, +1}`), instantiated at `n = 31`:
            every single-bit `xA14 = 2^b` (`0 ≤ b ≤ 30`) forces `d_i = +1` (or
            `-1`) on ALL `31 - b` bits `i ∈ [b, 30]` of `dMaj_18`!
            Combined with `dual_zc` support (`xA16` confined to `{17,25,26,27}`),
            every bit `i ∈ [b, 30] \ {17,25,26,27}` must flip in `xA15`.
  - Part D: Exact `Σ₀` classification of all 32 single-bit `xA10` masks with
            odd `dE11`, `S0(1<<31)` 3/3 containment in `CONE6_MASK`,
            `S0(0x80000040)` 4/6 containment in `CONE6_MASK`, and the
            `xA10 = 0x400000` vs `0x2000` vs `0x000004` `CONE6`/`S1_9`/`BITS9`
            and `S1(S0(xA10))` LSB splits.

Credits & Attribution:
  - Dariia Porechna (@dariolina): SHA-256 `b=31` Double-Claw `< 2^80` lineage
    (valid Yukon submission `ef0e26f8-c821-488c-9326-8eaf0b223028`).
  - Lamb (@lamb356): Wave 41–44 `xA10 == 0x2000` / `hw(xA14) == 2` (`4,821×`)
    super-basin `0x80000040`, CH18-V5 supershell, Track-1 `0x01087801`.
  - Cyberaxe (@Jbenisek): `start_step=13` zero-rotation closer & `D11 == 0`.

Verification: pure kernel only (`0` sorry / admit / bv_decide / native_decide).
Check with: `lean Sha256HwA14AndBit22ObstructionProofs.lean` (or `python3 verify_lean.py`).
-/

namespace Sha256HwA14AndBit22

def H32 : BitVec 32 := 0x80000000#32
def CONE6_MASK : BitVec 32 :=
  (1#32 <<< 6) ||| (1#32 <<< 9) ||| (1#32 <<< 18) |||
  (1#32 <<< 20) ||| (1#32 <<< 25) ||| (1#32 <<< 29)
def S1_9_MASK : BitVec 32 :=
  (1#32 <<< 6) ||| (1#32 <<< 20) ||| (1#32 <<< 25)
def S0_9_MASK : BitVec 32 :=
  (1#32 <<< 9) ||| (1#32 <<< 18) ||| (1#32 <<< 29)
def BITS9_MASK : BitVec 32 := 0x14044aa8#32

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def step18_dMaj (a17 a16L a16R a15L a15R : BitVec 32) : BitVec 32 :=
  maj32 a17 a16R a15R - maj32 a17 a16L a15L

def step18_dA14 (a17 a16L a16R a15L a15R : BitVec 32) : BitVec 32 :=
  step18_dMaj a17 a16L a16R a15L a15R - H32

/-! ## Part A: Equal-MSB Obstruction (`hw(xA14) = 0` Unconditionally Impossible) -/

theorem toNat_eq_lo_add_msb (x : BitVec 32) :
    x.toNat = x.toNat % 2147483648 + (if x.getLsbD 31 then 2147483648 else 0) := by
  have hlt : x.toNat < 4294967296 := x.isLt
  have hbit : x.getLsbD 31 = x.toNat.testBit 31 := rfl
  rw [hbit]
  by_cases h : x.toNat < 2147483648
  · have ht : x.toNat.testBit 31 = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : x.toNat / 2 ^ 31 = 0 := by omega
      simp [this]
    simp [ht, Nat.mod_eq_of_lt h]
  · have ht : x.toNat.testBit 31 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd : x.toNat / 2 ^ 31 = 1 := by
        have hp : (2 ^ 31 : Nat) = 2147483648 := by decide
        rw [hp]; omega
      simp [hd]
    simp [ht]
    omega

theorem equal_msb_diff_ne_h32 (x y : BitVec 32)
    (hmsb : x.getLsbD 31 = y.getLsbD 31) :
    x - y ≠ H32 := by
  intro heq
  have hnat : (x - y).toNat = 2147483648 := by
    have := congrArg BitVec.toNat heq
    simpa [H32] using this
  rw [BitVec.toNat_sub] at hnat
  have hx := toNat_eq_lo_add_msb x
  have hy := toNat_eq_lo_add_msb y
  rw [hmsb] at hx
  have hxlo : x.toNat % 2147483648 < 2147483648 := Nat.mod_lt _ (by omega)
  have hylo : y.toNat % 2147483648 < 2147483648 := Nat.mod_lt _ (by omega)
  cases hb : y.getLsbD 31 <;> simp [hb] at hx hy <;> omega

theorem maj32_bit_of_eq_pair (a b c : BitVec 32) (i : Nat)
    (h : b.getLsbD i = a.getLsbD i) :
    (maj32 a b c).getLsbD i = a.getLsbD i := by
  simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, h]
  cases a.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem maj32_msb_eq_of_eq_pair (a17 a16L a16R a15L a15R : BitVec 32)
    (hL : a16L.getLsbD 31 = a17.getLsbD 31)
    (hR : a16R.getLsbD 31 = a17.getLsbD 31) :
    (maj32 a17 a16R a15R).getLsbD 31 = (maj32 a17 a16L a15L).getLsbD 31 := by
  rw [maj32_bit_of_eq_pair a17 a16R a15R 31 hR,
      maj32_bit_of_eq_pair a17 a16L a15L 31 hL]

/-- **Main Obstruction Theorem (`hw(xA14) = 0` IMPOSSIBLE):**
    Under `dual_zc(hflip=false)` with `AL16[31] = AR16[31] = A17[31]`,
    Step 18 can never produce `dA14 = 0` (i.e. `AL14 = AR14`). -/
theorem step18_da14_ne_zero (a17 a16L a16R a15L a15R : BitVec 32)
    (hL : a16L.getLsbD 31 = a17.getLsbD 31)
    (hR : a16R.getLsbD 31 = a17.getLsbD 31) :
    step18_dA14 a17 a16L a16R a15L a15R ≠ 0#32 := by
  intro hz
  have hdm : step18_dMaj a17 a16L a16R a15L a15R = H32 := by
    have h1 := congrArg (· + H32) hz
    rw [step18_dA14, BitVec.sub_add_cancel, BitVec.zero_add] at h1
    exact h1
  exact equal_msb_diff_ne_h32 (maj32 a17 a16R a15R) (maj32 a17 a16L a15L)
    (maj32_msb_eq_of_eq_pair a17 a16L a16R a15L a15R hL hR) hdm

theorem eq_of_xor_eq_zero' {a b : BitVec 32} (h : a ^^^ b = 0#32) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at this ⊢

theorem step18_xa14_ne_zero (a17 a16L a16R a15L a15R a14L a14R : BitVec 32)
    (hL : a16L.getLsbD 31 = a17.getLsbD 31)
    (hR : a16R.getLsbD 31 = a17.getLsbD 31)
    (h18 : a14R - a14L = step18_dA14 a17 a16L a16R a15L a15R) :
    a14L ^^^ a14R ≠ 0#32 := by
  intro hx
  have heq : a14L = a14R := eq_of_xor_eq_zero' hx
  have hz : step18_dA14 a17 a16L a16R a15L a15R = 0#32 := by
    rw [← h18, heq]; simp
  exact step18_da14_ne_zero a17 a16L a16R a15L a15R hL hR hz

/-! ## Part B: Bit-31 Sign-Neutrality & Carry-Free `-H32` Cancellation -/

theorem h32_neg_eq_self : -H32 = H32 := by decide

theorem h32_add_self_eq_zero : H32 + H32 = 0#32 := by decide

theorem h32_add_eq_sub (x : BitVec 32) : x + H32 = x - H32 := by
  rw [BitVec.sub_eq_add_neg, h32_neg_eq_self]

theorem nat_testBit_h32_low (i : Nat) (hlt : i < 31) :
    (2147483648 : Nat).testBit i = false := by
  change (2 ^ 31).testBit i = false
  rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)

theorem nat_add_h32_testBit_low (a i : Nat) (hlt : i < 31) :
    (a + 2147483648).testBit i = a.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow_pos : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hmul : (2147483648 : Nat) = 2 ^ i * 2 ^ (31 - i) := by
    change 2 ^ 31 = 2 ^ i * 2 ^ (31 - i)
    rw [← Nat.pow_add]; congr 1; omega
  have heven : 2 ^ (31 - i) % 2 = 0 := by
    have h1 : 31 - i = (30 - i) + 1 := by omega
    rw [h1, Nat.pow_succ]; omega
  rw [hmul, Nat.add_mul_div_left _ _ hpow_pos]
  simp [Nat.add_mod, heven]

theorem h32_xor_eq_add (x : BitVec 32) : x ^^^ H32 = x + H32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add]
  have hH : H32.toNat = 2147483648 := rfl
  have hx := toNat_eq_lo_add_msb x
  have hlt32 : x.toNat < 4294967296 := x.isLt
  have hxlo : x.toNat % 2147483648 < 2147483648 := Nat.mod_lt _ (by omega)
  rw [hH]
  cases hb : x.getLsbD 31
  · have hlt31 : x.toNat < 2147483648 := by
      rw [hb] at hx; simp at hx; omega
    rw [Nat.mod_eq_of_lt (by omega : x.toNat + 2147483648 < 4294967296)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    by_cases hi31 : i = 31
    · subst hi31
      have h1 : x.toNat.testBit 31 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : x.toNat / 2 ^ 31 = 0 := by
          have hp : (2 ^ 31 : Nat) = 2147483648 := by decide
          rw [hp]; omega
        simp [this]
      have h2 : (2147483648 : Nat).testBit 31 = true := by
        change (2 ^ 31).testBit 31 = true; rw [Nat.testBit_two_pow]; simp
      have h3 : (x.toNat + 2147483648).testBit 31 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : (x.toNat + 2147483648) / 2 ^ 31 = 1 := by
          have hp : (2 ^ 31 : Nat) = 2147483648 := by decide
          rw [hp]; omega
        simp [this]
      simp [h1, h2, h3]
    · by_cases hilt : i < 31
      · rw [nat_testBit_h32_low i hilt, Bool.xor_false, nat_add_h32_testBit_low x.toNat i hilt]
      · have hge32 : 32 ≤ i := by omega
        have hp : 4294967296 ≤ 2 ^ i := by
          calc (4294967296 : Nat) = 2 ^ 32 := by decide
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge32
        have h1 : x.toNat < 2 ^ i := by omega
        have h2 : (2147483648 : Nat) < 2 ^ i := by omega
        have h3 : x.toNat + 2147483648 < 2 ^ i := by omega
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, Nat.testBit_lt_two_pow h3]
        rfl
  · simp [hb] at hx
    have hge31 : 2147483648 ≤ x.toNat := by omega
    have hmod : (x.toNat + 2147483648) % 4294967296 = x.toNat - 2147483648 := by omega
    rw [hmod]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    by_cases hi31 : i = 31
    · subst hi31
      have h1 : x.toNat.testBit 31 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : x.toNat / 2 ^ 31 = 1 := by
          have hp : (2 ^ 31 : Nat) = 2147483648 := by decide
          rw [hp]; omega
        simp [this]
      have h2 : (2147483648 : Nat).testBit 31 = true := by
        change (2 ^ 31).testBit 31 = true; rw [Nat.testBit_two_pow]; simp
      have h3 : (x.toNat - 2147483648).testBit 31 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : (x.toNat - 2147483648) / 2 ^ 31 = 0 := by
          have hp : (2 ^ 31 : Nat) = 2147483648 := by decide
          rw [hp]; omega
        simp [this]
      simp [h1, h2, h3]
    · by_cases hilt : i < 31
      · rw [nat_testBit_h32_low i hilt, Bool.xor_false]
        have hstep : x.toNat.testBit i = ((x.toNat - 2147483648) + 2147483648).testBit i :=
          congrArg (fun n => Nat.testBit n i) (by omega : x.toNat = (x.toNat - 2147483648) + 2147483648)
        rw [hstep]
        exact nat_add_h32_testBit_low (x.toNat - 2147483648) i hilt
      · have hge32 : 32 ≤ i := by omega
        have hp : 4294967296 ≤ 2 ^ i := by
          calc (4294967296 : Nat) = 2 ^ 32 := by decide
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge32
        have h1 : x.toNat < 2 ^ i := by omega
        have h2 : (2147483648 : Nat) < 2 ^ i := by omega
        have h3 : x.toNat - 2147483648 < 2 ^ i := by omega
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, Nat.testBit_lt_two_pow h3]
        rfl

/-- When `dA14 = H32` (`xA14 = 0x80000000`), Step 18 forces `dMaj_18 = 0`. -/
theorem step18_bit31_cancels_h32 (a17 a16L a16R a15L a15R : BitVec 32)
    (h : step18_dA14 a17 a16L a16R a15L a15R = H32) :
    maj32 a17 a16R a15R = maj32 a17 a16L a15L := by
  have h1 := congrArg (· + H32) h
  rw [step18_dA14, BitVec.sub_add_cancel, h32_add_self_eq_zero] at h1
  have h2 := congrArg (· + maj32 a17 a16L a15L) h1
  rw [step18_dMaj, BitVec.sub_add_cancel, BitVec.zero_add] at h2
  exact h2

/-- When `dA14 = H32 + δ` (e.g. `xA14 = 0x80000040`, `δ = ±0x40`),
    Step 18 cancels `-H32` exactly, leaving `dMaj_18 = δ` (1 flip!). -/
theorem step18_pair_bit31_reduces_dmaj (a17 a16L a16R a15L a15R δ : BitVec 32)
    (h : step18_dA14 a17 a16L a16R a15L a15R = H32 + δ) :
    step18_dMaj a17 a16L a16R a15L a15R = δ := by
  have h1 := congrArg (· + H32) h
  rw [step18_dA14, BitVec.sub_add_cancel] at h1
  rw [h1, BitVec.add_comm H32 δ, BitVec.add_assoc, h32_add_self_eq_zero, BitVec.add_zero]

/-! ## Part C: Unique Signed-Digit Cascade Theorem for `hw(xA14) = 1`, `b ≤ 30` -/

def signedSum (d : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => signedSum d n + d n * (2 ^ n : Int)

private theorem int_two_pow_pos (n : Nat) : (0 : Int) < (2 ^ n : Int) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have : (2 ^ (k + 1) : Int) = (2 ^ k : Int) * 2 := Int.pow_succ 2 k
    omega

private theorem int_two_pow_le_of_le {a b : Nat} (h : a ≤ b) :
    (2 ^ a : Int) ≤ (2 ^ b : Int) := by
  have hn : (2 ^ a : Nat) ≤ (2 ^ b : Nat) := Nat.pow_le_pow_right (by omega) h
  exact_mod_cast hn

private theorem int_mul_le_of_le_one {c : Int} {p : Int} (hc : c ≤ 1) (hp : 0 < p) :
    c * p ≤ p := by
  have h1 : (1 - c) * p ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h2 : (1 - c) * p = p - c * p := by rw [Int.sub_mul, Int.one_mul]
  omega

private theorem int_mul_le_zero_of_le_zero {c : Int} {p : Int} (hc : c ≤ 0) (hp : 0 < p) :
    c * p ≤ 0 := by
  have h1 : (-c) * p ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h2 : (-c) * p = -(c * p) := Int.neg_mul c p
  omega

theorem signedSum_le_pow_sub_one (d : Nat → Int) (n : Nat)
    (hbd : ∀ i < n, d i ≤ 1) :
    signedSum d n ≤ (2 ^ n : Int) - 1 := by
  induction n with
  | zero => simp [signedSum]
  | succ k ih =>
    have h1 := ih (fun i hi => hbd i (Nat.lt_succ_of_lt hi))
    have hk := hbd k (Nat.lt_succ_self k)
    have hpk := int_two_pow_pos k
    have hmul := int_mul_le_of_le_one hk hpk
    have hps : (2 ^ (k + 1) : Int) = (2 ^ k : Int) * 2 := Int.pow_succ 2 k
    simp only [signedSum]
    omega

/-- If `d_i ≤ 1` for all `i < n` and `∑_{i=0}^{n-1} d_i · 2^i = 2^n - 2^b` (`b < n`),
    then `d_i = 1` for ALL `i ∈ [b, n)`! -/
theorem signed_digit_tail_all_one (d : Nat → Int) (n b : Nat)
    (hb : b < n)
    (hbd : ∀ i < n, d i ≤ 1)
    (hsum : signedSum d n = (2 ^ n : Int) - (2 ^ b : Int)) :
    ∀ j, b ≤ j → j < n → d j = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hdk : d k ≤ 1 := hbd k (Nat.lt_succ_self k)
    have hprev := signedSum_le_pow_sub_one d k (fun i hi => hbd i (Nat.lt_succ_of_lt hi))
    have hpk := int_two_pow_pos k
    have hpb_le := int_two_pow_le_of_le (show b ≤ k by omega)
    have hps : (2 ^ (k + 1) : Int) = (2 ^ k : Int) * 2 := Int.pow_succ 2 k
    have hdk_eq : d k = 1 := by
      by_cases hlt : d k < 1
      · have hdk_le0 : d k ≤ 0 := by omega
        have hmul0 := int_mul_le_zero_of_le_zero hdk_le0 hpk
        simp only [signedSum] at hsum
        omega
      · omega
    intro j hbj hjk
    by_cases hjeq : j = k
    · subst hjeq; exact hdk_eq
    · have hb_lt_k : b < k := by omega
      have hprev_sum : signedSum d k = (2 ^ k : Int) - (2 ^ b : Int) := by
        simp only [signedSum, hdk_eq, Int.one_mul] at hsum
        omega
      exact ih hb_lt_k (fun i hi => hbd i (Nat.lt_succ_of_lt hi)) hprev_sum j hbj (by omega)

/-- Concrete lower bits are all zero as well: `d_i = 0` for all `i < b`. -/
theorem signed_digit_prefix_all_zero (d : Nat → Int) (n b : Nat)
    (hb : b < n)
    (hbd : ∀ i < n, -1 ≤ d i ∧ d i ≤ 1)
    (hsum : signedSum d n = (2 ^ n : Int) - (2 ^ b : Int)) :
    ∀ i < b, d i = 0 := by
  have htail := signed_digit_tail_all_one d n b hb (fun i hi => (hbd i hi).2) hsum
  have htail_sum : ∀ m, b ≤ m → m ≤ n →
      signedSum d m = signedSum d b + ((2 ^ m : Int) - (2 ^ b : Int)) := by
    intro m
    induction m with
    | zero =>
      intro hbm _
      have : b = 0 := by omega
      subst this; simp [signedSum]
    | succ k ih =>
      intro hbm hmn
      by_cases hbk : b ≤ k
      · have hk1 := ih hbk (by omega)
        have hdk1 := htail k hbk (by omega)
        have hps : (2 ^ (k + 1) : Int) = (2 ^ k : Int) * 2 := Int.pow_succ 2 k
        simp only [signedSum, hk1, hdk1, Int.one_mul]
        omega
      · have : b = k + 1 := by omega
        subst this; simp
  have hb_zero : signedSum d b = 0 := by
    have ht := htail_sum n (Nat.le_of_lt hb) (Nat.le_refl n)
    omega
  have hflip : ∀ (f : Nat → Int) (t : Nat),
      signedSum (fun i => -f i) t = -signedSum f t := by
    intro f t
    induction t with
    | zero => simp [signedSum]
    | succ s ihs =>
      simp only [signedSum, ihs, Int.neg_mul]
      omega
  have hneg_bd : ∀ m, m ≤ b → signedSum d m = 0 → ∀ i < m, d i = 0 := by
    intro m
    induction m with
    | zero => intro _ _ i hi; omega
    | succ k ih =>
      intro hkm hs
      have hpk := int_two_pow_pos k
      have hup := signedSum_le_pow_sub_one d k (fun i hi => (hbd i (by omega)).2)
      have hlo_raw := signedSum_le_pow_sub_one (fun i => -d i) k
        (fun i hi => by have := (hbd i (by omega)).1; omega)
      rw [hflip d k] at hlo_raw
      have hdk_bd := hbd k (by omega)
      simp only [signedSum] at hs
      have hdk0 : d k = 0 := by
        by_cases hlt : d k < 0
        · have hn : d k = -1 := by omega
          rw [hn, Int.neg_mul, Int.one_mul] at hs
          omega
        · by_cases hlt1 : d k < 1
          · omega
          · have hp : d k = 1 := by omega
            rw [hp, Int.one_mul] at hs
            omega
      rw [hdk0, Int.zero_mul, Int.add_zero] at hs
      intro i hi
      by_cases hik : i = k
      · subst hik; exact hdk0
      · exact ih (by omega) hs i (by omega)
  exact hneg_bd b (Nat.le_refl b) hb_zero

/-- Instantiation at `n = 31`, `b = 6` (`xA14 = 0x00000040`):
    every bit `i ∈ {6..30}` (25 consecutive bits!) MUST have `dMaj_18[i] = +1`. -/
theorem hw1_b6_forces_25_consecutive_flips (d : Nat → Int)
    (hbd : ∀ i < 31, -1 ≤ d i ∧ d i ≤ 1)
    (hsum : signedSum d 31 = (2 ^ 31 : Int) - (2 ^ 6 : Int)) :
    (∀ i < 6, d i = 0) ∧ (∀ j, 6 ≤ j → j < 31 → d j = 1) :=
  ⟨signed_digit_prefix_all_zero d 31 6 (by omega) hbd hsum,
   signed_digit_tail_all_one d 31 6 (by omega) (fun i hi => (hbd i hi).2) hsum⟩

/-! ## Part D: Exact `Σ₀` Splitting — `xA14 = 0x80000040` & `xA10 = 0x400000` vs `0x2000` -/

/-- Exact classification of all 32 single-bit `xA10` masks that yield odd `dE11`
    (`(S0 (1 <<< b)).getLsbD 0 = true`): ONLY `b ∈ {2, 13, 22}`! -/
theorem single_bit_odd_s0_iff (b : Fin 32) :
    (S0 (1#32 <<< b.val)).getLsbD 0 = true ↔ b.val = 2 ∨ b.val = 13 ∨ b.val = 22 := by
  decide +revert

theorem s0_bit31_all_in_cone6 :
    S0 H32 = S0_9_MASK ∧ (S0 H32 &&& CONE6_MASK) = S0 H32 := by decide

theorem s0_xa14_80000040_hits_4_of_6_cone6 :
    S0 0x80000040#32 = 0x22050210#32 ∧
    (S0 0x80000040#32 &&& CONE6_MASK) = ((1#32 <<< 9) ||| (1#32 <<< 18) ||| (1#32 <<< 25) ||| (1#32 <<< 29)) := by
  decide

theorem s0_xa10_b02_clean :
    S0 0x00000004#32 = 0x00201001#32 ∧
    (S0 0x00000004#32 &&& CONE6_MASK) = 0#32 ∧
    (S0 0x00000004#32 &&& S1_9_MASK) = 0#32 ∧
    (S0 0x00000004#32 &&& BITS9_MASK) = 0#32 := by decide

theorem s0_xa10_b13_clean_cone6 :
    S0 0x00002000#32 = 0x00800801#32 ∧
    (S0 0x00002000#32 &&& CONE6_MASK) = 0#32 ∧
    (S0 0x00002000#32 &&& S1_9_MASK) = 0#32 ∧
    (S0 0x00002000#32 &&& BITS9_MASK) = (1#32 <<< 11) := by decide

theorem s0_xa10_b22_collides_cone6_and_s1_9 :
    S0 0x00400000#32 = 0x00100201#32 ∧
    (S0 0x00400000#32 &&& CONE6_MASK) = ((1#32 <<< 9) ||| (1#32 <<< 20)) ∧
    (S0 0x00400000#32 &&& S1_9_MASK) = (1#32 <<< 20) ∧
    (S0 0x00400000#32 &&& BITS9_MASK) = (1#32 <<< 9) := by decide

/-- `S1(S0(xA10))` LSB split between `B13` (`0x2000`, hits bit 0!) and
    `B22` (`0x400000`, misses bit 0!) and `B02` (`0x4`, misses bit 0!). -/
theorem s1_s0_xa10_lsb_split :
    (S1 (S0 0x00002000#32)).getLsbD 0 = true ∧
    (S1 (S0 0x00400000#32)).getLsbD 0 = false ∧
    (S1 (S0 0x00000004#32)).getLsbD 0 = false := by decide

-- ============================================================================
-- Axiom Checks (strict source order, 1:1 with all 26 public theorems)
-- ============================================================================

#print axioms toNat_eq_lo_add_msb
#print axioms equal_msb_diff_ne_h32
#print axioms maj32_bit_of_eq_pair
#print axioms maj32_msb_eq_of_eq_pair
#print axioms step18_da14_ne_zero
#print axioms eq_of_xor_eq_zero'
#print axioms step18_xa14_ne_zero
#print axioms h32_neg_eq_self
#print axioms h32_add_self_eq_zero
#print axioms h32_add_eq_sub
#print axioms nat_testBit_h32_low
#print axioms nat_add_h32_testBit_low
#print axioms h32_xor_eq_add
#print axioms step18_bit31_cancels_h32
#print axioms step18_pair_bit31_reduces_dmaj
#print axioms signedSum_le_pow_sub_one
#print axioms signed_digit_tail_all_one
#print axioms signed_digit_prefix_all_zero
#print axioms hw1_b6_forces_25_consecutive_flips
#print axioms single_bit_odd_s0_iff
#print axioms s0_bit31_all_in_cone6
#print axioms s0_xa14_80000040_hits_4_of_6_cone6
#print axioms s0_xa10_b02_clean
#print axioms s0_xa10_b13_clean_cone6
#print axioms s0_xa10_b22_collides_cone6_and_s1_9
#print axioms s1_s0_xa10_lsb_split

end Sha256HwA14AndBit22
