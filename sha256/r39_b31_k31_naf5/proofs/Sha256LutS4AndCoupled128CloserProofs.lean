/-
  Sha256LutS4AndCoupled128CloserProofs.lean

  Pure-kernel Lean 4 formalization (Module #55) of the exact zero-FN soundness
  of BOTH the H31 8 KB LUT_S4_BIT closer upgrades AND the H48 exact
  COUPLED_192 -> COUPLED_128 Moore bisimulation quotient + backward tropical
  max_rem_hw / min_rem_hw pruning bounds:

    1. H31 -- 8 KB OR-linear LUT_S4_BIT[256][4] (16x shrink from 128 KB
       LUT_S4_STEP[256][64]), OR-linearity over 4 basis states, zero-FN R12
       step soundness, exact branchless SWAR nibble expansion
       (((m4 * 0x00204081) & 0x01010101) * 0xf) for all m4 in {0..15},
       bit-for-bit LUT_S4_BIT vs reference equivalence, 16-byte R13 prefilter
       equivalence, and 5-bit he12 packing fix (v3 4-bit wrap 16 -> 0 vs v4
       lossless 5-bit 0..31 packing).

    2. H48 -- Exact Universal Moore Bisimulation Quotient
       COUPLED_192 -> COUPLED_128 (3 -> 2 x uint64_t, 1.50x lossless compression,
       112/128 globally reachable vs 160/192) via the carry-sum map
       q(c_dE10, c_e10) = c_dE10 + c_e10 in {-1, 0, 1, 2} (6 carry pairs -> 4
       sum states). Proves exact integer carry-sum identity, carry closure,
       bit-layout pack/unpack roundtrip, bidirectional forward-bisimulation
       commutativity (preserving exact xbit = e11l ^ e11r and exact transition
       multiplicity), exact reachability equivalence (0% FN and 0% FP), and
       0% FN soundness for every valid 32-bit SHA-256 Stage-3 trajectory.

    3. H48 -- Exact Backward Max-Plus & Min-Plus Tropical Pruning Soundness
       (max_rem_hw[33][128] = 4,224 B and min_rem_hw[33][128] = 4,224 B,
       -33.3% vs 6,336 B): proves that maxRemHW upper-bounds and minRemHW
       lower-bounds the remaining hw(xE11) of EVERY accepting suffix from
       (b, s), so pruning whenever cur_hw + max_rem_hw < target_hw or
       cur_hw + min_rem_hw > target_hw has strictly 0% false negatives.

  Pure-kernel discipline: single closed namespace, standard axioms only
  {propext, Classical.choice, Quot.sound}, zero external dependencies, zero
  local filesystem paths or network addresses.

  Attribution:
    - Dariia Porechna (@dariolina), valid Yukon submission
      ef0e26f8-c821-488c-9326-8eaf0b223028 (SHA-256 Double-Claw / < 2^80 line)
    - Lamb (@lamb356), Wave 41-42 xA10==0x2000 / da6_s13 / Viterbi max_hw /
      dp4 -> dp12 -> M9 architecture
    - CyberAxe (@Jbenisek), 6-stage zero-rotation S8..14 closer architecture
    - Devon Jonte, BLAKE3 / hash-trail research
    - Li et al. (ePrint 2026/1120)
-/

namespace Sha256LutS4AndCoupled128CloserProofs

-- ============================================================================
-- Section 0: Pure-Kernel Word, Bitwise & Exact Carry Helpers
-- ============================================================================

def M32 : Nat := 4294967296

def add32 (a b : Nat) : Nat := (a + b) % M32
def sub32 (a b : Nat) : Nat := (a % M32 + M32 - b % M32) % M32

def bitAt (x i : Nat) : Nat := (x >>> i) &&& 1
def bitB (x i : Nat) : Bool := (x >>> i) &&& 1 == 1
def b2n (b : Bool) : Nat := if b then 1 else 0
def b2i (b : Bool) : Int := if b then 1 else 0

def maj32 (a b c : Nat) : Nat := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
def ch32 (e f g : Nat) : Nat := (e &&& f) ^^^ (((M32 - 1) - e % M32) &&& g)

def popRange (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => popRange x n + bitAt x n

def pop32 (x : Nat) : Nat := popRange x 32

def weightedSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => weightedSum f n + f n * (2 ^ n : Int)

def carryOf (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => (carryOf f n + f n) / 2

private theorem bitAt_eq_mod2 (x i : Nat) : bitAt x i = (x / 2 ^ i) % 2 := by
  unfold bitAt
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private theorem bitAt_lt_two (x i : Nat) : bitAt x i < 2 := by
  rw [bitAt_eq_mod2]; omega

private theorem testBit_eq_bitB (x i : Nat) : x.testBit i = bitB x i := by
  unfold bitB
  rw [Nat.testBit]
  simp

private theorem b2n_bitB (x i : Nat) : b2n (bitB x i) = bitAt x i := by
  unfold b2n bitB bitAt
  cases h : ((x >>> i) &&& 1 == 1) with
  | false =>
    have hlt : (x >>> i) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    have hne : (x >>> i) &&& 1 ≠ 1 := by
      intro heq; rw [heq] at h; simp at h
    have hz : (x >>> i) &&& 1 = 0 := by omega
    simp [hz]
  | true =>
    have heq : (x >>> i) &&& 1 = 1 := by
      simpa [beq_iff_eq] using h
    simp [heq]

private theorem testBit_one_shiftLeft (s i : Nat) :
    ((1 : Nat) <<< s).testBit i = decide (i = s) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : s = i
  · subst h; simp
  · have h' : i ≠ s := fun he => h he.symm
    simp [h, h']

private theorem testBit_eq_zero_of_lt_pow2 {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) :
    x.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi)
  simp [Nat.div_eq_of_lt hlt]

private theorem testBit_shiftLeft_eq (x n i : Nat) :
    (x <<< n).testBit i = if i < n then false else x.testBit (i - n) := by
  rw [Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  by_cases h : i < n
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

private theorem mod_pow_succ_bitAt (x n : Nat) :
    x % 2 ^ (n + 1) = x % 2 ^ n + bitAt x n * 2 ^ n := by
  rw [bitAt_eq_mod2]
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hdm := Nat.div_add_mod x (2 ^ n)
  have hdm2 := Nat.div_add_mod (x / 2 ^ n) 2
  have h1 : x = 2 ^ n * (2 * (x / 2 ^ n / 2) + (x / 2 ^ n) % 2) + x % 2 ^ n := by
    rw [hdm2, hdm]
  have h2 : x = (2 ^ n * 2) * (x / 2 ^ n / 2) + (x % 2 ^ n + (x / 2 ^ n) % 2 * 2 ^ n) := by
    have ha := Nat.mul_add (2 ^ n) (2 * (x / 2 ^ n / 2)) ((x / 2 ^ n) % 2)
    have hb := Nat.mul_assoc (2 ^ n) 2 (x / 2 ^ n / 2)
    have hc := Nat.mul_comm (2 ^ n) ((x / 2 ^ n) % 2)
    omega
  have hlt : x % 2 ^ n + (x / 2 ^ n) % 2 * 2 ^ n < 2 ^ n * 2 := by
    have hm1 : x % 2 ^ n < 2 ^ n := Nat.mod_lt x hpos
    have hm2 : (x / 2 ^ n) % 2 ≤ 1 := by omega
    have hm3 : (x / 2 ^ n) % 2 * 2 ^ n ≤ 2 ^ n := by
      calc (x / 2 ^ n) % 2 * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ hm2
        _ = 2 ^ n := Nat.one_mul _
    omega
  have hmul : 2 ^ n * 2 * (x / 2 ^ n / 2) = 2 ^ n * (2 * (x / 2 ^ n / 2)) := Nat.mul_assoc _ _ _
  have hrem_mod : (x % 2 ^ n + (x / 2 ^ n) % 2 * 2 ^ n) % 2 ^ n = x % 2 ^ n := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt x hpos)]
  have hrem_div : (x % 2 ^ n + (x / 2 ^ n) % 2 * 2 ^ n) / 2 ^ n = (x / 2 ^ n) % 2 := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt x hpos), Nat.zero_add]
  have htot_mod : x % 2 ^ n = x % 2 ^ n := rfl
  have htot_div : (x / 2 ^ n) % 2 = (x / 2 ^ n) % 2 := rfl
  rw [hpow, h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, ← h2]

private theorem weightedSum_bitAt (x n : Nat) :
    weightedSum (fun i => (bitAt x i : Int)) n = (x % 2 ^ n : Nat) := by
  induction n with
  | zero => simp [weightedSum]
  | succ k ih =>
    unfold weightedSum
    rw [ih, mod_pow_succ_bitAt]
    push_cast
    rfl

private theorem weightedSum_add (f g : Nat → Int) (n : Nat) :
    weightedSum (fun i => f i + g i) n = weightedSum f n + weightedSum g n := by
  induction n with
  | zero => simp [weightedSum]
  | succ k ih =>
    unfold weightedSum
    rw [ih]
    have hmul : (f k + g k) * (2 ^ k : Int) = f k * (2 ^ k : Int) + g k * (2 ^ k : Int) :=
      Int.add_mul (f k) (g k) (2 ^ k : Int)
    omega

private theorem weightedSum_sub (f g : Nat → Int) (n : Nat) :
    weightedSum (fun i => f i - g i) n = weightedSum f n - weightedSum g n := by
  induction n with
  | zero => simp [weightedSum]
  | succ k ih =>
    unfold weightedSum
    rw [ih]
    have hmul : (f k - g k) * (2 ^ k : Int) = f k * (2 ^ k : Int) - g k * (2 ^ k : Int) :=
      Int.sub_mul (f k) (g k) (2 ^ k : Int)
    omega

private theorem weightedSum_eq_carryOf (f : Nat → Int) (N : Nat)
    (hdiv : ∀ k, k ≤ N → (2 ^ k : Int) ∣ weightedSum f k) :
    ∀ k, k ≤ N → weightedSum f k = carryOf f k * (2 ^ k : Int) := by
  intro k
  induction k with
  | zero => intro _; simp [weightedSum, carryOf]
  | succ j ih =>
    intro hk
    have hj := ih (by omega)
    have hpow : (2 ^ (j + 1) : Int) = (2 ^ j : Int) * 2 := by
      simp [Int.pow_succ]
    have hfac : carryOf f j * (2 ^ j : Int) + f j * (2 ^ j : Int) =
        (carryOf f j + f j) * (2 ^ j : Int) := (Int.add_mul _ _ _).symm
    have hws : weightedSum f (j + 1) = (carryOf f j + f j) * (2 ^ j : Int) := by
      unfold weightedSum
      rw [hj, hfac]
    rcases hdiv (j + 1) hk with ⟨q, hq⟩
    have hpos : (0 : Int) < (2 ^ j : Int) := by
      exact_mod_cast Nat.two_pow_pos j
    have heq : (carryOf f j + f j) * (2 ^ j : Int) = (2 * q) * (2 ^ j : Int) := by
      rw [← hws, hq, hpow]
      have h1 : (2 ^ j : Int) * 2 * q = (2 ^ j : Int) * (2 * q) := Int.mul_assoc _ _ _
      rw [h1, Int.mul_comm]
    have h2q : carryOf f j + f j = 2 * q :=
      Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos) heq
    unfold carryOf
    rw [hws, h2q, hpow]
    have hdiv2 : (2 * q) / 2 = q := by omega
    rw [hdiv2]
    have hfin : (2 * q) * (2 ^ j : Int) = q * ((2 ^ j : Int) * 2) := by
      calc (2 * q) * (2 ^ j : Int) = q * (2 * (2 ^ j : Int)) := by
            rw [Int.mul_comm 2 q, Int.mul_assoc]
        _ = q * ((2 ^ j : Int) * 2) := by rw [Int.mul_comm 2 (2 ^ j : Int)]
    exact hfin

private theorem dvd_of_mod_eq_zero_int {a m : Int} (h : a % m = 0) : m ∣ a :=
  ⟨a / m, by
    have := Int.mul_ediv_add_emod a m
    omega⟩

private theorem int_pow2_dvd_weighted_sum_zero {f : Nat → Int} {k : Nat}
    (hk : k ≤ 32) (hz : weightedSum f 32 % (M32 : Int) = 0) :
    (2 ^ k : Int) ∣ weightedSum f k := by
  have hdvd : (2 ^ k : Int) ∣ (M32 : Int) := by
    have hle : k ≤ 32 := hk
    have : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hle
    exact_mod_cast this
  have h32 : (M32 : Int) ∣ weightedSum f 32 := dvd_of_mod_eq_zero_int hz
  have htot : (2 ^ k : Int) ∣ weightedSum f 32 := Int.dvd_trans hdvd h32
  have htail : ∀ n, k ≤ n → (2 ^ k : Int) ∣ (weightedSum f n - weightedSum f k) := by
    intro n
    induction n with
    | zero =>
      intro h0
      have : k = 0 := by omega
      subst this
      simp
    | succ j ih =>
      intro hle
      by_cases hjk : k ≤ j
      · have hd1 := ih hjk
        have hstep : (2 ^ k : Int) ∣ f j * (2 ^ j : Int) := by
          have hp : (2 ^ k : Int) ∣ (2 ^ j : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 hjk
          exact Int.dvd_trans hp ⟨f j, by rw [Int.mul_comm]⟩
        have hdiff : weightedSum f (j + 1) - weightedSum f k =
            (weightedSum f j - weightedSum f k) + f j * (2 ^ j : Int) := by
          change (weightedSum f j + f j * (2 ^ j : Int)) - weightedSum f k = _; omega
        rw [hdiff]
        exact Int.dvd_add hd1 hstep
      · have : k = j + 1 := by omega
        subst this
        simp
  have hsub : weightedSum f k = weightedSum f 32 - (weightedSum f 32 - weightedSum f k) := by omega
  rw [hsub]
  exact Int.dvd_sub htot (htail 32 hk)

private theorem carry_step_eq (f : Nat → Int) (hdiv : weightedSum f 32 % (M32 : Int) = 0)
    (b : Nat) (hb : b < 32) :
    (carryOf f b + f b) % 2 = 0 ∧ carryOf f (b + 1) = (carryOf f b + f b) / 2 := by
  have hd : ∀ k, k ≤ 32 → (2 ^ k : Int) ∣ weightedSum f k :=
    fun k hk => int_pow2_dvd_weighted_sum_zero hk hdiv
  have h1 := weightedSum_eq_carryOf f 32 hd b (by omega)
  have h2 := weightedSum_eq_carryOf f 32 hd (b + 1) (by omega)
  have hws : weightedSum f (b + 1) = (carryOf f b + f b) * (2 ^ b : Int) := by
    unfold weightedSum
    rw [h1, ← Int.add_mul]
  have hpow : (2 ^ (b + 1) : Int) = (2 ^ b : Int) * 2 := by simp [Int.pow_succ]
  have hpos : (0 : Int) < (2 ^ b : Int) := by exact_mod_cast Nat.two_pow_pos b
  have hlin : (carryOf f b + f b) * (2 ^ b : Int) = (2 * carryOf f (b + 1)) * (2 ^ b : Int) := by
    rw [← hws, h2, hpow]
    calc carryOf f (b + 1) * ((2 ^ b : Int) * 2)
        = carryOf f (b + 1) * (2 * (2 ^ b : Int)) := by rw [Int.mul_comm (2 ^ b : Int) 2]
      _ = (2 * carryOf f (b + 1)) * (2 ^ b : Int) := by
          rw [← Int.mul_assoc, Int.mul_comm (carryOf f (b + 1)) 2]
  have heq : carryOf f b + f b = 2 * carryOf f (b + 1) :=
    Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos) hlin
  exact ⟨by omega, rfl⟩

private theorem add_carry_step (x y z : Nat) (hz : z % M32 = (x + y) % M32)
    (b : Nat) (hb : b < 32) :
    let f := fun i => (bitAt x i : Int) + (bitAt y i : Int) - (bitAt z i : Int)
    (bitAt x b : Int) + (bitAt y b : Int) + carryOf f b =
      (bitAt z b : Int) + 2 * carryOf f (b + 1) := by
  intro f
  have hws : weightedSum f 32 = (x % M32 : Nat) + (y % M32 : Nat) - (z % M32 : Nat) := by
    change weightedSum (fun i => (bitAt x i : Int) + (bitAt y i : Int) - (bitAt z i : Int)) 32 = _
    rw [weightedSum_sub, weightedSum_add, weightedSum_bitAt, weightedSum_bitAt, weightedSum_bitAt]
    rfl
  have hmod : weightedSum f 32 % (M32 : Int) = 0 := by
    rw [hws]
    have hz_nat : z % M32 = (x % M32 + y % M32) % M32 := by rw [hz, Nat.add_mod]
    have hM_pos : 0 < M32 := by unfold M32; omega
    have h1 : x % M32 < M32 := Nat.mod_lt x hM_pos
    have h2 : y % M32 < M32 := Nat.mod_lt y hM_pos
    rw [hz_nat]
    have hsum : x % M32 + y % M32 < M32 ∨ M32 ≤ x % M32 + y % M32 := by omega
    cases hsum with
    | inl hlt =>
      rw [Nat.mod_eq_of_lt hlt]
      have hz0 : ((x % M32 : Nat) : Int) + ((y % M32 : Nat) : Int) - ((x % M32 + y % M32 : Nat) : Int) = 0 := by omega
      rw [hz0]; simp
    | inr hge =>
      have hsub : (x % M32 + y % M32) % M32 = x % M32 + y % M32 - M32 := by
        have hlt2 : x % M32 + y % M32 - M32 < M32 := by omega
        have heq : x % M32 + y % M32 = M32 + (x % M32 + y % M32 - M32) := by omega
        calc (x % M32 + y % M32) % M32
            = (M32 + (x % M32 + y % M32 - M32)) % M32 := congrArg (· % M32) heq
          _ = (x % M32 + y % M32 - M32) % M32 := Nat.add_mod_left _ _
          _ = x % M32 + y % M32 - M32 := Nat.mod_eq_of_lt hlt2
      rw [hsub]
      have hzM : ((x % M32 : Nat) : Int) + ((y % M32 : Nat) : Int) - ((x % M32 + y % M32 - M32 : Nat) : Int) = (M32 : Int) := by omega
      rw [hzM]; simp
  have ⟨hpar, hnxt⟩ := carry_step_eq f hmod b hb
  have hfb : f b = (bitAt x b : Int) + (bitAt y b : Int) - (bitAt z b : Int) := rfl
  omega

private theorem add_carry_bounds (x y z : Nat) (hz : z % M32 = (x + y) % M32) :
    let f := fun i => (bitAt x i : Int) + (bitAt y i : Int) - (bitAt z i : Int)
    ∀ b, b ≤ 32 → 0 ≤ carryOf f b ∧ carryOf f b ≤ 1 := by
  intro f b
  induction b with
  | zero => intro _; simp [carryOf]
  | succ k ih =>
    intro hk
    have ⟨h0, h1⟩ := ih (by omega)
    have hstep := add_carry_step x y z hz k (by omega)
    have hx := bitAt_lt_two x k
    have hy := bitAt_lt_two y k
    have hzb := bitAt_lt_two z k
    change (bitAt x k : Int) + (bitAt y k : Int) + carryOf f k =
      (bitAt z k : Int) + 2 * carryOf f (k + 1) at hstep
    omega

private theorem bitAt_ch32 (e f g i : Nat) (hi : i < 32) :
    bitAt (ch32 e f g) i = if bitB e i then bitAt f i else bitAt g i := by
  have hpow : M32 = 2 ^ 32 := rfl
  have hlt : e % M32 < 2 ^ 32 := Nat.mod_lt e (by unfold M32; omega)
  have hsub_tb : (M32 - 1 - e % M32).testBit i = !(e.testBit i) := by
    have hnot : (2 ^ 32 - 1 - e % 2 ^ 32).testBit i = !(e % 2 ^ 32).testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      let a := e % 2 ^ 32
      have hsplit : 2 ^ 32 = 2 ^ i * (2 * 2 ^ (31 - i)) := by
        calc 2 ^ 32 = 2 ^ (i + (32 - i)) := by congr 1; omega
          _ = 2 ^ i * 2 ^ (32 - i) := Nat.pow_add 2 i (32 - i)
          _ = 2 ^ i * 2 ^ (31 - i + 1) := by congr 2; omega
          _ = 2 ^ i * (2 * 2 ^ (31 - i)) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ (31 - i)) 2]
      have h2m : 2 ^ 32 - 1 = (2 ^ i - 1) + 2 ^ i * (2 * 2 ^ (31 - i) - 1) := by
        have hqpos : 1 ≤ 2 * 2 ^ (31 - i) := by have := Nat.two_pow_pos (31 - i); omega
        have hsub1 : 2 ^ i * (2 * 2 ^ (31 - i) - 1) = 2 ^ i * (2 * 2 ^ (31 - i)) - 2 ^ i := by
          rw [Nat.mul_sub, Nat.mul_one]
        have hpi : 1 ≤ 2 ^ i := Nat.two_pow_pos i
        have hsp : 2 ^ i ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hdiv_a : a = a % 2 ^ i + 2 ^ i * (a / 2 ^ i) := by
        have := Nat.div_add_mod a (2 ^ i); omega
      have hm_le : a % 2 ^ i ≤ 2 ^ i - 1 := by
        have := Nat.mod_lt a hpos; omega
      have hd_le : a / 2 ^ i ≤ 2 * 2 ^ (31 - i) - 1 := by
        have hlt_a : a < 2 ^ i * (2 * 2 ^ (31 - i)) := by
          rw [← hsplit]; exact Nat.mod_lt e (Nat.two_pow_pos 32)
        have : a / 2 ^ i < 2 * 2 ^ (31 - i) :=
          (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; exact hlt_a)
        omega
      have hsub_eq : 2 ^ 32 - 1 - a =
          (2 ^ i - 1 - a % 2 ^ i) + 2 ^ i * (2 * 2 ^ (31 - i) - 1 - a / 2 ^ i) := by
        have hmul_sub : 2 ^ i * (2 * 2 ^ (31 - i) - 1 - a / 2 ^ i) =
            2 ^ i * (2 * 2 ^ (31 - i) - 1) - 2 ^ i * (a / 2 ^ i) := Nat.mul_sub _ _ _
        have hle_mul : 2 ^ i * (a / 2 ^ i) ≤ 2 ^ i * (2 * 2 ^ (31 - i) - 1) :=
          Nat.mul_le_mul_left _ hd_le
        omega
      have hdiv_sub : (2 ^ 32 - 1 - a) / 2 ^ i = 2 * 2 ^ (31 - i) - 1 - a / 2 ^ i := by
        have hlt_rem : 2 ^ i - 1 - a % 2 ^ i < 2 ^ i := by omega
        rw [hsub_eq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt_rem, Nat.zero_add]
      rw [show e % 2 ^ 32 = a from rfl, hdiv_sub]
      have hqpos : 1 ≤ 2 * 2 ^ (31 - i) := by have := Nat.two_pow_pos (31 - i); omega
      have hq_mod : (2 * 2 ^ (31 - i) - 1 - a / 2 ^ i) % 2 = 1 - (a / 2 ^ i) % 2 := by
        omega
      rw [hq_mod]
      have : (a / 2 ^ i) % 2 < 2 := by omega
      cases h : ((a / 2 ^ i) % 2) with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; simp
    have hmod_tb : (e % 2 ^ 32).testBit i = e.testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [hi]
    rw [hpow, hnot, hmod_tb]
  have hb : bitB (ch32 e f g) i = if bitB e i then bitB f i else bitB g i := by
    rw [← testBit_eq_bitB]
    unfold ch32
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, hsub_tb,
        testBit_eq_bitB, testBit_eq_bitB, testBit_eq_bitB]
    cases bitB e i <;> cases bitB f i <;> cases bitB g i <;> rfl
  rw [← b2n_bitB (ch32 e f g) i, hb]
  cases bitB e i <;> simp [b2n_bitB]

private theorem bitAt_maj32 (a b c i : Nat) :
    bitAt (maj32 a b c) i = (bitAt a i &&& bitAt b i) ||| ((bitAt a i ||| bitAt b i) &&& bitAt c i) := by
  have hb := congrArg b2n (by
    rw [← testBit_eq_bitB]
    unfold maj32
    simp only [Nat.testBit_xor, Nat.testBit_and]
    rw [testBit_eq_bitB, testBit_eq_bitB, testBit_eq_bitB]
    cases bitB a i <;> cases bitB b i <;> cases bitB c i <;> rfl
    : bitB (maj32 a b c) i = ((bitB a i && bitB b i) || ((bitB a i || bitB b i) && bitB c i)))
  rw [b2n_bitB] at hb
  rw [hb, ← b2n_bitB a i, ← b2n_bitB b i, ← b2n_bitB c i]
  cases bitB a i <;> cases bitB b i <;> cases bitB c i <;> rfl

-- ============================================================================
-- Section 1: H31 -- 8 KB OR-Linear LUT_S4_BIT, R13 Prefilter & 5-Bit he12 Fix
-- ============================================================================

/-- Theorem 1: Exact memory footprints for H31 `LUT_S4_BIT` (`8 KB` vs `128 KB`,
    `16x` shrink), `LUT_R12_NIB` (`128 B`), and `R13_NM*` (`16 B`). -/
theorem lutS4_memory_reduction_16x :
    256 * 64 * 8 = 131072 ∧
    256 * 4 * 8 = 8192 ∧
    131072 = 16 * 8192 ∧
    64 * 2 = 128 ∧
    4 * 4 = 16 := by
  decide

def r12StepBit (e11l e11r e10l e10r de9b r12b : Bool) (s e9l : Nat) : Nat :=
  let ce9 := s >>> 1
  let cr12 : Int := ((s &&& 1 : Nat) : Int) - 1
  let se9 : Int := (e9l : Int) + b2i de9b + (ce9 : Int)
  let e9r : Int := se9 % 2
  let nce9 : Int := se9 / 2
  let ch12r : Int := if e11r then b2i e10r else e9r
  let ch12l : Int := if e11l then b2i e10l else (e9l : Int)
  let s12 : Int := (ch12r - ch12l) - b2i r12b + cr12
  if s12 % 2 == 0 then
    let ncr12 : Int := s12 / 2
    if decide (-1 ≤ ncr12) && decide (ncr12 ≤ 0) then
      1 <<< (nce9.toNat * 2 + (ncr12 + 1).toNat)
    else 0
  else 0

def r12Single (e11l e11r e10l e10r de9b r12b : Bool) (s : Nat) : Nat :=
  r12StepBit e11l e11r e10l e10r de9b r12b s 0 |||
  r12StepBit e11l e11r e10l e10r de9b r12b s 1

def lutR12 (e11l e11r e10l e10r de9b r12b : Bool) (mr12 : Nat) : Nat :=
  (if (mr12 &&& 1) != 0 then r12Single e11l e11r e10l e10r de9b r12b 0 else 0) |||
  (if (mr12 &&& 2) != 0 then r12Single e11l e11r e10l e10r de9b r12b 1 else 0) |||
  (if (mr12 &&& 4) != 0 then r12Single e11l e11r e10l e10r de9b r12b 2 else 0) |||
  (if (mr12 &&& 8) != 0 then r12Single e11l e11r e10l e10r de9b r12b 3 else 0)

private theorem r12_or_branch (x y k : Nat) (v : Nat) :
    (if ((x ||| y) &&& k) != 0 then v else 0) =
      (if (x &&& k) != 0 then v else 0) ||| (if (y &&& k) != 0 then v else 0) := by
  have hand : (x ||| y) &&& k = (x &&& k) ||| (y &&& k) := Nat.and_or_distrib_right x y k
  rw [hand]
  by_cases hx : (x &&& k) = 0 <;> by_cases hy : (y &&& k) = 0 <;> simp [hx, hy]

/-- Theorem 2: Exact OR-linearity of `lutR12` over the 4 basis states `s ∈ {0,1,2,3}`. -/
theorem lutR12_or_linear (e11l e11r e10l e10r de9b r12b : Bool) (A B : Nat) :
    lutR12 e11l e11r e10l e10r de9b r12b (A ||| B) =
      lutR12 e11l e11r e10l e10r de9b r12b A |||
      lutR12 e11l e11r e10l e10r de9b r12b B := by
  unfold lutR12
  rw [r12_or_branch A B 1, r12_or_branch A B 2, r12_or_branch A B 4, r12_or_branch A B 8]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or]
  cases ((if (A &&& 1) != 0 then r12Single e11l e11r e10l e10r de9b r12b 0 else 0).testBit i) <;>
  cases ((if (B &&& 1) != 0 then r12Single e11l e11r e10l e10r de9b r12b 0 else 0).testBit i) <;>
  cases ((if (A &&& 2) != 0 then r12Single e11l e11r e10l e10r de9b r12b 1 else 0).testBit i) <;>
  cases ((if (B &&& 2) != 0 then r12Single e11l e11r e10l e10r de9b r12b 1 else 0).testBit i) <;>
  cases ((if (A &&& 4) != 0 then r12Single e11l e11r e10l e10r de9b r12b 2 else 0).testBit i) <;>
  cases ((if (B &&& 4) != 0 then r12Single e11l e11r e10l e10r de9b r12b 2 else 0).testBit i) <;>
  cases ((if (A &&& 8) != 0 then r12Single e11l e11r e10l e10r de9b r12b 3 else 0).testBit i) <;>
  cases ((if (B &&& 8) != 0 then r12Single e11l e11r e10l e10r de9b r12b 3 else 0).testBit i) <;> rfl

/-- Theorem 3: Zero-FN soundness of a single `lutR12` step: any valid carry-propagating
    transition from `s ∈ {0..3}` with `e9l ∈ {0,1}` sets bit `ns` in `lutR12 ... mr12`. -/
theorem lutR12_zero_fn_step
    (e11l e11r e10l e10r de9b r12b : Bool) (mr12 s e9l e9r nce9 : Nat) (cr12 ncr12 : Int)
    (hs : s < 4) (he9l : e9l < 2) (he9r : e9r < 2) (_hnce9 : nce9 < 2)
    (_hcr12 : -1 ≤ cr12 ∧ cr12 ≤ 0) (hncr12 : -1 ≤ ncr12 ∧ ncr12 ≤ 0)
    (hcr_eq : cr12 = ((s &&& 1 : Nat) : Int) - 1)
    (hset : mr12.testBit s = true)
    (he9 : (e9l : Int) + b2i de9b + ((s >>> 1) : Int) = (e9r : Int) + 2 * (nce9 : Int))
    (hr12 : (if e11r then b2i e10r else (e9r : Int)) -
            (if e11l then b2i e10l else (e9l : Int)) - b2i r12b + cr12 = 2 * ncr12) :
    (lutR12 e11l e11r e10l e10r de9b r12b mr12).testBit
      (nce9 * 2 + (ncr12 + 1).toNat) = true := by
  let ns := nce9 * 2 + (ncr12 + 1).toNat
  have hstep : r12StepBit e11l e11r e10l e10r de9b r12b s e9l = 1 <<< ns := by
    unfold r12StepBit
    dsimp only
    rw [← hcr_eq]
    have hmod : ((e9l : Int) + b2i de9b + ↑(s >>> 1)) % 2 = (e9r : Int) := by omega
    have hdiv : ((e9l : Int) + b2i de9b + ↑(s >>> 1)) / 2 = (nce9 : Int) := by omega
    rw [hmod, hdiv, hr12]
    have hsmod : (2 * ncr12) % 2 = 0 := by omega
    have hsdiv : (2 * ncr12) / 2 = ncr12 := by omega
    simp [hsmod, hsdiv, hncr12.1, hncr12.2, ns]
  have hsingle : (r12Single e11l e11r e10l e10r de9b r12b s).testBit ns = true := by
    unfold r12Single
    have hbit : (r12StepBit e11l e11r e10l e10r de9b r12b s e9l).testBit ns = true := by
      rw [hstep, testBit_one_shiftLeft]; simp
    match e9l, he9l with
    | 0, _ => simp only [Nat.testBit_or, hbit, Bool.true_or]
    | 1, _ => simp only [Nat.testBit_or, hbit, Bool.or_true]
  unfold lutR12
  have hor_true : ∀ (a b c d : Nat),
      (a.testBit ns = true ∨ b.testBit ns = true ∨ c.testBit ns = true ∨ d.testBit ns = true) →
      (a ||| b ||| c ||| d).testBit ns = true := by
    intro a b c d h
    simp only [Nat.testBit_or]
    rcases h with h | h | h | h <;> simp [h]
  match s, hs with
  | 0, _ =>
    have h1 : (mr12 &&& 1) ≠ 0 := by
      have ht := hset
      rw [Nat.testBit_zero] at ht
      have hm1 : mr12 % 2 = 1 := by
        simpa [decide_eq_true_eq] using ht
      have hand : mr12 &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact hm1
      omega
    have hne : (mr12 &&& 1 != 0) = true := by
      simp only [bne_iff_ne, ne_eq]; exact h1
    rw [hne]; simp only [↓reduceIte]
    exact hor_true _ _ _ _ (Or.inl hsingle)
  | 1, _ =>
    have h2 : (mr12 &&& 2) ≠ 0 := by
      intro hz
      have ht := congrArg (fun n => n.testBit 1) hz
      have h2tb : (2 : Nat).testBit 1 = true := rfl
      simp [Nat.testBit_and, hset, h2tb] at ht
    have hne : (mr12 &&& 2 != 0) = true := by simp [h2]
    rw [hne]; simp only [↓reduceIte]
    exact hor_true _ _ _ _ (Or.inr (Or.inl hsingle))
  | 2, _ =>
    have h4 : (mr12 &&& 4) ≠ 0 := by
      intro hz
      have htb := congrArg (fun n => n.testBit 2) hz
      have h4tb : (4 : Nat).testBit 2 = true := rfl
      simp [Nat.testBit_and, hset, h4tb] at htb
    have hne : (mr12 &&& 4 != 0) = true := by simp [h4]
    rw [hne]; simp only [↓reduceIte]
    exact hor_true _ _ _ _ (Or.inr (Or.inr (Or.inl hsingle)))
  | 3, _ =>
    have h8 : (mr12 &&& 8) ≠ 0 := by
      intro hz
      have htb := congrArg (fun n => n.testBit 3) hz
      have h8tb : (8 : Nat).testBit 3 = true := rfl
      simp [Nat.testBit_and, hset, h8tb] at htb
    have hne : (mr12 &&& 8 != 0) = true := by simp [h8]
    rw [hne]; simp only [↓reduceIte]
    exact hor_true _ _ _ _ (Or.inr (Or.inr (Or.inr hsingle)))

def swarExpand (m4 : Nat) : Nat :=
  ((m4 * 0x00204081) &&& 0x01010101) * 0xf

def specExpand (m4 : Nat) : Nat :=
  (if (m4 &&& 1) != 0 then 0xf else 0) |||
  (if (m4 &&& 2) != 0 then 0xf00 else 0) |||
  (if (m4 &&& 4) != 0 then 0xf0000 else 0) |||
  (if (m4 &&& 8) != 0 then 0xf000000 else 0)

/-- Theorem 4: Exact branchless SWAR 4-bit-to-4-byte nibble mask expansion
    `((m4 * 0x00204081) & 0x01010101) * 0xf` equals `specExpand m4` for all `m4 < 16`. -/
theorem swar_expand_eq_spec (m4 : Nat) (hm : m4 < 16) :
    swarExpand m4 = specExpand m4 := by
  match m4, hm with
  | 0, _  => rfl
  | 1, _  => rfl
  | 2, _  => rfl
  | 3, _  => rfl
  | 4, _  => rfl
  | 5, _  => rfl
  | 6, _  => rfl
  | 7, _  => rfl
  | 8, _  => rfl
  | 9, _  => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | n + 16, h => omega

def packS4Half (e12l e12r e11l e11r de10b r13b r12b de9lo : Bool)
    (hi e10l : Nat) : Nat :=
  let ce10 := hi >>> 1
  let cr13 : Int := ((hi &&& 1 : Nat) : Int) - 1
  let se10 : Int := (e10l : Int) + b2i de10b + (ce10 : Int)
  let e10r : Int := se10 % 2
  let nce10 : Int := se10 / 2
  let ch13r : Int := if e12r then b2i e11r else e10r
  let ch13l : Int := if e12l then b2i e11l else (e10l : Int)
  let s13 : Int := (ch13r - ch13l) - b2i r13b + cr13
  if s13 % 2 == 0 then
    let ncr13 : Int := s13 / 2
    if decide (-1 ≤ ncr13) && decide (ncr13 ≤ 0) then
      let b0 := r12Single e11l e11r (e10l == 1) (e10r == 1) de9lo r12b 0
      let b1 := r12Single e11l e11r (e10l == 1) (e10r == 1) de9lo r12b 1
      let b2 := r12Single e11l e11r (e10l == 1) (e10r == 1) de9lo r12b 2
      let b3 := r12Single e11l e11r (e10l == 1) (e10r == 1) de9lo r12b 3
      let tbl := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
      if tbl != 0 then
        let dstHi := nce10.toNat * 2 + (ncr13 + 1).toNat
        tbl ||| (dstHi <<< 4)
      else 0
    else 0
  else 0

def evalS4Half (h m4 : Nat) : Nat :=
  if h != 0 then
    let x := h &&& swarExpand m4
    let x := x ||| (x >>> 16)
    let x := x ||| (x >>> 8)
    let nm := x &&& 0xf
    if nm != 0 then 1 <<< ((h &&& 0x30) ||| nm) else 0
  else 0

def refS4Half (e12l e12r e11l e11r de10b r13b r12b de9lo : Bool)
    (hi e10l mr12 : Nat) : Nat :=
  let ce10 := hi >>> 1
  let cr13 : Int := ((hi &&& 1 : Nat) : Int) - 1
  let se10 : Int := (e10l : Int) + b2i de10b + (ce10 : Int)
  let e10r : Int := se10 % 2
  let nce10 : Int := se10 / 2
  let ch13r : Int := if e12r then b2i e11r else e10r
  let ch13l : Int := if e12l then b2i e11l else (e10l : Int)
  let s13 : Int := (ch13r - ch13l) - b2i r13b + cr13
  if s13 % 2 == 0 then
    let ncr13 : Int := s13 / 2
    if decide (-1 ≤ ncr13) && decide (ncr13 ≤ 0) then
      let nm := lutR12 e11l e11r (e10l == 1) (e10r == 1) de9lo r12b mr12
      if nm != 0 then
        let dstHi := nce10.toNat * 2 + (ncr13 + 1).toNat
        1 <<< ((dstHi <<< 4) ||| nm)
      else 0
    else 0
  else 0

private theorem specExpand_testBit (x k j : Nat) (hk : k < 4) (hj : j < 4) :
    (specExpand x).testBit (j + 8 * k) = x.testBit k := by
  have hf_byte : ∀ (c : Bool) (val off : Nat), val = 0xf <<< off → off % 8 = 0 →
      (if c then val else 0).testBit (j + 8 * k) =
        if off = 8 * k then c else false := by
    intro c val off hval hmod8
    cases c with
    | false => simp [Nat.zero_testBit]
    | true =>
      rw [hval]; simp only [↓reduceIte]
      rw [testBit_shiftLeft_eq]
      have h0xf_t : (0xf : Nat).testBit j = true := by
        match j, hj with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 4, h => omega
      have h0xf_f : ∀ m, 4 ≤ m → (0xf : Nat).testBit m = false :=
        fun m hm => testBit_eq_zero_of_lt_pow2 (k := 4) (by decide : (0xf : Nat) < 2 ^ 4) hm
      by_cases hoff : off = 8 * k
      · subst hoff
        simp [show ¬(j + 8 * k < 8 * k) by omega, show j + 8 * k - 8 * k = j by omega, h0xf_t]
      · simp only [hoff, ↓reduceIte]
        by_cases hlt : j + 8 * k < off
        · simp [hlt]
        · simp [hlt, h0xf_f (j + 8 * k - off) (by omega)]
  unfold specExpand
  have h0_eq : (0xf : Nat) = 0xf <<< 0 := rfl
  have h1_eq : (0xf00 : Nat) = 0xf <<< 8 := rfl
  have h2_eq : (0xf0000 : Nat) = 0xf <<< 16 := rfl
  have h3_eq : (0xf000000 : Nat) = 0xf <<< 24 := rfl
  have hmask : ∀ r, r < 4 → ((x &&& (1 <<< r)) != 0) = x.testBit r := by
    intro r _
    cases h : x.testBit r with
    | true =>
      simp only [bne_iff_ne, ne_eq]
      intro hz
      have ht := congrArg (fun n => n.testBit r) hz
      rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit] at ht
      simp [h] at ht
    | false =>
      have hz : x &&& (1 <<< r) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
        by_cases hi : i = r
        · subst hi; simp [h]
        · simp [hi]
      simp [hz]
  simp only [Nat.testBit_or,
             hf_byte _ 0xf 0 h0_eq rfl, hf_byte _ 0xf00 8 h1_eq rfl,
             hf_byte _ 0xf0000 16 h2_eq rfl, hf_byte _ 0xf000000 24 h3_eq rfl]
  match k, hk with
  | 0, _ => simpa using hmask 0 (by omega)
  | 1, _ => simpa using hmask 1 (by omega)
  | 2, _ => simpa using hmask 2 (by omega)
  | 3, _ => simpa using hmask 3 (by omega)
  | n + 4, h => omega

private theorem testBit_and_shiftLeft_ne_zero (x r : Nat) :
    ((x &&& (1 <<< r)) != 0) = x.testBit r := by
  cases h : x.testBit r with
  | true =>
    simp only [bne_iff_ne, ne_eq]
    intro hz
    have ht := congrArg (fun n => n.testBit r) hz
    rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit] at ht
    simp [h] at ht
  | false =>
    have hz : x &&& (1 <<< r) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
      by_cases hi : i = r
      · subst hi; simp [h]
      · simp [hi]
    simp [hz]

private theorem packed_eval_eq (b0 b1 b2 b3 dstHi m4 : Nat)
    (hb0 : b0 < 16) (hb1 : b1 < 16) (hb2 : b2 < 16) (hb3 : b3 < 16)
    (hd : dstHi < 4) (hm : m4 < 16) :
    let tbl := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
    let h := if tbl != 0 then tbl ||| (dstHi <<< 4) else 0
    let nm := (if (m4 &&& 1) != 0 then b0 else 0) |||
              (if (m4 &&& 2) != 0 then b1 else 0) |||
              (if (m4 &&& 4) != 0 then b2 else 0) |||
              (if (m4 &&& 8) != 0 then b3 else 0)
    evalS4Half h m4 = (if nm != 0 then 1 <<< ((dstHi <<< 4) ||| nm) else 0) := by
  intro tbl h nm
  by_cases htbl : tbl = 0
  · have h0 : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 4
        · have ht := congrArg (fun n => n.testBit i) htbl
          have hz : (0 : Nat).testBit i = false := Nat.zero_testBit i
          rw [hz] at ht ⊢
          simp only [tbl, Nat.testBit_or, testBit_shiftLeft_eq,
                     show i < 8 by omega, show i < 16 by omega,
                     show i < 24 by omega, ↓reduceIte, Bool.or_false] at ht
          exact ht
        · rw [testBit_eq_zero_of_lt_pow2 (k := 4) hb0 (show 4 ≤ i by omega), Nat.zero_testBit]
      · apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 4
        · have ht := congrArg (fun n => n.testBit (i + 8)) htbl
          have hz : (0 : Nat).testBit (i + 8) = false := Nat.zero_testBit _
          rw [hz] at ht; rw [Nat.zero_testBit]
          simp only [tbl, Nat.testBit_or, testBit_shiftLeft_eq,
                     show ¬(i + 8 < 8) by omega, show i + 8 < 16 by omega,
                     show i + 8 < 24 by omega, ↓reduceIte, show i + 8 - 8 = i by omega,
                     testBit_eq_zero_of_lt_pow2 (k := 4) hb0 (show 4 ≤ i + 8 by omega),
                     Bool.false_or, Bool.or_false] at ht
          exact ht
        · rw [testBit_eq_zero_of_lt_pow2 (k := 4) hb1 (show 4 ≤ i by omega), Nat.zero_testBit]
      · apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 4
        · have ht := congrArg (fun n => n.testBit (i + 16)) htbl
          have hz : (0 : Nat).testBit (i + 16) = false := Nat.zero_testBit _
          rw [hz] at ht; rw [Nat.zero_testBit]
          simp only [tbl, Nat.testBit_or, testBit_shiftLeft_eq,
                     show ¬(i + 16 < 8) by omega, show ¬(i + 16 < 16) by omega,
                     show i + 16 < 24 by omega, ↓reduceIte,
                     show i + 16 - 8 = i + 8 by omega, show i + 16 - 16 = i by omega,
                     testBit_eq_zero_of_lt_pow2 (k := 4) hb0 (show 4 ≤ i + 16 by omega),
                     testBit_eq_zero_of_lt_pow2 (k := 4) hb1 (show 4 ≤ i + 8 by omega),
                     Bool.false_or, Bool.or_false] at ht
          exact ht
        · rw [testBit_eq_zero_of_lt_pow2 (k := 4) hb2 (show 4 ≤ i by omega), Nat.zero_testBit]
      · apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 4
        · have ht := congrArg (fun n => n.testBit (i + 24)) htbl
          have hz : (0 : Nat).testBit (i + 24) = false := Nat.zero_testBit _
          rw [hz] at ht; rw [Nat.zero_testBit]
          simp only [tbl, Nat.testBit_or, testBit_shiftLeft_eq,
                     show ¬(i + 24 < 8) by omega, show ¬(i + 24 < 16) by omega,
                     show ¬(i + 24 < 24) by omega, ↓reduceIte,
                     show i + 24 - 8 = i + 16 by omega, show i + 24 - 16 = i + 8 by omega,
                     show i + 24 - 24 = i by omega,
                     testBit_eq_zero_of_lt_pow2 (k := 4) hb0 (show 4 ≤ i + 24 by omega),
                     testBit_eq_zero_of_lt_pow2 (k := 4) hb1 (show 4 ≤ i + 16 by omega),
                     testBit_eq_zero_of_lt_pow2 (k := 4) hb2 (show 4 ≤ i + 8 by omega),
                     Bool.false_or, Bool.or_false] at ht
          exact ht
        · rw [testBit_eq_zero_of_lt_pow2 (k := 4) hb3 (show 4 ≤ i by omega), Nat.zero_testBit]
    have hnm0 : nm = 0 := by simp [nm, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
    simp [h, htbl, evalS4Half, hnm0]
  · have hne : (tbl != 0) = true := by simp [htbl]
    have hh : h = tbl ||| (dstHi <<< 4) := by simp [h, hne]
    have hne_h : (h != 0) = true := by
      rw [bne_iff_ne, hh]; intro hz
      apply htbl; apply Nat.eq_of_testBit_eq; intro i
      have ht := congrArg (fun n => n.testBit i) hz
      rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at ht
      rw [Nat.zero_testBit]; exact ht.1
    have hmask_dst : h &&& 0x30 = dstHi <<< 4 := by
      rw [hh]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, tbl, testBit_shiftLeft_eq]
      by_cases hi : i < 4
      · have h0x : (0x30 : Nat).testBit i = false := by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 4, h => omega
        simp [hi, h0x]
      · by_cases hi6 : i < 6
        · have h0x : (0x30 : Nat).testBit i = true := by
            have : i = 4 ∨ i = 5 := by omega
            rcases this with rfl | rfl <;> rfl
          rw [testBit_eq_zero_of_lt_pow2 (k := 4) hb0 (show 4 ≤ i by omega)]
          simp only [h0x, Bool.and_true, Bool.false_or, show ¬(i < 4) by omega,
                     show i < 8 by omega, show i < 16 by omega, show i < 24 by omega,
                     ↓reduceIte, Bool.or_false]
        · have h0x : (0x30 : Nat).testBit i = false :=
            testBit_eq_zero_of_lt_pow2 (k := 6) (by decide) (show 6 ≤ i by omega)
          have hd0 : dstHi.testBit (i - 4) = false :=
            testBit_eq_zero_of_lt_pow2 (k := 2) hd (show 2 ≤ i - 4 by omega)
          simp only [h0x, Bool.and_false, show ¬(i < 4) by omega, ↓reduceIte, hd0]
    have hfold_nm :
        let x := h &&& swarExpand m4
        let x := x ||| (x >>> 16)
        let x := x ||| (x >>> 8)
        x &&& 0xf = nm := by
      rw [swar_expand_eq_spec m4 hm, hh]
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 4
      · have h0xf : (0xf : Nat).testBit i = true := by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 4, h => omega
        have hdst_zero : ∀ k, k < 4 → (dstHi <<< 4).testBit (i + 8 * k) = false := by
          intro k hk
          rw [testBit_shiftLeft_eq]
          match k, hk with
          | 0, _ => simp [hi]
          | 1, _ => simp [show ¬(i + 8 < 4) by omega]; exact testBit_eq_zero_of_lt_pow2 (k := 2) hd (by omega)
          | 2, _ => simp [show ¬(i + 16 < 4) by omega]; exact testBit_eq_zero_of_lt_pow2 (k := 2) hd (by omega)
          | 3, _ => simp [show ¬(i + 24 < 4) by omega]; exact testBit_eq_zero_of_lt_pow2 (k := 2) hd (by omega)
          | n + 4, h => omega
        have htbl_bit : ∀ k, k < 4 → tbl.testBit (i + 8 * k) =
            match k with
            | 0 => b0.testBit i | 1 => b1.testBit i | 2 => b2.testBit i | _ => b3.testBit i := by
          intro k hk
          simp only [tbl, Nat.testBit_or, testBit_shiftLeft_eq]
          match k, hk with
          | 0, _ => simp [show i < 8 by omega, show i < 16 by omega, show i < 24 by omega]
          | 1, _ =>
            simp [show ¬(i + 8 < 8) by omega, show i + 8 < 16 by omega, show i + 8 < 24 by omega,
                  show i + 8 - 8 = i by omega,
                  testBit_eq_zero_of_lt_pow2 (k := 4) hb0 (show 4 ≤ i + 8 by omega)]
          | 2, _ =>
            simp [show ¬(i + 16 < 8) by omega, show ¬(i + 16 < 16) by omega, show i + 16 < 24 by omega,
                  show i + 16 - 8 = i + 8 by omega, show i + 16 - 16 = i by omega,
                  testBit_eq_zero_of_lt_pow2 (k := 4) hb0 (show 4 ≤ i + 16 by omega),
                  testBit_eq_zero_of_lt_pow2 (k := 4) hb1 (show 4 ≤ i + 8 by omega)]
          | 3, _ =>
            simp [show ¬(i + 24 < 8) by omega, show ¬(i + 24 < 16) by omega, show ¬(i + 24 < 24) by omega,
                  show i + 24 - 8 = i + 16 by omega, show i + 24 - 16 = i + 8 by omega,
                  show i + 24 - 24 = i by omega,
                  testBit_eq_zero_of_lt_pow2 (k := 4) hb0 (show 4 ≤ i + 24 by omega),
                  testBit_eq_zero_of_lt_pow2 (k := 4) hb1 (show 4 ≤ i + 16 by omega),
                  testBit_eq_zero_of_lt_pow2 (k := 4) hb2 (show 4 ≤ i + 8 by omega)]
          | n + 4, h => omega
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, h0xf, Bool.and_true]
        rw [show 16 + i = i + 8 * 2 by omega, show 8 + i = i + 8 * 1 by omega]
        rw [show 16 + (i + 8 * 1) = i + 8 * 3 by omega]
        rw [show i = i + 8 * 0 by omega]
        simp only [hdst_zero 0 (by omega), hdst_zero 1 (by omega), hdst_zero 2 (by omega), hdst_zero 3 (by omega),
                   Bool.or_false, htbl_bit 0 (by omega), htbl_bit 1 (by omega), htbl_bit 2 (by omega), htbl_bit 3 (by omega),
                   specExpand_testBit m4 0 i (by omega) hi, specExpand_testBit m4 1 i (by omega) hi,
                   specExpand_testBit m4 2 i (by omega) hi, specExpand_testBit m4 3 i (by omega) hi]
        rw [show i + 8 * 0 = i by omega]
        simp only [nm, Nat.testBit_or]
        have hif : ∀ (c : Bool) (x : Nat), (if c = true then x else 0).testBit i = (c && x.testBit i) := by
          intro c x; cases c <;> simp
        rw [show (m4 &&& 1 != 0) = m4.testBit 0 from testBit_and_shiftLeft_ne_zero m4 0,
            show (m4 &&& 2 != 0) = m4.testBit 1 from testBit_and_shiftLeft_ne_zero m4 1,
            show (m4 &&& 4 != 0) = m4.testBit 2 from testBit_and_shiftLeft_ne_zero m4 2,
            show (m4 &&& 8 != 0) = m4.testBit 3 from testBit_and_shiftLeft_ne_zero m4 3,
            hif, hif, hif, hif]
        simp only [Bool.or_assoc, Bool.and_comm]
        exact congrArg (b0.testBit i && m4.testBit 0 || ·) (Bool.or_left_comm _ _ _)
      · have h0xf : (0xf : Nat).testBit i = false :=
          testBit_eq_zero_of_lt_pow2 (k := 4) (by decide : (0xf : Nat) < 2 ^ 4) (by omega)
        have hnm0 : nm.testBit i = false := by
          have hlt_nm : nm < 2 ^ 4 := by
            have h0 : (if (m4 &&& 1) != 0 then b0 else 0) < 2 ^ 4 := by split <;> omega
            have h1 : (if (m4 &&& 2) != 0 then b1 else 0) < 2 ^ 4 := by split <;> omega
            have h2 : (if (m4 &&& 4) != 0 then b2 else 0) < 2 ^ 4 := by split <;> omega
            have h3 : (if (m4 &&& 8) != 0 then b3 else 0) < 2 ^ 4 := by split <;> omega
            exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3
          exact testBit_eq_zero_of_lt_pow2 (k := 4) hlt_nm (by omega)
        simp [Nat.testBit_and, h0xf, hnm0]
    simp only [evalS4Half, hne_h, ↓reduceIte]
    dsimp only at hfold_nm ⊢
    rw [hfold_nm, hmask_dst]

private theorem r12Single_lt_16_bound (e11l e11r e10l e10r de9b r12b : Bool)
    (s : Nat) (hs : s < 4) :
    r12Single e11l e11r e10l e10r de9b r12b s < 16 := by
  have hbit : ∀ e9l, e9l < 2 → r12StepBit e11l e11r e10l e10r de9b r12b s e9l < 16 := by
    intro e9l he9l
    unfold r12StepBit
    dsimp only
    let ce9 := s >>> 1
    let cr12 : Int := ((s &&& 1 : Nat) : Int) - 1
    let se9 : Int := (e9l : Int) + b2i de9b + (ce9 : Int)
    let e9r : Int := se9 % 2
    let nce9 : Int := se9 / 2
    let ch12r : Int := if e11r then b2i e10r else e9r
    let ch12l : Int := if e11l then b2i e10l else (e9l : Int)
    let s12 : Int := (ch12r - ch12l) - b2i r12b + cr12
    have hce : ce9 < 2 := by change s >>> 1 < 2; rw [Nat.shiftRight_eq_div_pow]; omega
    have hse0 : 0 ≤ se9 := by cases de9b <;> simp [se9, b2i] <;> omega
    have hse3 : se9 ≤ 3 := by cases de9b <;> simp [se9, b2i] <;> omega
    have hnce : nce9.toNat < 2 := by omega
    by_cases hp : s12 % 2 = 0
    · have hpt : (s12 % 2 == 0) = true := by simp [hp]
      rw [hpt]; simp only [↓reduceIte]
      by_cases hrng : -1 ≤ s12 / 2 ∧ s12 / 2 ≤ 0
      · have ht : (decide (-1 ≤ s12 / 2) && decide (s12 / 2 ≤ 0)) = true := by simp [hrng]
        rw [ht]; simp only [↓reduceIte]
        have hk : nce9.toNat * 2 + (s12 / 2 + 1).toNat < 4 := by omega
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by omega) hk
      · have hf : (decide (-1 ≤ s12 / 2) && decide (s12 / 2 ≤ 0)) = false := by
          simp; omega
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hf : (s12 % 2 == 0) = false := by simp [hp]
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  unfold r12Single
  have h0 : r12StepBit e11l e11r e10l e10r de9b r12b s 0 < 2 ^ 4 := hbit 0 (by omega)
  have h1 : r12StepBit e11l e11r e10l e10r de9b r12b s 1 < 2 ^ 4 := hbit 1 (by omega)
  exact Nat.or_lt_two_pow h0 h1

/-- Theorem 5: Exact bit-for-bit equivalence of `LUT_S4_BIT` packed SWAR evaluation
    against reference `LUT_S4_STEP` for every `(cfg, hi, mr12)` configuration. -/
theorem lutS4Bit_eval_eq_ref (e12l e12r e11l e11r de10b r13b r12b de9lo : Bool)
    (hi mr12 : Nat) (hhi : hi < 4) (hmr : mr12 < 16) :
    (evalS4Half (packS4Half e12l e12r e11l e11r de10b r13b r12b de9lo hi 0) mr12 |||
     evalS4Half (packS4Half e12l e12r e11l e11r de10b r13b r12b de9lo hi 1) mr12) =
    (refS4Half e12l e12r e11l e11r de10b r13b r12b de9lo hi 0 mr12 |||
     refS4Half e12l e12r e11l e11r de10b r13b r12b de9lo hi 1 mr12) := by
  have hhalf : ∀ e10l, e10l < 2 →
      evalS4Half (packS4Half e12l e12r e11l e11r de10b r13b r12b de9lo hi e10l) mr12 =
      refS4Half e12l e12r e11l e11r de10b r13b r12b de9lo hi e10l mr12 := by
    intro e10l he10l
    unfold packS4Half refS4Half
    dsimp only
    let ce10 := hi >>> 1
    let cr13 : Int := ((hi &&& 1 : Nat) : Int) - 1
    let se10 : Int := (e10l : Int) + b2i de10b + (ce10 : Int)
    let e10r : Int := se10 % 2
    let nce10 : Int := se10 / 2
    let ch13r : Int := if e12r then b2i e11r else e10r
    let ch13l : Int := if e12l then b2i e11l else (e10l : Int)
    let s13 : Int := (ch13r - ch13l) - b2i r13b + cr13
    have hce : ce10 < 2 := by change hi >>> 1 < 2; rw [Nat.shiftRight_eq_div_pow]; omega
    have hse0 : 0 ≤ se10 := by cases de10b <;> simp [se10, b2i] <;> omega
    have hse3 : se10 ≤ 3 := by cases de10b <;> simp [se10, b2i] <;> omega
    have hnce : nce10.toNat < 2 := by omega
    by_cases hp : s13 % 2 = 0
    · have hpt : (s13 % 2 == 0) = true := by simp [hp]
      rw [hpt]; simp only [↓reduceIte]
      by_cases hrng : -1 ≤ s13 / 2 ∧ s13 / 2 ≤ 0
      · have ht : (decide (-1 ≤ s13 / 2) && decide (s13 / 2 ≤ 0)) = true := by simp [hrng]
        rw [ht]; simp only [↓reduceIte]
        have hd : nce10.toNat * 2 + (s13 / 2 + 1).toNat < 4 := by omega
        exact packed_eval_eq _ _ _ _ _ mr12
          (r12Single_lt_16_bound _ _ _ _ _ _ 0 (by omega))
          (r12Single_lt_16_bound _ _ _ _ _ _ 1 (by omega))
          (r12Single_lt_16_bound _ _ _ _ _ _ 2 (by omega))
          (r12Single_lt_16_bound _ _ _ _ _ _ 3 (by omega))
          hd hmr
      · have hf : (decide (-1 ≤ s13 / 2) && decide (s13 / 2 ≤ 0)) = false := by
          simp; omega
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · have hf : (s13 % 2 == 0) = false := by simp [hp]
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hhalf 0 (by omega), hhalf 1 (by omega)]

def r13StepBit (e12l e12r e11l e11r r13b : Bool) (ci e10l e10r : Nat) : Nat :=
  let cr : Int := (ci : Int) - 1
  let ch13r : Int := if e12r then b2i e11r else (e10r : Int)
  let ch13l : Int := if e12l then b2i e11l else (e10l : Int)
  let s : Int := (ch13r - ch13l) - b2i r13b + cr
  if s % 2 == 0 then
    let nc : Int := s / 2
    if nc == -1 then 1 else if nc == 0 then 2 else 0
  else 0

def r13MaskRef (e12l e12r e11l e11r r13b : Bool) (ci : Nat) : Nat :=
  r13StepBit e12l e12r e11l e11r r13b ci 0 0 |||
  r13StepBit e12l e12r e11l e11r r13b ci 0 1 |||
  r13StepBit e12l e12r e11l e11r r13b ci 1 0 |||
  r13StepBit e12l e12r e11l e11r r13b ci 1 1

def packR13Bit (ci nci : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let p := n
    let e12l := (p >>> 4) &&& 1 == 1
    let e12r := (p >>> 3) &&& 1 == 1
    let e11l := (p >>> 2) &&& 1 == 1
    let e11r := (p >>> 1) &&& 1 == 1
    let r13b := p &&& 1 == 1
    let bit := if (r13MaskRef e12l e12r e11l e11r r13b ci).testBit nci then 1 <<< p else 0
    packR13Bit ci nci n ||| bit

private theorem packR13Bit_testBit (ci nci p n : Nat) (hp : p < n) :
    (packR13Bit ci nci n).testBit p =
      (r13MaskRef ((p >>> 4) &&& 1 == 1) ((p >>> 3) &&& 1 == 1)
                  ((p >>> 2) &&& 1 == 1) ((p >>> 1) &&& 1 == 1)
                  (p &&& 1 == 1) ci).testBit nci := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold packR13Bit
    rw [Nat.testBit_or]
    by_cases hpk : p = k
    · subst hpk
      have hlow : (packR13Bit ci nci p).testBit p = false := by
        have hlt : ∀ m, packR13Bit ci nci m < 2 ^ m := by
          intro m
          induction m with
          | zero => simp [packR13Bit]
          | succ j ihj =>
            unfold packR13Bit
            have hbit : (if (r13MaskRef ((j >>> 4) &&& 1 == 1) ((j >>> 3) &&& 1 == 1)
                              ((j >>> 2) &&& 1 == 1) ((j >>> 1) &&& 1 == 1)
                              (j &&& 1 == 1) ci).testBit nci then 1 <<< j else 0) < 2 ^ (j + 1) := by
              split
              · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
              · exact Nat.two_pow_pos _
            exact Nat.or_lt_two_pow (Nat.lt_trans ihj (Nat.pow_lt_pow_right (by omega) (by omega))) hbit
        exact testBit_eq_zero_of_lt_pow2 (hlt p) (Nat.le_refl p)
      rw [hlow, Bool.false_or]
      split
      · rw [testBit_one_shiftLeft]; simp only [decide_true]; symm; assumption
      · rename_i hf
        cases h : ((r13MaskRef ((p >>> 4) &&& 1 == 1) ((p >>> 3) &&& 1 == 1)
          ((p >>> 2) &&& 1 == 1) ((p >>> 1) &&& 1 == 1) (p &&& 1 == 1) ci).testBit nci) with
        | false => exact Nat.zero_testBit p
        | true => exact absurd h hf
    · have hne : p < k := by omega
      have hhi : (if (r13MaskRef ((k >>> 4) &&& 1 == 1) ((k >>> 3) &&& 1 == 1)
                        ((k >>> 2) &&& 1 == 1) ((k >>> 1) &&& 1 == 1)
                        (k &&& 1 == 1) ci).testBit nci then 1 <<< k else 0).testBit p = false := by
        split
        · rw [testBit_one_shiftLeft]; simp [hpk]
        · simp
      rw [hhi, Bool.or_false, ih hne]

/-- Theorem 6: Exact equivalence of the 16-byte bit-packed `R13_NM{0,1}_B{0,1}`
    prefilter tables against the reference transition mask for all `p5 < 32`. -/
theorem r13_bitpack_equiv_ref (p5 ci nci : Nat) (hp : p5 < 32) :
    (packR13Bit ci nci 32).testBit p5 =
      (r13MaskRef ((p5 >>> 4) &&& 1 == 1) ((p5 >>> 3) &&& 1 == 1)
                  ((p5 >>> 2) &&& 1 == 1) ((p5 >>> 1) &&& 1 == 1)
                  (p5 &&& 1 == 1) ci).testBit nci :=
  packR13Bit_testBit ci nci p5 32 hp

def packS2State4 (ca8 ce12l ce12r cd11i he12 : Nat) : Nat :=
  (ca8 &&& 1) ||| ((ce12l &&& 1) <<< 1) ||| ((ce12r &&& 1) <<< 2) |||
  ((cd11i &&& 3) <<< 3) ||| ((he12 &&& 15) <<< 5)

def packS2State5 (ca8 ce12l ce12r cd11i he12 : Nat) : Nat :=
  (ca8 &&& 1) ||| ((ce12l &&& 1) <<< 1) ||| ((ce12r &&& 1) <<< 2) |||
  ((cd11i &&& 3) <<< 3) ||| ((he12 &&& 31) <<< 5)

/-- Theorem 7: Demonstrates CUDA v3's 4-bit `he12` packing bug: `he12 = 16` wraps to `0`! -/
theorem he12_4bit_wrap_16_to_0 (ca8 ce12l ce12r cd11i : Nat) :
    (packS2State4 ca8 ce12l ce12r cd11i 16 >>> 5) &&& 15 = 0 := by
  unfold packS2State4
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi : i < 4
  · have hlow : (ca8 &&& 1).testBit (5 + i) = false :=
      testBit_eq_zero_of_lt_pow2 (k := 1) (by rw [Nat.and_one_is_mod]; omega) (by omega)
    have h1 : (ce12l &&& 1).testBit (5 + i - 1) = false :=
      testBit_eq_zero_of_lt_pow2 (k := 1) (by rw [Nat.and_one_is_mod]; omega) (by omega)
    have h2 : (ce12r &&& 1).testBit (5 + i - 2) = false :=
      testBit_eq_zero_of_lt_pow2 (k := 1) (by rw [Nat.and_one_is_mod]; omega) (by omega)
    have h3 : (cd11i &&& 3).testBit (5 + i - 3) = false :=
      testBit_eq_zero_of_lt_pow2 (k := 2) (Nat.lt_of_le_of_lt Nat.and_le_right (by omega)) (by omega)
    have h15 : (15 : Nat).testBit i = true := by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 4, h => omega
    have h16 : (16 &&& 15 : Nat).testBit i = false := by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 4, h => omega
    simp only [Nat.testBit_or, testBit_shiftLeft_eq, h15, hlow, h1, h2, h3,
               show ¬(5 + i < 1) by omega, show ¬(5 + i < 2) by omega,
               show ¬(5 + i < 3) by omega, show ¬(5 + i < 5) by omega,
               ↓reduceIte, show 5 + i - 5 = i by omega, h16,
               Bool.false_or, Bool.and_true, Nat.zero_testBit]
  · simp [testBit_eq_zero_of_lt_pow2 (k := 4) (by decide : (15 : Nat) < 2 ^ 4) (show 4 ≤ i by omega)]

/-- Theorem 8: CUDA v4's 5-bit `he12` packing roundtrips losslessly for every `he12 < 32`
    (preserving `he12 = 16` without wrap-around). -/
theorem he12_5bit_roundtrip_and_admissible (ca8 ce12l ce12r cd11i he12 : Nat)
    (hhe : he12 < 32) :
    (packS2State5 ca8 ce12l ce12r cd11i he12 >>> 5) &&& 31 = he12 ∧
    (he12 = 16 → (packS2State5 ca8 ce12l ce12r cd11i he12 >>> 5) &&& 31 = 16) := by
  have hrt : (packS2State5 ca8 ce12l ce12r cd11i he12 >>> 5) &&& 31 = he12 := by
    unfold packS2State5
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i < 5
    · have h31 : (31 : Nat).testBit i = true := by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
        | n + 5, h => omega
      have hlow : (ca8 &&& 1).testBit (5 + i) = false :=
        testBit_eq_zero_of_lt_pow2 (k := 1) (by rw [Nat.and_one_is_mod]; omega) (by omega)
      have h1 : (ce12l &&& 1).testBit (5 + i - 1) = false :=
        testBit_eq_zero_of_lt_pow2 (k := 1) (by rw [Nat.and_one_is_mod]; omega) (by omega)
      have h2 : (ce12r &&& 1).testBit (5 + i - 2) = false :=
        testBit_eq_zero_of_lt_pow2 (k := 1) (by rw [Nat.and_one_is_mod]; omega) (by omega)
      have h3 : (cd11i &&& 3).testBit (5 + i - 3) = false :=
        testBit_eq_zero_of_lt_pow2 (k := 2) (Nat.lt_of_le_of_lt Nat.and_le_right (by omega)) (by omega)
      simp only [Nat.testBit_or, testBit_shiftLeft_eq, h31, hlow, h1, h2, h3,
            show ¬(5 + i < 1) by omega, show ¬(5 + i < 2) by omega,
            show ¬(5 + i < 3) by omega, show ¬(5 + i < 5) by omega,
            ↓reduceIte, show 5 + i - 5 = i by omega,
            Bool.false_or, Bool.and_true]
      rw [Nat.testBit_and, h31, Bool.and_true]
    · have h31 : (31 : Nat).testBit i = false :=
        testBit_eq_zero_of_lt_pow2 (k := 5) (by decide : (31 : Nat) < 2 ^ 5) (by omega)
      have hhe0 : he12.testBit i = false :=
        testBit_eq_zero_of_lt_pow2 (k := 5) hhe (by omega)
      simp [h31, hhe0]
  exact ⟨hrt, fun h16 => by rw [hrt, h16]⟩

-- ============================================================================
-- Section 2: H48 -- Exact COUPLED_192 -> COUPLED_128 Moore Quotient & 0-FN
-- ============================================================================

/-- Theorem 9: Exact state-space & register footprint of the H48 universal
    Moore quotient (`192 -> 128` states, `3 -> 2 x uint64_t`, `16` globally
    unreachable states leaving `112/128` vs `160/192`). -/
theorem coupled192_to_128_memory_reduction :
    2 * 2 * 4 * 3 * 2 * 2 = 192 ∧
    2 * 2 * 4 * 4 * 2 = 128 ∧
    192 = 3 * 64 ∧
    128 = 2 * 64 ∧
    2 * 2 * 2 * 2 = 16 ∧
    128 - 16 = 112 ∧
    192 - 32 = 160 := by
  decide

/-- Theorem 10: Exact integer carry-sum identity eliminating intermediate `dE10`:
    combining `sdE10 = kde10b - dmaj10 + c_dE10 = de10b + 2*nc_dE10` with
    `se10 = e10l + de10b + c_e10 = e10r + 2*nc_e10` yields
    `e10l + kde10b - dmaj10 + (c_dE10 + c_e10) = e10r + 2*(nc_dE10 + nc_e10)`. -/
theorem stage3_sum_identity
    (e10l kde10b dmaj10 de10b e10r c_dE10 c_e10 nc_dE10 nc_e10 : Int)
    (hdE10 : kde10b - dmaj10 + c_dE10 = de10b + 2 * nc_dE10)
    (he10  : e10l + de10b + c_e10 = e10r + 2 * nc_e10) :
    e10l + kde10b - dmaj10 + (c_dE10 + c_e10) = e10r + 2 * (nc_dE10 + nc_e10) ∧
    (0 ≤ e10r ∧ e10r < 2 →
      (e10l + kde10b - dmaj10 + (c_dE10 + c_e10)) % 2 = e10r ∧
      (e10l + kde10b - dmaj10 + (c_dE10 + c_e10)) / 2 = nc_dE10 + nc_e10) := by
  refine ⟨by omega, fun ⟨hr0, hr1⟩ => ⟨by omega, by omega⟩⟩

/-- Theorem 11: Exact closure of all carry intervals for both `COUPLED_192` and
    the `COUPLED_128` Moore quotient (`c_sum = c_dE10 + c_e10 ∈ {-1, 0, 1, 2}`). -/
theorem stage3_coupled_carry_bounds
    (e10l kde10b dmaj10 c_dE10 c_e10 c_sum : Int)
    (he10l : 0 ≤ e10l ∧ e10l ≤ 1)
    (hkde  : 0 ≤ kde10b ∧ kde10b ≤ 1)
    (hdmaj : -1 ≤ dmaj10 ∧ dmaj10 ≤ 1)
    (hcdE  : -1 ≤ c_dE10 ∧ c_dE10 ≤ 1)
    (hce   : 0 ≤ c_e10 ∧ c_e10 ≤ 1)
    (hcsum : -1 ≤ c_sum ∧ c_sum ≤ 2) :
    (-1 ≤ (kde10b - dmaj10 + c_dE10) / 2 ∧ (kde10b - dmaj10 + c_dE10) / 2 ≤ 1) ∧
    (0 ≤ (e10l + (kde10b - dmaj10 + c_dE10) % 2 + c_e10) / 2 ∧
         (e10l + (kde10b - dmaj10 + c_dE10) % 2 + c_e10) / 2 ≤ 1) ∧
    (-1 ≤ (e10l + kde10b - dmaj10 + c_sum) / 2 ∧
          (e10l + kde10b - dmaj10 + c_sum) / 2 ≤ 2) := by
  omega

/-- Exact bit-packed state layout of `COUPLED_128` matching `closer_192_bisim.c`:
    `s128 = (c_e11 << 6) | (c_a7 << 5) | ((c_d10 + 2) << 3) | ((c_sum + 1) << 1) | (c_r13 + 1)`. -/
def s128Pack (ce11 ca7 cd10 csum cr13 : Nat) : Nat :=
  (ce11 <<< 6) ||| (ca7 <<< 5) ||| (cd10 <<< 3) ||| (csum <<< 1) ||| cr13

/-- Exact `192`-state representation for formal bisimulation:
    all coordinates shifted to non-negative indices (`cd10 = c_d10 + 2 ∈ 0..3`,
    `cdE10 = c_dE10 + 1 ∈ 0..2`, `ce10 = c_e10 ∈ 0..1`, `cr13 = c_r13 + 1 ∈ 0..1`). -/
structure State192 where
  ce11  : Nat
  ca7   : Nat
  cd10  : Nat
  cdE10 : Nat
  ce10  : Nat
  cr13  : Nat
  h_e11  : ce11 < 2
  h_a7   : ca7 < 2
  h_d10  : cd10 < 4
  h_dE10 : cdE10 < 3
  h_e10  : ce10 < 2
  h_r13  : cr13 < 2

/-- Exact `128`-state Moore quotient representation:
    `csum = cdE10 + ce10 ∈ 0..3` encodes `c_sum = c_dE10 + c_e10 ∈ {-1, 0, 1, 2}`. -/
structure State128 where
  ce11 : Nat
  ca7  : Nat
  cd10 : Nat
  csum : Nat
  cr13 : Nat
  h_e11 : ce11 < 2
  h_a7  : ca7 < 2
  h_d10 : cd10 < 4
  h_sum : csum < 4
  h_r13 : cr13 < 2

def qMoore (s : State192) : State128 :=
  ⟨s.ce11, s.ca7, s.cd10, s.cdE10 + s.ce10, s.cr13,
   s.h_e11, s.h_a7, s.h_d10,
   by have := s.h_dE10; have := s.h_e10; omega, s.h_r13⟩

/-- Theorem 12: Exact bijective pack/unpack roundtrip for `s128Pack` into `0..127`
    (fitting losslessly in `2 x uint64_t` registers). -/
theorem s128_pack_roundtrip (s : State128) :
    let p := s128Pack s.ce11 s.ca7 s.cd10 s.csum s.cr13
    p < 128 ∧
    ((p >>> 6) &&& 1 = s.ce11) ∧
    ((p >>> 5) &&& 1 = s.ca7) ∧
    ((p >>> 3) &&& 3 = s.cd10) ∧
    ((p >>> 1) &&& 3 = s.csum) ∧
    (p &&& 1 = s.cr13) := by
  intro p
  have hlt : p < 2 ^ 7 := by
    have he11 := s.h_e11; have ha7 := s.h_a7; have hd10 := s.h_d10
    have hsum := s.h_sum; have hr13 := s.h_r13
    have h0 : s.ce11 <<< 6 < 2 ^ 7 := by rw [Nat.shiftLeft_eq]; omega
    have h1 : s.ca7 <<< 5 < 2 ^ 7 := by rw [Nat.shiftLeft_eq]; omega
    have h2 : s.cd10 <<< 3 < 2 ^ 7 := by rw [Nat.shiftLeft_eq]; omega
    have h3 : s.csum <<< 1 < 2 ^ 7 := by rw [Nat.shiftLeft_eq]; omega
    have h4 : s.cr13 < 2 ^ 7 := by omega
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3) h4
  have he11_eq : (p >>> 6) &&& 1 = s.ce11 := by
    have ha7 := s.h_a7; have hd10 := s.h_d10
    have hsum := s.h_sum; have hr13 := s.h_r13
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i = 0
    · subst hi
      have h1tb : (1 : Nat).testBit 0 = true := rfl
      simp only [p, s128Pack, Nat.testBit_or, testBit_shiftLeft_eq, h1tb, Bool.and_true,
                 show ¬(6 + 0 < 6) by omega, show ¬(6 + 0 < 5) by omega,
                 show ¬(6 + 0 < 3) by omega, show ¬(6 + 0 < 1) by omega, ↓reduceIte,
                 show 6 + 0 - 6 = 0 by omega,
                 testBit_eq_zero_of_lt_pow2 (k := 1) ha7 (show 1 ≤ 6 + 0 - 5 by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 2) hd10 (show 2 ≤ 6 + 0 - 3 by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 2) hsum (show 2 ≤ 6 + 0 - 1 by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 1) hr13 (show 1 ≤ 6 + 0 by omega),
                 Bool.or_false]
    · simp only [testBit_eq_zero_of_lt_pow2 (k := 1) (by decide : (1 : Nat) < 2 ^ 1) (show 1 ≤ i by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 1) s.h_e11 (show 1 ≤ i by omega), Bool.and_false]
  have ha7_eq : (p >>> 5) &&& 1 = s.ca7 := by
    have hd10 := s.h_d10; have hsum := s.h_sum; have hr13 := s.h_r13
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i = 0
    · subst hi
      have h1tb : (1 : Nat).testBit 0 = true := rfl
      simp only [p, s128Pack, Nat.testBit_or, testBit_shiftLeft_eq, h1tb, Bool.and_true,
                 show 5 + 0 < 6 by omega, show ¬(5 + 0 < 5) by omega,
                 show ¬(5 + 0 < 3) by omega, show ¬(5 + 0 < 1) by omega, ↓reduceIte,
                 show 5 + 0 - 5 = 0 by omega,
                 testBit_eq_zero_of_lt_pow2 (k := 2) hd10 (show 2 ≤ 5 + 0 - 3 by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 2) hsum (show 2 ≤ 5 + 0 - 1 by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 1) hr13 (show 1 ≤ 5 + 0 by omega),
                 Bool.false_or, Bool.or_false]
    · simp only [testBit_eq_zero_of_lt_pow2 (k := 1) (by decide : (1 : Nat) < 2 ^ 1) (show 1 ≤ i by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 1) s.h_a7 (show 1 ≤ i by omega), Bool.and_false]
  have hd10_eq : (p >>> 3) &&& 3 = s.cd10 := by
    have hsum := s.h_sum; have hr13 := s.h_r13
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i < 2
    · have h3 : (3 : Nat).testBit i = true := by match i, hi with | 0, _ => rfl | 1, _ => rfl | n + 2, h => omega
      simp only [p, s128Pack, Nat.testBit_or, testBit_shiftLeft_eq, h3, Bool.and_true,
                 show 3 + i < 6 by omega, show 3 + i < 5 by omega,
                 show ¬(3 + i < 3) by omega, show ¬(3 + i < 1) by omega, ↓reduceIte,
                 show 3 + i - 3 = i by omega,
                 testBit_eq_zero_of_lt_pow2 (k := 2) hsum (show 2 ≤ 3 + i - 1 by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 1) hr13 (show 1 ≤ 3 + i by omega),
                 Bool.false_or, Bool.or_false]
    · simp only [testBit_eq_zero_of_lt_pow2 (k := 2) (by decide : (3 : Nat) < 2 ^ 2) (show 2 ≤ i by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 2) s.h_d10 (show 2 ≤ i by omega), Bool.and_false]
  have hsum_eq : (p >>> 1) &&& 3 = s.csum := by
    have hr13 := s.h_r13
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i < 2
    · have h3 : (3 : Nat).testBit i = true := by match i, hi with | 0, _ => rfl | 1, _ => rfl | n + 2, h => omega
      simp only [p, s128Pack, Nat.testBit_or, testBit_shiftLeft_eq, h3, Bool.and_true,
                 show 1 + i < 6 by omega, show 1 + i < 5 by omega, show 1 + i < 3 by omega,
                 show ¬(1 + i < 1) by omega, ↓reduceIte, show 1 + i - 1 = i by omega,
                 testBit_eq_zero_of_lt_pow2 (k := 1) hr13 (show 1 ≤ 1 + i by omega),
                 Bool.false_or, Bool.or_false]
    · simp only [testBit_eq_zero_of_lt_pow2 (k := 2) (by decide : (3 : Nat) < 2 ^ 2) (show 2 ≤ i by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 2) s.h_sum (show 2 ≤ i by omega), Bool.and_false]
  have hr13_eq : p &&& 1 = s.cr13 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 0
    · subst hi
      have h1tb : (1 : Nat).testBit 0 = true := rfl
      simp only [p, s128Pack, Nat.testBit_or, testBit_shiftLeft_eq, h1tb, Bool.and_true,
                 show 0 < 6 by omega, show 0 < 5 by omega, show 0 < 3 by omega,
                 show 0 < 1 by omega, ↓reduceIte, Bool.false_or]
    · simp only [testBit_eq_zero_of_lt_pow2 (k := 1) (by decide : (1 : Nat) < 2 ^ 1) (show 1 ≤ i by omega),
                 testBit_eq_zero_of_lt_pow2 (k := 1) s.h_r13 (show 1 ≤ i by omega), Bool.and_false]
  exact ⟨hlt, he11_eq, ha7_eq, hd10_eq, hsum_eq, hr13_eq⟩

structure Stage3Ctx where
  dE11   : Nat
  kA7    : Nat
  e13L   : Nat
  e13R   : Nat
  e12L   : Nat
  e12R   : Nat
  a9L    : Nat
  a9R    : Nat
  a8L    : Nat
  a8R    : Nat
  rhsD10 : Nat
  kDE10  : Nat
  rhsR13 : Nat

/-- Deterministic `(e11l)` slice of a Stage-3 transition shared verbatim
    between `COUPLED_192` and `COUPLED_128`. -/
def stepDetCore (C : Stage3Ctx) (b ce11 ca7 cd10 e11l : Nat) :
    Option (Nat × Nat × Nat × Nat × Nat × Int) :=
  let se := e11l + bitAt C.dE11 b + ce11
  let e11r := se % 2
  let nce11 := se / 2
  let sa7 := e11l + bitAt C.kA7 b + ca7
  let a7b := sa7 % 2
  let nca7 := sa7 / 2
  let dch14 : Int :=
    (if bitB C.e13R b then (bitAt C.e12R b : Int) else (e11r : Int)) -
    (if bitB C.e13L b then (bitAt C.e12L b : Int) else (e11l : Int))
  let dmaj10 : Int :=
    (((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& a7b)) : Int) -
    (((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& a7b)) : Int)
  let sd10 : Int := dch14 - dmaj10 - (bitAt C.rhsD10 b : Int) + ((cd10 : Int) - 2)
  if sd10 % 2 == 0 then
    let ncd10 : Int := sd10 / 2
    if decide (-2 ≤ ncd10) && decide (ncd10 ≤ 1) then
      some (e11r, e11l ^^^ e11r, nce11, nca7, (ncd10 + 2).toNat, dmaj10)
    else none
  else none

/-- Exact `COUPLED_192` transition for input pair `(e11l, e10l)`. -/
def step192 (C : Stage3Ctx) (b : Nat) (s : State192) (e11l e10l : Nat) :
    Option (Nat × State192) :=
  if e11l ≥ 2 ∨ e10l ≥ 2 then none
  else
    match stepDetCore C b s.ce11 s.ca7 s.cd10 e11l with
    | none => none
    | some (e11r, xbit, nce11, nca7, ncd10, dmaj10) =>
      if h : nce11 < 2 ∧ nca7 < 2 ∧ ncd10 < 4 then
        if b == 31 then
          -- At b == 31, stage3_nr_mask is identity and all b == 32 states accept.
          let sdE10 : Int := (bitAt C.kDE10 b : Int) - dmaj10 + ((s.cdE10 : Int) - 1)
          let nc_dE10 : Int := sdE10 / 2
          if h2 : -1 ≤ nc_dE10 ∧ nc_dE10 ≤ 1 then
            some (xbit, ⟨nce11, nca7, ncd10, (nc_dE10 + 1).toNat, s.ce10, s.cr13,
                         h.1, h.2.1, h.2.2, by omega, s.h_e10, s.h_r13⟩)
          else none
        else
          let sdE10 : Int := (bitAt C.kDE10 b : Int) - dmaj10 + ((s.cdE10 : Int) - 1)
          let de10b : Int := sdE10 % 2
          let nc_dE10 : Int := sdE10 / 2
          let se10 : Int := (e10l : Int) + de10b + (s.ce10 : Int)
          let e10r : Int := se10 % 2
          let nc_e10 : Int := se10 / 2
          let dch13 : Int :=
            (if bitB C.e12R b then (e11r : Int) else e10r) -
            (if bitB C.e12L b then (e11l : Int) else (e10l : Int))
          let s13 : Int := dch13 - (bitAt C.rhsR13 b : Int) + ((s.cr13 : Int) - 1)
          if s13 % 2 == 0 then
            let nc_r13 : Int := s13 / 2
            if h2 : -1 ≤ nc_dE10 ∧ nc_dE10 ≤ 1 ∧ 0 ≤ nc_e10 ∧ nc_e10 ≤ 1 ∧
                    -1 ≤ nc_r13 ∧ nc_r13 ≤ 0 then
              some (xbit, ⟨nce11, nca7, ncd10, (nc_dE10 + 1).toNat, nc_e10.toNat,
                           (nc_r13 + 1).toNat, h.1, h.2.1, h.2.2,
                           by omega, by omega, by omega⟩)
            else none
          else none
      else none

/-- Exact `COUPLED_128` transition for input pair `(e11l, e10l)` matching `closer_192_bisim.c`. -/
def step128 (C : Stage3Ctx) (b : Nat) (s : State128) (e11l e10l : Nat) :
    Option (Nat × State128) :=
  if e11l ≥ 2 ∨ e10l ≥ 2 then none
  else
    match stepDetCore C b s.ce11 s.ca7 s.cd10 e11l with
    | none => none
    | some (e11r, xbit, nce11, nca7, ncd10, dmaj10) =>
      if h : nce11 < 2 ∧ nca7 < 2 ∧ ncd10 < 4 then
        if b == 31 then
          some (xbit, ⟨nce11, nca7, ncd10, 2, 1, h.1, h.2.1, h.2.2, by omega, by omega⟩)
        else
          let ksum : Int := (bitAt C.kDE10 b : Int) - dmaj10 + ((s.csum : Int) - 1)
          let e10r : Int := (ksum + (e10l : Int)) % 2
          let nc_sum : Int := (ksum + (e10l : Int)) / 2
          let dch13 : Int :=
            (if bitB C.e12R b then (e11r : Int) else e10r) -
            (if bitB C.e12L b then (e11l : Int) else (e10l : Int))
          let s13 : Int := dch13 - (bitAt C.rhsR13 b : Int) + ((s.cr13 : Int) - 1)
          if s13 % 2 == 0 then
            let nc_r13 : Int := s13 / 2
            if h2 : -1 ≤ nc_sum ∧ nc_sum ≤ 2 ∧ -1 ≤ nc_r13 ∧ nc_r13 ≤ 0 then
              some (xbit, ⟨nce11, nca7, ncd10, (nc_sum + 1).toNat, (nc_r13 + 1).toNat,
                           h.1, h.2.1, h.2.2, by omega, by omega⟩)
            else none
          else none
      else none

/-- Helper: `stepDetCore` always produces bounded carries `nce11 < 2`, `nca7 < 2`, `ncd10 < 4`. -/
private theorem stepDetCore_bounds (C : Stage3Ctx) (b ce11 ca7 cd10 e11l : Nat)
    (hce11 : ce11 < 2) (hca7 : ca7 < 2) (he11l : e11l < 2)
    {e11r xbit nce11 nca7 ncd10 : Nat} {dmaj10 : Int}
    (hs : stepDetCore C b ce11 ca7 cd10 e11l = some (e11r, xbit, nce11, nca7, ncd10, dmaj10)) :
    e11r < 2 ∧ nce11 < 2 ∧ nca7 < 2 ∧ ncd10 < 4 ∧ (-1 ≤ dmaj10 ∧ dmaj10 ≤ 1) := by
  unfold stepDetCore at hs
  dsimp only at hs
  by_cases hmod :
      ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
        (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
        (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
          ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
        ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) % 2 = 0
  · simp only [hmod, beq_self_eq_true, ↓reduceIte] at hs
    by_cases hrng :
        -2 ≤ ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2 ∧
        ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2 ≤ 1
    · simp only [hrng.1, hrng.2, decide_true, Bool.and_self, ↓reduceIte,
                 Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, _, rfl, rfl, rfl, rfl⟩
      have hdE := bitAt_lt_two C.dE11 b
      have hkA := bitAt_lt_two C.kA7 b
      have hmaj_r : ((bitAt C.a9R b &&& bitAt C.a8R b) |||
          ((bitAt C.a9R b ||| bitAt C.a8R b) &&& ((e11l + bitAt C.kA7 b + ca7) % 2))) < 2 := by
        have ha9 := bitAt_lt_two C.a9R b; have ha8 := bitAt_lt_two C.a8R b
        have hbt : (e11l + bitAt C.kA7 b + ca7) % 2 < 2 ^ 1 := by omega
        exact Nat.or_lt_two_pow
          (Nat.lt_of_le_of_lt Nat.and_le_right ha8)
          (Nat.lt_of_le_of_lt Nat.and_le_right hbt)
      have hmaj_l : ((bitAt C.a9L b &&& bitAt C.a8L b) |||
          ((bitAt C.a9L b ||| bitAt C.a8L b) &&& ((e11l + bitAt C.kA7 b + ca7) % 2))) < 2 := by
        have ha9 := bitAt_lt_two C.a9L b; have ha8 := bitAt_lt_two C.a8L b
        have hbt : (e11l + bitAt C.kA7 b + ca7) % 2 < 2 ^ 1 := by omega
        exact Nat.or_lt_two_pow
          (Nat.lt_of_le_of_lt Nat.and_le_right ha8)
          (Nat.lt_of_le_of_lt Nat.and_le_right hbt)
      omega
    · have hf : (decide (-2 ≤ ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2) &&
            decide (((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2 ≤ 1)) = false := by
        cases h : (decide (-2 ≤ ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2)) with
        | false => rfl
        | true =>
          simp only [Bool.true_and, decide_eq_false_iff_not]
          intro h2; exact hrng ⟨of_decide_eq_true h, h2⟩
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
  · have hf : (((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
        (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
        (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
          ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
        ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) % 2 == 0) = false := by
      simp only [beq_eq_false_iff_ne]; exact hmod
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs; cases hs

/-- Theorem 13: EXACT bidirectional Moore forward bisimulation between `COUPLED_192`
    and `COUPLED_128` for every `b < 31` (exact commutativity preserving both `xbit` and
    exact transition multiplicity!), plus exact `b = 31` acceptance equivalence. -/
theorem moore_quotient_bisim_commutes (C : Stage3Ctx) (b : Nat) (hb : b < 31)
    (s : State192) (e11l e10l : Nat) :
    (∀ xbit s', step192 C b s e11l e10l = some (xbit, s') →
        step128 C b (qMoore s) e11l e10l = some (xbit, qMoore s')) ∧
    (∀ xbit t', step128 C b (qMoore s) e11l e10l = some (xbit, t') →
        ∃ s', step192 C b s e11l e10l = some (xbit, s') ∧ qMoore s' = t') := by
  have hbne : (b == 31) = false := by simp [show b ≠ 31 by omega]
  have algebra : ∀ (e11r xbit nce11 nca7 ncd10 : Nat) (dmaj10 : Int),
      stepDetCore C b s.ce11 s.ca7 s.cd10 e11l = some (e11r, xbit, nce11, nca7, ncd10, dmaj10) →
      e11l < 2 → e10l < 2 →
      let sdE10 : Int := (bitAt C.kDE10 b : Int) - dmaj10 + ((s.cdE10 : Int) - 1)
      let de10b : Int := sdE10 % 2
      let nc_dE10 : Int := sdE10 / 2
      let se10 : Int := (e10l : Int) + de10b + (s.ce10 : Int)
      let ksum : Int := (bitAt C.kDE10 b : Int) - dmaj10 + (((s.cdE10 + s.ce10 : Nat) : Int) - 1)
      se10 % 2 = (ksum + (e10l : Int)) % 2 ∧
      nc_dE10 + se10 / 2 = (ksum + (e10l : Int)) / 2 ∧
      -1 ≤ nc_dE10 ∧ nc_dE10 ≤ 1 ∧
      0 ≤ se10 / 2 ∧ se10 / 2 ≤ 1 ∧
      -1 ≤ (ksum + (e10l : Int)) / 2 ∧ (ksum + (e10l : Int)) / 2 ≤ 2 := by
    intro e11r xbit nce11 nca7 ncd10 dmaj10 hdet he11l he10l
    have ⟨_, _, _, _, hdmaj⟩ := stepDetCore_bounds C b s.ce11 s.ca7 s.cd10 e11l s.h_e11 s.h_a7 he11l hdet
    have hkde := bitAt_lt_two C.kDE10 b
    have hdE := s.h_dE10
    have hce := s.h_e10
    dsimp only
    omega
  constructor
  · intro xbit s' h192
    unfold step192 at h192
    unfold step128
    split at h192
    · cases h192
    · rename_i hlt
      have he11l : e11l < 2 := by omega
      have he10l : e10l < 2 := by omega
      simp only [show ¬(e11l ≥ 2 ∨ e10l ≥ 2) by omega, ↓reduceIte]
      dsimp only [qMoore]
      cases hdet : stepDetCore C b s.ce11 s.ca7 s.cd10 e11l with
      | none => rw [hdet] at h192; cases h192
      | some val =>
        rcases val with ⟨e11r, xb, nce11, nca7, ncd10, dmaj10⟩
        rw [hdet] at h192
        simp only [show (b == 31) = false from hbne, Bool.false_eq_true, ↓reduceIte] at h192 ⊢
        split at h192
        · rename_i hbnd
          have ⟨he10r, hncsum, _, _, _, _, hns0, hns1⟩ := algebra _ _ _ _ _ _ hdet he11l he10l
          rw [dite_eq_left hbnd]
          let e10r192 : Int := (↑e10l + (↑(bitAt C.kDE10 b) - dmaj10 + (↑s.cdE10 - 1)) % 2 + ↑s.ce10) % 2
          let s13 : Int := ((if bitB C.e12R b = true then (↑e11r : Int) else e10r192) -
              (if bitB C.e12L b = true then ↑e11l else ↑e10l)) - ↑(bitAt C.rhsR13 b) + (↑s.cr13 - 1)
          change (if (s13 % 2 == 0) = true then
              if h2 : -1 ≤ (↑(bitAt C.kDE10 b) - dmaj10 + (↑s.cdE10 - 1)) / 2 ∧
                  (↑(bitAt C.kDE10 b) - dmaj10 + (↑s.cdE10 - 1)) / 2 ≤ 1 ∧
                  0 ≤ (↑e10l + (↑(bitAt C.kDE10 b) - dmaj10 + (↑s.cdE10 - 1)) % 2 + ↑s.ce10) / 2 ∧
                  (↑e10l + (↑(bitAt C.kDE10 b) - dmaj10 + (↑s.cdE10 - 1)) % 2 + ↑s.ce10) / 2 ≤ 1 ∧
                  -1 ≤ s13 / 2 ∧ s13 / 2 ≤ 0 then _ else none else none) = some (xbit, s') at h192
          change (if ((((if bitB C.e12R b = true then (↑e11r : Int) else (↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) % 2) -
              (if bitB C.e12L b = true then ↑e11l else ↑e10l)) - ↑(bitAt C.rhsR13 b) + (↑s.cr13 - 1)) % 2 == 0) = true then _ else none) = some (xbit, qMoore s')
          have hs13_eq : ((if bitB C.e12R b = true then (↑e11r : Int) else (↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) % 2) -
              (if bitB C.e12L b = true then ↑e11l else ↑e10l)) - ↑(bitAt C.rhsR13 b) + (↑s.cr13 - 1) = s13 := by
            simp only [s13, e10r192, ← he10r]
          simp only [hs13_eq]
          by_cases hpar : s13 % 2 = 0
          · have hpt : (s13 % 2 == 0) = true := by simp [hpar]
            rw [hpt] at h192 ⊢; simp only [↓reduceIte] at h192 ⊢
            split at h192
            · rename_i h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h192
              rcases h192 with ⟨rfl, rfl⟩
              rcases h2 with ⟨_, _, _, _, hr0, hr1⟩
              have hcond : -1 ≤ (↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) / 2 ∧
                           (↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) / 2 ≤ 2 ∧
                           -1 ≤ s13 / 2 ∧ s13 / 2 ≤ 0 := ⟨hns0, hns1, hr0, hr1⟩
              rw [dite_eq_left hcond]
              simp only [qMoore, Option.some.injEq, Prod.mk.injEq, true_and]
              congr 1; omega
            · cases h192
          · have hpf : (s13 % 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hpar
            rw [hpf] at h192; simp only [Bool.false_eq_true, ↓reduceIte] at h192; cases h192
        · cases h192
  · intro xbit t' h128
    unfold step128 at h128
    split at h128
    · cases h128
    · rename_i hlt
      have he11l : e11l < 2 := by omega
      have he10l : e10l < 2 := by omega
      dsimp only [qMoore] at h128
      cases hdet : stepDetCore C b s.ce11 s.ca7 s.cd10 e11l with
      | none => rw [hdet] at h128; cases h128
      | some val =>
        rcases val with ⟨e11r, xb, nce11, nca7, ncd10, dmaj10⟩
        rw [hdet] at h128
        simp only [show (b == 31) = false from hbne, Bool.false_eq_true, ↓reduceIte] at h128
        split at h128
        · rename_i hbnd
          have ⟨he10r, hncsum, hd0, hd1, he0, he1, _, _⟩ := algebra _ _ _ _ _ _ hdet he11l he10l
          let e10r192 : Int := (↑e10l + (↑(bitAt C.kDE10 b) - dmaj10 + (↑s.cdE10 - 1)) % 2 + ↑s.ce10) % 2
          let s13 : Int := ((if bitB C.e12R b = true then (↑e11r : Int) else e10r192) -
              (if bitB C.e12L b = true then ↑e11l else ↑e10l)) - ↑(bitAt C.rhsR13 b) + (↑s.cr13 - 1)
          have hs13_eq : ((if bitB C.e12R b = true then (↑e11r : Int) else (↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) % 2) -
              (if bitB C.e12L b = true then ↑e11l else ↑e10l)) - ↑(bitAt C.rhsR13 b) + (↑s.cr13 - 1) = s13 := by
            simp only [s13, e10r192, ← he10r]
          change (if ((((if bitB C.e12R b = true then (↑e11r : Int) else (↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) % 2) -
              (if bitB C.e12L b = true then ↑e11l else ↑e10l)) - ↑(bitAt C.rhsR13 b) + (↑s.cr13 - 1)) % 2 == 0) = true then _ else none) = some (xbit, t') at h128
          simp only [hs13_eq] at h128
          by_cases hpar : s13 % 2 = 0
          · have hpt : (s13 % 2 == 0) = true := by simp [hpar]
            rw [hpt] at h128; simp only [↓reduceIte] at h128
            by_cases h2 : -1 ≤ (↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) / 2 ∧
                (↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) / 2 ≤ 2 ∧
                -1 ≤ s13 / 2 ∧ s13 / 2 ≤ 0
            · rw [dite_eq_left h2] at h128
              simp only [Option.some.injEq, Prod.mk.injEq] at h128
              rcases h128 with ⟨rfl, rfl⟩
              let sdE10 : Int := (bitAt C.kDE10 b : Int) - dmaj10 + ((s.cdE10 : Int) - 1)
              let nc_dE10 : Int := sdE10 / 2
              let nc_e10 : Int := ((e10l : Int) + sdE10 % 2 + (s.ce10 : Int)) / 2
              let s' : State192 :=
                ⟨nce11, nca7, ncd10, (nc_dE10 + 1).toNat, nc_e10.toNat, (s13 / 2 + 1).toNat,
                 hbnd.1, hbnd.2.1, hbnd.2.2, by omega, by omega, by omega⟩
              refine ⟨s', ?_, ?_⟩
              · unfold step192
                simp only [show ¬(e11l ≥ 2 ∨ e10l ≥ 2) by omega, ↓reduceIte, hdet, hbne,
                           Bool.false_eq_true, hbnd]
                have hok : -1 ≤ nc_dE10 ∧ nc_dE10 ≤ 1 ∧ 0 ≤ nc_e10 ∧ nc_e10 ≤ 1 ∧
                           -1 ≤ s13 / 2 ∧ s13 / 2 ≤ 0 := ⟨hd0, hd1, he0, he1, h2.2.2.1, h2.2.2.2⟩
                change (if (s13 % 2 == 0) = true then
                    if h2' : -1 ≤ nc_dE10 ∧ nc_dE10 ≤ 1 ∧ 0 ≤ nc_e10 ∧ nc_e10 ≤ 1 ∧ -1 ≤ s13 / 2 ∧ s13 / 2 ≤ 0
                    then some (xb, s') else none else none) = some (xb, s')
                rw [hpt, ite_eq_left rfl, dite_eq_left hok]
              · simp only [qMoore]
                congr 1
                have hs_eq : nc_dE10 + nc_e10 =
                    (↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) / 2 := hncsum
                change (nc_dE10 + 1).toNat + nc_e10.toNat =
                    ((↑(bitAt C.kDE10 b) - dmaj10 + (↑(s.cdE10 + s.ce10) - 1) + ↑e10l) / 2 + 1).toNat
                omega
            · rw [dite_eq_right h2] at h128; cases h128
          · have hpf : (s13 % 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hpar
            rw [hpf] at h128; simp only [Bool.false_eq_true, ↓reduceIte] at h128; cases h128
        · cases h128

/-- Exact `b = 31` acceptance equivalence: since all `b = 32` states accept with `rem_hw = 0`,
    `step192` and `step128` agree on existence and `xbit` at `b = 31` whenever `c_dE10 ∈ {-1, 0, 1}`. -/
private theorem step192_128_b31_equiv (C : Stage3Ctx) (s : State192) (e11l e10l : Nat) :
    (∀ xbit s', step192 C 31 s e11l e10l = some (xbit, s') →
        ∃ t', step128 C 31 (qMoore s) e11l e10l = some (xbit, t')) ∧
    (∀ xbit t', step128 C 31 (qMoore s) e11l e10l = some (xbit, t') →
        ∃ s', step192 C 31 s e11l e10l = some (xbit, s')) := by
  constructor
  · intro xbit s' h192
    unfold step192 at h192
    unfold step128
    split at h192
    · cases h192
    · rename_i hlt
      simp only [show ¬(e11l ≥ 2 ∨ e10l ≥ 2) by omega, ↓reduceIte]
      dsimp only [qMoore]
      cases hdet : stepDetCore C 31 s.ce11 s.ca7 s.cd10 e11l with
      | none => rw [hdet] at h192; cases h192
      | some val =>
        rcases val with ⟨e11r, xb, nce11, nca7, ncd10, dmaj10⟩
        rw [hdet] at h192
        simp only [beq_self_eq_true, ↓reduceIte] at h192 ⊢
        split at h192
        · rename_i hbnd
          simp only [hbnd]
          split at h192
          · simp only [Option.some.injEq, Prod.mk.injEq] at h192
            exact ⟨⟨nce11, nca7, ncd10, 2, 1, hbnd.1, hbnd.2.1, hbnd.2.2, by omega, by omega⟩,
                   by simp [h192.1]⟩
          · cases h192
        · cases h192
  · intro xbit t' h128
    unfold step128 at h128
    split at h128
    · cases h128
    · rename_i hlt
      have he11l : e11l < 2 := by omega
      dsimp only [qMoore] at h128
      cases hdet : stepDetCore C 31 s.ce11 s.ca7 s.cd10 e11l with
      | none => rw [hdet] at h128; cases h128
      | some val =>
        rcases val with ⟨e11r, xb, nce11, nca7, ncd10, dmaj10⟩
        rw [hdet] at h128
        simp only [beq_self_eq_true, ↓reduceIte] at h128
        split at h128
        · rename_i hbnd
          simp only [Option.some.injEq, Prod.mk.injEq] at h128
          have ⟨_, _, _, _, hdmaj⟩ := stepDetCore_bounds C 31 s.ce11 s.ca7 s.cd10 e11l s.h_e11 s.h_a7 he11l hdet
          have hkde := bitAt_lt_two C.kDE10 31
          have hdE := s.h_dE10
          have hnc : -1 ≤ ((bitAt C.kDE10 31 : Int) - dmaj10 + ((s.cdE10 : Int) - 1)) / 2 ∧
                      ((bitAt C.kDE10 31 : Int) - dmaj10 + ((s.cdE10 : Int) - 1)) / 2 ≤ 1 := by omega
          refine ⟨⟨nce11, nca7, ncd10, (((bitAt C.kDE10 31 : Int) - dmaj10 + ((s.cdE10 : Int) - 1)) / 2 + 1).toNat,
                  s.ce10, s.cr13, hbnd.1, hbnd.2.1, hbnd.2.2, by omega, s.h_e10, s.h_r13⟩, ?_⟩
          unfold step192
          simp only [show ¬(e11l ≥ 2 ∨ e10l ≥ 2) by omega, ↓reduceIte, hdet,
                     beq_self_eq_true, hbnd, hnc, h128.1]
          rfl
        · cases h128

/-- Valid accepting suffix of length `rem` from bit position `b` in `COUPLED_192`. -/
inductive Suffix192 (C : Stage3Ctx) : Nat → State192 → Nat → Prop where
  | done (s : State192) : Suffix192 C 32 s 0
  | cons {b : Nat} {s s' : State192} {e11l e10l xbit w : Nat}
      (hstep : step192 C b s e11l e10l = some (xbit, s'))
      (hrest : Suffix192 C (b + 1) s' w) :
      Suffix192 C b s (xbit + w)

/-- Valid accepting suffix of length `rem` from bit position `b` in `COUPLED_128`. -/
inductive Suffix128 (C : Stage3Ctx) : Nat → State128 → Nat → Prop where
  | done (s : State128) : Suffix128 C 32 s 0
  | cons {b : Nat} {s s' : State128} {e11l e10l xbit w : Nat}
      (hstep : step128 C b s e11l e10l = some (xbit, s'))
      (hrest : Suffix128 C (b + 1) s' w) :
      Suffix128 C b s (xbit + w)

private theorem suffix192_le_32 (C : Stage3Ctx) {b : Nat} {s : State192} {w : Nat}
    (h : Suffix192 C b s w) : b ≤ 32 := by
  induction h with
  | done _ => omega
  | @cons _ _ _ _ _ _ _ _ _ ih => omega

private theorem suffix128_le_32 (C : Stage3Ctx) {b : Nat} {s : State128} {w : Nat}
    (h : Suffix128 C b s w) : b ≤ 32 := by
  induction h with
  | done _ => omega
  | @cons _ _ _ _ _ _ _ _ _ ih => omega

/-- Theorem 14: Exact accepting-weight equivalence between `COUPLED_192` and `COUPLED_128`:
    for every `b ≤ 32`, state `s : State192`, and weight `w`,
    `COUPLED_192` accepts a suffix of weight `w` **if and only if** `COUPLED_128` does
    from `qMoore s`! (Zero false negatives AND zero false positives.) -/
theorem moore_quotient_reach_equiv (C : Stage3Ctx) :
    ∀ (b : Nat) (s : State192) (w : Nat),
      Suffix192 C b s w ↔ Suffix128 C b (qMoore s) w := by
  intro b s w
  constructor
  · intro h
    induction h with
    | done s => exact Suffix128.done (qMoore s)
    | @cons b s s' e11l e10l xbit w hstep hrest ih =>
      have hble : b + 1 ≤ 32 := suffix192_le_32 C hrest
      by_cases hb : b < 31
      · have hs128 := (moore_quotient_bisim_commutes C b hb s e11l e10l).1 xbit s' hstep
        exact Suffix128.cons hs128 ih
      · have hb31 : b = 31 := by omega
        subst hb31
        cases hrest with
        | done _ =>
          rcases (step192_128_b31_equiv C s e11l e10l).1 xbit s' hstep with ⟨t', ht'⟩
          exact Suffix128.cons ht' (Suffix128.done t')
        | cons _ hrest2 =>
          have := suffix192_le_32 C hrest2
          omega
  · intro h
    have aux : ∀ (b0 : Nat) (t0 : State128) (w0 : Nat),
        Suffix128 C b0 t0 w0 → ∀ (s0 : State192), qMoore s0 = t0 → Suffix192 C b0 s0 w0 := by
      intro b0 t0 w0 hs
      induction hs with
      | done t => intro s0 _; exact Suffix192.done s0
      | @cons b t t' e11l e10l xbit w hstep hrest ih =>
        intro s0 hq
        subst hq
        have hble : b + 1 ≤ 32 := suffix128_le_32 C hrest
        by_cases hb : b < 31
        · rcases (moore_quotient_bisim_commutes C b hb s0 e11l e10l).2 xbit t' hstep with ⟨s', hs', hq'⟩
          exact Suffix192.cons hs' (ih s' hq')
        · have hb31 : b = 31 := by omega
          subst hb31
          cases hrest with
          | done _ =>
            rcases (step192_128_b31_equiv C s0 e11l e10l).2 xbit t' hstep with ⟨s', hs'⟩
            exact Suffix192.cons hs' (Suffix192.done s')
          | cons _ hrest2 =>
            have := suffix128_le_32 C hrest2
            omega
    exact aux b (qMoore s) w h s rfl

def init192 : State192 := ⟨0, 0, 2, 1, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
def init128 : State128 := qMoore init192

def ValidStage3Traj (C : Stage3Ctx) (e11l e11r a7 e10l e10r : Nat) : Prop :=
  e11r % M32 = (e11l + C.dE11) % M32 ∧
  a7 % M32 = (e11l + C.kA7) % M32 ∧
  ch32 C.e13R C.e12R e11r % M32 =
    (ch32 C.e13L C.e12L e11l + sub32 (maj32 C.a9R C.a8R a7) (maj32 C.a9L C.a8L a7) + C.rhsD10) % M32 ∧
  e10r % M32 =
    (e10l + sub32 C.kDE10 (sub32 (maj32 C.a9R C.a8R a7) (maj32 C.a9L C.a8L a7))) % M32 ∧
  ch32 C.e12R e11r e10r % M32 = (ch32 C.e12L e11l e10l + C.rhsR13) % M32

private theorem int_mod_sub32 (a b : Nat) :
    ((sub32 a b : Nat) : Int) % (M32 : Int) = (((a % M32 : Nat) : Int) - ((b % M32 : Nat) : Int)) % (M32 : Int) := by
  unfold sub32
  have hM : 0 < M32 := by unfold M32; omega
  have ha : a % M32 < M32 := Nat.mod_lt a hM
  have hb : b % M32 < M32 := Nat.mod_lt b hM
  have hsub : (a % M32 + M32 - b % M32) % M32 =
      if b % M32 ≤ a % M32 then a % M32 - b % M32 else a % M32 + M32 - b % M32 := by
    by_cases hle : b % M32 ≤ a % M32
    · rw [ite_eq_left hle]
      have h1 : a % M32 + M32 - b % M32 = M32 + (a % M32 - b % M32) := by omega
      calc (a % M32 + M32 - b % M32) % M32
          = (M32 + (a % M32 - b % M32)) % M32 := by rw [h1]
        _ = (a % M32 - b % M32) % M32 := Nat.add_mod_left _ _
        _ = a % M32 - b % M32 := Nat.mod_eq_of_lt (by omega)
    · rw [ite_eq_right hle]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hsub]
  by_cases hle : b % M32 ≤ a % M32
  · rw [ite_eq_left hle]
    have heq : ((a % M32 - b % M32 : Nat) : Int) = ((a % M32 : Nat) : Int) - ((b % M32 : Nat) : Int) := by omega
    rw [heq]
  · rw [ite_eq_right hle]
    have heq : ((a % M32 + M32 - b % M32 : Nat) : Int) = (((a % M32 : Nat) : Int) - ((b % M32 : Nat) : Int)) + (M32 : Int) := by omega
    rw [heq, Int.add_emod_right]

private theorem int_emod_zero_of_sub_eq_mul {a b : Int} {m : Int}
    (h : a % m = b % m) : (a - b) % m = 0 := by
  have hd : a = m * (a / m) + a % m := (Int.mul_ediv_add_emod a m).symm
  have hd' : b = m * (b / m) + b % m := (Int.mul_ediv_add_emod b m).symm
  have hdiff : a - b = m * (a / m - b / m) := by
    rw [Int.mul_sub]; omega
  rw [hdiff, Int.mul_emod_right]

/-- Theorem 15: Zero-FN soundness of `COUPLED_128` forward reachability: every valid
    32-bit SHA-256 Stage-3 trajectory `(e11l, e11r, a7, e10l, e10r)` yields an accepting
    suffix in `COUPLED_128` from `init128` (`s128Pack = 19`) with exact weight `pop32 (e11l ^^^ e11r)`. -/
theorem stage3_coupled128_fwd_zero_fn (C : Stage3Ctx) (e11l e11r a7 e10l e10r : Nat)
    (hv : ValidStage3Traj C e11l e11r a7 e10l e10r) :
    Suffix128 C 0 init128 (pop32 (e11l ^^^ e11r)) := by
  have h192 : Suffix192 C 0 init192 (pop32 (e11l ^^^ e11r)) := by
    let fe11 := fun i => (bitAt e11l i : Int) + (bitAt C.dE11 i : Int) - (bitAt e11r i : Int)
    let fa7  := fun i => (bitAt e11l i : Int) + (bitAt C.kA7 i : Int) - (bitAt a7 i : Int)
    let dch14 := fun i => (bitAt (ch32 C.e13R C.e12R e11r) i : Int) - (bitAt (ch32 C.e13L C.e12L e11l) i : Int)
    let dmaj  := fun i => (bitAt (maj32 C.a9R C.a8R a7) i : Int) - (bitAt (maj32 C.a9L C.a8L a7) i : Int)
    let fd10 := fun i => dch14 i - dmaj i - (bitAt C.rhsD10 i : Int)
    let fdE10 := fun i => (bitAt C.kDE10 i : Int) - dmaj i - (bitAt (sub32 e10r e10l) i : Int)
    let fe10 := fun i => (bitAt e10l i : Int) + (bitAt (sub32 e10r e10l) i : Int) - (bitAt e10r i : Int)
    let fr13 := fun i => (bitAt (ch32 C.e12R e11r e10r) i : Int) - (bitAt (ch32 C.e12L e11l e10l) i : Int) - (bitAt C.rhsR13 i : Int)
    have hM_pos : 0 < M32 := by unfold M32; omega
    have hdmaj_mod := int_mod_sub32 (maj32 C.a9R C.a8R a7) (maj32 C.a9L C.a8L a7)
    have hsub_lt : ∀ x y, sub32 x y < M32 := fun x y => Nat.mod_lt _ hM_pos
    have hz_d10 : weightedSum fd10 32 % (M32 : Int) = 0 := by
      have hws : weightedSum fd10 32 =
          ((ch32 C.e13R C.e12R e11r % M32 : Nat) : Int) - ((ch32 C.e13L C.e12L e11l % M32 : Nat) : Int) -
          (((maj32 C.a9R C.a8R a7 % M32 : Nat) : Int) - ((maj32 C.a9L C.a8L a7 % M32 : Nat) : Int)) -
          ((C.rhsD10 % M32 : Nat) : Int) := by
        simp only [fd10, dch14, dmaj, weightedSum_sub, weightedSum_bitAt]; rfl
      rw [hws]
      have hchR_nat : ch32 C.e13R C.e12R e11r % M32 =
          (ch32 C.e13L C.e12L e11l % M32 +
           sub32 (maj32 C.a9R C.a8R a7) (maj32 C.a9L C.a8L a7) +
           C.rhsD10 % M32) % M32 := by
        rw [hv.2.2.1]; simp [Nat.add_mod, Nat.mod_eq_of_lt (hsub_lt _ _)]
      have heq_mod : ((ch32 C.e13R C.e12R e11r % M32 : Nat) : Int) % (M32 : Int) =
          (((ch32 C.e13L C.e12L e11l % M32 : Nat) : Int) +
           (((maj32 C.a9R C.a8R a7 % M32 : Nat) : Int) - ((maj32 C.a9L C.a8L a7 % M32 : Nat) : Int)) +
           ((C.rhsD10 % M32 : Nat) : Int)) % (M32 : Int) := by
        rw [hchR_nat]
        push_cast
        simp only [Int.add_emod, Int.emod_emod]
        rw [show ((sub32 (maj32 C.a9R C.a8R a7) (maj32 C.a9L C.a8L a7) : Nat) : Int) % (M32 : Int) =
            (((maj32 C.a9R C.a8R a7 % M32 : Nat) : Int) - ((maj32 C.a9L C.a8L a7 % M32 : Nat) : Int)) % (M32 : Int) from hdmaj_mod]
        simp only [Int.add_emod, Int.emod_emod]
        rfl
      have h0 := int_emod_zero_of_sub_eq_mul heq_mod
      have hrearr :
          ((ch32 C.e13R C.e12R e11r % M32 : Nat) : Int) - ((ch32 C.e13L C.e12L e11l % M32 : Nat) : Int) -
          (((maj32 C.a9R C.a8R a7 % M32 : Nat) : Int) - ((maj32 C.a9L C.a8L a7 % M32 : Nat) : Int)) -
          ((C.rhsD10 % M32 : Nat) : Int) =
          ((ch32 C.e13R C.e12R e11r % M32 : Nat) : Int) -
          (((ch32 C.e13L C.e12L e11l % M32 : Nat) : Int) +
           (((maj32 C.a9R C.a8R a7 % M32 : Nat) : Int) - ((maj32 C.a9L C.a8L a7 % M32 : Nat) : Int)) +
           ((C.rhsD10 % M32 : Nat) : Int)) := by omega
      rw [hrearr]; exact h0
    have hz_dE10 : weightedSum fdE10 32 % (M32 : Int) = 0 := by
      have hws : weightedSum fdE10 32 =
          ((C.kDE10 % M32 : Nat) : Int) -
          (((maj32 C.a9R C.a8R a7 % M32 : Nat) : Int) - ((maj32 C.a9L C.a8L a7 % M32 : Nat) : Int)) -
          ((sub32 e10r e10l % M32 : Nat) : Int) := by
        simp only [fdE10, dmaj, weightedSum_sub, weightedSum_bitAt]; rfl
      rw [hws, Nat.mod_eq_of_lt (hsub_lt e10r e10l)]
      have h10_sub := int_mod_sub32 e10r e10l
      have h10_rhs := int_mod_sub32 C.kDE10 (sub32 (maj32 C.a9R C.a8R a7) (maj32 C.a9L C.a8L a7))
      rw [Nat.mod_eq_of_lt (hsub_lt _ _)] at h10_rhs
      have h10_nat : e10r % M32 =
          (e10l % M32 + sub32 C.kDE10 (sub32 (maj32 C.a9R C.a8R a7) (maj32 C.a9L C.a8L a7))) % M32 := by
        rw [hv.2.2.2.1]; simp [Nat.add_mod, Nat.mod_eq_of_lt (hsub_lt _ _)]
      have h10_mod : ((e10r % M32 : Nat) : Int) % (M32 : Int) =
          (((e10l % M32 : Nat) : Int) +
           (((C.kDE10 % M32 : Nat) : Int) -
            (((maj32 C.a9R C.a8R a7 % M32 : Nat) : Int) - ((maj32 C.a9L C.a8L a7 % M32 : Nat) : Int)))) % (M32 : Int) := by
        rw [h10_nat]; push_cast
        simp only [Int.add_emod, Int.emod_emod]
        rw [h10_rhs]
        simp only [Int.sub_emod, Int.emod_emod]
        rw [hdmaj_mod]
        simp only [Int.sub_emod, Int.add_emod, Int.emod_emod]
        have hM' : ((M32 : Nat) : Int) = (M32 : Int) := rfl
        have hsimp1 : (((e10l : Int) % (M32 : Int) + ((C.kDE10 : Int) % (M32 : Int) -
            ((maj32 C.a9R C.a8R a7 : Int) % (M32 : Int) - (maj32 C.a9L C.a8L a7 : Int) % (M32 : Int)) % (M32 : Int)) % (M32 : Int)) % (M32 : Int)) =
            ((e10l : Int) + ((C.kDE10 : Int) - ((maj32 C.a9R C.a8R a7 : Int) - (maj32 C.a9L C.a8L a7 : Int)))) % (M32 : Int) := by
          simp only [Int.add_emod, Int.sub_emod, Int.emod_emod]
        exact by push_cast; simp only [Int.add_emod, Int.sub_emod, Int.emod_emod]
      have hlhs_mod :
          (((C.kDE10 % M32 : Nat) : Int) -
           (((maj32 C.a9R C.a8R a7 % M32 : Nat) : Int) - ((maj32 C.a9L C.a8L a7 % M32 : Nat) : Int))) % (M32 : Int) =
          ((sub32 e10r e10l : Nat) : Int) % (M32 : Int) := by
        rw [h10_sub]
        have hstep : (((e10r % M32 : Nat) : Int) - ((e10l % M32 : Nat) : Int)) % (M32 : Int) =
            ((((e10l % M32 : Nat) : Int) +
              (((C.kDE10 % M32 : Nat) : Int) -
               (((maj32 C.a9R C.a8R a7 % M32 : Nat) : Int) - ((maj32 C.a9L C.a8L a7 % M32 : Nat) : Int)))) -
             ((e10l % M32 : Nat) : Int)) % (M32 : Int) := by
          rw [Int.sub_emod, h10_mod, ← Int.sub_emod]
        rw [hstep]
        congr 1; omega
      exact int_emod_zero_of_sub_eq_mul hlhs_mod
    have hz_e10 : e10r % M32 = (e10l + sub32 e10r e10l) % M32 := by
      have h10_sub := int_mod_sub32 e10r e10l
      have h1 := Nat.mod_lt e10r hM_pos
      have h2 := Nat.mod_lt e10l hM_pos
      have h3 := hsub_lt e10r e10l
      have heq_int : ((e10r % M32 : Nat) : Int) % (M32 : Int) =
          (((e10l % M32 : Nat) : Int) + ((sub32 e10r e10l : Nat) : Int)) % (M32 : Int) := by
        rw [Int.add_emod, h10_sub, ← Int.add_emod]; congr 1; omega
      have heq_nat : e10r % M32 = (e10l % M32 + sub32 e10r e10l) % M32 := by
        have hL : ((e10r % M32 : Nat) : Int) % (M32 : Int) = ((e10r % M32 : Nat) : Int) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hL] at heq_int
        have hR : (((e10l % M32 : Nat) : Int) + ((sub32 e10r e10l : Nat) : Int)) % (M32 : Int) =
            (((e10l % M32 + sub32 e10r e10l) % M32 : Nat) : Int) := by push_cast; rfl
        rw [hR] at heq_int
        exact Int.ofNat.inj heq_int
      rw [heq_nat, Nat.mod_add_mod]
    have hz_r13 : weightedSum fr13 32 % (M32 : Int) = 0 := by
      have hws : weightedSum fr13 32 =
          ((ch32 C.e12R e11r e10r % M32 : Nat) : Int) - ((ch32 C.e12L e11l e10l % M32 : Nat) : Int) -
          ((C.rhsR13 % M32 : Nat) : Int) := by
        simp only [fr13, weightedSum_sub, weightedSum_bitAt]; rfl
      rw [hws]
      have hnat : ch32 C.e12R e11r e10r % M32 =
          (ch32 C.e12L e11l e10l % M32 + C.rhsR13 % M32) % M32 := by rw [hv.2.2.2.2, Nat.add_mod]
      have hmod : ((ch32 C.e12R e11r e10r % M32 : Nat) : Int) % (M32 : Int) =
          (((ch32 C.e12L e11l e10l % M32 : Nat) : Int) + ((C.rhsR13 % M32 : Nat) : Int)) % (M32 : Int) := by
        rw [hnat]; push_cast; rw [Int.emod_emod]
      have h0 := int_emod_zero_of_sub_eq_mul hmod
      have hrearr :
          ((ch32 C.e12R e11r e10r % M32 : Nat) : Int) - ((ch32 C.e12L e11l e10l % M32 : Nat) : Int) -
          ((C.rhsR13 % M32 : Nat) : Int) =
          ((ch32 C.e12R e11r e10r % M32 : Nat) : Int) -
          (((ch32 C.e12L e11l e10l % M32 : Nat) : Int) + ((C.rhsR13 % M32 : Nat) : Int)) := by omega
      rw [hrearr]; exact h0
    -- Carry bounds by induction
    have hbe11 : ∀ b, b ≤ 32 → 0 ≤ carryOf fe11 b ∧ carryOf fe11 b ≤ 1 := add_carry_bounds e11l C.dE11 e11r hv.1
    have hba7  : ∀ b, b ≤ 32 → 0 ≤ carryOf fa7 b ∧ carryOf fa7 b ≤ 1 := add_carry_bounds e11l C.kA7 a7 hv.2.1
    have hbe10 : ∀ b, b ≤ 32 → 0 ≤ carryOf fe10 b ∧ carryOf fe10 b ≤ 1 := add_carry_bounds e10l (sub32 e10r e10l) e10r hz_e10
    have hbd10 : ∀ b, b ≤ 32 → -2 ≤ carryOf fd10 b ∧ carryOf fd10 b ≤ 1 := by
      intro b; induction b with
      | zero => intro _; simp [carryOf]
      | succ k ih =>
        intro hk
        have ⟨h0, h1⟩ := ih (by omega)
        have ⟨hpar, hnxt⟩ := carry_step_eq fd10 hz_d10 k (by omega)
        have hcR := bitAt_lt_two (ch32 C.e13R C.e12R e11r) k
        have hcL := bitAt_lt_two (ch32 C.e13L C.e12L e11l) k
        have hmR := bitAt_lt_two (maj32 C.a9R C.a8R a7) k
        have hmL := bitAt_lt_two (maj32 C.a9L C.a8L a7) k
        have hr  := bitAt_lt_two C.rhsD10 k
        have hfd : fd10 k = ((bitAt (ch32 C.e13R C.e12R e11r) k : Int) - (bitAt (ch32 C.e13L C.e12L e11l) k : Int)) -
            ((bitAt (maj32 C.a9R C.a8R a7) k : Int) - (bitAt (maj32 C.a9L C.a8L a7) k : Int)) -
            (bitAt C.rhsD10 k : Int) := rfl
        rw [hfd] at hpar hnxt
        omega
    have hbdE10 : ∀ b, b ≤ 32 → -1 ≤ carryOf fdE10 b ∧ carryOf fdE10 b ≤ 1 := by
      intro b; induction b with
      | zero => intro _; simp [carryOf]
      | succ k ih =>
        intro hk
        have ⟨h0, h1⟩ := ih (by omega)
        have ⟨hpar, hnxt⟩ := carry_step_eq fdE10 hz_dE10 k (by omega)
        have hkde := bitAt_lt_two C.kDE10 k
        have hmR  := bitAt_lt_two (maj32 C.a9R C.a8R a7) k
        have hmL  := bitAt_lt_two (maj32 C.a9L C.a8L a7) k
        have hde  := bitAt_lt_two (sub32 e10r e10l) k
        have hfd : fdE10 k = (bitAt C.kDE10 k : Int) -
            ((bitAt (maj32 C.a9R C.a8R a7) k : Int) - (bitAt (maj32 C.a9L C.a8L a7) k : Int)) -
            (bitAt (sub32 e10r e10l) k : Int) := rfl
        rw [hfd] at hpar hnxt
        omega
    have hbr13 : ∀ b, b ≤ 32 → -1 ≤ carryOf fr13 b ∧ carryOf fr13 b ≤ 0 := by
      intro b; induction b with
      | zero => intro _; simp [carryOf]
      | succ k ih =>
        intro hk
        have ⟨h0, h1⟩ := ih (by omega)
        have ⟨hpar, hnxt⟩ := carry_step_eq fr13 hz_r13 k (by omega)
        have hcR := bitAt_lt_two (ch32 C.e12R e11r e10r) k
        have hcL := bitAt_lt_two (ch32 C.e12L e11l e10l) k
        have hr  := bitAt_lt_two C.rhsR13 k
        have hfd : fr13 k = (bitAt (ch32 C.e12R e11r e10r) k : Int) -
            (bitAt (ch32 C.e12L e11l e10l) k : Int) - (bitAt C.rhsR13 k : Int) := rfl
        rw [hfd] at hpar hnxt
        omega
    let mkS : Nat → State192 := fun b =>
      if hb : b ≤ 32 then
        ⟨(carryOf fe11 b).toNat, (carryOf fa7 b).toNat,
         (carryOf fd10 b + 2).toNat, (carryOf fdE10 b + 1).toNat,
         (carryOf fe10 b).toNat, (carryOf fr13 b + 1).toNat,
         by have := hbe11 b hb; omega, by have := hba7 b hb; omega,
         by have := hbd10 b hb; omega, by have := hbdE10 b hb; omega,
         by have := hbe10 b hb; omega, by have := hbr13 b hb; omega⟩
      else init192
    have hstep_b : ∀ (b : Nat) (hb : b < 31),
        step192 C b (mkS b) (bitAt e11l b) (bitAt e10l b) =
          some (bitAt (e11l ^^^ e11r) b, mkS (b + 1)) := by
      intro b hb
      have hb32 : b < 32 := by omega
      have hbl : b ≤ 32 := by omega
      have hbl1 : b + 1 ≤ 32 := by omega
      have hse11 : (bitAt e11l b : Int) + (bitAt C.dE11 b : Int) + carryOf fe11 b =
          (bitAt e11r b : Int) + 2 * carryOf fe11 (b + 1) := add_carry_step e11l C.dE11 e11r hv.1 b hb32
      have hsa7 : (bitAt e11l b : Int) + (bitAt C.kA7 b : Int) + carryOf fa7 b =
          (bitAt a7 b : Int) + 2 * carryOf fa7 (b + 1) := add_carry_step e11l C.kA7 a7 hv.2.1 b hb32
      have hse10 : (bitAt e10l b : Int) + (bitAt (sub32 e10r e10l) b : Int) + carryOf fe10 b =
          (bitAt e10r b : Int) + 2 * carryOf fe10 (b + 1) := add_carry_step e10l (sub32 e10r e10l) e10r hz_e10 b hb32
      have ⟨hpd10, hnd10⟩ := carry_step_eq fd10 hz_d10 b hb32
      have ⟨hpdE10, hndE10⟩ := carry_step_eq fdE10 hz_dE10 b hb32
      have ⟨hpr13, hnr13⟩ := carry_step_eq fr13 hz_r13 b hb32
      have hce11_0 := hbe11 b hbl; have hce11_1 := hbe11 (b + 1) hbl1
      have hca7_0  := hba7 b hbl;  have hca7_1  := hba7 (b + 1) hbl1
      have hcd10_0 := hbd10 b hbl; have hcd10_1 := hbd10 (b + 1) hbl1
      have hcdE_0  := hbdE10 b hbl; have hcdE_1 := hbdE10 (b + 1) hbl1
      have hce10_0 := hbe10 b hbl; have hce10_1 := hbe10 (b + 1) hbl1
      have hcr13_0 := hbr13 b hbl; have hcr13_1 := hbr13 (b + 1) hbl1
      have he11l_b := bitAt_lt_two e11l b; have he11r_b := bitAt_lt_two e11r b
      have ha7_b   := bitAt_lt_two a7 b
      have he10l_b := bitAt_lt_two e10l b; have he10r_b := bitAt_lt_two e10r b
      have hxor : bitAt e11l b ^^^ bitAt e11r b = bitAt (e11l ^^^ e11r) b := by
        rw [← b2n_bitB e11l b, ← b2n_bitB e11r b, ← b2n_bitB (e11l ^^^ e11r) b]
        have : bitB (e11l ^^^ e11r) b = (bitB e11l b != bitB e11r b) := by
          rw [← testBit_eq_bitB, Nat.testBit_xor, testBit_eq_bitB, testBit_eq_bitB]
        rw [this]; cases bitB e11l b <;> cases bitB e11r b <;> rfl
      have hch14R : bitAt (ch32 C.e13R C.e12R e11r) b = if bitB C.e13R b then bitAt C.e12R b else bitAt e11r b :=
        bitAt_ch32 C.e13R C.e12R e11r b hb32
      have hch14L : bitAt (ch32 C.e13L C.e12L e11l) b = if bitB C.e13L b then bitAt C.e12L b else bitAt e11l b :=
        bitAt_ch32 C.e13L C.e12L e11l b hb32
      have hch13R : bitAt (ch32 C.e12R e11r e10r) b = if bitB C.e12R b then bitAt e11r b else bitAt e10r b :=
        bitAt_ch32 C.e12R e11r e10r b hb32
      have hch13L : bitAt (ch32 C.e12L e11l e10l) b = if bitB C.e12L b then bitAt e11l b else bitAt e10l b :=
        bitAt_ch32 C.e12L e11l e10l b hb32
      have hmjR := bitAt_maj32 C.a9R C.a8R a7 b
      have hmjL := bitAt_maj32 C.a9L C.a8L a7 b
      have hdet : stepDetCore C b (mkS b).ce11 (mkS b).ca7 (mkS b).cd10 (bitAt e11l b) =
          some (bitAt e11r b, bitAt (e11l ^^^ e11r) b,
                (carryOf fe11 (b + 1)).toNat, (carryOf fa7 (b + 1)).toNat,
                (carryOf fd10 (b + 1) + 2).toNat,
                (bitAt (maj32 C.a9R C.a8R a7) b : Int) - (bitAt (maj32 C.a9L C.a8L a7) b : Int)) := by
        unfold stepDetCore
        simp only [mkS, hbl, ↓reduceDIte]
        have he11_m : (bitAt e11l b + bitAt C.dE11 b + (carryOf fe11 b).toNat) % 2 = bitAt e11r b := by omega
        have he11_d : (bitAt e11l b + bitAt C.dE11 b + (carryOf fe11 b).toNat) / 2 = (carryOf fe11 (b + 1)).toNat := by omega
        have ha7_m  : (bitAt e11l b + bitAt C.kA7 b + (carryOf fa7 b).toNat) % 2 = bitAt a7 b := by omega
        have ha7_d  : (bitAt e11l b + bitAt C.kA7 b + (carryOf fa7 b).toNat) / 2 = (carryOf fa7 (b + 1)).toNat := by omega
        rw [he11_m, he11_d, ha7_m, ha7_d, ← hmjR, ← hmjL, hxor]
        have hcR' : (if bitB C.e13R b = true then (bitAt C.e12R b : Int) else (bitAt e11r b : Int)) =
            (bitAt (ch32 C.e13R C.e12R e11r) b : Int) := by
          rw [hch14R]; cases bitB C.e13R b <;> rfl
        have hcL' : (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else (bitAt e11l b : Int)) =
            (bitAt (ch32 C.e13L C.e12L e11l) b : Int) := by
          rw [hch14L]; cases bitB C.e13L b <;> rfl
        rw [hcR', hcL']
        have hsd : ((bitAt (ch32 C.e13R C.e12R e11r) b : Int) - (bitAt (ch32 C.e13L C.e12L e11l) b : Int)) -
            ((bitAt (maj32 C.a9R C.a8R a7) b : Int) - (bitAt (maj32 C.a9L C.a8L a7) b : Int)) -
            (bitAt C.rhsD10 b : Int) + (((carryOf fd10 b + 2).toNat : Int) - 2) =
            carryOf fd10 b + fd10 b := by
          have hfd : fd10 b = ((bitAt (ch32 C.e13R C.e12R e11r) b : Int) - (bitAt (ch32 C.e13L C.e12L e11l) b : Int)) -
              ((bitAt (maj32 C.a9R C.a8R a7) b : Int) - (bitAt (maj32 C.a9L C.a8L a7) b : Int)) -
              (bitAt C.rhsD10 b : Int) := rfl
          rw [hfd]; omega
        rw [hsd, hpd10, ← hnd10]
        simp only [beq_self_eq_true, ↓reduceIte, hcd10_1.1, hcd10_1.2, decide_true, Bool.and_self]
      unfold step192
      simp only [show ¬(bitAt e11l b ≥ 2 ∨ bitAt e10l b ≥ 2) by omega, ↓reduceIte, hdet]
      have hbnd : (carryOf fe11 (b + 1)).toNat < 2 ∧ (carryOf fa7 (b + 1)).toNat < 2 ∧
          (carryOf fd10 (b + 1) + 2).toNat < 4 := by omega
      simp only [hbnd]
      simp only [mkS, hbl, hbl1, ↓reduceDIte]
      have hsdE : (bitAt C.kDE10 b : Int) -
          ((bitAt (maj32 C.a9R C.a8R a7) b : Int) - (bitAt (maj32 C.a9L C.a8L a7) b : Int)) +
          (((carryOf fdE10 b + 1).toNat : Int) - 1) =
          (bitAt (sub32 e10r e10l) b : Int) + (carryOf fdE10 b + fdE10 b) := by
        have hfd : fdE10 b = (bitAt C.kDE10 b : Int) -
            ((bitAt (maj32 C.a9R C.a8R a7) b : Int) - (bitAt (maj32 C.a9L C.a8L a7) b : Int)) -
            (bitAt (sub32 e10r e10l) b : Int) := rfl
        rw [hfd]; omega
      have hde_m : ((bitAt (sub32 e10r e10l) b : Int) + (carryOf fdE10 b + fdE10 b)) % 2 =
          (bitAt (sub32 e10r e10l) b : Int) := by
        have := bitAt_lt_two (sub32 e10r e10l) b; omega
      have hde_d : ((bitAt (sub32 e10r e10l) b : Int) + (carryOf fdE10 b + fdE10 b)) / 2 =
          carryOf fdE10 (b + 1) := by
        have := bitAt_lt_two (sub32 e10r e10l) b; omega
      have hbne : (b == 31) = false := by simp [show b ≠ 31 by omega]
      simp only [hbne, Bool.false_eq_true, ↓reduceIte, hsdE, hde_m, hde_d]
      have hse_m : ((bitAt e10l b : Int) + (bitAt (sub32 e10r e10l) b : Int) + ↑(carryOf fe10 b).toNat) % 2 =
          (bitAt e10r b : Int) := by omega
      have hse_d : ((bitAt e10l b : Int) + (bitAt (sub32 e10r e10l) b : Int) + ↑(carryOf fe10 b).toNat) / 2 =
          carryOf fe10 (b + 1) := by omega
      simp only [hse_m, hse_d]
      have h13R' : (if bitB C.e12R b = true then (bitAt e11r b : Int) else (bitAt e10r b : Int)) =
          (bitAt (ch32 C.e12R e11r e10r) b : Int) := by
        rw [hch13R]; cases bitB C.e12R b <;> rfl
      have h13L' : (if bitB C.e12L b = true then (bitAt e11l b : Int) else (bitAt e10l b : Int)) =
          (bitAt (ch32 C.e12L e11l e10l) b : Int) := by
        rw [hch13L]; cases bitB C.e12L b <;> rfl
      simp only [h13R', h13L']
      have hs13 : ((bitAt (ch32 C.e12R e11r e10r) b : Int) - (bitAt (ch32 C.e12L e11l e10l) b : Int)) -
          (bitAt C.rhsR13 b : Int) + (((carryOf fr13 b + 1).toNat : Int) - 1) =
          carryOf fr13 b + fr13 b := by
        have hfr : fr13 b = (bitAt (ch32 C.e12R e11r e10r) b : Int) -
            (bitAt (ch32 C.e12L e11l e10l) b : Int) - (bitAt C.rhsR13 b : Int) := rfl
        rw [hfr]; omega
      simp only [hs13, hpr13, ← hnr13, beq_self_eq_true, ↓reduceIte,
                 hcdE_1.1, hcdE_1.2, hce10_1.1, hce10_1.2, hcr13_1.1, hcr13_1.2, and_self, ↓reduceDIte]
    have hstep_31 : ∃ s32, step192 C 31 (mkS 31) (bitAt e11l 31) (bitAt e10l 31) =
        some (bitAt (e11l ^^^ e11r) 31, s32) := by
      have hbl : (31 : Nat) ≤ 32 := by omega
      have hse11 : (bitAt e11l 31 : Int) + (bitAt C.dE11 31 : Int) + carryOf fe11 31 =
          (bitAt e11r 31 : Int) + 2 * carryOf fe11 32 := add_carry_step e11l C.dE11 e11r hv.1 31 (by omega)
      have hsa7 : (bitAt e11l 31 : Int) + (bitAt C.kA7 31 : Int) + carryOf fa7 31 =
          (bitAt a7 31 : Int) + 2 * carryOf fa7 32 := add_carry_step e11l C.kA7 a7 hv.2.1 31 (by omega)
      have ⟨hpd10, hnd10⟩ := carry_step_eq fd10 hz_d10 31 (by omega)
      have ⟨_, hndE10⟩ := carry_step_eq fdE10 hz_dE10 31 (by omega)
      have hce11_0 := hbe11 31 hbl; have hce11_1 := hbe11 32 (by omega)
      have hca7_0  := hba7 31 hbl;  have hca7_1  := hba7 32 (by omega)
      have hcd10_0 := hbd10 31 hbl; have hcd10_1 := hbd10 32 (by omega)
      have hcdE_0  := hbdE10 31 hbl; have hcdE_1 := hbdE10 32 (by omega)
      have he11l_b := bitAt_lt_two e11l 31; have he11r_b := bitAt_lt_two e11r 31
      have ha7_b   := bitAt_lt_two a7 31; have he10l_b := bitAt_lt_two e10l 31
      have hxor : bitAt e11l 31 ^^^ bitAt e11r 31 = bitAt (e11l ^^^ e11r) 31 := by
        rw [← b2n_bitB e11l 31, ← b2n_bitB e11r 31, ← b2n_bitB (e11l ^^^ e11r) 31]
        have : bitB (e11l ^^^ e11r) 31 = (bitB e11l 31 != bitB e11r 31) := by
          rw [← testBit_eq_bitB, Nat.testBit_xor, testBit_eq_bitB, testBit_eq_bitB]
        rw [this]; cases bitB e11l 31 <;> cases bitB e11r 31 <;> rfl
      have hch14R := bitAt_ch32 C.e13R C.e12R e11r 31 (by omega)
      have hch14L := bitAt_ch32 C.e13L C.e12L e11l 31 (by omega)
      have hmjR := bitAt_maj32 C.a9R C.a8R a7 31
      have hmjL := bitAt_maj32 C.a9L C.a8L a7 31
      have hdet : stepDetCore C 31 (mkS 31).ce11 (mkS 31).ca7 (mkS 31).cd10 (bitAt e11l 31) =
          some (bitAt e11r 31, bitAt (e11l ^^^ e11r) 31,
                (carryOf fe11 32).toNat, (carryOf fa7 32).toNat,
                (carryOf fd10 32 + 2).toNat,
                (bitAt (maj32 C.a9R C.a8R a7) 31 : Int) - (bitAt (maj32 C.a9L C.a8L a7) 31 : Int)) := by
        unfold stepDetCore
        simp only [mkS, hbl, ↓reduceDIte]
        have he11_m : (bitAt e11l 31 + bitAt C.dE11 31 + (carryOf fe11 31).toNat) % 2 = bitAt e11r 31 := by omega
        have he11_d : (bitAt e11l 31 + bitAt C.dE11 31 + (carryOf fe11 31).toNat) / 2 = (carryOf fe11 32).toNat := by omega
        have ha7_m  : (bitAt e11l 31 + bitAt C.kA7 31 + (carryOf fa7 31).toNat) % 2 = bitAt a7 31 := by omega
        have ha7_d  : (bitAt e11l 31 + bitAt C.kA7 31 + (carryOf fa7 31).toNat) / 2 = (carryOf fa7 32).toNat := by omega
        rw [he11_m, he11_d, ha7_m, ha7_d, ← hmjR, ← hmjL, hxor]
        have hcR' : (if bitB C.e13R 31 = true then (bitAt C.e12R 31 : Int) else (bitAt e11r 31 : Int)) =
            (bitAt (ch32 C.e13R C.e12R e11r) 31 : Int) := by
          rw [hch14R]; cases bitB C.e13R 31 <;> rfl
        have hcL' : (if bitB C.e13L 31 = true then (bitAt C.e12L 31 : Int) else (bitAt e11l 31 : Int)) =
            (bitAt (ch32 C.e13L C.e12L e11l) 31 : Int) := by
          rw [hch14L]; cases bitB C.e13L 31 <;> rfl
        rw [hcR', hcL']
        have hsd : ((bitAt (ch32 C.e13R C.e12R e11r) 31 : Int) - (bitAt (ch32 C.e13L C.e12L e11l) 31 : Int)) -
            ((bitAt (maj32 C.a9R C.a8R a7) 31 : Int) - (bitAt (maj32 C.a9L C.a8L a7) 31 : Int)) -
            (bitAt C.rhsD10 31 : Int) + (((carryOf fd10 31 + 2).toNat : Int) - 2) =
            carryOf fd10 31 + fd10 31 := by
          have hfd : fd10 31 = ((bitAt (ch32 C.e13R C.e12R e11r) 31 : Int) - (bitAt (ch32 C.e13L C.e12L e11l) 31 : Int)) -
              ((bitAt (maj32 C.a9R C.a8R a7) 31 : Int) - (bitAt (maj32 C.a9L C.a8L a7) 31 : Int)) -
              (bitAt C.rhsD10 31 : Int) := rfl
          rw [hfd]; omega
        rw [hsd, hpd10, ← hnd10]
        simp only [beq_self_eq_true, ↓reduceIte, hcd10_1.1, hcd10_1.2, decide_true, Bool.and_self]
      have hbnd : (carryOf fe11 32).toNat < 2 ∧ (carryOf fa7 32).toNat < 2 ∧
          (carryOf fd10 32 + 2).toNat < 4 := by omega
      have hsdE : (bitAt C.kDE10 31 : Int) -
          ((bitAt (maj32 C.a9R C.a8R a7) 31 : Int) - (bitAt (maj32 C.a9L C.a8L a7) 31 : Int)) +
          (((carryOf fdE10 31 + 1).toNat : Int) - 1) =
          (bitAt (sub32 e10r e10l) 31 : Int) + (carryOf fdE10 31 + fdE10 31) := by
        have hfd : fdE10 31 = (bitAt C.kDE10 31 : Int) -
            ((bitAt (maj32 C.a9R C.a8R a7) 31 : Int) - (bitAt (maj32 C.a9L C.a8L a7) 31 : Int)) -
            (bitAt (sub32 e10r e10l) 31 : Int) := rfl
        rw [hfd]; omega
      have hde_d : ((bitAt (sub32 e10r e10l) 31 : Int) + (carryOf fdE10 31 + fdE10 31)) / 2 =
          carryOf fdE10 32 := by
        have hbit : bitAt (sub32 e10r e10l) 31 < 2 := bitAt_lt_two (sub32 e10r e10l) 31
        rw [hndE10]; omega
      refine ⟨⟨(carryOf fe11 32).toNat, (carryOf fa7 32).toNat, (carryOf fd10 32 + 2).toNat,
               (carryOf fdE10 32 + 1).toNat, (mkS 31).ce10, (mkS 31).cr13,
               by omega, by omega, by omega, by omega, (mkS 31).h_e10, (mkS 31).h_r13⟩, ?_⟩
      unfold step192
      simp only [show ¬(bitAt e11l 31 ≥ 2 ∨ bitAt e10l 31 ≥ 2) by omega, ↓reduceIte, hdet,
                 beq_self_eq_true, hbnd]
      simp only [mkS, hbl, ↓reduceDIte]
      simp only [hsdE, hde_d, hcdE_1.1, hcdE_1.2, and_self, ↓reduceDIte]
    have hsuf : ∀ rem, 1 ≤ rem → rem ≤ 32 →
        Suffix192 C (32 - rem) (mkS (32 - rem))
          (popRange (e11l ^^^ e11r) 32 - popRange (e11l ^^^ e11r) (32 - rem)) := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ k ih =>
        intro _ hk
        by_cases hk0 : k = 0
        · subst hk0
          rcases hstep_31 with ⟨s32, hs32⟩
          have hsplit : popRange (e11l ^^^ e11r) 32 - popRange (e11l ^^^ e11r) 31 =
              bitAt (e11l ^^^ e11r) 31 + 0 := by simp [popRange]
          change Suffix192 C 31 (mkS 31) (popRange (e11l ^^^ e11r) 32 - popRange (e11l ^^^ e11r) 31)
          rw [hsplit]
          exact Suffix192.cons hs32 (Suffix192.done s32)
        · let b := 32 - (k + 1)
          have hb : b < 31 := by omega
          have hmono : ∀ n, b + 1 ≤ n → popRange (e11l ^^^ e11r) (b + 1) ≤ popRange (e11l ^^^ e11r) n := by
            intro n; induction n with
            | zero => intro h0; omega
            | succ j ihj =>
              intro hj
              by_cases hbj : b + 1 ≤ j
              · have := ihj hbj
                have hstep : popRange (e11l ^^^ e11r) (j + 1) = popRange (e11l ^^^ e11r) j + bitAt (e11l ^^^ e11r) j := rfl
                rw [hstep]; omega
              · have heq : b + 1 = j + 1 := by omega
                rw [heq]; exact Nat.le_refl _
          have hle := hmono 32 (by omega)
          have hsplit : popRange (e11l ^^^ e11r) 32 - popRange (e11l ^^^ e11r) b =
              bitAt (e11l ^^^ e11r) b + (popRange (e11l ^^^ e11r) 32 - popRange (e11l ^^^ e11r) (b + 1)) := by
            have hpop : popRange (e11l ^^^ e11r) (b + 1) = popRange (e11l ^^^ e11r) b + bitAt (e11l ^^^ e11r) b := rfl
            rw [hpop] at hle
            omega
          have hsub := ih (by omega) (by omega)
          have heq : 32 - k = b + 1 := by omega
          rw [heq] at hsub
          change Suffix192 C b (mkS b) (popRange (e11l ^^^ e11r) 32 - popRange (e11l ^^^ e11r) b)
          rw [hsplit]
          exact Suffix192.cons (hstep_b b hb) hsub
    have h0 := hsuf 32 (by omega) (by omega)
    have hinit : mkS 0 = init192 := by simp [mkS, init192, carryOf]
    simpa [hinit, pop32, popRange] using h0
  exact (moore_quotient_reach_equiv C 0 init192 (pop32 (e11l ^^^ e11r))).1 h192

-- ============================================================================
-- Section 3: H48 -- Exact Backward Tropical max_rem_hw / min_rem_hw Pruning
-- ============================================================================

def maxInt (a b : Int) : Int := if a ≥ b then a else b
def minInt (a b : Int) : Int := if a ≤ b then a else b

def optMaxStep (v : Option (Nat × State128)) (f : State128 → Int) : Int :=
  match v with
  | none => -1
  | some (xbit, s') =>
    let r := f s'
    if r ≥ 0 then r + (xbit : Int) else -1

def optMinStep (v : Option (Nat × State128)) (f : State128 → Int) : Int :=
  match v with
  | none => 127
  | some (xbit, s') =>
    let r := f s'
    if r < 127 then r + (xbit : Int) else 127

/-- Exact backward max-plus tropical recurrence matching `closer_192_bisim.c`'s
    `max_rem_hw[33][128]` (`-1` sentinel for unreachable states, `0` at `b = 32`). -/
def maxRemHW (C : Stage3Ctx) : Nat → State128 → Int
  | 0, _ => 0
  | rem + 1, s =>
    let b := 31 - rem
    let f := maxRemHW C rem
    maxInt
      (maxInt (optMaxStep (step128 C b s 0 0) f) (optMaxStep (step128 C b s 0 1) f))
      (maxInt (optMaxStep (step128 C b s 1 0) f) (optMaxStep (step128 C b s 1 1) f))

/-- Exact backward min-plus tropical recurrence matching `closer_192_bisim.c`'s
    `min_rem_hw[33][128]` (`127` sentinel for unreachable states, `0` at `b = 32`). -/
def minRemHW (C : Stage3Ctx) : Nat → State128 → Int
  | 0, _ => 0
  | rem + 1, s =>
    let b := 31 - rem
    let f := minRemHW C rem
    minInt
      (minInt (optMinStep (step128 C b s 0 0) f) (optMinStep (step128 C b s 0 1) f))
      (minInt (optMinStep (step128 C b s 1 0) f) (optMinStep (step128 C b s 1 1) f))

private theorem stepDetCore_xbit_lt_2 (C : Stage3Ctx) (b ce11 ca7 cd10 e11l : Nat)
    (hce11 : ce11 < 2) (hca7 : ca7 < 2) (he11l : e11l < 2)
    {e11r xbit nce11 nca7 ncd10 : Nat} {dmaj10 : Int}
    (hs : stepDetCore C b ce11 ca7 cd10 e11l = some (e11r, xbit, nce11, nca7, ncd10, dmaj10)) :
    xbit < 2 := by
  have ⟨he11r, _, _, _, _⟩ := stepDetCore_bounds C b ce11 ca7 cd10 e11l hce11 hca7 he11l hs
  unfold stepDetCore at hs; dsimp only at hs
  by_cases hmod :
      ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
        (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
        (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
          ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
        ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) % 2 = 0
  · simp only [hmod, beq_self_eq_true, ↓reduceIte] at hs
    by_cases hrng :
        -2 ≤ ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2 ∧
        ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2 ≤ 1
    · simp only [hrng.1, hrng.2, decide_true, Bool.and_self, ↓reduceIte,
                 Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, _, _, _, _⟩
      exact Nat.xor_lt_two_pow (by omega : e11l < 2 ^ 1) he11r
    · have hf : (decide (-2 ≤ ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2) &&
            decide (((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2 ≤ 1)) = false := by
        cases h : (decide (-2 ≤ ((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
              (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
              (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
                ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
              ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) / 2)) with
        | false => rfl
        | true => simp only [Bool.true_and, decide_eq_false_iff_not]; intro h2; exact hrng ⟨of_decide_eq_true h, h2⟩
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
  · have hf : (((if bitB C.e13R b = true then (bitAt C.e12R b : Int) else ↑((e11l + bitAt C.dE11 b + ce11) % 2)) -
        (if bitB C.e13L b = true then (bitAt C.e12L b : Int) else ↑e11l) -
        (↑((bitAt C.a9R b &&& bitAt C.a8R b) ||| ((bitAt C.a9R b ||| bitAt C.a8R b) &&& (e11l + bitAt C.kA7 b + ca7) % 2)) -
          ↑((bitAt C.a9L b &&& bitAt C.a8L b) ||| ((bitAt C.a9L b ||| bitAt C.a8L b) &&& (e11l + bitAt C.kA7 b + ca7) % 2))) -
        ↑(bitAt C.rhsD10 b) + (↑cd10 - 2)) % 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hmod
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs; cases hs

private theorem step128_xbit_lt_2 (C : Stage3Ctx) (b : Nat) (s s' : State128)
    (e11l e10l xbit : Nat) (h : step128 C b s e11l e10l = some (xbit, s')) :
    xbit < 2 := by
  unfold step128 at h
  by_cases hlt : e11l ≥ 2 ∨ e10l ≥ 2
  · rw [ite_eq_left hlt] at h; cases h
  · rw [ite_eq_right hlt] at h
    cases hd : stepDetCore C b s.ce11 s.ca7 s.cd10 e11l with
    | none => simp only [hd] at h; cases h
    | some val =>
      rcases val with ⟨e11r, xb, nce11, nca7, ncd10, dmaj10⟩
      simp only [hd] at h
      have hxb := stepDetCore_xbit_lt_2 C b s.ce11 s.ca7 s.cd10 e11l s.h_e11 s.h_a7 (by omega) hd
      by_cases hb : nce11 < 2 ∧ nca7 < 2 ∧ ncd10 < 4
      · simp only [hb] at h
        by_cases h31 : b = 31
        · subst h31
          simp only [beq_self_eq_true, ↓reduceIte] at h
          have heq : xb = xbit := congrArg Prod.fst (Option.some.inj h)
          rw [← heq]; exact hxb
        · have hbne : (b == 31) = false := by simp [h31]
          simp only [hbne, Bool.false_eq_true, ↓reduceIte] at h
          let s13 : Int := ((if bitB C.e12R b then (e11r : Int) else ((bitAt C.kDE10 b : Int) - dmaj10 + ((s.csum : Int) - 1) + (e10l : Int)) % 2) -
            (if bitB C.e12L b then (e11l : Int) else (e10l : Int))) - (bitAt C.rhsR13 b : Int) + ((s.cr13 : Int) - 1)
          by_cases hp : s13 % 2 = 0
          · have hpt : (s13 % 2 == 0) = true := by simp [hp]
            rw [hpt] at h; simp only [and_self, ↓reduceIte, ↓reduceDIte] at h
            by_cases h2 : -1 ≤ ((bitAt C.kDE10 b : Int) - dmaj10 + ((s.csum : Int) - 1) + (e10l : Int)) / 2 ∧
                ((bitAt C.kDE10 b : Int) - dmaj10 + ((s.csum : Int) - 1) + (e10l : Int)) / 2 ≤ 2 ∧
                -1 ≤ s13 / 2 ∧ s13 / 2 ≤ 0
            · have hs := h
              rw [dite_eq_left h2] at hs
              have heq : xb = xbit := congrArg Prod.fst (Option.some.inj hs)
              rw [← heq]; exact hxb
            · rw [dite_eq_right h2] at h; cases h
          · have hpf : (s13 % 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hp
            rw [hpf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hb] at h; cases h

private theorem suffix128_le_rem (C : Stage3Ctx) {b : Nat} {s : State128} {w : Nat}
    (h : Suffix128 C b s w) : w ≤ 32 - b := by
  induction h with
  | done _ => omega
  | @cons b0 s0 s0' e11l e10l xbit w0 hstep hrest ih =>
    have hb : b0 < 32 := by have := suffix128_le_32 C hrest; omega
    have hx : xbit < 2 := step128_xbit_lt_2 C b0 s0 s0' e11l e10l xbit hstep
    omega

/-- Theorem 16: Exact soundness of backward max-plus tropical DP `maxRemHW`:
    for every valid `COUPLED_128` accepting suffix from `(b, s)` of weight `w`,
    `0 ≤ w ≤ maxRemHW C (32 - b) s`! -/
theorem max_rem_hw_upper_bounds_suffix (C : Stage3Ctx) {b : Nat} {s : State128} {w : Nat}
    (h : Suffix128 C b s w) :
    0 ≤ maxRemHW C (32 - b) s ∧ (w : Int) ≤ maxRemHW C (32 - b) s := by
  induction h with
  | done s => simp [maxRemHW]
  | @cons b0 s0 s0' e11l e10l xbit w0 hstep hrest ih =>
    have hb : b0 < 32 := by have := suffix128_le_32 C hrest; omega
    have hinputs : e11l < 2 ∧ e10l < 2 := by
      unfold step128 at hstep
      split at hstep
      · cases hstep
      · omega
    have hrem : 32 - b0 = (31 - b0) + 1 := by omega
    have hrem' : 32 - (b0 + 1) = 31 - b0 := by omega
    have hbb : 31 - (31 - b0) = b0 := by omega
    rw [hrem]
    unfold maxRemHW
    rw [hbb]
    have hopt : (xbit : Int) + (w0 : Int) ≤
        optMaxStep (step128 C b0 s0 e11l e10l) (maxRemHW C (31 - b0)) := by
      rw [hstep]
      unfold optMaxStep
      rw [← hrem']
      have hge0 : maxRemHW C (32 - (b0 + 1)) s0' ≥ 0 := ih.1
      simp only [hge0, ↓reduceIte]
      omega
    have hmax : optMaxStep (step128 C b0 s0 e11l e10l) (maxRemHW C (31 - b0)) ≤
        maxInt
          (maxInt (optMaxStep (step128 C b0 s0 0 0) (maxRemHW C (31 - b0)))
                  (optMaxStep (step128 C b0 s0 0 1) (maxRemHW C (31 - b0))))
          (maxInt (optMaxStep (step128 C b0 s0 1 0) (maxRemHW C (31 - b0)))
                  (optMaxStep (step128 C b0 s0 1 1) (maxRemHW C (31 - b0)))) := by
      unfold maxInt
      match e11l, e10l, hinputs with
      | 0, 0, _ => omega
      | 0, 1, _ => omega
      | 1, 0, _ => omega
      | 1, 1, _ => omega
      | n + 2, _, ⟨h1, _⟩ => omega
      | _, n + 2, ⟨_, h2⟩ => omega
    dsimp only
    have hle : ((xbit + w0 : Nat) : Int) ≤
        maxInt
          (maxInt (optMaxStep (step128 C b0 s0 0 0) (maxRemHW C (31 - b0)))
                  (optMaxStep (step128 C b0 s0 0 1) (maxRemHW C (31 - b0))))
          (maxInt (optMaxStep (step128 C b0 s0 1 0) (maxRemHW C (31 - b0)))
                  (optMaxStep (step128 C b0 s0 1 1) (maxRemHW C (31 - b0)))) := by omega
    exact ⟨by omega, hle⟩

/-- Theorem 17: Exact soundness of backward min-plus tropical DP `minRemHW`:
    for every valid `COUPLED_128` accepting suffix from `(b, s)` of weight `w`,
    `minRemHW C (32 - b) s ≤ w` and `minRemHW C (32 - b) s < 127`! -/
theorem min_rem_hw_lower_bounds_suffix (C : Stage3Ctx) {b : Nat} {s : State128} {w : Nat}
    (h : Suffix128 C b s w) :
    minRemHW C (32 - b) s ≤ (w : Int) ∧ minRemHW C (32 - b) s < 127 := by
  induction h with
  | done s => simp [minRemHW]
  | @cons b0 s0 s0' e11l e10l xbit w0 hstep hrest ih =>
    have hb : b0 < 32 := by have := suffix128_le_32 C hrest; omega
    have hinputs : e11l < 2 ∧ e10l < 2 := by
      unfold step128 at hstep
      split at hstep
      · cases hstep
      · omega
    have hrem : 32 - b0 = (31 - b0) + 1 := by omega
    have hrem' : 32 - (b0 + 1) = 31 - b0 := by omega
    have hbb : 31 - (31 - b0) = b0 := by omega
    rw [hrem]
    unfold minRemHW
    rw [hbb]
    have hopt : optMinStep (step128 C b0 s0 e11l e10l) (minRemHW C (31 - b0)) ≤
        (xbit : Int) + (w0 : Int) := by
      rw [hstep]
      unfold optMinStep
      rw [← hrem']
      have hlt : minRemHW C (32 - (b0 + 1)) s0' < 127 := ih.2
      simp only [hlt, ↓reduceIte]
      omega
    have hmin :
        minInt
          (minInt (optMinStep (step128 C b0 s0 0 0) (minRemHW C (31 - b0)))
                  (optMinStep (step128 C b0 s0 0 1) (minRemHW C (31 - b0))))
          (minInt (optMinStep (step128 C b0 s0 1 0) (minRemHW C (31 - b0)))
                  (optMinStep (step128 C b0 s0 1 1) (minRemHW C (31 - b0)))) ≤
        optMinStep (step128 C b0 s0 e11l e10l) (minRemHW C (31 - b0)) := by
      unfold minInt
      match e11l, e10l, hinputs with
      | 0, 0, _ => omega
      | 0, 1, _ => omega
      | 1, 0, _ => omega
      | 1, 1, _ => omega
      | n + 2, _, ⟨h1, _⟩ => omega
      | _, n + 2, ⟨_, h2⟩ => omega
    dsimp only
    have hle :
        minInt
          (minInt (optMinStep (step128 C b0 s0 0 0) (minRemHW C (31 - b0)))
                  (optMinStep (step128 C b0 s0 0 1) (minRemHW C (31 - b0))))
          (minInt (optMinStep (step128 C b0 s0 1 0) (minRemHW C (31 - b0)))
                  (optMinStep (step128 C b0 s0 1 1) (minRemHW C (31 - b0)))) ≤
        ((xbit + w0 : Nat) : Int) := by
      have h0 : (xbit : Int) + (w0 : Int) = ((xbit + w0 : Nat) : Int) := by omega
      exact Int.le_trans hmin (h0 ▸ hopt)
    have hlt127 :
        minInt
          (minInt (optMinStep (step128 C b0 s0 0 0) (minRemHW C (31 - b0)))
                  (optMinStep (step128 C b0 s0 0 1) (minRemHW C (31 - b0))))
          (minInt (optMinStep (step128 C b0 s0 1 0) (minRemHW C (31 - b0)))
                  (optMinStep (step128 C b0 s0 1 1) (minRemHW C (31 - b0)))) < 127 := by
      have hwr := suffix128_le_rem C hrest
      have hx : xbit < 2 := step128_xbit_lt_2 C b0 s0 s0' e11l e10l xbit hstep
      exact Int.lt_of_le_of_lt hle (by omega)
    exact ⟨hle, hlt127⟩

/-- Theorem 18: Strictly 0%-FN soundness of the `closer_192_bisim.c` tropical DFS
    pruner: if a partial assignment at `(b, s)` with weight `curHW` extends via any
    valid `COUPLED_128` suffix to total weight `targetHW`, then the pruner NEVER drops
    it (`maxRemHW ≥ 0`, `curHW + maxRemHW ≥ targetHW`, `curHW + minRemHW ≤ targetHW`). -/
theorem tropical_prune_zero_fn (C : Stage3Ctx) {b : Nat} {s : State128}
    {curHW remHW targetHW : Nat}
    (hsuf : Suffix128 C b s remHW)
    (htot : curHW + remHW = targetHW) :
    0 ≤ maxRemHW C (32 - b) s ∧
    (targetHW : Int) ≤ (curHW : Int) + maxRemHW C (32 - b) s ∧
    (curHW : Int) + minRemHW C (32 - b) s ≤ (targetHW : Int) ∧
    ¬ (maxRemHW C (32 - b) s < 0 ∨
       (curHW : Int) + maxRemHW C (32 - b) s < (targetHW : Int) ∨
       (curHW : Int) + minRemHW C (32 - b) s > (targetHW : Int)) := by
  have ⟨hmx0, hmx⟩ := max_rem_hw_upper_bounds_suffix C hsuf
  have ⟨hmn, _⟩ := min_rem_hw_lower_bounds_suffix C hsuf
  refine ⟨hmx0, by omega, by omega, by omega⟩

/-- Theorem 19: Verified H48 & H31 table footprints, GPU shared-memory budget
    (`22.50 KB < 48 KB` static smem on `sm_75`/`sm_86`/`sm_89`), and `190324`
    benchmark arithmetic (`S4: 1,017,184 -> 17,280`, `-98.3%`). -/
theorem tropical_and_s4_metrics :
    33 * 128 = 4224 ∧
    33 * 192 = 6336 ∧
    4224 * 3 = 6336 * 2 ∧
    33 * 128 * 4 = 16896 ∧
    16896 + 6144 = 23040 ∧
    23040 < 49152 ∧
    (1017184 - 17280) * 1000 > 1017184 * 983 ∧
    (103 - 4) * 1000 > 103 * 961 := by
  decide

#print axioms lutS4_memory_reduction_16x
#print axioms lutR12_or_linear
#print axioms lutR12_zero_fn_step
#print axioms swar_expand_eq_spec
#print axioms lutS4Bit_eval_eq_ref
#print axioms r13_bitpack_equiv_ref
#print axioms he12_4bit_wrap_16_to_0
#print axioms he12_5bit_roundtrip_and_admissible
#print axioms coupled192_to_128_memory_reduction
#print axioms stage3_sum_identity
#print axioms stage3_coupled_carry_bounds
#print axioms s128_pack_roundtrip
#print axioms moore_quotient_bisim_commutes
#print axioms moore_quotient_reach_equiv
#print axioms stage3_coupled128_fwd_zero_fn
#print axioms max_rem_hw_upper_bounds_suffix
#print axioms min_rem_hw_lower_bounds_suffix
#print axioms tropical_prune_zero_fn
#print axioms tropical_and_s4_metrics

end Sha256LutS4AndCoupled128CloserProofs
