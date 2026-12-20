/-!
Pure-kernel Lean 4.35 formalization of Milestone Module #51:
  - Part A (SHA-256 Zero-FN `M3`/`M4` `M9 -> BITS9` Algebraic Pruner Laws):
    - Exact 3-term carry/borrow recurrence for `W12L = KC12 - ch12 - E8L`
      (`c_w ∈ {0, 1, 2}` invariant across all bit positions `0..31`) and exact
      decomposition into Stage-6's 2-term carries (`C12L = KC12 - ch12`,
      `W12L = C12L - E8L`).
    - Exact `s1(W17L ^^^ H32) = s1(W17L) ^^^ 0x00205000` differential mask
      and iff zero-carry necessity at Step-8 bits `{12, 14, 21}` (`xW12 =
      0x00205000`).
    - Exact RREF equivalence of `BITS9` (`s0(W12L) &&& 0x14044aa8 = s1(W16L)
      &&& 0x14044aa8`, i.e. FIPS output bits `{3, 5, 7, 9, 11, 14, 18, 26, 28}`
      closing across the 6 disjoint `W12L` parity chains including tap steps
      `b ∈ {6, 10, 17, 18, 23, 25, 27, 29, 31}`): proves the reduced chain
      equations and 6-bit parallel `b9Step` state machine are 100% logically
      equivalent to the original FIPS `s0` parity system (zero false negatives
      and zero false positives).
    - Exact Galois adjointness of `b9RevStep` used by Stage-5 `REV3[33][24]`
      (under the live-mask invariant `r &&& b9M0 k = r` at closing taps).
    - Exact `u = E8L[31]` parameterization of `M9` (`S1(E8L)[6, 20, 25]`) and
      iff soundness of the early Stage-6 checks at `b = 18` and `b = 26`
      (eliminating `E8L[31]` with zero false negatives).
    - Combined end-to-end Stage-6 zero-FN theorem and concrete non-vacuous
      witness on canonical `190324` (`core_kat190324_m9opt_win001`, plus
      negative witnesses proving non-triviality).
  - Part B (SHA-256 R=39 `v9.1` Bit-Exact Gate-Cut Identities, `B1..B8 + B9a`
    and Tier-2 `B9b`):
    - `B1`: `s2_fin_drain_slice` `FIN14/15/16/17` hoists and `inv_c` cancellation
      over all `Bool` flags and 29 `BitVec 8` inputs.
    - `B2a`/`B2b`: `push_bb6_univ_branchless` 6-bit `BitVec 8` parity (removing
      `Xv0` and `select32`) and 5-bit 3-to-2 CSA ripple-carry parity variant.
    - `B3`: `scalar_reconstruct_y_v86` `R_A`/`R_B` hoist (general and `HYPER`
      `0x009a9 / 0x6e1 / 0x7e1` instantiation).
    - `B4`: `s1_epil_u64` `INV & 0xf = 1` hoist across all 8 lanes (`K_sc[0..3]`
      invariance, 1-bit `K_sc[4]` derivation, and `s0a0..2` / `k0m` sharing).
    - `B5`: `handle_true_claw` algebraic CSE (`t_sm`, `cp`, `cn2`, `~S0 + ~cv5`)
      and 1-bit `fib` XOR substitution.
    - `B6`: `v86_run_online_window` (`cv3` cancellation, `K0`/`K1` folding) and
      `compress39_b0_w15_reg` `K38` fold into `(IV_E, IV_A)`.
    - `B7a` & `B8` waterfall ledger exactness (`-3,950,196,622 g/SW` Drop-in
      `85,988,873,802 -> 82,038,677,180`; `-5,398,156,772 g/SW` Tier-2
      `-> 80,590,717,030`) and `FIN17 HI = 39,683 < 2^16`.
    - `B9a`: `LFSR6` (`x^6 + x^5 + 1`) exact maximal period `P = 63`, bijection
      on nonzero `BitVec 6` states, universal abort-at-`K+1` theorem, and
      `K = 38,500,000` instantiation.
    - `B9b`: Deterministic binary ripple borrow down-counter exact abort-at-`k+1`
      theorem for arbitrary bit-width `w` and `k < 2^w`.

Attribution:
  - SHA-256 Double-Claw / `< 2^80` research credits Dariia Porechna
    (`@dariolina`, valid Yukon submission
    `ef0e26f8-c821-488c-9326-8eaf0b223028`).
  - Wave 41-42 pruning, zero-rotation closer, and R=39 `v9.0`/`v9.1` engineering
    credit Lamb (`@lamb356`) and CyberAxe (`@Jbenisek`, `8d692357`).
  - Comparative hash-trail / differential formalization research credits
    Devon Jonte and Li et al. (ePrint 2026/1120).

All proofs verify directly in the Lean 4.35 kernel using only standard
foundations (`propext`, `Classical.choice`, `Quot.sound`, or none).
-/

namespace Sha256M9PrunerAndV91CutsProofs

-- ============================================================================
-- Section 0: Pure-Kernel FIPS-180-4 Primitives & `BitVec` Helpers
-- ============================================================================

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

def H32 : BitVec 32 := 0x80000000#32
def W12_ZC_MASK : BitVec 32 := 0x00205000#32
def BITS9_MASK : BitVec 32 := 0x14044aa8#32

private theorem bv_sub_eq {w : Nat} (x y : BitVec w) : x - y = x + (-y) :=
  BitVec.sub_eq_add_neg x y

private theorem bv_neg_eq_not_add_one {w : Nat} (x : BitVec w) :
    -x = ~~~x + 1#w := by
  rw [BitVec.neg_eq_not_add]

private theorem bv_neg_add {w : Nat} (x y : BitVec w) : -(x + y) = (-x) + (-y) := by
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem bv_neg_neg {w : Nat} (x : BitVec w) : -(-x) = x :=
  BitVec.neg_neg

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + (-x) = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : (-x) + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_add_sub_cancel {w : Nat} (x y : BitVec w) : x + y - y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_add_cancel {w : Nat} (x y : BitVec w) : x - y + y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_neg_add_self, BitVec.add_zero]

private theorem bv_not_xor_left {w : Nat} (x y : BitVec w) : ~~~(x ^^^ y) = (~~~x) ^^^ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem bv_not_xor_right {w : Nat} (x y : BitVec w) : ~~~(x ^^^ y) = x ^^^ (~~~y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem bv_xor_not_cancel_self {w : Nat} (x : BitVec w) : ~~~(~~~x) = x :=
  BitVec.not_not

private def bv_bit_nat (x : BitVec 32) (b : Nat) : Nat := (x.getLsbD b).toNat

private theorem bv_bit_nat_le_one (x : BitVec 32) (b : Nat) : bv_bit_nat x b ≤ 1 := by
  unfold bv_bit_nat
  cases x.getLsbD b <;> decide

private theorem bv_bit_not_eq (x : BitVec 32) {b : Nat} (hb : b < 32) :
    bv_bit_nat (~~~x) b = 1 - bv_bit_nat x b := by
  unfold bv_bit_nat
  simp only [BitVec.getLsbD_not, hb, decide_true, Bool.true_and]
  cases x.getLsbD b <;> decide

private theorem nat_mod_pow_succ (u b : Nat) :
    u % 2 ^ (b + 1) = u % 2 ^ b + (u / 2 ^ b % 2) * 2 ^ b := by
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have h1 : (u % (2 ^ b * 2)) / 2 ^ b = u / 2 ^ b % 2 := Nat.mod_mul_right_div_self u (2 ^ b) 2
  have h2 : (u % (2 ^ b * 2)) % 2 ^ b = u % 2 ^ b := Nat.mod_mod_of_dvd u ⟨2, rfl⟩
  have hdiv := Nat.div_add_mod (u % (2 ^ b * 2)) (2 ^ b)
  rw [Nat.pow_succ, ← h1, ← h2]
  rw [Nat.mul_comm (u % (2 ^ b * 2) / 2 ^ b) (2 ^ b), Nat.add_comm]
  exact hdiv.symm

private theorem nat_bit_eq_div_mod (n b : Nat) :
    (n.testBit b).toNat = (n / 2 ^ b) % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hm : n / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by omega)
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with
  | inl h1 => simp [h1]
  | inr h0 =>
    have : n / 2 ^ b % 2 = 0 := by omega
    simp [this]

private theorem nat_div_pow_succ_eq (a b : Nat) :
    a / 2 ^ (b + 1) = (a / 2 ^ b) / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem add_mod_pow_succ_div (x y c b : Nat) :
    (x % 2 ^ (b + 1) + y % 2 ^ (b + 1) + c) / 2 ^ (b + 1) =
    ((x / 2 ^ b) % 2 + (y / 2 ^ b) % 2 + (x % 2 ^ b + y % 2 ^ b + c) / 2 ^ b) / 2 := by
  rw [nat_mod_pow_succ x b, nat_mod_pow_succ y b, nat_div_pow_succ_eq]
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have hsum :
      x % 2 ^ b + x / 2 ^ b % 2 * 2 ^ b + (y % 2 ^ b + y / 2 ^ b % 2 * 2 ^ b) + c =
      (x % 2 ^ b + y % 2 ^ b + c) + (x / 2 ^ b % 2 + y / 2 ^ b % 2) * 2 ^ b := by
    rw [Nat.add_mul]; omega
  rw [hsum, Nat.add_mul_div_right _ _ hpow]
  omega

private theorem add3_mod_pow_succ_div (x y z c b : Nat) :
    (x % 2 ^ (b + 1) + y % 2 ^ (b + 1) + z % 2 ^ (b + 1) + c) / 2 ^ (b + 1) =
    ((x / 2 ^ b) % 2 + (y / 2 ^ b) % 2 + (z / 2 ^ b) % 2 +
      (x % 2 ^ b + y % 2 ^ b + z % 2 ^ b + c) / 2 ^ b) / 2 := by
  rw [nat_mod_pow_succ x b, nat_mod_pow_succ y b, nat_mod_pow_succ z b, nat_div_pow_succ_eq]
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have hsum :
      x % 2 ^ b + x / 2 ^ b % 2 * 2 ^ b +
      (y % 2 ^ b + y / 2 ^ b % 2 * 2 ^ b) +
      (z % 2 ^ b + z / 2 ^ b % 2 * 2 ^ b) + c =
      (x % 2 ^ b + y % 2 ^ b + z % 2 ^ b + c) +
      (x / 2 ^ b % 2 + y / 2 ^ b % 2 + z / 2 ^ b % 2) * 2 ^ b := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  rw [hsum, Nat.add_mul_div_right _ _ hpow]
  omega

private theorem add_div_pow_mod2 (x y z c b : Nat) :
    ((x + y + z + c) / 2 ^ b) % 2 =
    ((x / 2 ^ b) % 2 + (y / 2 ^ b) % 2 + (z / 2 ^ b) % 2 +
      (x % 2 ^ b + y % 2 ^ b + z % 2 ^ b + c) / 2 ^ b) % 2 := by
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have hsplit :
      x + y + z + c =
      (x % 2 ^ b + y % 2 ^ b + z % 2 ^ b + c) +
      (x / 2 ^ b + y / 2 ^ b + z / 2 ^ b) * 2 ^ b := by
    have hx := Nat.div_add_mod x (2 ^ b)
    have hy := Nat.div_add_mod y (2 ^ b)
    have hz := Nat.div_add_mod z (2 ^ b)
    rw [Nat.mul_comm] at hx hy hz
    rw [Nat.add_mul, Nat.add_mul]
    omega
  rw [hsplit, Nat.add_mul_div_right _ _ hpow]
  omega

private theorem bv_xor_eq_add_of_disjoint {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) :
    x ^^^ y = x + y := by
  have hadd_le : ∀ m (p q : Nat), (∀ i < m, (p.testBit i && q.testBit i) = false) →
      p % 2 ^ m + q % 2 ^ m < 2 ^ m := by
    intro m; induction m with
    | zero => intro p q _; simp [Nat.mod_one]
    | succ m ihm =>
      intro p q hd
      have hprev := ihm p q (fun i hi => hd i (by omega))
      have hbm := hd m (by omega)
      rw [nat_mod_pow_succ p m, nat_mod_pow_succ q m]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at hbm
      have hp := Nat.mod_lt (p / 2 ^ m) (by omega : 0 < 2)
      have hq := Nat.mod_lt (q / 2 ^ m) (by omega : 0 < 2)
      have hm_pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]
      by_cases h1 : p / 2 ^ m % 2 = 1
      · have h2 : q / 2 ^ m % 2 = 0 := by simp [h1] at hbm; omega
        rw [h1, h2]; omega
      · have h10 : p / 2 ^ m % 2 = 0 := by omega
        rw [h10]
        by_cases h2 : q / 2 ^ m % 2 = 1
        · rw [h2]; omega
        · have h20 : q / 2 ^ m % 2 = 0 := by omega
          rw [h20]; omega
  have hnat : ∀ n (a b : Nat), (∀ i < n, (a.testBit i && b.testBit i) = false) →
      (a ^^^ b) % 2 ^ n = (a + b) % 2 ^ n := by
    intro n; induction n with
    | zero => intro a b _; simp [Nat.mod_one]
    | succ n ih =>
      intro a b hdisj
      have hlo := ih a b (fun i hi => hdisj i (by omega))
      have hcarry : (a % 2 ^ n + b % 2 ^ n) / 2 ^ n = 0 :=
        Nat.div_eq_of_lt (hadd_le n a b (fun i hi => hdisj i (by omega)))
      rw [nat_mod_pow_succ (a ^^^ b) n, hlo, nat_mod_pow_succ (a + b) n]
      have hdiv_xor : (a ^^^ b) / 2 ^ n % 2 = ((a / 2 ^ n) % 2 + (b / 2 ^ n) % 2) % 2 := by
        rw [← nat_bit_eq_div_mod (a ^^^ b) n, Nat.testBit_xor,
            Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have ha := Nat.mod_lt (a / 2 ^ n) (by omega : 0 < 2)
        have hb := Nat.mod_lt (b / 2 ^ n) (by omega : 0 < 2)
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with ha1 | ha0 <;>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with hb1 | hb0 <;> simp_all
      have hdiv_add : (a + b) / 2 ^ n % 2 = ((a / 2 ^ n) % 2 + (b / 2 ^ n) % 2) % 2 := by
        have hs := add_div_pow_mod2 a b 0 0 n
        simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero, hcarry] at hs
        exact hs
      rw [hdiv_xor, hdiv_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add]
  have h1 := hnat w x.toNat y.toNat (fun i hi => by
    have hbit := congrArg (fun v : BitVec w => v.getLsbD i) h
    change (x.toNat.testBit i && y.toNat.testBit i) = false
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD] using hbit)
  rwa [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)] at h1

private theorem bv_add_eq_xor_add_mul_and {w : Nat} (x y : BitVec w) :
    x + y = (x ^^^ y) + 2#w * (x &&& y) := by
  have hfull : ∀ s a b : Nat, a + b ≤ s → a + b = (a ^^^ b) + 2 * (a &&& b) := by
    intro s; induction s with
    | zero =>
      intro a b hle
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp
    | succ s ih =>
      intro a b hle
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · have hih := ih (a / 2) (b / 2) (by omega)
        have hxm : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
          have h := Nat.testBit_xor a b 0
          rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          have hx : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rcases hx with h3 | h3
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
        have ham : (a &&& b) % 2 = (a % 2) * (b % 2) := by
          have h := Nat.testBit_and a b 0
          rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          have hn : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rcases hn with h3 | h3
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
        have hxd : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor,
              Nat.testBit_div_two, Nat.testBit_div_two]
        have had : (a &&& b) / 2 = a / 2 &&& b / 2 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and,
              Nat.testBit_div_two, Nat.testBit_div_two]
        have ha_sp := Nat.div_add_mod a 2
        have hb_sp := Nat.div_add_mod b 2
        have hx_sp := Nat.div_add_mod (a ^^^ b) 2
        have hn_sp := Nat.div_add_mod (a &&& b) 2
        have hbits : a % 2 + b % 2 = (a % 2 + b % 2) % 2 + 2 * ((a % 2) * (b % 2)) := by
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2] <;> decide
        omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_and,
             BitVec.toNat_ofNat]
  have hf := hfull (x.toNat + y.toNat) x.toNat y.toNat (Nat.le_refl _)
  cases w with
  | zero => simp [Nat.mod_one]
  | succ k =>
    cases k with
    | zero =>
      have hx : x.toNat = 0 ∨ x.toNat = 1 := by have := x.isLt; omega
      have hy : y.toNat = 0 ∨ y.toNat = 1 := by have := y.isLt; omega
      have : (2 ^ 1 : Nat) = 2 := rfl
      rw [this]
      rcases hx with hx0 | hx0 <;> rcases hy with hy0 | hy0 <;>
        (rw [hx0, hy0]; decide)
    | succ m =>
      have h2lt : 2 < 2 ^ (m + 2) := by
        have : 4 ≤ 2 ^ (m + 2) := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ m + 2 by omega)
          simpa using this
        omega
      rw [Nat.mod_eq_of_lt h2lt]
      have hstep :
          ((x.toNat ^^^ y.toNat) + 2 * (x.toNat &&& y.toNat) % 2 ^ (m + 2)) % 2 ^ (m + 2) =
          ((x.toNat ^^^ y.toNat) + 2 * (x.toNat &&& y.toNat)) % 2 ^ (m + 2) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hstep, ← hf]

-- ============================================================================
-- Part A: Helium H6 Zero-FN `M3`/`M4` `M9 -> BITS9` Algebraic Pruner Laws
-- ============================================================================

/-- 3-term Stage-5 carry sequence for `W12L = KC12 - ch12 - E8L`
    (`KC12 + ~~~ch12 + ~~~E8L + 2`, initialized with `c_w 0 = 2`). -/
def w12Carry3 (kc ch e8 : BitVec 32) : Nat → Nat
  | 0 => 2
  | b + 1 =>
    (bv_bit_nat kc b + (1 - bv_bit_nat ch b) + (1 - bv_bit_nat e8 b) + w12Carry3 kc ch e8 b) / 2

def w12Sum3 (kc ch e8 : BitVec 32) (b : Nat) : Nat :=
  bv_bit_nat kc b + (1 - bv_bit_nat ch b) + (1 - bv_bit_nat e8 b) + w12Carry3 kc ch e8 b

/-- 2-term carry sequence for `C12L = KC12 - ch12` (initialized with `1`). -/
def c12Carry (kc ch : BitVec 32) : Nat → Nat
  | 0 => 1
  | b + 1 =>
    (bv_bit_nat kc b + (1 - bv_bit_nat ch b) + c12Carry kc ch b) / 2

def c12Sum (kc ch : BitVec 32) (b : Nat) : Nat :=
  bv_bit_nat kc b + (1 - bv_bit_nat ch b) + c12Carry kc ch b

/-- 2-term Stage-6 carry sequence for `W12L = C12L - E8L` (initialized with `1`). -/
def w12Carry2 (c12 e8 : BitVec 32) : Nat → Nat
  | 0 => 1
  | b + 1 =>
    (bv_bit_nat c12 b + (1 - bv_bit_nat e8 b) + w12Carry2 c12 e8 b) / 2

def w12Sum2 (c12 e8 : BitVec 32) (b : Nat) : Nat :=
  bv_bit_nat c12 b + (1 - bv_bit_nat e8 b) + w12Carry2 c12 e8 b

/-- **A1: 3-Term Carry Invariant `c_w ∈ {0, 1, 2}`:**
    Across every bit step `b`, the carry state of `KC12 - ch12 - E8L` stays
    strictly bounded by `2` (`w12Carry3 ∈ {0, 1, 2}`), validating the 3-state
    carry representation inside `run_s5_m3_fwd`, `run_s5_m4_fwd`, and
    `build_s5_rev3`. -/
theorem w12_carry_invariant_lt3 (kc ch e8 : BitVec 32) (b : Nat) :
    w12Carry3 kc ch e8 b ≤ 2 := by
  induction b with
  | zero => unfold w12Carry3; omega
  | succ b ih =>
    unfold w12Carry3
    have h1 := bv_bit_nat_le_one kc b
    have h2 := bv_bit_nat_le_one ch b
    have h3 := bv_bit_nat_le_one e8 b
    omega

private theorem w12Carry3_closed (kc ch e8 : BitVec 32) {b : Nat} (hb : b ≤ 32) :
    w12Carry3 kc ch e8 b =
    (kc.toNat % 2 ^ b + (~~~ch).toNat % 2 ^ b + (~~~e8).toNat % 2 ^ b + 2) / 2 ^ b := by
  induction b with
  | zero => simp [w12Carry3, Nat.mod_one]
  | succ b ih =>
    have hlt : b < 32 := by omega
    rw [w12Carry3, ih (by omega), add3_mod_pow_succ_div]
    have hk : bv_bit_nat kc b = (kc.toNat / 2 ^ b) % 2 := nat_bit_eq_div_mod kc.toNat b
    have hc : 1 - bv_bit_nat ch b = ((~~~ch).toNat / 2 ^ b) % 2 := by
      rw [← bv_bit_not_eq ch hlt]
      exact nat_bit_eq_div_mod (~~~ch).toNat b
    have he : 1 - bv_bit_nat e8 b = ((~~~e8).toNat / 2 ^ b) % 2 := by
      rw [← bv_bit_not_eq e8 hlt]
      exact nat_bit_eq_div_mod (~~~e8).toNat b
    rw [hk, hc, he]

private theorem w12_sub_eq_add_not_two (kc ch e8 : BitVec 32) :
    kc - ch - e8 = kc + (~~~ch) + (~~~e8) + 2#32 := by
  rw [bv_sub_eq, bv_sub_eq, bv_neg_eq_not_add_one ch, bv_neg_eq_not_add_one e8]
  have h1 : (kc + (~~~ch + 1#32)) + (~~~e8 + 1#32) = kc + (~~~ch) + (~~~e8) + (1#32 + 1#32) := by
    ac_rfl
  rw [h1]
  rfl

/-- **A2: Exact 3-Term Bit-Step Equivalence for `W12L = KC12 - ch12 - E8L`:**
    For every bit `b < 32`, `w12Sum3 kc ch e8 b % 2` equals the exact FIPS
    32-bit difference bit `(KC12 - ch12 - E8L)[b]`, and
    `w12Sum3 = W12L[b] + 2 * w12Carry3 (b + 1)`. -/
theorem w12_three_term_carry_exact (kc ch e8 : BitVec 32) {b : Nat} (hb : b < 32) :
    bv_bit_nat (kc - ch - e8) b = w12Sum3 kc ch e8 b % 2 ∧
    w12Sum3 kc ch e8 b = bv_bit_nat (kc - ch - e8) b + 2 * w12Carry3 kc ch e8 (b + 1) := by
  have hbit : bv_bit_nat (kc - ch - e8) b = w12Sum3 kc ch e8 b % 2 := by
    rw [w12_sub_eq_add_not_two]
    unfold bv_bit_nat w12Sum3
    have hpow : 2 ^ b ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    have htoNat : (kc + (~~~ch) + (~~~e8) + 2#32).toNat =
        (kc.toNat + (~~~ch).toNat + (~~~e8).toNat + 2) % 2 ^ 32 := by
      simp [BitVec.toNat_add]
    have hdiv_mod :
        ((kc.toNat + (~~~ch).toNat + (~~~e8).toNat + 2) % 2 ^ 32 / 2 ^ b) % 2 =
        ((kc.toNat + (~~~ch).toNat + (~~~e8).toNat + 2) / 2 ^ b) % 2 := by
      have heq : 2 ^ 32 = 2 ^ b * 2 ^ (32 - b) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [heq, Nat.mod_mul_right_div_self]
      have hdvd : 2 ∣ 2 ^ (32 - b) := by
        have hpos : 32 - b = (32 - b - 1) + 1 := by omega
        rw [hpos, Nat.pow_succ]
        exact ⟨2 ^ (32 - b - 1), by omega⟩
      exact Nat.mod_mod_of_dvd _ hdvd
    change ((kc + (~~~ch) + (~~~e8) + 2#32).toNat.testBit b).toNat = _
    rw [nat_bit_eq_div_mod, htoNat, hdiv_mod, add_div_pow_mod2]
    rw [w12Carry3_closed kc ch e8 (by omega)]
    have hk : bv_bit_nat kc b = (kc.toNat / 2 ^ b) % 2 := nat_bit_eq_div_mod kc.toNat b
    have hc : 1 - bv_bit_nat ch b = ((~~~ch).toNat / 2 ^ b) % 2 := by
      rw [← bv_bit_not_eq ch hb]; exact nat_bit_eq_div_mod (~~~ch).toNat b
    have he : 1 - bv_bit_nat e8 b = ((~~~e8).toNat / 2 ^ b) % 2 := by
      rw [← bv_bit_not_eq e8 hb]; exact nat_bit_eq_div_mod (~~~e8).toNat b
    rw [← hk, ← hc, ← he]
  refine ⟨hbit, ?_⟩
  rw [hbit]
  unfold w12Carry3 w12Sum3
  omega

/-- **A3: Stage-5 / Stage-6 Carry Decomposition Equivalence:**
    Stage-5's 3-term carry `c_w ∈ {0, 1, 2}` equals the exact sum of the
    `C12L = KC12 - ch12` carry (`∈ {0, 1}`) and Stage-6's `W12L = C12L - E8L`
    carry (`∈ {0, 1}`), and both yield the identical bit `W12L[b]` for every
    `b < 32`. -/
theorem w12_two_term_carry_equiv (kc ch e8 : BitVec 32) {b : Nat} (hb : b < 32) :
    c12Carry kc ch b ≤ 1 ∧
    w12Carry2 (kc - ch) e8 b ≤ 1 ∧
    w12Carry3 kc ch e8 b = c12Carry kc ch b + w12Carry2 (kc - ch) e8 b ∧
    w12Sum3 kc ch e8 b % 2 = w12Sum2 (kc - ch) e8 b % 2 := by
  have hc12_le : ∀ n, c12Carry kc ch n ≤ 1 := by
    intro n; induction n with
    | zero => unfold c12Carry; omega
    | succ n ih =>
      unfold c12Carry
      have h1 := bv_bit_nat_le_one kc n
      have h2 := bv_bit_nat_le_one ch n
      omega
  have hw2_le : ∀ n, w12Carry2 (kc - ch) e8 n ≤ 1 := by
    intro n; induction n with
    | zero => unfold w12Carry2; omega
    | succ n ih =>
      unfold w12Carry2
      have h1 := bv_bit_nat_le_one (kc - ch) n
      have h2 := bv_bit_nat_le_one e8 n
      omega
  have hc12_bit : ∀ n < 32, bv_bit_nat (kc - ch) n = c12Sum kc ch n % 2 := by
    intro n hn
    have hclosed : ∀ m ≤ 32, c12Carry kc ch m =
        (kc.toNat % 2 ^ m + (~~~ch).toNat % 2 ^ m + 1) / 2 ^ m := by
      intro m hm; induction m with
      | zero => simp [c12Carry, Nat.mod_one]
      | succ m ih =>
        have hlt : m < 32 := by omega
        rw [c12Carry, ih (by omega)]
        have h := add3_mod_pow_succ_div kc.toNat (~~~ch).toNat 0 1 m
        simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div] at h
        rw [h]
        have hk : bv_bit_nat kc m = (kc.toNat / 2 ^ m) % 2 := nat_bit_eq_div_mod kc.toNat m
        have hc : 1 - bv_bit_nat ch m = ((~~~ch).toNat / 2 ^ m) % 2 := by
          rw [← bv_bit_not_eq ch hlt]; exact nat_bit_eq_div_mod (~~~ch).toNat m
        rw [hk, hc]
    have hsub : kc - ch = kc + (~~~ch) + 1#32 := by
      rw [bv_sub_eq, bv_neg_eq_not_add_one ch, BitVec.add_assoc]
    rw [hsub]
    unfold bv_bit_nat c12Sum
    have htoNat : (kc + (~~~ch) + 1#32).toNat = (kc.toNat + (~~~ch).toNat + 1) % 2 ^ 32 := by
      simp [BitVec.toNat_add]
    have hdiv_mod :
        ((kc.toNat + (~~~ch).toNat + 1) % 2 ^ 32 / 2 ^ n) % 2 =
        ((kc.toNat + (~~~ch).toNat + 1) / 2 ^ n) % 2 := by
      have heq : 2 ^ 32 = 2 ^ n * 2 ^ (32 - n) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [heq, Nat.mod_mul_right_div_self]
      have hdvd : 2 ∣ 2 ^ (32 - n) := by
        have hpos : 32 - n = (32 - n - 1) + 1 := by omega
        rw [hpos, Nat.pow_succ]
        exact ⟨2 ^ (32 - n - 1), by omega⟩
      exact Nat.mod_mod_of_dvd _ hdvd
    change ((kc + (~~~ch) + 1#32).toNat.testBit n).toNat = _
    rw [nat_bit_eq_div_mod, htoNat, hdiv_mod]
    have hsplit := add_div_pow_mod2 kc.toNat (~~~ch).toNat 0 1 n
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div] at hsplit
    rw [hsplit, hclosed n (by omega)]
    have hk : bv_bit_nat kc n = (kc.toNat / 2 ^ n) % 2 := nat_bit_eq_div_mod kc.toNat n
    have hc : 1 - bv_bit_nat ch n = ((~~~ch).toNat / 2 ^ n) % 2 := by
      rw [← bv_bit_not_eq ch hn]; exact nat_bit_eq_div_mod (~~~ch).toNat n
    rw [← hk, ← hc]
  have hw2_bit : ∀ n < 32, bv_bit_nat (kc - ch - e8) n = w12Sum2 (kc - ch) e8 n % 2 := by
    intro n hn
    have hclosed : ∀ m ≤ 32, w12Carry2 (kc - ch) e8 m =
        ((kc - ch).toNat % 2 ^ m + (~~~e8).toNat % 2 ^ m + 1) / 2 ^ m := by
      intro m hm; induction m with
      | zero => simp [w12Carry2, Nat.mod_one]
      | succ m ih =>
        have hlt : m < 32 := by omega
        rw [w12Carry2, ih (by omega)]
        have h := add3_mod_pow_succ_div (kc - ch).toNat (~~~e8).toNat 0 1 m
        simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div] at h
        rw [h]
        have hk : bv_bit_nat (kc - ch) m = ((kc - ch).toNat / 2 ^ m) % 2 :=
          nat_bit_eq_div_mod (kc - ch).toNat m
        have he : 1 - bv_bit_nat e8 m = ((~~~e8).toNat / 2 ^ m) % 2 := by
          rw [← bv_bit_not_eq e8 hlt]; exact nat_bit_eq_div_mod (~~~e8).toNat m
        rw [hk, he]
    have hsub : kc - ch - e8 = (kc - ch) + (~~~e8) + 1#32 := by
      rw [bv_sub_eq, bv_neg_eq_not_add_one e8, BitVec.add_assoc]
    rw [hsub]
    unfold bv_bit_nat w12Sum2
    have htoNat : ((kc - ch) + (~~~e8) + 1#32).toNat =
        ((kc - ch).toNat + (~~~e8).toNat + 1) % 2 ^ 32 := by
      simp [BitVec.toNat_add]
      omega
    have hdiv_mod :
        (((kc - ch).toNat + (~~~e8).toNat + 1) % 2 ^ 32 / 2 ^ n) % 2 =
        (((kc - ch).toNat + (~~~e8).toNat + 1) / 2 ^ n) % 2 := by
      have heq : 2 ^ 32 = 2 ^ n * 2 ^ (32 - n) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [heq, Nat.mod_mul_right_div_self]
      have hdvd : 2 ∣ 2 ^ (32 - n) := by
        have hpos : 32 - n = (32 - n - 1) + 1 := by omega
        rw [hpos, Nat.pow_succ]
        exact ⟨2 ^ (32 - n - 1), by omega⟩
      exact Nat.mod_mod_of_dvd _ hdvd
    change (((kc - ch) + (~~~e8) + 1#32).toNat.testBit n).toNat = _
    rw [nat_bit_eq_div_mod, htoNat, hdiv_mod]
    have hsplit := add_div_pow_mod2 (kc - ch).toNat (~~~e8).toNat 0 1 n
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div] at hsplit
    rw [hsplit, hclosed n (by omega)]
    have hk : bv_bit_nat (kc - ch) n = ((kc - ch).toNat / 2 ^ n) % 2 :=
      nat_bit_eq_div_mod (kc - ch).toNat n
    have he : 1 - bv_bit_nat e8 n = ((~~~e8).toNat / 2 ^ n) % 2 := by
      rw [← bv_bit_not_eq e8 hn]; exact nat_bit_eq_div_mod (~~~e8).toNat n
    rw [← hk, ← he]
  have hcarry_eq : ∀ n ≤ 32, w12Carry3 kc ch e8 n = c12Carry kc ch n + w12Carry2 (kc - ch) e8 n := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      have hlt : n < 32 := by omega
      have hcs_le : c12Sum kc ch n = bv_bit_nat (kc - ch) n + 2 * c12Carry kc ch (n + 1) := by
        rw [hc12_bit n hlt]; unfold c12Carry c12Sum; omega
      have hsum_eq : w12Sum3 kc ch e8 n =
          2 * c12Carry kc ch (n + 1) + w12Sum2 (kc - ch) e8 n := by
        unfold w12Sum3 w12Sum2
        rw [ih (by omega)]
        have : bv_bit_nat kc n + (1 - bv_bit_nat ch n) + c12Carry kc ch n = c12Sum kc ch n := rfl
        omega
      change w12Sum3 kc ch e8 n / 2 = c12Carry kc ch (n + 1) + w12Carry2 (kc - ch) e8 (n + 1)
      rw [hsum_eq]
      unfold w12Carry2 w12Sum2
      omega
  refine ⟨hc12_le b, hw2_le b, hcarry_eq b (by omega), ?_⟩
  rw [← (w12_three_term_carry_exact kc ch e8 hb).1, hw2_bit b hb]

/-- **A4: `s1` Bit-31 Differential Mask Identity:**
    Flipping bit 31 of `W17L` flips exactly bits `{12, 14, 21}` (`0x00205000`)
    in `s1(W17L)`. -/
theorem s1_flip_bit31_xor_mask (w17 : BitVec 32) :
    s1 (w17 ^^^ H32) = s1 w17 ^^^ W12_ZC_MASK := by
  have hlin : s1 (w17 ^^^ H32) = s1 w17 ^^^ s1 H32 := by
    have hlin_b : ∀ (a1 a2 b1 b2 c1 c2 : Bool),
        (((a1 ^^ a2) ^^ (b1 ^^ b2)) ^^ (c1 ^^ c2)) = (((a1 ^^ b1) ^^ c1) ^^ ((a2 ^^ b2) ^^ c2)) := by
      intro a1 a2 b1 b2 c1 c2
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [s1, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight,
               hi, decide_true, Bool.true_and]
    split <;> split <;> exact hlin_b _ _ _ _ _ _
  rw [hlin]
  have hs1H : s1 H32 = W12_ZC_MASK := by decide
  rw [hs1H]

private theorem xor_sub_mask12_14_21_toNat (x : BitVec 32) :
    let m := W12_ZC_MASK
    let d12 : Int := if x.getLsbD 12 then -(2 ^ 12 : Int) else (2 ^ 12 : Int)
    let d14 : Int := if x.getLsbD 14 then -(2 ^ 14 : Int) else (2 ^ 14 : Int)
    let d21 : Int := if x.getLsbD 21 then -(2 ^ 21 : Int) else (2 ^ 21 : Int)
    (x ^^^ m) - x = BitVec.ofInt 32 (d12 + d14 + d21) := by
  intro m d12 d14 d21
  have hstep : ∀ (y : BitVec 32) (k : Nat), k < 31 →
      (y ^^^ (1#32 <<< k)) - y =
      BitVec.ofInt 32 (if y.getLsbD k then -(2 ^ k : Int) else (2 ^ k : Int)) := by
    intro y k hk
    have hpow_lt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hmask_toNat : (1#32 <<< k).toNat = 2 ^ k := by
      simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hpow_lt, Nat.shiftLeft_eq]
    cases hb : y.getLsbD k with
    | false =>
      have hy_xor : (y ^^^ (1#32 <<< k)) = y + (1#32 <<< k) := by
        apply BitVec.eq_of_toNat_eq
        have hdisj : y &&& (1#32 <<< k) = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
            BitVec.getLsbD_zero]
          by_cases hik : i = k
          · subst hik; simpa [hi, BitVec.getLsbD] using hb
          · by_cases hlt : i < k
            · simp [hi, hlt]
            · have hne : i - k ≠ 0 := by omega
              simp [hi, hlt, hne]
        have hadd := bv_xor_eq_add_of_disjoint y (1#32 <<< k) hdisj
        exact congrArg BitVec.toNat hadd
      rw [hy_xor]
      rw [show y + 1#32 <<< k - y = 1#32 <<< k + y - y by rw [BitVec.add_comm]]
      rw [bv_add_sub_cancel]
      apply BitVec.eq_of_toNat_eq
      rw [hmask_toNat]
      simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofInt]
      have hcast : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := by simp
      rw [hcast]
      have hle_int : (0 : Int) ≤ (2 ^ k : Int) := by
        exact_mod_cast (Nat.zero_le (2 ^ k))
      have hlt_int : (2 ^ k : Int) < (2 ^ 32 : Int) := by
        exact_mod_cast hpow_lt
      rw [Int.emod_eq_of_lt hle_int hlt_int]
      exact (Int.toNat_natCast (2 ^ k)).symm
    | true =>
      have hy_xor : y = (y ^^^ (1#32 <<< k)) + (1#32 <<< k) := by
        have hdisj : (y ^^^ (1#32 <<< k)) &&& (1#32 <<< k) = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_one, BitVec.getLsbD_zero]
          by_cases hik : i = k
          · subst hik; simpa [hi, BitVec.getLsbD] using hb
          · by_cases hlt : i < k
            · simp [hi, hlt]
            · have hne : i - k ≠ 0 := by omega
              simp [hi, hlt, hne]
        have hadd := bv_xor_eq_add_of_disjoint (y ^^^ (1#32 <<< k)) (1#32 <<< k) hdisj
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at hadd
        exact hadd
      have hsub : (y ^^^ (1#32 <<< k)) - y = -(1#32 <<< k) := by
        have h1 : (y ^^^ (1#32 <<< k)) - ((y ^^^ (1#32 <<< k)) + (1#32 <<< k)) = -(1#32 <<< k) := by
          rw [bv_sub_eq, bv_neg_add, ← BitVec.add_assoc, bv_add_neg_self, BitVec.zero_add]
        conv => lhs; rhs; rw [hy_xor]
        exact h1
      rw [hsub]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_neg, hmask_toNat]
      simp only [ite_true, BitVec.toNat_ofInt]
      have hcast : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := by simp
      have hmod : (-(2 ^ k : Int)) % (2 ^ 32 : Int) = ((2 ^ 32 - 2 ^ k : Nat) : Int) := by
        have hlt_int : (2 ^ k : Int) < (2 ^ 32 : Int) := by exact_mod_cast hpow_lt
        have hpos_int : (0 : Int) < (2 ^ k : Int) := by exact_mod_cast Nat.pow_pos (by omega : 0 < 2) (n := k)
        have hsub_eq : (-(2 ^ k : Int)) = ((2 ^ 32 - 2 ^ k : Nat) : Int) + (-1) * (2 ^ 32 : Int) := by
          have : ((2 ^ 32 - 2 ^ k : Nat) : Int) = (2 ^ 32 : Int) - (2 ^ k : Int) := by
            rw [Int.ofNat_sub (Nat.le_of_lt hpow_lt)]; simp
          rw [this]; omega
        rw [hsub_eq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hcast, hmod, Int.toNat_natCast]
      rw [Nat.mod_eq_of_lt (Nat.sub_lt (by decide : 0 < 2 ^ 32) (Nat.pow_pos (by omega : 0 < 2) (n := k)))]
  have hm_decomp : m = (1#32 <<< 12) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 21) := by decide
  let x1 := x ^^^ (1#32 <<< 12)
  let x2 := x1 ^^^ (1#32 <<< 14)
  let x3 := x2 ^^^ (1#32 <<< 21)
  have hx3 : x ^^^ m = x3 := by
    change x ^^^ m = (x ^^^ (1#32 <<< 12)) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 21)
    rw [hm_decomp]; ac_rfl
  have htel : x3 - x = (x3 - x2) + (x2 - x1) + (x1 - x) := by
    rw [bv_sub_eq, bv_sub_eq, bv_sub_eq, bv_sub_eq]
    rw [BitVec.add_assoc x3 (-x2) (x2 + -x1), ← BitVec.add_assoc (-x2) x2 (-x1),
        bv_neg_add_self, BitVec.zero_add, BitVec.add_assoc x3 (-x1) (x1 + -x),
        ← BitVec.add_assoc (-x1) x1 (-x), bv_neg_add_self, BitVec.zero_add]
  have hb14 : x1.getLsbD 14 = x.getLsbD 14 := by simp [x1]
  have hb21 : x2.getLsbD 21 = x.getLsbD 21 := by simp [x2, x1]
  rw [hx3, htel, hstep x2 21 (by omega), hstep x1 14 (by omega), hstep x 12 (by omega)]
  rw [hb14, hb21]
  rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 1
  omega

/-- **A5: Exact Zero-Carry Necessity at `{12, 14, 21}` (`xW12 = 0x00205000`):**
    Given `W17R = W17L ^^^ H32`, `dW12 = -(s1 W17R - s1 W17L)`, and
    `W12R = W12L + dW12`, the target XOR difference `W12L ^^^ W12R = 0x00205000`
    holds **if and only if** `W12L` matches `w12_zc_val = (~~~(s1 W17L)) &&& 0x00205000`
    on all three bits `{12, 14, 21}`. -/
theorem w12_zero_carry_necessity_iff (w12L w17L : BitVec 32) :
    let dW12 := -(s1 (w17L ^^^ H32) - s1 w17L)
    let w12R := w12L + dW12
    (w12L ^^^ w12R = W12_ZC_MASK) ↔
    (w12L &&& W12_ZC_MASK = (~~~(s1 w17L)) &&& W12_ZC_MASK) := by
  intro dW12 w12R
  have hdW12_eq : dW12 =
      BitVec.ofInt 32
        ((if (s1 w17L).getLsbD 12 then (2 ^ 12 : Int) else -(2 ^ 12 : Int)) +
         (if (s1 w17L).getLsbD 14 then (2 ^ 14 : Int) else -(2 ^ 14 : Int)) +
         (if (s1 w17L).getLsbD 21 then (2 ^ 21 : Int) else -(2 ^ 21 : Int))) := by
    change -(s1 (w17L ^^^ H32) - s1 w17L) = _
    rw [s1_flip_bit31_xor_mask w17L, xor_sub_mask12_14_21_toNat (s1 w17L), ← BitVec.ofInt_neg]
    congr 1
    cases (s1 w17L).getLsbD 12 <;>
    cases (s1 w17L).getLsbD 14 <;>
    cases (s1 w17L).getLsbD 21 <;> decide
  have hiff_eq : (w12L ^^^ w12R = W12_ZC_MASK) ↔ (w12R = w12L ^^^ W12_ZC_MASK) := by
    constructor
    · intro h; rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · intro h; rw [h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [hiff_eq]
  have hsub_iff : (w12R = w12L ^^^ W12_ZC_MASK) ↔ (dW12 = (w12L ^^^ W12_ZC_MASK) - w12L) := by
    constructor
    · intro h
      have h1 := congrArg (fun v => v - w12L) h
      dsimp only [w12R] at h1
      rw [BitVec.add_comm, bv_add_sub_cancel] at h1
      exact h1
    · intro h
      dsimp only [w12R]
      rw [h, BitVec.add_comm, bv_sub_add_cancel]
  rw [hsub_iff, hdW12_eq, xor_sub_mask12_14_21_toNat w12L]
  have hmask_iff :
      (w12L &&& W12_ZC_MASK = (~~~(s1 w17L)) &&& W12_ZC_MASK) ↔
      (w12L.getLsbD 12 = !(s1 w17L).getLsbD 12 ∧
       w12L.getLsbD 14 = !(s1 w17L).getLsbD 14 ∧
       w12L.getLsbD 21 = !(s1 w17L).getLsbD 21) := by
    constructor
    · intro h
      have hb12 := congrArg (fun v : BitVec 32 => v.getLsbD 12) h
      have hb14 := congrArg (fun v : BitVec 32 => v.getLsbD 14) h
      have hb21 := congrArg (fun v : BitVec 32 => v.getLsbD 21) h
      exact ⟨by simpa [W12_ZC_MASK] using hb12,
             by simpa [W12_ZC_MASK] using hb14,
             by simpa [W12_ZC_MASK] using hb21⟩
    · rintro ⟨h12, h14, h21⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases c12 : i = 12
      · subst c12; simpa [W12_ZC_MASK] using h12
      · by_cases c14 : i = 14
        · subst c14; simpa [W12_ZC_MASK] using h14
        · by_cases c21 : i = 21
          · subst c21; simpa [W12_ZC_MASK] using h21
          · have hzero : W12_ZC_MASK.getLsbD i = false := by
              have : ∀ j : Fin 32, j.val ≠ 12 → j.val ≠ 14 → j.val ≠ 21 →
                  W12_ZC_MASK.getLsbD j.val = false := by decide
              exact this ⟨i, hi⟩ c12 c14 c21
            simp [hzero]
  rw [hmask_iff]
  have hofInt_eq_iff : ∀ (a b : Int),
      (-2 ^ 31 : Int) ≤ a → a < (2 ^ 31 : Int) →
      (-2 ^ 31 : Int) ≤ b → b < (2 ^ 31 : Int) →
      (BitVec.ofInt 32 a = BitVec.ofInt 32 b ↔ a = b) := by
    intro a b ha1 ha2 hb1 hb2
    constructor
    · intro h
      have htn := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_def, Int.bmod_def] at htn
      omega
    · intro h; rw [h]
  rw [hofInt_eq_iff]
  · have hsign : ∀ (s w : Bool), (if s then (1 : Int) else -1) = (if w then -1 else 1) ↔ (w = !s) := by
      intro s w; cases s <;> cases w <;> decide
    have huniq : ∀ (a1 b1 a2 b2 a3 b3 : Bool),
        (((if a1 then (2 ^ 12 : Int) else -(2 ^ 12 : Int)) +
          (if a2 then (2 ^ 14 : Int) else -(2 ^ 14 : Int)) +
          (if a3 then (2 ^ 21 : Int) else -(2 ^ 21 : Int))) =
         ((if b1 then -(2 ^ 12 : Int) else (2 ^ 12 : Int)) +
          (if b2 then -(2 ^ 14 : Int) else (2 ^ 14 : Int)) +
          (if b3 then -(2 ^ 21 : Int) else (2 ^ 21 : Int)))) ↔
        (b1 = !a1 ∧ b2 = !a2 ∧ b3 = !a3) := by
      intro a1 b1 a2 b2 a3 b3
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;>
        (simp only [ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false,
                    and_self, and_false, false_and, true_and, and_true]; try decide)
    exact huniq _ _ _ _ _ _
  all_goals
    split <;> split <;> split <;> omega

/-- The 9 RREF target bits `T[0..8]` computed by `compute_b9_targets` in
    `s8_14_closer_m9opt`. -/
structure B9Targets where
  t0 : Bool
  t1 : Bool
  t2 : Bool
  t3 : Bool
  t4 : Bool
  t5 : Bool
  t6 : Bool
  t7 : Bool
  t8 : Bool

def computeB9Targets (s1W16L w12Zc : BitVec 32) : B9Targets :=
  let z12 := w12Zc.getLsbD 12
  let z14 := w12Zc.getLsbD 14
  let z21 := w12Zc.getLsbD 21
  let j3  := s1W16L.getLsbD 3
  let j5  := s1W16L.getLsbD 5
  let j7  := s1W16L.getLsbD 7
  let j9  := s1W16L.getLsbD 9
  let j11 := s1W16L.getLsbD 11
  let j14 := s1W16L.getLsbD 14
  let j18 := s1W16L.getLsbD 18
  let j26 := s1W16L.getLsbD 26
  let j28 := s1W16L.getLsbD 28
  { t0 := j3 ^^ j7 ^^ j18 ^^ z14
    t1 := j3 ^^ z21
    t2 := j7 ^^ z14
    t3 := j11 ^^ j26 ^^ z12 ^^ z14
    t4 := j11 ^^ z14
    t5 := j14 ^^ z21
    t6 := j28 ^^ z14
    t7 := j5 ^^ z12
    t8 := j9 ^^ z12 }

/-- Conjunction of the 9 disjoint-chain RREF parity equations on `W12L`. -/
def b9RrefHolds (w12 : BitVec 32) (T : B9Targets) : Bool :=
  ((w12.getLsbD 4  ^^ w12.getLsbD 6)  == T.t0) &&
  ((w12.getLsbD 6  ^^ w12.getLsbD 10) == T.t1) &&
  ((w12.getLsbD 10 ^^ w12.getLsbD 25) == T.t2) &&
  ((w12.getLsbD 1  ^^ w12.getLsbD 18) == T.t3) &&
  ((w12.getLsbD 18 ^^ w12.getLsbD 29) == T.t4) &&
  ((w12.getLsbD 0  ^^ w12.getLsbD 17) == T.t5) &&
  ((w12.getLsbD 3  ^^ w12.getLsbD 31) == T.t6) &&
  ((w12.getLsbD 8  ^^ w12.getLsbD 23) == T.t7) &&
  ((w12.getLsbD 16 ^^ w12.getLsbD 27) == T.t8)

private theorem bx_eq_iff {a b : Bool} : (a ^^ b = false) ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem bx_cancel_r (a b : Bool) : a ^^ b ^^ b = a := by
  cases a <;> cases b <;> rfl

private theorem bx_eq_move (a b c : Bool) : (a ^^ b = c) ↔ (a = c ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide

/-- **A6: Exact `BITS9` RREF Logical Equivalence (0-FN Guarantee):**
    Assuming the three fixed zero-carry bits `w12[12] = zc[12]`,
    `w12[14] = zc[14]`, `w12[21] = zc[21]`, the 6 disjoint RREF parity chains
    in `s8_14_closer_m9opt` (`T[0..8]`) are **100% logically equivalent** to the
    original FIPS `BITS9` system `s0(W12L) &&& 0x14044aa8 = s1(W16L) &&& 0x14044aa8`. -/
theorem bits9_rref_equiv (w12 s1W16L w12Zc : BitVec 32)
    (hz12 : w12.getLsbD 12 = w12Zc.getLsbD 12)
    (hz14 : w12.getLsbD 14 = w12Zc.getLsbD 14)
    (hz21 : w12.getLsbD 21 = w12Zc.getLsbD 21) :
    (s0 w12 &&& BITS9_MASK = s1W16L &&& BITS9_MASK) ↔
    b9RrefHolds w12 (computeB9Targets s1W16L w12Zc) = true := by
  have hfips : (s0 w12 &&& BITS9_MASK = s1W16L &&& BITS9_MASK) ↔
      (((w12.getLsbD 10 ^^ w12.getLsbD 21 ^^ w12.getLsbD 6)  = s1W16L.getLsbD 3) ∧
       ((w12.getLsbD 12 ^^ w12.getLsbD 23 ^^ w12.getLsbD 8)  = s1W16L.getLsbD 5) ∧
       ((w12.getLsbD 14 ^^ w12.getLsbD 25 ^^ w12.getLsbD 10) = s1W16L.getLsbD 7) ∧
       ((w12.getLsbD 16 ^^ w12.getLsbD 27 ^^ w12.getLsbD 12) = s1W16L.getLsbD 9) ∧
       ((w12.getLsbD 18 ^^ w12.getLsbD 29 ^^ w12.getLsbD 14) = s1W16L.getLsbD 11) ∧
       ((w12.getLsbD 21 ^^ w12.getLsbD 0  ^^ w12.getLsbD 17) = s1W16L.getLsbD 14) ∧
       ((w12.getLsbD 25 ^^ w12.getLsbD 4  ^^ w12.getLsbD 21) = s1W16L.getLsbD 18) ∧
       ((w12.getLsbD 1  ^^ w12.getLsbD 12 ^^ w12.getLsbD 29) = s1W16L.getLsbD 26) ∧
       ((w12.getLsbD 3  ^^ w12.getLsbD 14 ^^ w12.getLsbD 31) = s1W16L.getLsbD 28)) := by
    constructor
    · intro h
      have g (b : Nat) := congrArg (fun v : BitVec 32 => v.getLsbD b) h
      exact ⟨by simpa [s0, BITS9_MASK] using g 3,
             by simpa [s0, BITS9_MASK] using g 5,
             by simpa [s0, BITS9_MASK] using g 7,
             by simpa [s0, BITS9_MASK] using g 9,
             by simpa [s0, BITS9_MASK] using g 11,
             by simpa [s0, BITS9_MASK] using g 14,
             by simpa [s0, BITS9_MASK] using g 18,
             by simpa [s0, BITS9_MASK] using g 26,
             by simpa [s0, BITS9_MASK] using g 28⟩
    · rintro ⟨e3, e5, e7, e9, e11, e14, e18, e26, e28⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases c3 : i = 3
      · subst c3; simpa [s0, BITS9_MASK] using e3
      · by_cases c5 : i = 5
        · subst c5; simpa [s0, BITS9_MASK] using e5
        · by_cases c7 : i = 7
          · subst c7; simpa [s0, BITS9_MASK] using e7
          · by_cases c9 : i = 9
            · subst c9; simpa [s0, BITS9_MASK] using e9
            · by_cases c11 : i = 11
              · subst c11; simpa [s0, BITS9_MASK] using e11
              · by_cases c14 : i = 14
                · subst c14; simpa [s0, BITS9_MASK] using e14
                · by_cases c18 : i = 18
                  · subst c18; simpa [s0, BITS9_MASK] using e18
                  · by_cases c26 : i = 26
                    · subst c26; simpa [s0, BITS9_MASK] using e26
                    · by_cases c28 : i = 28
                      · subst c28; simpa [s0, BITS9_MASK] using e28
                      · have hzero : BITS9_MASK.getLsbD i = false := by
                          have hall : (List.range 32).all (fun j =>
                              (j == 3 || j == 5 || j == 7 || j == 9 || j == 11 ||
                               j == 14 || j == 18 || j == 26 || j == 28) ||
                              !(0x14044aa8#32 : BitVec 32).getLsbD j) = true := by decide
                          rw [List.all_eq_true] at hall
                          have hm := hall i (List.mem_range.mpr hi)
                          unfold BITS9_MASK
                          simpa [c3, c5, c7, c9, c11, c14, c18, c26, c28] using hm
                        simp [hzero]
  rw [hfips, hz12, hz14, hz21]
  unfold b9RrefHolds computeB9Targets
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hpair : ∀ (a b z j : Bool), ((a ^^ z ^^ b) = j) ↔ ((a ^^ b) = (j ^^ z)) := by
    intro a b z j; cases a <;> cases b <;> cases z <;> cases j <;> decide
  have hpair1 : ∀ (a b z j : Bool), ((z ^^ a ^^ b) = j) ↔ ((a ^^ b) = (j ^^ z)) := by
    intro a b z j; cases a <;> cases b <;> cases z <;> cases j <;> decide
  have hchainA : ∀ (w4 w6 w10 w25 z14 z21 j3 j7 j18 : Bool),
      (((w10 ^^ z21 ^^ w6) = j3) ∧ ((z14 ^^ w25 ^^ w10) = j7) ∧ ((w25 ^^ w4 ^^ z21) = j18)) ↔
      (((w4 ^^ w6) = (j3 ^^ j7 ^^ j18 ^^ z14)) ∧ ((w6 ^^ w10) = (j3 ^^ z21)) ∧ ((w10 ^^ w25) = (j7 ^^ z14))) := by
    intro w4 w6 w10 w25 z14 z21 j3 j7 j18
    constructor
    · rintro ⟨h3, h7, h18⟩
      refine ⟨?_, ?_, ?_⟩
      · have hsum : (w4 ^^ w6) =
            ((w10 ^^ z21 ^^ w6) ^^ (z14 ^^ w25 ^^ w10) ^^ (w25 ^^ w4 ^^ z21) ^^ z14) := by
          cases w4 <;> cases w6 <;> cases w10 <;> cases w25 <;> cases z14 <;> cases z21 <;> rfl
        rw [hsum, h3, h7, h18]
      · rw [← h3]; cases w6 <;> cases w10 <;> cases z21 <;> rfl
      · rw [← h7]; cases w10 <;> cases w25 <;> cases z14 <;> rfl
    · rintro ⟨ht0, ht1, ht2⟩
      refine ⟨?_, ?_, ?_⟩
      · have : (w10 ^^ z21 ^^ w6) = ((w6 ^^ w10) ^^ z21) := by
          cases w6 <;> cases w10 <;> cases z21 <;> rfl
        rw [this, ht1]; cases j3 <;> cases z21 <;> rfl
      · have : (z14 ^^ w25 ^^ w10) = ((w10 ^^ w25) ^^ z14) := by
          cases w10 <;> cases w25 <;> cases z14 <;> rfl
        rw [this, ht2]; cases j7 <;> cases z14 <;> rfl
      · have hsum : (w25 ^^ w4 ^^ z21) =
            ((w4 ^^ w6) ^^ (w6 ^^ w10) ^^ (w10 ^^ w25) ^^ z21) := by
          cases w4 <;> cases w6 <;> cases w10 <;> cases w25 <;> cases z21 <;> rfl
        rw [hsum, ht0, ht1, ht2]
        cases j3 <;> cases j7 <;> cases j18 <;> cases z14 <;> cases z21 <;> rfl
  have hchainB : ∀ (w1 w18 w29 z12 z14 j11 j26 : Bool),
      (((w18 ^^ w29 ^^ z14) = j11) ∧ ((w1 ^^ z12 ^^ w29) = j26)) ↔
      (((w1 ^^ w18) = (j11 ^^ j26 ^^ z12 ^^ z14)) ∧ ((w18 ^^ w29) = (j11 ^^ z14))) := by
    intro w1 w18 w29 z12 z14 j11 j26
    constructor
    · rintro ⟨h11, h26⟩
      refine ⟨?_, ?_⟩
      · have hsum : (w1 ^^ w18) =
            ((w18 ^^ w29 ^^ z14) ^^ (w1 ^^ z12 ^^ w29) ^^ z12 ^^ z14) := by
          cases w1 <;> cases w18 <;> cases w29 <;> cases z12 <;> cases z14 <;> rfl
        rw [hsum, h11, h26]
      · rw [← h11]; cases w18 <;> cases w29 <;> cases z14 <;> rfl
    · rintro ⟨ht3, ht4⟩
      refine ⟨?_, ?_⟩
      · rw [ht4]; cases j11 <;> cases z14 <;> rfl
      · have hsum : (w1 ^^ z12 ^^ w29) =
            ((w1 ^^ w18) ^^ (w18 ^^ w29) ^^ z12) := by
          cases w1 <;> cases w18 <;> cases w29 <;> cases z12 <;> rfl
        rw [hsum, ht3, ht4]
        cases j11 <;> cases j26 <;> cases z12 <;> cases z14 <;> rfl
  have hC := hpair1 (w12.getLsbD 0) (w12.getLsbD 17) (w12Zc.getLsbD 21) (s1W16L.getLsbD 14)
  have hD := hpair  (w12.getLsbD 3) (w12.getLsbD 31) (w12Zc.getLsbD 14) (s1W16L.getLsbD 28)
  have hE : ((w12Zc.getLsbD 12 ^^ w12.getLsbD 23 ^^ w12.getLsbD 8) = s1W16L.getLsbD 5) ↔
            ((w12.getLsbD 8 ^^ w12.getLsbD 23) = (s1W16L.getLsbD 5 ^^ w12Zc.getLsbD 12)) := by
    have hr : (w12Zc.getLsbD 12 ^^ w12.getLsbD 23 ^^ w12.getLsbD 8) =
              (w12Zc.getLsbD 12 ^^ w12.getLsbD 8 ^^ w12.getLsbD 23) := by
      cases w12Zc.getLsbD 12 <;> cases w12.getLsbD 23 <;> cases w12.getLsbD 8 <;> rfl
    rw [hr]
    exact hpair1 _ _ _ _
  have hF := hpair (w12.getLsbD 16) (w12.getLsbD 27) (w12Zc.getLsbD 12) (s1W16L.getLsbD 9)
  have hF' : ((w12.getLsbD 16 ^^ w12.getLsbD 27 ^^ w12Zc.getLsbD 12) = s1W16L.getLsbD 9) ↔
             ((w12.getLsbD 16 ^^ w12.getLsbD 27) = (s1W16L.getLsbD 9 ^^ w12Zc.getLsbD 12)) := by
    have hr : (w12.getLsbD 16 ^^ w12.getLsbD 27 ^^ w12Zc.getLsbD 12) =
              (w12.getLsbD 16 ^^ w12Zc.getLsbD 12 ^^ w12.getLsbD 27) := by
      cases w12.getLsbD 16 <;> cases w12.getLsbD 27 <;> cases w12Zc.getLsbD 12 <;> rfl
    rw [hr]; exact hF
  have hA := hchainA (w12.getLsbD 4) (w12.getLsbD 6) (w12.getLsbD 10) (w12.getLsbD 25)
                     (w12Zc.getLsbD 14) (w12Zc.getLsbD 21)
                     (s1W16L.getLsbD 3) (s1W16L.getLsbD 7) (s1W16L.getLsbD 18)
  have hB := hchainB (w12.getLsbD 1) (w12.getLsbD 18) (w12.getLsbD 29)
                     (w12Zc.getLsbD 12) (w12Zc.getLsbD 14)
                     (s1W16L.getLsbD 11) (s1W16L.getLsbD 26)
  constructor
  · rintro ⟨e3, e5, e7, e9, e11, e14, e18, e26, e28⟩
    have ⟨t0, t1, t2⟩ := hA.mp ⟨e3, e7, e18⟩
    have ⟨t3, t4⟩ := hB.mp ⟨e11, e26⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, hC.mp e14⟩, hD.mp e28⟩, hE.mp e5⟩, hF'.mp e9⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩
    have ⟨e3, e7, e18⟩ := hA.mpr ⟨t0, t1, t2⟩
    have ⟨e11, e26⟩ := hB.mpr ⟨t3, t4⟩
    exact ⟨e3, hE.mpr t7, e7, hF'.mpr t8, e11, hC.mpr t5, e18, e26, hD.mpr t6⟩

-- Exact 6-bit parallel `BITS9` state machine (`b9_step` & `b9_rev_step`)
def b9M0 (k : Fin 6) : BitVec 64 :=
  match k.val with
  | 0 => 0x5555555555555555#64
  | 1 => 0x3333333333333333#64
  | 2 => 0x0f0f0f0f0f0f0f0f#64
  | 3 => 0x00ff00ff00ff00ff#64
  | 4 => 0x0000ffff0000ffff#64
  | _ => 0x00000000ffffffff#64

def b9Open (m : BitVec 64) (k : Fin 6) (w : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  if w then m <<< s else m

def b9Upd (m : BitVec 64) (k : Fin 6) (w tEq : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  let ok := if (w ^^ tEq) then (m >>> s) &&& b9M0 k else m &&& b9M0 k
  if w then ok <<< s else ok

def b9Close (m : BitVec 64) (k : Fin 6) (w tEq : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  if (w ^^ tEq) then (m >>> s) &&& b9M0 k else m &&& b9M0 k

def b9Step (m : BitVec 64) (b : Nat) (w : Bool) (T : B9Targets) : BitVec 64 :=
  match b with
  | 0  => b9Open  m 2 w
  | 1  => b9Open  m 1 w
  | 3  => b9Open  m 3 w
  | 4  => b9Open  m 0 w
  | 6  => b9Upd   m 0 w T.t0
  | 8  => b9Open  m 4 w
  | 10 => b9Upd   m 0 w T.t1
  | 16 => b9Open  m 5 w
  | 17 => b9Close m 2 w T.t5
  | 18 => b9Upd   m 1 w T.t3
  | 23 => b9Close m 4 w T.t7
  | 25 => b9Close m 0 w T.t2
  | 27 => b9Close m 5 w T.t8
  | 29 => b9Close m 1 w T.t4
  | 31 => b9Close m 3 w T.t6
  | _  => m

def b9RevOpen (m : BitVec 64) (k : Fin 6) (w : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  if w then (m >>> s) &&& b9M0 k else m &&& b9M0 k

def b9RevUpd (m : BitVec 64) (k : Fin 6) (w tEq : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  let ok := if w then (m >>> s) &&& b9M0 k else m &&& b9M0 k
  if (w ^^ tEq) then ok <<< s else ok

def b9RevClose (m : BitVec 64) (k : Fin 6) (w tEq : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  if (w ^^ tEq) then m <<< s else m

def b9RevStep (m : BitVec 64) (b : Nat) (w : Bool) (T : B9Targets) : BitVec 64 :=
  match b with
  | 0  => b9RevOpen  m 2 w
  | 1  => b9RevOpen  m 1 w
  | 3  => b9RevOpen  m 3 w
  | 4  => b9RevOpen  m 0 w
  | 6  => b9RevUpd   m 0 w T.t0
  | 8  => b9RevOpen  m 4 w
  | 10 => b9RevUpd   m 0 w T.t1
  | 16 => b9RevOpen  m 5 w
  | 17 => b9RevClose m 2 w T.t5
  | 18 => b9RevUpd   m 1 w T.t3
  | 23 => b9RevClose m 4 w T.t7
  | 25 => b9RevClose m 0 w T.t2
  | 27 => b9RevClose m 5 w T.t8
  | 29 => b9RevClose m 1 w T.t4
  | 31 => b9RevClose m 3 w T.t6
  | _  => m

def b9RunAux (w12 : BitVec 32) (T : B9Targets) (b : Nat) (m : BitVec 64) : BitVec 64 :=
  match b with
  | 0 => m
  | n + 1 => b9Step (b9RunAux w12 T n m) n (w12.getLsbD n) T

def b9Run (w12 : BitVec 32) (T : B9Targets) : BitVec 64 :=
  b9RunAux w12 T 32 1#64

private def slotMask (p a0 a1 a2 a3 a4 a5 : Bool) : BitVec 64 :=
  if p then 1#64 <<< (a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat)
  else 0#64

private def slotIdx (a0 a1 a2 a3 a4 a5 : Bool) : Nat :=
  a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat

private theorem slotIdx_lt (a0 a1 a2 a3 a4 a5 : Bool) :
    slotIdx a0 a1 a2 a3 a4 a5 < 64 := by
  unfold slotIdx
  have h0 : a0.toNat ≤ 1 := by cases a0 <;> decide
  have h1 : a1.toNat ≤ 1 := by cases a1 <;> decide
  have h2 : a2.toNat ≤ 1 := by cases a2 <;> decide
  have h3 : a3.toNat ≤ 1 := by cases a3 <;> decide
  have h4 : a4.toNat ≤ 1 := by cases a4 <;> decide
  have h5 : a5.toNat ≤ 1 := by cases a5 <;> decide
  omega

private theorem slotIdx_testBit (a0 a1 a2 a3 a4 a5 : Bool) (k : Fin 6) :
    (slotIdx a0 a1 a2 a3 a4 a5).testBit k.val =
      (match k.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5) := by
  unfold slotIdx
  have h0 : a0.toNat < 2 := by cases a0 <;> decide
  have h1 : a1.toNat < 2 := by cases a1 <;> decide
  have h2 : a2.toNat < 2 := by cases a2 <;> decide
  have h3 : a3.toNat < 2 := by cases a3 <;> decide
  have h4 : a4.toNat < 2 := by cases a4 <;> decide
  have h5 : a5.toNat < 2 := by cases a5 <;> decide
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.testBit_eq_decide_div_mod_eq]
  · cases a0 <;> simp <;> omega
  · cases a1 <;> simp <;> omega
  · cases a2 <;> simp <;> omega
  · cases a3 <;> simp <;> omega
  · cases a4 <;> simp <;> omega
  · cases a5 <;> simp <;> omega

private theorem add_pow2_lt64 (k : Fin 6) (i : Nat) (hi : i < 64) (ht : i.testBit k.val = false) :
    1 <<< k.val + i < 64 := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at ht
  have hm : (i / 2 ^ k.val) % 2 = 0 := by
    have : (i / 2 ^ k.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [decide_eq_false_iff_not] at ht
    omega
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Nat.pow_succ, Nat.pow_zero] at hm ⊢; omega)

private theorem add_pow2_testBit_true (k : Fin 6) (i : Nat) (ht : i.testBit k.val = false) :
    (1 <<< k.val + i).testBit k.val = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at ht ⊢
  have hm : (i / 2 ^ k.val) % 2 = 0 := by
    have : (i / 2 ^ k.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [decide_eq_false_iff_not] at ht
    omega
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.pow_zero, Nat.div_one, show 1 <<< 0 = 1 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 1 = 2 by decide, show 1 <<< 1 = 2 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 2 = 4 by decide, show 1 <<< 2 = 4 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 3 = 8 by decide, show 1 <<< 3 = 8 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 4 = 16 by decide, show 1 <<< 4 = 16 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 5 = 32 by decide, show 1 <<< 5 = 32 by decide] at hm ⊢; simp; omega

private theorem sub_pow2_testBit_false (k : Fin 6) (i : Nat) (ht : i.testBit k.val = true) :
    (i - 1 <<< k.val).testBit k.val = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at ht ⊢
  have hm : (i / 2 ^ k.val) % 2 = 1 := by simpa using ht
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.pow_zero, Nat.div_one, show 1 <<< 0 = 1 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 1 = 2 by decide, show 1 <<< 1 = 2 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 2 = 4 by decide, show 1 <<< 2 = 4 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 3 = 8 by decide, show 1 <<< 3 = 8 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 4 = 16 by decide, show 1 <<< 4 = 16 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 5 = 32 by decide, show 1 <<< 5 = 32 by decide] at hm ⊢; simp; omega

private theorem testBit_rep_mul (w a : Nat) (ha : a < 2 ^ w) (i : Nat) (hi : i < 2 * w) :
    (a * (2 ^ w + 1)).testBit i = a.testBit (i % w) := by
  have hpow : 0 < 2 ^ w := Nat.pow_pos (by omega)
  have hsum : a * (2 ^ w + 1) = a + a * 2 ^ w := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [hsum]
  by_cases hlt : i < w
  · rw [Nat.mod_eq_of_lt hlt]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + a * 2 ^ w) / 2 ^ i = a / 2 ^ i + (a * 2 ^ (w - i)) := by
      rw [hsplit, show a * (2 ^ i * 2 ^ (w - i)) = (a * 2 ^ (w - i)) * 2 ^ i by
            rw [Nat.mul_left_comm, Nat.mul_comm]]
      exact Nat.add_mul_div_right a (a * 2 ^ (w - i)) (Nat.pow_pos (by omega))
    have heven : 2 ∣ 2 ^ (w - i) := by
      have : w - i = (w - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact ⟨2 ^ (w - i - 1), by omega⟩
    obtain ⟨q, hq⟩ := heven
    rw [hdiv, hq, show a * (2 * q) = 2 * (a * q) by rw [Nat.mul_left_comm], Nat.add_mul_mod_self_left]
  · have hge : w ≤ i := by omega
    have hmod : i % w = i - w := by
      have : i = (i - w) + w := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + a * 2 ^ w) / 2 ^ i = a / 2 ^ (i - w) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right a a hpow, Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private theorem testBit_pow_pred (w i : Nat) (hi : i < w) :
    (2 ^ w - 1).testBit i = true := by
  have hp : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hsp : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by rw [← Nat.pow_add]; congr 1; omega
  have hge2 : 2 ≤ 2 ^ (w - i) := by
    have : 1 ≤ w - i := by omega
    have := Nat.pow_le_pow_right (by omega : 0 < 2) this
    simpa using this
  have heven : 2 ∣ 2 ^ (w - i) := by
    have : w - i = (w - i - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact ⟨2 ^ (w - i - 1), by omega⟩
  obtain ⟨q, hq⟩ := heven
  have hqpos : 1 ≤ q := by omega
  have hval : 2 ^ w - 1 = (2 ^ i - 1) + (2 * q - 1) * 2 ^ i := by
    have : 2 ^ w = 2 ^ i + (2 * q - 1) * 2 ^ i := by
      rw [hsp, hq, Nat.mul_comm (2 ^ i), show 2 * q * 2 ^ i = (1 + (2 * q - 1)) * 2 ^ i by congr 1; omega,
          Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hval,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i),
      Nat.zero_add]
  have : (2 * q - 1) % 2 = 1 := by omega
  simp [this]

private theorem b9M0_getLsbD (k : Fin 6) (i : Nat) (hi : i < 64) :
    (b9M0 k).getLsbD i = !(i.testBit k.val) := by
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · change (0x5555555555555555 : Nat).testBit i = !(i.testBit 0)
    rw [show (0x5555555555555555 : Nat) = 0x55555555 * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi,
        show (0x55555555 : Nat) = 0x5555 * (2 ^ 16 + 1) by decide,
        testBit_rep_mul 16 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x5555 : Nat) = 0x55 * (2 ^ 8 + 1) by decide,
        testBit_rep_mul 8 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x55 : Nat) = 0x5 * (2 ^ 4 + 1) by decide,
        testBit_rep_mul 4 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x5 : Nat) = 1 * (2 ^ 2 + 1) by decide,
        testBit_rep_mul 2 _ (by decide) _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),
               Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),
               Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),
               Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt2 : i % 2 < 2 := Nat.mod_lt _ (by omega)
    have h01 : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases h01 with h0 | h0 <;> simp [h0]
  · change (0x3333333333333333 : Nat).testBit i = !(i.testBit 1)
    rw [show (0x3333333333333333 : Nat) = 0x33333333 * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi,
        show (0x33333333 : Nat) = 0x3333 * (2 ^ 16 + 1) by decide,
        testBit_rep_mul 16 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x3333 : Nat) = 0x33 * (2 ^ 8 + 1) by decide,
        testBit_rep_mul 8 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x33 : Nat) = 3 * (2 ^ 4 + 1) by decide,
        testBit_rep_mul 4 _ (by decide) _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),
               Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),
               Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hm4 with h | h | h | h
    · have ht1 : i.testBit 1 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 1 : Nat) = 2 by rfl]
        have : (i / 2) % 2 = 0 := by omega
        rw [this]; rfl
      rw [h, ht1]; decide
    · have ht1 : i.testBit 1 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 1 : Nat) = 2 by rfl]
        have : (i / 2) % 2 = 0 := by omega
        rw [this]; rfl
      rw [h, ht1]; decide
    · have ht1 : i.testBit 1 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 1 : Nat) = 2 by rfl]
        have : (i / 2) % 2 = 1 := by omega
        rw [this]; rfl
      rw [h, ht1]; decide
    · have ht1 : i.testBit 1 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 1 : Nat) = 2 by rfl]
        have : (i / 2) % 2 = 1 := by omega
        rw [this]; rfl
      rw [h, ht1]; decide
  · change (0x0f0f0f0f0f0f0f0f : Nat).testBit i = !(i.testBit 2)
    rw [show (0x0f0f0f0f0f0f0f0f : Nat) = 0x0f0f0f0f * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi,
        show (0x0f0f0f0f : Nat) = 0x0f0f * (2 ^ 16 + 1) by decide,
        testBit_rep_mul 16 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x0f0f : Nat) = 15 * (2 ^ 8 + 1) by decide,
        testBit_rep_mul 8 _ (by decide) _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),
               Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)]
    by_cases h4 : i % 8 < 4
    · rw [testBit_pow_pred 4 (i % 8) h4, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 4) % 2 = 0 := by omega
      rw [this]; decide
    · have ht : (15 : Nat).testBit (i % 8) = false := by
        apply Nat.testBit_lt_two_pow; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 4 ≤ i % 8 by omega); omega
      rw [ht, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 4) % 2 = 1 := by omega
      rw [this]; decide
  · change (0x00ff00ff00ff00ff : Nat).testBit i = !(i.testBit 3)
    rw [show (0x00ff00ff00ff00ff : Nat) = 0x00ff00ff * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi,
        show (0x00ff00ff : Nat) = 255 * (2 ^ 16 + 1) by decide,
        testBit_rep_mul 16 _ (by decide) _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)]
    by_cases h8 : i % 16 < 8
    · rw [testBit_pow_pred 8 (i % 16) h8, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 8) % 2 = 0 := by omega
      rw [this]; decide
    · have ht : (255 : Nat).testBit (i % 16) = false := by
        apply Nat.testBit_lt_two_pow; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 8 ≤ i % 16 by omega); omega
      rw [ht, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 8) % 2 = 1 := by omega
      rw [this]; decide
  · change (0x0000ffff0000ffff : Nat).testBit i = !(i.testBit 4)
    rw [show (0x0000ffff0000ffff : Nat) = 65535 * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi]
    by_cases h16 : i % 32 < 16
    · rw [testBit_pow_pred 16 (i % 32) h16, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 16) % 2 = 0 := by omega
      rw [this]; decide
    · have ht : (65535 : Nat).testBit (i % 32) = false := by
        apply Nat.testBit_lt_two_pow; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ i % 32 by omega); omega
      rw [ht, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 16) % 2 = 1 := by omega
      rw [this]; decide
  · change (0x00000000ffffffff : Nat).testBit i = !(i.testBit 5)
    by_cases h32 : i < 32
    · rw [testBit_pow_pred 32 i h32, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 32) % 2 = 0 := by omega
      rw [this]; decide
    · have ht : (4294967295 : Nat).testBit i = false := by
        apply Nat.testBit_lt_two_pow; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 32 ≤ i by omega); omega
      rw [ht, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 32) % 2 = 1 := by omega
      rw [this]; decide

private theorem b9Open_slot2 (p a0 a1 a3 a4 a5 w : Bool) :
    b9Open (slotMask p a0 a1 false a3 a4 a5) 2 w = slotMask p a0 a1 w a3 a4 a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; try omega)

private theorem b9Open_slot1 (p a0 a2 a3 a4 a5 w : Bool) :
    b9Open (slotMask p a0 false a2 a3 a4 a5) 1 w = slotMask p a0 w a2 a3 a4 a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; try omega)

private theorem b9Open_slot3 (p a0 a1 a2 a4 a5 w : Bool) :
    b9Open (slotMask p a0 a1 a2 false a4 a5) 3 w = slotMask p a0 a1 a2 w a4 a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; change _ + (1 <<< 3) = _; rw [show 1 <<< 3 = 8 by decide]; omega)

private theorem b9Open_slot0 (p a1 a2 a3 a4 a5 w : Bool) :
    b9Open (slotMask p false a1 a2 a3 a4 a5) 0 w = slotMask p w a1 a2 a3 a4 a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; try omega)

private theorem b9Open_slot4 (p a0 a1 a2 a3 a5 w : Bool) :
    b9Open (slotMask p a0 a1 a2 a3 false a5) 4 w = slotMask p a0 a1 a2 a3 w a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; change _ + (1 <<< 4) = _; rw [show 1 <<< 4 = 16 by decide]; omega)

private theorem b9Open_slot5 (p a0 a1 a2 a3 a4 w : Bool) :
    b9Open (slotMask p a0 a1 a2 a3 a4 false) 5 w = slotMask p a0 a1 a2 a3 a4 w := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; try omega)

private theorem b9Close_bit (p : Bool) (idx : Nat) (hidx : idx < 64) (k : Fin 6)
    (w tEq : Bool) :
    let ak := idx.testBit k.val
    let base := idx - ak.toNat * (1 <<< k.val)
    b9Close (if p then 1#64 <<< idx else 0#64) k w tEq =
      if (p && (ak == (w ^^ tEq))) then 1#64 <<< base else 0#64 := by
  intro ak base
  cases p with
  | false => unfold b9Close; cases (w ^^ tEq) <;> simp
  | true =>
    have hidx_eq : idx = base + ak.toNat * (1 <<< k.val) := by
      cases hak : ak with
      | false => simp [base, hak]
      | true =>
        have hle : 1 <<< k.val ≤ idx := by
          have ht := hak
          rw [show ak = idx.testBit k.val from rfl, Nat.testBit_eq_decide_div_mod_eq] at ht
          have hm : (idx / 2 ^ k.val) % 2 = 1 := by simpa using ht
          rcases k with ⟨kv, hk⟩
          have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [Nat.pow_succ, Nat.pow_zero] at hm ⊢; omega)
        simp only [base, hak, Bool.toNat_true, Nat.one_mul]; omega
    have hbase_lt : base < 64 := by omega
    have htb_base : base.testBit k.val = false := by
      cases hak : ak with
      | false => simp [base, hak, ak]
      | true =>
        simp only [base, hak, Bool.toNat_true, Nat.one_mul]
        exact sub_pow2_testBit_false k idx hak
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [b9Close, ite_true, Bool.true_and]
    cases hwt : (w ^^ tEq) with
    | false =>
      simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_and, b9M0_getLsbD k i hi,
                 BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      cases hak : ak with
      | false =>
        simp only [beq_self_eq_true, ite_true,
                   BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
        have heq : idx = base := by simp [base, hak]
        rw [heq]
        by_cases hib : i = base
        · subst hib; simp [hi, htb_base]
        · have hne : ¬(i < base) → i - base ≠ 0 := by omega
          by_cases hlt : i < base
          · simp [hi, hlt]
          · simp [hi, hlt, hne hlt]
      | true =>
        simp only [beq_iff_eq, Bool.true_eq_false, ite_false, BitVec.getLsbD_zero]
        by_cases hii : i = idx
        · subst hii
          have : i.testBit k.val = true := hak
          simp [this]
        · have hne : ¬(i < idx) → i - idx ≠ 0 := by omega
          by_cases hlt : i < idx
          · simp [hi, hlt]
          · simp [hi, hlt, hne hlt]
    | true =>
      simp only [ite_true, BitVec.getLsbD_and, b9M0_getLsbD k i hi,
                 BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      cases hak : ak with
      | true =>
        simp only [beq_self_eq_true, ite_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
        have heq : idx = base + (1 <<< k.val) := by
          simp only [hak, Bool.toNat_true, Nat.one_mul] at hidx_eq; exact hidx_eq
        by_cases hib : i = base
        · subst hib
          have heq1 : 1 <<< k.val + base = idx := by omega
          simp [hi, heq1, htb_base, hidx]
        · by_cases hlt1 : 1 <<< k.val + i < 64
          · by_cases hltb : i < base
            · have : 1 <<< k.val + i < idx := by omega
              simp [hi, hlt1, hltb, this]
            · have hsub1 : i - base ≠ 0 := by omega
              have hsub2 : 1 <<< k.val + i - idx ≠ 0 := by omega
              have hnotlt : ¬(1 <<< k.val + i < idx) := by omega
              simp [hi, hlt1, hltb, hnotlt, hsub1, hsub2]
          · have hltb : ¬(i < base) := by omega
            have hsub1 : i - base ≠ 0 := by omega
            simp [hi, hlt1, hltb, hsub1]
      | false =>
        simp only [beq_iff_eq, Bool.false_eq_true, ite_false, BitVec.getLsbD_zero]
        cases hti : i.testBit k.val with
        | true => simp
        | false =>
          have hadd_tb := add_pow2_testBit_true k i hti
          have hne : 1 <<< k.val + i ≠ idx := by
            intro heq
            have ht_idx : idx.testBit k.val = false := hak
            rw [← heq, hadd_tb] at ht_idx
            contradiction
          by_cases hlt1 : 1 <<< k.val + i < idx
          · simp [hlt1]
          · have hsub : 1 <<< k.val + i - idx ≠ 0 := by omega
            simp [hlt1, hsub]

private theorem b9Close_slot (p a0 a1 a2 a3 a4 a5 w tEq : Bool) (k : Fin 6) :
    match k.val with
    | 0 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 0 w tEq = slotMask (p && (a0 == (w ^^ tEq))) false a1 a2 a3 a4 a5
    | 1 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 1 w tEq = slotMask (p && (a1 == (w ^^ tEq))) a0 false a2 a3 a4 a5
    | 2 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 2 w tEq = slotMask (p && (a2 == (w ^^ tEq))) a0 a1 false a3 a4 a5
    | 3 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 3 w tEq = slotMask (p && (a3 == (w ^^ tEq))) a0 a1 a2 false a4 a5
    | 4 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 4 w tEq = slotMask (p && (a4 == (w ^^ tEq))) a0 a1 a2 a3 false a5
    | _ => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 5 w tEq = slotMask (p && (a5 == (w ^^ tEq))) a0 a1 a2 a3 a4 false := by
  have h := b9Close_bit p (slotIdx a0 a1 a2 a3 a4 a5) (slotIdx_lt a0 a1 a2 a3 a4 a5) k w tEq
  have htb := slotIdx_testBit a0 a1 a2 a3 a4 a5 k
  dsimp only at h
  rw [htb] at h
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨0, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a0 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨1, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a1 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨2, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a2 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨3, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a3 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨4, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a4 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨5, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a5 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)

private theorem b9Close_slot0 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 0 w tEq = slotMask (p && (a0 == (w ^^ tEq))) false a1 a2 a3 a4 a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 0
private theorem b9Close_slot1 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 1 w tEq = slotMask (p && (a1 == (w ^^ tEq))) a0 false a2 a3 a4 a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 1
private theorem b9Close_slot2 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 2 w tEq = slotMask (p && (a2 == (w ^^ tEq))) a0 a1 false a3 a4 a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 2
private theorem b9Close_slot3 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 3 w tEq = slotMask (p && (a3 == (w ^^ tEq))) a0 a1 a2 false a4 a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 3
private theorem b9Close_slot4 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 4 w tEq = slotMask (p && (a4 == (w ^^ tEq))) a0 a1 a2 a3 false a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 4
private theorem b9Close_slot5 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 5 w tEq = slotMask (p && (a5 == (w ^^ tEq))) a0 a1 a2 a3 a4 false :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 5

private theorem b9Upd_eq_open_close (m : BitVec 64) (k : Fin 6) (w tEq : Bool) :
    b9Upd m k w tEq = b9Open (b9Close m k w tEq) k w := rfl

/-- **A7: Exact 6-Bit (`uint64_t`) `b9Run` State-Machine Equivalence:**
    Running the 32-step `b9Step` bit-parallel mask from `1#64` on `W12L` yields
    `1#64` if all 9 `BITS9` RREF equations hold, and `0#64` otherwise — hence
    `b9Run w12 T ≠ 0#64` is **100% logically equivalent** to the FIPS `BITS9`
    constraint. -/
theorem bits9_b9_run_iff (w12 s1W16L w12Zc : BitVec 32)
    (hz12 : w12.getLsbD 12 = w12Zc.getLsbD 12)
    (hz14 : w12.getLsbD 14 = w12Zc.getLsbD 14)
    (hz21 : w12.getLsbD 21 = w12Zc.getLsbD 21) :
    let T := computeB9Targets s1W16L w12Zc
    b9Run w12 T = (if b9RrefHolds w12 T then 1#64 else 0#64) ∧
    (b9Run w12 T ≠ 0#64 ↔ (s0 w12 &&& BITS9_MASK = s1W16L &&& BITS9_MASK)) := by
  intro T
  have hrun : b9Run w12 T = (if b9RrefHolds w12 T then 1#64 else 0#64) := by
    have hinit : (1#64 : BitVec 64) = slotMask true false false false false false false := rfl
    unfold b9Run
    simp only [b9RunAux, b9Step, hinit]
    rw [b9Open_slot2, b9Open_slot1, b9Open_slot3, b9Open_slot0]
    rw [show b9Upd (slotMask true (w12.getLsbD 4) (w12.getLsbD 1) (w12.getLsbD 0) (w12.getLsbD 3) false false) 0 (w12.getLsbD 6) T.t0 =
          b9Open (b9Close (slotMask true (w12.getLsbD 4) (w12.getLsbD 1) (w12.getLsbD 0) (w12.getLsbD 3) false false) 0 (w12.getLsbD 6) T.t0) 0 (w12.getLsbD 6) from rfl]
    rw [b9Close_slot0, b9Open_slot0, b9Open_slot4]
    rw [show ∀ q, b9Upd q 0 (w12.getLsbD 10) T.t1 = b9Open (b9Close q 0 (w12.getLsbD 10) T.t1) 0 (w12.getLsbD 10) from fun _ => rfl]
    rw [b9Close_slot0, b9Open_slot0, b9Open_slot5, b9Close_slot2]
    rw [show ∀ q, b9Upd q 1 (w12.getLsbD 18) T.t3 = b9Open (b9Close q 1 (w12.getLsbD 18) T.t3) 1 (w12.getLsbD 18) from fun _ => rfl]
    rw [b9Close_slot1, b9Open_slot1]
    rw [b9Close_slot4, b9Close_slot0, b9Close_slot5, b9Close_slot1, b9Close_slot3]
    unfold slotMask b9RrefHolds
    simp only [Bool.true_and, Bool.and_assoc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero,
               BitVec.shiftLeft_zero, ite_true]
    have hbeq : ∀ x y t : Bool, (x == (y ^^ t)) = ((x ^^ y) == t) := by
      intro x y t; cases x <;> cases y <;> cases t <;> rfl
    have hcond :
        ((w12.getLsbD 4 == (w12.getLsbD 6 ^^ T.t0)) &&
         ((w12.getLsbD 6 == (w12.getLsbD 10 ^^ T.t1)) &&
          ((w12.getLsbD 0 == (w12.getLsbD 17 ^^ T.t5)) &&
           ((w12.getLsbD 1 == (w12.getLsbD 18 ^^ T.t3)) &&
            ((w12.getLsbD 8 == (w12.getLsbD 23 ^^ T.t7)) &&
             ((w12.getLsbD 10 == (w12.getLsbD 25 ^^ T.t2)) &&
              ((w12.getLsbD 16 == (w12.getLsbD 27 ^^ T.t8)) &&
               ((w12.getLsbD 18 == (w12.getLsbD 29 ^^ T.t4)) &&
                (w12.getLsbD 3 == (w12.getLsbD 31 ^^ T.t6)))))))))) =
        (((w12.getLsbD 4 ^^ w12.getLsbD 6) == T.t0) &&
         (((w12.getLsbD 6 ^^ w12.getLsbD 10) == T.t1) &&
          (((w12.getLsbD 10 ^^ w12.getLsbD 25) == T.t2) &&
           (((w12.getLsbD 1 ^^ w12.getLsbD 18) == T.t3) &&
            (((w12.getLsbD 18 ^^ w12.getLsbD 29) == T.t4) &&
             (((w12.getLsbD 0 ^^ w12.getLsbD 17) == T.t5) &&
              (((w12.getLsbD 3 ^^ w12.getLsbD 31) == T.t6) &&
               (((w12.getLsbD 8 ^^ w12.getLsbD 23) == T.t7) &&
                ((w12.getLsbD 16 ^^ w12.getLsbD 27) == T.t8))))))))) := by
      simp only [hbeq]; ac_rfl
    rw [hcond]
  refine ⟨hrun, ?_⟩
  rw [hrun, bits9_rref_equiv w12 s1W16L w12Zc hz12 hz14 hz21]
  cases b9RrefHolds w12 T <;> decide

private theorem b9_nonzero_and_iff {m r : BitVec 64} :
    (m &&& r ≠ 0#64) ↔ ∃ i : Nat, i < 64 ∧ m.getLsbD i = true ∧ r.getLsbD i = true := by
  constructor
  · intro hne
    apply Classical.byContradiction
    intro hall
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : m.getLsbD i <;> cases hr : r.getLsbD i <;> simp
    exact absurd ⟨i, hi, hm, hr⟩ hall
  · rintro ⟨i, hi, hm, hr⟩ hzero
    have := congrArg (fun v : BitVec 64 => v.getLsbD i) hzero
    simp [hm, hr] at this

/-- **A8: Exact Adjointness of `b9RevOpen`, `b9RevUpd`, and `b9RevClose`:**
    Under the live-mask invariant (every open slot `k` starts with `m &&& b9M0 k = m`,
    and every closed slot `k` ends with `r &&& b9M0 k = r`, both maintained
    throughout `run_s5_m3_fwd` and `build_s5_rev3`), `b9RevStep` is the exact
    Boolean inner-product adjoint of `b9Step`. -/
theorem b9_rev_step_adjoint (m r : BitVec 64) (b : Nat) (w : Bool) (T : B9Targets)
    (hmOpen : match b with
      | 0 => m &&& b9M0 2 = m | 1 => m &&& b9M0 1 = m | 3 => m &&& b9M0 3 = m
      | 4 => m &&& b9M0 0 = m | 8 => m &&& b9M0 4 = m | 16 => m &&& b9M0 5 = m
      | _ => True)
    (hrClose : match b with
      | 17 => r &&& b9M0 2 = r | 23 => r &&& b9M0 4 = r | 25 => r &&& b9M0 0 = r
      | 27 => r &&& b9M0 5 = r | 29 => r &&& b9M0 1 = r | 31 => r &&& b9M0 3 = r
      | _ => True) :
    (b9Step m b w T &&& r ≠ 0#64) ↔ (m &&& b9RevStep r b w T ≠ 0#64) := by
  have open_adj : ∀ (m' r' : BitVec 64) (k : Fin 6), m' &&& b9M0 k = m' →
      (((b9Open m' k w) &&& r' ≠ 0#64) ↔ (m' &&& (b9RevOpen r' k w) ≠ 0#64)) := by
    intro m' r' k hm
    have htest_m : ∀ i, i < 64 → m'.getLsbD i = true → i.testBit k.val = false := by
      intro i hi hmi
      have h := congrArg (fun v : BitVec 64 => v.getLsbD i) hm
      simp only [BitVec.getLsbD_and, b9M0_getLsbD k i hi, hmi, Bool.true_and] at h
      cases ht : i.testBit k.val with
      | false => rfl
      | true => rw [ht] at h; cases h
    have hadd_lt : ∀ i, i < 64 → i.testBit k.val = false → 1 <<< k.val + i < 64 :=
      fun i hi hti => add_pow2_lt64 k i hi hti
    rw [b9_nonzero_and_iff, b9_nonzero_and_iff]
    cases w with
    | false =>
      simp only [b9Open, b9RevOpen, Bool.false_eq_true, ite_false, BitVec.getLsbD_and,
                 Bool.and_eq_true]
      constructor
      · rintro ⟨i, hi, hmi, hri⟩
        exact ⟨i, hi, hmi, hri, by rw [b9M0_getLsbD k i hi, htest_m i hi hmi]; rfl⟩
      · rintro ⟨i, hi, hmi, hri, _⟩
        exact ⟨i, hi, hmi, hri⟩
    | true =>
      simp only [b9Open, b9RevOpen, ite_true, BitVec.getLsbD_and,
                 BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Bool.and_eq_true]
      constructor
      · rintro ⟨j, hj, hmj, hrj⟩
        have hle : 1 <<< k.val ≤ j := by
          apply Classical.byContradiction; intro hlt
          simp [show j < 1 <<< k.val by omega] at hmj
        have hnotlt : ¬ (j < 1 <<< k.val) := by omega
        have hmj' : m'.getLsbD (j - 1 <<< k.val) = true := by
          simpa [hj, hnotlt] using hmj
        have hsub_lt : j - 1 <<< k.val < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
        have hadd_eq : 1 <<< k.val + (j - 1 <<< k.val) = j := by omega
        refine ⟨j - 1 <<< k.val, hsub_lt, hmj', ?_, ?_⟩
        · simp [hj, hadd_eq, hrj]
        · rw [b9M0_getLsbD k _ hsub_lt, htest_m _ hsub_lt hmj']; rfl
      · rintro ⟨i, hi, hmi, hri, hmk⟩
        rw [b9M0_getLsbD k i hi] at hmk
        have hti : i.testBit k.val = false := by cases ht : i.testBit k.val <;> simp_all
        have hj : 1 <<< k.val + i < 64 := hadd_lt i hi hti
        have hri' : r'.getLsbD (1 <<< k.val + i) = true := by
          simpa [hj] using hri
        have hnotlt : ¬ (1 <<< k.val + i < 1 <<< k.val) := by omega
        have hsub : 1 <<< k.val + i - 1 <<< k.val = i := by omega
        exact ⟨1 <<< k.val + i, hj, by simpa [hj, hnotlt, hsub] using hmi, hri'⟩
  have close_adj : ∀ (m' r' : BitVec 64) (k : Fin 6) (tEq : Bool), r' &&& b9M0 k = r' →
      (((b9Close m' k w tEq) &&& r' ≠ 0#64) ↔ (m' &&& (b9RevClose r' k w tEq) ≠ 0#64)) := by
    intro m' r' k tEq hr
    have htest_r : ∀ i, i < 64 → r'.getLsbD i = true → i.testBit k.val = false := by
      intro i hi hri
      have h := congrArg (fun v : BitVec 64 => v.getLsbD i) hr
      simp only [BitVec.getLsbD_and, b9M0_getLsbD k i hi, hri, Bool.true_and] at h
      cases ht : i.testBit k.val with
      | false => rfl
      | true => rw [ht] at h; cases h
    have hadd_lt : ∀ i, i < 64 → i.testBit k.val = false → 1 <<< k.val + i < 64 :=
      fun i hi hti => add_pow2_lt64 k i hi hti
    rw [b9_nonzero_and_iff, b9_nonzero_and_iff]
    cases hwt : (w ^^ tEq) with
    | false =>
      simp only [b9Close, b9RevClose, hwt, Bool.false_eq_true, ite_false, BitVec.getLsbD_and,
                 Bool.and_eq_true]
      constructor
      · rintro ⟨i, hi, ⟨hmi, _⟩, hri⟩
        exact ⟨i, hi, hmi, hri⟩
      · rintro ⟨i, hi, hmi, hri⟩
        exact ⟨i, hi, ⟨hmi, by rw [b9M0_getLsbD k i hi, htest_r i hi hri]; rfl⟩, hri⟩
    | true =>
      simp only [b9Close, b9RevClose, hwt, ite_true, BitVec.getLsbD_and,
                 BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Bool.and_eq_true]
      constructor
      · rintro ⟨i, hi, ⟨hmi, hmk⟩, hri⟩
        rw [b9M0_getLsbD k i hi] at hmk
        have hti : i.testBit k.val = false := by cases ht : i.testBit k.val <;> simp_all
        have hj : 1 <<< k.val + i < 64 := hadd_lt i hi hti
        have hmi' : m'.getLsbD (1 <<< k.val + i) = true := by simpa [hj] using hmi
        have hnotlt : ¬ (1 <<< k.val + i < 1 <<< k.val) := by omega
        have hsub : 1 <<< k.val + i - 1 <<< k.val = i := by omega
        exact ⟨1 <<< k.val + i, hj, hmi', by simpa [hj, hnotlt, hsub] using hri⟩
      · rintro ⟨j, hj, hmj, hrj⟩
        have hle : 1 <<< k.val ≤ j := by
          apply Classical.byContradiction; intro hlt
          simp [show j < 1 <<< k.val by omega] at hrj
        have hnotlt : ¬ (j < 1 <<< k.val) := by omega
        have hrj' : r'.getLsbD (j - 1 <<< k.val) = true := by
          simpa [hj, hnotlt] using hrj
        have hsub_lt : j - 1 <<< k.val < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
        have hadd_eq : 1 <<< k.val + (j - 1 <<< k.val) = j := by omega
        refine ⟨j - 1 <<< k.val, hsub_lt, ⟨?_, ?_⟩, hrj'⟩
        · simp [hj, hadd_eq, hmj]
        · rw [b9M0_getLsbD k _ hsub_lt, htest_r _ hsub_lt hrj']; rfl
  have upd_adj : ∀ (k : Fin 6) (tEq : Bool),
      ((b9Upd m k w tEq) &&& r ≠ 0#64) ↔ (m &&& (b9RevUpd r k w tEq) ≠ 0#64) := by
    intro k tEq
    have hclose_m : b9Close m k w tEq &&& b9M0 k = b9Close m k w tEq := by
      unfold b9Close
      cases (w ^^ tEq) <;> simp [BitVec.and_assoc, BitVec.and_self]
    have hopen_r : b9RevOpen r k w &&& b9M0 k = b9RevOpen r k w := by
      unfold b9RevOpen
      cases w <;> simp [BitVec.and_assoc, BitVec.and_self]
    exact (open_adj (b9Close m k w tEq) r k hclose_m).trans
          (close_adj m (b9RevOpen r k w) k tEq hopen_r)
  match b with
  | 0  => exact open_adj m r 2 hmOpen
  | 1  => exact open_adj m r 1 hmOpen
  | 3  => exact open_adj m r 3 hmOpen
  | 4  => exact open_adj m r 0 hmOpen
  | 6  => exact upd_adj 0 T.t0
  | 8  => exact open_adj m r 4 hmOpen
  | 10 => exact upd_adj 0 T.t1
  | 16 => exact open_adj m r 5 hmOpen
  | 17 => exact close_adj m r 2 T.t5 hrClose
  | 18 => exact upd_adj 1 T.t3
  | 23 => exact close_adj m r 4 T.t7 hrClose
  | 25 => exact close_adj m r 0 T.t2 hrClose
  | 27 => exact close_adj m r 5 T.t8 hrClose
  | 29 => exact close_adj m r 1 T.t4 hrClose
  | 31 => exact close_adj m r 3 T.t6 hrClose
  | 2 | 5 | 7 | 9 | 11 | 12 | 13 | 14 | 15 | 19 | 20 | 21 | 22 | 24 | 26 | 28 | 30 | _ + 32 =>
    exact Iff.rfl

/-- **A9: Exact `u = E8L[31]` Parameterization of `M9` (`S1(E8L)[6, 20, 25]`):**
    Sharing `u = E8L[31]` across the three `S1(E8L)` taps reduces `M9` to the
    three parity equations checked in `run_s5_m4_fwd` (letting `b = 0..16` be
    computed once for both `u ∈ {0, 1}`). -/
theorem m9_u31_param_equiv (e8 : BitVec 32) (r0 r1 r2 : Bool) :
    ((S1 e8).getLsbD 6 = r0 ∧ (S1 e8).getLsbD 20 = r1 ∧ (S1 e8).getLsbD 25 = r2) ↔
    (∃ u : Bool, e8.getLsbD 31 = u ∧
      (e8.getLsbD 12 ^^ e8.getLsbD 17) = (r0 ^^ u) ∧
      (e8.getLsbD 13 ^^ e8.getLsbD 26) = (r1 ^^ u) ∧
      (e8.getLsbD 4  ^^ e8.getLsbD 18) = (r2 ^^ u)) := by
  have h0 : ∀ a b u r : Bool, ((a ^^ b ^^ u) = r) ↔ ((a ^^ b) = (r ^^ u)) := by
    intro a b u r; cases a <;> cases b <;> cases u <;> cases r <;> decide
  have h1 : ∀ a u b r : Bool, ((a ^^ u ^^ b) = r) ↔ ((b ^^ a) = (r ^^ u)) := by
    intro a u b r; cases a <;> cases u <;> cases b <;> cases r <;> decide
  have h2 : ∀ u a b r : Bool, ((u ^^ a ^^ b) = r) ↔ ((a ^^ b) = (r ^^ u)) := by
    intro u a b r; cases u <;> cases a <;> cases b <;> cases r <;> decide
  simp only [S1, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight]
  constructor
  · rintro ⟨e0, e1, e2⟩
    exact ⟨e8.getLsbD 31, rfl, (h0 _ _ _ _).mp e0, (h1 _ _ _ _).mp e1, (h2 _ _ _ _).mp e2⟩
  · rintro ⟨u, hu, p0, p1, p2⟩
    subst hu
    exact ⟨(h0 _ _ _ _).mpr p0, (h1 _ _ _ _).mpr p1, (h2 _ _ _ _).mpr p2⟩

/-- **A10: Exact Zero-FN Soundness of Early `M9` Checks at `b = 18` and `b = 26`:**
    Eliminating `u = E8L[31]` yields the exact incremental `dfs_el8` checks at
    `b = 18` and `b = 26`; together with the `b = 31` check on bit 6, they are
    **100% logically equivalent** to the full 3-bit `M9` condition. -/
theorem m9_early_b18_b26_soundness (e8 : BitVec 32) (r0 r1 r2 : Bool) :
    ((S1 e8).getLsbD 6 = r0 ∧ (S1 e8).getLsbD 20 = r1 ∧ (S1 e8).getLsbD 25 = r2) ↔
    ((e8.getLsbD 4 ^^ e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 18) = (r0 ^^ r2) ∧
     (e8.getLsbD 12 ^^ e8.getLsbD 13 ^^ e8.getLsbD 17 ^^ e8.getLsbD 26) = (r0 ^^ r1) ∧
     (e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 31) = r0) := by
  rw [m9_u31_param_equiv]
  have hp : ∀ x y u r : Bool, ((x ^^ y) = (r ^^ u)) ↔ ((x ^^ y ^^ u) = r) := by
    intro x y u r; cases x <;> cases y <;> cases u <;> cases r <;> decide
  have hx : ∀ (p q u rA rB : Bool), p = (rA ^^ u) → ((q = (rB ^^ u)) ↔ ((p ^^ q) = (rA ^^ rB))) := by
    intro p q u rA rB h; subst h; cases q <;> cases u <;> cases rA <;> cases rB <;> decide
  constructor
  · rintro ⟨u, hu, p0, p1, p2⟩
    subst hu
    refine ⟨?_, ?_, (hp _ _ _ _).mp p0⟩
    · have h := (hx _ _ _ _ _ p0).mp p2
      rwa [show ((e8.getLsbD 12 ^^ e8.getLsbD 17) ^^ (e8.getLsbD 4 ^^ e8.getLsbD 18)) =
                (e8.getLsbD 4 ^^ e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 18) by
            cases e8.getLsbD 4 <;> cases e8.getLsbD 12 <;> cases e8.getLsbD 17 <;> cases e8.getLsbD 18 <;> rfl] at h
    · have h := (hx _ _ _ _ _ p0).mp p1
      rwa [show ((e8.getLsbD 12 ^^ e8.getLsbD 17) ^^ (e8.getLsbD 13 ^^ e8.getLsbD 26)) =
                (e8.getLsbD 12 ^^ e8.getLsbD 13 ^^ e8.getLsbD 17 ^^ e8.getLsbD 26) by
            cases e8.getLsbD 12 <;> cases e8.getLsbD 13 <;> cases e8.getLsbD 17 <;> cases e8.getLsbD 26 <;> rfl] at h
  · rintro ⟨c18, c26, c31⟩
    have p0 : (e8.getLsbD 12 ^^ e8.getLsbD 17) = (r0 ^^ e8.getLsbD 31) := (hp _ _ _ _).mpr c31
    refine ⟨e8.getLsbD 31, rfl, p0, ?_, ?_⟩
    · apply (hx _ _ _ _ _ p0).mpr
      rwa [show ((e8.getLsbD 12 ^^ e8.getLsbD 17) ^^ (e8.getLsbD 13 ^^ e8.getLsbD 26)) =
                (e8.getLsbD 12 ^^ e8.getLsbD 13 ^^ e8.getLsbD 17 ^^ e8.getLsbD 26) by
            cases e8.getLsbD 12 <;> cases e8.getLsbD 13 <;> cases e8.getLsbD 17 <;> cases e8.getLsbD 26 <;> rfl]
    · apply (hx _ _ _ _ _ p0).mpr
      rwa [show ((e8.getLsbD 12 ^^ e8.getLsbD 17) ^^ (e8.getLsbD 4 ^^ e8.getLsbD 18)) =
                (e8.getLsbD 4 ^^ e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 18) by
            cases e8.getLsbD 4 <;> cases e8.getLsbD 12 <;> cases e8.getLsbD 17 <;> cases e8.getLsbD 18 <;> rfl]

/-- **A11: End-to-End Stage-6 Zero-FN Pruner Soundness Theorem:**
    Every valid `(W12L, W16L, W17L, E8L)` solution satisfying the FIPS zero-carry
    Step-8 condition, `BITS9`, and `M9` passes every single pruning gate in
    `s8_14_closer_m9opt` (`w12_zc{12,14,21}`, `b9RrefHolds`, `b9Run ≠ 0#64`,
    and incremental `M9` at `b = 18, 26, 31`). -/
theorem m9_and_bits9_stage6_zero_fn_combined
    (w12L w16L w17L e8L : BitVec 32) (r0 r1 r2 : Bool)
    (hzc : w12L ^^^ (w12L + (-(s1 (w17L ^^^ H32) - s1 w17L))) = W12_ZC_MASK)
    (hb9 : s0 w12L &&& BITS9_MASK = s1 w16L &&& BITS9_MASK)
    (hm9 : (S1 e8L).getLsbD 6 = r0 ∧ (S1 e8L).getLsbD 20 = r1 ∧ (S1 e8L).getLsbD 25 = r2) :
    let w12Zc := (~~~(s1 w17L)) &&& W12_ZC_MASK
    let T := computeB9Targets (s1 w16L) w12Zc
    (w12L.getLsbD 12 = w12Zc.getLsbD 12 ∧
     w12L.getLsbD 14 = w12Zc.getLsbD 14 ∧
     w12L.getLsbD 21 = w12Zc.getLsbD 21) ∧
    b9RrefHolds w12L T = true ∧
    b9Run w12L T = 1#64 ∧
    (e8L.getLsbD 4 ^^ e8L.getLsbD 12 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 18) = (r0 ^^ r2) ∧
    (e8L.getLsbD 12 ^^ e8L.getLsbD 13 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 26) = (r0 ^^ r1) ∧
    (e8L.getLsbD 12 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 31) = r0 := by
  intro w12Zc T
  have hm := (w12_zero_carry_necessity_iff w12L w17L).mp hzc
  have hz12 : w12L.getLsbD 12 = w12Zc.getLsbD 12 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 12) hm
    simpa [w12Zc, W12_ZC_MASK] using this
  have hz14 : w12L.getLsbD 14 = w12Zc.getLsbD 14 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 14) hm
    simpa [w12Zc, W12_ZC_MASK] using this
  have hz21 : w12L.getLsbD 21 = w12Zc.getLsbD 21 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 21) hm
    simpa [w12Zc, W12_ZC_MASK] using this
  have hrref : b9RrefHolds w12L T = true :=
    (bits9_rref_equiv w12L (s1 w16L) w12Zc hz12 hz14 hz21).mp hb9
  have hrun : b9Run w12L T = 1#64 := by
    have h := (bits9_b9_run_iff w12L (s1 w16L) w12Zc hz12 hz14 hz21).1
    change b9Run w12L T = (if b9RrefHolds w12L T then 1#64 else 0#64) at h
    rw [hrref] at h; exact h
  have hm9e := (m9_early_b18_b26_soundness e8L r0 r1 r2).mp hm9
  exact ⟨⟨hz12, hz14, hz21⟩, hrref, hrun, hm9e.1, hm9e.2.1, hm9e.2.2⟩

/-- **A12: Concrete Non-Vacuous Witness on Canonical `190324` (`win001`):**
    Verifies the exact `190324` words (`KC12`, `ch12L`, `E8L`, `W12L`, `W16L`,
    `W17L`, `s1_e8_req = 3`) satisfy every Part-A law, AND shows single-bit
    perturbations fail `b9Run` (`= 0#64`) and `M9` (`b = 18`). -/
theorem m9_bits9_witness_190324_nonvacuous :
    let kc12  := 0x381f1698#32
    let ch12L := 0xf2c7b304#32
    let e8L   := 0x3024f156#32
    let w12L  := 0x1532723e#32
    let w16L  := 0x51b403db#32
    let w17L  := 0x4034517d#32
    let dW12  := -(s1 (w17L ^^^ H32) - s1 w17L)
    let w12Zc := (~~~(s1 w17L)) &&& W12_ZC_MASK
    let T     := computeB9Targets (s1 w16L) w12Zc
    kc12 - ch12L - e8L = w12L ∧
    dW12 = 0xffdfb000#32 ∧
    w12Zc = 0x00205000#32 ∧
    w12L ^^^ (w12L + dW12) = W12_ZC_MASK ∧
    s0 w12L &&& BITS9_MASK = s1 w16L &&& BITS9_MASK ∧
    b9Run w12L T = 1#64 ∧
    ((S1 e8L).getLsbD 6 = true ∧ (S1 e8L).getLsbD 20 = true ∧ (S1 e8L).getLsbD 25 = false) ∧
    (e8L.getLsbD 4 ^^ e8L.getLsbD 12 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 18) = true ∧
    (e8L.getLsbD 12 ^^ e8L.getLsbD 13 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 26) = false ∧
    b9Run (w12L ^^^ 1#32) T = 0#64 ∧
    ((e8L ^^^ (1#32 <<< 18)).getLsbD 4 ^^ (e8L ^^^ (1#32 <<< 18)).getLsbD 12 ^^
     (e8L ^^^ (1#32 <<< 18)).getLsbD 17 ^^ (e8L ^^^ (1#32 <<< 18)).getLsbD 18) = false := by
  intro kc12 ch12L e8L w12L w16L w17L dW12 w12Zc T
  have hb9_pos : b9Run w12L T = 1#64 := by
    have h := (bits9_b9_run_iff w12L (s1 w16L) w12Zc (by decide) (by decide) (by decide)).1
    change b9Run w12L T = (if b9RrefHolds w12L T then 1#64 else 0#64) at h
    have hr : b9RrefHolds w12L T = true := by decide
    rw [hr] at h; exact h
  have hb9_neg : b9Run (w12L ^^^ 1#32) T = 0#64 := by
    have h := (bits9_b9_run_iff (w12L ^^^ 1#32) (s1 w16L) w12Zc (by decide) (by decide) (by decide)).1
    change b9Run (w12L ^^^ 1#32) T = (if b9RrefHolds (w12L ^^^ 1#32) T then 1#64 else 0#64) at h
    have hr : b9RrefHolds (w12L ^^^ 1#32) T = false := by decide
    rw [hr] at h; exact h
  exact ⟨by decide, by decide, by decide, by decide, by decide, hb9_pos,
         ⟨by decide, by decide, by decide⟩, by decide, by decide, hb9_neg, by decide⟩

-- ============================================================================
-- Part B: Helium H7 `v9.1` Bit-Exact Gate-Cut Identities (`B1..B8 + B9a/B9b`)
-- ============================================================================

private def mask8 (b : Bool) : BitVec 8 := if b then 0xff#8 else 0x00#8
private def mask64 (b : Bool) : BitVec 64 := if b then 0xffffffffffffffff#64 else 0x0#64

/-- **B1: `s2_fin_drain_slice` `FIN14/15/16/17` Hoists & `inv_c` Cancellation:**
    Universal bit-exact equivalence over all `Bool` flags and all 29 `BitVec 8`
    byte slices from `verify_v91_cuts` (`-1,116,968,000 g/SW`). -/
theorem v91_cut_b1_fin_drain_exact
    (U is_c b10 b13 b14 b15 b16 b17 b18 : Bool)
    (sv0 u22 u23 z17 br13 rc12 rc13 u15 u16 z11c u18t74 pu24 e25_b pu25
     t19 p18 u5u19 u1t85 t74z8 t20 P20 u20 t21 P21 u21 t96 u7 u4 u6 u2t85 u3t96 : BitVec 8) :
    let nmb13 := mask8 (!b13)
    let mb14  := mask8 b14
    let nmb14 := mask8 (!b14)
    let mb15  := mask8 b15
    let mb16  := mask8 b16
    let mb17  := mask8 b17
    let mb18  := mask8 b18
    let inv_c   := mask8 is_c
    let inv_z21 := mask8 b10
    let inv_u25 := mask8 (U ^^ b10)
    -- Reference v9.0
    let r_u24  := pu24 ^^^ z17
    let r_br14 := nmb13 &&& br13
    let r_m14  := mb14 ^^^ r_br14
    let r_e25  := if U then ~~~(e25_b ^^^ t21) ^^^ P21 else e25_b ^^^ t21
    let r_br15 := nmb14 &&& r_br14
    let r_er25 := r_e25 ^^^ u22 ^^^ r_u24
    let r_u25  := pu25 ^^^ inv_u25
    let r_c26  := r_m14 ^^^ ((r_u25 ^^^ r_m14) &&& r_er25)
    let r_q19  := if U then u5u19 ^^^ t19 ^^^ p18 ^^^ inv_c else u5u19 ^^^ t19 ^^^ inv_c
    let r_Bz11 := u18t74 ^^^ z11c
    let r_Bzq  := r_Bz11 ^^^ r_q19
    let r_e26  := if U then ~~~(r_Bzq ^^^ u1t85 ^^^ inv_c) else r_Bzq ^^^ u1t85 ^^^ inv_c
    let r_er26 := r_e26 ^^^ u23
    let r_m15  := r_br15 ^^^ mb15
    let r_sv14 := sv0 &&& ~~~(r_er26 ^^^ (r_c26 ^^^ r_m15))
    let r_u26  := u22 ^^^ r_q19
    let r_c27  := r_m15 ^^^ ((r_u26 ^^^ r_m15) &&& r_er26)
    let r_br16 := (~~~mb15) &&& r_br15
    let r_z20  := if U then t20 ^^^ u20 ^^^ P20 else t20 ^^^ u20
    let r_e27  := (u6 ^^^ r_z20) ^^^ u2t85 ^^^ t96 ^^^ u15
    let r_er27 := r_e27 ^^^ rc12 ^^^ r_u24
    let r_m16  := r_br16 ^^^ mb16
    let r_sv15 := r_sv14 &&& ~~~(r_er27 ^^^ (r_c27 ^^^ r_m16))
    let r_u27  := u23 ^^^ (u6 ^^^ r_z20)
    let r_c28  := r_m16 ^^^ ((r_u27 ^^^ r_m16) &&& r_er27)
    let r_br17 := (~~~mb16) &&& r_br16
    let r_z21  := if U then t21 ^^^ u21 ^^^ P21 ^^^ inv_z21 else t21 ^^^ u21 ^^^ inv_z21
    let r_e28  := if U then ~~~((u7 ^^^ r_z21) ^^^ u3t96 ^^^ u16) else (u7 ^^^ r_z21) ^^^ u3t96 ^^^ u16
    let r_er28 := r_e28 ^^^ rc13
    let r_m17  := r_br17 ^^^ mb17
    let r_sv16 := r_sv15 &&& ~~~(r_er28 ^^^ (r_c28 ^^^ r_m17))
    let r_u28  := r_u24 ^^^ (u7 ^^^ r_z21)
    let r_c29  := r_m17 ^^^ ((r_u28 ^^^ r_m17) &&& r_er28)
    let r_br18 := (~~~mb17) &&& r_br17
    let r_e29  := if U then ~~~(r_Bzq ^^^ t74z8 ^^^ u4) else r_Bzq ^^^ t74z8 ^^^ u4
    let r_er29 := r_e29 ^^^ u22
    let r_m18  := r_br18 ^^^ mb18
    let r_sv17 := r_sv16 &&& ~~~(r_er29 ^^^ (r_c29 ^^^ r_m18))
    -- Optimized v9.1 (Cut B1)
    let p_e25_u22 := r_e25 ^^^ u22
    let p_u24     := pu24 ^^^ z17
    let p_br14    := nmb13 &&& br13
    let q19_b     := if U then u5u19 ^^^ t19 ^^^ p18 else u5u19 ^^^ t19
    let e26k      := if U then ~~~(q19_b ^^^ u18t74 ^^^ u1t85) else q19_b ^^^ u18t74 ^^^ u1t85
    let u6_u2t85  := u6 ^^^ u2t85
    let u7_u3t96  := u7 ^^^ u3t96
    let n_m14  := mb14 ^^^ p_br14
    let n_br15 := nmb14 &&& p_br14
    let n_er25 := p_e25_u22 ^^^ p_u24
    let n_u25  := pu25 ^^^ inv_u25
    let n_c26  := n_m14 ^^^ ((n_u25 ^^^ n_m14) &&& n_er25)
    let n_e26  := e26k ^^^ z11c
    let n_er26 := n_e26 ^^^ u23
    let n_m15  := n_br15 ^^^ mb15
    let n_sv14 := sv0 &&& ~~~(n_er26 ^^^ (n_c26 ^^^ n_m15))
    let n_u26  := u22 ^^^ q19_b ^^^ inv_c
    let n_c27  := n_m15 ^^^ ((n_u26 ^^^ n_m15) &&& n_er26)
    let n_br16 := (~~~mb15) &&& n_br15
    let n_z20  := if U then t20 ^^^ u20 ^^^ P20 else t20 ^^^ u20
    let n_e27  := u6_u2t85 ^^^ n_z20 ^^^ t96 ^^^ u15
    let n_er27 := n_e27 ^^^ rc12 ^^^ p_u24
    let n_m16  := n_br16 ^^^ mb16
    let n_sv15 := n_sv14 &&& ~~~(n_er27 ^^^ (n_c27 ^^^ n_m16))
    let n_u27  := u23 ^^^ (u6 ^^^ n_z20)
    let n_c28  := n_m16 ^^^ ((n_u27 ^^^ n_m16) &&& n_er27)
    let n_br17 := (~~~mb16) &&& n_br16
    let n_z21  := if U then t21 ^^^ u21 ^^^ P21 ^^^ inv_z21 else t21 ^^^ u21 ^^^ inv_z21
    let n_e28  := if U then ~~~(u7_u3t96 ^^^ n_z21 ^^^ u16) else u7_u3t96 ^^^ n_z21 ^^^ u16
    let n_er28 := n_e28 ^^^ rc13
    let n_m17  := n_br17 ^^^ mb17
    let n_sv16 := n_sv15 &&& ~~~(n_er28 ^^^ (n_c28 ^^^ n_m17))
    let n_u28  := p_u24 ^^^ (u7 ^^^ n_z21)
    let n_c29  := n_m17 ^^^ ((n_u28 ^^^ n_m17) &&& n_er28)
    let n_br18 := (~~~mb17) &&& n_br17
    let n_e29  := n_e26 ^^^ u1t85 ^^^ t74z8 ^^^ u4 ^^^ inv_c
    let n_er29 := n_e29 ^^^ u22
    let n_m18  := n_br18 ^^^ mb18
    let n_sv17 := n_sv16 &&& ~~~(n_er29 ^^^ (n_c29 ^^^ n_m18))
    (n_sv14, n_sv15, n_sv16, n_sv17) = (r_sv14, r_sv15, r_sv16, r_sv17) := by
  dsimp only
  have hcancel : ∀ (a b c d e f : BitVec 8),
      (a ^^^ b ^^^ (c ^^^ d) ^^^ e ^^^ d) = (c ^^^ a ^^^ e ^^^ b) := fun a b c d e f => by
    have h1 : a ^^^ b ^^^ (c ^^^ d) ^^^ e ^^^ d = (c ^^^ a ^^^ e ^^^ b) ^^^ (d ^^^ d) := by ac_rfl
    rw [h1, BitVec.xor_self, BitVec.xor_zero]
  have he29_gen : ∀ (a b c d e f g : BitVec 8),
      ((a ^^^ b ^^^ c) ^^^ d ^^^ c ^^^ e ^^^ f ^^^ g) =
      (b ^^^ d ^^^ (a ^^^ g) ^^^ e ^^^ f) := fun a b c d e f g => by
    have h1 : (a ^^^ b ^^^ c) ^^^ d ^^^ c ^^^ e ^^^ f ^^^ g =
              (b ^^^ d ^^^ (a ^^^ g) ^^^ e ^^^ f) ^^^ (c ^^^ c) := by ac_rfl
    rw [h1, BitVec.xor_self, BitVec.xor_zero]
  cases U <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · have h_e26 :
        (u18t74 ^^^ z11c ^^^ (u5u19 ^^^ t19 ^^^ mask8 is_c) ^^^ u1t85 ^^^ mask8 is_c) =
        (u5u19 ^^^ t19 ^^^ u18t74 ^^^ u1t85) ^^^ z11c :=
      hcancel u18t74 z11c (u5u19 ^^^ t19) (mask8 is_c) u1t85 0#8
    have h_e27 :
        (u6 ^^^ u2t85) ^^^ (t20 ^^^ u20) ^^^ t96 ^^^ u15 =
        (u6 ^^^ (t20 ^^^ u20)) ^^^ u2t85 ^^^ t96 ^^^ u15 := by ac_rfl
    have h_e28 :
        (u7 ^^^ u3t96) ^^^ (t21 ^^^ u21 ^^^ mask8 b10) ^^^ u16 =
        (u7 ^^^ (t21 ^^^ u21 ^^^ mask8 b10)) ^^^ u3t96 ^^^ u16 := by ac_rfl
    have h_u26 :
        u22 ^^^ (u5u19 ^^^ t19) ^^^ mask8 is_c =
        u22 ^^^ (u5u19 ^^^ t19 ^^^ mask8 is_c) := by ac_rfl
    have h_e29 :
        (u5u19 ^^^ t19 ^^^ u18t74 ^^^ u1t85) ^^^ z11c ^^^ u1t85 ^^^ t74z8 ^^^ u4 ^^^ mask8 is_c =
        (u18t74 ^^^ z11c ^^^ (u5u19 ^^^ t19 ^^^ mask8 is_c) ^^^ t74z8 ^^^ u4) :=
      he29_gen (u5u19 ^^^ t19) u18t74 u1t85 z11c t74z8 u4 (mask8 is_c)
    rw [h_e26, h_e29, h_u26, h_e27, h_e28]
  · have h_e26 :
        ~~~(u18t74 ^^^ z11c ^^^ (u5u19 ^^^ t19 ^^^ p18 ^^^ mask8 is_c) ^^^ u1t85 ^^^ mask8 is_c) =
        ~~~(u5u19 ^^^ t19 ^^^ p18 ^^^ u18t74 ^^^ u1t85) ^^^ z11c := by
      rw [← bv_not_xor_left (u5u19 ^^^ t19 ^^^ p18 ^^^ u18t74 ^^^ u1t85) z11c]
      congr 1
      exact hcancel u18t74 z11c (u5u19 ^^^ t19 ^^^ p18) (mask8 is_c) u1t85 0#8
    have h_e27 :
        (u6 ^^^ u2t85) ^^^ (t20 ^^^ u20 ^^^ P20) ^^^ t96 ^^^ u15 =
        (u6 ^^^ (t20 ^^^ u20 ^^^ P20)) ^^^ u2t85 ^^^ t96 ^^^ u15 := by ac_rfl
    have h_e28 :
        ~~~((u7 ^^^ u3t96) ^^^ (t21 ^^^ u21 ^^^ P21 ^^^ mask8 b10) ^^^ u16) =
        ~~~((u7 ^^^ (t21 ^^^ u21 ^^^ P21 ^^^ mask8 b10)) ^^^ u3t96 ^^^ u16) := by
      congr 1; ac_rfl
    have h_u26 :
        u22 ^^^ (u5u19 ^^^ t19 ^^^ p18) ^^^ mask8 is_c =
        u22 ^^^ (u5u19 ^^^ t19 ^^^ p18 ^^^ mask8 is_c) := by ac_rfl
    have h_e29 :
        ~~~(u5u19 ^^^ t19 ^^^ p18 ^^^ u18t74 ^^^ u1t85) ^^^ z11c ^^^ u1t85 ^^^ t74z8 ^^^ u4 ^^^ mask8 is_c =
        ~~~(u18t74 ^^^ z11c ^^^ (u5u19 ^^^ t19 ^^^ p18 ^^^ mask8 is_c) ^^^ t74z8 ^^^ u4) := by
      rw [← bv_not_xor_left, ← bv_not_xor_left, ← bv_not_xor_left, ← bv_not_xor_left, ← bv_not_xor_left]
      congr 1
      exact he29_gen (u5u19 ^^^ t19 ^^^ p18) u18t74 u1t85 z11c t74z8 u4 (mask8 is_c)
    rw [h_e26, h_e29, h_u26, h_e27, h_e28]

/-- **B2a: `push_bb6_univ_branchless` 6-Bit `BitVec 8` Parity (Zero `Xv0`/`select32`):**
    Computing `par = ((base.truncate 8 + s0a.truncate 8 + s1e.truncate 8).getLsbD 5)`
    equals `((base + s0a + s1e).getLsbD 5)`, and the branchless mask formula
    `XvA_new` equals `if par then Xv2 else Xv0` identically (`-533,010,560 g/SW`). -/
theorem v91_cut_b2a_push_bb6_u8_par_exact
    (a0s0 c01 ca1 c45 ce0 cv5 cx0 : BitVec 32) :
    let e0s0 := a0s0 + ce0
    let s0a  := S0 a0s0
    let s1e  := S1 e0s0
    let mja0 := (a0s0 &&& c01) ^^^ ca1
    let che0 := (e0s0 &&& c45) ^^^ cv5
    let base := (cx0 + mja0 + che0) - a0s0
    let Xv0  := base + s0a + s1e
    let par_ref := Xv0.getLsbD 5
    let am := a0s0.getLsbD 30
    let em := e0s0.getLsbD 30
    let m2a := 0x10020100#32 ||| ((BitVec.ofBool am).zeroExtend 32 <<< 9) |||
               ((BitVec.ofBool am).zeroExtend 32 <<< 18) ||| ((BitVec.ofBool am).zeroExtend 32 <<< 29)
    let m2e := 0x01080020#32 ||| ((BitVec.ofBool em).zeroExtend 32 <<< 6) |||
               ((BitVec.ofBool em).zeroExtend 32 <<< 20) ||| ((BitVec.ofBool em).zeroExtend 32 <<< 25)
    let Xv2 := base + (s0a ^^^ m2a) + (s1e ^^^ m2e)
    let XvA_ref := if par_ref then Xv2 else Xv0
    let par_a := (base.truncate 8 + s0a.truncate 8 + s1e.truncate 8).getLsbD 5
    let pa_m := par_a && am
    let pe_m := par_a && em
    let mAa := ((BitVec.ofBool par_a).zeroExtend 32 <<< 8) ||| ((BitVec.ofBool pa_m).zeroExtend 32 <<< 9) |||
               ((BitVec.ofBool par_a).zeroExtend 32 <<< 17) ||| ((BitVec.ofBool pa_m).zeroExtend 32 <<< 18) |||
               ((BitVec.ofBool par_a).zeroExtend 32 <<< 28) ||| ((BitVec.ofBool pa_m).zeroExtend 32 <<< 29)
    let mAe := ((BitVec.ofBool par_a).zeroExtend 32 <<< 5) ||| ((BitVec.ofBool pe_m).zeroExtend 32 <<< 6) |||
               ((BitVec.ofBool par_a).zeroExtend 32 <<< 19) ||| ((BitVec.ofBool pe_m).zeroExtend 32 <<< 20) |||
               ((BitVec.ofBool par_a).zeroExtend 32 <<< 24) ||| ((BitVec.ofBool pe_m).zeroExtend 32 <<< 25)
    let XvA_new := base + (s0a ^^^ mAa) + (s1e ^^^ mAe)
    par_a = par_ref ∧ XvA_new = XvA_ref := by
  intro e0s0 s0a s1e mja0 che0 base Xv0 par_ref am em m2a m2e Xv2 XvA_ref
        par_a pa_m pe_m mAa mAe XvA_new
  have hpar : par_a = par_ref := by
    change (base.truncate 8 + s0a.truncate 8 + s1e.truncate 8).getLsbD 5 =
           (base + s0a + s1e).getLsbD 5
    have htr : (base + s0a + s1e).truncate 8 =
               base.truncate 8 + s0a.truncate 8 + s1e.truncate 8 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add]
      omega
    have hg := congrArg (fun v : BitVec 8 => v.getLsbD 5) htr
    simpa [BitVec.truncate, BitVec.getLsbD_setWidth] using hg.symm
  refine ⟨hpar, ?_⟩
  dsimp only [XvA_new, XvA_ref, Xv2, Xv0, mAa, mAe, m2a, m2e, pa_m, pe_m]
  rw [hpar]
  cases par_ref with
  | false =>
    simp [BitVec.ofBool_false, BitVec.xor_zero]
  | true =>
    have ha : (BitVec.zeroExtend 32 (BitVec.ofBool true) <<< 8 |||
               BitVec.zeroExtend 32 (BitVec.ofBool (true && am)) <<< 9 |||
               BitVec.zeroExtend 32 (BitVec.ofBool true) <<< 17 |||
               BitVec.zeroExtend 32 (BitVec.ofBool (true && am)) <<< 18 |||
               BitVec.zeroExtend 32 (BitVec.ofBool true) <<< 28 |||
               BitVec.zeroExtend 32 (BitVec.ofBool (true && am)) <<< 29) =
              (0x10020100#32 ||| BitVec.zeroExtend 32 (BitVec.ofBool am) <<< 9 |||
               BitVec.zeroExtend 32 (BitVec.ofBool am) <<< 18 |||
               BitVec.zeroExtend 32 (BitVec.ofBool am) <<< 29) := by
      cases am <;> decide
    have he : (BitVec.zeroExtend 32 (BitVec.ofBool true) <<< 5 |||
               BitVec.zeroExtend 32 (BitVec.ofBool (true && em)) <<< 6 |||
               BitVec.zeroExtend 32 (BitVec.ofBool true) <<< 19 |||
               BitVec.zeroExtend 32 (BitVec.ofBool (true && em)) <<< 20 |||
               BitVec.zeroExtend 32 (BitVec.ofBool true) <<< 24 |||
               BitVec.zeroExtend 32 (BitVec.ofBool (true && em)) <<< 25) =
              (0x01080020#32 ||| BitVec.zeroExtend 32 (BitVec.ofBool em) <<< 6 |||
               BitVec.zeroExtend 32 (BitVec.ofBool em) <<< 20 |||
               BitVec.zeroExtend 32 (BitVec.ofBool em) <<< 25) := by
      cases em <;> decide
    simp only [ite_true]
    rw [ha, he]

/-- **B2b: Optional 5-Bit 3-to-2 CSA Ripple-Carry Parity Variant:**
    Exact bit-5 parity of `base + s0a + s1e` computed via 3-to-2 carry-save
    addition and 5-step 1-bit ripple carry (`-41,491,840 g/SW` extra over B2a). -/
theorem v91_cut_b2b_push_bb6_csa5_par_exact (x y z : BitVec 32) :
    let maj3 (a b c : BitVec 32) := (a &&& b) ||| (a &&& c) ||| (b &&& c)
    let sb := x ^^^ y ^^^ z
    let cb := (maj3 x y z) <<< 1
    let rcStep (rc : Bool) (b : Nat) : Bool :=
      let p := sb.getLsbD b
      let q := cb.getLsbD b
      (p && q) || ((p ^^ q) && rc)
    let rc5 := rcStep (rcStep (rcStep (rcStep (rcStep false 0) 1) 2) 3) 4
    let c5 := (maj3 x y z).getLsbD 4
    (x.getLsbD 5 ^^ y.getLsbD 5 ^^ z.getLsbD 5 ^^ c5 ^^ rc5) = (x + y + z).getLsbD 5 := by
  intro maj3 sb cb rcStep rc5 c5
  have hcsa : x + y + z = sb + cb := by
    have h1 := bv_add_eq_xor_add_mul_and x y
    have h2 := bv_add_eq_xor_add_mul_and (x ^^^ y) z
    have h3 : ((x &&& y) + ((x ^^^ y) &&& z)) = maj3 x y z := by
      have hdisj : (x &&& y) &&& ((x ^^^ y) &&& z) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
        cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
      have hadd := bv_xor_eq_add_of_disjoint (x &&& y) ((x ^^^ y) &&& z) hdisj
      rw [← hadd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [maj3, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
    have hmul : ∀ u : BitVec 32, 2#32 * u = u <<< 1 := fun u => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                 BitVec.toNat_ofNat]
      rw [show 2 % 2 ^ 32 = 2 by decide, Nat.pow_one, Nat.mul_comm]
    have hsum : x + y + z = (x ^^^ y ^^^ z) + 2#32 * ((x &&& y) + ((x ^^^ y) &&& z)) := by
      rw [h1]
      have : (x ^^^ y) + 2#32 * (x &&& y) + z = (x ^^^ y) + z + 2#32 * (x &&& y) := by ac_rfl
      rw [this, h2, BitVec.mul_add]
      ac_rfl
    rw [hsum, h3, hmul]
  rw [hcsa]
  -- Directly prove bit 5 equality using `rc5 = carry 5`
  have hrc5_eq : rc5 = decide ((sb.toNat % 2 ^ 5 + cb.toNat % 2 ^ 5) / 2 ^ 5 = 1) := by
    have hstep : ∀ n, n < 32 → ∀ rc,
        rc = decide ((sb.toNat % 2 ^ n + cb.toNat % 2 ^ n) / 2 ^ n = 1) →
        rcStep rc n = decide ((sb.toNat % 2 ^ (n + 1) + cb.toNat % 2 ^ (n + 1)) / 2 ^ (n + 1) = 1) := by
      intro n hn rc hrc
      rw [hrc]
      have hdiv := add_mod_pow_succ_div sb.toNat cb.toNat 0 n
      simp only [Nat.add_zero] at hdiv
      rw [hdiv]
      rw [← nat_bit_eq_div_mod sb.toNat n, ← nat_bit_eq_div_mod cb.toNat n]
      have hrc_le : (sb.toNat % 2 ^ n + cb.toNat % 2 ^ n) / 2 ^ n ≤ 1 := by
        have ha := Nat.mod_lt sb.toNat (Nat.pow_pos (by omega : 0 < 2) (n := n))
        have hb := Nat.mod_lt cb.toNat (Nat.pow_pos (by omega : 0 < 2) (n := n))
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      dsimp only [rcStep]
      change (((sb.toNat.testBit n) && (cb.toNat.testBit n)) ||
              (((sb.toNat.testBit n) ^^ (cb.toNat.testBit n)) &&
               decide ((sb.toNat % 2 ^ n + cb.toNat % 2 ^ n) / 2 ^ n = 1))) = _
      cases h1 : sb.toNat.testBit n <;> cases h2 : cb.toNat.testBit n <;>
        cases hc : (sb.toNat % 2 ^ n + cb.toNat % 2 ^ n) / 2 ^ n with
        | zero => rfl
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; rfl
    have h0 : false = decide ((sb.toNat % 2 ^ 0 + cb.toNat % 2 ^ 0) / 2 ^ 0 = 1) := by
      simp [Nat.mod_one]
    exact hstep 4 (by omega) _ (hstep 3 (by omega) _ (hstep 2 (by omega) _
      (hstep 1 (by omega) _ (hstep 0 (by omega) _ h0))))
  have hbit5 : (sb + cb).getLsbD 5 = (sb.getLsbD 5 ^^ cb.getLsbD 5 ^^ rc5) := by
    rw [hrc5_eq]
    have hsp := add_div_pow_mod2 sb.toNat cb.toNat 0 0 5
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod] at hsp
    have htoNat : (sb + cb).toNat = (sb.toNat + cb.toNat) % 2 ^ 32 := by simp [BitVec.toNat_add]
    have hmod : ((sb.toNat + cb.toNat) % 2 ^ 32 / 2 ^ 5) % 2 = ((sb.toNat + cb.toNat) / 2 ^ 5) % 2 := by
      rw [show (2 ^ 32 : Nat) = 2 ^ 5 * 2 ^ 27 by decide, Nat.mod_mul_right_div_self]
      exact Nat.mod_mod_of_dvd _ (by decide)
    have hbit : ((sb + cb).getLsbD 5).toNat = (((sb.toNat + cb.toNat) / 2 ^ 5) % 2) := by
      change ((sb + cb).toNat.testBit 5).toNat = _
      rw [nat_bit_eq_div_mod, htoNat, hmod]
    rw [hsp, ← nat_bit_eq_div_mod sb.toNat 5, ← nat_bit_eq_div_mod cb.toNat 5] at hbit
    have hrc_le : (sb.toNat % 2 ^ 5 + cb.toNat % 2 ^ 5) / 2 ^ 5 ≤ 1 := by
      have ha := Nat.mod_lt sb.toNat (by decide : 0 < 2 ^ 5)
      have hb := Nat.mod_lt cb.toNat (by decide : 0 < 2 ^ 5)
      omega
    change ((sb + cb).getLsbD 5) = (sb.toNat.testBit 5 ^^ cb.toNat.testBit 5 ^^
      decide ((sb.toNat % 2 ^ 5 + cb.toNat % 2 ^ 5) / 2 ^ 5 = 1))
    cases ho : (sb + cb).getLsbD 5 <;> cases hb1 : sb.toNat.testBit 5 <;> cases hb2 : cb.toNat.testBit 5 <;>
      cases hc : (sb.toNat % 2 ^ 5 + cb.toNat % 2 ^ 5) / 2 ^ 5 with
      | zero =>
        rw [ho, hb1, hb2, hc] at hbit
        try rfl
        try (exfalso; simp at hbit)
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        rw [ho, hb1, hb2, hc] at hbit
        try rfl
        try (exfalso; simp at hbit)
  rw [hbit5]
  have hsb5 : sb.getLsbD 5 = (x.getLsbD 5 ^^ y.getLsbD 5 ^^ z.getLsbD 5) := by
    simp [sb]
  have hcb5 : cb.getLsbD 5 = c5 := by
    simp [cb, c5]
  rw [hsb5, hcb5]

/-- **B3: `scalar_reconstruct_y_v86` `R_A` / `R_B` Hoist Identity:**
    Hoisting `R_A = cn2 - ((HI19_BASE <<< 11) ||| K11_A)` and
    `R_B = cn2 - ((HI19_BASE <<< 11) ||| K11_B)` out of the `is_b` branch is
    bit-exact over all `cn2 : BitVec 32` and `is_b : Bool` (shown both
    generally and for `HYPER`: `0x009a9, 0x6e1, 0x7e1`). -/
theorem v91_cut_b3_s2y_ra_rb_hoist_exact (cn2 : BitVec 32) (is_b : Bool) :
    let HI19_BASE := 0x009a9#32
    let K11_A := 0x6e1#32
    let K11_B := 0x7e1#32
    let k11 := K11_A ||| ((BitVec.ofBool is_b).zeroExtend 32 <<< 8)
    let R_ref := (cn2 - ((HI19_BASE <<< 11) ||| k11)) &&& 0x3fffff#32
    let R_A := cn2 - ((HI19_BASE <<< 11) ||| K11_A)
    let R_B := cn2 - ((HI19_BASE <<< 11) ||| K11_B)
    let R_new := (if is_b then R_B else R_A) &&& 0x3fffff#32
    R_ref = R_new := by
  cases is_b <;> rfl

private theorem mod2_add_decide (n1 n2 : Nat) :
    decide ((n1 + n2) % 2 = 1) = (decide (n1 % 2 = 1) ^^ decide (n2 % 2 = 1)) := by
  have h1 : n1 % 2 = 0 ∨ n1 % 2 = 1 := by omega
  have h2 : n2 % 2 = 0 ∨ n2 % 2 = 1 := by omega
  rcases h1 with ha | ha <;> rcases h2 with hb | hb
  · rw [show (n1 + n2) % 2 = 0 by omega, ha, hb]; rfl
  · rw [show (n1 + n2) % 2 = 1 by omega, ha, hb]; rfl
  · rw [show (n1 + n2) % 2 = 1 by omega, ha, hb]; rfl
  · rw [show (n1 + n2) % 2 = 0 by omega, ha, hb]; rfl

private theorem bv8_getLsbD_4_eq (u : BitVec 8) :
    u.getLsbD 4 = decide ((u.toNat / 16) % 2 = 1) := by
  change u.toNat.testBit 4 = _
  rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 4 : Nat) = 16 by decide]

private theorem add5_div16 (x m c a : Nat) :
    (x + m + c + a + 1) / 16 =
    (x / 16 + m / 16 + c / 16 + a / 16) +
    (x % 16 + m % 16 + c % 16 + a % 16 + 1) / 16 := by
  have heq : x + m + c + a + 1 =
      (x % 16 + m % 16 + c % 16 + a % 16 + 1) +
      (x / 16 + m / 16 + c / 16 + a / 16) * 16 := by
    have hx := Nat.div_add_mod x 16
    have hm := Nat.div_add_mod m 16
    have hc := Nat.div_add_mod c 16
    have ha := Nat.div_add_mod a 16
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    rw [Nat.mul_comm 16] at hx hm hc ha
    omega
  rw [heq, Nat.add_mul_div_right _ _ (by decide : 0 < 16), Nat.add_comm]

private theorem bv8_add5_getLsbD_4 (x m c a : BitVec 8) :
    (x + m + c + (~~~a) + 1#8).getLsbD 4 =
    ((x.getLsbD 4) ^^ (m.getLsbD 4) ^^ (c.getLsbD 4) ^^ (!(a.getLsbD 4)) ^^
     decide (((x.toNat % 16 + m.toNat % 16 + c.toNat % 16 + (~~~a).toNat % 16 + 1) / 16) % 2 = 1)) := by
  have htoNat : (x + m + c + (~~~a) + 1#8).toNat =
      (x.toNat + m.toNat + c.toNat + (~~~a).toNat + 1) % 256 := by
    simp [BitVec.toNat_add]
  have hmod16 : ((x.toNat + m.toNat + c.toNat + (~~~a).toNat + 1) % 256 / 16) % 2 =
      ((x.toNat + m.toNat + c.toNat + (~~~a).toNat + 1) / 16) % 2 := by
    rw [show (256 : Nat) = 16 * 16 by decide, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ ⟨8, rfl⟩
  have hna : (!a.getLsbD 4) = (~~~a).getLsbD 4 := by simp
  rw [hna, bv8_getLsbD_4_eq (x + m + c + ~~~a + 1#8),
      bv8_getLsbD_4_eq x, bv8_getLsbD_4_eq m, bv8_getLsbD_4_eq c, bv8_getLsbD_4_eq (~~~a),
      htoNat, hmod16, add5_div16,
      mod2_add_decide, mod2_add_decide, mod2_add_decide, mod2_add_decide]

private theorem bv8_add2_getLsbD_4 (u v : BitVec 8) (hv : v.toNat % 16 = 1) :
    ((u + v) &&& 0x7f#8).getLsbD 4 =
    (u.getLsbD 4 ^^ v.getLsbD 4 ^^ decide ((u.toNat % 16 + 1) / 16 = 1)) := by
  have heq_b4 : ((u + v) &&& 0x7f#8).getLsbD 4 = (u + v).getLsbD 4 := by simp
  have htoNat : (u + v).toNat = (u.toNat + v.toNat) % 256 := by simp [BitVec.toNat_add]
  have hmod : ((u.toNat + v.toNat) % 256 / 16) % 2 = ((u.toNat + v.toNat) / 16) % 2 := by
    rw [show (256 : Nat) = 16 * 16 by decide, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ ⟨8, rfl⟩
  have hsp : (u.toNat + v.toNat) / 16 =
      u.toNat / 16 + v.toNat / 16 + (u.toNat % 16 + 1) / 16 := by
    have ha := Nat.div_add_mod u.toNat 16
    have hb := Nat.div_add_mod v.toNat 16
    have heq : u.toNat + v.toNat =
        (u.toNat % 16 + 1) + (u.toNat / 16 + v.toNat / 16) * 16 := by
      rw [Nat.add_mul]; omega
    rw [heq, Nat.add_mul_div_right _ _ (by decide : 0 < 16), Nat.add_comm]
  have hcle : (u.toNat % 16 + 1) / 16 ≤ 1 := by
    have := Nat.mod_lt u.toNat (by decide : 0 < 16); omega
  have hcm : ((u.toNat % 16 + 1) / 16) % 2 = (u.toNat % 16 + 1) / 16 :=
    Nat.mod_eq_of_lt (by omega)
  rw [heq_b4, bv8_getLsbD_4_eq, bv8_getLsbD_4_eq, bv8_getLsbD_4_eq,
      htoNat, hmod, hsp, mod2_add_decide, mod2_add_decide, hcm]

private theorem bx10_rearr (p1 p2 p3 p4 p5 q1 q2 q3 q4 q5 : Bool) :
    (p1 ^^ (p2 ^^ q5) ^^ (p3 ^^ p5) ^^ q4 ^^ p4) =
    ((p1 ^^ (p2 ^^ q1) ^^ (p3 ^^ q2) ^^ q3 ^^ p4) ^^
     (q4 ^^ q3) ^^ (q5 ^^ q1) ^^ (p5 ^^ q2)) := by
  have hperm :
      ((p1 ^^ (p2 ^^ q1) ^^ (p3 ^^ q2) ^^ q3 ^^ p4) ^^
       (q4 ^^ q3) ^^ (q5 ^^ q1) ^^ (p5 ^^ q2)) =
      ((p1 ^^ (p2 ^^ q5) ^^ (p3 ^^ p5) ^^ q4 ^^ p4) ^^
       ((q1 ^^ q1) ^^ (q2 ^^ q2) ^^ (q3 ^^ q3))) := by
    simp only [Bool.xor_comm, Bool.xor_left_comm]
  rw [hperm]; simp

private theorem bx_dist_and (p q r : Bool) : ((p ^^ q) && r) = ((p && r) ^^ (q && r)) := by
  cases p <;> cases q <;> cases r <;> rfl

private theorem bx_neg_xor (p q : Bool) : (p ^^ q) = ((!p) ^^ (!q)) := by
  cases p <;> cases q <;> rfl

/-- The 8 lane offsets `INV[0..7]` in `s1_epil_u64` (all congruent to `1 mod 16`). -/
def epilInv (k : Fin 8) : BitVec 8 :=
  match k.val with
  | 0 => 0x71#8 | 1 => 0x61#8 | 2 => 0x51#8 | 3 => 0x41#8
  | 4 => 0x31#8 | 5 => 0x21#8 | 6 => 0x11#8 | _ => 0x01#8

/-- **B4: `s1_epil_u64` `INV & 0xf == 1` Hoist Identity (All 8 Lanes):**
    Because `epilInv k &&& 0x0f#8 = 0x01#8` for every `k : Fin 8`, bits `0..3`
    of `K_sc`, `s0a0`, `s0a1`, `s0a0 ^^^ k0m`, and `k0m ||| s0a0` are strictly
    lane-invariant, `s0a2` flips iff `k` is even, and `K_sc[4]` is derived in
    1-bit gates (`-308,281,344 g/SW`). -/
theorem v91_cut_b4_s1_epil_inv_lo4_hoist_exact
    (k : Fin 8)
    (c9_lo7 ce0_lo7 c0x1_5 c0a1_5 c4x5_5 cv5_5 cx0_adj_5 : BitVec 8)
    (ab0 ab1 ab2 s1e0 : BitVec 64) :
    let a0_7 := (c9_lo7 + epilInv 7) &&& 0x7f#8
    let e0_7 := (a0_7 + ce0_lo7) &&& 0x7f#8
    let K_base := cx0_adj_5 + (c0a1_5 ^^^ (a0_7 &&& c0x1_5)) + (cv5_5 ^^^ (e0_7 &&& c4x5_5)) - a0_7
    let a0 := (c9_lo7 + epilInv k) &&& 0x7f#8
    let e0 := (a0 + ce0_lo7) &&& 0x7f#8
    let K_ref := cx0_adj_5 + (c0a1_5 ^^^ (a0 &&& c0x1_5)) + (cv5_5 ^^^ (e0 &&& c4x5_5)) - a0
    let s0a0_h := ab0 ^^^ mask64 (a0_7.getLsbD 2)
    let s0a1_h := ab1 ^^^ mask64 (a0_7.getLsbD 3)
    let s0a2_h := ab2 ^^^ mask64 (a0_7.getLsbD 4)
    let k0m_h  := mask64 (K_base.getLsbD 0)
    let s0a0_r := ab0 ^^^ mask64 (a0.getLsbD 2)
    let s0a1_r := ab1 ^^^ mask64 (a0.getLsbD 3)
    let s0a2_r := ab2 ^^^ mask64 (a0.getLsbD 4)
    let k0m_r  := mask64 (K_ref.getLsbD 0)
    let a4d := a0.getLsbD 4 ^^ a0_7.getLsbD 4
    let e4d := e0.getLsbD 4 ^^ e0_7.getLsbD 4
    let k4_new := K_base.getLsbD 4 ^^ a4d ^^ (a4d && c0x1_5.getLsbD 4) ^^ (e4d && c4x5_5.getLsbD 4)
    let s0a2_n := if k.val % 2 = 1 then s0a2_h else ~~~s0a2_h
    ((K_ref ^^^ K_base) &&& 0x0f#8 = 0#8) ∧
    (K_ref.getLsbD 4 = k4_new) ∧
    (s0a0_r = s0a0_h) ∧
    (s0a1_r = s0a1_h) ∧
    (s0a2_r = s0a2_n) ∧
    (s0a0_r ^^^ s1e0 ^^^ k0m_r = s1e0 ^^^ (s0a0_h ^^^ k0m_h)) ∧
    (k0m_r ||| s0a0_r = k0m_h ||| s0a0_h) := by
  intro a0_7 e0_7 K_base a0 e0 K_ref s0a0_h s0a1_h s0a2_h k0m_h
        s0a0_r s0a1_r s0a2_r k0m_r a4d e4d k4_new s0a2_n
  have hinv_lo4 : epilInv k &&& 0x0f#8 = 0x01#8 := by
    revert k; decide
  have hm0f_hi : ∀ i, ¬(i < 4) → (0x0f#8 : BitVec 8).getLsbD i = false := fun i h4 => by
    change (15 : Nat).testBit i = false
    apply Nat.testBit_lt_two_pow
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 4 ≤ i by omega)
    omega
  have hm0f_lo : ∀ i, i < 4 → (0x0f#8 : BitVec 8).getLsbD i = true := fun i h4 => by
    change (15 : Nat).testBit i = true
    rw [show (15 : Nat) = 2 ^ 4 - 1 by decide]
    exact testBit_pow_pred 4 i h4
  have hmask127 : ∀ x : BitVec 8, (x &&& 0x7f#8) &&& 0x0f#8 = x &&& 0x0f#8 := by
    intro x; rw [BitVec.and_assoc, show (0x7f#8 &&& 0x0f#8 : BitVec 8) = 0x0f#8 by decide]
  have htr : ∀ x : BitVec 8, x &&& 0x0f#8 = (x.truncate 4).zeroExtend 8 := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h4 : i < 4
    · simp only [BitVec.getLsbD_and, hm0f_lo i h4, Bool.and_true,
                 BitVec.truncate, BitVec.getLsbD_setWidth, hi, h4, decide_true, Bool.true_and]
    · simp only [BitVec.getLsbD_and, hm0f_hi i h4, Bool.and_false,
                 BitVec.truncate, BitVec.getLsbD_setWidth, hi, h4, decide_false, Bool.false_and]
  have htr_add : ∀ x y : BitVec 8, (x + y).truncate 4 = x.truncate 4 + y.truncate 4 := by
    intro x y; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add]; omega
  have ha0_lo4 : a0 &&& 0x0f#8 = a0_7 &&& 0x0f#8 := by
    change ((c9_lo7 + epilInv k) &&& 0x7f#8) &&& 0x0f#8 =
           ((c9_lo7 + epilInv 7) &&& 0x7f#8) &&& 0x0f#8
    rw [hmask127, hmask127, htr, htr, htr_add, htr_add]
    have hinv_tr : (epilInv k).truncate 4 = (epilInv 7).truncate 4 := by revert k; decide
    rw [hinv_tr]
  have he0_lo4 : e0 &&& 0x0f#8 = e0_7 &&& 0x0f#8 := by
    change ((a0 + ce0_lo7) &&& 0x7f#8) &&& 0x0f#8 =
           ((a0_7 + ce0_lo7) &&& 0x7f#8) &&& 0x0f#8
    rw [hmask127, hmask127, htr, htr, htr_add, htr_add]
    have ha0_tr : a0.truncate 4 = a0_7.truncate 4 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun v : BitVec 8 => v.getLsbD i) ha0_lo4
      simpa only [BitVec.getLsbD_and, hm0f_lo i hi, Bool.and_true,
                  BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] using this
    rw [ha0_tr]
  have ha0_bit : ∀ i < 4, a0.getLsbD i = a0_7.getLsbD i := by
    intro i hi
    have := congrArg (fun v : BitVec 8 => v.getLsbD i) ha0_lo4
    simpa only [BitVec.getLsbD_and, hm0f_lo i hi, Bool.and_true] using this
  have he0_bit : ∀ i < 4, e0.getLsbD i = e0_7.getLsbD i := by
    intro i hi
    have := congrArg (fun v : BitVec 8 => v.getLsbD i) he0_lo4
    simpa only [BitVec.getLsbD_and, hm0f_lo i hi, Bool.and_true] using this
  let mj  := c0a1_5 ^^^ (a0 &&& c0x1_5)
  let mj7 := c0a1_5 ^^^ (a0_7 &&& c0x1_5)
  let ch  := cv5_5 ^^^ (e0 &&& c4x5_5)
  let ch7 := cv5_5 ^^^ (e0_7 &&& c4x5_5)
  have hK_eq_add : K_ref = cx0_adj_5 + mj + ch + (~~~a0) + 1#8 := by
    dsimp only [K_ref, mj, ch]; rw [bv_sub_eq, bv_neg_eq_not_add_one]; ac_rfl
  have hK7_eq_add : K_base = cx0_adj_5 + mj7 + ch7 + (~~~a0_7) + 1#8 := by
    dsimp only [K_base, mj7, ch7]; rw [bv_sub_eq, bv_neg_eq_not_add_one]; ac_rfl
  have hlo4_mod16 : ∀ u v : BitVec 8, (∀ i < 4, u.getLsbD i = v.getLsbD i) → u.toNat % 16 = v.toNat % 16 := by
    intro u v hbits
    have hband : u &&& 0x0f#8 = v &&& 0x0f#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h4 : i < 4
      · simp only [BitVec.getLsbD_and, hm0f_lo i h4, Bool.and_true, hbits i h4]
      · simp only [BitVec.getLsbD_and, hm0f_hi i h4, Bool.and_false]
    have := congrArg BitVec.toNat hband
    simp only [BitVec.toNat_and, show (0x0f#8 : BitVec 8).toNat = 2 ^ 4 - 1 by decide,
               Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  have hmj_lo4 : mj.toNat % 16 = mj7.toNat % 16 := hlo4_mod16 mj mj7 fun i h4 => by
    simp only [mj, mj7, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha0_bit i h4]
  have hch_lo4 : ch.toNat % 16 = ch7.toNat % 16 := hlo4_mod16 ch ch7 fun i h4 => by
    simp only [ch, ch7, BitVec.getLsbD_xor, BitVec.getLsbD_and, he0_bit i h4]
  have hna0_lo4 : (~~~a0).toNat % 16 = (~~~a0_7).toNat % 16 := hlo4_mod16 (~~~a0) (~~~a0_7) fun i h4 => by
    simp only [BitVec.getLsbD_not, show i < 8 by omega, decide_true, Bool.true_and, ha0_bit i h4]
  have hK_lo4 : (K_ref ^^^ K_base) &&& 0x0f#8 = 0#8 := by
    have hK_mod16 : K_ref.toNat % 16 = K_base.toNat % 16 := by
      rw [hK_eq_add, hK7_eq_add]
      simp only [BitVec.toNat_add]
      have hmod256 : ∀ n, n % 256 % 16 = n % 16 := fun n => Nat.mod_mod_of_dvd n ⟨16, rfl⟩
      simp only [show (2 ^ 8 : Nat) = 256 by decide, hmod256]
      omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h4 : i < 4
    · have ht : K_ref.getLsbD i = K_base.getLsbD i := by
        change K_ref.toNat.testBit i = K_base.toNat.testBit i
        have := congrArg (fun n => n.testBit i) hK_mod16
        have htb : ∀ n, (n % 16).testBit i = n.testBit i := fun n => by
          rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]
          simp [h4]
        rw [htb, htb] at this; exact this
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
                 hm0f_lo i h4, Bool.and_true, ht]
      cases K_base.getLsbD i <;> rfl
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm0f_hi i h4, Bool.and_false]
  have hK_bit0 : K_ref.getLsbD 0 = K_base.getLsbD 0 := by
    have := congrArg (fun v : BitVec 8 => v.getLsbD 0) hK_lo4
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
               hm0f_lo 0 (by omega), Bool.and_true] at this
    cases h1 : K_ref.getLsbD 0 <;> cases h2 : K_base.getLsbD 0 <;> simp_all
  have hK_bit4 : K_ref.getLsbD 4 = k4_new := by
    dsimp only [k4_new]
    rw [hK_eq_add, hK7_eq_add, bv8_add5_getLsbD_4, bv8_add5_getLsbD_4, hmj_lo4, hch_lo4, hna0_lo4]
    dsimp only [mj, mj7, ch, ch7, a4d, e4d]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    rw [bx_dist_and, bx_dist_and, bx_neg_xor (a0.getLsbD 4) (a0_7.getLsbD 4)]
    exact bx10_rearr _ _ _ _ _ _ _ _ _ _
  have hs0a2 : s0a2_r = s0a2_n := by
    have ha4_flip : a0.getLsbD 4 = (if k.val % 2 = 1 then a0_7.getLsbD 4 else !(a0_7.getLsbD 4)) := by
      have hinv_m : ∀ j : Fin 8, (epilInv j).toNat % 16 = 1 := by decide
      dsimp only [a0, a0_7]
      rw [bv8_add2_getLsbD_4 c9_lo7 (epilInv k) (hinv_m k),
          bv8_add2_getLsbD_4 c9_lo7 (epilInv 7) (hinv_m 7)]
      have h7b : (epilInv 7).getLsbD 4 = false := by decide
      have hkb : ∀ j : Fin 8, (epilInv j).getLsbD 4 = decide (j.val % 2 = 0) := by decide
      rw [h7b, hkb k]
      by_cases hodd : k.val % 2 = 1
      · simp [hodd]
      · have heven : k.val % 2 = 0 := by omega
        simp [heven]
    dsimp only [s0a2_r, s0a2_n, s0a2_h]
    rw [ha4_flip]
    by_cases hodd : k.val % 2 = 1
    · simp [hodd]
    · simp only [hodd, ite_false]
      have hxor_allOnes : ∀ u : BitVec 64, u ^^^ 0xffffffffffffffff#64 = ~~~u := by
        intro u; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hone : (0xffffffffffffffff#64 : BitVec 64).getLsbD i = true := by
          change (0xffffffffffffffff : Nat).testBit i = true
          rw [show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 by decide]
          exact testBit_pow_pred 64 i hi
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, hone]
        cases u.getLsbD i <;> rfl
      cases a0_7.getLsbD 4 <;> simp [mask64, hxor_allOnes]
  refine ⟨hK_lo4, hK_bit4, ?_, ?_, hs0a2, ?_, ?_⟩
  · dsimp only [s0a0_r, s0a0_h]; rw [ha0_bit 2 (by omega)]
  · dsimp only [s0a1_r, s0a1_h]; rw [ha0_bit 3 (by omega)]
  · dsimp only [s0a0_r, s0a0_h, k0m_r, k0m_h]; rw [ha0_bit 2 (by omega), hK_bit0]; ac_rfl
  · dsimp only [s0a0_r, s0a0_h, k0m_r, k0m_h]; rw [ha0_bit 2 (by omega), hK_bit0, BitVec.or_comm]

/-- **B5: `handle_true_claw` Algebraic CSE & 1-Bit `fib` XOR Substitution:**
    Eliminates 6 `add/sub32` ops (`t_sm = smsc - ch0`, `cp = C_G17 - u`,
    `cn2 = cp - cw2`, `cw2` via `~~~S0 + ~~~cv5`) and replaces `f0_31 - df32`
    with `f0_31 ^^^ (df32 &&& 0x80000000)` when `df32 &&& 0x7fffffff = 0`
    (`-262,593,500 g/SW`). -/
theorem v91_cut_b5_handle_true_claw_cse_exact
    (c9 pw u ch0 ce0 cv0 cv1 cv2 cv4 cv5 f0_31 G17 S1_W15 C_BASE K2 df32 : BitVec 32) :
    let a0s  := c9 - pw
    let e0s  := a0s + ce0
    let sm   := S0 a0s + maj32 a0s cv0 cv1
    let smsc := sm + (S1 e0s + ch32 e0s cv4 cv5)
    let cx0_v := c9 - C_BASE - ch0
    let Xv_r := cx0_v + smsc - a0s
    let a1_r := (u - ch0) + smsc
    let e1_r := (cv2 + a1_r) - sm
    let cw2_r := 0#32 - S0 a1_r - maj32 a1_r a0s cv0 - cv5 - S1 e1_r - ch32 e1_r e0s cv4 - K2
    let cn2_r := G17 - S1_W15 - u - cw2_r
    let cp_r  := cn2_r + cw2_r
    let C_G17 := G17 - S1_W15
    let t_sm  := smsc - ch0
    let a1_n  := u + t_sm
    let Xv_n  := (pw + t_sm) - C_BASE
    let e1_n  := (cv2 + a1_n) - sm
    let cw2_n := ((~~~(S0 a1_n)) + (~~~cv5)) - maj32 a1_n a0s cv0 - S1 e1_n - ch32 e1_n e0s cv4 - (K2 - 2#32)
    let cp_n  := C_G17 - u
    let cn2_n := cp_n - cw2_n
    (Xv_n = Xv_r) ∧
    (a1_n = a1_r) ∧
    (e1_n = e1_r) ∧
    (cw2_n = cw2_r) ∧
    (cp_n = cp_r) ∧
    (cn2_n = cn2_r) ∧
    (df32 &&& 0x7fffffff#32 = 0#32 → f0_31 - df32 = f0_31 ^^^ (df32 &&& 0x80000000#32)) := by
  intro a0s e0s sm smsc cx0_v Xv_r a1_r e1_r cw2_r cn2_r cp_r
        C_G17 t_sm a1_n Xv_n e1_n cw2_n cp_n cn2_n
  have ha1 : a1_n = a1_r := by
    dsimp only [a1_n, a1_r, t_sm]; simp only [bv_sub_eq]; ac_rfl
  have hXv : Xv_n = Xv_r := by
    dsimp only [Xv_n, Xv_r, cx0_v, t_sm, a0s]
    simp only [bv_sub_eq, bv_neg_add, bv_neg_neg]
    have h1 : pw + (smsc + -ch0) + -C_BASE = (pw + -C_BASE) + (smsc + -ch0) := by ac_rfl
    have h2 : c9 + -C_BASE + -ch0 + smsc + (-c9 + pw) =
              (c9 + -c9) + (pw + -C_BASE) + (smsc + -ch0) := by ac_rfl
    rw [h1, h2, bv_add_neg_self, BitVec.zero_add]
  have he1 : e1_n = e1_r := by dsimp only [e1_n, e1_r]; rw [ha1]
  have hcw2 : cw2_n = cw2_r := by
    dsimp only [cw2_n, cw2_r]
    rw [ha1, he1]
    simp only [bv_sub_eq, bv_neg_eq_not_add_one (S0 a1_r), bv_neg_eq_not_add_one cv5,
               BitVec.zero_add, bv_neg_add, bv_neg_neg]
    have h2 : (2#32 : BitVec 32) = 1#32 + 1#32 := rfl
    rw [h2]
    ac_rfl
  have hcp : cp_n = cp_r := by
    dsimp only [cp_n, cp_r, cn2_r, C_G17]; rw [bv_sub_add_cancel]
  have hcn2 : cn2_n = cn2_r := by
    dsimp only [cn2_n, cn2_r, cp_n, C_G17]; rw [hcw2]
  have hfib : df32 &&& 0x7fffffff#32 = 0#32 → f0_31 - df32 = f0_31 ^^^ (df32 &&& 0x80000000#32) := by
    intro hlow
    have hdichot : ∀ v : BitVec 32, v &&& 0x7fffffff#32 = 0#32 → v = 0#32 ∨ v = 0x80000000#32 := by
      intro v hv
      have hbit : ∀ i, i < 31 → v.getLsbD i = false := by
        intro i hi
        have := congrArg (fun w : BitVec 32 => w.getLsbD i) hv
        have hm : (0x7fffffff#32 : BitVec 32).getLsbD i = true := by
          change (0x7fffffff : Nat).testBit i = true
          rw [show (0x7fffffff : Nat) = 2 ^ 31 - 1 by decide]
          exact testBit_pow_pred 31 i hi
        simpa [hm] using this
      cases h31 : v.getLsbD 31 with
      | false =>
        left; apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hlt : i < 31
        · simp [hbit i hlt]
        · have : i = 31 := by omega
          subst this; simpa [BitVec.getLsbD] using h31
      | true =>
        right; apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hlt : i < 31
        · have hm : (0x80000000#32 : BitVec 32).getLsbD i = false := by
            change (0x80000000 : Nat).testBit i = false
            rw [show (0x80000000 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]
            simp [show 31 ≠ i by omega]
          simp [hbit i hlt, hm]
        · have : i = 31 := by omega
          subst this
          change v.toNat.testBit 31 = (0x80000000 : Nat).testBit 31
          rw [show (0x80000000 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow_self]; exact h31
    cases hdichot df32 hlow with
    | inl h0 => subst h0; simp
    | inr hH =>
      subst hH
      have hsub : f0_31 - 0x80000000#32 = f0_31 + 0x80000000#32 := by
        rw [bv_sub_eq]; congr 1
      have hand : (0x80000000#32 &&& 0x80000000#32 : BitVec 32) = 0x80000000#32 := by decide
      rw [hsub, hand, bv_add_eq_xor_add_mul_and]
      have hmul0 : 2#32 * (f0_31 &&& 0x80000000#32) = 0#32 := by
        have hmask0 : (f0_31 &&& 0x80000000#32) &&& 0x7fffffff#32 = 0#32 := by
          rw [BitVec.and_assoc, show (0x80000000#32 &&& 0x7fffffff#32 : BitVec 32) = 0#32 by decide,
              BitVec.and_zero]
        rcases hdichot (f0_31 &&& 0x80000000#32) hmask0 with hz | hz <;> rw [hz] <;> decide
      rw [hmul0, BitVec.add_zero]
  exact ⟨hXv, ha1, he1, hcw2, hcp, hcn2, hfib⟩

/-- **B6: `v86_run_online_window` & `compress39_b0_w15_reg` `K38` Fold:**
    Cancels `cv3`, folds `K0` and `K1 - C_BASE - F0`, rewrites
    `ch0 = ~~~cv6 - (K1 - 1)`, and folds `K38` into `(IV_E, IV_A)`
    (`-105,971,712 g/SW`). -/
theorem v91_cut_b6_run_online_win_and_k38_fold_exact
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 h e f g d a b c w38
     G16 S1_W14 F0 C_BASE K0 K1 K38 IV_A IV_E : BitVec 32) :
    let ce0_r := cv3 - S0 cv0 - maj32 cv0 cv1 cv2
    let cw0_r := ce0_r - cv3 - cv7 - S1 cv4 - ch32 cv4 cv5 cv6 - K0
    let ch0_r := 0#32 - cv6 - K1
    let c9_r  := G16 - S1_W14 - cw0_r
    let cx0_r := c9_r - C_BASE - ch0_r - F0
    let CONST_C9  := G16 - S1_W14 + K0
    let CONST_CX0 := K1 - C_BASE - F0
    let sm0   := S0 cv0 + maj32 cv0 cv1 cv2
    let ce0_n := cv3 - sm0
    let c9_n  := CONST_C9 + cv7 + S1 cv4 + ch32 cv4 cv5 cv6 + sm0
    let ch0_n := (~~~cv6) - (K1 - 1#32)
    let cx0_n := c9_n + cv6 + CONST_CX0
    let t1_r := h + S1 e + ch32 e f g + K38 + w38
    let t2   := S0 a + maj32 a b c
    let eo_r := IV_E + (d + t1_r)
    let ao_r := IV_A + (t1_r + t2)
    let t1_n := h + S1 e + ch32 e f g + w38
    let eo_n := (d + t1_n) + (IV_E + K38)
    let ao_n := (t1_n + t2) + (IV_A + K38)
    (ce0_n = ce0_r) ∧
    (c9_n = c9_r) ∧
    (ch0_n = ch0_r) ∧
    (cx0_n = cx0_r) ∧
    (eo_n = eo_r) ∧
    (ao_n = ao_r) := by
  intro ce0_r cw0_r ch0_r c9_r cx0_r CONST_C9 CONST_CX0 sm0 ce0_n c9_n ch0_n cx0_n
        t1_r t2 eo_r ao_r t1_n eo_n ao_n
  have hce0 : ce0_n = ce0_r := by
    dsimp only [ce0_n, ce0_r, sm0]; simp only [bv_sub_eq, bv_neg_add]; ac_rfl
  have hc9 : c9_n = c9_r := by
    have hc9_alg : ∀ (g s k c3 s0m c7 s14 ch4 : BitVec 32),
        g + -s + k + c7 + s14 + ch4 + s0m =
        g + -s + (-c3 + s0m + c3 + c7 + s14 + ch4 + k) := by
      intro g s k c3 s0m c7 s14 ch4
      have h1 : -c3 + s0m + c3 + c7 + s14 + ch4 + k = (c3 + -c3) + (s0m + c7 + s14 + ch4 + k) := by
        ac_rfl
      rw [h1, bv_add_neg_self, BitVec.zero_add]; ac_rfl
    dsimp only [c9_n, c9_r, cw0_r, ce0_r, CONST_C9, sm0]
    simp only [bv_sub_eq, bv_neg_add, bv_neg_neg]
    have h := hc9_alg G16 S1_W14 K0 cv3 (S0 cv0 + maj32 cv0 cv1 cv2) cv7 (S1 cv4) (ch32 cv4 cv5 cv6)
    simp only [BitVec.add_assoc] at h ⊢
    exact h
  have hch0 : ch0_n = ch0_r := by
    dsimp only [ch0_n, ch0_r]
    simp only [bv_sub_eq, bv_neg_eq_not_add_one cv6, BitVec.zero_add, bv_neg_add, bv_neg_neg]
    ac_rfl
  have hcx0 : cx0_n = cx0_r := by
    have hcx0_alg : ∀ (r cb v k1 f0 : BitVec 32),
        r + v + (k1 - cb - f0) = r - cb - ((~~~v) - (k1 - 1#32)) - f0 := by
      intro r cb v k1 f0
      have hneg : -(~~~v) = v + 1#32 := by
        rw [bv_neg_eq_not_add_one, bv_xor_not_cancel_self]
      have hcan : (1#32 + -1#32 : BitVec 32) = 0#32 := rfl
      simp only [bv_sub_eq, bv_neg_add, bv_neg_neg, hneg]
      have hre : r + -cb + (v + 1#32 + (k1 + -1#32)) + -f0 =
                 r + v + (k1 + -cb + -f0) + (1#32 + -1#32) := by ac_rfl
      rw [hre, hcan, BitVec.add_zero]
    dsimp only [cx0_n, cx0_r, CONST_CX0]
    rw [hc9, ← hch0]
    exact hcx0_alg c9_r C_BASE cv6 K1 F0
  have heo : eo_n = eo_r := by dsimp only [eo_n, eo_r, t1_n, t1_r]; ac_rfl
  have hao : ao_n = ao_r := by dsimp only [ao_n, ao_r, t1_n, t1_r]; ac_rfl
  exact ⟨hce0, hc9, hch0, hcx0, heo, hao⟩

/-- **B7a & B8: Exact Drop-In and Tier-2 `v9.1` Gate-Savings Waterfall:**
    Certifies the `B7a` unrolled `q_rem` savings (`dec = 5g` across `B0/B1/B2`),
    `B8` `S3B` `LY` DAG sharing (`69.14M + 48.03M + 5.06M`, exact ledger total
    `122,232,000 g/SW`), `FIN17 HI = 39,683 < 2^16` `u16` fit,
    and exact `v9.0 -> Drop-in v9.1` (`-3,950,196,622 g/SW`) and `Tier-2 v9.1`
    (`-5,398,156,772 g/SW`) totals. -/
theorem v91_cut_b7a_b8_waterfall_ledger_exact :
    let v90_b_win := 85988873802
    let dB1  := 1116968000
    let dB7a := (100500 * 640 + 100500 * 960 + 31600 * 480) * 5
    let dB2  := 533010560
    let dB3  := 522713870
    let dB4  := 308281344
    let dB5  := 262593500
    let dB8  := 122232000
    let dB6  := 105971712
    let dB9a := 98585636
    let dB9b := 1546545786
    dB7a = 879840000 ∧
    dB1 + dB7a + dB2 + dB3 + dB4 + dB5 + dB8 + dB6 + dB9a = 3950196622 ∧
    v90_b_win - (dB1 + dB7a + dB2 + dB3 + dB4 + dB5 + dB8 + dB6 + dB9a) = 82038677180 ∧
    dB1 + dB7a + dB2 + dB3 + dB4 + dB5 + dB8 + dB6 + dB9b = 5398156772 ∧
    v90_b_win - (dB1 + dB7a + dB2 + dB3 + dB4 + dB5 + dB8 + dB6 + dB9b) = 80590717030 ∧
    39683 < 2 ^ 16 := by
  decide

/-- Pure-core iteration helper `iter f n x = f (f ... (f x))`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

private theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    change iter f (a + b) (f x) = iter f a (iter f b (f x))
    exact ih (f x)

private theorem iter_succ_apply' {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := by
  rw [Nat.add_comm]
  exact iter_add f 1 n x

/-- 6-bit maximal-period LFSR transition `x^6 + x^5 + 1` (`P = 63`, 1 XOR tap). -/
def lfsr6Step (st : BitVec 6) : BitVec 6 :=
  (st <<< 1) ||| (BitVec.ofBool (st.getLsbD 5 ^^ st.getLsbD 4)).zeroExtend 6

def lfsr6CheckNoHit (s : BitVec 6) : Nat → Bool
  | 0 => true
  | n + 1 => (s != 1#6) && lfsr6CheckNoHit (lfsr6Step s) n

private theorem lfsr6CheckNoHit_sound (s : BitVec 6) (n : Nat)
    (h : lfsr6CheckNoHit s n = true) :
    ∀ k, k < n → iter lfsr6Step k s ≠ 1#6 := by
  induction n generalizing s with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    unfold lfsr6CheckNoHit at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    cases k with
    | zero => simpa [iter] using h.1
    | succ k =>
      change iter lfsr6Step k (lfsr6Step s) ≠ 1#6
      exact ih (lfsr6Step s) h.2 k (by omega)

private theorem lfsr6_period_check :
    iter lfsr6Step 63 1#6 = 1#6 ∧
    lfsr6CheckNoHit (lfsr6Step 1#6) 62 = true := by
  have h1 : iter lfsr6Step 9 1#6    = 0x18#6 := by decide
  have h2 : iter lfsr6Step 9 0x18#6 = 0x0f#6 := by decide
  have h3 : iter lfsr6Step 9 0x0f#6 = 0x0e#6 := by decide
  have h4 : iter lfsr6Step 9 0x0e#6 = 0x16#6 := by decide
  have h5 : iter lfsr6Step 9 0x16#6 = 0x19#6 := by decide
  have h6 : iter lfsr6Step 9 0x19#6 = 0x17#6 := by decide
  have h7 : iter lfsr6Step 9 0x17#6 = 0x01#6 := by decide
  refine ⟨?_, ?_⟩
  · have h63 : iter lfsr6Step 63 1#6 =
        iter lfsr6Step 9 (iter lfsr6Step 9 (iter lfsr6Step 9 (iter lfsr6Step 9
          (iter lfsr6Step 9 (iter lfsr6Step 9 (iter lfsr6Step 9 1#6)))))) := by
      rw [← iter_add, ← iter_add, ← iter_add, ← iter_add, ← iter_add, ← iter_add]
    rw [h63, h1, h2, h3, h4, h5, h6, h7]
  · have hsplit : ∀ s m n, lfsr6CheckNoHit s (m + n) =
        (lfsr6CheckNoHit s m && lfsr6CheckNoHit (iter lfsr6Step m s) n) := by
      intro s m n; induction m generalizing s with
      | zero => simp [lfsr6CheckNoHit, iter]
      | succ m ih =>
        rw [show m + 1 + n = (m + n) + 1 by omega]
        simp only [lfsr6CheckNoHit, iter, ih (lfsr6Step s), Bool.and_assoc]
    have c1 : lfsr6CheckNoHit (lfsr6Step 1#6) 8 = true := by decide
    have c2 : lfsr6CheckNoHit (0x18#6) 9 = true := by decide
    have c3 : lfsr6CheckNoHit (0x0f#6) 9 = true := by decide
    have c4 : lfsr6CheckNoHit (0x0e#6) 9 = true := by decide
    have c5 : lfsr6CheckNoHit (0x16#6) 9 = true := by decide
    have c6 : lfsr6CheckNoHit (0x19#6) 9 = true := by decide
    have c7 : lfsr6CheckNoHit (0x17#6) 9 = true := by decide
    rw [show 62 = 8 + (9 + (9 + (9 + (9 + (9 + 9))))) by omega]
    rw [hsplit, hsplit, hsplit, hsplit, hsplit, hsplit]
    have s1 : iter lfsr6Step 8 (lfsr6Step 1#6) = 0x18#6 := h1
    rw [c1, s1, c2, h2, c3, h3, c4, h4, c5, h5, c6, h6, c7]
    rfl

/-- **B9a: `LFSR6` Exact Maximal Period `P = 63` & Universal Abort-at-`K+1`:**
    The 1-XOR-tap `x^6 + x^5 + 1` LFSR has exact period `63` on `1#6`, acts
    injectively (hence bijectively) on `BitVec 6` states, and for **every**
    `K : Nat` (in particular `K = 38,500,000` for `BM`), starting at
    `init = iter lfsr6Step (63 - (K % 63 + 1)) 1#6` hits `1#6` for the
    `(K / 63 + 1)`-th time at exact tick `K + 1`. -/
theorem v91_cut_b9a_lfsr6_period63_exact :
    iter lfsr6Step 63 1#6 = 1#6 ∧
    (∀ t, 0 < t → t < 63 → iter lfsr6Step t 1#6 ≠ 1#6) ∧
    (∀ s1 s2 : BitVec 6, lfsr6Step s1 = lfsr6Step s2 → s1 = s2) ∧
    (∀ K : Nat,
      let t0 := K % 63 + 1
      let hi := K / 63
      let init := iter lfsr6Step (63 - t0) 1#6
      iter lfsr6Step (K + 1) init = 1#6 ∧
      ∀ t, 0 < t → t < K + 1 →
        (iter lfsr6Step t init = 1#6 ↔ ∃ q, q < hi ∧ t = q * 63 + t0)) ∧
    ((38500000 % 63 + 1) = 8 ∧ 38500000 / 63 = 611111) := by
  have ⟨h63, hall⟩ := lfsr6_period_check
  have hlt63 : ∀ t, 0 < t → t < 63 → iter lfsr6Step t 1#6 ≠ 1#6 := by
    intro t ht0 ht63
    have h := lfsr6CheckNoHit_sound (lfsr6Step 1#6) 62 hall (t - 1) (by omega)
    have heq : t = (t - 1) + 1 := by omega
    rw [heq]
    exact h
  have hinj : ∀ s1 s2 : BitVec 6, lfsr6Step s1 = lfsr6Step s2 → s1 = s2 := by
    intro s1 s2 h
    have hbit : ∀ i, i < 6 → (lfsr6Step s1).getLsbD i = (lfsr6Step s2).getLsbD i :=
      fun i _ => congrArg (fun v : BitVec 6 => v.getLsbD i) h
    have hb0 : s1.getLsbD 0 = s2.getLsbD 0 := by simpa [lfsr6Step] using hbit 1 (by omega)
    have hb1 : s1.getLsbD 1 = s2.getLsbD 1 := by simpa [lfsr6Step] using hbit 2 (by omega)
    have hb2 : s1.getLsbD 2 = s2.getLsbD 2 := by simpa [lfsr6Step] using hbit 3 (by omega)
    have hb3 : s1.getLsbD 3 = s2.getLsbD 3 := by simpa [lfsr6Step] using hbit 4 (by omega)
    have hb4 : s1.getLsbD 4 = s2.getLsbD 4 := by simpa [lfsr6Step] using hbit 5 (by omega)
    have hb5 : s1.getLsbD 5 = s2.getLsbD 5 := by
      have hx : (s1.getLsbD 5 ^^ s1.getLsbD 4) = (s2.getLsbD 5 ^^ s2.getLsbD 4) := by
        simpa [lfsr6Step] using hbit 0 (by omega)
      rw [hb4] at hx
      cases h1 : s1.getLsbD 5 <;> cases h2 : s2.getLsbD 5 <;> cases s2.getLsbD 4 <;> simp_all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hmul63 : ∀ q : Nat, iter lfsr6Step (q * 63) 1#6 = 1#6 := by
    intro q; induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.succ_mul, iter_add, h63, ih]
  have hiff_63 : ∀ n : Nat, iter lfsr6Step n 1#6 = 1#6 ↔ 63 ∣ n := by
    intro n
    have hdiv := Nat.div_add_mod n 63
    have hr : n % 63 < 63 := Nat.mod_lt n (by omega)
    have heq : iter lfsr6Step n 1#6 = iter lfsr6Step (n % 63) 1#6 := by
      conv => lhs; rw [← hdiv]
      rw [Nat.add_comm, Nat.mul_comm, iter_add, hmul63]
    rw [heq]
    constructor
    · intro h
      by_cases h0 : n % 63 = 0
      · exact Nat.dvd_of_mod_eq_zero h0
      · exact absurd h (hlt63 (n % 63) (by omega) hr)
    · rintro ⟨q, hq⟩
      have h0 : n % 63 = 0 := by omega
      simp [h0, iter]
  have huniv : ∀ K : Nat,
      let t0 := K % 63 + 1
      let hi := K / 63
      let init := iter lfsr6Step (63 - t0) 1#6
      iter lfsr6Step (K + 1) init = 1#6 ∧
      ∀ t, 0 < t → t < K + 1 →
        (iter lfsr6Step t init = 1#6 ↔ ∃ q, q < hi ∧ t = q * 63 + t0) := by
    intro K t0 hi init
    have ht0_le : t0 ≤ 63 := by dsimp [t0]; omega
    have ht0_pos : 0 < t0 := by dsimp [t0]; omega
    have hK1 : K + 1 = hi * 63 + t0 := by dsimp [hi, t0]; omega
    have hstep : ∀ t, iter lfsr6Step t init = iter lfsr6Step (t + (63 - t0)) 1#6 :=
      fun t => (iter_add lfsr6Step t (63 - t0) 1#6).symm
    constructor
    · rw [hstep, hiff_63]
      exact ⟨hi + 1, by omega⟩
    · intro t htpos htlt
      rw [hstep, hiff_63]
      constructor
      · rintro ⟨m, hm⟩
        have hm_pos : 1 ≤ m := by omega
        refine ⟨m - 1, by omega, by omega⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q + 1, by omega⟩
  exact ⟨h63, hlt63, hinj, huniv, by decide⟩

/-- **B9b: Exact Deterministic Ripple Borrow Down-Counter Abort-at-`k+1`:**
    For **any** bit-width `w` and **any** initial count `k < 2^w`, iterating the
    `w`-bit ripple decrement `fun r => r - 1#w` from `BitVec.ofNat w k` hits
    `0#w` for the **first** time at step `k` (so checking `prev == 0#w` aborts
    at exact tick `k + 1`). -/
theorem v91_cut_b9b_ripple_down_counter_exact (w k : Nat) (hk : k < 2 ^ w) :
    let step (r : BitVec w) : BitVec w := r - 1#w
    iter step k (BitVec.ofNat w k) = 0#w ∧
    ∀ t, t < k → iter step t (BitVec.ofNat w k) ≠ 0#w := by
  intro step
  have hiter : ∀ t, t ≤ k → iter step t (BitVec.ofNat w k) = BitVec.ofNat w (k - t) := by
    intro t ht; induction t with
    | zero => rfl
    | succ t ih =>
      rw [iter_succ_apply', ih (by omega)]
      dsimp only [step]
      apply BitVec.eq_of_toNat_eq
      have hkt_pos : 1 ≤ k - t := by omega
      have hkt_lt : k - t < 2 ^ w := by omega
      have h1_lt : 1 < 2 ^ w := by omega
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkt_lt,
                 Nat.mod_eq_of_lt h1_lt]
      have hsub_lt : k - (t + 1) < 2 ^ w := by omega
      have hsum : 2 ^ w - 1 + (k - t) = (k - (t + 1)) + 2 ^ w := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
  constructor
  · have h := hiter k (Nat.le_refl k)
    simpa using h
  · intro t ht hzero
    rw [hiter t (by omega)] at hzero
    have htn := congrArg BitVec.toNat hzero
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at htn
    rw [Nat.mod_eq_of_lt (by omega : k - t < 2 ^ w)] at htn
    omega

-- ============================================================================
-- Section 3: Kernel Foundation Audit (`#print axioms`)
-- ============================================================================

#print axioms w12_carry_invariant_lt3
#print axioms w12_three_term_carry_exact
#print axioms w12_two_term_carry_equiv
#print axioms s1_flip_bit31_xor_mask
#print axioms w12_zero_carry_necessity_iff
#print axioms bits9_rref_equiv
#print axioms bits9_b9_run_iff
#print axioms b9_rev_step_adjoint
#print axioms m9_u31_param_equiv
#print axioms m9_early_b18_b26_soundness
#print axioms m9_and_bits9_stage6_zero_fn_combined
#print axioms m9_bits9_witness_190324_nonvacuous
#print axioms v91_cut_b1_fin_drain_exact
#print axioms v91_cut_b2a_push_bb6_u8_par_exact
#print axioms v91_cut_b2b_push_bb6_csa5_par_exact
#print axioms v91_cut_b3_s2y_ra_rb_hoist_exact
#print axioms v91_cut_b4_s1_epil_inv_lo4_hoist_exact
#print axioms v91_cut_b5_handle_true_claw_cse_exact
#print axioms v91_cut_b6_run_online_win_and_k38_fold_exact
#print axioms v91_cut_b7a_b8_waterfall_ledger_exact
#print axioms v91_cut_b9a_lfsr6_period63_exact
#print axioms v91_cut_b9b_ripple_down_counter_exact

end Sha256M9PrunerAndV91CutsProofs
