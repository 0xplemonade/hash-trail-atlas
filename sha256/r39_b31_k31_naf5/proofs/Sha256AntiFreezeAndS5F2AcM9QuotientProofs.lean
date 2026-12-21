/-
  Sha256AntiFreezeAndS5F2AcM9QuotientProofs.lean
  Pure-Kernel Lean 4 Formal Proofs for:
    1. Part 1 (Anti-Freeze & W12 Carry-Lock):
       - Exact equivalence: ((w12L ^^^ w12R) >>> 18) &&& 7 = 0  ↔  carry_out_17 = 0
         (and implies ((w12L ^^^ w12R) >>> 18) &&& 15 = 8, i.e., xW12[18..20]=000, xW12[21]=1)
       - Exact anti-carry bias: 61/64 (s14 = -s12) vs 59/64 (s14 = +s12)
       - Exact dW[27] mod 8 / mod 16 lock under cf16 (100% dW[27]≡0 mod 16 when carry_out_17=0;
         0% dW[27]≡0 mod 2 when carry_out_17≠0)
       - Exact 3×3 Latin-square bijection of s0(W12) and s1(W16) onto BITS9 = 0x14044aa8#32
       - Exact XOR-difference invariance of s0(W12) under w12L[0..11] (equidistribution)
    2. Part 2 (F2_ac+M9 & F2_w12lock_ac+M9 0-FN Soundness):
       - Universal 0-FN soundness of iterative arc-consistency F2_ac+M9 (and _u2 split)
         for ALL valid SHA-256 R10..R12 + M9 tuples (no dE16 assumption -> covers E202 & B104!)
       - Exact W12 carry-lock cw12 ∈ {0,1,2} (init 2) and cadd ∈ {-1,0,1} soundness under cf16
    3. Part 3 (Stage-5 Σ₁ Locality Barrier & Exact Minimal-State Quotients):
       - S1 (ROTR {6,11,25}) linear-sweep frontier = 32 for ALL 32 cyclic starting offsets
       - S1 contiguous half-circle vertex cut = 32 / 32; S0 (ROTR {2,13,22}) frontier = 32
       - Exact 6 → 4 state lossless bisimulation quotient of uncoupled `dp6_b10` for `k ≥ c9`
         via `v = c + br10 ∈ {-1, 0, 1, 2}` (and 6-state minimality when `lo0 = true` is included)
       - Pairwise non-equivalence (exact minimality) of 4-state `r12` automaton

  Toolchain: Lean 4.35.0 pure kernel
  Invariants: 0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 ofReduceBool, 0 custom axioms.

  Explicit Attribution:
    - Lamb (@lamb356): Wave 64–75B K31-NAF5 / E202 / B104 / s14=-s12 / JointE8DP discoveries.
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision track.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer architecture.
-/

namespace Sha256AntiFreezeAndS5F2AcM9

/-! ## 1. Pure-Kernel BitVec 32 Definitions & Helpers (0 imports) -/

def H32 : BitVec 32 := 0x80000000#32
def S0_FLIP_MASK : BitVec 32 := 0x11002000#32  -- 2^28 | 2^24 | 2^13
def S1_FLIP_MASK : BitVec 32 := 0x00205000#32  -- 2^21 | 2^14 | 2^12
def BITS9_MASK   : BitVec 32 := 0x14044aa8#32  -- {3,5,7,9,11,14,18,26,28}

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def sgnZ (s : Bool) : Int := if s then 1 else -1
def sgnBV (s : Bool) : BitVec 32 := if s then 1#32 else 0xffffffff#32

def dW12FromSigns (s12 s14 s21 : Bool) : BitVec 32 :=
  (sgnBV s12 <<< 12) + (sgnBV s14 <<< 14) + (sgnBV s21 <<< 21)

def b2n (b : Bool) : Nat := if b then 1 else 0
def b2i (b : Bool) : Int := if b then 1 else 0

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem bv32_getLsbD_eq_decide (x : BitVec 32) (k : Nat) :
    x.getLsbD k = decide (x.toNat / 2 ^ k % 2 = 1) := by
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

private theorem bv32_getLsbD_of_ge32 (x : BitVec 32) (k : Nat) (hk : 32 ≤ k) :
    x.getLsbD k = false := by
  rw [bv32_getLsbD_eq_decide]
  have hlt : x.toNat < 2 ^ k :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hk)
  rw [Nat.div_eq_of_lt hlt]
  decide

private theorem bv32_toNat_and_7 (x : BitVec 32) : (x &&& 7#32).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

private theorem bv32_toNat_and_15 (x : BitVec 32) : (x &&& 15#32).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

private theorem bv32_toNat_and_1 (x : BitVec 32) : (x &&& 1#32).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1

private theorem nat_mod_pow_div_mod2 (m k t : Nat) (hkt : k < t) :
    (m % 2 ^ t) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
  have heq : 2 ^ t = 2 ^ k * (2 * 2 ^ (t - k - 1)) := by
    calc 2 ^ t = 2 ^ (k + 1 + (t - k - 1)) := by congr 1; omega
      _ = 2 ^ (k + 1) * 2 ^ (t - k - 1) := Nat.pow_add 2 (k + 1) (t - k - 1)
      _ = (2 ^ k * 2) * 2 ^ (t - k - 1) := by rw [Nat.pow_succ]
      _ = 2 ^ k * (2 * 2 ^ (t - k - 1)) := Nat.mul_assoc _ _ _
  rw [heq, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd (m / 2 ^ k) ⟨2 ^ (t - k - 1), rfl⟩

private theorem nat_mod_pow_succ (a k : Nat) :
    a % 2 ^ (k + 1) = a % 2 ^ k + 2 ^ k * (a / 2 ^ k % 2) := by
  have hp : 0 < 2 ^ k := two_pow_pos k
  have h1 : a % (2 ^ k * 2) = a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2) := by
    rw [Nat.mod_mul]
  rw [Nat.pow_succ]
  exact h1

private theorem nat_div_add_mul_left (a b d : Nat) (hd : 0 < d) :
    (a + d * b) / d = a / d + b :=
  Nat.add_mul_div_left a b hd

private theorem bv32_bit_rotr (x : BitVec 32) (n b : Nat) (hn : 0 < n ∧ n < 32) (hb : b < 32) :
    (rotr32 x n).getLsbD b = x.getLsbD ((b + n) % 32) := by
  unfold rotr32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : b + n < 32
  · have hmod : (n + b) % 32 = n + b := by omega
    have hlt : b < 32 - n := by omega
    simp [hmod, hlt, hb, Nat.add_comm]
  · have hge : ¬ (b < 32 - n) := by omega
    have hmod : (b + n) % 32 = b - (32 - n) := by omega
    have hzero : x.getLsbD (n + b) = false := bv32_getLsbD_of_ge32 x (n + b) (by omega)
    rw [hmod, hzero]
    simp [hb, hge]

private theorem bv32_bit_S1 (x : BitVec 32) (b : Nat) (hb : b < 32) :
    (S1_32 x).getLsbD b =
      (x.getLsbD ((b + 6) % 32) ^^ x.getLsbD ((b + 11) % 32) ^^ x.getLsbD ((b + 25) % 32)) := by
  unfold S1_32
  simp only [BitVec.getLsbD_xor]
  rw [bv32_bit_rotr x 6 b (by omega) hb,
      bv32_bit_rotr x 11 b (by omega) hb,
      bv32_bit_rotr x 25 b (by omega) hb]

private theorem bv32_bit_s0 (x : BitVec 32) (b : Nat) (hb : b < 32) :
    (s0_32 x).getLsbD b =
      (x.getLsbD ((b + 7) % 32) ^^ x.getLsbD ((b + 18) % 32) ^^ x.getLsbD (b + 3)) := by
  unfold s0_32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  rw [bv32_bit_rotr x 7 b (by omega) hb,
      bv32_bit_rotr x 18 b (by omega) hb,
      Nat.add_comm 3 b]

private theorem bv32_bit_s1 (x : BitVec 32) (b : Nat) (hb : b < 32) :
    (s1_32 x).getLsbD b =
      (x.getLsbD ((b + 17) % 32) ^^ x.getLsbD ((b + 19) % 32) ^^ x.getLsbD (b + 10)) := by
  unfold s1_32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  rw [bv32_bit_rotr x 17 b (by omega) hb,
      bv32_bit_rotr x 19 b (by omega) hb,
      Nat.add_comm 10 b]

private theorem bv32_bit_ch (e f g : BitVec 32) (b : Nat) (hb : b < 32) :
    (ch32 e f g).getLsbD b = (if e.getLsbD b then f.getLsbD b else g.getLsbD b) := by
  unfold ch32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hb, decide_true, Bool.true_and]
  cases e.getLsbD b <;> cases f.getLsbD b <;> cases g.getLsbD b <;> rfl

private theorem bv32_add_bit (x y : BitVec 32) (b : Nat) (hb : b < 32) :
    (x + y).getLsbD b =
      (x.getLsbD b ^^ y.getLsbD b ^^ decide (((x.toNat % 2 ^ b) + (y.toNat % 2 ^ b)) ≥ 2 ^ b)) := by
  rw [bv32_getLsbD_eq_decide (x + y) b, bv32_getLsbD_eq_decide x b, bv32_getLsbD_eq_decide y b,
      BitVec.toNat_add, nat_mod_pow_div_mod2 (x.toNat + y.toNat) b 32 hb]
  have hp : 0 < 2 ^ b := two_pow_pos b
  have h1 : x.toNat = x.toNat % 2 ^ b + 2 ^ b * (x.toNat / 2 ^ b) := (Nat.mod_add_div x.toNat (2 ^ b)).symm
  have h2 : y.toNat = y.toNat % 2 ^ b + 2 ^ b * (y.toNat / 2 ^ b) := (Nat.mod_add_div y.toNat (2 ^ b)).symm
  have hsum : x.toNat + y.toNat =
      (x.toNat % 2 ^ b + y.toNat % 2 ^ b) + 2 ^ b * (x.toNat / 2 ^ b + y.toNat / 2 ^ b) := by
    rw [Nat.mul_add]; omega
  have hdiv : (x.toNat + y.toNat) / 2 ^ b =
      (x.toNat % 2 ^ b + y.toNat % 2 ^ b) / 2 ^ b + x.toNat / 2 ^ b + y.toNat / 2 ^ b := by
    rw [hsum, nat_div_add_mul_left _ _ _ hp]; omega
  have hxlt : x.toNat % 2 ^ b < 2 ^ b := Nat.mod_lt _ hp
  have hylt : y.toNat % 2 ^ b < 2 ^ b := Nat.mod_lt _ hp
  have hcarry : (x.toNat % 2 ^ b + y.toNat % 2 ^ b) / 2 ^ b =
      if x.toNat % 2 ^ b + y.toNat % 2 ^ b ≥ 2 ^ b then 1 else 0 := by
    by_cases hc : x.toNat % 2 ^ b + y.toNat % 2 ^ b ≥ 2 ^ b
    · simp only [hc, ↓reduceIte]
      have hge1 : 1 ≤ (x.toNat % 2 ^ b + y.toNat % 2 ^ b) / 2 ^ b :=
        Nat.le_div_iff_mul_le hp |>.mpr (by omega)
      have hlt2 : (x.toNat % 2 ^ b + y.toNat % 2 ^ b) / 2 ^ b < 2 :=
        Nat.div_lt_iff_lt_mul hp |>.mpr (by omega)
      omega
    · simp only [hc, ↓reduceIte]
      exact Nat.div_eq_of_lt (by omega)
  rw [hdiv, hcarry]
  generalize hx_p : x.toNat / 2 ^ b = px
  generalize hy_p : y.toNat / 2 ^ b = py
  by_cases hc : x.toNat % 2 ^ b + y.toNat % 2 ^ b ≥ 2 ^ b
  · simp only [hc, ↓reduceIte, decide_true]
    rcases (by omega : px % 2 = 0 ∨ px % 2 = 1) with hx | hx <;>
    rcases (by omega : py % 2 = 0 ∨ py % 2 = 1) with hy | hy <;>
    simp [hx, hy] <;> omega
  · simp only [hc, ↓reduceIte, decide_false]
    rcases (by omega : px % 2 = 0 ∨ px % 2 = 1) with hx | hx <;>
    rcases (by omega : py % 2 = 0 ∨ py % 2 = 1) with hy | hy <;>
    simp [hx, hy] <;> omega

/-! ## 2. Part 1 — Anti-Freeze, W12 Carry-Lock, dW[27] Mod-16 & 61/64 vs 59/64 -/

def lo12_17_sum (v6 : Nat) (s12 s14 : Bool) : Int :=
  (v6 : Int) + sgnZ s12 + 4 * sgnZ s14

def cout17Zero (v6 : Nat) (s12 s14 : Bool) : Bool :=
  decide (0 ≤ lo12_17_sum v6 s12 s14 ∧ lo12_17_sum v6 s12 s14 < 64)

/-- Exact exhaustive count: when `s12 == s14`, exactly `59 / 64` residues stay in `[0, 63]`. -/
theorem w12_cout17_count_s12_eq_s14 :
    ((List.range 64).filter (fun v => cout17Zero v true true)).length = 59 ∧
    ((List.range 64).filter (fun v => cout17Zero v false false)).length = 59 := by
  decide

/-- Exact exhaustive count: when `s12 == -s14`, exactly `61 / 64` residues stay in `[0, 63]`. -/
theorem w12_cout17_count_s12_neg_s14 :
    ((List.range 64).filter (fun v => cout17Zero v true false)).length = 61 ∧
    ((List.range 64).filter (fun v => cout17Zero v false true)).length = 61 := by
  decide

/-- Pure algebraic proof (for ALL `2^32` `w12L` and ALL 8 `(s12, s14, s21)`):
    1. `((w12L ^^^ (w12L + dW12)) >>> 18) &&& 7 = 0  ↔  carry_out_17 = 0`
    2. `carry_out_17 = 0  →  ((w12L ^^^ (w12L + dW12)) >>> 18) &&& 15 = 8`
    3. `carry_out_17 ≠ 0  →  (w12L ^^^ (w12L + dW12)).getLsbD 18 = true` -/
theorem w12_carry_out_17_exact_laws (w12L : BitVec 32) (s12 s14 s21 : Bool) :
    let dW12 := dW12FromSigns s12 s14 s21
    let w12R := w12L + dW12
    let xw := w12L ^^^ w12R
    let v6 := (w12L.toNat / 4096) % 64
    (((xw >>> 18) &&& 7#32 = 0#32) ↔ cout17Zero v6 s12 s14 = true) ∧
    (cout17Zero v6 s12 s14 = true → ((xw >>> 18) &&& 15#32 = 8#32)) ∧
    (cout17Zero v6 s12 s14 = false → xw.getLsbD 18 = true) := by
  let dW12 := dW12FromSigns s12 s14 s21
  let w12R := w12L + dW12
  let xw := w12L ^^^ w12R
  let v6 := (w12L.toNat / 4096) % 64
  let mid := w12L.toNat / 4096
  have hv6_lt : v6 < 64 := Nat.mod_lt _ (by decide)
  have hlo12_lt : w12L.toNat % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have h12_split : w12L.toNat = w12L.toNat % 4096 + 4096 * mid := (Nat.mod_add_div w12L.toNat 4096).symm
  -- Exact decomposition of dW12 = 4096 * d_q where d_q mod 512 ∈ {3, 5, 507, 509},
  -- and d_q / 512 mod 2 = 1 iff s14 = true (since s14=false borrows 1 from bit 21!).
  have hd_val : dW12.toNat % 4096 = 0 ∧
      ((dW12.toNat / 4096) % 512 = (if s12 && s14 then 5 else if !s12 && s14 then 3 else if s12 && !s14 then 509 else 507)) ∧
      ((dW12.toNat / 4096) / 512 % 2 = if s14 then 1 else 0) := by
    cases s12 <;> cases s14 <;> cases s21 <;> decide
  have hwR_div12 : w12R.toNat / 4096 = (mid + dW12.toNat / 4096) % 2 ^ 20 := by
    show (w12L + dW12).toNat / 4096 = _
    rw [BitVec.toNat_add]
    have hd_sp : dW12.toNat = 4096 * (dW12.toNat / 4096) := by
      have := Nat.mod_add_div dW12.toNat 4096; omega
    have hsum : w12L.toNat + dW12.toNat = w12L.toNat % 4096 + 4096 * (mid + dW12.toNat / 4096) := by
      rw [Nat.mul_add]; omega
    rw [hsum, show (2 ^ 32 : Nat) = 4096 * 2 ^ 20 by decide]
    have hm : (w12L.toNat % 4096 + 4096 * (mid + dW12.toNat / 4096)) % (4096 * 2 ^ 20) =
              w12L.toNat % 4096 + 4096 * ((mid + dW12.toNat / 4096) % 2 ^ 20) := by
      rw [Nat.mod_mul,
          nat_div_add_mul_left _ _ _ (by decide), Nat.div_eq_of_lt hlo12_lt, Nat.zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo12_lt]
    rw [hm, nat_div_add_mul_left _ _ _ (by decide), Nat.div_eq_of_lt hlo12_lt, Nat.zero_add]
  -- Now bits 18..21 of w12L, w12R are bits 6..9 of `mid` and `(mid + d_q) % 2^20`!
  have hbit_shift : ∀ i < 4, xw.getLsbD (18 + i) =
      decide (mid / 2 ^ (6 + i) % 2 ≠ ((mid + dW12.toNat / 4096) % 2 ^ 20) / 2 ^ (6 + i) % 2) := by
    intro i hi
    show (w12L ^^^ w12R).getLsbD (18 + i) = _
    rw [BitVec.getLsbD_xor, bv32_getLsbD_eq_decide w12L (18 + i), bv32_getLsbD_eq_decide w12R (18 + i)]
    have hpow : 2 ^ (18 + i) = 4096 * 2 ^ (6 + i) := by
      rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.pow_add]; congr 1; omega
    have hL : w12L.toNat / 2 ^ (18 + i) = mid / 2 ^ (6 + i) := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
    have hR : w12R.toNat / 2 ^ (18 + i) = (w12R.toNat / 4096) / 2 ^ (6 + i) := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
    rw [hL, hR, hwR_div12]
    let a := mid / 2 ^ (6 + i) % 2
    let b := ((mid + dW12.toNat / 4096) % 2 ^ 20) / 2 ^ (6 + i) % 2
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [a, b, ha, hb]
  -- Reduce `(mid + d_q) % 2^20` mod 1024 to `(mid + d_q) % 1024`!
  have hmod512_R : ∀ i < 3, ((mid + dW12.toNat / 4096) % 2 ^ 20) / 2 ^ (6 + i) % 2 =
      ((mid % 512 + (dW12.toNat / 4096) % 512) / 2 ^ (6 + i)) % 2 := by
    intro i hi
    rw [nat_mod_pow_div_mod2 _ (6 + i) 20 (by omega)]
    rw [← nat_mod_pow_div_mod2 (mid + dW12.toNat / 4096) (6 + i) 9 (by omega)]
    rw [show (2 ^ 9 : Nat) = 512 by decide, Nat.add_mod]
    rw [← Nat.add_mod]
    have := nat_mod_pow_div_mod2 (mid % 512 + (dW12.toNat / 4096) % 512) (6 + i) 9 (by omega)
    simpa [show (2 ^ 9 : Nat) = 512 by decide] using this
  have hmod512_L : ∀ i < 3, mid / 2 ^ (6 + i) % 2 = (mid % 512) / 2 ^ (6 + i) % 2 := by
    intro i hi
    simpa [show (2 ^ 9 : Nat) = 512 by decide] using (nat_mod_pow_div_mod2 mid (6 + i) 9 (by omega)).symm
  have hbit9_R : ((mid + dW12.toNat / 4096) % 2 ^ 20) / 512 % 2 =
      (mid / 512 + (dW12.toNat / 4096) / 512 + (mid % 512 + (dW12.toNat / 4096) % 512) / 512) % 2 := by
    rw [nat_mod_pow_div_mod2 _ 9 20 (by omega)]
    let dq := dW12.toNat / 4096
    have hm1 : mid = mid % 512 + 512 * (mid / 512) := (Nat.mod_add_div mid 512).symm
    have hd1 : dq = dq % 512 + 512 * (dq / 512) := (Nat.mod_add_div dq 512).symm
    have hsum : mid + dq = (mid % 512 + dq % 512) + 512 * (mid / 512 + dq / 512) := by
      rw [Nat.mul_add]; omega
    rw [hsum, nat_div_add_mul_left _ _ _ (by decide)]
    congr 1; omega
  -- Key arithmetic split: write mid % 512 = v6 + 64 * hi3 (hi3 < 8)!
  let hi3 := (mid % 512) / 64
  have hm512_eq : mid % 512 = v6 + 64 * hi3 := by
    have : (mid % 512) % 64 = v6 := Nat.mod_mod_of_dvd mid ⟨8, by decide⟩
    have := (Nat.mod_add_div (mid % 512) 64).symm
    omega
  have hhi3_lt : hi3 < 8 := by
    have : mid % 512 < 512 := Nat.mod_lt _ (by decide)
    omega
  let d512 := (dW12.toNat / 4096) % 512
  have hc0_cases : (cout17Zero v6 s12 s14 = true →
      ((mid % 512 + d512) / 64) % 8 = hi3 ∧ (mid % 512 + d512) / 512 = (if s12 || s14 then (if s12 && s14 then 0 else if !s12 && s14 then 0 else 1) else 1)) ∧
    (cout17Zero v6 s12 s14 = false →
      ((mid % 512 + d512) / 64) % 2 ≠ hi3 % 2) := by
    have hd_eq : d512 = (if s12 && s14 then 5 else if !s12 && s14 then 3 else if s12 && !s14 then 509 else 507) := hd_val.2.1
    rw [hm512_eq, hd_eq]
    cases s12 <;> cases s14 <;>
    simp only [cout17Zero, lo12_17_sum, sgnZ, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and,
               Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, decide_eq_true_eq, decide_eq_false_iff_not] <;>
    constructor <;> intro hc <;> omega
  have hxw_and7_iff : ((xw >>> 18) &&& 7#32 = 0#32) ↔
      (xw.getLsbD 18 = false ∧ xw.getLsbD 19 = false ∧ xw.getLsbD 20 = false) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (fun z => z.getLsbD 0) h; simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] using this
      · have := congrArg (fun z => z.getLsbD 1) h; simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] using this
      · have := congrArg (fun z => z.getLsbD 2) h; simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] using this
    · rintro ⟨g0, g1, g2⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
      by_cases h3 : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simpa using g0
        · simpa using g1
        · simpa using g2
      · have hm : (7#32).getLsbD i = false := by
          rw [bv32_getLsbD_eq_decide]
          have : 7 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
            have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
          simp [this]
        simp [hm]
  have hxw18_of_false : cout17Zero v6 s12 s14 = false → xw.getLsbD 18 = true := by
    intro hnc
    have hne := hc0_cases.2 hnc
    have hb := hbit_shift 0 (by omega)
    rw [show 18 + 0 = 18 by omega, show 6 + 0 = 6 by omega] at hb
    rw [hb, hmod512_L 0 (by omega), hmod512_R 0 (by omega)]
    exact decide_eq_true (by
      change hi3 % 2 ≠ ((mid % 512 + d512) / 64) % 2
      exact Ne.symm hne)
  refine ⟨?_, ?_, hxw18_of_false⟩
  · constructor
    · intro h7
      by_cases hc : cout17Zero v6 s12 s14 = true
      · exact hc
      · have hcf : cout17Zero v6 s12 s14 = false := Bool.eq_false_iff.mpr hc
        have h18t := hxw18_of_false hcf
        have h18f := (hxw_and7_iff.mp h7).1
        rw [h18t] at h18f; cases h18f
    · intro hc
      rw [hxw_and7_iff]
      have hdiv_eq := (hc0_cases.1 hc).1
      have h3 : ∀ i < 3, xw.getLsbD (18 + i) = false := by
        intro i hi
        rw [hbit_shift i (by omega), hmod512_L i hi, hmod512_R i hi]
        refine decide_eq_false (by
          have : (mid % 512) / 2 ^ (6 + i) % 2 = ((mid % 512) / 64) / 2 ^ i % 2 := by
            rw [Nat.div_div_eq_div_mul, show 64 * 2 ^ i = 2 ^ (6 + i) by
              rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add]]
          have h2 : (mid % 512 + d512) / 2 ^ (6 + i) % 2 = (((mid % 512 + d512) / 64) % 8) / 2 ^ i % 2 := by
            rw [nat_mod_pow_div_mod2 _ i 3 hi, Nat.div_div_eq_div_mul,
                show 64 * 2 ^ i = 2 ^ (6 + i) by rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add]]
          rw [this, h2, hdiv_eq]
          simp [hi3])
      exact ⟨h3 0 (by omega), h3 1 (by omega), h3 2 (by omega)⟩
  · intro hc
    -- Bits 18..20 are 0; check bit 21 flips to 1!
    have hlo3 : xw.getLsbD 18 = false ∧ xw.getLsbD 19 = false ∧ xw.getLsbD 20 = false := by
      have hdiv_eq := (hc0_cases.1 hc).1
      have h3 : ∀ i < 3, xw.getLsbD (18 + i) = false := by
        intro i hi
        rw [hbit_shift i (by omega), hmod512_L i hi, hmod512_R i hi]
        refine decide_eq_false (by
          have : (mid % 512) / 2 ^ (6 + i) % 2 = ((mid % 512) / 64) / 2 ^ i % 2 := by
            rw [Nat.div_div_eq_div_mul, show 64 * 2 ^ i = 2 ^ (6 + i) by
              rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add]]
          have h2 : (mid % 512 + d512) / 2 ^ (6 + i) % 2 = (((mid % 512 + d512) / 64) % 8) / 2 ^ i % 2 := by
            rw [nat_mod_pow_div_mod2 _ i 3 hi, Nat.div_div_eq_div_mul,
                show 64 * 2 ^ i = 2 ^ (6 + i) by rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add]]
          rw [this, h2, hdiv_eq]
          simp [hi3])
      exact ⟨h3 0 (by omega), h3 1 (by omega), h3 2 (by omega)⟩
    have h21 : xw.getLsbD 21 = true := by
      have hb := hbit_shift 3 (by omega)
      rw [show 18 + 3 = 21 by omega, show 6 + 3 = 9 by omega, show (2 ^ 9 : Nat) = 512 by decide] at hb
      rw [hb, hbit9_R]
      have hcarry9 : (dW12.toNat / 4096) / 512 % 2 = if s14 then 1 else 0 := hd_val.2.2
      have hq512 := (hc0_cases.1 hc).2
      have hsum_carry : ((dW12.toNat / 4096) / 512 + (mid % 512 + d512) / 512) % 2 = 1 := by
        cases s12 <;> cases s14 <;> cases s21 <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false] at hcarry9 hq512 <;> omega
      exact decide_eq_true (by omega)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h4 : i < 4
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · change (xw.getLsbD 18 && (15#32).getLsbD 0) = (8#32).getLsbD 0; rw [hlo3.1]; decide
      · change (xw.getLsbD 19 && (15#32).getLsbD 1) = (8#32).getLsbD 1; rw [hlo3.2.1]; decide
      · change (xw.getLsbD 20 && (15#32).getLsbD 2) = (8#32).getLsbD 2; rw [hlo3.2.2]; decide
      · change (xw.getLsbD 21 && (15#32).getLsbD 3) = (8#32).getLsbD 3; rw [h21]; decide
    · have hm : (15#32).getLsbD i = false := by
        rw [bv32_getLsbD_eq_decide]
        have : 15 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
          have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
        simp [this]
      have h8 : (8#32).getLsbD i = false := by
        rw [bv32_getLsbD_eq_decide]
        have : 8 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
          have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
        simp [this]
      simp [hm, h8]

/-- Under `cf16` (`w16R = w16L ^^^ S0_FLIP_MASK`), `ds1(W16)` has bits `0..2` = `000` and bit `3` = `1`! -/
theorem s1_cf16_low4_exact (w16L : BitVec 32) :
    let ds1 := s1_32 (w16L ^^^ S0_FLIP_MASK) - s1_32 w16L
    (ds1 &&& 7#32 = 0#32) ∧ (ds1.getLsbD 3 = true) := by
  have hbit : ∀ b < 4,
      (s1_32 (w16L ^^^ S0_FLIP_MASK)).getLsbD b =
      (if b == 3 then !((s1_32 w16L).getLsbD b) else (s1_32 w16L).getLsbD b) := by
    intro b hb
    rw [bv32_bit_s1 (w16L ^^^ S0_FLIP_MASK) b (by omega), bv32_bit_s1 w16L b (by omega)]
    simp only [BitVec.getLsbD_xor]
    have hcase : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl
    · have hf17 : S0_FLIP_MASK.getLsbD 17 = false := by decide
      have hf19 : S0_FLIP_MASK.getLsbD 19 = false := by decide
      have hf10 : S0_FLIP_MASK.getLsbD 10 = false := by decide
      change (w16L.getLsbD 17 ^^ S0_FLIP_MASK.getLsbD 17 ^^ (w16L.getLsbD 19 ^^ S0_FLIP_MASK.getLsbD 19) ^^ (w16L.getLsbD 10 ^^ S0_FLIP_MASK.getLsbD 10)) = _
      rw [hf17, hf19, hf10]; simp
    · have hf18 : S0_FLIP_MASK.getLsbD 18 = false := by decide
      have hf20 : S0_FLIP_MASK.getLsbD 20 = false := by decide
      have hf11 : S0_FLIP_MASK.getLsbD 11 = false := by decide
      change (w16L.getLsbD 18 ^^ S0_FLIP_MASK.getLsbD 18 ^^ (w16L.getLsbD 20 ^^ S0_FLIP_MASK.getLsbD 20) ^^ (w16L.getLsbD 11 ^^ S0_FLIP_MASK.getLsbD 11)) = _
      rw [hf18, hf20, hf11]; simp
    · have hf19 : S0_FLIP_MASK.getLsbD 19 = false := by decide
      have hf21 : S0_FLIP_MASK.getLsbD 21 = false := by decide
      have hf12 : S0_FLIP_MASK.getLsbD 12 = false := by decide
      change (w16L.getLsbD 19 ^^ S0_FLIP_MASK.getLsbD 19 ^^ (w16L.getLsbD 21 ^^ S0_FLIP_MASK.getLsbD 21) ^^ (w16L.getLsbD 12 ^^ S0_FLIP_MASK.getLsbD 12)) = _
      rw [hf19, hf21, hf12]; simp
    · have hf20 : S0_FLIP_MASK.getLsbD 20 = false := by decide
      have hf22 : S0_FLIP_MASK.getLsbD 22 = false := by decide
      have hf13 : S0_FLIP_MASK.getLsbD 13 = true := by decide
      change (w16L.getLsbD 20 ^^ S0_FLIP_MASK.getLsbD 20 ^^ (w16L.getLsbD 22 ^^ S0_FLIP_MASK.getLsbD 22) ^^ (w16L.getLsbD 13 ^^ S0_FLIP_MASK.getLsbD 13)) = _
      rw [hf20, hf22, hf13]
      cases w16L.getLsbD 20 <;> cases w16L.getLsbD 22 <;> cases w16L.getLsbD 13 <;> rfl
  have hlo0 : (s1_32 (w16L ^^^ S0_FLIP_MASK)).toNat % 8 = (s1_32 w16L).toNat % 8 := by
    have hmask : (s1_32 (w16L ^^^ S0_FLIP_MASK)) &&& 7#32 = (s1_32 w16L) &&& 7#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases h3 : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simpa [show (7#32).getLsbD 0 = true by decide] using hbit 0 (by omega)
        · simpa [show (7#32).getLsbD 1 = true by decide] using hbit 1 (by omega)
        · simpa [show (7#32).getLsbD 2 = true by decide] using hbit 2 (by omega)
      · have hm : (7#32).getLsbD i = false := by
          rw [bv32_getLsbD_eq_decide]
          have : 7 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
            have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
          simp [this]
        simp [hm]
    have hv := congrArg BitVec.toNat hmask
    rwa [bv32_toNat_and_7, bv32_toNat_and_7] at hv
  have hdiff_mod8 : (s1_32 (w16L ^^^ S0_FLIP_MASK) - s1_32 w16L).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub]; omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [bv32_toNat_and_7, hdiff_mod8]; rfl
  · have h3 := hbit 3 (by omega)
    simp only [beq_self_eq_true, ↓reduceIte] at h3
    rw [bv32_getLsbD_eq_decide] at h3 ⊢
    rw [BitVec.toNat_sub]
    let A := (s1_32 (w16L ^^^ S0_FLIP_MASK)).toNat
    let B := (s1_32 w16L).toNat
    have hA : A < 2 ^ 32 := BitVec.isLt _
    have hB : B < 2 ^ 32 := BitVec.isLt _
    have hne : A / 8 % 2 ≠ B / 8 % 2 := by
      intro heq
      have h3' := h3
      rw [bv32_getLsbD_eq_decide (s1_32 w16L) 3, show (2 ^ 3 : Nat) = 8 by decide] at h3'
      change decide (A / 8 % 2 = 1) = !(decide (B / 8 % 2 = 1)) at h3'
      rw [heq] at h3'
      cases hb : decide (B / 8 % 2 = 1) <;> rw [hb] at h3' <;> cases h3'
    exact decide_eq_true (by
      rw [show (2 ^ 3 : Nat) = 8 by decide]
      show (2 ^ 32 - B + A) % 2 ^ 32 / 8 % 2 = 1
      have hm8 : A % 8 = B % 8 := hlo0
      omega)

/-- Exact anti-freeze theorem: under `cf16` and `dW[18] == 0`,
    (1) `dW[27] ≡ 0 (mod 8)  ↔  carry_out_17 == 0`,
    (2) `carry_out_17 == 0  →  dW[27] ≡ 0 (mod 16)` (exact 16× lock!),
    (3) `carry_out_17 ≠ 0   →  dW[27] ≡ 1 (mod 2)` (exact 0% death!). -/
theorem dW27_mod8_mod16_exact_laws (w12L w16L : BitVec 32) (s12 s14 s21 : Bool) :
    let w12R := w12L + dW12FromSigns s12 s14 s21
    let w16R := w16L ^^^ S0_FLIP_MASK
    let dW27 := (s0_32 w12R - s0_32 w12L) - (s1_32 w16R - s1_32 w16L)
    let c0 := cout17Zero ((w12L.toNat / 4096) % 64) s12 s14
    (dW27 &&& 7#32 = 0#32 ↔ c0 = true) ∧
    (c0 = true → dW27 &&& 15#32 = 0#32) ∧
    (c0 = false → dW27 &&& 1#32 = 1#32) := by
  have hlock := w12_carry_out_17_exact_laws w12L s12 s14 s21
  have h16 := s1_cf16_low4_exact w16L
  let w12R := w12L + dW12FromSigns s12 s14 s21
  let w16R := w16L ^^^ S0_FLIP_MASK
  let ds0 := s0_32 w12R - s0_32 w12L
  let ds1 := s1_32 w16R - s1_32 w16L
  let c0 := cout17Zero ((w12L.toNat / 4096) % 64) s12 s14
  have hlo12 : w12R.toNat % 4096 = w12L.toNat % 4096 := by
    have hd : (dW12FromSigns s12 s14 s21).toNat % 4096 = 0 := by
      cases s12 <;> cases s14 <;> cases s21 <;> decide
    show (w12L + dW12FromSigns s12 s14 s21).toNat % 4096 = w12L.toNat % 4096
    rw [BitVec.toNat_add]; omega
  have hlo_bit : ∀ j < 12, w12R.getLsbD j = w12L.getLsbD j := by
    intro j hj
    rw [bv32_getLsbD_eq_decide w12R j, bv32_getLsbD_eq_decide w12L j,
        ← nat_mod_pow_div_mod2 w12R.toNat j 12 hj,
        ← nat_mod_pow_div_mod2 w12L.toNat j 12 hj,
        show (2 ^ 12 : Nat) = 4096 by decide, hlo12]
  have hs0_xor : ∀ b < 4,
      ((s0_32 w12R).getLsbD b != (s0_32 w12L).getLsbD b) = (w12L ^^^ w12R).getLsbD (18 + b) := by
    intro b hb
    rw [bv32_bit_s0 w12R b (by omega), bv32_bit_s0 w12L b (by omega), BitVec.getLsbD_xor,
        show (b + 7) % 32 = b + 7 by omega, show (b + 18) % 32 = 18 + b by omega,
        hlo_bit (b + 7) (by omega), hlo_bit (b + 3) (by omega)]
    cases w12L.getLsbD (b + 7) <;> cases w12L.getLsbD (b + 3) <;>
    cases w12L.getLsbD (18 + b) <;> cases w12R.getLsbD (18 + b) <;> rfl
  have hds1_mod8 : ds1.toNat % 8 = 0 := by
    have hv := congrArg BitVec.toNat h16.1
    rw [bv32_toNat_and_7] at hv; exact hv
  have hds1_bit3 : ds1.toNat / 8 % 2 = 1 := by
    have h := h16.2
    rw [bv32_getLsbD_eq_decide, show (2 ^ 3 : Nat) = 8 by decide, decide_eq_true_eq] at h
    exact h
  have hxor_ne : ∀ b < 4,
      (s0_32 w12R).getLsbD b ≠ (s0_32 w12L).getLsbD b ↔ (w12L ^^^ w12R).getLsbD (18 + b) = true := by
    intro b hb
    have h := hs0_xor b hb
    cases ha : (s0_32 w12R).getLsbD b <;> cases hc : (s0_32 w12L).getLsbD b <;>
    simp [ha, hc] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact h
  have hds0_m8_iff : ds0.toNat % 8 = 0 ↔ c0 = true := by
    have hzero : ds0.toNat % 8 = 0 ↔
        ((s0_32 w12R).getLsbD 0 = (s0_32 w12L).getLsbD 0 ∧
         (s0_32 w12R).getLsbD 1 = (s0_32 w12L).getLsbD 1 ∧
         (s0_32 w12R).getLsbD 2 = (s0_32 w12L).getLsbD 2) := by
      show (s0_32 w12R - s0_32 w12L).toNat % 8 = 0 ↔ _
      rw [BitVec.toNat_sub, bv32_getLsbD_eq_decide, bv32_getLsbD_eq_decide,
          bv32_getLsbD_eq_decide, bv32_getLsbD_eq_decide,
          bv32_getLsbD_eq_decide, bv32_getLsbD_eq_decide]
      simp only [show (2 ^ 0 : Nat) = 1 by decide, show (2 ^ 1 : Nat) = 2 by decide,
                 show (2 ^ 2 : Nat) = 4 by decide, decide_eq_decide]
      omega
    have hx0 : (((w12L ^^^ w12R) >>> 18) &&& 7#32 = 0#32) ↔
        ((w12L ^^^ w12R).getLsbD 18 = false ∧
         (w12L ^^^ w12R).getLsbD 19 = false ∧
         (w12L ^^^ w12R).getLsbD 20 = false) := by
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · have := congrArg (fun x => x.getLsbD 0) h
          simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, show (7#32).getLsbD 0 = true by decide] using this
        · have := congrArg (fun x => x.getLsbD 1) h
          simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, show (7#32).getLsbD 1 = true by decide] using this
        · have := congrArg (fun x => x.getLsbD 2) h
          simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, show (7#32).getLsbD 2 = true by decide] using this
      · rintro ⟨g0, g1, g2⟩
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
        by_cases h3 : i < 3
        · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl
          · simpa using g0
          · simpa using g1
          · simpa using g2
        · have hm : (7#32).getLsbD i = false := by
            rw [bv32_getLsbD_eq_decide]
            have : 7 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
              have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
            simp [this]
          simp [hm]
    rw [hzero, ← hlock.1, hx0]
    have e0 := hxor_ne 0 (by omega)
    have e1 := hxor_ne 1 (by omega)
    have e2 := hxor_ne 2 (by omega)
    have hflip : ∀ x y : Bool, x = y ↔ ¬ (x ≠ y) := fun x y => by cases x <;> cases y <;> decide
    have hf : ∀ x : Bool, x = false ↔ ¬ (x = true) := fun x => by cases x <;> decide
    rw [hflip, hflip, hflip, hf, hf, hf]
    exact ⟨fun ⟨a, b, c⟩ => ⟨fun h => a (e0.mpr h), fun h => b (e1.mpr h), fun h => c (e2.mpr h)⟩,
           fun ⟨a, b, c⟩ => ⟨fun h => a (e0.mp h), fun h => b (e1.mp h), fun h => c (e2.mp h)⟩⟩
  have hd27_mod8 : (ds0 - ds1).toNat % 8 = ds0.toNat % 8 := by
    rw [BitVec.toNat_sub]; omega
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hv := congrArg BitVec.toNat h
      rw [bv32_toNat_and_7, hd27_mod8] at hv
      exact hds0_m8_iff.mp hv
    · intro hc
      apply BitVec.eq_of_toNat_eq
      rw [bv32_toNat_and_7, hd27_mod8, hds0_m8_iff.mpr hc]; rfl
  · intro hc
    have hds0_m8 : ds0.toNat % 8 = 0 := hds0_m8_iff.mpr hc
    have h15 := hlock.2.1 hc
    have hb21 : (w12L ^^^ w12R).getLsbD 21 = true := by
      have := congrArg (fun x => x.getLsbD 3) h15
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
             show (15#32).getLsbD 3 = true by decide, show (8#32).getLsbD 3 = true by decide] using this
    have h3ne := (hxor_ne 3 (by omega)).mpr hb21
    have hds0_b3 : ds0.toNat / 8 % 2 = 1 := by
      show (s0_32 w12R - s0_32 w12L).toNat / 8 % 2 = 1
      have hm8 : (s0_32 w12R - s0_32 w12L).toNat % 8 = 0 := hds0_m8
      rw [BitVec.toNat_sub] at hm8 ⊢
      rw [bv32_getLsbD_eq_decide, bv32_getLsbD_eq_decide, show (2 ^ 3 : Nat) = 8 by decide] at h3ne
      have hA : (s0_32 w12R).toNat < 2 ^ 32 := BitVec.isLt _
      have hB : (s0_32 w12L).toNat < 2 ^ 32 := BitVec.isLt _
      have hne : (s0_32 w12R).toNat / 8 % 2 ≠ (s0_32 w12L).toNat / 8 % 2 := by
        intro heq; apply h3ne; rw [heq]
      omega
    have hm16 : (ds0 - ds1).toNat % 16 = 0 := by
      have hds0_lt : ds0.toNat < 2 ^ 32 := BitVec.isLt _
      have hds1_lt : ds1.toNat < 2 ^ 32 := BitVec.isLt _
      have hds0_m16 : ds0.toNat % 16 = 8 := by omega
      have hds1_m16 : ds1.toNat % 16 = 8 := by omega
      rw [BitVec.toNat_sub]; omega
    apply BitVec.eq_of_toNat_eq
    rw [bv32_toNat_and_15, hm16]; rfl
  · intro hnc
    have hx18 := hlock.2.2 hnc
    have h0ne := (hxor_ne 0 (by omega)).mpr hx18
    have hd0_odd : ds0.toNat % 2 = 1 := by
      show (s0_32 w12R - s0_32 w12L).toNat % 2 = 1
      rw [BitVec.toNat_sub]
      rw [bv32_getLsbD_eq_decide, bv32_getLsbD_eq_decide, show (2 ^ 0 : Nat) = 1 by decide] at h0ne
      have hne : (s0_32 w12R).toNat % 2 ≠ (s0_32 w12L).toNat % 2 := by
        intro heq; apply h0ne; simp [heq]
      omega
    apply BitVec.eq_of_toNat_eq
    rw [bv32_toNat_and_1]
    have : (ds0 - ds1).toNat % 2 = 1 := by rw [BitVec.toNat_sub]; omega
    rw [this]; rfl

/-- Exact `3×3` Latin-square bijection of `s0(W12)` taps of `{12,14,21}` and `s1(W16)` taps of `{13,24,28}` onto `BITS9_MASK`. -/
theorem bits9_latin_square_bijection :
    let m_w12 : BitVec 32 := (1#32 <<< 5) ||| (1#32 <<< 9) ||| (1#32 <<< 26) |||
                             (1#32 <<< 7) ||| (1#32 <<< 11) ||| (1#32 <<< 28) |||
                             (1#32 <<< 3) ||| (1#32 <<< 14) ||| (1#32 <<< 18)
    let m_w16 : BitVec 32 := (1#32 <<< 3) ||| (1#32 <<< 26) ||| (1#32 <<< 28) |||
                             (1#32 <<< 5) ||| (1#32 <<< 7) ||| (1#32 <<< 14) |||
                             (1#32 <<< 9) ||| (1#32 <<< 11) ||| (1#32 <<< 18)
    m_w12 = BITS9_MASK ∧ m_w16 = BITS9_MASK ∧
    s0_32 S1_FLIP_MASK = BITS9_MASK ∧ s1_32 S0_FLIP_MASK = BITS9_MASK := by
  decide

private theorem pow2_eq_4096_mul (j : Nat) (hj : 12 ≤ j) :
    2 ^ j = 4096 * 2 ^ (j - 12) := by
  have h12 : (4096 : Nat) = 2 ^ 12 := by decide
  rw [h12, ← Nat.pow_add, Nat.add_sub_of_le hj]

private theorem nat_div4096_add_no_wrap (a b : Nat) (hw : a % 4096 + b < 4096) :
    (a + b) / 4096 = a / 4096 := by
  have hsp : a = a % 4096 + 4096 * (a / 4096) := (Nat.mod_add_div a 4096).symm
  have hs : a + b = (a % 4096 + b) + 4096 * (a / 4096) := by
    calc a + b = (a % 4096 + 4096 * (a / 4096)) + b := by rw [← hsp]
      _ = (a % 4096 + b) + 4096 * (a / 4096) := by rw [Nat.add_right_comm]
  rw [hs, nat_div_add_mul_left _ _ _ (Nat.zero_lt_succ 4095), Nat.div_eq_of_lt hw, Nat.zero_add]

private theorem nat_div4096_add_mul4096_no_wrap (a b d : Nat)
    (hw : a % 4096 + b < 4096) (hd : d % 4096 = 0) :
    (a + b + d) / 4096 = (a + d) / 4096 := by
  have hd_eq : d = 4096 * (d / 4096) := by
    have := (Nat.mod_add_div d 4096).symm
    rw [hd, Nat.zero_add] at this
    exact this
  have hsp : a = a % 4096 + 4096 * (a / 4096) := (Nat.mod_add_div a 4096).symm
  have h1 : a + b + d = (a % 4096 + b) + 4096 * (a / 4096 + d / 4096) := by
    calc a + b + d = (a % 4096 + 4096 * (a / 4096)) + b + 4096 * (d / 4096) := by rw [← hsp, ← hd_eq]
      _ = (a % 4096 + b) + (4096 * (a / 4096) + 4096 * (d / 4096)) := by
            rw [Nat.add_right_comm (a % 4096) _ b, Nat.add_assoc]
      _ = (a % 4096 + b) + 4096 * (a / 4096 + d / 4096) := by rw [← Nat.mul_add]
  have h2 : a + d = a % 4096 + 4096 * (a / 4096 + d / 4096) := by
    calc a + d = (a % 4096 + 4096 * (a / 4096)) + 4096 * (d / 4096) := by rw [← hsp, ← hd_eq]
      _ = a % 4096 + (4096 * (a / 4096) + 4096 * (d / 4096)) := Nat.add_assoc _ _ _
      _ = a % 4096 + 4096 * (a / 4096 + d / 4096) := by rw [← Nat.mul_add]
  have hpos : 0 < 4096 := Nat.zero_lt_succ 4095
  rw [h1, h2, nat_div_add_mul_left _ _ _ hpos, nat_div_add_mul_left _ _ _ hpos,
      Nat.div_eq_of_lt hw, Nat.div_eq_of_lt (Nat.mod_lt a hpos)]

private theorem lo12_xor_s0_helper (w12L delta dW12 : BitVec 32)
    (hno_wrap : (w12L.toNat % 4096) + delta.toNat < 4096)
    (hd_lo : dW12.toNat % 4096 = 0) :
    (s0_32 ((w12L + delta) + dW12) ^^^ s0_32 (w12L + delta)) =
    (s0_32 (w12L + dW12) ^^^ s0_32 w12L) := by
  have hx : ∀ j < 32, ((w12L + delta + dW12).getLsbD j ^^ (w12L + delta).getLsbD j) =
                      ((w12L + dW12).getLsbD j ^^ w12L.getLsbD j) := by
    intro j hj
    by_cases h12 : j < 12
    · have heq_side : ∀ x : BitVec 32, (x + dW12).getLsbD j = x.getLsbD j := by
        intro x
        rw [bv32_getLsbD_eq_decide (x + dW12) j, bv32_getLsbD_eq_decide x j, BitVec.toNat_add,
            nat_mod_pow_div_mod2 _ j 32 hj,
            ← nat_mod_pow_div_mod2 (x.toNat + dW12.toNat) j 12 h12,
            ← nat_mod_pow_div_mod2 x.toNat j 12 h12,
            show (2 ^ 12 : Nat) = 4096 by decide]
        have hm : (x.toNat + dW12.toNat) % 4096 = x.toNat % 4096 := by
          rw [Nat.add_mod, hd_lo, Nat.add_zero, Nat.mod_mod]
        rw [hm]
      rw [heq_side (w12L + delta), heq_side w12L]
      cases (w12L + delta).getLsbD j <;> cases w12L.getLsbD j <;> rfl
    · have hge12 : 12 ≤ j := Nat.le_of_not_lt h12
      have hdiv_d : (w12L.toNat + delta.toNat) / 4096 = w12L.toNat / 4096 :=
        nat_div4096_add_no_wrap w12L.toNat delta.toNat hno_wrap
      have hno32 : w12L.toNat + delta.toNat < 2 ^ 32 := by
        have hlt : w12L.toNat < 2 ^ 32 := w12L.isLt
        have h20 : (2 ^ 32 : Nat) = 4096 * 2 ^ 20 := by decide
        have hq : w12L.toNat / 4096 < 2 ^ 20 := by
          exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ 4095)).mpr (by rw [← h20]; exact hlt)
        have hsp : w12L.toNat + delta.toNat =
            (w12L.toNat % 4096 + delta.toNat) + 4096 * (w12L.toNat / 4096) := by
          have := (Nat.mod_add_div w12L.toNat 4096).symm
          omega
        rw [hsp, h20]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hno_wrap _)
          (by rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left 4096 hq)
      have hpow : 2 ^ j = 4096 * 2 ^ (j - 12) := pow2_eq_4096_mul j hge12
      have hhi : (w12L + delta).getLsbD j = w12L.getLsbD j := by
        rw [bv32_getLsbD_eq_decide, bv32_getLsbD_eq_decide, BitVec.toNat_add,
            Nat.mod_eq_of_lt hno32, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_d]
      have hhi_r : (w12L + delta + dW12).getLsbD j = (w12L + dW12).getLsbD j := by
        have hdiv2 : (w12L.toNat + delta.toNat + dW12.toNat) / 4096 = (w12L.toNat + dW12.toNat) / 4096 :=
          nat_div4096_add_mul4096_no_wrap w12L.toNat delta.toNat dW12.toNat hno_wrap hd_lo
        have h32 : (2 ^ 32 : Nat) = 4096 * 2 ^ 20 := by decide
        have hm1 : ((w12L.toNat + delta.toNat + dW12.toNat) % 2 ^ 32) / 4096 =
                   ((w12L.toNat + dW12.toNat) % 2 ^ 32) / 4096 := by
          rw [h32, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hdiv2]
        rw [bv32_getLsbD_eq_decide, bv32_getLsbD_eq_decide, BitVec.toNat_add, BitVec.toNat_add,
            BitVec.toNat_add, Nat.mod_eq_of_lt hno32, hpow,
            ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hm1]
      rw [hhi_r, hhi]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_xor]
  rw [bv32_bit_s0 _ b hb, bv32_bit_s0 _ b hb, bv32_bit_s0 _ b hb, bv32_bit_s0 _ b hb]
  have hrearr : ∀ a1 a2 a3 b1 b2 b3 : Bool,
      ((a1 ^^ a2 ^^ a3) ^^ (b1 ^^ b2 ^^ b3)) = ((a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3)) := by
    intro a1 a2 a3 b1 b2 b3; cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  rw [hrearr, hrearr, hx ((b + 7) % 32) (by omega), hx ((b + 18) % 32) (by omega)]
  by_cases h3 : b + 3 < 32
  · rw [hx (b + 3) h3]
  · rw [bv32_getLsbD_of_ge32 _ (b + 3) (by omega), bv32_getLsbD_of_ge32 _ (b + 3) (by omega),
        bv32_getLsbD_of_ge32 _ (b + 3) (by omega), bv32_getLsbD_of_ge32 _ (b + 3) (by omega)]

/-- Exact equidistribution lemma: for ANY `delta < 4096` not carrying past bit 11,
    `s0(w12L) ^^^ s0(w12L + dW12)` is strictly invariant under `w12L ↦ w12L + delta`! -/
theorem xor_s0_w12_invariant_under_lo12 (w12L delta : BitVec 32) (s12 s14 s21 : Bool)
    (hlo : delta.toNat < 4096) (hno_wrap : (w12L.toNat % 4096) + delta.toNat < 4096) :
    let dW12 := dW12FromSigns s12 s14 s21
    (s0_32 ((w12L + delta) + dW12) ^^^ s0_32 (w12L + delta)) =
    (s0_32 (w12L + dW12) ^^^ s0_32 w12L) := by
  have _ := hlo
  have hd_lo : (dW12FromSigns s12 s14 s21).toNat % 4096 = 0 := by
    cases s12 <;> cases s14 <;> cases s21 <;> decide
  exact lo12_xor_s0_helper w12L delta (dW12FromSigns s12 s14 s21) hno_wrap hd_lo

/-! ## 3. Part 2 — Exact `F2_ac+M9` & `F2_w12lock_ac+M9` `0`-FN Soundness Theorems -/

def chBit (e f g : Bool) : Int :=
  b2i (if e then f else g)

theorem r12_r11_carry_closed (dch_r dch_l : Bool) (rb : Bool) (cr : Int)
    (hcr : cr = -1 ∨ cr = 0)
    (heven : (chBit true dch_r false - chBit true dch_l false - b2i rb + cr) % 2 = 0) :
    let ncr := (chBit true dch_r false - chBit true dch_l false - b2i rb + cr) / 2
    ncr = -1 ∨ ncr = 0 := by
  cases dch_r <;> cases dch_l <;> cases rb <;> rcases hcr with rfl | rfl <;>
  simp [chBit, b2i] at heven ⊢ <;> omega

theorem m9_s1_e8_taps (e8l : BitVec 32) :
    ((S1_32 e8l).getLsbD 6  = (e8l.getLsbD 12 ^^ e8l.getLsbD 17 ^^ e8l.getLsbD 31)) ∧
    ((S1_32 e8l).getLsbD 20 = (e8l.getLsbD 26 ^^ e8l.getLsbD 31 ^^ e8l.getLsbD 13)) ∧
    ((S1_32 e8l).getLsbD 25 = (e8l.getLsbD 31 ^^ e8l.getLsbD 4  ^^ e8l.getLsbD 18)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using bv32_bit_S1 e8l 6 (by omega)
  · simpa using bv32_bit_S1 e8l 20 (by omega)
  · simpa using bv32_bit_S1 e8l 25 (by omega)

theorem m9_tighten_sound (ma mb mc : Nat) (va vb vc req : Bool)
    (ha : (ma / 2 ^ b2n va) % 2 = 1)
    (hb : (mb / 2 ^ b2n vb) % 2 = 1)
    (hc : (mc / 2 ^ b2n vc) % 2 = 1)
    (hreq : (va ^^ vb ^^ vc) = req) :
    ((va ^^ vb ^^ req) = vc) ∧ ((va ^^ vb ^^ vc) = req) := by
  cases va <;> cases vb <;> cases vc <;> cases req <;> simp_all

theorem dp6_e8_step_sound (e9l e9r e8l e8r e7 de10k : Bool) (dk hk c br10 : Int)
    (hdk : dk = -1 ∨ dk = 0 ∨ dk = 1)
    (hc : c = -1 ∨ c = 0 ∨ c = 1)
    (hbr : br10 = 0 ∨ br10 = 1)
    (hhk : hk = 0 ∨ hk = 1)
    (hs10 : (chBit e9r e8r e7 - chBit e9l e8l e7 - ((b2i de10k + dk - hk + c) % 2) - br10) % 2 = 0) :
    let t := b2i de10k + dk - hk + c
    let rk := t % 2
    let nc := (t - rk) / 2
    let nbr := -((chBit e9r e8r e7 - chBit e9l e8l e7 - rk - br10) / 2)
    (hk = 0 → (nc = -1 ∨ nc = 0 ∨ nc = 1)) ∧ (nbr = 0 ∨ nbr = 1) := by
  cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> cases e7 <;> cases de10k <;>
  rcases hdk with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
  rcases hbr with rfl | rfl <;> rcases hhk with rfl | rfl <;>
  simp [chBit, b2i] at hs10 ⊢ <;> omega

theorem dp6_lo_ctz_zero (e9 e8 e7 rk : Bool)
    (heq : (chBit e9 e8 e7 - chBit e9 e8 e7 - b2i rk - 0) % 2 = 0) :
    rk = false ∧ -((chBit e9 e8 e7 - chBit e9 e8 e7 - b2i rk - 0) / 2) = 0 := by
  cases e9 <;> cases e8 <;> cases e7 <;> cases rk <;> simp [chBit, b2i] at heq ⊢

theorem w12_cw_carry_closed (kc12b ch12l e8l : Bool) (cw : Nat) (hcw : cw < 3) :
    let sw := b2n kc12b + (1 - b2n ch12l) + (1 - b2n e8l) + cw
    let w12b := sw % 2
    let ncw := sw / 2
    ncw < 3 ∧
    ((b2i kc12b - b2i ch12l - b2i e8l + ((cw : Int) - 2)) = 2 * ((ncw : Int) - 2) + b2i (w12b == 1)) := by
  cases kc12b <;> cases ch12l <;> cases e8l <;>
  have : cw = 0 ∨ cw = 1 ∨ cw = 2 := by omega
  all_goals (rcases this with rfl | rfl | rfl <;> decide)

theorem w12_cadd_carry_closed (w12b : Bool) (delta cadd : Int)
    (hd : delta = -1 ∨ delta = 0 ∨ delta = 1)
    (hc : cadd = -1 ∨ cadd = 0 ∨ cadd = 1) :
    let sa := b2i w12b + delta + cadd
    let ncadd := (sa - (sa % 2)) / 2
    ncadd = -1 ∨ ncadd = 0 ∨ ncadd = 1 := by
  cases w12b <;> rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
  simp [b2i] <;> omega

def Contains (avail : Nat → Nat) (E : Nat → Nat) : Prop :=
  ∀ b < 32, (avail b / 2 ^ E b) % 2 = 1

def runAC (step : (Nat → Nat) → Option (Nat → Nat)) : Nat → (Nat → Nat) → Bool
  | 0, _ => true
  | k + 1, av =>
    match step av with
    | none => false
    | some av' => runAC step k av'

/-- Universal AC-invariant preservation theorem (by induction on `iters`):
    if every pass of `step` preserves the true solution `E` in `avail`, `runAC` returns `true` (0 FN). -/
theorem ac_fixed_point_zero_fn (E : Nat → Nat) (step : (Nat → Nat) → Option (Nat → Nat))
    (hstep : ∀ av, Contains av E → ∃ av', step av = some av' ∧ Contains av' E)
    (init : Nat → Nat) (hinit : Contains init E) (n : Nat) :
    runAC step n init = true := by
  induction n generalizing init with
  | zero => rfl
  | succ k ih =>
    rcases hstep init hinit with ⟨av', heq, hav'⟩
    simp only [runAC, heq]
    exact ih av' hav'

theorem u2_split_zero_fn (P : Bool → Prop) (u_true : Bool) (h : P u_true) :
    P false ∨ P true := by
  cases u_true
  · exact Or.inl h
  · exact Or.inr h

/-! ## 4. Concrete 32-bit `R10` Carry-Vector Soundness (Covers `K31-NAF5`, `E202`, `B104`) -/

def addCarriesOk (a b c : BitVec 32) (cin : Nat → Nat) : Prop :=
  cin 0 = 0 ∧
  ∀ k < 32,
    b2n (a.getLsbD k) + b2n (b.getLsbD k) + cin k = b2n (c.getLsbD k) + 2 * cin (k + 1) ∧
    cin (k + 1) < 2

theorem bv32_add_has_carries (a b : BitVec 32) :
    ∃ cin : Nat → Nat, addCarriesOk a b (a + b) cin := by
  refine ⟨fun k => (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k, ?_, ?_⟩
  · show (a.toNat % 1 + b.toNat % 1) / 1 = 0
    rw [Nat.mod_one, Nat.mod_one]
  · intro k hk
    have hp : 0 < 2 ^ k := two_pow_pos k
    have ha : a.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp
    have hb : b.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp
    have ha1 := nat_mod_pow_succ a.toNat k
    have hb1 := nat_mod_pow_succ b.toNat k
    have hcin_le : (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k < 2 :=
      Nat.div_lt_iff_lt_mul hp |>.mpr (by omega)
    have hcout_le : (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1) < 2 := by
      have hp1 : 0 < 2 ^ (k + 1) := two_pow_pos (k + 1)
      have := Nat.mod_lt a.toNat hp1
      have := Nat.mod_lt b.toNat hp1
      exact Nat.div_lt_iff_lt_mul hp1 |>.mpr (by omega)
    have hdiv_step :
        (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1) =
        (a.toNat / 2 ^ k % 2 + b.toNat / 2 ^ k % 2 + (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k) / 2 := by
      rw [ha1, hb1, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have hs : a.toNat % 2 ^ k + 2 ^ k * (a.toNat / 2 ^ k % 2) +
                (b.toNat % 2 ^ k + 2 ^ k * (b.toNat / 2 ^ k % 2)) =
                (a.toNat % 2 ^ k + b.toNat % 2 ^ k) + 2 ^ k * (a.toNat / 2 ^ k % 2 + b.toNat / 2 ^ k % 2) := by
        rw [Nat.left_distrib]; omega
      rw [hs, nat_div_add_mul_left _ _ _ hp]
      congr 1; omega
    have hbit_add := bv32_add_bit a b k hk
    have hax := bv32_getLsbD_eq_decide a k
    have hbx := bv32_getLsbD_eq_decide b k
    have hceq : decide (a.toNat % 2 ^ k + b.toNat % 2 ^ k ≥ 2 ^ k) =
                decide ((a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k = 1) := by
      by_cases hg : a.toNat % 2 ^ k + b.toNat % 2 ^ k ≥ 2 ^ k
      · have h1 : (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k = 1 := by
          have hge1 : 1 ≤ (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k :=
            (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.one_mul]; exact hg)
          omega
        simp [hg, h1]
      · have h0 : (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k = 0 :=
          Nat.div_eq_of_lt (by omega)
        simp [hg, h0]
    refine ⟨?_, hcout_le⟩
    dsimp only
    rw [hbit_add, hax, hbx, hceq, hdiv_step]
    have hpa0 : a.toNat / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have hpb0 : b.toNat / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize a.toNat / 2 ^ k % 2 = pa at hpa0 ⊢
    generalize b.toNat / 2 ^ k % 2 = pb at hpb0 ⊢
    generalize (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k = pc at hcin_le ⊢
    rcases (by omega : pa = 0 ∨ pa = 1) with rfl | rfl <;>
    rcases (by omega : pb = 0 ∨ pb = 1) with rfl | rfl <;>
    rcases (by omega : pc = 0 ∨ pc = 1) with rfl | rfl <;>
    decide

private theorem bv32_r10_rearr (sr sl rhs h : BitVec 32) :
    ((sr - sl) + rhs + h) + sl = rhs + sr + h := by
  calc ((sr - sl) + rhs + h) + sl
      = ((sr - sl) + rhs) + (h + sl) := BitVec.add_assoc _ _ _
    _ = ((sr - sl) + rhs) + (sl + h) := by rw [BitVec.add_comm h sl]
    _ = (((sr - sl) + rhs) + sl) + h := (BitVec.add_assoc _ _ _).symm
    _ = ((sr - sl) + (rhs + sl)) + h := by rw [BitVec.add_assoc (sr - sl) rhs sl]
    _ = ((sr - sl) + (sl + rhs)) + h := by rw [BitVec.add_comm rhs sl]
    _ = (((sr - sl) + sl) + rhs) + h := by rw [← BitVec.add_assoc (sr - sl) sl rhs]
    _ = (sr + rhs) + h := by rw [BitVec.sub_add_cancel]
    _ = (rhs + sr) + h := by rw [BitVec.add_comm sr rhs]

private theorem H32_b2n_getLsbD (k : Nat) (hk : k < 32) :
    b2n (H32.getLsbD k) = if k = 31 then 1 else 0 := by
  have hbit : ∀ i : Fin 32, H32.getLsbD i.val = decide (i.val = 31) := by decide
  rw [hbit ⟨k, hk⟩]
  by_cases h31 : k = 31 <;> simp [h31, b2n]

private theorem b2i_eq_b2n (b : Bool) : b2i b = (b2n b : Int) := by
  cases b <;> rfl

/-- Concrete 32-bit carry-vector theorem for `R10`: every valid `(e9l, e9r, e8l, e7, dE10)`
    induces exact carries `c ∈ {-1, 0, 1}` (for `k < 31`) and `br10 ∈ {0, 1}` at every bit `k < 32`. -/
theorem f2_ac_m9_r10_carries_exist (e9l e9r e8l e7 dE10 : BitVec 32)
    (he10 : dE10 = (S1_32 e9r - S1_32 e9l) + (ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7) + H32) :
    ∃ (c br10 : Nat → Int),
      c 0 = 0 ∧ br10 0 = 0 ∧
      ∀ k < 32,
        let dk : Int := b2i ((S1_32 e9l).getLsbD k) - b2i ((S1_32 e9r).getLsbD k)
        let hk : Int := if k = 31 then 1 else 0
        let t : Int := b2i (dE10.getLsbD k) + dk - hk + c k
        let rk : Int := t % 2
        let nc : Int := (t - rk) / 2
        c (k + 1) = nc ∧
        (k < 31 → (nc = -1 ∨ nc = 0 ∨ nc = 1)) ∧
        (br10 k = 0 ∨ br10 k = 1) ∧
        (br10 (k + 1) = 0 ∨ br10 (k + 1) = 1) ∧
        chBit (e9r.getLsbD k) ((e8l ^^^ H32).getLsbD k) (e7.getLsbD k) -
          chBit (e9l.getLsbD k) (e8l.getLsbD k) (e7.getLsbD k) - rk - br10 k = -2 * br10 (k + 1) := by
  let chR := ch32 e9r (e8l ^^^ H32) e7
  let chL := ch32 e9l e8l e7
  let rhs10 := chR - chL
  have h1 : dE10 + S1_32 e9l = rhs10 + S1_32 e9r + H32 := by
    rw [he10]
    exact bv32_r10_rearr (S1_32 e9r) (S1_32 e9l) rhs10 H32
  have hch_eq : chL + rhs10 = chR := by
    show chL + (chR - chL) = chR
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rcases bv32_add_has_carries chL rhs10 with ⟨br, hbr0, hbr_step⟩
  rcases bv32_add_has_carries dE10 (S1_32 e9l) with ⟨cA, hcA0, hcA_step⟩
  rcases bv32_add_has_carries rhs10 (S1_32 e9r) with ⟨cB, hcB0, hcB_step⟩
  rcases bv32_add_has_carries (rhs10 + S1_32 e9r) H32 with ⟨cC, hcC0, hcC_step⟩
  have hcC_zero : ∀ j ≤ 31, cC j = 0 := by
    intro j hj
    induction j with
    | zero => exact hcC0
    | succ m ih =>
      have hcm := ih (Nat.le_of_succ_le hj)
      have hm32 : m < 32 := Nat.lt_of_succ_le (Nat.le_trans hj (by decide))
      have hstep := (hcC_step m hm32).1
      have hHm : b2n (H32.getLsbD m) = 0 := by
        rw [H32_b2n_getLsbD m hm32, ite_eq_right (by omega)]
      have hbm : b2n ((rhs10 + S1_32 e9r).getLsbD m) ≤ 1 := by
        cases (rhs10 + S1_32 e9r).getLsbD m <;> decide
      omega
  let cFn : Nat → Int := fun k => (cA k : Int) - (cB k : Int) - (cC k : Int)
  let brFn : Nat → Int := fun k => (br k : Int)
  refine ⟨cFn, brFn, ?_, ?_, ?_⟩
  · simp [cFn, hcA0, hcB0, hcC0]
  · simp [brFn, hbr0]
  · intro k hk
    have hA := hbr_step k hk
    have hCA := hcA_step k hk
    have hCB := hcB_step k hk
    have hCC := hcC_step k hk
    have hsum_eq : (dE10 + S1_32 e9l).getLsbD k = (rhs10 + S1_32 e9r + H32).getLsbD k := by rw [h1]
    rw [hsum_eq] at hCA
    have hH_n : b2n (H32.getLsbD k) = if k = 31 then 1 else 0 := H32_b2n_getLsbD k hk
    have h1i : (b2n (dE10.getLsbD k) : Int) + b2n ((S1_32 e9l).getLsbD k) + cA k =
               b2n ((rhs10 + S1_32 e9r + H32).getLsbD k) + 2 * cA (k + 1) := by exact_mod_cast hCA.1
    have h2i : (b2n (rhs10.getLsbD k) : Int) + b2n ((S1_32 e9r).getLsbD k) + cB k =
               b2n ((rhs10 + S1_32 e9r).getLsbD k) + 2 * cB (k + 1) := by exact_mod_cast hCB.1
    have h3i : (b2n ((rhs10 + S1_32 e9r).getLsbD k) : Int) + (if k = 31 then 1 else 0) + cC k =
               b2n ((rhs10 + S1_32 e9r + H32).getLsbD k) + 2 * cC (k + 1) := by
      have hcast : (b2n (H32.getLsbD k) : Int) = if k = 31 then 1 else 0 := by
        rw [hH_n]; by_cases h31 : k = 31 <;> simp [h31]
      rw [← hcast]; exact_mod_cast hCC.1
    have heq_int :
        b2i (dE10.getLsbD k) + (b2i ((S1_32 e9l).getLsbD k) - b2i ((S1_32 e9r).getLsbD k)) -
        (if k = 31 then 1 else 0) + cFn k =
        (b2n (rhs10.getLsbD k) : Int) + 2 * cFn (k + 1) := by
      rw [b2i_eq_b2n, b2i_eq_b2n, b2i_eq_b2n]
      dsimp only [cFn]
      omega
    have hrk_eq :
        ((b2i (dE10.getLsbD k) + (b2i ((S1_32 e9l).getLsbD k) - b2i ((S1_32 e9r).getLsbD k)) -
          (if k = 31 then 1 else 0) + cFn k) % 2) = (b2n (rhs10.getLsbD k) : Int) := by
      rw [heq_int]; cases rhs10.getLsbD k <;> simp [b2n] <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hrk_eq, heq_int]; omega
    · intro hk31
      have hC0 : cC (k + 1) = 0 := hcC_zero (k + 1) (by omega)
      have hcA_lt : cA (k + 1) < 2 := hCA.2
      have hcB_lt : cB (k + 1) < 2 := hCB.2
      rw [hrk_eq, heq_int]
      dsimp only [cFn]
      rw [hC0]
      omega
    · have : br k < 2 := by
        by_cases hk0 : k = 0
        · rw [hk0, hbr0]; decide
        · have := (hbr_step (k - 1) (by omega)).2; rwa [Nat.sub_add_cancel (by omega)] at this
      dsimp only [brFn]; omega
    · have := hA.2; dsimp only [brFn]; omega
    · rw [hch_eq] at hA
      have hAi : (b2n (chL.getLsbD k) : Int) + b2n (rhs10.getLsbD k) + br k =
                 b2n (chR.getLsbD k) + 2 * br (k + 1) := by exact_mod_cast hA.1
      have hL_eq : chBit (e9l.getLsbD k) (e8l.getLsbD k) (e7.getLsbD k) = (b2n (chL.getLsbD k) : Int) := by
        unfold chBit
        rw [show chL = ch32 e9l e8l e7 from rfl, bv32_bit_ch e9l e8l e7 k hk, b2i_eq_b2n]
      have hR_eq : chBit (e9r.getLsbD k) ((e8l ^^^ H32).getLsbD k) (e7.getLsbD k) = (b2n (chR.getLsbD k) : Int) := by
        unfold chBit
        rw [show chR = ch32 e9r (e8l ^^^ H32) e7 from rfl, bv32_bit_ch e9r (e8l ^^^ H32) e7 k hk, b2i_eq_b2n]
      rw [hL_eq, hR_eq, hrk_eq]; dsimp only [brFn]; omega

/-! ## 5. Part 3 — Stage-5 `Σ₁` / `Σ₀` Locality Barrier & Exact Minimal/Quotient Automata -/

def s1Frontier (start t : Nat) : Nat :=
  (List.range 32).countP (fun j =>
    let eqs := (List.range 32).filter (fun idx =>
      let k := (start + idx) % 32
      (k + 6) % 32 == j || (k + 11) % 32 == j || (k + 25) % 32 == j)
    let lo := eqs.any (fun idx => decide (idx < t))
    let hi := eqs.any (fun idx => decide (t ≤ idx))
    lo && hi)

def s0Frontier (start t : Nat) : Nat :=
  (List.range 32).countP (fun j =>
    let eqs := (List.range 32).filter (fun idx =>
      let k := (start + idx) % 32
      (k + 2) % 32 == j || (k + 13) % 32 == j || (k + 22) % 32 == j)
    let lo := eqs.any (fun idx => decide (idx < t))
    let hi := eqs.any (fun idx => decide (t ≤ idx))
    lo && hi)

private theorem countP_range_eq_of_all {n : Nat} {p : Nat → Bool}
    (h : ∀ j < n, p j = true) : (List.range n).countP p = n := by
  have h1 : ∀ l : List Nat, (∀ x ∈ l, p x = true) → l.countP p = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a as ih =>
      rw [List.countP_cons, hl a (List.mem_cons_self ..), ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
      simp
  rw [h1 _ (fun x hx => h x (List.mem_range.mp hx)), List.length_range]

private theorem triple_frontier16_32 (r1 r2 r3 : Nat)
    (hgap : ∀ j < 32, ∀ start < 32,
      let i1 := (j + (32 - r1) + (32 - start)) % 32
      let i2 := (j + (32 - r2) + (32 - start)) % 32
      let i3 := (j + (32 - r3) + (32 - start)) % 32
      (i1 < 16 ∨ i2 < 16 ∨ i3 < 16) ∧ (16 ≤ i1 ∨ 16 ≤ i2 ∨ 16 ≤ i3))
    (hr1 : r1 < 32) (hr2 : r2 < 32) (hr3 : r3 < 32)
    (start : Nat) (hstart : start < 32) :
    (List.range 32).countP (fun j =>
      let eqs := (List.range 32).filter (fun idx =>
        let k := (start + idx) % 32
        (k + r1) % 32 == j || (k + r2) % 32 == j || (k + r3) % 32 == j)
      eqs.any (fun idx => decide (idx < 16)) && eqs.any (fun idx => decide (16 ≤ idx))) = 32 := by
  apply countP_range_eq_of_all
  intro j hj
  let hit (idx : Nat) : Bool :=
    let k := (start + idx) % 32
    (k + r1) % 32 == j || (k + r2) % 32 == j || (k + r3) % 32 == j
  let i1 := (j + (32 - r1) + (32 - start)) % 32
  let i2 := (j + (32 - r2) + (32 - start)) % 32
  let i3 := (j + (32 - r3) + (32 - start)) % 32
  have hh1 : hit i1 = true := by
    simp only [hit, i1, Bool.or_eq_true, beq_iff_eq]; left; left; omega
  have hh2 : hit i2 = true := by
    simp only [hit, i2, Bool.or_eq_true, beq_iff_eq]; left; right; omega
  have hh3 : hit i3 = true := by
    simp only [hit, i3, Bool.or_eq_true, beq_iff_eq]; right; omega
  have ⟨hlo, hhi⟩ := hgap j hj start hstart
  have hmem : ∀ i < 32, hit i = true → i ∈ (List.range 32).filter hit :=
    fun i hi hh => List.mem_filter.mpr ⟨List.mem_range.mpr hi, hh⟩
  have hloB : ((List.range 32).filter hit).any (fun idx => decide (idx < 16)) = true := by
    apply List.any_eq_true.mpr
    rcases hlo with h | h | h
    · exact ⟨i1, hmem i1 (by omega) hh1, decide_eq_true h⟩
    · exact ⟨i2, hmem i2 (by omega) hh2, decide_eq_true h⟩
    · exact ⟨i3, hmem i3 (by omega) hh3, decide_eq_true h⟩
  have hhiB : ((List.range 32).filter hit).any (fun idx => decide (16 ≤ idx)) = true := by
    apply List.any_eq_true.mpr
    rcases hhi with h | h | h
    · exact ⟨i1, hmem i1 (by omega) hh1, decide_eq_true h⟩
    · exact ⟨i2, hmem i2 (by omega) hh2, decide_eq_true h⟩
    · exact ⟨i3, hmem i3 (by omega) hh3, decide_eq_true h⟩
  change (((List.range 32).filter hit).any (fun idx => decide (idx < 16)) &&
          ((List.range 32).filter hit).any (fun idx => decide (16 ≤ idx))) = true
  rw [hloB, hhiB]; rfl

theorem s1_linear_sweep_frontier_32 :
    (List.range 32).all (fun start => s1Frontier start 16 == 32) = true := by
  apply List.all_eq_true.mpr
  intro start hstart
  have hs : start < 32 := List.mem_range.mp hstart
  exact beq_iff_eq.mpr (triple_frontier16_32 6 11 25
    (fun j hj s hs => by omega) (by decide) (by decide) (by decide) start hs)

theorem s1_half_circle_cut_32 : s1Frontier 0 16 = 32 :=
  triple_frontier16_32 6 11 25
    (fun j hj s hs => by omega) (by decide) (by decide) (by decide) 0 (by decide)

theorem s0_linear_sweep_frontier_32 :
    (List.range 32).all (fun start => s0Frontier start 16 == 32) = true := by
  apply List.all_eq_true.mpr
  intro start hstart
  have hs : start < 32 := List.mem_range.mp hstart
  exact beq_iff_eq.mpr (triple_frontier16_32 2 13 22
    (fun j hj s hs => by omega) (by decide) (by decide) (by decide) start hs)

/-- Exact transition function of 4-state `r12` automaton: `st = ce9*2 + (cr12+1)`. -/
def r12Step (st : Nat) (de9b e11l e11r e10l e10r r12b : Bool) : List Nat :=
  let ce9 := st / 2
  let cr12 : Int := (st % 2 : Nat) - 1
  [false, true].filterMap (fun e9l =>
    let se := b2n e9l + b2n de9b + ce9
    let e9r := se % 2 == 1
    let nce := se / 2
    let s12 := chBit e11r e10r e9r - chBit e11l e10l e9l - b2i r12b + cr12
    if s12 % 2 != 0 then none
    else
      let ncr12 := s12 / 2
      if ncr12 == -1 || ncr12 == 0 then
        some (nce * 2 + (ncr12 + 1).toNat)
      else none)

theorem r12_nfa_4_minimal :
    ∀ s1 ∈ List.range 4, ∀ s2 ∈ List.range 4, s1 ≠ s2 →
      ∃ (de9b e11l e11r e10l e10r r12b : Bool),
        (r12Step s1 de9b e11l e11r e10l e10r r12b).isEmpty ≠
        (r12Step s2 de9b e11l e11r e10l e10r r12b).isEmpty := by
  intro s1 h1 s2 h2 hne
  have hs1 : s1 = 0 ∨ s1 = 1 ∨ s1 = 2 ∨ s1 = 3 := by simp only [List.mem_range] at h1; omega
  have hs2 : s2 = 0 ∨ s2 = 1 ∨ s2 = 2 ∨ s2 = 3 := by simp only [List.mem_range] at h2; omega
  rcases hs1 with rfl | rfl | rfl | rfl <;>
  rcases hs2 with rfl | rfl | rfl | rfl
  all_goals first | contradiction |
    exact ⟨false, false, false, false, false, true, by decide⟩ |
    exact ⟨false, true, true, false, false, false, by decide⟩ |
    exact ⟨true, false, true, false, true, false, by decide⟩ |
    exact ⟨true, false, true, false, true, true, by decide⟩ |
    exact ⟨true, true, false, false, false, false, by decide⟩ |
    exact ⟨true, true, false, false, false, true, by decide⟩

/-- Exact transition function of 6-state `dp6_b10` automaton (`st = (c+1)*2 + br10`),
    with optional `lo0` (`k < min(ctz(dE9), 31) => rk = 0`). -/
def dp6StepFull (st : Nat) (de10k : Bool) (dk : Int) (canX0 canX1 lo0 : Bool) : List Nat :=
  let c : Int := (st / 2 : Nat) - 1
  let br10 : Int := (st % 2 : Nat)
  let t := b2i de10k + dk + c
  let rk := t % 2
  let nc := (t - rk) / 2
  if nc < -1 || nc > 1 then []
  else if lo0 && rk != 0 then []
  else
    let base := (nc + 1).toNat * 2
    (if canX0 && br10 == rk then [base + br10.toNat] else []) ++
    (if canX1 then (if br10 == rk then [base + br10.toNat] else [base, base + 1]) else [])

def projV (st : Nat) : Int := ((st / 2 : Nat) : Int) - 1 + ((st % 2 : Nat) : Int)

/-- **NEW EXACT QUOTIENT (`6 → 4` states):**
    For ALL `k ≥ c9` (`lo0 = false`), uncoupled `dp6_b10` is **EXACTLY bisimilar** to the 4-state
    automaton `v = c + br10 ∈ {-1, 0, 1, 2}`:
      `u = dE10[k] + dk + v`, even ⇒ `u/2` (if `canX0 ∨ canX1`), odd ⇒ `{(u-1)/2, (u+1)/2}` (if `canX1`)! -/
def dp4Step (v : Int) (de10k : Bool) (dk : Int) (canX0 canX1 : Bool) : List Int :=
  let u := b2i de10k + dk + v
  let raw :=
    if u % 2 == 0 then (if canX0 || canX1 then [u / 2] else [])
    else (if canX1 then [(u - 1) / 2, (u + 1) / 2] else [])
  raw.filter (fun w => -1 ≤ w && w ≤ 2)

def eqIntSet (a b : List Int) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

theorem dp6_quotient_4_states_exact :
    (List.range 6).all (fun st =>
      [false, true].all (fun de10k =>
        [(-1 : Int), 0, 1].all (fun dk =>
          [false, true].all (fun x0 =>
            [false, true].all (fun x1 =>
              eqIntSet
                ((dp6StepFull st de10k dk x0 x1 false).map projV)
                (dp4Step (projV st) de10k dk x0 x1)))))) = true := by
  decide

/-- When `k = 31` (`hk = 1`), `v = c + br10` still preserves acceptance identically for `(1, 2)` and `(3, 4)`! -/
theorem dp6_quotient_4_states_b31 :
    [(1, 2), (3, 4)].all (fun p =>
      [false, true].all (fun de10k =>
        [(-1 : Int), 0, 1].all (fun dk =>
          (List.range 4).all (fun e9 =>
            let acc (st : Nat) : Bool :=
              let c : Int := (st / 2 : Nat) - 1
              let br : Int := (st % 2 : Nat)
              let rk : Int := (b2i de10k + dk - 1 + c) % 2
              (e9 == 0 && br == rk) || (e9 == 3 && br != rk) || (e9 == 1 || e9 == 2)
            acc p.1 == acc p.2)))) = true := by
  decide

def dp6Accepts (st : Nat) (w : List (Bool × Int × Bool × Bool × Bool)) : Bool :=
  let rec go (cur : List Nat) : List (Bool × Int × Bool × Bool × Bool) → Bool
    | [] => !cur.isEmpty
    | (d, dk, x0, x1, lo0) :: rest =>
      go (cur.flatMap (fun s => dp6StepFull s d dk x0 x1 lo0)) rest
  go [st] w

/-- When `lo0 = true` (`k < c9`) is allowed, all `6` states of `dp6_b10` are pairwise Myhill-Nerode
    inequivalent (separated by 1- or 2-step words)! -/
theorem dp6_nfa_6_minimal_with_lo0 :
    ∀ s1 ∈ List.range 6, ∀ s2 ∈ List.range 6, s1 ≠ s2 →
      ∃ w : List (Bool × Int × Bool × Bool × Bool),
        dp6Accepts s1 w ≠ dp6Accepts s2 w := by
  intro s1 h1 s2 h2 hne
  have hs1 : s1 = 0 ∨ s1 = 1 ∨ s1 = 2 ∨ s1 = 3 ∨ s1 = 4 ∨ s1 = 5 := by simp only [List.mem_range] at h1; omega
  have hs2 : s2 = 0 ∨ s2 = 1 ∨ s2 = 2 ∨ s2 = 3 ∨ s2 = 4 ∨ s2 = 5 := by simp only [List.mem_range] at h2; omega
  rcases hs1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hs2 with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | contradiction |
    exact ⟨[(false, -1, true, false, false)], by decide⟩ |
    exact ⟨[(false, 0, true, false, false)], by decide⟩ |
    exact ⟨[(false, -1, true, false, true)], by decide⟩ |
    exact ⟨[(false, 0, true, false, true)], by decide⟩ |
    exact ⟨[(true, 0, true, false, true)], by decide⟩ |
    exact ⟨[(false, -1, false, true, false), (false, -1, false, true, true)], by decide⟩

end Sha256AntiFreezeAndS5F2AcM9

#print axioms Sha256AntiFreezeAndS5F2AcM9.w12_cout17_count_s12_eq_s14
#print axioms Sha256AntiFreezeAndS5F2AcM9.w12_cout17_count_s12_neg_s14
#print axioms Sha256AntiFreezeAndS5F2AcM9.w12_carry_out_17_exact_laws
#print axioms Sha256AntiFreezeAndS5F2AcM9.s1_cf16_low4_exact
#print axioms Sha256AntiFreezeAndS5F2AcM9.dW27_mod8_mod16_exact_laws
#print axioms Sha256AntiFreezeAndS5F2AcM9.bits9_latin_square_bijection
#print axioms Sha256AntiFreezeAndS5F2AcM9.xor_s0_w12_invariant_under_lo12
#print axioms Sha256AntiFreezeAndS5F2AcM9.r12_r11_carry_closed
#print axioms Sha256AntiFreezeAndS5F2AcM9.m9_s1_e8_taps
#print axioms Sha256AntiFreezeAndS5F2AcM9.m9_tighten_sound
#print axioms Sha256AntiFreezeAndS5F2AcM9.dp6_e8_step_sound
#print axioms Sha256AntiFreezeAndS5F2AcM9.dp6_lo_ctz_zero
#print axioms Sha256AntiFreezeAndS5F2AcM9.w12_cw_carry_closed
#print axioms Sha256AntiFreezeAndS5F2AcM9.w12_cadd_carry_closed
#print axioms Sha256AntiFreezeAndS5F2AcM9.ac_fixed_point_zero_fn
#print axioms Sha256AntiFreezeAndS5F2AcM9.u2_split_zero_fn
#print axioms Sha256AntiFreezeAndS5F2AcM9.bv32_add_has_carries
#print axioms Sha256AntiFreezeAndS5F2AcM9.f2_ac_m9_r10_carries_exist
#print axioms Sha256AntiFreezeAndS5F2AcM9.s1_linear_sweep_frontier_32
#print axioms Sha256AntiFreezeAndS5F2AcM9.s1_half_circle_cut_32
#print axioms Sha256AntiFreezeAndS5F2AcM9.s0_linear_sweep_frontier_32
#print axioms Sha256AntiFreezeAndS5F2AcM9.r12_nfa_4_minimal
#print axioms Sha256AntiFreezeAndS5F2AcM9.dp6_quotient_4_states_exact
#print axioms Sha256AntiFreezeAndS5F2AcM9.dp6_quotient_4_states_b31
#print axioms Sha256AntiFreezeAndS5F2AcM9.dp6_nfa_6_minimal_with_lo0
