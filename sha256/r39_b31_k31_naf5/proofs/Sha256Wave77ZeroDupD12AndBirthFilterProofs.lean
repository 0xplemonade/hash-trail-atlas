/-
  Sha256Wave77ZeroDupD12AndBirthFilterProofs.lean
  =========================================
  Pure-kernel Lean 4 (0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 ofReduceBool)
  formal proofs for the Wave-77 fused R=39 K31-NAF5 birth + Inverse-MITM engine:

    Part 1a: Exact 2-state carry-mask automaton for `xW12 = wL ^^^ (wL + dW12)`
      - Exact carry-mask iff (`carry_mask_32_iff`), powerset step iff (`carryPowStep_iff`),
        determinized zero-dup enumerator `enumCarryMasks` (`enumCarryMasks_nodup`,
        `enumCarryMasks_32_exact`), exact 8-way `dW12 = -ds1(W17)` formula
        (`dW12_eq_3term_sum`), and `2^29` preimage collision (`freeBits29_xw12_all_collide`).
    Part 1b: Exact 32-state `f12 ∩ maj11` carry-closed zero-dup `d12` automaton
      - Exact `Fin 32 ↔ (cf12, cmaj, ce9, ce10, cw12)` bijection (`st32_unpack_pack`,
        `st32_pack_unpack`), carry-range closure (`f12Maj11_carry_closed`),
        determinized zero-dup enumerator (`enumF12Maj11D12_nodup`), and full `BitVec 32`
        soundness (`f12Maj11_sound_zero_fn`, 0 FN!).
      - Transparency note: Lamb (`@lamb356`)'s Wave-76 benchmark reporting
        `34,716` `d12 != 0` items and `1,224x` random-sampling duplicate inflation is
        not stored in this workspace; this file proves the general exact carry-closed
        32-state `f12 ∩ maj11` and 2-state `xW12` zero-dup FSM theorems for ALL `BitVec 32`.

    Part 2: Exact algebraic analysis of `d13 != 0` collapse in `K31-NAF5`
      - Exact 32-column GF(2) inverse proof of `s0_32_inv_left`, `s0_32_injective`,
        and `s0_32_eq_zero_iff` over ALL `2^32` words!
      - `k31_dW20_eq_dW13` and `k31_dW13_ne_zero_unsat_under_dW20_zero` (exact UNSAT!).
      - `k31_dW28_eq_ds0_w13_plus_gap` and `k31_dW28_zero_kills_dW13_when_dW12_balanced`.
      - `ds1_flip_bit31_mod_4096` and `k31_dW28_zero_forces_ds0_w13_mod_4096`.
      - `k31_r13_d13_coupling`: exact shift `dCh13 = RHS_r13 - d13` coupling into `R10..R13`.
      - Transparency note: Lamb's empirical `0 / 129.3M` FSM count on relaxed `d13 != 0`
        `d10` triples comes from his Wave-76 benchmark; we prove the exact algebraic
        UNSAT & necessary conditions above rather than claiming to have reproduced his count.

    Part 3: End-to-end 0-FN composition (`F3_r13 ∧ F2_plus ∧ F1 ∧ MITM4`)
      - `f1_parity_lock_b25_sound` (`ctz(dE9) = 6 → dE10[0] = !(xE9[11] ⊕ xE9[25])`)
      - `dp6_b10_sound_zero_fn` (exact 6-state `(c, br10)` `dS1(E9) + B10` DP, `k=31` exact)
      - `f2_plus_sound_zero_fn` (8-state `(ce9, cr12, cr11)` + `dp6_b10`)
      - `f3_r13_sound_zero_fn` (16-state `(ce10, cr13, ce9, cr12)` + `dp6_b10`)
      - `mitm4_sound_and_complete_zero_t` (exact 4-state `(bw, c10)` `T = 0` iff!)
      - `wave77_end_to_end_zero_fn_composition` (all 4 stages composed, 0 FN!)

  Explicit Attribution:
    - Lamb (`@lamb356`): Waves 61B–77 `JointE8DP`, Inverse-MITM `(bw, ce)` / `(bw, c10)`,
      `ctz(xE12)` freeze, `CH18V14b/V15` `E202`, `d12`/`d13` discoveries.
    - Dariia Porechna (`@dariolina`, valid Yukon submission
      `ef0e26f8-c821-488c-9326-8eaf0b223028`): SHA-256 Double-Claw / `< 2^80` track.
    - CyberAxe (`@Jbenisek`): `start_step=13` 6-stage zero-rotation closer.
-/

namespace Wave77ZeroDupD12AndBirthFilterProofs

/-! ## Core SHA-256 `BitVec 32` Primitives -/

def H32 : BitVec 32 := 0x80000000#32
def XW12_CF : BitVec 32 := 0x00205000#32
def S1_FLIP_MASK : BitVec 32 := (1#32 <<< 12) ||| (1#32 <<< 14) ||| (1#32 <<< 21)

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := (x >>> n) ||| (x <<< (32 - n))
def S1_32 (x : BitVec 32) : BitVec 32 := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
def s0_32 (x : BitVec 32) : BitVec 32 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
def s1_32 (x : BitVec 32) : BitVec 32 := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)
def ch32  (e f g : BitVec 32) : BitVec 32 := (e &&& f) ^^^ ((~~~e) &&& g)
def maj32 (a b c : BitVec 32) : BitVec 32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def msgSchedStep (w_m2 w_m7 w_m15 w_m16 : BitVec 32) : BitVec 32 :=
  s1_32 w_m2 + w_m7 + s0_32 w_m15 + w_m16

def decNegCarry (b : Bool) : Int := if b then 0 else -1

/-! ## Pure-Kernel Arithmetic & Bit Helpers (0 imports) -/

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)

private theorem bv32_add_neg (a : BitVec 32) : a + (-a) = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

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

private theorem bv32_neg_add_distrib (a b : BitVec 32) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0#32 := by
    rw [BitVec.add_assoc, ← BitVec.add_assoc b (-a) (-b),
        BitVec.add_comm b (-a), BitVec.add_assoc (-a) b (-b),
        bv32_add_neg, BitVec.add_zero, bv32_add_neg]
  have h1 := (bv32_add_sub_cancel_iff (a + b) ((-a) + (-b)) 0#32).mp h
  rw [BitVec.sub_eq_add_neg, BitVec.zero_add] at h1
  exact h1.symm

private theorem bv32_sub_eq_zero_iff (a b : BitVec 32) : a - b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    rw [BitVec.sub_add_cancel, BitVec.zero_add] at this
    exact this
  · intro h; rw [h, BitVec.sub_self]

private theorem nat_testBit_toNat (n b : Nat) :
    (n.testBit b).toNat = (n / 2 ^ b) % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : (n / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : (n / 2 ^ b) % 2 = 1 <;> simp [h] <;> omega

private theorem bv32_getLsbD_toNat (x : BitVec 32) (b : Nat) (hb : b < 32) :
    (x.getLsbD b).toNat = (x.toNat / 2 ^ b) % 2 := by
  rw [BitVec.getLsbD_eq_getElem hb, BitVec.getElem_eq_testBit_toNat, nat_testBit_toNat]

private theorem nat_mod_pow_succ_split (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
  rw [Nat.mod_pow_succ, Nat.mul_comm]

private theorem nat_xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h0 : (a ^^^ b).testBit 0 = Bool.xor (a.testBit 0) (b.testBit 0) := Nat.testBit_xor a b 0
  have ha := nat_testBit_toNat a 0
  have hb := nat_testBit_toNat b 0
  have hx := nat_testBit_toNat (a ^^^ b) 0
  simp only [Nat.pow_zero, Nat.div_one] at ha hb hx
  rw [h0] at hx
  have ham : a % 2 < 2 := Nat.mod_lt _ (by decide)
  have hbm : b % 2 < 2 := Nat.mod_lt _ (by decide)
  have hxm : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases ha_b : a.testBit 0 <;> cases hb_b : b.testBit 0 <;>
    rw [ha_b] at ha <;> rw [hb_b] at hb <;> rw [ha_b, hb_b] at hx <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.xor_false, Bool.xor_true] at ha hb hx <;>
    rw [← ha, ← hb, ← hx] <;> decide

private theorem nat_xor_div_two (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hdiv : ∀ n : Nat, (n / 2).testBit i = n.testBit (i + 1) := by
    intro n
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  rw [hdiv (a ^^^ b), Nat.testBit_xor, Nat.testBit_xor, hdiv a, hdiv b]

private theorem nat_xor_mod_pow (a b : Nat) : ∀ k : Nat, (a ^^^ b) % 2 ^ k = (a % 2 ^ k) ^^^ (b % 2 ^ k) := by
  intro k
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · simp [Nat.testBit_mod_two_pow, Nat.testBit_xor, hi]
  · simp [Nat.testBit_mod_two_pow, Nat.testBit_xor, hi]

private theorem bv32_getLsbD_out (x : BitVec 32) (i : Nat) (hi : 32 ≤ i) :
    x.getLsbD i = false := BitVec.getLsbD_of_ge x i hi

private theorem bv32_xor_eq_add_of_and_zero (a b : BitVec 32) (h : a &&& b = 0#32) :
    a ^^^ b = a + b := by
  have hcarry : ∀ k, k ≤ 32 → a.toNat % 2 ^ k + b.toNat % 2 ^ k = (a ^^^ b).toNat % 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp [Nat.pow_zero, Nat.mod_one]
    | succ k ih =>
      have hk_lt : k < 32 := by omega
      have hih := ih (Nat.le_of_lt hk_lt)
      rw [nat_mod_pow_succ_split a.toNat k, nat_mod_pow_succ_split b.toNat k,
          nat_mod_pow_succ_split (a ^^^ b).toNat k]
      have ha := bv32_getLsbD_toNat a k hk_lt
      have hb := bv32_getLsbD_toNat b k hk_lt
      have hx := bv32_getLsbD_toNat (a ^^^ b) k hk_lt
      rw [BitVec.getLsbD_xor] at hx
      have hand : (a.getLsbD k && b.getLsbD k) = false := by
        have := congrArg (fun v => v.getLsbD k) h
        simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero] using this
      rw [← ha, ← hb, ← hx]
      have hsum : (a.getLsbD k).toNat + (b.getLsbD k).toNat =
          (Bool.xor (a.getLsbD k) (b.getLsbD k)).toNat := by
        cases h1 : a.getLsbD k <;> cases h2 : b.getLsbD k <;>
          rw [h1, h2] at hand <;> simp at hand <;> rfl
      calc a.toNat % 2 ^ k + 2 ^ k * (a.getLsbD k).toNat +
            (b.toNat % 2 ^ k + 2 ^ k * (b.getLsbD k).toNat)
          = (a.toNat % 2 ^ k + b.toNat % 2 ^ k) +
            2 ^ k * ((a.getLsbD k).toNat + (b.getLsbD k).toNat) := by
              rw [Nat.mul_add]; omega
        _ = (a ^^^ b).toNat % 2 ^ k +
            2 ^ k * (Bool.xor (a.getLsbD k) (b.getLsbD k)).toNat := by rw [hih, hsum]
  have h32 := hcarry 32 (Nat.le_refl 32)
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt (a ^^^ b).isLt] at h32
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h32, Nat.mod_eq_of_lt (a ^^^ b).isLt]

private theorem ch32_eq_add (e f g : BitVec 32) :
    ch32 e f g = (e &&& f) + ((~~~e) &&& g) := by
  unfold ch32
  apply bv32_xor_eq_add_of_and_zero
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases e.getLsbD i <;> simp

private theorem rotr32_getLsbD (x : BitVec 32) (n i : Nat) (hn : n < 32) (hi : i < 32) :
    (rotr32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  unfold rotr32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i + n < 32
  · have hmod : (i + n) % 32 = i + n := Nat.mod_eq_of_lt hlt
    have hlt_dec : decide (i < 32 - n) = true := by simp [show i < 32 - n by omega]
    simp [hmod, hlt_dec, hi, Nat.add_comm n i]
  · have hmod : (i + n) % 32 = i - (32 - n) := by
      have h1 : i + n = (i - (32 - n)) + 32 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hout : x.getLsbD (n + i) = false := bv32_getLsbD_out x (n + i) (by omega)
    have hge_dec : decide (i < 32 - n) = false := by simp [show ¬(i < 32 - n) by omega]
    simp [hmod, hout, hge_dec, hi]

private theorem s0_32_xor (x y : BitVec 32) : s0_32 (x ^^^ y) = s0_32 x ^^^ s0_32 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold s0_32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  rw [rotr32_getLsbD _ 7 i (by decide) hi, rotr32_getLsbD _ 18 i (by decide) hi,
      rotr32_getLsbD _ 7 i (by decide) hi, rotr32_getLsbD _ 18 i (by decide) hi,
      rotr32_getLsbD _ 7 i (by decide) hi, rotr32_getLsbD _ 18 i (by decide) hi]
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD ((i + 7) % 32) <;> cases y.getLsbD ((i + 7) % 32) <;>
    cases x.getLsbD ((i + 18) % 32) <;> cases y.getLsbD ((i + 18) % 32) <;>
    cases x.getLsbD (3 + i) <;> cases y.getLsbD (3 + i) <;> rfl

private theorem s1_32_xor (x y : BitVec 32) : s1_32 (x ^^^ y) = s1_32 x ^^^ s1_32 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold s1_32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  rw [rotr32_getLsbD _ 17 i (by decide) hi, rotr32_getLsbD _ 19 i (by decide) hi,
      rotr32_getLsbD _ 17 i (by decide) hi, rotr32_getLsbD _ 19 i (by decide) hi,
      rotr32_getLsbD _ 17 i (by decide) hi, rotr32_getLsbD _ 19 i (by decide) hi]
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD ((i + 17) % 32) <;> cases y.getLsbD ((i + 17) % 32) <;>
    cases x.getLsbD ((i + 19) % 32) <;> cases y.getLsbD ((i + 19) % 32) <;>
    cases x.getLsbD (10 + i) <;> cases y.getLsbD (10 + i) <;> rfl

private theorem s1_flip_bit31 (w : BitVec 32) :
    s1_32 (w ^^^ H32) = s1_32 w ^^^ S1_FLIP_MASK := by
  rw [s1_32_xor]
  have hs : s1_32 H32 = S1_FLIP_MASK := by decide
  rw [hs]

private theorem le1_cases (q : Nat) (hq : q ≤ 1) : q = 0 ∨ q = 1 := by omega

private theorem nat_le1_beq1 (q : Nat) (hq : q ≤ 1) : (q == 1).toNat = q := by
  rcases le1_cases q hq with rfl | rfl <;> rfl

private theorem nat_le1_decNeg (q : Nat) (hq : q ≤ 1) : decNegCarry (q == 0) = -(q : Int) := by
  rcases le1_cases q hq with rfl | rfl <;> rfl

private theorem bool_div2_beq1 (r : Bool) (q : Nat) (hq : q ≤ 1) :
    ((r.toNat + 2 * q) / 2 == 1) = (q == 1) := by
  cases r <;> rcases le1_cases q hq with rfl | rfl <;> rfl

private theorem ite_int_cast (c : Bool) (x y : Nat) :
    (if c then (x : Int) else (y : Int)) = ((if c then x else y : Nat) : Int) := by
  cases c <;> rfl

private theorem bv32_add_carry_step (a b c : BitVec 32) (h : a + b = c) (k : Nat) (hk : k < 32) :
    let ck := (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k
    let ck1 := (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1)
    (a.getLsbD k).toNat + (b.getLsbD k).toNat + ck = (c.getLsbD k).toNat + 2 * ck1 ∧
    ck ≤ 1 ∧ ck1 ≤ 1 := by
  have hp_pos : 0 < 2 ^ k := two_pow_pos k
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hmod : (a.toNat + b.toNat) % 2 ^ (k + 1) = c.toNat % 2 ^ (k + 1) := by
    have h32 : (a.toNat + b.toNat) % 2 ^ 32 = c.toNat := by
      have := congrArg BitVec.toNat h; simpa [BitVec.toNat_add] using this
    have := congrArg (· % 2 ^ (k + 1)) h32
    rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hk))] at this
  have hmod_lo : (a.toNat % 2 ^ k + b.toNat % 2 ^ k) % 2 ^ k = c.toNat % 2 ^ k := by
    have h1 := congrArg (· % 2 ^ k) hmod
    have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (Nat.le_succ k)
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
    rwa [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), Nat.mod_mod_of_dvd _ (Nat.dvd_refl _),
         ← Nat.add_mod]
  have hpa : a.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp_pos
  have hpb : b.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp_pos
  have hcm_lt : c.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp_pos
  have hba_lt : (a.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hbb_lt : (b.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hbc_lt : (c.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hck_eq := Nat.div_add_mod (a.toNat % 2 ^ k + b.toNat % 2 ^ k) (2 ^ k)
  rw [hmod_lo] at hck_eq
  have hck_le : (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k ≤ 1 := by
    apply Nat.le_of_lt_succ
    have hlt2 : 2 ^ k * ((a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k) < 2 ^ k * 2 := by
      have : a.toNat % 2 ^ k + b.toNat % 2 ^ k < 2 ^ k * 2 := by omega
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have hsum_eq : a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) =
      c.toNat % 2 ^ k + 2 ^ k * ((a.toNat / 2 ^ k) % 2 + (b.toNat / 2 ^ k) % 2 +
        (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k) := by
    rw [nat_mod_pow_succ_split a.toNat k, nat_mod_pow_succ_split b.toNat k]
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hmod_eq : (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) % 2 ^ (k + 1) =
      c.toNat % 2 ^ (k + 1) := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), Nat.mod_mod_of_dvd _ (Nat.dvd_refl _),
        ← Nat.add_mod, hmod]
  have hstep := Nat.div_add_mod (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) (2 ^ (k + 1))
  have hfac : 2 ^ (k + 1) * ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1)) =
      2 ^ k * (2 * ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1))) := by
    rw [hpow, Nat.mul_comm 2 (2 ^ k), Nat.mul_assoc]
  rw [hfac, hmod_eq, nat_mod_pow_succ_split c.toNat k] at hstep
  have hstep' : 2 ^ k * (2 * ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1))) +
        (c.toNat % 2 ^ k + 2 ^ k * ((c.toNat / 2 ^ k) % 2)) =
      c.toNat % 2 ^ k + 2 ^ k * ((a.toNat / 2 ^ k) % 2 + (b.toNat / 2 ^ k) % 2 +
        (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k) := by
    rw [← hsum_eq]; exact hstep
  have hcancel : 2 ^ k * ((a.toNat / 2 ^ k) % 2 + (b.toNat / 2 ^ k) % 2 +
        (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k) =
      2 ^ k * ((c.toNat / 2 ^ k) % 2 +
        2 * ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1))) := by
    apply Nat.add_left_cancel (n := c.toNat % 2 ^ k)
    calc c.toNat % 2 ^ k + 2 ^ k * ((a.toNat / 2 ^ k) % 2 + (b.toNat / 2 ^ k) % 2 +
            (a.toNat % 2 ^ k + b.toNat % 2 ^ k) / 2 ^ k)
        = 2 ^ k * (2 * ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1))) +
            (c.toNat % 2 ^ k + 2 ^ k * ((c.toNat / 2 ^ k) % 2)) := hstep'.symm
      _ = c.toNat % 2 ^ k + (2 ^ k * ((c.toNat / 2 ^ k) % 2) +
            2 ^ k * (2 * ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1)))) := by
          rw [Nat.add_comm (2 ^ k * (2 * ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1)))),
              Nat.add_assoc]
      _ = c.toNat % 2 ^ k + 2 ^ k * ((c.toNat / 2 ^ k) % 2 +
            2 * ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1))) := by
          rw [← Nat.mul_add]
  have heq_bit := Nat.eq_of_mul_eq_mul_left hp_pos hcancel
  rw [bv32_getLsbD_toNat a k hk, bv32_getLsbD_toNat b k hk, bv32_getLsbD_toNat c k hk]
  exact ⟨heq_bit, hck_le, by omega⟩

private theorem bv32_sub_carry_step (x y r : BitVec 32) (h : x - y = r) (k : Nat) (hk : k < 32) :
    let ck : Int := -(((y.toNat % 2 ^ k + r.toNat % 2 ^ k) / 2 ^ k : Nat) : Int)
    let ck1 : Int := -(((y.toNat % 2 ^ (k + 1) + r.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1) : Nat) : Int)
    let s : Int := ((x.getLsbD k).toNat : Int) - ((y.getLsbD k).toNat : Int) - ((r.getLsbD k).toNat : Int) + ck
    s = 2 * ck1 ∧ (ck = -1 ∨ ck = 0) ∧ (ck1 = -1 ∨ ck1 = 0) := by
  have hadd : y + r = x := by rw [← h, BitVec.add_comm, BitVec.sub_add_cancel]
  have ⟨heq, hck, hck1⟩ := bv32_add_carry_step y r x hadd k hk
  dsimp only at heq hck hck1 ⊢
  have heq_i : ((y.getLsbD k).toNat : Int) + ((r.getLsbD k).toNat : Int) +
      (((y.toNat % 2 ^ k + r.toNat % 2 ^ k) / 2 ^ k : Nat) : Int) =
      ((x.getLsbD k).toNat : Int) +
      2 * (((y.toNat % 2 ^ (k + 1) + r.toNat % 2 ^ (k + 1)) / 2 ^ (k + 1) : Nat) : Int) := by
    exact_mod_cast heq
  exact ⟨by omega,
         by rcases le1_cases _ hck with h0 | h0 <;> simp [h0],
         by rcases le1_cases _ hck1 with h0 | h0 <;> simp [h0]⟩

private theorem bv32_ch_getLsbD (e f g : BitVec 32) (b : Nat) (hb : b < 32) :
    (ch32 e f g).getLsbD b = if e.getLsbD b then f.getLsbD b else g.getLsbD b := by
  unfold ch32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hb, decide_true, Bool.true_and]
  cases e.getLsbD b <;> cases f.getLsbD b <;> cases g.getLsbD b <;> rfl

private theorem bv32_maj_getLsbD (a x y : BitVec 32) (b : Nat) :
    (maj32 a x y).getLsbD b =
      if a.getLsbD b then (x.getLsbD b || y.getLsbD b) else (x.getLsbD b && y.getLsbD b) := by
  unfold maj32
  simp [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD b <;> cases x.getLsbD b <;> cases y.getLsbD b <;> rfl

private theorem H32_getLsbD (b : Nat) (hb : b < 32) : H32.getLsbD b = (b == 31) := by
  have h : ∀ i : Fin 32, H32.getLsbD i.val = (i.val == 31) := by decide
  exact h ⟨b, hb⟩

/-! ==========================================================================
    PART 1a: Exact 2-State Carry-Mask Automaton (`xW12 = wL ^^^ (wL + dW12)`)
    ========================================================================== -/

def carryRunN : Nat → Nat → Nat → Bool → Bool → Prop
  | 0,     _, _, _, _ => True
  | n + 1, d, x, c, nc_end =>
      ∃ (wb nc : Bool),
        let s := wb.toNat + (d % 2) + c.toNat
        (Bool.xor wb (s % 2 == 1) == (x % 2 == 1)) = true ∧
        nc = (s / 2 == 1) ∧
        carryRunN n (d / 2) (x / 2) nc nc_end

theorem carryRunN_iff : ∀ (n d x : Nat) (c : Bool),
    (∃ nc_end : Bool, carryRunN n d x c nc_end) ↔
    ∃ w : Nat, w < 2 ^ n ∧ (w ^^^ (w + d + c.toNat)) % 2 ^ n = x % 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro d x c
    exact ⟨fun _ => ⟨0, by decide, by simp [Nat.mod_one]⟩, fun _ => ⟨c, trivial⟩⟩
  | succ n ih =>
    intro d x c
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    constructor
    · rintro ⟨nc_end, wb, nc, hxb, hnc, hrest⟩
      rcases (ih (d / 2) (x / 2) nc).mp ⟨nc_end, hrest⟩ with ⟨w', hw'_lt, hw'_eq⟩
      refine ⟨wb.toNat + 2 * w', by rw [hpow]; cases wb <;> simp <;> omega, ?_⟩
      have hsum : wb.toNat + 2 * w' + d + c.toNat =
          (wb.toNat + (d % 2) + c.toNat) + 2 * (w' + d / 2) := by omega
      have hlo_w : (wb.toNat + 2 * w') % 2 = wb.toNat := by cases wb <;> simp <;> omega
      have hhi_w : (wb.toNat + 2 * w') / 2 = w' := by cases wb <;> simp <;> omega
      have hlo_s : (wb.toNat + 2 * w' + d + c.toNat) % 2 = (wb.toNat + (d % 2) + c.toNat) % 2 := by
        rw [hsum]; omega
      have hhi_s : (wb.toNat + 2 * w' + d + c.toNat) / 2 = w' + d / 2 + nc.toNat := by
        rw [hsum, hnc]
        rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hd | hd <;>
          cases wb <;> cases c <;> simp [hd] <;> omega
      have hx0 : ((wb.toNat + 2 * w') ^^^ (wb.toNat + 2 * w' + d + c.toNat)) % 2 = x % 2 := by
        rw [nat_xor_mod_two, hlo_w, hlo_s]
        have hdm := Nat.mod_lt d (by decide : 0 < 2)
        have hxm := Nat.mod_lt x (by decide : 0 < 2)
        cases wb <;> cases c <;> by_cases hd : d % 2 = 0 <;> by_cases hx : x % 2 = 0 <;>
          simp_all <;> omega
      have hxh : ((wb.toNat + 2 * w') ^^^ (wb.toNat + 2 * w' + d + c.toNat)) / 2 % 2 ^ n =
          (x / 2) % 2 ^ n := by
        rw [nat_xor_div_two, hhi_w, hhi_s]; exact hw'_eq
      have hmod2 : ∀ a b : Nat, a % 2 = b % 2 → a / 2 % 2 ^ n = b / 2 % 2 ^ n →
          a % 2 ^ (n + 1) = b % 2 ^ (n + 1) := by
        intro a b h0 h1
        have hsplit : ∀ m : Nat, m % 2 ^ (n + 1) = m % 2 + 2 * (m / 2 % 2 ^ n) := by
          intro m
          have hdm := Nat.div_add_mod (m % 2 ^ (n + 1)) 2
          have hm1 : m % 2 ^ (n + 1) % 2 = m % 2 :=
            Nat.mod_mod_of_dvd m (by simpa using Nat.pow_dvd_pow 2 (Nat.succ_pos n))
          have hd1 : m % 2 ^ (n + 1) / 2 = m / 2 % 2 ^ n := by
            rw [hpow, Nat.mod_mul_right_div_self]
          omega
        rw [hsplit a, hsplit b, h0, h1]
      exact hmod2 _ _ hx0 hxh
    · rintro ⟨w, hw_lt, heq⟩
      let wb : Bool := (w % 2 == 1)
      let w' : Nat := w / 2
      let s : Nat := wb.toNat + (d % 2) + c.toNat
      let nc : Bool := (s / 2 == 1)
      have hlo : (w ^^^ (w + d + c.toNat)) % 2 = x % 2 := by
        have h1 := congrArg (· % 2) heq
        have hdvd : 2 ∣ 2 ^ (n + 1) := by simpa using Nat.pow_dvd_pow 2 (Nat.succ_pos n)
        rwa [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
      have hsum : w + d + c.toNat = s + 2 * (w' + d / 2) := by
        dsimp only [s, wb, w']
        cases hw : (w % 2 == 1) <;> simp_all <;> omega
      have hxb : (Bool.xor wb (s % 2 == 1) == (x % 2 == 1)) = true := by
        rw [nat_xor_mod_two, hsum] at hlo
        have hdm := Nat.mod_lt d (by decide : 0 < 2)
        have hxm := Nat.mod_lt x (by decide : 0 < 2)
        have hwm := Nat.mod_lt w (by decide : 0 < 2)
        dsimp only [s, wb] at hlo ⊢
        rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hd | hd <;>
          rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx <;>
          cases hw : (w % 2 == 1) <;> cases c <;> simp_all [beq_iff_eq] <;> omega
      have hhi : (w' ^^^ (w' + d / 2 + nc.toNat)) % 2 ^ n = (x / 2) % 2 ^ n := by
        have h1 := congrArg (· / 2) heq
        have hmd : ∀ m : Nat, m % 2 ^ (n + 1) / 2 = m / 2 % 2 ^ n := by
          intro m
          rw [show 2 ^ (n + 1) = 2 * 2 ^ n by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul_right_div_self]
        rw [hmd, hmd, nat_xor_div_two] at h1
        have hsd : (w + d + c.toNat) / 2 = w' + d / 2 + nc.toNat := by
          rw [hsum]; dsimp only [nc, s, wb]
          cases hw : (w % 2 == 1) <;> cases c <;>
            by_cases hd : d % 2 = 0 <;> simp_all <;> omega
        rwa [hsd] at h1
      rcases (ih (d / 2) (x / 2) nc).mpr ⟨w', by rw [hpow] at hw_lt; omega, hhi⟩ with ⟨nc_end, hrest⟩
      exact ⟨nc_end, wb, nc, hxb, rfl, hrest⟩

theorem carry_mask_32_iff (d x : BitVec 32) :
    (∃ nc_end : Bool, carryRunN 32 d.toNat x.toNat false nc_end) ↔
    ∃ w : BitVec 32, w ^^^ (w + d) = x := by
  rw [carryRunN_iff 32 d.toNat x.toNat false]
  constructor
  · rintro ⟨w, hw_lt, heq⟩
    refine ⟨BitVec.ofNat 32 w, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have : (BitVec.ofNat 32 w ^^^ (BitVec.ofNat 32 w + d)).toNat =
        (w ^^^ (w + d.toNat)) % 2 ^ 32 := by
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hw_lt, nat_xor_mod_pow, Nat.mod_eq_of_lt hw_lt]
    rw [this]; simpa [Nat.mod_eq_of_lt x.isLt] using heq
  · rintro ⟨w, hw⟩
    refine ⟨w.toNat, w.isLt, ?_⟩
    have : (w.toNat ^^^ (w.toNat + d.toNat)) % 2 ^ 32 = (w ^^^ (w + d)).toNat := by
      rw [BitVec.toNat_xor, BitVec.toNat_add, nat_xor_mod_pow, Nat.mod_eq_of_lt w.isLt]
    simp only [Bool.toNat_false, Nat.add_zero]
    rw [this, hw, Nat.mod_eq_of_lt x.isLt]

def carryPowStep (db : Bool) (m : Nat) (xb : Bool) : Nat :=
  let has0 := (m % 2 == 1)
  let has1 := ((m / 2) % 2 == 1)
  let out0 := if has0 && (db == xb) then (if db then 3 else 1) else 0
  let out1 := if has1 && ((!db) == xb) then (if db then 2 else 3) else 0
  out0 ||| out1

theorem carryPowStep_lt_4 (db : Bool) (m : Nat) (xb : Bool) : carryPowStep db m xb < 4 := by
  cases db <;> cases xb <;> unfold carryPowStep <;>
    by_cases h0 : (m % 2 == 1) = true <;>
    by_cases h1 : ((m / 2) % 2 == 1) = true <;>
    simp [h0, h1]

theorem carryPowStep_iff (db : Bool) (m : Nat) (xb nc : Bool) :
    ((carryPowStep db m xb / 2 ^ nc.toNat) % 2 == 1) = true ↔
    ∃ (c wb : Bool),
      ((m / 2 ^ c.toNat) % 2 == 1) = true ∧
      Bool.xor wb ((wb.toNat + db.toNat + c.toNat) % 2 == 1) = xb ∧
      ((wb.toNat + db.toNat + c.toNat) / 2 == nc.toNat) = true := by
  cases db <;> cases xb <;> cases nc <;>
    by_cases h0 : (m % 2 == 1) = true <;>
    by_cases h1 : ((m / 2) % 2 == 1) = true <;>
    (try rw [beq_iff_eq] at h0) <;> (try rw [beq_iff_eq] at h1) <;>
    simp [carryPowStep, h0, h1, beq_iff_eq]
  all_goals
    try (constructor
         · intro _
           first
           | exact ⟨false, false, by simp [h0]⟩
           | exact ⟨false, true, by simp [h0]⟩
           | exact ⟨true, false, by simp [h1]⟩
           | exact ⟨true, true, by simp [h1]⟩
         · rintro ⟨c, wb, hc, hxb, hnc⟩
           cases c <;> cases wb <;> simp_all [beq_iff_eq])
    try (rintro ⟨c, wb, hc, hxb, hnc⟩; cases c <;> cases wb <;> simp_all [beq_iff_eq])
    try (first
         | exact ⟨false, false, by simp [h0]⟩
         | exact ⟨false, true, by simp [h0]⟩
         | exact ⟨true, false, by simp [h1]⟩
         | exact ⟨true, true, by simp [h1]⟩)

def enumCarryMasks : Nat → Nat → Nat → List Nat
  | 0,     _, m => if m = 0 then [] else [0]
  | n + 1, d, m =>
      if m = 0 then []
      else
        let db := (d % 2 == 1)
        let l0 := (enumCarryMasks n (d / 2) (carryPowStep db m false)).map (fun x => 2 * x)
        let l1 := (enumCarryMasks n (d / 2) (carryPowStep db m true)).map (fun x => 2 * x + 1)
        l0 ++ l1

private theorem nodup_append_disjoint {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hd : ∀ x, x ∈ l1 → x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩
    rw [List.mem_append]
    rintro (h | h)
    · exact h1.1 h
    · exact hd a (List.mem_cons_self ..) h

private theorem nodup_map_inj {l : List Nat} {f : Nat → Nat}
    (hf : ∀ a b, f a = f b → a = b) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨b, hb, hfb⟩
    have := hf b a hfb
    exact hl.1 (this ▸ hb)

theorem enumCarryMasks_nodup : ∀ (n d m : Nat), (enumCarryMasks n d m).Nodup := by
  intro n
  induction n with
  | zero => intro d m; unfold enumCarryMasks; split <;> decide
  | succ n ih =>
    intro d m; unfold enumCarryMasks; split
    · exact List.nodup_nil
    · apply nodup_append_disjoint
      · exact nodup_map_inj (fun a b h => by omega) (ih (d / 2) _)
      · exact nodup_map_inj (fun a b h => by omega) (ih (d / 2) _)
      · intro x hx0 hx1
        rw [List.mem_map] at hx0 hx1
        rcases hx0 with ⟨a, _, rfl⟩
        rcases hx1 with ⟨b, _, hb⟩
        omega

theorem mem_enumCarryMasks_iff : ∀ (n d m x : Nat), m < 4 →
    (x ∈ enumCarryMasks n d m ↔
     x < 2 ^ n ∧ ∃ (c : Bool), ((m / 2 ^ c.toNat) % 2 == 1) = true ∧
       ∃ nc_end : Bool, carryRunN n d x c nc_end) := by
  intro n
  induction n with
  | zero =>
    intro d m x hm_lt
    unfold enumCarryMasks
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, List.mem_singleton, Nat.pow_zero]
      constructor
      · intro hx; subst hx
        refine ⟨by decide, ?_⟩
        by_cases h0 : m % 2 = 1
        · exact ⟨false, by simp [h0], false, trivial⟩
        · have h1 : (m / 2) % 2 = 1 := by omega
          exact ⟨true, by simp [h1], true, trivial⟩
      · rintro ⟨hx, _⟩; omega
  | succ n ih =>
    intro d m x hm_lt
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    unfold enumCarryMasks
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · rcases (ih (d / 2) _ a (carryPowStep_lt_4 _ _ _)).mp ha with ⟨ha_lt, nc, hnc_m, nc_end, hrest⟩
          rcases (carryPowStep_iff (d % 2 == 1) m false nc).mp hnc_m with ⟨c, wb, hc_m, hxb, hnc_eq⟩
          refine ⟨by omega, c, hc_m, nc_end, wb, nc, ?_, ?_, ?_⟩
          · rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hd | hd <;>
              cases wb <;> cases c <;> cases nc <;> simp_all [beq_iff_eq]
          · rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hd | hd <;>
              cases wb <;> cases c <;> cases nc <;> simp_all [beq_iff_eq]
          · simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using hrest
        · rcases (ih (d / 2) _ a (carryPowStep_lt_4 _ _ _)).mp ha with ⟨ha_lt, nc, hnc_m, nc_end, hrest⟩
          rcases (carryPowStep_iff (d % 2 == 1) m true nc).mp hnc_m with ⟨c, wb, hc_m, hxb, hnc_eq⟩
          refine ⟨by omega, c, hc_m, nc_end, wb, nc, ?_, ?_, ?_⟩
          · rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hd | hd <;>
              cases wb <;> cases c <;> cases nc <;> simp_all [beq_iff_eq]
          · rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hd | hd <;>
              cases wb <;> cases c <;> cases nc <;> simp_all [beq_iff_eq]
          · have hdiv : (2 * a + 1) / 2 = a := by omega
            rwa [hdiv]
      · rintro ⟨hx_lt, c, hc_m, nc_end, wb, nc, hxb, hnc, hrest⟩
        have hstep_mem : ((carryPowStep (d % 2 == 1) m (x % 2 == 1) / 2 ^ nc.toNat) % 2 == 1) = true := by
          apply (carryPowStep_iff (d % 2 == 1) m (x % 2 == 1) nc).mpr
          refine ⟨c, wb, hc_m, ?_, ?_⟩
          · rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hd | hd <;>
              rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx <;>
              cases wb <;> cases c <;> simp_all [beq_iff_eq]
          · rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hd | hd <;>
              cases wb <;> cases c <;> subst hnc <;> simp_all [beq_iff_eq]
        by_cases hxp : x % 2 = 0
        · left
          refine ⟨x / 2, ?_, by omega⟩
          apply (ih (d / 2) _ (x / 2) (carryPowStep_lt_4 _ _ _)).mpr
          rw [show (x % 2 == 1) = false by simp [hxp]] at hstep_mem
          exact ⟨by omega, nc, hstep_mem, nc_end, hrest⟩
        · right
          have hxo : x % 2 = 1 := by omega
          refine ⟨x / 2, ?_, by omega⟩
          apply (ih (d / 2) _ (x / 2) (carryPowStep_lt_4 _ _ _)).mpr
          rw [show (x % 2 == 1) = true by simp [hxo]] at hstep_mem
          exact ⟨by omega, nc, hstep_mem, nc_end, hrest⟩

theorem enumCarryMasks_32_exact (d x : BitVec 32) :
    (enumCarryMasks 32 d.toNat 1).Nodup ∧
    (x.toNat ∈ enumCarryMasks 32 d.toNat 1 ↔ ∃ w : BitVec 32, w ^^^ (w + d) = x) := by
  refine ⟨enumCarryMasks_nodup 32 d.toNat 1, ?_⟩
  rw [mem_enumCarryMasks_iff 32 d.toNat 1 x.toNat (by decide), ← carry_mask_32_iff d x]
  constructor
  · rintro ⟨_, c, hc, hrun⟩
    have : c = false := by cases c <;> simp_all
    subst this; exact hrun
  · intro hrun; exact ⟨x.isLt, false, by decide, hrun⟩

def dW12OfW17 (w17L : BitVec 32) : BitVec 32 :=
  0#32 - (s1_32 (w17L ^^^ H32) - s1_32 w17L)

private theorem one_shl_getLsbD (b i : Nat) (hb : b < 32) (hi : i < 32) :
    (1#32 <<< b).getLsbD i = (i == b) := by
  have h : ∀ k j : Fin 32, (1#32 <<< k.val).getLsbD j.val = (j.val == k.val) := by decide
  exact h ⟨b, hb⟩ ⟨i, hi⟩

theorem dW12_eq_3term_sum (w17L : BitVec 32) :
    let s12 : BitVec 32 := if (s1_32 w17L).getLsbD 12 then (1#32 <<< 12) else 0#32 - (1#32 <<< 12)
    let s14 : BitVec 32 := if (s1_32 w17L).getLsbD 14 then (1#32 <<< 14) else 0#32 - (1#32 <<< 14)
    let s21 : BitVec 32 := if (s1_32 w17L).getLsbD 21 then (1#32 <<< 21) else 0#32 - (1#32 <<< 21)
    dW12OfW17 w17L = s12 + s14 + s21 := by
  intro s12 s14 s21
  unfold dW12OfW17
  rw [s1_flip_bit31]
  have hdiff : ∀ (x : BitVec 32) (b : Nat), b < 32 →
      (x ^^^ (1#32 <<< b)) - x = if x.getLsbD b then 0#32 - (1#32 <<< b) else (1#32 <<< b) := by
    intro x b hb
    by_cases hbit : x.getLsbD b = true
    · simp only [hbit, ↓reduceIte]
      have hx : x = (x ^^^ (1#32 <<< b)) + (1#32 <<< b) := by
        rw [← bv32_xor_eq_add_of_and_zero]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, one_shl_getLsbD b i hb hi]
          cases x.getLsbD i <;> cases (i == b) <;> rfl
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, one_shl_getLsbD b i hb hi, BitVec.getLsbD_zero]
          by_cases heq : i = b
          · subst heq; simp [hbit]
          · simp [heq]
      calc (x ^^^ (1#32 <<< b)) - x
          = ((x ^^^ (1#32 <<< b)) + (1#32 <<< b) - x) - (1#32 <<< b) := by
              rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
                  BitVec.add_assoc (x ^^^ (1#32 <<< b)) (1#32 <<< b) (-x),
                  BitVec.add_assoc (x ^^^ (1#32 <<< b)) ((1#32 <<< b) + -x) (-(1#32 <<< b)),
                  BitVec.add_assoc (1#32 <<< b) (-x) (-(1#32 <<< b)),
                  BitVec.add_comm (-x) (-(1#32 <<< b)),
                  ← BitVec.add_assoc (1#32 <<< b) (-(1#32 <<< b)) (-x),
                  bv32_add_neg, BitVec.zero_add]
        _ = 0#32 - (1#32 <<< b) := by rw [← hx, BitVec.sub_self]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      have hbf : x.getLsbD b = false := by cases hx : x.getLsbD b <;> simp_all
      have hx : x ^^^ (1#32 <<< b) = x + (1#32 <<< b) := by
        apply bv32_xor_eq_add_of_and_zero
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_and, one_shl_getLsbD b i hb hi, BitVec.getLsbD_zero]
        by_cases heq : i = b
        · subst heq; simp [hbf]
        · simp [heq]
      rw [hx, BitVec.add_comm, BitVec.add_sub_cancel]
  have hsplit : S1_FLIP_MASK = (1#32 <<< 12) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 21) := by decide
  rw [hsplit]
  let x := s1_32 w17L
  let x1 := x ^^^ (1#32 <<< 12)
  let x2 := x1 ^^^ (1#32 <<< 14)
  have hassoc : x ^^^ ((1#32 <<< 12) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 21)) = x2 ^^^ (1#32 <<< 21) := by
    dsimp only [x2, x1]; rw [← BitVec.xor_assoc, ← BitVec.xor_assoc]
  rw [hassoc]
  have ht : (x2 ^^^ (1#32 <<< 21)) - x =
      ((x2 ^^^ (1#32 <<< 21)) - x2) + (x2 - x1) + (x1 - x) := by
    have hstep : ∀ a b c : BitVec 32, (a - b) + (b - c) = a - c := by
      intro a b c
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
          BitVec.add_assoc a (-b), ← BitVec.add_assoc (-b) b, BitVec.add_comm (-b) b,
          bv32_add_neg, BitVec.zero_add]
    rw [hstep (x2 ^^^ (1#32 <<< 21)) x2 x1, hstep (x2 ^^^ (1#32 <<< 21)) x1 x]
  rw [ht, hdiff x2 21 (by decide), hdiff x1 14 (by decide), hdiff x 12 (by decide)]
  have hb14 : x1.getLsbD 14 = x.getLsbD 14 := by
    dsimp only [x1]; rw [BitVec.getLsbD_xor, one_shl_getLsbD 12 14 (by decide) (by decide)]; simp
  have hb21 : x2.getLsbD 21 = x.getLsbD 21 := by
    dsimp only [x2, x1]
    rw [BitVec.getLsbD_xor, one_shl_getLsbD 14 21 (by decide) (by decide),
        BitVec.getLsbD_xor, one_shl_getLsbD 12 21 (by decide) (by decide)]
    simp
  rw [hb14, hb21]
  have hneg_add3 : ∀ a b c : BitVec 32, 0#32 - (a + b + c) = (-c) + (-b) + (-a) := by
    intro a b c
    rw [BitVec.sub_eq_add_neg, BitVec.zero_add, bv32_neg_add_distrib, bv32_neg_add_distrib,
        BitVec.add_comm ((-a) + (-b)) (-c), BitVec.add_comm (-a) (-b), BitVec.add_assoc]
  rw [hneg_add3]
  dsimp only [s12, s14, s21]
  have hnn : ∀ a : BitVec 32, -(0#32 - a) = a := by
    intro a
    rw [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_neg]
  have hadd3 : ∀ a b c : BitVec 32, c + b + a = a + b + c := by
    intro a b c
    calc c + b + a = (b + c) + a := by rw [BitVec.add_comm c b]
      _ = a + (b + c) := BitVec.add_comm _ _
      _ = a + b + c := by rw [← BitVec.add_assoc]
  cases x.getLsbD 12 <;> cases x.getLsbD 14 <;> cases x.getLsbD 21 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_neg] <;>
    first | rfl | exact hadd3 _ _ _ | (rw [BitVec.add_comm])

theorem carry_free_xw12_preimage_invariant (wL : BitVec 32)
    (h12 : wL.getLsbD 12 = false) (h14 : wL.getLsbD 14 = false) (h21 : wL.getLsbD 21 = false) :
    wL ^^^ (wL + XW12_CF) = XW12_CF := by
  have hadd : wL + XW12_CF = wL ^^^ XW12_CF := by
    symm
    apply bv32_xor_eq_add_of_and_zero
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h1 : i = 12
    · subst h1; rw [h12]; rfl
    by_cases h2 : i = 14
    · subst h2; rw [h14]; rfl
    by_cases h3 : i = 21
    · subst h3; rw [h21]; rfl
    · have hxcf : ∀ j : Fin 32, j.val ≠ 12 → j.val ≠ 14 → j.val ≠ 21 → XW12_CF.getLsbD j.val = false := by
        decide
      simp [hxcf ⟨i, hi⟩ h1 h2 h3]
  rw [hadd]
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp [BitVec.getLsbD_xor]

def freeBits29ToW12 (k : Nat) : BitVec 32 :=
  let lo12 := k &&& 0xfff
  let b13 := ((k >>> 12) &&& 1) <<< 13
  let b15_20 := ((k >>> 13) &&& 0x3f) <<< 15
  let hi22_31 := ((k >>> 19) &&& 0x3ff) <<< 22
  BitVec.ofNat 32 (lo12 ||| b13 ||| b15_20 ||| hi22_31)

theorem freeBits29_xw12_all_collide (k : Nat) :
    freeBits29ToW12 k ^^^ (freeBits29ToW12 k + XW12_CF) = XW12_CF := by
  have hmod1 : (k >>> 12) &&& 1 = (k >>> 12) % 2 := Nat.and_one_is_mod (k >>> 12)
  have hb : ∀ (b : Nat), (b = 12 ∨ b = 14 ∨ b = 21) → (freeBits29ToW12 k).getLsbD b = false := by
    intro b h
    unfold freeBits29ToW12
    rw [BitVec.getLsbD_ofNat]
    rcases h with rfl | rfl | rfl
    · simp only [show (12 : Nat) < 32 by decide, decide_true, Bool.true_and,
                 Nat.testBit_or, Nat.testBit_shiftLeft]
      have h0 : (k &&& 0xfff).testBit 12 = false := by
        rw [Nat.testBit_and, show (0xfff : Nat).testBit 12 = false by decide, Bool.and_false]
      simp [h0]
    · simp only [show (14 : Nat) < 32 by decide, decide_true, Bool.true_and,
                 Nat.testBit_or, Nat.testBit_shiftLeft]
      have h0 : (k &&& 0xfff).testBit 14 = false := by
        rw [Nat.testBit_and, show (0xfff : Nat).testBit 14 = false by decide, Bool.and_false]
      have h1 : (((k >>> 12) % 2).testBit 1) = false := by
        rw [← hmod1, Nat.testBit_and, show (1 : Nat).testBit 1 = false by decide, Bool.and_false]
      simp [h0, h1]
    · simp only [show (21 : Nat) < 32 by decide, decide_true, Bool.true_and,
                 Nat.testBit_or, Nat.testBit_shiftLeft]
      have h0 : (k &&& 0xfff).testBit 21 = false := by
        rw [Nat.testBit_and, show (0xfff : Nat).testBit 21 = false by decide, Bool.and_false]
      have h1 : (((k >>> 12) % 2).testBit 8) = false := by
        rw [← hmod1, Nat.testBit_and, show (1 : Nat).testBit 8 = false by decide, Bool.and_false]
      have h2 : (((k >>> 13) &&& 0x3f).testBit 6) = false := by
        rw [Nat.testBit_and, show (0x3f : Nat).testBit 6 = false by decide, Bool.and_false]
      simp [h0, h1, h2]
  exact carry_free_xw12_preimage_invariant (freeBits29ToW12 k)
    (hb 12 (Or.inl rfl)) (hb 14 (Or.inr (Or.inl rfl))) (hb 21 (Or.inr (Or.inr rfl)))

/-! ### 1b. Exact 32-State `f12 ∩ maj11` Carry-Closed Zero-Dup `d12` Automaton -/

def st32Pack (cf12 cmaj ce9 ce10 cw12 : Bool) : Fin 32 :=
  ⟨cf12.toNat * 16 + cmaj.toNat * 8 + ce9.toNat * 4 + ce10.toNat * 2 + cw12.toNat, by
    cases cf12 <;> cases cmaj <;> cases ce9 <;> cases ce10 <;> cases cw12 <;> decide⟩

def st32Unpack (s : Fin 32) : Bool × Bool × Bool × Bool × Bool :=
  let v := s.val
  ((v / 16) % 2 == 1, (v / 8) % 2 == 1, (v / 4) % 2 == 1, (v / 2) % 2 == 1, v % 2 == 1)

theorem st32_unpack_pack (cf12 cmaj ce9 ce10 cw12 : Bool) :
    st32Unpack (st32Pack cf12 cmaj ce9 ce10 cw12) = (cf12, cmaj, ce9, ce10, cw12) := by
  cases cf12 <;> cases cmaj <;> cases ce9 <;> cases ce10 <;> cases cw12 <;> decide

theorem st32_pack_unpack (s : Fin 32) :
    let (cf12, cmaj, ce9, ce10, cw12) := st32Unpack s
    st32Pack cf12 cmaj ce9 ce10 cw12 = s := by
  have h : ∀ i : Fin 32,
      let (cf12, cmaj, ce9, ce10, cw12) := st32Unpack i
      st32Pack cf12 cmaj ce9 ce10 cw12 = i := by decide
  exact h s

theorem f12Maj11_carry_closed (cf12 cmaj ce9 ce10 cw12 : Bool)
    (e11l e11r e10l e10r e9l e9r r12b : Bool)
    (a11 a10l a10r a9l a9r rmajb : Bool)
    (de9b de10b dw12b w12lb : Bool) :
    let dch12 : Int := (if e11r then e10r.toNat else e9r.toNat : Int) -
                       (if e11l then e10l.toNat else e9l.toNat : Int)
    let s12 : Int := dch12 - (r12b.toNat : Int) + decNegCarry cf12
    let dmaj11 : Int := (if a11 then (a10r || a9r).toNat else (a10r && a9r).toNat : Int) -
                        (if a11 then (a10l || a9l).toNat else (a10l && a9l).toNat : Int)
    let smaj : Int := dmaj11 - (rmajb.toNat : Int) + decNegCarry cmaj
    (s12 % 2 = 0 → s12 / 2 = -1 ∨ s12 / 2 = 0) ∧
    (smaj % 2 = 0 → smaj / 2 = -1 ∨ smaj / 2 = 0) ∧
    (e9l.toNat + de9b.toNat + ce9.toNat) / 2 ≤ 1 ∧
    (e10l.toNat + de10b.toNat + ce10.toNat) / 2 ≤ 1 ∧
    (w12lb.toNat + dw12b.toNat + cw12.toNat) / 2 ≤ 1 := by
  have h1 : ∀ a b r c : Bool,
      let s : Int := (a.toNat : Int) - (b.toNat : Int) - (r.toNat : Int) + decNegCarry c
      s % 2 = 0 → s / 2 = -1 ∨ s / 2 = 0 := by
    intro a b r c; cases a <;> cases b <;> cases r <;> cases c <;> simp [decNegCarry]
  have h2 : ∀ x y z : Bool, (x.toNat + y.toNat + z.toNat) / 2 ≤ 1 := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  refine ⟨?_, ?_, h2 e9l de9b ce9, h2 e10l de10b ce10, h2 w12lb dw12b cw12⟩
  · have := h1 (if e11r then e10r else e9r) (if e11l then e10l else e9l) r12b cf12
    cases e11r <;> cases e11l <;> simpa using this
  · have := h1 (if a11 then (a10r || a9r) else (a10r && a9r))
               (if a11 then (a10l || a9l) else (a10l && a9l)) rmajb cmaj
    cases a11 <;> simpa using this

def f12Maj11Step (s : Fin 32)
    (e11l e11r de9b de10b r12b : Bool)
    (a11 a10l a10r a9l a9r rmajb : Bool)
    (dw12b xb e9l e10l w12lb : Bool) (ns : Fin 32) : Prop :=
  let (cf12, cmaj, ce9, ce10, cw12) := st32Unpack s
  let se9 := e9l.toNat + de9b.toNat + ce9.toNat
  let e9r := (se9 % 2 == 1)
  let nce9 := (se9 / 2 == 1)
  let se10 := e10l.toNat + de10b.toNat + ce10.toNat
  let e10r := (se10 % 2 == 1)
  let nce10 := (se10 / 2 == 1)
  let dch12 : Int := (if e11r then e10r.toNat else e9r.toNat : Int) -
                     (if e11l then e10l.toNat else e9l.toNat : Int)
  let s12 : Int := dch12 - (r12b.toNat : Int) + decNegCarry cf12
  let dmaj11 : Int := (if a11 then (a10r || a9r).toNat else (a10r && a9r).toNat : Int) -
                      (if a11 then (a10l || a9l).toNat else (a10l && a9l).toNat : Int)
  let smaj : Int := dmaj11 - (rmajb.toNat : Int) + decNegCarry cmaj
  let sw := w12lb.toNat + dw12b.toNat + cw12.toNat
  let w12r := (sw % 2 == 1)
  let ncw12 := (sw / 2 == 1)
  s12 % 2 = 0 ∧ (s12 / 2 = -1 ∨ s12 / 2 = 0) ∧
  smaj % 2 = 0 ∧ (smaj / 2 = -1 ∨ smaj / 2 = 0) ∧
  Bool.xor w12lb w12r = xb ∧
  ns = st32Pack (s12 / 2 == 0) (smaj / 2 == 0) nce9 nce10 ncw12

def f12Maj11NextMask (mask : Nat)
    (e11l e11r de9b de10b r12b : Bool)
    (a11 a10l a10r a9l a9r rmajb : Bool)
    (dw12b xb : Bool) : Nat :=
  (List.finRange 32).foldl (fun acc s =>
    if ((mask >>> s.val) &&& 1) == 0 then acc else
    let (cf12, cmaj, ce9, ce10, cw12) := st32Unpack s
    [false, true].foldl (fun acc1 e9l =>
      let se9 := e9l.toNat + de9b.toNat + ce9.toNat
      let e9r := (se9 % 2 == 1)
      let nce9 := (se9 / 2 == 1)
      [false, true].foldl (fun acc2 e10l =>
        let se10 := e10l.toNat + de10b.toNat + ce10.toNat
        let e10r := (se10 % 2 == 1)
        let nce10 := (se10 / 2 == 1)
        let dch12 : Int := (if e11r then e10r.toNat else e9r.toNat : Int) -
                           (if e11l then e10l.toNat else e9l.toNat : Int)
        let s12 : Int := dch12 - (r12b.toNat : Int) + decNegCarry cf12
        let dmaj11 : Int := (if a11 then (a10r || a9r).toNat else (a10r && a9r).toNat : Int) -
                            (if a11 then (a10l || a9l).toNat else (a10l && a9l).toNat : Int)
        let smaj : Int := dmaj11 - (rmajb.toNat : Int) + decNegCarry cmaj
        if !(s12 % 2 == 0 && (s12 / 2 == -1 || s12 / 2 == 0) &&
             smaj % 2 == 0 && (smaj / 2 == -1 || smaj / 2 == 0)) then acc2 else
        [false, true].foldl (fun acc3 w12lb =>
          let sw := w12lb.toNat + dw12b.toNat + cw12.toNat
          let w12r := (sw % 2 == 1)
          let ncw12 := (sw / 2 == 1)
          if Bool.xor w12lb w12r == xb then
            let ns := st32Pack (s12 / 2 == 0) (smaj / 2 == 0) nce9 nce10 ncw12
            acc3 ||| (1 <<< ns.val)
          else acc3) acc2) acc1) acc) 0

structure F12Maj11Params where
  e11l   : BitVec 32
  e11r   : BitVec 32
  dE9    : BitVec 32
  dE10   : BitVec 32
  rhs12  : BitVec 32
  a11    : BitVec 32
  a10l   : BitVec 32
  a10r   : BitVec 32
  a9l    : BitVec 32
  a9r    : BitVec 32
  rhsMaj : BitVec 32
  dW12   : BitVec 32

def enumF12Maj11D12 (p : F12Maj11Params) : Nat → Nat → Nat → List Nat
  | 0,     _, m => if m = 0 then [] else [0]
  | n + 1, b, m =>
      if m = 0 then []
      else
        let step := fun xb =>
          f12Maj11NextMask m
            (p.e11l.getLsbD b) (p.e11r.getLsbD b) (p.dE9.getLsbD b) (p.dE10.getLsbD b)
            (p.rhs12.getLsbD b) (p.a11.getLsbD b) (p.a10l.getLsbD b) (p.a10r.getLsbD b)
            (p.a9l.getLsbD b) (p.a9r.getLsbD b) (p.rhsMaj.getLsbD b) (p.dW12.getLsbD b) xb
        let l0 := (enumF12Maj11D12 p n (b + 1) (step false)).map (fun x => 2 * x)
        let l1 := (enumF12Maj11D12 p n (b + 1) (step true)).map (fun x => 2 * x + 1)
        l0 ++ l1

theorem enumF12Maj11D12_nodup (p : F12Maj11Params) :
    ∀ (n b m : Nat), (enumF12Maj11D12 p n b m).Nodup := by
  intro n
  induction n with
  | zero => intro b m; unfold enumF12Maj11D12; split <;> decide
  | succ n ih =>
    intro b m; unfold enumF12Maj11D12; split
    · exact List.nodup_nil
    · apply nodup_append_disjoint
      · exact nodup_map_inj (fun x y h => by omega) (ih (b + 1) _)
      · exact nodup_map_inj (fun x y h => by omega) (ih (b + 1) _)
      · intro x hx0 hx1
        rw [List.mem_map] at hx0 hx1
        rcases hx0 with ⟨x0, _, rfl⟩
        rcases hx1 with ⟨x1, _, hx1⟩
        omega

def f12Maj11Trace (p : F12Maj11Params) (e9l _e9r e10l _e10r w12l xw12 : BitVec 32) : Prop :=
  ∃ (cf cm ce9 ce10 cw : Nat → Bool),
    cf 0 = true ∧ cm 0 = true ∧ ce9 0 = false ∧ ce10 0 = false ∧ cw 0 = false ∧
    ∀ b, b < 32 →
      f12Maj11Step
        (st32Pack (cf b) (cm b) (ce9 b) (ce10 b) (cw b))
        (p.e11l.getLsbD b) (p.e11r.getLsbD b) (p.dE9.getLsbD b) (p.dE10.getLsbD b) (p.rhs12.getLsbD b)
        (p.a11.getLsbD b) (p.a10l.getLsbD b) (p.a10r.getLsbD b) (p.a9l.getLsbD b) (p.a9r.getLsbD b) (p.rhsMaj.getLsbD b)
        (p.dW12.getLsbD b) (xw12.getLsbD b)
        (e9l.getLsbD b) (e10l.getLsbD b) (w12l.getLsbD b)
        (st32Pack (cf (b + 1)) (cm (b + 1)) (ce9 (b + 1)) (ce10 (b + 1)) (cw (b + 1)))

theorem f12Maj11_sound_zero_fn (p : F12Maj11Params)
    (e9l e9r e10l e10r w12l : BitVec 32)
    (he9  : e9l + p.dE9 = e9r)
    (he10 : e10l + p.dE10 = e10r)
    (hf12 : ch32 p.e11r e10r e9r - ch32 p.e11l e10l e9l = p.rhs12)
    (hmaj : maj32 p.a11 p.a10r p.a9r - maj32 p.a11 p.a10l p.a9l = p.rhsMaj) :
    f12Maj11Trace p e9l e9r e10l e10r w12l (w12l ^^^ (w12l + p.dW12)) := by
  let cf : Nat → Bool := fun k => ((ch32 p.e11l e10l e9l).toNat % 2 ^ k + p.rhs12.toNat % 2 ^ k) / 2 ^ k == 0
  let cm : Nat → Bool := fun k => ((maj32 p.a11 p.a10l p.a9l).toNat % 2 ^ k + p.rhsMaj.toNat % 2 ^ k) / 2 ^ k == 0
  let ce9 : Nat → Bool := fun k => (e9l.toNat % 2 ^ k + p.dE9.toNat % 2 ^ k) / 2 ^ k == 1
  let ce10 : Nat → Bool := fun k => (e10l.toNat % 2 ^ k + p.dE10.toNat % 2 ^ k) / 2 ^ k == 1
  let cw : Nat → Bool := fun k => (w12l.toNat % 2 ^ k + p.dW12.toNat % 2 ^ k) / 2 ^ k == 1
  refine ⟨cf, cm, ce9, ce10, cw,
    by simp [cf, Nat.pow_zero, Nat.mod_one], by simp [cm, Nat.pow_zero, Nat.mod_one],
    by simp [ce9, Nat.pow_zero, Nat.mod_one], by simp [ce10, Nat.pow_zero, Nat.mod_one],
    by simp [cw, Nat.pow_zero, Nat.mod_one], ?_⟩
  intro b hb
  unfold f12Maj11Step
  rw [st32_unpack_pack]
  have ⟨he9_eq, hce9_0, hce9_1⟩ := bv32_add_carry_step e9l p.dE9 e9r he9 b hb
  have ⟨he10_eq, hce10_0, hce10_1⟩ := bv32_add_carry_step e10l p.dE10 e10r he10 b hb
  have ⟨hw_eq, hcw_0, hcw_1⟩ := bv32_add_carry_step w12l p.dW12 (w12l + p.dW12) rfl b hb
  have ⟨hf_eq, hcf_0, hcf_1⟩ := bv32_sub_carry_step _ _ _ hf12 b hb
  have ⟨hm_eq, hcm_0, hcm_1⟩ := bv32_sub_carry_step _ _ _ hmaj b hb
  have hce9_b : (e9l.toNat % 2 ^ b + p.dE9.toNat % 2 ^ b) / 2 ^ b ≤ 1 := hce9_0
  have hce10_b : (e10l.toNat % 2 ^ b + p.dE10.toNat % 2 ^ b) / 2 ^ b ≤ 1 := hce10_0
  have hcw_b : (w12l.toNat % 2 ^ b + p.dW12.toNat % 2 ^ b) / 2 ^ b ≤ 1 := hcw_0
  have hce9_v : (ce9 b).toNat = (e9l.toNat % 2 ^ b + p.dE9.toNat % 2 ^ b) / 2 ^ b :=
    nat_le1_beq1 _ hce9_b
  have hce10_v : (ce10 b).toNat = (e10l.toNat % 2 ^ b + p.dE10.toNat % 2 ^ b) / 2 ^ b :=
    nat_le1_beq1 _ hce10_b
  have hcw_v : (cw b).toNat = (w12l.toNat % 2 ^ b + p.dW12.toNat % 2 ^ b) / 2 ^ b :=
    nat_le1_beq1 _ hcw_b
  have hcf_v : decNegCarry (cf b) = -(((ch32 p.e11l e10l e9l).toNat % 2 ^ b + p.rhs12.toNat % 2 ^ b) / 2 ^ b : Nat) :=
    nat_le1_decNeg _ (by omega)
  have hcm_v : decNegCarry (cm b) = -(((maj32 p.a11 p.a10l p.a9l).toNat % 2 ^ b + p.rhsMaj.toNat % 2 ^ b) / 2 ^ b : Nat) :=
    nat_le1_decNeg _ (by omega)
  have hbe9r : (((e9l.getLsbD b).toNat + (p.dE9.getLsbD b).toNat + (ce9 b).toNat) % 2 == 1) = e9r.getLsbD b := by
    rw [hce9_v, he9_eq]; cases e9r.getLsbD b <;> simp
  have hbce9 : (((e9l.getLsbD b).toNat + (p.dE9.getLsbD b).toNat + (ce9 b).toNat) / 2 == 1) = ce9 (b + 1) := by
    rw [hce9_v, he9_eq]; exact bool_div2_beq1 (e9r.getLsbD b) _ hce9_1
  have hbe10r : (((e10l.getLsbD b).toNat + (p.dE10.getLsbD b).toNat + (ce10 b).toNat) % 2 == 1) = e10r.getLsbD b := by
    rw [hce10_v, he10_eq]; cases e10r.getLsbD b <;> simp
  have hbce10 : (((e10l.getLsbD b).toNat + (p.dE10.getLsbD b).toNat + (ce10 b).toNat) / 2 == 1) = ce10 (b + 1) := by
    rw [hce10_v, he10_eq]; exact bool_div2_beq1 (e10r.getLsbD b) _ hce10_1
  have hbw12r : (((w12l.getLsbD b).toNat + (p.dW12.getLsbD b).toNat + (cw b).toNat) % 2 == 1) = (w12l + p.dW12).getLsbD b := by
    rw [hcw_v, hw_eq]; cases (w12l + p.dW12).getLsbD b <;> simp
  have hbcw : (((w12l.getLsbD b).toNat + (p.dW12.getLsbD b).toNat + (cw b).toNat) / 2 == 1) = cw (b + 1) := by
    rw [hcw_v, hw_eq]; exact bool_div2_beq1 ((w12l + p.dW12).getLsbD b) _ hcw_1
  have hch_r : (if p.e11r.getLsbD b then ((e10r.getLsbD b).toNat : Int) else ((e9r.getLsbD b).toNat : Int)) =
      (((ch32 p.e11r e10r e9r).getLsbD b).toNat : Int) := by
    rw [bv32_ch_getLsbD p.e11r e10r e9r b hb]; cases p.e11r.getLsbD b <;> rfl
  have hch_l : (if p.e11l.getLsbD b then ((e10l.getLsbD b).toNat : Int) else ((e9l.getLsbD b).toNat : Int)) =
      (((ch32 p.e11l e10l e9l).getLsbD b).toNat : Int) := by
    rw [bv32_ch_getLsbD p.e11l e10l e9l b hb]; cases p.e11l.getLsbD b <;> rfl
  have hmj_r : (if p.a11.getLsbD b then ((p.a10r.getLsbD b || p.a9r.getLsbD b).toNat : Int) else ((p.a10r.getLsbD b && p.a9r.getLsbD b).toNat : Int)) =
      (((maj32 p.a11 p.a10r p.a9r).getLsbD b).toNat : Int) := by
    rw [bv32_maj_getLsbD p.a11 p.a10r p.a9r b]; cases p.a11.getLsbD b <;> rfl
  have hmj_l : (if p.a11.getLsbD b then ((p.a10l.getLsbD b || p.a9l.getLsbD b).toNat : Int) else ((p.a10l.getLsbD b && p.a9l.getLsbD b).toNat : Int)) =
      (((maj32 p.a11 p.a10l p.a9l).getLsbD b).toNat : Int) := by
    rw [bv32_maj_getLsbD p.a11 p.a10l p.a9l b]; cases p.a11.getLsbD b <;> rfl
  dsimp only
  rw [hbe9r, hbe10r, hbw12r, hbce9, hbce10, hbcw, hcf_v, hcm_v, hch_r, hch_l, hmj_r, hmj_l, hf_eq, hm_eq]
  have hcf_n : ((2 * (-((((ch32 p.e11l e10l e9l).toNat % 2 ^ (b + 1) + p.rhs12.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) : Nat) : Int)) / 2) == 0) = cf (b + 1) := by
    dsimp only [cf]
    rcases (show ((ch32 p.e11l e10l e9l).toNat % 2 ^ (b + 1) + p.rhs12.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 0 ∨
                 ((ch32 p.e11l e10l e9l).toNat % 2 ^ (b + 1) + p.rhs12.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 1 by omega) with h0 | h0 <;> simp [h0]
  have hcm_n : ((2 * (-((((maj32 p.a11 p.a10l p.a9l).toNat % 2 ^ (b + 1) + p.rhsMaj.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) : Nat) : Int)) / 2) == 0) = cm (b + 1) := by
    dsimp only [cm]
    rcases (show ((maj32 p.a11 p.a10l p.a9l).toNat % 2 ^ (b + 1) + p.rhsMaj.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 0 ∨
                 ((maj32 p.a11 p.a10l p.a9l).toNat % 2 ^ (b + 1) + p.rhsMaj.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 1 by omega) with h0 | h0 <;> simp [h0]
  refine ⟨by omega, by omega, by omega, by omega, by rw [BitVec.getLsbD_xor], ?_⟩
  rw [hcf_n, hcm_n]

/-! ==========================================================================
    PART 2: Algebraic Analysis of `d13 != 0` Collapse in `K31-NAF5`
    ========================================================================== -/

def s0InvCols : List (BitVec 32) := [
  0x185744e9#32, 0x30ae89d2#32, 0x615d13a4#32, 0xdaed63a1#32,
  0x9cd03a8e#32, 0x08fdcc39#32, 0x11fb9872#32, 0x23f730e4#32,
  0x5fb92521#32, 0xbf724a42#32, 0x57ee6948#32, 0xafdcd290#32,
  0x76b358ec#32, 0xf531f531#32, 0xc36917ae#32, 0xb78f9679#32,
  0x4615d13e#32, 0x947ce695#32, 0x19a4740f#32, 0x2b1facf7#32,
  0x4e681d07#32, 0x84877ee7#32, 0x385344eb#32, 0x70a689d6#32,
  0xf91a5745#32, 0xc36917af#32, 0xb78f967b#32, 0x4615d13a#32,
  0x8c2ba274#32, 0x290afdcd#32, 0x4a42bf73#32, 0x94857ee6#32
]

def s0Inv32 (x : BitVec 32) : BitVec 32 :=
  (List.finRange 32).foldl (fun acc j =>
    acc ^^^ (if x.getLsbD j.val then s0InvCols.getD j.val 0#32 else 0#32)) 0#32

private theorem foldl_xor_acc (l : List (Fin 32)) (f : Fin 32 → BitVec 32) (init : BitVec 32) :
    l.foldl (fun acc j => acc ^^^ f j) init = init ^^^ l.foldl (fun acc j => acc ^^^ f j) 0#32 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init ^^^ f a), ih (0#32 ^^^ f a), BitVec.zero_xor, BitVec.xor_assoc]

private theorem s0Inv32_xor (x y : BitVec 32) : s0Inv32 (x ^^^ y) = s0Inv32 x ^^^ s0Inv32 y := by
  have hgen : ∀ l : List (Fin 32),
      l.foldl (fun acc j => acc ^^^ (if (x ^^^ y).getLsbD j.val then s0InvCols.getD j.val 0#32 else 0#32)) 0#32 =
      l.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then s0InvCols.getD j.val 0#32 else 0#32)) 0#32 ^^^
      l.foldl (fun acc j => acc ^^^ (if y.getLsbD j.val then s0InvCols.getD j.val 0#32 else 0#32)) 0#32 := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, BitVec.getLsbD_xor]
      have h_ft : ∀ u v w : BitVec 32, u ^^^ (v ^^^ w) = v ^^^ (u ^^^ w) := by
        intro u v w; rw [← BitVec.xor_assoc, BitVec.xor_comm u v, BitVec.xor_assoc]
      have h_tf : ∀ u v w : BitVec 32, u ^^^ (v ^^^ w) = (u ^^^ v) ^^^ w := by
        intro u v w; rw [BitVec.xor_assoc]
      have h_tt : ∀ u v w : BitVec 32, v ^^^ w = (u ^^^ v) ^^^ (u ^^^ w) := by
        intro u v w
        rw [BitVec.xor_assoc u v (u ^^^ w), h_ft v u w, ← BitVec.xor_assoc u u (v ^^^ w), BitVec.xor_self, BitVec.zero_xor]
      cases x.getLsbD a.val <;> cases y.getLsbD a.val <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
                   ↓reduceIte, Bool.false_eq_true, BitVec.zero_xor]
      · exact ih
      · rw [foldl_xor_acc t _ (s0InvCols.getD a.val 0#32),
            foldl_xor_acc t _ (s0InvCols.getD a.val 0#32), ih]
        exact h_ft _ _ _
      · rw [foldl_xor_acc t _ (s0InvCols.getD a.val 0#32),
            foldl_xor_acc t _ (s0InvCols.getD a.val 0#32), ih]
        exact h_tf _ _ _
      · rw [foldl_xor_acc t _ (s0InvCols.getD a.val 0#32),
            foldl_xor_acc t _ (s0InvCols.getD a.val 0#32), ih]
        exact h_tt _ _ _
  exact hgen (List.finRange 32)

private theorem s0Inv32_basis_32 :
    ∀ k : Fin 32, s0Inv32 (s0_32 (1#32 <<< k.val)) = 1#32 <<< k.val := by decide

private theorem foldl_basis_getLsbD_nodup (f : Nat → Bool) (i : Nat) (hi : i < 32) :
    ∀ l : List (Fin 32), l.Nodup →
      (l.foldl (fun acc j => acc ^^^ (if f j.val then 1#32 <<< j.val else 0#32)) 0#32).getLsbD i =
      if l.any (fun j => j.val == i) then f i else false := by
  intro l hnd; induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, foldl_xor_acc, BitVec.getLsbD_xor, ih hnd.2, List.any_cons]
    by_cases hai : a.val = i
    · have hno : t.any (fun j => j.val == i) = false := by
        cases hq : t.any (fun j => j.val == i)
        · rfl
        · rw [List.any_eq_true] at hq
          rcases hq with ⟨j, hj, hji⟩
          simp only [beq_iff_eq] at hji
          exact absurd (show a ∈ t from Fin.ext (hji.trans hai.symm) ▸ hj) hnd.1
      rw [hno, hai]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.false_eq_true, Bool.xor_false]
      cases f i
      · simp
      · simp only [↓reduceIte, BitVec.zero_xor]; rw [one_shl_getLsbD i i hi hi]; simp
    · have hne : (a.val == i) = false := by simp [hai]
      rw [hne, Bool.false_or]
      have h0 : (0#32 ^^^ (if f a.val then 1#32 <<< a.val else 0#32)).getLsbD i = false := by
        cases f a.val
        · simp
        · simp only [↓reduceIte, BitVec.zero_xor]; rw [one_shl_getLsbD a.val i a.isLt hi]; simp [Ne.symm hai]
      rw [h0, Bool.false_xor]

private theorem bv32_eq_basis_xor (x : BitVec 32) :
    x = (List.finRange 32).foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [foldl_basis_getLsbD_nodup x.getLsbD i hi (List.finRange 32) (List.nodup_finRange 32)]
  have hm : (List.finRange 32).any (fun j => j.val == i) = true := by
    rw [List.any_eq_true]; exact ⟨⟨i, hi⟩, List.mem_finRange _, by simp⟩
  simp [hm]

private theorem s0_32_basis_fold (x : BitVec 32) :
    ∀ l : List (Fin 32),
      s0_32 (l.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32) =
      l.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then s0_32 (1#32 <<< j.val) else 0#32)) 0#32 := by
  have h0 : s0_32 0#32 = 0#32 := by decide
  intro l; induction l with
  | nil => simp [h0]
  | cons a t ih =>
    calc s0_32 (List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32 (a :: t))
        = s0_32 ((if x.getLsbD a.val then 1#32 <<< a.val else 0#32) ^^^
                 List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32 t) := by
            rw [List.foldl_cons, foldl_xor_acc t, BitVec.zero_xor]
      _ = s0_32 (if x.getLsbD a.val then 1#32 <<< a.val else 0#32) ^^^
          List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then s0_32 (1#32 <<< j.val) else 0#32)) 0#32 t := by
            rw [s0_32_xor, ih]
      _ = (if x.getLsbD a.val then s0_32 (1#32 <<< a.val) else 0#32) ^^^
          List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then s0_32 (1#32 <<< j.val) else 0#32)) 0#32 t := by
            congr 1; cases x.getLsbD a.val <;> simp [h0]
      _ = List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then s0_32 (1#32 <<< j.val) else 0#32)) 0#32 (a :: t) := by
            exact (by rw [List.foldl_cons, foldl_xor_acc t, BitVec.zero_xor] : _ = _).symm

private theorem s0Inv32_basis_fold (x : BitVec 32) :
    ∀ l : List (Fin 32),
      s0Inv32 (l.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then s0_32 (1#32 <<< j.val) else 0#32)) 0#32) =
      l.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32 := by
  have h0 : s0Inv32 0#32 = 0#32 := by decide
  intro l; induction l with
  | nil => simp [h0]
  | cons a t ih =>
    calc s0Inv32 (List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then s0_32 (1#32 <<< j.val) else 0#32)) 0#32 (a :: t))
        = s0Inv32 ((if x.getLsbD a.val then s0_32 (1#32 <<< a.val) else 0#32) ^^^
                   List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then s0_32 (1#32 <<< j.val) else 0#32)) 0#32 t) := by
            rw [List.foldl_cons, foldl_xor_acc t, BitVec.zero_xor]
      _ = s0Inv32 (if x.getLsbD a.val then s0_32 (1#32 <<< a.val) else 0#32) ^^^
          List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32 t := by
            rw [s0Inv32_xor, ih]
      _ = (if x.getLsbD a.val then 1#32 <<< a.val else 0#32) ^^^
          List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32 t := by
            congr 1; cases x.getLsbD a.val <;> simp [h0, s0Inv32_basis_32 a]
      _ = List.foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32 (a :: t) := by
            exact (by rw [List.foldl_cons, foldl_xor_acc t, BitVec.zero_xor] : _ = _).symm

theorem s0_32_inv_left (x : BitVec 32) : s0Inv32 (s0_32 x) = x := by
  calc s0Inv32 (s0_32 x)
      = s0Inv32 (s0_32 ((List.finRange 32).foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32)) := by
          rw [← bv32_eq_basis_xor x]
    _ = (List.finRange 32).foldl (fun acc j => acc ^^^ (if x.getLsbD j.val then 1#32 <<< j.val else 0#32)) 0#32 := by
          rw [s0_32_basis_fold, s0Inv32_basis_fold]
    _ = x := (bv32_eq_basis_xor x).symm

theorem s0_32_injective {x y : BitVec 32} (h : s0_32 x = s0_32 y) : x = y := by
  have := congrArg s0Inv32 h
  rwa [s0_32_inv_left, s0_32_inv_left] at this

theorem s0_32_eq_zero_iff (x : BitVec 32) : s0_32 x = 0#32 ↔ x = 0#32 := by
  constructor
  · intro h; exact s0_32_injective (by rw [h]; decide)
  · intro h; rw [h]; decide

theorem k31_dW20_eq_dW13
    (wL18 wR18 wL13 wR13 wL5 wR5 wL4 wR4 : BitVec 32)
    (h18 : wR18 = wL18) (h5 : wR5 = wL5) (h4 : wR4 = wL4) :
    msgSchedStep wR18 wR13 wR5 wR4 - msgSchedStep wL18 wL13 wL5 wL4 = wR13 - wL13 := by
  unfold msgSchedStep
  rw [h18, h5, h4]
  simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib]
  have hcancel : ∀ a b c d e : BitVec 32,
      (a + b + c + d) + (-a + -e + -c + -d) = b + -e := by
    intro a b c d e
    have h1 : (a + b + c + d) = b + (a + c + d) := by
      rw [BitVec.add_assoc a b c, BitVec.add_comm b c, ← BitVec.add_assoc a c b,
          BitVec.add_assoc (a + c) b d, BitVec.add_comm b d, ← BitVec.add_assoc (a + c) d b,
          BitVec.add_comm (a + c + d) b]
    have h2 : (-a + -e + -c + -d) = -e + -(a + c + d) := by
      rw [bv32_neg_add_distrib, bv32_neg_add_distrib,
          BitVec.add_assoc (-a) (-e) (-c), BitVec.add_comm (-e) (-c),
          ← BitVec.add_assoc (-a) (-c) (-e), BitVec.add_assoc (-a + -c) (-e) (-d),
          BitVec.add_comm (-e) (-d), ← BitVec.add_assoc (-a + -c) (-d) (-e),
          BitVec.add_comm (-a + -c + -d) (-e)]
    rw [h1, h2, BitVec.add_assoc b, ← BitVec.add_assoc (a + c + d) (-e),
        BitVec.add_comm (a + c + d) (-e), BitVec.add_assoc (-e), bv32_add_neg,
        BitVec.add_zero]
  exact hcancel _ _ _ _ _

theorem k31_dW13_ne_zero_unsat_under_dW20_zero
    (wL18 wR18 wL13 wR13 wL5 wR5 wL4 wR4 : BitVec 32)
    (h18 : wR18 = wL18) (h5 : wR5 = wL5) (h4 : wR4 = wL4)
    (h20 : msgSchedStep wR18 wR13 wR5 wR4 - msgSchedStep wL18 wL13 wL5 wL4 = 0#32)
    (h13 : wR13 - wL13 ≠ 0#32) : False := by
  rw [k31_dW20_eq_dW13 wL18 wR18 wL13 wR13 wL5 wR5 wL4 wR4 h18 h5 h4] at h20
  exact h13 h20

private theorem bv32_sub4_rearr (a1 a2 a3 a4 b1 b2 b3 b4 : BitVec 32) (h2 : a2 = b2) :
    (a1 + a2 + a3 + a4) - (b1 + b2 + b3 + b4) = (a3 - b3) + ((a4 - b4) + (a1 - b1)) := by
  subst h2
  have h1 : ∀ u v w z : BitVec 32, (u + v + w + z) = w + z + u + v := by
    intro u v w z
    calc u + v + w + z = (u + v) + (w + z) := by rw [BitVec.add_assoc]
      _ = (w + z) + (u + v) := BitVec.add_comm _ _
      _ = w + z + u + v := by rw [← BitVec.add_assoc]
  rw [h1 a1 a2 a3 a4, h1 b1 a2 b3 b4]
  simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib]
  calc (a3 + a4 + a1 + a2) + (-b3 + -b4 + -b1 + -a2)
      = (a3 + a4 + a1) + (a2 + (-b3 + -b4 + -b1)) + -a2 := by
          rw [BitVec.add_assoc (a3 + a4 + a1) a2, ← BitVec.add_assoc a2 (-b3 + -b4 + -b1) (-a2),
              ← BitVec.add_assoc (a3 + a4 + a1)]
    _ = (a3 + a4 + a1) + (-b3 + -b4 + -b1) := by
          rw [BitVec.add_comm a2 (-b3 + -b4 + -b1), ← BitVec.add_assoc (a3 + a4 + a1),
              BitVec.add_assoc ((a3 + a4 + a1) + (-b3 + -b4 + -b1)), bv32_add_neg, BitVec.add_zero]
    _ = (a3 + -b3) + ((a4 + -b4) + (a1 + -b1)) := by
          rw [BitVec.add_assoc a3 a4 a1, BitVec.add_assoc (-b3) (-b4) (-b1)]
          rw [BitVec.add_assoc a3 (a4 + a1), ← BitVec.add_assoc (a4 + a1) (-b3),
              BitVec.add_comm (a4 + a1) (-b3), BitVec.add_assoc (-b3), ← BitVec.add_assoc a3]
          congr 1
          rw [BitVec.add_assoc a4 a1, ← BitVec.add_assoc a1 (-b4),
              BitVec.add_comm a1 (-b4), BitVec.add_assoc (-b4), ← BitVec.add_assoc a4]

theorem k31_dW28_eq_ds0_w13_plus_gap
    (wL26 wR26 wL21 wR21 wL13 wR13 wL12 wR12 : BitVec 32)
    (h21 : wR21 = wL21) :
    msgSchedStep wR26 wR21 wR13 wR12 - msgSchedStep wL26 wL21 wL13 wL12 =
    (s0_32 wR13 - s0_32 wL13) + ((wR12 - wL12) + (s1_32 wR26 - s1_32 wL26)) := by
  exact bv32_sub4_rearr _ _ _ _ _ _ _ _ h21

theorem k31_dW28_zero_kills_dW13_when_dW12_balanced
    (wL26 wR26 wL21 wR21 wL13 wR13 wL12 wR12 : BitVec 32)
    (h21 : wR21 = wL21)
    (h28 : msgSchedStep wR26 wR21 wR13 wR12 - msgSchedStep wL26 wL21 wL13 wL12 = 0#32)
    (hbal : (wR12 - wL12) + (s1_32 wR26 - s1_32 wL26) = 0#32) :
    wR13 = wL13 := by
  rw [k31_dW28_eq_ds0_w13_plus_gap wL26 wR26 wL21 wR21 wL13 wR13 wL12 wR12 h21, hbal, BitVec.add_zero] at h28
  exact s0_32_injective ((bv32_sub_eq_zero_iff _ _).mp h28)

theorem ds1_flip_bit31_mod_4096 (w : BitVec 32) :
    ((s1_32 (w ^^^ H32) - s1_32 w) &&& 0xfff#32) = 0#32 := by
  have h1 := dW12_eq_3term_sum w
  unfold dW12OfW17 at h1
  have hneg : s1_32 (w ^^^ H32) - s1_32 w = 0#32 - (
      (if (s1_32 w).getLsbD 12 then (1#32 <<< 12) else 0#32 - (1#32 <<< 12)) +
      (if (s1_32 w).getLsbD 14 then (1#32 <<< 14) else 0#32 - (1#32 <<< 14)) +
      (if (s1_32 w).getLsbD 21 then (1#32 <<< 21) else 0#32 - (1#32 <<< 21))) := by
    rw [← h1]
    simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_neg]
  rw [hneg]
  cases (s1_32 w).getLsbD 12 <;> cases (s1_32 w).getLsbD 14 <;> cases (s1_32 w).getLsbD 21 <;> decide

theorem k31_dW28_zero_forces_ds0_w13_mod_4096
    (wL26 wL17 wL21 wR21 wL13 wR13 wL12 wR12 : BitVec 32)
    (h21 : wR21 = wL21)
    (h12 : wR12 - wL12 = dW12OfW17 wL17)
    (h28 : msgSchedStep (wL26 ^^^ H32) wR21 wR13 wR12 - msgSchedStep wL26 wL21 wL13 wL12 = 0#32) :
    ((s0_32 wR13 - s0_32 wL13) &&& 0xfff#32) = 0#32 := by
  rw [k31_dW28_eq_ds0_w13_plus_gap wL26 (wL26 ^^^ H32) wL21 wR21 wL13 wR13 wL12 wR12 h21, h12] at h28
  have heq : s0_32 wR13 - s0_32 wL13 = 0#32 - (dW12OfW17 wL17 + (s1_32 (wL26 ^^^ H32) - s1_32 wL26)) := by
    have := (bv32_add_sub_cancel_iff (dW12OfW17 wL17 + (s1_32 (wL26 ^^^ H32) - s1_32 wL26))
              (s0_32 wR13 - s0_32 wL13) 0#32).mp (by rwa [BitVec.add_comm])
    exact this
  have hmod12_zero : ∀ x : BitVec 32, (x &&& 0xfff#32) = 0#32 ↔ x.toNat % 4096 = 0 := by
    intro x
    have h4096 : (0xfff#32 : BitVec 32).toNat = 2 ^ 12 - 1 := by decide
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, h4096, Nat.and_two_pow_sub_one_eq_mod] at this
      simpa using this
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, h4096, Nat.and_two_pow_sub_one_eq_mod]
      simpa using h
  rw [heq, hmod12_zero]
  have ha := (hmod12_zero (s1_32 (wL17 ^^^ H32) - s1_32 wL17)).mp (ds1_flip_bit31_mod_4096 wL17)
  have hb := (hmod12_zero (s1_32 (wL26 ^^^ H32) - s1_32 wL26)).mp (ds1_flip_bit31_mod_4096 wL26)
  have hadd_mod : ∀ a b : BitVec 32, a.toNat % 4096 = 0 → b.toNat % 4096 = 0 →
      (a + b).toNat % 4096 = 0 := by
    intro a b ha1 hb1
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (show 4096 ∣ 2 ^ 32 by decide), Nat.add_mod, ha1, hb1]
  have hsub_mod : ∀ a b : BitVec 32, a.toNat % 4096 = 0 → b.toNat % 4096 = 0 →
      (a - b).toNat % 4096 = 0 := by
    intro a b ha1 hb1
    have hmod_eq : (a - b).toNat % 4096 = (2 ^ 32 - b.toNat + a.toNat) % 4096 := by
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (show 4096 ∣ 2 ^ 32 by decide)]
    rw [hmod_eq]
    have hbl := b.isLt
    have hdiv : 2 ^ 32 = 4096 * 1048576 := by decide
    omega
  have hd : (dW12OfW17 wL17).toNat % 4096 = 0 :=
    hsub_mod 0#32 (s1_32 (wL17 ^^^ H32) - s1_32 wL17) (by decide) ha
  exact hsub_mod 0#32 (dW12OfW17 wL17 + (s1_32 (wL26 ^^^ H32) - s1_32 wL26)) (by decide)
    (hadd_mod _ _ hd hb)

theorem k31_r13_d13_coupling
    (e13l e13r a9l a9r e12l e12r e11l e11r e10l e10r w13l w13r k13 : BitVec 32)
    (hL : e13l = a9l + S1_32 e12l + ch32 e12l e11l e10l + k13 + w13l)
    (hR : e13r = a9r + S1_32 e12r + ch32 e12r e11r e10r + k13 + w13r) :
    ch32 e12r e11r e10r - ch32 e12l e11l e10l =
    ((e13r - e13l) - (a9r - a9l) - (S1_32 e12r - S1_32 e12l)) - (w13r - w13l) := by
  have hsub_add : ∀ x y z : BitVec 32, x - y - z = x + (-y + -z) := by
    intro x y z; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hpair : ∀ x y k : BitVec 32, (x + k) - (y + k) = x - y := by
    intro x y k
    simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib]
    rw [BitVec.add_assoc x k, ← BitVec.add_assoc k (-y), BitVec.add_comm k (-y),
        BitVec.add_assoc (-y) k (-k), bv32_add_neg, BitVec.add_zero]
  have h1 : ∀ a b c k w : BitVec 32, a + b + c + k + w = (a + b + c + w) + k := by
    intro a b c k w
    rw [BitVec.add_assoc (a + b + c) k w, BitVec.add_comm k w, ← BitVec.add_assoc]
  have hdiff : e13r - e13l =
      (a9r - a9l) + (S1_32 e12r - S1_32 e12l) +
      (ch32 e12r e11r e10r - ch32 e12l e11l e10l) + (w13r - w13l) := by
    rw [hL, hR, h1 a9r, h1 a9l, hpair]
    simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib]
    calc (a9r + S1_32 e12r + ch32 e12r e11r e10r + w13r) +
          (-a9l + -S1_32 e12l + -ch32 e12l e11l e10l + -w13l)
        = ((a9r + S1_32 e12r + ch32 e12r e11r e10r) + (-a9l + -S1_32 e12l + -ch32 e12l e11l e10l)) +
            (w13r + -w13l) := by
            rw [BitVec.add_assoc (a9r + S1_32 e12r + ch32 e12r e11r e10r) w13r,
                ← BitVec.add_assoc w13r (-a9l + -S1_32 e12l + -ch32 e12l e11l e10l),
                BitVec.add_comm w13r (-a9l + -S1_32 e12l + -ch32 e12l e11l e10l),
                BitVec.add_assoc (-a9l + -S1_32 e12l + -ch32 e12l e11l e10l) w13r,
                ← BitVec.add_assoc]
      _ = (((a9r + S1_32 e12r) + (-a9l + -S1_32 e12l)) +
            (ch32 e12r e11r e10r + -ch32 e12l e11l e10l)) + (w13r + -w13l) := by
            congr 1
            rw [BitVec.add_assoc (a9r + S1_32 e12r) (ch32 e12r e11r e10r),
                ← BitVec.add_assoc (ch32 e12r e11r e10r) (-a9l + -S1_32 e12l),
                BitVec.add_comm (ch32 e12r e11r e10r) (-a9l + -S1_32 e12l),
                BitVec.add_assoc (-a9l + -S1_32 e12l) (ch32 e12r e11r e10r),
                ← BitVec.add_assoc]
      _ = ((a9r + -a9l) + (S1_32 e12r + -S1_32 e12l) +
            (ch32 e12r e11r e10r + -ch32 e12l e11l e10l)) + (w13r + -w13l) := by
            congr 2
            rw [BitVec.add_assoc a9r (S1_32 e12r),
                ← BitVec.add_assoc (S1_32 e12r) (-a9l),
                BitVec.add_comm (S1_32 e12r) (-a9l),
                BitVec.add_assoc (-a9l) (S1_32 e12r),
                ← BitVec.add_assoc a9r (-a9l)]
  have s1 : (a9r - a9l) + (S1_32 e12r - S1_32 e12l) +
      (ch32 e12r e11r e10r - ch32 e12l e11l e10l) = (e13r - e13l) - (w13r - w13l) := by
    rw [hdiff, BitVec.add_sub_cancel]
  have s2 : (S1_32 e12r - S1_32 e12l) + (ch32 e12r e11r e10r - ch32 e12l e11l e10l) =
      (e13r - e13l) - (w13r - w13l) - (a9r - a9l) := by
    rw [← s1, BitVec.add_assoc (a9r - a9l), BitVec.add_comm (a9r - a9l), BitVec.add_sub_cancel]
  have s3 : ch32 e12r e11r e10r - ch32 e12l e11l e10l =
      (e13r - e13l) - (w13r - w13l) - (a9r - a9l) - (S1_32 e12r - S1_32 e12l) := by
    rw [← s2, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [s3]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc (e13r + -e13l) (-(w13r + -w13l)),
      BitVec.add_comm (-(w13r + -w13l)) (-(a9r + -a9l)),
      ← BitVec.add_assoc (e13r + -e13l),
      BitVec.add_assoc (e13r + -e13l + -(a9r + -a9l)) (-(w13r + -w13l)),
      BitVec.add_comm (-(w13r + -w13l)) (-(S1_32 e12r + -S1_32 e12l)),
      ← BitVec.add_assoc]

/-! ==========================================================================
    PART 3: End-to-End 0-FN Composition (`F3_r13 ∧ F2_plus ∧ F1 ∧ MITM4`)
    ========================================================================== -/

theorem f1_parity_lock_b25_sound
    (e9l e9r e8l e7 dE9 dE10 : BitVec 32)
    (he9  : e9l + dE9 = e9r)
    (hctz : (dE9 &&& 0x7f#32) = 0x40#32)
    (hr10 : dE10 = (ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7) + (S1_32 e9r - S1_32 e9l) + H32) :
    dE10.getLsbD 0 = !Bool.xor ((e9l ^^^ e9r).getLsbD 11) ((e9l ^^^ e9r).getLsbD 25) := by
  have hd_mod : dE9.toNat % 128 = 64 := by
    have := congrArg BitVec.toNat hctz
    rw [BitVec.toNat_and, show (0x7f#32 : BitVec 32).toNat = 2 ^ 7 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  have hsum128 : (e9l.toNat + 64) % 128 = e9r.toNat % 128 := by
    have := congrArg (fun v => v.toNat % 128) he9
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (show 128 ∣ 2 ^ 32 by decide)] at this
    rw [Nat.add_mod, hd_mod] at this
    simpa [Nat.add_mod, show (64 : Nat) % 128 = 64 by decide] using this
  have hlo0 : e9r.getLsbD 0 = e9l.getLsbD 0 := by
    have := congrArg (· % 2) hsum128
    have hb0l := bv32_getLsbD_toNat e9l 0 (by decide)
    have hb0r := bv32_getLsbD_toNat e9r 0 (by decide)
    simp only [Nat.pow_zero, Nat.div_one] at hb0l hb0r
    cases hl : e9l.getLsbD 0 <;> cases hr : e9r.getLsbD 0 <;> simp_all <;> omega
  have hlo6 : (e9l ^^^ e9r).getLsbD 6 = true := by
    have hb6l := bv32_getLsbD_toNat e9l 6 (by decide)
    have hb6r := bv32_getLsbD_toNat e9r 6 (by decide)
    rw [show (2 : Nat) ^ 6 = 64 by decide] at hb6l hb6r
    have hlq : e9l.toNat / 64 % 2 = e9l.toNat % 128 / 64 := by
      rw [show (128 : Nat) = 64 * 2 by decide, Nat.mod_mul_right_div_self]
    have hrq : e9r.toNat / 64 % 2 = e9r.toNat % 128 / 64 := by
      rw [show (128 : Nat) = 64 * 2 by decide, Nat.mod_mul_right_div_self]
    have hsum_m : (e9l.toNat % 128 + 64) % 128 = e9r.toNat % 128 := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]; exact hsum128
    rw [hlq] at hb6l; rw [hrq] at hb6r
    rw [BitVec.getLsbD_xor]
    have hml := Nat.mod_lt e9l.toNat (by decide : 0 < 128)
    have hmr := Nat.mod_lt e9r.toNat (by decide : 0 < 128)
    have hdm_l := Nat.div_add_mod (e9l.toNat % 128) 64
    have hdm_r := Nat.div_add_mod (e9r.toNat % 128) 64
    have hne : e9l.toNat % 128 / 64 ≠ e9r.toNat % 128 / 64 := by omega
    rw [← hb6l, ← hb6r] at hne
    cases hl : e9l.getLsbD 6 <;> cases hr : e9r.getLsbD 6 <;> rw [hl, hr] at hne <;> simp_all
  have hbit0_add : ∀ a b : BitVec 32, (a + b).getLsbD 0 = Bool.xor (a.getLsbD 0) (b.getLsbD 0) := by
    intro a b
    have h0 := (bv32_add_carry_step a b (a + b) rfl 0 (by decide)).1
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.zero_div] at h0
    have h0m := congrArg (· % 2) h0
    cases ha : a.getLsbD 0 <;> cases hb : b.getLsbD 0 <;> cases hc : (a + b).getLsbD 0 <;>
      rw [ha, hb, hc] at h0m <;> simp at h0m ⊢
  have hbit0_sub : ∀ a b : BitVec 32, (a - b).getLsbD 0 = Bool.xor (a.getLsbD 0) (b.getLsbD 0) := by
    intro a b
    have hadd : b + (a - b) = a := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have := congrArg (fun v => v.getLsbD 0) hadd
    rw [hbit0_add] at this
    cases hb : b.getLsbD 0 <;> cases hr : (a - b).getLsbD 0 <;> cases ha : a.getLsbD 0 <;>
      rw [hb, hr, ha] at this <;> cases this <;> rfl
  have hch0 : (ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7).getLsbD 0 = false := by
    rw [hbit0_sub, bv32_ch_getLsbD _ _ _ 0 (by decide), bv32_ch_getLsbD _ _ _ 0 (by decide), hlo0]
    cases e9l.getLsbD 0
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_xor, H32_getLsbD 0 (by decide)]; simp
  have hs1_0 : (S1_32 e9r - S1_32 e9l).getLsbD 0 =
      Bool.xor ((e9l ^^^ e9r).getLsbD 6)
        (Bool.xor ((e9l ^^^ e9r).getLsbD 11) ((e9l ^^^ e9r).getLsbD 25)) := by
    rw [hbit0_sub]
    unfold S1_32
    simp only [BitVec.getLsbD_xor]
    rw [rotr32_getLsbD e9r 6 0 (by decide) (by decide), rotr32_getLsbD e9r 11 0 (by decide) (by decide),
        rotr32_getLsbD e9r 25 0 (by decide) (by decide), rotr32_getLsbD e9l 6 0 (by decide) (by decide),
        rotr32_getLsbD e9l 11 0 (by decide) (by decide), rotr32_getLsbD e9l 25 0 (by decide) (by decide)]
    cases e9l.getLsbD 6 <;> cases e9r.getLsbD 6 <;>
      cases e9l.getLsbD 11 <;> cases e9r.getLsbD 11 <;>
      cases e9l.getLsbD 25 <;> cases e9r.getLsbD 25 <;> rfl
  rw [hr10, hbit0_add, hbit0_add, hch0, hs1_0, hlo6, H32_getLsbD 0 (by decide)]
  cases (e9l ^^^ e9r).getLsbD 11 <;> cases (e9l ^^^ e9r).getLsbD 25 <;> rfl

def dp6B10Step (k : Nat) (de10k rk e9lk e9rk : Bool) (c br10 nc nbr10 dk : Int) : Prop :=
  let hk : Int := if k == 31 then 1 else 0
  let t : Int := (de10k.toNat : Int) + dk - hk + c
  (t % 2 = (rk.toNat : Int)) ∧
  nc = (t - (rk.toNat : Int)) / 2 ∧
  (k < 31 → nc = -1 ∨ nc = 0 ∨ nc = 1) ∧
  (if k < 31 then
    (if e9lk == e9rk then br10 = rk.toNat ∧ nbr10 = br10
     else if br10 = rk.toNat then nbr10 = br10
     else nbr10 = 0 ∨ nbr10 = 1)
   else
    (e9lk == false && e9rk == false → br10 = rk.toNat) ∧
    (e9lk == true  && e9rk == true  → br10 ≠ rk.toNat))

def dp6B10Valid (pm : Nat → Nat → Prop) (dE10 : BitVec 32) (c9 : Nat) : Prop :=
  ∃ (c br10 dk : Nat → Int) (rk : Nat → Bool),
    c 0 = 0 ∧ br10 0 = 0 ∧
    ∀ k, k < 32 →
      (c k = -1 ∨ c k = 0 ∨ c k = 1) ∧
      (br10 k = 0 ∨ br10 k = 1) ∧
      (k < c9 → rk k = false) ∧
      (∃ l1 r1 l2 r2 l3 r3 : Bool,
        pm ((k + 6) % 32) (l1.toNat * 2 + r1.toNat) ∧
        pm ((k + 11) % 32) (l2.toNat * 2 + r2.toNat) ∧
        pm ((k + 25) % 32) (l3.toNat * 2 + r3.toNat) ∧
        dk k = ((Bool.xor (Bool.xor l1 l2) l3).toNat : Int) -
               ((Bool.xor (Bool.xor r1 r2) r3).toNat : Int)) ∧
      (∃ lk rk_e9 : Bool,
        pm k (lk.toNat * 2 + rk_e9.toNat) ∧
        dp6B10Step k (dE10.getLsbD k) (rk k) lk rk_e9 (c k) (br10 k) (c (k + 1)) (br10 (k + 1)) (dk k))

private theorem s1_getLsbD (e : BitVec 32) (k : Nat) (hk : k < 32) :
    (S1_32 e).getLsbD k =
      Bool.xor (Bool.xor (e.getLsbD ((k + 6) % 32)) (e.getLsbD ((k + 11) % 32)))
               (e.getLsbD ((k + 25) % 32)) := by
  unfold S1_32
  simp only [BitVec.getLsbD_xor]
  rw [rotr32_getLsbD e 6 k (by decide) hk, rotr32_getLsbD e 11 k (by decide) hk,
      rotr32_getLsbD e 25 k (by decide) hk]

private theorem bv32_signed_carry_step (dE10 s1l s1r rhs10 : BitVec 32)
    (heq : dE10 + (s1l - s1r) - H32 = rhs10) :
    ∃ c : Nat → Int,
      c 0 = 0 ∧
      (∀ j, j < 32 → c j = -1 ∨ c j = 0 ∨ c j = 1) ∧
      (∀ j, j < 32 →
        ((dE10.getLsbD j).toNat : Int) +
        (((s1l.getLsbD j).toNat : Int) - ((s1r.getLsbD j).toNat : Int)) -
        ((if j == 31 then 1 else 0 : Nat) : Int) + c j =
        ((rhs10.getLsbD j).toNat : Int) + 2 * c (j + 1)) := by
  -- Express as clean two-addition identity: (dE10 + s1l) = (rhs10 + s1r) + H32
  have hpos_eq : dE10 + s1l = (rhs10 + s1r) + H32 := by
    have h1 : dE10 + s1l - (s1r + H32) = rhs10 := by
      rw [← heq, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
          bv32_neg_add_distrib, BitVec.add_assoc dE10 s1l, BitVec.add_assoc,
          ← BitVec.add_assoc s1l (-s1r) (-H32)]
    have h2 : (s1r + H32) + rhs10 = dE10 + s1l := by
      rw [← h1, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← h2, BitVec.add_assoc, BitVec.add_comm H32 rhs10, ← BitVec.add_assoc, BitVec.add_comm s1r rhs10]
  let c1 : Nat → Nat := fun j => (dE10.toNat % 2 ^ j + s1l.toNat % 2 ^ j) / 2 ^ j
  let c2 : Nat → Nat := fun j => (rhs10.toNat % 2 ^ j + s1r.toNat % 2 ^ j) / 2 ^ j
  let c3 : Nat → Nat := fun j => ((rhs10 + s1r).toNat % 2 ^ j + H32.toNat % 2 ^ j) / 2 ^ j
  refine ⟨fun j => (c1 j : Int) - (c2 j : Int) - (c3 j : Int), by simp [c1, c2, c3], ?_, ?_⟩
  · intro j hj
    have h1 := bv32_add_carry_step dE10 s1l (dE10 + s1l) rfl j hj
    have h2 := bv32_add_carry_step rhs10 s1r (rhs10 + s1r) rfl j hj
    have h3 := bv32_add_carry_step (rhs10 + s1r) H32 (dE10 + s1l) hpos_eq.symm j hj
    have hc3_zero : c3 j = 0 := by
      dsimp only [c3]
      have hh0 : H32.toNat % 2 ^ j = 0 := by
        rw [show H32.toNat = 2 ^ 31 by decide]
        exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
      rw [hh0, Nat.add_zero]
      exact Nat.div_eq_of_lt (Nat.mod_lt _ (two_pow_pos j))
    have h1_c : c1 j ≤ 1 := h1.2.1
    have h2_c : c2 j ≤ 1 := h2.2.1
    have h3_c : c3 j = 0 := hc3_zero
    dsimp only
    rw [h3_c]
    rcases (show c1 j = 0 ∨ c1 j = 1 by omega) with ha | ha <;>
      rcases (show c2 j = 0 ∨ c2 j = 1 by omega) with hb | hb <;>
      simp [ha, hb]
  · intro j hj
    have h1 := bv32_add_carry_step dE10 s1l (dE10 + s1l) rfl j hj
    have h2 := bv32_add_carry_step rhs10 s1r (rhs10 + s1r) rfl j hj
    have h3 := bv32_add_carry_step (rhs10 + s1r) H32 (dE10 + s1l) hpos_eq.symm j hj
    rw [H32_getLsbD j hj] at h3
    dsimp only [c1, c2, c3] at h1 h2 h3 ⊢
    have hhb : ((j == 31).toNat : Int) = ((if j == 31 then 1 else 0 : Nat) : Int) := by
      cases (j == 31) <;> rfl
    have hc3_lo : j < 31 → c3 j = 0 := by
      intro hj31
      dsimp only [c3]
      have hh0 : H32.toNat % 2 ^ j = 0 := by
        rw [show H32.toNat = 2 ^ 31 by decide]
        exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
      rw [hh0, Nat.add_zero]
      exact Nat.div_eq_of_lt (Nat.mod_lt _ (two_pow_pos j))
    omega

private theorem dp6_step_b_aux (el er e8v e7v rrv : Bool) (bk bk1 : Int)
    (heq : ((if er then e8v.toNat else e7v.toNat : Nat) : Int) -
      ((if el then e8v.toNat else e7v.toNat : Nat) : Int) - (rrv.toNat : Int) - bk = -2 * bk1)
    (hb0 : bk = 0 ∨ bk = 1) (hb1 : bk1 = 0 ∨ bk1 = 1) :
    (if el == er then bk = (rrv.toNat : Int) ∧ bk1 = bk
     else if bk = (rrv.toNat : Int) then bk1 = bk
     else bk1 = 0 ∨ bk1 = 1) := by
  have h01 : ∀ b : Bool, (b.toNat : Int) = 0 ∨ (b.toNat : Int) = 1 := fun b => by cases b <;> simp
  cases el <;> cases er
  · change bk = (rrv.toNat : Int) ∧ bk1 = bk
    have := h01 e7v; have := h01 rrv; omega
  · change (if bk = (rrv.toNat : Int) then bk1 = bk else bk1 = 0 ∨ bk1 = 1)
    simp only [Bool.false_eq_true, ↓reduceIte] at heq
    split
    · have := h01 e8v; have := h01 e7v; have := h01 rrv; omega
    · exact hb1
  · change (if bk = (rrv.toNat : Int) then bk1 = bk else bk1 = 0 ∨ bk1 = 1)
    simp only [Bool.false_eq_true, ↓reduceIte] at heq
    split
    · have := h01 e8v; have := h01 e7v; have := h01 rrv; omega
    · exact hb1
  · change bk = (rrv.toNat : Int) ∧ bk1 = bk
    have := h01 e8v; have := h01 rrv; omega

private theorem dp6_step31_0_aux (e7v rrv : Bool) (bk bk1 : Int)
    (hb0 : bk = 0 ∨ bk = 1) (hb1 : bk1 = 0 ∨ bk1 = 1)
    (heq : (e7v.toNat : Int) - (e7v.toNat : Int) - (rrv.toNat : Int) - bk = -2 * bk1) :
    bk = (rrv.toNat : Int) := by
  cases rrv <;> cases e7v <;> simp only [Bool.toNat_false, Bool.toNat_true] at heq ⊢ <;> omega

private theorem dp6_step31_1_aux (e8v rrv : Bool) (bk bk1 : Int)
    (hb0 : bk = 0 ∨ bk = 1) (hb1 : bk1 = 0 ∨ bk1 = 1)
    (heq : ((!e8v).toNat : Int) - (e8v.toNat : Int) - (rrv.toNat : Int) - bk = -2 * bk1) :
    bk ≠ (rrv.toNat : Int) := by
  have _ := hb0; have _ := hb1
  cases e8v <;> cases rrv <;>
    simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] at heq ⊢ <;> omega

private theorem f3_b31_aux (ar al r0 d9 : Bool) (c0 c1 : Int)
    (hc0 : c0 = -1 ∨ c0 = 0) (hc1 : c1 = -1 ∨ c1 = 0)
    (heq : (ar.toNat : Int) - (al.toNat : Int) - ((Bool.xor r0 d9).toNat : Int) + c0 = 2 * c1) :
    Bool.xor r0 (((ar.toNat : Int) - (al.toNat : Int) + c0) % 2 == 1) = d9 := by
  have _ := hc0; have _ := hc1
  have hm : ((ar.toNat : Int) - (al.toNat : Int) + c0) % 2 = (Bool.xor r0 d9).toNat := by
    cases h : Bool.xor r0 d9 <;> rw [h] at heq <;> simp only [Bool.toNat_false, Bool.toNat_true] at heq ⊢ <;> omega
  rw [hm]
  cases r0 <;> cases d9 <;> decide

private theorem mitm4_bw_aux (ar al rr : Bool) (c0 c1 : Nat)
    (h0 : c0 ≤ 1) (h1 : c1 ≤ 1)
    (heq : (ar.toNat : Int) - (al.toNat : Int) - (rr.toNat : Int) - (c0 : Int) = -2 * (c1 : Int)) :
    (((ar.toNat : Int) - (al.toNat : Int) - (c0 : Int)) % 2 = (rr.toNat : Int)) ∧
    ((c1 == 1) = decide ((ar.toNat : Int) - (al.toNat : Int) - (c0 : Int) < 0)) := by
  have hrr : (rr.toNat : Int) = 0 ∨ (rr.toNat : Int) = 1 := by cases rr <;> simp
  have ha : (ar.toNat : Int) = 0 ∨ (ar.toNat : Int) = 1 := by cases ar <;> simp
  have hl : (al.toNat : Int) = 0 ∨ (al.toNat : Int) = 1 := by cases al <;> simp
  refine ⟨by omega, ?_⟩
  rcases le1_cases c1 h1 with rfl | rfl
  · exact (decide_eq_false (by omega)).symm
  · exact (decide_eq_true (by omega)).symm

theorem dp6_b10_sound_zero_fn (pm : Nat → Nat → Prop)
    (e9l e9r e8l e7 dE9 dE10 rhs10 : BitVec 32) (c9 : Nat)
    (hc9_le : c9 ≤ 31)
    (hpm    : ∀ k, k < 32 → pm k ((e9l.getLsbD k).toNat * 2 + (e9r.getLsbD k).toNat))
    (he9    : e9l + dE9 = e9r)
    (hc9    : ∀ k, k < c9 → k < 31 → dE9.getLsbD k = false)
    (hr10_d : dE10 + (S1_32 e9l - S1_32 e9r) - H32 = rhs10)
    (hr10_c : ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7 = rhs10) :
    dp6B10Valid pm dE10 c9 := by
  rcases bv32_signed_carry_step dE10 (S1_32 e9l) (S1_32 e9r) rhs10 hr10_d with ⟨c, hc0, hcrng, hceq⟩
  let br10 : Nat → Int := fun k => (((ch32 e9l e8l e7).toNat % 2 ^ k + rhs10.toNat % 2 ^ k) / 2 ^ k : Nat)
  let dk : Nat → Int := fun k => ((S1_32 e9l).getLsbD k).toNat - ((S1_32 e9r).getLsbD k).toNat
  let rk : Nat → Bool := fun k => rhs10.getLsbD k
  refine ⟨c, br10, dk, rk, hc0, by simp [br10], ?_⟩
  intro k hk
  have ⟨hsub_eq, hbr0, hbr1⟩ := bv32_sub_carry_step _ _ _ hr10_c k hk
  have hadd10 : ch32 e9l e8l e7 + rhs10 = ch32 e9r (e8l ^^^ H32) e7 := by
    rw [← hr10_c, BitVec.add_comm, BitVec.sub_add_cancel]
  have ⟨_, hbr0_n, hbr1_n⟩ := bv32_add_carry_step (ch32 e9l e8l e7) rhs10 (ch32 e9r (e8l ^^^ H32) e7) hadd10 k hk
  refine ⟨hcrng k hk, by dsimp only [br10]; omega, ?_, ?_, ?_⟩
  · intro hk_c9
    by_cases hk31 : k < 31
    · have hzero_mod : ∀ (x : BitVec 32) (m : Nat), m ≤ 32 →
          (∀ j, j < m → x.getLsbD j = false) → x.toNat % 2 ^ m = 0 := by
        intro x m; induction m with
        | zero => intro _ _; simp [Nat.pow_zero, Nat.mod_one]
        | succ m ih =>
          intro hm hall
          rw [nat_mod_pow_succ_split, ih (Nat.le_of_lt hm) (fun j hj => hall j (Nat.lt_succ_of_lt hj))]
          have hbm := congrArg Bool.toNat (hall m (Nat.lt_succ_self m))
          rw [bv32_getLsbD_toNat x m (by omega)] at hbm
          simp [hbm]
      have hd0 : dE9.toNat % 2 ^ (k + 1) = 0 :=
        hzero_mod dE9 (k + 1) (by omega) (fun j hj => hc9 j (by omega) (by omega))
      have heq_e9 : e9l.toNat % 2 ^ (k + 1) = e9r.toNat % 2 ^ (k + 1) := by
        have := congrArg (· % 2 ^ (k + 1)) (congrArg BitVec.toNat he9)
        rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
            Nat.add_mod, hd0, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)] at this
        exact this
      have hch_eq : ∀ m, m ≤ k + 1 →
          (ch32 e9r (e8l ^^^ H32) e7).toNat % 2 ^ m = (ch32 e9l e8l e7).toNat % 2 ^ m := by
        intro m; induction m with
        | zero => intro _; simp [Nat.pow_zero, Nat.mod_one]
        | succ m ih =>
          intro hm
          rw [nat_mod_pow_succ_split, nat_mod_pow_succ_split, ih (Nat.le_of_lt hm)]
          have he9m : e9r.getLsbD m = e9l.getLsbD m := by
            have h1 := congrArg (fun n => (n / 2 ^ m) % 2) heq_e9
            have hq : ∀ n : Nat, (n % 2 ^ (k + 1)) / 2 ^ m % 2 = (n / 2 ^ m) % 2 := by
              intro n
              rw [show 2 ^ (k + 1) = 2 ^ m * 2 ^ (k + 1 - m) by rw [← Nat.pow_add]; congr 1; omega,
                  Nat.mod_mul_right_div_self]
              exact Nat.mod_mod_of_dvd _ (by
                have := Nat.pow_dvd_pow 2 (show 1 ≤ k + 1 - m by omega)
                simpa using this)
            rw [hq, hq] at h1
            have hbr := bv32_getLsbD_toNat e9r m (by omega)
            have hbl := bv32_getLsbD_toNat e9l m (by omega)
            rw [← hbr, ← hbl] at h1
            cases hr : e9r.getLsbD m <;> cases hl : e9l.getLsbD m <;> rw [hr, hl] at h1 <;> cases h1 <;> rfl
          have hb : (ch32 e9r (e8l ^^^ H32) e7).getLsbD m = (ch32 e9l e8l e7).getLsbD m := by
            rw [bv32_ch_getLsbD _ _ _ m (by omega), bv32_ch_getLsbD _ _ _ m (by omega), he9m]
            simp [H32_getLsbD m (by omega), show (m == 31) = false by simp [show m ≠ 31 by omega]]
          have hb' := congrArg Bool.toNat hb
          rw [bv32_getLsbD_toNat _ m (by omega), bv32_getLsbD_toNat _ m (by omega)] at hb'
          rw [hb']
      have hr0 : rhs10.toNat % 2 ^ (k + 1) = 0 := by
        have := congrArg (· % 2 ^ (k + 1)) (congrArg BitVec.toNat hadd10)
        rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
            Nat.add_mod, ← hch_eq (k + 1) (Nat.le_refl _)] at this
        have hcm := Nat.mod_lt (ch32 e9r (e8l ^^^ H32) e7).toNat (two_pow_pos (k + 1))
        have hrm := Nat.mod_lt rhs10.toNat (two_pow_pos (k + 1))
        by_cases hlt : (ch32 e9r (e8l ^^^ H32) e7).toNat % 2 ^ (k + 1) + rhs10.toNat % 2 ^ (k + 1) < 2 ^ (k + 1)
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · have : ((ch32 e9r (e8l ^^^ H32) e7).toNat % 2 ^ (k + 1) + rhs10.toNat % 2 ^ (k + 1)) % 2 ^ (k + 1) =
              (ch32 e9r (e8l ^^^ H32) e7).toNat % 2 ^ (k + 1) + rhs10.toNat % 2 ^ (k + 1) - 2 ^ (k + 1) := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      have hdiv0 : (rhs10.toNat / 2 ^ k) % 2 = 0 := by
        have hq : rhs10.toNat % (2 ^ k * 2) / 2 ^ k = (rhs10.toNat / 2 ^ k) % 2 :=
          Nat.mod_mul_right_div_self rhs10.toNat (2 ^ k) 2
        rw [← hq, ← Nat.pow_succ 2 k, hr0]; simp
      have hbt := bv32_getLsbD_toNat rhs10 k hk
      rw [hdiv0] at hbt
      dsimp only [rk]; cases hrk : rhs10.getLsbD k <;> rw [hrk] at hbt <;> simp_all
    · exact False.elim (hk31 (Nat.lt_of_lt_of_le hk_c9 hc9_le))
  · refine ⟨e9l.getLsbD ((k + 6) % 32), e9r.getLsbD ((k + 6) % 32),
            e9l.getLsbD ((k + 11) % 32), e9r.getLsbD ((k + 11) % 32),
            e9l.getLsbD ((k + 25) % 32), e9r.getLsbD ((k + 25) % 32),
            hpm _ (Nat.mod_lt _ (by decide)), hpm _ (Nat.mod_lt _ (by decide)),
            hpm _ (Nat.mod_lt _ (by decide)), ?_⟩
    dsimp only [dk]; rw [s1_getLsbD e9l k hk, s1_getLsbD e9r k hk]
  · refine ⟨e9l.getLsbD k, e9r.getLsbD k, hpm k hk, ?_⟩
    unfold dp6B10Step
    have hteq := hceq k hk
    rw [bv32_ch_getLsbD e9r (e8l ^^^ H32) e7 k hk, bv32_ch_getLsbD e9l e8l e7 k hk] at hsub_eq
    have hcast_k : ((if (k == 31) = true then (1 : Nat) else 0 : Nat) : Int) =
        if (k == 31) = true then (1 : Int) else 0 := by split <;> rfl
    rw [hcast_k] at hteq
    have hrk_le : (rhs10.getLsbD k).toNat ≤ 1 := by cases rhs10.getLsbD k <;> decide
    refine ⟨by dsimp only [dk, rk] at hteq ⊢; omega,
            by dsimp only [dk, rk] at hteq ⊢; omega,
            fun _ => hcrng (k + 1) (by omega), ?_⟩
    split
    · rename_i hk31
      have he8r : (e8l ^^^ H32).getLsbD k = e8l.getLsbD k := by
        simp [H32_getLsbD k hk, show (k == 31) = false by simp [show k ≠ 31 by omega]]
      rw [he8r] at hsub_eq
      have hbr_le : br10 k = 0 ∨ br10 k = 1 := by
        dsimp only [br10]; rcases le1_cases _ hbr0_n with h0 | h0 <;> simp [h0]
      have hbr1_le : br10 (k + 1) = 0 ∨ br10 (k + 1) = 1 := by
        dsimp only [br10]; rcases le1_cases _ hbr1_n with h0 | h0 <;> simp [h0]
      have hsub_i :
          ((if e9r.getLsbD k then (e8l.getLsbD k).toNat else (e7.getLsbD k).toNat : Nat) : Int) -
          ((if e9l.getLsbD k then (e8l.getLsbD k).toNat else (e7.getLsbD k).toNat : Nat) : Int) -
          ((rhs10.getLsbD k).toNat : Int) - br10 k = -2 * br10 (k + 1) := by
        rw [← ite_int_cast, ← ite_int_cast]; dsimp only [br10]
        have h := hsub_eq
        have hc1 : (if e9r.getLsbD k then ((e8l.getLsbD k).toNat : Int) else ((e7.getLsbD k).toNat : Int)) =
            (((if e9r.getLsbD k then e8l.getLsbD k else e7.getLsbD k).toNat : Nat) : Int) := by
          cases e9r.getLsbD k <;> rfl
        have hc2 : (if e9l.getLsbD k then ((e8l.getLsbD k).toNat : Int) else ((e7.getLsbD k).toNat : Int)) =
            (((if e9l.getLsbD k then e8l.getLsbD k else e7.getLsbD k).toNat : Nat) : Int) := by
          cases e9l.getLsbD k <;> rfl
        rw [hc1, hc2]; omega
      exact dp6_step_b_aux (e9l.getLsbD k) (e9r.getLsbD k) (e8l.getLsbD k) (e7.getLsbD k) (rhs10.getLsbD k)
        (br10 k) (br10 (k + 1)) hsub_i hbr_le hbr1_le
    · have hk31 : k = 31 := by omega
      subst hk31
      have he8r : (e8l ^^^ H32).getLsbD 31 = !e8l.getLsbD 31 := by
        rw [BitVec.getLsbD_xor, H32_getLsbD 31 (by decide)]; simp
      rw [he8r] at hsub_eq
      have hbr_le : br10 31 = 0 ∨ br10 31 = 1 := by
        dsimp only [br10]; rcases le1_cases _ hbr0_n with h0 | h0 <;> simp [h0]
      have hbr1_le : br10 32 = 0 ∨ br10 32 = 1 := by
        dsimp only [br10]; rcases le1_cases _ hbr1_n with h0 | h0 <;> simp [h0]
      dsimp only [rk]
      constructor
      · intro h00; simp only [Bool.and_eq_true, beq_iff_eq] at h00; rcases h00 with ⟨hl, hr⟩
        have h := hsub_eq; rw [hl, hr] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact dp6_step31_0_aux (e7.getLsbD 31) (rhs10.getLsbD 31) (br10 31) (br10 32) hbr_le hbr1_le (by dsimp only [br10]; omega)
      · intro h11; simp only [Bool.and_eq_true, beq_iff_eq] at h11; rcases h11 with ⟨hl, hr⟩
        have h := hsub_eq; rw [hl, hr] at h; simp only [↓reduceIte] at h
        exact dp6_step31_1_aux (e8l.getLsbD 31) (rhs10.getLsbD 31) (br10 31) (br10 32) hbr_le hbr1_le (by dsimp only [br10]; omega)

def ctzClamp31Aux (d : BitVec 32) : Nat → Nat
  | 0 => 0
  | n + 1 => if (List.finRange (n + 1)).all (fun j => !d.getLsbD j.val) then n + 1 else ctzClamp31Aux d n

def ctzClamp31 (d : BitVec 32) : Nat := ctzClamp31Aux d 31

private theorem ctzClamp31Aux_le (d : BitVec 32) : ∀ n, ctzClamp31Aux d n ≤ n := by
  intro n; induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => unfold ctzClamp31Aux; split <;> omega

private theorem ctzClamp31_le_31 (d : BitVec 32) : ctzClamp31 d ≤ 31 := ctzClamp31Aux_le d 31

private theorem ctzClamp31Aux_spec (d : BitVec 32) :
    ∀ n j, j < ctzClamp31Aux d n → d.getLsbD j = false := by
  intro n
  induction n with
  | zero => intro j hj; simp [ctzClamp31Aux] at hj
  | succ n ih =>
    intro j hj
    unfold ctzClamp31Aux at hj
    split at hj
    · rename_i hall
      rw [List.all_eq_true] at hall
      have := hall ⟨j, hj⟩ (List.mem_finRange ⟨j, hj⟩)
      simpa using this
    · exact ih j hj

private theorem ctzClamp31_spec (d : BitVec 32) (j : Nat) (hj : j < ctzClamp31 d) :
    d.getLsbD j = false := ctzClamp31Aux_spec d 31 j hj

def f2PlusAccepts (el11 er11 el10 er10 rhs12 rhs11 dE9 dE10 : BitVec 32) : Prop :=
  ∃ pm : Nat → Nat → Prop,
    (∃ (ce9 cr12 cr11 : Nat → Bool) (e9l e9r e8l : Nat → Bool),
      ce9 0 = false ∧ cr12 0 = true ∧ cr11 0 = true ∧
      ∀ b, b < 32 →
        let se9 := (e9l b).toNat + (dE9.getLsbD b).toNat + (ce9 b).toNat
        e9r b = (se9 % 2 == 1) ∧ ce9 (b + 1) = (se9 / 2 == 1) ∧
        let s12 : Int := (if er11.getLsbD b then (er10.getLsbD b).toNat else (e9r b).toNat : Int) -
                         (if el11.getLsbD b then (el10.getLsbD b).toNat else (e9l b).toNat : Int) -
                         ((rhs12.getLsbD b).toNat : Int) + decNegCarry (cr12 b)
        s12 % 2 = 0 ∧ (s12 / 2 = -1 ∨ s12 / 2 = 0) ∧ cr12 (b + 1) = (s12 / 2 == 0) ∧
        let e8r := Bool.xor (e8l b) (b == 31)
        let s11 : Int := (if er10.getLsbD b then (e9r b).toNat else e8r.toNat : Int) -
                         (if el10.getLsbD b then (e9l b).toNat else (e8l b).toNat : Int) -
                         ((rhs11.getLsbD b).toNat : Int) + decNegCarry (cr11 b)
        s11 % 2 = 0 ∧ (s11 / 2 = -1 ∨ s11 / 2 = 0) ∧ cr11 (b + 1) = (s11 / 2 == 0) ∧
        pm b ((e9l b).toNat * 2 + (e9r b).toNat)) ∧
    dp6B10Valid pm dE10 (ctzClamp31 dE9)

theorem f2_plus_sound_zero_fn
    (el11 er11 el10 er10 e9l e9r e8l e7 dE9 dE10 rhs12 rhs11 rhs10 : BitVec 32)
    (he9   : e9l + dE9 = e9r)
    (hr12  : ch32 er11 er10 e9r - ch32 el11 el10 e9l = rhs12)
    (hr11  : ch32 er10 e9r (e8l ^^^ H32) - ch32 el10 e9l e8l = rhs11)
    (hr10d : dE10 + (S1_32 e9l - S1_32 e9r) - H32 = rhs10)
    (hr10c : ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7 = rhs10) :
    f2PlusAccepts el11 er11 el10 er10 rhs12 rhs11 dE9 dE10 := by
  let pm : Nat → Nat → Prop := fun b v => v = (e9l.getLsbD b).toNat * 2 + (e9r.getLsbD b).toNat
  let ce9 : Nat → Bool := fun k => (e9l.toNat % 2 ^ k + dE9.toNat % 2 ^ k) / 2 ^ k == 1
  let cr12 : Nat → Bool := fun k => ((ch32 el11 el10 e9l).toNat % 2 ^ k + rhs12.toNat % 2 ^ k) / 2 ^ k == 0
  let cr11 : Nat → Bool := fun k => ((ch32 el10 e9l e8l).toNat % 2 ^ k + rhs11.toNat % 2 ^ k) / 2 ^ k == 0
  refine ⟨pm, ⟨ce9, cr12, cr11, e9l.getLsbD, e9r.getLsbD, e8l.getLsbD,
    by simp [ce9, Nat.pow_zero, Nat.mod_one], by simp [cr12, Nat.pow_zero, Nat.mod_one], by simp [cr11, Nat.pow_zero, Nat.mod_one], ?_⟩, ?_⟩
  · intro b hb
    have ⟨he9_eq, hce9_0, hce9_1⟩ := bv32_add_carry_step e9l dE9 e9r he9 b hb
    have ⟨h12_eq, h12_0, h12_1⟩ := bv32_sub_carry_step _ _ _ hr12 b hb
    have ⟨h11_eq, h11_0, h11_1⟩ := bv32_sub_carry_step _ _ _ hr11 b hb
    have hce9_b : (e9l.toNat % 2 ^ b + dE9.toNat % 2 ^ b) / 2 ^ b ≤ 1 := hce9_0
    have hce9_v : (ce9 b).toNat = (e9l.toNat % 2 ^ b + dE9.toNat % 2 ^ b) / 2 ^ b :=
      nat_le1_beq1 _ hce9_b
    have hcr12_v : decNegCarry (cr12 b) = -(((ch32 el11 el10 e9l).toNat % 2 ^ b + rhs12.toNat % 2 ^ b) / 2 ^ b : Nat) :=
      nat_le1_decNeg _ (by omega)
    have hcr11_v : decNegCarry (cr11 b) = -(((ch32 el10 e9l e8l).toNat % 2 ^ b + rhs11.toNat % 2 ^ b) / 2 ^ b : Nat) :=
      nat_le1_decNeg _ (by omega)
    have he8r_b : (e8l ^^^ H32).getLsbD b = Bool.xor (e8l.getLsbD b) (b == 31) := by
      simp [BitVec.getLsbD_xor, H32_getLsbD b hb]
    have hc12r : (if er11.getLsbD b then ((er10.getLsbD b).toNat : Int) else ((e9r.getLsbD b).toNat : Int)) = (((ch32 er11 er10 e9r).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb]; cases er11.getLsbD b <;> rfl
    have hc12l : (if el11.getLsbD b then ((el10.getLsbD b).toNat : Int) else ((e9l.getLsbD b).toNat : Int)) = (((ch32 el11 el10 e9l).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb]; cases el11.getLsbD b <;> rfl
    have hc11r : (if er10.getLsbD b then ((e9r.getLsbD b).toNat : Int) else ((Bool.xor (e8l.getLsbD b) (b == 31)).toNat : Int)) = (((ch32 er10 e9r (e8l ^^^ H32)).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb, he8r_b]; cases er10.getLsbD b <;> rfl
    have hc11l : (if el10.getLsbD b then ((e9l.getLsbD b).toNat : Int) else ((e8l.getLsbD b).toNat : Int)) = (((ch32 el10 e9l e8l).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb]; cases el10.getLsbD b <;> rfl
    have hce9_n : (e9l.toNat % 2 ^ (b + 1) + dE9.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) ≤ 1 := hce9_1
    refine ⟨by rw [hce9_v, he9_eq]; cases e9r.getLsbD b <;> simp,
            by rw [hce9_v, he9_eq]; exact (bool_div2_beq1 (e9r.getLsbD b) _ hce9_n).symm,
            by show (((if er11.getLsbD b then ((er10.getLsbD b).toNat : Int) else ((e9r.getLsbD b).toNat : Int)) - (if el11.getLsbD b then ((el10.getLsbD b).toNat : Int) else ((e9l.getLsbD b).toNat : Int)) - ((rhs12.getLsbD b).toNat : Int) + decNegCarry (cr12 b)) % 2) = 0; rw [hc12r, hc12l, hcr12_v, h12_eq]; omega,
            by show (((if er11.getLsbD b then ((er10.getLsbD b).toNat : Int) else ((e9r.getLsbD b).toNat : Int)) - (if el11.getLsbD b then ((el10.getLsbD b).toNat : Int) else ((e9l.getLsbD b).toNat : Int)) - ((rhs12.getLsbD b).toNat : Int) + decNegCarry (cr12 b)) / 2 = -1 ∨ _ = 0); rw [hc12r, hc12l, hcr12_v, h12_eq]; omega,
            by show cr12 (b + 1) = (((if er11.getLsbD b then ((er10.getLsbD b).toNat : Int) else ((e9r.getLsbD b).toNat : Int)) - (if el11.getLsbD b then ((el10.getLsbD b).toNat : Int) else ((e9l.getLsbD b).toNat : Int)) - ((rhs12.getLsbD b).toNat : Int) + decNegCarry (cr12 b)) / 2 == 0)
               rw [hc12r, hc12l, hcr12_v, h12_eq]; dsimp only [cr12]
               rcases h12_1 with h | h
               · have hn : ((ch32 el11 el10 e9l).toNat % 2 ^ (b + 1) + rhs12.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 1 := by omega
                 simp [hn]
               · have hn : ((ch32 el11 el10 e9l).toNat % 2 ^ (b + 1) + rhs12.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 0 := by omega
                 simp [hn],
            by show (((if er10.getLsbD b then ((e9r.getLsbD b).toNat : Int) else ((Bool.xor (e8l.getLsbD b) (b == 31)).toNat : Int)) - (if el10.getLsbD b then ((e9l.getLsbD b).toNat : Int) else ((e8l.getLsbD b).toNat : Int)) - ((rhs11.getLsbD b).toNat : Int) + decNegCarry (cr11 b)) % 2) = 0; rw [hc11r, hc11l, hcr11_v, h11_eq]; omega,
            by show (((if er10.getLsbD b then ((e9r.getLsbD b).toNat : Int) else ((Bool.xor (e8l.getLsbD b) (b == 31)).toNat : Int)) - (if el10.getLsbD b then ((e9l.getLsbD b).toNat : Int) else ((e8l.getLsbD b).toNat : Int)) - ((rhs11.getLsbD b).toNat : Int) + decNegCarry (cr11 b)) / 2 = -1 ∨ _ = 0); rw [hc11r, hc11l, hcr11_v, h11_eq]; omega,
            by show cr11 (b + 1) = (((if er10.getLsbD b then ((e9r.getLsbD b).toNat : Int) else ((Bool.xor (e8l.getLsbD b) (b == 31)).toNat : Int)) - (if el10.getLsbD b then ((e9l.getLsbD b).toNat : Int) else ((e8l.getLsbD b).toNat : Int)) - ((rhs11.getLsbD b).toNat : Int) + decNegCarry (cr11 b)) / 2 == 0)
               rw [hc11r, hc11l, hcr11_v, h11_eq]; dsimp only [cr11]
               rcases h11_1 with h | h
               · have hn : ((ch32 el10 e9l e8l).toNat % 2 ^ (b + 1) + rhs11.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 1 := by omega
                 simp [hn]
               · have hn : ((ch32 el10 e9l e8l).toNat % 2 ^ (b + 1) + rhs11.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 0 := by omega
                 simp [hn],
            rfl⟩
  · apply dp6_b10_sound_zero_fn pm e9l e9r e8l e7 dE9 dE10 rhs10 (ctzClamp31 dE9)
      (ctzClamp31_le_31 dE9) (fun _ _ => rfl) he9 ?_ hr10d hr10c
    intro k hk _
    exact ctzClamp31_spec dE9 k hk

def f3R13Accepts (el11 er11 e12l e12r rhs13_0 rhs12 de9_lo31 dE10 : BitVec 32) : Prop :=
  ∃ pm : Nat → Nat → Prop,
    (∃ (ce10 cr13 ce9 cr12 : Nat → Bool) (e10l e10r e9l e9r de9 : Nat → Bool),
      ce10 0 = false ∧ cr13 0 = true ∧ ce9 0 = false ∧ cr12 0 = true ∧
      ∀ b, b < 32 →
        (b < 31 → de9 b = de9_lo31.getLsbD b) ∧
        let se10 := (e10l b).toNat + (dE10.getLsbD b).toNat + (ce10 b).toNat
        e10r b = (se10 % 2 == 1) ∧ ce10 (b + 1) = (se10 / 2 == 1) ∧
        let dch13 : Int := (if e12r.getLsbD b then (er11.getLsbD b).toNat else (e10r b).toNat : Int) -
                           (if e12l.getLsbD b then (el11.getLsbD b).toNat else (e10l b).toNat : Int)
        (if b < 31 then
          let s13 := dch13 - ((rhs13_0.getLsbD b).toNat : Int) + decNegCarry (cr13 b)
          s13 % 2 = 0 ∧ (s13 / 2 = -1 ∨ s13 / 2 = 0) ∧ cr13 (b + 1) = (s13 / 2 == 0)
         else
          Bool.xor (rhs13_0.getLsbD b) ((dch13 + decNegCarry (cr13 b)) % 2 == 1) = de9 b ∧
          cr13 (b + 1) = true) ∧
        let se9 := (e9l b).toNat + (de9 b).toNat + (ce9 b).toNat
        e9r b = (se9 % 2 == 1) ∧ ce9 (b + 1) = (se9 / 2 == 1) ∧
        let s12 : Int := (if er11.getLsbD b then (e10r b).toNat else (e9r b).toNat : Int) -
                         (if el11.getLsbD b then (e10l b).toNat else (e9l b).toNat : Int) -
                         ((rhs12.getLsbD b).toNat : Int) + decNegCarry (cr12 b)
        s12 % 2 = 0 ∧ (s12 / 2 = -1 ∨ s12 / 2 = 0) ∧ cr12 (b + 1) = (s12 / 2 == 0) ∧
        pm b ((e9l b).toNat * 2 + (e9r b).toNat)) ∧
    dp6B10Valid pm dE10 (ctzClamp31 de9_lo31)

private theorem and_H32_cases (d : BitVec 32) :
    (d &&& H32) = if d.getLsbD 31 then H32 else 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  by_cases hi : i < 32
  · rw [BitVec.getLsbD_and, H32_getLsbD i hi]
    by_cases h31 : i = 31
    · subst h31; cases d.getLsbD 31 <;> simp [H32_getLsbD 31 (by decide)]
    · have hne : (i == 31) = false := by simp [h31]
      cases d.getLsbD 31 <;> simp [hne, H32_getLsbD i hi]
  · cases d.getLsbD 31 <;> simp [bv32_getLsbD_out _ i (by omega)]

theorem f3_r13_sound_zero_fn
    (e12l e12r el11 er11 e10l e10r e9l e9r e8l e7 dE9 dE10 rhs13_0 rhs12 rhs10 : BitVec 32)
    (he10  : e10l + dE10 = e10r)
    (he9   : e9l + dE9 = e9r)
    (hr13  : ch32 e12r er11 e10r - ch32 e12l el11 e10l = rhs13_0 + (dE9 &&& H32))
    (hr12  : ch32 er11 e10r e9r - ch32 el11 e10l e9l = rhs12)
    (hr10d : dE10 + (S1_32 e9l - S1_32 e9r) - H32 = rhs10)
    (hr10c : ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7 = rhs10) :
    f3R13Accepts el11 er11 e12l e12r rhs13_0 rhs12 (dE9 &&& 0x7fffffff#32) dE10 := by
  let pm : Nat → Nat → Prop := fun b v => v = (e9l.getLsbD b).toNat * 2 + (e9r.getLsbD b).toNat
  let ce10 : Nat → Bool := fun k => (e10l.toNat % 2 ^ k + dE10.toNat % 2 ^ k) / 2 ^ k == 1
  let cr13 : Nat → Bool := fun k =>
    if k ≤ 31 then ((ch32 e12l el11 e10l).toNat % 2 ^ k + (rhs13_0 + (dE9 &&& H32)).toNat % 2 ^ k) / 2 ^ k == 0
    else true
  let ce9 : Nat → Bool := fun k => (e9l.toNat % 2 ^ k + dE9.toNat % 2 ^ k) / 2 ^ k == 1
  let cr12 : Nat → Bool := fun k => ((ch32 el11 e10l e9l).toNat % 2 ^ k + rhs12.toNat % 2 ^ k) / 2 ^ k == 0
  have hlo31_mask : ∀ j : Nat, j < 31 → (0x7fffffff#32 : BitVec 32).getLsbD j = true := by
    have h : ∀ j : Fin 31, (0x7fffffff#32 : BitVec 32).getLsbD j.val = true := by decide
    intro j hj; exact h ⟨j, hj⟩
  have hrh_lo : ∀ j : Nat, j < 31 → (rhs13_0 + (dE9 &&& H32)).getLsbD j = rhs13_0.getLsbD j := by
    intro j hj
    have hh0 : (dE9 &&& H32).toNat % 2 ^ 31 = 0 := by
      rw [and_H32_cases]; cases dE9.getLsbD 31 <;> simp [show H32.toNat = 2 ^ 31 by decide]
    have hm : (rhs13_0 + (dE9 &&& H32)).toNat % 2 ^ 31 = rhs13_0.toNat % 2 ^ 31 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 31 ≤ 32)),
          Nat.add_mod, hh0, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
    have h1 := congrArg (fun n => (n / 2 ^ j) % 2) hm
    have hq : ∀ n : Nat, (n % 2 ^ 31) / 2 ^ j % 2 = (n / 2 ^ j) % 2 := by
      intro n
      rw [show 2 ^ 31 = 2 ^ j * 2 ^ (31 - j) by rw [← Nat.pow_add]; congr 1; omega,
          Nat.mod_mul_right_div_self]
      exact Nat.mod_mod_of_dvd _ (by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ 31 - j by omega))
    rw [hq, hq] at h1
    have hbr := bv32_getLsbD_toNat (rhs13_0 + (dE9 &&& H32)) j (by omega)
    have hbl := bv32_getLsbD_toNat rhs13_0 j (by omega)
    rw [← hbr, ← hbl] at h1
    cases hr : (rhs13_0 + (dE9 &&& H32)).getLsbD j <;> cases hl : rhs13_0.getLsbD j <;>
      rw [hr, hl] at h1 <;> cases h1 <;> rfl
  have hrh_31 : (rhs13_0 + (dE9 &&& H32)).getLsbD 31 = Bool.xor (rhs13_0.getLsbD 31) (dE9.getLsbD 31) := by
    have hh0 : (dE9 &&& H32).toNat % 2 ^ 31 = 0 := by
      rw [and_H32_cases]; cases dE9.getLsbD 31 <;> simp [show H32.toNat = 2 ^ 31 by decide]
    have hadd := (bv32_add_carry_step rhs13_0 (dE9 &&& H32) (rhs13_0 + (dE9 &&& H32)) rfl 31 (by decide)).1
    rw [hh0, Nat.add_zero, Nat.div_eq_of_lt (Nat.mod_lt _ (two_pow_pos 31))] at hadd
    have hb31 : (dE9 &&& H32).getLsbD 31 = dE9.getLsbD 31 := by
      rw [and_H32_cases]; cases dE9.getLsbD 31 <;> simp [H32_getLsbD 31 (by decide)]
    rw [hb31] at hadd
    have hb_r : ((rhs13_0 + (dE9 &&& H32)).getLsbD 31).toNat = ((rhs13_0.toNat + (dE9 &&& H32).toNat) / 2 ^ 31) % 2 := by
      rw [bv32_getLsbD_toNat _ 31 (by decide), BitVec.toNat_add,
          show 2 ^ 32 = 2 ^ 31 * 2 by decide, Nat.mod_mul_right_div_self, Nat.mod_mod]
    have hsum31 : (rhs13_0.toNat + (dE9 &&& H32).toNat) / 2 ^ 31 =
        rhs13_0.toNat / 2 ^ 31 + (dE9 &&& H32).toNat / 2 ^ 31 := by
      rw [and_H32_cases]; cases dE9.getLsbD 31 <;> simp [show H32.toNat = 2 ^ 31 by decide]
    have hb1 := bv32_getLsbD_toNat rhs13_0 31 (by decide)
    have hb2 := bv32_getLsbD_toNat (dE9 &&& H32) 31 (by decide)
    rw [hb31] at hb2
    rw [hsum31] at hb_r
    have hd_mod2 : ((dE9 &&& H32).toNat / 2 ^ 31) = (dE9.getLsbD 31).toNat := by
      rw [and_H32_cases]; cases dE9.getLsbD 31 <;> simp [show H32.toNat = 2 ^ 31 by decide]
    rw [hd_mod2] at hb_r
    cases h1 : rhs13_0.getLsbD 31 <;> cases h2 : dE9.getLsbD 31 <;>
      rw [h1] at hb1 <;> rw [h2] at hb_r <;>
      cases hc : (rhs13_0 + (dE9 &&& H32)).getLsbD 31 <;>
      rw [hc] at hb_r <;>
      simp only [Bool.toNat_false, Bool.toNat_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at hb1 hb_r ⊢ <;>
      omega
  refine ⟨pm, ⟨ce10, cr13, ce9, cr12, e10l.getLsbD, e10r.getLsbD, e9l.getLsbD, e9r.getLsbD, dE9.getLsbD,
    by simp [ce10, Nat.pow_zero, Nat.mod_one], by simp [cr13, Nat.pow_zero, Nat.mod_one],
    by simp [ce9, Nat.pow_zero, Nat.mod_one], by simp [cr12, Nat.pow_zero, Nat.mod_one], ?_⟩, ?_⟩
  · intro b hb
    have ⟨he10_eq, hce10_0, hce10_1⟩ := bv32_add_carry_step e10l dE10 e10r he10 b hb
    have ⟨he9_eq, hce9_0, hce9_1⟩ := bv32_add_carry_step e9l dE9 e9r he9 b hb
    have ⟨h13_eq, h13_0, h13_1⟩ := bv32_sub_carry_step _ _ _ hr13 b hb
    have ⟨h12_eq, h12_0, h12_1⟩ := bv32_sub_carry_step _ _ _ hr12 b hb
    have hce10_b : (e10l.toNat % 2 ^ b + dE10.toNat % 2 ^ b) / 2 ^ b ≤ 1 := hce10_0
    have hce9_b : (e9l.toNat % 2 ^ b + dE9.toNat % 2 ^ b) / 2 ^ b ≤ 1 := hce9_0
    have hce10_v : (ce10 b).toNat = (e10l.toNat % 2 ^ b + dE10.toNat % 2 ^ b) / 2 ^ b :=
      nat_le1_beq1 _ hce10_b
    have hce9_v : (ce9 b).toNat = (e9l.toNat % 2 ^ b + dE9.toNat % 2 ^ b) / 2 ^ b :=
      nat_le1_beq1 _ hce9_b
    have hcr12_v : decNegCarry (cr12 b) = -(((ch32 el11 e10l e9l).toNat % 2 ^ b + rhs12.toNat % 2 ^ b) / 2 ^ b : Nat) :=
      nat_le1_decNeg _ (by omega)
    have hcr13_v : decNegCarry (cr13 b) = -(((ch32 e12l el11 e10l).toNat % 2 ^ b + (rhs13_0 + (dE9 &&& H32)).toNat % 2 ^ b) / 2 ^ b : Nat) := by
      have hble : b ≤ 31 := by omega
      simp only [cr13, hble, ↓reduceIte]
      exact nat_le1_decNeg _ (by omega)
    have hc13r : (if e12r.getLsbD b then ((er11.getLsbD b).toNat : Int) else ((e10r.getLsbD b).toNat : Int)) = (((ch32 e12r er11 e10r).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb]; cases e12r.getLsbD b <;> rfl
    have hc13l : (if e12l.getLsbD b then ((el11.getLsbD b).toNat : Int) else ((e10l.getLsbD b).toNat : Int)) = (((ch32 e12l el11 e10l).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb]; cases e12l.getLsbD b <;> rfl
    have hc12r : (if er11.getLsbD b then ((e10r.getLsbD b).toNat : Int) else ((e9r.getLsbD b).toNat : Int)) = (((ch32 er11 e10r e9r).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb]; cases er11.getLsbD b <;> rfl
    have hc12l : (if el11.getLsbD b then ((e10l.getLsbD b).toNat : Int) else ((e9l.getLsbD b).toNat : Int)) = (((ch32 el11 e10l e9l).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb]; cases el11.getLsbD b <;> rfl
    have hce10_n : (e10l.toNat % 2 ^ (b + 1) + dE10.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) ≤ 1 := hce10_1
    have hce9_n : (e9l.toNat % 2 ^ (b + 1) + dE9.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) ≤ 1 := hce9_1
    refine ⟨fun hb31 => by simp [BitVec.getLsbD_and, hlo31_mask b hb31],
            by rw [hce10_v, he10_eq]; cases e10r.getLsbD b <;> simp,
            by rw [hce10_v, he10_eq]; dsimp only [ce10]; exact (bool_div2_beq1 (e10r.getLsbD b) _ hce10_n).symm,
            ?_,
            by rw [hce9_v, he9_eq]; cases e9r.getLsbD b <;> simp,
            by rw [hce9_v, he9_eq]; dsimp only [ce9]; exact (bool_div2_beq1 (e9r.getLsbD b) _ hce9_n).symm,
            by show (((if er11.getLsbD b then ((e10r.getLsbD b).toNat : Int) else ((e9r.getLsbD b).toNat : Int)) - (if el11.getLsbD b then ((e10l.getLsbD b).toNat : Int) else ((e9l.getLsbD b).toNat : Int)) - ((rhs12.getLsbD b).toNat : Int) + decNegCarry (cr12 b)) % 2) = 0; rw [hc12r, hc12l, hcr12_v, h12_eq]; omega,
            by show (((if er11.getLsbD b then ((e10r.getLsbD b).toNat : Int) else ((e9r.getLsbD b).toNat : Int)) - (if el11.getLsbD b then ((e10l.getLsbD b).toNat : Int) else ((e9l.getLsbD b).toNat : Int)) - ((rhs12.getLsbD b).toNat : Int) + decNegCarry (cr12 b)) / 2 = -1 ∨ _ = 0); rw [hc12r, hc12l, hcr12_v, h12_eq]; omega,
            by show cr12 (b + 1) = (((if er11.getLsbD b then ((e10r.getLsbD b).toNat : Int) else ((e9r.getLsbD b).toNat : Int)) - (if el11.getLsbD b then ((e10l.getLsbD b).toNat : Int) else ((e9l.getLsbD b).toNat : Int)) - ((rhs12.getLsbD b).toNat : Int) + decNegCarry (cr12 b)) / 2 == 0)
               rw [hc12r, hc12l, hcr12_v, h12_eq]; dsimp only [cr12]
               rcases h12_1 with h | h
               · have hn : ((ch32 el11 e10l e9l).toNat % 2 ^ (b + 1) + rhs12.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 1 := by omega
                 simp [hn]
               · have hn : ((ch32 el11 e10l e9l).toNat % 2 ^ (b + 1) + rhs12.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 0 := by omega
                 simp [hn],
            rfl⟩
    split
    · rename_i hb31
      have hble : b + 1 ≤ 31 := by omega
      exact ⟨by show (((if e12r.getLsbD b then ((er11.getLsbD b).toNat : Int) else ((e10r.getLsbD b).toNat : Int)) - (if e12l.getLsbD b then ((el11.getLsbD b).toNat : Int) else ((e10l.getLsbD b).toNat : Int)) - ((rhs13_0.getLsbD b).toNat : Int) + decNegCarry (cr13 b)) % 2) = 0; rw [hc13r, hc13l, hcr13_v, ← hrh_lo b hb31, h13_eq]; omega,
             by show (((if e12r.getLsbD b then ((er11.getLsbD b).toNat : Int) else ((e10r.getLsbD b).toNat : Int)) - (if e12l.getLsbD b then ((el11.getLsbD b).toNat : Int) else ((e10l.getLsbD b).toNat : Int)) - ((rhs13_0.getLsbD b).toNat : Int) + decNegCarry (cr13 b)) / 2 = -1 ∨ _ = 0); rw [hc13r, hc13l, hcr13_v, ← hrh_lo b hb31, h13_eq]; omega,
             by show cr13 (b + 1) = (((if e12r.getLsbD b then ((er11.getLsbD b).toNat : Int) else ((e10r.getLsbD b).toNat : Int)) - (if e12l.getLsbD b then ((el11.getLsbD b).toNat : Int) else ((e10l.getLsbD b).toNat : Int)) - ((rhs13_0.getLsbD b).toNat : Int) + decNegCarry (cr13 b)) / 2 == 0)
                rw [hc13r, hc13l, hcr13_v, ← hrh_lo b hb31, h13_eq]; simp only [cr13, hble, ↓reduceIte]
                rcases h13_1 with h | h
                · have hn : ((ch32 e12l el11 e10l).toNat % 2 ^ (b + 1) + (rhs13_0 + (dE9 &&& H32)).toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 1 := by omega
                  rw [hn]; rfl
                · have hn : ((ch32 e12l el11 e10l).toNat % 2 ^ (b + 1) + (rhs13_0 + (dE9 &&& H32)).toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 0 := by omega
                  rw [hn]; rfl⟩
    · have hb31 : b = 31 := by omega
      subst hb31
      rw [hrh_31] at h13_eq
      refine ⟨?_, by simp [cr13]⟩
      show Bool.xor (rhs13_0.getLsbD 31) (((if e12r.getLsbD 31 then ((er11.getLsbD 31).toNat : Int) else ((e10r.getLsbD 31).toNat : Int)) - (if e12l.getLsbD 31 then ((el11.getLsbD 31).toNat : Int) else ((e10l.getLsbD 31).toNat : Int)) + decNegCarry (cr13 31)) % 2 == 1) = dE9.getLsbD 31
      rw [hc13r, hc13l, hcr13_v]
      exact f3_b31_aux _ _ _ _ _ _ h13_0 h13_1 (by omega)
  · apply dp6_b10_sound_zero_fn pm e9l e9r e8l e7 dE9 dE10 rhs10
      (ctzClamp31 (dE9 &&& 0x7fffffff#32))
      (ctzClamp31_le_31 (dE9 &&& 0x7fffffff#32)) (fun _ _ => rfl) he9 ?_ hr10d hr10c
    intro k hk hk31
    have hfk := ctzClamp31_spec (dE9 &&& 0x7fffffff#32) k hk
    simpa [BitVec.getLsbD_and, hlo31_mask k hk31] using hfk

def dW18OfE8L (e10l e10r e9l e9r rhs11 e8l : BitVec 32) : BitVec 32 :=
  rhs11 - (ch32 e10r e9r (e8l ^^^ H32) - ch32 e10l e9l e8l)

def mitm4AcceptsE8L (e10l e10r e9l e9r rhs11 rhs10 e8l : BitVec 32) : Prop :=
  let nL := ~~~e10l
  let nR := ~~~e10r
  let dTgt := rhs11 - ((e10r &&& e9r) - (e10l &&& e9l))
  let e8r := e8l ^^^ H32
  ∃ (bw c10 e7 : Nat → Bool),
    bw 0 = false ∧ c10 0 = true ∧
    ∀ b, b < 32 →
      let v : Int := ((nR.getLsbD b && e8r.getLsbD b).toNat : Int) -
                     ((nL.getLsbD b && e8l.getLsbD b).toNat : Int) -
                     ((bw b).toNat : Int)
      (v % 2 = ((dTgt.getLsbD b).toNat : Int)) ∧
      (bw (b + 1) = (v < 0)) ∧
      let s : Int := (if e9r.getLsbD b then (e8r.getLsbD b).toNat else (e7 b).toNat : Int) -
                     (if e9l.getLsbD b then (e8l.getLsbD b).toNat else (e7 b).toNat : Int) -
                     ((rhs10.getLsbD b).toNat : Int) + decNegCarry (c10 b)
      s % 2 = 0 ∧ (s / 2 = -1 ∨ s / 2 = 0) ∧ c10 (b + 1) = (s / 2 == 0)

theorem mitm4_sound_and_complete_zero_t (e10l e10r e9l e9r rhs11 rhs10 e8l : BitVec 32) :
    mitm4AcceptsE8L e10l e10r e9l e9r rhs11 rhs10 e8l ↔
    (dW18OfE8L e10l e10r e9l e9r rhs11 e8l = 0#32 ∧
     ∃ e7 : BitVec 32, ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7 = rhs10) := by
  let nL := ~~~e10l
  let nR := ~~~e10r
  let dTgt := rhs11 - ((e10r &&& e9r) - (e10l &&& e9l))
  let e8r := e8l ^^^ H32
  have hdW18_iff : dW18OfE8L e10l e10r e9l e9r rhs11 e8l = 0#32 ↔ (nR &&& e8r) - (nL &&& e8l) = dTgt := by
    unfold dW18OfE8L
    rw [bv32_sub_eq_zero_iff, ch32_eq_add e10r e9r e8r, ch32_eq_add e10l e9l e8l]
    have hsplit_ch : ∀ a b c d : BitVec 32,
        ((a + b) - (c + d)) = (a - c) + (b - d) := by
      intro a b c d
      simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib]
      rw [BitVec.add_assoc a b, ← BitVec.add_assoc b (-c), BitVec.add_comm b (-c),
          BitVec.add_assoc (-c) b, ← BitVec.add_assoc]
    rw [hsplit_ch]
    dsimp only [dTgt, nL, nR]
    have hadd_rhs : (e10r &&& e9r) - (e10l &&& e9l) + ((nR &&& e8r) - (nL &&& e8l)) = rhs11 ↔
        (nR &&& e8r) - (nL &&& e8l) = dTgt := by
      exact bv32_add_sub_cancel_iff _ _ _
    constructor
    · intro h; exact hadd_rhs.mp h.symm
    · intro h; exact (hadd_rhs.mpr h).symm
  constructor
  · rintro ⟨bw, c10, e7f, hbw0, hc100, hsteps⟩
    let e7 : BitVec 32 := (List.finRange 32).foldl (fun acc j =>
      acc ^^^ (if e7f j.val then 1#32 <<< j.val else 0#32)) 0#32
    have he7_bit : ∀ b, b < 32 → e7.getLsbD b = e7f b := by
      intro b hb
      dsimp only [e7]
      rw [foldl_basis_getLsbD_nodup e7f b hb (List.finRange 32) (List.nodup_finRange 32)]
      have hm : (List.finRange 32).any (fun j => j.val == b) = true := by
        rw [List.any_eq_true]; exact ⟨⟨b, hb⟩, List.mem_finRange _, by simp⟩
      simp [hm]
    have hsp : ∀ (x : BitVec 32) (k : Nat), k < 32 →
        ((x.toNat % 2 ^ (k + 1) : Nat) : Int) =
        ((x.toNat % 2 ^ k : Nat) : Int) + (2 ^ k : Int) * ((x.getLsbD k).toNat : Int) := by
      intro x k hk
      rw [nat_mod_pow_succ_split x.toNat k, bv32_getLsbD_toNat x k hk]
      push_cast; rfl
    have hpow_i : ∀ k : Nat, (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by
      intro k; rw [show (2 : Int) ^ (k + 1) = (2 ^ k : Int) * 2 from Int.pow_succ 2 k, Int.mul_comm]
    have hbw_inv : ∀ k, k ≤ 32 →
        (((nR &&& e8r).toNat % 2 ^ k : Nat) : Int) =
        (((nL &&& e8l).toNat % 2 ^ k : Nat) : Int) + ((dTgt.toNat % 2 ^ k : Nat) : Int) -
        ((bw k).toNat : Int) * (2 ^ k : Int) := by
      intro k hk; induction k with
      | zero => simp [hbw0]
      | succ k ih =>
        have hih := ih (Nat.le_of_lt hk)
        have hs1 := (hsteps k hk).1
        have hs2 := (hsteps k hk).2.1
        rw [hsp (nR &&& e8r) k hk, hsp (nL &&& e8l) k hk, hsp dTgt k hk, hpow_i k]
        simp only [BitVec.getLsbD_and]
        have hbw_s : ((bw (k + 1)).toNat : Int) =
            ((decide (((nR.getLsbD k && e8r.getLsbD k).toNat : Int) -
              ((nL.getLsbD k && e8l.getLsbD k).toNat : Int) - ((bw k).toNat : Int) < 0)).toNat : Int) := by
          have : bw (k + 1) = decide (((nR.getLsbD k && e8r.getLsbD k).toNat : Int) -
              ((nL.getLsbD k && e8l.getLsbD k).toNat : Int) - ((bw k).toNat : Int) < 0) :=
            Bool.eq_iff_iff.mpr (by rw [hs2]; exact decide_eq_true_iff.symm)
          rw [this]
        rw [hbw_s]
        have hcoef : ((nR.getLsbD k && e8r.getLsbD k).toNat : Int) =
            ((nL.getLsbD k && e8l.getLsbD k).toNat : Int) + ((dTgt.getLsbD k).toNat : Int) +
            ((bw k).toNat : Int) - 2 * ((decide (((nR.getLsbD k && e8r.getLsbD k).toNat : Int) -
              ((nL.getLsbD k && e8l.getLsbD k).toNat : Int) - ((bw k).toNat : Int) < 0)).toNat : Int) := by
          have h1 : (((nR.getLsbD k && e8r.getLsbD k).toNat : Int) -
              ((nL.getLsbD k && e8l.getLsbD k).toNat : Int) - ((bw k).toNat : Int)) % 2 =
              ((dTgt.getLsbD k).toNat : Int) := hs1
          have h_aux : ∀ (a b c d : Bool),
              ((a.toNat : Int) - (b.toNat : Int) - (c.toNat : Int)) % 2 = (d.toNat : Int) →
              (a.toNat : Int) = (b.toNat : Int) + (d.toNat : Int) + (c.toNat : Int) -
                2 * ((decide ((a.toNat : Int) - (b.toNat : Int) - (c.toNat : Int) < 0)).toNat : Int) := by
            intro a b c d hmod; cases a <;> cases b <;> cases c <;> cases d <;> simp at hmod ⊢
          exact h_aux _ _ _ _ h1
        have hmul : (2 ^ k : Int) * ((nR.getLsbD k && e8r.getLsbD k).toNat : Int) =
            (2 ^ k : Int) * ((nL.getLsbD k && e8l.getLsbD k).toNat : Int) +
            (2 ^ k : Int) * ((dTgt.getLsbD k).toNat : Int) +
            (2 ^ k : Int) * ((bw k).toNat : Int) -
            ((decide (((nR.getLsbD k && e8r.getLsbD k).toNat : Int) -
              ((nL.getLsbD k && e8l.getLsbD k).toNat : Int) - ((bw k).toNat : Int) < 0)).toNat : Int) * (2 * (2 ^ k : Int)) := by
          have hm := congrArg (fun x : Int => (2 ^ k : Int) * x) hcoef
          rw [hm, Int.mul_sub, Int.mul_add, Int.mul_add,
              ← Int.mul_assoc (2 ^ k : Int) 2, Int.mul_comm (2 ^ k : Int) 2,
              Int.mul_comm (2 * (2 ^ k : Int))]
        rw [hih, hmul, Int.mul_comm (2 ^ k : Int) ((bw k).toNat : Int)]
        omega
    have hc10_inv : ∀ k, k ≤ 32 →
        (((ch32 e9r e8r e7).toNat % 2 ^ k : Nat) : Int) =
        (((ch32 e9l e8l e7).toNat % 2 ^ k : Nat) : Int) + ((rhs10.toNat % 2 ^ k : Nat) : Int) -
        (if c10 k then (0 : Int) else 1) * (2 ^ k : Int) := by
      intro k hk; induction k with
      | zero => simp [hc100]
      | succ k ih =>
        have hih := ih (Nat.le_of_lt hk)
        have ⟨hs_even, hs_rng, hnc⟩ := (hsteps k hk).2.2
        rw [hsp (ch32 e9r e8r e7) k hk, hsp (ch32 e9l e8l e7) k hk, hsp rhs10 k hk,
            bv32_ch_getLsbD e9r e8r e7 k hk, bv32_ch_getLsbD e9l e8l e7 k hk, he7_bit k hk, hpow_i k]
        have hcoef : ∀ (ar al rr : Bool) (ck : Bool),
            let s : Int := (ar.toNat : Int) - (al.toNat : Int) - (rr.toNat : Int) + decNegCarry ck
            s % 2 = 0 → (s / 2 = -1 ∨ s / 2 = 0) →
            (ar.toNat : Int) = (al.toNat : Int) + (rr.toNat : Int) + (if ck then 0 else 1) -
              2 * (if s / 2 == 0 then (0 : Int) else 1) := by
          intro ar al rr ck; cases ar <;> cases al <;> cases rr <;> cases ck <;> simp [decNegCarry]
        have hcr : ((if e9r.getLsbD k then e8r.getLsbD k else e7f k).toNat : Int) =
            ((if e9r.getLsbD k then (e8r.getLsbD k).toNat else (e7f k).toNat : Nat) : Int) := by
          cases e9r.getLsbD k <;> rfl
        have hcl : ((if e9l.getLsbD k then e8l.getLsbD k else e7f k).toNat : Int) =
            ((if e9l.getLsbD k then (e8l.getLsbD k).toNat else (e7f k).toNat : Nat) : Int) := by
          cases e9l.getLsbD k <;> rfl
        have hs_even' : (((if e9r.getLsbD k then e8r.getLsbD k else e7f k).toNat : Int) -
            ((if e9l.getLsbD k then e8l.getLsbD k else e7f k).toNat : Int) -
            ((rhs10.getLsbD k).toNat : Int) + decNegCarry (c10 k)) % 2 = 0 := by
          have hc_a : ((if e9r.getLsbD k then e8r.getLsbD k else e7f k).toNat : Int) =
              if e9r.getLsbD k then ((e8r.getLsbD k).toNat : Int) else ((e7f k).toNat : Int) := by cases e9r.getLsbD k <;> rfl
          have hc_b : ((if e9l.getLsbD k then e8l.getLsbD k else e7f k).toNat : Int) =
              if e9l.getLsbD k then ((e8l.getLsbD k).toNat : Int) else ((e7f k).toNat : Int) := by cases e9l.getLsbD k <;> rfl
          rw [hc_a, hc_b]; exact hs_even
        have hs_rng' :
            let s : Int :=
              ((if e9r.getLsbD k then e8r.getLsbD k else e7f k).toNat : Int) -
              ((if e9l.getLsbD k then e8l.getLsbD k else e7f k).toNat : Int) -
              ((rhs10.getLsbD k).toNat : Int) + decNegCarry (c10 k)
            s / 2 = -1 ∨ s / 2 = 0 := by
          dsimp only
          have hc_a : ((if e9r.getLsbD k then e8r.getLsbD k else e7f k).toNat : Int) =
              if e9r.getLsbD k then ((e8r.getLsbD k).toNat : Int) else ((e7f k).toNat : Int) := by cases e9r.getLsbD k <;> rfl
          have hc_b : ((if e9l.getLsbD k then e8l.getLsbD k else e7f k).toNat : Int) =
              if e9l.getLsbD k then ((e8l.getLsbD k).toNat : Int) else ((e7f k).toNat : Int) := by cases e9l.getLsbD k <;> rfl
          rw [hc_a, hc_b]; exact hs_rng
        have hbit_eq := hcoef
          (if e9r.getLsbD k then e8r.getLsbD k else e7f k)
          (if e9l.getLsbD k then e8l.getLsbD k else e7f k)
          (rhs10.getLsbD k) (c10 k) hs_even' hs_rng'
        have hmul : (2 ^ k : Int) * ((if e9r.getLsbD k then e8r.getLsbD k else e7f k).toNat : Int) =
            (2 ^ k : Int) * ((if e9l.getLsbD k then e8l.getLsbD k else e7f k).toNat : Int) +
            (2 ^ k : Int) * ((rhs10.getLsbD k).toNat : Int) +
            (if c10 k then (0 : Int) else 1) * (2 ^ k : Int) -
            (if (((if e9r.getLsbD k then e8r.getLsbD k else e7f k).toNat : Int) -
              ((if e9l.getLsbD k then e8l.getLsbD k else e7f k).toNat : Int) -
              ((rhs10.getLsbD k).toNat : Int) + decNegCarry (c10 k)) / 2 == 0 then (0 : Int) else 1) * (2 * (2 ^ k : Int)) := by
          have hm := congrArg (fun x : Int => (2 ^ k : Int) * x) hbit_eq
          rw [hm, Int.mul_sub, Int.mul_add, Int.mul_add,
              Int.mul_comm (2 ^ k : Int) (if c10 k then (0 : Int) else 1),
              ← Int.mul_assoc (2 ^ k : Int) 2, Int.mul_comm (2 ^ k : Int) 2,
              Int.mul_comm (2 * (2 ^ k : Int))]
        have hnc_eq : (if (((if e9r.getLsbD k then e8r.getLsbD k else e7f k).toNat : Int) -
              ((if e9l.getLsbD k then e8l.getLsbD k else e7f k).toNat : Int) -
              ((rhs10.getLsbD k).toNat : Int) + decNegCarry (c10 k)) / 2 == 0 then (0 : Int) else 1) =
            (if c10 (k + 1) then (0 : Int) else 1) := by
          have hc_a : ((if e9r.getLsbD k then e8r.getLsbD k else e7f k).toNat : Int) =
              if e9r.getLsbD k then ((e8r.getLsbD k).toNat : Int) else ((e7f k).toNat : Int) := by cases e9r.getLsbD k <;> rfl
          have hc_b : ((if e9l.getLsbD k then e8l.getLsbD k else e7f k).toNat : Int) =
              if e9l.getLsbD k then ((e8l.getLsbD k).toNat : Int) else ((e7f k).toNat : Int) := by cases e9l.getLsbD k <;> rfl
          rw [hnc, hc_a, hc_b]
        rw [hih, hmul, hnc_eq]
        omega
    refine ⟨hdW18_iff.mpr ?_, e7, ?_⟩
    · have h32 := hbw_inv 32 (Nat.le_refl 32)
      rw [Nat.mod_eq_of_lt (nR &&& e8r).isLt, Nat.mod_eq_of_lt (nL &&& e8l).isLt,
          Nat.mod_eq_of_lt dTgt.isLt] at h32
      have hadd : (nL &&& e8l) + dTgt = (nR &&& e8r) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]
        have hlt := (nR &&& e8r).isLt
        cases hb32 : bw 32 <;> rw [hb32] at h32 <;> simp only [Bool.toNat_false, Bool.toNat_true] at h32 <;> omega
      rw [← hadd, BitVec.add_comm, BitVec.add_sub_cancel]
    · have h32 := hc10_inv 32 (Nat.le_refl 32)
      rw [Nat.mod_eq_of_lt (ch32 e9r e8r e7).isLt, Nat.mod_eq_of_lt (ch32 e9l e8l e7).isLt,
          Nat.mod_eq_of_lt rhs10.isLt] at h32
      have hadd : ch32 e9l e8l e7 + rhs10 = ch32 e9r e8r e7 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]
        have hlt := (ch32 e9r e8r e7).isLt
        cases hc32 : c10 32 <;> rw [hc32] at h32 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h32 <;> omega
      rw [← hadd, BitVec.add_comm, BitVec.add_sub_cancel]
  · rintro ⟨hdw18, e7, he7⟩
    have hsub := hdW18_iff.mp hdw18
    let bw : Nat → Bool := fun k => ((nL &&& e8l).toNat % 2 ^ k + dTgt.toNat % 2 ^ k) / 2 ^ k == 1
    let c10 : Nat → Bool := fun k => ((ch32 e9l e8l e7).toNat % 2 ^ k + rhs10.toNat % 2 ^ k) / 2 ^ k == 0
    refine ⟨bw, c10, e7.getLsbD, by simp [bw, Nat.pow_zero, Nat.mod_one], by simp [c10, Nat.pow_zero, Nat.mod_one], ?_⟩
    intro b hb
    have ⟨hbw_eq, hbw0, hbw1⟩ := bv32_sub_carry_step (nR &&& e8r) (nL &&& e8l) dTgt hsub b hb
    have ⟨hc_eq, hc0, hc1⟩ := bv32_sub_carry_step (ch32 e9r e8r e7) (ch32 e9l e8l e7) rhs10 he7 b hb
    have ⟨_, hbw0_n, hbw1_n⟩ := bv32_add_carry_step (nL &&& e8l) dTgt (nR &&& e8r) (by rw [← hsub, BitVec.add_comm, BitVec.sub_add_cancel]) b hb
    have ⟨_, hc0_n, hc1_n⟩ := bv32_add_carry_step (ch32 e9l e8l e7) rhs10 (ch32 e9r e8r e7) (by rw [← he7, BitVec.add_comm, BitVec.sub_add_cancel]) b hb
    have hbw0_b : ((nL &&& e8l).toNat % 2 ^ b + dTgt.toNat % 2 ^ b) / 2 ^ b ≤ 1 := hbw0_n
    have hbw1_b : ((nL &&& e8l).toNat % 2 ^ (b + 1) + dTgt.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) ≤ 1 := hbw1_n
    have hbw_v : ((bw b).toNat : Int) = (((nL &&& e8l).toNat % 2 ^ b + dTgt.toNat % 2 ^ b) / 2 ^ b : Nat) := by
      exact_mod_cast nat_le1_beq1 _ hbw0_b
    have hc_v : decNegCarry (c10 b) = -(((ch32 e9l e8l e7).toNat % 2 ^ b + rhs10.toNat % 2 ^ b) / 2 ^ b : Nat) :=
      nat_le1_decNeg _ (by omega)
    have hch_r : (if e9r.getLsbD b then ((e8r.getLsbD b).toNat : Int) else ((e7.getLsbD b).toNat : Int)) = (((ch32 e9r e8r e7).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb]; cases e9r.getLsbD b <;> rfl
    have hch_l : (if e9l.getLsbD b then ((e8l.getLsbD b).toNat : Int) else ((e7.getLsbD b).toNat : Int)) = (((ch32 e9l e8l e7).getLsbD b).toNat : Int) := by
      rw [bv32_ch_getLsbD _ _ _ b hb]; cases e9l.getLsbD b <;> rfl
    simp only [BitVec.getLsbD_and] at hbw_eq
    have hbw_pair := mitm4_bw_aux (nR.getLsbD b && e8r.getLsbD b) (nL.getLsbD b && e8l.getLsbD b)
      (dTgt.getLsbD b) _ _ hbw0_b hbw1_b (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (((nR.getLsbD b && e8r.getLsbD b).toNat : Int) - ((nL.getLsbD b && e8l.getLsbD b).toNat : Int) - ((bw b).toNat : Int)) % 2 = ((dTgt.getLsbD b).toNat : Int)
      rw [hbw_v]; exact hbw_pair.1
    · apply propext
      show (bw (b + 1) = true) ↔ (((nR.getLsbD b && e8r.getLsbD b).toNat : Int) - ((nL.getLsbD b && e8l.getLsbD b).toNat : Int) - ((bw b).toNat : Int) < 0)
      rw [hbw_v]; dsimp only [bw]; rw [hbw_pair.2]; exact decide_eq_true_iff
    · show ((((if e9r.getLsbD b then ((e8r.getLsbD b).toNat : Int) else ((e7.getLsbD b).toNat : Int)) - (if e9l.getLsbD b then ((e8l.getLsbD b).toNat : Int) else ((e7.getLsbD b).toNat : Int)) - ((rhs10.getLsbD b).toNat : Int) + decNegCarry (c10 b)) % 2) = 0)
      rw [hch_r, hch_l, hc_v, hc_eq]; omega
    · show (((if e9r.getLsbD b then ((e8r.getLsbD b).toNat : Int) else ((e7.getLsbD b).toNat : Int)) - (if e9l.getLsbD b then ((e8l.getLsbD b).toNat : Int) else ((e7.getLsbD b).toNat : Int)) - ((rhs10.getLsbD b).toNat : Int) + decNegCarry (c10 b)) / 2 = -1 ∨ _ = 0)
      rw [hch_r, hch_l, hc_v, hc_eq]; omega
    · show c10 (b + 1) = (((if e9r.getLsbD b then ((e8r.getLsbD b).toNat : Int) else ((e7.getLsbD b).toNat : Int)) - (if e9l.getLsbD b then ((e8l.getLsbD b).toNat : Int) else ((e7.getLsbD b).toNat : Int)) - ((rhs10.getLsbD b).toNat : Int) + decNegCarry (c10 b)) / 2 == 0)
      rw [hch_r, hch_l, hc_v, hc_eq]; dsimp only [c10]
      rcases hc1 with h | h
      · have hn : ((ch32 e9l e8l e7).toNat % 2 ^ (b + 1) + rhs10.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 1 := by omega
        simp [hn]
      · have hn : ((ch32 e9l e8l e7).toNat % 2 ^ (b + 1) + rhs10.toNat % 2 ^ (b + 1)) / 2 ^ (b + 1) = 0 := by omega
        simp [hn]

theorem wave77_end_to_end_zero_fn_composition
    (e12l e12r el11 er11 e10l e10r e9l e9r e8l e7 dE9 dE10 rhs13_0 rhs12 rhs11 rhs10 : BitVec 32)
    (he10  : e10l + dE10 = e10r)
    (he9   : e9l + dE9 = e9r)
    (hr13  : ch32 e12r er11 e10r - ch32 e12l el11 e10l = rhs13_0 + (dE9 &&& H32))
    (hr12  : ch32 er11 e10r e9r - ch32 el11 e10l e9l = rhs12)
    (hr11  : ch32 e10r e9r (e8l ^^^ H32) - ch32 e10l e9l e8l = rhs11)
    (hr10d : dE10 + (S1_32 e9l - S1_32 e9r) - H32 = rhs10)
    (hr10c : ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7 = rhs10) :
    f3R13Accepts el11 er11 e12l e12r rhs13_0 rhs12 (dE9 &&& 0x7fffffff#32) dE10 ∧
    f2PlusAccepts el11 er11 e10l e10r rhs12 rhs11 dE9 dE10 ∧
    ((dE9 &&& 0x7f#32) = 0x40#32 →
      dE10.getLsbD 0 = !Bool.xor ((e9l ^^^ e9r).getLsbD 11) ((e9l ^^^ e9r).getLsbD 25)) ∧
    mitm4AcceptsE8L e10l e10r e9l e9r rhs11 rhs10 e8l := by
  have hde10 : dE10 = (ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7) + (S1_32 e9r - S1_32 e9l) + H32 := by
    have h1 : dE10 + (S1_32 e9l - S1_32 e9r) = rhs10 + H32 := by
      rw [← hr10d, BitVec.sub_add_cancel]
    have h2 : dE10 = (rhs10 + H32) - (S1_32 e9l - S1_32 e9r) :=
      (bv32_add_sub_cancel_iff _ _ _).mp (by rwa [BitVec.add_comm] at h1)
    rw [h2, hr10c, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
        BitVec.neg_neg, BitVec.add_assoc, BitVec.add_comm H32, ← BitVec.add_assoc,
        BitVec.add_comm (-S1_32 e9l) (S1_32 e9r), ← BitVec.sub_eq_add_neg]
  refine ⟨f3_r13_sound_zero_fn e12l e12r el11 er11 e10l e10r e9l e9r e8l e7 dE9 dE10 rhs13_0 rhs12 rhs10
            he10 he9 hr13 hr12 hr10d hr10c,
          f2_plus_sound_zero_fn el11 er11 e10l e10r e9l e9r e8l e7 dE9 dE10 rhs12 rhs11 rhs10
            he9 hr12 hr11 hr10d hr10c,
          fun hctz => f1_parity_lock_b25_sound e9l e9r e8l e7 dE9 dE10 he9 hctz hde10,
          (mitm4_sound_and_complete_zero_t e10l e10r e9l e9r rhs11 rhs10 e8l).mpr
            ⟨by unfold dW18OfE8L; rw [hr11, BitVec.sub_self], ⟨e7, hr10c⟩⟩⟩

end Wave77ZeroDupD12AndBirthFilterProofs

#print axioms Wave77ZeroDupD12AndBirthFilterProofs.carryRunN_iff
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.carry_mask_32_iff
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.carryPowStep_iff
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.enumCarryMasks_nodup
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.enumCarryMasks_32_exact
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.dW12_eq_3term_sum
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.carry_free_xw12_preimage_invariant
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.freeBits29_xw12_all_collide
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.st32_unpack_pack
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.st32_pack_unpack
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.f12Maj11_carry_closed
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.enumF12Maj11D12_nodup
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.f12Maj11_sound_zero_fn
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.s0_32_inv_left
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.s0_32_injective
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.s0_32_eq_zero_iff
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.k31_dW20_eq_dW13
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.k31_dW13_ne_zero_unsat_under_dW20_zero
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.k31_dW28_eq_ds0_w13_plus_gap
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.k31_dW28_zero_kills_dW13_when_dW12_balanced
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.ds1_flip_bit31_mod_4096
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.k31_dW28_zero_forces_ds0_w13_mod_4096
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.k31_r13_d13_coupling
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.f1_parity_lock_b25_sound
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.dp6_b10_sound_zero_fn
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.f2_plus_sound_zero_fn
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.f3_r13_sound_zero_fn
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.mitm4_sound_and_complete_zero_t
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.wave77_end_to_end_zero_fn_composition
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.carryPowStep_lt_4
#print axioms Wave77ZeroDupD12AndBirthFilterProofs.mem_enumCarryMasks_iff
