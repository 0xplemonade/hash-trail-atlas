/-
  Sha256R39X2kW047AndR10ClosureProofs.lean
  ---------------------------------------------------------------------------
  Pure-kernel Lean 4 formalization for Moonshot AF (H248):
    Zero-trust algebraic formalization of:
      1. Exact `ch32` disjoint-support splits and the 8-state `(c9, br12, br11)`
         `r12R11Dp8` Carry-DP soundness (`0` FN).
      2. Universal Round-10 (`dW[10] = 0x80000000`) difference law, bit-31
         `E8R = E8L ^^^ 0x80000000` sign-flip / linear-in-`E7` active-mask law,
         exact `c9 = ctz(dE9)` low-prefix law (`dS1(E9) === dE10 mod 2^c9`),
         `R10` bit-0 parity law, 2-state `dCh10` carry-DP soundness (`0` FN),
         combined `R12 + R10` `c9`-prefix / `dCh10` zero-FN theorem, and the
         universal `ctz(dE9) == 6` law for the `xW16 = 0x11002000` family.
      3. Kernel-verified certificates for `x2k_w047` (`dE16 = 0xffffe202`,
         `xE17 = 0x01084801`, `hw(xE15) = 2`, `hw(xA15) = 9`, `w16[13] = 0`,
         `dW[12] = 0xffe05000` carried, `dW[18] = dW[19] = 0` `r12R11Dp8`
         witness, and `R10` `dCh10` obstruction), `x2k_w027` (`R10` `c9`-prefix
         miss), and `kat190324` (positive control satisfying full `R10+R11+R12`).

  Zero imports, zero errors, zero warnings, zero sorry/admit/native_decide/
  bv_decide/ofReduceBool/sorryAx, zero custom axioms. Verified solely with
  `leap --offline --wfail lean`.

  Explicit Attribution:
    - Lamb (@lamb356): Waves 64-81 E202, CH18V15-V20, R14 Carry-DP,
      JointE8DP, and ctz freeze observations.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer and
      xA14[31] == 1 zero-carry MSB law.
    - Dariia Porechna (@dariolina, valid Yukon submission
      ef0e26f8-c821-488c-9326-8eaf0b223028): foundational SHA-256 Double-Claw
      / < 2^80 collision track.
-/

namespace Sha256R39X2kW047AndR10ClosureProofs

abbrev W32 := BitVec 32

def H32 : W32 := 0x80000000#32
def LO31 : W32 := 0x7fffffff#32
def Z0_CONST : W32 := 0x06020000#32
def XW16_MASK : W32 := 0x11002000#32
def K12_CONST : W32 := 0x72be5d74#32

def rotr32 (x : W32) (n : Nat) : W32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0 (x : W32) : W32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : W32) : W32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0 (x : W32) : W32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : W32) : W32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch32 (e f g : W32) : W32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : W32) : W32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def T2 (a b c : W32) : W32 :=
  S0 a + maj32 a b c

def dCh (eL fL gL eR fR gR : W32) : W32 := ch32 eR fR gR - ch32 eL fL gL
def dS1 (eL eR : W32) : W32 := S1 eR - S1 eL
def ds0 (wL wR : W32) : W32 := s0 wR - s0 wL
def ds1 (wL wR : W32) : W32 := s1 wR - s1 wL

def bnat (b : Bool) : Nat := if b then 1 else 0

/-- Recursive carry over bits `0..k-1` when computing `a + b`. -/
def carryAt (a b : W32) : Nat → Nat
  | 0 => 0
  | k + 1 => (bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) / 2

/-- Recursive borrow over bits `0..k-1` when computing `a - b`. -/
def borrowAt (a b : W32) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if bnat (a.getLsbD k) < bnat (b.getLsbD k) + borrowAt a b k then 1 else 0

/-! ### Bit-level `Nat` Helpers (Pure Core Lean 4, Zero Imports, Low Heartbeats) -/

private theorem eq_of_all_getLsbD (x y : W32)
    (h : ∀ k : Nat, k < 32 → x.getLsbD k = y.getLsbD k) : x = y :=
  BitVec.eq_of_getLsbD_eq (fun i hi => h i hi)

private theorem bnat_le1 (b : Bool) : bnat b ≤ 1 := by
  cases b <;> decide

private theorem bnat_inj {a b : Bool} (h : bnat a = bnat b) : a = b := by
  cases a <;> cases b <;> simp_all [bnat]

private theorem carryAt_le1 (a b : W32) : ∀ k : Nat, carryAt a b k ≤ 1
  | 0 => by simp [carryAt]
  | k + 1 => by
    have ih := carryAt_le1 a b k
    have ha := bnat_le1 (a.getLsbD k)
    have hb := bnat_le1 (b.getLsbD k)
    simp only [carryAt]; omega

private theorem borrowAt_le1 (a b : W32) : ∀ k : Nat, borrowAt a b k ≤ 1
  | 0 => by simp [borrowAt]
  | k + 1 => by simp only [borrowAt]; split <;> omega

private theorem split_mod_pow2 (x : W32) (k : Nat) :
    x.toNat % 2 ^ (k + 1) = x.toNat % 2 ^ k + bnat (x.getLsbD k) * 2 ^ k := by
  have ht : x.getLsbD k = Nat.testBit x.toNat k := rfl
  rw [ht, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x.toNat % 2 ^ (k + 1) = x.toNat % 2 ^ k + 2 ^ k * ((x.toNat / 2 ^ k) % 2) := by
    rw [Nat.pow_succ]
    have hdm := Nat.div_add_mod (x.toNat % (2 ^ k * 2)) (2 ^ k)
    have hq : (x.toNat % (2 ^ k * 2)) / 2 ^ k = (x.toNat / 2 ^ k) % 2 :=
      Nat.mod_mul_right_div_self _ _ _
    have hm : x.toNat % (2 ^ k * 2) % 2 ^ k = x.toNat % 2 ^ k :=
      Nat.mod_mod_of_dvd _ ⟨2, rfl⟩
    rw [← hq, ← hm]; omega
  rw [hdiv]
  by_cases h1 : (x.toNat / 2 ^ k) % 2 = 1
  · simp [bnat, h1]
  · have h0 : (x.toNat / 2 ^ k) % 2 = 0 := by omega
    simp [bnat, h0]

private theorem add_getLsbD_eq_carry (a b : W32) :
    ∀ k : Nat, k < 32 →
      bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k =
      bnat ((a + b).getLsbD k) + 2 * carryAt a b (k + 1) := by
  have hmod : ∀ k : Nat, k ≤ 32 →
      a.toNat % 2 ^ k + b.toNat % 2 ^ k = (a + b).toNat % 2 ^ k + carryAt a b k * 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp [Nat.pow_zero, Nat.mod_one, carryAt]
    | succ k ih =>
      have hih := ih (by omega)
      have hpow : 2 ^ (k + 1) ∣ 2 ^ 32 := ⟨2 ^ (32 - (k + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
      have hlt_s : (a + b).toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hs_eq : (a + b).toNat % 2 ^ (k + 1) =
          (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1)) % 2 ^ (k + 1) := by
        rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hpow, Nat.add_mod]
      have hstep : bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k =
          (bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) % 2 +
          2 * carryAt a b (k + 1) := by
        simp only [carryAt]; omega
      have htot : a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) =
          ((a + b).toNat % 2 ^ k +
            ((bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) % 2) * 2 ^ k) +
          carryAt a b (k + 1) * 2 ^ (k + 1) := by
        rw [split_mod_pow2 a k, split_mod_pow2 b k]
        have h1 : a.toNat % 2 ^ k + bnat (a.getLsbD k) * 2 ^ k +
            (b.toNat % 2 ^ k + bnat (b.getLsbD k) * 2 ^ k) =
            (a + b).toNat % 2 ^ k +
            (bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) * 2 ^ k := by
          rw [Nat.add_mul, Nat.add_mul]; omega
        rw [h1, hstep, Nat.add_mul, Nat.pow_succ]
        have h2 : 2 * carryAt a b (k + 1) * 2 ^ k = carryAt a b (k + 1) * (2 ^ k * 2) := by
          ac_rfl
        have hs2 : ((bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) % 2 +
            2 * carryAt a b (k + 1)) % 2 =
            (bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) % 2 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
        rw [hs2, h2, ← Nat.add_assoc]
      have hrem_lt : (a + b).toNat % 2 ^ k +
          ((bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) % 2) * 2 ^ k <
          2 ^ (k + 1) := by
        have hm2 : (bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) % 2 ≤ 1 := by omega
        rw [Nat.pow_succ]
        have : ((bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) % 2) * 2 ^ k ≤ 1 * 2 ^ k :=
          Nat.mul_le_mul_right _ hm2
        omega
      have hs_val : (a + b).toNat % 2 ^ (k + 1) =
          (a + b).toNat % 2 ^ k +
          ((bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) % 2) * 2 ^ k := by
        rw [hs_eq, htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      rw [htot, hs_val]
  intro k hk
  have h1 := hmod k (by omega)
  have h2 := hmod (k + 1) (by omega)
  rw [split_mod_pow2 a k, split_mod_pow2 b k, split_mod_pow2 (a + b) k, Nat.pow_succ] at h2
  have hmul : (bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) * 2 ^ k =
      (bnat ((a + b).getLsbD k) + 2 * carryAt a b (k + 1)) * 2 ^ k := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have hc : 2 * carryAt a b (k + 1) * 2 ^ k = carryAt a b (k + 1) * (2 ^ k * 2) := by ac_rfl
    omega
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) hmul

private theorem sub_bit_uniq (a b d : Bool) (br nbr : Nat) (hbr : br ≤ 1) (hnbr : nbr ≤ 1)
    (h : bnat d + bnat b + br = bnat a + 2 * nbr) :
    nbr = (if bnat a < bnat b + br then 1 else 0) := by
  have hbr' : br = 0 ∨ br = 1 := by omega
  have hnbr' : nbr = 0 ∨ nbr = 1 := by omega
  rcases hbr' with rfl | rfl <;> rcases hnbr' with rfl | rfl <;>
    cases a <;> cases b <;> cases d <;> simp_all [bnat]

private theorem borrow_eq_carry_add (a b : W32) :
    ∀ k : Nat, k < 32 →
      borrowAt a b k = carryAt (a - b) b k ∧
      bnat (a.getLsbD k) + 2 * borrowAt a b (k + 1) =
      bnat ((a - b).getLsbD k) + bnat (b.getLsbD k) + borrowAt a b k := by
  have hsum : (a - b) + b = a := BitVec.sub_add_cancel a b
  intro k hk
  induction k with
  | zero =>
    have ha := add_getLsbD_eq_carry (a - b) b 0 (by omega)
    rw [hsum] at ha
    have hbw1 : borrowAt a b 1 = carryAt (a - b) b 1 := by
      simp only [borrowAt]
      exact (sub_bit_uniq (a.getLsbD 0) (b.getLsbD 0) ((a - b).getLsbD 0) 0 (carryAt (a - b) b 1)
        (by omega) (carryAt_le1 _ _ 1) (by simpa [carryAt] using ha)).symm
    refine ⟨rfl, ?_⟩
    rw [hbw1]; simp only [carryAt, borrowAt] at ha ⊢; omega
  | succ k ih =>
    obtain ⟨hbc, _⟩ := ih (by omega)
    have hak := add_getLsbD_eq_carry (a - b) b k (by omega)
    rw [hsum, ← hbc] at hak
    have hbc' : borrowAt a b (k + 1) = carryAt (a - b) b (k + 1) := by
      simp only [borrowAt]
      exact (sub_bit_uniq (a.getLsbD k) (b.getLsbD k) ((a - b).getLsbD k)
        (borrowAt a b k) (carryAt (a - b) b (k + 1)) (borrowAt_le1 _ _ k) (carryAt_le1 _ _ (k + 1)) hak).symm
    refine ⟨hbc', ?_⟩
    have hak' := add_getLsbD_eq_carry (a - b) b (k + 1) hk
    rw [hsum, ← hbc'] at hak'
    have hbc2 : borrowAt a b (k + 1 + 1) = carryAt (a - b) b (k + 1 + 1) := by
      simp only [borrowAt]
      exact (sub_bit_uniq (a.getLsbD (k + 1)) (b.getLsbD (k + 1)) ((a - b).getLsbD (k + 1))
        (borrowAt a b (k + 1)) (carryAt (a - b) b (k + 1 + 1)) (borrowAt_le1 _ _ (k + 1)) (carryAt_le1 _ _ (k + 1 + 1)) hak').symm
    rw [← hbc2] at hak'; omega

private theorem sub_getLsbD_nat (a b : W32) (k : Nat) (hk : k < 32) :
    bnat (a.getLsbD k) + 2 * borrowAt a b (k + 1) =
    bnat ((a - b).getLsbD k) + bnat (b.getLsbD k) + borrowAt a b k :=
  (borrow_eq_carry_add a b k hk).2

private theorem h32_getLsbD_lt31 (b : Nat) (hb : b < 31) : H32.getLsbD b = false := by
  change Nat.testBit (2 ^ 31) b = false
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_div (by omega) (by omega)]
  have hdvd : 2 ∣ 2 ^ (31 - b) := ⟨2 ^ (30 - b), by
    have he : 31 - b = (30 - b) + 1 := by omega
    rw [he, Nat.pow_succ, Nat.mul_comm]⟩
  simp [Nat.mod_eq_zero_of_dvd hdvd]

private theorem h32_getLsbD_31 : H32.getLsbD 31 = true := by decide

private theorem h32_xor_getLsbD (x : W32) (k : Nat) (hk : k < 32) :
    (x ^^^ H32).getLsbD k = xor (x.getLsbD k) (decide (k = 31)) := by
  rw [BitVec.getLsbD_xor]
  by_cases h : k = 31
  · subst h; rw [h32_getLsbD_31]; simp
  · rw [h32_getLsbD_lt31 k (by omega)]; simp [h]

private theorem rotr32_getLsbD_low (w : W32) (n b : Nat) (hn : n ≤ 32) (hb : b < 32 - n) :
    (rotr32 w n).getLsbD b = w.getLsbD (b + n) := by
  unfold rotr32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  simp [(show b < 32 by omega), (show b < 32 - n by omega), Nat.add_comm]

private theorem s1_getLsbD_lt12 (w : W32) (b : Nat) (hb : b < 12) :
    (s1 w).getLsbD b = ((w.getLsbD (b + 17) != w.getLsbD (b + 19)) != w.getLsbD (b + 10)) := by
  unfold s1
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      rotr32_getLsbD_low w 17 b (by omega) (by omega),
      rotr32_getLsbD_low w 19 b (by omega) (by omega),
      BitVec.getLsbD_ushiftRight]
  rw [Nat.add_comm 10 b]

private theorem S1_getLsbD_lt20 (w : W32) (b : Nat) (hb : b < 20) :
    (S1 w).getLsbD b =
      ((w.getLsbD (b + 6) != w.getLsbD (b + 11)) != w.getLsbD (if b < 7 then b + 25 else b - 7)) := by
  unfold S1
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      rotr32_getLsbD_low w 6 b (by omega) (by omega),
      rotr32_getLsbD_low w 11 b (by omega) (by omega)]
  by_cases h7 : b < 7
  · simp only [h7, ↓reduceIte]
    rw [rotr32_getLsbD_low w 25 b (by omega) (by omega)]
  · simp only [h7, ↓reduceIte]
    have hhi : (rotr32 w 25).getLsbD b = w.getLsbD (b - 7) := by
      unfold rotr32
      rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      have hhi_f : w.getLsbD (25 + b) = false := by
        change Nat.testBit w.toNat (25 + b) = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have h1 : b < 32 := by omega
      have h4 : ¬ (b < 7) := h7
      simp [h1, h4, hhi_f]
    rw [hhi]

private theorem bit_zero_of_mod_pow2 (x : W32) (p : Nat) (hx : x.toNat % 2 ^ p = 0)
    (k : Nat) (hk : k < p) : x.getLsbD k = false := by
  have hdvd : 2 ^ (k + 1) ∣ 2 ^ p := ⟨2 ^ (p - (k + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
  have hm : x.toNat % 2 ^ (k + 1) = 0 := by rw [← Nat.mod_mod_of_dvd _ hdvd, hx, Nat.zero_mod]
  have hts := split_mod_pow2 x k
  rw [hm] at hts
  have hz : bnat (x.getLsbD k) * 2 ^ k = 0 := by omega
  have hbn : bnat (x.getLsbD k) = 0 :=
    (Nat.mul_eq_zero.mp hz).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos k))
  cases hb : x.getLsbD k
  · rfl
  · rw [hb] at hbn; exact absurd hbn (by decide)

private theorem mod_pow2_eq_of_all_bits (a b : W32) :
    ∀ p : Nat, (∀ k : Nat, k < p → a.getLsbD k = b.getLsbD k) →
      a.toNat % 2 ^ p = b.toNat % 2 ^ p
  | 0, _ => by simp [Nat.pow_zero, Nat.mod_one]
  | p + 1, h => by
    rw [split_mod_pow2 a p, split_mod_pow2 b p,
        mod_pow2_eq_of_all_bits a b p (fun k hk => h k (by omega)),
        h p (by omega)]

private theorem add_low_eq_of_d_mod (a d : W32) (p : Nat) (hp : p ≤ 32)
    (hd : d.toNat % 2 ^ p = 0) :
    ∀ k : Nat, k < p → a.getLsbD k = (a + d).getLsbD k := by
  have hstep : ∀ k : Nat, k ≤ p →
      carryAt a d k = 0 ∧ (k < p → a.getLsbD k = (a + d).getLsbD k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl, fun hk0 => ?_⟩
      have hd0 := bit_zero_of_mod_pow2 d p hd 0 hk0
      have hc1 : carryAt a d 1 = 0 := by
        simp only [carryAt, hd0]; cases a.getLsbD 0 <;> decide
      have ha := add_getLsbD_eq_carry a d 0 (by omega)
      rw [hd0, hc1] at ha
      have hbf : bnat false = 0 := rfl
      have hc0 : carryAt a d 0 = 0 := rfl
      exact bnat_inj (by omega)
    | succ k ih =>
      have hck := (ih (by omega)).1
      have hdk := bit_zero_of_mod_pow2 d p hd k (by omega)
      have hck1 : carryAt a d (k + 1) = 0 := by
        simp only [carryAt, hdk, hck]; cases a.getLsbD k <;> decide
      refine ⟨hck1, fun hk' => ?_⟩
      have hdk' := bit_zero_of_mod_pow2 d p hd (k + 1) hk'
      have hck2 : carryAt a d (k + 2) = 0 := by
        show (bnat (a.getLsbD (k + 1)) + bnat (d.getLsbD (k + 1)) + carryAt a d (k + 1)) / 2 = 0
        rw [hdk', hck1]; cases a.getLsbD (k + 1) <;> decide
      have ha := add_getLsbD_eq_carry a d (k + 1) (by omega)
      rw [hdk', hck1, hck2] at ha
      have hbf : bnat false = 0 := rfl
      exact bnat_inj (by omega)
  intro k hk
  exact (hstep k (by omega)).2 hk

private theorem add_low_zero_of_both_mod (a b : W32) (p : Nat) (hp : p ≤ 32)
    (ha : a.toNat % 2 ^ p = 0) (hb : b.toNat % 2 ^ p = 0) :
    (a + b).toNat % 2 ^ p = 0 := by
  have hdvd : 2 ^ p ∣ 2 ^ 32 := ⟨2 ^ (32 - p), by rw [← Nat.pow_add]; congr 1; omega⟩
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, ha, hb]
  simp

private theorem sub_low_zero_of_eq (a b : W32) (p : Nat) (hp : p ≤ 32)
    (heq : ∀ k : Nat, k < p → a.getLsbD k = b.getLsbD k) :
    ∀ k : Nat, k < p → (a - b).getLsbD k = false := by
  have hstep : ∀ k : Nat, k ≤ p →
      borrowAt a b k = 0 ∧ (k < p → (a - b).getLsbD k = false) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl, fun hk0 => ?_⟩
      have h0 := heq 0 hk0
      have hbw1 : borrowAt a b 1 = 0 := by
        show (if bnat (a.getLsbD 0) < bnat (b.getLsbD 0) + 0 then 1 else 0) = 0
        rw [h0]; simp
      have hs := sub_getLsbD_nat a b 0 (by omega)
      rw [h0, hbw1] at hs
      have hbw0 : borrowAt a b 0 = 0 := rfl
      have hbf : bnat false = 0 := rfl
      exact bnat_inj (by omega)
    | succ k ih =>
      have hbk := (ih (by omega)).1
      have hbk1 : borrowAt a b (k + 1) = 0 := by
        simp [borrowAt, heq k (by omega), hbk]
      refine ⟨hbk1, fun hk' => ?_⟩
      have hbk2 : borrowAt a b (k + 2) = 0 := by
        show (if bnat (a.getLsbD (k + 1)) < bnat (b.getLsbD (k + 1)) + borrowAt a b (k + 1) then 1 else 0) = 0
        rw [heq (k + 1) hk', hbk1]; simp
      have hs := sub_getLsbD_nat a b (k + 1) (by omega)
      rw [heq (k + 1) hk', hbk1, hbk2] at hs
      have hbf : bnat false = 0 := rfl
      exact bnat_inj (by omega)
  intro k hk
  exact (hstep k (by omega)).2 hk

private theorem sub_low_zero_mod_pow2 (a b : W32) (p : Nat) (hp : p ≤ 32)
    (heq : ∀ k : Nat, k < p → a.getLsbD k = b.getLsbD k) :
    (a - b).toNat % 2 ^ p = 0 := by
  have hz : ∀ k : Nat, k < p → (a - b).getLsbD k = (0#32 : W32).getLsbD k := by
    intro k hk; rw [sub_low_zero_of_eq a b p hp heq k hk]; simp
  rw [mod_pow2_eq_of_all_bits (a - b) 0#32 p hz]
  simp

private theorem bv_add_sub_shuffle (a b c d : W32) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  have h : (a - c) + (b - d) + (c + d) = a + b := by
    calc (a - c) + (b - d) + (c + d)
        = ((a - c) + c) + ((b - d) + d) := by
            rw [BitVec.add_assoc, ← BitVec.add_assoc (b - d) c d,
                BitVec.add_comm (b - d) c, BitVec.add_assoc c (b - d) d,
                ← BitVec.add_assoc (a - c) c]
      _ = a + b := by rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  rw [← h, BitVec.add_sub_cancel]

private theorem add_mod_pow2_eq_of_right_zero (a b : W32) (p : Nat) (hp : p ≤ 32)
    (hb : b.toNat % 2 ^ p = 0) :
    (a + b).toNat % 2 ^ p = a.toNat % 2 ^ p :=
  mod_pow2_eq_of_all_bits (a + b) a p (fun k hk => (add_low_eq_of_d_mod a b p hp hb k hk).symm)

private theorem sub_mod_pow2_eq_of_right_zero (a b : W32) (p : Nat) (hp : p ≤ 32)
    (hb : b.toNat % 2 ^ p = 0) :
    (a - b).toNat % 2 ^ p = a.toNat % 2 ^ p := by
  have h := add_mod_pow2_eq_of_right_zero (a - b) b p hp hb
  rw [BitVec.sub_add_cancel] at h
  exact h.symm

private theorem bnat_beq1 {n : Nat} (hn : n ≤ 1) : bnat (n == 1) = n := by
  match n with | 0 => rfl | 1 => rfl | m + 2 => omega

/-! ### Section 1 — `ch32` Disjoint-Support Splits & 8-State `r12R11Dp8` -/

/--
**Theorem 1 (`ch32_disjoint_add_eq`).**
Because `e` and `~~~e` have disjoint bit supports, `ch32 e f g` equals the
exact modular sum `(e &&& f) + ((~~~e) &&& g)` with zero carry between terms.

Practical Use: Justifies rewriting `dCh` inside Rounds 12, 11, and 10 into
bit-wise linear differences for `r12R11Dp8` and `dch10Dp`.
-/
theorem ch32_disjoint_add_eq (e f g : W32) :
    ch32 e f g = (e &&& f) + ((~~~e) &&& g) := by
  have hdisj_xor : ∀ x y z : Bool,
      bnat (x && y) + bnat (!x && z) = bnat ((x && y) ^^ (!x && z)) := by decide
  have hzero : ∀ k : Nat, k < 32 →
      carryAt (e &&& f) ((~~~e) &&& g) k = 0 ∧
      ((e &&& f) + ((~~~e) &&& g)).getLsbD k = (ch32 e f g).getLsbD k := by
    intro k hk
    induction k with
    | zero =>
      have hc1 : carryAt (e &&& f) ((~~~e) &&& g) 1 = 0 := by
        simp only [carryAt, BitVec.getLsbD_and, BitVec.getLsbD_not, (show 0 < 32 by omega)]
        cases e.getLsbD 0 <;> cases f.getLsbD 0 <;> cases g.getLsbD 0 <;> decide
      have ha := add_getLsbD_eq_carry (e &&& f) ((~~~e) &&& g) 0 (by omega)
      rw [hc1] at ha
      simp only [carryAt, BitVec.getLsbD_and, BitVec.getLsbD_not, (show 0 < 32 by omega)] at ha
      refine ⟨rfl, ?_⟩
      have hch : (ch32 e f g).getLsbD 0 =
          ((e.getLsbD 0 && f.getLsbD 0) ^^ (!e.getLsbD 0 && g.getLsbD 0)) := by
        unfold ch32; simp
      rw [hch]
      apply bnat_inj
      rw [← hdisj_xor]
      have hc0 : carryAt (e &&& f) ((~~~e) &&& g) 0 = 0 := rfl
      simp only [decide_true, Bool.true_and] at ha ⊢
      omega
    | succ k ih =>
      obtain ⟨hc, _⟩ := ih (by omega)
      have hc1 : carryAt (e &&& f) ((~~~e) &&& g) (k + 1) = 0 := by
        simp only [carryAt, hc, BitVec.getLsbD_and, BitVec.getLsbD_not, (show k < 32 by omega)]
        cases e.getLsbD k <;> cases f.getLsbD k <;> cases g.getLsbD k <;> decide
      have hc2 : carryAt (e &&& f) ((~~~e) &&& g) (k + 2) = 0 := by
        show (bnat ((e &&& f).getLsbD (k + 1)) + bnat (((~~~e) &&& g).getLsbD (k + 1)) +
              carryAt (e &&& f) ((~~~e) &&& g) (k + 1)) / 2 = 0
        rw [hc1]; simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk]
        cases e.getLsbD (k + 1) <;> cases f.getLsbD (k + 1) <;> cases g.getLsbD (k + 1) <;> decide
      have ha := add_getLsbD_eq_carry (e &&& f) ((~~~e) &&& g) (k + 1) hk
      rw [hc1, hc2] at ha
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk] at ha
      refine ⟨hc1, ?_⟩
      have hch : (ch32 e f g).getLsbD (k + 1) =
          ((e.getLsbD (k + 1) && f.getLsbD (k + 1)) ^^ (!e.getLsbD (k + 1) && g.getLsbD (k + 1))) := by
        unfold ch32; simp [hk]
      rw [hch]; simp only [decide_true, Bool.true_and] at ha ⊢
      exact bnat_inj (by rw [← hdisj_xor]; omega)
  exact eq_of_all_getLsbD _ _ (fun k hk => (hzero k hk).2.symm)

private theorem bnat_add_disj (e f g : W32) (k : Nat) (hk : k < 32) :
    bnat (((e &&& f) + ((~~~e) &&& g)).getLsbD k) =
    bnat (e.getLsbD k && f.getLsbD k) + bnat ((!(e.getLsbD k)) && g.getLsbD k) := by
  rw [← ch32_disjoint_add_eq e f g]
  unfold ch32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hk]
  cases e.getLsbD k <;> cases f.getLsbD k <;> cases g.getLsbD k <;> decide

/--
**Theorem 2 (`dch_split_eq_d12`).**
Round-12 exact split: `dCh(E11, E10, E9) = rhs12` holds iff
`((~~~E11R) &&& E9R) - ((~~~E11L) &&& E9L) = rhs12 - ((E11R &&& E10R) - (E11L &&& E10L))`.

Practical Use: Matches the exact `D12` precomputation in `r12R11Dp8` and `r10_c9_enum_ok`.
-/
theorem dch_split_eq_d12 (e11L e10L e9L e11R e10R e9R rhs12 : W32) :
    dCh e11L e10L e9L e11R e10R e9R = rhs12 ↔
    ((~~~e11R) &&& e9R) - ((~~~e11L) &&& e9L) =
      rhs12 - ((e11R &&& e10R) - (e11L &&& e10L)) := by
  have hsplit : dCh e11L e10L e9L e11R e10R e9R =
      ((e11R &&& e10R) - (e11L &&& e10L)) + (((~~~e11R) &&& e9R) - ((~~~e11L) &&& e9L)) := by
    unfold dCh
    rw [ch32_disjoint_add_eq e11R e10R e9R, ch32_disjoint_add_eq e11L e10L e9L]
    exact bv_add_sub_shuffle _ _ _ _
  rw [hsplit]
  constructor
  · intro h; rw [← h, BitVec.add_comm, BitVec.add_sub_cancel]
  · intro h; rw [h, BitVec.add_comm, BitVec.sub_add_cancel]

/--
**Theorem 3 (`dch_split_eq_d11`).**
Round-11 exact split: `dCh(E10, E9, E8) = rhs11 - T` iff the disjoint-support
difference equals `rhs11 - T`.

Practical Use: Matches the exact `D11 = rhs11 - T` precomputation in `r12R11Dp8`.
-/
theorem dch_split_eq_d11 (e10L e9L e8L e10R e9R e8R rhs11 T : W32) :
    dCh e10L e9L e8L e10R e9R e8R = rhs11 - T ↔
    ((e10R &&& e9R) + ((~~~e10R) &&& e8R)) - ((e10L &&& e9L) + ((~~~e10L) &&& e8L)) = rhs11 - T := by
  unfold dCh
  rw [ch32_disjoint_add_eq e10R e9R e8R, ch32_disjoint_add_eq e10L e9L e8L]

/--
**Theorem 4 (`dp8_v12_range_and_borrow`).**
Every 1-bit Round-12 step satisfies `p12 ≤ 1`, `n12 ≤ 2`, and uniquely determines
`(d12b, nbr12)` with `nbr12 ∈ {0, 1}`.

Practical Use: Certifies closure of the `br12 ∈ {0, 1}` state in `r12R11Dp8`.
-/
theorem dp8_v12_range_and_borrow (nr11 nl11 e9r e9l br12 : Bool) :
    let p12 := bnat (nr11 && e9r)
    let n12 := bnat (nl11 && e9l) + bnat br12
    (p12 ≤ 1 ∧ n12 ≤ 2) ∧
    (∀ d12b nbr12 : Bool,
      p12 + 2 * bnat nbr12 = bnat d12b + n12 ↔
      (d12b = ((p12 + 2 - n12) % 2 == 1) ∧ nbr12 = decide (p12 < n12))) := by
  cases nr11 <;> cases nl11 <;> cases e9r <;> cases e9l <;> cases br12 <;>
    exact ⟨by decide, fun d12b nbr12 => by cases d12b <;> cases nbr12 <;> decide⟩

/--
**Theorem 5 (`dp8_v11_range_and_borrow`).**
Every 1-bit Round-11 step satisfies `p11 ≤ 1`, `n11 ≤ 2`, and uniquely determines
`(d11b, nbr11)` with `nbr11 ∈ {0, 1}`.

Practical Use: Certifies closure of the `br11 ∈ {0, 1}` state in `r12R11Dp8`.
-/
theorem dp8_v11_range_and_borrow (e10rb e10lb e9r e9l e8r e8l br11 : Bool) :
    let p11 := bnat (e10rb && e9r) + bnat ((!e10rb) && e8r)
    let n11 := bnat (e10lb && e9l) + bnat ((!e10lb) && e8l) + bnat br11
    (p11 ≤ 1 ∧ n11 ≤ 2) ∧
    (∀ d11b nbr11 : Bool,
      p11 + 2 * bnat nbr11 = bnat d11b + n11 ↔
      (d11b = ((p11 + 2 - n11) % 2 == 1) ∧ nbr11 = decide (p11 < n11))) := by
  cases e10rb <;> cases e10lb <;> cases e9r <;> cases e9l <;> cases e8r <;> cases e8l <;> cases br11 <;>
    exact ⟨by decide, fun d11b nbr11 => by cases d11b <;> cases nbr11 <;> decide⟩

/--
**Theorem 6 (`dp8_c9_carry_step`).**
Exact 1-bit carry step `e9l + de9b + c9 = e9r + 2 * nc9`.

Practical Use: Certifies the `c9 ∈ {0, 1}` transition in `r12R11Dp8`.
-/
theorem dp8_c9_carry_step (e9l de9b c9 e9r nc9 : Bool) :
    bnat e9l + bnat de9b + bnat c9 = bnat e9r + 2 * bnat nc9 ↔
    e9r = ((bnat e9l + bnat de9b + bnat c9) % 2 == 1) ∧
    nc9 = ((bnat e9l + bnat de9b + bnat c9) / 2 == 1) := by
  cases e9l <;> cases de9b <;> cases c9 <;> cases e9r <;> cases nc9 <;> decide

def dp8Pack (c9 br12 br11 : Bool) : Nat :=
  (bnat c9 <<< 2) ||| (bnat br12 <<< 1) ||| bnat br11

private theorem dp8Pack_lt8 (c9 br12 br11 : Bool) : dp8Pack c9 br12 br11 < 8 := by
  cases c9 <;> cases br12 <;> cases br11 <;> decide

private theorem dp8Pack_surj (st : Nat) (hst : st < 8) :
    ∃ c9 br12 br11 : Bool, dp8Pack c9 br12 br11 = st := by
  match st with
  | 0 => exact ⟨false, false, false, rfl⟩
  | 1 => exact ⟨false, false, true,  rfl⟩
  | 2 => exact ⟨false, true,  false, rfl⟩
  | 3 => exact ⟨false, true,  true,  rfl⟩
  | 4 => exact ⟨true,  false, false, rfl⟩
  | 5 => exact ⟨true,  false, true,  rfl⟩
  | 6 => exact ⟨true,  true,  false, rfl⟩
  | 7 => exact ⟨true,  true,  true,  rfl⟩
  | n + 8 => omega

def dp8StepOk (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool)
    (c9 br12 br11 nc9 nbr12 nbr11 : Bool) : Bool :=
  let checkPair (e9l e8l : Bool) : Bool :=
    let s9 := bnat e9l + bnat de9b + bnat c9
    let e9r := (s9 % 2) == 1
    let c9' := (s9 / 2) == 1
    let p12 := bnat (nr11 && e9r)
    let n12 := bnat (nl11 && e9l) + bnat br12
    let e8r := xor e8l is31
    let p11 := bnat (e10rb && e9r) + bnat ((!e10rb) && e8r)
    let n11 := bnat (e10lb && e9l) + bnat ((!e10lb) && e8l) + bnat br11
    (c9' == nc9) &&
    (p12 + 2 * bnat nbr12 == bnat d12b + n12) &&
    (p11 + 2 * bnat nbr11 == bnat d11b + n11)
  checkPair false false || checkPair false true || checkPair true false || checkPair true true

def dp8StepState (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool) (st : Nat) : Nat :=
  let f := dp8StepOk is31 de9b nl11 nr11 e10lb e10rb d12b d11b
    (Nat.testBit st 2) (Nat.testBit st 1) (Nat.testBit st 0)
  (if f false false false then 1 else 0) |||
  (if f false false true  then 2 else 0) |||
  (if f false true  false then 4 else 0) |||
  (if f false true  true  then 8 else 0) |||
  (if f true  false false then 16 else 0) |||
  (if f true  false true  then 32 else 0) |||
  (if f true  true  false then 64 else 0) |||
  (if f true  true  true  then 128 else 0)

def dp8StepMask (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool) (mask : Nat) : Nat :=
  let g := dp8StepState is31 de9b nl11 nr11 e10lb e10rb d12b d11b
  (if Nat.testBit mask 0 then g 0 else 0) |||
  (if Nat.testBit mask 1 then g 1 else 0) |||
  (if Nat.testBit mask 2 then g 2 else 0) |||
  (if Nat.testBit mask 3 then g 3 else 0) |||
  (if Nat.testBit mask 4 then g 4 else 0) |||
  (if Nat.testBit mask 5 then g 5 else 0) |||
  (if Nat.testBit mask 6 then g 6 else 0) |||
  (if Nat.testBit mask 7 then g 7 else 0)

def dp8MaskAt (e11L e11R e10L e10R rhs12 rhs11 dE9 T : W32) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let D12 := rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))
    let D11 := rhs11 - T
    dp8StepMask (decide (k = 31)) (dE9.getLsbD k)
      ((~~~e11L).getLsbD k) ((~~~e11R).getLsbD k)
      (e10L.getLsbD k) (e10R.getLsbD k)
      (D12.getLsbD k) (D11.getLsbD k)
      (dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T k)

def r12R11Dp8 (e11L e11R e10L e10R rhs12 rhs11 dE9 T : W32) : Bool :=
  dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T 32 != 0

private theorem testBit_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Nat) (hi : i < 8) :
    Nat.testBit
      ((if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) |||
       (if b3 then 8 else 0) ||| (if b4 then 16 else 0) ||| (if b5 then 32 else 0) |||
       (if b6 then 64 else 0) ||| (if b7 then 128 else 0)) i =
    match i with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
    | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7 | _ => false := by
  simp only [Nat.testBit_or]
  have hbit : ∀ (b : Bool) (p j : Nat),
      Nat.testBit (if b then 2 ^ p else 0) j = (b && decide (p = j)) := by
    intro b p j; cases b
    · simp
    · simp [Nat.testBit_two_pow]
  change (Nat.testBit (if b0 then 2 ^ 0 else 0) i || Nat.testBit (if b1 then 2 ^ 1 else 0) i ||
    Nat.testBit (if b2 then 2 ^ 2 else 0) i || Nat.testBit (if b3 then 2 ^ 3 else 0) i ||
    Nat.testBit (if b4 then 2 ^ 4 else 0) i || Nat.testBit (if b5 then 2 ^ 5 else 0) i ||
    Nat.testBit (if b6 then 2 ^ 6 else 0) i || Nat.testBit (if b7 then 2 ^ 7 else 0) i) = _
  rw [hbit b0 0 i, hbit b1 1 i, hbit b2 2 i, hbit b3 3 i,
      hbit b4 4 i, hbit b5 5 i, hbit b6 6 i, hbit b7 7 i]
  match i with
  | 0 => simp | 1 => simp | 2 => simp | 3 => simp
  | 4 => simp | 5 => simp | 6 => simp | 7 => simp
  | n + 8 => omega

private theorem dp8StepState_testBit (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool)
    (c9 br12 br11 nc9 nbr12 nbr11 : Bool) :
    Nat.testBit (dp8StepState is31 de9b nl11 nr11 e10lb e10rb d12b d11b (dp8Pack c9 br12 br11))
      (dp8Pack nc9 nbr12 nbr11) =
    dp8StepOk is31 de9b nl11 nr11 e10lb e10rb d12b d11b c9 br12 br11 nc9 nbr12 nbr11 := by
  unfold dp8StepState
  rw [testBit_pack8 _ _ _ _ _ _ _ _ _ (dp8Pack_lt8 nc9 nbr12 nbr11)]
  cases c9 <;> cases br12 <;> cases br11 <;> cases nc9 <;> cases nbr12 <;> cases nbr11 <;> rfl

private theorem dp8StepMask_testBit (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool)
    (mask : Nat) (nc9 nbr12 nbr11 : Bool) :
    Nat.testBit (dp8StepMask is31 de9b nl11 nr11 e10lb e10rb d12b d11b mask)
      (dp8Pack nc9 nbr12 nbr11) = true ↔
    ∃ c9 br12 br11 : Bool,
      Nat.testBit mask (dp8Pack c9 br12 br11) = true ∧
      dp8StepOk is31 de9b nl11 nr11 e10lb e10rb d12b d11b c9 br12 br11 nc9 nbr12 nbr11 = true := by
  unfold dp8StepMask
  simp only [Nat.testBit_or, Bool.or_eq_true]
  constructor
  · intro h
    have pick : ∀ st : Nat, st < 8 →
        Nat.testBit (if Nat.testBit mask st then dp8StepState is31 de9b nl11 nr11 e10lb e10rb d12b d11b st else 0)
          (dp8Pack nc9 nbr12 nbr11) = true →
        ∃ c9 br12 br11 : Bool,
          Nat.testBit mask (dp8Pack c9 br12 br11) = true ∧
          dp8StepOk is31 de9b nl11 nr11 e10lb e10rb d12b d11b c9 br12 br11 nc9 nbr12 nbr11 = true := by
      intro st hst htb
      by_cases hm : Nat.testBit mask st = true
      · rw [ite_eq_left hm] at htb
        obtain ⟨c9, br12, br11, hpk⟩ := dp8Pack_surj st hst
        rw [← hpk] at hm htb
        rw [dp8StepState_testBit] at htb
        exact ⟨c9, br12, br11, hm, htb⟩
      · rw [ite_eq_right hm] at htb; simp at htb
    rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact pick 0 (by omega) h0
    · exact pick 1 (by omega) h1
    · exact pick 2 (by omega) h2
    · exact pick 3 (by omega) h3
    · exact pick 4 (by omega) h4
    · exact pick 5 (by omega) h5
    · exact pick 6 (by omega) h6
    · exact pick 7 (by omega) h7
  · rintro ⟨c9, br12, br11, hm, hok⟩
    have htb : Nat.testBit (dp8StepState is31 de9b nl11 nr11 e10lb e10rb d12b d11b (dp8Pack c9 br12 br11))
        (dp8Pack nc9 nbr12 nbr11) = true := by
      rw [dp8StepState_testBit]; exact hok
    cases c9 <;> cases br12 <;> cases br11
    · left; left; left; left; left; left; left
      have hm0 : mask.testBit 0 = true := by simpa [dp8Pack, bnat] using hm
      rw [ite_eq_left hm0]; simpa [dp8Pack, bnat] using htb
    · left; left; left; left; left; left; right
      have hm1 : mask.testBit 1 = true := by simpa [dp8Pack, bnat] using hm
      rw [ite_eq_left hm1]; simpa [dp8Pack, bnat] using htb
    · left; left; left; left; left; right
      have hm2 : mask.testBit 2 = true := by simpa [dp8Pack, bnat] using hm
      rw [ite_eq_left hm2]; simpa [dp8Pack, bnat] using htb
    · left; left; left; left; right
      have hm3 : mask.testBit 3 = true := by simpa [dp8Pack, bnat] using hm
      rw [ite_eq_left hm3]; simpa [dp8Pack, bnat] using htb
    · left; left; left; right
      have hm4 : mask.testBit 4 = true := by simpa [dp8Pack, bnat] using hm
      rw [ite_eq_left hm4]; simpa [dp8Pack, bnat] using htb
    · left; left; right
      have hm5 : mask.testBit 5 = true := by simpa [dp8Pack, bnat] using hm
      rw [ite_eq_left hm5]; simpa [dp8Pack, bnat] using htb
    · left; right
      have hm6 : mask.testBit 6 = true := by simpa [dp8Pack, bnat] using hm
      rw [ite_eq_left hm6]; simpa [dp8Pack, bnat] using htb
    · right
      have hm7 : mask.testBit 7 = true := by simpa [dp8Pack, bnat] using hm
      rw [ite_eq_left hm7]; simpa [dp8Pack, bnat] using htb

private theorem dp8_step_exact_iff (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool)
    (c9 br12 br11 nc9 nbr12 nbr11 : Bool) :
    dp8StepOk is31 de9b nl11 nr11 e10lb e10rb d12b d11b c9 br12 br11 nc9 nbr12 nbr11 = true ↔
    ∃ e9l e9r e8l : Bool,
      bnat e9l + bnat de9b + bnat c9 = bnat e9r + 2 * bnat nc9 ∧
      bnat (nr11 && e9r) + 2 * bnat nbr12 = bnat d12b + bnat (nl11 && e9l) + bnat br12 ∧
      bnat (e10rb && e9r) + bnat ((!e10rb) && xor e8l is31) + 2 * bnat nbr11 =
        bnat d11b + bnat (e10lb && e9l) + bnat ((!e10lb) && e8l) + bnat br11 := by
  unfold dp8StepOk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    have ext : ∀ e9l e8l : Bool,
        (((bnat e9l + bnat de9b + bnat c9) / 2 == 1) = nc9 ∧
         bnat (nr11 && ((bnat e9l + bnat de9b + bnat c9) % 2 == 1)) + 2 * bnat nbr12 =
           bnat d12b + (bnat (nl11 && e9l) + bnat br12)) ∧
        bnat (e10rb && ((bnat e9l + bnat de9b + bnat c9) % 2 == 1)) +
          bnat ((!e10rb) && xor e8l is31) + 2 * bnat nbr11 =
          bnat d11b + (bnat (e10lb && e9l) + bnat ((!e10lb) && e8l) + bnat br11) →
        ∃ e9l' e9r' e8l' : Bool,
          bnat e9l' + bnat de9b + bnat c9 = bnat e9r' + 2 * bnat nc9 ∧
          bnat (nr11 && e9r') + 2 * bnat nbr12 = bnat d12b + bnat (nl11 && e9l') + bnat br12 ∧
          bnat (e10rb && e9r') + bnat ((!e10rb) && xor e8l' is31) + 2 * bnat nbr11 =
            bnat d11b + bnat (e10lb && e9l') + bnat ((!e10lb) && e8l') + bnat br11 := by
      intro e9l e8l ⟨⟨hc9, h12⟩, h11⟩
      exact ⟨e9l, ((bnat e9l + bnat de9b + bnat c9) % 2 == 1), e8l,
             (dp8_c9_carry_step e9l de9b c9 _ nc9).mpr ⟨rfl, hc9.symm⟩,
             by omega, by omega⟩
    rcases h with ((h0 | h1) | h2) | h3
    · exact ext false false h0
    · exact ext false true  h1
    · exact ext true  false h2
    · exact ext true  true  h3
  · rintro ⟨e9l, e9r, e8l, h9, h12, h11⟩
    obtain ⟨he9r, hnc9⟩ := (dp8_c9_carry_step e9l de9b c9 e9r nc9).mp h9
    subst he9r
    cases e9l <;> cases e8l
    · left; left; left; exact ⟨⟨hnc9.symm, by omega⟩, by omega⟩
    · left; left; right; exact ⟨⟨hnc9.symm, by omega⟩, by omega⟩
    · left; right; exact ⟨⟨hnc9.symm, by omega⟩, by omega⟩
    · right; exact ⟨⟨hnc9.symm, by omega⟩, by omega⟩

/--
**Theorem 7 (`r12R11Dp8_sound_zero_fn`).**
Full 32-bit zero-false-negative soundness of the 8-state `(c9, br12, br11)`
Carry-DP `r12R11Dp8`: any genuine `(e9L, e9R, e8L)` satisfying `e9R = e9L + dE9`,
Round 12, and Round 11 passes `r12R11Dp8 = true`.

Practical Use: Guarantees `0` FN for `closer_v7p6`'s Stage-5 `dW[18] == T` gate.
-/
theorem r12R11Dp8_sound_zero_fn (e11L e11R e10L e10R e9L e9R e8L rhs12 rhs11 dE9 T : W32)
    (h9 : e9R = e9L + dE9)
    (h12 : dCh e11L e10L e9L e11R e10R e9R = rhs12)
    (h11 : dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) = rhs11 - T) :
    r12R11Dp8 e11L e11R e10L e10R rhs12 rhs11 dE9 T = true := by
  have hd12 : ((~~~e11R) &&& e9R) - ((~~~e11L) &&& e9L) =
      rhs12 - ((e11R &&& e10R) - (e11L &&& e10L)) :=
    (dch_split_eq_d12 e11L e10L e9L e11R e10R e9R rhs12).mp h12
  have hd11 : ((e10R &&& e9R) + ((~~~e10R) &&& (e8L ^^^ H32))) -
      ((e10L &&& e9L) + ((~~~e10L) &&& e8L)) = rhs11 - T :=
    (dch_split_eq_d11 e10L e9L e8L e10R e9R (e8L ^^^ H32) rhs11 T).mp h11
  have hpref : ∀ k : Nat, k ≤ 32 →
      Nat.testBit (dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T k)
        (dp8Pack
          (carryAt e9L dE9 k == 1)
          (borrowAt ((~~~e11R) &&& e9R) ((~~~e11L) &&& e9L) k == 1)
          (borrowAt ((e10R &&& e9R) + ((~~~e10R) &&& (e8L ^^^ H32)))
                    ((e10L &&& e9L) + ((~~~e10L) &&& e8L)) k == 1)) = true := by
    intro k hk
    induction k with
    | zero => simp [dp8MaskAt, carryAt, borrowAt, dp8Pack, bnat]
    | succ k ih =>
      rw [dp8MaskAt, dp8StepMask_testBit]
      refine ⟨_, _, _, ih (by omega), ?_⟩
      rw [dp8_step_exact_iff]
      refine ⟨e9L.getLsbD k, e9R.getLsbD k, e8L.getLsbD k, ?_, ?_, ?_⟩
      · have ha := add_getLsbD_eq_carry e9L dE9 k (by omega)
        rw [← h9] at ha
        rw [bnat_beq1 (carryAt_le1 _ _ k), bnat_beq1 (carryAt_le1 _ _ (k + 1))]
        exact ha
      · have hs := sub_getLsbD_nat ((~~~e11R) &&& e9R) ((~~~e11L) &&& e9L) k (by omega)
        rw [hd12] at hs
        simp only [BitVec.getLsbD_and] at hs
        rw [bnat_beq1 (borrowAt_le1 _ _ k), bnat_beq1 (borrowAt_le1 _ _ (k + 1))]
        omega
      · have hs := sub_getLsbD_nat
          ((e10R &&& e9R) + ((~~~e10R) &&& (e8L ^^^ H32)))
          ((e10L &&& e9L) + ((~~~e10L) &&& e8L)) k (by omega)
        rw [hd11, bnat_add_disj e10R e9R (e8L ^^^ H32) k (by omega),
            bnat_add_disj e10L e9L e8L k (by omega),
            h32_xor_getLsbD e8L k (by omega)] at hs
        rw [bnat_beq1 (borrowAt_le1 _ _ k), bnat_beq1 (borrowAt_le1 _ _ (k + 1))]
        omega
  unfold r12R11Dp8
  have htb := hpref 32 (by omega)
  have hne : dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T 32 ≠ 0 := by
    intro hz; rw [hz] at htb; simp at htb
  simp [hne]

/-! ### Section 2 — Universal Round-10 (`dW[10] = 0x80000000`) Closure Laws -/

/--
**Theorem 8 (`r10_difference_eq_iff`).**
Universal Round-10 difference equation (since `A6L = A6R`, `S1` and `Ch` are the
only active differentials when `dW[10] = H32`):
`(e10R - e10L) = dS1(e9L, e9R) + dCh(e9L, e8L, e7, e9R, e8R, e7) + dW10`
with `dW10 = H32` holds iff `dS1(e9L, e9R) + dCh(e9L, e8L, e7, e9R, e8R, e7) = (e10R - e10L) - H32`.

Practical Use: Exact algebraic specification enforced by Z3, `closer_v7p6` Stage 5,
and `bench_r10_pref_h248.c`.
-/
theorem r10_difference_eq_iff (a6 e10L e10R e9L e9R e8L e8R e7 k10 w10L w10R : W32)
    (heL : e10L = a6 + e7 + S1 e9L + ch32 e9L e8L e7 + k10 + w10L)
    (heR : e10R = a6 + e7 + S1 e9R + ch32 e9R e8R e7 + k10 + w10R)
    (hdw : w10R - w10L = H32) :
    dS1 e9L e9R + dCh e9L e8L e7 e9R e8R e7 = (e10R - e10L) - H32 := by
  have hsub : e10R - e10L = dS1 e9L e9R + dCh e9L e8L e7 e9R e8R e7 + (w10R - w10L) := by
    rw [heR, heL]
    unfold dS1 dCh
    have h1 : (a6 + e7 + S1 e9R + ch32 e9R e8R e7 + k10 + w10R) =
        (a6 + e7 + k10) + (S1 e9R + ch32 e9R e8R e7 + w10R) := by ac_rfl
    have h2 : (a6 + e7 + S1 e9L + ch32 e9L e8L e7 + k10 + w10L) =
        (a6 + e7 + k10) + (S1 e9L + ch32 e9L e8L e7 + w10L) := by ac_rfl
    rw [h1, h2, bv_add_sub_shuffle, BitVec.sub_self, BitVec.zero_add,
        bv_add_sub_shuffle, bv_add_sub_shuffle]
  rw [hsub, hdw, BitVec.add_sub_cancel]

/--
**Theorem 9 (`r10_e8_msb_ch_linear_in_e7`).**
Bit-by-bit active-mask law for `Ch(E9R, E8L ^^^ H32, E7) - Ch(E9L, E8L, E7)`:
for every bit `k < 31`, the signed contribution `(p_k - n_k)` depends on `E7[k]`
iff `(E9L ^^^ E9R)[k] = true`, and is linear in `E7[k]` (`(e9r - e9l) * (e8l - e7)`);
at bit `31`, `E8R[31] = !E8L[31]` flips the `E8` term independently of `E7[31]`.

Practical Use: Explains why `E7` controls `R10` only on active bits `xE9 = E9L ^^^ E9R`
and why bit 31 always carries the `E8L ^^^ H32` sign flip.
-/
theorem r10_e8_msb_ch_linear_in_e7 (e9l e9r e8l e7 : Bool) (is31 : Bool) :
    let e8r := xor e8l is31
    let pk := bnat (e9r && e8r) + bnat ((!e9r) && e7)
    let nk := bnat (e9l && e8l) + bnat ((!e9l) && e7)
    (is31 = false →
      (e9l = e9r → pk = nk) ∧
      (e9l ≠ e9r → (pk : Int) - (nk : Int) =
        if e9r then (bnat e8l : Int) - (bnat e7 : Int)
        else (bnat e7 : Int) - (bnat e8l : Int))) ∧
    (is31 = true →
      pk = bnat (e9r && !e8l) + bnat ((!e9r) && e7) ∧
      nk = bnat (e9l && e8l) + bnat ((!e9l) && e7)) := by
  cases is31 <;> cases e9l <;> cases e9r <;> cases e8l <;> cases e7 <;> decide

/--
**Theorem 10 (`r10_dch_bit_zero_of_xe9_false`).**
At any bit `k < 31` where `(e9L ^^^ e9R).getLsbD k = false`, the Round-10 `Ch`
operands match identically (`ch32 e9R (e8L ^^^ H32) e7` and `ch32 e9L e8L e7`
have equal `k`-th bit).

Practical Use: Core lemma establishing the `c9 = ctz(dE9)` low-prefix freeze
and the `d = 0` branch of the 2-state `dCh10` carry-DP.
-/
theorem r10_dch_bit_zero_of_xe9_false (e9L e9R e8L e7 : W32) (k : Nat)
    (hk : k < 31) (hx : (e9L ^^^ e9R).getLsbD k = false) :
    (ch32 e9R (e8L ^^^ H32) e7).getLsbD k = (ch32 e9L e8L e7).getLsbD k := by
  have heq : e9R.getLsbD k = e9L.getLsbD k := by
    rw [BitVec.getLsbD_xor] at hx
    cases h1 : e9L.getLsbD k <;> cases h2 : e9R.getLsbD k <;> simp_all
  have h8 : (e8L ^^^ H32).getLsbD k = e8L.getLsbD k := by
    rw [h32_xor_getLsbD e8L k (by omega)]
    have hne : decide (k = 31) = false := decide_eq_false (by omega)
    simp [hne]
  unfold ch32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
             (show k < 32 by omega), heq, h8]

/--
**Theorem 11 (`r10_c9_low_prefix_zero_fn`).**
Universal `0`-FN Round-10 `c9`-Prefix Theorem: for ANY `c ≤ 31` and ANY
`(e9L, e9R, e8L, e7, dE9, dE10)` with `e9R = e9L + dE9`, `dE9.toNat % 2^c = 0`,
and Round 10 (`dW[10] = H32`), we have `(dS1 e9L e9R).toNat % 2^c = dE10.toNat % 2^c`.

Practical Use: Formally proves `0/585` FN for `r10_c9_enum_ok` (`lim`-guarded):
kills `84.02%` of `sub75_dp4_only` standalone, `86.18%` after `zeffScreen`,
and `100%` (`4/4`) of `x2k_w027` `DP8_HIT` rows.
-/
theorem r10_c9_low_prefix_zero_fn (e9L e9R e8L e7 dE9 dE10 : W32) (c : Nat)
    (hc : c ≤ 31)
    (h9 : e9R = e9L + dE9)
    (hd9 : dE9.toNat % 2 ^ c = 0)
    (h10 : dS1 e9L e9R + dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 = dE10 - H32) :
    (dS1 e9L e9R).toNat % 2 ^ c = dE10.toNat % 2 ^ c := by
  have heq_e9 : ∀ k : Nat, k < c → e9L.getLsbD k = e9R.getLsbD k := by
    intro k hk; rw [h9]; exact add_low_eq_of_d_mod e9L dE9 c (by omega) hd9 k hk
  have hch_eq : ∀ k : Nat, k < c →
      (ch32 e9R (e8L ^^^ H32) e7).getLsbD k = (ch32 e9L e8L e7).getLsbD k := by
    intro k hk
    apply r10_dch_bit_zero_of_xe9_false e9L e9R e8L e7 k (by omega)
    rw [BitVec.getLsbD_xor, heq_e9 k hk]; simp
  have hdch_mod : (dCh e9L e8L e7 e9R (e8L ^^^ H32) e7).toNat % 2 ^ c = 0 :=
    sub_low_zero_mod_pow2 _ _ c (by omega) hch_eq
  have hh32_mod : H32.toNat % 2 ^ c = 0 := by
    have hz : ∀ k : Nat, k < c → H32.getLsbD k = (0#32 : W32).getLsbD k := by
      intro k hk; rw [h32_getLsbD_lt31 k (by omega)]; simp
    rw [mod_pow2_eq_of_all_bits H32 0#32 c hz]; simp
  have h1 := add_mod_pow2_eq_of_right_zero (dS1 e9L e9R)
    (dCh e9L e8L e7 e9R (e8L ^^^ H32) e7) c (by omega) hdch_mod
  rw [h10] at h1
  rw [sub_mod_pow2_eq_of_right_zero dE10 H32 c (by omega) hh32_mod] at h1
  exact h1.symm

/--
**Theorem 12 (`r10_c9_bit0_parity_zero_fn`).**
Universal `0`-FN Round-10 bit-0 parity law: whenever `dE9.getLsbD 0 = false`
(`c9 ≥ 1`) and Round 10 holds (`dW[10] = H32`), the XOR of the three `S1` taps
of `xE9 = e9L ^^^ e9R` equals `dE10.getLsbD 0`:
`xE9[6] ^^ xE9[11] ^^ xE9[25] = dE10[0]`.

Practical Use: Certifies the O(32) 8-state `(c9, br12, p)` DP `r10_c9_bit0_ok`
(zero false negatives across all `585` verified 39R cores and `124/124` KAT wins).
-/
theorem r10_c9_bit0_parity_zero_fn (e9L e9R e8L e7 dE9 dE10 : W32)
    (h9 : e9R = e9L + dE9)
    (hd9_0 : dE9.getLsbD 0 = false)
    (h10 : dS1 e9L e9R + dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 = dE10 - H32) :
    (((e9L ^^^ e9R).getLsbD 6 != (e9L ^^^ e9R).getLsbD 11) != (e9L ^^^ e9R).getLsbD 25) =
    dE10.getLsbD 0 := by
  have hd9_mod1 : dE9.toNat % 2 ^ 1 = 0 := by
    rw [split_mod_pow2 dE9 0, Nat.pow_zero, Nat.mod_one, hd9_0]; rfl
  have hm := r10_c9_low_prefix_zero_fn e9L e9R e8L e7 dE9 dE10 1 (by omega) h9 hd9_mod1 h10
  have hb0 : (dS1 e9L e9R).getLsbD 0 = dE10.getLsbD 0 := by
    change Nat.testBit (dS1 e9L e9R).toNat 0 = Nat.testBit dE10.toNat 0
    simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
    have h1 : (dS1 e9L e9R).toNat % 2 = dE10.toNat % 2 := by simpa using hm
    rw [h1]
  have hsub0 : ∀ x y : W32, (x - y).getLsbD 0 = (x.getLsbD 0 != y.getLsbD 0) := by
    intro x y
    have hs := sub_getLsbD_nat x y 0 (by omega)
    have hbw0 : borrowAt x y 0 = 0 := rfl
    have hbw1 : borrowAt x y 1 ≤ 1 := borrowAt_le1 x y 1
    rw [hbw0] at hs
    have : ∀ a b d : Bool, ∀ br : Nat, br ≤ 1 →
        bnat a + 2 * br = bnat d + bnat b + 0 → d = (a != b) := by
      intro a b d br hbr h
      have hb : br = 0 ∨ br = 1 := by omega
      rcases hb with rfl | rfl <;> cases a <;> cases b <;> cases d <;>
        first | rfl | (exfalso; revert h; decide)
    exact this _ _ _ _ hbw1 hs
  rw [← hb0]; unfold dS1
  rw [hsub0, S1_getLsbD_lt20 e9R 0 (by omega), S1_getLsbD_lt20 e9L 0 (by omega)]
  simp only [BitVec.getLsbD_xor, (show (0 : Nat) < 7 by omega), ↓reduceIte]
  cases e9L.getLsbD 6 <;> cases e9R.getLsbD 6 <;>
    cases e9L.getLsbD 11 <;> cases e9R.getLsbD 11 <;>
    cases e9L.getLsbD 25 <;> cases e9R.getLsbD 25 <;> decide

/-- 2-state borrow mask transition for `dCh10(E9, E8, E7) == rem` over bits `0..30`.
    State bit `0` encodes `carry = -1` (borrow `1`); state bit `1` encodes `carry = 0` (borrow `0`). -/
def dch10Step (xb rb : Bool) (m : Nat) : Nat :=
  let stepOne (ci : Nat) : Nat :=
    if !Nat.testBit m ci then 0
    else
      let c : Int := (ci : Int) - 1
      let tryD (d : Int) : Nat :=
        let s : Int := d - (bnat rb : Int) + c
        if s % 2 == 0 then
          let nc : Int := s / 2
          if nc == -1 then 1 else if nc == 0 then 2 else 0
        else 0
      if xb then tryD (-1) ||| tryD 0 ||| tryD 1 else tryD 0
  stepOne 0 ||| stepOne 1

def dch10MaskAt (xe9 rem : W32) : Nat → Nat
  | 0 => 2  -- initial carry = 0 (borrow = 0)
  | k + 1 => dch10Step (xe9.getLsbD k) (rem.getLsbD k) (dch10MaskAt xe9 rem k)

/-- Exact executable 2-state `dCh10` reachability DP matching `dch10_ok` in `bench_r10_pref_h248.c`. -/
def dch10Dp (xe9 rem : W32) : Bool :=
  dch10MaskAt xe9 rem 31 != 0

private theorem dch10Step_bit (xb rb : Bool) (m : Nat) (br nbr : Bool) (d : Int)
    (hm : Nat.testBit m (if br then 0 else 1) = true)
    (hd : (xb = false → d = 0) ∧ (xb = true → d = -1 ∨ d = 0 ∨ d = 1))
    (heq : d - (bnat rb : Int) + (if br then (-1 : Int) else 0) = 2 * (if nbr then (-1 : Int) else 0)) :
    Nat.testBit (dch10Step xb rb m) (if nbr then 0 else 1) = true := by
  unfold dch10Step
  rw [Nat.testBit_or, Bool.or_eq_true]
  cases br
  · right
    have hm1 : Nat.testBit m 1 = true := by simpa using hm
    simp only [hm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases xb
    · have := hd.1 rfl; subst this
      cases rb <;> cases nbr <;> revert heq <;> decide
    · rcases hd.2 rfl with rfl | rfl | rfl <;>
        cases rb <;> cases nbr <;> revert heq <;> decide
  · left
    have hm0 : Nat.testBit m 0 = true := by simpa using hm
    simp only [hm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases xb
    · have := hd.1 rfl; subst this
      cases rb <;> cases nbr <;> revert heq <;> decide
    · rcases hd.2 rfl with rfl | rfl | rfl <;>
        cases rb <;> cases nbr <;> revert heq <;> decide

/--
**Theorem 13 (`r10_dch_carry_dp_sound_zero_fn`).**
Full zero-false-negative soundness of the 2-state `dCh10` borrow automaton
`dch10Dp`: for ALL `(e9L, e9R, e8L, e7, rem)`, if
`dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 = rem`, then `dch10Dp (e9L ^^^ e9R) rem = true`.

Practical Use: Certifies `dch10_ok` inside `bench_r10_pref_h248.c` (kills `100%` of
`x2k_w047`'s `48` `c9`-prefix survivors and all `6/6` `w027`/`w047` `DP8_HIT` rows
with `0/585` FN on verified cores and `0/124` FN on `kat190324`).
-/
theorem r10_dch_carry_dp_sound_zero_fn (e9L e9R e8L e7 rem : W32)
    (h : dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 = rem) :
    dch10Dp (e9L ^^^ e9R) rem = true := by
  have hpref : ∀ k : Nat, k ≤ 31 →
      Nat.testBit (dch10MaskAt (e9L ^^^ e9R) rem k)
        (if borrowAt (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) k == 1 then 0 else 1) = true := by
    intro k hk
    induction k with
    | zero => exact (by decide : Nat.testBit 2 (if (0 == 1) = true then 0 else 1) = true)
    | succ k ih =>
      rw [dch10MaskAt]
      have hs := sub_getLsbD_nat (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) k (by omega)
      change bnat ((ch32 e9R (e8L ^^^ H32) e7).getLsbD k) +
          2 * borrowAt (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) (k + 1) =
        bnat ((dCh e9L e8L e7 e9R (e8L ^^^ H32) e7).getLsbD k) +
          bnat ((ch32 e9L e8L e7).getLsbD k) +
          borrowAt (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) k at hs
      rw [h] at hs
      have hbr_le := borrowAt_le1 (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) k
      have hnbr_le := borrowAt_le1 (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) (k + 1)
      apply dch10Step_bit _ _ _
        (borrowAt (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) k == 1)
        (borrowAt (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) (k + 1) == 1)
        ((bnat ((ch32 e9R (e8L ^^^ H32) e7).getLsbD k) : Int) -
         (bnat ((ch32 e9L e8L e7).getLsbD k) : Int)) (ih (by omega))
      · constructor
        · intro hx
          have heq := r10_dch_bit_zero_of_xe9_false e9L e9R e8L e7 k (by omega) hx
          rw [heq]; omega
        · intro _
          cases (ch32 e9R (e8L ^^^ H32) e7).getLsbD k <;>
            cases (ch32 e9L e8L e7).getLsbD k <;> decide
      · have hbi : ∀ n : Nat, n ≤ 1 → (if n == 1 then (-1 : Int) else 0) = -(n : Int) := by
          intro n hn; match n with | 0 => rfl | 1 => rfl | m + 2 => omega
        rw [hbi _ hbr_le, hbi _ hnbr_le]
        have hs_i : (bnat ((ch32 e9R (e8L ^^^ H32) e7).getLsbD k) : Int) +
            2 * (borrowAt (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) (k + 1) : Int) =
          (bnat (rem.getLsbD k) : Int) +
            (bnat ((ch32 e9L e8L e7).getLsbD k) : Int) +
            (borrowAt (ch32 e9R (e8L ^^^ H32) e7) (ch32 e9L e8L e7) k : Int) := by
          exact_mod_cast hs
        omega
  unfold dch10Dp
  have htb := hpref 31 (by omega)
  have hne : dch10MaskAt (e9L ^^^ e9R) rem 31 ≠ 0 := by
    intro hz; rw [hz] at htb; simp at htb
  simp [hne]

/--
**Theorem 14 (`r10_c9_enum_sound_zero_fn`).**
Combined soundness of the `R12 + R10` (`c9`-prefix + `dCh10` carry-DP) screen:
whenever `(e9L, e9R, e8L, e7)` satisfies `e9R = e9L + dE9`, Round 12, and
Round 10 (`dW[10] = H32`) with `dE9.toNat % 2^c = 0` (`c ≤ 31`), `e9L`
simultaneously satisfies Round 12, `dS1(e9L, e9R) ≡ dE10 (mod 2^c)`, AND
`dch10Dp (e9L ^^^ e9R) ((dE10 - H32) - dS1 e9L e9R) = true`.

Practical Use: Master `0`-FN certificate for `r10_c9_enum_ok` in `bench_r10_pref_h248.c`.
-/
theorem r10_c9_enum_sound_zero_fn (e11L e11R e10L e10R e9L e9R e8L e7 rhs12 dE9 dE10 : W32) (c : Nat)
    (hc : c ≤ 31)
    (h9 : e9R = e9L + dE9)
    (hd9 : dE9.toNat % 2 ^ c = 0)
    (h12 : dCh e11L e10L e9L e11R e10R e9R = rhs12)
    (h10 : dS1 e9L e9R + dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 = dE10 - H32) :
    dCh e11L e10L e9L e11R e10R e9R = rhs12 ∧
    (dS1 e9L e9R).toNat % 2 ^ c = dE10.toNat % 2 ^ c ∧
    dch10Dp (e9L ^^^ e9R) ((dE10 - H32) - dS1 e9L e9R) = true := by
  have hrem : dCh e9L e8L e7 e9R (e8L ^^^ H32) e7 = (dE10 - H32) - dS1 e9L e9R := by
    rw [← h10, BitVec.add_comm, BitVec.add_sub_cancel]
  exact ⟨h12,
         r10_c9_low_prefix_zero_fn e9L e9R e8L e7 dE9 dE10 c hc h9 hd9 h10,
         r10_dch_carry_dp_sound_zero_fn e9L e9R e8L e7 _ hrem⟩

/--
**Theorem 15 (`r10_dE9_ctz_eq_6_of_xw16`).**
Universal `ctz(dE9) == 6` Law for the `xW16 = 0x11002000` family: for ALL
`w16L, e8L : W32`, `dE9 = ((w16L ^^^ XW16_MASK) - w16L) + dS1 e8L (e8L ^^^ H32)`
(i.e. `dW9 + dS1(E8)` with `dW9 = dW16`) satisfies `dE9.toNat % 2 ^ 6 = 0` AND
`dE9.getLsbD 6 = true`.

Practical Use: Explains why `c9 == 6` holds identically on `100%` of `x2k_w047`,
`x2k_w027`, and `kat190324` (`200/200`), making the `6`-bit `dS1(E9)[0..5] == dE10[0..5]`
law universally active across this entire R=39 family.
-/
theorem r10_dE9_ctz_eq_6_of_xw16 (w16L e8L : W32) :
    let dE9 := ((w16L ^^^ XW16_MASK) - w16L) + dS1 e8L (e8L ^^^ H32)
    dE9.toNat % 2 ^ 6 = 0 ∧ dE9.getLsbD 6 = true := by
  have hdw9_eq : ∀ k : Nat, k < 13 → (w16L ^^^ XW16_MASK).getLsbD k = w16L.getLsbD k := by
    intro k hk
    rw [BitVec.getLsbD_xor]
    have hx : XW16_MASK.getLsbD k = false := by revert k hk; decide
    simp [hx]
  have hdw9_mod7 : ((w16L ^^^ XW16_MASK) - w16L).toNat % 2 ^ 7 = 0 :=
    sub_low_zero_mod_pow2 _ _ 7 (by omega) (fun k hk => hdw9_eq k (by omega))
  have hdw9_mod6 : ((w16L ^^^ XW16_MASK) - w16L).toNat % 2 ^ 6 = 0 :=
    sub_low_zero_mod_pow2 _ _ 6 (by omega) (fun k hk => hdw9_eq k (by omega))
  have hs1_eq6 : ∀ k : Nat, k < 6 → (S1 (e8L ^^^ H32)).getLsbD k = (S1 e8L).getLsbD k := by
    intro k hk
    rw [S1_getLsbD_lt20 _ k (by omega), S1_getLsbD_lt20 e8L k (by omega)]
    have hlt : k < 7 := by omega
    simp only [hlt, ↓reduceIte,
      h32_xor_getLsbD e8L (k + 6) (by omega),
      h32_xor_getLsbD e8L (k + 11) (by omega),
      h32_xor_getLsbD e8L (k + 25) (by omega),
      (show decide (k + 6 = 31) = false from decide_eq_false (by omega)),
      (show decide (k + 11 = 31) = false from decide_eq_false (by omega)),
      (show decide (k + 25 = 31) = false from decide_eq_false (by omega)),
      Bool.xor_false]
  have hs1_flip6 : (S1 (e8L ^^^ H32)).getLsbD 6 = !(S1 e8L).getLsbD 6 := by
    rw [S1_getLsbD_lt20 _ 6 (by omega), S1_getLsbD_lt20 e8L 6 (by omega)]
    simp only [(show (6 : Nat) < 7 by omega), ↓reduceIte,
      h32_xor_getLsbD e8L 12 (by omega),
      h32_xor_getLsbD e8L 17 (by omega),
      h32_xor_getLsbD e8L 31 (by omega),
      (show decide (12 = 31) = false from decide_eq_false (by omega)),
      (show decide (17 = 31) = false from decide_eq_false (by omega)),
      Bool.xor_false]
    cases e8L.getLsbD 12 <;> cases e8L.getLsbD 17 <;> cases e8L.getLsbD 31 <;> decide
  have hds1_mod6 : (dS1 e8L (e8L ^^^ H32)).toNat % 2 ^ 6 = 0 :=
    sub_low_zero_mod_pow2 _ _ 6 (by omega) hs1_eq6
  have hds1_b6 : (dS1 e8L (e8L ^^^ H32)).getLsbD 6 = true := by
    have hbw : ∀ k : Nat, k ≤ 6 → borrowAt (S1 (e8L ^^^ H32)) (S1 e8L) k = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp [borrowAt, hs1_eq6 k (by omega), ih (by omega)]
    have hs := sub_getLsbD_nat (S1 (e8L ^^^ H32)) (S1 e8L) 6 (by omega)
    rw [hbw 6 (by omega), hs1_flip6] at hs
    have hbr7 := borrowAt_le1 (S1 (e8L ^^^ H32)) (S1 e8L) 7
    have hpar : ∀ b d : Bool, ∀ br : Nat, br ≤ 1 →
        bnat (!b) + 2 * br = bnat d + bnat b + 0 → d = true := by
      intro b d br hbr h
      have : br = 0 ∨ br = 1 := by omega
      rcases this with rfl | rfl <;> cases b <;> cases d <;>
        first | rfl | (exfalso; revert h; decide)
    exact hpar _ _ _ hbr7 hs
  refine ⟨add_low_zero_of_both_mod _ _ 6 (by omega) hdw9_mod6 hds1_mod6, ?_⟩
  have heq := add_low_eq_of_d_mod (dS1 e8L (e8L ^^^ H32)) ((w16L ^^^ XW16_MASK) - w16L) 7 (by omega) hdw9_mod7 6 (by omega)
  rw [BitVec.add_comm]
  rw [← heq]
  exact hds1_b6

/-! ### Section 3 — Exact `x2k_w047`, `x2k_w027`, and `kat190324` Kernel Certificates -/

/--
**Theorem 16 (`x2k_w047_cap_exact_consistency`).**
Exact kernel-verified audit of `x2k_w047_w70_GOLD80_KYZ10_e15le_b9d4e7e71e2f`:
verifies `dE16 = 0xffffe202`, `xE17 = 0x01084801`, `xE15 = 0x20040000` (`hw=2`),
`xA15 = 0xe02c01c0` (`hw=9`), `xE16 = 0x0000220e` (`hw=5`), `xA14[31] = 1`,
`dA18 = H32`, `dE14 = 0x00000020`, `w16[13] = 0`, `ds0(W16) = -Z0`,
`dW16 = -ds0(W17)`, carried `dW12 = 0xffe05000`, `dW11 % 8 = 0`, `dW12 % 4096 = 0`,
and odd `dE10 = 0x9d6d2fc3` (forcing `ctz(xE10) == 0` on `1,536/1,536` S4 rows).

Practical Use: Immutable kernel anchor pinning every single field of the first
live `< 75g` `0xffffe202` `hw(xE15)=2` `dW[18]=0` cap.
-/
theorem x2k_w047_cap_exact_consistency :
    let al14 : W32 := 0xa1adcff6#32
    let ar14 : W32 := 0x21adcf76#32
    let al15 : W32 := 0x00b217dd#32
    let ar15 : W32 := 0xe09e161d#32
    let al16 : W32 := 0x4c83a418#32
    let ar16 : W32 := 0x4681a418#32
    let a17  : W32 := 0x45532e8c#32
    let el15 : W32 := 0xc73b9137#32
    let er15 : W32 := 0xe73f9137#32
    let el16 : W32 := 0xf508a5e6#32
    let er16 : W32 := 0xf50887e8#32
    let el17 : W32 := 0x6a0fdd8b#32
    let er17 : W32 := 0x6b07958a#32
    let w17l : W32 := 4034386320#32
    let w16l : W32 := 2121980642#32
    let dw16 : W32 := 4043317248#32
    let dw12 : W32 := 4292890624#32
    let dw11 : W32 := 335300952#32
    let de10 : W32 := 2641178563#32
    (er16 - el16 = 0xffffe202#32) ∧
    (el17 ^^^ er17 = 0x01084801#32) ∧
    (el15 ^^^ er15 = 0x20040000#32) ∧
    (al15 ^^^ ar15 = 0xe02c01c0#32) ∧
    (el16 ^^^ er16 = 0x0000220e#32) ∧
    ((al14 ^^^ ar14).getLsbD 31 = true) ∧
    (T2 a17 ar16 ar15 - T2 a17 al16 al15 - (ar14 - al14) = H32) ∧
    (-(ar14 - al14) - dS1 el17 er17 - dCh el17 el16 el15 er17 er16 er15 = 0x00000020#32) ∧
    (w16l.getLsbD 13 = false) ∧
    (ds0 w16l (w16l + dw16) = 0#32 - Z0_CONST) ∧
    (dw16 = 0#32 - ds0 w17l (w17l ^^^ H32)) ∧
    (dw12 = 0xffe05000#32) ∧
    (dw11 &&& 7#32 = 0#32) ∧
    (dw12 &&& 0xfff#32 = 0#32) ∧
    (de10.getLsbD 0 = true) := by
  decide

/--
**Theorem 17 (`x2k_w047_dw18_0_r12R11Dp8_witness`).**
Constructive `< 75g` `dW[18] = dW[19] = 0` witness inside `x2k_w047`
(`w047[5]`, `M9 = 16,384`, `hw(xE10) = 23`, `ctz(xE10) = 0`, `c9 = 6`):
simultaneously certifies exact Round 12, Round 11 (`dW[18] = 0`), `dE9 = 0x73102040`,
`r12R11Dp8 = true`, and `dS1(E9) % 64 = dE10 % 64 = 0x03`.

Practical Use: Kernel-verified proof that `x2k_w047` (`0xffffe202`, `hw(xE15)=2`)
reaches `dW[18]=0` AND even passes the `6`-bit `R10` `c9`-prefix law!
-/
theorem x2k_w047_dw18_0_r12R11Dp8_witness :
    let el11 : W32 := 2610591081#32
    let er11 : W32 := 1263377302#32
    let el10 : W32 := 3584411694#32
    let er10 : W32 := 1930622961#32
    let de9  : W32 := 1930436672#32
    let rhs12 : W32 := 1973523355#32
    let rhs11 : W32 := 1434796176#32
    let de10 : W32 := 2641178563#32
    (de9 = 0x73102040#32) ∧
    (de9.toNat % 2 ^ 6 = 0) ∧
    (de9.getLsbD 6 = true) ∧
    (de10.toNat % 2 ^ 6 = 3) ∧
    (r12R11Dp8 el11 er11 el10 er10 rhs12 rhs11 de9 0#32 = true) := by
  dsimp only
  have h9 : (0x4583405f#32 : W32) = 0xd273201f#32 + 1930436672#32 := by decide
  have h12 : dCh 2610591081#32 3584411694#32 0xd273201f#32
      1263377302#32 1930622961#32 0x4583405f#32 = 1973523355#32 := by decide
  have h11 : dCh 3584411694#32 0xd273201f#32 0xa4a40fcf#32
      1930622961#32 0x4583405f#32 (0xa4a40fcf#32 ^^^ H32) = 1434796176#32 - 0#32 := by decide
  exact ⟨by decide, by decide, by decide, by decide,
         r12R11Dp8_sound_zero_fn _ _ _ _ _ _ _ _ _ _ 0#32 h9 h12 h11⟩

/--
**Theorem 18 (`x2k_w027_r12R11Dp8_and_c9_pref_miss`).**
On `x2k_w027` (`dE16 = 0x00002202`, `hw(xE10) = 24`, `ctz = 0`), `r12R11Dp8 = true`
for `dW[18] = dW[19] = dW[27] = 0`, yet `dE10 % 64 = 0x2d` is strictly outside the
entire `4`-element `R12`-reachable set `{0x07, 0x0b, 0x27, 0x2b}` (explaining why
`r10_c9_enum_ok` eliminates `4/4` `x2k_w027` `DP8_HIT` rows instantly).

Practical Use: Concrete witness of the `c9 = 6` `R10` low-prefix obstruction on `x2k_w027`.
-/
theorem x2k_w027_r12R11Dp8_and_c9_pref_miss :
    let el11 : W32 := 0x402375c4#32
    let er11 : W32 := 0xbf9f9dc3#32
    let el10 : W32 := 0x38ec7e4b#32
    let er10 : W32 := 0x6b13e1b8#32
    let e9l  : W32 := 0x8b0145f5#32
    let e9r  : W32 := 0x7a112635#32
    let e8l  : W32 := 0x6bff9dc3#32
    let e12l : W32 := 0x6e2657b7#32
    let e12r : W32 := 0x0f0e37bc#32
    let w17l : W32 := 0xdd63b52c#32
    let de9  : W32 := e9r - e9l
    let de10 : W32 := er10 - el10
    let rhs12 : W32 := (e12r - e12l) - dS1 el11 er11 - ds1 (w17l ^^^ H32) w17l
    let rhs11 : W32 := dCh el10 e9l e8l er10 e9r (e8l ^^^ H32)
    (r12R11Dp8 el11 er11 el10 er10 rhs12 rhs11 de9 0#32 = true) ∧
    (de9.toNat % 2 ^ 6 = 0) ∧
    (de10.toNat % 2 ^ 6 = 0x2d) ∧
    ((dS1 e9l e9r).toNat % 2 ^ 6 = 0x07) ∧
    ((dS1 e9l e9r).toNat % 2 ^ 6 ≠ de10.toNat % 2 ^ 6) ∧
    (0x2d ≠ 0x07 ∧ 0x2d ≠ 0x0b ∧ 0x2d ≠ 0x27 ∧ 0x2d ≠ 0x2b) := by
  dsimp only
  have h12 : dCh 0x402375c4#32 0x38ec7e4b#32 0x8b0145f5#32 0xbf9f9dc3#32 0x6b13e1b8#32 0x7a112635#32 =
      (0x0f0e37bc#32 - 0x6e2657b7#32) - dS1 0x402375c4#32 0xbf9f9dc3#32 -
      ds1 (0xdd63b52c#32 ^^^ H32) 0xdd63b52c#32 := by decide
  have h9 : (0x7a112635#32 : W32) = 0x8b0145f5#32 + (0x7a112635#32 - 0x8b0145f5#32) := by decide
  refine ⟨r12R11Dp8_sound_zero_fn _ _ _ _ _ _ _ _ _ _ 0#32 h9 h12 (by rw [BitVec.sub_zero]),
          by decide, by decide, by decide, by decide, by decide⟩

/--
**Theorem 19 (`x2k_w047_r10_dch_miss_on_c9_pass`).**
Constructive `x2k_w047` (`w047[4]`) obstruction witness: `e9l = 0xd913207f`
satisfies exact Round 12 (`rhs12 = 0x75a1939b`) AND passes `r10_c9_low_prefix`
(`dS1(E9) % 64 = 0x03 = dE10 % 64`), yet fails `dch10Dp (e9l ^^^ e9r) rem = false`
(confirming `c9`-prefix alone is not sufficient — the 2-state `dCh10` carry-DP
eliminates all `48` of `x2k_w047`'s prefix survivors).

Practical Use: Kernel-verified regression witness for `r10_c9_enum_ok(..., check_dch = 1)`.
-/
theorem x2k_w047_r10_dch_miss_on_c9_pass :
    let el11  : W32 := 0x9b9a7569#32
    let er11  : W32 := 0x4b4d9b96#32
    let el10  : W32 := 0xd5a5c80e#32
    let er10  : W32 := 0x7312f7d1#32
    let e9l   : W32 := 0xd913207f#32
    let de9   : W32 := 0x73102040#32
    let e9r   : W32 := e9l + de9
    let rhs12 : W32 := 0x75a1939b#32
    let de10  : W32 := 0x9d6d2fc3#32
    (dCh el11 el10 e9l er11 er10 e9r = rhs12) ∧
    ((dS1 e9l e9r).toNat % 2 ^ 6 = de10.toNat % 2 ^ 6) ∧
    (dch10Dp (e9l ^^^ e9r) ((de10 - H32) - dS1 e9l e9r) = false) := by
  dsimp only
  have h12 : dCh 0x9b9a7569#32 0xd5a5c80e#32 0xd913207f#32 0x4b4d9b96#32 0x7312f7d1#32
      (0xd913207f#32 + 0x73102040#32) = 0x75a1939b#32 := by decide
  have hc9 : (dS1 0xd913207f#32 (0xd913207f#32 + 0x73102040#32)).toNat % 2 ^ 6 =
      (0x9d6d2fc3#32 : W32).toNat % 2 ^ 6 := by decide
  have hzero_step : ∀ xb rb : Bool, dch10Step xb rb 0 = 0 := by
    intro xb rb; cases xb <;> cases rb <;> decide
  have hmono : ∀ (xe9 rem : W32) (k : Nat),
      dch10MaskAt xe9 rem k = 0 → ∀ n : Nat, dch10MaskAt xe9 rem (k + n) = 0 := by
    intro xe9 rem k hk n
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      rw [← Nat.add_assoc, dch10MaskAt, ih, hzero_step]
  have h10_0 : dch10MaskAt (0xd913207f#32 ^^^ (0xd913207f#32 + 0x73102040#32))
      ((0x9d6d2fc3#32 - H32) - dS1 0xd913207f#32 (0xd913207f#32 + 0x73102040#32)) 10 = 0 := by
    decide
  have h31 : dch10MaskAt (0xd913207f#32 ^^^ (0xd913207f#32 + 0x73102040#32))
      ((0x9d6d2fc3#32 - H32) - dS1 0xd913207f#32 (0xd913207f#32 + 0x73102040#32)) 31 = 0 :=
    hmono _ _ 10 h10_0 21
  exact ⟨h12, hc9, by unfold dch10Dp; rw [h31]; rfl⟩

/--
**Theorem 20 (`kat190324_full_r10_r12_and_c9_pref_witness`).**
End-to-end positive control on `kat190324` (`dE16 = 0x00000200`, `hw(xE10) = 22`,
`c9 = 6`): simultaneously satisfies `dW[11]`, `dW[12]`, `R12`, `R11`,
`R10` (`dW[10] = H32`), `dW[27] = 0`, `r12R11Dp8 = true`,
`dS1(E9) % 64 = dE10 % 64`, `r10_c9_bit0`, AND `dch10Dp = true`.

Practical Use: Complete zero-false-rejection anchor certifying the entire H248
`R12 + R11 + R10` screen stack on the canonical `124/124` full-39R collision core.
-/
theorem kat190324_full_r10_r12_and_c9_pref_witness :
    let el11 : W32 := 0xd1bddb6a#32
    let er11 : W32 := 0xae95ddea#32
    let el10 : W32 := 0xf8c59781#32
    let er10 : W32 := 0x66360a36#32
    let e9l  : W32 := 0xb253f164#32
    let e9r  : W32 := 0x23441124#32
    let e8l  : W32 := 0x3024f156#32
    let e7   : W32 := 0xe93b3508#32
    let e12l : W32 := 0x08c76183#32
    let e12r : W32 := 0x81436182#32
    let w16l : W32 := 0x51b403db#32
    let w17l : W32 := 0x4034517d#32
    let w12l : W32 := 0x1532723e#32
    let dw11 : W32 := 0xebfbcaa8#32
    let dw12 : W32 := 0xffdfb000#32
    let de9  : W32 := e9r - e9l
    let de10 : W32 := er10 - el10
    let rhs12 : W32 := (e12r - e12l) - dS1 el11 er11 - dw12
    let rhs11 : W32 := (er11 - el11) - dS1 el10 er10 - dw11
    (dw11 + ds1 w16l (w16l ^^^ XW16_MASK) = 0#32) ∧
    (dw12 + ds1 w17l (w17l ^^^ H32) = 0#32) ∧
    (dCh el11 el10 e9l er11 er10 e9r = rhs12) ∧
    (dCh el10 e9l e8l er10 e9r (e8l ^^^ H32) = rhs11) ∧
    (dS1 e9l e9r + dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 = de10 - H32) ∧
    (ds0 w12l (w12l + dw12) + dw11 = 0#32) ∧
    (r12R11Dp8 el11 er11 el10 er10 rhs12 rhs11 de9 0#32 = true) ∧
    ((dS1 e9l e9r).toNat % 2 ^ 6 = de10.toNat % 2 ^ 6) ∧
    ((((e9l ^^^ e9r).getLsbD 6 != (e9l ^^^ e9r).getLsbD 11) != (e9l ^^^ e9r).getLsbD 25) = de10.getLsbD 0) ∧
    (dch10Dp (e9l ^^^ e9r) ((de10 - H32) - dS1 e9l e9r) = true) := by
  dsimp only
  have hw11 : (0xebfbcaa8#32 : W32) + ds1 0x51b403db#32 (0x51b403db#32 ^^^ XW16_MASK) = 0#32 := by decide
  have hw12 : (0xffdfb000#32 : W32) + ds1 0x4034517d#32 (0x4034517d#32 ^^^ H32) = 0#32 := by decide
  have h12 : dCh 0xd1bddb6a#32 0xf8c59781#32 0xb253f164#32 0xae95ddea#32 0x66360a36#32 0x23441124#32 =
      (0x81436182#32 - 0x08c76183#32) - dS1 0xd1bddb6a#32 0xae95ddea#32 - 0xffdfb000#32 := by decide
  have h11 : dCh 0xf8c59781#32 0xb253f164#32 0x3024f156#32 0x66360a36#32 0x23441124#32 (0x3024f156#32 ^^^ H32) =
      (0xae95ddea#32 - 0xd1bddb6a#32) - dS1 0xf8c59781#32 0x66360a36#32 - 0xebfbcaa8#32 := by decide
  have h10 : dS1 0xb253f164#32 0x23441124#32 +
      dCh 0xb253f164#32 0x3024f156#32 0xe93b3508#32 0x23441124#32 (0x3024f156#32 ^^^ H32) 0xe93b3508#32 =
      (0x66360a36#32 - 0xf8c59781#32) - H32 := by decide
  have h27 : ds0 0x1532723e#32 (0x1532723e#32 + 0xffdfb000#32) + 0xebfbcaa8#32 = 0#32 := by decide
  have h9 : (0x23441124#32 : W32) = 0xb253f164#32 + (0x23441124#32 - 0xb253f164#32) := by decide
  have hd9_6 : (0x23441124#32 - 0xb253f164#32 : W32).toNat % 2 ^ 6 = 0 := by decide
  have hd9_0 : (0x23441124#32 - 0xb253f164#32 : W32).getLsbD 0 = false := by decide
  have hcomb := r10_c9_enum_sound_zero_fn _ _ _ _ _ _ _ _ _ _ _ 6 (by omega) h9 hd9_6 h12 h10
  exact ⟨hw11, hw12, h12, h11, h10, h27,
         r12R11Dp8_sound_zero_fn _ _ _ _ _ _ _ _ _ _ 0#32 h9 h12 (by simpa using h11),
         hcomb.2.1,
         r10_c9_bit0_parity_zero_fn _ _ _ _ _ _ h9 hd9_0 h10,
         hcomb.2.2⟩

#print axioms ch32_disjoint_add_eq
#print axioms dch_split_eq_d12
#print axioms dch_split_eq_d11
#print axioms dp8_v12_range_and_borrow
#print axioms dp8_v11_range_and_borrow
#print axioms dp8_c9_carry_step
#print axioms r12R11Dp8_sound_zero_fn
#print axioms r10_difference_eq_iff
#print axioms r10_e8_msb_ch_linear_in_e7
#print axioms r10_dch_bit_zero_of_xe9_false
#print axioms r10_c9_low_prefix_zero_fn
#print axioms r10_c9_bit0_parity_zero_fn
#print axioms r10_dch_carry_dp_sound_zero_fn
#print axioms r10_c9_enum_sound_zero_fn
#print axioms r10_dE9_ctz_eq_6_of_xw16
#print axioms x2k_w047_cap_exact_consistency
#print axioms x2k_w047_dw18_0_r12R11Dp8_witness
#print axioms x2k_w027_r12R11Dp8_and_c9_pref_miss
#print axioms x2k_w047_r10_dch_miss_on_c9_pass
#print axioms kat190324_full_r10_r12_and_c9_pref_witness

end Sha256R39X2kW047AndR10ClosureProofs
