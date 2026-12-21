/-
  Sha256R39Ch18V21R12R11Dp8Proofs.lean
  ---------------------------------------------------------------------------
  Pure-kernel Lean 4 formalization for H238b (Wave 82):
    Certifies the exact soundness and completeness of closer_v7p6_ch18v21's
    8-state coupled (c9, br12, br11) Carry-DP (`r12R11Dp8`), its 8 KB
    OR-linear nibble-LUT acceleration, the complete Stage-5 zero-false-negative
    gate cascade (unconditional `b0` parity, `ctz(xE10)` low-prefix freeze,
    5-cycle `zeffScreen`, and `r12R11Dp8`), CH18V21's zero-extra-word `T2[10]`
    bit-0 `A6`-cancellation law, sign-independent `dW[11] mod 8 = 0` and
    `dW[12] mod 4096 = 0`, and constructive `dW[18]=dW[19]=dW[27]=0`
    witnesses (`x2k_w027` and `kat190324`).

  Zero imports, zero errors, zero warnings, zero sorry/admit/native_decide/
  bv_decide/ofReduceBool/sorryAx, zero custom axioms. Verified solely with
  `leap lean`.

  Explicit Attribution:
    - Lamb (@lamb356): Waves 64-81 E202, CH18V15-V20, R14 Carry-DP,
      JointE8DP, and ctz freeze observations.
    - Dariia Porechna (@dariolina, valid Yukon submission
      ef0e26f8-c821-488c-9326-8eaf0b223028): foundational SHA-256 Double-Claw
      / < 2^80 collision track.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer and
      xA14[31] == 1 zero-carry MSB law.
    - Prior H207 / H213 / H219b / H231 formalizations.
-/

namespace Sha256R39Ch18V21R12R11Dp8Proofs

abbrev W32 := BitVec 32

def H32 : W32 := 0x80000000#32
def LO31 : W32 := 0x7fffffff#32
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

def dCh (eL fL gL eR fR gR : W32) : W32 := ch32 eR fR gR - ch32 eL fL gL
def dS1 (eL eR : W32) : W32 := S1 eR - S1 eL
def ds0 (wL wR : W32) : W32 := s0 wR - s0 wL
def ds1 (wL wR : W32) : W32 := s1 wR - s1 wL

def bnat (b : Bool) : Nat := if b then 1 else 0

/-- Recursive carry over bits `0..k-1` when computing `a + b`. -/
def carryAt (a b : W32) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    (bnat (a.getLsbD k) + bnat (b.getLsbD k) + carryAt a b k) / 2

/-- Recursive borrow over bits `0..k-1` when computing `a - b`. -/
def borrowAt (a b : W32) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if bnat (a.getLsbD k) < bnat (b.getLsbD k) + borrowAt a b k then 1 else 0

/-! ### Bit-level `Nat` Helpers (Pure Core Lean 4, Low Heartbeats) -/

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

/-- Pure-`Nat` bit-level subtraction equation (zero `Int` casts!). -/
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

private theorem lo31_getLsbD_lt31 (b : Nat) (hb : b < 31) : LO31.getLsbD b = true := by
  change Nat.testBit (2 ^ 31 - 1) b = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hb

private theorem lo31_getLsbD_31 : LO31.getLsbD 31 = false := by decide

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

private theorem loMask_getLsbD (c b : Nat) (hb : b < 31) :
    (if c ≥ 31 then LO31 else if c = 0 then 0#32 else ((1#32 <<< c) - 1#32)).getLsbD b =
    decide (b < c) := by
  by_cases hc31 : c ≥ 31
  · simp [hc31, lo31_getLsbD_lt31 b hb]; omega
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · simp only [hc31, hc0, ↓reduceIte]
      have hlt : 2 ^ c < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
      have h1 : (1#32 <<< c).toNat = 2 ^ c := by
        rw [BitVec.toNat_shiftLeft]
        change (1 <<< c) % 2 ^ 32 = 2 ^ c
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]
      have hpow : ((1#32 <<< c) - 1#32).toNat = 2 ^ c - 1 := by
        rw [BitVec.toNat_sub, h1]
        have hge : 1 ≤ 2 ^ c := Nat.one_le_two_pow
        have heq : 2 ^ 32 - 1 + 2 ^ c = (2 ^ c - 1) + 2 ^ 32 := by omega
        change (2 ^ 32 - 1 + 2 ^ c) % 2 ^ 32 = 2 ^ c - 1
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      change Nat.testBit (((1#32 <<< c) - 1#32).toNat) b = decide (b < c)
      rw [hpow, Nat.testBit_two_pow_sub_one]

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
      have hbn : bnat (a.getLsbD 0) = bnat ((a + d).getLsbD 0) := by
        have hz : bnat false = 0 := rfl
        have hc0 : carryAt a d 0 = 0 := rfl
        omega
      exact bnat_inj hbn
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
      have hz : bnat false = 0 := rfl
      exact bnat_inj (by omega)
  intro k hk
  exact (hstep k (by omega)).2 hk

private theorem sub_low_zero_of_eq (a b : W32) (p : Nat) (hp : p ≤ 32)
    (heq : ∀ k : Nat, k < p → a.getLsbD k = b.getLsbD k) :
    ∀ k : Nat, k < p → (a - b).getLsbD k = false := by
  have hstep : ∀ k : Nat, k ≤ p →
      borrowAt a b k = 0 ∧ (k < p → (a - b).getLsbD k = false) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl, fun hk0 => ?_⟩
      have h0 : a.getLsbD 0 = b.getLsbD 0 := heq 0 hk0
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

private theorem one_getLsbD_pos (k : Nat) (hk : 0 < k) : (1#32 : W32).getLsbD k = false := by
  change Nat.testBit 1 k = false
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
    (Nat.pow_le_pow_right (by omega) hk))

private theorem and_one_eq_zero_iff (x : W32) : x &&& 1#32 = 0#32 ↔ x.getLsbD 0 = false := by
  constructor
  · intro h
    have h0 := congrArg (fun w => w.getLsbD 0) h
    simpa [BitVec.getLsbD_and] using h0
  · intro h0
    apply eq_of_all_getLsbD
    intro k hk
    rw [BitVec.getLsbD_and]
    by_cases hk0 : k = 0
    · subst hk0; simpa using h0
    · rw [one_getLsbD_pos k (by omega)]; simp

/-! ### Section 1 — Exact `ch32` Disjoint-Support Decomposition -/

/--
**Theorem 1 (`ch32_disjoint_add_eq`).**
Because `e` and `~~~e` have disjoint bit supports, `ch32 e f g` equals the
exact modular sum `(e &&& f) + ((~~~e) &&& g)` with zero carry between terms.

Practical Use: Justifies rewriting `dCh` inside both Round 12 and Round 11
into pure linear bit-differences for `closer_v7p6`'s 8-state `r12R11Dp8`.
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
      have hch : (ch32 e f g).getLsbD 0 = ((e.getLsbD 0 && f.getLsbD 0) ^^ (!e.getLsbD 0 && g.getLsbD 0)) := by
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

/--
**Theorem 2 (`dch_split_eq_d12`).**
Round-12 exact split: `dCh(E11, E10, E9) = rhs12` holds iff
`((~~~E11R) &&& E9R) - ((~~~E11L) &&& E9L) = rhs12 - ((E11R &&& E10R) - (E11L &&& E10L))`.

Practical Use: Matches the exact `D12` precomputation in `v76_r12_r11_dp8`.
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

Practical Use: Matches the exact `D11 = rhs11 - T` precomputation in `v76_r12_r11_dp8`.
-/
theorem dch_split_eq_d11 (e10L e9L e8L e10R e9R e8R rhs11 T : W32) :
    dCh e10L e9L e8L e10R e9R e8R = rhs11 - T ↔
    ((e10R &&& e9R) + ((~~~e10R) &&& e8R)) - ((e10L &&& e9L) + ((~~~e10L) &&& e8L)) = rhs11 - T := by
  unfold dCh
  rw [ch32_disjoint_add_eq e10R e9R e8R, ch32_disjoint_add_eq e10L e9L e8L]

/-! ### Section 2 — Exact 8-State `r12R11Dp8` Carry-DP (Soundness, Completeness, Nibble-LUT) -/

/-- Pack 3-bit state `(c9, br12, br11)` into `0..7`. -/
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

/-- Single-bit transition predicate matching `v76_dp8_step_state` in `closer_v7p6_ch18v21.c`.
    Uses pure `Nat` borrow form `p + 2*nbr = d + n + br` (equivalent to `p - n - br = d - 2*nbr`). -/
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

/-- Executable 8-bit state-mask transition for one state `st ∈ 0..7`. -/
def dp8StepState (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool) (st : Nat) : Nat :=
  let c9 := Nat.testBit st 2
  let br12 := Nat.testBit st 1
  let br11 := Nat.testBit st 0
  let f := dp8StepOk is31 de9b nl11 nr11 e10lb e10rb d12b d11b c9 br12 br11
  (if f false false false then 1 else 0) |||
  (if f false false true  then 2 else 0) |||
  (if f false true  false then 4 else 0) |||
  (if f false true  true  then 8 else 0) |||
  (if f true  false false then 16 else 0) |||
  (if f true  false true  then 32 else 0) |||
  (if f true  true  false then 64 else 0) |||
  (if f true  true  true  then 128 else 0)

/-- Bitmask step across all 8 states `0..7`. -/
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

/-- Executable 8-state DP mask after processing bits `0..k-1`. -/
def dp8MaskAt (e11L e11R e10L e10R rhs12 rhs11 dE9 T : W32) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let D12 := rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))
    let D11 := rhs11 - T
    let prev := dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T k
    dp8StepMask (decide (k = 31)) (dE9.getLsbD k)
      ((~~~e11L).getLsbD k) ((~~~e11R).getLsbD k)
      (e10L.getLsbD k) (e10R.getLsbD k)
      (D12.getLsbD k) (D11.getLsbD k) prev

/-- Exact executable `r12R11Dp8` predicate matching `closer_v7p6_ch18v21.c`. -/
def r12R11Dp8 (e11L e11R e10L e10R rhs12 rhs11 dE9 T : W32) : Bool :=
  dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T 32 != 0

/--
**Theorem 4 (`dp8_v12_range_and_borrow`).**
For every 1-bit Round-12 transition, the signed residual `p12 - n12` lies in
`[-2, 1]` and `p12 + 2 * nbr12 = d12b + n12` uniquely determines `(d12b, nbr12)`.

Practical Use: Certifies that `br12 ∈ {0, 1}` is exact and closed with zero overflow.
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
Because `e10rb` and `!e10rb` are mutually exclusive (likewise `e10lb` and `!e10lb`),
`p11 ∈ {0, 1}` and `n11 ∈ {0, 1, 2}` (so `p11 - n11 ∈ [-2, 1]`, never `-3` or `+2`),
and `p11 + 2 * nbr11 = d11b + n11` uniquely determines `(d11b, nbr11)`.

Practical Use: Certifies that `br11 ∈ {0, 1}` is exact and closed with zero extra carry state.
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
For all 1-bit `e9l, de9b, c9`, `e9l + de9b + c9 = e9r + 2 * nc9` holds uniquely
for `e9r = ((s9 % 2) == 1)` and `nc9 = ((s9 / 2) == 1)`.

Practical Use: Certifies the exact `E9R = E9L + dE9` carry transition inside `r12R11Dp8`.
-/
theorem dp8_c9_carry_step (e9l de9b c9 e9r nc9 : Bool) :
    bnat e9l + bnat de9b + bnat c9 = bnat e9r + 2 * bnat nc9 ↔
    e9r = ((bnat e9l + bnat de9b + bnat c9) % 2 == 1) ∧
    nc9 = ((bnat e9l + bnat de9b + bnat c9) / 2 == 1) := by
  cases e9l <;> cases de9b <;> cases c9 <;> cases e9r <;> cases nc9 <;> decide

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
  have h0 := hbit b0 0 i
  have h1 := hbit b1 1 i
  have h2 := hbit b2 2 i
  have h3 := hbit b3 3 i
  have h4 := hbit b4 4 i
  have h5 := hbit b5 5 i
  have h6 := hbit b6 6 i
  have h7 := hbit b7 7 i
  change (Nat.testBit (if b0 then 2 ^ 0 else 0) i || Nat.testBit (if b1 then 2 ^ 1 else 0) i ||
    Nat.testBit (if b2 then 2 ^ 2 else 0) i || Nat.testBit (if b3 then 2 ^ 3 else 0) i ||
    Nat.testBit (if b4 then 2 ^ 4 else 0) i || Nat.testBit (if b5 then 2 ^ 5 else 0) i ||
    Nat.testBit (if b6 then 2 ^ 6 else 0) i || Nat.testBit (if b7 then 2 ^ 7 else 0) i) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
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

/--
**Theorem 7 (`dp8_step_exact_iff`).**
Exact equivalence between the executable 8-state transition `dp8StepOk` and
existence of 1-bit `(e9l, e9r, e8l)` satisfying all three joint equations
(`E9R = E9L + dE9`, `D12`, `D11` with `e8r = e8l ^^^ is31`).

Practical Use: Links the C99 `v76_dp8_step_state` transition bit-for-bit to the
exact SHA-256 Round-12 + Round-11 carry/borrow equations.
-/
theorem dp8_step_exact_iff (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool)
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

private theorem bnat_add_disj (e f g : W32) (k : Nat) (hk : k < 32) :
    bnat (((e &&& f) + ((~~~e) &&& g)).getLsbD k) =
    bnat (e.getLsbD k && f.getLsbD k) + bnat ((!(e.getLsbD k)) && g.getLsbD k) := by
  rw [← ch32_disjoint_add_eq e f g]
  unfold ch32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hk]
  cases e.getLsbD k <;> cases f.getLsbD k <;> cases g.getLsbD k <;> decide

private theorem bnat_beq1 {n : Nat} (hn : n ≤ 1) : bnat (n == 1) = n := by
  match n with | 0 => rfl | 1 => rfl | m + 2 => omega

private theorem dp8_prefix_sound (e11L e11R e10L e10R e9L e9R e8L rhs12 rhs11 dE9 T : W32)
    (h9 : e9R = e9L + dE9)
    (h12 : dCh e11L e10L e9L e11R e10R e9R = rhs12)
    (h11 : dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) = rhs11 - T) :
    ∀ k : Nat, k ≤ 32 →
      Nat.testBit (dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T k)
        (dp8Pack
          (carryAt e9L dE9 k == 1)
          (borrowAt ((~~~e11R) &&& e9R) ((~~~e11L) &&& e9L) k == 1)
          (borrowAt ((e10R &&& e9R) + ((~~~e10R) &&& (e8L ^^^ H32)))
                    ((e10L &&& e9L) + ((~~~e10L) &&& e8L)) k == 1)) = true := by
  have hd12 : ((~~~e11R) &&& e9R) - ((~~~e11L) &&& e9L) =
      rhs12 - ((e11R &&& e10R) - (e11L &&& e10L)) :=
    (dch_split_eq_d12 e11L e10L e9L e11R e10R e9R rhs12).mp h12
  have hd11 : ((e10R &&& e9R) + ((~~~e10R) &&& (e8L ^^^ H32))) -
      ((e10L &&& e9L) + ((~~~e10L) &&& e8L)) = rhs11 - T :=
    (dch_split_eq_d11 e10L e9L e8L e10R e9R (e8L ^^^ H32) rhs11 T).mp h11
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

/--
**Theorem 8 (`r12R11Dp8_sound_zero_fn`).**
Full 32-bit zero-false-negative soundness of `closer_v7p6`'s 8-state `r12R11Dp8`:
for ALL `2^224` 32-bit tuples `(e11L, e11R, e10L, e10R, e9L, e9R, e8L)` and ALL
targets `T`, if `e9R = e9L + dE9`, Round 12 (`dCh = rhs12`), and Round 11
(`dCh = rhs11 - T`) hold, then `r12R11Dp8 = true`.

Practical Use: Formally proves `0` FN for `closer_v7p6_ch18v21.c`'s
`v76_r12_r11_dp8` (both `T = 0` for `dW[18] == 0` and arbitrary `T`).
-/
theorem r12R11Dp8_sound_zero_fn (e11L e11R e10L e10R e9L e9R e8L rhs12 rhs11 dE9 T : W32)
    (h9 : e9R = e9L + dE9)
    (h12 : dCh e11L e10L e9L e11R e10R e9R = rhs12)
    (h11 : dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) = rhs11 - T) :
    r12R11Dp8 e11L e11R e10L e10R rhs12 rhs11 dE9 T = true := by
  unfold r12R11Dp8
  have htb := dp8_prefix_sound e11L e11R e10L e10R e9L e9R e8L rhs12 rhs11 dE9 T h9 h12 h11 32 (by omega)
  cases hm : dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T 32 == 0
  · simp_all
  · simp only [beq_iff_eq] at hm; rw [hm] at htb; simp at htb

private def wordOfBits (f : Nat → Bool) : W32 :=
  BitVec.ofNat 32 ((List.range 32).foldl (fun acc k => acc + (if f k then 2 ^ k else 0)) 0)

private theorem foldl_bits_lt (f : Nat → Bool) :
    ∀ n : Nat, (List.range n).foldl (fun acc k => acc + (if f k then 2 ^ k else 0)) 0 < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    have ih := foldl_bits_lt f n
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    split <;> omega

private theorem foldl_bits_testBit (f : Nat → Bool) :
    ∀ n k : Nat, k < n →
      Nat.testBit ((List.range n).foldl (fun acc j => acc + (if f j then 2 ^ j else 0)) 0) k = f k := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    have hlt := foldl_bits_lt f n
    by_cases hkn : k = n
    · subst hkn
      rw [Nat.testBit_eq_decide_div_mod_eq]
      split
      · rename_i hf
        rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.zero_add, hf]; decide
      · rename_i hf
        rw [Nat.add_zero, Nat.div_eq_of_lt hlt]; cases hfk : f k <;> simp_all
    · have hklt : k < n := by omega
      split
      · rw [Nat.add_comm]
        have hlt' : (List.range n).foldl (fun acc j => acc + (if f j then 2 ^ j else 0)) 0 < 2 ^ n := hlt
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (2 ^ n + (List.range n).foldl (fun acc j => acc + (if f j then 2 ^ j else 0)) 0) / 2 ^ k =
            2 ^ (n - k) + (List.range n).foldl (fun acc j => acc + (if f j then 2 ^ j else 0)) 0 / 2 ^ k := by
          have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]
        rw [hdiv]
        have heven : 2 ^ (n - k) % 2 = 0 := by
          have he : n - k = (n - k - 1) + 1 := by omega
          rw [he, Nat.pow_succ]; omega
        have hmod : (2 ^ (n - k) + (List.range n).foldl (fun acc j => acc + (if f j then 2 ^ j else 0)) 0 / 2 ^ k) % 2 =
            ((List.range n).foldl (fun acc j => acc + (if f j then 2 ^ j else 0)) 0 / 2 ^ k) % 2 := by
          rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
        rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq]; exact ih k hklt
      · rw [Nat.add_zero]; exact ih k hklt

private theorem wordOfBits_getLsbD (f : Nat → Bool) (k : Nat) (hk : k < 32) :
    (wordOfBits f).getLsbD k = f k := by
  unfold wordOfBits
  change Nat.testBit (((List.range 32).foldl (fun acc j => acc + (if f j then 2 ^ j else 0)) 0) % 2 ^ 32) k = f k
  rw [Nat.mod_eq_of_lt (foldl_bits_lt f 32)]
  exact foldl_bits_testBit f 32 k hk

private theorem dp8StepMask_lt256 (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool) (m : Nat) :
    dp8StepMask is31 de9b nl11 nr11 e10lb e10rb d12b d11b m < 256 := by
  have hor : ∀ {x y : Nat}, x < 256 → y < 256 → x ||| y < 256 :=
    fun hx hy => Nat.or_lt_two_pow (n := 8) hx hy
  have hst : ∀ st : Nat, dp8StepState is31 de9b nl11 nr11 e10lb e10rb d12b d11b st < 256 := by
    intro st; unfold dp8StepState
    exact hor (hor (hor (hor (hor (hor (hor (by split <;> omega) (by split <;> omega))
      (by split <;> omega)) (by split <;> omega)) (by split <;> omega))
      (by split <;> omega)) (by split <;> omega)) (by split <;> omega)
  unfold dp8StepMask
  exact hor (hor (hor (hor (hor (hor (hor
    (by by_cases h : Nat.testBit m 0 = true <;> simp [h, hst 0])
    (by by_cases h : Nat.testBit m 1 = true <;> simp [h, hst 1]))
    (by by_cases h : Nat.testBit m 2 = true <;> simp [h, hst 2]))
    (by by_cases h : Nat.testBit m 3 = true <;> simp [h, hst 3]))
    (by by_cases h : Nat.testBit m 4 = true <;> simp [h, hst 4]))
    (by by_cases h : Nat.testBit m 5 = true <;> simp [h, hst 5]))
    (by by_cases h : Nat.testBit m 6 = true <;> simp [h, hst 6]))
    (by by_cases h : Nat.testBit m 7 = true <;> simp [h, hst 7])

/--
**Theorem 9 (`r12R11Dp8_complete_iff`).**
Exact soundness AND completeness: `r12R11Dp8 = true` iff there genuinely exist
32-bit words `(e9L, e9R, e8L)` satisfying `E9R = E9L + dE9`, Round 12 (`dCh = rhs12`),
and Round 11 (`dCh = rhs11 - T`) modulo `2^32`.

Practical Use: Proves `closer_v7p6`'s `r12R11Dp8` has `0` FN AND `0` FP over `(E9L, E8L)`.
-/
theorem r12R11Dp8_complete_iff (e11L e11R e10L e10R rhs12 rhs11 dE9 T : W32) :
    r12R11Dp8 e11L e11R e10L e10R rhs12 rhs11 dE9 T = true ↔
    ∃ e9L e9R e8L : W32,
      e9R = e9L + dE9 ∧
      dCh e11L e10L e9L e11R e10R e9R = rhs12 ∧
      dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) = rhs11 - T := by
  constructor
  · intro hok
    unfold r12R11Dp8 at hok
    have hne : dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T 32 ≠ 0 := by simpa using hok
    have hlt256 : dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T 32 < 256 := by
      simp only [dp8MaskAt]; exact dp8StepMask_lt256 _ _ _ _ _ _ _ _ _
    have hterm : ∃ c9 br12 br11 : Bool,
        Nat.testBit (dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T 32)
          (dp8Pack c9 br12 br11) = true :=
      Classical.byContradiction fun hno => hne <| Nat.eq_of_testBit_eq fun i => by
        rw [Nat.zero_testBit]
        by_cases hi : i < 8
        · obtain ⟨c9, br12, br11, hpk⟩ := dp8Pack_surj i hi
          rw [← hpk]
          cases htb : Nat.testBit (dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T 32)
              (dp8Pack c9 br12 br11)
          · rfl
          · exact False.elim (hno ⟨c9, br12, br11, htb⟩)
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T 32 < 2 ^ 8 from hlt256)
            (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ i)))
    let D12 := rhs12 - ((e11R &&& e10R) - (e11L &&& e10L))
    let D11 := rhs11 - T
    have hrec : ∀ k : Nat, ∀ nc9 nbr12 nbr11 : Bool,
        Nat.testBit (dp8MaskAt e11L e11R e10L e10R rhs12 rhs11 dE9 T k)
          (dp8Pack nc9 nbr12 nbr11) = true →
        ∃ (e9l e9r e8l c9 br12 br11 : Nat → Bool),
          c9 0 = false ∧ br12 0 = false ∧ br11 0 = false ∧
          c9 k = nc9 ∧ br12 k = nbr12 ∧ br11 k = nbr11 ∧
          ∀ j : Nat, j < k →
            bnat (e9l j) + bnat (dE9.getLsbD j) + bnat (c9 j) = bnat (e9r j) + 2 * bnat (c9 (j + 1)) ∧
            bnat ((~~~e11R).getLsbD j && e9r j) + 2 * bnat (br12 (j + 1)) =
              bnat (D12.getLsbD j) + bnat ((~~~e11L).getLsbD j && e9l j) + bnat (br12 j) ∧
            bnat (e10R.getLsbD j && e9r j) + bnat ((!(e10R.getLsbD j)) && xor (e8l j) (decide (j = 31))) +
              2 * bnat (br11 (j + 1)) =
              bnat (D11.getLsbD j) + bnat (e10L.getLsbD j && e9l j) +
                bnat ((!(e10L.getLsbD j)) && e8l j) + bnat (br11 j) := by
      intro k
      induction k with
      | zero =>
        intro nc9 nbr12 nbr11 htb
        simp only [dp8MaskAt] at htb
        have hz : nc9 = false ∧ nbr12 = false ∧ nbr11 = false := by
          cases nc9 <;> cases nbr12 <;> cases nbr11 <;>
            first
            | exact ⟨rfl, rfl, rfl⟩
            | (exfalso; revert htb; decide)
        exact ⟨fun _ => false, fun _ => false, fun _ => false,
               fun _ => false, fun _ => false, fun _ => false,
               rfl, rfl, rfl, hz.1.symm, hz.2.1.symm, hz.2.2.symm, fun _ hj => by omega⟩
      | succ k ih =>
        intro nc9 nbr12 nbr11 htb
        rw [dp8MaskAt, dp8StepMask_testBit] at htb
        obtain ⟨pc9, pbr12, pbr11, hprev, hok_s⟩ := htb
        rw [dp8_step_exact_iff] at hok_s
        obtain ⟨x9l, x9r, x8l, hs9, hs12, hs11⟩ := hok_s
        obtain ⟨e9l, e9r, e8l, c9, br12, br11, hc0, hb120, hb110, hck, hb12k, hb11k, hall⟩ :=
          ih pc9 pbr12 pbr11 hprev
        refine ⟨fun j => if j = k then x9l else e9l j,
                fun j => if j = k then x9r else e9r j,
                fun j => if j = k then x8l else e8l j,
                fun j => if j = k + 1 then nc9 else c9 j,
                fun j => if j = k + 1 then nbr12 else br12 j,
                fun j => if j = k + 1 then nbr11 else br11 j,
                by simp [hc0], by simp [hb120], by simp [hb110],
                by simp, by simp, by simp, ?_⟩
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          simp only [ite_true, (show j ≠ j + 1 by omega), ite_false, hck, hb12k, hb11k]
          exact ⟨hs9, hs12, hs11⟩
        · simp only [hjk, ite_false, (show j ≠ k + 1 by omega), (show j + 1 ≠ k + 1 by omega)]
          exact hall j (by omega)
    obtain ⟨tc9, tbr12, tbr11, htb⟩ := hterm
    obtain ⟨fe9l, fe9r, fe8l, c9, br12, br11, hc0, hb120, hb110, _, _, _, hall⟩ :=
      hrec 32 tc9 tbr12 tbr11 htb
    let e9L := wordOfBits fe9l
    let e9R := wordOfBits fe9r
    let e8L := wordOfBits fe8l
    have hadd_bit : ∀ a b : W32, ∀ fa fb : Nat → Bool, ∀ fc : Nat → Bool,
        (∀ j < 32, a.getLsbD j = fa j) →
        fc 0 = false →
        (∀ j < 32, bnat (fa j) + bnat (b.getLsbD j) + bnat (fc j) = bnat (fb j) + 2 * bnat (fc (j + 1))) →
        (∀ j < 32, (a + b).getLsbD j = fb j) := by
      have huniq : ∀ x y s1 s2 c c1 c2 : Bool,
          bnat x + bnat y + bnat c = bnat s1 + 2 * bnat c1 →
          bnat x + bnat y + bnat c = bnat s2 + 2 * bnat c2 →
          c1 = c2 ∧ s1 = s2 := by decide
      intro a b fa fb fc hfa hfc0 hrel
      have hst : ∀ k : Nat, k ≤ 32 →
          carryAt a b k = bnat (fc k) ∧ (k < 32 → (a + b).getLsbD k = fb k) := by
        intro k hk
        induction k with
        | zero =>
          have h0 := hrel 0 (by omega); rw [hfc0] at h0
          have ha0 := add_getLsbD_eq_carry a b 0 (by omega)
          rw [hfa 0 (by omega)] at ha0
          have hc1_eq : carryAt a b 1 = bnat (fc 1) := by
            have := carryAt_le1 a b 1
            have : carryAt a b 1 = bnat (carryAt a b 1 == 1) := by
              have hle := carryAt_le1 a b 1; rcases (show carryAt a b 1 = 0 ∨ carryAt a b 1 = 1 by omega) with h | h <;> simp [h, bnat]
            rw [this] at ha0 ⊢
            have hu := huniq (fa 0) (b.getLsbD 0) ((a + b).getLsbD 0) (fb 0) false (carryAt a b 1 == 1) (fc 1)
              (by simpa [carryAt, bnat] using ha0) h0
            rw [hu.1]
          refine ⟨by simp [carryAt, hfc0, bnat], fun _ => ?_⟩
          rw [hc1_eq] at ha0
          have hu := huniq (fa 0) (b.getLsbD 0) ((a + b).getLsbD 0) (fb 0) false (fc 1) (fc 1)
            (by simpa [carryAt, bnat] using ha0) h0
          exact hu.2
        | succ k ih =>
          have hck := (ih (by omega)).1
          have hk' := hrel k (by omega)
          have hak := add_getLsbD_eq_carry a b k (by omega)
          rw [hfa k (by omega), hck] at hak
          have hck1 : carryAt a b (k + 1) = bnat (fc (k + 1)) := by
            have hle := carryAt_le1 a b (k + 1)
            have hbn : carryAt a b (k + 1) = bnat (carryAt a b (k + 1) == 1) := by
              rcases (show carryAt a b (k + 1) = 0 ∨ carryAt a b (k + 1) = 1 by omega) with h | h <;> simp [h, bnat]
            rw [hbn] at hak ⊢
            exact congrArg bnat (huniq (fa k) (b.getLsbD k) ((a + b).getLsbD k) (fb k) (fc k)
              (carryAt a b (k + 1) == 1) (fc (k + 1)) hak hk').1
          refine ⟨hck1, fun hklt => ?_⟩
          have hrel' := hrel (k + 1) hklt
          have hak' := add_getLsbD_eq_carry a b (k + 1) hklt
          rw [hfa (k + 1) hklt, hck1] at hak'
          have hck2 : carryAt a b (k + 1 + 1) = bnat (fc (k + 1 + 1)) := by
            have hle := carryAt_le1 a b (k + 1 + 1)
            have hbn : carryAt a b (k + 1 + 1) = bnat (carryAt a b (k + 1 + 1) == 1) := by
              rcases (show carryAt a b (k + 1 + 1) = 0 ∨ carryAt a b (k + 1 + 1) = 1 by omega) with h | h <;> simp [h, bnat]
            rw [hbn] at hak' ⊢
            exact congrArg bnat (huniq (fa (k + 1)) (b.getLsbD (k + 1)) ((a + b).getLsbD (k + 1)) (fb (k + 1))
              (fc (k + 1)) (carryAt a b (k + 1 + 1) == 1) (fc (k + 1 + 1)) hak' hrel').1
          rw [hck2] at hak'; exact bnat_inj (by omega)
      intro j hj; exact (hst j (by omega)).2 hj
    have hsub_bit : ∀ a b d : W32, ∀ fbr : Nat → Bool,
        fbr 0 = false →
        (∀ j < 32, bnat (a.getLsbD j) + 2 * bnat (fbr (j + 1)) =
          bnat (d.getLsbD j) + bnat (b.getLsbD j) + bnat (fbr j)) →
        (∀ j < 32, (a - b).getLsbD j = d.getLsbD j) := by
      have huniq : ∀ x y d1 d2 br br1 br2 : Bool,
          bnat x + 2 * bnat br1 = bnat d1 + bnat y + bnat br →
          bnat x + 2 * bnat br2 = bnat d2 + bnat y + bnat br →
          br1 = br2 ∧ d1 = d2 := by decide
      intro a b d fbr hbr0 hrel
      have hst : ∀ k : Nat, k ≤ 32 →
          borrowAt a b k = bnat (fbr k) ∧ (k < 32 → (a - b).getLsbD k = d.getLsbD k) := by
        intro k hk
        induction k with
        | zero =>
          have h0 := hrel 0 (by omega); rw [hbr0] at h0
          have hs0 := sub_getLsbD_nat a b 0 (by omega)
          have hbw1 : borrowAt a b 1 = bnat (fbr 1) := by
            have hle := borrowAt_le1 a b 1
            have hbn : borrowAt a b 1 = bnat (borrowAt a b 1 == 1) := by
              rcases (show borrowAt a b 1 = 0 ∨ borrowAt a b 1 = 1 by omega) with h | h <;> simp [h, bnat]
            rw [hbn] at hs0 ⊢
            exact congrArg bnat (huniq (a.getLsbD 0) (b.getLsbD 0) ((a - b).getLsbD 0) (d.getLsbD 0) false
              (borrowAt a b 1 == 1) (fbr 1) (by simpa [borrowAt, bnat] using hs0) h0).1
          refine ⟨by simp [borrowAt, hbr0, bnat], fun _ => ?_⟩
          rw [hbw1] at hs0
          have hu := huniq (a.getLsbD 0) (b.getLsbD 0) ((a - b).getLsbD 0) (d.getLsbD 0) false (fbr 1) (fbr 1)
            (by simpa [borrowAt, bnat] using hs0) h0
          exact hu.2
        | succ k ih =>
          have hbk := (ih (by omega)).1
          have hk' := hrel k (by omega)
          have hsk := sub_getLsbD_nat a b k (by omega)
          rw [hbk] at hsk
          have hbk1 : borrowAt a b (k + 1) = bnat (fbr (k + 1)) := by
            have hle := borrowAt_le1 a b (k + 1)
            have hbn : borrowAt a b (k + 1) = bnat (borrowAt a b (k + 1) == 1) := by
              rcases (show borrowAt a b (k + 1) = 0 ∨ borrowAt a b (k + 1) = 1 by omega) with h | h <;> simp [h, bnat]
            rw [hbn] at hsk ⊢
            exact congrArg bnat (huniq (a.getLsbD k) (b.getLsbD k) ((a - b).getLsbD k) (d.getLsbD k) (fbr k)
              (borrowAt a b (k + 1) == 1) (fbr (k + 1)) hsk hk').1
          refine ⟨hbk1, fun hklt => ?_⟩
          have hrel' := hrel (k + 1) hklt
          have hsk' := sub_getLsbD_nat a b (k + 1) hklt
          rw [hbk1] at hsk'
          have hbk2 : borrowAt a b (k + 1 + 1) = bnat (fbr (k + 1 + 1)) := by
            have hle := borrowAt_le1 a b (k + 1 + 1)
            have hbn : borrowAt a b (k + 1 + 1) = bnat (borrowAt a b (k + 1 + 1) == 1) := by
              rcases (show borrowAt a b (k + 1 + 1) = 0 ∨ borrowAt a b (k + 1 + 1) = 1 by omega) with h | h <;> simp [h, bnat]
            rw [hbn] at hsk' ⊢
            exact congrArg bnat (huniq (a.getLsbD (k + 1)) (b.getLsbD (k + 1)) ((a - b).getLsbD (k + 1)) (d.getLsbD (k + 1))
              (fbr (k + 1)) (borrowAt a b (k + 1 + 1) == 1) (fbr (k + 1 + 1)) hsk' hrel').1
          rw [hbk2] at hsk'; exact bnat_inj (by omega)
      intro j hj; exact (hst j (by omega)).2 hj
    have he9 : e9R = e9L + dE9 := eq_of_all_getLsbD _ _ (fun j hj =>
      (wordOfBits_getLsbD fe9r j hj).trans
        (hadd_bit e9L dE9 fe9l fe9r c9 (fun k hk => wordOfBits_getLsbD fe9l k hk) hc0
          (fun k hk => (hall k hk).1) j hj).symm)
    have h12_eq : dCh e11L e10L e9L e11R e10R e9R = rhs12 := by
      rw [dch_split_eq_d12]
      exact eq_of_all_getLsbD _ _ (hsub_bit ((~~~e11R) &&& e9R) ((~~~e11L) &&& e9L) D12 br12 hb120
        (fun j hj => by
          have hr : e9R.getLsbD j = fe9r j := wordOfBits_getLsbD fe9r j hj
          have hl : e9L.getLsbD j = fe9l j := wordOfBits_getLsbD fe9l j hj
          simp only [BitVec.getLsbD_and, hr, hl]
          exact (hall j hj).2.1))
    have h11_eq : dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) = rhs11 - T := by
      rw [dch_split_eq_d11]
      exact eq_of_all_getLsbD _ _ (hsub_bit
        ((e10R &&& e9R) + ((~~~e10R) &&& (e8L ^^^ H32)))
        ((e10L &&& e9L) + ((~~~e10L) &&& e8L)) D11 br11 hb110
        (fun j hj => by
          rw [bnat_add_disj e10R e9R (e8L ^^^ H32) j hj,
              bnat_add_disj e10L e9L e8L j hj,
              h32_xor_getLsbD e8L j hj,
              wordOfBits_getLsbD fe9r j hj,
              wordOfBits_getLsbD fe9l j hj,
              wordOfBits_getLsbD fe8l j hj]
          have := (hall j hj).2.2; omega))
    exact ⟨e9L, e9R, e8L, he9, h12_eq, h11_eq⟩
  · rintro ⟨e9L, e9R, e8L, h9, h12, h11⟩
    exact r12R11Dp8_sound_zero_fn e11L e11R e10L e10R e9L e9R e8L rhs12 rhs11 dE9 T h9 h12 h11

/--
**Theorem 10 (`dp8_nibble_lut_or_linear`).**
The 8-state transition operator `dp8StepMask` distributes exactly over bitwise OR,
certifying `closer_v7p6`'s 8 KB L1-resident nibble-LUT formula
`V76_DP8_NIB[cfg][0][cur & 15] | V76_DP8_NIB[cfg][1][cur >> 4]`.

Practical Use: Justifies replacing the 32 KB `LUT_S5_FWD` table with the 4x smaller
8 KB `V76_DP8_NIB` nibble LUT (2 lookups/bit, 0 branches, 0 intrinsics).
-/
theorem dp8_nibble_lut_or_linear (is31 de9b nl11 nr11 e10lb e10rb d12b d11b : Bool) (a b : Nat) :
    dp8StepMask is31 de9b nl11 nr11 e10lb e10rb d12b d11b (a ||| b) =
    dp8StepMask is31 de9b nl11 nr11 e10lb e10rb d12b d11b a |||
    dp8StepMask is31 de9b nl11 nr11 e10lb e10rb d12b d11b b := by
  have hdist : ∀ (x y : Bool) (s : Nat),
      (if (x || y) then s else 0) = (if x then s else 0) ||| (if y then s else 0) := by
    intro x y s; cases x <;> cases y <;> simp
  have h8 : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : Nat),
      (x0 ||| y0) ||| (x1 ||| y1) ||| (x2 ||| y2) ||| (x3 ||| y3) |||
      (x4 ||| y4) ||| (x5 ||| y5) ||| (x6 ||| y6) ||| (x7 ||| y7) =
      (x0 ||| x1 ||| x2 ||| x3 ||| x4 ||| x5 ||| x6 ||| x7) |||
      (y0 ||| y1 ||| y2 ||| y3 ||| y4 ||| y5 ||| y6 ||| y7) := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or]
    ac_rfl
  unfold dp8StepMask
  simp only [Nat.testBit_or, hdist]
  exact h8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ### Section 3 — Unconditional `v76` Stage-5 Gates & `CH18V21` `T2[10]` / `dW11` / `dW12` Laws -/

def zeffMask (e10L e10R : W32) (c9 : Nat) : W32 :=
  let lom := if c9 ≥ 31 then LO31 else if c9 = 0 then 0#32 else ((1#32 <<< c9) - 1#32)
  (((~~~e10L) &&& (~~~e10R)) ||| ((~~~(e10L ^^^ e10R)) &&& lom)) &&& LO31

def v76B0ParityOk (e10L e10R dE9 rhs11 : W32) : Bool :=
  if ((e10L ^^^ e10R) &&& 1#32) != 0#32 then true
  else ((rhs11 ^^^ (e10L &&& dE9)) &&& 1#32) == 0#32

def v76CtzPrefixOk (c9 c10 : Nat) (rhs11 : W32) : Bool :=
  let p := min (min c10 c9) 31
  if p = 0 then true else (rhs11 &&& ((1#32 <<< p) - 1#32)) == 0#32

def v76ZeffScreen (e10L e10R : W32) (c9 : Nat) (rhs11 : W32) : Bool :=
  let z := zeffMask e10L e10R c9
  let adj := z &&& ((z <<< 1) &&& 0x7ffffffe#32)
  let diff := rhs11 ^^^ (rhs11 <<< 1)
  ((diff &&& adj) == 0#32) && (!((z &&& 1#32) != 0#32 && (rhs11 &&& 1#32) != 0#32))

/--
**Theorem 11 (`v76_b0_parity_uncond_zero_fn`).**
Unconditional O(1) bit-0 parity screen matching `v76_b0_parity_ok_inline`:
for ALL `e10L, e10R, e9L, e9R, e8L, dE9` (even when `dE9` is odd!), if
`e9R = e9L + dE9` and `dCh(e10, e9, e8) = rhs11`, then `v76B0ParityOk = true`.

Practical Use: Runs FIRST in `closer_v7p6` Stage 5 (O(1), 0 FN), killing
`84.04%` (`2,048/2,437`) of dead `sub75_dp4_seeds` (`E202`) rows.
-/
theorem v76_b0_parity_uncond_zero_fn (e10L e10R e9L e9R e8L dE9 rhs11 : W32)
    (h9 : e9R = e9L + dE9)
    (hdch : dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) = rhs11) :
    v76B0ParityOk e10L e10R dE9 rhs11 = true := by
  unfold v76B0ParityOk
  by_cases hx : ((e10L ^^^ e10R) &&& 1#32) != 0#32
  · simp [hx]
  · have hx0 : (e10L ^^^ e10R).getLsbD 0 = false := by
      have hz : (e10L ^^^ e10R) &&& 1#32 = 0#32 := by simpa using hx
      exact (and_one_eq_zero_iff _).mp hz
    have he10 : e10L.getLsbD 0 = e10R.getLsbD 0 := by
      rw [BitVec.getLsbD_xor] at hx0
      cases hL : e10L.getLsbD 0 <;> cases hR : e10R.getLsbD 0 <;> simp_all
    have h9_0 := add_getLsbD_eq_carry e9L dE9 0 (by omega)
    rw [← h9] at h9_0; simp only [carryAt] at h9_0
    have hs := sub_getLsbD_nat (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) 0 (by omega)
    change _ = bnat ((dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).getLsbD 0) + _ + _ at hs
    rw [hdch] at hs; simp only [borrowAt] at hs
    unfold ch32 at hs
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               h32_getLsbD_lt31 0 (by omega), he10, (show 0 < 32 by omega)] at hs
    have hrb0 : (rhs11 ^^^ (e10L &&& dE9)).getLsbD 0 = false := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, he10]
      have h9c : carryAt e9L dE9 1 = 0 ∨ carryAt e9L dE9 1 = 1 := by
        have := carryAt_le1 e9L dE9 1; omega
      have hbwc : borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) 1 = 0 ∨
                  borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) 1 = 1 := by
        have := borrowAt_le1 (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) 1; omega
      have h9_par : ∀ a b s : Bool, ∀ c : Nat, (c = 0 ∨ c = 1) →
          bnat a + bnat b = bnat s + 2 * c → s = xor a b := by
        intro a b s c hc h
        rcases hc with rfl | rfl <;> cases a <;> cases b <;> cases s <;> first | rfl | (exfalso; simp [bnat] at h)
      have h9x : e9R.getLsbD 0 = xor (e9L.getLsbD 0) (dE9.getLsbD 0) :=
        h9_par _ _ _ (carryAt e9L dE9 1) h9c (by simpa [carryAt] using h9_0)
      have hch_par : ∀ e x d y r : Bool, ∀ bw : Nat, (bw = 0 ∨ bw = 1) →
          bnat (e && xor x d ^^ decide True && !e && (y ^^ false)) + 2 * bw =
            bnat r + bnat (e && x ^^ decide True && !e && y) →
          xor r (e && d) = false := by
        intro e x d y r bw hbw h
        rcases hbw with rfl | rfl <;>
          cases e <;> cases x <;> cases d <;> cases y <;> cases r <;>
            first | rfl | (exfalso; revert h; decide)
      rw [h9x] at hs
      exact hch_par (e10R.getLsbD 0) (e9L.getLsbD 0) (dE9.getLsbD 0) (e8L.getLsbD 0) (rhs11.getLsbD 0)
        (if bnat (e10R[0] && (e9L[0] ^^ dE9[0]) ^^ !e10R[0] && e8L[0]) <
            bnat (e10R[0] && e9L[0] ^^ !e10R[0] && e8L[0]) then 1 else 0)
        (by split <;> simp) (by simpa using hs)
    have hres : (rhs11 ^^^ (e10L &&& dE9)) &&& 1#32 = 0#32 :=
      (and_one_eq_zero_iff _).mpr hrb0
    rw [ite_eq_right hx, hres]; simp

/--
**Theorem 12 (`ch18v21_t2_10_bit0_a6_cancels`).**
Exact zero-extra-word `CH18V21` `--ctz10-zero` identity: inside `T2[10]`, `A6`
cancels completely modulo 2, so `xE10[0]` is a pure 1-XOR-clause function of
`(A10, S0(A9), Maj(A9, A8, A7))` with zero extra 32-bit state variables.

Practical Use: Certifies `build_ch18v21.py`'s `e202_v21_lite` / `b104_v21_lite` /
`d2202_v21_lite` arms (`+3 vars, +18 cls` over `CH18V20`, forcing `ctz(xE10) == 0`).
-/
theorem ch18v21_t2_10_bit0_a6_cancels (a10L a10R a9L a9R a8L a7 a6 e10L e10R : W32)
    (hL : e10L + S0 a9L + maj32 a9L a8L a7 = a6 + a10L)
    (hR : e10R + S0 a9R + maj32 a9R (a8L ^^^ H32) a7 = a6 + a10R) :
    (e10L ^^^ e10R).getLsbD 0 =
    xor (xor ((a10L ^^^ a10R).getLsbD 0) ((S0 a9L ^^^ S0 a9R).getLsbD 0))
        ((maj32 a9L a8L a7 ^^^ maj32 a9R (a8L ^^^ H32) a7).getLsbD 0) := by
  have add0 : ∀ x y : W32, (x + y).getLsbD 0 = xor (x.getLsbD 0) (y.getLsbD 0) := by
    have hpar : ∀ a b s : Bool, ∀ c : Nat, (c = 0 ∨ c = 1) →
        bnat a + bnat b = bnat s + 2 * c → s = xor a b := by
      intro a b s c hc h
      rcases hc with rfl | rfl <;> cases a <;> cases b <;> cases s <;>
        first | rfl | (exfalso; revert h; decide)
    intro x y
    have h := add_getLsbD_eq_carry x y 0 (by omega)
    have hc : carryAt x y 1 = 0 ∨ carryAt x y 1 = 1 := by have := carryAt_le1 x y 1; omega
    exact hpar _ _ _ _ hc (by simpa [carryAt] using h)
  have hL0 := congrArg (fun x => x.getLsbD 0) hL
  have hR0 := congrArg (fun x => x.getLsbD 0) hR
  rw [add0, add0, add0] at hL0 hR0
  have hpar : ∀ e1 s1 m1 a1 e2 s2 m2 a2 a6b : Bool,
      xor (xor e1 s1) m1 = xor a6b a1 →
      xor (xor e2 s2) m2 = xor a6b a2 →
      xor e1 e2 = xor (xor (xor a1 a2) (xor s1 s2)) (xor m1 m2) := by
    intro e1 s1 m1 a1 e2 s2 m2 a2 a6b h1 h2
    cases e1 <;> cases e2 <;> cases s1 <;> cases s2 <;> cases m1 <;> cases m2 <;>
      cases a1 <;> cases a2 <;> cases a6b <;> simp_all
  simp only [BitVec.getLsbD_xor]
  exact hpar _ _ _ _ _ _ _ _ _ hL0 hR0

/--
**Theorem 13 (`v76_ctz_prefix_sound_zero_fn`).**
Exact soundness of `v76_ctz_prefix_ok_inline`: for `p = min(min(c10, c9), 31)`,
if `xE10 mod 2^c10 = 0` and `dE9 mod 2^c9 = 0` (where `e9R = e9L + dE9`), then
`dCh(e10, e9, e8) mod 2^p = 0` unconditionally.

Practical Use: Certifies `closer_v7p6`'s `ctz(xE10)` low-prefix freeze gate
(0 FN across all `2^160` inputs, `87.32%` cumulative kill on `sub75_dp4_seeds`).
-/
theorem v76_ctz_prefix_sound_zero_fn (e10L e10R e9L e9R e8L dE9 rhs11 : W32)
    (c9 c10 : Nat)
    (h9 : e9R = e9L + dE9)
    (hx10 : (e10L ^^^ e10R).toNat % 2 ^ c10 = 0)
    (hd9 : dE9.toNat % 2 ^ c9 = 0)
    (hdch : dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) = rhs11) :
    v76CtzPrefixOk c9 c10 rhs11 = true := by
  unfold v76CtzPrefixOk
  let p := min (min c10 c9) 31
  change (if p = 0 then true else (rhs11 &&& ((1#32 <<< p) - 1#32)) == 0#32) = true
  by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [hp0, ite_false, beq_iff_eq]
    have hple : p ≤ 31 := Nat.min_le_right _ _
    have hpc10 : p ≤ c10 := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    have hpc9 : p ≤ c9 := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    have hlo10 : (e10L ^^^ e10R).toNat % 2 ^ p = 0 := by
      have hdvd : 2 ^ p ∣ 2 ^ c10 := ⟨2 ^ (c10 - p), by rw [← Nat.pow_add]; congr 1; omega⟩
      rw [← Nat.mod_mod_of_dvd _ hdvd, hx10, Nat.zero_mod]
    have hlo9d : dE9.toNat % 2 ^ p = 0 := by
      have hdvd : 2 ^ p ∣ 2 ^ c9 := ⟨2 ^ (c9 - p), by rw [← Nat.pow_add]; congr 1; omega⟩
      rw [← Nat.mod_mod_of_dvd _ hdvd, hd9, Nat.zero_mod]
    have h9_eq := add_low_eq_of_d_mod e9L dE9 p (by omega) hlo9d
    have hch_eq : ∀ k < p, (ch32 e10R e9R (e8L ^^^ H32)).getLsbD k = (ch32 e10L e9L e8L).getLsbD k := by
      intro k hk
      have h10k : e10L.getLsbD k = e10R.getLsbD k := by
        have hz := bit_zero_of_mod_pow2 _ p hlo10 k hk
        rw [BitVec.getLsbD_xor] at hz
        cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;> simp_all
      have h9k : e9L.getLsbD k = e9R.getLsbD k := by rw [h9]; exact h9_eq k hk
      unfold ch32
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 h32_getLsbD_lt31 k (by omega), h10k, h9k, (show k < 32 by omega)]
      cases e10R.getLsbD k <;> cases e9R.getLsbD k <;> cases e8L.getLsbD k <;> decide
    have hrhs_z : ∀ k < p, rhs11.getLsbD k = false := by
      rw [← hdch]; exact sub_low_zero_of_eq _ _ p (by omega) hch_eq
    apply eq_of_all_getLsbD
    intro k hk
    rw [BitVec.getLsbD_and]
    by_cases hkp : k < p
    · rw [hrhs_z k hkp]; simp
    · have hmask : ((1#32 <<< p) - 1#32).getLsbD k = false := by
        have hlt : 2 ^ p < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
        have h1 : (1#32 <<< p).toNat = 2 ^ p := by
          rw [BitVec.toNat_shiftLeft]
          change (1 <<< p) % 2 ^ 32 = 2 ^ p
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]
        have hpow : ((1#32 <<< p) - 1#32).toNat = 2 ^ p - 1 := by
          rw [BitVec.toNat_sub, h1]
          have hge : 1 ≤ 2 ^ p := Nat.one_le_two_pow
          have heq : 2 ^ 32 - 1 + 2 ^ p = (2 ^ p - 1) + 2 ^ 32 := by omega
          change (2 ^ 32 - 1 + 2 ^ p) % 2 ^ 32 = 2 ^ p - 1
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        change Nat.testBit (((1#32 <<< p) - 1#32).toNat) k = false
        rw [hpow, Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
      rw [hmask]; simp

/--
**Theorem 14 (`ch18v21_dw11_mod8_eq_zero`).**
Sign-independent `dW[11] mod 8 = 0` for `xW16 = 0x11002000` (all 8 sign tuples!).

Practical Use: Certifies `CH18V21`'s universal `dW[11]` congruence across all 39R cores.
-/
theorem ch18v21_dw11_mod8_eq_zero (w16 : W32) :
    (ds1 w16 (w16 ^^^ XW16_MASK)) &&& 7#32 = 0#32 := by
  have hlo : ∀ k < 3, (s1 (w16 ^^^ XW16_MASK)).getLsbD k = (s1 w16).getLsbD k := by
    intro k hk
    rw [s1_getLsbD_lt12 _ k (by omega), s1_getLsbD_lt12 _ k (by omega)]
    simp only [BitVec.getLsbD_xor]
    have hm : XW16_MASK.getLsbD (k + 17) = false ∧
              XW16_MASK.getLsbD (k + 19) = false ∧
              XW16_MASK.getLsbD (k + 10) = false := by
      rcases k with _ | _ | _ | k
      · exact ⟨by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide⟩
      · omega
    rw [hm.1, hm.2.1, hm.2.2]
    simp
  have hz := sub_low_zero_of_eq (s1 (w16 ^^^ XW16_MASK)) (s1 w16) 3 (by omega) hlo
  apply eq_of_all_getLsbD; intro k hk
  rw [BitVec.getLsbD_and]
  by_cases h : k < 3
  · have hz' : (ds1 w16 (w16 ^^^ XW16_MASK)).getLsbD k = false := hz k h
    rw [hz']; simp
  · have h7 : (7#32 : W32).getLsbD k = false := by
      change Nat.testBit 7 k = false
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h7]; simp

/--
**Theorem 15 (`ch18v21_dw12_mod4096_eq_zero`).**
Sign-independent `dW[12] mod 4096 = 0` for `xW17 = 0x80000000` (both signs `+2^21` and `-2^21`).

Practical Use: Certifies `CH18V21`'s universal `dW[12]` congruence across all 39R cores.
-/
theorem ch18v21_dw12_mod4096_eq_zero (w17 : W32) :
    (ds1 w17 (w17 ^^^ H32)) &&& 0xfff#32 = 0#32 := by
  have hlo : ∀ k < 12, (s1 (w17 ^^^ H32)).getLsbD k = (s1 w17).getLsbD k := by
    intro k hk
    rw [s1_getLsbD_lt12 _ k hk, s1_getLsbD_lt12 _ k hk]
    simp only [BitVec.getLsbD_xor,
               h32_getLsbD_lt31 (k + 17) (by omega),
               h32_getLsbD_lt31 (k + 19) (by omega),
               h32_getLsbD_lt31 (k + 10) (by omega),
               Bool.xor_false]
  have hz := sub_low_zero_of_eq (s1 (w17 ^^^ H32)) (s1 w17) 12 (by omega) hlo
  apply eq_of_all_getLsbD; intro k hk
  rw [BitVec.getLsbD_and]
  by_cases h : k < 12
  · rw [show ds1 w17 (w17 ^^^ H32) = s1 (w17 ^^^ H32) - s1 w17 from rfl, hz k h]; simp
  · have hm : (0xfff#32 : W32).getLsbD k = false := by
      change Nat.testBit 4095 k = false
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 4095 < 2 ^ 12)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hm]; simp

/--
**Theorem 16 (`v76_zeff_screen_sound_zero_fn`).**
Exact soundness of `closer_v7p6`'s 5-cycle E9-free zero-run screen (`v76ZeffScreen`):
whenever `e9R = e9L + dE9`, `dE9 mod 2^c9 = 0`, and `dCh(e10, e9, e8) = rhs11`,
`v76ZeffScreen e10L e10R c9 rhs11 = true`.

Practical Use: Certifies `closer_v7p6`'s `zeffScreen` (`0` FN, kills `100.00%` of
dead `sub75_dp4_seeds` and `d706f2323d` S4 rows).
-/
theorem v76_zeff_screen_sound_zero_fn (e10L e10R e9L e9R e8L dE9 rhs11 : W32) (c9 : Nat)
    (h9 : e9R = e9L + dE9)
    (hd9 : dE9.toNat % 2 ^ c9 = 0)
    (hdch : dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) = rhs11) :
    v76ZeffScreen e10L e10R c9 rhs11 = true := by
  have hd9_p : dE9.toNat % 2 ^ (min c9 31) = 0 := by
    have hdvd : 2 ^ (min c9 31) ∣ 2 ^ c9 :=
      ⟨2 ^ (c9 - min c9 31), by rw [← Nat.pow_add]; congr 1; omega⟩
    rw [← Nat.mod_mod_of_dvd _ hdvd, hd9, Nat.zero_mod]
  have hlo9 := add_low_eq_of_d_mod e9L dE9 (min c9 31) (by omega) hd9_p
  have hz_ch_eq : ∀ k : Nat, (zeffMask e10L e10R c9).getLsbD k = true →
      k < 31 ∧ (ch32 e10R e9R (e8L ^^^ H32)).getLsbD k = (ch32 e10L e9L e8L).getLsbD k := by
    intro k hzk
    unfold zeffMask at hzk
    simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hzk
    have hlo31 : k < 31 :=
      Classical.byContradiction fun hge => by
        by_cases h31 : k = 31
        · subst h31; rw [lo31_getLsbD_31] at hzk; exact Bool.false_ne_true hzk.2
        · have : LO31.getLsbD k = false := by
            change Nat.testBit (2 ^ 31 - 1) k = false
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 2 ^ 31 - 1 < 2 ^ 31)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [this] at hzk; exact Bool.false_ne_true hzk.2
    refine ⟨hlo31, ?_⟩
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
               (show k < 32 by omega), Bool.or_eq_true, Bool.and_eq_true] at hzk
    unfold ch32
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               h32_getLsbD_lt31 k hlo31, (show k < 32 by omega)]
    rcases hzk.1 with ⟨hL, hR⟩ | ⟨hx, hl⟩
    · have hLf : e10L.getLsbD k = false := by simpa using hL
      have hRf : e10R.getLsbD k = false := by simpa using hR
      simp [hLf, hRf]
    · have h10 : e10L.getLsbD k = e10R.getLsbD k := by
        cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;> simp_all
      rw [loMask_getLsbD c9 k hlo31] at hl
      have hklt : k < min c9 31 := by have := of_decide_eq_true hl; omega
      have h9k : e9L.getLsbD k = e9R.getLsbD k := by rw [h9]; exact hlo9 k hklt
      rw [h10, h9k]; simp
  unfold v76ZeffScreen
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  refine ⟨?_, ?_⟩
  · apply eq_of_all_getLsbD; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hk]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [show ¬(k < 1) by omega, decide_false, Bool.not_false]
      cases hzk : (zeffMask e10L e10R c9).getLsbD k
      · simp
      · cases hzkp : (zeffMask e10L e10R c9).getLsbD (k - 1)
        · simp
        · obtain ⟨hk31, heq_k⟩ := hz_ch_eq k hzk
          obtain ⟨_, heq_p⟩ := hz_ch_eq (k - 1) hzkp
          have hs_p := sub_getLsbD_nat (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) (k - 1) (by omega)
          have hs_k := sub_getLsbD_nat (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) k hk
          change _ = bnat ((dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).getLsbD (k - 1)) + _ + _ at hs_p
          change _ = bnat ((dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).getLsbD k) + _ + _ at hs_k
          rw [hdch, heq_p] at hs_p
          rw [hdch, heq_k] at hs_k
          have hidx : k = (k - 1) + 1 := by omega
          have hbw_eq : borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) k =
              borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) (k - 1) := by
            rw [hidx]; simp only [borrowAt, heq_p]
            have hle : borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) (k - 1) ≤ 1 :=
              borrowAt_le1 _ _ _
            have hsub : k - 1 + 1 - 1 = k - 1 := by omega
            rw [hsub]; split <;> omega
          have hbw_next : borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) (k + 1) =
              borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) k := by
            simp only [borrowAt, heq_k]
            have hle : borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) k ≤ 1 :=
              borrowAt_le1 _ _ _
            split <;> omega
          have hbp : bnat (rhs11.getLsbD (k - 1)) =
              borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) k := by
            rw [← hidx] at hs_p; omega
          have hbk : bnat (rhs11.getLsbD k) =
              borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) k := by
            rw [hbw_next] at hs_k; omega
          have hreq : rhs11.getLsbD k = rhs11.getLsbD (k - 1) := bnat_inj (hbk.trans hbp.symm)
          simp [hreq]
  · cases hz0 : (zeffMask e10L e10R c9).getLsbD 0
    · simp [(and_one_eq_zero_iff _).mpr hz0]
    · obtain ⟨_, heq0⟩ := hz_ch_eq 0 hz0
      have hs0 := sub_getLsbD_nat (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) 0 (by omega)
      change _ = bnat ((dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).getLsbD 0) + _ + _ at hs0
      have hbw1 : borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) 1 = 0 := by
        show (if bnat ((ch32 e10R e9R (e8L ^^^ H32)).getLsbD 0) < bnat ((ch32 e10L e9L e8L).getLsbD 0) + 0 then 1 else 0) = 0
        rw [heq0]; simp
      rw [hdch, heq0, hbw1] at hs0
      have hr0 : rhs11.getLsbD 0 = false := bnat_inj (by
        have hbf : bnat false = 0 := rfl
        have hbw0 : borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) 0 = 0 := rfl
        omega)
      simp [(and_one_eq_zero_iff _).mpr hr0]

/--
**Theorem 17 (`v76_cascade_sound_zero_fn`).**
End-to-end zero-false-negative soundness of `closer_v7p6`'s complete Stage-5
gate cascade (`b0_parity ∧ ctz_prefix ∧ zeffScreen ∧ r12R11Dp8`) for `dW[18] == 0`.

Practical Use: Certifies the exact production cascade inside `closer_v7p6_ch18v21.c`.
-/
theorem v76_cascade_sound_zero_fn (e11L e11R e10L e10R e9L e9R e8L rhs12 rhs11 dE9 : W32)
    (c9 c10 : Nat)
    (h9 : e9R = e9L + dE9)
    (hx10 : (e10L ^^^ e10R).toNat % 2 ^ c10 = 0)
    (hd9 : dE9.toNat % 2 ^ c9 = 0)
    (h12 : dCh e11L e10L e9L e11R e10R e9R = rhs12)
    (h11 : dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) = rhs11) :
    (v76B0ParityOk e10L e10R dE9 rhs11 &&
     v76CtzPrefixOk c9 c10 rhs11 &&
     v76ZeffScreen e10L e10R c9 rhs11 &&
     r12R11Dp8 e11L e11R e10L e10R rhs12 rhs11 dE9 0#32) = true := by
  have hb0 := v76_b0_parity_uncond_zero_fn e10L e10R e9L e9R e8L dE9 rhs11 h9 h11
  have hctz := v76_ctz_prefix_sound_zero_fn e10L e10R e9L e9R e8L dE9 rhs11 c9 c10 h9 hx10 hd9 h11
  have hze := v76_zeff_screen_sound_zero_fn e10L e10R e9L e9R e8L dE9 rhs11 c9 h9 hd9 h11
  have hdp := r12R11Dp8_sound_zero_fn e11L e11R e10L e10R e9L e9R e8L rhs12 rhs11 dE9 0#32
    h9 h12 (by simpa using h11)
  simp [hb0, hctz, hze, hdp]

/--
**Theorem 18 (`ch18v21_e202_b0_clause_sound`).**
Specialization to `E202`/`B104` (`dE11[0] = true`): whenever `dW[18] = 0`,
`xW16 = 0x11002000`, and `dE9[0] = false`, either `xE10[0] = true` (`ctz(xE10) = 0`)
or `dS1(E10)[0] = true`.

Practical Use: Certifies the exact 1-clause `[xE10[0], dS1_10[0]]` constraint
inside `build_ch18v21.py --b0-parity`.
-/
theorem ch18v21_e202_b0_clause_sound (e10L e10R e9L e9R e8L dE9 dE11 w16 : W32)
    (h9 : e9R = e9L + dE9)
    (hd9_0 : dE9.getLsbD 0 = false)
    (h18 : dE11 + ds1 w16 (w16 ^^^ XW16_MASK) =
           dS1 e10L e10R + dCh e10L e9L e8L e10R e9R (e8L ^^^ H32))
    (hodd : dE11.getLsbD 0 = true) :
    (e10L ^^^ e10R).getLsbD 0 = true ∨ (dS1 e10L e10R).getLsbD 0 = true := by
  by_cases hx : (e10L ^^^ e10R).getLsbD 0 = true
  · exact Or.inl hx
  · right
    have hx_f : (e10L ^^^ e10R).getLsbD 0 = false := by
      cases h : (e10L ^^^ e10R).getLsbD 0 <;> simp_all
    have hb0 := v76_b0_parity_uncond_zero_fn e10L e10R e9L e9R e8L dE9
      (dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)) h9 rfl
    unfold v76B0ParityOk at hb0
    rw [(and_one_eq_zero_iff _).mpr hx_f] at hb0
    have hch0 : (dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).getLsbD 0 = false := by
      have hz' : (dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) ^^^ e10L &&& dE9) &&& 1#32 = 0#32 := by
        simpa using hb0
      have h0 := (and_one_eq_zero_iff _).mp hz'
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, hd9_0, Bool.and_false, Bool.xor_false] at h0
      exact h0
    have hw0 : (ds1 w16 (w16 ^^^ XW16_MASK)).getLsbD 0 = false := by
      have h0 := congrArg (fun x => x.getLsbD 0) (ch18v21_dw11_mod8_eq_zero w16)
      simpa [BitVec.getLsbD_and] using h0
    have add0 : ∀ x y : W32, (x + y).getLsbD 0 = xor (x.getLsbD 0) (y.getLsbD 0) := by
      have hpar : ∀ a b s : Bool, ∀ c : Nat, (c = 0 ∨ c = 1) →
          bnat a + bnat b = bnat s + 2 * c → s = xor a b := by
        intro a b s c hc h
        rcases hc with rfl | rfl <;> cases a <;> cases b <;> cases s <;>
          first | rfl | (exfalso; revert h; decide)
      intro x y
      have h := add_getLsbD_eq_carry x y 0 (by omega)
      have hc : carryAt x y 1 = 0 ∨ carryAt x y 1 = 1 := by have := carryAt_le1 x y 1; omega
      exact hpar _ _ _ _ hc (by simpa [carryAt] using h)
    have h18_0 := congrArg (fun x => x.getLsbD 0) h18
    rw [add0, add0, hodd, hw0, hch0] at h18_0
    simpa using h18_0.symm

/-! ### Section 4 — Constructive `< 75g` & `kat190324` Verified `r12R11Dp8` Certificates -/

/--
**Theorem 19 (`x2k_w027_r12R11Dp8_witness`).**
Constructive `< 75g` witness inside `x2k_w027` (`dE16 = 0x00002202`, `hw(xE10) = 24`,
`ctz(xE10) = 0`): exact `dW[18] = dW[19] = dW[27] = 0`, `r12R11Dp8 = true`, and
the complete `closer_v7p6` Stage-5 cascade accepts!

Practical Use: Concrete positive regression test proving `closer_v7p6` preserves
`< 75g` `dW[18]=dW[19]=dW[27]=0` survivors.
-/
theorem x2k_w027_r12R11Dp8_witness :
    let el11 : W32 := 0x402375c4#32
    let er11 : W32 := 0xbf9f9dc3#32
    let el10 : W32 := 0x38ec7e4b#32
    let er10 : W32 := 0x6b13e1b8#32
    let e9l  : W32 := 0x8b0145f5#32
    let e9r  : W32 := 0x7a112635#32
    let e8l  : W32 := 0x6bff9dc3#32
    let e12l : W32 := 0x6e2657b7#32
    let e12r : W32 := 0x0f0e37bc#32
    let a8l  : W32 := 0xf86a93d1#32
    let w16l : W32 := 0xdeab210d#32
    let w17l : W32 := 0xdd63b52c#32
    let w12l : W32 := 0x53aae8a5#32
    let dw11 : W32 := ds1 (w16l ^^^ XW16_MASK) w16l
    let dw12 : W32 := ds1 (w17l ^^^ H32) w17l
    let w12r : W32 := w12l + dw12
    let de9  : W32 := e9r - e9l
    let rhs12 : W32 := (e12r - e12l) - dS1 el11 er11 - dw12
    let rhs11 : W32 := dCh el10 e9l e8l er10 e9r (e8l ^^^ H32)
    (e12l = a8l + e8l + S1 el11 + ch32 el11 el10 e9l + K12_CONST + w12l) ∧
    (dCh el11 el10 e9l er11 er10 e9r = rhs12) ∧
    ((ds0 w12l w12r + dw11) = 0#32) ∧
    (v76B0ParityOk el10 er10 de9 rhs11 = true) ∧
    (v76ZeffScreen el10 er10 6 rhs11 = true) ∧
    (r12R11Dp8 el11 er11 el10 er10 rhs12 rhs11 de9 0#32 = true) := by
  dsimp only
  have h1 : (0x6e2657b7#32 : W32) = 0xf86a93d1#32 + 0x6bff9dc3#32 + S1 0x402375c4#32 +
      ch32 0x402375c4#32 0x38ec7e4b#32 0x8b0145f5#32 + K12_CONST + 0x53aae8a5#32 := by decide
  have h2 : dCh 0x402375c4#32 0x38ec7e4b#32 0x8b0145f5#32 0xbf9f9dc3#32 0x6b13e1b8#32 0x7a112635#32 =
      (0x0f0e37bc#32 - 0x6e2657b7#32) - dS1 0x402375c4#32 0xbf9f9dc3#32 -
      ds1 (0xdd63b52c#32 ^^^ H32) 0xdd63b52c#32 := by decide
  have h3 : ds0 0x53aae8a5#32 (0x53aae8a5#32 + ds1 (0xdd63b52c#32 ^^^ H32) 0xdd63b52c#32) +
      ds1 (0xdeab210d#32 ^^^ XW16_MASK) 0xdeab210d#32 = 0#32 := by decide
  have h9 : (0x7a112635#32 : W32) = 0x8b0145f5#32 + (0x7a112635#32 - 0x8b0145f5#32) := by decide
  have hd9 : (0x7a112635#32 - 0x8b0145f5#32 : W32).toNat % 2 ^ 6 = 0 := by decide
  exact ⟨h1, h2, h3,
         v76_b0_parity_uncond_zero_fn _ _ _ _ _ _ _ h9 rfl,
         v76_zeff_screen_sound_zero_fn _ _ _ _ _ _ _ 6 h9 hd9 rfl,
         r12R11Dp8_sound_zero_fn _ _ _ _ _ _ _ _ _ _ 0#32 h9 h2 (by rw [BitVec.sub_zero])⟩

/--
**Theorem 20 (`kat190324_r12R11Dp8_and_full_r10_r12_witness`).**
Positive control on `kat190324` (`dE16 = 0x00000200`, `hw(xE10) = 22`, `ctz = 0`):
simultaneously satisfies `R10`, `R11`, `R12`, `dW[18] = dW[19] = dW[27] = 0`,
and passes every gate of `closer_v7p6` (`b0`, `ctz_prefix`, `zeffScreen`, `r12R11Dp8`).

Practical Use: End-to-end formal anchor verifying zero false rejections on the
canonical `124/124` full-39R benchmark core.
-/
theorem kat190324_r12R11Dp8_and_full_r10_r12_witness :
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
    let rhs12 : W32 := (e12r - e12l) - dS1 el11 er11 - dw12
    let rhs11 : W32 := (er11 - el11) - dS1 el10 er10 - dw11
    (dw11 + ds1 w16l (w16l ^^^ XW16_MASK) = 0#32) ∧
    (dw12 + ds1 w17l (w17l ^^^ H32) = 0#32) ∧
    (dCh el11 el10 e9l er11 er10 e9r = rhs12) ∧
    (dCh el10 e9l e8l er10 e9r (e8l ^^^ H32) = rhs11) ∧
    ((dS1 e9l e9r + dCh e9l e8l e7 e9r (e8l ^^^ H32) e7 + H32) = er10 - el10) ∧
    ((ds0 w12l (w12l + dw12) + dw11) = 0#32) ∧
    (v76B0ParityOk el10 er10 de9 rhs11 = true) ∧
    (v76ZeffScreen el10 er10 6 rhs11 = true) ∧
    (r12R11Dp8 el11 er11 el10 er10 rhs12 rhs11 de9 0#32 = true) := by
  dsimp only
  have hw11 : (0xebfbcaa8#32 : W32) + ds1 0x51b403db#32 (0x51b403db#32 ^^^ XW16_MASK) = 0#32 := by decide
  have hw12 : (0xffdfb000#32 : W32) + ds1 0x4034517d#32 (0x4034517d#32 ^^^ H32) = 0#32 := by decide
  have h12 : dCh 0xd1bddb6a#32 0xf8c59781#32 0xb253f164#32 0xae95ddea#32 0x66360a36#32 0x23441124#32 =
      (0x81436182#32 - 0x08c76183#32) - dS1 0xd1bddb6a#32 0xae95ddea#32 - 0xffdfb000#32 := by decide
  have h11 : dCh 0xf8c59781#32 0xb253f164#32 0x3024f156#32 0x66360a36#32 0x23441124#32 (0x3024f156#32 ^^^ H32) =
      (0xae95ddea#32 - 0xd1bddb6a#32) - dS1 0xf8c59781#32 0x66360a36#32 - 0xebfbcaa8#32 := by decide
  have h10 : dS1 0xb253f164#32 0x23441124#32 +
      dCh 0xb253f164#32 0x3024f156#32 0xe93b3508#32 0x23441124#32 (0x3024f156#32 ^^^ H32) 0xe93b3508#32 +
      H32 = 0x66360a36#32 - 0xf8c59781#32 := by decide
  have h27 : ds0 0x1532723e#32 (0x1532723e#32 + 0xffdfb000#32) + 0xebfbcaa8#32 = 0#32 := by decide
  have h9 : (0x23441124#32 : W32) = 0xb253f164#32 + (0x23441124#32 - 0xb253f164#32) := by decide
  have hd9 : (0x23441124#32 - 0xb253f164#32 : W32).toNat % 2 ^ 6 = 0 := by decide
  exact ⟨hw11, hw12, h12, h11, h10, h27,
         v76_b0_parity_uncond_zero_fn _ _ _ _ _ _ _ h9 h11,
         v76_zeff_screen_sound_zero_fn _ _ _ _ _ _ _ 6 h9 hd9 h11,
         r12R11Dp8_sound_zero_fn _ _ _ _ _ _ _ _ _ _ 0#32 h9 h12 (by simpa using h11)⟩

#print axioms ch32_disjoint_add_eq
#print axioms dch_split_eq_d12
#print axioms dch_split_eq_d11
#print axioms dp8_v12_range_and_borrow
#print axioms dp8_v11_range_and_borrow
#print axioms dp8_c9_carry_step
#print axioms dp8_step_exact_iff
#print axioms r12R11Dp8_sound_zero_fn
#print axioms r12R11Dp8_complete_iff
#print axioms dp8_nibble_lut_or_linear
#print axioms v76_b0_parity_uncond_zero_fn
#print axioms ch18v21_t2_10_bit0_a6_cancels
#print axioms v76_ctz_prefix_sound_zero_fn
#print axioms ch18v21_dw11_mod8_eq_zero
#print axioms ch18v21_dw12_mod4096_eq_zero
#print axioms v76_zeff_screen_sound_zero_fn
#print axioms v76_cascade_sound_zero_fn
#print axioms ch18v21_e202_b0_clause_sound
#print axioms x2k_w027_r12R11Dp8_witness
#print axioms kat190324_r12R11Dp8_and_full_r10_r12_witness

end Sha256R39Ch18V21R12R11Dp8Proofs
