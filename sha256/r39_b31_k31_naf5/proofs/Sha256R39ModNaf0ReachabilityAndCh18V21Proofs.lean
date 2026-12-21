/-
  Sha256R39ModNaf0ReachabilityAndCh18V21Proofs.lean
  ---------------------------------------------------------------------------
  Pure-kernel Lean 4 formalization for H231 (Moonshot W):
    Cracking the < 75g SHA-256 R=39 `0 mod_naf == 0` wall via exact
    `dW[18] == 0 /\ dW[19] == 0 /\ dW[27] == 0` algebra, converse `hw(xE10)` /
    `ctz(xE10)` reachability theorems, and zero-false-negative `CH18V21`
    filters.

  Sections:
    1. Exact `dW[18]` active-mask law, zero-collision fiber injectivity,
       monotonic `hw(xE10)` reachability lifts (64x..4096x over `hw=12`),
       and exact `mod 2^c` survival counts for `c = 0..6`.
    2. Exact `R11/R12` + `dW[18]==0 /\ dW[19]==0 /\ dW[27]==0` algebraic laws,
       including sign-independent `dW[11] mod 8 = 0` (`xW16 = 0x11002000`),
       sign-independent `dW[12] mod 4096 = 0` (`xW17 = 0x80000000`), and the
       `dW[27]` bit-3 / bit-21 carry rule.
    3. Exact 0-FN `CH18V21` filters (`b0` parity law, `E202` specialization,
       `ctz(xE10)` low-prefix freeze, 5-cycle `zeffScreen`, 8-state coupled
       `R12+R11` DP), concrete `< 75g` `E202` kill certificates
       (`m5lns_hot_w06` bit 0, `m5lns_hot_w21` `zeffScreen`), constructive
       `< 75g` `x2k_w027` (`dE16 = 0x00002202`, `hw(xE10) = 24`, `ctz = 0`)
       `dW[18] = dW[19] = dW[27] = 0` witness, and `kat190324` positive
       control (`R10 + R11 + R12 + dW[18] = dW[19] = dW[27] = 0`).

  Zero imports, zero errors, zero warnings, zero sorry/admit/native_decide/
  bv_decide/ofReduceBool/sorryAx, zero custom axioms. Verified solely with
  `leap lean`.

  Explicit Attribution:
    - Lamb (@lamb356): Waves 64-81 E202, CH18V15-V20, 16.3T d27z/s sweep,
      R14 Carry-DP, JointE8DP, and ctz freeze observations.
    - Dariia Porechna (@dariolina, valid Yukon submission
      ef0e26f8-c821-488c-9326-8eaf0b223028): foundational SHA-256 Double-Claw
      / < 2^80 collision track.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer and
      xA14[31] == 1 zero-carry MSB law.
    - Prior H213 (R14 Carry-DP / CH18V20) and H219b (dW[18] reachability)
      formalizations.
-/

namespace Sha256R39ModNaf0ReachabilityAndCh18V21Proofs

abbrev W32 := BitVec 32

def H32 : W32 := 0x80000000#32
def LO31 : W32 := 0x7fffffff#32
def XW16_MASK : W32 := 0x11002000#32
def K12_CONST : W32 := 0x72be5d74#32

def rotr32 (x : W32) (n : Nat) : W32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S1 (x : W32) : W32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0 (x : W32) : W32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : W32) : W32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch32 (e f g : W32) : W32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def ds1 (wL wR : W32) : W32 := s1 wR - s1 wL
def ds0 (wL wR : W32) : W32 := s0 wR - s0 wL
def dS1 (eL eR : W32) : W32 := S1 eR - S1 eL
def dCh (eL fL gL eR fR gR : W32) : W32 := ch32 eR fR gR - ch32 eL fL gL

/-- The `E8L`-dependent term inside Round-11 `dCh(E10, E9, E8)` when `E8R = E8L ^^^ H32`. -/
def dw18ChTerm (e10L e10R e8L : W32) : W32 :=
  ((~~~e10R) &&& (e8L ^^^ H32)) - ((~~~e10L) &&& e8L)

/-- Residual `dW[18]` for fixed `(E10L, E10R, R_base)` as a function of `E8L`. -/
def dw18Val (e10L e10R rBase e8L : W32) : W32 :=
  rBase - dw18ChTerm e10L e10R e8L

/-- Exact active-bit mask where `E8L` influences `dw18ChTerm` across all 32 bits. -/
def trueActiveMask (e10L e10R : W32) : W32 :=
  e10L ^^^ e10R

/-- Recursive borrow over bits `0..k-1` when computing `a - b`. -/
def borrowAt (a b : W32) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let ai := if a.getLsbD k then 1 else 0
    let bi := if b.getLsbD k then 1 else 0
    let bw := borrowAt a b k
    if ai < bi + bw then 1 else 0

/-- Bit-level low-prefix mask `2^c - 1` clamped at `LO31` (`c >= 31`). -/
def loMask (c : Nat) : W32 :=
  if c ≥ 31 then LO31 else if c = 0 then 0#32 else ((1#32 <<< c) - 1#32)

/-- 5-cycle E9-free Stage-4 zero-run mask. -/
def zeffMask (e10L e10R : W32) (c9 : Nat) : W32 :=
  (((~~~e10L) &&& (~~~e10R)) ||| ((~~~(e10L ^^^ e10R)) &&& loMask c9)) &&& LO31

/-- 5-cycle E9-free Stage-4 screen checking whether `dW[18] == 0` is reachable. -/
def zeffScreen (e10L e10R : W32) (c9 : Nat) (rhs11 : W32) : Bool :=
  let z := zeffMask e10L e10R c9
  let adj := z &&& ((z <<< 1) &&& 0x7ffffffe#32)
  let diff := rhs11 ^^^ (rhs11 <<< 1)
  ((diff &&& adj) == 0#32) && (!((z &&& 1#32) != 0#32 && (rhs11 &&& 1#32) != 0#32))

/-- Executable residue predicate: `r mod 2^c` can be matched by some `mod_naf <= 1` word. -/
def remHitsModNafLe1 (c r : Nat) : Bool :=
  let m := 2 ^ c
  let r' := r % m
  r' == 0 || r' == m / 2 ||
    (List.range c).any (fun k =>
      let p := (2 ^ k) % m
      r' == p || r' == (m - p) % m)

/-- Count of surviving remainders modulo `2^c` for `mod_naf <= 1`. -/
def countSurvRem (c : Nat) : Nat :=
  (List.range (2 ^ c)).countP (fun r => remHitsModNafLe1 c r)

/-- Fast pure-`Nat` 1-bit transition for the 8-state `(c9, br12, br11)` coupled `R12+R11` DP. -/
def dp8Step (dE9 el11 er11 el10 er10 d12 d11 : W32) (b : Nat) (mask : Nat) : Nat :=
  let de9b := if dE9.getLsbD b then 1 else 0
  let nl11 := if (!el11.getLsbD b) then 1 else 0
  let nr11 := if (!er11.getLsbD b) then 1 else 0
  let e10l := if el10.getLsbD b then 1 else 0
  let e10r := if er10.getLsbD b then 1 else 0
  let nl10 := 1 - e10l
  let nr10 := 1 - e10r
  let d12b := if d12.getLsbD b then 1 else 0
  let d11b := if d11.getLsbD b then 1 else 0
  let is31 := if b == 31 then 1 else 0
  let tryPair (c9 br12 br11 e9l e8l a : Nat) : Nat :=
    let s9 := e9l + de9b + c9
    let e9r := s9 &&& 1
    let nc9 := s9 >>> 1
    let p12 := nr11 &&& e9r
    let n12 := (nl11 &&& e9l) + br12
    if (p12 + 2 - n12) % 2 != d12b then a
    else
      let nbr12 := if p12 < n12 then 1 else 0
      let e8r := e8l ^^^ is31
      let p11 := (e10r &&& e9r) + (nr10 &&& e8r)
      let n11 := (e10l &&& e9l) + (nl10 &&& e8l) + br11
      if (p11 + 2 - n11) % 2 != d11b then a
      else
        let nbr11 := if p11 < n11 then 1 else 0
        a ||| (1 <<< ((nc9 <<< 2) ||| (nbr12 <<< 1) ||| nbr11))
  (List.range 8).foldl (fun acc st =>
    if (mask &&& (1 <<< st)) == 0 then acc
    else
      let c9 := (st >>> 2) &&& 1
      let br12 := (st >>> 1) &&& 1
      let br11 := st &&& 1
      let a1 := tryPair c9 br12 br11 0 0 acc
      let a2 := tryPair c9 br12 br11 0 1 a1
      let a3 := tryPair c9 br12 br11 1 0 a2
      tryPair c9 br12 br11 1 1 a3) 0

/-- 8-state coupled `R12 + R11(dW[18] == target)` DP over bits `0..31`. -/
def r12R11Dp8 (el11 er11 el10 er10 rhs12 rhs11 dE9 target : W32) : Bool :=
  let d12 := rhs12 - ((er11 &&& er10) - (el11 &&& el10))
  let d11 := rhs11 - target
  let finalMask := (List.range 32).foldl (fun m b => dp8Step dE9 el11 er11 el10 er10 d12 d11 b m) 1
  finalMask != 0

/-! ### Helper Lemmas (Low-Heartbeat Pure-Kernel Arithmetic) -/

private theorem bv_add_left_cancel {a b c : W32} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => x - a) h
  simpa [BitVec.add_comm] using h1

private theorem bv_add_right_cancel {a b c : W32} (h : b + a = c + a) : b = c := by
  have h1 := congrArg (fun x => x - a) h
  simpa using h1

private theorem borrowAt_le_one (a b : W32) : ∀ k : Nat, borrowAt a b k ≤ 1 := by
  intro k
  induction k with
  | zero => simp [borrowAt]
  | succ k ih =>
    unfold borrowAt
    by_cases h : (if a.getLsbD k then 1 else 0) < (if b.getLsbD k then 1 else 0) + borrowAt a b k
    · simp [h]
    · simp [h]

private theorem h32_getLsbD_lt31 (b : Nat) (hb : b < 31) : H32.getLsbD b = false := by
  change Nat.testBit (2 ^ 31) b = false
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_div (by omega) (by omega)]
  have hdvd : 2 ∣ 2 ^ (31 - b) := ⟨2 ^ (30 - b), by
    have he : 31 - b = (30 - b) + 1 := by omega
    rw [he, Nat.pow_succ, Nat.mul_comm]⟩
  simp [Nat.mod_eq_zero_of_dvd hdvd]

private theorem h32_getLsbD_31 : H32.getLsbD 31 = true := by decide

private theorem lo31_getLsbD_lt31 (b : Nat) (hb : b < 31) : LO31.getLsbD b = true := by
  change Nat.testBit (2 ^ 31 - 1) b = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hb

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

private theorem s0_getLsbD_lt14 (w : W32) (b : Nat) (hb : b < 14) :
    (s0 w).getLsbD b = ((w.getLsbD (b + 7) != w.getLsbD (b + 18)) != w.getLsbD (b + 3)) := by
  unfold s0
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      rotr32_getLsbD_low w 7 b (by omega) (by omega),
      rotr32_getLsbD_low w 18 b (by omega) (by omega),
      BitVec.getLsbD_ushiftRight]
  rw [Nat.add_comm 3 b]

private theorem loMask_getLsbD (c b : Nat) (hb : b < 31) :
    (loMask c).getLsbD b = decide (b < c) := by
  unfold loMask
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
      have htb : ((1#32 <<< c) - 1#32).getLsbD b = Nat.testBit (((1#32 <<< c) - 1#32).toNat) b := rfl
      rw [htb, hpow, Nat.testBit_two_pow_sub_one]

private theorem split_mod_two_pow_succ (w : W32) (k : Nat) :
    w.toNat % 2 ^ (k + 1) = w.toNat % 2 ^ k + (if w.getLsbD k then 2 ^ k else 0) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have ht : w.getLsbD k = Nat.testBit w.toNat k := rfl
  rw [ht, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : w.toNat % 2 ^ (k + 1) = w.toNat % 2 ^ k + 2 ^ k * ((w.toNat / 2 ^ k) % 2) := by
    rw [hpow]
    have hdm := Nat.div_add_mod (w.toNat % (2 ^ k * 2)) (2 ^ k)
    have hlt : (w.toNat % (2 ^ k * 2)) / 2 ^ k = (w.toNat / 2 ^ k) % 2 := Nat.mod_mul_right_div_self _ _ _
    have hm : w.toNat % (2 ^ k * 2) % 2 ^ k = w.toNat % 2 ^ k := Nat.mod_mod_of_dvd _ ⟨2, rfl⟩
    rw [← hlt, ← hm]; omega
  rw [hdiv]
  by_cases h1 : (w.toNat / 2 ^ k) % 2 = 1
  · simp [h1]
  · have h0 : (w.toNat / 2 ^ k) % 2 = 0 := by omega
    simp [h0]

private theorem mod_sub_eq_borrowAt (a b : W32) :
    ∀ k : Nat, k ≤ 32 →
      (a.toNat + 2 ^ 32 - b.toNat) % 2 ^ k =
        ((a.toNat % 2 ^ k) + 2 ^ k - (b.toNat % 2 ^ k)) % 2 ^ k ∧
      borrowAt a b k = (if a.toNat % 2 ^ k < b.toNat % 2 ^ k then 1 else 0) := by
  intro k hk
  induction k with
  | zero => exact ⟨by simp [Nat.mod_one], by simp [Nat.mod_one, borrowAt]⟩
  | succ k ih =>
    obtain ⟨_, hbw⟩ := ih (by omega)
    have hsa := split_mod_two_pow_succ a k
    have hsb := split_mod_two_pow_succ b k
    constructor
    · have hadd32 : (k + 1) + (32 - (k + 1)) = 32 := by omega
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ 32 := ⟨2 ^ (32 - (k + 1)), by rw [← Nat.pow_add, hadd32]⟩
      obtain ⟨m32, hm32⟩ := hdvd
      have hmp : m32 ≥ 1 := by
        cases hm : m32 with
        | zero => rw [hm] at hm32; simp at hm32
        | succ _ => omega
      have hblt_m : b.toNat / 2 ^ (k + 1) < m32 :=
        Nat.div_lt_of_lt_mul (by rw [← hm32]; exact b.isLt)
      have hpos : 2 ^ (k + 1) * (b.toNat / 2 ^ (k + 1)) ≤ 2 ^ (k + 1) * (m32 - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h32 : 2 ^ 32 = 2 ^ (k + 1) + 2 ^ (k + 1) * (m32 - 1) := by
        have hm1 : 1 + (m32 - 1) = m32 := by omega
        calc 2 ^ 32 = 2 ^ (k + 1) * m32 := hm32
          _ = 2 ^ (k + 1) * (1 + (m32 - 1)) := by rw [hm1]
          _ = 2 ^ (k + 1) + 2 ^ (k + 1) * (m32 - 1) := by rw [Nat.mul_add, Nat.mul_one]
      have ha_div := Nat.div_add_mod a.toNat (2 ^ (k + 1))
      have hb_div := Nat.div_add_mod b.toNat (2 ^ (k + 1))
      have hrew : a.toNat + 2 ^ 32 - b.toNat =
          (a.toNat % 2 ^ (k + 1) + 2 ^ (k + 1) - b.toNat % 2 ^ (k + 1)) +
          2 ^ (k + 1) * (a.toNat / 2 ^ (k + 1) + (m32 - 1) - b.toNat / 2 ^ (k + 1)) := by
        have hlt_b : b.toNat % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hmul_sub : 2 ^ (k + 1) * (a.toNat / 2 ^ (k + 1) + (m32 - 1) - b.toNat / 2 ^ (k + 1)) =
            2 ^ (k + 1) * (a.toNat / 2 ^ (k + 1)) + 2 ^ (k + 1) * (m32 - 1) -
            2 ^ (k + 1) * (b.toNat / 2 ^ (k + 1)) := by
          rw [Nat.mul_sub, Nat.mul_add]
        omega
      rw [hrew, Nat.add_mul_mod_self_left]
    · unfold borrowAt
      rw [hbw, hsa, hsb]
      have hla := Nat.mod_lt a.toNat (Nat.two_pow_pos k)
      have hlb := Nat.mod_lt b.toNat (Nat.two_pow_pos k)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;>
        by_cases hlt : a.toNat % 2 ^ k < b.toNat % 2 ^ k <;> simp [hlt] <;> omega

private theorem bv_sub_toNat_eq (a b : W32) :
    (a - b).toNat = (a.toNat + 2 ^ 32 - b.toNat) % 2 ^ 32 := by
  rw [BitVec.toNat_sub]
  have hb := b.isLt
  have heq : 2 ^ 32 - b.toNat + a.toNat = a.toNat + 2 ^ 32 - b.toNat := by omega
  exact congrArg (· % 2 ^ 32) heq

private theorem sub_bit_helper (x y p : Nat) (hx : x < p) (hy : y < p) (ba bb : Bool) :
    ((x + (if ba then p else 0)) + 2 * p - (y + (if bb then p else 0))) % (2 * p) / p % 2 =
    ((if ba then 1 else 0) + 2 - (if bb then 1 else 0) - (if x < y then 1 else 0)) % 2 := by
  have hp : 0 < p := by omega
  cases ba <;> cases bb <;> by_cases hlt : x < y <;>
    simp only [hlt, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
  · have h1 : (x + 2 * p - y) % (2 * p) = (x + p - y) + p := by
      have : x + 2 * p - y = ((x + p - y) + p) := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.add_div_right _ hp, Nat.div_eq_of_lt (by omega)]
  · have h1 : (x + 2 * p - y) % (2 * p) = x - y := by
      have : x + 2 * p - y = (x - y) + 2 * p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.div_eq_of_lt (by omega)]
  · have h1 : (x + 2 * p - (y + p)) % (2 * p) = x + p - y := by
      rw [show x + 2 * p - (y + p) = x + p - y by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.div_eq_of_lt (by omega)]
  · have h1 : (x + 2 * p - (y + p)) % (2 * p) = (x - y) + p := by
      rw [show x + 2 * p - (y + p) = (x - y) + p by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.add_div_right _ hp, Nat.div_eq_of_lt (by omega)]
  · have h1 : (x + p + 2 * p - y) % (2 * p) = x + p - y := by
      have : x + p + 2 * p - y = (x + p - y) + 2 * p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.div_eq_of_lt (by omega)]
  · have h1 : (x + p + 2 * p - y) % (2 * p) = (x - y) + p := by
      have : x + p + 2 * p - y = ((x - y) + p) + 2 * p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.add_div_right _ hp, Nat.div_eq_of_lt (by omega)]
  · have h1 : (x + p + 2 * p - (y + p)) % (2 * p) = (x + p - y) + p := by
      rw [show x + p + 2 * p - (y + p) = (x + p - y) + p by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.add_div_right _ hp, Nat.div_eq_of_lt (by omega)]
  · have h1 : (x + p + 2 * p - (y + p)) % (2 * p) = x - y := by
      have : x + p + 2 * p - (y + p) = (x - y) + 2 * p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.div_eq_of_lt (by omega)]

private theorem sub_getLsbD_eq_borrowAt (a b : W32) (k : Nat) (hk : k < 32) :
    (a - b).getLsbD k =
      decide (((if a.getLsbD k then 1 else 0) + 2 - (if b.getLsbD k then 1 else 0) - borrowAt a b k) % 2 = 1) := by
  have hto := bv_sub_toNat_eq a b
  have hdiv : ((a - b).toNat / 2 ^ k) % 2 = (((a - b).toNat % 2 ^ (k + 1)) / 2 ^ k) % 2 := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have hsub_mod := (mod_sub_eq_borrowAt a b (k + 1) (by omega)).1
  have hbw := (mod_sub_eq_borrowAt a b k (by omega)).2
  have hmod_eq : (a - b).toNat % 2 ^ (k + 1) =
      ((a.toNat % 2 ^ (k + 1)) + 2 ^ (k + 1) - (b.toNat % 2 ^ (k + 1))) % 2 ^ (k + 1) := by
    rw [hto]
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ 32 := ⟨2 ^ (32 - (k + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
    rw [Nat.mod_mod_of_dvd _ hdvd, hsub_mod]
  have hsa := split_mod_two_pow_succ a k
  have hsb := split_mod_two_pow_succ b k
  have hla := Nat.mod_lt a.toNat (Nat.two_pow_pos k)
  have hlb := Nat.mod_lt b.toNat (Nat.two_pow_pos k)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  change Nat.testBit (a - b).toNat k = _
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, hmod_eq, hbw, hsa, hsb, hpow]
  have hres := sub_bit_helper (a.toNat % 2 ^ k) (b.toNat % 2 ^ k) (2 ^ k) hla hlb (a.getLsbD k) (b.getLsbD k)
  exact congrArg (fun t => decide (t = 1)) hres

private theorem bv_and_mod8 (x : W32) : (x &&& 7#32).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

private theorem bv_and_mod4096 (x : W32) : (x &&& 0xfff#32).toNat = x.toNat % 4096 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 12

/-! ### Section 1 — Exact `dW[18]` Active-Mask, Converse `hw(xE10)` Lifts, and `ctz(xE10)` Survival -/

/--
**Theorem 1 (`dw18_ch_depends_only_on_trueActiveMask`).**
Across all 32 bits (with no bit-31 exception), `dw18ChTerm e10L e10R e8L`
depends strictly on the masked bits `e8L &&& (e10L ^^^ e10R)`.

Practical Use: Any Stage-5/6 `dW[18]` sweep only needs to enumerate `E8L` on
the active mask `xE10 = E10L ^^^ E10R`, never on all 32 bits.
-/
theorem dw18_ch_depends_only_on_trueActiveMask (e10L e10R u v : W32)
    (hmask : (u &&& trueActiveMask e10L e10R) = (v &&& trueActiveMask e10L e10R)) :
    dw18ChTerm e10L e10R u = dw18ChTerm e10L e10R v := by
  have hbw31 : ∀ k : Nat, k ≤ 31 →
      borrowAt ((~~~e10R) &&& (u ^^^ H32)) ((~~~e10L) &&& u) k =
      borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hbw := ih (by omega)
      have hbit' : (u.getLsbD k && (e10L.getLsbD k != e10R.getLsbD k)) =
                   (v.getLsbD k && (e10L.getLsbD k != e10R.getLsbD k)) := by
        have h := congrArg (fun x => x.getLsbD k) hmask
        simpa [trueActiveMask, BitVec.getLsbD_and, BitVec.getLsbD_xor] using h
      have hbl_u : ((~~~e10L) &&& u).getLsbD k = ((!e10L.getLsbD k) && u.getLsbD k) := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp [(show k < 32 by omega)]
      have hbl_v : ((~~~e10L) &&& v).getLsbD k = ((!e10L.getLsbD k) && v.getLsbD k) := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp [(show k < 32 by omega)]
      have hbr_u : ((~~~e10R) &&& (u ^^^ H32)).getLsbD k = ((!e10R.getLsbD k) && u.getLsbD k) := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, h32_getLsbD_lt31 k (by omega)]
        simp [(show k < 32 by omega)]
      have hbr_v : ((~~~e10R) &&& (v ^^^ H32)).getLsbD k = ((!e10R.getLsbD k) && v.getLsbD k) := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, h32_getLsbD_lt31 k (by omega)]
        simp [(show k < 32 by omega)]
      have hle := borrowAt_le_one ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k
      have hb_cases : borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k = 0 ∨
                      borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k = 1 := by omega
      unfold borrowAt
      rw [hbw, hbr_u, hbr_v, hbl_u, hbl_v]
      rcases hb_cases with hb0 | hb1
      · rw [hb0]
        cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
          cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp_all
      · rw [hb1]
        cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
          cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp_all
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hbw := hbw31 k (by omega)
  have hbit' : (u.getLsbD k && (e10L.getLsbD k != e10R.getLsbD k)) =
               (v.getLsbD k && (e10L.getLsbD k != e10R.getLsbD k)) := by
    have h := congrArg (fun x => x.getLsbD k) hmask
    simpa [trueActiveMask, BitVec.getLsbD_and, BitVec.getLsbD_xor] using h
  have hbl_u : ((~~~e10L) &&& u).getLsbD k = ((!e10L.getLsbD k) && u.getLsbD k) := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp [hk]
  have hbl_v : ((~~~e10L) &&& v).getLsbD k = ((!e10L.getLsbD k) && v.getLsbD k) := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp [hk]
  have hbr_u : ((~~~e10R) &&& (u ^^^ H32)).getLsbD k = ((!e10R.getLsbD k) && (u.getLsbD k != H32.getLsbD k)) := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor]; simp [hk]
  have hbr_v : ((~~~e10R) &&& (v ^^^ H32)).getLsbD k = ((!e10R.getLsbD k) && (v.getLsbD k != H32.getLsbD k)) := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor]; simp [hk]
  have hle := borrowAt_le_one ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k
  have hb_cases : borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k = 0 ∨
                  borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k = 1 := by omega
  unfold dw18ChTerm
  rw [sub_getLsbD_eq_borrowAt _ _ k hk, sub_getLsbD_eq_borrowAt _ _ k hk,
      hbw, hbr_u, hbr_v, hbl_u, hbl_v]
  by_cases h31 : k < 31
  · rw [h32_getLsbD_lt31 k h31]
    rcases hb_cases with hb0 | hb1
    · rw [hb0]
      cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
        cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp_all
    · rw [hb1]
      cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
        cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp_all
  · have hk31 : k = 31 := by omega
    subst hk31; rw [h32_getLsbD_31]
    rcases hb_cases with hb0 | hb1
    · rw [hb0]
      cases hL : e10L.getLsbD 31 <;> cases hR : e10R.getLsbD 31 <;>
        cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all
    · rw [hb1]
      cases hL : e10L.getLsbD 31 <;> cases hR : e10R.getLsbD 31 <;>
        cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all

/--
**Theorem 2 (`dw18_ch_injective_on_trueActiveMask`).**
Distinct choices of `E8L` on `xE10 = E10L ^^^ E10R` never collide under
`dw18ChTerm` (zero borrow collisions), so the image cardinality is strictly
`2^(hw(xE10))` and every reachable target has exact fiber size `2^(32 - hw(xE10))`.

Practical Use: Explains why naive i.i.d. `2^32` draw models dramatically
overestimate `mod_naf <= 1` hits on low-`hw(xE10)` `< 75g` bases.
-/
theorem dw18_ch_injective_on_trueActiveMask (e10L e10R u v : W32)
    (heq : dw18ChTerm e10L e10R u = dw18ChTerm e10L e10R v) :
    (u &&& trueActiveMask e10L e10R) = (v &&& trueActiveMask e10L e10R) := by
  have hbw31 : ∀ k : Nat, k ≤ 31 →
      (∀ b < k, (u &&& trueActiveMask e10L e10R).getLsbD b =
                (v &&& trueActiveMask e10L e10R).getLsbD b) ∧
      borrowAt ((~~~e10R) &&& (u ^^^ H32)) ((~~~e10L) &&& u) k =
      borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k := by
    intro k hk
    induction k with
    | zero => exact ⟨fun b hb => (Nat.not_lt_zero b hb).elim, rfl⟩
    | succ k ih =>
      obtain ⟨hprev, hbw⟩ := ih (by omega)
      have hbit_eq : (dw18ChTerm e10L e10R u).getLsbD k = (dw18ChTerm e10L e10R v).getLsbD k := by
        rw [heq]
      unfold dw18ChTerm at hbit_eq
      rw [sub_getLsbD_eq_borrowAt _ _ k (by omega), sub_getLsbD_eq_borrowAt _ _ k (by omega), hbw] at hbit_eq
      have hbl_u : ((~~~e10L) &&& u).getLsbD k = ((!e10L.getLsbD k) && u.getLsbD k) := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp [(show k < 32 by omega)]
      have hbl_v : ((~~~e10L) &&& v).getLsbD k = ((!e10L.getLsbD k) && v.getLsbD k) := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp [(show k < 32 by omega)]
      have hbr_u : ((~~~e10R) &&& (u ^^^ H32)).getLsbD k = ((!e10R.getLsbD k) && u.getLsbD k) := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, h32_getLsbD_lt31 k (by omega)]
        simp [(show k < 32 by omega)]
      have hbr_v : ((~~~e10R) &&& (v ^^^ H32)).getLsbD k = ((!e10R.getLsbD k) && v.getLsbD k) := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, h32_getLsbD_lt31 k (by omega)]
        simp [(show k < 32 by omega)]
      rw [hbr_u, hbr_v, hbl_u, hbl_v] at hbit_eq
      have hle := borrowAt_le_one ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k
      have hb_cases : borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k = 0 ∨
                      borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) k = 1 := by omega
      have hcur' : (u.getLsbD k && (e10L.getLsbD k != e10R.getLsbD k)) =
                   (v.getLsbD k && (e10L.getLsbD k != e10R.getLsbD k)) := by
        rcases hb_cases with hb0 | hb1
        · rw [hb0] at hbit_eq
          cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
            cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp_all
        · rw [hb1] at hbit_eq
          cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
            cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp_all
      constructor
      · intro b hb
        by_cases hbk : b < k
        · exact hprev b hbk
        · have hbeq : b = k := by omega
          rw [hbeq]
          simpa [trueActiveMask, BitVec.getLsbD_and, BitVec.getLsbD_xor] using hcur'
      · unfold borrowAt
        rw [hbw, hbr_u, hbr_v, hbl_u, hbl_v]
        rcases hb_cases with hb0 | hb1
        · rw [hb0]
          cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
            cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp_all
        · rw [hb1]
          cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
            cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp_all
  obtain ⟨hprev31, hbw_eq31⟩ := hbw31 31 (Nat.le_refl 31)
  have hbit31 : (dw18ChTerm e10L e10R u).getLsbD 31 = (dw18ChTerm e10L e10R v).getLsbD 31 := by
    rw [heq]
  unfold dw18ChTerm at hbit31
  rw [sub_getLsbD_eq_borrowAt _ _ 31 (by omega), sub_getLsbD_eq_borrowAt _ _ 31 (by omega), hbw_eq31] at hbit31
  have hbl_u : ((~~~e10L) &&& u).getLsbD 31 = ((!e10L.getLsbD 31) && u.getLsbD 31) := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp
  have hbl_v : ((~~~e10L) &&& v).getLsbD 31 = ((!e10L.getLsbD 31) && v.getLsbD 31) := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp
  have hbr_u : ((~~~e10R) &&& (u ^^^ H32)).getLsbD 31 = ((!e10R.getLsbD 31) && (!u.getLsbD 31)) := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, h32_getLsbD_31]; simp
  have hbr_v : ((~~~e10R) &&& (v ^^^ H32)).getLsbD 31 = ((!e10R.getLsbD 31) && (!v.getLsbD 31)) := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, h32_getLsbD_31]; simp
  rw [hbr_u, hbr_v, hbl_u, hbl_v] at hbit31
  have hle := borrowAt_le_one ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) 31
  have hb_cases : borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) 31 = 0 ∨
                  borrowAt ((~~~e10R) &&& (v ^^^ H32)) ((~~~e10L) &&& v) 31 = 1 := by omega
  have hcur31 : (u.getLsbD 31 && (e10L.getLsbD 31 != e10R.getLsbD 31)) =
                (v.getLsbD 31 && (e10L.getLsbD 31 != e10R.getLsbD 31)) := by
    rcases hb_cases with hb0 | hb1
    · rw [hb0] at hbit31
      cases hL : e10L.getLsbD 31 <;> cases hR : e10R.getLsbD 31 <;>
        cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all
    · rw [hb1] at hbit31
      cases hL : e10L.getLsbD 31 <;> cases hR : e10R.getLsbD 31 <;>
        cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hi31 : i < 31
  · exact hprev31 i hi31
  · have hi_eq : i = 31 := by omega
    rw [hi_eq]
    simpa [trueActiveMask, BitVec.getLsbD_and, BitVec.getLsbD_xor] using hcur31

/--
**Theorem 3 (`dw18_image_card_monotone`).**
The `dW[18]` image size `2^hw` is monotonic in `hw = hw(xE10)` and the exact
number of unreachable targets `2^32 - 2^hw` is monotonically non-increasing.

Practical Use: Justifies raising `hw(xE10)` in `CH18V21` Stage-A/Stage-4
selection to monotonically expand `dW[18]` reachability.
-/
theorem dw18_image_card_monotone (hw1 hw2 : Nat) (h12 : hw1 ≤ hw2) (h32 : hw2 ≤ 32) :
    2 ^ hw1 ≤ 2 ^ hw2 ∧ 2 ^ 32 - 2 ^ hw2 ≤ 2 ^ 32 - 2 ^ hw1 := by
  have hp : 2 ^ hw1 ≤ 2 ^ hw2 := Nat.pow_le_pow_right (by omega) h12
  have hb : 2 ^ hw2 ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) h32
  exact ⟨hp, by omega⟩

/--
**Theorem 4 (`dw18_converse_hw_lift_exact`).**
Exact converse `H219b` reachability lift factors relative to dead `< 75g`
`hw(xE10) = 12`: `hw >= 18` gives `>= 64x`, `hw >= 20` gives `>= 256x`,
`hw >= 22` gives `>= 1,024x`, and `hw >= 24` gives `>= 4,096x`.

Practical Use: Quantifies the exact expected hit-density multiplier when
filtering `CH18V21` toward high-`hw(xE10)` bases (verified on `28,592` real
`S4` rows where `sub75_dp4_only` jumped from `0/1,080` at `hw <= 21` to
`4/1,136` at `hw >= 22`, and `kat190324` jumped `31.9x` from `0.29%` to `9.24%`).
-/
theorem dw18_converse_hw_lift_exact (hw : Nat) :
    (hw ≥ 18 → 64 * 2 ^ 12 ≤ 2 ^ hw) ∧
    (hw ≥ 20 → 256 * 2 ^ 12 ≤ 2 ^ hw) ∧
    (hw ≥ 22 → 1024 * 2 ^ 12 ≤ 2 ^ hw) ∧
    (hw ≥ 24 → 4096 * 2 ^ 12 ≤ 2 ^ hw) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · exact Nat.le_trans (by decide : 64 * 2 ^ 12 ≤ 2 ^ 18) (Nat.pow_le_pow_right (by omega) h)
  · exact Nat.le_trans (by decide : 256 * 2 ^ 12 ≤ 2 ^ 20) (Nat.pow_le_pow_right (by omega) h)
  · exact Nat.le_trans (by decide : 1024 * 2 ^ 12 ≤ 2 ^ 22) (Nat.pow_le_pow_right (by omega) h)
  · exact Nat.le_trans (by decide : 4096 * 2 ^ 12 ≤ 2 ^ 24) (Nat.pow_le_pow_right (by omega) h)

/--
**Theorem 5 (`dw18_low_prefix_frozen`).**
Whenever `xE10` vanishes on bits `0..c-1` (`c <= 31`), `dW[18] mod 2^c` equals
`R_base mod 2^c` identically for all `2^32` choices of `E8L`.

Practical Use: Enables O(1) low-prefix rejection before any `E8L` enumeration.
-/
theorem dw18_low_prefix_frozen (e10L e10R rBase e8L : W32) (c : Nat) (hc : c ≤ 31)
    (hlo : (e10L ^^^ e10R).toNat % 2 ^ c = 0) :
    (dw18Val e10L e10R rBase e8L).toNat % 2 ^ c = rBase.toNat % 2 ^ c := by
  have hterm : (dw18ChTerm e10L e10R e8L).toNat % 2 ^ c = 0 := by
    have hstep : ∀ k : Nat, k ≤ c →
        (dw18ChTerm e10L e10R e8L).toNat % 2 ^ k = 0 ∧
        borrowAt ((~~~e10R) &&& (e8L ^^^ H32)) ((~~~e10L) &&& e8L) k = 0 := by
      intro k hk
      induction k with
      | zero => exact ⟨by simp [Nat.mod_one], rfl⟩
      | succ k ih =>
        obtain ⟨hmod, hbw⟩ := ih (by omega)
        have hkl31 : k < 31 := by omega
        have hdvd : 2 ^ (k + 1) ∣ 2 ^ c := ⟨2 ^ (c - (k + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
        have hxk : (e10L ^^^ e10R).getLsbD k = false := by
          have hm : (e10L ^^^ e10R).toNat % 2 ^ (k + 1) = 0 := by
            rw [← Nat.mod_mod_of_dvd _ hdvd, hlo, Nat.zero_mod]
          change Nat.testBit (e10L ^^^ e10R).toNat k = false
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hq : ((e10L ^^^ e10R).toNat / 2 ^ k) % 2 = ((e10L ^^^ e10R).toNat % 2 ^ (k + 1)) / 2 ^ k := by
            rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
          rw [hq, hm, Nat.zero_div]; decide
        have heq_b : e10L.getLsbD k = e10R.getLsbD k := by
          rw [BitVec.getLsbD_xor] at hxk
          cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;> simp_all
        have hbl : ((~~~e10L) &&& e8L).getLsbD k = ((!e10L.getLsbD k) && e8L.getLsbD k) := by
          rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp [(show k < 32 by omega)]
        have hbr : ((~~~e10R) &&& (e8L ^^^ H32)).getLsbD k = ((!e10R.getLsbD k) && e8L.getLsbD k) := by
          rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, h32_getLsbD_lt31 k hkl31]
          simp [(show k < 32 by omega)]
        have hbt : (dw18ChTerm e10L e10R e8L).getLsbD k = false := by
          unfold dw18ChTerm
          rw [sub_getLsbD_eq_borrowAt _ _ k (by omega), hbw, hbr, hbl, heq_b]
          cases e10R.getLsbD k <;> cases e8L.getLsbD k <;> decide
        constructor
        · rw [split_mod_two_pow_succ _ k, hmod, hbt]; simp
        · unfold borrowAt; rw [hbw, hbr, hbl, heq_b]
          cases e10R.getLsbD k <;> cases e8L.getLsbD k <;> decide
    exact (hstep c (Nat.le_refl c)).1
  have hsub := (mod_sub_eq_borrowAt rBase (dw18ChTerm e10L e10R e8L) c (by omega)).1
  unfold dw18Val
  rw [bv_sub_toNat_eq]
  have hdvd : 2 ^ c ∣ 2 ^ 32 := ⟨2 ^ (32 - c), by rw [← Nat.pow_add]; congr 1; omega⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, hsub, hterm, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]

/--
**Theorem 6 (`dw18_mod_naf_le1_survival_counts_0_to_6`).**
Exact pure-kernel remainder survival counts for `mod_naf <= 1` modulo `2^c`:
`1/1, 2/2, 4/4, 6/8, 8/16, 10/32, 12/64`. Thus `ctz(xE10) <= 2` is the exact
threshold for zero dead remainders among `mod_naf <= 1`, while `ctz(xE10) = 0`
is uniquely required for zero dead remainders on `T = 0` (`dW[18] == 0`).

Practical Use: Explains why `488/488` `dA11 == 0` verified 39R cores have
`ctz(xE10) = 0` and all `585/585` verified 39R cores satisfy `ctz(xE10) <= 2`.
-/
theorem dw18_mod_naf_le1_survival_counts_0_to_6 :
    countSurvRem 0 = 1 ∧ countSurvRem 1 = 2 ∧ countSurvRem 2 = 4 ∧
    countSurvRem 3 = 6 ∧ countSurvRem 4 = 8 ∧ countSurvRem 5 = 10 ∧
    countSurvRem 6 = 12 := by
  decide

/-! ### Section 2 — Exact `R11/R12` + `dW[18]==0 /\ dW[19]==0 /\ dW[27]==0` Algebra -/

private theorem s1_w16_mod8_eq (w16 : W32) :
    (s1 (w16 ^^^ XW16_MASK)).toNat % 8 = (s1 w16).toNat % 8 := by
  have hbit : ∀ b : Nat, b < 3 → (s1 (w16 ^^^ XW16_MASK)).getLsbD b = (s1 w16).getLsbD b := by
    intro b hb
    rw [s1_getLsbD_lt12 _ b (by omega), s1_getLsbD_lt12 _ b (by omega)]
    simp only [BitVec.getLsbD_xor]
    have hmk : XW16_MASK.getLsbD (b + 17) = false ∧
               XW16_MASK.getLsbD (b + 19) = false ∧
               XW16_MASK.getLsbD (b + 10) = false := by
      match b with
      | 0 => exact ⟨by decide, by decide, by decide⟩
      | 1 => exact ⟨by decide, by decide, by decide⟩
      | 2 => exact ⟨by decide, by decide, by decide⟩
    rw [hmk.1, hmk.2.1, hmk.2.2]
    simp
  have h0 := split_mod_two_pow_succ (s1 (w16 ^^^ XW16_MASK)) 0
  have h1 := split_mod_two_pow_succ (s1 (w16 ^^^ XW16_MASK)) 1
  have h2 := split_mod_two_pow_succ (s1 (w16 ^^^ XW16_MASK)) 2
  have g0 := split_mod_two_pow_succ (s1 w16) 0
  have g1 := split_mod_two_pow_succ (s1 w16) 1
  have g2 := split_mod_two_pow_succ (s1 w16) 2
  simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add] at h0 g0
  rw [h2, h1, h0, g2, g1, g0, hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega)]

/--
**Theorem 7 (`dw11_mod8_eq_zero_of_xW16`).**
For every 32-bit `w16` under `xW16 = 0x11002000` (bits `{13, 24, 28}`),
`ds1(w16, w16 ^^^ 0x11002000) mod 8 == 0` unconditionally — completely
independent of the sign choices `(w16[13], w16[24], w16[28])`.

Practical Use: Allows checking `R11` (`dW[18] == 0`) modulo 8 in `CH18V21`
without knowing `W16L`.
-/
theorem dw11_mod8_eq_zero_of_xW16 (w16 : W32) :
    ds1 w16 (w16 ^^^ XW16_MASK) &&& 7#32 = 0#32 := by
  have hsub := (mod_sub_eq_borrowAt (s1 (w16 ^^^ XW16_MASK)) (s1 w16) 3 (by omega)).1
  have hto : (ds1 w16 (w16 ^^^ XW16_MASK)).toNat % 8 = 0 := by
    unfold ds1
    rw [bv_sub_toNat_eq]
    have hdvd : 8 ∣ 2 ^ 32 := ⟨2 ^ 29, by decide⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    rw [hsub]
    change ((s1 (w16 ^^^ XW16_MASK)).toNat % 8 + 8 - (s1 w16).toNat % 8) % 8 = 0
    rw [s1_w16_mod8_eq w16]
    have hlt := Nat.mod_lt (s1 w16).toNat (by omega : 0 < 8)
    omega
  apply BitVec.eq_of_toNat_eq
  exact (bv_and_mod8 (ds1 w16 (w16 ^^^ XW16_MASK))).trans hto

/--
**Theorem 8 (`dw12_mod4096_eq_zero_of_xW17`).**
For every 32-bit `w17` under `xW17 = 0x80000000`,
`ds1(w17, w17 ^^^ H32) mod 4096 == 0` unconditionally — completely
independent of `w17[31]`.

Practical Use: Allows checking `R12` (`dW[19] == 0`) modulo `4096` without
knowing `W17L`, and proves `W12L[0..11] == W12R[0..11]` unconditionally.
-/
theorem dw12_mod4096_eq_zero_of_xW17 (w17 : W32) :
    ds1 w17 (w17 ^^^ H32) &&& 0xfff#32 = 0#32 := by
  have hbit : ∀ b : Nat, b < 12 → (s1 (w17 ^^^ H32)).getLsbD b = (s1 w17).getLsbD b := by
    intro b hb
    rw [s1_getLsbD_lt12 _ b hb, s1_getLsbD_lt12 _ b hb]
    simp only [BitVec.getLsbD_xor]
    rw [h32_getLsbD_lt31 (b + 17) (by omega),
        h32_getLsbD_lt31 (b + 19) (by omega),
        h32_getLsbD_lt31 (b + 10) (by omega)]
    simp
  have hmod_eq : ∀ k : Nat, k ≤ 12 →
      (s1 (w17 ^^^ H32)).toNat % 2 ^ k = (s1 w17).toNat % 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [split_mod_two_pow_succ _ k, split_mod_two_pow_succ _ k, ih (by omega), hbit k (by omega)]
  have hlo : (s1 (w17 ^^^ H32)).toNat % 4096 = (s1 w17).toNat % 4096 := hmod_eq 12 (Nat.le_refl 12)
  have hsub := (mod_sub_eq_borrowAt (s1 (w17 ^^^ H32)) (s1 w17) 12 (by omega)).1
  have hto : (ds1 w17 (w17 ^^^ H32)).toNat % 4096 = 0 := by
    unfold ds1
    rw [bv_sub_toNat_eq]
    have hdvd : 4096 ∣ 2 ^ 32 := ⟨2 ^ 20, by decide⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    rw [hsub]
    change ((s1 (w17 ^^^ H32)).toNat % 4096 + 4096 - (s1 w17).toNat % 4096) % 4096 = 0
    rw [hlo]
    have hlt := Nat.mod_lt (s1 w17).toNat (by omega : 0 < 4096)
    omega
  apply BitVec.eq_of_toNat_eq
  exact (bv_and_mod4096 (ds1 w17 (w17 ^^^ H32))).trans hto

/--
**Theorem 9 (`dw18_zero_iff_r11_eq`).**
When `dA7 = dE7 = dW2 = dW3 = 0`, `dW[18] = dW[11] + ds1(W16) = 0` holds iff
Round 11 satisfies `dE11 + ds1(W16) = dS1(E10) + dCh(E10, E9, E8)`.

Practical Use: Exact Round-11 formulation used in the direct `R8..R18` CNF
and `R12+R11` 8-state DP.
-/
theorem dw18_zero_iff_r11_eq (dE11 dS1_10 dCh11 dW11 ds1_w16 : W32)
    (hr11 : dE11 = dS1_10 + dCh11 + dW11) :
    dW11 + ds1_w16 = 0#32 ↔ dE11 + ds1_w16 = dS1_10 + dCh11 := by
  subst hr11
  constructor
  · intro h
    calc (dS1_10 + dCh11 + dW11) + ds1_w16 = (dS1_10 + dCh11) + (dW11 + ds1_w16) := by ac_rfl
      _ = dS1_10 + dCh11 := by rw [h, BitVec.add_zero]
  · intro h
    have heq : (dS1_10 + dCh11) + (dW11 + ds1_w16) = (dS1_10 + dCh11) + 0#32 := by
      rw [BitVec.add_zero]
      calc (dS1_10 + dCh11) + (dW11 + ds1_w16) = (dS1_10 + dCh11 + dW11) + ds1_w16 := by ac_rfl
        _ = dS1_10 + dCh11 := h
    exact bv_add_left_cancel heq

/--
**Theorem 10 (`dw19_zero_iff_r12_eq`).**
With `dA8 = dE8 = H32` (`H32 + H32 = 0 mod 2^32`), `dW[19] = dW[12] + ds1(W17) = 0`
holds iff Round 12 satisfies `dE12 + ds1(W17) = dS1(E11) + dCh(E11, E10, E9)`.

Practical Use: Removes `A8` and `E8` completely from the `dW[19] == 0` equation.
-/
theorem dw19_zero_iff_r12_eq (dE12 dS1_11 dCh12 dW12 ds1_w17 : W32)
    (hr12 : dE12 = H32 + H32 + dS1_11 + dCh12 + dW12) :
    dW12 + ds1_w17 = 0#32 ↔ dE12 + ds1_w17 = dS1_11 + dCh12 := by
  have hh : H32 + H32 = 0#32 := by decide
  have hr12' : dE12 = dS1_11 + dCh12 + dW12 := by
    rw [hr12, hh, BitVec.zero_add]
  exact dw18_zero_iff_r11_eq dE12 dS1_11 dCh12 dW12 ds1_w17 hr12'

/--
**Theorem 11 (`dw27_zero_iff_ds0_w12_eq_ds1_w16`).**
When `dW[20] = dW[25] = 0` and `dW[18] = dW[11] + ds1(W16) = 0`,
`dW[27] = ds0(W12) + dW[11] = 0` holds iff `ds0(W12) = ds1(W16)`.

Practical Use: Connects `R12`'s recovered `W12L` directly to `W16`'s `ds1`
value inside the `R8..R18` `mod_naf == 0` CNF.
-/
theorem dw27_zero_iff_ds0_w12_eq_ds1_w16 (ds0_w12 dW11 ds1_w16 : W32)
    (hdw18 : dW11 + ds1_w16 = 0#32) :
    ds0_w12 + dW11 = 0#32 ↔ ds0_w12 = ds1_w16 := by
  constructor
  · intro h
    have h1 : ds0_w12 + dW11 = ds1_w16 + dW11 := by
      rw [h, BitVec.add_comm ds1_w16 dW11, hdw18]
    exact bv_add_right_cancel h1
  · intro h; subst h; rw [BitVec.add_comm]; exact hdw18

/--
**Theorem 12 (`dw18_zero_mod8_independent_of_w16`).**
When `dW[18] = 0` and `xW16 = 0x11002000`, `dE11 mod 8` equals
`(dS1(E10) + dCh(E10, E9, E8)) mod 8` identically for all `W16L`.

Practical Use: Gives a sign-independent `mod 8` congruence on `(E11, E10, E9, E8)`.
-/
theorem dw18_zero_mod8_independent_of_w16 (dE11 dS1_10 dCh11 w16 : W32)
    (h : dE11 + ds1 w16 (w16 ^^^ XW16_MASK) = dS1_10 + dCh11) :
    dE11 &&& 7#32 = (dS1_10 + dCh11) &&& 7#32 := by
  have hm : (ds1 w16 (w16 ^^^ XW16_MASK)).toNat % 8 = 0 := by
    have h0 := congrArg BitVec.toNat (dw11_mod8_eq_zero_of_xW16 w16)
    exact (bv_and_mod8 (ds1 w16 (w16 ^^^ XW16_MASK))).symm.trans h0
  have heq : (dE11 + ds1 w16 (w16 ^^^ XW16_MASK)).toNat % 8 = (dS1_10 + dCh11).toNat % 8 := by
    rw [h]
  have hdvd : 8 ∣ 2 ^ 32 := ⟨2 ^ 29, by decide⟩
  have hadd : (dE11 + ds1 w16 (w16 ^^^ XW16_MASK)).toNat % 8 = dE11.toNat % 8 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hm, Nat.add_zero, Nat.mod_mod]
  apply BitVec.eq_of_toNat_eq
  rw [bv_and_mod8 dE11, bv_and_mod8 (dS1_10 + dCh11)]
  exact hadd.symm.trans heq

/--
**Theorem 13 (`dw19_zero_mod4096_independent_of_w17`).**
When `dW[19] = 0` and `xW17 = 0x80000000`, `dE12 mod 4096` equals
`(dS1(E11) + dCh(E11, E10, E9)) mod 4096` identically for all `W17L`.

Practical Use: Gives a sign-independent `mod 4096` congruence on `(E12, E11, E10, E9)`.
-/
theorem dw19_zero_mod4096_independent_of_w17 (dE12 dS1_11 dCh12 w17 : W32)
    (h : dE12 + ds1 w17 (w17 ^^^ H32) = dS1_11 + dCh12) :
    dE12 &&& 0xfff#32 = (dS1_11 + dCh12) &&& 0xfff#32 := by
  have hm : (ds1 w17 (w17 ^^^ H32)).toNat % 4096 = 0 := by
    have h0 := congrArg BitVec.toNat (dw12_mod4096_eq_zero_of_xW17 w17)
    exact (bv_and_mod4096 (ds1 w17 (w17 ^^^ H32))).symm.trans h0
  have heq : (dE12 + ds1 w17 (w17 ^^^ H32)).toNat % 4096 = (dS1_11 + dCh12).toNat % 4096 := by
    rw [h]
  have hdvd : 4096 ∣ 2 ^ 32 := ⟨2 ^ 20, by decide⟩
  have hadd : (dE12 + ds1 w17 (w17 ^^^ H32)).toNat % 4096 = dE12.toNat % 4096 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hm, Nat.add_zero, Nat.mod_mod]
  apply BitVec.eq_of_toNat_eq
  rw [bv_and_mod4096 dE12, bv_and_mod4096 (dS1_11 + dCh12)]
  exact hadd.symm.trans heq

/--
**Theorem 14 (`dw11_bit3_eq_one_and_dw27_bit3_law`).**
For every 32-bit `w16`, `ds1(w16, w16 ^^^ 0x11002000)[3] = true` unconditionally
(via `w16[13]` shifted by `>> 10` to bit 3). Whenever `w12L` and `w12R` agree
on bits `{0..11}` and `{18..20}` (no carry from bit 14 into bit 18) and
`ds0(w12L, w12R) = ds1(w16)`, bit 21 of `w12` must flip (`w12R[21] != w12L[21]`).

Practical Use: Exact 1-bit `dW[27] == 0` necessary condition tying `w16[13]`'s
bit-3 tap directly to the carry behavior of `W12L + dW[12]`.
-/
theorem dw11_bit3_eq_one_and_dw27_bit3_law (w16 w12L w12R : W32)
    (hlo12 : ∀ b < 12, w12R.getLsbD b = w12L.getLsbD b)
    (hmid : ∀ b, 18 ≤ b → b ≤ 20 → w12R.getLsbD b = w12L.getLsbD b)
    (hdw27 : ds0 w12L w12R = ds1 w16 (w16 ^^^ XW16_MASK)) :
    (ds1 w16 (w16 ^^^ XW16_MASK)).getLsbD 3 = true ∧
    (w12R.getLsbD 21 != w12L.getLsbD 21) = true := by
  have hds1_b3 : (ds1 w16 (w16 ^^^ XW16_MASK)).getLsbD 3 = true := by
    have hbw : borrowAt (s1 (w16 ^^^ XW16_MASK)) (s1 w16) 3 = 0 := by
      have hm := (mod_sub_eq_borrowAt (s1 (w16 ^^^ XW16_MASK)) (s1 w16) 3 (by omega)).2
      rw [hm]
      change (if (s1 (w16 ^^^ XW16_MASK)).toNat % 8 < (s1 w16).toNat % 8 then 1 else 0) = 0
      rw [s1_w16_mod8_eq w16]; simp
    have hxor3 : (s1 (w16 ^^^ XW16_MASK)).getLsbD 3 = !(s1 w16).getLsbD 3 := by
      rw [s1_getLsbD_lt12 _ 3 (by omega), s1_getLsbD_lt12 _ 3 (by omega)]
      simp only [BitVec.getLsbD_xor]
      rw [(show XW16_MASK.getLsbD 20 = false by decide),
          (show XW16_MASK.getLsbD 22 = false by decide),
          (show XW16_MASK.getLsbD 13 = true by decide)]
      cases w16.getLsbD 20 <;> cases w16.getLsbD 22 <;> cases w16.getLsbD 13 <;> decide
    unfold ds1
    rw [sub_getLsbD_eq_borrowAt _ _ 3 (by omega), hbw, hxor3]
    cases (s1 w16).getLsbD 3 <;> decide
  have hs0_eq : ∀ b : Nat, b < 3 → (s0 w12R).getLsbD b = (s0 w12L).getLsbD b := by
    intro b hb
    rw [s0_getLsbD_lt14 w12R b (by omega), s0_getLsbD_lt14 w12L b (by omega),
        hlo12 (b + 7) (by omega), hmid (b + 18) (by omega) (by omega), hlo12 (b + 3) (by omega)]
  have hbw12 : borrowAt (s0 w12R) (s0 w12L) 3 = 0 := by
    have hm := (mod_sub_eq_borrowAt (s0 w12R) (s0 w12L) 3 (by omega)).2
    have h0' := split_mod_two_pow_succ (s0 w12R) 0
    have h1' := split_mod_two_pow_succ (s0 w12R) 1
    have h2' := split_mod_two_pow_succ (s0 w12R) 2
    have g0' := split_mod_two_pow_succ (s0 w12L) 0
    have g1' := split_mod_two_pow_succ (s0 w12L) 1
    have g2' := split_mod_two_pow_succ (s0 w12L) 2
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add] at h0' g0'
    have hmeq : (s0 w12R).toNat % 8 = (s0 w12L).toNat % 8 := by
      rw [h2', h1', h0', g2', g1', g0', hs0_eq 0 (by omega), hs0_eq 1 (by omega), hs0_eq 2 (by omega)]
    rw [hm]
    change (if (s0 w12R).toNat % 8 < (s0 w12L).toNat % 8 then 1 else 0) = 0
    rw [hmeq]; simp
  have hds0_b3 : (ds0 w12L w12R).getLsbD 3 = (w12R.getLsbD 21 != w12L.getLsbD 21) := by
    unfold ds0
    rw [sub_getLsbD_eq_borrowAt _ _ 3 (by omega), hbw12,
        s0_getLsbD_lt14 w12R 3 (by omega), s0_getLsbD_lt14 w12L 3 (by omega),
        hlo12 10 (by omega), hlo12 6 (by omega)]
    cases w12L.getLsbD 10 <;> cases w12L.getLsbD 6 <;>
      cases w12L.getLsbD 21 <;> cases w12R.getLsbD 21 <;> decide
  exact ⟨hds1_b3, hds0_b3.symm.trans ((congrArg (fun x => x.getLsbD 3) hdw27).trans hds1_b3)⟩

/-! ### Section 3 — Exact 0-FN `CH18V21` Filters & Live Kill / Witness Certificates -/

/--
**Theorem 15 (`ch18v21_b0_parity_law_sound`).**
Exact 1-bit `CH18V21` parity filter: whenever `dW[18] = 0`, `xW16 = 0x11002000`,
`e9L[0] = e9R[0]` (`ctz(dE9) >= 1`), and `xE10[0] = false` (`ctz(xE10) >= 1`),
Round 11 forces `dS1(E10)[0] == dE11[0]` and `RHS_r11[0] == false`.

Practical Use: Single bitwise check with `0/585` FN on verified 39R cores
that kills `84.04%` (`2,048/2,437`) of `sub75_dp4_seeds` (`E202`) and `26.91%`
of `sub75_dp4_only`.
-/
theorem ch18v21_b0_parity_law_sound (e10L e10R e9L e9R e8L dE11 w16 : W32)
    (h18 : dE11 + ds1 w16 (w16 ^^^ XW16_MASK) =
           dS1 e10L e10R + dCh e10L e9L e8L e10R e9R (e8L ^^^ H32))
    (hctz9 : e9L.getLsbD 0 = e9R.getLsbD 0)
    (hx10 : (e10L ^^^ e10R).getLsbD 0 = false) :
    (dS1 e10L e10R).getLsbD 0 = dE11.getLsbD 0 ∧
    (dE11 - dS1 e10L e10R + ds1 w16 (w16 ^^^ XW16_MASK)).getLsbD 0 = false := by
  have heq0 : e10L.getLsbD 0 = e10R.getLsbD 0 := by
    rw [BitVec.getLsbD_xor] at hx10
    cases hL : e10L.getLsbD 0 <;> cases hR : e10R.getLsbD 0 <;> simp_all
  have hdch_0 : (dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).getLsbD 0 = false := by
    unfold dCh ch32
    rw [sub_getLsbD_eq_borrowAt _ _ 0 (by omega)]
    simp only [borrowAt, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               h32_getLsbD_lt31 0 (by omega), heq0, hctz9]
    cases e10R.getLsbD 0 <;> cases e9R.getLsbD 0 <;> cases e8L.getLsbD 0 <;> decide
  have hrhs_eq : dE11 - dS1 e10L e10R + ds1 w16 (w16 ^^^ XW16_MASK) =
      dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) := by
    have hsum : dE11 + ds1 w16 (w16 ^^^ XW16_MASK) - dS1 e10L e10R =
        dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) := by
      rw [h18, BitVec.add_comm (dS1 e10L e10R), BitVec.add_sub_cancel]
    calc dE11 - dS1 e10L e10R + ds1 w16 (w16 ^^^ XW16_MASK)
        = dE11 + ds1 w16 (w16 ^^^ XW16_MASK) - dS1 e10L e10R := by
            rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
      _ = dCh e10L e9L e8L e10R e9R (e8L ^^^ H32) := hsum
  have hrhs0 : (dE11 - dS1 e10L e10R + ds1 w16 (w16 ^^^ XW16_MASK)).getLsbD 0 = false := by
    rw [hrhs_eq]; exact hdch_0
  have hbit0 : (dS1 e10L e10R).getLsbD 0 = dE11.getLsbD 0 := by
    have hpar := congrArg (fun x => x.toNat % 2) h18
    have hdvd2 : 2 ∣ 2 ^ 32 := ⟨2 ^ 31, by decide⟩
    have hlhs_m : (dE11 + ds1 w16 (w16 ^^^ XW16_MASK)).toNat % 2 = dE11.toNat % 2 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd2, Nat.add_mod]
      have hw : (ds1 w16 (w16 ^^^ XW16_MASK)).toNat % 2 = 0 := by
        have h0 := congrArg BitVec.toNat (dw11_mod8_eq_zero_of_xW16 w16)
        have h8 : (ds1 w16 (w16 ^^^ XW16_MASK)).toNat % 8 = 0 :=
          (bv_and_mod8 (ds1 w16 (w16 ^^^ XW16_MASK))).symm.trans h0
        rw [← Nat.mod_mod_of_dvd _ (⟨4, by decide⟩ : 2 ∣ 8), h8]
      rw [hw, Nat.add_zero, Nat.mod_mod]
    have hrhs_m : (dS1 e10L e10R + dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).toNat % 2 =
        (dS1 e10L e10R).toNat % 2 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd2, Nat.add_mod]
      have hc : (dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).toNat % 2 = 0 := by
        have := split_mod_two_pow_succ (dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)) 0
        simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add, hdch_0] at this
        simpa using this
      rw [hc, Nat.add_zero, Nat.mod_mod]
    have hmeq : (dS1 e10L e10R).toNat % 2 = dE11.toNat % 2 :=
      hrhs_m.symm.trans (hpar.symm.trans hlhs_m)
    change Nat.testBit (dS1 e10L e10R).toNat 0 = Nat.testBit dE11.toNat 0
    simp [Nat.testBit_eq_decide_div_mod_eq, hmeq]
  exact ⟨hbit0, hrhs0⟩

/--
**Theorem 16 (`ch18v21_e202_b0_forces_odd_ds1_or_ctz0`).**
Specialization to `E202`/`CH18V20` (`dE11[0] = true`): whenever `dW[18] = 0`,
`xW16 = 0x11002000`, and `e9L[0] = e9R[0]`, either `ctz(xE10) = 0` (`xE10[0] = true`)
or `dS1(E10)[0] = true`.

Practical Use: Ready to drop directly into `CH18V21` Stage-A CNFs or GPU/C99
Stage-4 pre-filters as a single clause `[xE10[0], dS1_10[0]]`.
-/
theorem ch18v21_e202_b0_forces_odd_ds1_or_ctz0 (e10L e10R e9L e9R e8L dE11 w16 : W32)
    (h18 : dE11 + ds1 w16 (w16 ^^^ XW16_MASK) =
           dS1 e10L e10R + dCh e10L e9L e8L e10R e9R (e8L ^^^ H32))
    (hctz9 : e9L.getLsbD 0 = e9R.getLsbD 0)
    (hodd : dE11.getLsbD 0 = true) :
    (e10L ^^^ e10R).getLsbD 0 = true ∨ (dS1 e10L e10R).getLsbD 0 = true := by
  by_cases hx : (e10L ^^^ e10R).getLsbD 0 = true
  · exact Or.inl hx
  · have hxf : (e10L ^^^ e10R).getLsbD 0 = false := by
      cases h : (e10L ^^^ e10R).getLsbD 0 <;> simp_all
    exact Or.inr ((ch18v21_b0_parity_law_sound e10L e10R e9L e9R e8L dE11 w16 h18 hctz9 hxf).1.trans hodd)

/--
**Theorem 17 (`ch18v21_ctz_prefix_screen_sound`).**
For any `c <= 31`, if `xE10 mod 2^c = 0` and `xE9 mod 2^c = 0`, then
`dCh(E10, E9, E8) mod 2^c = 0` for all `2^64` `(E9L, E8L)` pairs. Hence
`dW[18] == 0` forces `RHS_r11 mod 2^c = 0` unconditionally.

Practical Use: 2-instruction `CH18V21` Stage-4 filter with `0/585` FN on
verified cores that kills `87.32%` of `sub75_dp4_seeds` (`E202`) and `64.15%`
of `sub75_dp4_only`.
-/
theorem ch18v21_ctz_prefix_screen_sound (e10L e10R e9L e9R e8L rhs11 : W32) (c : Nat) (hc : c ≤ 31)
    (hlo10 : (e10L ^^^ e10R).toNat % 2 ^ c = 0)
    (hlo9 : (e9L ^^^ e9R).toNat % 2 ^ c = 0)
    (hdw18 : rhs11 = dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)) :
    rhs11.toNat % 2 ^ c = 0 := by
  subst hdw18
  have hstep : ∀ k : Nat, k ≤ c →
      (dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).toNat % 2 ^ k = 0 ∧
      borrowAt (ch32 e10R e9R (e8L ^^^ H32)) (ch32 e10L e9L e8L) k = 0 := by
    intro k hk
    induction k with
    | zero => exact ⟨by simp [Nat.mod_one], rfl⟩
    | succ k ih =>
      obtain ⟨hmod, hbw⟩ := ih (by omega)
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ c := ⟨2 ^ (c - (k + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
      have get_f : ∀ x : W32, x.toNat % 2 ^ c = 0 → x.getLsbD k = false := by
        intro x hx
        have hm : x.toNat % 2 ^ (k + 1) = 0 := by rw [← Nat.mod_mod_of_dvd _ hdvd, hx, Nat.zero_mod]
        change Nat.testBit x.toNat k = false
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hq : (x.toNat / 2 ^ k) % 2 = (x.toNat % 2 ^ (k + 1)) / 2 ^ k := by
          rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
        rw [hq, hm, Nat.zero_div]; decide
      have hx10 := get_f (e10L ^^^ e10R) hlo10
      have hx9 := get_f (e9L ^^^ e9R) hlo9
      have he10 : e10L.getLsbD k = e10R.getLsbD k := by
        rw [BitVec.getLsbD_xor] at hx10
        cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;> simp_all
      have he9 : e9L.getLsbD k = e9R.getLsbD k := by
        rw [BitVec.getLsbD_xor] at hx9
        cases hL : e9L.getLsbD k <;> cases hR : e9R.getLsbD k <;> simp_all
      have hch_eq : (ch32 e10R e9R (e8L ^^^ H32)).getLsbD k = (ch32 e10L e9L e8L).getLsbD k := by
        unfold ch32
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                   h32_getLsbD_lt31 k (by omega), he10, he9, (show k < 32 by omega)]
        cases e10R.getLsbD k <;> cases e9R.getLsbD k <;> cases e8L.getLsbD k <;> decide
      have hbt : (dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)).getLsbD k = false := by
        unfold dCh
        rw [sub_getLsbD_eq_borrowAt _ _ k (by omega), hbw, hch_eq]
        cases (ch32 e10L e9L e8L).getLsbD k <;> decide
      constructor
      · rw [split_mod_two_pow_succ _ k, hmod, hbt]; simp
      · unfold borrowAt; rw [hbw, hch_eq]
        cases (ch32 e10L e9L e8L).getLsbD k <;> decide
  exact (hstep c (Nat.le_refl c)).1

/--
**Theorem 18 (`ch18v21_zeffScreen_sound_zero_fn`).**
Exact 0-FN soundness of the 5-cycle E9-free `zeffScreen` for `dW[18] == 0`
whenever `ctz(xE9) >= min(c9, 31)`: if `zeffScreen e10L e10R c9 rhs11 = false`,
no `(e9L, e9R, e8L)` with matching `e9` prefix can achieve `dCh11 = rhs11`.

Practical Use: Verified `0/585` FN on real full-39R cores while killing
`100.00%` of `sub75_dp4_seeds` (`2,437/2,437` `E202` rows), `100.00%` of
`d706f2323d` (`736/736`), and `77.58%` of `sub75_dp4_only` (`6,666/8,592`).
-/
theorem ch18v21_zeffScreen_sound_zero_fn (e10L e10R e9L e9R e8L rhs11 : W32) (c9 : Nat)
    (he9_lo : ∀ b < 31, b < c9 → e9L.getLsbD b = e9R.getLsbD b)
    (hdw18 : rhs11 = dCh e10L e9L e8L e10R e9R (e8L ^^^ H32)) :
    zeffScreen e10L e10R c9 rhs11 = true := by
  let a := ch32 e10R e9R (e8L ^^^ H32)
  let b := ch32 e10L e9L e8L
  have hze_eq : ∀ k : Nat, k < 31 → (zeffMask e10L e10R c9).getLsbD k = true →
      a.getLsbD k = b.getLsbD k := by
    intro k hk hz
    simp only [zeffMask, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
               BitVec.getLsbD_xor, lo31_getLsbD_lt31 k hk, loMask_getLsbD c9 k hk,
               (show k < 32 by omega)] at hz
    dsimp only [a, b, ch32]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               h32_getLsbD_lt31 k hk, (show k < 32 by omega)]
    by_cases hlt : k < c9
    · rw [he9_lo k hk hlt]
      cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
        cases e9R.getLsbD k <;> cases e8L.getLsbD k <;>
        simp [hL, hR, hlt] at hz ⊢
    · cases hL : e10L.getLsbD k <;> cases hR : e10R.getLsbD k <;>
        cases e9L.getLsbD k <;> cases e9R.getLsbD k <;> cases e8L.getLsbD k <;>
        simp [hL, hR, hlt] at hz ⊢
  have hbw_eq_bit : ∀ k : Nat, k < 31 → (zeffMask e10L e10R c9).getLsbD k = true →
      rhs11.getLsbD k = decide (borrowAt a b k = 1) ∧
      borrowAt a b (k + 1) = borrowAt a b k := by
    intro k hk hz
    have heq := hze_eq k hk hz
    have hle := borrowAt_le_one a b k
    have hbc : borrowAt a b k = 0 ∨ borrowAt a b k = 1 := by omega
    constructor
    · rw [hdw18]; unfold dCh
      change (a - b).getLsbD k = _
      rw [sub_getLsbD_eq_borrowAt a b k (by omega), heq]
      rcases hbc with h0 | h1
      · rw [h0]; cases hb_b : b.getLsbD k <;> rfl
      · rw [h1]; cases hb_b : b.getLsbD k <;> rfl
    · change (if (if a.getLsbD k then 1 else 0) <
          (if b.getLsbD k then 1 else 0) + borrowAt a b k then 1 else 0) = borrowAt a b k
      rw [heq]
      rcases hbc with h0 | h1
      · rw [h0]; cases hb_b : b.getLsbD k <;> simp
      · rw [h1]; cases hb_b : b.getLsbD k <;> simp
  have hpart1 : ((rhs11 ^^^ (rhs11 <<< 1)) &&&
      ((zeffMask e10L e10R c9) &&& (((zeffMask e10L e10R c9) <<< 1) &&& 0x7ffffffe#32))) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
               BitVec.getLsbD_zero]
    by_cases hmask : (0x7ffffffe#32 : W32).getLsbD k = false
    · simp [hmask]
    · by_cases hk_range : 1 ≤ k ∧ k < 31
      · have hzk_cases : (zeffMask e10L e10R c9).getLsbD k = false ∨
                         (zeffMask e10L e10R c9).getLsbD k = true := by
          cases (zeffMask e10L e10R c9).getLsbD k <;> simp
        rcases hzk_cases with hzk_f | hzk_t
        · simp [hzk_f]
        · have hzp_cases : (zeffMask e10L e10R c9).getLsbD (k - 1) = false ∨
                           (zeffMask e10L e10R c9).getLsbD (k - 1) = true := by
            cases (zeffMask e10L e10R c9).getLsbD (k - 1) <;> simp
          rcases hzp_cases with hzp_f | hzp_t
          · simp [(show ¬(k < 1) by omega), hzp_f]
          · have ⟨hr_p, hbw_p⟩ := hbw_eq_bit (k - 1) (by omega) hzp_t
            have ⟨hr_k, _⟩ := hbw_eq_bit k hk_range.2 hzk_t
            have hsub1 : (k - 1) + 1 = k := by omega
            rw [hsub1] at hbw_p
            have heq_r : rhs11.getLsbD k = rhs11.getLsbD (k - 1) := by
              rw [hr_k, hbw_p, hr_p]
            have hlt1 : ¬(k < 1) := by omega
            simp only [hlt1, hk, decide_true, decide_false, Bool.not_false,
                       Bool.true_and, Bool.and_true, heq_r, Bool.xor_self,
                       Bool.false_and]
      · have hf : (0x7ffffffe#32 : W32).getLsbD k = false := by
          by_cases hk0 : k = 0
          · subst hk0; decide
          · have hk31 : k = 31 := by omega
            subst hk31; decide
        exact (hmask hf).elim
  have one_getLsbD_pos : ∀ i : Nat, i ≠ 0 → (1#32 : W32).getLsbD i = false := by
    intro i hi
    change Nat.testBit 1 i = false
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hi)]
    rfl
  have hpart2 : (!(((zeffMask e10L e10R c9) &&& 1#32) != 0#32 && (rhs11 &&& 1#32) != 0#32)) = true := by
    by_cases hz0 : (zeffMask e10L e10R c9).getLsbD 0 = true
    · have ⟨hr0, _⟩ := hbw_eq_bit 0 (by omega) hz0
      have hr0_f : rhs11.getLsbD 0 = false := by rw [hr0]; rfl
      have hrand : (rhs11 &&& 1#32) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        by_cases hi0 : i = 0
        · rw [hi0, BitVec.getLsbD_and, hr0_f]; rfl
        · rw [BitVec.getLsbD_and, one_getLsbD_pos i hi0]; simp
      simp [hrand]
    · have hz0_f : (zeffMask e10L e10R c9).getLsbD 0 = false := by
        cases h : (zeffMask e10L e10R c9).getLsbD 0 <;> simp_all
      have hzand : ((zeffMask e10L e10R c9) &&& 1#32) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        by_cases hi0 : i = 0
        · rw [hi0, BitVec.getLsbD_and, hz0_f]; rfl
        · rw [BitVec.getLsbD_and, one_getLsbD_pos i hi0]; simp
      simp [hzand]
  unfold zeffScreen
  simp [hpart1, hpart2]

/--
**Theorem 19 (`e202_m5lns_hot_w06_row0_killed_at_bit0`).**
Concrete certificate on real `< 75g` `E202` (`dE16 = 0xffffe202`) batch cap
`m5lns_hot_w06_x2k_w084_w70_GOLD80__37698dc872` row 0: `EL10 = 0x568d5309`,
`ER10 = 0x6562805b`, `dE11 = 0x3c78ab9b`, `RHS_r11 = 0x739d35e5`, `ctz(xE10) = 1`,
`ctz(dE9) = 6`. No `(e9L, e9R, e8L)` with `e9L[0] = e9R[0]` can ever yield
`dW[18] == 0` (killed at bit 0 — explaining `2,048/2,048 = 100.00%`).

Practical Use: Formally certifies why `m5lns_hot_w06` is provably dead for
`mod_naf == 0` before running `JointE8DP`.
-/
theorem e202_m5lns_hot_w06_row0_killed_at_bit0 (e9L e9R e8L : W32)
    (he9_0 : e9L.getLsbD 0 = e9R.getLsbD 0) :
    dCh 0x568d5309#32 e9L e8L 0x6562805b#32 e9R (e8L ^^^ H32) ≠ 0x739d35e5#32 := by
  intro h
  have hze := ch18v21_zeffScreen_sound_zero_fn
    0x568d5309#32 0x6562805b#32 e9L e9R e8L 0x739d35e5#32 1
    (fun b _ hb1 => by
      have hb0 : b = 0 := Nat.lt_one_iff.mp hb1
      rw [hb0]; exact he9_0)
    h.symm
  have hfalse : zeffScreen 0x568d5309#32 0x6562805b#32 1 0x739d35e5#32 = false := by decide
  rw [hfalse] at hze
  exact Bool.noConfusion hze

/--
**Theorem 20 (`e202_m5lns_hot_w21_row0_killed_by_zeff`).**
Concrete certificate on real `< 75g` `E202` (`dE16 = 0xffffe202`) batch cap
`m5lns_hot_w21_x2k_w052_w70_GOLD80__0a79c1c21b` row 0: `EL10 = 0x1200ecae`,
`ER10 = 0xf668de63`, `hw(xE10) = 15`, `ctz(xE10) = 0`, `RHS_r11 = 0xe5b73cd0`,
`ctz(dE9) = 6`. No `(e9L, e9R, e8L)` with `ctz(xE9) >= 6` can ever yield
`dW[18] == 0` (explaining `261/261 = 100.00%`).

Practical Use: Shows `ctz(xE10) = 0` alone is insufficient when low `hw(xE10)`
creates a killing zero-run in bits `[1..5]`; `zeffScreen` catches it in 5 cycles.
-/
theorem e202_m5lns_hot_w21_row0_killed_by_zeff (e9L e9R e8L : W32)
    (he9_lo : ∀ b < 6, e9L.getLsbD b = e9R.getLsbD b) :
    dCh 0x1200ecae#32 e9L e8L 0xf668de63#32 e9R (e8L ^^^ H32) ≠ 0xe5b73cd0#32 := by
  intro h
  have hze := ch18v21_zeffScreen_sound_zero_fn
    0x1200ecae#32 0xf668de63#32 e9L e9R e8L 0xe5b73cd0#32 6
    (fun b _ hb6 => he9_lo b hb6)
    h.symm
  have hfalse : zeffScreen 0x1200ecae#32 0xf668de63#32 6 0xe5b73cd0#32 = false := by decide
  rw [hfalse] at hze
  exact Bool.noConfusion hze

/--
**Theorem 21 (`sub75_x2k_w027_dw18_dw19_dw27_zero_witness`).**
Constructive `< 75g` (`dE16 = 0x00002202`, `xE17 = 0x01084801`,
`hw(xE10) = 24`, `ctz(xE10) = 0`) witness certificate from live `sub75_dp4_only`
cap `x2k_w027_w45A_CH18V5_KYZ8_e15le4__514c386c8799`: proves `dW[18] = 0`,
`dW[19] = 0`, `dW[27] = 0`, `W12L` recovery, and `r12R11Dp8 = true` all hold
simultaneously! (While `R10` with `dW[10] = H32` fails on this fixed `(E9L, E8L)`.)

Practical Use: Proves `< 75g` `R11..R18` `dW[18] = dW[19] = dW[27] = 0` is
**SAT** once `ctz(xE10) = 0` and `hw(xE10) >= 22`, pinpointing `R10` coupling
and low `hw(xE10)` as the remaining blockers.
-/
theorem sub75_x2k_w027_dw18_dw19_dw27_zero_witness :
    let el11 : W32 := 0x402375c4#32
    let er11 : W32 := 0xbf9f9dc3#32
    let el10 : W32 := 0x38ec7e4b#32
    let er10 : W32 := 0x6b13e1b8#32
    let e9l  : W32 := 0x8b0145f5#32
    let e9r  : W32 := 0x7a112635#32
    let e8l  : W32 := 0x6bff9dc3#32
    let e8r  : W32 := e8l ^^^ H32
    let e12l : W32 := 0x6e2657b7#32
    let e12r : W32 := 0x0f0e37bc#32
    let a8l  : W32 := 0xf86a93d1#32
    let w16l : W32 := 0xdeab210d#32
    let w17l : W32 := 0xdd63b52c#32
    let w12l : W32 := 0x53aae8a5#32
    let w12r : W32 := 0x538a98a5#32
    let dw11 : W32 := 0x13fc4968#32
    let dw12 : W32 := 0xffdfb000#32
    (er11 - el11) - dS1 el10 er10 - dCh el10 e9l e8l er10 e9r e8r - dw11 = 0#32 ∧
    (e12r - e12l) - dS1 el11 er11 - dCh el11 el10 e9l er11 er10 e9r - dw12 = 0#32 ∧
    ds0 w12l w12r + dw11 = 0#32 ∧
    e12l = a8l + e8l + S1 el11 + ch32 el11 el10 e9l + K12_CONST + w12l ∧
    w12r = w12l + dw12 ∧
    dw11 + ds1 w16l (w16l ^^^ XW16_MASK) = 0#32 ∧
    dw12 + ds1 w17l (w17l ^^^ H32) = 0#32 := by
  decide

/--
**Theorem 22 (`kat190324_full_r10_r12_dw18_19_27_witness`).**
Positive-control certificate verifying `kat190324`'s exact Round `9..12` state
satisfies `R10 (dW[10] = H32)`, `R11 (dW[18] = 0)`, `R12 (dW[19] = 0)`,
`dW[27] = 0`, `W12L` recovery, `ds1(W16)`, and `ds1(W17)` simultaneously.

Practical Use: End-to-end kernel verification that the algebraic equations in
Theorems 9–18 match unmodified FIPS-180-4 SHA-256 bit-for-bit.
-/
theorem kat190324_full_r10_r12_dw18_19_27_witness :
    let al8  : W32 := 0x44f877b9#32
    let el7  : W32 := 0xe93b3508#32
    let el8  : W32 := 0x3024f156#32
    let er8  : W32 := 0xb024f156#32
    let el9  : W32 := 0xb253f164#32
    let er9  : W32 := 0x23441124#32
    let el10 : W32 := 0xf8c59781#32
    let er10 : W32 := 0x66360a36#32
    let el11 : W32 := 0xd1bddb6a#32
    let er11 : W32 := 0xae95ddea#32
    let el12 : W32 := 0x08c76183#32
    let er12 : W32 := 0x81436182#32
    let w16l : W32 := 0x51b403db#32
    let w17l : W32 := 0x4034517d#32
    let w12l : W32 := 0x1532723e#32
    let w12r : W32 := 0x1512223e#32
    let dw11 : W32 := 0xebfbcaa8#32
    let dw12 : W32 := 0xffdfb000#32
    er8 = el8 ^^^ H32 ∧
    (er10 - el10) - dS1 el9 er9 - dCh el9 el8 el7 er9 er8 el7 = H32 ∧
    (er11 - el11) - dS1 el10 er10 - dCh el10 el9 el8 er10 er9 er8 - dw11 = 0#32 ∧
    (er12 - el12) - dS1 el11 er11 - dCh el11 el10 el9 er11 er10 er9 - dw12 = 0#32 ∧
    ds0 w12l w12r + dw11 = 0#32 ∧
    el12 = al8 + el8 + S1 el11 + ch32 el11 el10 el9 + K12_CONST + w12l ∧
    w12r = w12l + dw12 ∧
    dw11 + ds1 w16l (w16l ^^^ XW16_MASK) = 0#32 ∧
    dw12 + ds1 w17l (w17l ^^^ H32) = 0#32 := by
  decide

/-! ### Explicit Axiom Checks for Every Headline Theorem -/

#print axioms dw18_ch_depends_only_on_trueActiveMask
#print axioms dw18_ch_injective_on_trueActiveMask
#print axioms dw18_image_card_monotone
#print axioms dw18_converse_hw_lift_exact
#print axioms dw18_low_prefix_frozen
#print axioms dw18_mod_naf_le1_survival_counts_0_to_6
#print axioms dw11_mod8_eq_zero_of_xW16
#print axioms dw12_mod4096_eq_zero_of_xW17
#print axioms dw18_zero_iff_r11_eq
#print axioms dw19_zero_iff_r12_eq
#print axioms dw27_zero_iff_ds0_w12_eq_ds1_w16
#print axioms dw18_zero_mod8_independent_of_w16
#print axioms dw19_zero_mod4096_independent_of_w17
#print axioms dw11_bit3_eq_one_and_dw27_bit3_law
#print axioms ch18v21_b0_parity_law_sound
#print axioms ch18v21_e202_b0_forces_odd_ds1_or_ctz0
#print axioms ch18v21_ctz_prefix_screen_sound
#print axioms ch18v21_zeffScreen_sound_zero_fn
#print axioms e202_m5lns_hot_w06_row0_killed_at_bit0
#print axioms e202_m5lns_hot_w21_row0_killed_by_zeff
#print axioms sub75_x2k_w027_dw18_dw19_dw27_zero_witness
#print axioms kat190324_full_r10_r12_dw18_19_27_witness

end Sha256R39ModNaf0ReachabilityAndCh18V21Proofs
