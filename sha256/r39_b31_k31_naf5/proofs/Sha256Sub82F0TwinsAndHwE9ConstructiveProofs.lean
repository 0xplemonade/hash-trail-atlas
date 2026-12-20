/-!
# Sha256Sub82F0TwinsAndHwE9ConstructiveProofs.lean

Standalone, zero-import, pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`,
zero `bv_decide`, zero `native_decide`, zero `axiom`, standard core axioms only,
single closed namespace).

Core foundation of the split `#53` suite (split for fast, bounded-RAM verification in
stock Lean 4 CI alongside `Sha256Sub82F0TwinsExactHProofs.lean`,
`Sha256Sub82F0TwinsCoverProofs.lean`, and `Sha256Sub82HwE9AndQProofs.lean`):

- Exact `v9.1b` Stage-3 `f0_from_id4` constants (`0x759db3a9` + 5 neighbors) and bit-15 pairing.
- Universal soundness/completeness and linear DP counting theorems for the 4-state
  carry/borrow NFA (`nfaRunBits_iff_fibReach`, `nfaRunBits_iff_exists_a2`,
  `nfaCountBits_linear`, `nfaCountBits_split`, `nfaCountBits_eq_solCount`).
- Exact `32,768`-item (`64 * 4 * 128`) family mass, `w + dW11 = w ^^^ xm_w11` GF(2) identity,
  and exact `NB = 12` (`0x3a9`) cap (`6,144 / 32,768 = 3 / 16`).

Credits:
- Dariia Porechna (`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)
- Lamb (`@lamb356`)
- CyberAxe (`@Jbenisek`, `8d692357`)
- Devon Jonte
- Li et al. (`ePrint 2026/1120`)
-/

namespace Sha256Sub82F0TwinsAndHwE9ConstructiveProofs

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def andNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, m, x => (if m % 2 == 1 then x % 2 else 0) + 2 * andNat d (m / 2) (x / 2)

def xorNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => (if a % 2 == b % 2 then 0 else 1) + 2 * xorNat d (a / 2) (b / 2)

def bitOf (x i : Nat) : Nat :=
  (x / 2^i) % 2

def allBelowPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allBelowPow2 d lo p && allBelowPow2 d (lo + 2 ^ d) p

private theorem testBit_eq_mod2 (z k : Nat) : z.testBit k = decide ((z / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have h : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h0 : (z / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem mod_split_pow (z m : Nat) : z % 2^(m + 1) = z % 2^m + 2^m * bitOf z m := by
  unfold bitOf
  have hpos : 0 < 2^m := Nat.two_pow_pos m
  have hpow : 2^(m + 1) = 2^m * 2 := Nat.pow_succ 2 m
  have h1 := (Nat.div_add_mod z (2^m)).symm
  have h2 := (Nat.div_add_mod (z / 2^m) 2).symm
  have hlt1 : z % 2^m < 2^m := Nat.mod_lt z hpos
  have hlt2 : (z / 2^m) % 2 < 2 := Nat.mod_lt (z / 2^m) (by omega)
  have hrew : z = z % 2^m + 2^m * ((z / 2^m) % 2) + (2^m * 2) * ((z / 2^m) / 2) := by
    have ha : 2^m * (z / 2^m) = 2^m * (2 * ((z / 2^m) / 2) + (z / 2^m) % 2) := congrArg (2^m * ·) h2
    calc z = 2^m * (z / 2^m) + z % 2^m := h1
      _ = 2^m * (2 * ((z / 2^m) / 2) + (z / 2^m) % 2) + z % 2^m := by rw [ha]
      _ = z % 2^m + 2^m * ((z / 2^m) % 2) + (2^m * 2) * ((z / 2^m) / 2) := by
            rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  have hlt_r : z % 2^m + 2^m * ((z / 2^m) % 2) < 2^m * 2 := by
    have : 2^m * ((z / 2^m) % 2) ≤ 2^m * 1 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at this; omega
  calc z % 2^(m + 1)
      = (z % 2^m + 2^m * ((z / 2^m) % 2) + (2^m * 2) * ((z / 2^m) / 2)) % (2^m * 2) := by
          rw [hpow, ← hrew]
    _ = z % 2^m + 2^m * ((z / 2^m) % 2) := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_r]

private theorem add_carry_step (x d m : Nat) :
    bitOf (x + d) m = (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) % 2 ∧
    (x % 2^(m + 1) + d % 2^(m + 1)) / 2^(m + 1) =
      (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) / 2 ∧
    (x % 2^m + d % 2^m) / 2^m < 2 := by
  have hpos : 0 < 2^m := Nat.two_pow_pos m
  have hpow : 2^(m + 1) = 2^m * 2 := Nat.pow_succ 2 m
  have hx := mod_split_pow x m
  have hd := mod_split_pow d m
  have hxd := mod_split_pow (x + d) m
  have hlx : x % 2^m < 2^m := Nat.mod_lt x hpos
  have hld : d % 2^m < 2^m := Nat.mod_lt d hpos
  have hlxd : (x + d) % 2^m < 2^m := Nat.mod_lt (x + d) hpos
  have hdm := (Nat.div_add_mod (x % 2^m + d % 2^m) (2^m)).symm
  have hlo : (x % 2^m + d % 2^m) % 2^m < 2^m := Nat.mod_lt _ hpos
  have hc_lt : (x % 2^m + d % 2^m) / 2^m < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hsum : x % 2^(m + 1) + d % 2^(m + 1) =
      (x % 2^m + d % 2^m) % 2^m + 2^m * (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) := by
    rw [hx, hd]
    calc (x % 2^m + 2^m * bitOf x m) + (d % 2^m + 2^m * bitOf d m)
        = (x % 2^m + d % 2^m) + (2^m * bitOf x m + 2^m * bitOf d m) := by omega
      _ = (2^m * ((x % 2^m + d % 2^m) / 2^m) + (x % 2^m + d % 2^m) % 2^m) +
          (2^m * bitOf x m + 2^m * bitOf d m) := by rw [← hdm]
      _ = (x % 2^m + d % 2^m) % 2^m +
          (2^m * bitOf x m + 2^m * bitOf d m + 2^m * ((x % 2^m + d % 2^m) / 2^m)) := by omega
      _ = (x % 2^m + d % 2^m) % 2^m +
          2^m * (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) := by
            rw [Nat.mul_add, Nat.mul_add]
  have hdiv_step : (x % 2^(m + 1) + d % 2^(m + 1)) / 2^(m + 1) =
      (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) / 2 := by
    rw [hsum, hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hmod_step : (x + d) % 2^(m + 1) =
      (x % 2^m + d % 2^m) % 2^m + 2^m * ((bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) % 2) := by
    have h1 : (x + d) % 2^(m + 1) = (x % 2^(m + 1) + d % 2^(m + 1)) % 2^(m + 1) :=
      Nat.add_mod x d (2^(m + 1))
    have hdm2 := (Nat.div_add_mod (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) 2).symm
    have hbm2 : (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hrew : x % 2^(m + 1) + d % 2^(m + 1) =
        ((x % 2^m + d % 2^m) % 2^m + 2^m * ((bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) % 2)) +
        (2^m * 2) * ((bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) / 2) := by
      have ha := congrArg (2^m * ·) hdm2
      calc x % 2^(m + 1) + d % 2^(m + 1)
          = (x % 2^m + d % 2^m) % 2^m + 2^m * (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) := hsum
        _ = (x % 2^m + d % 2^m) % 2^m +
            2^m * (2 * ((bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) / 2) +
                   (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) % 2) := by rw [ha]
        _ = ((x % 2^m + d % 2^m) % 2^m + 2^m * ((bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) % 2)) +
            (2^m * 2) * ((bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) / 2) := by
              rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    have hlt_lhs : (x % 2^m + d % 2^m) % 2^m + 2^m * ((bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) % 2) < 2^m * 2 := by
      have : 2^m * ((bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) % 2) ≤ 2^m * 1 :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_one] at this; omega
    rw [h1, hrew, hpow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_lhs]
  have hbit_eq : bitOf (x + d) m = (bitOf x m + bitOf d m + (x % 2^m + d % 2^m) / 2^m) % 2 := by
    have heq := hxd.symm.trans hmod_step
    have hdiv := congrArg (fun z => z / 2^m) heq
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlxd, Nat.zero_add,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add] at hdiv
    exact hdiv
  exact ⟨hbit_eq, hdiv_step, hc_lt⟩

private theorem add_mod_split_eq (a b m : Nat) :
    (a + b) % 2^(m + 1) = (a + b) % 2^m + 2^m * ((bitOf a m + bitOf b m + (a % 2^m + b % 2^m) / 2^m) % 2) := by
  rw [mod_split_pow (a + b) m, (add_carry_step a b m).1]

abbrev Mask4 := Bool × Bool × Bool × Bool

def m4Empty : Mask4 := (false, false, false, false)

def m4Init0 : Mask4 := (true, false, false, false)

def m4Get (m : Mask4) (s : Nat) : Bool :=
  match s with
  | 0 => m.1
  | 1 => m.2.1
  | 2 => m.2.2.1
  | 3 => m.2.2.2
  | _ => false

def m4Set (m : Mask4) (s : Nat) : Mask4 :=
  match s with
  | 0 => (true, m.2.1, m.2.2.1, m.2.2.2)
  | 1 => (m.1, true, m.2.2.1, m.2.2.2)
  | 2 => (m.1, m.2.1, true, m.2.2.2)
  | 3 => (m.1, m.2.1, m.2.2.1, true)
  | _ => m

def m4NonEmpty (m : Mask4) : Bool :=
  m.1 || m.2.1 || m.2.2.1 || m.2.2.2

private theorem m4Get_m4Set (m : Mask4) (s t : Nat) (ht : t < 4) :
    m4Get (m4Set m s) t = (m4Get m t || decide (t = s)) := by
  cases s with
  | zero =>
    match t with | 0 => simp [m4Get, m4Set] | 1 => simp [m4Get, m4Set] | 2 => simp [m4Get, m4Set] | 3 => simp [m4Get, m4Set]
  | succ s => cases s with
    | zero =>
      match t with | 0 => simp [m4Get, m4Set] | 1 => simp [m4Get, m4Set] | 2 => simp [m4Get, m4Set] | 3 => simp [m4Get, m4Set]
    | succ s => cases s with
      | zero =>
        match t with | 0 => simp [m4Get, m4Set] | 1 => simp [m4Get, m4Set] | 2 => simp [m4Get, m4Set] | 3 => simp [m4Get, m4Set]
      | succ s => cases s with
        | zero =>
          match t with | 0 => simp [m4Get, m4Set] | 1 => simp [m4Get, m4Set] | 2 => simp [m4Get, m4Set] | 3 => simp [m4Get, m4Set]
        | succ _ =>
          match t with
          | 0 => simp [m4Get, m4Set]
          | 1 => simp [m4Get, m4Set]
          | 2 => simp [m4Get, m4Set]
          | 3 => simp [m4Get, m4Set]

private theorem m4NonEmpty_iff (m : Mask4) :
    m4NonEmpty m = true ↔ ∃ s, s < 4 ∧ m4Get m s = true := by
  rcases m with ⟨b0, b1, b2, b3⟩
  constructor
  · intro h
    cases b0 with
    | true => exact ⟨0, by omega, rfl⟩
    | false => cases b1 with
      | true => exact ⟨1, by omega, rfl⟩
      | false => cases b2 with
        | true => exact ⟨2, by omega, rfl⟩
        | false => cases b3 with
          | true => exact ⟨3, by omega, rfl⟩
          | false => simp [m4NonEmpty] at h
  · rintro ⟨s, hs, hg⟩
    match s with
    | 0 => simp [m4Get] at hg; simp [m4NonEmpty, hg]
    | 1 => simp [m4Get] at hg; simp [m4NonEmpty, hg]
    | 2 => simp [m4Get] at hg; simp [m4NonEmpty, hg]
    | 3 => simp [m4Get] at hg; simp [m4NonEmpty, hg]

abbrev Vec4 := Nat × Nat × Nat × Nat

def v4Zero : Vec4 := (0, 0, 0, 0)

def v4Get (v : Vec4) (s : Nat) : Nat :=
  match s with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2
  | _ => 0

def v4Add (a b : Vec4) : Vec4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def v4AddAt (v : Vec4) (s val : Nat) : Vec4 :=
  match s with
  | 0 => (v.1 + val, v.2.1, v.2.2.1, v.2.2.2)
  | 1 => (v.1, v.2.1 + val, v.2.2.1, v.2.2.2)
  | 2 => (v.1, v.2.1, v.2.2.1 + val, v.2.2.2)
  | 3 => (v.1, v.2.1, v.2.2.1, v.2.2.2 + val)
  | _ => v

def v4Scale (k : Nat) (v : Vec4) : Vec4 :=
  (k * v.1, k * v.2.1, k * v.2.2.1, k * v.2.2.2)

private theorem v4Get_v4AddAt (v : Vec4) (s val t : Nat) (ht : t < 4) :
    v4Get (v4AddAt v s val) t = v4Get v t + (if t = s then val else 0) := by
  cases s with
  | zero => match t with | 0 => simp [v4Get, v4AddAt] | 1 => simp [v4Get, v4AddAt] | 2 => simp [v4Get, v4AddAt] | 3 => simp [v4Get, v4AddAt]
  | succ s => cases s with
    | zero => match t with | 0 => simp [v4Get, v4AddAt] | 1 => simp [v4Get, v4AddAt] | 2 => simp [v4Get, v4AddAt] | 3 => simp [v4Get, v4AddAt]
    | succ s => cases s with
      | zero => match t with | 0 => simp [v4Get, v4AddAt] | 1 => simp [v4Get, v4AddAt] | 2 => simp [v4Get, v4AddAt] | 3 => simp [v4Get, v4AddAt]
      | succ s => cases s with
        | zero => match t with | 0 => simp [v4Get, v4AddAt] | 1 => simp [v4Get, v4AddAt] | 2 => simp [v4Get, v4AddAt] | 3 => simp [v4Get, v4AddAt]
        | succ _ => match t with | 0 => simp [v4Get, v4AddAt] | 1 => simp [v4Get, v4AddAt] | 2 => simp [v4Get, v4AddAt] | 3 => simp [v4Get, v4AddAt]

private theorem v4Get_v4Add (a b : Vec4) (t : Nat) (ht : t < 4) :
    v4Get (v4Add a b) t = v4Get a t + v4Get b t := by
  match t with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

def A4  : BitVec 32 := 0xd614219a#32

def A5  : BitVec 32 := 0x1fea9e05#32

def A6  : BitVec 32 := 0xd736b916#32

def A7  : BitVec 32 := 0xf0b4f3e8#32

def E8  : BitVec 32 := 0xd2b083b0#32

def E9  : BitVec 32 := 0xb2d3f140#32

def E10 : BitVec 32 := 0x78c59f89#32

def E11 : BitVec 32 := 0xd1bddb6a#32

def dW11 : BitVec 32 := 0xebfbcaa8#32

def xm_w11    : BitVec 32 := 0x14044aa8#32

def K10 : BitVec 32 := 0x243185be#32

def K11 : BitVec 32 := 0x550c7dc3#32

def C_W11     : BitVec 32 := E11 - A7 - S1 E10 - ch32 E10 E9 E8 - K11

def E7_BASE   : BitVec 32 := A7 - S0 A6 - maj32 A6 A5 A4

def C_E6_BASE : BitVec 32 := A6 - S0 A5

def CA3_BASE  : BitVec 32 := C_W11 - E7_BASE

def C_KP_BASE : BitVec 32 := E10 - A6 - S1 E9 - K10

def TWIN0 : BitVec 32 := 0x759db3a9#32

def TWIN1 : BitVec 32 := 0x75ddb3a9#32

def TWIN2 : BitVec 32 := 0x761db3a9#32

def TWIN3 : BitVec 32 := 0x761e33a9#32

def TWIN4 : BitVec 32 := 0x75de33a9#32

def TWIN5 : BitVec 32 := 0x759e33a9#32

def flipBit30 (x : BitVec 32) : BitVec 32 := x ^^^ 0x40000000#32

def f0FromId4 (id4 : BitVec 4) : BitVec 32 :=
  let isR2 := id4.getLsbD 0
  let isT1 := id4.getLsbD 1
  let isT2 := id4.getLsbD 2
  let isP2 := id4.getLsbD 3
  let r1 := if isT2 then TWIN2 else if isT1 then TWIN1 else TWIN0
  let r2 := if isT2 then TWIN3 else if isT1 then TWIN4 else TWIN5
  let f1 := if isR2 then r2 else r1
  if isP2 then flipBit30 f1 else f1

theorem stage3_constants_exact :
    C_W11 = 0x23070e1e#32 ∧
    E7_BASE = 0x71deee26#32 ∧
    C_E6_BASE = 0xb98c6c6c#32 ∧
    CA3_BASE = 0xb1281ff8#32 ∧
    C_KP_BASE = 0x3a37aad3#32 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms stage3_constants_exact

theorem inherited_twins_exact_structure :
    (TWIN0 &&& 0xfff#32) = 0x3a9#32 ∧
    (TWIN1 &&& 0xfff#32) = 0x3a9#32 ∧
    (TWIN2 &&& 0xfff#32) = 0x3a9#32 ∧
    (TWIN3 &&& 0xfff#32) = 0x3a9#32 ∧
    (TWIN4 &&& 0xfff#32) = 0x3a9#32 ∧
    (TWIN5 &&& 0xfff#32) = 0x3a9#32 ∧
    TWIN5 = TWIN0 + 0x8000#32 ∧
    TWIN4 = TWIN1 + 0x8000#32 ∧
    TWIN3 = TWIN2 + 0x8000#32 ∧
    TWIN1 = TWIN0 + 0x00400000#32 ∧
    TWIN2 = TWIN1 + 0x00400000#32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms inherited_twins_exact_structure

def tw6Lo30 : List Nat :=
  [0x359db3a9, 0x35ddb3a9, 0x361db3a9, 0x361e33a9, 0x35de33a9, 0x359e33a9]

theorem f0FromId4_lo30_eq_tw6 :
    allBelowPow2 4 0 (fun i =>
      let f := (f0FromId4 (BitVec.ofNat 4 i)).toNat % 2^30
      tw6Lo30.contains f) = true := by
  decide

#print axioms f0FromId4_lo30_eq_tw6

def classWeightOfD (d : BitVec 32) : Nat :=
  if d == 0x40017cbf#32 || d == 0x3ffe7cbf#32 then 75
  else if d == 0x40027cbf#32 || d == 0x3ffd7cbf#32 then 43
  else if d == 0x40017bbf#32 || d == 0x3ffe7bbf#32 then 34
  else if d == 0x40027bbf#32 || d == 0x3ffd7bbf#32 then 34
  else 0

def classWeight (w : BitVec 32) : Nat :=
  classWeightOfD (s0 (w + dW11) - s0 w)

def nfaStepBit (a4i a3i c6i e8i e7i fi s a2i : Nat) : Nat :=
  let cy := s / 2
  let bw := s % 2
  let e6i := (a2i + c6i + cy) % 2
  let cyo := (a2i + c6i + cy) / 2
  let mj := (a4i + a3i + a2i) / 2
  let chi := if e8i == 1 then e7i else e6i
  let diff := (mj + 2 - chi - bw) % 2
  let bwo := if mj < chi + bw then 1 else 0
  if diff == fi then cyo * 2 + bwo else 4

def nfaStepMask4 (a4i a3i c6i e8i e7i fi : Nat) (m : Mask4) : Mask4 :=
  let stepS (s : Nat) (acc : Mask4) : Mask4 :=
    if m4Get m s then
      let n0 := nfaStepBit a4i a3i c6i e8i e7i fi s 0
      let n1 := nfaStepBit a4i a3i c6i e8i e7i fi s 1
      m4Set (m4Set acc n0) n1
    else acc
  stepS 3 (stepS 2 (stepS 1 (stepS 0 m4Empty)))

def nfaRunBits (nb i0 a4 a3 c6 e8 e7 fib : Nat) (m : Mask4) : Mask4 :=
  match nb with
  | 0 => m
  | k + 1 =>
    if !m4NonEmpty m then m4Empty
    else
      let m' := nfaStepMask4 (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0)
                  (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) m
      nfaRunBits k (i0 + 1) a4 a3 c6 e8 e7 fib m'

def nfaCountStep (a4i a3i c6i e8i e7i fi : Nat) (v : Vec4) : Vec4 :=
  let stepS (s : Nat) (acc : Vec4) : Vec4 :=
    let cs := v4Get v s
    if cs == 0 then acc
    else
      let n0 := nfaStepBit a4i a3i c6i e8i e7i fi s 0
      let n1 := nfaStepBit a4i a3i c6i e8i e7i fi s 1
      v4AddAt (v4AddAt acc n0 cs) n1 cs
  stepS 3 (stepS 2 (stepS 1 (stepS 0 v4Zero)))

def nfaCountBits (nb i0 a4 a3 c6 e8 e7 fib : Nat) (v : Vec4) : Vec4 :=
  match nb with
  | 0 => v
  | k + 1 =>
    let v' := nfaCountStep (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0)
                (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) v
    nfaCountBits k (i0 + 1) a4 a3 c6 e8 e7 fib v'

def fibReach (nb i0 a4 a3 c6 e8 e7 fib sIn sOut : Nat) : Prop :=
  match nb with
  | 0 => sIn = sOut ∧ sIn < 4
  | k + 1 =>
    ∃ a2i, a2i < 2 ∧
      let sMid := nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0)
                    (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) sIn a2i
      sMid < 4 ∧ fibReach k (i0 + 1) a4 a3 c6 e8 e7 fib sMid sOut

def fibTrace (nb i0 a4 a3 c6 e8 e7 fib a2 sIn sOut : Nat) : Prop :=
  match nb with
  | 0 => sIn = sOut ∧ sIn < 4
  | k + 1 =>
    let sMid := nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0)
                  (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) sIn (bitOf a2 i0)
    sMid < 4 ∧ fibTrace k (i0 + 1) a4 a3 c6 e8 e7 fib a2 sMid sOut

def fibSolCountFrom (nb i0 a4 a3 c6 e8 e7 fib sIn sOut : Nat) : Nat :=
  match nb with
  | 0 => if sIn == sOut then 1 else 0
  | k + 1 =>
    let go (a2i : Nat) : Nat :=
      let sMid := nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0)
                    (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) sIn a2i
      if sMid < 4 then fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib sMid sOut else 0
    go 0 + go 1

private theorem nfaStepMask4_get (a4i a3i c6i e8i e7i fi : Nat) (m : Mask4) (t : Nat) (ht : t < 4) :
    m4Get (nfaStepMask4 a4i a3i c6i e8i e7i fi m) t = true ↔
    ∃ s, s < 4 ∧ m4Get m s = true ∧
      ∃ a2i, a2i < 2 ∧ nfaStepBit a4i a3i c6i e8i e7i fi s a2i = t := by
  unfold nfaStepMask4
  have hstep : ∀ (acc : Mask4) (s : Nat),
      (m4Get (if m4Get m s then
          m4Set (m4Set acc (nfaStepBit a4i a3i c6i e8i e7i fi s 0))
                (nfaStepBit a4i a3i c6i e8i e7i fi s 1)
        else acc) t = true) ↔
      (m4Get acc t = true ∨
        (m4Get m s = true ∧ ∃ a2i, a2i < 2 ∧ nfaStepBit a4i a3i c6i e8i e7i fi s a2i = t)) := by
    intro acc s
    split
    · rename_i hm
      rw [m4Get_m4Set _ _ _ ht, m4Get_m4Set _ _ _ ht]
      simp only [Bool.or_eq_true, decide_eq_true_eq, hm, true_and]
      constructor
      · rintro ((hacc | h0) | h1)
        · left; exact hacc
        · right; exact ⟨0, by omega, h0.symm⟩
        · right; exact ⟨1, by omega, h1.symm⟩
      · rintro (hacc | ⟨a2i, ha2, hEq⟩)
        · left; left; exact hacc
        · have : a2i = 0 ∨ a2i = 1 := by omega
          rcases this with rfl | rfl
          · left; right; exact hEq.symm
          · right; exact hEq.symm
    · rename_i hm
      constructor
      · intro h; left; exact h
      · rintro (h | ⟨hm', _⟩)
        · exact h
        · contradiction
  rw [hstep, hstep, hstep, hstep]
  have hempty : m4Get m4Empty t = false := by match t with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  simp only [hempty, Bool.false_eq_true, false_or]
  constructor
  · rintro (((h0 | h1) | h2) | h3)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
  · rintro ⟨s, hs, h⟩
    match s with
    | 0 => left; left; left; exact h
    | 1 => left; left; right; exact h
    | 2 => left; right; exact h
    | 3 => right; exact h

theorem nfaRunBits_iff_fibReach (nb i0 a4 a3 c6 e8 e7 fib : Nat) (m : Mask4) (sOut : Nat)
    (hs : sOut < 4) :
    m4Get (nfaRunBits nb i0 a4 a3 c6 e8 e7 fib m) sOut = true ↔
    ∃ sIn, sIn < 4 ∧ m4Get m sIn = true ∧ fibReach nb i0 a4 a3 c6 e8 e7 fib sIn sOut := by
  induction nb generalizing i0 m with
  | zero =>
    simp only [nfaRunBits, fibReach]
    constructor
    · intro h; exact ⟨sOut, hs, h, rfl, hs⟩
    · rintro ⟨sIn, _, h, rfl, _⟩; exact h
  | succ k ih =>
    simp only [nfaRunBits]
    by_cases hne : m4NonEmpty m = true
    · simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨sMid, hsm, hget, hreach⟩
        rw [nfaStepMask4_get _ _ _ _ _ _ _ _ hsm] at hget
        rcases hget with ⟨sIn, hsi, hm, a2i, ha2, heq⟩
        refine ⟨sIn, hsi, hm, a2i, ha2, ?_⟩
        simpa [heq] using And.intro hsm hreach
      · rintro ⟨sIn, hsi, hm, a2i, ha2, hsm, hreach⟩
        refine ⟨_, hsm, ?_, hreach⟩
        rw [nfaStepMask4_get _ _ _ _ _ _ _ _ hsm]
        exact ⟨sIn, hsi, hm, a2i, ha2, rfl⟩
    · have hf : m4NonEmpty m = false := by cases h : m4NonEmpty m <;> simp_all
      simp only [hf, Bool.not_false, ↓reduceIte]
      have hempty : m4Get m4Empty sOut = false := by
        match sOut with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      simp only [hempty, Bool.false_eq_true, false_iff]
      rintro ⟨sIn, hsi, hm, _⟩
      exact hne ((m4NonEmpty_iff m).2 ⟨sIn, hsi, hm⟩)

#print axioms nfaRunBits_iff_fibReach

private theorem ofNat32_testBit (x i : Nat) (hi : i < 32) :
    (BitVec.ofNat 32 x).toNat.testBit i = x.testBit i := by
  rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  simp [hi]

private theorem maj32_bit_eq (a b c : Nat) (i : Nat) (hi : i < 32) :
    bitOf (maj32 (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 c)).toNat i =
    (bitOf a i + bitOf b i + bitOf c i) / 2 := by
  have htb : (maj32 (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 c)).toNat.testBit i =
             ((a.testBit i && b.testBit i) ^^ (a.testBit i && c.testBit i) ^^ (b.testBit i && c.testBit i)) := by
    simp only [maj32, BitVec.toNat_xor, BitVec.toNat_and, Nat.testBit_xor, Nat.testBit_and,
               ofNat32_testBit _ i hi]
  have hA : bitOf a i < 2 := Nat.mod_lt _ (by omega)
  have hB : bitOf b i < 2 := Nat.mod_lt _ (by omega)
  have hC : bitOf c i < 2 := Nat.mod_lt _ (by omega)
  have hL : bitOf (maj32 (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 c)).toNat i < 2 :=
    Nat.mod_lt _ (by omega)
  rw [testBit_eq_mod2, testBit_eq_mod2, testBit_eq_mod2, testBit_eq_mod2] at htb
  change decide (bitOf _ i = 1) = _ at htb
  have hA' : bitOf a i = 0 ∨ bitOf a i = 1 := by omega
  have hB' : bitOf b i = 0 ∨ bitOf b i = 1 := by omega
  have hC' : bitOf c i = 0 ∨ bitOf c i = 1 := by omega
  have hL' : bitOf (maj32 (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 c)).toNat i = 0 ∨
             bitOf (maj32 (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 c)).toNat i = 1 := by omega
  unfold bitOf at htb hA' hB' hC' hL' ⊢
  rcases hA' with ha | ha <;> rcases hB' with hb | hb <;> rcases hC' with hc | hc <;>
  rcases hL' with hl | hl <;> simp_all

private theorem ch32_bit_eq (x y z : Nat) (i : Nat) (hi : i < 32) :
    bitOf (ch32 (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z)).toNat i =
    (if bitOf x i == 1 then bitOf y i else bitOf z i) := by
  have hnot : (~~~(BitVec.ofNat 32 x)).toNat.testBit i = !x.testBit i := by
    have h1 : (~~~(BitVec.ofNat 32 x)).getLsbD i = !(BitVec.ofNat 32 x).getLsbD i := by
      simp [hi]
    change (~~~(BitVec.ofNat 32 x)).toNat.testBit i = !(BitVec.ofNat 32 x).toNat.testBit i at h1
    rw [ofNat32_testBit x i hi] at h1
    exact h1
  have htb : (ch32 (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z)).toNat.testBit i =
             ((x.testBit i && y.testBit i) ^^ ((!x.testBit i) && z.testBit i)) := by
    simp only [ch32, BitVec.toNat_xor, BitVec.toNat_and, Nat.testBit_xor, Nat.testBit_and,
               ofNat32_testBit _ i hi, hnot]
  have hX : bitOf x i = 0 ∨ bitOf x i = 1 := by
    have := Nat.mod_lt (x / 2^i) (by omega : 0 < 2); unfold bitOf; omega
  have hY : bitOf y i = 0 ∨ bitOf y i = 1 := by
    have := Nat.mod_lt (y / 2^i) (by omega : 0 < 2); unfold bitOf; omega
  have hZ : bitOf z i = 0 ∨ bitOf z i = 1 := by
    have := Nat.mod_lt (z / 2^i) (by omega : 0 < 2); unfold bitOf; omega
  have hL : bitOf (ch32 (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z)).toNat i = 0 ∨
            bitOf (ch32 (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z)).toNat i = 1 := by
    have := Nat.mod_lt ((ch32 (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z)).toNat / 2^i) (by omega : 0 < 2)
    unfold bitOf; omega
  rw [testBit_eq_mod2, testBit_eq_mod2, testBit_eq_mod2, testBit_eq_mod2] at htb
  unfold bitOf at hX hY hZ hL ⊢
  rcases hX with hx | hx <;> rcases hY with hy | hy <;> rcases hZ with hz | hz <;>
  rcases hL with hl | hl <;> simp_all

private theorem bitOf_eq_of_testBit_eq (x y i : Nat) (h : x.testBit i = y.testBit i) :
    bitOf x i = bitOf y i := by
  rw [testBit_eq_mod2, testBit_eq_mod2] at h
  have hx : bitOf x i < 2 := Nat.mod_lt _ (by omega)
  have hy : bitOf y i < 2 := Nat.mod_lt _ (by omega)
  unfold bitOf at hx hy ⊢
  by_cases h1 : (x / 2^i) % 2 = 1
  · have ht : decide ((x / 2^i) % 2 = 1) = true := decide_eq_true h1
    rw [ht] at h
    have h2 : (y / 2^i) % 2 = 1 := of_decide_eq_true h.symm
    omega
  · have hf : decide ((x / 2^i) % 2 = 1) = false := decide_eq_false h1
    rw [hf] at h
    have h2 : (y / 2^i) % 2 ≠ 1 := of_decide_eq_false h.symm
    omega

private theorem ch32_mod_eq_of_mod_eq (e8 e7 z1 z2 m : Nat) (hm : m ≤ 32)
    (hz : z1 % 2^m = z2 % 2^m) :
    (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 z1)).toNat % 2^m =
    (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 z2)).toNat % 2^m := by
  have hpow_pos : 0 < 2^m := Nat.two_pow_pos m
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < m
  · have hi32 : i < 32 := by omega
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        decide_eq_true hi, Bool.true_and, Bool.true_and]
    have htb_z : z1.testBit i = z2.testBit i := by
      have h := congrArg (fun n => n.testBit i) hz
      rwa [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
           decide_eq_true hi, Bool.true_and, Bool.true_and] at h
    have hbz : bitOf z1 i = bitOf z2 i := bitOf_eq_of_testBit_eq z1 z2 i htb_z
    have h1 := ch32_bit_eq e8 e7 z1 i hi32
    have h2 := ch32_bit_eq e8 e7 z2 i hi32
    rw [hbz] at h1
    rw [testBit_eq_mod2, testBit_eq_mod2]
    change decide (bitOf _ i = 1) = decide (bitOf _ i = 1)
    rw [h1.trans h2.symm]
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        decide_eq_false hi, Bool.false_and, Bool.false_and]

private theorem fibTrace_snoc (n i0 a4 a3 c6 e8 e7 fib a2 sIn sOut : Nat) (hsIn : sIn < 4) :
    fibTrace (n + 1) i0 a4 a3 c6 e8 e7 fib a2 sIn sOut ↔
    ∃ sMid, fibTrace n i0 a4 a3 c6 e8 e7 fib a2 sIn sMid ∧
      sOut = nfaStepBit (bitOf a4 (i0 + n)) (bitOf a3 (i0 + n)) (bitOf c6 (i0 + n))
               (bitOf e8 (i0 + n)) (bitOf e7 (i0 + n)) (bitOf fib (i0 + n)) sMid (bitOf a2 (i0 + n)) ∧
      sOut < 4 := by
  induction n generalizing i0 sIn with
  | zero =>
    simp only [fibTrace, Nat.add_zero]
    constructor
    · rintro ⟨hsm, rfl, hlt⟩; exact ⟨sIn, ⟨rfl, hsIn⟩, rfl, hlt⟩
    · rintro ⟨sMid, ⟨rfl, _⟩, rfl, hsm⟩; exact ⟨hsm, rfl, hsm⟩
  | succ n ihn =>
    have heq_idx : i0 + 1 + n = i0 + (n + 1) := by omega
    constructor
    · rintro ⟨hsm, htail⟩
      rw [ihn _ _ hsm] at htail
      rcases htail with ⟨sMid, htr, hsout, hlt⟩
      exact ⟨sMid, ⟨hsm, htr⟩, by rwa [heq_idx] at hsout, hlt⟩
    · rintro ⟨sMid, ⟨hsm, htr⟩, hsout, hlt⟩
      refine ⟨hsm, ?_⟩
      rw [ihn _ _ hsm]
      exact ⟨sMid, htr, by rwa [heq_idx], hlt⟩

private theorem fibTrace_arith_step (m : Nat) (hm : m < 32)
    (a4 a3 c6 e8 e7 fib a2 : Nat)
    (hiff_m :
      let e6m := (a2 + c6) % 2^m
      let mjm := (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^m
      let chm := (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6m)).toNat % 2^m
      let sMidE := ((a2 % 2^m + c6 % 2^m) / 2^m) * 2 + (if mjm < chm then 1 else 0)
      fibTrace m 0 a4 a3 c6 e8 e7 fib a2 0 sMidE ↔ (mjm + 2^m - chm) % 2^m = fib % 2^m)
    (huniq_m :
      let e6m := (a2 + c6) % 2^m
      let mjm := (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^m
      let chm := (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6m)).toNat % 2^m
      let sMidE := ((a2 % 2^m + c6 % 2^m) / 2^m) * 2 + (if mjm < chm then 1 else 0)
      ∀ sOut, fibTrace m 0 a4 a3 c6 e8 e7 fib a2 0 sOut → sOut = sMidE) :
    let e6s := (a2 + c6) % 2^(m + 1)
    let mjs := (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^(m + 1)
    let chs := (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6s)).toNat % 2^(m + 1)
    let sEnd := ((a2 % 2^(m + 1) + c6 % 2^(m + 1)) / 2^(m + 1)) * 2 + (if mjs < chs then 1 else 0)
    (fibTrace (m + 1) 0 a4 a3 c6 e8 e7 fib a2 0 sEnd ↔ (mjs + 2^(m + 1) - chs) % 2^(m + 1) = fib % 2^(m + 1)) ∧
    (∀ sOut, fibTrace (m + 1) 0 a4 a3 c6 e8 e7 fib a2 0 sOut → sOut = sEnd) := by
  have hm_le : m ≤ 32 := Nat.le_of_lt hm
  have hpow_pos : 0 < 2^m := Nat.two_pow_pos m
  have hpow_r : 2^(m + 1) = 2^m * 2 := Nat.pow_succ 2 m
  let cy := (a2 % 2^m + c6 % 2^m) / 2^m
  let e6m := (a2 + c6) % 2^m
  let mjm := (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^m
  let chm := (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6m)).toNat % 2^m
  let bw := if mjm < chm then 1 else 0
  let sMidE := cy * 2 + bw
  have hacs := add_carry_step a2 c6 m
  have hcy_lt : cy < 2 := hacs.2.2
  have hbw_lt : bw < 2 := by dsimp only [bw]; split <;> omega
  have hadd_bit : (a2 + c6) % 2^(m + 1) = e6m + 2^m * ((bitOf a2 m + bitOf c6 m + cy) % 2) ∧
      (a2 % 2^(m + 1) + c6 % 2^(m + 1)) / 2^(m + 1) = (bitOf a2 m + bitOf c6 m + cy) / 2 :=
    ⟨add_mod_split_eq a2 c6 m, hacs.2.1⟩
  have he6_mod : ((a2 + c6) % 2^(m + 1)) % 2^m = e6m % 2^m := by
    have hdvd : 2^m ∣ 2^(m + 1) := ⟨2, hpow_r⟩
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod]
  have hch_lo : (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 ((a2 + c6) % 2^(m + 1)))).toNat % 2^m = chm :=
    (ch32_mod_eq_of_mod_eq e8 e7 ((a2 + c6) % 2^(m + 1)) e6m m hm_le he6_mod).trans rfl
  have hch_bit : bitOf (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 ((a2 + c6) % 2^(m + 1)))).toNat m =
      (if bitOf e8 m == 1 then bitOf e7 m else (bitOf a2 m + bitOf c6 m + cy) % 2) := by
    rw [ch32_bit_eq _ _ _ m hm]
    have he6m_bit : bitOf ((a2 + c6) % 2^(m + 1)) m = (bitOf a2 m + bitOf c6 m + cy) % 2 := by
      rw [hadd_bit.1]; unfold bitOf
      have hlt_e6 : e6m < 2^m := Nat.mod_lt _ hpow_pos
      rw [Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlt_e6, Nat.zero_add]; omega
    rw [he6m_bit]
  have hmj_bit : bitOf (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat m =
      (bitOf a4 m + bitOf a3 m + bitOf a2 m) / 2 := maj32_bit_eq a4 a3 a2 m hm
  let mj_bit := (bitOf a4 m + bitOf a3 m + bitOf a2 m) / 2
  let ch_bit := if bitOf e8 m == 1 then bitOf e7 m else (bitOf a2 m + bitOf c6 m + cy) % 2
  have hmj_succ := mod_split_pow (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat m
  have hch_succ := mod_split_pow (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 ((a2 + c6) % 2^(m + 1)))).toNat m
  rw [hmj_bit] at hmj_succ; rw [hch_lo, hch_bit] at hch_succ
  have hmj_lt : mjm < 2^m := Nat.mod_lt _ hpow_pos
  have hch_lt : chm < 2^m := Nat.mod_lt _ hpow_pos
  have hmj_b_lt : mj_bit < 2 := by
    have := Nat.mod_lt (a4 / 2^m) (by omega : 0 < 2)
    have := Nat.mod_lt (a3 / 2^m) (by omega : 0 < 2)
    have := Nat.mod_lt (a2 / 2^m) (by omega : 0 < 2)
    dsimp only [mj_bit]; unfold bitOf; omega
  have hch_b_lt : ch_bit < 2 := by
    have := Nat.mod_lt (e7 / 2^m) (by omega : 0 < 2)
    have := Nat.mod_lt (bitOf a2 m + bitOf c6 m + cy) (by omega : 0 < 2)
    dsimp only [ch_bit]; split <;> (unfold bitOf; omega)
  have hsEnd_eq : ((a2 % 2^(m + 1) + c6 % 2^(m + 1)) / 2^(m + 1)) * 2 +
      (if (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^(m + 1) <
          (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 ((a2 + c6) % 2^(m + 1)))).toNat % 2^(m + 1)
       then 1 else 0) =
      ((bitOf a2 m + bitOf c6 m + cy) / 2) * 2 + (if mj_bit < ch_bit + bw then 1 else 0) := by
    rw [hadd_bit.2, hmj_succ, hch_succ]
    congr 1
    have hlt_eq : (mjm + 2^m * mj_bit < chm + 2^m * ch_bit) ↔ (mj_bit < ch_bit + bw) := by
      have hb0 : mj_bit = 0 ∨ mj_bit = 1 := by omega
      have hc0 : ch_bit = 0 ∨ ch_bit = 1 := by omega
      by_cases hbw : mjm < chm
      · have hbw1 : bw = 1 := by simp only [bw, hbw, ↓reduceIte]
        rw [hbw1]
        rcases hb0 with hb0 | hb0 <;> rcases hc0 with hc0 | hc0 <;>
          simp only [hb0, hc0, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega
      · have hbw0 : bw = 0 := by simp only [bw, hbw, ↓reduceIte]
        rw [hbw0]
        rcases hb0 with hb0 | hb0 <;> rcases hc0 with hc0 | hc0 <;>
          simp only [hb0, hc0, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega
    have hgoal_eq : (if (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^m +
        2^m * ((bitOf a4 m + bitOf a3 m + bitOf a2 m) / 2) <
        chm + 2^m * (if (bitOf e8 m == 1) = true then bitOf e7 m else (bitOf a2 m + bitOf c6 m + cy) % 2)
        then 1 else 0) = (if mj_bit < ch_bit + bw then 1 else 0) := by
      change (if mjm + 2^m * mj_bit < chm + 2^m * ch_bit then 1 else 0) = _
      simp only [hlt_eq]
    exact hgoal_eq
  have hcyo_lt : (bitOf a2 m + bitOf c6 m + cy) / 2 < 2 := by
    have := Nat.mod_lt (a2 / 2^m) (by omega : 0 < 2)
    have := Nat.mod_lt (c6 / 2^m) (by omega : 0 < 2)
    unfold bitOf; omega
  have hstep_iff : ∀ sOut,
      (sOut = nfaStepBit (bitOf a4 m) (bitOf a3 m) (bitOf c6 m) (bitOf e8 m) (bitOf e7 m) (bitOf fib m) sMidE (bitOf a2 m) ∧
       sOut < 4) ↔
      (sOut = ((bitOf a2 m + bitOf c6 m + cy) / 2) * 2 + (if mj_bit < ch_bit + bw then 1 else 0) ∧
       (mj_bit + 2 - ch_bit - bw) % 2 = bitOf fib m) := by
    intro sOut
    have hstep_eq : nfaStepBit (bitOf a4 m) (bitOf a3 m) (bitOf c6 m) (bitOf e8 m) (bitOf e7 m) (bitOf fib m) sMidE (bitOf a2 m) =
        if ((mj_bit + 2 - ch_bit - bw) % 2 == bitOf fib m) then
          ((bitOf a2 m + bitOf c6 m + cy) / 2) * 2 + (if mj_bit < ch_bit + bw then 1 else 0)
        else 4 := by
      unfold nfaStepBit
      have hcy_div : sMidE / 2 = cy := by dsimp only [sMidE]; omega
      have hbw_mod : sMidE % 2 = bw := by dsimp only [sMidE]; omega
      rw [hcy_div, hbw_mod]
    rw [hstep_eq]
    by_cases hdiff : ((mj_bit + 2 - ch_bit - bw) % 2 == bitOf fib m) = true
    · simp only [hdiff, ↓reduceIte]
      have hdeq : (mj_bit + 2 - ch_bit - bw) % 2 = bitOf fib m := eq_of_beq hdiff
      have hlt4 : ((bitOf a2 m + bitOf c6 m + cy) / 2) * 2 + (if mj_bit < ch_bit + bw then 1 else 0) < 4 := by
        split <;> omega
      exact ⟨fun ⟨h1, _⟩ => ⟨h1, hdeq⟩, fun ⟨h1, _⟩ => ⟨h1, h1 ▸ hlt4⟩⟩
    · have hf : ((mj_bit + 2 - ch_bit - bw) % 2 == bitOf fib m) = false := Bool.eq_false_iff.mpr hdiff
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨h1, hlt⟩ => by omega, fun ⟨_, hd⟩ => absurd (beq_iff_eq.mpr hd) hdiff⟩
  have hbw_eq : (mjm + 2^m - chm) / 2^m = 1 - bw := by
    dsimp only [bw]
    by_cases hlt : mjm < chm
    · simp only [hlt, ↓reduceIte]; exact Nat.div_eq_of_lt (by omega)
    · simp only [hlt, ↓reduceIte]
      have heq : mjm + 2^m - chm = (mjm - chm) + 2^m * 1 := by omega
      rw [heq, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hlo_lt : (mjm + 2^m - chm) % 2^m < 2^m := Nat.mod_lt _ hpow_pos
  have hsum_lo : mjm + 2^m - chm = (mjm + 2^m - chm) % 2^m + 2^m * (1 - bw) := by
    have := (Nat.div_add_mod (mjm + 2^m - chm) (2^m)).symm
    rw [hbw_eq] at this; omega
  have htot : (mjm + 2^m * mj_bit) + 2^(m + 1) - (chm + 2^m * ch_bit) =
      (mjm + 2^m - chm) % 2^m + 2^m * (mj_bit + 2 - ch_bit - bw) := by
    have hstep_sub : (mjm + 2^m * mj_bit) + 2^(m + 1) - (chm + 2^m * ch_bit) =
        (mjm + 2^m - chm) + 2^m * (mj_bit + 1 - ch_bit) := by
      have h1 : chm ≤ mjm + 2^m := by omega
      have h2 : ch_bit ≤ mj_bit + 1 := by omega
      have hp2 : 2^(m + 1) = 2^m + 2^m := by rw [Nat.pow_succ, Nat.mul_two]
      have hm1 : 2^m * (mj_bit + 1 - ch_bit) + 2^m * ch_bit = 2^m * mj_bit + 2^m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h2, Nat.mul_add, Nat.mul_one]
      omega
    have hcombine : 2^m * (1 - bw) + 2^m * (mj_bit + 1 - ch_bit) =
        2^m * (mj_bit + 2 - ch_bit - bw) := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [hstep_sub]
    have hleft := congrArg (· + 2^m * (mj_bit + 1 - ch_bit)) hsum_lo
    rw [hleft, Nat.add_assoc, hcombine]
  have hd_dm := (Nat.div_add_mod (mj_bit + 2 - ch_bit - bw) 2).symm
  have hd_lt : (mj_bit + 2 - ch_bit - bw) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hf_lt : fib % 2^m < 2^m := Nat.mod_lt _ hpow_pos
  have hfb_lt : bitOf fib m < 2 := Nat.mod_lt _ (by omega)
  have hrw_lo : (mjm + 2^m - chm) % 2^m + 2^m * (mj_bit + 2 - ch_bit - bw) =
      ((mjm + 2^m - chm) % 2^m + 2^m * ((mj_bit + 2 - ch_bit - bw) % 2)) +
      2^m * 2 * ((mj_bit + 2 - ch_bit - bw) / 2) := by
    have ha := congrArg (2^m * ·) hd_dm
    rw [ha, Nat.mul_add, ← Nat.mul_assoc]; omega
  have hlt_lhs : (mjm + 2^m - chm) % 2^m + 2^m * ((mj_bit + 2 - ch_bit - bw) % 2) < 2^m * 2 := by
    have : 2^m * ((mj_bit + 2 - ch_bit - bw) % 2) ≤ 2^m * 1 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at this; omega
  have hlt_rhs : fib % 2^m + 2^m * bitOf fib m < 2^m * 2 := by
    have : 2^m * bitOf fib m ≤ 2^m * 1 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at this; omega
  dsimp only
  constructor
  · rw [hsEnd_eq]
    constructor
    · intro htr
      rw [fibTrace_snoc m 0 a4 a3 c6 e8 e7 fib a2 0 _ (by omega)] at htr
      rcases htr with ⟨sMid, htr_m, hsout_eq, hsout_lt⟩
      have hsm : sMid = sMidE := huniq_m sMid htr_m
      subst hsm
      rw [Nat.zero_add] at hsout_eq
      have hmod_m : (mjm + 2^m - chm) % 2^m = fib % 2^m := hiff_m.1 htr_m
      have hd_eq : (mj_bit + 2 - ch_bit - bw) % 2 = bitOf fib m := ((hstep_iff _).1 ⟨hsout_eq, hsout_lt⟩).2
      rw [hmj_succ, hch_succ, mod_split_pow fib m]
      change ((mjm + 2^m * mj_bit) + 2^(m + 1) - (chm + 2^m * ch_bit)) % 2^(m + 1) = _
      rw [htot, hrw_lo, hpow_r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_lhs, hmod_m, hd_eq]
    · intro hmod_succ
      rw [hmj_succ, hch_succ, mod_split_pow fib m] at hmod_succ
      change ((mjm + 2^m * mj_bit) + 2^(m + 1) - (chm + 2^m * ch_bit)) % 2^(m + 1) = _ at hmod_succ
      rw [htot, hrw_lo, hpow_r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_lhs] at hmod_succ
      have hlo_eq : (mjm + 2^m - chm) % 2^m = fib % 2^m := by
        have := congrArg (fun z => z % 2^m) hmod_succ
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf_lt] at this
        exact this
      have hd_eq : (mj_bit + 2 - ch_bit - bw) % 2 = bitOf fib m := by
        have := congrArg (fun z => z / 2^m) hmod_succ
        rw [Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, Nat.zero_add,
            Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hf_lt, Nat.zero_add] at this
        exact this
      rw [fibTrace_snoc m 0 a4 a3 c6 e8 e7 fib a2 0 _ (by omega)]
      refine ⟨sMidE, hiff_m.2 hlo_eq, ?_⟩
      rw [Nat.zero_add]
      exact (hstep_iff _).2 ⟨rfl, hd_eq⟩
  · intro sOut htr
    rw [hsEnd_eq]
    rw [fibTrace_snoc m 0 a4 a3 c6 e8 e7 fib a2 0 _ (by omega)] at htr
    rcases htr with ⟨sMid, htr_m, hsout_eq, hsout_lt⟩
    have hsm : sMid = sMidE := huniq_m sMid htr_m
    subst hsm
    rw [Nat.zero_add] at hsout_eq
    exact ((hstep_iff sOut).1 ⟨hsout_eq, hsout_lt⟩).1

private theorem fibTrace_arith (nb : Nat) (hnb : nb ≤ 32) (a4 a3 c6 e8 e7 fib a2 : Nat) :
    (∃ sOut, sOut < 4 ∧ fibTrace nb 0 a4 a3 c6 e8 e7 fib a2 0 sOut) ↔
    let e6 := (a2 + c6) % 2^nb
    let mj := (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^nb
    let ch := (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6)).toNat % 2^nb
    (mj + 2^nb - ch) % 2^nb = fib % 2^nb := by
  have hboth : ∀ m (hm : m ≤ 32),
      let e6m := (a2 + c6) % 2^m
      let mjm := (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^m
      let chm := (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6m)).toNat % 2^m
      let sEnd := ((a2 % 2^m + c6 % 2^m) / 2^m) * 2 + (if mjm < chm then 1 else 0)
      (fibTrace m 0 a4 a3 c6 e8 e7 fib a2 0 sEnd ↔ (mjm + 2^m - chm) % 2^m = fib % 2^m) ∧
      (∀ sOut, fibTrace m 0 a4 a3 c6 e8 e7 fib a2 0 sOut → sOut = sEnd) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [fibTrace, Nat.pow_zero, Nat.mod_one, Nat.add_zero, Nat.zero_div, Nat.zero_mul,
                 Nat.lt_irrefl, ↓reduceIte, true_and]
      constructor
      · exact ⟨fun _ => trivial, fun _ => by omega⟩
      · intro sOut h; exact h.1.symm
    | succ m ihm =>
      intro hm
      rcases ihm (by omega) with ⟨hiff_m, huniq_m⟩
      exact fibTrace_arith_step m (by omega) a4 a3 c6 e8 e7 fib a2 hiff_m huniq_m
  rcases hboth nb hnb with ⟨hiff, huniq⟩
  constructor
  · rintro ⟨sOut, _, htr⟩
    have hEq := huniq sOut htr
    subst hEq
    exact hiff.1 htr
  · intro hmod
    have htr := hiff.2 hmod
    refine ⟨_, ?_, htr⟩
    have hpos : 0 < 2^nb := Nat.two_pow_pos nb
    have h1 : a2 % 2^nb < 2^nb := Nat.mod_lt a2 hpos
    have h2 : c6 % 2^nb < 2^nb := Nat.mod_lt c6 hpos
    have hcy : (a2 % 2^nb + c6 % 2^nb) / 2^nb < 2 := Nat.div_lt_of_lt_mul (by omega)
    split <;> omega

private theorem fibReach_iff_exists_fibTrace (nb i0 a4 a3 c6 e8 e7 fib sIn sOut : Nat) :
    fibReach nb i0 a4 a3 c6 e8 e7 fib sIn sOut ↔
    ∃ a2, fibTrace nb i0 a4 a3 c6 e8 e7 fib a2 sIn sOut := by
  induction nb generalizing i0 sIn with
  | zero => simp [fibReach, fibTrace]
  | succ k ih =>
    simp only [fibReach, fibTrace]
    constructor
    · rintro ⟨a2i, ha2i, hsm, hreach⟩
      rcases (ih (i0 + 1) _).1 hreach with ⟨a2rest, htr⟩
      let a2 := (a2rest / 2^(i0 + 1)) * 2^(i0 + 1) + a2i * 2^i0
      have hbi0 : bitOf a2 i0 = a2i := by
        unfold bitOf
        have hpow : 2^(i0 + 1) = 2 * 2^i0 := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpos : 0 < 2^i0 := Nat.two_pow_pos i0
        have ha2 : a2 = 2^i0 * (a2i + 2 * (a2rest / 2^(i0 + 1))) := by
          change (a2rest / 2^(i0 + 1)) * 2^(i0 + 1) + a2i * 2^i0 = _
          rw [hpow, Nat.mul_add]
          ac_rfl
        rw [ha2, Nat.mul_div_right _ hpos, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2i]
      have hhigher : ∀ m j, i0 + 1 ≤ j →
          (∀ s1 s2, fibTrace m j a4 a3 c6 e8 e7 fib a2rest s1 s2 →
                    fibTrace m j a4 a3 c6 e8 e7 fib a2 s1 s2) := by
        intro m
        induction m with
        | zero => intro _ _ _ _ h; exact h
        | succ m ihm =>
          intro j hj s1 s2 h
          simp only [fibTrace] at h ⊢
          have hbj : bitOf a2 j = bitOf a2rest j := by
            unfold bitOf
            have hpow : 2^j = 2^(i0 + 1) * 2^(j - (i0 + 1)) := by
              rw [← Nat.pow_add]; congr 1; omega
            have hpos1 : 0 < 2^(i0 + 1) := Nat.two_pow_pos (i0 + 1)
            have hlo : a2i * 2^i0 < 2^(i0 + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm a2i (2^i0)]
              exact Nat.mul_lt_mul_of_pos_left ha2i (Nat.two_pow_pos i0)
            have hd1 : a2 / 2^(i0 + 1) = a2rest / 2^(i0 + 1) := by
              dsimp [a2]
              rw [Nat.add_comm, Nat.mul_comm (a2rest / 2^(i0 + 1)) (2^(i0 + 1)),
                  Nat.add_mul_div_left _ _ hpos1, Nat.div_eq_of_lt hlo, Nat.zero_add]
            rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hd1]
          rw [hbj]
          exact ⟨h.1, ihm (j + 1) (by omega) _ _ h.2⟩
      refine ⟨a2, ?_⟩
      rw [hbi0]
      exact ⟨hsm, hhigher k (i0 + 1) (by omega) _ _ htr⟩
    · rintro ⟨a2, hsm, htr⟩
      refine ⟨bitOf a2 i0, Nat.mod_lt _ (by omega), hsm, ?_⟩
      exact (ih (i0 + 1) _).2 ⟨a2, htr⟩

theorem nfaRunBits_iff_exists_a2 (nb : Nat) (hnb : nb ≤ 32) (a4 a3 c6 e8 e7 fib : Nat) :
    m4NonEmpty (nfaRunBits nb 0 a4 a3 c6 e8 e7 fib m4Init0) = true ↔
    ∃ a2,
      let e6 := (a2 + c6) % 2^nb
      let mj := (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^nb
      let ch := (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6)).toNat % 2^nb
      (mj + 2^nb - ch) % 2^nb = fib % 2^nb := by
  rw [m4NonEmpty_iff]
  constructor
  · rintro ⟨sOut, hs, hget⟩
    rw [nfaRunBits_iff_fibReach _ _ _ _ _ _ _ _ _ _ hs] at hget
    rcases hget with ⟨sIn, hsi, hinit, hreach⟩
    have hs0 : sIn = 0 := by
      match sIn with
      | 0 => rfl
      | 1 => simp [m4Get, m4Init0] at hinit
      | 2 => simp [m4Get, m4Init0] at hinit
      | 3 => simp [m4Get, m4Init0] at hinit
    subst hs0
    rcases (fibReach_iff_exists_fibTrace _ _ _ _ _ _ _ _ _ _).1 hreach with ⟨a2, htr⟩
    exact ⟨a2, (fibTrace_arith nb hnb a4 a3 c6 e8 e7 fib a2).1 ⟨sOut, hs, htr⟩⟩
  · rintro ⟨a2, hmod⟩
    rcases (fibTrace_arith nb hnb a4 a3 c6 e8 e7 fib a2).2 hmod with ⟨sOut, hs, htr⟩
    refine ⟨sOut, hs, ?_⟩
    rw [nfaRunBits_iff_fibReach _ _ _ _ _ _ _ _ _ _ hs]
    exact ⟨0, by omega, rfl, (fibReach_iff_exists_fibTrace _ _ _ _ _ _ _ _ _ _).2 ⟨a2, htr⟩⟩

#print axioms nfaRunBits_iff_exists_a2

private theorem nfaCountStep_get (a4i a3i c6i e8i e7i fi : Nat) (v : Vec4) (t : Nat) (ht : t < 4) :
    v4Get (nfaCountStep a4i a3i c6i e8i e7i fi v) t =
    (let f s :=
       let cs := v4Get v s
       (if nfaStepBit a4i a3i c6i e8i e7i fi s 0 = t then cs else 0) +
       (if nfaStepBit a4i a3i c6i e8i e7i fi s 1 = t then cs else 0)
     f 0 + f 1 + f 2 + f 3) := by
  unfold nfaCountStep
  have hstep : ∀ (acc : Vec4) (s : Nat),
      v4Get (if v4Get v s == 0 then acc
             else v4AddAt (v4AddAt acc (nfaStepBit a4i a3i c6i e8i e7i fi s 0) (v4Get v s))
                          (nfaStepBit a4i a3i c6i e8i e7i fi s 1) (v4Get v s)) t =
      v4Get acc t +
      (if nfaStepBit a4i a3i c6i e8i e7i fi s 0 = t then v4Get v s else 0) +
      (if nfaStepBit a4i a3i c6i e8i e7i fi s 1 = t then v4Get v s else 0) := by
    intro acc s
    split
    · rename_i hz
      have h0 : v4Get v s = 0 := by simpa using hz
      simp [h0]
    · rw [v4Get_v4AddAt _ _ _ _ ht, v4Get_v4AddAt _ _ _ _ ht]
      simp [eq_comm]
  rw [hstep, hstep, hstep, hstep]
  have hv0 : v4Get v4Zero t = 0 := by match t with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  rw [hv0]
  dsimp only
  omega

def nfaCountFromState (nb i0 a4 a3 c6 e8 e7 fib s : Nat) : Vec4 :=
  nfaCountBits nb i0 a4 a3 c6 e8 e7 fib (v4AddAt v4Zero s 1)

private theorem nfaCountStep_add (a4i a3i c6i e8i e7i fi : Nat) (u w : Vec4) :
    nfaCountStep a4i a3i c6i e8i e7i fi (v4Add u w) =
    v4Add (nfaCountStep a4i a3i c6i e8i e7i fi u) (nfaCountStep a4i a3i c6i e8i e7i fi w) := by
  have hite_add : ∀ (p : Prop) [Decidable p] a b,
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    intro p _ a b; split <;> simp
  have heq : ∀ t, t < 4 →
      v4Get (nfaCountStep a4i a3i c6i e8i e7i fi (v4Add u w)) t =
      v4Get (v4Add (nfaCountStep a4i a3i c6i e8i e7i fi u) (nfaCountStep a4i a3i c6i e8i e7i fi w)) t := by
    intro t ht
    rw [v4Get_v4Add _ _ t ht, nfaCountStep_get _ _ _ _ _ _ _ t ht,
        nfaCountStep_get _ _ _ _ _ _ _ t ht, nfaCountStep_get _ _ _ _ _ _ _ t ht]
    dsimp only
    simp only [v4Get_v4Add _ _ 0 (by omega), v4Get_v4Add _ _ 1 (by omega),
               v4Get_v4Add _ _ 2 (by omega), v4Get_v4Add _ _ 3 (by omega), hite_add]
    ac_rfl
  rcases h1 : nfaCountStep a4i a3i c6i e8i e7i fi (v4Add u w) with ⟨a0, a1, a2, a3⟩
  rcases h2 : v4Add (nfaCountStep a4i a3i c6i e8i e7i fi u) (nfaCountStep a4i a3i c6i e8i e7i fi w) with ⟨b0, b1, b2, b3⟩
  have e0 := heq 0 (by omega); have e1 := heq 1 (by omega); have e2 := heq 2 (by omega); have e3 := heq 3 (by omega)
  rw [h1, h2] at e0 e1 e2 e3
  simp [v4Get] at e0 e1 e2 e3
  subst e0 e1 e2 e3; rfl

private theorem nfaCountBits_add (nb i0 a4 a3 c6 e8 e7 fib : Nat) (u w : Vec4) :
    nfaCountBits nb i0 a4 a3 c6 e8 e7 fib (v4Add u w) =
    v4Add (nfaCountBits nb i0 a4 a3 c6 e8 e7 fib u) (nfaCountBits nb i0 a4 a3 c6 e8 e7 fib w) := by
  induction nb generalizing i0 u w with
  | zero => rfl
  | succ k ih => simp only [nfaCountBits, nfaCountStep_add, ih]

private theorem nfaCountStep_scale (a4i a3i c6i e8i e7i fi k : Nat) (v : Vec4) :
    nfaCountStep a4i a3i c6i e8i e7i fi (v4Scale k v) =
    v4Scale k (nfaCountStep a4i a3i c6i e8i e7i fi v) := by
  have hgetS : ∀ (w : Vec4) t, t < 4 → v4Get (v4Scale k w) t = k * v4Get w t := by
    intro w t ht; match t with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have hmul_ite : ∀ (p : Prop) [Decidable p] a, k * (if p then a else 0) = if p then k * a else 0 := by
    intro p _ a; split <;> simp [Nat.mul_zero]
  have heq : ∀ t, t < 4 →
      v4Get (nfaCountStep a4i a3i c6i e8i e7i fi (v4Scale k v)) t =
      v4Get (v4Scale k (nfaCountStep a4i a3i c6i e8i e7i fi v)) t := by
    intro t ht
    rw [hgetS _ t ht, nfaCountStep_get _ _ _ _ _ _ _ t ht, nfaCountStep_get _ _ _ _ _ _ _ t ht]
    dsimp only
    simp only [hgetS _ 0 (by omega), hgetS _ 1 (by omega), hgetS _ 2 (by omega), hgetS _ 3 (by omega),
               Nat.mul_add, hmul_ite]
  rcases h1 : nfaCountStep a4i a3i c6i e8i e7i fi (v4Scale k v) with ⟨a0, a1, a2, a3⟩
  rcases h2 : v4Scale k (nfaCountStep a4i a3i c6i e8i e7i fi v) with ⟨b0, b1, b2, b3⟩
  have e0 := heq 0 (by omega); have e1 := heq 1 (by omega); have e2 := heq 2 (by omega); have e3 := heq 3 (by omega)
  rw [h1, h2] at e0 e1 e2 e3
  simp [v4Get] at e0 e1 e2 e3
  subst e0 e1 e2 e3; rfl

private theorem nfaCountBits_scale (nb i0 a4 a3 c6 e8 e7 fib k : Nat) (v : Vec4) :
    nfaCountBits nb i0 a4 a3 c6 e8 e7 fib (v4Scale k v) =
    v4Scale k (nfaCountBits nb i0 a4 a3 c6 e8 e7 fib v) := by
  induction nb generalizing i0 v with
  | zero => rfl
  | succ k ih => simp only [nfaCountBits, nfaCountStep_scale, ih]

theorem nfaCountBits_linear (nb i0 a4 a3 c6 e8 e7 fib : Nat) (v : Vec4) :
    nfaCountBits nb i0 a4 a3 c6 e8 e7 fib v =
    v4Add (v4Scale v.1 (nfaCountFromState nb i0 a4 a3 c6 e8 e7 fib 0))
      (v4Add (v4Scale v.2.1 (nfaCountFromState nb i0 a4 a3 c6 e8 e7 fib 1))
        (v4Add (v4Scale v.2.2.1 (nfaCountFromState nb i0 a4 a3 c6 e8 e7 fib 2))
               (v4Scale v.2.2.2 (nfaCountFromState nb i0 a4 a3 c6 e8 e7 fib 3)))) := by
  have hv : v = v4Add (v4Scale v.1 (v4AddAt v4Zero 0 1))
                  (v4Add (v4Scale v.2.1 (v4AddAt v4Zero 1 1))
                    (v4Add (v4Scale v.2.2.1 (v4AddAt v4Zero 2 1))
                           (v4Scale v.2.2.2 (v4AddAt v4Zero 3 1)))) := by
    rcases v with ⟨c0, c1, c2, c3⟩
    simp [v4Add, v4Scale, v4AddAt, v4Zero]
  conv => lhs; rw [hv]
  simp only [nfaCountBits_add, nfaCountBits_scale, nfaCountFromState]

#print axioms nfaCountBits_linear

theorem nfaCountBits_split (k1 k2 i0 a4 a3 c6 e8 e7 fib : Nat) (v : Vec4) :
    nfaCountBits (k1 + k2) i0 a4 a3 c6 e8 e7 fib v =
    nfaCountBits k2 (i0 + k1) a4 a3 c6 e8 e7 fib (nfaCountBits k1 i0 a4 a3 c6 e8 e7 fib v) := by
  induction k1 generalizing i0 v with
  | zero => simp [nfaCountBits]
  | succ k1 ih =>
    have hadd : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [hadd]
    simp only [nfaCountBits]
    rw [ih (i0 + 1)]
    congr 1; omega

#print axioms nfaCountBits_split

theorem nfaCountBits_eq_solCount (nb i0 a4 a3 c6 e8 e7 fib : Nat) (v : Vec4) (t : Nat) (ht : t < 4) :
    v4Get (nfaCountBits nb i0 a4 a3 c6 e8 e7 fib v) t =
    v.1 * fibSolCountFrom nb i0 a4 a3 c6 e8 e7 fib 0 t +
    v.2.1 * fibSolCountFrom nb i0 a4 a3 c6 e8 e7 fib 1 t +
    v.2.2.1 * fibSolCountFrom nb i0 a4 a3 c6 e8 e7 fib 2 t +
    v.2.2.2 * fibSolCountFrom nb i0 a4 a3 c6 e8 e7 fib 3 t := by
  induction nb generalizing i0 v with
  | zero =>
    match t with
    | 0 => simp [nfaCountBits, fibSolCountFrom, v4Get]
    | 1 => simp [nfaCountBits, fibSolCountFrom, v4Get]
    | 2 => simp [nfaCountBits, fibSolCountFrom, v4Get]
    | 3 => simp [nfaCountBits, fibSolCountFrom, v4Get]
  | succ k ih =>
    simp only [nfaCountBits]
    rw [ih (i0 + 1)]
    have hstep := nfaCountStep_get (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0)
                    (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) v
    have h0 := hstep 0 (by omega)
    have h1 := hstep 1 (by omega)
    have h2 := hstep 2 (by omega)
    have h3 := hstep 3 (by omega)
    have heq_f : ∀ s,
        v4Get v s * fibSolCountFrom (k + 1) i0 a4 a3 c6 e8 e7 fib s t =
        (if nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0) (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) s 0 = 0 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 0 t +
        (if nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0) (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) s 0 = 1 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 1 t +
        (if nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0) (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) s 0 = 2 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 2 t +
        (if nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0) (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) s 0 = 3 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 3 t +
        ((if nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0) (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) s 1 = 0 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 0 t +
         (if nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0) (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) s 1 = 1 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 1 t +
         (if nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0) (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) s 1 = 2 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 2 t +
         (if nfaStepBit (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0) (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) s 1 = 3 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 3 t) := by
      intro s
      simp only [fibSolCountFrom, Nat.mul_add]
      have hbranch : ∀ x,
          v4Get v s * (if x < 4 then fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib x t else 0) =
          (if x = 0 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 0 t +
          (if x = 1 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 1 t +
          (if x = 2 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 2 t +
          (if x = 3 then v4Get v s else 0) * fibSolCountFrom k (i0 + 1) a4 a3 c6 e8 e7 fib 3 t := by
        intro x
        match x with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | 3 => simp
        | n + 4 =>
          have hlt : ¬(n + 4 < 4) := by omega
          simp [hlt]
      rw [hbranch, hbranch]
    have e0 := heq_f 0; have e1 := heq_f 1; have e2 := heq_f 2; have e3 := heq_f 3
    simp only [v4Get] at h0 h1 h2 h3 e0 e1 e2 e3
    rw [h0, h1, h2, h3, e0, e1, e2, e3]
    simp only [Nat.add_mul]
    ac_rfl

#print axioms nfaCountBits_eq_solCount

def packW0 (u : Nat) : Nat :=
  (u % 8) + (((u / 8) % 2) + (((u / 16) % 2) + (((u / 32) % 2) + ((u / 64) % 2) * 4) * 4) * 4) * 16

def packW1 (u : Nat) : Nat :=
  (u % 4) + (1 + (((u / 4) % 8) + (1 + ((u / 32) % 8) * 2) * 8) * 2) * 4

def packW2 (u : Nat) : Nat :=
  (u % 16) + (1 + (((u / 16) % 2) + (1 + ((u / 32) % 8) * 2) * 2) * 2) * 16

def valid0Nat (w0 : Nat) : Bool :=
  (andNat 12 0xaa8 w0 == 0) && (andNat 12 0x040 ((0xe1e + 4096 - w0) % 4096) == 0)

def valid1Nat (w1 : Nat) : Bool :=
  (andNat 10 0x044 w1 == 0x044) && (andNat 10 0x17e ((0x070 + 1024 - w1) % 1024) == 0x12c)

def valid2Nat (w2 : Nat) : Bool :=
  (andNat 10 0x050 w2 == 0x050) && (andNat 10 0x044 ((0x08c + 1024 - w2 - 1) % 1024) == 0)

def w0List : List Nat := (List.range 128).map packW0 |>.filter valid0Nat

def w1List : List Nat := (List.range 256).map packW1 |>.filter valid1Nat

def w2List : List Nat := (List.range 256).map packW2 |>.filter valid2Nat

def maj12 (a b c : Nat) : Nat := xorNat 12 (andNat 12 a b) (xorNat 12 (andNat 12 a c) (andNat 12 b c))

def maj10 (a b c : Nat) : Nat := xorNat 10 (andNat 10 a b) (xorNat 10 (andNat 10 a c) (andNat 10 b c))

def chunk0Triple (w0 : Nat) : Nat × Nat × Nat × Nat :=
  let a3_0 := 0xff8 - w0
  let e7_0 := (a3_0 + 0xe26) % 4096
  let m0 := maj12 0xe05 0x19a a3_0
  let c6_0 := (0xc6c + 4096 - m0) % 4096
  let br_c6 := if 0xc6c < m0 then 1 else 0
  (a3_0, e7_0, c6_0, br_c6)

def chunk1Triple (w1 br_c6_12 : Nat) : Nat × Nat × Nat × Nat :=
  let a3_1 := (0x281 + 1024 - w1) % 1024
  let ba22 := if 0x281 < w1 then 1 else 0
  let e7_1 := (a3_1 + 0x1ee + 1) % 1024
  let m1 := maj10 0x2a9 0x142 a3_1
  let c6_1 := (0x0c6 + 1024 - m1 - br_c6_12) % 1024
  (a3_1, e7_1, c6_1, ba22)

private theorem range'_split (s m n : Nat) : List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := by
  simp

private theorem range_128_chunks : List.range 128 =
    List.range' 0 16 ++ List.range' 16 16 ++ List.range' 32 16 ++ List.range' 48 16 ++
    List.range' 64 16 ++ List.range' 80 16 ++ List.range' 96 16 ++ List.range' 112 16 := by
  rw [List.range_eq_range', show (128:Nat) = 64 + 64 from rfl, range'_split,
      show (64:Nat) = 32 + 32 from rfl, range'_split, range'_split,
      show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split, range'_split, range'_split]; simp [List.append_assoc]

private theorem range_256_chunks : List.range 256 =
    (List.range' 0 16 ++ List.range' 16 16 ++ List.range' 32 16 ++ List.range' 48 16) ++
    (List.range' 64 16 ++ List.range' 80 16 ++ List.range' 96 16 ++ List.range' 112 16) ++
    (List.range' 128 16 ++ List.range' 144 16 ++ List.range' 160 16 ++ List.range' 176 16) ++
    (List.range' 192 16 ++ List.range' 208 16 ++ List.range' 224 16 ++ List.range' 240 16) := by
  rw [List.range_eq_range', show (256:Nat) = 128 + 128 from rfl, range'_split,
      show (128:Nat) = 64 + 64 from rfl, range'_split, range'_split,
      show (64:Nat) = 32 + 32 from rfl, range'_split, range'_split, range'_split, range'_split,
      show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split, range'_split, range'_split,
      range'_split, range'_split, range'_split, range'_split]; simp [List.append_assoc]

private def w0Lit : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117, 0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417, 0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]

private theorem w0List_eq : w0List = w0Lit := by
  unfold w0List w0Lit; rw [range_128_chunks]; simp only [List.map_append, List.filter_append]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 0 16)) = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 16 16)) = [] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 32 16)) = [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 48 16)) = [] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 64 16)) = [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 80 16)) = [] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 96 16)) = [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 112 16)) = [] from rfl]
  rfl

private theorem w1List_eq : w1List = [0xc4, 0x144, 0x2c4, 0x344] := by
  unfold w1List; rw [range_256_chunks]; simp only [List.map_append, List.filter_append]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 0 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 16 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 32 16)) = [0xc4] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 48 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 64 16)) = [0x144] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 80 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 96 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 112 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 128 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 144 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 160 16)) = [0x2c4] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 176 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 192 16)) = [0x344] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 208 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 224 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 240 16)) = [] from rfl]
  rfl

private def w2Lit : List Nat := [0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b, 0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb, 0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b, 0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb, 0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b, 0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb, 0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b, 0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]

private theorem w2List_eq : w2List = w2Lit := by
  unfold w2List w2Lit; rw [range_256_chunks]; simp only [List.map_append, List.filter_append]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 0 16)) = [0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 16 16)) = [0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 32 16)) = [0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 48 16)) = [0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 64 16)) = [0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 80 16)) = [0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 96 16)) = [0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 112 16)) = [0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 128 16)) = [0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 144 16)) = [0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 160 16)) = [0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 176 16)) = [0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 192 16)) = [0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 208 16)) = [0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 224 16)) = [0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 240 16)) = [0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb] from rfl]
  rfl

theorem chunk_lists_exact_card :
    w0List.length = 64 ∧
    w1List = [0xc4, 0x144, 0x2c4, 0x344] ∧
    w2List.length = 128 ∧
    w0List.length * w1List.length * w2List.length = 32768 := by
  rw [w0List_eq, w1List_eq, w2List_eq]
  have h0 : w0Lit.length = 64 := by simp only [w0Lit, List.length_cons, List.length_nil]
  have h1 : ([0xc4, 0x144, 0x2c4, 0x344] : List Nat).length = 4 := rfl
  have h2 : w2Lit.length = 128 := by simp only [w2Lit, List.length_cons, List.length_nil]
  rw [h0, h1, h2]; exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms chunk_lists_exact_card

theorem chunk_carries_and_validW11_exact :
    (w0List.all fun w0 =>
      (w0 ≤ 0xff8) &&
      (0xff8 - w0 + 0xe26 ≥ 4096) &&
      (andNat 12 0xaa8 w0 == 0) &&
      (andNat 12 0x040 ((0xe1e + 4096 - w0) % 4096) == 0)) = true ∧
    (w1List.all fun w1 =>
      (w1 == 0xc4 || w1 == 0x144 || w1 == 0x2c4 || w1 == 0x344) &&
      (andNat 10 0x044 w1 == 0x044) &&
      (andNat 10 0x17e ((0x070 + 1024 - w1) % 1024) == 0x12c)) = true ∧
    (w0List.all fun w0 =>
      let (a3_0, _, _, br0) := chunk0Triple w0
      w1List.all fun w1 =>
        let ba22 := if 0x281 < w1 then 1 else 0
        let a3_22 := (0x281 + 1024 - w1) % 1024
        let e7_22 := a3_22 + 0x1ee + 1
        let cy_e7_22 := if e7_22 ≥ 1024 then 1 else 0
        let m1 := maj10 0x2a9 0x142 a3_22
        let br_c6_22 := if 0x0c6 < m1 + br0 then 1 else 0
        (cy_e7_22 == ba22) && (br_c6_22 == 1) && (a3_0 ≤ 0xff8)) = true := by
  rw [w0List_eq, w1List_eq]; decide

#print axioms chunk_carries_and_validW11_exact

theorem dw11_add_eq_xor_xmw11_all32768 :
    (w0List.all fun w0 => (w0 + 0xaa8 < 4096) && (w0 + 0xaa8 == xorNat 12 w0 0xaa8)) = true ∧
    (w1List.all fun w1 => (w1 + 0x3bc ≥ 1024) && (w1 + 0x3bc - 1024 == xorNat 10 w1 0x044)) = true ∧
    (w2List.all fun w2 => ((w2 + 0x3b0) % 1024 == xorNat 10 w2 0x050)) = true ∧
    (0x050 * 2^22 + 0x044 * 2^12 + 0xaa8 = xm_w11.toNat) := by
  rw [w0List_eq, w1List_eq, w2List_eq]; decide

#print axioms dw11_add_eq_xor_xmw11_all32768

theorem chunk_weight_buckets_exact :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0)).length = 16 ∧
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1)).length = 16 ∧
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0)).length = 16 ∧
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1)).length = 16 ∧
    (w1List.filter (fun w1 => bitOf w1 7 == 0)).length = 2 ∧
    (w1List.filter (fun w1 => bitOf w1 7 == 1)).length = 2 ∧
    (w2List.filter (fun w2 => bitOf w2 3 == 0 && bitOf w2 0 == 0)).length = 32 ∧
    (w2List.filter (fun w2 => bitOf w2 3 == 0 && bitOf w2 0 == 1)).length = 32 ∧
    (w2List.filter (fun w2 => bitOf w2 3 == 1 && bitOf w2 0 == 0)).length = 32 ∧
    (w2List.filter (fun w2 => bitOf w2 3 == 1 && bitOf w2 0 == 1)).length = 32 := by
  rw [w0List_eq, w1List_eq, w2List_eq]; decide

#print axioms chunk_weight_buckets_exact

theorem family_32768_exact_mass :
    8192 * 75 + 8192 * 43 + 8192 * 34 + 8192 * 34 = 1523712 ∧
    1523712 * 2 = 32768 * 93 := by
  decide

#print axioms family_32768_exact_mass

theorem classWeight_representatives_exact :
    classWeight 0x140c4000#32 = 34 ∧
    classWeight 0x140c4002#32 = 34 ∧
    classWeight 0x160c4000#32 = 75 ∧
    classWeight 0x160c4002#32 = 43 ∧
    classWeight 0x140c4400#32 = 75 ∧
    classWeight 0x140c4402#32 = 43 ∧
    classWeight 0x144c4000#32 = 34 ∧
    classWeight 0x144c4002#32 = 34 := by
  decide

#print axioms classWeight_representatives_exact

def nfaChunk0 (F w0 : Nat) : Mask4 :=
  let (a3_0, e7_0, c6_0, _) := chunk0Triple w0
  nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0

theorem tw6_bit15_pairs_same_support :
    let pairOk (f0 f1 : Nat) : Bool :=
      w0List.all fun w0 =>
        let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0
        let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 f0 m4Init0
        let m12' := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 f1 m4Init0
        (m12 == m12') &&
        w1List.all fun w1 =>
          let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 br0
          let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f0 / 2^12) m12
          let m22' := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f1 / 2^12) m12'
          m22 == m22'
    pairOk 0x359db3a9 0x359e33a9 = true ∧
    pairOk 0x35ddb3a9 0x35de33a9 = true ∧
    pairOk 0x361db3a9 0x361e33a9 = true := by
  dsimp only; rw [w0List_eq, w1List_eq]; decide

#print axioms tw6_bit15_pairs_same_support

theorem low12_3a9_exact_cap_6144 :
    let ok0 := w0List.filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0))
    ok0.length = 12 ∧
    ok0 = [2, 3, 5, 18, 19, 21, 258, 259, 261, 274, 275, 277] ∧
    ok0.length * 4 * 128 = 6144 ∧
    (ok0.all fun w0 => (bitOf w0 10 == 0) && (((bitOf w0 1 + bitOf w0 2) % 2) == 1)) = true ∧
    6144 * 16 = 32768 * 3 ∧
    (1536 * 75 + 1536 * 43 + 1536 * 34 + 1536 * 34) = 285696 ∧
    285696 * 16 = 1523712 * 3 := by
  dsimp only; rw [w0List_eq]; decide

#print axioms low12_3a9_exact_cap_6144

end Sha256Sub82F0TwinsAndHwE9ConstructiveProofs
