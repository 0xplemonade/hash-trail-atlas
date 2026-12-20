/-!
# Sha256Sub82HwE9AndQProofs.lean

Standalone, zero-import, pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`,
zero `bv_decide`, zero `native_decide`, zero `axiom`, standard core axioms only,
single closed namespace).

Constructive `hw(xE9)` and `Q`-cancellation companion split from
`Sha256Sub82F0TwinsAndHwE9ConstructiveProofs.lean`:

- Universal lower bound `5 <= popcount32 (E9L ^^^ (E9L + 0xf0f01fc0#32))` over all `2^32`
  words `E9L : BitVec 32`, plus constructive witnesses achieving `hw ∈ {5, 8, 9, 10}`.
- Exact `Q = A5 ^^^ A4 ^^^ E9` bitwise and mod-`2^32` cancellation theorems and exact
  `2^k` fiber expansion at `k = 1 (2x), 2 (4x), 3 (8x)`.
- Full FIPS-180-4 19-step (`0..18`) + `W[24]` verified real corpus core witnesses for
  `hw(xE9) ∈ {8, 9, 10}` and exact `Q`-visibility counts.

Credits:
- Dariia Porechna (`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)
- Lamb (`@lamb356`)
- CyberAxe (`@Jbenisek`, `8d692357`)
- Devon Jonte
- Li et al. (`ePrint 2026/1120`)
-/

namespace Sha256Sub82HwE9AndQProofs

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

def popcountNat : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, x => (x % 2) + popcountNat d (x / 2)

def popcount32 (x : BitVec 32) : Nat :=
  popcountNat 32 x.toNat

def bitOf (x i : Nat) : Nat :=
  (x / 2^i) % 2

private theorem testBit_eq_mod2 (z k : Nat) : z.testBit k = decide ((z / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have h : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h0 : (z / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem div_pow_succ_eq (z k : Nat) : (z / 2) / 2 ^ k = z / 2 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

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

private theorem popcountNat_snoc (m z : Nat) : popcountNat (m + 1) z = popcountNat m z + bitOf z m := by
  induction m generalizing z with
  | zero => simp [popcountNat, bitOf]
  | succ m ih =>
    change z % 2 + popcountNat (m + 1) (z / 2) = z % 2 + popcountNat m (z / 2) + bitOf z (m + 1)
    rw [ih (z / 2)]
    have hdiv : bitOf (z / 2) m = bitOf z (m + 1) := by
      unfold bitOf; rw [div_pow_succ_eq]
    rw [hdiv, Nat.add_assoc]

private theorem popcountNat_mod (d z : Nat) : popcountNat d (z % 2^d) = popcountNat d z := by
  induction d generalizing z with
  | zero => simp [popcountNat]
  | succ d ih =>
    change (z % 2^(d + 1)) % 2 + popcountNat d ((z % 2^(d + 1)) / 2) = z % 2 + popcountNat d (z / 2)
    have hpow : 2^(d + 1) = 2 * 2^d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2^d := Nat.two_pow_pos d
    have hmod2 : (z % 2^(d + 1)) % 2 = z % 2 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hdiv2 : (z % 2^(d + 1)) / 2 = (z / 2) % 2^d := by
      rw [hpow]
      have hdm := (Nat.div_add_mod z (2 * 2^d)).symm
      have hlt : z % (2 * 2^d) < 2 * 2^d := Nat.mod_lt z (Nat.mul_pos (by omega) hpos)
      have hlt2 : (z % (2 * 2^d)) / 2 < 2^d := Nat.div_lt_of_lt_mul hlt
      have hstep : z = z % (2 * 2^d) + 2 * (2^d * (z / (2 * 2^d))) := by
        rw [← Nat.mul_assoc]; omega
      have hd : z / 2 = (z % (2 * 2^d)) / 2 + 2^d * (z / (2 * 2^d)) := by
        calc z / 2 = (z % (2 * 2^d) + 2 * (2^d * (z / (2 * 2^d)))) / 2 := congrArg (· / 2) hstep
          _ = (z % (2 * 2^d)) / 2 + 2^d * (z / (2 * 2^d)) :=
                Nat.add_mul_div_left _ _ (by omega : 0 < 2)
      rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
    rw [hmod2, hdiv2, ih]

def A4  : BitVec 32 := 0xd614219a#32

def A5  : BitVec 32 := 0x1fea9e05#32

def E9  : BitVec 32 := 0xb2d3f140#32

def e7_fix    : BitVec 32 := 0x0012c000#32

def dE9_HYPER : BitVec 32 := 0xf0f01fc0#32

def minHwStep (d : Nat) (dp0 dp1 : Nat) : Nat × Nat :=
  let upd (old val : Nat) : Nat := Nat.min old val
  let go (c base : Nat) (acc : Nat × Nat) : Nat × Nat :=
    let s0 := 0 + d + c; let hw0 := base + ((0 + s0) % 2)
    let a1 := if s0 / 2 == 0 then (upd acc.1 hw0, acc.2) else (acc.1, upd acc.2 hw0)
    let s1 := 1 + d + c; let hw1 := base + ((1 + s1) % 2)
    if s1 / 2 == 0 then (upd a1.1 hw1, a1.2) else (a1.1, upd a1.2 hw1)
  go 1 dp1 (go 0 dp0 (100, 100))

def minHwDP : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, dp0, dp1 => (dp0, dp1)
  | k + 1, d, dp0, dp1 =>
    let (n0, n1) := minHwStep (d % 2) dp0 dp1
    minHwDP k (d / 2) n0 n1

private theorem minHwStep_le (di ci bi dp0 dp1 : Nat)
    (hdi : di < 2) (hci : ci < 2) (hbi : bi < 2) :
    let s := bi + di + ci
    let base := if ci = 0 then dp0 else dp1
    let hw := base + ((bi + s) % 2)
    (s / 2 = 0 → (minHwStep di dp0 dp1).1 ≤ hw) ∧
    (s / 2 = 1 → (minHwStep di dp0 dp1).2 ≤ hw) := by
  have h1 : di = 0 ∨ di = 1 := by omega
  have h2 : ci = 0 ∨ ci = 1 := by omega
  have h3 : bi = 0 ∨ bi = 1 := by omega
  have hmin_iff : ∀ a b c, Nat.min a b ≤ c ↔ a ≤ c ∨ b ≤ c := by
    intro a b c
    rw [show Nat.min a b = if a ≤ b then a else b from rfl]
    split <;> omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    simp [minHwStep, hmin_iff]

private theorem minHwDP_add (k1 k2 d dp0 dp1 : Nat) :
    minHwDP (k1 + k2) d dp0 dp1 =
    let r := minHwDP k1 d dp0 dp1
    minHwDP k2 (d / 2^k1) r.1 r.2 := by
  induction k1 generalizing d dp0 dp1 with
  | zero => simp [minHwDP]
  | succ k1 ih =>
    have hadd : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [hadd]
    simp only [minHwDP]
    rw [ih (d / 2)]
    congr 2
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']

private theorem minHwDP_sound (k d x : Nat) :
    let dp := minHwDP k d 0 100
    let c := (x % 2^k + d % 2^k) / 2^k
    let hw := popcountNat k (x ^^^ (x + d))
    (c = 0 → dp.1 ≤ hw) ∧ (c = 1 → dp.2 ≤ hw) := by
  have hgen : ∀ n j dp0 dp1,
      ((x % 2^j + d % 2^j) / 2^j = 0 → dp0 ≤ popcountNat j (x ^^^ (x + d))) →
      ((x % 2^j + d % 2^j) / 2^j = 1 → dp1 ≤ popcountNat j (x ^^^ (x + d))) →
      let dp := minHwDP n (d / 2^j) dp0 dp1
      ((x % 2^(j + n) + d % 2^(j + n)) / 2^(j + n) = 0 → dp.1 ≤ popcountNat (j + n) (x ^^^ (x + d))) ∧
      ((x % 2^(j + n) + d % 2^(j + n)) / 2^(j + n) = 1 → dp.2 ≤ popcountNat (j + n) (x ^^^ (x + d))) := by
    intro n
    induction n with
    | zero =>
      intro j dp0 dp1 h0 h1
      simpa [minHwDP] using And.intro h0 h1
    | succ n ih =>
      intro j dp0 dp1 h0 h1
      have hdiv_step : (d / 2^j) / 2 = d / 2^(j + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      simp only [minHwDP, hdiv_step]
      have hacs := add_carry_step x d j
      have hbx : bitOf x j < 2 := Nat.mod_lt _ (by omega)
      have hbd : bitOf d j < 2 := Nat.mod_lt _ (by omega)
      have hxor_bit : bitOf (x ^^^ (x + d)) j = (bitOf x j + bitOf (x + d) j) % 2 := by
        have h1 := Nat.testBit_xor x (x + d) j
        rw [testBit_eq_mod2, testBit_eq_mod2, testBit_eq_mod2] at h1
        have hlt1 : bitOf (x ^^^ (x + d)) j < 2 := Nat.mod_lt _ (by omega)
        have hlt2 : bitOf x j < 2 := Nat.mod_lt _ (by omega)
        have hlt3 : bitOf (x + d) j < 2 := Nat.mod_lt _ (by omega)
        change decide (bitOf (x ^^^ (x + d)) j = 1) = (decide (bitOf x j = 1) ^^ decide (bitOf (x + d) j = 1)) at h1
        have ha : bitOf x j = 0 ∨ bitOf x j = 1 := by omega
        have hb : bitOf (x + d) j = 0 ∨ bitOf (x + d) j = 1 := by omega
        have hc : bitOf (x ^^^ (x + d)) j = 0 ∨ bitOf (x ^^^ (x + d)) j = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
          (simp only [ha, hb, hc] at h1 ⊢; try (first | decide | exact absurd h1 (by decide)))
      have hpop_step : popcountNat (j + 1) (x ^^^ (x + d)) =
          popcountNat j (x ^^^ (x + d)) + (bitOf x j + bitOf (x + d) j) % 2 := by
        rw [popcountNat_snoc, hxor_bit]
      have hmod_bit : (bitOf x j + ((bitOf x j + bitOf d j + (x % 2^j + d % 2^j) / 2^j) % 2)) % 2 =
          (bitOf x j + (bitOf x j + bitOf d j + (x % 2^j + d % 2^j) / 2^j)) % 2 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hstep_le := minHwStep_le (bitOf d j) ((x % 2^j + d % 2^j) / 2^j) (bitOf x j) dp0 dp1 hbd hacs.2.2 hbx
      have hstep_ok :
          ((x % 2^(j + 1) + d % 2^(j + 1)) / 2^(j + 1) = 0 →
            (minHwStep (bitOf d j) dp0 dp1).1 ≤ popcountNat (j + 1) (x ^^^ (x + d))) ∧
          ((x % 2^(j + 1) + d % 2^(j + 1)) / 2^(j + 1) = 1 →
            (minHwStep (bitOf d j) dp0 dp1).2 ≤ popcountNat (j + 1) (x ^^^ (x + d))) := by
        rw [hpop_step, hacs.1, hacs.2.1, hmod_bit]
        have hbase_le : (if (x % 2^j + d % 2^j) / 2^j = 0 then dp0 else dp1) ≤ popcountNat j (x ^^^ (x + d)) := by
          have hc_cases : (x % 2^j + d % 2^j) / 2^j = 0 ∨ (x % 2^j + d % 2^j) / 2^j = 1 := by
            generalize (x % 2^j + d % 2^j) / 2^j = c at hacs
            have hlt := hacs.2.2; omega
          rcases hc_cases with hc0 | hc1
          · rw [hc0]; simp [h0 hc0]
          · rw [hc1]; simp [h1 hc1]
        constructor
        · intro hc0
          exact Nat.le_trans (hstep_le.1 hc0) (Nat.add_le_add_right hbase_le _)
        · intro hc1
          exact Nat.le_trans (hstep_le.2 hc1) (Nat.add_le_add_right hbase_le _)
      have hres := ih (j + 1) (minHwStep (bitOf d j) dp0 dp1).1 (minHwStep (bitOf d j) dp0 dp1).2
                      hstep_ok.1 hstep_ok.2
      have hidx : j + 1 + n = j + (n + 1) := by omega
      rw [hidx] at hres
      exact hres
  have h0 := hgen k 0 0 100 (by simp [popcountNat]) (by simp [Nat.mod_one])
  simpa using h0

theorem de9_hyper_min_hw_5_universal (E9L : BitVec 32) :
    5 ≤ popcount32 (E9L ^^^ (E9L + dE9_HYPER)) := by
  have h1 : minHwDP 8 0xf0f01fc0 0 100 = (2, 1) := by decide
  have h2 : minHwDP 8 0xf0f01f 2 1 = (2, 4) := by decide
  have h3 : minHwDP 8 0xf0f0 2 4 = (6, 3) := by decide
  have h4 : minHwDP 8 0xf0 6 3 = (8, 5) := by decide
  have hdp : minHwDP 32 dE9_HYPER.toNat 0 100 = (8, 5) := by
    change minHwDP (8 + (8 + (8 + 8))) 0xf0f01fc0 0 100 = (8, 5)
    rw [minHwDP_add 8, h1]
    rw [show (0xf0f01fc0 / 2^8) = 0xf0f01f from rfl]
    rw [minHwDP_add 8, h2]
    rw [show (0xf0f01f / 2^8) = 0xf0f0 from rfl]
    rw [minHwDP_add 8, h3]
    rw [show (0xf0f0 / 2^8) = 0xf0 from rfl]
    exact h4
  have hs := minHwDP_sound 32 dE9_HYPER.toNat E9L.toNat
  rw [hdp] at hs
  have hpop_eq : popcount32 (E9L ^^^ (E9L + dE9_HYPER)) =
                 popcountNat 32 (E9L.toNat ^^^ (E9L.toNat + dE9_HYPER.toNat)) := by
    unfold popcount32
    have heq_mod : (E9L ^^^ (E9L + dE9_HYPER)).toNat =
                   (E9L.toNat ^^^ (E9L.toNat + dE9_HYPER.toNat)) % 2^32 := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 32
      · rw [BitVec.toNat_xor, BitVec.toNat_add, Nat.testBit_xor,
            Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor]
        simp [hi]
      · have h1 : (E9L ^^^ (E9L + dE9_HYPER)).toNat < 2^i :=
          Nat.lt_of_lt_of_le (E9L ^^^ (E9L + dE9_HYPER)).isLt (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : (E9L.toNat ^^^ (E9L.toNat + dE9_HYPER.toNat)) % 2^32 < 2^i :=
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    rw [heq_mod, popcountNat_mod]
  rw [hpop_eq]
  have hc_lt : (E9L.toNat % 2^32 + dE9_HYPER.toNat % 2^32) / 2^32 < 2 := by
    have := Nat.mod_lt E9L.toNat (by omega : 0 < 2^32)
    have := Nat.mod_lt dE9_HYPER.toNat (by omega : 0 < 2^32)
    omega
  have hcc : (E9L.toNat % 2^32 + dE9_HYPER.toNat % 2^32) / 2^32 = 0 ∨
             (E9L.toNat % 2^32 + dE9_HYPER.toNat % 2^32) / 2^32 = 1 := by omega
  rcases hcc with h0 | h1
  · have := hs.1 h0; omega
  · exact hs.2 h1

#print axioms de9_hyper_min_hw_5_universal

theorem de9_hyper_constructive_witnesses_5_8_9_10 :
    let e9l_5  : BitVec 32 := 0x10100040#32
    let e9r_5  : BitVec 32 := 0x01002000#32
    let e9l_8  : BitVec 32 := 0xe4768d31#32
    let e9r_8  : BitVec 32 := 0xd566acf1#32
    let e9l_9  : BitVec 32 := 0xe41ace1e#32
    let e9r_9  : BitVec 32 := 0xd50aedde#32
    let e9l_10 : BitVec 32 := 0xb2d3f140#32
    let e9r_10 : BitVec 32 := 0xa3c41100#32
    (e9r_5 - e9l_5 = dE9_HYPER ∧ popcount32 (e9l_5 ^^^ e9r_5) = 5) ∧
    (e9r_8 - e9l_8 = dE9_HYPER ∧ popcount32 (e9l_8 ^^^ e9r_8) = 8) ∧
    (e9r_9 - e9l_9 = dE9_HYPER ∧ popcount32 (e9l_9 ^^^ e9r_9) = 9) ∧
    (e9r_10 - e9l_10 = dE9_HYPER ∧ popcount32 (e9l_10 ^^^ e9r_10) = 10) ∧
    ((e9l_10 ^^^ e9r_10) ^^^ (e9l_5 ^^^ e9r_5) = 0x0007c000#32) := by
  decide

#print axioms de9_hyper_constructive_witnesses_5_8_9_10

def Qword (a5 a4 e9 : BitVec 32) : BitVec 32 := a5 ^^^ a4 ^^^ e9

theorem q_cancellation_bitwise (a5 a4 e9 e8 a3 e7 m : BitVec 32) (i : Nat) (hi : i < 32)
    (hcov : m.getLsbD i = true → (Qword a5 a4 e9).getLsbD i = true) :
    (maj32 a5 a4 (a3 ^^^ m)).getLsbD i ^^ (ch32 e9 e8 (e7 ^^^ m)).getLsbD i =
    (maj32 a5 a4 a3).getLsbD i ^^ (ch32 e9 e8 e7).getLsbD i := by
  have hbool : ∀ (b5 b4 b9 b8 b3 b7 bm : Bool),
      (bm = true → (b5 ^^ b4 ^^ b9) = true) →
      ((b5 && b4) ^^ (b5 && (b3 ^^ bm)) ^^ (b4 && (b3 ^^ bm))) ^^
        ((b9 && b8) ^^ ((!b9) && (b7 ^^ bm))) =
      ((b5 && b4) ^^ (b5 && b3) ^^ (b4 && b3)) ^^
        ((b9 && b8) ^^ ((!b9) && b7)) := by
    decide
  simp only [maj32, ch32, Qword, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hcov ⊢
  exact hbool _ _ _ _ _ _ _ hcov

#print axioms q_cancellation_bitwise

theorem q_cancellation_mod32_exact (a5 a4 e9 e8 a3 e7 m : BitVec 32)
    (hQ : m &&& ~~~(Qword a5 a4 e9) = 0#32)
    (hEq : m &&& (a3 ^^^ e7) = 0#32) :
    maj32 a5 a4 (a3 ^^^ m) - ch32 e9 e8 (e7 ^^^ m) =
    maj32 a5 a4 a3 - ch32 e9 e8 e7 := by
  have hbool : ∀ (b5 b4 b9 b8 b3 b7 bm : Bool),
      (bm = true → (b5 ^^ b4 ^^ b9) = true) →
      (bm = true → b3 = b7) →
      (if ((b5 && b4) ^^ (b5 && (b3 ^^ bm)) ^^ (b4 && (b3 ^^ bm))) then 1 else 0) +
      (if ((b9 && b8) ^^ ((!b9) && b7)) then 1 else 0) =
      (if ((b5 && b4) ^^ (b5 && b3) ^^ (b4 && b3)) then 1 else 0) +
      (if ((b9 && b8) ^^ ((!b9) && (b7 ^^ bm))) then 1 else 0) := by
    decide
  have hbit_pair : ∀ i, i < 32 →
      bitOf (maj32 a5 a4 (a3 ^^^ m)).toNat i + bitOf (ch32 e9 e8 e7).toNat i =
      bitOf (maj32 a5 a4 a3).toNat i + bitOf (ch32 e9 e8 (e7 ^^^ m)).toNat i := by
    intro i hi
    have hQi : m.getLsbD i = true → (a5.getLsbD i ^^ a4.getLsbD i ^^ e9.getLsbD i) = true := by
      have h := congrArg (fun x => x.getLsbD i) hQ
      simp only [Qword, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
                 BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at h
      intro hm; rw [hm, Bool.true_and] at h
      cases hq : (a5.getLsbD i ^^ a4.getLsbD i ^^ e9.getLsbD i) <;> simp_all
    have hEi : m.getLsbD i = true → a3.getLsbD i = e7.getLsbD i := by
      have h := congrArg (fun x => x.getLsbD i) hEq
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h
      intro hm; rw [hm, Bool.true_and] at h
      cases h3 : a3.getLsbD i <;> cases h7 : e7.getLsbD i <;> simp_all
    have hbv_bit : ∀ x : BitVec 32, bitOf x.toNat i = if x.getLsbD i then 1 else 0 := by
      intro x
      have htb : x.toNat.testBit i = x.getLsbD i := by simp [BitVec.getLsbD]
      rw [testBit_eq_mod2] at htb
      unfold bitOf
      have hlt : (x.toNat / 2^i) % 2 < 2 := Nat.mod_lt _ (by omega)
      cases hg : x.getLsbD i <;> simp_all <;> omega
    rw [hbv_bit, hbv_bit, hbv_bit, hbv_bit]
    simp only [maj32, ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    exact hbool _ _ _ _ _ _ _ hQi hEi
  have hsum_eq : ∀ n, n ≤ 32 →
      (maj32 a5 a4 (a3 ^^^ m)).toNat % 2^n + (ch32 e9 e8 e7).toNat % 2^n =
      (maj32 a5 a4 a3).toNat % 2^n + (ch32 e9 e8 (e7 ^^^ m)).toNat % 2^n := by
    intro n
    induction n with
    | zero => intro _; simp [Nat.mod_one]
    | succ n ih =>
      intro hn
      rw [mod_split_pow (maj32 a5 a4 (a3 ^^^ m)).toNat n,
          mod_split_pow (ch32 e9 e8 e7).toNat n,
          mod_split_pow (maj32 a5 a4 a3).toNat n,
          mod_split_pow (ch32 e9 e8 (e7 ^^^ m)).toNat n]
      have hprev := ih (by omega)
      have hbp := hbit_pair n (by omega)
      have : 2^n * bitOf (maj32 a5 a4 (a3 ^^^ m)).toNat n + 2^n * bitOf (ch32 e9 e8 e7).toNat n =
             2^n * bitOf (maj32 a5 a4 a3).toNat n + 2^n * bitOf (ch32 e9 e8 (e7 ^^^ m)).toNat n := by
        rw [← Nat.mul_add, ← Nat.mul_add, hbp]
      omega
  have hnat := hsum_eq 32 (by omega)
  rw [Nat.mod_eq_of_lt (maj32 a5 a4 (a3 ^^^ m)).isLt,
      Nat.mod_eq_of_lt (ch32 e9 e8 e7).isLt,
      Nat.mod_eq_of_lt (maj32 a5 a4 a3).isLt,
      Nat.mod_eq_of_lt (ch32 e9 e8 (e7 ^^^ m)).isLt] at hnat
  have hbv : (maj32 a5 a4 (a3 ^^^ m)) + (ch32 e9 e8 e7) =
             (maj32 a5 a4 a3) + (ch32 e9 e8 (e7 ^^^ m)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, hnat]
  calc maj32 a5 a4 (a3 ^^^ m) - ch32 e9 e8 (e7 ^^^ m)
      = (maj32 a5 a4 (a3 ^^^ m) + ch32 e9 e8 e7) - ch32 e9 e8 e7 - ch32 e9 e8 (e7 ^^^ m) := by
          rw [BitVec.add_sub_cancel]
    _ = (maj32 a5 a4 a3 + ch32 e9 e8 (e7 ^^^ m)) - ch32 e9 e8 e7 - ch32 e9 e8 (e7 ^^^ m) := by
          rw [hbv]
    _ = maj32 a5 a4 a3 - ch32 e9 e8 e7 := by
          rw [BitVec.sub_sub, BitVec.add_comm (ch32 e9 e8 e7), ← BitVec.sub_sub, BitVec.add_sub_cancel]

#print axioms q_cancellation_mod32_exact

def relaxMask : List Nat → BitVec 32
  | [] => 0#32
  | b :: bs => (1#32 <<< b) ||| relaxMask bs

def subsetWord : (bits : List Nat) → Nat → BitVec 32
  | [], _ => 0#32
  | b :: bs, idx => (if idx % 2 == 1 then 1#32 <<< b else 0#32) ||| subsetWord bs (idx / 2)

private theorem subsetWord_bit_false (bits : List Nat) (idx i : Nat) (hni : i ∉ bits) :
    (subsetWord bits idx).getLsbD i = false := by
  induction bits generalizing idx with
  | nil => simp [subsetWord]
  | cons b bs ih =>
    have hne : i ≠ b := fun h => hni (by simp [h])
    have hnb : i ∉ bs := fun h => hni (by simp [h])
    simp only [subsetWord, BitVec.getLsbD_or, ih (idx / 2) hnb, Bool.or_false]
    split
    · simp only [BitVec.getLsbD_shiftLeft]
      by_cases hi : i < 32
      · simp only [hi, decide_true, Bool.true_and]
        by_cases hlt : i < b
        · simp [hlt]
        · have hsub : i - b ≠ 0 := by omega
          simp [hlt, hsub]
      · simp [hi]
    · simp

private theorem relaxMask_bit_true_iff (bits : List Nat) (i : Nat) (hi : i < 32) :
    (relaxMask bits).getLsbD i = true ↔ i ∈ bits := by
  induction bits with
  | nil => simp [relaxMask]
  | cons b bs ih =>
    simp only [relaxMask, BitVec.getLsbD_or, Bool.or_eq_true, ih, List.mem_cons]
    have hsh : ((1#32 <<< b).getLsbD i = true) ↔ i = b := by
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      constructor
      · intro h
        have hlt : ¬(i < b) := by intro hl; simp [hl] at h
        have hbit : (1#32).getLsbD (i - b) = true := by simpa [hlt] using h
        have hz : i - b = 0 := by simpa using hbit
        omega
      · rintro rfl; simp
    rw [hsh]

private theorem subsetWord_injective (bits : List Nat) (hnodup : bits.Nodup) (hlt : ∀ b ∈ bits, b < 32)
    (i j : Nat) (hi : i < 2 ^ bits.length) (hj : j < 2 ^ bits.length)
    (heq : subsetWord bits i = subsetWord bits j) : i = j := by
  induction bits generalizing i j with
  | nil => simp at hi hj; omega
  | cons b bs ih =>
    simp only [List.nodup_cons] at hnodup
    have hb_lt : b < 32 := hlt b (by simp)
    have hbs_lt : ∀ x ∈ bs, x < 32 := fun x hx => hlt x (by simp [hx])
    have hpow : 2 ^ (b :: bs).length = 2 * 2 ^ bs.length := by
      simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    have hbit := congrArg (fun w => w.getLsbD b) heq
    simp only [subsetWord, BitVec.getLsbD_or,
               subsetWord_bit_false bs (i / 2) b hnodup.1,
               subsetWord_bit_false bs (j / 2) b hnodup.1, Bool.or_false] at hbit
    have hmod : i % 2 = j % 2 := by
      have hi2 : i % 2 < 2 := Nat.mod_lt _ (by omega)
      have hj2 : j % 2 < 2 := Nat.mod_lt _ (by omega)
      cases h1 : i % 2 == 1 <;> cases h2 : j % 2 == 1 <;>
        simp [h1, h2, hb_lt] at hbit <;> simp_all <;> omega
    have hrest : subsetWord bs (i / 2) = subsetWord bs (j / 2) := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      by_cases hkb : k = b
      · subst hkb
        rw [subsetWord_bit_false bs (i / 2) k hnodup.1,
            subsetWord_bit_false bs (j / 2) k hnodup.1]
      · have hk_eq := congrArg (fun w => w.getLsbD k) heq
        have hzero : ∀ idx, (if idx % 2 == 1 then 1#32 <<< b else 0#32).getLsbD k = false := by
          intro idx
          split
          · simp only [BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and]
            by_cases hkl : k < b
            · simp [hkl]
            · have : k - b ≠ 0 := by omega
              simp [hkl, this]
          · simp
        simp only [subsetWord, BitVec.getLsbD_or, hzero, Bool.false_or] at hk_eq
        exact hk_eq
    have hdiv : i / 2 = j / 2 := ih hnodup.2 hbs_lt (i / 2) (j / 2) (by omega) (by omega) hrest
    omega

theorem q_covered_2powk_fiber_expansion (a5 a4 e9 e8 c_delta xE9 e7_fix a3 e7 : BitVec 32)
    (bits : List Nat) (hnodup : bits.Nodup) (hlt : ∀ b ∈ bits, b < 32)
    (hQcov : ∀ b ∈ bits, (Qword a5 a4 e9).getLsbD b = true)
    (hEqBits : ∀ b ∈ bits, a3.getLsbD b = e7.getLsbD b)
    (hfix : e7 &&& xE9 = e7_fix) :
    let rmask := relaxMask bits
    let xE9' := xE9 &&& ~~~rmask
    let e7_fix' := e7_fix &&& ~~~rmask
    let kp0 := c_delta + maj32 a5 a4 a3 - ch32 e9 e8 e7
    let f (j : Fin (2 ^ bits.length)) : BitVec 32 := e7 ^^^ subsetWord bits j.val
    Function.Injective f ∧
    ∀ j : Fin (2 ^ bits.length),
      let m := subsetWord bits j.val
      ((e7 ^^^ m) &&& xE9' = e7_fix') ∧
      (c_delta + maj32 a5 a4 (a3 ^^^ m) - ch32 e9 e8 (e7 ^^^ m) = kp0) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hx : subsetWord bits i.val = subsetWord bits j.val := by
      have := congrArg (fun w => e7 ^^^ w) hij
      simpa [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using this
    exact Fin.ext (subsetWord_injective bits hnodup hlt i.val j.val i.isLt j.isLt hx)
  · intro j
    let m := subsetWord bits j.val
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hfixi := congrArg (fun w => w.getLsbD i) hfix
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hfixi ⊢
      by_cases hmem : i ∈ bits
      · rw [(relaxMask_bit_true_iff bits i hi).2 hmem]; simp
      · rw [subsetWord_bit_false bits j.val i hmem, Bool.xor_false]
        cases (relaxMask bits).getLsbD i <;> simp [hfixi]
    · have hQ : m &&& ~~~(Qword a5 a4 e9) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        by_cases hmem : i ∈ bits
        · rw [hQcov i hmem]; simp
        · rw [subsetWord_bit_false bits j.val i hmem]; simp
      have hEq : m &&& (a3 ^^^ e7) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
        by_cases hmem : i ∈ bits
        · rw [hEqBits i hmem]; simp
        · rw [subsetWord_bit_false bits j.val i hmem]; simp
      have hcancel := q_cancellation_mod32_exact a5 a4 e9 e8 a3 e7 m hQ hEq
      have hrearr : ∀ (c x y : BitVec 32), c + x - y = c + (x - y) := fun c x y => by
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [hrearr, hrearr, hcancel]

#print axioms q_covered_2powk_fiber_expansion

theorem q_fiber_expansion_k1_k2_k3 :
    2 ^ 1 = 2 ∧ 2 ^ 2 = 4 ∧ 2 ^ 3 = 8 :=
  ⟨rfl, rfl, rfl⟩

#print axioms q_fiber_expansion_k1_k2_k3

theorem hyper_q_visibility_exact :
    let q := Qword A5 A4 E9
    let f_e7 : BitVec 32 := 0xeae8071f#32
    let extra5 : BitVec 32 := 0x0007c000#32
    q = 0x7b2d4edf#32 ∧
    (f_e7 &&& ~~~q) = 0x80c00100#32 ∧
    popcount32 (f_e7 &&& ~~~q) = 4 ∧
    popcount32 (f_e7 &&& q) = 13 ∧
    popcount32 (extra5 &&& q) = 3 ∧
    popcount32 (extra5 &&& ~~~q) = 2 := by
  dsimp only
  decide

#print axioms hyper_q_visibility_exact

def K_SHA256 : List (BitVec 32) :=
  [0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32,
   0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
   0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32,
   0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
   0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32,
   0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
   0x983e5152#32]

def expandW (m : List (BitVec 32)) (targetLen : Nat) : List (BitVec 32) :=
  let rec go (fuel : Nat) (ws : List (BitVec 32)) : List (BitVec 32) :=
    match fuel with
    | 0 => ws
    | k + 1 =>
      let i := ws.length
      let w2  := ws.getD (i - 2)  0#32
      let w7  := ws.getD (i - 7)  0#32
      let w15 := ws.getD (i - 15) 0#32
      let w16 := ws.getD (i - 16) 0#32
      go k (ws ++ [s1 w2 + w7 + s0 w15 + w16])
  go (targetLen - m.length) m

def shaStep (st : List (BitVec 32)) (k w : BitVec 32) : List (BitVec 32) :=
  match st with
  | [a, b, c, d, e, f, g, h] =>
    let t1 := h + S1 e + ch32 e f g + k + w
    let t2 := S0 a + maj32 a b c
    [t1 + t2, a, b, c, d + t1, e, f, g]
  | _ => st

def shaReplay25 (cv m : List (BitVec 32)) : (List (BitVec 32) × List (BitVec 32) × List (BitVec 32)) :=
  let ws := expandW m 25
  let rec loop (fuel i : Nat) (st as es : List (BitVec 32)) :
      List (BitVec 32) × List (BitVec 32) :=
    match fuel with
    | 0 => (as, es)
    | k + 1 =>
      let st' := shaStep st (K_SHA256.getD i 0#32) (ws.getD i 0#32)
      loop k (i + 1) st' (as ++ [st'.getD 0 0#32]) (es ++ [st'.getD 4 0#32])
  let (as, es) := loop 19 0 cv [] []
  (as, es, ws)

def checkRealCore (cv mL mR : List (BitVec 32)) (expectedHwE9 expectedVis expectedVisEff : Nat) : Bool :=
  let (aL, eL, wL) := shaReplay25 cv mL
  let (aR, eR, wR) := shaReplay25 cv mR
  let eq07 := (List.range 8).all fun i => aL.getD i 0#32 == aR.getD i 0#32 && eL.getD i 0#32 == eR.getD i 0#32
  let dA8  := aR.getD 8 0#32 - aL.getD 8 0#32
  let dE8  := eR.getD 8 0#32 - eL.getD 8 0#32
  let dE9  := eR.getD 9 0#32 - eL.getD 9 0#32
  let xE9  := eL.getD 9 0#32 ^^^ eR.getD 9 0#32
  let dA18 := aR.getD 18 0#32 - aL.getD 18 0#32
  let dE18 := eR.getD 18 0#32 - eL.getD 18 0#32
  let xE17 := eL.getD 17 0#32 ^^^ eR.getD 17 0#32
  let dW24 := wR.getD 24 0#32 - wL.getD 24 0#32
  let q    := Qword (aL.getD 5 0#32) (aL.getD 4 0#32) (eL.getD 9 0#32)
  let vis  := ~~~xE9 &&& ~~~q
  let visE := vis &&& ~~~(0xc0c00000#32)
  eq07 &&
  (dA8 == 0x80000000#32) && (dE8 == 0x80000000#32) &&
  (dE9 == dE9_HYPER) && (popcount32 xE9 == expectedHwE9) &&
  (dA18 == 0x80000000#32) && (dE18 == 0#32) &&
  (xE17 == 0x01053803#32) && (dW24 == 0x06020000#32) &&
  (popcount32 vis == expectedVis) && (popcount32 visE == expectedVisEff)

def hyper86c0_cv : List (BitVec 32) := [0x41e39cc1#32, 0xa56ddba4#32, 0xd9ba2a91#32, 0x456df3c2#32, 0x4a34d14f#32, 0x47c42198#32, 0xee1bee3d#32, 0xda2de777#32]

def hyper86c0_mL : List (BitVec 32) := [0xfe8b57e0#32, 0x1e35a05e#32, 0xb8690efd#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x4bc9afd3#32, 0x71359d55#32, 0xc0000408#32, 0x9e144107#32, 0xf2a6d7e0#32, 0xe425557c#32, 0xc9a01073#32, 0xa7212fdc#32]

def hyper86c0_mR : List (BitVec 32) := [0xfe8b57e0#32, 0x1e35a05e#32, 0xb8690efd#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0xcbc9afd3#32, 0x6035bd55#32, 0x40000408#32, 0x8a100baf#32, 0xf28687e0#32, 0xe425557c#32, 0xc9a01073#32, 0xa7212fdc#32]

def ae0f_hw9_cv : List (BitVec 32) := [0x0a0a806e#32, 0x79c1cb9e#32, 0xc475791c#32, 0xd70da514#32, 0x6921e100#32, 0x08a22166#32, 0xc16ae630#32, 0x9aad74cd#32]

def ae0f_hw9_mL : List (BitVec 32) := [0x373cc3c2#32, 0x84e010ff#32, 0xd601fc31#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x4bc9afd3#32, 0x71359d55#32, 0x40010000#32, 0x7a658d3c#32, 0x4da5d0d8#32, 0x2ce94a95#32, 0xd6670805#32, 0x82d1fd21#32]

def ae0f_hw9_mR : List (BitVec 32) := [0x373cc3c2#32, 0x84e010ff#32, 0xd601fc31#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0xcbc9afd3#32, 0x6035bd55#32, 0xc0010000#32, 0x6e61c794#32, 0x4d8580d8#32, 0x2ce94a95#32, 0xd6670805#32, 0x82d1fd21#32]

def sol009_hw8_cv : List (BitVec 32) := [0xd81a606f#32, 0x70c2366e#32, 0x0eafab99#32, 0x55d54790#32, 0x519de08a#32, 0x21b0ddc8#32, 0x916e79b4#32, 0xaf2a4c72#32]

def sol009_hw8_mL : List (BitVec 32) := [0x19286f48#32, 0x5c025d13#32, 0x40b9ff04#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x4bc9afd3#32, 0x71359d55#32, 0x40010000#32, 0x947145d9#32, 0x6c4aab37#32, 0xd2d75eee#32, 0x99cb3a8a#32, 0xa70f2196#32]

def sol009_hw8_mR : List (BitVec 32) := [0x19286f48#32, 0x5c025d13#32, 0x40b9ff04#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0xcbc9afd3#32, 0x6035bd55#32, 0xc0010000#32, 0x80750f71#32, 0x6c6afb37#32, 0xd2d75eee#32, 0x99cb3a8a#32, 0xa70f2196#32]

def sol010_hw8_cv : List (BitVec 32) := [0x462f1ed0#32, 0xd2c80c60#32, 0x0082e1e9#32, 0xc44246ee#32, 0x37a03946#32, 0x6a5ee80c#32, 0x4920c369#32, 0x2d1fe363#32]

def sol010_hw8_mL : List (BitVec 32) := [0x4280a20b#32, 0x086c6a46#32, 0xf8ef63c1#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x4bc9afd3#32, 0x71359d55#32, 0x40010000#32, 0x09e8a157#32, 0xa24c562f#32, 0x65769e1e#32, 0x8b171bad#32, 0xcf24da0f#32]

def sol010_hw8_mR : List (BitVec 32) := [0x4280a20b#32, 0x086c6a46#32, 0xf8ef63c1#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0xcbc9afd3#32, 0x6035bd55#32, 0xc0010000#32, 0x1decebff#32, 0xa26c062f#32, 0x65769e1e#32, 0x8b171bad#32, 0xcf24da0f#32]

theorem fips_verified_hw8_hw9_hw10_real_cores :
    checkRealCore hyper86c0_cv hyper86c0_mL hyper86c0_mR 10 7 4 = true ∧
    checkRealCore ae0f_hw9_cv  ae0f_hw9_mL  ae0f_hw9_mR  9  8 6 = true ∧
    checkRealCore sol009_hw8_cv sol009_hw8_mL sol009_hw8_mR 8 12 12 = true ∧
    checkRealCore sol010_hw8_cv sol010_hw8_mL sol010_hw8_mR 8 12 10 = true := by
  decide

#print axioms fips_verified_hw8_hw9_hw10_real_cores

end Sha256Sub82HwE9AndQProofs
