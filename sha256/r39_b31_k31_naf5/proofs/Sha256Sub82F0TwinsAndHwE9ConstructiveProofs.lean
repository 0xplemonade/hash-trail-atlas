/-!
# Sha256Sub82F0TwinsAndHwE9ConstructiveProofs.lean

Standalone, zero-import, pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`,
zero `bv_decide`, zero `native_decide`, zero `axiom`, standard core axioms only,
single closed namespace).

Constructive proof suite establishing the sharpest true positive theorems for both
`E8-SUPER #2` (`v9.1b`, `82.5276g`) Stage-3 `F0`-twin harvesting and `dE9 = 0xf0f01fc0`
low-Hamming-weight `xE9` / `Q`-cancellation freedom:

1. **Part A — Exact `F0`-Twin Partition, Constructive Optimal Covers, Exact `H(F)`
   Multiplicity, and `v9.1b` Break-Even Theorems:**
   - Exact `v9.1b` Stage-3 `f0_from_id4` constants (`0x759db3a9` + 5 neighbors),
     bit-15 pairing, and universal soundness/completeness of the 4-state carry/borrow
     NFA for `maj(A4, a3, a2) - ch(E8, e7, a2 + c6) = fib (mod 2^nb)`.
   - Exact `32,768`-item (`64 * 4 * 128`) family mass: `8,192` items per class
     `(T1:75, C1:43, C2:34, C0:34)`, total weight `1,523,712` (`93 / 2 = 46.500`).
   - Exact `w + dW11 = w ^^^ xm_w11` GF(2) identity across all `32,768` items.
   - Exact `NB = 12` (`0x3a9`) cap: `6,144 / 32,768` (`285,696 / 1,523,712 = 3 / 16`).
   - Exact live `v9.1b` inherited 6-twin support (`NB = 30` AND full `NB = 32` with
     `fib[30] ≠ fib[31]` and `e6[31] = e7[31]`): **exactly `4,608 / 32,768` items**
     (`1,536 T1, 1,536 C1, 768 C2, 768 C0`), weight `233,472 / 1,523,712`
     (`57 / 8 = 7.125` of `46.500`, exact fraction `57 / 372 = 19 / 124 = 15.32258%`),
     leaving **`28,160 / 32,768` items** (`1,290,240 / 1,523,712 = 39.375 / 46.500 =
     105 / 124 = 84.67742%`) strictly unharvested.
   - Exact redundancy of `TWIN3..5` for item support (bit-15 flips add `0` new items,
     while doubling `a2` multiplicity `H(F)`), plus the `b10 = 0`, `b1 ^ b2 = 1`, and
     `(b25 = 0 -> b27 = 0)` skew law.
   - Exact constructive greedy cover sequence extending `TW6`:
     * `N = 7` (`+0x361e3147`): `14,016 / 32,768` (`669,440`, `> 2.86x` live mass)
     * `N = 8` (`+0x361e313b`): `18,048 / 32,768` (`853,376`, `> 3.65x` live mass)
     * `N = 12` (`SET12`): `26,752 / 32,768` (`1,261,568`, `38.500 / 46.500 = 82.80%`)
     * `N = 24` (`SET24`): `32,448 / 32,768` (`1,510,144`, `46.0859 / 46.500 = 99.11%`)
     * `N = 28` (`SET28`): `32,768 / 32,768` (`1,523,712`, `46.500 / 46.500 = 100.00%`)
   - Exact associative 3-chunk `4x4` matrix DP proving exact weighted `a2`-solution
     multiplicity `H(S)` (backed by universal `nfaCountBits_eq_solCount`):
     * `H(TW6) = 592,488,816,192`
     * `H(TOP6) = 625,392,748,608` (`> 1.0555x` at `T = 6`)
     * `H(TOP12) = 1,174,015,758,720` (`> 1.9814x` at `T = 12`, `10,656 / 32,768` items)
     * `H(TW6 + 6 best-H new) = 1,156,967,388,096` (`> 1.9527x` at `T = 12`)
     * `H(SET12) = 685,760,186,560` (`1.1574x` at `T = 12` — honest mass-vs-`H` contrast)
   - Exact `v9.1b` `B_win = 81,764,966,799` ledger decomposition and exact rational
     break-even theorems (`B_win_new / W_new < B_win_v91b / W_v91b`, fixed-`B_win`
     `< 2^82.0` threshold `Y = 1442 / 1000`, linear twin-cost `TOP6` / `TOP12` wins
     vs `SET12` shortfall, and exact `k = 1, 2, 3` `< 2^82, < 2^81, < 2^80` bounds).

2. **Part B — Constructive `hw(xE9) < 10` (`5`, `8`, `9`) & `Q = A5 ^^^ A4 ^^^ E9`
   Freedom Theorems:**
   - Universal lower bound over all `2^32` words `E9L : BitVec 32`:
     `5 <= popcount32 (E9L ^^^ (E9L + 0xf0f01fc0#32))` (DP exact minimum `(8, 5)` for
     carry-out `(0, 1)`), with explicit constructive witnesses achieving `hw = 5`,
     `hw = 8`, `hw = 9`, and `hw = 10` (live `HYPER`).
   - Exact `Q = A5 ^^^ A4 ^^^ E9` bitwise AND full word-level mod-`2^32` cancellation
     theorem (universal over all 6 `BitVec 32` words).
   - Exact `2^k` fiber-expansion theorem (injective cube bijection of cardinality `2^k`
     preserving `kp` when `Q` covers the `k` relaxed bits of `xE9` with `a3 = e7` on
     those bits), instantiated explicitly at `k = 1 (2x)`, `k = 2 (4x)`, `k = 3 (8x)`.
   - Full FIPS-180-4 19-step (`0..18`) + `W[24]` verified real corpus core witnesses
     for `hw(xE9) = 8` (`sol_009`, `sol_010`), `hw(xE9) = 9` (`ae0f`), and `hw(xE9) = 10`
     (`HYPER`), honestly certifying each witness's exact `Q`-visibility count.

Credits:
- Dariia Porechna (`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)
- Lamb (`@lamb356`)
- CyberAxe (`@Jbenisek`, `8d692357`)
- Devon Jonte
- Li et al. (`ePrint 2026/1120`)
-/

namespace Sha256Sub82F0TwinsAndHwE9ConstructiveProofs

section Shared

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

def andNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, m, x => (if m % 2 == 1 then x % 2 else 0) + 2 * andNat d (m / 2) (x / 2)

def orNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => (if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * orNat d (a / 2) (b / 2)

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

private theorem add_mod_split_eq (a b m : Nat) :
    (a + b) % 2^(m + 1) = (a + b) % 2^m + 2^m * ((bitOf a m + bitOf b m + (a % 2^m + b % 2^m) / 2^m) % 2) := by
  rw [mod_split_pow (a + b) m, (add_carry_step a b m).1]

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

def m4Single (s : Nat) : Mask4 := m4Set m4Empty s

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
def v4Init0 : Vec4 := (1, 0, 0, 0)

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

def v4Sum (v : Vec4) : Nat := v.1 + v.2.1 + v.2.2.1 + v.2.2.2

def v4Dot (a b : Vec4) : Nat :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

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

end Shared

-- ============================================================================
-- SECTION 1: E8-SUPER #2 (v9.1b) Constants, Twins, and Universal NFA Theorems
-- ============================================================================

section E8SuperStage3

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
def zc_ones   : BitVec 32 := 0x14044000#32
def xE9_HYPER : BitVec 32 := 0x1117e040#32
def e7_fix    : BitVec 32 := 0x0012c000#32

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

def ValidW11 (w : BitVec 32) : Bool :=
  ((w &&& xm_w11) == zc_ones) && (((C_W11 - w) &&& xE9_HYPER) == e7_fix)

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

private theorem fibTrace_arith (nb : Nat) (hnb : nb ≤ 32) (a4 a3 c6 e8 e7 fib a2 : Nat) :
    (∃ sOut, sOut < 4 ∧ fibTrace nb 0 a4 a3 c6 e8 e7 fib a2 0 sOut) ↔
    let e6 := (a2 + c6) % 2^nb
    let mj := (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^nb
    let ch := (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6)).toNat % 2^nb
    (mj + 2^nb - ch) % 2^nb = fib % 2^nb := by
  have hsnoc : ∀ n i0 sIn sOut, sIn < 4 →
      (fibTrace (n + 1) i0 a4 a3 c6 e8 e7 fib a2 sIn sOut ↔
      ∃ sMid, fibTrace n i0 a4 a3 c6 e8 e7 fib a2 sIn sMid ∧
        sOut = nfaStepBit (bitOf a4 (i0 + n)) (bitOf a3 (i0 + n)) (bitOf c6 (i0 + n))
                 (bitOf e8 (i0 + n)) (bitOf e7 (i0 + n)) (bitOf fib (i0 + n)) sMid (bitOf a2 (i0 + n)) ∧
        sOut < 4) := by
    intro n
    induction n with
    | zero =>
      intro i0 sIn sOut hsIn
      simp only [fibTrace, Nat.add_zero]
      constructor
      · rintro ⟨hsm, rfl, hlt⟩; exact ⟨sIn, ⟨rfl, hsIn⟩, rfl, hlt⟩
      · rintro ⟨sMid, ⟨rfl, _⟩, rfl, hsm⟩; exact ⟨hsm, rfl, hsm⟩
    | succ n ihn =>
      intro i0 sIn sOut _
      have heq_idx : i0 + 1 + n = i0 + (n + 1) := by omega
      constructor
      · rintro ⟨hsm, htail⟩
        rw [ihn _ _ _ hsm] at htail
        rcases htail with ⟨sMid, htr, hsout, hlt⟩
        exact ⟨sMid, ⟨hsm, htr⟩, by simpa [heq_idx] using hsout, hlt⟩
      · rintro ⟨sMid, ⟨hsm, htr⟩, hsout, hlt⟩
        refine ⟨hsm, ?_⟩
        rw [ihn _ _ _ hsm]
        exact ⟨sMid, htr, by simpa [heq_idx] using hsout, hlt⟩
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
      have hm_le : m ≤ 32 := by omega
      have hm_lt : m < 32 := by omega
      rcases ihm hm_le with ⟨hiff_m, huniq_m⟩
      have hpow : 2^(m + 1) = 2 * 2^m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow_pos : 0 < 2^m := Nat.two_pow_pos m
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
      have hch_lo : (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 ((a2 + c6) % 2^(m + 1)))).toNat % 2^m = chm := by
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < m
        · have hi32 : i < 32 := by omega
          simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
          have h1 := ch32_bit_eq e8 e7 ((a2 + c6) % 2^(m + 1)) i hi32
          have h2 := ch32_bit_eq e8 e7 e6m i hi32
          have he6bit : bitOf ((a2 + c6) % 2^(m + 1)) i = bitOf e6m i := by
            have hlt1 : i < m + 1 := by omega
            have htb1 : ((a2 + c6) % 2^(m + 1)).testBit i = (a2 + c6).testBit i := by
              simp [Nat.testBit_mod_two_pow, hlt1]
            have htb2 : e6m.testBit i = (a2 + c6).testBit i := by
              simp [e6m, Nat.testBit_mod_two_pow, hi]
            have htb := htb1.trans htb2.symm
            rw [testBit_eq_mod2, testBit_eq_mod2] at htb
            unfold bitOf
            have ha_lt : ((a2 + c6) % 2^(m + 1) / 2^i) % 2 < 2 := Nat.mod_lt _ (by omega)
            have hb_lt : (e6m / 2^i) % 2 < 2 := Nat.mod_lt _ (by omega)
            simp_all; omega
          rw [he6bit] at h1
          have hbit_eq : bitOf (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 ((a2 + c6) % 2^(m + 1)))).toNat i =
                         bitOf (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6m)).toNat i := h1.trans h2.symm
          have htbm : chm.testBit i = (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 e6m)).toNat.testBit i := by
            simp [chm, Nat.testBit_mod_two_pow, hi]
          rw [htbm, testBit_eq_mod2, testBit_eq_mod2]
          change decide (bitOf _ i = 1) = decide (bitOf _ i = 1)
          rw [hbit_eq]
        · simp only [Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]
          exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ hpow_pos) (Nat.pow_le_pow_right (by omega) (by omega)))).symm
      have hch_bit : bitOf (ch32 (BitVec.ofNat 32 e8) (BitVec.ofNat 32 e7) (BitVec.ofNat 32 ((a2 + c6) % 2^(m + 1)))).toNat m =
          (if bitOf e8 m == 1 then bitOf e7 m else (bitOf a2 m + bitOf c6 m + cy) % 2) := by
        rw [ch32_bit_eq _ _ _ m hm_lt]
        have he6m_bit : bitOf ((a2 + c6) % 2^(m + 1)) m = (bitOf a2 m + bitOf c6 m + cy) % 2 := by
          rw [hadd_bit.1]; unfold bitOf
          have hlt_e6 : e6m < 2^m := Nat.mod_lt _ hpow_pos
          rw [Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlt_e6, Nat.zero_add]; omega
        rw [he6m_bit]
      have hmj_bit : bitOf (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat m =
          (bitOf a4 m + bitOf a3 m + bitOf a2 m) / 2 := maj32_bit_eq a4 a3 a2 m hm_lt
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
          · have hbw1 : bw = 1 := by dsimp [bw]; simp [hbw]
            rw [hbw1]
            rcases hb0 with hb0 | hb0 <;> rcases hc0 with hc0 | hc0 <;>
              simp only [hb0, hc0, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega
          · have hbw0 : bw = 0 := by dsimp [bw]; simp [hbw]
            rw [hbw0]
            rcases hb0 with hb0 | hb0 <;> rcases hc0 with hc0 | hc0 <;>
              simp only [hb0, hc0, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega
        have h1 : (maj32 (BitVec.ofNat 32 a4) (BitVec.ofNat 32 a3) (BitVec.ofNat 32 a2)).toNat % 2^m +
            2^m * ((bitOf a4 m + bitOf a3 m + bitOf a2 m) / 2) = mjm + 2^m * mj_bit := rfl
        have h2 : chm + 2^m * (if (bitOf e8 m == 1) = true then bitOf e7 m else (bitOf a2 m + bitOf c6 m + cy) % 2) =
            chm + 2^m * ch_bit := rfl
        rw [h1, h2]; simp only [hlt_eq]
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
        split
        · rename_i hdiff
          have hdeq : (mj_bit + 2 - ch_bit - bw) % 2 = bitOf fib m := by simpa using hdiff
          have hlt4 : ((bitOf a2 m + bitOf c6 m + cy) / 2) * 2 + (if mj_bit < ch_bit + bw then 1 else 0) < 4 := by
            split <;> omega
          exact ⟨fun ⟨h1, _⟩ => ⟨h1, hdeq⟩, fun ⟨h1, _⟩ => ⟨h1, h1 ▸ hlt4⟩⟩
        · rename_i hdiff
          exact ⟨fun ⟨h1, hlt⟩ => by omega, fun ⟨_, hd⟩ => absurd (by simp [hd]) hdiff⟩
      have hbw_eq : (mjm + 2^m - chm) / 2^m = 1 - bw := by
        dsimp only [bw]; split <;> rename_i hlt
        · exact Nat.div_eq_of_lt (by omega)
        · have heq : mjm + 2^m - chm = (mjm - chm) + 2^m * 1 := by omega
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
      have hpow_r : 2^(m + 1) = 2^m * 2 := Nat.pow_succ 2 m
      constructor
      · rw [hsEnd_eq]
        constructor
        · intro htr
          rw [hsnoc m 0 0 _ (by omega)] at htr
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
          rw [hsnoc m 0 0 _ (by omega)]
          refine ⟨sMidE, hiff_m.2 hlo_eq, ?_⟩
          rw [Nat.zero_add]
          exact (hstep_iff _).2 ⟨rfl, hd_eq⟩
      · intro sOut htr
        rw [hsEnd_eq]
        rw [hsnoc m 0 0 _ (by omega)] at htr
        rcases htr with ⟨sMid, htr_m, hsout_eq, hsout_lt⟩
        have hsm : sMid = sMidE := huniq_m sMid htr_m
        subst hsm
        rw [Nat.zero_add] at hsout_eq
        exact ((hstep_iff sOut).1 ⟨hsout_eq, hsout_lt⟩).1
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


end E8SuperStage3


-- ============================================================================
-- SECTION 2 (Part A): Exact 3-Chunk Family, TW6 4,608/32,768 Partition,
--                     Greedy Covers N=7,8,12,24,28, Exact H(F), v9.1b Ledger
-- ============================================================================

section PartAF0Twins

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

def chunk2Triple (w2 ba22 : Nat) : Nat × Nat × Nat :=
  let a3_2 := (0x2c4 + 1024 - w2 - ba22) % 1024
  let e7_2 := (a3_2 + 0x1c7 + ba22) % 1024
  let m2 := maj10 0x07f 0x358 a3_2
  let c6_2 := (0x2e6 + 1024 - m2 - 1) % 1024
  (a3_2, e7_2, c6_2)


-- ============================================================================
-- Verified bitsliced GMP-Nat NFA engine (pure kernel, zero set_option,
-- Lean 4.35+ compatible; proves bit-exact equivalence to nfaRunBits / nfaCountBits)
-- ============================================================================

private def bNat (b : Bool) : Nat := if b then 1 else 0

private theorem bitOf_eq_bNat (x i : Nat) : bitOf x i = bNat (x.testBit i) := by
  rw [testBit_eq_mod2]
  unfold bitOf bNat
  have hm : (x / 2^i) % 2 = 0 ∨ (x / 2^i) % 2 = 1 := by omega
  rcases hm with hm | hm <;> simp [hm]

private theorem testBit_eq_bitOf_one (x i : Nat) : x.testBit i = (bitOf x i == 1) := by
  rw [bitOf_eq_bNat]; cases x.testBit i <;> rfl

private def bsStepOne (M a4 a3 c6 e8 e7 fi ms : Nat) (cy bw a2 : Nat) (acc : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  let nc6 := M ^^^ c6; let ne8 := M ^^^ e8
  let e6 := if (cy + a2) % 2 == 0 then c6 else nc6
  let cyo := match cy, a2 with | 0, 0 => 0 | 1, 1 => M | _, _ => c6
  let mj := if a2 == 0 then a4 &&& a3 else a4 ||| a3
  let chi := (e8 &&& e7) ||| (ne8 &&& e6)
  let diff := (mj ^^^ chi) ^^^ (if bw == 1 then M else 0)
  let ok := ms &&& (M ^^^ (diff ^^^ fi))
  let bwo := if bw == 0 then (M ^^^ mj) &&& chi else (M ^^^ mj) ||| chi
  let ncyo := M ^^^ cyo; let nbwo := M ^^^ bwo
  (acc.1 ||| ((ok &&& ncyo) &&& nbwo),
   acc.2.1 ||| ((ok &&& ncyo) &&& bwo),
   acc.2.2.1 ||| ((ok &&& cyo) &&& nbwo),
   acc.2.2.2 ||| ((ok &&& cyo) &&& bwo))

private def bsStep (M a4 a3 c6 e8 e7 fi : Nat) (m : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let r0 := bsStepOne M a4 a3 c6 e8 e7 fi m.1 0 0 0 (0, 0, 0, 0)
  let r1 := bsStepOne M a4 a3 c6 e8 e7 fi m.1 0 0 1 r0
  let r2 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.1 0 1 0 r1
  let r3 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.1 0 1 1 r2
  let r4 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.2.1 1 0 0 r3
  let r5 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.2.1 1 0 1 r4
  let r6 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.2.2 1 1 0 r5
  bsStepOne M a4 a3 c6 e8 e7 fi m.2.2.2 1 1 1 r6

private def bsRun (M i0 : Nat) (a4s a3s c6s e8s e7s : List Nat) (f : Nat) (m : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  match a4s, a3s, c6s, e8s, e7s with
  | a4 :: r4, a3 :: r3, c6 :: rc, e8 :: r8, e7 :: r7 =>
    let fi := if (f >>> i0) % 2 == 1 then M else 0
    bsRun M (i0 + 1) r4 r3 rc r8 r7 f (bsStep M a4 a3 c6 e8 e7 fi m)
  | _, _, _, _, _ => m

private theorem bsRun_step (M i0 a4 a3 c6 e8 e7 : Nat) (r4 r3 rc r8 r7 : List Nat) (f : Nat) (m m' : Nat × Nat × Nat × Nat)
    (h : bsStep M a4 a3 c6 e8 e7 (if (f >>> i0) % 2 == 1 then M else 0) m = m') :
    bsRun M i0 (a4 :: r4) (a3 :: r3) (c6 :: rc) (e8 :: r8) (e7 :: r7) f m =
    bsRun M (i0 + 1) r4 r3 rc r8 r7 f m' := by rw [bsRun, h]

private theorem bool_trans_eq :
    ∀ (a4 a3 c6 e8 e7 fi cy bw a2 : Bool),
      let cyN := bNat cy; let bwN := bNat bw; let a2N := bNat a2
      let e6 := if (cyN + a2N) % 2 == 0 then c6 else !c6
      let cyo := match cyN, a2N with | 0, 0 => false | 1, 1 => true | _, _ => c6
      let mj := if a2N == 0 then a4 && a3 else a4 || a3
      let chi := (e8 && e7) || ((!e8) && e6)
      let diff := (mj ^^ chi) ^^ bw
      let ok := !(diff ^^ fi)
      let bwo := if bwN == 0 then (!mj) && chi else (!mj) || chi
      let t := nfaStepBit (bNat a4) (bNat a3) (bNat c6) (bNat e8) (bNat e7) (bNat fi) (cyN * 2 + bwN) a2N
      ((ok && !cyo && !bwo) = (t == 0)) ∧
      ((ok && !cyo && bwo) = (t == 1)) ∧
      ((ok && cyo && !bwo) = (t == 2)) ∧
      ((ok && cyo && bwo) = (t == 3)) := by
  decide

private theorem bool_step_one_eq (a4 a3 c6 e8 e7 fi ms cy bw a2 : Bool) (acc : Mask4) :
    let cyN := bNat cy; let bwN := bNat bw; let a2N := bNat a2
    let e6 := if (cyN + a2N) % 2 == 0 then c6 else !c6
    let cyo := match cyN, a2N with | 0, 0 => false | 1, 1 => true | _, _ => c6
    let mj := if a2N == 0 then a4 && a3 else a4 || a3
    let chi := (e8 && e7) || ((!e8) && e6)
    let diff := (mj ^^ chi) ^^ bw
    let ok := ms && !(diff ^^ fi)
    let bwo := if bwN == 0 then (!mj) && chi else (!mj) || chi
    (acc.1 || (ok && !cyo && !bwo),
     acc.2.1 || (ok && !cyo && bwo),
     acc.2.2.1 || (ok && cyo && !bwo),
     acc.2.2.2 || (ok && cyo && bwo)) =
    if !ms then acc
    else
      let t := nfaStepBit (bNat a4) (bNat a3) (bNat c6) (bNat e8) (bNat e7) (bNat fi) (cyN * 2 + bwN) a2N
      if t < 4 then m4Set acc t else acc := by
  rcases bool_trans_eq a4 a3 c6 e8 e7 fi cy bw a2 with ⟨e0, e1, e2, e3⟩
  cases ms
  · simp
  · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [e0, e1, e2, e3]
    generalize nfaStepBit (bNat a4) (bNat a3) (bNat c6) (bNat e8) (bNat e7) (bNat fi) (bNat cy * 2 + bNat bw) (bNat a2) = t
    cases t with
    | zero => simp [m4Set]
    | succ t => cases t with
      | zero => simp [m4Set]
      | succ t => cases t with
        | zero => simp [m4Set]
        | succ t => cases t with
          | zero => simp [m4Set]
          | succ t => simp [show ¬(t + 1 + 1 + 1 + 1 < 4) by omega]

private theorem bsStepOne_testBit (M a4 a3 c6 e8 e7 fi ms : Nat) (cy bw a2 : Bool)
    (acc : Nat × Nat × Nat × Nat) (j : Nat) (hM : M.testBit j = true) :
    let r := bsStepOne M a4 a3 c6 e8 e7 fi ms (bNat cy) (bNat bw) (bNat a2) acc
    (r.1.testBit j, r.2.1.testBit j, r.2.2.1.testBit j, r.2.2.2.testBit j) =
    if !ms.testBit j then (acc.1.testBit j, acc.2.1.testBit j, acc.2.2.1.testBit j, acc.2.2.2.testBit j)
    else
      let t := nfaStepBit (bNat (a4.testBit j)) (bNat (a3.testBit j)) (bNat (c6.testBit j))
                 (bNat (e8.testBit j)) (bNat (e7.testBit j)) (bNat (fi.testBit j)) (bNat cy * 2 + bNat bw) (bNat a2)
      if t < 4 then m4Set (acc.1.testBit j, acc.2.1.testBit j, acc.2.2.1.testBit j, acc.2.2.2.testBit j) t
      else (acc.1.testBit j, acc.2.1.testBit j, acc.2.2.1.testBit j, acc.2.2.2.testBit j) := by
  have hb := bool_step_one_eq (a4.testBit j) (a3.testBit j) (c6.testBit j) (e8.testBit j) (e7.testBit j) (fi.testBit j) (ms.testBit j) cy bw a2 (acc.1.testBit j, acc.2.1.testBit j, acc.2.2.1.testBit j, acc.2.2.2.testBit j)
  cases cy <;> cases bw <;> cases a2 <;>
    simpa [bsStepOne, bNat, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hM] using hb

private def m4OfNat4 (m : Nat × Nat × Nat × Nat) (j : Nat) : Mask4 :=
  (m.1.testBit j, m.2.1.testBit j, m.2.2.1.testBit j, m.2.2.2.testBit j)

private theorem m4Set_eq_ite (m : Mask4) (t : Nat) : (if t < 4 then m4Set m t else m) = m4Set m t := by
  split
  · rfl
  · rename_i h; match t, h with | 0, h => omega | 1, h => omega | 2, h => omega | 3, h => omega | _ + 4, _ => rfl

private theorem v4AddAt_eq_ite (v : Vec4) (t val : Nat) : (if t < 4 then v4AddAt v t val else v) = v4AddAt v t val := by
  split
  · rfl
  · rename_i h; match t, h with | 0, h => omega | 1, h => omega | 2, h => omega | 3, h => omega | _ + 4, _ => rfl

private theorem bsStep_testBit (M a4 a3 c6 e8 e7 fi : Nat) (m : Nat × Nat × Nat × Nat) (j : Nat)
    (hM : M.testBit j = true) :
    m4OfNat4 (bsStep M a4 a3 c6 e8 e7 fi m) j =
    nfaStepMask4 (bNat (a4.testBit j)) (bNat (a3.testBit j)) (bNat (c6.testBit j))
      (bNat (e8.testBit j)) (bNat (e7.testBit j)) (bNat (fi.testBit j)) (m4OfNat4 m j) := by
  unfold bsStep nfaStepMask4 m4OfNat4
  rw [show (1:Nat) = bNat true from rfl, show (0:Nat) = bNat false from rfl]
  repeat rw [bsStepOne_testBit M a4 a3 c6 e8 e7 fi _ _ _ _ _ j hM]
  simp only [m4Get, bNat, m4Empty]
  cases m.1.testBit j <;> cases m.2.1.testBit j <;> cases m.2.2.1.testBit j <;> cases m.2.2.2.testBit j <;> simp [m4Set_eq_ite]

private theorem bsRun_testBit (M nb i0 a4 a3 c6 e8 e7 f : Nat)
    (a4s a3s c6s e8s e7s : List Nat) (m : Nat × Nat × Nat × Nat) (j : Nat)
    (hM : M.testBit j = true)
    (hlen : a4s.length = nb ∧ a3s.length = nb ∧ c6s.length = nb ∧ e8s.length = nb ∧ e7s.length = nb)
    (hpl : ∀ k, k < nb →
      bNat ((a4s.getD k 0).testBit j) = bitOf a4 (i0 + k) ∧
      bNat ((a3s.getD k 0).testBit j) = bitOf a3 (i0 + k) ∧
      bNat ((c6s.getD k 0).testBit j) = bitOf c6 (i0 + k) ∧
      bNat ((e8s.getD k 0).testBit j) = bitOf e8 (i0 + k) ∧
      bNat ((e7s.getD k 0).testBit j) = bitOf e7 (i0 + k)) :
    m4OfNat4 (bsRun M i0 a4s a3s c6s e8s e7s f m) j =
    nfaRunBits nb i0 a4 a3 c6 e8 e7 f (m4OfNat4 m j) := by
  induction nb generalizing i0 a4s a3s c6s e8s e7s m with
  | zero =>
    rcases hlen with ⟨h1, h2, h3, h4, h5⟩
    cases a4s <;> cases a3s <;> cases c6s <;> cases e8s <;> cases e7s <;> simp_all [bsRun, nfaRunBits]
  | succ k ih =>
    rcases hlen with ⟨h1, h2, h3, h4, h5⟩
    cases a4s with | nil => simp at h1 | cons x4 r4 =>
    cases a3s with | nil => simp at h2 | cons x3 r3 =>
    cases c6s with | nil => simp at h3 | cons xc rc =>
    cases e8s with | nil => simp at h4 | cons x8 r8 =>
    cases e7s with | nil => simp at h5 | cons x7 r7 =>
    have hp0 := hpl 0 (by omega)
    simp only [List.getD_cons_zero, Nat.add_zero] at hp0
    have hfi : bNat ((if (f >>> i0) % 2 == 1 then M else 0).testBit j) = bitOf f i0 := by
      have hf : (f >>> i0) % 2 = bitOf f i0 := by rw [Nat.shiftRight_eq_div_pow]; rfl
      rw [hf]
      have hlt : bitOf f i0 = 0 ∨ bitOf f i0 = 1 := by unfold bitOf; omega
      rcases hlt with h | h <;> simp [h, bNat, hM]
    simp only [bsRun, nfaRunBits]
    have hstep := bsStep_testBit M x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) m j hM
    have hih := ih (i0 + 1) r4 r3 rc r8 r7 (bsStep M x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) m)
          ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5⟩
          (fun idx hidx => by have hp := hpl (idx + 1) (by omega); simp only [List.getD_cons_succ] at hp; rw [show i0 + 1 + idx = i0 + (idx + 1) from by omega]; exact hp)
    rw [hih]
    rw [hstep, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2, hfi]
    cases hne : m4NonEmpty (m4OfNat4 m j)
    · have hem : m4OfNat4 m j = m4Empty := by
        cases hm : m4OfNat4 m j with | mk a b => cases b with | mk b c => cases c with | mk c d => simp [hm, m4NonEmpty] at hne; simp [m4Empty, hne]
      rw [hem]
      have hzs : ∀ a4i a3i c6i e8i e7i fi, nfaStepMask4 a4i a3i c6i e8i e7i fi m4Empty = m4Empty := fun _ _ _ _ _ _ => by simp [nfaStepMask4, m4Get, m4Empty]
      have hzr : ∀ n i0' m', m' = m4Empty → nfaRunBits n i0' a4 a3 c6 e8 e7 f m' = m4Empty := fun n => by
        induction n with | zero => intro _ _ hm; exact hm | succ n ih' => intro i0' m' hm; simp [nfaRunBits, hm, m4NonEmpty, m4Empty]
      rw [hzs, hzr _ _ _ rfl]; rfl
    · rfl

-- Log-depth lane mask & lane-1 initializer for packed GMP-Nat counting
private def spreadMask : Nat → Nat → Nat → Nat
  | 0, bw, m => if m % 2 == 1 then (1 <<< bw) - 1 else 0
  | d + 1, bw, m =>
    let k := 2^d
    spreadMask d bw m ||| ((spreadMask d bw (m >>> k)) <<< (k * bw))

private theorem spreadMask_lt (d bw m : Nat) : spreadMask d bw m < 2^(2^d * bw) := by
  induction d generalizing m with
  | zero =>
    simp only [spreadMask, Nat.pow_zero, Nat.one_mul, Nat.shiftLeft_eq]
    split <;> have := Nat.two_pow_pos bw <;> omega
  | succ d ih =>
    simp only [spreadMask]
    have hsplit : 2^(d + 1) * bw = 2^d * bw + 2^d * bw := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    have hpow : 2^(2^(d + 1) * bw) = 2^(2^d * bw) * 2^(2^d * bw) := by rw [← Nat.pow_add, hsplit]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le (ih m) (Nat.pow_le_pow_right (by omega) (by rw [hsplit]; omega))
    · rw [Nat.shiftLeft_eq, hpow]
      exact Nat.mul_lt_mul_of_pos_right (ih (m >>> 2^d)) (Nat.two_pow_pos _)

private theorem spreadMask_testBit (d bw m i : Nat) (hbw : 0 < bw) (hi : i < 2^d * bw) :
    (spreadMask d bw m).testBit i = m.testBit (i / bw) := by
  induction d generalizing m i with
  | zero =>
    simp only [spreadMask, Nat.pow_zero, Nat.one_mul, Nat.shiftLeft_eq] at hi ⊢
    rw [Nat.div_eq_of_lt hi]
    have h1 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases h1 with h | h
    · simp [h, Nat.testBit_zero]
    · simp only [h, beq_self_eq_true, ↓reduceIte, Nat.testBit_two_pow_sub_one, Nat.testBit_zero]
      simp [hi]
  | succ d ih =>
    simp only [spreadMask, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hsplit : 2^(d + 1) * bw = 2^d * bw + 2^d * bw := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    by_cases hlt : i < 2^d * bw
    · have hge : ¬(i ≥ 2^d * bw) := by omega
      simp only [hge, decide_false, Bool.false_and, Bool.or_false]
      exact ih m i hlt
    · have hge : i ≥ 2^d * bw := by omega
      have hlo_f : (spreadMask d bw m).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (spreadMask_lt d bw m) (Nat.pow_le_pow_right (by omega) hge))
      simp only [hlo_f, Bool.false_or, hge, decide_true, Bool.true_and]
      rw [ih (m >>> 2^d) (i - 2^d * bw) (by omega), Nat.testBit_shiftRight]
      congr 1
      have heq : (i - 2^d * bw) + 2^d * bw = i := by omega
      have hdiv := Nat.add_mul_div_right (i - 2^d * bw) (2^d) hbw
      rw [heq] at hdiv
      rw [hdiv, Nat.add_comm]

private def spreadOne : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, bw => spreadOne d bw ||| (spreadOne d bw <<< (2^d * bw))

private def laneVal (bw x j : Nat) : Nat := (x >>> (j * bw)) % 2^bw

private theorem spreadOne_lt (d bw : Nat) (hbw : 0 < bw) : spreadOne d bw < 2^(2^d * bw) := by
  induction d with
  | zero =>
    simp only [spreadOne, Nat.pow_zero, Nat.one_mul]
    have : 2 ≤ 2^bw := by calc 2 = 2^1 := by omega
      _ ≤ 2^bw := Nat.pow_le_pow_right (by omega) hbw
    omega
  | succ d ih =>
    simp only [spreadOne]
    have hsplit : 2^(d + 1) * bw = 2^d * bw + 2^d * bw := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    have hpow : 2^(2^(d + 1) * bw) = 2^(2^d * bw) * 2^(2^d * bw) := by rw [← Nat.pow_add, hsplit]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by rw [hsplit]; omega))
    · rw [Nat.shiftLeft_eq, hpow]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private theorem spreadOne_laneVal (d bw j : Nat) (hbw : 0 < bw) (hj : j < 2^d) :
    laneVal bw (spreadOne d bw) j = 1 := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < bw
  · have hbit : ∀ d' i, i < 2^d' * bw → (spreadOne d' bw).testBit i = decide (i % bw = 0) := by
      intro d'; induction d' with
      | zero =>
        intro i hi; simp only [spreadOne, Nat.pow_zero, Nat.one_mul] at hi ⊢
        cases i with
        | zero => simp
        | succ i =>
          have hlt2 : 1 < 2^(i + 1) := by
            calc 1 < 2^1 := by omega
              _ ≤ 2^(i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow hlt2, Nat.mod_eq_of_lt (by omega)]; simp
      | succ d' ih' =>
        intro i hi; simp only [spreadOne, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hsplit : 2^(d' + 1) * bw = 2^d' * bw + 2^d' * bw := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
        by_cases hlt : i < 2^d' * bw
        · simp [show ¬(i ≥ 2^d' * bw) by omega, ih' i hlt]
        · have hge : i ≥ 2^d' * bw := by omega
          have hlo : (spreadOne d' bw).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (spreadOne_lt d' bw hbw) (Nat.pow_le_pow_right (by omega) hge))
          rw [hlo]; simp only [Bool.false_or, hge, decide_true, Bool.true_and, ih' (i - 2^d' * bw) (by omega)]
          have heq : (i - 2^d' * bw) + 2^d' * bw = i := by omega
          have hm := Nat.add_mul_mod_self_right (i - 2^d' * bw) (2^d') bw
          rw [heq] at hm; rw [hm]
    have hi : j * bw + k < 2^d * bw := by
      have : (j + 1) * bw ≤ 2^d * bw := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_shiftRight, hbit d _ hi]
    have hm : (j * bw + k) % bw = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    rw [hm]; cases k with
    | zero => simp
    | succ n =>
      have hlt2 : 1 < 2^(n + 1) :=
        Nat.lt_of_lt_of_le (by omega : 1 < 2^1) (Nat.pow_le_pow_right (by omega) (by omega))
      simp only [Nat.succ_ne_zero, decide_false]; exact (Nat.testBit_lt_two_pow hlt2).symm
  · have hlt2 : 1 < 2^bw := by
      calc 1 < 2^1 := by omega
        _ ≤ 2^bw := Nat.pow_le_pow_right (by omega) hbw
    simp [Nat.testBit_mod_two_pow, hk]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (show 0 < 2 by omega) (show bw ≤ k by omega)))

private theorem laneVal_gate (d bw v m j : Nat) (hbw : 0 < bw) (hj : j < 2^d) :
    laneVal bw (v &&& spreadMask d bw m) j = if m.testBit j then laneVal bw v j else 0 := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < bw
  · have hi : j * bw + k < 2^d * bw := by
      have : (j + 1) * bw ≤ 2^d * bw := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hdiv : (j * bw + k) / bw = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbw, Nat.div_eq_of_lt hk, Nat.zero_add]
    cases hm : m.testBit j <;>
      simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and,
            spreadMask_testBit d bw m (j * bw + k) hbw hi, hdiv, hm, hk]
  · cases m.testBit j <;> simp [Nat.testBit_mod_two_pow, hk]

private theorem add_div_no_carry (bw n a b : Nat)
    (h : ∀ j, j < n → laneVal bw a j + laneVal bw b j < 2^bw) :
    (a + b) / 2^(n * bw) = a / 2^(n * bw) + b / 2^(n * bw) ∧
    (a + b) % 2^(n * bw) = a % 2^(n * bw) + b % 2^(n * bw) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rcases ih (fun j hj => h j (by omega)) with ⟨hdiv, hmod⟩
    let P := 2^(n * bw); let B := 2^bw
    have hP : 0 < P := Nat.two_pow_pos _; have hB : 0 < B := Nat.two_pow_pos _
    have hPB : 2^((n + 1) * bw) = P * B := by dsimp [P, B]; rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul]
    have hstep : a / P % B + b / P % B < B := by
      have hs := h n (by omega); unfold laneVal at hs; simp only [Nat.shiftRight_eq_div_pow] at hs; exact hs
    have hsplit : ∀ x, x = x % P + P * (x / P % B) + (P * B) * (x / (P * B)) ∧
                       x % (P * B) = x % P + P * (x / P % B) := fun x => by
      have h1 := Nat.div_add_mod x P; have h2 := Nat.div_add_mod (x / P) B
      have h3 : x / P / B = x / (P * B) := Nat.div_div_eq_div_mul x P B
      have hlo : x % P + P * (x / P % B) < P * B := by
        have hm1 : x % P < P := Nat.mod_lt _ hP
        have hm2 : x / P % B < B := Nat.mod_lt _ hB
        calc x % P + P * (x / P % B) < P + P * (x / P % B) := Nat.add_lt_add_right hm1 _
          _ = P * (x / P % B + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ P * B := Nat.mul_le_mul_left P hm2
      have heq : x = x % P + P * (x / P % B) + (P * B) * (x / (P * B)) := by
        rw [← h3]
        calc x = P * (x / P) + x % P := h1.symm
          _ = P * (B * (x / P / B) + x / P % B) + x % P := by rw [h2]
          _ = x % P + P * (x / P % B) + (P * B) * (x / P / B) := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
      exact ⟨heq, by
        have hm := Nat.add_mul_mod_self_left (x % P + P * (x / P % B)) (P * B) (x / (P * B))
        rw [← heq] at hm; rw [hm, Nat.mod_eq_of_lt hlo]⟩
    have ha := hsplit a; have hb := hsplit b
    have hsum_mod : a % P + b % P < P := by rw [← hmod]; exact Nat.mod_lt (a + b) hP
    have hlo_sum : (a % P + b % P) + P * (a / P % B + b / P % B) < P * B := by
      calc (a % P + b % P) + P * (a / P % B + b / P % B) < P + P * (a / P % B + b / P % B) := Nat.add_lt_add_right hsum_mod _
        _ = P * (a / P % B + b / P % B + 1) := by rw [Nat.mul_add P _ 1, Nat.mul_one]; omega
        _ ≤ P * B := Nat.mul_le_mul_left P hstep
    have hab : a + b = ((a % P + b % P) + P * (a / P % B + b / P % B)) +
                       (P * B) * (a / (P * B) + b / (P * B)) := by
      calc a + b = (a % P + P * (a / P % B) + (P * B) * (a / (P * B))) +
                   (b % P + P * (b / P % B) + (P * B) * (b / (P * B))) := by rw [← ha.1, ← hb.1]
        _ = _ := by rw [Nat.mul_add P, Nat.mul_add (P * B)]; omega
    rw [hPB]
    exact ⟨by rw [hab, Nat.add_mul_div_left _ _ (Nat.mul_pos hP hB), Nat.div_eq_of_lt hlo_sum, Nat.zero_add],
           by rw [hab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_sum, ha.2, hb.2, Nat.mul_add]; omega⟩

private theorem laneVal_add (bw a b j : Nat)
    (h : ∀ k, k ≤ j → laneVal bw a k + laneVal bw b k < 2^bw) :
    laneVal bw (a + b) j = laneVal bw a j + laneVal bw b j := by
  have hd := (add_div_no_carry bw j a b (fun k hk => h k (by omega))).1
  unfold laneVal; simp only [Nat.shiftRight_eq_div_pow]
  rw [hd, Nat.add_mod, Nat.mod_eq_of_lt]
  have := h j (Nat.le_refl j); unfold laneVal at this; simp only [Nat.shiftRight_eq_div_pow] at this
  exact this


private theorem or_two_mul (a x : Nat) : a ||| (2 * x) = a % 2 + 2 * (a / 2 ||| x) := by
  apply Nat.eq_of_testBit_eq; intro i; cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases ha with ha | ha <;> simp [ha, Nat.mul_mod_right, Nat.add_mul_mod_self_left]
  | succ i =>
    have hdiv : (a % 2 + 2 * (a / 2 ||| x)) / 2 = a / 2 ||| x := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt (Nat.mod_lt a (by omega)), Nat.zero_add]
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv, Nat.testBit_or]
    simp

private theorem or_shift_eq_add (a b s : Nat) (ha : a < 2^s) : a ||| (b <<< s) = a + b * 2^s := by
  induction s generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    simp [ha0]
  | succ s ih =>
    have hpow : 2^(s + 1) = 2 * 2^s := by rw [Nat.pow_succ]; omega
    have hsh : b <<< (s + 1) = 2 * (b <<< s) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
    rw [hsh, or_two_mul, ih (a / 2) (by omega), Nat.mul_add]
    have hm : a % 2 + 2 * (a / 2) = a := Nat.mod_add_div a 2
    rw [← Nat.add_assoc, hm, hpow, ← Nat.mul_assoc, Nat.mul_comm 2 b, Nat.mul_assoc]

private theorem spreadMask_mod (d bw x : Nat) : spreadMask d bw x = spreadMask d bw (x % 2^(2^d)) := by
  induction d generalizing x with
  | zero => simp [spreadMask]
  | succ d ih =>
    simp only [spreadMask]
    rw [ih x, ih (x >>> 2^d)]
    have hp : 2^(2^(d + 1)) = 2^(2^d) * 2^(2^d) := by rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    rw [hp]
    have h1 : x % (2^(2^d) * 2^(2^d)) % 2^(2^d) = x % 2^(2^d) := Nat.mod_mod_of_dvd x (Nat.dvd_mul_right _ _)
    have h2' : (x % (2^(2^d) * 2^(2^d))) / 2^(2^d) = (x / 2^(2^d)) % 2^(2^d) := by
      let q := 2^(2^d)
      have hq : 0 < q := Nat.two_pow_pos _
      have heq : x = (x % q + q * (x / q % q)) + (q * q) * (x / q / q) := by
        have a1 := Nat.div_add_mod x q; have a2 := Nat.div_add_mod (x / q) q
        rw [← a2, Nat.mul_add, ← Nat.mul_assoc] at a1; omega
      have hlt : x % q + q * (x / q % q) < q * q := by
        calc x % q + q * (x / q % q) < q + q * (x / q % q) := Nat.add_lt_add_right (Nat.mod_lt _ hq) _
          _ = q * (x / q % q + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ q * q := Nat.mul_le_mul_left q (Nat.mod_lt _ hq)
      have hmod_eq : x % (q * q) = x % q + q * (x / q % q) := by
        have hm := Nat.add_mul_mod_self_left (x % q + q * (x / q % q)) (q * q) (x / q / q)
        rw [← heq] at hm; rw [hm, Nat.mod_eq_of_lt hlt]
      rw [hmod_eq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq), Nat.zero_add]
    rw [ih (x % (2^(2^d) * 2^(2^d))), ih ((x % (2^(2^d) * 2^(2^d))) >>> 2^d)]
    simp only [Nat.shiftRight_eq_div_pow, h1, h2', Nat.mod_mod]

private theorem shiftRight_add_eq (m a b : Nat) : (m >>> a) >>> b = m >>> (a + b) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]

private theorem range'_256 : List.range' 0 256 =
    ((List.range' 0 32 ++ List.range' 32 32) ++ (List.range' 64 32 ++ List.range' 96 32)) ++
    ((List.range' 128 32 ++ List.range' 160 32) ++ (List.range' 192 32 ++ List.range' 224 32)) := by
  have hs : ∀ s m n, List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := fun _ _ _ => by simp
  rw [show (256:Nat) = 128 + 128 from rfl, hs, show (128:Nat) = 64 + 64 from rfl, hs, hs,
      show (64:Nat) = 32 + 32 from rfl, hs, hs, hs, hs]

private theorem lt_pow_add_or (a b p q : Nat) (ha : a < 2^p) (hb : b < 2^q) :
    a ||| (b <<< p) < 2^(p + q) := by
  apply Nat.or_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2^p) (2^q)]
  exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)

private theorem block4_mul_eq (f : Nat → Nat) (M C K : Nat) (_hK : 0 < K)
    (hfM : ∀ x, f x ≤ M) (hMC : M * C < 2^K) (hM_lt : M < 2^K) (m : Nat) :
    let d := f m ||| (f (m >>> 8) <<< K) ||| (f (m >>> 16) <<< (2 * K)) ||| (f (m >>> 24) <<< (3 * K))
    d * C = ((f m * C) ||| ((f (m >>> 8) * C) <<< K)) |||
            (((f (m >>> 16) * C) ||| ((f (m >>> 24) * C) <<< K)) <<< (2 * K)) := by
  have hf_lt : ∀ x, f x < 2^K := fun x => Nat.lt_of_le_of_lt (hfM x) hM_lt
  have hfc_lt : ∀ x, f x * C < 2^K := fun x => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right C (hfM x)) hMC
  have h01 : f m ||| (f (m >>> 8) <<< K) < 2^(2 * K) := by
    rw [Nat.two_mul]; exact lt_pow_add_or _ _ K K (hf_lt _) (hf_lt _)
  have h012 : f m ||| (f (m >>> 8) <<< K) ||| (f (m >>> 16) <<< (2 * K)) < 2^(3 * K) := by
    rw [show 3 * K = 2 * K + K from by omega]; exact lt_pow_add_or _ _ (2 * K) K h01 (hf_lt _)
  have hc01 : (f m * C) ||| ((f (m >>> 8) * C) <<< K) < 2^(2 * K) := by
    rw [Nat.two_mul]; exact lt_pow_add_or _ _ K K (hfc_lt _) (hfc_lt _)
  dsimp only
  rw [or_shift_eq_add _ _ (3 * K) h012, or_shift_eq_add _ _ (2 * K) h01, or_shift_eq_add _ _ K (hf_lt _)]
  rw [or_shift_eq_add _ _ (2 * K) hc01, or_shift_eq_add _ _ K (hfc_lt _), or_shift_eq_add _ _ K (hfc_lt _)]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [Nat.mul_right_comm _ (2^(3*K)) _, Nat.mul_right_comm _ (2^(2*K)) _, Nat.mul_right_comm _ (2^K) _]
  rw [show 2^(3*K) = 2^K * 2^(2*K) from by rw [← Nat.pow_add]; congr 1; omega]
  rw [Nat.add_mul, Nat.mul_right_comm _ (2^K) _]
  ac_rfl

private def dil8_13 (b : Nat) : Nat := ((b &&& 0xff) * 0x1001001001001001001001) &&& 0x80040020010008004002001
private def sf6_13 (m : Nat) : Nat :=
  if m == 0 then 0
  else
    ((dil8_13 m ||| (dil8_13 (m >>> 8) <<< 104) ||| (dil8_13 (m >>> 16) <<< 208) ||| (dil8_13 (m >>> 24) <<< 312))
    ||| ((dil8_13 (m >>> 32) ||| (dil8_13 (m >>> 40) <<< 104) ||| (dil8_13 (m >>> 48) <<< 208) ||| (dil8_13 (m >>> 56) <<< 312)) <<< 416)) * 0x1fff

private theorem dil8_13_mul_eq (b : Nat) : dil8_13 b * 0x1fff = spreadMask 3 13 b := by
  have hmod : dil8_13 b = dil8_13 (b % 256) := by
    unfold dil8_13; rw [Nat.and_two_pow_sub_one_eq_mod b 8, Nat.and_two_pow_sub_one_eq_mod (b % 256) 8, Nat.mod_mod]
  rw [hmod, spreadMask_mod 3 13 b]
  have hlt : b % 256 < 256 := Nat.mod_lt b (by omega)
  have hchk : (List.range' 0 256).all (fun x => dil8_13 x * 0x1fff == spreadMask 3 13 x) = true := by
    rw [range'_256]; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) (b % 256) (by simp [List.mem_range']; omega))

private theorem spreadMask_6_13_eq (m : Nat) : spreadMask 6 13 m = sf6_13 m := by
  unfold sf6_13
  by_cases hm0 : m = 0
  · subst hm0; simp [spreadMask]
  · simp only [show (m == 0) = false from decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    have hg_mul : ∀ x, (dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208) ||| (dil8_13 (x >>> 24) <<< 312)) * 0x1fff = spreadMask 5 13 x := fun x => by
      have h := block4_mul_eq dil8_13 0x80040020010008004002001 0x1fff 104 (by omega) (fun _ => Nat.and_le_right) (by decide) (by decide) x
      rw [h]; simp only [dil8_13_mul_eq]
      simp only [spreadMask, shiftRight_add_eq]
    have hlt_g : ∀ x, dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208) ||| (dil8_13 (x >>> 24) <<< 312) < 2^(2^5 * 13) := fun x => by
      have hd : ∀ y, dil8_13 y < 2^104 := fun y => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have h01 : dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) < 2^(104 + 104) := lt_pow_add_or _ _ 104 104 (hd _) (hd _)
      have h012 : dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208) < 2^(208 + 104) := lt_pow_add_or _ _ 208 104 h01 (hd _)
      have hsh : (208 + 104) + 104 = 2^5 * 13 := rfl
      have h0123 := lt_pow_add_or (dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208)) (dil8_13 (x >>> 24)) (208 + 104) 104 h012 (hd _)
      exact hsh ▸ h0123
    have hlt_g' : ∀ x, (dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208) ||| (dil8_13 (x >>> 24) <<< 312)) * 0x1fff < 2^(2^5 * 13) := fun x => by
      rw [hg_mul]; exact spreadMask_lt 5 13 x
    have h32 : ∀ x, (x >>> 32) >>> 8 = x >>> 40 ∧ (x >>> 32) >>> 16 = x >>> 48 ∧ (x >>> 32) >>> 24 = x >>> 56 :=
      fun x => ⟨shiftRight_add_eq x 32 8, shiftRight_add_eq x 32 16, shiftRight_add_eq x 32 24⟩
    rw [← (h32 m).1, ← (h32 m).2.1, ← (h32 m).2.2]
    rw [or_shift_eq_add _ _ (2^5 * 13) (hlt_g m), Nat.add_mul, Nat.mul_right_comm, ← or_shift_eq_add _ _ (2^5 * 13) (hlt_g' m), hg_mul, hg_mul]
    simp only [spreadMask]

private def dil8_9 (b : Nat) : Nat := ((b &&& 0xff) * 0x101010101010101) &&& 0x8040201008040201
private def sf5_9 (m : Nat) : Nat :=
  if m == 0 then 0
  else
    (dil8_9 m ||| (dil8_9 (m >>> 8) <<< 72) ||| (dil8_9 (m >>> 16) <<< 144) ||| (dil8_9 (m >>> 24) <<< 216)) * 0x1ff

private theorem dil8_9_mul_eq (b : Nat) : dil8_9 b * 0x1ff = spreadMask 3 9 b := by
  have hmod : dil8_9 b = dil8_9 (b % 256) := by
    unfold dil8_9; rw [Nat.and_two_pow_sub_one_eq_mod b 8, Nat.and_two_pow_sub_one_eq_mod (b % 256) 8, Nat.mod_mod]
  rw [hmod, spreadMask_mod 3 9 b]
  have hlt : b % 256 < 256 := Nat.mod_lt b (by omega)
  have hchk : (List.range' 0 256).all (fun x => dil8_9 x * 0x1ff == spreadMask 3 9 x) = true := by
    rw [range'_256]; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) (b % 256) (by simp [List.mem_range']; omega))

private theorem spreadMask_5_9_eq (m : Nat) : spreadMask 5 9 m = sf5_9 m := by
  unfold sf5_9
  by_cases hm0 : m = 0
  · subst hm0; simp [spreadMask]
  · simp only [show (m == 0) = false from decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    have h := block4_mul_eq dil8_9 0x8040201008040201 0x1ff 72 (by omega) (fun _ => Nat.and_le_right) (by decide) (by decide) m
    dsimp only at h; rw [h]; simp only [dil8_9_mul_eq]
    simp only [spreadMask, shiftRight_add_eq]

private def spreadMaskFast (d bw m : Nat) : Nat :=
  if d == 6 && bw == 13 then sf6_13 m
  else if d == 5 && bw == 9 then sf5_9 m
  else spreadMask d bw m

private theorem spreadMaskFast_eq (d bw m : Nat) : spreadMaskFast d bw m = spreadMask d bw m := by
  unfold spreadMaskFast
  by_cases h1 : d == 6 && bw == 13
  · rw [h1]; simp only [↓reduceIte]
    have hd : d = 6 := by simp [Bool.and_eq_true] at h1; exact h1.1
    have hb : bw = 13 := by simp [Bool.and_eq_true] at h1; exact h1.2
    subst hd; subst hb; exact (spreadMask_6_13_eq m).symm
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : d == 5 && bw == 9
    · rw [h2]; simp only [↓reduceIte]
      have hd : d = 5 := by simp [Bool.and_eq_true] at h2; exact h2.1
      have hb : bw = 9 := by simp [Bool.and_eq_true] at h2; exact h2.2
      subst hd; subst hb; exact (spreadMask_5_9_eq m).symm
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]

private def bsCntStepOne (M bw d a4 a3 c6 e8 e7 fi vs : Nat) (cy bw0 a2 : Nat) (acc : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  let nc6 := M ^^^ c6; let ne8 := M ^^^ e8
  let e6 := if (cy + a2) % 2 == 0 then c6 else nc6
  let cyo := match cy, a2 with | 0, 0 => 0 | 1, 1 => M | _, _ => c6
  let mj := if a2 == 0 then a4 &&& a3 else a4 ||| a3
  let chi := (e8 &&& e7) ||| (ne8 &&& e6)
  let diff := (mj ^^^ chi) ^^^ (if bw0 == 1 then M else 0)
  let ok := M ^^^ (diff ^^^ fi)
  let bwo := if bw0 == 0 then (M ^^^ mj) &&& chi else (M ^^^ mj) ||| chi
  let ncyo := M ^^^ cyo; let nbwo := M ^^^ bwo
  (acc.1 + (vs &&& spreadMaskFast d bw ((ok &&& ncyo) &&& nbwo)),
   acc.2.1 + (vs &&& spreadMaskFast d bw ((ok &&& ncyo) &&& bwo)),
   acc.2.2.1 + (vs &&& spreadMaskFast d bw ((ok &&& cyo) &&& nbwo)),
   acc.2.2.2 + (vs &&& spreadMaskFast d bw ((ok &&& cyo) &&& bwo)))

private def bsCntStep (M bw d a4 a3 c6 e8 e7 fi : Nat) (v : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let r0 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.1 0 0 0 (0, 0, 0, 0)
  let r1 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.1 0 0 1 r0
  let r2 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.1 0 1 0 r1
  let r3 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.1 0 1 1 r2
  let r4 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.1 1 0 0 r3
  let r5 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.1 1 0 1 r4
  let r6 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 0 r5
  bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 1 r6

private def bsCntRun (M bw d i0 : Nat) (a4s a3s c6s e8s e7s : List Nat) (f : Nat) (v : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  match a4s, a3s, c6s, e8s, e7s with
  | a4 :: r4, a3 :: r3, c6 :: rc, e8 :: r8, e7 :: r7 =>
    let fi := if (f >>> i0) % 2 == 1 then M else 0
    bsCntRun M bw d (i0 + 1) r4 r3 rc r8 r7 f (bsCntStep M bw d a4 a3 c6 e8 e7 fi v)
  | _, _, _, _, _ => v

private def v4OfNat4 (bw : Nat) (v : Nat × Nat × Nat × Nat) (j : Nat) : Vec4 :=
  (laneVal bw v.1 j, laneVal bw v.2.1 j, laneVal bw v.2.2.1 j, laneVal bw v.2.2.2 j)

private def v4SumBound (v : Vec4) (B : Nat) : Prop := v.1 + v.2.1 + v.2.2.1 + v.2.2.2 ≤ B

private theorem bsCntStepOne_laneVal (M bw d a4 a3 c6 e8 e7 fi vs : Nat) (cy bw0 a2 : Bool)
    (acc : Nat × Nat × Nat × Nat) (j : Nat) (hbw : 0 < bw) (hj : j < 2^d)
    (hM : ∀ k, k ≤ j → M.testBit k = true)
    (hcap : ∀ k, k ≤ j →
      laneVal bw acc.1 k + laneVal bw acc.2.1 k + laneVal bw acc.2.2.1 k + laneVal bw acc.2.2.2 k +
      laneVal bw vs k < 2^bw) :
    let r := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi vs (bNat cy) (bNat bw0) (bNat a2) acc
    v4OfNat4 bw r j =
      v4AddAt (v4OfNat4 bw acc j)
        (nfaStepBit (bNat (a4.testBit j)) (bNat (a3.testBit j)) (bNat (c6.testBit j))
          (bNat (e8.testBit j)) (bNat (e7.testBit j)) (bNat (fi.testBit j)) (bNat cy * 2 + bNat bw0) (bNat a2))
        (laneVal bw vs j) := by
  have hg : ∀ (msk : Nat) (k : Nat), k ≤ j →
      laneVal bw (vs &&& spreadMask d bw msk) k ≤ laneVal bw vs k := fun msk k hk => by
    rw [laneVal_gate d bw vs msk k hbw (by omega)]; split <;> omega
  have htr := bool_trans_eq (a4.testBit j) (a3.testBit j) (c6.testBit j) (e8.testBit j) (e7.testBit j) (fi.testBit j) cy bw0 a2
  rcases htr with ⟨e0, e1, e2, e3⟩
  unfold bsCntStepOne v4OfNat4; simp only [spreadMaskFast_eq]
  have hl0 : ∀ msk, laneVal bw (acc.1 + (vs &&& spreadMask d bw msk)) j = laneVal bw acc.1 j + laneVal bw (vs &&& spreadMask d bw msk) j :=
    fun msk => laneVal_add bw acc.1 _ j (fun k hk => by have := hcap k hk; have := hg msk k hk; omega)
  have hl1 : ∀ msk, laneVal bw (acc.2.1 + (vs &&& spreadMask d bw msk)) j = laneVal bw acc.2.1 j + laneVal bw (vs &&& spreadMask d bw msk) j :=
    fun msk => laneVal_add bw acc.2.1 _ j (fun k hk => by have := hcap k hk; have := hg msk k hk; omega)
  have hl2 : ∀ msk, laneVal bw (acc.2.2.1 + (vs &&& spreadMask d bw msk)) j = laneVal bw acc.2.2.1 j + laneVal bw (vs &&& spreadMask d bw msk) j :=
    fun msk => laneVal_add bw acc.2.2.1 _ j (fun k hk => by have := hcap k hk; have := hg msk k hk; omega)
  have hl3 : ∀ msk, laneVal bw (acc.2.2.2 + (vs &&& spreadMask d bw msk)) j = laneVal bw acc.2.2.2 j + laneVal bw (vs &&& spreadMask d bw msk) j :=
    fun msk => laneVal_add bw acc.2.2.2 _ j (fun k hk => by have := hcap k hk; have := hg msk k hk; omega)
  rw [hl0, hl1, hl2, hl3]
  simp only [laneVal_gate d bw vs _ j hbw hj]
  have hMj := hM j (Nat.le_refl j)
  cases cy <;> cases bw0 <;> cases a2 <;>
    simp only [bNat, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hMj,
               Bool.true_xor, Nat.zero_testBit,
               Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
               Nat.add_zero, Nat.zero_add,
               show (0 == 1) = false from rfl, show (1 == 0) = false from rfl,
               Bool.not_false, Bool.not_true] at e0 e1 e2 e3 ⊢
  all_goals
    rw [e0, e1, e2, e3]
    generalize nfaStepBit _ _ _ _ _ _ _ _ = t
    match t with
    | 0 => simp [v4AddAt] | 1 => simp [v4AddAt] | 2 => simp [v4AddAt] | 3 => simp [v4AddAt] | _ + 4 => simp [v4AddAt]

private theorem bsCntStepOne_sum_le (M bw d a4 a3 c6 e8 e7 fi vs : Nat) (cy bw0 a2 : Bool)
    (acc : Nat × Nat × Nat × Nat) (k : Nat) (hbw : 0 < bw) (hk : k < 2^d)
    (hM : ∀ k', k' ≤ k → M.testBit k' = true)
    (hcap : ∀ k', k' ≤ k →
      laneVal bw acc.1 k' + laneVal bw acc.2.1 k' + laneVal bw acc.2.2.1 k' + laneVal bw acc.2.2.2 k' +
      laneVal bw vs k' < 2^bw) :
    let r := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi vs (bNat cy) (bNat bw0) (bNat a2) acc
    laneVal bw r.1 k + laneVal bw r.2.1 k + laneVal bw r.2.2.1 k + laneVal bw r.2.2.2 k ≤
    laneVal bw acc.1 k + laneVal bw acc.2.1 k + laneVal bw acc.2.2.1 k + laneVal bw acc.2.2.2 k + laneVal bw vs k := by
  have h := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi vs cy bw0 a2 acc k hbw hk hM hcap
  have h1 := congrArg (fun w : Vec4 => w.1 + w.2.1 + w.2.2.1 + w.2.2.2) h
  dsimp only [v4OfNat4] at h1 ⊢
  rw [h1]
  match nfaStepBit (bNat (a4.testBit k)) (bNat (a3.testBit k)) (bNat (c6.testBit k)) (bNat (e8.testBit k)) (bNat (e7.testBit k)) (bNat (fi.testBit k)) (bNat cy * 2 + bNat bw0) (bNat a2) with
  | 0 => simp [v4AddAt]; omega | 1 => simp [v4AddAt]; omega | 2 => simp [v4AddAt]; omega | 3 => simp [v4AddAt]; omega | _ + 4 => simp [v4AddAt]

private theorem bsCntStep_laneVal (M bw d a4 a3 c6 e8 e7 fi : Nat)
    (v : Nat × Nat × Nat × Nat) (j : Nat) (hbw : 0 < bw) (hj : j < 2^d)
    (hM : ∀ k, k ≤ j → M.testBit k = true)
    (hcap : ∀ k, k ≤ j →
      2 * (laneVal bw v.1 k + laneVal bw v.2.1 k + laneVal bw v.2.2.1 k + laneVal bw v.2.2.2 k) < 2^bw) :
    let r := bsCntStep M bw d a4 a3 c6 e8 e7 fi v
    v4OfNat4 bw r j =
    nfaCountStep (bNat (a4.testBit j)) (bNat (a3.testBit j)) (bNat (c6.testBit j))
      (bNat (e8.testBit j)) (bNat (e7.testBit j)) (bNat (fi.testBit j)) (v4OfNat4 bw v j) ∧
    (laneVal bw r.1 j + laneVal bw r.2.1 j + laneVal bw r.2.2.1 j + laneVal bw r.2.2.2 j ≤
     2 * (laneVal bw v.1 j + laneVal bw v.2.1 j + laneVal bw v.2.2.1 j + laneVal bw v.2.2.2 j)) := by
  have hz : ∀ k, laneVal bw 0 k = 0 := fun k => by simp [laneVal]
  let fsum (x : Nat × Nat × Nat × Nat) (k : Nat) := laneVal bw x.1 k + laneVal bw x.2.1 k + laneVal bw x.2.2.1 k + laneVal bw x.2.2.2 k
  let r0 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.1 0 0 0 (0, 0, 0, 0)
  let r1 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.1 0 0 1 r0
  let r2 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.1 0 1 0 r1
  let r3 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.1 0 1 1 r2
  let r4 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.1 1 0 0 r3
  let r5 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.1 1 0 1 r4
  let r6 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 0 r5
  let r7 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 1 r6
  have s0 : ∀ k, k ≤ j → fsum r0 k ≤ laneVal bw v.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.1 false false false (0,0,0,0) k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := hcap k' (by omega); simp only [hz]; omega)
    exact (by simpa [fsum, r0, bNat, hz] using this)
  have s1 : ∀ k, k ≤ j → fsum r1 k ≤ 2 * laneVal bw v.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.1 false false true r0 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s0 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h0 := s0 k hk; change fsum r1 k ≤ fsum r0 k + laneVal bw v.1 k at this; omega
  have s2 : ∀ k, k ≤ j → fsum r2 k ≤ 2 * laneVal bw v.1 k + laneVal bw v.2.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.1 false true false r1 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s1 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h1 := s1 k hk; change fsum r2 k ≤ fsum r1 k + laneVal bw v.2.1 k at this; omega
  have s3 : ∀ k, k ≤ j → fsum r3 k ≤ 2 * laneVal bw v.1 k + 2 * laneVal bw v.2.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.1 false true true r2 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s2 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h2 := s2 k hk; change fsum r3 k ≤ fsum r2 k + laneVal bw v.2.1 k at this; omega
  have s4 : ∀ k, k ≤ j → fsum r4 k ≤ 2 * laneVal bw v.1 k + 2 * laneVal bw v.2.1 k + laneVal bw v.2.2.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.2.1 true false false r3 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s3 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h3 := s3 k hk; change fsum r4 k ≤ fsum r3 k + laneVal bw v.2.2.1 k at this; omega
  have s5 : ∀ k, k ≤ j → fsum r5 k ≤ 2 * laneVal bw v.1 k + 2 * laneVal bw v.2.1 k + 2 * laneVal bw v.2.2.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.2.1 true false true r4 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s4 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h4 := s4 k hk; change fsum r5 k ≤ fsum r4 k + laneVal bw v.2.2.1 k at this; omega
  have s6 : ∀ k, k ≤ j → fsum r6 k ≤ 2 * laneVal bw v.1 k + 2 * laneVal bw v.2.1 k + 2 * laneVal bw v.2.2.1 k + laneVal bw v.2.2.2 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.2.2 true true false r5 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s5 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h5 := s5 k hk; change fsum r6 k ≤ fsum r5 k + laneVal bw v.2.2.2 k at this; omega
  have s7 : fsum r7 j ≤ 2 * fsum v j := by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.2.2 true true true r6 j hbw hj hM (fun k' hk' => by have := s6 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
    have h6 := s6 j (Nat.le_refl j); change fsum r7 j ≤ fsum r6 j + laneVal bw v.2.2.2 j at this; dsimp only [fsum] at *; omega
  refine ⟨?_, s7⟩
  have eq7 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.2.2 true true true r6 j hbw hj hM (fun k' hk' => by have := s6 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq6 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.2.2 true true false r5 j hbw hj hM (fun k' hk' => by have := s5 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq5 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.2.1 true false true r4 j hbw hj hM (fun k' hk' => by have := s4 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq4 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.2.1 true false false r3 j hbw hj hM (fun k' hk' => by have := s3 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq3 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.1 false true true r2 j hbw hj hM (fun k' hk' => by have := s2 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq2 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.1 false true false r1 j hbw hj hM (fun k' hk' => by have := s1 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq1 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.1 false false true r0 j hbw hj hM (fun k' hk' => by have := s0 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq0 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.1 false false false (0,0,0,0) j hbw hj hM (fun k' hk' => by have := hcap k' hk'; simp only [hz]; omega)
  change v4OfNat4 bw r7 j = _
  simp only [bNat, ↓reduceIte, Bool.false_eq_true] at eq0 eq1 eq2 eq3 eq4 eq5 eq6 eq7
  change v4OfNat4 bw (bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 1 r6) j = _
  rw [eq7, eq6, eq5, eq4, eq3, eq2, eq1, eq0]
  have hz4 : v4OfNat4 bw (0, 0, 0, 0) j = v4Zero := by simp [v4OfNat4, v4Zero, hz]
  rw [hz4]
  unfold nfaCountStep; dsimp only [v4OfNat4, v4Get]
  have hadd0 : ∀ (acc : Vec4) (t : Nat), v4AddAt acc t 0 = acc := fun acc t => by
    match t with | 0 => simp [v4AddAt] | 1 => simp [v4AddAt] | 2 => simp [v4AddAt] | 3 => simp [v4AddAt] | _ + 4 => rfl
  by_cases h0 : laneVal bw v.1 j = 0 <;> by_cases h1 : laneVal bw v.2.1 j = 0 <;>
  by_cases h2 : laneVal bw v.2.2.1 j = 0 <;> by_cases h3 : laneVal bw v.2.2.2 j = 0 <;>
  simp [h0, h1, h2, h3, hadd0, Nat.add_zero, Nat.zero_add] <;>
  rfl

private theorem bsCntRun_laneVal (M bw d nb i0 a4 a3 c6 e8 e7 f : Nat)
    (a4s a3s c6s e8s e7s : List Nat) (v : Nat × Nat × Nat × Nat) (j : Nat) (B : Nat)
    (hbw : 0 < bw) (hj : j < 2^d)
    (hM : ∀ k, k ≤ j → M.testBit k = true)
    (hB : B * 2^nb < 2^bw)
    (hv : ∀ k, k ≤ j → laneVal bw v.1 k + laneVal bw v.2.1 k + laneVal bw v.2.2.1 k + laneVal bw v.2.2.2 k ≤ B)
    (hlen : a4s.length = nb ∧ a3s.length = nb ∧ c6s.length = nb ∧ e8s.length = nb ∧ e7s.length = nb)
    (hpl : ∀ idx, idx < nb →
      bNat ((a4s.getD idx 0).testBit j) = bitOf a4 (i0 + idx) ∧
      bNat ((a3s.getD idx 0).testBit j) = bitOf a3 (i0 + idx) ∧
      bNat ((c6s.getD idx 0).testBit j) = bitOf c6 (i0 + idx) ∧
      bNat ((e8s.getD idx 0).testBit j) = bitOf e8 (i0 + idx) ∧
      bNat ((e7s.getD idx 0).testBit j) = bitOf e7 (i0 + idx)) :
    v4OfNat4 bw (bsCntRun M bw d i0 a4s a3s c6s e8s e7s f v) j =
    nfaCountBits nb i0 a4 a3 c6 e8 e7 f (v4OfNat4 bw v j) := by
  induction nb generalizing i0 a4s a3s c6s e8s e7s v B with
  | zero =>
    rcases hlen with ⟨h1, h2, h3, h4, h5⟩
    cases a4s <;> cases a3s <;> cases c6s <;> cases e8s <;> cases e7s <;> simp_all [bsCntRun, nfaCountBits]
  | succ k ih =>
    rcases hlen with ⟨h1, h2, h3, h4, h5⟩
    cases a4s with | nil => simp at h1 | cons x4 r4 =>
    cases a3s with | nil => simp at h2 | cons x3 r3 =>
    cases c6s with | nil => simp at h3 | cons xc rc =>
    cases e8s with | nil => simp at h4 | cons x8 r8 =>
    cases e7s with | nil => simp at h5 | cons x7 r7 =>
    have hp0 := hpl 0 (by omega); simp only [List.getD_cons_zero, Nat.add_zero] at hp0
    have hfi : bNat ((if (f >>> i0) % 2 == 1 then M else 0).testBit j) = bitOf f i0 := by
      have hf : (f >>> i0) % 2 = bitOf f i0 := by rw [Nat.shiftRight_eq_div_pow]; rfl
      rw [hf]
      have hlt : bitOf f i0 = 0 ∨ bitOf f i0 = 1 := by unfold bitOf; omega
      rcases hlt with h | h <;> simp [h, bNat, hM j (Nat.le_refl j)]
    have h2B : (2 * B) * 2^k < 2^bw := by rw [Nat.pow_succ] at hB; rw [show 2 * B * 2^k = B * (2^k * 2) by ac_rfl]; exact hB
    have hstep_all : ∀ k', k' ≤ j →
        let r := bsCntStep M bw d x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) v
        laneVal bw r.1 k' + laneVal bw r.2.1 k' + laneVal bw r.2.2.1 k' + laneVal bw r.2.2.2 k' ≤ 2 * B := fun k' hk' => by
      have hcap' : ∀ k'', k'' ≤ k' →
          2 * (laneVal bw v.1 k'' + laneVal bw v.2.1 k'' + laneVal bw v.2.2.1 k'' + laneVal bw v.2.2.2 k'') < 2^bw :=
        fun k'' hk'' => by
          have := hv k'' (by omega)
          have hpow1 : 1 ≤ 2^k := Nat.two_pow_pos k
          calc 2 * (laneVal bw v.1 k'' + laneVal bw v.2.1 k'' + laneVal bw v.2.2.1 k'' + laneVal bw v.2.2.2 k'')
              ≤ 2 * B := Nat.mul_le_mul_left 2 this
            _ ≤ (2 * B) * 2^k := Nat.le_mul_of_pos_right _ hpow1
            _ < 2^bw := h2B
      have hs := (bsCntStep_laneVal M bw d x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) v k' hbw (by omega)
        (fun k'' hk'' => hM k'' (by omega)) hcap').2
      have := hv k' hk'; omega
    have hstep_j := (bsCntStep_laneVal M bw d x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) v j hbw hj hM
      (fun k'' hk'' => by
        have := hv k'' hk''; have hpow1 : 1 ≤ 2^k := Nat.two_pow_pos k
        calc 2 * (laneVal bw v.1 k'' + laneVal bw v.2.1 k'' + laneVal bw v.2.2.1 k'' + laneVal bw v.2.2.2 k'')
            ≤ 2 * B := Nat.mul_le_mul_left 2 this
          _ ≤ (2 * B) * 2^k := Nat.le_mul_of_pos_right _ hpow1
          _ < 2^bw := h2B)).1
    simp only [bsCntRun, nfaCountBits]
    rw [ih (i0 + 1) r4 r3 rc r8 r7 _ (2 * B) h2B hstep_all
          ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5⟩
          (fun idx hidx => by have hp := hpl (idx + 1) (by omega); simp only [List.getD_cons_succ] at hp; rw [show i0 + 1 + idx = i0 + (idx + 1) from by omega]; exact hp)]
    congr 1
    rw [hstep_j, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2, hfi]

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
private theorem w2Lit_split : w2Lit = [0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b] ++ [0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb] ++ [0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b] ++ [0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb] ++ [0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b] ++ [0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb] ++ [0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b] ++ [0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb] := rfl
private def M64 : Nat := 0xffffffffffffffff
private def M32 : Nat := 0xffffffff
private def M128 : Nat := 0xffffffffffffffffffffffffffffffff
private def w0a4P : List Nat := [0x0, 0xffffffffffffffff, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0]
private def w0a3P : List Nat := [0xaaaaaaaaaaaaaaaa, 0x6666666666666666, 0x1e1e1e1e1e1e1e1e, 0x101010101010101, 0xff00ff00ff00ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff0000ffff, 0xffffffffffffffff, 0xffffffff, 0xffffffffffffffff]
private def w0c6P : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff, 0xff00ff00ff00ff00, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff0000ffff0000, 0x0, 0xffffffff, 0xffffffff]
private def w0e8P : List Nat := [0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0]
private def w0e7P : List Nat := [0xaaaaaaaaaaaaaaaa, 0x9999999999999999, 0x8787878787878787, 0x7f7f7f7f7f7f7f7f, 0xff00ff00ff00ff, 0x0, 0x0, 0x0, 0xffff0000ffff0000, 0xffff0000ffff, 0xffffffff, 0xffffffffffffffff]
private def w2p_0_00_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]
private def w2p_0_00_a3 : List Nat := [0x0, 0xaaaaaaaa, 0x55555555, 0x0, 0xffffffff, 0x33333333, 0xffffffff, 0xf0f0f0f0]
private def w2p_0_00_c6 : List Nat := [0xffffffff, 0xaaaaaaaa, 0x0, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]
private def w2p_0_00_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]
private def w2p_0_00_e7 : List Nat := [0xffffffff, 0x55555555, 0x0, 0xffffffff, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]
private def w2p_0_01_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]
private def w2p_0_01_a3 : List Nat := [0x0, 0xaaaaaaaa, 0x55555555, 0xffffffff, 0x0, 0x33333333, 0xffffffff, 0xf0f0f0f0]
private def w2p_0_01_c6 : List Nat := [0xffffffff, 0xaaaaaaaa, 0x0, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]
private def w2p_0_01_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]
private def w2p_0_01_e7 : List Nat := [0xffffffff, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]
private def w2p_0_10_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]
private def w2p_0_10_a3 : List Nat := [0xffffffff, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0xffffffff, 0xf0f0f0f0]
private def w2p_0_10_c6 : List Nat := [0x0, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]
private def w2p_0_10_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]
private def w2p_0_10_e7 : List Nat := [0x0, 0x55555555, 0x0, 0xffffffff, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]
private def w2p_0_11_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]
private def w2p_0_11_a3 : List Nat := [0xffffffff, 0x55555555, 0x0, 0xffffffff, 0x0, 0x33333333, 0xffffffff, 0xf0f0f0f0]
private def w2p_0_11_c6 : List Nat := [0x0, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]
private def w2p_0_11_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]
private def w2p_0_11_e7 : List Nat := [0x0, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]
private def w2p_1_00_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]
private def w2p_1_00_a3 : List Nat := [0xffffffff, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0xffffffff, 0xf0f0f0f0]
private def w2p_1_00_c6 : List Nat := [0x0, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]
private def w2p_1_00_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]
private def w2p_1_00_e7 : List Nat := [0xffffffff, 0x55555555, 0x0, 0xffffffff, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]
private def w2p_1_01_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]
private def w2p_1_01_a3 : List Nat := [0xffffffff, 0x55555555, 0x0, 0xffffffff, 0x0, 0x33333333, 0xffffffff, 0xf0f0f0f0]
private def w2p_1_01_c6 : List Nat := [0x0, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]
private def w2p_1_01_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]
private def w2p_1_01_e7 : List Nat := [0xffffffff, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]
private def w2p_1_10_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]
private def w2p_1_10_a3 : List Nat := [0x0, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0xffffffff, 0xf0f0f0f0]
private def w2p_1_10_c6 : List Nat := [0xffffffff, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]
private def w2p_1_10_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]
private def w2p_1_10_e7 : List Nat := [0x0, 0x55555555, 0x0, 0xffffffff, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]
private def w2p_1_11_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]
private def w2p_1_11_a3 : List Nat := [0x0, 0x55555555, 0x0, 0xffffffff, 0x0, 0x33333333, 0xffffffff, 0xf0f0f0f0]
private def w2p_1_11_c6 : List Nat := [0xffffffff, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]
private def w2p_1_11_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]
private def w2p_1_11_e7 : List Nat := [0x0, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]
private def w2all_0_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff]
private def w2all_0_a3 : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x66666666666666666666666666666666, 0x11111111111111111111111111111111, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xffffffffffffffffffffffffffffffff, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff0000, 0xffffffffffff0000000000000000ffff]
private def w2all_0_c6 : List Nat := [0x55555555555555555555555555555555, 0x66666666666666666666666666666666, 0x88888888888888888888888888888888, 0xffffffffffffffffffffffffffffffff, 0x0, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffffffff00000000ffffffff0000, 0xffffffffffffffff000000000000]
private def w2all_0_e8 : List Nat := [0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff]
private def w2all_0_e7 : List Nat := [0x55555555555555555555555555555555, 0x33333333333333333333333333333333, 0x0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xffffffffffffffffffffffffffffffff, 0xff00ff00ff00ff00ff00ff00ff00ff, 0x0, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff0000, 0xffffffffffffffff0000]
private def w2all_1_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff]
private def w2all_1_a3 : List Nat := [0x55555555555555555555555555555555, 0x33333333333333333333333333333333, 0x0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xffffffffffffffffffffffffffffffff, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff0000, 0xffffffffffff0000000000000000ffff]
private def w2all_1_c6 : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x33333333333333333333333333333333, 0xcccccccccccccccccccccccccccccccc, 0xffffffffffffffffffffffffffffffff, 0x0, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffffffff00000000ffffffff0000, 0xffffffffffffffff000000000000]
private def w2all_1_e8 : List Nat := [0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff]
private def w2all_1_e7 : List Nat := [0x55555555555555555555555555555555, 0x33333333333333333333333333333333, 0x0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xffffffffffffffffffffffffffffffff, 0xff00ff00ff00ff00ff00ff00ff00ff, 0x0, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff0000, 0xffffffffffffffff0000]


private theorem andNat_eq_and (d a b : Nat) : andNat d a b = (a &&& b) % 2^d := by
  induction d generalizing a b with | zero => simp [andNat, Nat.mod_one] | succ d ih =>
    simp only [andNat, ih]; apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero =>
      simp only [Nat.testBit_mod_two_pow, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.testBit_and]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [ha, hb, Nat.testBit_zero]
    | succ i =>
      have hdiv : ((if a % 2 == 1 then b % 2 else 0) + 2 * ((a / 2 &&& b / 2) % 2^d)) / 2 = (a / 2 &&& b / 2) % 2^d := by
        have hlt : (if a % 2 == 1 then b % 2 else 0) < 2 := by split <;> omega
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [Nat.testBit_succ, hdiv, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      have hlt : (i + 1 < d + 1) ↔ (i < d) := by omega
      rw [show decide (i + 1 < d + 1) = decide (i < d) from by simp [hlt]]
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
private theorem xorNat_eq_xor (d a b : Nat) : xorNat d a b = (a ^^^ b) % 2^d := by
  induction d generalizing a b with | zero => simp [xorNat, Nat.mod_one] | succ d ih =>
    simp only [xorNat, ih]; apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero =>
      simp only [Nat.testBit_mod_two_pow, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.testBit_xor]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [ha, hb, Nat.testBit_zero]
    | succ i =>
      have hdiv : ((if a % 2 == b % 2 then 0 else 1) + 2 * ((a / 2 ^^^ b / 2) % 2^d)) / 2 = (a / 2 ^^^ b / 2) % 2^d := by
        have hlt : (if a % 2 == b % 2 then 0 else 1) < 2 := by split <;> omega
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [Nat.testBit_succ, hdiv, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      have hlt : (i + 1 < d + 1) ↔ (i < d) := by omega
      rw [show decide (i + 1 < d + 1) = decide (i < d) from by simp [hlt]]
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]
private theorem maj12_eq_fast (a b c : Nat) : maj12 a b c = ((a &&& b) ^^^ ((a &&& c) ^^^ (b &&& c))) % 4096 := by
  unfold maj12; simp only [andNat_eq_and, xorNat_eq_xor]; apply Nat.eq_of_testBit_eq; intro i
  rw [show (4096:Nat) = 2^12 from rfl]
  by_cases hi : i < 12 <;> simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_and, hi, decide_true, decide_false, Bool.true_and, Bool.false_and]
private theorem maj10_eq_fast (a b c : Nat) : maj10 a b c = ((a &&& b) ^^^ ((a &&& c) ^^^ (b &&& c))) % 1024 := by
  unfold maj10; simp only [andNat_eq_and, xorNat_eq_xor]; apply Nat.eq_of_testBit_eq; intro i
  rw [show (1024:Nat) = 2^10 from rfl]
  by_cases hi : i < 10 <;> simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_and, hi, decide_true, decide_false, Bool.true_and, Bool.false_and]

private theorem w0_planes_ok : ∀ j, j < 64 → ∀ k, k < 12 →
    let (a3, e7, c6, _) := chunk0Triple (w0Lit.getD j 0)
    bNat ((w0a4P.getD k 0).testBit j) = bitOf 0x19a k ∧
    bNat ((w0a3P.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w0c6P.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w0e8P.getD k 0).testBit j) = bitOf 0x3b0 k ∧
    bNat ((w0e7P.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hok : allBelowPow2 6 0 (fun j => allBelowPow2 3 0 (fun k => true)) = true := rfl
  have hchk : (List.range' 0 64).all (fun j => (List.range' 0 12).all (fun k =>
    let (a3, e7, c6, _) := chunk0Triple (w0Lit.getD j 0)
    (bNat ((w0a4P.getD k 0).testBit j) == bitOf 0x19a k) &&
    (bNat ((w0a3P.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w0c6P.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w0e8P.getD k 0).testBit j) == bitOf 0x3b0 k) &&
    (bNat ((w0e7P.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [chunk0Triple, maj12_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

private theorem M64_bit (j : Nat) (hj : j < 64) : M64.testBit j = true := by
  rw [show M64 = 2^64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hj]
private theorem M32_bit (j : Nat) (hj : j < 32) : M32.testBit j = true := by
  rw [show M32 = 2^32 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hj]
private theorem M128_bit (j : Nat) (hj : j < 128) : M128.testBit j = true := by
  rw [show M128 = 2^128 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hj]

private def sumLanes (bw : Nat) (x : Nat) (idxs : List Nat) : Nat :=
  idxs.foldl (fun acc j => acc + laneVal bw x j) 0
private def sumV4Lanes (bw : Nat) (v : Nat × Nat × Nat × Nat) (idxs : List Nat) : Vec4 :=
  (sumLanes bw v.1 idxs, sumLanes bw v.2.1 idxs, sumLanes bw v.2.2.1 idxs, sumLanes bw v.2.2.2 idxs)

private theorem w0_bucket_eq (b10 b1 br0 : Nat) (idxs : List Nat)
    (heq : w0Lit.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0) = idxs.map (fun j => w0Lit.getD j 0))
    (f12 : Nat) (r : Nat × Nat × Nat × Nat) (hr : bsCntRun M64 13 6 (0) w0a4P w0a3P w0c6P w0e8P w0e7P f12 (spreadOne 6 13, 0, 0, 0) = r)
    (hidx : ∀ j ∈ idxs, j < 64) :
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 f12 v4Init0)) v4Zero =
    sumV4Lanes 13 r idxs := by
  rw [w0List_eq, heq, List.foldl_map]
  have hlane : ∀ j, j < 64 → let (a3_0, e7_0, c6_0, _) := chunk0Triple (w0Lit.getD j 0);
      nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 f12 v4Init0 = v4OfNat4 13 r j := fun j hj => by
    have h := bsCntRun_laneVal M64 13 6 12 0 0x19a (chunk0Triple (w0Lit.getD j 0)).1 (chunk0Triple (w0Lit.getD j 0)).2.2.1 0x3b0 (chunk0Triple (w0Lit.getD j 0)).2.1 f12
      w0a4P w0a3P w0c6P w0e8P w0e7P (spreadOne 6 13, 0, 0, 0) j 1 (by omega) (by omega)
      (fun k hk => M64_bit k (by omega)) (by omega)
      (fun k hk => by rw [spreadOne_laneVal 6 13 k (by omega) (by omega)]; simp [laneVal])
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun idx hidx => by have := w0_planes_ok j hj idx hidx; simpa using this)
    rw [hr] at h
    have hinit : v4OfNat4 13 (spreadOne 6 13, 0, 0, 0) j = v4Init0 := by
      simp only [v4OfNat4, v4Init0, spreadOne_laneVal 6 13 j (by omega) (by omega)]; simp [laneVal]
    rw [hinit] at h; exact h.symm
  have hgen : ∀ (l : List Nat) (acc : Vec4), (∀ j ∈ l, j < 64) →
      l.foldl (fun a j => v4Add a (let (a3_0, e7_0, c6_0, _) := chunk0Triple (w0Lit.getD j 0); nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 f12 v4Init0)) acc =
      (l.foldl (fun a j => a + laneVal 13 r.1 j) acc.1, l.foldl (fun a j => a + laneVal 13 r.2.1 j) acc.2.1,
       l.foldl (fun a j => a + laneVal 13 r.2.2.1 j) acc.2.2.1, l.foldl (fun a j => a + laneVal 13 r.2.2.2 j) acc.2.2.2) := by
    intro l; induction l with
    | nil => intro acc _; rfl
    | cons j js ih =>
      intro acc hls; simp only [List.foldl_cons]
      have hlj := hlane j (hls j (by simp)); dsimp only at hlj
      rw [hlj]; exact ih _ (fun x hx => hls x (by simp [hx]))
  exact hgen idxs v4Zero hidx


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
  decide

#print axioms chunk_carries_and_validW11_exact

-- Exact GF(2) identity across ALL 32,768 E8-SUPER #2 items: w + dW11 == w ^^^ xm_w11!
-- (w0+0xaa8 = w0^0xaa8 no carry; w1+0x3bc = 1024+(w1^0x044) carry=1; (w2+0x3b0)%1024 = w2^0x050!)
theorem dw11_add_eq_xor_xmw11_all32768 :
    (w0List.all fun w0 => (w0 + 0xaa8 < 4096) && (w0 + 0xaa8 == xorNat 12 w0 0xaa8)) = true ∧
    (w1List.all fun w1 => (w1 + 0x3bc ≥ 1024) && (w1 + 0x3bc - 1024 == xorNat 10 w1 0x044)) = true ∧
    (w2List.all fun w2 => ((w2 + 0x3b0) % 1024 == xorNat 10 w2 0x050)) = true ∧
    (0x050 * 2^22 + 0x044 * 2^12 + 0xaa8 = xm_w11.toNat) := by
  decide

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
  decide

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

def nfaChunk2_8 (F w2 ba22 : Nat) (m : Mask4) : Bool :=
  let (a3_2, e7_2, c6_2) := chunk2Triple w2 ba22
  m4NonEmpty (nfaRunBits 8 0 0x358 a3_2 c6_2 0x34a e7_2 (F / 2^22) m)

def nfaChunk2Full32Ok (F w2 ba22 : Nat) (m : Mask4) : Bool :=
  let (a3_2, e7_2, c6_2) := chunk2Triple w2 ba22
  let m30 := nfaRunBits 8 0 0x358 a3_2 c6_2 0x34a e7_2 (F / 2^22) m
  if !m4NonEmpty m30 then false
  else
    let a4_30 := bitOf 0x358 8; let a4_31 := bitOf 0x358 9
    let a3_30 := bitOf a3_2 8;  let a3_31 := bitOf a3_2 9
    let c6_30 := bitOf c6_2 8;  let c6_31 := bitOf c6_2 9
    let e8_30 := bitOf 0x34a 8; let e8_31 := bitOf 0x34a 9
    let e7_30 := bitOf e7_2 8;  let e7_31 := bitOf e7_2 9
    let check (b30 b31 : Nat) : Bool :=
      let step30 := nfaStepMask4 a4_30 a3_30 c6_30 e8_30 e7_30 b30 m30
      [0, 1, 2, 3].any fun s31 =>
        m4Get step30 s31 &&
        [0, 1].any fun a2_31 =>
          let cy := s31 / 2
          let e6_31 := (a2_31 + c6_31 + cy) % 2
          let s32 := nfaStepBit a4_31 a3_31 c6_31 e8_31 e7_31 b31 s31 a2_31
          (s32 < 4) && (e6_31 == e7_31)
    check 0 1 || check 1 0

def w2Bucket (b22 b25 : Nat) : List Nat :=
  w2List.filter (fun w2 => bitOf w2 0 == b22 && bitOf w2 3 == b25)

def w2B00 : List Nat := w2Bucket 0 0
def w2B01 : List Nat := w2Bucket 0 1
def w2B10 : List Nat := w2Bucket 1 0
def w2B11 : List Nat := w2Bucket 1 1

private def w2B00Lit : List Nat := [0x50, 0x52, 0x70, 0x72, 0xd0, 0xd2, 0xf0, 0xf2, 0x150, 0x152, 0x170, 0x172, 0x1d0, 0x1d2, 0x1f0, 0x1f2, 0x250, 0x252, 0x270, 0x272, 0x2d0, 0x2d2, 0x2f0, 0x2f2, 0x350, 0x352, 0x370, 0x372, 0x3d0, 0x3d2, 0x3f0, 0x3f2]
private theorem w2B00_eq : w2B00 = w2B00Lit := by
  unfold w2B00 w2Bucket w2B00Lit; rw [w2List_eq, w2Lit_split]; simp only [List.filter_append]
  rw [show ([0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x50, 0x52, 0x70, 0x72] from rfl]
  rw [show ([0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0xd0, 0xd2, 0xf0, 0xf2] from rfl]
  rw [show ([0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x150, 0x152, 0x170, 0x172] from rfl]
  rw [show ([0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x1d0, 0x1d2, 0x1f0, 0x1f2] from rfl]
  rw [show ([0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x250, 0x252, 0x270, 0x272] from rfl]
  rw [show ([0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x2d0, 0x2d2, 0x2f0, 0x2f2] from rfl]
  rw [show ([0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x350, 0x352, 0x370, 0x372] from rfl]
  rw [show ([0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x3d0, 0x3d2, 0x3f0, 0x3f2] from rfl]
  rfl
private def w2B01Lit : List Nat := [0x58, 0x5a, 0x78, 0x7a, 0xd8, 0xda, 0xf8, 0xfa, 0x158, 0x15a, 0x178, 0x17a, 0x1d8, 0x1da, 0x1f8, 0x1fa, 0x258, 0x25a, 0x278, 0x27a, 0x2d8, 0x2da, 0x2f8, 0x2fa, 0x358, 0x35a, 0x378, 0x37a, 0x3d8, 0x3da, 0x3f8, 0x3fa]
private theorem w2B01_eq : w2B01 = w2B01Lit := by
  unfold w2B01 w2Bucket w2B01Lit; rw [w2List_eq, w2Lit_split]; simp only [List.filter_append]
  rw [show ([0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x58, 0x5a, 0x78, 0x7a] from rfl]
  rw [show ([0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0xd8, 0xda, 0xf8, 0xfa] from rfl]
  rw [show ([0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x158, 0x15a, 0x178, 0x17a] from rfl]
  rw [show ([0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x1d8, 0x1da, 0x1f8, 0x1fa] from rfl]
  rw [show ([0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x258, 0x25a, 0x278, 0x27a] from rfl]
  rw [show ([0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x2d8, 0x2da, 0x2f8, 0x2fa] from rfl]
  rw [show ([0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x358, 0x35a, 0x378, 0x37a] from rfl]
  rw [show ([0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x3d8, 0x3da, 0x3f8, 0x3fa] from rfl]
  rfl
private def w2B10Lit : List Nat := [0x51, 0x53, 0x71, 0x73, 0xd1, 0xd3, 0xf1, 0xf3, 0x151, 0x153, 0x171, 0x173, 0x1d1, 0x1d3, 0x1f1, 0x1f3, 0x251, 0x253, 0x271, 0x273, 0x2d1, 0x2d3, 0x2f1, 0x2f3, 0x351, 0x353, 0x371, 0x373, 0x3d1, 0x3d3, 0x3f1, 0x3f3]
private theorem w2B10_eq : w2B10 = w2B10Lit := by
  unfold w2B10 w2Bucket w2B10Lit; rw [w2List_eq, w2Lit_split]; simp only [List.filter_append]
  rw [show ([0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x51, 0x53, 0x71, 0x73] from rfl]
  rw [show ([0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0xd1, 0xd3, 0xf1, 0xf3] from rfl]
  rw [show ([0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x151, 0x153, 0x171, 0x173] from rfl]
  rw [show ([0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x1d1, 0x1d3, 0x1f1, 0x1f3] from rfl]
  rw [show ([0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x251, 0x253, 0x271, 0x273] from rfl]
  rw [show ([0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x2d1, 0x2d3, 0x2f1, 0x2f3] from rfl]
  rw [show ([0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x351, 0x353, 0x371, 0x373] from rfl]
  rw [show ([0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x3d1, 0x3d3, 0x3f1, 0x3f3] from rfl]
  rfl
private def w2B11Lit : List Nat := [0x59, 0x5b, 0x79, 0x7b, 0xd9, 0xdb, 0xf9, 0xfb, 0x159, 0x15b, 0x179, 0x17b, 0x1d9, 0x1db, 0x1f9, 0x1fb, 0x259, 0x25b, 0x279, 0x27b, 0x2d9, 0x2db, 0x2f9, 0x2fb, 0x359, 0x35b, 0x379, 0x37b, 0x3d9, 0x3db, 0x3f9, 0x3fb]
private theorem w2B11_eq : w2B11 = w2B11Lit := by
  unfold w2B11 w2Bucket w2B11Lit; rw [w2List_eq, w2Lit_split]; simp only [List.filter_append]
  rw [show ([0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x59, 0x5b, 0x79, 0x7b] from rfl]
  rw [show ([0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0xd9, 0xdb, 0xf9, 0xfb] from rfl]
  rw [show ([0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x159, 0x15b, 0x179, 0x17b] from rfl]
  rw [show ([0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x1d9, 0x1db, 0x1f9, 0x1fb] from rfl]
  rw [show ([0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x259, 0x25b, 0x279, 0x27b] from rfl]
  rw [show ([0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x2d9, 0x2db, 0x2f9, 0x2fb] from rfl]
  rw [show ([0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x359, 0x35b, 0x379, 0x37b] from rfl]
  rw [show ([0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x3d9, 0x3db, 0x3f9, 0x3fb] from rfl]
  rfl


private theorem w2p_0_00_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B00Lit.getD j 0) 0
    bNat ((w2p_0_00_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_0_00_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_0_00_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_0_00_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_0_00_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B00Lit.getD j 0) 0
    (bNat ((w2p_0_00_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_0_00_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_0_00_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_0_00_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_0_00_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'
private theorem w2p_0_01_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B01Lit.getD j 0) 0
    bNat ((w2p_0_01_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_0_01_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_0_01_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_0_01_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_0_01_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B01Lit.getD j 0) 0
    (bNat ((w2p_0_01_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_0_01_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_0_01_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_0_01_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_0_01_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'
private theorem w2p_0_10_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B10Lit.getD j 0) 0
    bNat ((w2p_0_10_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_0_10_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_0_10_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_0_10_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_0_10_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B10Lit.getD j 0) 0
    (bNat ((w2p_0_10_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_0_10_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_0_10_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_0_10_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_0_10_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'
private theorem w2p_0_11_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B11Lit.getD j 0) 0
    bNat ((w2p_0_11_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_0_11_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_0_11_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_0_11_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_0_11_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B11Lit.getD j 0) 0
    (bNat ((w2p_0_11_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_0_11_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_0_11_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_0_11_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_0_11_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'
private theorem w2p_1_00_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B00Lit.getD j 0) 1
    bNat ((w2p_1_00_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_1_00_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_1_00_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_1_00_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_1_00_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B00Lit.getD j 0) 1
    (bNat ((w2p_1_00_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_1_00_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_1_00_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_1_00_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_1_00_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'
private theorem w2p_1_01_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B01Lit.getD j 0) 1
    bNat ((w2p_1_01_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_1_01_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_1_01_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_1_01_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_1_01_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B01Lit.getD j 0) 1
    (bNat ((w2p_1_01_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_1_01_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_1_01_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_1_01_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_1_01_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'
private theorem w2p_1_10_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B10Lit.getD j 0) 1
    bNat ((w2p_1_10_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_1_10_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_1_10_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_1_10_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_1_10_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B10Lit.getD j 0) 1
    (bNat ((w2p_1_10_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_1_10_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_1_10_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_1_10_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_1_10_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'
private theorem w2p_1_11_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B11Lit.getD j 0) 1
    bNat ((w2p_1_11_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_1_11_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_1_11_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_1_11_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_1_11_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B11Lit.getD j 0) 1
    (bNat ((w2p_1_11_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_1_11_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_1_11_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_1_11_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_1_11_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'


def buildHiMask32 (F ba22 : Nat) (ws : List Nat) (s : Nat) : Nat :=
  let m0 := m4Single s
  ws.foldl (fun acc w2 => acc * 2 + (if nfaChunk2_8 F w2 ba22 m0 then 1 else 0)) 0

def hi4For (F ba22 : Nat) (ws : List Nat) : Nat × Nat × Nat × Nat :=
  (buildHiMask32 F ba22 ws 0,
   buildHiMask32 F ba22 ws 1,
   buildHiMask32 F ba22 ws 2,
   buildHiMask32 F ba22 ws 3)

def applyHi4 (m : Mask4) (h : Nat × Nat × Nat × Nat) : Nat :=
  let a0 := if m.1 then h.1 else 0
  let a1 := if m.2.1 then h.2.1 else 0
  let a2 := if m.2.2.1 then h.2.2.1 else 0
  let a3 := if m.2.2.2 then h.2.2.2 else 0
  orNat 32 (orNat 32 a0 a1) (orNat 32 a2 a3)

structure TwinData where
  f     : Nat
  c0    : List (Nat × Mask4 × Nat)
  hi000 : Nat × Nat × Nat × Nat
  hi001 : Nat × Nat × Nat × Nat
  hi010 : Nat × Nat × Nat × Nat
  hi011 : Nat × Nat × Nat × Nat
  hi100 : Nat × Nat × Nat × Nat
  hi101 : Nat × Nat × Nat × Nat
  hi110 : Nat × Nat × Nat × Nat
  hi111 : Nat × Nat × Nat × Nat

def mkC0 (F w0 : Nat) : Nat × Mask4 × Nat :=
  let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0
  (w0, nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0, br0)

def mkTwinData (F : Nat) : TwinData :=
  { f     := F
    c0    := w0List.map (mkC0 F)
    hi000 := hi4For F 0 w2B00
    hi001 := hi4For F 0 w2B01
    hi010 := hi4For F 0 w2B10
    hi011 := hi4For F 0 w2B11
    hi100 := hi4For F 1 w2B00
    hi101 := hi4For F 1 w2B01
    hi110 := hi4For F 1 w2B10
    hi111 := hi4For F 1 w2B11 }

def tdHi (td : TwinData) (ba22 b22 b25 : Nat) : Nat × Nat × Nat × Nat :=
  match ba22, b22, b25 with
  | 0, 0, 0 => td.hi000
  | 0, 0, _ => td.hi001
  | 0, _, 0 => td.hi010
  | 0, _, _ => td.hi011
  | _, 0, 0 => td.hi100
  | _, 0, _ => td.hi101
  | _, _, 0 => td.hi110
  | _, _, _ => td.hi111

def step1 (td : TwinData) (w1 br0 : Nat) (m12 : Mask4) : Mask4 :=
  if !m4NonEmpty m12 then m4Empty
  else
    let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 br0
    nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (td.f / 2^12) m12

private def coverLoop (tds : List TwinData) (w1 ba22 b19 : Nat) :
    Nat → List (List (Nat × Mask4 × Nat)) → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, _, acc => acc
  | n + 1, lists, acc =>
    let heads := lists.filterMap (fun l => l.head?)
    let tails := lists.map (fun l => l.tail)
    let w0 := match heads.head? with | some h => h.1 | none => 0
    let b1 := bitOf w0 1; let b10 := bitOf w0 10
    let pairs := List.zip tds heads
    let (k00, k01, k10, k11) := pairs.foldl (fun (a00, a01, a10, a11) (td, (_, m12, br0)) =>
      let m22 := step1 td w1 br0 m12
      if !m4NonEmpty m22 then (a00, a01, a10, a11)
      else
        (orNat 32 a00 (applyHi4 m22 (tdHi td ba22 0 0)),
         orNat 32 a01 (applyHi4 m22 (tdHi td ba22 0 1)),
         orNat 32 a10 (applyHi4 m22 (tdHi td ba22 1 0)),
         orNat 32 a11 (applyHi4 m22 (tdHi td ba22 1 1)))) (0, 0, 0, 0)
    let c00 := popcountNat 32 k00; let c01 := popcountNat 32 k01; let c10 := popcountNat 32 k10; let c11 := popcountNat 32 k11
    let p0 := (b1 + b19) % 2; let p1 := (b1 + b19 + 1) % 2
    let addCls (t c z : Nat) (cnt b25 p : Nat) : Nat × Nat × Nat :=
      if b10 == b25 then (t, c, z + cnt) else if p == 1 then (t + cnt, c, z) else (t, c + cnt, z)
    let (t1, c1, z1) := addCls acc.1 acc.2.1 acc.2.2 c00 0 p0
    let (t2, c2, z2) := addCls t1 c1 z1 c01 1 p0
    let (t3, c3, z3) := addCls t2 c2 z2 c10 0 p1
    let (t4, c4, z4) := addCls t3 c3 z3 c11 1 p1
    coverLoop tds w1 ba22 b19 n tails (t4, c4, z4)

def coverStatsOfTwins (tds : List TwinData) : Nat × Nat × Nat :=
  let evalW1 (w1 : Nat) : Nat × Nat × Nat :=
    coverLoop tds w1 (if 0x281 < w1 then 1 else 0) (bitOf w1 7) 64 (tds.map (·.c0)) (0, 0, 0)
  let s0 := evalW1 0xc4
  let s1 := evalW1 0x144
  let s2 := evalW1 0x2c4
  let s3 := evalW1 0x344
  (s0.1 + s1.1 + s2.1 + s3.1,
   s0.2.1 + s1.2.1 + s2.2.1 + s3.2.1,
   s0.2.2 + s1.2.2 + s2.2.2 + s3.2.2)

def tw3Distinct : List Nat := [0x359db3a9, 0x35ddb3a9, 0x361db3a9]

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
  decide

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
  decide

#print axioms low12_3a9_exact_cap_6144

-- Exact br_c6_12-stratified associative 3-chunk 4x4 matrix DP (zero approximation!)
def nfaCountChunk2_8 (F w2 ba22 : Nat) : Vec4 :=
  let (a3_2, e7_2, c6_2) := chunk2Triple w2 ba22
  let run s := v4Sum (nfaCountBits 8 0 0x358 a3_2 c6_2 0x34a e7_2 (F / 2^22) (v4AddAt v4Zero s 1))
  (run 0, run 1, run 2, run 3)

def exactH_br (F : Nat) : Nat :=
  let pushW0 (b10 b1 br0 : Nat) : Vec4 :=
    (w0List.filter (fun w0 =>
      bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl
      (fun acc w0 =>
        let (a3_0, e7_0, c6_0, _) := chunk0Triple w0
        v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F v4Init0)) v4Zero
  let sumW2 (ba22 b25 b22 : Nat) : Vec4 :=
    (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 F w2 ba22)) v4Zero
  let u0_00 := sumW2 0 0 0; let u0_01 := sumW2 0 0 1
  let u0_10 := sumW2 0 1 0; let u0_11 := sumW2 0 1 1
  let u1_00 := sumW2 1 0 0; let u1_01 := sumW2 1 0 1
  let u1_10 := sumW2 1 1 0; let u1_11 := sumW2 1 1 1
  let wtOf (b10 b1 b19 b25 b22 : Nat) : Nat :=
    if b10 == b25 then 34
    else if (b1 + b19 + b22) % 2 == 1 then 75 else 43
  let v000 := pushW0 0 0 0; let v001 := pushW0 0 0 1
  let v010 := pushW0 0 1 0; let v011 := pushW0 0 1 1
  let v100 := pushW0 1 0 0; let v101 := pushW0 1 0 1
  let v110 := pushW0 1 1 0; let v111 := pushW0 1 1 1
  let getV b10 b1 br0 :=
    match b10, b1, br0 with
    | 0, 0, 0 => v000 | 0, 0, _ => v001
    | 0, _, 0 => v010 | 0, _, _ => v011
    | _, 0, 0 => v100 | _, 0, _ => v101
    | _, _, 0 => v110 | _, _, _ => v111
  w1List.foldl (fun tot w1 =>
    let ba22 := if 0x281 < w1 then 1 else 0
    let b19 := bitOf w1 7
    let (u00, u01, u10, u11) :=
      if ba22 == 0 then (u0_00, u0_01, u0_10, u0_11)
      else (u1_00, u1_01, u1_10, u1_11)
    let evalB (b10 b1 br0 : Nat) : Nat :=
      let v := getV b10 b1 br0
      if v4Sum v == 0 then 0
      else
        let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 br0
        let m := nfaCountBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) v
        wtOf b10 b1 b19 0 0 * v4Dot m u00 +
        wtOf b10 b1 b19 0 1 * v4Dot m u01 +
        wtOf b10 b1 b19 1 0 * v4Dot m u10 +
        wtOf b10 b1 b19 1 1 * v4Dot m u11
    tot +
      evalB 0 0 0 + evalB 0 0 1 + evalB 0 1 0 + evalB 0 1 1 +
      evalB 1 0 0 + evalB 1 0 1 + evalB 1 1 0 + evalB 1 1 1) 0

def sumExactH (Fs : List Nat) : Nat :=
  Fs.foldl (fun acc F => acc + exactH_br F) 0

def twinExtra22 : List Nat :=
  [0x361e3147, 0x361e313b, 0x361e3131, 0x251dabb9, 0x33de31a7, 0x341e29a7,
   0x345e31ab, 0x271db1a5, 0x34ddb1a5, 0x131e31ab, 0x265dada5, 0x24ddad9b,
   0x26ddb1a9, 0x34ddb1a8, 0x24ddada9, 0x341e31a7, 0x24ddada8, 0x2a1dacc1,
   0x311e3339, 0x341e2aab, 0x35f5b3bd, 0x345e31a1]

def set7Twins  : List Nat := tw3Distinct ++ twinExtra22.take 1
def set8Twins  : List Nat := tw3Distinct ++ twinExtra22.take 2
def set12Twins : List Nat := tw3Distinct ++ twinExtra22.take 6
def set24Twins : List Nat := tw3Distinct ++ twinExtra22.take 18
def set28Twins : List Nat := tw3Distinct ++ twinExtra22

def top6Twins : List Nat :=
  [0x361e33a9, 0x361db3a9, 0x361e3399, 0x351e33a9, 0x361db399, 0x351db3a9]

def top12Twins : List Nat :=
  [0x361e33a9, 0x361db3a9, 0x361e3399, 0x351e33a9, 0x361db399, 0x351db3a9,
   0x361e31a9, 0x361db1a9, 0x361e33a7, 0x361db3a7, 0x35de33a9, 0x359e33a9]

def tw6Plus6HTwins : List Nat :=
  tw6Lo30 ++ [0x361e3399, 0x361db399, 0x361e31a9, 0x361db1a9, 0x361e33a7, 0x361db3a7]

def set12AllTwins : List Nat := tw6Lo30 ++ twinExtra22.take 6



private theorem sumV4_w2_eq (ba22 _b25 _b22 f22 : Nat) (lst : List Nat)
    (a4s a3s c6s e8s e7s : List Nat) (r0 r1 r2 r3 : Nat × Nat × Nat × Nat)
    (hpl : ∀ j, j < 32 → ∀ k, k < 8 → let (a3, e7, c6) := chunk2Triple (lst.getD j 0) ba22;
      bNat ((a4s.getD k 0).testBit j) = bitOf 0x358 k ∧ bNat ((a3s.getD k 0).testBit j) = bitOf a3 k ∧
      bNat ((c6s.getD k 0).testBit j) = bitOf c6 k ∧ bNat ((e8s.getD k 0).testBit j) = bitOf 0x34a k ∧
      bNat ((e7s.getD k 0).testBit j) = bitOf e7 k)
    (hlen_p : a4s.length = 8 ∧ a3s.length = 8 ∧ c6s.length = 8 ∧ e8s.length = 8 ∧ e7s.length = 8)
    (hlst : lst.length = 32)
    (hr0 : bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 (spreadOne 5 9, 0, 0, 0) = r0)
    (hr1 : bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 (0, spreadOne 5 9, 0, 0) = r1)
    (hr2 : bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 (0, 0, spreadOne 5 9, 0) = r2)
    (hr3 : bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 (0, 0, 0, spreadOne 5 9) = r3) :
    lst.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 (f22 * 2^22) w2 ba22)) v4Zero =
    (sumLanes 9 (r0.1 + r0.2.1 + r0.2.2.1 + r0.2.2.2) (List.range' 0 32) |> fun _ =>
      (List.range' 0 32).foldl (fun a j => a + (laneVal 9 r0.1 j + laneVal 9 r0.2.1 j + laneVal 9 r0.2.2.1 j + laneVal 9 r0.2.2.2 j)) 0,
     (List.range' 0 32).foldl (fun a j => a + (laneVal 9 r1.1 j + laneVal 9 r1.2.1 j + laneVal 9 r1.2.2.1 j + laneVal 9 r1.2.2.2 j)) 0,
     (List.range' 0 32).foldl (fun a j => a + (laneVal 9 r2.1 j + laneVal 9 r2.2.1 j + laneVal 9 r2.2.2.1 j + laneVal 9 r2.2.2.2 j)) 0,
     (List.range' 0 32).foldl (fun a j => a + (laneVal 9 r3.1 j + laneVal 9 r3.2.1 j + laneVal 9 r3.2.2.1 j + laneVal 9 r3.2.2.2 j)) 0) := by
  have hlst_map : lst = (List.range' 0 32).map (fun j => lst.getD j 0) := by
    apply List.ext_getElem; · simp [hlst]
    · intro i hi1 hi2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  have hrun : ∀ (init : Nat × Nat × Nat × Nat) (r : Nat × Nat × Nat × Nat) (s : Nat),
      bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 init = r →
      (∀ j, j < 32 → v4OfNat4 9 init j = v4AddAt v4Zero s 1) →
      (∀ j, j < 32 → laneVal 9 init.1 j + laneVal 9 init.2.1 j + laneVal 9 init.2.2.1 j + laneVal 9 init.2.2.2 j ≤ 1) →
      ∀ j, j < 32 → v4Sum (nfaCountBits 8 0 0x358 (chunk2Triple (lst.getD j 0) ba22).1 (chunk2Triple (lst.getD j 0) ba22).2.2 0x34a (chunk2Triple (lst.getD j 0) ba22).2.1 f22 (v4AddAt v4Zero s 1)) =
        laneVal 9 r.1 j + laneVal 9 r.2.1 j + laneVal 9 r.2.2.1 j + laneVal 9 r.2.2.2 j := fun init r s hr hi hv j hj => by
    have h := bsCntRun_laneVal M32 9 5 8 0 0x358 _ _ 0x34a _ f22 a4s a3s c6s e8s e7s init j 1 (by omega) (by omega)
      (fun k hk => M32_bit k (by omega)) (by omega) (fun k hk => hv k (by omega)) hlen_p (fun idx hidx => by simpa using hpl j hj idx hidx)
    rw [hr, hi j hj] at h; simp only [List.getD_eq_getElem?_getD] at h ⊢; rw [← h]; rfl
  have hc : ∀ j, j < 32 → nfaCountChunk2_8 (f22 * 2^22) (lst.getD j 0) ba22 =
      (laneVal 9 r0.1 j + laneVal 9 r0.2.1 j + laneVal 9 r0.2.2.1 j + laneVal 9 r0.2.2.2 j,
       laneVal 9 r1.1 j + laneVal 9 r1.2.1 j + laneVal 9 r1.2.2.1 j + laneVal 9 r1.2.2.2 j,
       laneVal 9 r2.1 j + laneVal 9 r2.2.1 j + laneVal 9 r2.2.2.1 j + laneVal 9 r2.2.2.2 j,
       laneVal 9 r3.1 j + laneVal 9 r3.2.1 j + laneVal 9 r3.2.2.1 j + laneVal 9 r3.2.2.2 j) := fun j hj => by
    unfold nfaCountChunk2_8; simp only [Nat.mul_div_cancel _ (by omega : 0 < 2^22)]
    have hs1 : ∀ k, k < 32 → laneVal 9 (spreadOne 5 9) k = 1 := fun k hk => spreadOne_laneVal 5 9 k (by omega) (by omega)
    have hz1 : ∀ k, laneVal 9 0 k = 0 := fun k => by simp [laneVal]
    exact Prod.ext (hrun _ _ 0 hr0 (fun k hk => by simp [v4OfNat4, v4AddAt, v4Zero, hs1 k hk, hz1 k]) (fun k hk => by simp [hs1 k hk, hz1 k]) j hj)
      (Prod.ext (hrun _ _ 1 hr1 (fun k hk => by simp [v4OfNat4, v4AddAt, v4Zero, hs1 k hk, hz1 k]) (fun k hk => by simp [hs1 k hk, hz1 k]) j hj)
        (Prod.ext (hrun _ _ 2 hr2 (fun k hk => by simp [v4OfNat4, v4AddAt, v4Zero, hs1 k hk, hz1 k]) (fun k hk => by simp [hs1 k hk, hz1 k]) j hj)
                  (hrun _ _ 3 hr3 (fun k hk => by simp [v4OfNat4, v4AddAt, v4Zero, hs1 k hk, hz1 k]) (fun k hk => by simp [hs1 k hk, hz1 k]) j hj)))
  conv => lhs; rw [hlst_map, List.foldl_map]
  have hgen : ∀ (l : List Nat) (acc : Vec4), (∀ j ∈ l, j < 32) →
      l.foldl (fun a j => v4Add a (nfaCountChunk2_8 (f22 * 2^22) (lst.getD j 0) ba22)) acc =
      (l.foldl (fun a j => a + (laneVal 9 r0.1 j + laneVal 9 r0.2.1 j + laneVal 9 r0.2.2.1 j + laneVal 9 r0.2.2.2 j)) acc.1,
       l.foldl (fun a j => a + (laneVal 9 r1.1 j + laneVal 9 r1.2.1 j + laneVal 9 r1.2.2.1 j + laneVal 9 r1.2.2.2 j)) acc.2.1,
       l.foldl (fun a j => a + (laneVal 9 r2.1 j + laneVal 9 r2.2.1 j + laneVal 9 r2.2.2.1 j + laneVal 9 r2.2.2.2 j)) acc.2.2.1,
       l.foldl (fun a j => a + (laneVal 9 r3.1 j + laneVal 9 r3.2.1 j + laneVal 9 r3.2.2.1 j + laneVal 9 r3.2.2.2 j)) acc.2.2.2) := by
    intro l; induction l with | nil => intro acc _; rfl | cons j js ih =>
      intro acc hl; simp only [List.foldl_cons, hc j (hl j (by simp))]; exact ih _ (fun x hx => hl x (by simp [hx]))
  exact hgen (List.range' 0 32) v4Zero (fun x hx => by simp [List.mem_range'] at hx; omega)



private def w0Idx_000 : List Nat := []
private def w0Idx_001 : List Nat := [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29]
private def w0Idx_010 : List Nat := []
private def w0Idx_011 : List Nat := [2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]
private def w0Idx_100 : List Nat := [32, 33, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61]
private def w0Idx_101 : List Nat := []
private def w0Idx_110 : List Nat := [34, 35, 38, 39, 42, 43, 46, 47, 50, 51, 54, 55, 58, 59, 62, 63]
private def w0Idx_111 : List Nat := []
private theorem w0Idx_000_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = w0Idx_000.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rfl
private theorem w0Idx_001_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = w0Idx_001.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [0x0, 0x1, 0x4, 0x5, 0x10, 0x11, 0x14, 0x15] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [0x100, 0x101, 0x104, 0x105, 0x110, 0x111, 0x114, 0x115] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rfl
private theorem w0Idx_010_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = w0Idx_010.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rfl
private theorem w0Idx_011_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = w0Idx_011.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [0x2, 0x3, 0x6, 0x7, 0x12, 0x13, 0x16, 0x17] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [0x102, 0x103, 0x106, 0x107, 0x112, 0x113, 0x116, 0x117] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rfl
private theorem w0Idx_100_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = w0Idx_100.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [0x400, 0x401, 0x404, 0x405, 0x410, 0x411, 0x414, 0x415] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [0x500, 0x501, 0x504, 0x505, 0x510, 0x511, 0x514, 0x515] from rfl]
  rfl
private theorem w0Idx_101_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = w0Idx_101.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rfl
private theorem w0Idx_110_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = w0Idx_110.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [0x402, 0x403, 0x406, 0x407, 0x412, 0x413, 0x416, 0x417] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [0x502, 0x503, 0x506, 0x507, 0x512, 0x513, 0x516, 0x517] from rfl]
  rfl
private theorem w0Idx_111_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = w0Idx_111.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rfl

private def hW0Raw_131 : Nat × Nat × Nat × Nat := (0x10000000000000000000000000200000000000000000000000003000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x200000000000000000000000004000000000000000000000000020000000000000000000000000400000000000000000000000, 0x0)
private theorem hW0Raw_131_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x131 (spreadOne 6 13, 0, 0, 0) = hW0Raw_131 := by decide
private def hW0Raw_13b : Nat × Nat × Nat × Nat := (0x18014004000000000000000000300280080000000000000000004803c00c0000000000000000009007801800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x30028008000000000000000000600500100000000000000000003002800800000000000000000060050010, 0x0)
private theorem hW0Raw_13b_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x13b (spreadOne 6 13, 0, 0, 0) = hW0Raw_13b := by decide
private def hW0Raw_147 : Nat × Nat × Nat × Nat := (0x100100100000000000004000001001001000000000000080000030030030000000000000c0000030030030000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x200200200000000000008000002002002000000000000100000020020020000000000000800000200200200000000000010, 0x0)
private theorem hW0Raw_147_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x147 (spreadOne 6 13, 0, 0, 0) = hW0Raw_147 := by decide
private def hW0Raw_1a7 : Nat × Nat × Nat × Nat := (0x4004004000000000000100000040040040000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x800800800000000000020000008008008000000000000400000080080080000000000002000000800800800000000000040, 0x0)
private theorem hW0Raw_1a7_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x1a7 (spreadOne 6 13, 0, 0, 0) = hW0Raw_1a7 := by decide
private def hW0Raw_1a9 : Nat × Nat × Nat × Nat := (0x4000004000800000000000000040000038008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x800000800100000000000000008000007001000000000000000080000080010000000000000000800000700100000000, 0x0)
private theorem hW0Raw_1a9_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x1a9 (spreadOne 6 13, 0, 0, 0) = hW0Raw_1a9 := by decide
private def hW0Raw_399 : Nat × Nat × Nat × Nat := (0x0, 0x200000200040000000000000001000001200200000000000000040000040008000000000000000200000240040000000, 0x6000006000c00000000000000030000036006000000000000000c00000c00180000000000000006000006c00c0000000, 0x0)
private theorem hW0Raw_399_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x399 (spreadOne 6 13, 0, 0, 0) = hW0Raw_399 := by decide
private def hW0Raw_3a7 : Nat × Nat × Nat × Nat := (0x0, 0x200200200000000000008000002002002000000000000100000040040040000000000001000000400400400000000000020, 0x6006006000000000000180000060060060000000000003000000c00c00c0000000000003000000c00c00c00000000000060, 0x0)
private theorem hW0Raw_3a7_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x3a7 (spreadOne 6 13, 0, 0, 0) = hW0Raw_3a7 := by decide
private def hW0Raw_3a9 : Nat × Nat × Nat × Nat := (0x0, 0x200000200040000000000000002000001c00400000000000000040000040008000000000000000400000380080000000, 0x6000006000c0000000000000006000005400c000000000000000c00000c0018000000000000000c00000a80180000000, 0x0)
private theorem hW0Raw_3a9_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x3a9 (spreadOne 6 13, 0, 0, 0) = hW0Raw_3a9 := by decide
private def hW0Raw_9a7 : Nat × Nat × Nat × Nat := (0x0, 0x20020020000000000000800000200200200000000000010000002002002000000000000080000020020020000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20020020000000000000800000200200200000000000010000002002002000000000000080000020020020000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0)
private theorem hW0Raw_9a7_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x9a7 (spreadOne 6 13, 0, 0, 0) = hW0Raw_9a7 := by decide
private def hW0Raw_bb9 : Nat × Nat × Nat × Nat := (0x0, 0x3000002e006000000000000000200000240040000000000000006000005c00c00000000000000040000048008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x0)
private theorem hW0Raw_bb9_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0xbb9 (spreadOne 6 13, 0, 0, 0) = hW0Raw_bb9 := by decide

private theorem sW2_94_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 0)) v4Zero = (40, 200, 40, 120) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0x94 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x10000200010000400010000200010000400010000200010000400010000200010000400, 0x10000200000000000010000200000000000010000200000000000010000200000000000, 0x0) (0x0, 0x10200204010200408010200204010200408010200204010200408010200204010200408, 0x10200204000000000010200204000000000010200204000000000010200204000000000, 0x0) (0x0, 0x10000200010000400010000200010000400010000200010000400010000200010000400, 0x10000200000000000010000200000000000010000200000000000010000200000000000, 0x0) (0x0, 0x10100202010100404010100202010100404010100202010100404010100202010100404, 0x10100202000000000010100202000000000010100202000000000010100202000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_94_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 0)) v4Zero = (40, 200, 40, 120) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0x94 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x10000200010000400010000200010000400010000200010000400010000200010000400, 0x10000200000000000010000200000000000010000200000000000010000200000000000, 0x0) (0x0, 0x10200204010200408010200204010200408010200204010200408010200204010200408, 0x10200204000000000010200204000000000010200204000000000010200204000000000, 0x0) (0x0, 0x10000200010000400010000200010000400010000200010000400010000200010000400, 0x10000200000000000010000200000000000010000200000000000010000200000000000, 0x0) (0x0, 0x10100202010100404010100202010100404010100202010100404010100202010100404, 0x10100202000000000010100202000000000010100202000000000010100202000000000, 0x0)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_94_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 0)) v4Zero = (240, 0, 0, 160) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0x94 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x40100802040101004040100802040101004040100802040101004040100802040101004, 0x40100802000000000040100802000000000040100802000000000040100802000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x20100402020100804020100402020100804020100402020100804020100402020100804, 0x20100402000000000020100402000000000020100402000000000020100402000000000, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_94_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 0)) v4Zero = (240, 0, 0, 200) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0x94 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x40100802040101004040100802040101004040100802040101004040100802040101004, 0x40100802000000000040100802000000000040100802000000000040100802000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x30100602030100c04030100602030100c04030100602030100c04030100602030100c04, 0x30100602000000000030100602000000000030100602000000000030100602000000000, 0x0)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_94_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 1)) v4Zero = (240, 0, 0, 160) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0x94 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x40100802040101004040100802040101004040100802040101004040100802040101004, 0x40100802000000000040100802000000000040100802000000000040100802000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x20100402020100804020100402020100804020100402020100804020100402020100804, 0x20100402000000000020100402000000000020100402000000000020100402000000000, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_94_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 1)) v4Zero = (240, 0, 0, 200) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0x94 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x40100802040101004040100802040101004040100802040101004040100802040101004, 0x40100802000000000040100802000000000040100802000000000040100802000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x30100602030100c04030100602030100c04030100602030100c04030100602030100c04, 0x30100602000000000030100602000000000030100602000000000030100602000000000, 0x0)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_94_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 1)) v4Zero = (120, 40, 120, 40) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0x94 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x20080401020080802020080401020080802020080401020080802020080401020080802, 0x20080401000000000020080401000000000020080401000000000020080401000000000, 0x0) (0x0, 0x80001000080002000080001000080002000080001000080002000080001000080002, 0x80001000000000000080001000000000000080001000000000000080001000000000, 0x0) (0x0, 0x20080401020080802020080401020080802020080401020080802020080401020080802, 0x20080401000000000020080401000000000020080401000000000020080401000000000, 0x0) (0x0, 0x80001000080002000080001000080002000080001000080002000080001000080002, 0x80001000000000000080001000000000000080001000000000000080001000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_94_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 1)) v4Zero = (160, 40, 160, 80) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0x94 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x30080601030080c02030080601030080c02030080601030080c02030080601030080c02, 0x30080601000000000030080601000000000030080601000000000030080601000000000, 0x0) (0x0, 0x80001000080002000080001000080002000080001000080002000080001000080002, 0x80001000000000000080001000000000000080001000000000000080001000000000, 0x0) (0x0, 0x30080601030080c02030080601030080c02030080601030080c02030080601030080c02, 0x30080601000000000030080601000000000030080601000000000030080601000000000, 0x0) (0x0, 0x100002000100004000100002000100004000100002000100004000100002000100004, 0x100002000000000000100002000000000000100002000000000000100002000000000, 0x0)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_cf_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 0)) v4Zero = (64, 64, 64, 64) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xcf w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_cf_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 0)) v4Zero = (0, 0, 0, 0) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xcf w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_cf_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 0)) v4Zero = (0, 384, 256, 0) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xcf w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x20082008020082008020082008020082008020082008020082008020082008020082008, 0x20082008000000000020082008000000000020082008000000000020082008000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x10081008010081008010081008010081008010081008010081008010081008010081008, 0x10081008000000000010081008000000000010081008000000000010081008000000000, 0x10080000000000000010080000000000000010080000000000000010080000) (0x0, 0x0, 0x0, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_cf_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 0)) v4Zero = (0, 0, 0, 0) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xcf w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_cf_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 1)) v4Zero = (0, 384, 256, 0) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xcf w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x20082008020082008020082008020082008020082008020082008020082008020082008, 0x20082008000000000020082008000000000020082008000000000020082008000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x10081008010081008010081008010081008010081008010081008010081008010081008, 0x10081008000000000010081008000000000010081008000000000010081008000000000, 0x10080000000000000010080000000000000010080000000000000010080000) (0x0, 0x0, 0x0, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_cf_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 1)) v4Zero = (0, 0, 0, 0) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xcf w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_cf_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 1)) v4Zero = (192, 192, 192, 192) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xcf w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_cf_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 1)) v4Zero = (0, 0, 0, 0) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xcf w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d0_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 0)) v4Zero = (64, 64, 64, 152) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8040806008040806008040806008040806008040806008040806008040806008040806, 0x8040806000000000008040806000000000008040806000000000008040806000000000, 0x8040000000000000008040000000000000008040000000000000008040000)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d0_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 0)) v4Zero = (0, 0, 0, 88) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d0_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 0)) v4Zero = (384, 0, 0, 216) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x20082008020082008020082008020082008020082008020082008020082008020082008, 0x20082008000000000020082008000000000020082008000000000020082008000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x10041006010041006010041006010041006010041006010041006010041006010041006, 0x10041006000000000010041006000000000010041006000000000010041006000000000, 0x10040000000000000010040000000000000010040000000000000010040000)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d0_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 0)) v4Zero = (0, 0, 0, 88) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d0_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 1)) v4Zero = (384, 0, 0, 216) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x20082008020082008020082008020082008020082008020082008020082008020082008, 0x20082008000000000020082008000000000020082008000000000020082008000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x10041006010041006010041006010041006010041006010041006010041006010041006, 0x10041006000000000010041006000000000010041006000000000010041006000000000, 0x10040000000000000010040000000000000010040000000000000010040000)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d0_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 1)) v4Zero = (0, 0, 0, 88) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d0_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 1)) v4Zero = (192, 24, 192, 24) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d0_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 1)) v4Zero = (0, 88, 0, 88) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d4_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 0)) v4Zero = (24, 120, 24, 72) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd4 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x408000000408000000408000000408000000408000000408000000408000000408, 0x408000000000000000408000000000000000408000000000000000408000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x404000000404000000404000000404000000404000000404000000404000000404, 0x404000000000000000404000000000000000404000000000000000404000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d4_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 0)) v4Zero = (88, 440, 88, 264) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd4 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c00, 0x8000c00000000000008000c00000000000008000c00000000000008000c00000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8100c18008100c18008100c18008100c18008100c18008100c18008100c18008100c18, 0x8100c18000000000008100c18000000000008100c18000000000008100c18000000000, 0x8100000000000000008100000000000000008100000000000000008100000) (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c00, 0x8000c00000000000008000c00000000000008000c00000000000008000c00000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c, 0x8080c0c000000000008080c0c000000000008080c0c000000000008080c0c000000000, 0x8080000000000000008080000000000000008080000000000000008080000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d4_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 0)) v4Zero = (144, 0, 0, 96) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd4 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d4_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 0)) v4Zero = (528, 0, 0, 440) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd4 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x1808240c01808240c01808240c01808240c01808240c01808240c01808240c01808240c, 0x1808240c00000000001808240c00000000001808240c00000000001808240c000000000, 0x18080000000000000018080000000000000018080000000000000018080000)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d4_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 1)) v4Zero = (144, 0, 0, 96) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd4 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d4_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 1)) v4Zero = (528, 0, 0, 440) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd4 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x1808240c01808240c01808240c01808240c01808240c01808240c01808240c01808240c, 0x1808240c00000000001808240c00000000001808240c00000000001808240c000000000, 0x18080000000000000018080000000000000018080000000000000018080000)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d4_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 1)) v4Zero = (72, 24, 72, 24) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd4 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d4_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 1)) v4Zero = (352, 88, 352, 176) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd4 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x18042406018042406018042406018042406018042406018042406018042406018042406, 0x18042406000000000018042406000000000018042406000000000018042406000000000, 0x18040000000000000018040000000000000018040000000000000018040000) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000) (0x0, 0x18042406018042406018042406018042406018042406018042406018042406018042406, 0x18042406000000000018042406000000000018042406000000000018042406000000000, 0x18040000000000000018040000000000000018040000000000000018040000) (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d6_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 0)) v4Zero = (72, 24, 72, 24) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd6 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x404000000404000000404000000404000000404000000404000000404000000404, 0x404000000000000000404000000000000000404000000000000000404000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x404000000404000000404000000404000000404000000404000000404000000404, 0x404000000000000000404000000000000000404000000000000000404000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d6_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 0)) v4Zero = (264, 88, 264, 176) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd6 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x8080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c, 0x8080c0c000000000008080c0c000000000008080c0c000000000008080c0c000000000, 0x8080000000000000008080000000000000008080000000000000008080000) (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c00, 0x8000c00000000000008000c00000000000008000c00000000000008000c00000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c, 0x8080c0c000000000008080c0c000000000008080c0c000000000008080c0c000000000, 0x8080000000000000008080000000000000008080000000000000008080000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d6_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 0)) v4Zero = (48, 0, 0, 96) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd6 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x4000000004000000004000000004000000004000000004000000004000000004, 0x4000000000000000004000000000000000004000000000000000004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d6_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 0)) v4Zero = (176, 0, 0, 704) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd6 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x20103018020103018020103018020103018020103018020103018020103018020103018, 0x20103018000000000020103018000000000020103018000000000020103018000000000, 0x20100000000000000020100000000000000020100000000000000020100000)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d6_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 1)) v4Zero = (48, 0, 0, 96) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd6 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x4000000004000000004000000004000000004000000004000000004000000004, 0x4000000000000000004000000000000000004000000000000000004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d6_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 1)) v4Zero = (176, 0, 0, 704) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd6 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x20103018020103018020103018020103018020103018020103018020103018020103018, 0x20103018000000000020103018000000000020103018000000000020103018000000000, 0x20100000000000000020100000000000000020100000000000000020100000)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d6_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 1)) v4Zero = (24, 72, 24, 72) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd6 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d6_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 1)) v4Zero = (176, 528, 176, 528) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd6 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d7_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 0)) v4Zero = (24, 24, 24, 24) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd7 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d7_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 0)) v4Zero = (88, 176, 176, 176) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd7 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c00, 0x8000c00000000000008000c00000000000008000c00000000000008000c00000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d7_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 0)) v4Zero = (0, 144, 96, 0) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd7 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d7_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 0)) v4Zero = (0, 1056, 704, 0) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd7 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x40106018040106018040106018040106018040106018040106018040106018040106018, 0x40106018000000000040106018000000000040106018000000000040106018000000000, 0x40100000000000000040100000000000000040100000000000000040100000) (0x0, 0x20103018020103018020103018020103018020103018020103018020103018020103018, 0x20103018000000000020103018000000000020103018000000000020103018000000000, 0x20100000000000000020100000000000000020100000000000000020100000) (0x0, 0x0, 0x0, 0x0)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d7_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 1)) v4Zero = (0, 144, 96, 0) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd7 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d7_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 1)) v4Zero = (0, 1056, 704, 0) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd7 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x40106018040106018040106018040106018040106018040106018040106018040106018, 0x40106018000000000040106018000000000040106018000000000040106018000000000, 0x40100000000000000040100000000000000040100000000000000040100000) (0x0, 0x20103018020103018020103018020103018020103018020103018020103018020103018, 0x20103018000000000020103018000000000020103018000000000020103018000000000, 0x20100000000000000020100000000000000020100000000000000020100000) (0x0, 0x0, 0x0, 0x0)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d7_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 1)) v4Zero = (72, 72, 72, 72) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd7 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d7_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 1)) v4Zero = (528, 528, 528, 528) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd7 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d8_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 0)) v4Zero = (24, 24, 24, 72) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd8 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x404000000404000000404000000404000000404000000404000000404000000404, 0x404000000000000000404000000000000000404000000000000000404000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d8_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 0)) v4Zero = (176, 176, 176, 352) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd8 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x1008180c01008180c01008180c01008180c01008180c01008180c01008180c01008180c, 0x1008180c00000000001008180c00000000001008180c00000000001008180c000000000, 0x10080000000000000010080000000000000010080000000000000010080000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d8_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 0)) v4Zero = (144, 0, 0, 96) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd8 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d8_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 0)) v4Zero = (1056, 0, 0, 528) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd8 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x40106018040106018040106018040106018040106018040106018040106018040106018, 0x40106018000000000040106018000000000040106018000000000040106018000000000, 0x40100000000000000040100000000000000040100000000000000040100000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d8_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 1)) v4Zero = (144, 0, 0, 96) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd8 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d8_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 1)) v4Zero = (1056, 0, 0, 528) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd8 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x40106018040106018040106018040106018040106018040106018040106018040106018, 0x40106018000000000040106018000000000040106018000000000040106018000000000, 0x40100000000000000040100000000000000040100000000000000040100000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d8_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 1)) v4Zero = (72, 24, 72, 24) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd8 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl
private theorem sW2_d8_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 1)) v4Zero = (528, 0, 528, 0) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd8 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem nfaCountBits_congr_fib (nb i0 a4 a3 c6 e8 e7 f1 f2 : Nat) (v : Vec4)
    (h : ∀ j, i0 ≤ j → j < i0 + nb → bitOf f1 j = bitOf f2 j) :
    nfaCountBits nb i0 a4 a3 c6 e8 e7 f1 v = nfaCountBits nb i0 a4 a3 c6 e8 e7 f2 v := by
  induction nb generalizing i0 v with | zero => rfl | succ k ih =>
    simp only [nfaCountBits]; rw [h i0 (by omega) (by omega)]
    exact ih (i0 + 1) _ (fun j h1 h2 => h j (by omega) (by omega))
private theorem bitOf_mod_pow (f nb j : Nat) (hj : j < nb) : bitOf (f % 2^nb) j = bitOf f j := by
  have htb : (f % 2^nb).testBit j = f.testBit j := by simp [Nat.testBit_mod_two_pow, hj]
  rw [testBit_eq_bitOf_one, testBit_eq_bitOf_one] at htb
  have h1 : bitOf f j = 0 ∨ bitOf f j = 1 := by unfold bitOf; omega
  have h2 : bitOf (f % 2^nb) j = 0 ∨ bitOf (f % 2^nb) j = 1 := by unfold bitOf; omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
private theorem nfaCountBits_mod_fib (nb a4 a3 c6 e8 e7 f : Nat) (v : Vec4) :
    nfaCountBits nb 0 a4 a3 c6 e8 e7 f v = nfaCountBits nb 0 a4 a3 c6 e8 e7 (f % 2^nb) v :=
  nfaCountBits_congr_fib nb 0 a4 a3 c6 e8 e7 f (f % 2^nb) v (fun j _ hj => (bitOf_mod_pow f nb j (by omega)).symm)
private theorem nfaRunBits_congr_fib (nb i0 a4 a3 c6 e8 e7 f1 f2 : Nat) (m : Mask4)
    (h : ∀ j, i0 ≤ j → j < i0 + nb → bitOf f1 j = bitOf f2 j) :
    nfaRunBits nb i0 a4 a3 c6 e8 e7 f1 m = nfaRunBits nb i0 a4 a3 c6 e8 e7 f2 m := by
  induction nb generalizing i0 m with | zero => rfl | succ k ih =>
    simp only [nfaRunBits]; rw [h i0 (by omega) (by omega)]
    cases m4NonEmpty m <;> simp [ih (i0 + 1) _ (fun j h1 h2 => h j (by omega) (by omega))]
private theorem nfaRunBits_mod_fib (nb a4 a3 c6 e8 e7 f : Nat) (m : Mask4) :
    nfaRunBits nb 0 a4 a3 c6 e8 e7 f m = nfaRunBits nb 0 a4 a3 c6 e8 e7 (f % 2^nb) m :=
  nfaRunBits_congr_fib nb 0 a4 a3 c6 e8 e7 f (f % 2^nb) m (fun j _ hj => (bitOf_mod_pow f nb j (by omega)).symm)

private theorem pW0_131_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl
private theorem pW0_131_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl
private theorem pW0_131_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl
private theorem pW0_131_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 24, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl
private theorem pW0_131_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl
private theorem pW0_131_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl
private theorem pW0_131_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (24, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl
private theorem pW0_131_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl
private theorem pW0_13b_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl
private theorem pW0_13b_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 168, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl
private theorem pW0_13b_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl
private theorem pW0_13b_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 72, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl
private theorem pW0_13b_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (168, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl
private theorem pW0_13b_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl
private theorem pW0_13b_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (72, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl
private theorem pW0_13b_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl
private theorem pW0_147_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl
private theorem pW0_147_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 240, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl
private theorem pW0_147_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl
private theorem pW0_147_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 32, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl
private theorem pW0_147_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (240, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl
private theorem pW0_147_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl
private theorem pW0_147_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (32, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl
private theorem pW0_147_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl
private theorem pW0_1a7_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl
private theorem pW0_1a7_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 960, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl
private theorem pW0_1a7_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl
private theorem pW0_1a7_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 128, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl
private theorem pW0_1a7_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (240, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl
private theorem pW0_1a7_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl
private theorem pW0_1a7_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (32, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl
private theorem pW0_1a7_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl
private theorem pW0_1a9_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl
private theorem pW0_1a9_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 256, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl
private theorem pW0_1a9_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl
private theorem pW0_1a9_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 1216, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl
private theorem pW0_1a9_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (64, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl
private theorem pW0_1a9_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl
private theorem pW0_1a9_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (304, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl
private theorem pW0_1a9_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl
private theorem pW0_399_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl
private theorem pW0_399_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 72, 216, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl
private theorem pW0_399_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl
private theorem pW0_399_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 372, 1116, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl
private theorem pW0_399_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl
private theorem pW0_399_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl
private theorem pW0_399_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl
private theorem pW0_399_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl
private theorem pW0_3a7_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl
private theorem pW0_3a7_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 360, 1080, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl
private theorem pW0_3a7_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl
private theorem pW0_3a7_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 48, 144, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl
private theorem pW0_3a7_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl
private theorem pW0_3a7_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl
private theorem pW0_3a7_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl
private theorem pW0_3a7_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl
private theorem pW0_3a9_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl
private theorem pW0_3a9_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 96, 288, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl
private theorem pW0_3a9_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl
private theorem pW0_3a9_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 456, 1368, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl
private theorem pW0_3a9_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl
private theorem pW0_3a9_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl
private theorem pW0_3a9_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl
private theorem pW0_3a9_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl
private theorem pW0_9a7_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl
private theorem pW0_9a7_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl
private theorem pW0_9a7_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl
private theorem pW0_9a7_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl
private theorem pW0_9a7_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 240, 240, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl
private theorem pW0_9a7_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl
private theorem pW0_9a7_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 32, 32, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl
private theorem pW0_9a7_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl
private theorem pW0_bb9_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl
private theorem pW0_bb9_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl
private theorem pW0_bb9_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl
private theorem pW0_bb9_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl
private theorem pW0_bb9_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 120, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl
private theorem pW0_bb9_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl
private theorem pW0_bb9_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 612, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl
private theorem pW0_bb9_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl

private theorem exactH_eq_251dabb9 : exactH_br 0x251dabb9 = 18182307840 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x251dabb9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x251dabb9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0xbb9, show 0x251dabb9 % 2^12 = 0xbb9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x251dabb9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x251dabb9 / 2^22 = 0x25000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_bb9_000, pW0_bb9_001, pW0_bb9_010, pW0_bb9_011, pW0_bb9_100, pW0_bb9_101, pW0_bb9_110, pW0_bb9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_94_000, sW2_94_001, sW2_94_010, sW2_94_011, sW2_94_100, sW2_94_101, sW2_94_110, sW2_94_111]
  rfl
private theorem exactH_eq_33de31a7 : exactH_br 0x33de31a7 = 11538255872 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x33de31a7 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x33de31a7, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x1a7, show 0x33de31a7 % 2^12 = 0x1a7 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33de31a7 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x33de31a7 / 2^22 = 0x33c00000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_1a7_000, pW0_1a7_001, pW0_1a7_010, pW0_1a7_011, pW0_1a7_100, pW0_1a7_101, pW0_1a7_110, pW0_1a7_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_cf_000, sW2_cf_001, sW2_cf_010, sW2_cf_011, sW2_cf_100, sW2_cf_101, sW2_cf_110, sW2_cf_111]
  rfl
private theorem exactH_eq_341e29a7 : exactH_br 0x341e29a7 = 13053905152 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x341e29a7 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x341e29a7, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x9a7, show 0x341e29a7 % 2^12 = 0x9a7 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x341e29a7 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x341e29a7 / 2^22 = 0x34000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_9a7_000, pW0_9a7_001, pW0_9a7_010, pW0_9a7_011, pW0_9a7_100, pW0_9a7_101, pW0_9a7_110, pW0_9a7_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d0_000, sW2_d0_001, sW2_d0_010, sW2_d0_011, sW2_d0_100, sW2_d0_101, sW2_d0_110, sW2_d0_111]
  rfl
private theorem exactH_eq_351db3a9 : exactH_br 0x351db3a9 = 94751772672 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x351db3a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x351db3a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x351db3a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x351db3a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x351db3a9 / 2^22 = 0x35000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d4_000, sW2_d4_001, sW2_d4_010, sW2_d4_011, sW2_d4_100, sW2_d4_101, sW2_d4_110, sW2_d4_111]
  rfl
private theorem exactH_eq_351e33a9 : exactH_br 0x351e33a9 = 96596139456 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x351e33a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x351e33a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x351e33a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x351e33a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x351e33a9 / 2^22 = 0x35000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d4_000, sW2_d4_001, sW2_d4_010, sW2_d4_011, sW2_d4_100, sW2_d4_101, sW2_d4_110, sW2_d4_111]
  rfl
private theorem exactH_eq_359db3a9 : exactH_br 0x359db3a9 = 87042945024 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x359db3a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x359db3a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x359db3a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x359db3a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x359db3a9 / 2^22 = 0x35800000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d6_000, sW2_d6_001, sW2_d6_010, sW2_d6_011, sW2_d6_100, sW2_d6_101, sW2_d6_110, sW2_d6_111]
  rfl
private theorem exactH_eq_359e33a9 : exactH_br 0x359e33a9 = 88663795008 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x359e33a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x359e33a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x359e33a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x359e33a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x359e33a9 / 2^22 = 0x35800000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d6_000, sW2_d6_001, sW2_d6_010, sW2_d6_011, sW2_d6_100, sW2_d6_101, sW2_d6_110, sW2_d6_111]
  rfl
private theorem exactH_eq_35ddb3a9 : exactH_br 0x35ddb3a9 = 87256596480 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x35ddb3a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x35ddb3a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x35ddb3a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35ddb3a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x35ddb3a9 / 2^22 = 0x35c00000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d7_000, sW2_d7_001, sW2_d7_010, sW2_d7_011, sW2_d7_100, sW2_d7_101, sW2_d7_110, sW2_d7_111]
  rfl
private theorem exactH_eq_35de33a9 : exactH_br 0x35de33a9 = 88916736000 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x35de33a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x35de33a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x35de33a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35de33a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x35de33a9 / 2^22 = 0x35c00000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d7_000, sW2_d7_001, sW2_d7_010, sW2_d7_011, sW2_d7_100, sW2_d7_101, sW2_d7_110, sW2_d7_111]
  rfl
private theorem exactH_eq_361db1a9 : exactH_br 0x361db1a9 = 93082275840 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361db1a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361db1a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x1a9, show 0x361db1a9 % 2^12 = 0x1a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361db1a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361db1a9 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_1a9_000, pW0_1a9_001, pW0_1a9_010, pW0_1a9_011, pW0_1a9_100, pW0_1a9_101, pW0_1a9_110, pW0_1a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361db399 : exactH_br 0x361db399 = 95787884544 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361db399 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361db399, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x399, show 0x361db399 % 2^12 = 0x399 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361db399 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361db399 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_399_000, pW0_399_001, pW0_399_010, pW0_399_011, pW0_399_100, pW0_399_101, pW0_399_110, pW0_399_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361db3a7 : exactH_br 0x361db3a7 = 90775044096 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361db3a7 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361db3a7, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a7, show 0x361db3a7 % 2^12 = 0x3a7 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361db3a7 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361db3a7 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a7_000, pW0_3a7_001, pW0_3a7_010, pW0_3a7_011, pW0_3a7_100, pW0_3a7_101, pW0_3a7_110, pW0_3a7_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361db3a9 : exactH_br 0x361db3a9 = 119148429312 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361db3a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361db3a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x361db3a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361db3a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361db3a9 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361e3131 : exactH_br 0x361e3131 = 2213118336 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e3131 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e3131, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x131, show 0x361e3131 % 2^12 = 0x131 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e3131 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e3131 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_131_000, pW0_131_001, pW0_131_010, pW0_131_011, pW0_131_100, pW0_131_101, pW0_131_110, pW0_131_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361e313b : exactH_br 0x361e313b = 22572015360 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e313b v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e313b, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x13b, show 0x361e313b % 2^12 = 0x13b % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e313b w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e313b / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_13b_000, pW0_13b_001, pW0_13b_010, pW0_13b_011, pW0_13b_100, pW0_13b_101, pW0_13b_110, pW0_13b_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361e3147 : exactH_br 0x361e3147 = 25711767808 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e3147 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e3147, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x147, show 0x361e3147 % 2^12 = 0x147 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e3147 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e3147 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_147_000, pW0_147_001, pW0_147_010, pW0_147_011, pW0_147_100, pW0_147_101, pW0_147_110, pW0_147_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361e31a9 : exactH_br 0x361e31a9 = 94743655680 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e31a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e31a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x1a9, show 0x361e31a9 % 2^12 = 0x1a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e31a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e31a9 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_1a9_000, pW0_1a9_001, pW0_1a9_010, pW0_1a9_011, pW0_1a9_100, pW0_1a9_101, pW0_1a9_110, pW0_1a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361e3399 : exactH_br 0x361e3399 = 97648208256 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e3399 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e3399, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x399, show 0x361e3399 % 2^12 = 0x399 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e3399 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e3399 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_399_000, pW0_399_001, pW0_399_010, pW0_399_011, pW0_399_100, pW0_399_101, pW0_399_110, pW0_399_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361e33a7 : exactH_br 0x361e33a7 = 92441503488 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e33a7 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e33a7, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a7, show 0x361e33a7 % 2^12 = 0x3a7 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e33a7 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e33a7 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a7_000, pW0_3a7_001, pW0_3a7_010, pW0_3a7_011, pW0_3a7_100, pW0_3a7_101, pW0_3a7_110, pW0_3a7_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl
private theorem exactH_eq_361e33a9 : exactH_br 0x361e33a9 = 121460314368 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e33a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e33a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x361e33a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e33a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e33a9 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

-- Fast bitsliced coverStatsOfTwins evaluator (zero maxRecDepth!)
private def bsMkC0 (f12 : Nat) : Nat × Nat × Nat × Nat :=
  bsRun M64 0 w0a4P w0a3P w0c6P w0e8P w0e7P f12 (M64, 0, 0, 0)
private theorem bsMkC0_bit (f j : Nat) (hj : j < 64) :
    m4OfNat4 (bsMkC0 (f % 4096)) j = (nfaChunk0 f (w0Lit.getD j 0)) := by
  unfold bsMkC0 nfaChunk0
  rw [bsRun_testBit M64 12 0 0x19a (chunk0Triple (w0Lit.getD j 0)).1 (chunk0Triple (w0Lit.getD j 0)).2.2.1 0x3b0 (chunk0Triple (w0Lit.getD j 0)).2.1 (f % 4096) w0a4P w0a3P w0c6P w0e8P w0e7P (M64, 0, 0, 0) j (M64_bit j hj) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun k hk => by simpa using w0_planes_ok j hj k hk)]
  have hinit : m4OfNat4 (M64, 0, 0, 0) j = m4Init0 := by simp [m4OfNat4, m4Init0, M64_bit j hj]
  rw [hinit, ← show (2^12:Nat) = 4096 from rfl, ← nfaRunBits_mod_fib 12]

private def c0Raw_131 : Nat × Nat × Nat × Nat := (0x8080808000000000, 0x0, 0x80808080, 0x0)
private theorem c0Raw_131_eq : bsMkC0 0x131 = c0Raw_131 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc000c000c000c000, 0x80008000800080)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc000c000c000c000, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc080c080c080c080, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x8080808080808080, 0x0, 0x8080808080808080, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x808000008080, 0x8080000080800000, 0x808000008080, 0x8080000080800000)) (h := by decide)]
  rw [bsRun_step (m' := (0x8080808080808080, 0x0, 0x8080808080808080, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x8080808000000000, 0x0, 0x8080808080808080, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x8080808000000000, 0x0, 0x80808080, 0x0)) (h := by decide)]
  rfl
private def c0Raw_13b : Nat × Nat × Nat × Nat := (0x707070700000000, 0x0, 0x7070707, 0x0)
private theorem c0Raw_13b_eq : bsMkC0 0x13b = c0Raw_13b := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x6767676767676767, 0x2626262626262626, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x606060606060606, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x600060006000600, 0x7000700070007)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x600060006000600, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x707070707070707, 0x0, 0x707070707070707, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x70700000707, 0x707000007070000, 0x70700000707, 0x707000007070000)) (h := by decide)]
  rw [bsRun_step (m' := (0x707070707070707, 0x0, 0x707070707070707, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x707070700000000, 0x0, 0x707070707070707, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x707070700000000, 0x0, 0x7070707, 0x0)) (h := by decide)]
  rfl
private def c0Raw_147 : Nat × Nat × Nat × Nat := (0x7171717100000000, 0x0, 0x71717171, 0x0)
private theorem c0Raw_147_eq : bsMkC0 0x147 = c0Raw_147 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x0, 0x101010101010101)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x7100710071007100, 0x0, 0x71007100710071, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x7171717171717171, 0x0, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x7171717171717171, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x717100007171, 0x7171000071710000, 0x717100007171, 0x7171000071710000)) (h := by decide)]
  rw [bsRun_step (m' := (0x7171717171717171, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x7171717100000000, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x7171717100000000, 0x0, 0x71717171, 0x0)) (h := by decide)]
  rfl
private def c0Raw_1a1 : Nat × Nat × Nat × Nat := (0xc0c000000000, 0x0, 0xc0c0c0c0, 0x0)
private theorem c0Raw_1a1_eq : bsMkC0 0x1a1 = c0Raw_1a1 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xc000c000c000c000, 0x0, 0xc000c000c000c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xc0c00000c0c0, 0x0, 0xc0c00000c0c0, 0xc0c00000c0c00000)) (h := by decide)]
  rw [bsRun_step (m' := (0xc0c00000c0c0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xc0c000000000, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xc0c000000000, 0x0, 0xc0c0c0c0, 0x0)) (h := by decide)]
  rfl
private def c0Raw_1a5 : Nat × Nat × Nat × Nat := (0xe0e000000000, 0x0, 0xe0e0e0e0, 0x0)
private theorem c0Raw_1a5_eq : bsMkC0 0x1a5 = c0Raw_1a5 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xe2e2e2e2e2e2e2e2, 0x202020202020202, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0e0e0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xe000e000e000e000, 0x0, 0xe000e000e000e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xe0e00000e0e0, 0x0, 0xe0e00000e0e0, 0xe0e00000e0e00000)) (h := by decide)]
  rw [bsRun_step (m' := (0xe0e00000e0e0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xe0e000000000, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xe0e000000000, 0x0, 0xe0e0e0e0, 0x0)) (h := by decide)]
  rfl
private def c0Raw_1a7 : Nat × Nat × Nat × Nat := (0x717100000000, 0x0, 0x71717171, 0x0)
private theorem c0Raw_1a7_eq : bsMkC0 0x1a7 = c0Raw_1a7 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x0, 0x101010101010101)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x7100710071007100, 0x0, 0x71007100710071, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x717100007171, 0x7171000071710000)) (h := by decide)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x717100000000, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x717100000000, 0x0, 0x71717171, 0x0)) (h := by decide)]
  rfl
private def c0Raw_1a8 : Nat × Nat × Nat × Nat := (0x515100000000, 0x0, 0x51515151, 0x0)
private theorem c0Raw_1a8_eq : bsMkC0 0x1a8 = c0Raw_1a8 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x5555555555555555, 0x0, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x5555555555555555, 0x0, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x5050505050505050, 0x0, 0x101010101010101, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x5050505050505050, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x5100510051005100, 0x0, 0x51005100510051, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x515100005151, 0x0, 0x515100005151, 0x5151000051510000)) (h := by decide)]
  rw [bsRun_step (m' := (0x515100005151, 0x0, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x515100000000, 0x0, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x515100000000, 0x0, 0x51515151, 0x0)) (h := by decide)]
  rfl
private def c0Raw_1a9 : Nat × Nat × Nat × Nat := (0x2c2c00000000, 0x0, 0x2c2c2c2c, 0x0)
private theorem c0Raw_1a9_eq : bsMkC0 0x1a9 = c0Raw_1a9 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c002c002c002c00, 0x0, 0x2c002c002c002c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00000000, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00000000, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
  rfl
private def c0Raw_1ab : Nat × Nat × Nat × Nat := (0x70600000000, 0x0, 0x7060706, 0x0)
private theorem c0Raw_1ab_eq : bsMkC0 0x1ab = c0Raw_1ab := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x6767676767676767, 0x2626262626262626, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x606060606060606, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x700070007000700, 0x0, 0x6000600060006, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x70600000706, 0x0, 0x70600000706, 0x706000007060000)) (h := by decide)]
  rw [bsRun_step (m' := (0x70600000706, 0x0, 0x706070607060706, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x70600000000, 0x0, 0x706070607060706, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x70600000000, 0x0, 0x7060706, 0x0)) (h := by decide)]
  rfl
private def c0Raw_339 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)
private theorem c0Raw_339_eq : bsMkC0 0x339 = c0Raw_339 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x2c002c002c002c)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x2c2c00002c2c0000, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
  rfl
private def c0Raw_399 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)
private theorem c0Raw_399_eq : bsMkC0 0x399 = c0Raw_399 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x2c002c002c002c)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c002c002c002c, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
  rfl
private def c0Raw_3a7 : Nat × Nat × Nat × Nat := (0x0, 0x71717171, 0x71717171, 0x0)
private theorem c0Raw_3a7_eq : bsMkC0 0x3a7 = c0Raw_3a7 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x0, 0x101010101010101)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x7100710071007100, 0x0, 0x71007100710071, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x717100007171, 0x7171000071710000)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x71717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
  rfl
private def c0Raw_3a9 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)
private theorem c0Raw_3a9_eq : bsMkC0 0x3a9 = c0Raw_3a9 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c002c002c002c00, 0x0, 0x2c002c002c002c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
  rfl
private def c0Raw_3bd : Nat × Nat × Nat × Nat := (0x0, 0x2020202, 0x2020202, 0x0)
private theorem c0Raw_3bd_eq : bsMkC0 0x3bd = c0Raw_3bd := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xe2e2e2e2e2e2e2e2, 0x202020202020202, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x202020202020202, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x200020002000200, 0x2000200020002)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x200020002000200, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x202020202020202, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x202020202020202, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x20200000202, 0x0, 0x20200000202, 0x202000002020000)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x2020202, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
  rfl
private def c0Raw_9a7 : Nat × Nat × Nat × Nat := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)
private theorem c0Raw_9a7_eq : bsMkC0 0x9a7 = c0Raw_9a7 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x0, 0x101010101010101)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x7100710071007100, 0x0, 0x71007100710071, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x717100007171, 0x7171000071710000)) (h := by decide)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x717100000000, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
  rfl
private def c0Raw_aab : Nat × Nat × Nat × Nat := (0x0, 0x706000000000000, 0x706000000000000, 0x0)
private theorem c0Raw_aab_eq : bsMkC0 0xaab = c0Raw_aab := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x6767676767676767, 0x2626262626262626, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x606060606060606, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x700070007000700, 0x0, 0x6000600060006, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706000007060000, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706000007060000, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706000007060000, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
  rfl
private def c0Raw_bb9 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c00000000, 0x0, 0x0)
private theorem c0Raw_bb9_eq : bsMkC0 0xbb9 = c0Raw_bb9 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x2c002c002c002c)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x0)) (h := by decide)]
  rfl
private def c0Raw_cc1 : Nat × Nat × Nat × Nat := (0x0, 0xc0c0000000000000, 0x0, 0x0)
private theorem c0Raw_cc1_eq : bsMkC0 0xcc1 = c0Raw_cc1 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xc000c000c000c000, 0x0, 0xc000c000c000c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xc0c0c0c0c0c0c0c0, 0x0, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0c0c0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c00000c0c00000, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xc0c00000c0c00000, 0x0, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xc0c00000c0c00000, 0xc0c00000, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0x0, 0x0)) (h := by decide)]
  rfl
private def c0Raw_d9b : Nat × Nat × Nat × Nat := (0x0, 0x707070700000000, 0x0, 0x0)
private theorem c0Raw_d9b_eq : bsMkC0 0xd9b = c0Raw_d9b := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x6767676767676767, 0x2626262626262626, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x606060606060606, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x600060006000600, 0x7000700070007)) (h := by decide)]
  rw [bsRun_step (m' := (0x7000700070007, 0x0, 0x707070707070707, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x707070707070707, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x707070707070707, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x70700000707, 0x0, 0x70700000707, 0x707000007070000)) (h := by decide)]
  rw [bsRun_step (m' := (0x70700000707, 0x0, 0x707070707070707, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070700000707, 0x707, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x0, 0x0)) (h := by decide)]
  rfl
private def c0Raw_da5 : Nat × Nat × Nat × Nat := (0x0, 0xe0e0e0e000000000, 0x0, 0x0)
private theorem c0Raw_da5_eq : bsMkC0 0xda5 = c0Raw_da5 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xe2e2e2e2e2e2e2e2, 0x202020202020202, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0e0e0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xe000e000e000e000, 0x0, 0xe000e000e000e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0xe0e00000e0e0, 0x0, 0xe0e00000e0e0, 0xe0e00000e0e00000)) (h := by decide)]
  rw [bsRun_step (m' := (0xe0e00000e0e0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xe0e0e0e00000e0e0, 0xe0e0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0x0, 0x0)) (h := by decide)]
  rfl
private def c0Raw_da8 : Nat × Nat × Nat × Nat := (0x0, 0x5151515100000000, 0x0, 0x0)
private theorem c0Raw_da8_eq : bsMkC0 0xda8 = c0Raw_da8 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x5555555555555555, 0x0, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x5555555555555555, 0x0, 0x0, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x5050505050505050, 0x0, 0x101010101010101, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x5050505050505050, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x5100510051005100, 0x0, 0x51005100510051, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x515100005151, 0x0, 0x515100005151, 0x5151000051510000)) (h := by decide)]
  rw [bsRun_step (m' := (0x515100005151, 0x0, 0x5151515151515151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x5151515100005151, 0x5151, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x0, 0x0)) (h := by decide)]
  rfl
private def c0Raw_da9 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c00000000, 0x0, 0x0)
private theorem c0Raw_da9_eq : bsMkC0 0xda9 = c0Raw_da9 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c002c002c002c00, 0x0, 0x2c002c002c002c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := by decide)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00002c2c, 0x2c2c, 0x0)) (h := by decide)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x0)) (h := by decide)]
  rfl

private theorem bsHi_bit (ba22 f22 : Nat) (lst : List Nat) (a4s a3s c6s e8s e7s : List Nat)
    (s j : Nat) (hj : j < 32) (hs : s < 4)
    (hpl : ∀ k, k < 8 → let (a3, e7, c6) := chunk2Triple (lst.getD j 0) ba22;
      bNat ((a4s.getD k 0).testBit j) = bitOf 0x358 k ∧ bNat ((a3s.getD k 0).testBit j) = bitOf a3 k ∧
      bNat ((c6s.getD k 0).testBit j) = bitOf c6 k ∧ bNat ((e8s.getD k 0).testBit j) = bitOf 0x34a k ∧
      bNat ((e7s.getD k 0).testBit j) = bitOf e7 k)
    (hlen : a4s.length = 8 ∧ a3s.length = 8 ∧ c6s.length = 8 ∧ e8s.length = 8 ∧ e7s.length = 8) :
    let init := (if s == 0 then M32 else 0, if s == 1 then M32 else 0, if s == 2 then M32 else 0, if s == 3 then M32 else 0)
    let r := bsRun M32 0 a4s a3s c6s e8s e7s f22 init
    (r.1 ||| r.2.1 ||| r.2.2.1 ||| r.2.2.2).testBit j = nfaChunk2_8 (f22 * 2^22) (lst.getD j 0) ba22 (m4Single s) := by
  have h := bsRun_testBit M32 8 0 0x358 _ _ 0x34a _ f22 a4s a3s c6s e8s e7s (if s == 0 then M32 else 0, if s == 1 then M32 else 0, if s == 2 then M32 else 0, if s == 3 then M32 else 0) j (M32_bit j hj) hlen (fun k hk => by simpa using hpl k hk)
  have hinit : m4OfNat4 (if s == 0 then M32 else 0, if s == 1 then M32 else 0, if s == 2 then M32 else 0, if s == 3 then M32 else 0) j = m4Single s := by
    match s, hs with | 0, _ => simp [m4OfNat4, m4Single, m4Set, m4Empty, M32_bit j hj] | 1, _ => simp [m4OfNat4, m4Single, m4Set, m4Empty, M32_bit j hj] | 2, _ => simp [m4OfNat4, m4Single, m4Set, m4Empty, M32_bit j hj] | 3, _ => simp [m4OfNat4, m4Single, m4Set, m4Empty, M32_bit j hj]
  rw [hinit] at h
  unfold nfaChunk2_8 m4NonEmpty; simp only [Nat.mul_div_cancel _ (by omega : 0 < 2^22)]
  have hm : ∀ (m : Nat × Nat × Nat × Nat), (m.1 ||| m.2.1 ||| m.2.2.1 ||| m.2.2.2).testBit j = ((m4OfNat4 m j).1 || (m4OfNat4 m j).2.1 || (m4OfNat4 m j).2.2.1 || (m4OfNat4 m j).2.2.2) := by
    intro m; simp [m4OfNat4, Nat.testBit_or]
  rw [hm, h]; simp only [List.getD_eq_getElem?_getD]

private def rev32 (x : Nat) : Nat := (List.range' 0 32).foldl (fun acc j => acc * 2 + (if x.testBit j then 1 else 0)) 0
private theorem buildHi_eq_rev32 (ba22 f22 s : Nat) (lst : List Nat) (a4s a3s c6s e8s e7s : List Nat) (out : Nat)
    (hlst : lst.length = 32)
    (hpl : ∀ j, j < 32 → ∀ k, k < 8 → let (a3, e7, c6) := chunk2Triple (lst.getD j 0) ba22;
      bNat ((a4s.getD k 0).testBit j) = bitOf 0x358 k ∧ bNat ((a3s.getD k 0).testBit j) = bitOf a3 k ∧
      bNat ((c6s.getD k 0).testBit j) = bitOf c6 k ∧ bNat ((e8s.getD k 0).testBit j) = bitOf 0x34a k ∧
      bNat ((e7s.getD k 0).testBit j) = bitOf e7 k)
    (hlen : a4s.length = 8 ∧ a3s.length = 8 ∧ c6s.length = 8 ∧ e8s.length = 8 ∧ e7s.length = 8)
    (hs : s < 4) (mask : Nat)
    (hmask : let init := (if s == 0 then M32 else 0, if s == 1 then M32 else 0, if s == 2 then M32 else 0, if s == 3 then M32 else 0);
      let r := bsRun M32 0 a4s a3s c6s e8s e7s f22 init; (r.1 ||| r.2.1 ||| r.2.2.1 ||| r.2.2.2) = mask)
    (hout : rev32 mask = out) :
    buildHiMask32 (f22 * 2^22) ba22 lst s = out := by
  have hlst_map : lst = (List.range' 0 32).map (fun j => lst.getD j 0) := by
    apply List.ext_getElem; · simp [hlst]
    · intro i hi1 hi2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  unfold buildHiMask32; rw [hlst_map, List.foldl_map, ← hout]; unfold rev32
  have hgen : ∀ (l : List Nat) (acc : Nat), (∀ j ∈ l, j < 32) →
      l.foldl (fun a j => a * 2 + (if nfaChunk2_8 (f22 * 2^22) (lst.getD j 0) ba22 (m4Single s) then 1 else 0)) acc =
      l.foldl (fun a j => a * 2 + (if mask.testBit j then 1 else 0)) acc := by
    intro l; induction l with | nil => intro acc _; rfl | cons j js ih =>
      intro acc hl; simp only [List.foldl_cons]
      have hb := bsHi_bit ba22 f22 lst a4s a3s c6s e8s e7s s j (hl j (by simp)) hs (hpl j (hl j (by simp))) hlen
      dsimp only at hb hmask; rw [hmask] at hb; rw [hb]; exact ih _ (fun x hx => hl x (by simp [hx]))
  exact hgen (List.range' 0 32) 0 (fun x hx => by simp [List.mem_range'] at hx; omega)

private theorem hi_4c_0_00 : hi4For 0x13000000 0 w2B00 = (0x51515151, 0xf3f3f3f3, 0x51515151, 0xf3f3f3f3) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x4c 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x51515151 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x8a8a8a8a (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x4c 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xf3f3f3f3 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x4c 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x51515151 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x8a8a8a8a (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x4c 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xf3f3f3f3 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_4c_0_01 : hi4For 0x13000000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x4c 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x4c 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x4c 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x4c 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_4c_0_10 : hi4For 0x13000000 0 w2B10 = (0xf3f3f3f3, 0x0, 0x0, 0xf3f3f3f3) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x4c 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xf3f3f3f3 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x4c 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x4c 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x4c 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xf3f3f3f3 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_4c_0_11 : hi4For 0x13000000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x4c 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x4c 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x4c 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x4c 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_4c_1_00 : hi4For 0x13000000 1 w2B00 = (0xf3f3f3f3, 0x0, 0x0, 0xf3f3f3f3) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x4c 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xf3f3f3f3 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x4c 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x4c 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x4c 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xf3f3f3f3 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_4c_1_01 : hi4For 0x13000000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x4c 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x4c 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x4c 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x4c 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_4c_1_10 : hi4For 0x13000000 1 w2B10 = (0xf3f3f3f3, 0xa2a2a2a2, 0xf3f3f3f3, 0xa2a2a2a2) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x4c 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xf3f3f3f3 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x4c 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xa2a2a2a2 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x45454545 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x4c 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xf3f3f3f3 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x4c 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xa2a2a2a2 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x45454545 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_4c_1_11 : hi4For 0x13000000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x4c 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x4c 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x4c 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x4c 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_93_0_00 : hi4For 0x24c00000 0 w2B00 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x93 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x93 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x93 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x93 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_93_0_01 : hi4For 0x24c00000 0 w2B01 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x93 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x93 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x93 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x93 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_93_0_10 : hi4For 0x24c00000 0 w2B10 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x93 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x93 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x93 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x93 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_93_0_11 : hi4For 0x24c00000 0 w2B11 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x93 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x93 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x93 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x93 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_93_1_00 : hi4For 0x24c00000 1 w2B00 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x93 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x93 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x93 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x93 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_93_1_01 : hi4For 0x24c00000 1 w2B01 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x93 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x93 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x93 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x93 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_93_1_10 : hi4For 0x24c00000 1 w2B10 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x93 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x93 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x93 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x93 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_93_1_11 : hi4For 0x24c00000 1 w2B11 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x93 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x93 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x93 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x93 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_94_0_00 : hi4For 0x25000000 0 w2B00 = (0x55555555, 0xffffffff, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x94 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x94 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x94 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x94 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_94_0_01 : hi4For 0x25000000 0 w2B01 = (0x55555555, 0xffffffff, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x94 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x94 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x94 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x94 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_94_0_10 : hi4For 0x25000000 0 w2B10 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x94 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x94 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x94 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x94 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_94_0_11 : hi4For 0x25000000 0 w2B11 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x94 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x94 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x94 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x94 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_94_1_00 : hi4For 0x25000000 1 w2B00 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x94 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x94 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x94 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x94 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_94_1_01 : hi4For 0x25000000 1 w2B01 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x94 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x94 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x94 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x94 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_94_1_10 : hi4For 0x25000000 1 w2B10 = (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x94 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x94 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x94 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x94 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_94_1_11 : hi4For 0x25000000 1 w2B11 = (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x94 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x94 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x94 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x94 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_99_0_00 : hi4For 0x26400000 0 w2B00 = (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x99 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x99 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x99 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x99 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_99_0_01 : hi4For 0x26400000 0 w2B01 = (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x99 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x99 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x99 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x99 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_99_0_10 : hi4For 0x26400000 0 w2B10 = (0x0, 0xaaaaaaaa, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x99 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x99 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xaaaaaaaa rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x99 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x99 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_99_0_11 : hi4For 0x26400000 0 w2B11 = (0x0, 0x0, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x99 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x99 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x99 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x99 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_99_1_00 : hi4For 0x26400000 1 w2B00 = (0x0, 0xaaaaaaaa, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x99 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x99 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xaaaaaaaa rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x99 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x99 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_99_1_01 : hi4For 0x26400000 1 w2B01 = (0x0, 0x0, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x99 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x99 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x99 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x99 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_99_1_10 : hi4For 0x26400000 1 w2B10 = (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x99 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x99 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x99 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x99 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_99_1_11 : hi4For 0x26400000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x99 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x99 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x99 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x99 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9b_0_00 : hi4For 0x26c00000 0 w2B00 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x9b 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x9b 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x9b 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x9b 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9b_0_01 : hi4For 0x26c00000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x9b 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x9b 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x9b 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x9b 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9b_0_10 : hi4For 0x26c00000 0 w2B10 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x9b 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x9b 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x9b 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x9b 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9b_0_11 : hi4For 0x26c00000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x9b 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x9b 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x9b 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x9b 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9b_1_00 : hi4For 0x26c00000 1 w2B00 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x9b 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x9b 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x9b 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x9b 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9b_1_01 : hi4For 0x26c00000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x9b 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x9b 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x9b 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x9b 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9b_1_10 : hi4For 0x26c00000 1 w2B10 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x9b 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x9b 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x9b 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x9b 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9b_1_11 : hi4For 0x26c00000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x9b 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x9b 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x9b 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x9b 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9c_0_00 : hi4For 0x27000000 0 w2B00 = (0x55555555, 0xffffffff, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x9c 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x9c 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x9c 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x9c 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9c_0_01 : hi4For 0x27000000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x9c 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x9c 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x9c 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x9c 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9c_0_10 : hi4For 0x27000000 0 w2B10 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x9c 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x9c 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x9c 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x9c 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9c_0_11 : hi4For 0x27000000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x9c 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0x9c 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0x9c 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0x9c 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9c_1_00 : hi4For 0x27000000 1 w2B00 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x9c 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x9c 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x9c 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x9c 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9c_1_01 : hi4For 0x27000000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x9c 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x9c 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x9c 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x9c 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9c_1_10 : hi4For 0x27000000 1 w2B10 = (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x9c 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x9c 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x9c 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x9c 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_9c_1_11 : hi4For 0x27000000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x9c 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0x9c 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0x9c 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0x9c 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_a8_0_00 : hi4For 0x2a000000 0 w2B00 = (0x11111111, 0x11111111, 0x11111111, 0x33333333) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xa8 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xa8 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xa8 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xa8 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x33333333 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_a8_0_01 : hi4For 0x2a000000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xa8 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xa8 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xa8 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xa8 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_a8_0_10 : hi4For 0x2a000000 0 w2B10 = (0x33333333, 0x0, 0x0, 0x33333333) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xa8 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x33333333 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xa8 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xa8 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xa8 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x33333333 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_a8_0_11 : hi4For 0x2a000000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xa8 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xa8 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xa8 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xa8 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_a8_1_00 : hi4For 0x2a000000 1 w2B00 = (0x33333333, 0x0, 0x0, 0x33333333) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xa8 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x33333333 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xa8 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xa8 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xa8 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x33333333 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_a8_1_01 : hi4For 0x2a000000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xa8 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xa8 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xa8 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xa8 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_a8_1_10 : hi4For 0x2a000000 1 w2B10 = (0x33333333, 0x22222222, 0x33333333, 0x22222222) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xa8 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x33333333 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xa8 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x22222222 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x44444444 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xa8 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x33333333 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xa8 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x22222222 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x44444444 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_a8_1_11 : hi4For 0x2a000000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xa8 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xa8 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xa8 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xa8 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_c4_0_00 : hi4For 0x31000000 0 w2B00 = (0x11111111, 0x33333333, 0x11111111, 0x33333333) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xc4 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xc4 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x33333333 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xc4 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xc4 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x33333333 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_c4_0_01 : hi4For 0x31000000 0 w2B01 = (0x11111111, 0x33333333, 0x11111111, 0x33333333) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xc4 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x11111111 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xc4 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x33333333 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xc4 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x11111111 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xc4 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x33333333 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_c4_0_10 : hi4For 0x31000000 0 w2B10 = (0x33333333, 0x0, 0x0, 0x77777777) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xc4 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x33333333 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xc4 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xc4 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xc4 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x77777777 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xeeeeeeee (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_c4_0_11 : hi4For 0x31000000 0 w2B11 = (0x33333333, 0x0, 0x0, 0x33333333) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xc4 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x33333333 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xc4 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xc4 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xc4 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x33333333 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_c4_1_00 : hi4For 0x31000000 1 w2B00 = (0x33333333, 0x0, 0x0, 0x77777777) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xc4 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x33333333 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xc4 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xc4 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xc4 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x77777777 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xeeeeeeee (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_c4_1_01 : hi4For 0x31000000 1 w2B01 = (0x33333333, 0x0, 0x0, 0x33333333) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xc4 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x33333333 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xc4 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xc4 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xc4 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x33333333 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_c4_1_10 : hi4For 0x31000000 1 w2B10 = (0x77777777, 0x22222222, 0x77777777, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xc4 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x77777777 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xeeeeeeee (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xc4 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x22222222 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x44444444 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xc4 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x77777777 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xeeeeeeee (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xc4 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_c4_1_11 : hi4For 0x31000000 1 w2B11 = (0x33333333, 0x22222222, 0x33333333, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xc4 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x33333333 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xc4 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x22222222 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x44444444 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xc4 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x33333333 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xc4 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_cf_0_00 : hi4For 0x33c00000 0 w2B00 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xcf 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xcf 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xcf 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xcf 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_cf_0_01 : hi4For 0x33c00000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xcf 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xcf 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xcf 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xcf 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_cf_0_10 : hi4For 0x33c00000 0 w2B10 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xcf 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xcf 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xcf 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xcf 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_cf_0_11 : hi4For 0x33c00000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xcf 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xcf 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xcf 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xcf 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_cf_1_00 : hi4For 0x33c00000 1 w2B00 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xcf 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xcf 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xcf 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xcf 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_cf_1_01 : hi4For 0x33c00000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xcf 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xcf 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xcf 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xcf 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_cf_1_10 : hi4For 0x33c00000 1 w2B10 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xcf 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xcf 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xcf 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xcf 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_cf_1_11 : hi4For 0x33c00000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xcf 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xcf 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xcf 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xcf 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d0_0_00 : hi4For 0x34000000 0 w2B00 = (0x55555555, 0x55555555, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd0 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd0 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd0 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd0 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d0_0_01 : hi4For 0x34000000 0 w2B01 = (0x0, 0x0, 0x0, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd0 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd0 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd0 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd0 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xaaaaaaaa rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d0_0_10 : hi4For 0x34000000 0 w2B10 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd0 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd0 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd0 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd0 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d0_0_11 : hi4For 0x34000000 0 w2B11 = (0x0, 0x0, 0x0, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd0 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd0 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd0 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd0 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xaaaaaaaa rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d0_1_00 : hi4For 0x34000000 1 w2B00 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd0 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd0 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd0 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd0 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d0_1_01 : hi4For 0x34000000 1 w2B01 = (0x0, 0x0, 0x0, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd0 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd0 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd0 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd0 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xaaaaaaaa rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d0_1_10 : hi4For 0x34000000 1 w2B10 = (0xffffffff, 0x88888888, 0xffffffff, 0x88888888) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd0 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd0 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd0 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd0 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d0_1_11 : hi4For 0x34000000 1 w2B11 = (0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd0 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd0 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd0 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd0 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d1_0_00 : hi4For 0x34400000 0 w2B00 = (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd1 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd1 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd1 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd1 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d1_0_01 : hi4For 0x34400000 0 w2B01 = (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd1 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd1 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xaaaaaaaa rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd1 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xaaaaaaaa rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd1 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xaaaaaaaa rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d1_0_10 : hi4For 0x34400000 0 w2B10 = (0x0, 0x88888888, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd1 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd1 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x88888888 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd1 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd1 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d1_0_11 : hi4For 0x34400000 0 w2B11 = (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd1 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd1 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xaaaaaaaa rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd1 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xaaaaaaaa rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd1 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d1_1_00 : hi4For 0x34400000 1 w2B00 = (0x0, 0x88888888, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd1 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd1 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x88888888 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd1 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd1 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d1_1_01 : hi4For 0x34400000 1 w2B01 = (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd1 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd1 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xaaaaaaaa rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd1 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xaaaaaaaa rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd1 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d1_1_10 : hi4For 0x34400000 1 w2B10 = (0x88888888, 0x88888888, 0x88888888, 0x88888888) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd1 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd1 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd1 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd1 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d1_1_11 : hi4For 0x34400000 1 w2B11 = (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd1 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd1 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd1 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd1 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d3_0_00 : hi4For 0x34c00000 0 w2B00 = (0x44444444, 0x44444444, 0x44444444, 0x44444444) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd3 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd3 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd3 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd3 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d3_0_01 : hi4For 0x34c00000 0 w2B01 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd3 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd3 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd3 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd3 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d3_0_10 : hi4For 0x34c00000 0 w2B10 = (0x0, 0xcccccccc, 0xcccccccc, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd3 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd3 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd3 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd3 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d3_0_11 : hi4For 0x34c00000 0 w2B11 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd3 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd3 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd3 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd3 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d3_1_00 : hi4For 0x34c00000 1 w2B00 = (0x0, 0xcccccccc, 0xcccccccc, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd3 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd3 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd3 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd3 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d3_1_01 : hi4For 0x34c00000 1 w2B01 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd3 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd3 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd3 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd3 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d3_1_10 : hi4For 0x34c00000 1 w2B10 = (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd3 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd3 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd3 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd3 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d3_1_11 : hi4For 0x34c00000 1 w2B11 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd3 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd3 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd3 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd3 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d4_0_00 : hi4For 0x35000000 0 w2B00 = (0x44444444, 0xcccccccc, 0x44444444, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd4 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd4 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd4 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd4 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d4_0_01 : hi4For 0x35000000 0 w2B01 = (0x55555555, 0xffffffff, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd4 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd4 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd4 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd4 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d4_0_10 : hi4For 0x35000000 0 w2B10 = (0xcccccccc, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd4 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd4 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd4 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd4 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d4_0_11 : hi4For 0x35000000 0 w2B11 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd4 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd4 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd4 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd4 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d4_1_00 : hi4For 0x35000000 1 w2B00 = (0xcccccccc, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd4 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd4 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd4 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd4 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d4_1_01 : hi4For 0x35000000 1 w2B01 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd4 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd4 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd4 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd4 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d4_1_10 : hi4For 0x35000000 1 w2B10 = (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd4 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd4 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd4 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd4 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d4_1_11 : hi4For 0x35000000 1 w2B11 = (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd4 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd4 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd4 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd4 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d6_0_00 : hi4For 0x35800000 0 w2B00 = (0xcccccccc, 0x44444444, 0xcccccccc, 0x44444444) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd6 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd6 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd6 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd6 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d6_0_01 : hi4For 0x35800000 0 w2B01 = (0xffffffff, 0x55555555, 0xffffffff, 0x55555555) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd6 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd6 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd6 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd6 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d6_0_10 : hi4For 0x35800000 0 w2B10 = (0x88888888, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd6 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x88888888 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd6 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd6 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd6 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d6_0_11 : hi4For 0x35800000 0 w2B11 = (0xaaaaaaaa, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd6 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xaaaaaaaa rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd6 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd6 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd6 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d6_1_00 : hi4For 0x35800000 1 w2B00 = (0x88888888, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd6 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x88888888 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd6 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd6 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd6 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d6_1_01 : hi4For 0x35800000 1 w2B01 = (0xaaaaaaaa, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd6 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xaaaaaaaa rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd6 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd6 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd6 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d6_1_10 : hi4For 0x35800000 1 w2B10 = (0x88888888, 0xcccccccc, 0x88888888, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd6 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd6 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd6 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd6 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d6_1_11 : hi4For 0x35800000 1 w2B11 = (0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd6 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd6 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd6 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd6 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d7_0_00 : hi4For 0x35c00000 0 w2B00 = (0x44444444, 0x44444444, 0x44444444, 0x44444444) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd7 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd7 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd7 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd7 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d7_0_01 : hi4For 0x35c00000 0 w2B01 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd7 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd7 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd7 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd7 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d7_0_10 : hi4For 0x35c00000 0 w2B10 = (0x0, 0xcccccccc, 0xcccccccc, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd7 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd7 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd7 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd7 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d7_0_11 : hi4For 0x35c00000 0 w2B11 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd7 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd7 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd7 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd7 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d7_1_00 : hi4For 0x35c00000 1 w2B00 = (0x0, 0xcccccccc, 0xcccccccc, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd7 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd7 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd7 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd7 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d7_1_01 : hi4For 0x35c00000 1 w2B01 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd7 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd7 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd7 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd7 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d7_1_10 : hi4For 0x35c00000 1 w2B10 = (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd7 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd7 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd7 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd7 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d7_1_11 : hi4For 0x35c00000 1 w2B11 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd7 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd7 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd7 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd7 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d8_0_00 : hi4For 0x36000000 0 w2B00 = (0x44444444, 0x44444444, 0x44444444, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd8 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd8 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd8 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd8 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d8_0_01 : hi4For 0x36000000 0 w2B01 = (0x55555555, 0x55555555, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd8 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd8 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd8 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd8 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d8_0_10 : hi4For 0x36000000 0 w2B10 = (0xcccccccc, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd8 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd8 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd8 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd8 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d8_0_11 : hi4For 0x36000000 0 w2B11 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd8 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 0 0xd8 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 0 0xd8 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 0 0xd8 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d8_1_00 : hi4For 0x36000000 1 w2B00 = (0xcccccccc, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd8 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd8 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd8 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd8 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d8_1_01 : hi4For 0x36000000 1 w2B01 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd8 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd8 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd8 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd8 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d8_1_10 : hi4For 0x36000000 1 w2B10 = (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd8 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd8 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd8 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd8 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 (by decide) (by decide)
  rw [h0, h1, h2, h3]
private theorem hi_d8_1_11 : hi4For 0x36000000 1 w2B11 = (0xffffffff, 0x0, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd8 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h1 := buildHi_eq_rev32 1 0xd8 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  have h2 := buildHi_eq_rev32 1 0xd8 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff (by decide) (by decide)
  have h3 := buildHi_eq_rev32 1 0xd8 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 (by decide) (by decide)
  rw [h0, h1, h2, h3]

private def bsEvalTwinW1 (f w1 : Nat) (m12 : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let t0 := chunk1Triple w1 0; let t1 := chunk1Triple w1 1
  let br := 0xffffffff
  let pick (v0 v1 : Nat) : List Nat := (List.range' 0 10).map (fun i => (if (v1 >>> i) % 2 == 1 then br else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ br) else 0))
  let a4s := (List.range' 0 10).map (fun i => if (0x142 >>> i) % 2 == 1 then M64 else 0)
  let e8s := (List.range' 0 10).map (fun i => if (0x308 >>> i) % 2 == 1 then M64 else 0)
  bsRun M64 0 a4s (pick t0.1 t1.1) (pick t0.2.2.1 t1.2.2.1) e8s (pick t0.2.1 t1.2.1) (f / 2^12) m12

private theorem w0_br_ok : ∀ j, j < 64 → (0xffffffff : Nat).testBit j = ((chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1) := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => (0xffffffff : Nat).testBit j == ((chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1)) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [chunk0Triple, maj12_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  simpa using (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)

private theorem bsEvalTwinW1_bit (f w1 : Nat) (m12 : Nat × Nat × Nat × Nat) (j : Nat) (hj : j < 64) :
    m4OfNat4 (bsEvalTwinW1 f w1 m12) j =
    let (_, _, _, br0) := chunk0Triple (w0Lit.getD j 0)
    let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 br0
    nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f / 2^12) (m4OfNat4 m12 j) := by
  unfold bsEvalTwinW1
  have hbr := w0_br_ok j hj
  have hpick : ∀ v0 v1 i, i < 10 →
      bNat ((((List.range' 0 10).map (fun i => (if (v1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0))).getD i 0).testBit j) =
      bitOf (if (chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1 then v1 else v0) i := fun v0 v1 i hi => by
    have hget : ((List.range' 0 10).map (fun i => (if (v1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0))).getD i 0 =
        (if (v1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0) := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hget, Nat.testBit_or, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (v0 / 2^i) with hv0 | hv0 <;>
      rcases Nat.mod_two_eq_zero_or_one (v1 / 2^i) with hv1 | hv1 <;>
      cases hbb : ((chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1) <;>
      simp only [bitOf, bNat, hv0, hv1, Nat.testBit_xor, M64_bit j hj, hbr, hbb,
        show ((0:Nat) == 1) = false from rfl, show ((1:Nat) == 1) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
        Bool.true_xor, Bool.or_false, Bool.or_true,
        Bool.not_false, Bool.not_true]
  have hconst : ∀ c i, i < 10 →
      bNat ((((List.range' 0 10).map (fun i => if (c >>> i) % 2 == 1 then M64 else 0)).getD i 0).testBit j) = bitOf c i := fun c i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, show (List.range' 0 10)[i]? = some i from by simp [hi]]
    simp only [Option.map_some, Option.getD_some, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (c / 2^i) with h | h <;> simp [h, bNat, bitOf, M64_bit j hj]
  have hbr01 : (chunk0Triple (w0Lit.getD j 0)).2.2.2 = 0 ∨ (chunk0Triple (w0Lit.getD j 0)).2.2.2 = 1 := by
    unfold chunk0Triple; dsimp only; split <;> omega
  have hp_eq : ∀ v0 v1 k, k < 10 →
      bNat ((((List.range' 0 10).map (fun i => (if (v1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0))).getD k 0).testBit j) =
      bitOf (if (chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1 then v1 else v0) k := hpick
  rcases hbr01 with hb0 | hb1
  · have h := bsRun_testBit M64 10 0 0x142 (chunk1Triple w1 0).1 (chunk1Triple w1 0).2.2.1 0x308 (chunk1Triple w1 0).2.1 (f / 2^12)
      ((List.range' 0 10).map (fun i => if (0x142 >>> i) % 2 == 1 then M64 else 0))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      ((List.range' 0 10).map (fun i => if (0x308 >>> i) % 2 == 1 then M64 else 0))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      m12 j (M64_bit j hj) (by simp) (fun k hk => by
        refine ⟨by rw [Nat.zero_add]; exact hconst 0x142 k hk, ?_, ?_, by rw [Nat.zero_add]; exact hconst 0x308 k hk, ?_⟩
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).1 (chunk1Triple w1 1).1 k hk; rw [hb0] at h; exact h
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).2.2.1 (chunk1Triple w1 1).2.2.1 k hk; rw [hb0] at h; exact h
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).2.1 (chunk1Triple w1 1).2.1 k hk; rw [hb0] at h; exact h)
    dsimp only; rw [hb0]; exact h
  · have h := bsRun_testBit M64 10 0 0x142 (chunk1Triple w1 1).1 (chunk1Triple w1 1).2.2.1 0x308 (chunk1Triple w1 1).2.1 (f / 2^12)
      ((List.range' 0 10).map (fun i => if (0x142 >>> i) % 2 == 1 then M64 else 0))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      ((List.range' 0 10).map (fun i => if (0x308 >>> i) % 2 == 1 then M64 else 0))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      m12 j (M64_bit j hj) (by simp) (fun k hk => by
        refine ⟨by rw [Nat.zero_add]; exact hconst 0x142 k hk, ?_, ?_, by rw [Nat.zero_add]; exact hconst 0x308 k hk, ?_⟩
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).1 (chunk1Triple w1 1).1 k hk; rw [hb1] at h; exact h
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).2.2.1 (chunk1Triple w1 1).2.2.1 k hk; rw [hb1] at h; exact h
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).2.1 (chunk1Triple w1 1).2.1 k hk; rw [hb1] at h; exact h)
    dsimp only; rw [hb1]; exact h

private def bsTwinMask (f w1 : Nat) : Nat × Nat × Nat × Nat := bsEvalTwinW1 f w1 (bsMkC0 (f % 4096))
private theorem orNat_eq_lor (d a b : Nat) : orNat d a b = (a ||| b) % 2^d := by
  induction d generalizing a b with | zero => simp [orNat, Nat.mod_one] | succ d ih =>
    simp only [orNat, ih]; apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero =>
      simp only [Nat.testBit_mod_two_pow, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.testBit_or]
      rw [testBit_eq_bitOf_one, testBit_eq_bitOf_one, testBit_eq_bitOf_one]; unfold bitOf; simp only [Nat.pow_zero, Nat.div_one]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
    | succ i =>
      have hdiv : ((if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * ((a / 2 ||| b / 2) % 2^d)) / 2 = (a / 2 ||| b / 2) % 2^d := by
        have hlt : (if a % 2 == 1 || b % 2 == 1 then 1 else 0) < 2 := by split <;> omega
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [Nat.testBit_succ, hdiv, Nat.testBit_mod_two_pow, Nat.testBit_or, ← Nat.testBit_succ, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (i + 1 < d + 1) ↔ (i < d) from by omega]
private theorem popcountNat_split (d1 d2 x : Nat) : popcountNat (d1 + d2) x = popcountNat d1 x + popcountNat d2 (x / 2^d1) := by
  induction d1 generalizing x with | zero => simp [popcountNat] | succ d1 ih =>
    rw [show d1 + 1 + d2 = (d1 + d2) + 1 from by omega]; simp only [popcountNat, ih (x / 2), div_pow_succ_eq x d1, Nat.add_assoc]
private def pc4 : Nat → Nat | 0=>0 | 1=>1 | 2=>1 | 3=>2 | 4=>1 | 5=>2 | 6=>2 | 7=>3 | 8=>1 | 9=>2 | 10=>2 | 11=>3 | 12=>2 | 13=>3 | 14=>3 | _=>4
private theorem popcountNat_4_eq (x : Nat) : popcountNat 4 x = pc4 (x % 16) := by
  rw [← popcountNat_mod 4 x]; have hm : x % 16 < 16 := Nat.mod_lt x (by omega); generalize x % 16 = y at hm ⊢
  match y, hm with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl | _ + 16, h => omega
private def pc32 (x : Nat) : Nat := pc4 (x%16) + pc4 ((x/16)%16) + pc4 ((x/256)%16) + pc4 ((x/4096)%16) + pc4 ((x/65536)%16) + pc4 ((x/1048576)%16) + pc4 ((x/16777216)%16) + pc4 ((x/268435456)%16)
private theorem popcountNat_32_eq (x : Nat) : popcountNat 32 x = pc32 x := by
  have h8 : ∀ y, popcountNat 8 y = pc4 (y%16) + pc4 ((y/16)%16) := fun y => by change popcountNat (4+4) y = _; rw [popcountNat_split 4 4 y, popcountNat_4_eq, popcountNat_4_eq]
  have h16 : ∀ y, popcountNat 16 y = pc4 (y%16) + pc4 ((y/16)%16) + pc4 ((y/256)%16) + pc4 ((y/4096)%16) := fun y => by change popcountNat (8+8) y = _; rw [popcountNat_split 8 8 y, h8, h8, Nat.div_div_eq_div_mul]; simp only [Nat.add_assoc]
  change popcountNat (16+16) x = pc32 x; rw [popcountNat_split 16 16 x, h16, h16]; unfold pc32; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; simp only [Nat.add_assoc]
private def applyHi4Fast (m : Mask4) (h : Nat × Nat × Nat × Nat) : Nat := ((if m.1 then h.1 else 0) ||| (if m.2.1 then h.2.1 else 0) ||| ((if m.2.2.1 then h.2.2.1 else 0) ||| (if m.2.2.2 then h.2.2.2 else 0))) % 2^32
private theorem applyHi4_eq_fast (m : Mask4) (h : Nat × Nat × Nat × Nat) : applyHi4 m h = applyHi4Fast m h := by
  unfold applyHi4 applyHi4Fast; simp only [orNat_eq_lor]; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 32 <;> simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, hi, decide_true, decide_false, Bool.true_and, Bool.false_and]

private structure BsTwin where
  f : Nat
  m22_0 : Nat×Nat×Nat×Nat
  m22_1 : Nat×Nat×Nat×Nat
  m22_2 : Nat×Nat×Nat×Nat
  m22_3 : Nat×Nat×Nat×Nat
  h000 : Nat×Nat×Nat×Nat
  h001 : Nat×Nat×Nat×Nat
  h010 : Nat×Nat×Nat×Nat
  h011 : Nat×Nat×Nat×Nat
  h100 : Nat×Nat×Nat×Nat
  h101 : Nat×Nat×Nat×Nat
  h110 : Nat×Nat×Nat×Nat
  h111 : Nat×Nat×Nat×Nat
private def btM22 (bt : BsTwin) (w1 : Nat) : Nat×Nat×Nat×Nat :=
  if w1 == 0xc4 then bt.m22_0 else if w1 == 0x144 then bt.m22_1 else if w1 == 0x2c4 then bt.m22_2 else bt.m22_3
private def btHi (bt : BsTwin) (ba b22 b25 : Nat) : Nat×Nat×Nat×Nat :=
  match ba, b22, b25 with | 0,0,0=>bt.h000 | 0,0,_=>bt.h001 | 0,_,0=>bt.h010 | 0,_,_=>bt.h011 | _,0,0=>bt.h100 | _,0,_=>bt.h101 | _,_,0=>bt.h110 | _,_,_=>bt.h111
private def twinMatches (td : TwinData) (bt : BsTwin) : Prop :=
  td.c0.length = 64 ∧ (∀ j, j < 64 → (td.c0.getD j (0, m4Empty, 0)).1 = w0Lit.getD j 0) ∧
  (∀ w1 ∈ w1List, ∀ j, j < 64 → step1 td w1 (td.c0.getD j (0, m4Empty, 0)).2.2 (td.c0.getD j (0, m4Empty, 0)).2.1 = m4OfNat4 (btM22 bt w1) j) ∧
  (∀ ba b22 b25, tdHi td ba b22 b25 = btHi bt ba b22 b25)
private def bsEvalRow (bts : List BsTwin) (ba j : Nat) (w1 : Nat) : Nat × Nat × Nat × Nat :=
  bts.foldl (fun (a00, a01, a10, a11) bt =>
    let m := m4OfNat4 (btM22 bt w1) j
    if !m4NonEmpty m then (a00, a01, a10, a11)
    else ((a00 ||| applyHi4Fast m (btHi bt ba 0 0)) % 2^32, (a01 ||| applyHi4Fast m (btHi bt ba 0 1)) % 2^32,
          (a10 ||| applyHi4Fast m (btHi bt ba 1 0)) % 2^32, (a11 ||| applyHi4Fast m (btHi bt ba 1 1)) % 2^32)) (0, 0, 0, 0)
private def bsEvalW1 (bts : List BsTwin) (w1 : Nat) (lo k : Nat) (acc : Nat×Nat×Nat) : Nat×Nat×Nat :=
  let ba := if 0x281 < w1 then 1 else 0; let b19 := bitOf w1 7
  match k with
  | 0 => acc
  | n + 1 =>
    let w0 := w0Lit.getD lo 0; let b1 := bitOf w0 1; let b10 := bitOf w0 10
    let r := bsEvalRow bts ba lo w1
    let p0 := (b1 + b19) % 2; let p1 := (b1 + b19 + 1) % 2
    let addC (t c z cnt b25 p : Nat) := if b10 == b25 then (t, c, z + cnt) else if p == 1 then (t + cnt, c, z) else (t, c + cnt, z)
    let (t1, c1, z1) := addC acc.1 acc.2.1 acc.2.2 (pc32 r.1) 0 p0
    let (t2, c2, z2) := addC t1 c1 z1 (pc32 r.2.1) 1 p0
    let (t3, c3, z3) := addC t2 c2 z2 (pc32 r.2.2.1) 0 p1
    let (t4, c4, z4) := addC t3 c3 z3 (pc32 r.2.2.2) 1 p1
    bsEvalW1 bts w1 (lo + 1) n (t4, c4, z4)
private def bsCoverStats (bts : List BsTwin) : Nat × Nat × Nat :=
  let s0 := bsEvalW1 bts 0xc4 0 64 (0,0,0); let s1 := bsEvalW1 bts 0x144 0 64 (0,0,0)
  let s2 := bsEvalW1 bts 0x2c4 0 64 (0,0,0); let s3 := bsEvalW1 bts 0x344 0 64 (0,0,0)
  (s0.1+s1.1+s2.1+s3.1, s0.2.1+s1.2.1+s2.2.1+s3.2.1, s0.2.2+s1.2.2+s2.2.2+s3.2.2)

private theorem m4Empty_of_not_nonEmpty (m : Mask4) (h : m4NonEmpty m = false) : m = m4Empty := by
  rcases m with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [m4NonEmpty, m4Empty] at h ⊢

private theorem nfaRunBits_empty (nb i0 a4 a3 c6 e8 e7 fib : Nat) :
    nfaRunBits nb i0 a4 a3 c6 e8 e7 fib m4Empty = m4Empty := by
  induction nb generalizing i0 fib with
  | zero => rfl
  | succ k _ => simp [nfaRunBits, m4Empty, m4NonEmpty]

private theorem bsEvalTwinW1_eq_run (f w1 : Nat) (m12 : Nat × Nat × Nat × Nat)
    (a4s a3s c6s e8s e7s : List Nat) (f12 : Nat)
    (h4 : (List.range' 0 10).map (fun i => if (0x142 >>> i) % 2 == 1 then M64 else 0) = a4s)
    (h3 : (List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)) = a3s)
    (hc : (List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)) = c6s)
    (h8 : (List.range' 0 10).map (fun i => if (0x308 >>> i) % 2 == 1 then M64 else 0) = e8s)
    (h7 : (List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)) = e7s)
    (hf : f / 2^12 = f12) :
    bsEvalTwinW1 f w1 m12 = bsRun M64 0 a4s a3s c6s e8s e7s f12 m12 := by
  unfold bsEvalTwinW1; dsimp only; rw [h4, h3, hc, h8, h7, hf]

private theorem bsEvalTwinW1_c4 (f : Nat) (m12 : Nat × Nat × Nat × Nat) :
    bsEvalTwinW1 f 0xc4 m12 = bsRun M64 0
      [0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0]
      [18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 0]
      [18446744069414584320, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615]
      (f / 4096) m12 :=
  bsEvalTwinW1_eq_run f 0xc4 m12 _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl

private theorem bsEvalTwinW1_144 (f : Nat) (m12 : Nat × Nat × Nat × Nat) :
    bsEvalTwinW1 f 0x144 m12 = bsRun M64 0
      [0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0]
      [18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 18446744073709551615, 0]
      [18446744069414584320, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615]
      [0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615]
      (f / 4096) m12 :=
  bsEvalTwinW1_eq_run f 0x144 m12 _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl

private theorem bsEvalTwinW1_2c4 (f : Nat) (m12 : Nat × Nat × Nat × Nat) :
    bsEvalTwinW1 f 0x2c4 m12 = bsRun M64 0
      [0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0]
      [18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615]
      [18446744069414584320, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 0, 18446744073709551615, 0]
      [0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 0]
      (f / 4096) m12 :=
  bsEvalTwinW1_eq_run f 0x2c4 m12 _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl

private theorem bsEvalTwinW1_344 (f : Nat) (m12 : Nat × Nat × Nat × Nat) :
    bsEvalTwinW1 f 0x344 m12 = bsRun M64 0
      [0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0]
      [18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615]
      [18446744069414584320, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615, 0]
      [0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 0, 18446744073709551615, 0]
      (f / 4096) m12 :=
  bsEvalTwinW1_eq_run f 0x344 m12 _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl

private theorem mkBsTwin_theorem_helper (f : Nat) (bt : BsTwin)
    (hm0 : bsEvalTwinW1 f 0xc4 (bsMkC0 (f % 4096)) = bt.m22_0)
    (hm1 : bsEvalTwinW1 f 0x144 (bsMkC0 (f % 4096)) = bt.m22_1)
    (hm2 : bsEvalTwinW1 f 0x2c4 (bsMkC0 (f % 4096)) = bt.m22_2)
    (hm3 : bsEvalTwinW1 f 0x344 (bsMkC0 (f % 4096)) = bt.m22_3)
    (hh : hi4For ((f / 2^22) * 2^22) 0 w2B00 = bt.h000 ∧
          hi4For ((f / 2^22) * 2^22) 0 w2B01 = bt.h001 ∧
          hi4For ((f / 2^22) * 2^22) 0 w2B10 = bt.h010 ∧
          hi4For ((f / 2^22) * 2^22) 0 w2B11 = bt.h011 ∧
          hi4For ((f / 2^22) * 2^22) 1 w2B00 = bt.h100 ∧
          hi4For ((f / 2^22) * 2^22) 1 w2B01 = bt.h101 ∧
          hi4For ((f / 2^22) * 2^22) 1 w2B10 = bt.h110 ∧
          hi4For ((f / 2^22) * 2^22) 1 w2B11 = bt.h111) :
    twinMatches (mkTwinData f) bt := by
  refine ⟨by simp [mkTwinData, w0List_eq, w0Lit], ?_, ?_, ?_⟩
  · intro j hj; simp only [mkTwinData, w0List_eq, List.getD_eq_getElem?_getD, List.getElem?_map, show j < w0Lit.length from hj, List.getElem?_eq_getElem, Option.map_some, Option.getD_some, mkC0]
  · intro w1 hw1 j hj
    have hget : (mkTwinData f).c0.getD j (0, m4Empty, 0) = mkC0 f (w0Lit.getD j 0) := by
      simp only [mkTwinData, w0List_eq, List.getD_eq_getElem?_getD, List.getElem?_map, show j < w0Lit.length from hj, List.getElem?_eq_getElem, Option.map_some, Option.getD_some]
    rw [hget]
    have h12 : nfaRunBits 12 0 0x19a (chunk0Triple (w0Lit.getD j 0)).1 (chunk0Triple (w0Lit.getD j 0)).2.2.1 0x3b0 (chunk0Triple (w0Lit.getD j 0)).2.1 f m4Init0 = m4OfNat4 (bsMkC0 (f % 4096)) j := by
      have h := bsMkC0_bit f j hj; unfold nfaChunk0 at h; exact h.symm
    have hstep_gen : ∀ m12 : Nat × Nat × Nat × Nat,
        (if !m4NonEmpty (m4OfNat4 m12 j) then m4Empty else let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 (chunk0Triple (w0Lit.getD j 0)).2.2.2; nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f / 2^12) (m4OfNat4 m12 j)) = m4OfNat4 (bsEvalTwinW1 f w1 m12) j := by
      intro m12
      rw [bsEvalTwinW1_bit f w1 m12 j hj]
      cases hne : m4NonEmpty (m4OfNat4 m12 j)
      · have hem : m4OfNat4 m12 j = m4Empty := m4Empty_of_not_nonEmpty _ hne
        rw [hem]; simp only [Bool.not_false, ↓reduceIte]
        exact (nfaRunBits_empty _ _ _ _ _ _ _ _).symm
      · simp
    calc step1 (mkTwinData f) w1 (mkC0 f (w0Lit.getD j 0)).2.2 (mkC0 f (w0Lit.getD j 0)).2.1
        = (if !m4NonEmpty (m4OfNat4 (bsMkC0 (f % 4096)) j) then m4Empty else let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 (chunk0Triple (w0Lit.getD j 0)).2.2.2; nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f / 2^12) (m4OfNat4 (bsMkC0 (f % 4096)) j)) := by
            unfold step1 mkC0; dsimp only
            exact congrArg (fun m12 => if !m4NonEmpty m12 then m4Empty else let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 (chunk0Triple (w0Lit.getD j 0)).2.2.2; nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f / 2^12) m12) h12
      _ = m4OfNat4 (bsEvalTwinW1 f w1 (bsMkC0 (f % 4096))) j := hstep_gen (bsMkC0 (f % 4096))
      _ = m4OfNat4 (btM22 bt w1) j := by
            rw [w1List_eq] at hw1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
            rcases hw1 with rfl | rfl | rfl | rfl
            · exact congrArg (m4OfNat4 · j) hm0
            · exact congrArg (m4OfNat4 · j) hm1
            · exact congrArg (m4OfNat4 · j) hm2
            · exact congrArg (m4OfNat4 · j) hm3
  · intro ba b22 b25
    have hhi : ∀ ba' lst, hi4For f ba' lst = hi4For ((f / 2^22) * 2^22) ba' lst := fun ba' lst => by
      unfold hi4For buildHiMask32 nfaChunk2_8; simp only [Nat.mul_div_cancel _ (by omega : 0 < 2^22)]
    cases ba <;> cases b22 <;> cases b25 <;> simp only [tdHi, mkTwinData, btHi, hhi]
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2.1
    · exact hh.2.2.2.2.1
    · exact hh.2.2.2.2.2.1
    · exact hh.2.2.2.2.2.2.1
    · exact hh.2.2.2.2.2.2.2

private inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {l1 : List α} {l2 : List β} : R a b → All2 R l1 l2 → All2 R (a :: l1) (b :: l2)
private theorem All2.left_len {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : All2 R l1 l2) : ∀ {P : α → Prop}, (∀ a b, R a b → P a) → ∀ a ∈ l1, P a := by
  intro P hP a ha; induction h with
  | nil => simp at ha
  | cons hr _ ih => simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact hP _ _ hr; exact ih ha
private theorem drop_head_getD {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : (l.drop i).head? = some (l.getD i d) := by
  induction l generalizing i with | nil => simp at h | cons x xs ih => cases i with | zero => simp [List.getD] | succ i => exact ih i (by simpa using h)
private theorem drop_tail_eq {α : Type} (l : List α) (i : Nat) : (l.drop i).tail = l.drop (i + 1) := by
  induction l generalizing i with | nil => simp | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i
private theorem coverLoop_eq_bsEvalW1 (tds : List TwinData) (bts : List BsTwin) (w1 lo k : Nat) (acc : Nat×Nat×Nat)
    (hzip : All2 twinMatches tds bts) (hne : tds ≠ []) (hw1 : w1 ∈ w1List) (hb : lo + k ≤ 64) :
    coverLoop tds w1 (if 0x281 < w1 then 1 else 0) (bitOf w1 7) k (tds.map (fun td => td.c0.drop lo)) acc =
    bsEvalW1 bts w1 lo k acc := by
  induction k generalizing lo acc with | zero => rfl | succ n ih =>
    have hlo : lo < 64 := by omega
    have hheads : (tds.map (fun td => td.c0.drop lo)).filterMap (fun l => l.head?) = tds.map (fun td => td.c0.getD lo (0, m4Empty, 0)) := by
      have hmem : ∀ td ∈ tds, td.c0.length = 64 :=
        All2.left_len hzip (fun _ _ hm => hm.1)
      have haux : ∀ (l : List TwinData), (∀ td ∈ l, td.c0.length = 64) → (l.map (fun td => td.c0.drop lo)).filterMap (fun r => r.head?) = l.map (fun td => td.c0.getD lo (0, m4Empty, 0)) := fun l => by
        induction l with | nil => intro _; rfl | cons td rest ihr =>
          intro hm; have hl : lo < td.c0.length := by rw [hm td (by simp)]; omega
          simp only [List.map_cons, List.filterMap_cons, drop_head_getD td.c0 lo (0, m4Empty, 0) hl, ihr (fun x hx => hm x (by simp [hx]))]
      exact haux tds hmem
    have htails : (tds.map (fun td => td.c0.drop lo)).map (fun l => l.tail) = tds.map (fun td => td.c0.drop (lo + 1)) := by simp [List.map_map, Function.comp]
    have hw0 : (match (tds.map (fun td => td.c0.getD lo (0, m4Empty, 0))).head? with | some h => h.1 | none => 0) = w0Lit.getD lo 0 := by
      cases hzip with | nil => exact absurd rfl hne | cons hm _ => simpa only [List.map_cons, List.head?_cons] using hm.2.1 lo hlo
    have hrow : ∀ (tL : List TwinData) (bL : List BsTwin) (a : Nat×Nat×Nat×Nat), All2 twinMatches tL bL →
        (a.1 < 2^32 ∧ a.2.1 < 2^32 ∧ a.2.2.1 < 2^32 ∧ a.2.2.2 < 2^32) →
        (List.zip tL (tL.map (fun td => td.c0.getD lo (0, m4Empty, 0)))).foldl (fun (a00, a01, a10, a11) (td, (_, m12, br0)) =>
          let m22 := step1 td w1 br0 m12; if !m4NonEmpty m22 then (a00, a01, a10, a11)
          else (orNat 32 a00 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 0 0)), orNat 32 a01 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 0 1)),
                orNat 32 a10 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 1 0)), orNat 32 a11 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 1 1)))) a =
        bL.foldl (fun (a00, a01, a10, a11) bt =>
          let m := m4OfNat4 (btM22 bt w1) lo; if !m4NonEmpty m then (a00, a01, a10, a11)
          else ((a00 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 0 0)) % 2^32, (a01 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 0 1)) % 2^32,
                (a10 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 1 0)) % 2^32, (a11 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 1 1)) % 2^32)) a := by
      intro tL bL a hz ha; induction hz generalizing a with | nil => rfl | cons hm hrest ihr =>
        rename_i td bt tR bR; rcases a with ⟨a00, a01, a10, a11⟩
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have hhead : (let m22 := step1 td w1 (td.c0.getD lo (0, m4Empty, 0)).2.2 (td.c0.getD lo (0, m4Empty, 0)).2.1
          if !m4NonEmpty m22 then (a00, a01, a10, a11)
          else (orNat 32 a00 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 0 0)), orNat 32 a01 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 0 1)),
                orNat 32 a10 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 1 0)), orNat 32 a11 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 1 1)))) =
          (let m := m4OfNat4 (btM22 bt w1) lo
           if !m4NonEmpty m then (a00, a01, a10, a11)
           else ((a00 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 0 0)) % 2^32, (a01 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 0 1)) % 2^32,
                 (a10 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 1 0)) % 2^32, (a11 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 1 1)) % 2^32)) := by
          dsimp only; rw [hm.2.2.1 w1 hw1 lo hlo, hm.2.2.2, hm.2.2.2, hm.2.2.2, hm.2.2.2]
          simp only [orNat_eq_lor, applyHi4_eq_fast]
        rw [hhead]
        by_cases hne' : (!m4NonEmpty (m4OfNat4 (btM22 bt w1) lo)) = true
        · simp only [hne', ↓reduceIte]; exact ihr (a00, a01, a10, a11) ha
        · simp only [hne', Bool.false_eq_true, ↓reduceIte]
          exact ihr _ ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    unfold coverLoop bsEvalW1; simp only [hheads, htails, hw0, popcountNat_32_eq]
    rw [hrow tds bts (0,0,0,0) hzip ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩]
    exact ih (lo + 1) _ (by omega)

private theorem coverStats_eq_bs (tds : List TwinData) (bts : List BsTwin) (hzip : All2 twinMatches tds bts) (hne : tds ≠ []) :
    coverStatsOfTwins tds = bsCoverStats bts := by
  have hev : ∀ w1 ∈ w1List, coverLoop tds w1 (if 0x281 < w1 then 1 else 0) (bitOf w1 7) 64 (tds.map (·.c0)) (0,0,0) = bsEvalW1 bts w1 0 64 (0,0,0) := fun w1 hw1 => by
    rw [show tds.map (·.c0) = tds.map (fun td => td.c0.drop 0) from by simp]
    exact coverLoop_eq_bsEvalW1 tds bts w1 0 64 (0,0,0) hzip hne hw1 (by omega)
  unfold coverStatsOfTwins bsCoverStats
  have h0 := hev 0xc4 (by rw [w1List_eq]; simp)
  have h1 := hev 0x144 (by rw [w1List_eq]; simp)
  have h2 := hev 0x2c4 (by rw [w1List_eq]; simp)
  have h3 := hev 0x344 (by rw [w1List_eq]; simp)
  dsimp only; rw [h0, h1, h2, h3]

private theorem bsEvalW1_add (bts : List BsTwin) (w1 lo k1 k2 : Nat) (acc : Nat×Nat×Nat) :
    bsEvalW1 bts w1 lo (k1 + k2) acc = bsEvalW1 bts w1 (lo + k1) k2 (bsEvalW1 bts w1 lo k1 acc) := by
  induction k1 generalizing lo acc with | zero => simp [bsEvalW1] | succ k1 ih =>
    rw [show k1+1+k2 = (k1+k2)+1 from by omega]; simp only [bsEvalW1]; rw [ih (lo+1), show lo + 1 + k1 = lo + (k1 + 1) from by omega]

private def bt_131e31ab : BsTwin := { f := 0x131e31ab, m22_0 := (0x0, 0x70607060706, 0x0, 0x70607060706), m22_1 := (0x0, 0x0, 0x0, 0x70607060706), m22_2 := (0x70607060706, 0x0, 0x70607060706, 0x0), m22_3 := (0x0, 0x0, 0x70607060706, 0x0), h000 := (0x51515151, 0xf3f3f3f3, 0x51515151, 0xf3f3f3f3), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0xf3f3f3f3, 0x0, 0x0, 0xf3f3f3f3), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0xf3f3f3f3, 0x0, 0x0, 0xf3f3f3f3), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0xf3f3f3f3, 0xa2a2a2a2, 0xf3f3f3f3, 0xa2a2a2a2), h111 := (0x0, 0x0, 0x0, 0x0) }
private theorem tm_131e31ab : twinMatches (mkTwinData 0x131e31ab) bt_131e31ab := mkBsTwin_theorem_helper 0x131e31ab bt_131e31ab
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x70607060706, 0x0, 0x70607060706, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x70607060706, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_4c_0_00, hi_4c_0_01, hi_4c_0_10, hi_4c_0_11, hi_4c_1_00, hi_4c_1_01, hi_4c_1_10, hi_4c_1_11⟩
private def bt_24ddad9b : BsTwin := { f := 0x24ddad9b, m22_0 := (0x0, 0x707070700000000, 0x0, 0x707070700000000), m22_1 := (0x0, 0x0, 0x0, 0x707070700000000), m22_2 := (0x707070700000000, 0x0, 0x707070700000000, 0x0), m22_3 := (0x0, 0x0, 0x707070700000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }
private theorem tm_24ddad9b : twinMatches (mkTwinData 0x24ddad9b) bt_24ddad9b := mkBsTwin_theorem_helper 0x24ddad9b bt_24ddad9b
  (by
    rw [c0Raw_d9b_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_d9b
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x0, 0x707070700000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_d9b_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_d9b
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_d9b_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_d9b
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x707070700000000, 0x0, 0x707070700000000, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_d9b_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_d9b
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x707070700000000, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_93_0_00, hi_93_0_01, hi_93_0_10, hi_93_0_11, hi_93_1_00, hi_93_1_01, hi_93_1_10, hi_93_1_11⟩
private def bt_24ddada8 : BsTwin := { f := 0x24ddada8, m22_0 := (0x0, 0x5151515100000000, 0x0, 0x5151515100000000), m22_1 := (0x0, 0x0, 0x0, 0x5151515100000000), m22_2 := (0x5151515100000000, 0x0, 0x5151515100000000, 0x0), m22_3 := (0x0, 0x0, 0x5151515100000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }
private theorem tm_24ddada8 : twinMatches (mkTwinData 0x24ddada8) bt_24ddada8 := mkBsTwin_theorem_helper 0x24ddada8 bt_24ddada8
  (by
    rw [c0Raw_da8_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_da8
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x0, 0x5151515100000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_da8_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_da8
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_da8_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_da8
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x5151515100000000, 0x0, 0x5151515100000000, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_da8_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_da8
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x5151515100000000, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_93_0_00, hi_93_0_01, hi_93_0_10, hi_93_0_11, hi_93_1_00, hi_93_1_01, hi_93_1_10, hi_93_1_11⟩
private def bt_24ddada9 : BsTwin := { f := 0x24ddada9, m22_0 := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000), m22_2 := (0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c00000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }
private theorem tm_24ddada9 : twinMatches (mkTwinData 0x24ddada9) bt_24ddada9 := mkBsTwin_theorem_helper 0x24ddada9 bt_24ddada9
  (by
    rw [c0Raw_da9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_da9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_da9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_da9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_da9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_da9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_da9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_da9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_93_0_00, hi_93_0_01, hi_93_0_10, hi_93_0_11, hi_93_1_00, hi_93_1_01, hi_93_1_10, hi_93_1_11⟩
private def bt_251dabb9 : BsTwin := { f := 0x251dabb9, m22_0 := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000), m22_2 := (0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c00000000, 0x0), h000 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h001 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa), h111 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) }
private theorem tm_251dabb9 : twinMatches (mkTwinData 0x251dabb9) bt_251dabb9 := mkBsTwin_theorem_helper 0x251dabb9 bt_251dabb9
  (by
    rw [c0Raw_bb9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_bb9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_bb9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_bb9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_bb9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_bb9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_bb9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_bb9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c00000000, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_94_0_00, hi_94_0_01, hi_94_0_10, hi_94_0_11, hi_94_1_00, hi_94_1_01, hi_94_1_10, hi_94_1_11⟩
private def bt_265dada5 : BsTwin := { f := 0x265dada5, m22_0 := (0x0, 0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000), m22_1 := (0x0, 0x0, 0x0, 0xe0e0e0e000000000), m22_2 := (0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000, 0x0), m22_3 := (0x0, 0x0, 0xe0e0e0e000000000, 0x0), h000 := (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff), h001 := (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff), h010 := (0x0, 0xaaaaaaaa, 0xffffffff, 0x0), h011 := (0x0, 0x0, 0xffffffff, 0x0), h100 := (0x0, 0xaaaaaaaa, 0xffffffff, 0x0), h101 := (0x0, 0x0, 0xffffffff, 0x0), h110 := (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa), h111 := (0x0, 0x0, 0x0, 0x0) }
private theorem tm_265dada5 : twinMatches (mkTwinData 0x265dada5) bt_265dada5 := mkBsTwin_theorem_helper 0x265dada5 bt_265dada5
  (by
    rw [c0Raw_da5_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_da5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_da5_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_da5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_da5_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_da5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_da5_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_da5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e000000000, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_99_0_00, hi_99_0_01, hi_99_0_10, hi_99_0_11, hi_99_1_00, hi_99_1_01, hi_99_1_10, hi_99_1_11⟩
private def bt_26ddb1a9 : BsTwin := { f := 0x26ddb1a9, m22_0 := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c), m22_2 := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0x0, 0x0, 0x0, 0x0) }
private theorem tm_26ddb1a9 : twinMatches (mkTwinData 0x26ddb1a9) bt_26ddb1a9 := mkBsTwin_theorem_helper 0x26ddb1a9 bt_26ddb1a9
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_9b_0_00, hi_9b_0_01, hi_9b_0_10, hi_9b_0_11, hi_9b_1_00, hi_9b_1_01, hi_9b_1_10, hi_9b_1_11⟩
private def bt_271db1a5 : BsTwin := { f := 0x271db1a5, m22_0 := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0), m22_1 := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0), m22_2 := (0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0, 0x0), m22_3 := (0x0, 0x0, 0xe0e0e0e0e0e0, 0x0), h000 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa), h111 := (0x0, 0x0, 0x0, 0x0) }
private theorem tm_271db1a5 : twinMatches (mkTwinData 0x271db1a5) bt_271db1a5 := mkBsTwin_theorem_helper 0x271db1a5 bt_271db1a5
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_9c_0_00, hi_9c_0_01, hi_9c_0_10, hi_9c_0_11, hi_9c_1_00, hi_9c_1_01, hi_9c_1_10, hi_9c_1_11⟩
private def bt_2a1dacc1 : BsTwin := { f := 0x2a1dacc1, m22_0 := (0x0, 0xc0c0000000000000, 0x0, 0xc0c0000000000000), m22_1 := (0x0, 0x0, 0x0, 0xc0c0000000000000), m22_2 := (0xc0c0000000000000, 0x0, 0xc0c0000000000000, 0x0), m22_3 := (0x0, 0x0, 0xc0c0000000000000, 0x0), h000 := (0x11111111, 0x11111111, 0x11111111, 0x33333333), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0x33333333, 0x0, 0x0, 0x33333333), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0x33333333, 0x0, 0x0, 0x33333333), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0x33333333, 0x22222222, 0x33333333, 0x22222222), h111 := (0x0, 0x0, 0x0, 0x0) }
private theorem tm_2a1dacc1 : twinMatches (mkTwinData 0x2a1dacc1) bt_2a1dacc1 := mkBsTwin_theorem_helper 0x2a1dacc1 bt_2a1dacc1
  (by
    rw [c0Raw_cc1_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_cc1
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_cc1_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_cc1
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_cc1_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_cc1
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0xc0c0000000000000, 0x0, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_cc1_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_cc1
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0000000000000, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_a8_0_00, hi_a8_0_01, hi_a8_0_10, hi_a8_0_11, hi_a8_1_00, hi_a8_1_01, hi_a8_1_10, hi_a8_1_11⟩
private def bt_311e3339 : BsTwin := { f := 0x311e3339, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x11111111, 0x33333333, 0x11111111, 0x33333333), h001 := (0x11111111, 0x33333333, 0x11111111, 0x33333333), h010 := (0x33333333, 0x0, 0x0, 0x77777777), h011 := (0x33333333, 0x0, 0x0, 0x33333333), h100 := (0x33333333, 0x0, 0x0, 0x77777777), h101 := (0x33333333, 0x0, 0x0, 0x33333333), h110 := (0x77777777, 0x22222222, 0x77777777, 0xaaaaaaaa), h111 := (0x33333333, 0x22222222, 0x33333333, 0x0) }
private theorem tm_311e3339 : twinMatches (mkTwinData 0x311e3339) bt_311e3339 := mkBsTwin_theorem_helper 0x311e3339 bt_311e3339
  (by
    rw [c0Raw_339_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_339
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_339_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_339
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_339_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_339
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_339_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_339
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_c4_0_00, hi_c4_0_01, hi_c4_0_10, hi_c4_0_11, hi_c4_1_00, hi_c4_1_01, hi_c4_1_10, hi_c4_1_11⟩
private def bt_33de31a7 : BsTwin := { f := 0x33de31a7, m22_0 := (0x0, 0x717171717171, 0x0, 0x717171717171), m22_1 := (0x0, 0x0, 0x0, 0x717171717171), m22_2 := (0x717171717171, 0x0, 0x717171717171, 0x0), m22_3 := (0x0, 0x0, 0x717171717171, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0x0, 0x0, 0x0, 0x0) }
private theorem tm_33de31a7 : twinMatches (mkTwinData 0x33de31a7) bt_33de31a7 := mkBsTwin_theorem_helper 0x33de31a7 bt_33de31a7
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x717171717171, 0x0, 0x717171717171, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x717171717171, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_cf_0_00, hi_cf_0_01, hi_cf_0_10, hi_cf_0_11, hi_cf_1_00, hi_cf_1_01, hi_cf_1_10, hi_cf_1_11⟩
private def bt_341e29a7 : BsTwin := { f := 0x341e29a7, m22_0 := (0x0, 0x7171717100000000, 0x0, 0x7171717100000000), m22_1 := (0x0, 0x0, 0x0, 0x7171717100000000), m22_2 := (0x7171717100000000, 0x0, 0x7171717100000000, 0x0), m22_3 := (0x0, 0x0, 0x7171717100000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h001 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h110 := (0xffffffff, 0x88888888, 0xffffffff, 0x88888888), h111 := (0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa) }
private theorem tm_341e29a7 : twinMatches (mkTwinData 0x341e29a7) bt_341e29a7 := mkBsTwin_theorem_helper 0x341e29a7 bt_341e29a7
  (by
    rw [c0Raw_9a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_9a7
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x0, 0x7171717100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x0, 0x7171717100000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_9a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_9a7
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_9a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_9a7
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x0, 0x7171717100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x7171717100000000, 0x0, 0x7171717100000000, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_9a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_9a7
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x7171717100000000, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d0_0_00, hi_d0_0_01, hi_d0_0_10, hi_d0_0_11, hi_d0_1_00, hi_d0_1_01, hi_d0_1_10, hi_d0_1_11⟩
private def bt_341e2aab : BsTwin := { f := 0x341e2aab, m22_0 := (0x0, 0x706000000000000, 0x0, 0x706000000000000), m22_1 := (0x0, 0x0, 0x0, 0x706000000000000), m22_2 := (0x706000000000000, 0x0, 0x706000000000000, 0x0), m22_3 := (0x0, 0x0, 0x706000000000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h001 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h110 := (0xffffffff, 0x88888888, 0xffffffff, 0x88888888), h111 := (0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa) }
private theorem tm_341e2aab : twinMatches (mkTwinData 0x341e2aab) bt_341e2aab := mkBsTwin_theorem_helper 0x341e2aab bt_341e2aab
  (by
    rw [c0Raw_aab_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_aab
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x0, 0x706000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x0, 0x706000000000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_aab_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_aab
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_aab_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_aab
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x0, 0x706000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x706000000000000, 0x0, 0x706000000000000, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_aab_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_aab
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x706000000000000, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d0_0_00, hi_d0_0_01, hi_d0_0_10, hi_d0_0_11, hi_d0_1_00, hi_d0_1_01, hi_d0_1_10, hi_d0_1_11⟩
private def bt_341e31a7 : BsTwin := { f := 0x341e31a7, m22_0 := (0x0, 0x717171717171, 0x0, 0x717171717171), m22_1 := (0x0, 0x0, 0x0, 0x717171717171), m22_2 := (0x717171717171, 0x0, 0x717171717171, 0x0), m22_3 := (0x0, 0x0, 0x717171717171, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h001 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h110 := (0xffffffff, 0x88888888, 0xffffffff, 0x88888888), h111 := (0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa) }
private theorem tm_341e31a7 : twinMatches (mkTwinData 0x341e31a7) bt_341e31a7 := mkBsTwin_theorem_helper 0x341e31a7 bt_341e31a7
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x717171717171, 0x0, 0x717171717171, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x717171717171, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d0_0_00, hi_d0_0_01, hi_d0_0_10, hi_d0_0_11, hi_d0_1_00, hi_d0_1_01, hi_d0_1_10, hi_d0_1_11⟩
private def bt_345e31a1 : BsTwin := { f := 0x345e31a1, m22_0 := (0x0, 0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0), m22_1 := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0), m22_2 := (0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0, 0x0), m22_3 := (0x0, 0x0, 0xc0c0c0c0c0c0, 0x0), h000 := (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff), h001 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa), h010 := (0x0, 0x88888888, 0xffffffff, 0x0), h011 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0), h100 := (0x0, 0x88888888, 0xffffffff, 0x0), h101 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0), h110 := (0x88888888, 0x88888888, 0x88888888, 0x88888888), h111 := (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) }
private theorem tm_345e31a1 : twinMatches (mkTwinData 0x345e31a1) bt_345e31a1 := mkBsTwin_theorem_helper 0x345e31a1 bt_345e31a1
  (by
    rw [c0Raw_1a1_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a1
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a1_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a1
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a1_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a1
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0)) (h := by decide)]
    rw [bsRun_step (m' := (0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a1_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a1
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d1_0_00, hi_d1_0_01, hi_d1_0_10, hi_d1_0_11, hi_d1_1_00, hi_d1_1_01, hi_d1_1_10, hi_d1_1_11⟩
private def bt_345e31ab : BsTwin := { f := 0x345e31ab, m22_0 := (0x0, 0x70607060706, 0x0, 0x70607060706), m22_1 := (0x0, 0x0, 0x0, 0x70607060706), m22_2 := (0x70607060706, 0x0, 0x70607060706, 0x0), m22_3 := (0x0, 0x0, 0x70607060706, 0x0), h000 := (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff), h001 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa), h010 := (0x0, 0x88888888, 0xffffffff, 0x0), h011 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0), h100 := (0x0, 0x88888888, 0xffffffff, 0x0), h101 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0), h110 := (0x88888888, 0x88888888, 0x88888888, 0x88888888), h111 := (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) }
private theorem tm_345e31ab : twinMatches (mkTwinData 0x345e31ab) bt_345e31ab := mkBsTwin_theorem_helper 0x345e31ab bt_345e31ab
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x70607060706, 0x0, 0x70607060706, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x70607060706, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d1_0_00, hi_d1_0_01, hi_d1_0_10, hi_d1_0_11, hi_d1_1_00, hi_d1_1_01, hi_d1_1_10, hi_d1_1_11⟩
private def bt_34ddb1a5 : BsTwin := { f := 0x34ddb1a5, m22_0 := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0), m22_1 := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0), m22_2 := (0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0, 0x0), m22_3 := (0x0, 0x0, 0xe0e0e0e0e0e0, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }
private theorem tm_34ddb1a5 : twinMatches (mkTwinData 0x34ddb1a5) bt_34ddb1a5 := mkBsTwin_theorem_helper 0x34ddb1a5 bt_34ddb1a5
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d3_0_00, hi_d3_0_01, hi_d3_0_10, hi_d3_0_11, hi_d3_1_00, hi_d3_1_01, hi_d3_1_10, hi_d3_1_11⟩
private def bt_34ddb1a8 : BsTwin := { f := 0x34ddb1a8, m22_0 := (0x0, 0x515151515151, 0x0, 0x515151515151), m22_1 := (0x0, 0x0, 0x0, 0x515151515151), m22_2 := (0x515151515151, 0x0, 0x515151515151, 0x0), m22_3 := (0x0, 0x0, 0x515151515151, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }
private theorem tm_34ddb1a8 : twinMatches (mkTwinData 0x34ddb1a8) bt_34ddb1a8 := mkBsTwin_theorem_helper 0x34ddb1a8 bt_34ddb1a8
  (by
    rw [c0Raw_1a8_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a8
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x0, 0x515151515151)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a8_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a8
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a8_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a8
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x515151515151, 0x0, 0x515151515151, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a8_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a8
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x515151515151, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d3_0_00, hi_d3_0_01, hi_d3_0_10, hi_d3_0_11, hi_d3_1_00, hi_d3_1_01, hi_d3_1_10, hi_d3_1_11⟩
private def bt_351db3a9 : BsTwin := { f := 0x351db3a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0xcccccccc, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) }
private theorem tm_351db3a9 : twinMatches (mkTwinData 0x351db3a9) bt_351db3a9 := mkBsTwin_theorem_helper 0x351db3a9 bt_351db3a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d4_0_00, hi_d4_0_01, hi_d4_0_10, hi_d4_0_11, hi_d4_1_00, hi_d4_1_01, hi_d4_1_10, hi_d4_1_11⟩
private def bt_351e33a9 : BsTwin := { f := 0x351e33a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0xcccccccc, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) }
private theorem tm_351e33a9 : twinMatches (mkTwinData 0x351e33a9) bt_351e33a9 := mkBsTwin_theorem_helper 0x351e33a9 bt_351e33a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d4_0_00, hi_d4_0_01, hi_d4_0_10, hi_d4_0_11, hi_d4_1_00, hi_d4_1_01, hi_d4_1_10, hi_d4_1_11⟩
private def bt_359db3a9 : BsTwin := { f := 0x359db3a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0xcccccccc, 0x44444444, 0xcccccccc, 0x44444444), h001 := (0xffffffff, 0x55555555, 0xffffffff, 0x55555555), h010 := (0x88888888, 0x0, 0x0, 0xcccccccc), h011 := (0xaaaaaaaa, 0x0, 0x0, 0xffffffff), h100 := (0x88888888, 0x0, 0x0, 0xcccccccc), h101 := (0xaaaaaaaa, 0x0, 0x0, 0xffffffff), h110 := (0x88888888, 0xcccccccc, 0x88888888, 0xcccccccc), h111 := (0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa, 0xffffffff) }
private theorem tm_359db3a9 : twinMatches (mkTwinData 0x359db3a9) bt_359db3a9 := mkBsTwin_theorem_helper 0x359db3a9 bt_359db3a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d6_0_00, hi_d6_0_01, hi_d6_0_10, hi_d6_0_11, hi_d6_1_00, hi_d6_1_01, hi_d6_1_10, hi_d6_1_11⟩
private def bt_359e33a9 : BsTwin := { f := 0x359e33a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0xcccccccc, 0x44444444, 0xcccccccc, 0x44444444), h001 := (0xffffffff, 0x55555555, 0xffffffff, 0x55555555), h010 := (0x88888888, 0x0, 0x0, 0xcccccccc), h011 := (0xaaaaaaaa, 0x0, 0x0, 0xffffffff), h100 := (0x88888888, 0x0, 0x0, 0xcccccccc), h101 := (0xaaaaaaaa, 0x0, 0x0, 0xffffffff), h110 := (0x88888888, 0xcccccccc, 0x88888888, 0xcccccccc), h111 := (0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa, 0xffffffff) }
private theorem tm_359e33a9 : twinMatches (mkTwinData 0x359e33a9) bt_359e33a9 := mkBsTwin_theorem_helper 0x359e33a9 bt_359e33a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d6_0_00, hi_d6_0_01, hi_d6_0_10, hi_d6_0_11, hi_d6_1_00, hi_d6_1_01, hi_d6_1_10, hi_d6_1_11⟩
private def bt_35ddb3a9 : BsTwin := { f := 0x35ddb3a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }
private theorem tm_35ddb3a9 : twinMatches (mkTwinData 0x35ddb3a9) bt_35ddb3a9 := mkBsTwin_theorem_helper 0x35ddb3a9 bt_35ddb3a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d7_0_00, hi_d7_0_01, hi_d7_0_10, hi_d7_0_11, hi_d7_1_00, hi_d7_1_01, hi_d7_1_10, hi_d7_1_11⟩
private def bt_35de33a9 : BsTwin := { f := 0x35de33a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }
private theorem tm_35de33a9 : twinMatches (mkTwinData 0x35de33a9) bt_35de33a9 := mkBsTwin_theorem_helper 0x35de33a9 bt_35de33a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d7_0_00, hi_d7_0_01, hi_d7_0_10, hi_d7_0_11, hi_d7_1_00, hi_d7_1_01, hi_d7_1_10, hi_d7_1_11⟩
private def bt_35f5b3bd : BsTwin := { f := 0x35f5b3bd, m22_0 := (0x0, 0x0, 0x0, 0x0), m22_1 := (0x0, 0x0, 0x0, 0x0), m22_2 := (0x0, 0x0, 0x0, 0x0), m22_3 := (0x0, 0x2020202, 0x0, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }
private theorem tm_35f5b3bd : twinMatches (mkTwinData 0x35f5b3bd) bt_35f5b3bd := mkBsTwin_theorem_helper 0x35f5b3bd bt_35f5b3bd
  (by
    rw [c0Raw_3bd_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3bd
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3bd_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3bd
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3bd_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3bd
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3bd_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3bd
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x0, 0x2020202)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x0, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d7_0_00, hi_d7_0_01, hi_d7_0_10, hi_d7_0_11, hi_d7_1_00, hi_d7_1_01, hi_d7_1_10, hi_d7_1_11⟩
private def bt_361db1a9 : BsTwin := { f := 0x361db1a9, m22_0 := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c), m22_2 := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361db1a9 : twinMatches (mkTwinData 0x361db1a9) bt_361db1a9 := mkBsTwin_theorem_helper 0x361db1a9 bt_361db1a9
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361db399 : BsTwin := { f := 0x361db399, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361db399 : twinMatches (mkTwinData 0x361db399) bt_361db399 := mkBsTwin_theorem_helper 0x361db399 bt_361db399
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361db3a7 : BsTwin := { f := 0x361db3a7, m22_0 := (0x0, 0x71717171, 0x0, 0x71717171), m22_1 := (0x0, 0x0, 0x0, 0x71717171), m22_2 := (0x71717171, 0x0, 0x71717171, 0x0), m22_3 := (0x0, 0x0, 0x71717171, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361db3a7 : twinMatches (mkTwinData 0x361db3a7) bt_361db3a7 := mkBsTwin_theorem_helper 0x361db3a7 bt_361db3a7
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x71717171, 0x0, 0x71717171, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x71717171, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361db3a9 : BsTwin := { f := 0x361db3a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361db3a9 : twinMatches (mkTwinData 0x361db3a9) bt_361db3a9 := mkBsTwin_theorem_helper 0x361db3a9 bt_361db3a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361e3131 : BsTwin := { f := 0x361e3131, m22_0 := (0x0, 0x8080808080808080, 0x0, 0x8080808080808080), m22_1 := (0x0, 0x0, 0x0, 0x8080808080808080), m22_2 := (0x8080808080808080, 0x0, 0x8080808080808080, 0x0), m22_3 := (0x0, 0x0, 0x8080808080808080, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361e3131 : twinMatches (mkTwinData 0x361e3131) bt_361e3131 := mkBsTwin_theorem_helper 0x361e3131 bt_361e3131
  (by
    rw [c0Raw_131_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_131
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x0, 0x8080808080808080)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x0, 0x8080808080808080)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_131_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_131
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_131_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_131
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x0, 0x8080808080808080)) (h := by decide)]
    rw [bsRun_step (m' := (0x8080808080808080, 0x0, 0x8080808080808080, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_131_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_131
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x8080808080808080, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361e313b : BsTwin := { f := 0x361e313b, m22_0 := (0x0, 0x707070707070707, 0x0, 0x707070707070707), m22_1 := (0x0, 0x0, 0x0, 0x707070707070707), m22_2 := (0x707070707070707, 0x0, 0x707070707070707, 0x0), m22_3 := (0x0, 0x0, 0x707070707070707, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361e313b : twinMatches (mkTwinData 0x361e313b) bt_361e313b := mkBsTwin_theorem_helper 0x361e313b bt_361e313b
  (by
    rw [c0Raw_13b_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_13b
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x0, 0x707070707070707)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x0, 0x707070707070707)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_13b_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_13b
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_13b_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_13b
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x0, 0x707070707070707)) (h := by decide)]
    rw [bsRun_step (m' := (0x707070707070707, 0x0, 0x707070707070707, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_13b_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_13b
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x707070707070707, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361e3147 : BsTwin := { f := 0x361e3147, m22_0 := (0x0, 0x7171717171717171, 0x0, 0x7171717171717171), m22_1 := (0x0, 0x0, 0x0, 0x7171717171717171), m22_2 := (0x7171717171717171, 0x0, 0x7171717171717171, 0x0), m22_3 := (0x0, 0x0, 0x7171717171717171, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361e3147 : twinMatches (mkTwinData 0x361e3147) bt_361e3147 := mkBsTwin_theorem_helper 0x361e3147 bt_361e3147
  (by
    rw [c0Raw_147_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_147
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x0, 0x7171717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x0, 0x7171717171717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_147_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_147
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_147_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_147
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x0, 0x7171717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x7171717171717171, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_147_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_147
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361e31a9 : BsTwin := { f := 0x361e31a9, m22_0 := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c), m22_2 := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361e31a9 : twinMatches (mkTwinData 0x361e31a9) bt_361e31a9 := mkBsTwin_theorem_helper 0x361e31a9 bt_361e31a9
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361e3399 : BsTwin := { f := 0x361e3399, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361e3399 : twinMatches (mkTwinData 0x361e3399) bt_361e3399 := mkBsTwin_theorem_helper 0x361e3399 bt_361e3399
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361e33a7 : BsTwin := { f := 0x361e33a7, m22_0 := (0x0, 0x71717171, 0x0, 0x71717171), m22_1 := (0x0, 0x0, 0x0, 0x71717171), m22_2 := (0x71717171, 0x0, 0x71717171, 0x0), m22_3 := (0x0, 0x0, 0x71717171, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361e33a7 : twinMatches (mkTwinData 0x361e33a7) bt_361e33a7 := mkBsTwin_theorem_helper 0x361e33a7 bt_361e33a7
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x71717171, 0x0, 0x71717171, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x71717171, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩
private def bt_361e33a9 : BsTwin := { f := 0x361e33a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }
private theorem tm_361e33a9 : twinMatches (mkTwinData 0x361e33a9) bt_361e33a9 := mkBsTwin_theorem_helper 0x361e33a9 bt_361e33a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := by decide)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := by decide)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bts_tw3Distinct : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9]
private theorem cover_tw3Distinct_eq : coverStatsOfTwins (tw3Distinct.map mkTwinData) = (1536, 1536, 1536) := by
  have hzip : All2 twinMatches (tw3Distinct.map mkTwinData) bts_tw3Distinct := by
    unfold tw3Distinct bts_tw3Distinct; simp only [List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.nil)))
  rw [coverStats_eq_bs _ bts_tw3Distinct hzip (by unfold tw3Distinct; simp)]
  unfold bsCoverStats
  have hw0 : bsEvalW1 bts_tw3Distinct 0xc4 0 64 (0,0,0) = (384, 384, 384) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_tw3Distinct 0xc4 0 16 (0,0,0) = (192, 192, 192) from by decide]
    rw [show bsEvalW1 bts_tw3Distinct 0xc4 (0+16) 16 (192, 192, 192) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_tw3Distinct 0xc4 (0+16+16) 16 (384, 384, 384) = (384, 384, 384) from by decide]
    exact (show bsEvalW1 bts_tw3Distinct 0xc4 (0+16+16+16) 16 (384, 384, 384) = (384, 384, 384) from by decide)
  have hw1 : bsEvalW1 bts_tw3Distinct 0x144 0 64 (0,0,0) = (384, 384, 384) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_tw3Distinct 0x144 0 16 (0,0,0) = (192, 192, 192) from by decide]
    rw [show bsEvalW1 bts_tw3Distinct 0x144 (0+16) 16 (192, 192, 192) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_tw3Distinct 0x144 (0+16+16) 16 (384, 384, 384) = (384, 384, 384) from by decide]
    exact (show bsEvalW1 bts_tw3Distinct 0x144 (0+16+16+16) 16 (384, 384, 384) = (384, 384, 384) from by decide)
  have hw2 : bsEvalW1 bts_tw3Distinct 0x2c4 0 64 (0,0,0) = (384, 384, 384) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_tw3Distinct 0x2c4 0 16 (0,0,0) = (192, 192, 192) from by decide]
    rw [show bsEvalW1 bts_tw3Distinct 0x2c4 (0+16) 16 (192, 192, 192) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_tw3Distinct 0x2c4 (0+16+16) 16 (384, 384, 384) = (384, 384, 384) from by decide]
    exact (show bsEvalW1 bts_tw3Distinct 0x2c4 (0+16+16+16) 16 (384, 384, 384) = (384, 384, 384) from by decide)
  have hw3 : bsEvalW1 bts_tw3Distinct 0x344 0 64 (0,0,0) = (384, 384, 384) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_tw3Distinct 0x344 0 16 (0,0,0) = (192, 192, 192) from by decide]
    rw [show bsEvalW1 bts_tw3Distinct 0x344 (0+16) 16 (192, 192, 192) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_tw3Distinct 0x344 (0+16+16) 16 (384, 384, 384) = (384, 384, 384) from by decide]
    exact (show bsEvalW1 bts_tw3Distinct 0x344 (0+16+16+16) 16 (384, 384, 384) = (384, 384, 384) from by decide)
  dsimp only; rw [hw0, hw1, hw2, hw3]; rfl

theorem tw6_exact_support_4608 :
    let tds := tw3Distinct.map mkTwinData
    let st := coverStatsOfTwins tds
    st = (1536, 1536, 1536) ∧
    st.1 + st.2.1 + st.2.2 = 4608 ∧
    32768 - (st.1 + st.2.1 + st.2.2) = 28160 ∧
    75 * st.1 + 43 * st.2.1 + 34 * st.2.2 = 233472 ∧
    1523712 - 233472 = 1290240 ∧
    233472 * 124 = 1523712 * 19 ∧
    1290240 * 124 = 1523712 * 105 ∧
    (15322 * 124 < 19 * 100000 ∧ 19 * 100000 < 15323 * 124) ∧
    (84677 * 124 < 105 * 100000 ∧ 105 * 100000 < 84678 * 124) := by
  dsimp only; rw [cover_tw3Distinct_eq]; decide

#print axioms tw6_exact_support_4608

private theorem w2all_planes_ok (ba : Nat) (hba : ba = 0 ∨ ba = 1) (j : Nat) (hj : j < 128) (k : Nat) (hk : k < 10) :
    let a4s := if ba == 0 then w2all_0_a4 else w2all_1_a4
    let a3s := if ba == 0 then w2all_0_a3 else w2all_1_a3
    let c6s := if ba == 0 then w2all_0_c6 else w2all_1_c6
    let e8s := if ba == 0 then w2all_0_e8 else w2all_1_e8
    let e7s := if ba == 0 then w2all_0_e7 else w2all_1_e7
    let (a3, e7, c6) := chunk2Triple (w2Lit.getD j 0) ba
    bNat ((a4s.getD k 0).testBit j) = bitOf 0x358 k ∧ bNat ((a3s.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((c6s.getD k 0).testBit j) = bitOf c6 k ∧ bNat ((e8s.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((e7s.getD k 0).testBit j) = bitOf e7 k := by
  have h0 : (List.range' 0 128).all (fun j => (List.range' 0 10).all (fun k => let (a3, e7, c6) := chunk2Triple (w2Lit.getD j 0) 0; (bNat ((w2all_0_a4.getD k 0).testBit j) == bitOf 0x358 k) && (bNat ((w2all_0_a3.getD k 0).testBit j) == bitOf a3 k) && (bNat ((w2all_0_c6.getD k 0).testBit j) == bitOf c6 k) && (bNat ((w2all_0_e8.getD k 0).testBit j) == bitOf 0x34a k) && (bNat ((w2all_0_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 128 = ((List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16)) ++ ((List.range' 64 16 ++ List.range' 80 16) ++ (List.range' 96 16 ++ List.range' 112 16)) from by rw [show (128:Nat) = 64+64 from rfl, range'_split, show (64:Nat) = 32+32 from rfl, range'_split, range'_split, show (32:Nat) = 16+16 from rfl, range'_split, range'_split, range'_split, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩,⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩⟩
  have h1 : (List.range' 0 128).all (fun j => (List.range' 0 10).all (fun k => let (a3, e7, c6) := chunk2Triple (w2Lit.getD j 0) 1; (bNat ((w2all_1_a4.getD k 0).testBit j) == bitOf 0x358 k) && (bNat ((w2all_1_a3.getD k 0).testBit j) == bitOf a3 k) && (bNat ((w2all_1_c6.getD k 0).testBit j) == bitOf c6 k) && (bNat ((w2all_1_e8.getD k 0).testBit j) == bitOf 0x34a k) && (bNat ((w2all_1_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 128 = ((List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16)) ++ ((List.range' 64 16 ++ List.range' 80 16) ++ (List.range' 96 16 ++ List.range' 112 16)) from by rw [show (128:Nat) = 64+64 from rfl, range'_split, show (64:Nat) = 32+32 from rfl, range'_split, range'_split, show (32:Nat) = 16+16 from rfl, range'_split, range'_split, range'_split, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩,⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩⟩
  rcases hba with rfl | rfl
  · simpa [Bool.and_eq_true, and_assoc] using (List.all_eq_true.1 ((List.all_eq_true.1 h0) j (by simp [List.mem_range']; omega))) k (by simp [List.mem_range']; omega)
  · simpa [Bool.and_eq_true, and_assoc] using (List.all_eq_true.1 ((List.all_eq_true.1 h1) j (by simp [List.mem_range']; omega))) k (by simp [List.mem_range']; omega)

private def bsFull32Mask (F ba : Nat) (m : Mask4) : Nat :=
  let a4s := if ba == 0 then w2all_0_a4 else w2all_1_a4
  let a3s := if ba == 0 then w2all_0_a3 else w2all_1_a3
  let c6s := if ba == 0 then w2all_0_c6 else w2all_1_c6
  let e8s := if ba == 0 then w2all_0_e8 else w2all_1_e8
  let e7s := if ba == 0 then w2all_0_e7 else w2all_1_e7
  let init := (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0)
  let m30 := bsRun M128 0 (a4s.take 8) (a3s.take 8) (c6s.take 8) (e8s.take 8) (e7s.take 8) (F / 2^22) init
  let a4_30 := a4s.getD 8 0; let a3_30 := a3s.getD 8 0; let c6_30 := c6s.getD 8 0; let e8_30 := e8s.getD 8 0; let e7_30 := e7s.getD 8 0
  let a4_31 := a4s.getD 9 0; let a3_31 := a3s.getD 9 0; let c6_31 := c6s.getD 9 0; let e8_31 := e8s.getD 9 0; let e7_31 := e7s.getD 9 0
  let chk (b30 b31 : Nat) : Nat :=
    let f30 := if b30 == 1 then M128 else 0; let f31 := if b31 == 1 then M128 else 0
    let s31 := bsStep M128 a4_30 a3_30 c6_30 e8_30 e7_30 f30 m30
    let okOne (ms : Nat) (cy bw a2 : Nat) : Nat :=
      let e6 := if (cy + a2) % 2 == 0 then c6_31 else (M128 ^^^ c6_31)
      let eq67 := M128 ^^^ (e6 ^^^ e7_31)
      let mj := if a2 == 0 then a4_31 &&& a3_31 else a4_31 ||| a3_31
      let chi := (e8_31 &&& e7_31) ||| ((M128 ^^^ e8_31) &&& e6)
      let diff := (mj ^^^ chi) ^^^ (if bw == 1 then M128 else 0)
      ms &&& (eq67 &&& (M128 ^^^ (diff ^^^ f31)))
    okOne s31.1 0 0 0 ||| okOne s31.1 0 0 1 ||| okOne s31.2.1 0 1 0 ||| okOne s31.2.1 0 1 1 |||
    okOne s31.2.2.1 1 0 0 ||| okOne s31.2.2.1 1 0 1 ||| okOne s31.2.2.2 1 1 0 ||| okOne s31.2.2.2 1 1 1
  chk 0 1 ||| chk 1 0

private theorem bsFull32Mask_bit (F ba : Nat) (m : Mask4) (j : Nat) (hba : ba = 0 ∨ ba = 1) (hj : j < 128) :
    (bsFull32Mask F ba m).testBit j = nfaChunk2Full32Ok F (w2Lit.getD j 0) ba m := by
  unfold bsFull32Mask nfaChunk2Full32Ok
  have hpl := w2all_planes_ok ba hba j hj
  have hinit : m4OfNat4 (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0) j = m := by
    rcases m with ⟨b0, b1, b2, b3⟩; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [m4OfNat4, M128_bit j hj]
  have hm30 : m4OfNat4 (bsRun M128 0 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).take 8) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).take 8) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).take 8) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).take 8) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).take 8) (F / 2^22) (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0)) j =
      nfaRunBits 8 0 0x358 (chunk2Triple (w2Lit.getD j 0) ba).1 (chunk2Triple (w2Lit.getD j 0) ba).2.2 0x34a (chunk2Triple (w2Lit.getD j 0) ba).2.1 (F / 2^22) m := by
    have h := bsRun_testBit M128 8 0 0x358 (chunk2Triple (w2Lit.getD j 0) ba).1 (chunk2Triple (w2Lit.getD j 0) ba).2.2 0x34a (chunk2Triple (w2Lit.getD j 0) ba).2.1 (F / 2^22)
      ((if ba == 0 then w2all_0_a4 else w2all_1_a4).take 8)
      ((if ba == 0 then w2all_0_a3 else w2all_1_a3).take 8)
      ((if ba == 0 then w2all_0_c6 else w2all_1_c6).take 8)
      ((if ba == 0 then w2all_0_e8 else w2all_1_e8).take 8)
      ((if ba == 0 then w2all_0_e7 else w2all_1_e7).take 8)
      (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0) j (M128_bit j hj)
      (by rcases hba with rfl | rfl
          · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
          · exact ⟨by decide, by decide, by decide, by decide, by decide⟩)
      (fun k hk => by
        have htake : ∀ (l : List Nat), (l.take 8).getD k 0 = l.getD k 0 := fun l => by
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
        have hp := hpl k (by omega); simp only [Nat.zero_add, htake]; exact hp)
    rw [hinit] at h; exact h
  have hok_bool : ∀ (a4 a3 c6 e8 e7 f31 : Bool) (cy bw a2 : Bool),
      let cyN := bNat cy; let bwN := bNat bw; let a2N := bNat a2
      let e6 := if (cyN + a2N) % 2 == 0 then c6 else !c6
      let eq67 := !(e6 ^^ e7)
      let mj := if a2N == 0 then a4 && a3 else a4 || a3
      let chi := (e8 && e7) || ((!e8) && e6)
      let diff := (mj ^^ chi) ^^ bw
      (eq67 && !(diff ^^ f31)) = (decide (nfaStepBit (bNat a4) (bNat a3) (bNat c6) (bNat e8) (bNat e7) (bNat f31) (cyN * 2 + bwN) a2N < 4) && (((a2N + bNat c6 + cyN) % 2) == bNat e7)) := by
    decide
  have hchk_eq : ∀ b30 b31, (b30 = 0 ∨ b30 = 1) → (b31 = 0 ∨ b31 = 1) →
      let a4s := if ba == 0 then w2all_0_a4 else w2all_1_a4; let a3s := if ba == 0 then w2all_0_a3 else w2all_1_a3
      let c6s := if ba == 0 then w2all_0_c6 else w2all_1_c6; let e8s := if ba == 0 then w2all_0_e8 else w2all_1_e8; let e7s := if ba == 0 then w2all_0_e7 else w2all_1_e7
      let m30 := bsRun M128 0 (a4s.take 8) (a3s.take 8) (c6s.take 8) (e8s.take 8) (e7s.take 8) (F / 2^22) (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0)
      let s31 := bsStep M128 (a4s.getD 8 0) (a3s.getD 8 0) (c6s.getD 8 0) (e8s.getD 8 0) (e7s.getD 8 0) (if b30 == 1 then M128 else 0) m30
      let okOne (ms : Nat) (cy bw a2 : Nat) := let e6 := if (cy + a2) % 2 == 0 then c6s.getD 9 0 else (M128 ^^^ c6s.getD 9 0); let eq67 := M128 ^^^ (e6 ^^^ e7s.getD 9 0); let mj := if a2 == 0 then a4s.getD 9 0 &&& a3s.getD 9 0 else a4s.getD 9 0 ||| a3s.getD 9 0; let chi := (e8s.getD 9 0 &&& e7s.getD 9 0) ||| ((M128 ^^^ e8s.getD 9 0) &&& e6); let diff := (mj ^^^ chi) ^^^ (if bw == 1 then M128 else 0); ms &&& (eq67 &&& (M128 ^^^ (diff ^^^ (if b31 == 1 then M128 else 0))))
      (okOne s31.1 0 0 0 ||| okOne s31.1 0 0 1 ||| okOne s31.2.1 0 1 0 ||| okOne s31.2.1 0 1 1 ||| okOne s31.2.2.1 1 0 0 ||| okOne s31.2.2.1 1 0 1 ||| okOne s31.2.2.2 1 1 0 ||| okOne s31.2.2.2 1 1 1).testBit j =
      let (a3, e7, c6) := chunk2Triple (w2Lit.getD j 0) ba; let m30' := nfaRunBits 8 0 0x358 a3 c6 0x34a e7 (F / 2^22) m
      let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) b30 m30'
      [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) b31 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9) := by
    intro b30 b31 hb30 hb31; dsimp only
    have hp8 := hpl 8 (by omega); have hp9 := hpl 9 (by omega)
    have hs31 : m4OfNat4 (bsStep M128 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 8 0) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 8 0) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 8 0) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 8 0) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 8 0) (if b30 == 1 then M128 else 0) (bsRun M128 0 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).take 8) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).take 8) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).take 8) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).take 8) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).take 8) (F / 2^22) (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0))) j = nfaStepMask4 (bitOf 0x358 8) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).1 8) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 8) (bitOf 0x34a 8) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 8) b30 (nfaRunBits 8 0 0x358 (chunk2Triple (w2Lit.getD j 0) ba).1 (chunk2Triple (w2Lit.getD j 0) ba).2.2 0x34a (chunk2Triple (w2Lit.getD j 0) ba).2.1 (F / 2^22) m) := by
      rw [bsStep_testBit _ _ _ _ _ _ _ _ _ (M128_bit j hj), hp8.1, hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2, hm30]
      rcases hb30 with rfl | rfl <;>
        (simp only [bNat, M128_bit j hj, Nat.zero_testBit,
          show ((0:Nat) == 1) = false from rfl, show ((1:Nat) == 1) = true from rfl,
          Bool.false_eq_true, ↓reduceIte]; rfl)
    have hbit_one : ∀ (ms : Nat) (cy bw a2 : Bool),
        let a4_9 := (if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 9 0
        let a3_9 := (if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 9 0
        let c6_9 := (if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 9 0
        let e8_9 := (if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 9 0
        let e7_9 := (if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 9 0
        let e6 := if (bNat cy + bNat a2) % 2 == 0 then c6_9 else (M128 ^^^ c6_9)
        let eq67 := M128 ^^^ (e6 ^^^ e7_9)
        let mj := if bNat a2 == 0 then a4_9 &&& a3_9 else a4_9 ||| a3_9
        let chi := (e8_9 &&& e7_9) ||| ((M128 ^^^ e8_9) &&& e6)
        let diff := (mj ^^^ chi) ^^^ (if bNat bw == 1 then M128 else 0)
        (ms &&& (eq67 &&& (M128 ^^^ (diff ^^^ (if b31 == 1 then M128 else 0))))).testBit j =
        (ms.testBit j && (decide (nfaStepBit (bitOf 0x358 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).1 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 9) (bitOf 0x34a 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 9) b31 (bNat cy * 2 + bNat bw) (bNat a2) < 4) && (((bNat a2 + bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 9 + bNat cy) % 2) == bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 9))) := by
      intro ms cy bw a2; dsimp only
      have hq := hok_bool (((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 9 0).testBit j) (((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 9 0).testBit j) (((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 9 0).testBit j) (((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 9 0).testBit j) (((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 9 0).testBit j) (b31 == 1) cy bw a2
      have hfb' : bNat (b31 == 1) = b31 := by rcases hb31 with rfl | rfl <;> rfl
      rw [hfb'] at hq
      rw [hp9.1, hp9.2.1, hp9.2.2.1, hp9.2.2.2.1, hp9.2.2.2.2] at hq
      have hq' : (let cyN := bNat cy; let bwN := bNat bw; let a2N := bNat a2;
        let e6 := if (cyN + a2N) % 2 == 0 then ((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 9 0).testBit j else !(((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 9 0).testBit j);
        let eq67 := !(e6 ^^ ((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 9 0).testBit j);
        let mj := if a2N == 0 then (((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 9 0).testBit j && ((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 9 0).testBit j) else (((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 9 0).testBit j || ((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 9 0).testBit j);
        let chi := (((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 9 0).testBit j && ((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 9 0).testBit j) || ((!(((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 9 0).testBit j)) && e6);
        let diff := (mj ^^ chi) ^^ bw;
        (eq67 && !(diff ^^ (b31 == 1)))) =
        (decide (nfaStepBit (bitOf 0x358 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).1 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 9) (bitOf 0x34a 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 9) b31 (bNat cy * 2 + bNat bw) (bNat a2) < 4) && (((bNat a2 + bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 9 + bNat cy) % 2) == bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 9)) := hq
      rw [← hq']
      cases cy <;> cases bw <;> cases a2 <;> rcases hb31 with rfl | rfl <;>
        simp only [bNat, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, M128_bit j hj,
                   Bool.true_xor, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                   Nat.add_zero, Nat.zero_add, show (0 == 1) = false from rfl, show (1 == 0) = false from rfl]
    let s31 := bsStep M128 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 8 0) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 8 0) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 8 0) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 8 0) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 8 0) (if b30 == 1 then M128 else 0) (bsRun M128 0 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).take 8) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).take 8) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).take 8) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).take 8) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).take 8) (F / 2^22) (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0))
    have h000 := hbit_one s31.1 false false false; have h001 := hbit_one s31.1 false false true
    have h010 := hbit_one s31.2.1 false true false; have h011 := hbit_one s31.2.1 false true true
    have h100 := hbit_one s31.2.2.1 true false false; have h101 := hbit_one s31.2.2.1 true false true
    have h110 := hbit_one s31.2.2.2 true true false; have h111 := hbit_one s31.2.2.2 true true true
    simp only [bNat, ↓reduceIte, Bool.false_eq_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero,
      show (0 + 0) % 2 = 0 from rfl, show (0 + 1) % 2 = 1 from rfl,
      show ((0:Nat) == 0) = true from rfl, show ((0:Nat) == 1) = false from rfl,
      show ((1:Nat) == 0) = false from rfl, show ((1:Nat) == 1) = true from rfl] at h000 h001 h010 h011 h100 h101 h110 h111
    simp only [Nat.testBit_or, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero,
      show (0 + 0) % 2 = 0 from rfl, show (0 + 1) % 2 = 1 from rfl,
      show ((0:Nat) == 0) = true from rfl, show ((0:Nat) == 1) = false from rfl,
      show ((1:Nat) == 0) = false from rfl, show ((1:Nat) == 1) = true from rfl]
    dsimp only [s31] at h000 h001 h010 h011 h100 h101 h110 h111
    rw [h000, h001, h010, h011, h100, h101, h110, h111]
    simp only [List.any_cons, List.any_nil, Bool.or_false, m4Get]
    have hs0 := congrArg (·.1) hs31; have hs1 := congrArg (·.2.1) hs31; have hs2 := congrArg (·.2.2.1) hs31; have hs3 := congrArg (·.2.2.2) hs31
    dsimp only [m4OfNat4] at hs0 hs1 hs2 hs3
    rw [hs0, hs1, hs2, hs3]
    simp only [Bool.and_or_distrib_left, Bool.or_assoc,
      show (0 : Nat) / 2 = 0 from rfl, show (2 : Nat) / 2 = 1 from rfl,
      Nat.add_zero, Nat.zero_add]
  rw [Nat.testBit_or, hchk_eq 0 1 (Or.inl rfl) (Or.inr rfl), hchk_eq 1 0 (Or.inr rfl) (Or.inl rfl)]
  have hne_rw : ∀ (a3 e7 c6 : Nat) (m30 : Mask4),
      ((let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) 0 m30
        [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) 1 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9)) ||
       (let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) 1 m30
        [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) 0 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9))) =
      if !m4NonEmpty m30 then false else
      ((let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) 0 m30
        [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) 1 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9)) ||
       (let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) 1 m30
        [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) 0 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9))) := by
    intro a3 e7 c6 m30
    cases hne : m4NonEmpty m30
    · have hem := m4Empty_of_not_nonEmpty _ hne
      rw [hem]; simp [m4Get, m4Empty, nfaStepMask4]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hct : chunk2Triple (w2Lit.getD j 0) ba with ⟨a3, e7, c6⟩
  dsimp only
  exact hne_rw a3 e7 c6 _

private def f32KeyMask (ba : Nat) (m22a m22b m22c : Mask4) : Nat :=
  (if m4NonEmpty m22a then bsFull32Mask 0x359db3a9 ba m22a else 0) |||
  (if m4NonEmpty m22b then bsFull32Mask 0x35ddb3a9 ba m22b else 0) |||
  (if m4NonEmpty m22c then bsFull32Mask 0x361db3a9 ba m22c else 0)

private theorem fold_cnt_eq (mask : Nat) (bad : Nat) (hbad : ∀ j, j < 128 → (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) = bad.testBit j)
    (hdisj : mask &&& bad = 0) :
    (List.range' 0 128).foldl (fun c j => if mask.testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0 = 0 := by
  have hg : ∀ (l : List Nat), (∀ j ∈ l, j < 128) → l.foldl (fun c j => if mask.testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0 = 0 := fun l => by
    induction l with | nil => intro _; rfl | cons j js ih =>
      intro hl; simp only [List.foldl_cons, hbad j (hl j (by simp))]
      have hz : (mask.testBit j && bad.testBit j) = false := by rw [← Nat.testBit_and, hdisj, Nat.zero_testBit]
      rw [hz]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (fun x hx => hl x (by simp [hx]))
  exact hg (List.range' 0 128) (fun x hx => by simp [List.mem_range'] at hx; omega)

private theorem bad27_mask_ok : ∀ j, j < 128 → (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) = (0xf000f000f000f000f000f000f000f00 : Nat).testBit j := by
  intro j hj
  have hchk : (List.range' 0 128).all (fun j => (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) == (0xf000f000f000f000f000f000f000f00 : Nat).testBit j) = true := by
    rw [show List.range' 0 128 = ((List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16)) ++ ((List.range' 64 16 ++ List.range' 80 16) ++ (List.range' 96 16 ++ List.range' 112 16)) from by rw [show (128:Nat) = 64+64 from rfl, range'_split, show (64:Nat) = 32+32 from rfl, range'_split, range'_split, show (32:Nat) = 16+16 from rfl, range'_split, range'_split, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩,⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩⟩
  simpa using (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)

private theorem f32_k0_mask : f32KeyMask 0 (false, true, false, true) (false, true, false, true) (false, true, false, true) = 0xf0fff0fff0fff0fff0fff0fff0fff0ff := by decide
private theorem f32_k0_cnt : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j then c + 1 else c) 0 = 96 := by
  have hadd : ∀ (l : List Nat) (a : Nat), l.foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j then c + 1 else c) a = a + l.foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j then c + 1 else c) 0 := fun l => by
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons]
      by_cases hx : (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit x = true
      · simp only [hx, ↓reduceIte]; rw [ih (a + 1), ih 1]; omega
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]; exact ih a
  rw [show List.range' 0 128 = (List.range' 0 32 ++ List.range' 32 32) ++ (List.range' 64 32 ++ List.range' 96 32) from by rw [show (128:Nat) = 64+64 from rfl, range'_split, show (64:Nat) = 32+32 from rfl, range'_split, range'_split]]
  simp only [List.foldl_append]; rw [hadd, hadd, hadd]; decide
private theorem f32_k0_bad : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0 = 0 := fold_cnt_eq 0xf0fff0fff0fff0fff0fff0fff0fff0ff 0xf000f000f000f000f000f000f000f00 bad27_mask_ok (by decide)
private theorem f32_k1_mask : f32KeyMask 0 (false, false, false, true) (false, false, false, true) (false, false, false, true) = 0xf0fff0fff0fff0fff0fff0fff0fff0ff := by decide
private theorem f32_k1_cnt : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j then c + 1 else c) 0 = 96 := f32_k0_cnt
private theorem f32_k1_bad : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0 = 0 := f32_k0_bad
private theorem f32_k2_mask : f32KeyMask 1 (true, false, true, false) (true, false, true, false) (true, false, true, false) = 0xf0fff0fff0fff0fff0fff0fff0fff0ff := by decide
private theorem f32_k2_cnt : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j then c + 1 else c) 0 = 96 := f32_k0_cnt
private theorem f32_k2_bad : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0 = 0 := f32_k0_bad
private theorem f32_k3_mask : f32KeyMask 1 (false, false, true, false) (false, false, true, false) (false, false, true, false) = 0xf0fff0fff0fff0fff0fff0fff0fff0ff := by decide
private theorem f32_k3_cnt : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j then c + 1 else c) 0 = 96 := f32_k0_cnt
private theorem f32_k3_bad : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0 = 0 := fold_cnt_eq 0xf0fff0fff0fff0fff0fff0fff0fff0ff 0xf000f000f000f000f000f000f000f00 bad27_mask_ok (by decide)

theorem tw6_full32_e6e7_and_b27_skew_4608 :
    let ok0 := w0List.filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0))
    let check (w0 w1 w2 : Nat) : Bool :=
      tw3Distinct.any fun F =>
        let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0
        let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0
        if !m4NonEmpty m12 then false
        else
          let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0
          let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) m12
          if !m4NonEmpty m22 then false
          else nfaChunk2Full32Ok F w2 ba22 m22
    let allRes := ok0.foldl (fun acc w0 =>
      w1List.foldl (fun acc1 w1 =>
        w2List.foldl (fun (cnt, bad27) w2 =>
          if check w0 w1 w2 then
            (cnt + 1, if bitOf w2 3 == 0 && bitOf w2 5 == 1 then bad27 + 1 else bad27)
          else (cnt, bad27)) acc1) acc) (0, 0)
    allRes = (4608, 0) := by
  have hok0 : w0List.filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0)) = [2, 3, 5, 18, 19, 21, 258, 259, 261, 274, 275, 277] := by
    rw [w0List_eq, show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
    rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0)) = [0x2, 0x3, 0x5, 0x12, 0x13, 0x15] from rfl]; rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0)) = [0x102, 0x103, 0x105, 0x112, 0x113, 0x115] from rfl]; rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0)) = [] from rfl]; rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0)) = [] from rfl]
    rfl
  have hmask_eq : ∀ w0 w1 acc,
      w2List.foldl (fun (cnt, bad27) w2 => if (tw3Distinct.any fun F => let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0; let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0; if !m4NonEmpty m12 then false else let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0; let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) m12; if !m4NonEmpty m22 then false else nfaChunk2Full32Ok F w2 ba22 m22) then (cnt + 1, if bitOf w2 3 == 0 && bitOf w2 5 == 1 then bad27 + 1 else bad27) else (cnt, bad27)) acc =
      let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0; let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 m4Init0; let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0
      let mask := f32KeyMask ba22 (nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (0x359db3a9 / 2^12) m12) (nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (0x35ddb3a9 / 2^12) m12) (nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (0x361db3a9 / 2^12) m12)
      (acc.1 + (List.range' 0 128).foldl (fun c j => if mask.testBit j then c + 1 else c) 0,
       acc.2 + (List.range' 0 128).foldl (fun c j => if mask.testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0) := by
    intro w0 w1 acc
    have hmap : w2List = (List.range' 0 128).map (fun j => w2Lit.getD j 0) := by
      rw [w2List_eq]; decide
    rw [hmap, List.foldl_map]
    have hba : (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.2 = 0 ∨ (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.2 = 1 := by unfold chunk1Triple; dsimp only; split <;> omega
    have h12 : ∀ F, F % 4096 = 0x3a9 → nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 F m4Init0 = nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0 := fun F hF => by
      rw [nfaRunBits_mod_fib 12, nfaRunBits_mod_fib 12 _ _ _ _ _ 0x3a9]; simp [show 2^12 = 4096 from rfl, hF]
    have hchk : ∀ j, j < 128 →
        (tw3Distinct.any fun F => let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0; let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0; if !m4NonEmpty m12 then false else let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0; let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) m12; if !m4NonEmpty m22 then false else nfaChunk2Full32Ok F (w2Lit.getD j 0) ba22 m22) =
        (f32KeyMask (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.2 (nfaRunBits 10 0 0x142 (chunk1Triple w1 (chunk0Triple w0).2.2.2).1 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.1 0x308 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.1 (0x359db3a9 / 2^12) (nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0)) (nfaRunBits 10 0 0x142 (chunk1Triple w1 (chunk0Triple w0).2.2.2).1 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.1 0x308 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.1 (0x35ddb3a9 / 2^12) (nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0)) (nfaRunBits 10 0 0x142 (chunk1Triple w1 (chunk0Triple w0).2.2.2).1 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.1 0x308 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.1 (0x361db3a9 / 2^12) (nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0))).testBit j := fun j hj => by
      unfold tw3Distinct f32KeyMask; dsimp only
      simp only [List.any_cons, List.any_nil, Bool.or_false, Nat.testBit_or, h12 0x359db3a9 rfl, h12 0x35ddb3a9 rfl, h12 0x361db3a9 rfl]
      have hb_f : ∀ F m22, (if m4NonEmpty m22 then bsFull32Mask F (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.2 m22 else 0).testBit j = (if !m4NonEmpty m22 then false else nfaChunk2Full32Ok F (w2Lit.getD j 0) (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.2 m22) := fun F m22 => by
        cases m4NonEmpty m22 <;> simp [bsFull32Mask_bit F _ m22 j hba hj]
      simp only [hb_f]
      cases hne : m4NonEmpty (nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0)
      · have hem := m4Empty_of_not_nonEmpty _ hne
        rw [hem, nfaRunBits_empty, nfaRunBits_empty, nfaRunBits_empty]
        simp only [m4NonEmpty, m4Empty, Bool.not_false, ↓reduceIte, Bool.or_self]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_assoc]
    have hcnt_add : ∀ (p : Nat → Bool) (l : List Nat) (a : Nat),
        l.foldl (fun c j => if p j then c + 1 else c) a = a + l.foldl (fun c j => if p j then c + 1 else c) 0 := fun p l => by
      induction l with | nil => intro a; simp | cons j js ih =>
        intro a; simp only [List.foldl_cons]
        cases hp : p j
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih a
        · simp only [↓reduceIte]; rw [ih (a + 1), ih 1]; omega
    have hsplit : ∀ (mask : Nat) (l : List Nat) (a : Nat × Nat),
        l.foldl (fun (cnt, bad) j => if mask.testBit j then (cnt + 1, if bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1 then bad + 1 else bad) else (cnt, bad)) a =
        (a.1 + l.foldl (fun c j => if mask.testBit j then c + 1 else c) 0,
         a.2 + l.foldl (fun c j => if mask.testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0) := fun mask l => by
      induction l with | nil => intro a; simp | cons j js ih =>
        intro a; simp only [List.foldl_cons]
        cases hm : mask.testBit j <;> cases hb : (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) <;>
          simp only [Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte]
        · exact ih a
        · exact ih a
        · rw [ih (a.1 + 1, a.2), hcnt_add (fun j => mask.testBit j) js 1]; exact Prod.ext (by omega) rfl
        · rw [ih (a.1 + 1, a.2 + 1), hcnt_add (fun j => mask.testBit j) js 1, hcnt_add (fun j => mask.testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1)) js 1]; exact Prod.ext (by omega) (by omega)
    let keyM := f32KeyMask (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.2
      (nfaRunBits 10 0 0x142 (chunk1Triple w1 (chunk0Triple w0).2.2.2).1 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.1 0x308 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.1 (0x359db3a9 / 2^12) (nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0))
      (nfaRunBits 10 0 0x142 (chunk1Triple w1 (chunk0Triple w0).2.2.2).1 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.1 0x308 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.1 (0x35ddb3a9 / 2^12) (nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0))
      (nfaRunBits 10 0 0x142 (chunk1Triple w1 (chunk0Triple w0).2.2.2).1 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.2.1 0x308 (chunk1Triple w1 (chunk0Triple w0).2.2.2).2.1 (0x361db3a9 / 2^12) (nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0))
    have hg : ∀ (l : List Nat) (a : Nat × Nat), (∀ j ∈ l, j < 128) →
        l.foldl (fun (cnt, bad27) j => if (tw3Distinct.any fun F => let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0; let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0; if !m4NonEmpty m12 then false else let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0; let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) m12; if !m4NonEmpty m22 then false else nfaChunk2Full32Ok F (w2Lit.getD j 0) ba22 m22) then (cnt + 1, if bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1 then bad27 + 1 else bad27) else (cnt, bad27)) a =
        l.foldl (fun (cnt, bad) j => if keyM.testBit j then (cnt + 1, if bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1 then bad + 1 else bad) else (cnt, bad)) a := fun l => by
      induction l with | nil => intro a _; rfl | cons j js ih =>
        intro a hl; simp only [List.foldl_cons]
        rw [show (tw3Distinct.any _) = keyM.testBit j from hchk j (hl j (by simp))]
        exact ih _ (fun x hx => hl x (by simp [hx]))
    rw [hg (List.range' 0 128) acc (fun x hx => by simp [List.mem_range'] at hx; omega)]
    exact hsplit _ _ acc
  have hw0_step : ∀ (w0 : Nat) (acc : Nat × Nat),
      w0 ∈ [2, 3, 5, 18, 19, 21, 258, 259, 261, 274, 275, 277] →
      w1List.foldl (fun acc1 w1 =>
        w2List.foldl (fun (cnt, bad27) w2 =>
          if (tw3Distinct.any fun F =>
            let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0
            let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0
            if !m4NonEmpty m12 then false
            else
              let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0
              let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) m12
              if !m4NonEmpty m22 then false
              else nfaChunk2Full32Ok F w2 ba22 m22) then
            (cnt + 1, if bitOf w2 3 == 0 && bitOf w2 5 == 1 then bad27 + 1 else bad27)
          else (cnt, bad27)) acc1) acc = (acc.1 + 384, acc.2) := by
    intro w0 acc hw0
    have hw0_j : ∃ j, j < 64 ∧ w0Lit.getD j 0 = w0 ∧ (0x2c2c2c2c : Nat).testBit j = true := by
      have hm : [2, 3, 5, 18, 19, 21, 258, 259, 261, 274, 275, 277].all (fun x => (List.range' 0 64).any (fun j => w0Lit.getD j 0 == x && (0x2c2c2c2c : Nat).testBit j)) = true := by decide
      have hx := (List.all_eq_true.1 hm) w0 hw0
      rcases List.any_eq_true.1 hx with ⟨j, hj, hjb⟩
      have hp' := Bool.and_eq_true _ _ |>.mp hjb; exact ⟨j, by simp [List.mem_range'] at hj; omega, by simpa using hp'.1, hp'.2⟩
    rcases hw0_j with ⟨j, hj, hwj, htb⟩
    have hm12 : nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0 = (false, true, true, false) := by
      have h := bsMkC0_bit 0x3a9 j hj
      unfold nfaChunk0 at h; dsimp only at h
      rw [show (0x3a9 % 4096 : Nat) = 0x3a9 from rfl, c0Raw_3a9_eq, hwj] at h
      rw [← h]; unfold c0Raw_3a9 m4OfNat4
      have ht0 : (0x0 : Nat).testBit j = false := Nat.zero_testBit j
      have ht1 : (0x2c2c2c2c : Nat).testBit j = true := htb
      simp [ht0, ht1]
    have hbr1 : (chunk0Triple w0).2.2.2 = 1 := by
      have h := w0_br_ok j hj; rw [hwj] at h
      have h32 : (0xffffffff : Nat).testBit j = true := by
        have hlt : j < 32 := by
          have hpow : (0x2c2c2c2c : Nat) < 2^32 := by decide
          by_cases hge : j < 32
          · exact hge
          · have hbig : (0x2c2c2c2c : Nat) < 2^j := Nat.lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by omega) (by omega))
            have hfalse := Nat.testBit_lt_two_pow hbig
            rw [hfalse] at htb; cases htb
        have hm := Nat.testBit_two_pow_sub_one 32 j
        simpa [hlt] using hm
      rw [h32] at h; simpa using h.symm
    have hk_all :
        nfaRunBits 10 0 0x142 (chunk1Triple 0xc4 1).1 (chunk1Triple 0xc4 1).2.2.1 0x308 (chunk1Triple 0xc4 1).2.1 (0x359db3a9 / 2^12) (false, true, true, false) = (false, true, false, true) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0xc4 1).1 (chunk1Triple 0xc4 1).2.2.1 0x308 (chunk1Triple 0xc4 1).2.1 (0x35ddb3a9 / 2^12) (false, true, true, false) = (false, true, false, true) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0xc4 1).1 (chunk1Triple 0xc4 1).2.2.1 0x308 (chunk1Triple 0xc4 1).2.1 (0x361db3a9 / 2^12) (false, true, true, false) = (false, true, false, true) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0x144 1).1 (chunk1Triple 0x144 1).2.2.1 0x308 (chunk1Triple 0x144 1).2.1 (0x359db3a9 / 2^12) (false, true, true, false) = (false, false, false, true) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0x144 1).1 (chunk1Triple 0x144 1).2.2.1 0x308 (chunk1Triple 0x144 1).2.1 (0x35ddb3a9 / 2^12) (false, true, true, false) = (false, false, false, true) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0x144 1).1 (chunk1Triple 0x144 1).2.2.1 0x308 (chunk1Triple 0x144 1).2.1 (0x361db3a9 / 2^12) (false, true, true, false) = (false, false, false, true) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0x2c4 1).1 (chunk1Triple 0x2c4 1).2.2.1 0x308 (chunk1Triple 0x2c4 1).2.1 (0x359db3a9 / 2^12) (false, true, true, false) = (true, false, true, false) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0x2c4 1).1 (chunk1Triple 0x2c4 1).2.2.1 0x308 (chunk1Triple 0x2c4 1).2.1 (0x35ddb3a9 / 2^12) (false, true, true, false) = (true, false, true, false) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0x2c4 1).1 (chunk1Triple 0x2c4 1).2.2.1 0x308 (chunk1Triple 0x2c4 1).2.1 (0x361db3a9 / 2^12) (false, true, true, false) = (true, false, true, false) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0x344 1).1 (chunk1Triple 0x344 1).2.2.1 0x308 (chunk1Triple 0x344 1).2.1 (0x359db3a9 / 2^12) (false, true, true, false) = (false, false, true, false) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0x344 1).1 (chunk1Triple 0x344 1).2.2.1 0x308 (chunk1Triple 0x344 1).2.1 (0x35ddb3a9 / 2^12) (false, true, true, false) = (false, false, true, false) ∧
        nfaRunBits 10 0 0x142 (chunk1Triple 0x344 1).1 (chunk1Triple 0x344 1).2.2.1 0x308 (chunk1Triple 0x344 1).2.1 (0x361db3a9 / 2^12) (false, true, true, false) = (false, false, true, false) := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [w1List_eq]; simp only [List.foldl_cons, List.foldl_nil, hmask_eq]
    rw [hm12, hbr1]
    simp only [
      show (chunk1Triple 0xc4 1).2.2.2 = 0 from rfl, show (chunk1Triple 0x144 1).2.2.2 = 0 from rfl,
      show (chunk1Triple 0x2c4 1).2.2.2 = 1 from rfl, show (chunk1Triple 0x344 1).2.2.2 = 1 from rfl,
      hk_all.1, hk_all.2.1, hk_all.2.2.1, hk_all.2.2.2.1, hk_all.2.2.2.2.1, hk_all.2.2.2.2.2.1,
      hk_all.2.2.2.2.2.2.1, hk_all.2.2.2.2.2.2.2.1, hk_all.2.2.2.2.2.2.2.2.1,
      hk_all.2.2.2.2.2.2.2.2.2.1, hk_all.2.2.2.2.2.2.2.2.2.2.1, hk_all.2.2.2.2.2.2.2.2.2.2.2,
      f32_k0_mask, f32_k1_mask, f32_k2_mask, f32_k3_mask, f32_k0_cnt, f32_k0_bad]
    exact Prod.ext (by omega) (by omega)
  dsimp only; rw [hok0]; simp only [List.foldl_cons, List.foldl_nil]
  repeat rw [hw0_step _ _ (by simp)]

#print axioms tw6_full32_e6e7_and_b27_skew_4608

private def bts_set7Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147]
private theorem cover_set7Twins_eq : coverStatsOfTwins (set7Twins.map mkTwinData) = (3904, 3648, 6464) := by
  have hzip : All2 twinMatches (set7Twins.map mkTwinData) bts_set7Twins := by
    unfold set7Twins tw3Distinct twinExtra22 bts_set7Twins; simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.nil))))
  rw [coverStats_eq_bs _ bts_set7Twins hzip (by unfold set7Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  have hw0 : bsEvalW1 bts_set7Twins 0xc4 0 64 (0,0,0) = (1024, 1024, 1792) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set7Twins 0xc4 0 16 (0,0,0) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_set7Twins 0xc4 (0+16) 16 (384, 384, 384) = (768, 768, 768) from by decide]
    rw [show bsEvalW1 bts_set7Twins 0xc4 (0+16+16) 16 (768, 768, 768) = (896, 896, 1280) from by decide]
    exact (show bsEvalW1 bts_set7Twins 0xc4 (0+16+16+16) 16 (896, 896, 1280) = (1024, 1024, 1792) from by decide)
  have hw1 : bsEvalW1 bts_set7Twins 0x144 0 64 (0,0,0) = (1024, 1024, 1792) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set7Twins 0x144 0 16 (0,0,0) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_set7Twins 0x144 (0+16) 16 (384, 384, 384) = (768, 768, 768) from by decide]
    rw [show bsEvalW1 bts_set7Twins 0x144 (0+16+16) 16 (768, 768, 768) = (896, 896, 1280) from by decide]
    exact (show bsEvalW1 bts_set7Twins 0x144 (0+16+16+16) 16 (896, 896, 1280) = (1024, 1024, 1792) from by decide)
  have hw2 : bsEvalW1 bts_set7Twins 0x2c4 0 64 (0,0,0) = (1024, 1024, 1792) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set7Twins 0x2c4 0 16 (0,0,0) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_set7Twins 0x2c4 (0+16) 16 (384, 384, 384) = (768, 768, 768) from by decide]
    rw [show bsEvalW1 bts_set7Twins 0x2c4 (0+16+16) 16 (768, 768, 768) = (896, 896, 1280) from by decide]
    exact (show bsEvalW1 bts_set7Twins 0x2c4 (0+16+16+16) 16 (896, 896, 1280) = (1024, 1024, 1792) from by decide)
  have hw3 : bsEvalW1 bts_set7Twins 0x344 0 64 (0,0,0) = (832, 576, 1088) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set7Twins 0x344 0 16 (0,0,0) = (320, 256, 288) from by decide]
    rw [show bsEvalW1 bts_set7Twins 0x344 (0+16) 16 (320, 256, 288) = (640, 512, 576) from by decide]
    rw [show bsEvalW1 bts_set7Twins 0x344 (0+16+16) 16 (640, 512, 576) = (736, 544, 832) from by decide]
    exact (show bsEvalW1 bts_set7Twins 0x344 (0+16+16+16) 16 (736, 544, 832) = (832, 576, 1088) from by decide)
  dsimp only; rw [hw0, hw1, hw2, hw3]; rfl
private def bts_set8Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147, bt_361e313b]
private theorem cover_set8Twins_eq : coverStatsOfTwins (set8Twins.map mkTwinData) = (4864, 4480, 8704) := by
  have hzip : All2 twinMatches (set8Twins.map mkTwinData) bts_set8Twins := by
    unfold set8Twins tw3Distinct twinExtra22 bts_set8Twins; simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.cons tm_361e313b (All2.nil)))))
  rw [coverStats_eq_bs _ bts_set8Twins hzip (by unfold set8Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  have hw0 : bsEvalW1 bts_set8Twins 0xc4 0 64 (0,0,0) = (1280, 1280, 2432) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set8Twins 0xc4 0 16 (0,0,0) = (448, 448, 448) from by decide]
    rw [show bsEvalW1 bts_set8Twins 0xc4 (0+16) 16 (448, 448, 448) = (896, 896, 896) from by decide]
    rw [show bsEvalW1 bts_set8Twins 0xc4 (0+16+16) 16 (896, 896, 896) = (1088, 1088, 1664) from by decide]
    exact (show bsEvalW1 bts_set8Twins 0xc4 (0+16+16+16) 16 (1088, 1088, 1664) = (1280, 1280, 2432) from by decide)
  have hw1 : bsEvalW1 bts_set8Twins 0x144 0 64 (0,0,0) = (1280, 1280, 2432) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set8Twins 0x144 0 16 (0,0,0) = (448, 448, 448) from by decide]
    rw [show bsEvalW1 bts_set8Twins 0x144 (0+16) 16 (448, 448, 448) = (896, 896, 896) from by decide]
    rw [show bsEvalW1 bts_set8Twins 0x144 (0+16+16) 16 (896, 896, 896) = (1088, 1088, 1664) from by decide]
    exact (show bsEvalW1 bts_set8Twins 0x144 (0+16+16+16) 16 (1088, 1088, 1664) = (1280, 1280, 2432) from by decide)
  have hw2 : bsEvalW1 bts_set8Twins 0x2c4 0 64 (0,0,0) = (1280, 1280, 2432) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set8Twins 0x2c4 0 16 (0,0,0) = (448, 448, 448) from by decide]
    rw [show bsEvalW1 bts_set8Twins 0x2c4 (0+16) 16 (448, 448, 448) = (896, 896, 896) from by decide]
    rw [show bsEvalW1 bts_set8Twins 0x2c4 (0+16+16) 16 (896, 896, 896) = (1088, 1088, 1664) from by decide]
    exact (show bsEvalW1 bts_set8Twins 0x2c4 (0+16+16+16) 16 (1088, 1088, 1664) = (1280, 1280, 2432) from by decide)
  have hw3 : bsEvalW1 bts_set8Twins 0x344 0 64 (0,0,0) = (1024, 640, 1408) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set8Twins 0x344 0 16 (0,0,0) = (384, 256, 320) from by decide]
    rw [show bsEvalW1 bts_set8Twins 0x344 (0+16) 16 (384, 256, 320) = (768, 512, 640) from by decide]
    rw [show bsEvalW1 bts_set8Twins 0x344 (0+16+16) 16 (768, 512, 640) = (896, 576, 1024) from by decide]
    exact (show bsEvalW1 bts_set8Twins 0x344 (0+16+16+16) 16 (896, 576, 1024) = (1024, 640, 1408) from by decide)
  dsimp only; rw [hw0, hw1, hw2, hw3]; rfl
private def bts_set12Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147, bt_361e313b, bt_361e3131, bt_251dabb9, bt_33de31a7, bt_341e29a7]
private theorem cover_set12Twins_eq : coverStatsOfTwins (set12Twins.map mkTwinData) = (7040, 7040, 12672) := by
  have hzip : All2 twinMatches (set12Twins.map mkTwinData) bts_set12Twins := by
    unfold set12Twins tw3Distinct twinExtra22 bts_set12Twins; simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.cons tm_361e313b (All2.cons tm_361e3131 (All2.cons tm_251dabb9 (All2.cons tm_33de31a7 (All2.cons tm_341e29a7 (All2.nil)))))))))
  rw [coverStats_eq_bs _ bts_set12Twins hzip (by unfold set12Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  have hw0 : bsEvalW1 bts_set12Twins 0xc4 0 64 (0,0,0) = (1920, 1920, 3456) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set12Twins 0xc4 0 16 (0,0,0) = (512, 512, 704) from by decide]
    rw [show bsEvalW1 bts_set12Twins 0xc4 (0+16) 16 (512, 512, 704) = (1024, 1024, 1408) from by decide]
    rw [show bsEvalW1 bts_set12Twins 0xc4 (0+16+16) 16 (1024, 1024, 1408) = (1472, 1472, 2432) from by decide]
    exact (show bsEvalW1 bts_set12Twins 0xc4 (0+16+16+16) 16 (1472, 1472, 2432) = (1920, 1920, 3456) from by decide)
  have hw1 : bsEvalW1 bts_set12Twins 0x144 0 64 (0,0,0) = (1920, 1920, 3200) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set12Twins 0x144 0 16 (0,0,0) = (512, 512, 576) from by decide]
    rw [show bsEvalW1 bts_set12Twins 0x144 (0+16) 16 (512, 512, 576) = (1024, 1024, 1152) from by decide]
    rw [show bsEvalW1 bts_set12Twins 0x144 (0+16+16) 16 (1024, 1024, 1152) = (1472, 1472, 2176) from by decide]
    exact (show bsEvalW1 bts_set12Twins 0x144 (0+16+16+16) 16 (1472, 1472, 2176) = (1920, 1920, 3200) from by decide)
  have hw2 : bsEvalW1 bts_set12Twins 0x2c4 0 64 (0,0,0) = (1920, 1920, 3584) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set12Twins 0x2c4 0 16 (0,0,0) = (512, 512, 768) from by decide]
    rw [show bsEvalW1 bts_set12Twins 0x2c4 (0+16) 16 (512, 512, 768) = (1024, 1024, 1536) from by decide]
    rw [show bsEvalW1 bts_set12Twins 0x2c4 (0+16+16) 16 (1024, 1024, 1536) = (1472, 1472, 2560) from by decide]
    exact (show bsEvalW1 bts_set12Twins 0x2c4 (0+16+16+16) 16 (1472, 1472, 2560) = (1920, 1920, 3584) from by decide)
  have hw3 : bsEvalW1 bts_set12Twins 0x344 0 64 (0,0,0) = (1280, 1280, 2432) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set12Twins 0x344 0 16 (0,0,0) = (384, 320, 704) from by decide]
    rw [show bsEvalW1 bts_set12Twins 0x344 (0+16) 16 (384, 320, 704) = (768, 640, 1408) from by decide]
    rw [show bsEvalW1 bts_set12Twins 0x344 (0+16+16) 16 (768, 640, 1408) = (1056, 1056, 1920) from by decide]
    exact (show bsEvalW1 bts_set12Twins 0x344 (0+16+16+16) 16 (1056, 1056, 1920) = (1280, 1280, 2432) from by decide)
  dsimp only; rw [hw0, hw1, hw2, hw3]; rfl

theorem constructive_cover_N7_N8_N12 :
    let s7 := coverStatsOfTwins (set7Twins.map mkTwinData)
    let s8 := coverStatsOfTwins (set8Twins.map mkTwinData)
    let s12 := coverStatsOfTwins (set12Twins.map mkTwinData)
    (s7.1 + s7.2.1 + s7.2.2 = 14016 ∧ 75 * s7.1 + 43 * s7.2.1 + 34 * s7.2.2 = 669440 ∧
     669440 > 2 * 233472) ∧
    (s8.1 + s8.2.1 + s8.2.2 = 18048 ∧ 75 * s8.1 + 43 * s8.2.1 + 34 * s8.2.2 = 853376 ∧
     853376 > 3 * 233472) ∧
    (s12.1 + s12.2.1 + s12.2.2 = 26752 ∧ 75 * s12.1 + 43 * s12.2.1 + 34 * s12.2.2 = 1261568 ∧
     1261568 * 2 = 32768 * 77 ∧ 1261568 > 5 * 233472) := by
  dsimp only; rw [cover_set7Twins_eq, cover_set8Twins_eq, cover_set12Twins_eq]; decide

#print axioms constructive_cover_N7_N8_N12

private def bts_set24Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147, bt_361e313b, bt_361e3131, bt_251dabb9, bt_33de31a7, bt_341e29a7, bt_345e31ab, bt_271db1a5, bt_34ddb1a5, bt_131e31ab, bt_265dada5, bt_24ddad9b, bt_26ddb1a9, bt_34ddb1a8, bt_24ddada9, bt_341e31a7, bt_24ddada8, bt_2a1dacc1]
private theorem cover_set24Twins_eq : coverStatsOfTwins (set24Twins.map mkTwinData) = (8144, 8112, 16192) := by
  have hzip : All2 twinMatches (set24Twins.map mkTwinData) bts_set24Twins := by
    unfold set24Twins tw3Distinct twinExtra22 bts_set24Twins; simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.cons tm_361e313b (All2.cons tm_361e3131 (All2.cons tm_251dabb9 (All2.cons tm_33de31a7 (All2.cons tm_341e29a7 (All2.cons tm_345e31ab (All2.cons tm_271db1a5 (All2.cons tm_34ddb1a5 (All2.cons tm_131e31ab (All2.cons tm_265dada5 (All2.cons tm_24ddad9b (All2.cons tm_26ddb1a9 (All2.cons tm_34ddb1a8 (All2.cons tm_24ddada9 (All2.cons tm_341e31a7 (All2.cons tm_24ddada8 (All2.cons tm_2a1dacc1 (All2.nil)))))))))))))))))))))
  rw [coverStats_eq_bs _ bts_set24Twins hzip (by unfold set24Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  have hw0 : bsEvalW1 bts_set24Twins 0xc4 0 64 (0,0,0) = (2032, 2048, 4064) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set24Twins 0xc4 0 16 (0,0,0) = (512, 512, 1008) from by decide]
    rw [show bsEvalW1 bts_set24Twins 0xc4 (0+16) 16 (512, 512, 1008) = (1024, 1024, 2016) from by decide]
    rw [show bsEvalW1 bts_set24Twins 0xc4 (0+16+16) 16 (1024, 1024, 2016) = (1536, 1536, 3040) from by decide]
    exact (show bsEvalW1 bts_set24Twins 0xc4 (0+16+16+16) 16 (1536, 1536, 3040) = (2032, 2048, 4064) from by decide)
  have hw1 : bsEvalW1 bts_set24Twins 0x144 0 64 (0,0,0) = (2016, 2032, 4000) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set24Twins 0x144 0 16 (0,0,0) = (512, 512, 976) from by decide]
    rw [show bsEvalW1 bts_set24Twins 0x144 (0+16) 16 (512, 512, 976) = (1024, 1024, 1952) from by decide]
    rw [show bsEvalW1 bts_set24Twins 0x144 (0+16+16) 16 (1024, 1024, 1952) = (1536, 1536, 2976) from by decide]
    exact (show bsEvalW1 bts_set24Twins 0x144 (0+16+16+16) 16 (1536, 1536, 2976) = (2016, 2032, 4000) from by decide)
  have hw2 : bsEvalW1 bts_set24Twins 0x2c4 0 64 (0,0,0) = (2048, 2048, 4096) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set24Twins 0x2c4 0 16 (0,0,0) = (512, 512, 1024) from by decide]
    rw [show bsEvalW1 bts_set24Twins 0x2c4 (0+16) 16 (512, 512, 1024) = (1024, 1024, 2048) from by decide]
    rw [show bsEvalW1 bts_set24Twins 0x2c4 (0+16+16) 16 (1024, 1024, 2048) = (1536, 1536, 3072) from by decide]
    exact (show bsEvalW1 bts_set24Twins 0x2c4 (0+16+16+16) 16 (1536, 1536, 3072) = (2048, 2048, 4096) from by decide)
  have hw3 : bsEvalW1 bts_set24Twins 0x344 0 64 (0,0,0) = (2048, 1984, 4032) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set24Twins 0x344 0 16 (0,0,0) = (512, 480, 992) from by decide]
    rw [show bsEvalW1 bts_set24Twins 0x344 (0+16) 16 (512, 480, 992) = (1024, 960, 1984) from by decide]
    rw [show bsEvalW1 bts_set24Twins 0x344 (0+16+16) 16 (1024, 960, 1984) = (1536, 1472, 3008) from by decide]
    exact (show bsEvalW1 bts_set24Twins 0x344 (0+16+16+16) 16 (1536, 1472, 3008) = (2048, 1984, 4032) from by decide)
  dsimp only; rw [hw0, hw1, hw2, hw3]; rfl
private def bts_set28Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147, bt_361e313b, bt_361e3131, bt_251dabb9, bt_33de31a7, bt_341e29a7, bt_345e31ab, bt_271db1a5, bt_34ddb1a5, bt_131e31ab, bt_265dada5, bt_24ddad9b, bt_26ddb1a9, bt_34ddb1a8, bt_24ddada9, bt_341e31a7, bt_24ddada8, bt_2a1dacc1, bt_311e3339, bt_341e2aab, bt_35f5b3bd, bt_345e31a1]
private theorem cover_set28Twins_eq : coverStatsOfTwins (set28Twins.map mkTwinData) = (8192, 8192, 16384) := by
  have hzip : All2 twinMatches (set28Twins.map mkTwinData) bts_set28Twins := by
    unfold set28Twins tw3Distinct twinExtra22 bts_set28Twins; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.cons tm_361e313b (All2.cons tm_361e3131 (All2.cons tm_251dabb9 (All2.cons tm_33de31a7 (All2.cons tm_341e29a7 (All2.cons tm_345e31ab (All2.cons tm_271db1a5 (All2.cons tm_34ddb1a5 (All2.cons tm_131e31ab (All2.cons tm_265dada5 (All2.cons tm_24ddad9b (All2.cons tm_26ddb1a9 (All2.cons tm_34ddb1a8 (All2.cons tm_24ddada9 (All2.cons tm_341e31a7 (All2.cons tm_24ddada8 (All2.cons tm_2a1dacc1 (All2.cons tm_311e3339 (All2.cons tm_341e2aab (All2.cons tm_35f5b3bd (All2.cons tm_345e31a1 (All2.nil)))))))))))))))))))))))))
  rw [coverStats_eq_bs _ bts_set28Twins hzip (by unfold set28Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  have hw0 : bsEvalW1 bts_set28Twins 0xc4 0 64 (0,0,0) = (2048, 2048, 4096) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set28Twins 0xc4 0 16 (0,0,0) = (512, 512, 1024) from by decide]
    rw [show bsEvalW1 bts_set28Twins 0xc4 (0+16) 16 (512, 512, 1024) = (1024, 1024, 2048) from by decide]
    rw [show bsEvalW1 bts_set28Twins 0xc4 (0+16+16) 16 (1024, 1024, 2048) = (1536, 1536, 3072) from by decide]
    exact (show bsEvalW1 bts_set28Twins 0xc4 (0+16+16+16) 16 (1536, 1536, 3072) = (2048, 2048, 4096) from by decide)
  have hw1 : bsEvalW1 bts_set28Twins 0x144 0 64 (0,0,0) = (2048, 2048, 4096) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set28Twins 0x144 0 16 (0,0,0) = (512, 512, 1024) from by decide]
    rw [show bsEvalW1 bts_set28Twins 0x144 (0+16) 16 (512, 512, 1024) = (1024, 1024, 2048) from by decide]
    rw [show bsEvalW1 bts_set28Twins 0x144 (0+16+16) 16 (1024, 1024, 2048) = (1536, 1536, 3072) from by decide]
    exact (show bsEvalW1 bts_set28Twins 0x144 (0+16+16+16) 16 (1536, 1536, 3072) = (2048, 2048, 4096) from by decide)
  have hw2 : bsEvalW1 bts_set28Twins 0x2c4 0 64 (0,0,0) = (2048, 2048, 4096) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set28Twins 0x2c4 0 16 (0,0,0) = (512, 512, 1024) from by decide]
    rw [show bsEvalW1 bts_set28Twins 0x2c4 (0+16) 16 (512, 512, 1024) = (1024, 1024, 2048) from by decide]
    rw [show bsEvalW1 bts_set28Twins 0x2c4 (0+16+16) 16 (1024, 1024, 2048) = (1536, 1536, 3072) from by decide]
    exact (show bsEvalW1 bts_set28Twins 0x2c4 (0+16+16+16) 16 (1536, 1536, 3072) = (2048, 2048, 4096) from by decide)
  have hw3 : bsEvalW1 bts_set28Twins 0x344 0 64 (0,0,0) = (2048, 2048, 4096) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_set28Twins 0x344 0 16 (0,0,0) = (512, 512, 1024) from by decide]
    rw [show bsEvalW1 bts_set28Twins 0x344 (0+16) 16 (512, 512, 1024) = (1024, 1024, 2048) from by decide]
    rw [show bsEvalW1 bts_set28Twins 0x344 (0+16+16) 16 (1024, 1024, 2048) = (1536, 1536, 3072) from by decide]
    exact (show bsEvalW1 bts_set28Twins 0x344 (0+16+16+16) 16 (1536, 1536, 3072) = (2048, 2048, 4096) from by decide)
  dsimp only; rw [hw0, hw1, hw2, hw3]; rfl

theorem constructive_cover_N24_and_full100pct_N28 :
    let s24 := coverStatsOfTwins (set24Twins.map mkTwinData)
    let s28 := coverStatsOfTwins (set28Twins.map mkTwinData)
    (s24.1 + s24.2.1 + s24.2.2 = 32448 ∧ 75 * s24.1 + 43 * s24.2.1 + 34 * s24.2.2 = 1510144) ∧
    (s28.1 + s28.2.1 + s28.2.2 = 32768 ∧ 75 * s28.1 + 43 * s28.2.1 + 34 * s28.2.2 = 1523712) := by
  dsimp only; rw [cover_set24Twins_eq, cover_set28Twins_eq]; decide

#print axioms constructive_cover_N24_and_full100pct_N28


theorem exact_H_tw6_and_top6 :
    sumExactH tw6Lo30 = 592488816192 ∧
    sumExactH top6Twins = 625392748608 ∧
    625392748608 * 10000 > 592488816192 * 10555 := by
  unfold sumExactH tw6Lo30 top6Twins
  simp only [List.foldl_cons, List.foldl_nil, exactH_eq_351db3a9, exactH_eq_351e33a9, exactH_eq_359db3a9, exactH_eq_359e33a9, exactH_eq_35ddb3a9, exactH_eq_35de33a9, exactH_eq_361db399, exactH_eq_361db3a9, exactH_eq_361e3399, exactH_eq_361e33a9]
  decide

#print axioms exact_H_tw6_and_top6

theorem exact_H_top12_vs_set12 :
    sumExactH top12Twins = 1174015758720 ∧
    1174015758720 * 10000 > 592488816192 * 19814 ∧
    sumExactH tw6Plus6HTwins = 1156967388096 ∧
    1156967388096 * 10000 > 592488816192 * 19527 ∧
    sumExactH set12AllTwins = 685760186560 ∧
    685760186560 * 10000 < 592488816192 * 11575 := by
  unfold sumExactH top12Twins tw6Plus6HTwins set12AllTwins tw6Lo30 twinExtra22
  simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, exactH_eq_251dabb9, exactH_eq_33de31a7, exactH_eq_341e29a7, exactH_eq_351db3a9, exactH_eq_351e33a9, exactH_eq_359db3a9, exactH_eq_359e33a9, exactH_eq_35ddb3a9, exactH_eq_35de33a9, exactH_eq_361db1a9, exactH_eq_361db399, exactH_eq_361db3a7, exactH_eq_361db3a9, exactH_eq_361e3131, exactH_eq_361e313b, exactH_eq_361e3147, exactH_eq_361e31a9, exactH_eq_361e3399, exactH_eq_361e33a7, exactH_eq_361e33a9]
  decide

#print axioms exact_H_top12_vs_set12

private def bts_top12Twins : List BsTwin := [bt_361e33a9, bt_361db3a9, bt_361e3399, bt_351e33a9, bt_361db399, bt_351db3a9, bt_361e31a9, bt_361db1a9, bt_361e33a7, bt_361db3a7, bt_35de33a9, bt_359e33a9]
private theorem cover_top12Twins_eq : coverStatsOfTwins (top12Twins.map mkTwinData) = (3264, 3168, 4224) := by
  have hzip : All2 twinMatches (top12Twins.map mkTwinData) bts_top12Twins := by
    unfold top12Twins bts_top12Twins; simp only [List.map_cons, List.map_nil]
    exact All2.cons tm_361e33a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3399 (All2.cons tm_351e33a9 (All2.cons tm_361db399 (All2.cons tm_351db3a9 (All2.cons tm_361e31a9 (All2.cons tm_361db1a9 (All2.cons tm_361e33a7 (All2.cons tm_361db3a7 (All2.cons tm_35de33a9 (All2.cons tm_359e33a9 (All2.nil))))))))))))
  rw [coverStats_eq_bs _ bts_top12Twins hzip (by unfold top12Twins; simp)]
  unfold bsCoverStats
  have hw0 : bsEvalW1 bts_top12Twins 0xc4 0 64 (0,0,0) = (864, 864, 1152) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_top12Twins 0xc4 0 16 (0,0,0) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_top12Twins 0xc4 (0+16) 16 (384, 384, 384) = (768, 768, 768) from by decide]
    rw [show bsEvalW1 bts_top12Twins 0xc4 (0+16+16) 16 (768, 768, 768) = (864, 864, 1152) from by decide]
    exact (show bsEvalW1 bts_top12Twins 0xc4 (0+16+16+16) 16 (864, 864, 1152) = (864, 864, 1152) from by decide)
  have hw1 : bsEvalW1 bts_top12Twins 0x144 0 64 (0,0,0) = (864, 864, 1152) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_top12Twins 0x144 0 16 (0,0,0) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_top12Twins 0x144 (0+16) 16 (384, 384, 384) = (768, 768, 768) from by decide]
    rw [show bsEvalW1 bts_top12Twins 0x144 (0+16+16) 16 (768, 768, 768) = (864, 864, 1152) from by decide]
    exact (show bsEvalW1 bts_top12Twins 0x144 (0+16+16+16) 16 (864, 864, 1152) = (864, 864, 1152) from by decide)
  have hw2 : bsEvalW1 bts_top12Twins 0x2c4 0 64 (0,0,0) = (864, 864, 1152) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_top12Twins 0x2c4 0 16 (0,0,0) = (384, 384, 384) from by decide]
    rw [show bsEvalW1 bts_top12Twins 0x2c4 (0+16) 16 (384, 384, 384) = (768, 768, 768) from by decide]
    rw [show bsEvalW1 bts_top12Twins 0x2c4 (0+16+16) 16 (768, 768, 768) = (864, 864, 1152) from by decide]
    exact (show bsEvalW1 bts_top12Twins 0x2c4 (0+16+16+16) 16 (864, 864, 1152) = (864, 864, 1152) from by decide)
  have hw3 : bsEvalW1 bts_top12Twins 0x344 0 64 (0,0,0) = (672, 576, 768) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_top12Twins 0x344 0 16 (0,0,0) = (320, 256, 288) from by decide]
    rw [show bsEvalW1 bts_top12Twins 0x344 (0+16) 16 (320, 256, 288) = (640, 512, 576) from by decide]
    rw [show bsEvalW1 bts_top12Twins 0x344 (0+16+16) 16 (640, 512, 576) = (672, 576, 768) from by decide]
    exact (show bsEvalW1 bts_top12Twins 0x344 (0+16+16+16) 16 (672, 576, 768) = (672, 576, 768) from by decide)
  dsimp only; rw [hw0, hw1, hw2, hw3]; rfl

theorem top12_item_cover_exact :
    let st := coverStatsOfTwins (top12Twins.map mkTwinData)
    st.1 + st.2.1 + st.2.2 = 10656 ∧
    75 * st.1 + 43 * st.2.1 + 34 * st.2.2 = 524640 := by
  dsimp only; rw [cover_top12Twins_eq]; decide

#print axioms top12_item_cover_exact


def v91b_prim_g  : Nat := 73963507155
def v91b_cfg_g   : Nat := 4091173520
def v91b_we_g    : Nat := 3638214795
def v91b_frame_g : Nat := 70997201
def v91b_tgt_g   : Nat := 1074128
def v91b_B_win   : Nat := 81764966799
def v91b_fixed_g : Nat := 40321670604
def v91b_twin_g  : Nat := 39489047656
def v91b_hit_g   : Nat := 1882177210
def v91b_over_g  : Nat := 72071329
def v91b_G_win   : Nat := 5033494326895466408
def v91b_once_g  : Nat := 5698
def v91b_B_pre   : Nat := 233546458332353895908450912
def v91b_B_total : Nat := 411797042979895017489648244602
def D_denom      : Nat := 59073

theorem v91b_ledger_exact :
    v91b_prim_g + v91b_cfg_g + v91b_we_g + v91b_frame_g + v91b_tgt_g = v91b_B_win ∧
    v91b_frame_g + v91b_tgt_g = v91b_over_g ∧
    v91b_fixed_g + v91b_twin_g + v91b_hit_g + v91b_over_g = v91b_B_win ∧
    v91b_G_win * v91b_B_win + v91b_once_g + v91b_B_pre = v91b_B_total ∧
    D_denom * 2^82 < v91b_B_total ∧ v91b_B_total < D_denom * 2^83 := by
  decide

#print axioms v91b_ledger_exact

theorem v91b_breakeven_iff (T numY denY : Nat) :
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * T) * denY + 6 * v91b_hit_g * numY <
      6 * v91b_B_win * numY ↔
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * T) * denY <
      6 * (v91b_B_win - v91b_hit_g) * numY := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
  omega

#print axioms v91b_breakeven_iff

theorem v91b_top6_top12_win_vs_set12_shortfall :
    let H6 := 592488816192
    let H_top6 := 625392748608
    let H_top12 := 1174015758720
    let H_set12 := 685760186560
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * 6) * H6 <
      6 * (v91b_B_win - v91b_hit_g) * H_top6 ∧
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * 12) * H6 + 6 * v91b_hit_g * H_top12 <
      6 * v91b_B_win * H_top12 ∧
    100 * ((6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * 12) * H6 + 6 * v91b_hit_g * H_top12) <
      76 * (6 * v91b_B_win * H_top12) ∧
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * 12) * H6 >
      6 * (v91b_B_win - v91b_hit_g) * H_set12 := by
  decide

#print axioms v91b_top6_top12_win_vs_set12_shortfall

theorem v91b_sub82_sub81_sub80_fixed_bwin_bounds :
    let g_1442 : Nat := 3490633505302803289
    let g_2x   : Nat := 2516746500968838974
    let g_4x   : Nat := 1258373084864761324
    let g_8x   : Nat := 629186501027474295
    (g_1442 * v91b_B_win + v91b_once_g + v91b_B_pre < D_denom * 2^82) ∧
    (g_2x   * v91b_B_win + v91b_once_g + v91b_B_pre < D_denom * 2^82) ∧
    (g_4x   * v91b_B_win + v91b_once_g + v91b_B_pre < D_denom * 2^81) ∧
    (g_8x   * v91b_B_win + v91b_once_g + v91b_B_pre < D_denom * 2^80) := by
  decide

#print axioms v91b_sub82_sub81_sub80_fixed_bwin_bounds

end PartAF0Twins

-- ============================================================================
-- SECTION 3 (Part B): Universal Min hw(xE9)=5 for dE9=0xf0f01fc0,
--                     Q = A5 ^ A4 ^ E9 Cancellation & 2^k Fiber Expansion,
--                     and Full FIPS-180-4 Verified Real Core Witnesses
-- ============================================================================

section PartBHwE9AndQ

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
    rw [show (0xf0f01fc0 / 2^8) = 0xf0f01f from by decide]
    rw [minHwDP_add 8, h2]
    rw [show (0xf0f01f / 2^8) = 0xf0f0 from by decide]
    rw [minHwDP_add 8, h3]
    rw [show (0xf0f0 / 2^8) = 0xf0 from by decide]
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

end PartBHwE9AndQ

end Sha256Sub82F0TwinsAndHwE9ConstructiveProofs
