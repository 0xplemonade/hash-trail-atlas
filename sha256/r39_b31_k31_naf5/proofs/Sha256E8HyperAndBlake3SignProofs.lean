/-!
# Sha256E8HyperAndBlake3SignProofs.lean

Standalone, zero-import, pure-kernel Lean 4 formalization (zero `sorry`, zero `bv_decide`,
zero `native_decide`, standard core axioms only, CI-ready low-RSS footprint).

Contains four self-contained formal theorem suites:
1. **Exact `86c0f3e0` `E8-HYPER` (`E8-SUPER #2` front end) `4-HI19` Concentration Law &
   `0x6e1/0x7e1` 1-Bit Bucket Symmetry** — universal over all `2^32` words via exact
   3-chunk carry-transfer factorization (`64 * 4 * 128 = 32,768` valid states, exact
   `24,576 / 32,768 = 3/4` bitwise-`hi4` concentration, `4.000x` vs unlifted `190324`'s
   `6,144`, `32,768 / 32,768 = 100%` arithmetic `4-HI19` capture, and exact
   `w ^^^ 0x100#32` involution swapping `0x6e1 <-> 0x7e1`).
2. **Exact `8ece58b9` Overlap-Deducted Amplification Theorem & `B_win = 103,245,171,164`
   Elementary Ledger Decomposition** — exact 35-primitive + CFG + WE + 8-frame + target
   gate sum, exact `B_total`, certified 76-bit nested-square-root lower bound on
   `2^0.723990`, certified 18-term `artanh(39/161)` upper bound on `-ln(0.61)` proving
   `G_WIN * p_win >= -ln(0.61)`, AND an elementary `M = 16` binomial proof of
   `100 * (1 - p_win_lo)^G_WIN <= 61` (i.e. `1 - (1 - p_win_lo)^G_WIN >= 0.39`).
3. **Exact BLAKE3 `r = 3` `w10` 4-Sign Law** — universal over all `BitVec 32` words via
   the exact 7-step Lipmaa-Moriai bit-carry proof over `G01 -> G06 -> (G10, G11) -> G14`
   with `t1 = 0`, proving `P[26] ^^ P[25] = true` and the exact 4-vs-4 (and 8-vs-8)
   valid/UNSAT partition of `w10` sign patterns.
4. **Lamb's `|S12|` Superconductor Identity** — universal over all 6 `BitVec 32` words:
   exact `Ch` XOR-support containment inside `S12 = xE11 ||| (E11 &&& xE10) ||| (~~~E11 &&& xE9)`,
   exact equality on `~~~xE11` bits, exact full equality under `xE11 &&& (E10' ^^^ E9) = xE11`,
   and the `b = 31` low-bit zero lemma.

Credits:
- SHA-256: Dariia Porechna (`@dariolina`, `ef0e26f8-c821-488c-9326-8eaf0b223028`),
  Devon Jonte, Li et al. (`ePrint 2026/1120`), Lamb (`@lamb356`), Cyberaxe (`@Jbenisek`).
- BLAKE3: `@omergoldz` & Devon Jonte.
-/

namespace Sha256E8HyperAndBlake3SignProofs

section Shared

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def allBelowPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allBelowPow2 d lo p && allBelowPow2 d (lo + 2 ^ d) p

private theorem allBelowPow2_spec : ∀ d lo p, allBelowPow2 d lo p = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true
  | 0, lo, p, h, k, hlo, hhi => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, p, h, k, hlo, hhi => by
    simp only [allBelowPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hmid : k < lo + 2 ^ d
    · exact allBelowPow2_spec d lo p h.1 k hlo hmid
    · exact allBelowPow2_spec d (lo + 2 ^ d) p h.2 k (by omega) (by omega)

def countBelowPow2 : Nat → Nat → (Nat → Bool) → Nat
  | 0, lo, p => if p lo then 1 else 0
  | d + 1, lo, p => countBelowPow2 d lo p + countBelowPow2 d (lo + 2 ^ d) p

private theorem nat_testBit_eq_mod2 (z k : Nat) : z.testBit k = decide ((z / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have h : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h0 : (z / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have : m = 0 := by omega
    subst this; rfl

end Shared

-- ============================================================================
-- SECTION 1: Exact 86c0f3e0 E8-HYPER (E8-SUPER #2 Front End) 4-HI19 Concentration
--            & 0x6e1 / 0x7e1 1-Bit Bucket Symmetry (100% Pure Nat, Zero Int!)
-- ============================================================================

section E8Hyper

def A4  : BitVec 32 := 0xd614219a#32
def A5  : BitVec 32 := 0x1fea9e05#32
def A6  : BitVec 32 := 0xd736b916#32
def A7  : BitVec 32 := 0xf0b4f3e8#32
def E8  : BitVec 32 := 0xd2b083b0#32
def E9  : BitVec 32 := 0xb2d3f140#32
def E10 : BitVec 32 := 0x78c59f89#32
def E11 : BitVec 32 := 0xd1bddb6a#32
def dW11 : BitVec 32 := 0xebfbcaa8#32

def xm_w11  : BitVec 32 := 0x14044aa8#32
def zc_ones : BitVec 32 := 0x14044000#32
def xE9     : BitVec 32 := 0x1117e040#32
def e7_fix  : BitVec 32 := 0x0012c000#32

def K10 : BitVec 32 := 0x243185be#32
def K11 : BitVec 32 := 0x550c7dc3#32

def C_W11    : BitVec 32 := E11 - A7 - S1 E10 - ch32 E10 E9 E8 - K11
def E7_BASE  : BitVec 32 := A7 - S0 A6 - maj32 A6 A5 A4
def C_E6_BASE : BitVec 32 := A6 - S0 A5
def CA3_BASE : BitVec 32 := C_W11 - E7_BASE
def C_KP_BASE : BitVec 32 := E10 - A6 - S1 E9 - K10
def C_DELTA  : BitVec 32 := C_KP_BASE - C_E6_BASE

theorem constants_exact :
    C_W11 = 0x23070e1e#32 ∧
    E7_BASE = 0x71deee26#32 ∧
    CA3_BASE = 0xb1281ff8#32 ∧
    C_DELTA = 0x80ab3e67#32 :=
  ⟨rfl, rfl, rfl, rfl⟩

def ValidW11 (w : BitVec 32) : Bool :=
  ((w &&& xm_w11) == zc_ones) && (((C_W11 - w) &&& xE9) == e7_fix)

def kpOf (w : BitVec 32) : BitVec 32 :=
  C_DELTA + maj32 A5 A4 (CA3_BASE - w) - ch32 E9 E8 (C_W11 - w)

def hi4Mask (kp : BitVec 32) : BitVec 32 :=
  (kp >>> 11) &&& 0x7e7ff#32

def hi19Of (kp : BitVec 32) : BitVec 32 :=
  (kp >>> 11) &&& 0x7ffff#32

def k11Of (kp : BitVec 32) : BitVec 32 :=
  kp &&& 0x7ff#32

-- Fast Nat bitwise helpers (100% native Nat ops, zero Int!):
-- Note: maj(A, B, X) = (A & B) ^ ((A ^ B) & X), ch(E, F, X) = (E & F) ^ ((~E) & X)!
-- Precomputing the fixed masks (A&B), (A^B), (E&F), (~E) turns maj/ch into 1 AND + 1 XOR!
--   Chunk 0: A5=0xe05, A4=0x19a -> A5&A4=0x000, A5^A4=0xf9f; E9=0x140, E8=0x3b0 -> E9&E8=0x100, ~E9&0xfff=0xebf
--   Chunk 1: A5=0x2a9, A4=0x142 -> A5&A4=0x000, A5^A4=0x3eb; E9=0x13f, E8=0x308 -> E9&E8=0x108, ~E9&0x3ff=0x2c0
--   Chunk 2: A5=0x07f, A4=0x358 -> A5&A4=0x058, A5^A4=0x327; E9=0x2cb, E8=0x34a -> E9&E8=0x24a, ~E9&0x3ff=0x134
private def majN (a b c : Nat) : Nat :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

private def chN (x y z : Nat) (mask : Nat) : Nat :=
  (x &&& y) ^^^ ((mask ^^^ x) &&& z)

-- Pure-GMP fixed-width bitwise ops (ZERO Nat.bitwise in kernel decide, ONE 15-line universal proof!):
def andNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, m, x => (if m % 2 == 1 then x % 2 else 0) + 2 * andNat d (m / 2) (x / 2)

def xorNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => (if a % 2 == b % 2 then 0 else 1) + 2 * xorNat d (a / 2) (b / 2)

def xorAndNat : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | d + 1, c, m, x =>
    (if c % 2 == (if m % 2 == 1 then x % 2 else 0) then 0 else 1) +
    2 * xorAndNat d (c / 2) (m / 2) (x / 2)

def reducePow2 {α : Type} : Nat → Nat → (Nat → α) → (α → α → α) → α
  | 0, lo, f, _ => f lo
  | d + 1, lo, f, op => op (reducePow2 d lo f op) (reducePow2 d (lo + 2 ^ d) f op)

-- Parameterize exact solutions to `(w0 &&& 0xaa8) == 0` via 7 free bits {0,1,2,4,6,8,10} (128 states):
def packW0 (u : Nat) : Nat :=
  (u % 2^3) + (((u / 2^3) % 2^1) + (((u / 2^4) % 2^1) + (((u / 2^5) % 2^1) + ((u / 2^6) % 2^1) * 2^2) * 2^2) * 2^2) * 2^4

def unpackW0 (w0 : Nat) : Nat :=
  (w0 % 2^3) + (((w0 / 2^4) % 2^1) + (((w0 / 2^6) % 2^1) + (((w0 / 2^8) % 2^1) + ((w0 / 2^10) % 2^1) * 2^1) * 2^1) * 2^1) * 2^3

-- Parameterize exact solutions to `(w1 &&& 0x044) == 0x044` via 8 free bits (256 states):
def packW1 (u : Nat) : Nat :=
  (u % 2^2) + (1 + (((u / 2^2) % 2^3) + (1 + ((u / 2^5) % 2^3) * 2^1) * 2^3) * 2^1) * 2^2

def unpackW1 (w1 : Nat) : Nat :=
  (w1 % 2^2) + (((w1 / 2^3) % 2^3) + ((w1 / 2^7) % 2^3) * 2^3) * 2^2

-- Parameterize exact solutions to `(w2 &&& 0x050) == 0x050` via 8 free bits (256 states):
def packW2 (u : Nat) : Nat :=
  (u % 2^4) + (1 + (((u / 2^4) % 2^1) + (1 + ((u / 2^5) % 2^3) * 2^1) * 2^1) * 2^1) * 2^4

def unpackW2 (w2 : Nat) : Nat :=
  (w2 % 2^4) + (((w2 / 2^5) % 2^1) + ((w2 / 2^7) % 2^3) * 2^1) * 2^4

-- Chunk 0 (bits 0..11, offset +4096 so pure Nat never underflows!):
def valid0Nat (w0 : Nat) : Bool :=
  (andNat 12 0xaa8 w0 == 0) && (andNat 12 0x040 ((0xe1e + 4096 - w0) % 4096) == 0)

def kp0Shift (w0 : Nat) : Nat :=
  4096 + 0xe67 + andNat 12 0xf9f ((0xff8 + 4096 - w0) % 4096) -
    xorAndNat 12 0x100 0xebf ((0xe1e + 4096 - w0) % 4096)

def brE7_12 (w0 : Nat) : Nat := if 0xe1e < w0 then 1 else 0
def brA3_12 (w0 : Nat) : Nat := if 0xff8 < w0 then 1 else 0

-- Chunk 1 (bits 12..21, offset +1024 so pure Nat never underflows!):
def valid1Nat (w1 : Nat) : Bool :=
  (andNat 10 0x044 w1 == 0x044) && (andNat 10 0x17e ((0x070 + 1024 - w1) % 1024) == 0x12c)

def brE7_22 (w1 : Nat) : Nat := if 0x070 < w1 then 1 else 0
def brA3_22 (w1 : Nat) : Nat := if 0x281 < w1 then 1 else 0

def kp1Shift (w1 : Nat) : Nat :=
  1024 + 0x2b3 + andNat 10 0x3eb ((0x281 + 1024 - w1) % 1024) -
    xorAndNat 10 0x108 0x2c0 ((0x070 + 1024 - w1) % 1024)

-- Chunk 2 (bits 22..31, pure Nat mod 1024!):
def valid2Nat (w2 : Nat) : Bool :=
  (andNat 10 0x050 w2 == 0x050) && (andNat 10 0x044 ((0x08c + 1024 - w2 - 1) % 1024) == 0)

def kp2Val (ba22 : Nat) (w2 : Nat) : Nat :=
  (1024 + 0x202 + xorAndNat 10 0x058 0x327 ((0x2c4 + 1024 - w2 - ba22) % 1024) + ba22 -
    xorAndNat 10 0x24a 0x134 ((0x08c + 1024 - w2 - 1) % 1024)) % 1024

-- Pure-Nat equivalence of the simplified masked forms to general majN / chN:
private theorem majN_simp (a b x : Nat) : majN a b x = (a &&& b) ^^^ ((a ^^^ b) &&& x) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [majN, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> cases x.testBit i <;> rfl

-- Ultra-fast pure-GMP checks over the 128 + 256 + 256 = 640 mask-valid chunk states!
def check0 (u : Nat) : Bool :=
  let w0 := packW0 u
  if !valid0Nat w0 then true
  else
    let k0 := kp0Shift w0
    let w0f := xorNat 12 w0 0x100
    (brE7_12 w0 == 0) && (brA3_12 w0 == 0) &&
    ((k0 == 4096 + 0xee1) || (k0 == 4096 + 0xfe1)) &&
    valid0Nat w0f &&
    (kp0Shift w0f == (if k0 == 4096 + 0xee1 then 4096 + 0xfe1 else 4096 + 0xee1))

def check1 (u : Nat) : Bool :=
  let w1 := packW1 u
  if !valid1Nat w1 then true
  else
    let raw := kp1Shift w1
    let ba := brA3_22 w1
    (brE7_22 w1 == 1) &&
    (raw == (if ba == 0 then 1024 + 0x0d4 else 1024 + 0x0d4 + 1024))

def isGoodKp2 (v : Nat) : Bool :=
  v == 1 || v == 2 || v == 3 || v == 4 ||
  v == 0x201 || v == 0x202 || v == 0x203 || v == 0x204

def check2 (u : Nat) : Bool :=
  let w2 := packW2 u
  if !valid2Nat w2 then true
  else isGoodKp2 (kp2Val 0 w2) && isGoodKp2 (kp2Val 1 w2)

private theorem chunk0_all_ok : allBelowPow2 7 0 check0 = true := rfl
private theorem chunk1_all_ok : allBelowPow2 8 0 check1 = true := rfl
private theorem chunk2_all_ok : allBelowPow2 8 0 check2 = true := rfl

-- Balanced depth-7/8 single-pass exact state & bucket counters (128 + 256 + 256 = 640 evals!):
def add3 (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def add8 (a b : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1,
   a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2.1 + b.2.2.2.2.2.1,
   a.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2 + b.2.2.2.2.2.2.2)

def oneKp2 (v : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  if v == 1 then (1, 0, 0, 0, 0, 0, 0, 0)
  else if v == 2 then (0, 1, 0, 0, 0, 0, 0, 0)
  else if v == 3 then (0, 0, 1, 0, 0, 0, 0, 0)
  else if v == 4 then (0, 0, 0, 1, 0, 0, 0, 0)
  else if v == 0x201 then (0, 0, 0, 0, 1, 0, 0, 0)
  else if v == 0x202 then (0, 0, 0, 0, 0, 1, 0, 0)
  else if v == 0x203 then (0, 0, 0, 0, 0, 0, 1, 0)
  else if v == 0x204 then (0, 0, 0, 0, 0, 0, 0, 1)
  else (0, 0, 0, 0, 0, 0, 0, 0)

def stats0 : Nat × Nat × Nat :=
  reducePow2 7 0 (fun u =>
    let w0 := packW0 u
    if !valid0Nat w0 then (0, 0, 0)
    else let k0 := kp0Shift w0
         (1, if k0 == 4096 + 0xee1 then 1 else 0, if k0 == 4096 + 0xfe1 then 1 else 0))
    add3

def stats1 : Nat × Nat × Nat :=
  reducePow2 8 0 (fun u =>
    let w1 := packW1 u
    if !valid1Nat w1 then (0, 0, 0)
    else if brA3_22 w1 == 0 then (1, 1, 0) else (1, 0, 1))
    add3

def stats2 : Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) ×
                   (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  reducePow2 8 0 (fun u =>
    let w2 := packW2 u
    if !valid2Nat w2 then (0, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0))
    else (1, oneKp2 (kp2Val 0 w2), oneKp2 (kp2Val 1 w2)))
    (fun a b => (a.1 + b.1, add8 a.2.1 b.2.1, add8 a.2.2 b.2.2))

theorem chunk0_counts : stats0 = (64, 32, 32) := rfl

theorem chunk1_counts : stats1 = (4, 2, 2) := rfl

theorem chunk2_counts_uniform :
    stats2 = (128, (16, 16, 16, 16, 16, 16, 16, 16), (16, 16, 16, 16, 16, 16, 16, 16)) := rfl

-- Exact O(1)-kernel inductive bridges (TWO 18-line lemmas cover ALL masks and XORs!):
private theorem nat_testBit_lt_of_ge (x n i : Nat) (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false := by
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

private theorem slice_add_lt (lo hi s t : Nat) (hlo : lo < 2 ^ s) (hhi : hi < 2 ^ t) :
    lo + hi * 2 ^ s < 2 ^ (s + t) := by
  have h1 : hi + 1 ≤ 2 ^ t := hhi
  have h2 : (hi + 1) * 2 ^ s ≤ 2 ^ t * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) h1
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm t s] at h2
  omega

private theorem mod_lt_pow2 (x w s : Nat) (hw : w ≤ s) : x % 2 ^ w < 2 ^ s :=
  Nat.lt_of_lt_of_le (Nat.mod_lt x (Nat.pow_pos (by omega))) (Nat.pow_le_pow_right (by omega) hw)

private theorem bit_of_slice_add (lo hi s : Nat) (hlo : lo < 2 ^ s) (k : Nat) :
    (lo + hi * 2 ^ s).testBit k = if k < s then lo.testBit k else hi.testBit (k - s) := by
  have hpos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  by_cases hk : k < s
  · simp only [hk, ↓reduceIte]
    have hmod : (lo + hi * 2 ^ s) % 2 ^ s = lo := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
    have htb := Nat.testBit_mod_two_pow (lo + hi * 2 ^ s) s k
    rw [hmod, show decide (k < s) = true by simp [hk], Bool.true_and] at htb
    exact htb.symm
  · simp only [hk, ↓reduceIte]
    have hdiv : (lo + hi * 2 ^ s) / 2 ^ s = hi := by
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add]
    have htb : ((lo + hi * 2 ^ s) / 2 ^ s).testBit (k - s) = (lo + hi * 2 ^ s).testBit (k - s + s) :=
      Nat.testBit_div_two_pow (lo + hi * 2 ^ s) (k - s)
    rw [hdiv, show k - s + s = k by omega] at htb
    exact htb.symm

private theorem bit_of_const_add (c hi s : Nat) (hc : c < 2 ^ s) (k : Nat) :
    (c + hi * 2 ^ s).testBit k = if k < s then c.testBit k else hi.testBit (k - s) :=
  bit_of_slice_add c hi s hc k

private theorem bit_of_mod_add (x w hi s : Nat) (hw : w ≤ s) (k : Nat) :
    (x % 2 ^ w + hi * 2 ^ s).testBit k =
      if k < s then (decide (k < w) && x.testBit k) else hi.testBit (k - s) := by
  rw [bit_of_slice_add _ _ _ (mod_lt_pow2 x w s hw), Nat.testBit_mod_two_pow]

private theorem andNat_lt : ∀ d m x, andNat d m x < 2 ^ d
  | 0, _, _ => by simp [andNat]
  | d + 1, m, x => by
    have ih := andNat_lt d (m / 2) (x / 2)
    simp only [andNat, Nat.pow_succ]; split <;> omega

private theorem xorNat_lt : ∀ d a b, xorNat d a b < 2 ^ d
  | 0, _, _ => by simp [xorNat]
  | d + 1, a, b => by
    have ih := xorNat_lt d (a / 2) (b / 2)
    simp only [xorNat, Nat.pow_succ]; split <;> omega

private theorem andNat_eq : ∀ d m x, m < 2 ^ d → andNat d m x = m &&& x
  | 0, m, x, hm => by
    have : m = 0 := by omega
    subst this; simp [andNat]
  | d + 1, m, x, hm => by
    have hm' : m / 2 < 2 ^ d := by rw [Nat.pow_succ] at hm; omega
    rw [andNat, andNat_eq d (m / 2) (x / 2) hm']
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_and, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2]
      simp only [Nat.pow_zero, Nat.div_one]
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hm2 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> simp [h1, h2]
    | succ j =>
      have hlo : (if m % 2 == 1 then x % 2 else 0) < 2 ^ 1 := by split <;> omega
      have h := bit_of_slice_add (if m % 2 == 1 then x % 2 else 0) (m / 2 &&& x / 2) 1 hlo (j + 1)
      have h1 : ((if m % 2 == 1 then x % 2 else 0) + 2 * (m / 2 &&& x / 2)).testBit (j + 1) =
          (m / 2 &&& x / 2).testBit j := by
        simpa only [Nat.pow_one, Nat.mul_comm _ 2, show ¬(j + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel] using h
      rw [h1, Nat.testBit_and, Nat.testBit_and,
          show m / 2 = m / 2 ^ 1 by rfl, show x / 2 = x / 2 ^ 1 by rfl,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem xorNat_eq : ∀ d a b, a < 2 ^ d → b < 2 ^ d → xorNat d a b = a ^^^ b
  | 0, a, b, ha, hb => by
    have h1 : a = 0 := by omega
    have h2 : b = 0 := by omega
    subst h1; subst h2; simp [xorNat]
  | d + 1, a, b, ha, hb => by
    have ha' : a / 2 < 2 ^ d := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ d := by rw [Nat.pow_succ] at hb; omega
    rw [xorNat, xorNat_eq d (a / 2) (b / 2) ha' hb']
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2]
      simp only [Nat.pow_zero, Nat.div_one]
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp [h1, h2]
    | succ j =>
      have hlo : (if a % 2 == b % 2 then 0 else 1) < 2 ^ 1 := by split <;> omega
      have h := bit_of_slice_add (if a % 2 == b % 2 then 0 else 1) (a / 2 ^^^ b / 2) 1 hlo (j + 1)
      have h1 : ((if a % 2 == b % 2 then 0 else 1) + 2 * (a / 2 ^^^ b / 2)).testBit (j + 1) =
          (a / 2 ^^^ b / 2).testBit j := by
        simpa only [Nat.pow_one, Nat.mul_comm _ 2, show ¬(j + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel] using h
      rw [h1, Nat.testBit_xor, Nat.testBit_xor,
          show a / 2 = a / 2 ^ 1 by rfl, show b / 2 = b / 2 ^ 1 by rfl,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem xorAndNat_eq : ∀ d c m x, c < 2 ^ d → m < 2 ^ d → xorAndNat d c m x = c ^^^ (m &&& x)
  | 0, c, m, x, hc, hm => by
    have h1 : c = 0 := by omega
    have h2 : m = 0 := by omega
    subst h1; subst h2; simp [xorAndNat]
  | d + 1, c, m, x, hc, hm => by
    have hc' : c / 2 < 2 ^ d := by rw [Nat.pow_succ] at hc; omega
    have hm' : m / 2 < 2 ^ d := by rw [Nat.pow_succ] at hm; omega
    rw [xorAndNat, xorAndNat_eq d (c / 2) (m / 2) (x / 2) hc' hm']
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_and, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2]
      simp only [Nat.pow_zero, Nat.div_one]
      have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hc2 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rcases hx2 with h3 | h3 <;> simp [h1, h2, h3]
    | succ j =>
      have hlo : (if c % 2 == (if m % 2 == 1 then x % 2 else 0) then 0 else 1) < 2 ^ 1 := by
        split <;> (split <;> omega)
      have h := bit_of_slice_add (if c % 2 == (if m % 2 == 1 then x % 2 else 0) then 0 else 1) (c / 2 ^^^ (m / 2 &&& x / 2)) 1 hlo (j + 1)
      have h1 : ((if c % 2 == (if m % 2 == 1 then x % 2 else 0) then 0 else 1) + 2 * (c / 2 ^^^ (m / 2 &&& x / 2))).testBit (j + 1) =
          (c / 2 ^^^ (m / 2 &&& x / 2)).testBit j := by
        simpa only [Nat.pow_one, Nat.mul_comm _ 2, show ¬(j + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel] using h
      rw [h1, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and,
          show c / 2 = c / 2 ^ 1 by rfl, show m / 2 = m / 2 ^ 1 by rfl, show x / 2 = x / 2 ^ 1 by rfl,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem nat_and_lt_pow2 (a b d : Nat) (ha : a < 2 ^ d) : a &&& b < 2 ^ d := by
  rw [← andNat_eq d a b ha]; exact andNat_lt d a b

private theorem nat_xor_lt_pow2 (a b d : Nat) (ha : a < 2 ^ d) (hb : b < 2 ^ d) : a ^^^ b < 2 ^ d := by
  rw [← xorNat_eq d a b ha hb]; exact xorNat_lt d a b

private theorem valid0Nat_iff (w0 : Nat) :
    valid0Nat w0 = true ↔
      w0 &&& 0xaa8 = 0 ∧ ((0xe1e + 4096 - w0) % 4096) &&& 0x040 = 0 := by
  rw [valid0Nat, andNat_eq 12 0xaa8 _ (by decide), andNat_eq 12 0x040 _ (by decide),
      Nat.and_comm 0xaa8, Nat.and_comm 0x040]
  simp only [Bool.and_eq_true, beq_iff_eq]

private theorem valid1Nat_iff (w1 : Nat) :
    valid1Nat w1 = true ↔
      w1 &&& 0x044 = 0x044 ∧ ((0x070 + 1024 - w1) % 1024) &&& 0x17e = 0x12c := by
  rw [valid1Nat, andNat_eq 10 0x044 _ (by decide), andNat_eq 10 0x17e _ (by decide),
      Nat.and_comm 0x044, Nat.and_comm 0x17e]
  simp only [Bool.and_eq_true, beq_iff_eq]

private theorem valid2Nat_iff (w2 : Nat) :
    valid2Nat w2 = true ↔
      w2 &&& 0x050 = 0x050 ∧ ((0x08c + 1024 - w2 - 1) % 1024) &&& 0x044 = 0 := by
  rw [valid2Nat, andNat_eq 10 0x050 _ (by decide), andNat_eq 10 0x044 _ (by decide),
      Nat.and_comm 0x050, Nat.and_comm 0x044]
  simp only [Bool.and_eq_true, beq_iff_eq]

private theorem kp0Shift_eq (w0 : Nat) :
    kp0Shift w0 =
      4096 + 0xe67 + (0xf9f &&& ((0xff8 + 4096 - w0) % 4096)) -
        (0x100 ^^^ (0xebf &&& ((0xe1e + 4096 - w0) % 4096))) := by
  rw [kp0Shift,
      andNat_eq 12 0xf9f _ (by decide),
      xorAndNat_eq 12 0x100 0xebf _ (by decide) (by decide)]

private theorem kp1Shift_eq (w1 : Nat) :
    kp1Shift w1 =
      1024 + 0x2b3 + (0x3eb &&& ((0x281 + 1024 - w1) % 1024)) -
        (0x108 ^^^ (0x2c0 &&& ((0x070 + 1024 - w1) % 1024))) := by
  rw [kp1Shift,
      andNat_eq 10 0x3eb _ (by decide),
      xorAndNat_eq 10 0x108 0x2c0 _ (by decide) (by decide)]

private theorem kp2Val_eq (ba22 w2 : Nat) :
    kp2Val ba22 w2 =
      (1024 + 0x202 + (0x058 ^^^ (0x327 &&& ((0x2c4 + 1024 - w2 - ba22) % 1024))) + ba22 -
        (0x24a ^^^ (0x134 &&& ((0x08c + 1024 - w2 - 1) % 1024)))) % 1024 := by
  rw [kp2Val,
      xorAndNat_eq 10 0x058 0x327 _ (by decide) (by decide),
      xorAndNat_eq 10 0x24a 0x134 _ (by decide) (by decide)]

private theorem packW0_lt (u : Nat) : packW0 u < 2 ^ 12 :=
  Nat.lt_of_lt_of_le (slice_add_lt _ _ 4 7 (mod_lt_pow2 _ 3 4 (by decide))
    (slice_add_lt _ _ 2 5 (mod_lt_pow2 _ 1 2 (by decide))
      (slice_add_lt _ _ 2 3 (mod_lt_pow2 _ 1 2 (by decide))
        (slice_add_lt _ _ 2 1 (mod_lt_pow2 _ 1 2 (by decide)) (Nat.mod_lt _ (by decide)))))) (by decide)

private theorem unpackW0_lt (w0 : Nat) : unpackW0 w0 < 128 :=
  slice_add_lt _ _ 3 4 (mod_lt_pow2 _ 3 3 (by decide))
    (slice_add_lt _ _ 1 3 (mod_lt_pow2 _ 1 1 (by decide))
      (slice_add_lt _ _ 1 2 (mod_lt_pow2 _ 1 1 (by decide))
        (slice_add_lt _ _ 1 1 (mod_lt_pow2 _ 1 1 (by decide)) (Nat.mod_lt _ (by decide)))))

private theorem packW1_lt (u : Nat) : packW1 u < 2 ^ 10 :=
  slice_add_lt _ _ 2 8 (mod_lt_pow2 _ 2 2 (by decide))
    (slice_add_lt _ _ 1 7 (by decide)
      (slice_add_lt _ _ 3 4 (mod_lt_pow2 _ 3 3 (by decide))
        (slice_add_lt _ _ 1 3 (by decide) (Nat.mod_lt _ (by decide)))))

private theorem unpackW1_lt (w1 : Nat) : unpackW1 w1 < 256 :=
  slice_add_lt _ _ 2 6 (mod_lt_pow2 _ 2 2 (by decide))
    (slice_add_lt _ _ 3 3 (mod_lt_pow2 _ 3 3 (by decide)) (Nat.mod_lt _ (by decide)))

private theorem packW2_lt (u : Nat) : packW2 u < 2 ^ 10 :=
  slice_add_lt _ _ 4 6 (mod_lt_pow2 _ 4 4 (by decide))
    (slice_add_lt _ _ 1 5 (by decide)
      (slice_add_lt _ _ 1 4 (mod_lt_pow2 _ 1 1 (by decide))
        (slice_add_lt _ _ 1 3 (by decide) (Nat.mod_lt _ (by decide)))))

private theorem unpackW2_lt (w2 : Nat) : unpackW2 w2 < 256 :=
  slice_add_lt _ _ 4 4 (mod_lt_pow2 _ 4 4 (by decide))
    (slice_add_lt _ _ 1 3 (mod_lt_pow2 _ 1 1 (by decide)) (Nat.mod_lt _ (by decide)))

private theorem packW0_surj (w0 : Nat) (hw : w0 < 4096) (hand : w0 &&& 0xaa8 = 0) :
    unpackW0 w0 < 128 ∧ packW0 (unpackW0 w0) = w0 := by
  refine ⟨unpackW0_lt w0, ?_⟩
  have hz : ∀ j, (0xaa8 : Nat).testBit j = true → w0.testBit j = false := by
    intro j hj; have h := congrArg (·.testBit j) hand; rw [Nat.testBit_and, hj, Bool.and_true, Nat.zero_testBit] at h; exact h
  have h3 := hz 3 (by decide); have h5 := hz 5 (by decide); have h7 := hz 7 (by decide)
  have h9 := hz 9 (by decide); have h11 := hz 11 (by decide)
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 12
  · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
              k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [packW0, unpackW0, bit_of_mod_add, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
                 Nat.le_refl, show (3 : Nat) ≤ 4 by decide, show (1 : Nat) ≤ 2 by decide,
                 Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, decide_true, decide_false,
                 Bool.true_and, Bool.false_and, h3, h5, h7, h9, h11])
  · rw [nat_testBit_lt_of_ge _ 12 k (packW0_lt _) (by omega), nat_testBit_lt_of_ge w0 12 k hw (by omega)]

private theorem packW1_surj (w1 : Nat) (hw : w1 < 1024) (hand : w1 &&& 0x044 = 0x044) :
    unpackW1 w1 < 256 ∧ packW1 (unpackW1 w1) = w1 := by
  refine ⟨unpackW1_lt w1, ?_⟩
  have ho : ∀ j, (0x044 : Nat).testBit j = true → w1.testBit j = true := by
    intro j hj; have h := congrArg (·.testBit j) hand; rw [Nat.testBit_and, hj, Bool.and_true] at h; exact h
  have h2 := ho 2 (by decide); have h6 := ho 6 (by decide)
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 10
  · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [packW1, unpackW1, bit_of_mod_add, bit_of_const_add, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
                 Nat.le_refl, show (1 : Nat) < 2 ^ 1 by decide,
                 Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, decide_true,
                 Bool.true_and, h2, h6];
      try decide)
  · rw [nat_testBit_lt_of_ge _ 10 k (packW1_lt _) (by omega), nat_testBit_lt_of_ge w1 10 k hw (by omega)]

private theorem packW2_surj (w2 : Nat) (hw : w2 < 1024) (hand : w2 &&& 0x050 = 0x050) :
    unpackW2 w2 < 256 ∧ packW2 (unpackW2 w2) = w2 := by
  refine ⟨unpackW2_lt w2, ?_⟩
  have ho : ∀ j, (0x050 : Nat).testBit j = true → w2.testBit j = true := by
    intro j hj; have h := congrArg (·.testBit j) hand; rw [Nat.testBit_and, hj, Bool.and_true] at h; exact h
  have h4 := ho 4 (by decide); have h6 := ho 6 (by decide)
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 10
  · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [packW2, unpackW2, bit_of_mod_add, bit_of_const_add, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
                 Nat.le_refl, show (1 : Nat) < 2 ^ 1 by decide,
                 Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, decide_true,
                 Bool.true_and, h4, h6];
      try decide)
  · rw [nat_testBit_lt_of_ge _ 10 k (packW2_lt _) (by omega), nat_testBit_lt_of_ge w2 10 k hw (by omega)]

private theorem ite_eq_pair {a b x y : Nat} (hxy : x ≠ y)
    (h : a = if b = x then y else x) : (b = x → a = y) ∧ (b = y → a = x) := by
  constructor
  · intro hb; rw [hb] at h; simpa using h
  · intro hb; rw [hb] at h
    have hne : ¬(y = x) := fun he => hxy he.symm
    simpa [hne] using h

private theorem check0_spec (w0 : Nat) (hw : w0 < 4096) (hv : valid0Nat w0 = true) :
    w0 ≤ 0xe1e ∧ w0 ≤ 0xff8 ∧
    (kp0Shift w0 = 4096 + 0xee1 ∨ kp0Shift w0 = 4096 + 0xfe1) ∧
    valid0Nat (w0 ^^^ 0x100) = true ∧
    (kp0Shift w0 = 4096 + 0xee1 → kp0Shift (w0 ^^^ 0x100) = 4096 + 0xfe1) ∧
    (kp0Shift w0 = 4096 + 0xfe1 → kp0Shift (w0 ^^^ 0x100) = 4096 + 0xee1) := by
  obtain ⟨hu0, hpu0⟩ := packW0_surj w0 hw ((valid0Nat_iff w0).mp hv).1
  have hck := allBelowPow2_spec 7 0 check0 chunk0_all_ok (unpackW0 w0) (Nat.zero_le _) hu0
  unfold check0 at hck; dsimp only at hck
  rw [hpu0, hv] at hck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hck
  rw [xorNat_eq 12 w0 0x100 hw (by decide)] at hck
  have hpair := ite_eq_pair (show 4096 + 0xee1 ≠ 4096 + 0xfe1 by decide) hck.2
  refine ⟨?_, ?_, hck.1.1.2, hck.1.2, hpair.1, hpair.2⟩
  · have h := hck.1.1.1.1; unfold brE7_12 at h; split at h <;> omega
  · have h := hck.1.1.1.2; unfold brA3_12 at h; split at h <;> omega

private theorem check1_spec (w1 : Nat) (hw : w1 < 1024) (hv : valid1Nat w1 = true) :
    0x070 < w1 ∧
    kp1Shift w1 = (if brA3_22 w1 = 0 then 1024 + 0x0d4 else 1024 + 0x0d4 + 1024) := by
  obtain ⟨hu1, hpu1⟩ := packW1_surj w1 hw ((valid1Nat_iff w1).mp hv).1
  have hck := allBelowPow2_spec 8 0 check1 chunk1_all_ok (unpackW1 w1) (Nat.zero_le _) hu1
  unfold check1 at hck; dsimp only at hck
  rw [hpu1, hv] at hck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hck
  refine ⟨?_, hck.2⟩
  · have h := hck.1; unfold brE7_22 at h; split at h <;> omega

private theorem check2_spec (w2 : Nat) (hw : w2 < 1024) (hv : valid2Nat w2 = true) :
    isGoodKp2 (kp2Val 0 w2) = true ∧ isGoodKp2 (kp2Val 1 w2) = true := by
  obtain ⟨hu2, hpu2⟩ := packW2_surj w2 hw ((valid2Nat_iff w2).mp hv).1
  have hck := allBelowPow2_spec 8 0 check2 chunk2_all_ok (unpackW2 w2) (Nat.zero_le _) hu2
  unfold check2 at hck; dsimp only at hck
  rw [hpu2, hv] at hck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
  exact hck

private theorem and_mod_pow2 (a b k : Nat) : (a &&& b) % 2^k = (a % 2^k) &&& (b % 2^k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_mod_two_pow, Nat.testBit_and]
  by_cases hi : i < k <;> simp [hi]

private theorem and_div_pow2 (a b k : Nat) : (a &&& b) / 2^k = (a / 2^k) &&& (b / 2^k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two_pow, Nat.testBit_and]

private theorem xor_mod_pow2 (a b k : Nat) : (a ^^^ b) % 2^k = (a % 2^k) ^^^ (b % 2^k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases hi : i < k <;> simp [hi]

private theorem xor_div_pow2 (a b k : Nat) : (a ^^^ b) / 2^k = (a / 2^k) ^^^ (b / 2^k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two_pow, Nat.testBit_xor]

private theorem sub_chunk_decomp (C w : Nat) (hC : C < 2^32) (hw : w < 2^32)
    (h0 : w % 4096 ≤ C % 4096) :
    ((2^32 + C - w) % 2^32) % 4096 = (C % 4096 + 4096 - w % 4096) % 4096 ∧
    (((2^32 + C - w) % 2^32) / 4096) % 1024 = ((C / 4096) % 1024 + 1024 - (w / 4096) % 1024) % 1024 ∧
    ((2^32 + C - w) % 2^32) / 4194304 = (C / 4194304 + 1024 - w / 4194304 - (if (C / 4096) % 1024 < (w / 4096) % 1024 then 1 else 0)) % 1024 := by
  let c0 := C % 4096; let c1 := (C / 4096) % 1024; let c2 := C / 4194304
  let w0 := w % 4096; let w1 := (w / 4096) % 1024; let w2 := w / 4194304
  have hc0 : c0 < 4096 := Nat.mod_lt _ (by omega)
  have hc1 : c1 < 1024 := Nat.mod_lt _ (by omega)
  have hc2 : c2 < 1024 := by omega
  have hw0 : w0 < 4096 := Nat.mod_lt _ (by omega)
  have hw1 : w1 < 1024 := Nat.mod_lt _ (by omega)
  have hw2 : w2 < 1024 := by omega
  have hCeq : C = c0 + 4096 * c1 + 4194304 * c2 := by omega
  have hweq : w = w0 + 4096 * w1 + 4194304 * w2 := by omega
  have hpack : ∀ d0 d1 d2 : Nat, d0 < 4096 → d1 < 1024 → d2 < 1024 →
      (d0 + 4096 * d1 + 4194304 * d2) % 4096 = d0 ∧
      ((d0 + 4096 * d1 + 4194304 * d2) / 4096) % 1024 = d1 ∧
      (d0 + 4096 * d1 + 4194304 * d2) / 4194304 = d2 := by
    intro d0 d1 d2 h0' h1' h2'; refine ⟨by omega, by omega, by omega⟩
  change ((2^32 + C - w) % 2^32) % 4096 = (c0 + 4096 - w0) % 4096 ∧
         (((2^32 + C - w) % 2^32) / 4096) % 1024 = (c1 + 1024 - w1) % 1024 ∧
         ((2^32 + C - w) % 2^32) / 4194304 = (c2 + 1024 - w2 - (if c1 < w1 then 1 else 0)) % 1024
  by_cases hb1 : c1 < w1
  · by_cases hb2 : c2 < w2 + 1
    · have hd : (2^32 + C - w) % 2^32 = (c0 - w0) + 4096 * (c1 + 1024 - w1) + 4194304 * (c2 + 1024 - w2 - 1) := by omega
      have hp := hpack (c0 - w0) (c1 + 1024 - w1) (c2 + 1024 - w2 - 1) (by omega) (by omega) (by omega)
      rw [hd, hp.1, hp.2.1, hp.2.2]; simp only [hb1, ↓reduceIte]; refine ⟨by omega, by omega, by omega⟩
    · have hd : (2^32 + C - w) % 2^32 = (c0 - w0) + 4096 * (c1 + 1024 - w1) + 4194304 * (c2 - w2 - 1) := by omega
      have hp := hpack (c0 - w0) (c1 + 1024 - w1) (c2 - w2 - 1) (by omega) (by omega) (by omega)
      rw [hd, hp.1, hp.2.1, hp.2.2]; simp only [hb1, ↓reduceIte]; refine ⟨by omega, by omega, by omega⟩
  · by_cases hb2 : c2 < w2
    · have hd : (2^32 + C - w) % 2^32 = (c0 - w0) + 4096 * (c1 - w1) + 4194304 * (c2 + 1024 - w2) := by omega
      have hp := hpack (c0 - w0) (c1 - w1) (c2 + 1024 - w2) (by omega) (by omega) (by omega)
      rw [hd, hp.1, hp.2.1, hp.2.2]; simp only [hb1, ↓reduceIte]; refine ⟨by omega, by omega, by omega⟩
    · have hd : (2^32 + C - w) % 2^32 = (c0 - w0) + 4096 * (c1 - w1) + 4194304 * (c2 - w2) := by omega
      have hp := hpack (c0 - w0) (c1 - w1) (c2 - w2) (by omega) (by omega) (by omega)
      rw [hd, hp.1, hp.2.1, hp.2.2]; simp only [hb1, ↓reduceIte]; refine ⟨by omega, by omega, by omega⟩

private theorem maj_chunk_decomp (A B X : Nat) :
    majN A B X =
      majN (A % 4096) (B % 4096) (X % 4096)
      + 4096 * majN ((A / 4096) % 1024) ((B / 4096) % 1024) ((X / 4096) % 1024)
      + 4194304 * majN (A / 4194304) (B / 4194304) (X / 4194304) := by
  have h1 : majN A B X = majN A B X % 4096 + 4096 * ((majN A B X / 4096) % 1024) + 4194304 * (majN A B X / 4194304) := by
    omega
  have hm0 : majN A B X % 4096 = majN (A % 4096) (B % 4096) (X % 4096) := by
    simp only [majN]
    rw [show (4096 : Nat) = 2^12 by rfl, xor_mod_pow2, xor_mod_pow2, and_mod_pow2, and_mod_pow2, and_mod_pow2]
  have hm1 : (majN A B X / 4096) % 1024 = majN ((A / 4096) % 1024) ((B / 4096) % 1024) ((X / 4096) % 1024) := by
    simp only [majN]
    rw [show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl,
        xor_div_pow2, xor_div_pow2, and_div_pow2, and_div_pow2, and_div_pow2,
        xor_mod_pow2, xor_mod_pow2, and_mod_pow2, and_mod_pow2, and_mod_pow2]
  have hm2 : majN A B X / 4194304 = majN (A / 4194304) (B / 4194304) (X / 4194304) := by
    simp only [majN]
    rw [show (4194304 : Nat) = 2^22 by rfl, xor_div_pow2, xor_div_pow2, and_div_pow2, and_div_pow2, and_div_pow2]
  rw [h1, hm0, hm1, hm2]

private theorem ch_chunk_decomp (E F X : Nat) :
    chN E F X 0xffffffff =
      chN (E % 4096) (F % 4096) (X % 4096) 0xfff
      + 4096 * chN ((E / 4096) % 1024) ((F / 4096) % 1024) ((X / 4096) % 1024) 0x3ff
      + 4194304 * chN (E / 4194304) (F / 4194304) (X / 4194304) 0x3ff := by
  have h1 : chN E F X 0xffffffff =
      chN E F X 0xffffffff % 4096
      + 4096 * ((chN E F X 0xffffffff / 4096) % 1024)
      + 4194304 * (chN E F X 0xffffffff / 4194304) := by omega
  have hc0 : chN E F X 0xffffffff % 4096 = chN (E % 4096) (F % 4096) (X % 4096) 0xfff := by
    simp only [chN]
    rw [show (4096 : Nat) = 2^12 by rfl, xor_mod_pow2, and_mod_pow2, and_mod_pow2, xor_mod_pow2]
  have hc1 : (chN E F X 0xffffffff / 4096) % 1024 =
      chN ((E / 4096) % 1024) ((F / 4096) % 1024) ((X / 4096) % 1024) 0x3ff := by
    simp only [chN]
    rw [show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl,
        xor_div_pow2, and_div_pow2, and_div_pow2, xor_div_pow2,
        xor_mod_pow2, and_mod_pow2, and_mod_pow2, xor_mod_pow2]
  have hc2 : chN E F X 0xffffffff / 4194304 =
      chN (E / 4194304) (F / 4194304) (X / 4194304) 0x3ff := by
    simp only [chN]
    rw [show (4194304 : Nat) = 2^22 by rfl, xor_div_pow2, and_div_pow2, and_div_pow2, xor_div_pow2]
  rw [h1, hc0, hc1, hc2]

private theorem bv32_add_sub_toNat (a b c : BitVec 32) :
    (a + b - c).toNat = (2^32 + a.toNat + b.toNat - c.toNat) % 2^32 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; omega

private theorem bv32_sub_toNat (a b : BitVec 32) :
    (a - b).toNat = (2^32 + a.toNat - b.toNat) % 2^32 := by
  rw [BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt; omega

private theorem bv32_not_toNat (x : BitVec 32) : (~~~x).toNat = 0xffffffff ^^^ x.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 32
  · simp only [BitVec.testBit_toNat, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
               Nat.testBit_xor, show (0xffffffff : Nat) = 2 ^ 32 - 1 by rfl,
               Nat.testBit_two_pow_sub_one, Bool.true_xor]
  · have hge : 32 ≤ i := by omega
    rw [nat_testBit_lt_of_ge _ 32 i (~~~x).isLt hge, Nat.testBit_xor,
        nat_testBit_lt_of_ge 0xffffffff 32 i (by decide) hge,
        nat_testBit_lt_of_ge x.toNat 32 i x.isLt hge]; rfl

private theorem kpOf_toNat_eq (w : BitVec 32) :
    (kpOf w).toNat =
      (2^32 + 0x80ab3e67
        + majN 0x1fea9e05 0xd614219a ((2^32 + 0xb1281ff8 - w.toNat) % 2^32)
        - chN 0xb2d3f140 0xd2b083b0 ((2^32 + 0x23070e1e - w.toNat) % 2^32) 0xffffffff) % 2^32 := by
  have hc := constants_exact
  have hCD : C_DELTA.toNat = 0x80ab3e67 := congrArg BitVec.toNat hc.2.2.2
  have hCA : CA3_BASE.toNat = 0xb1281ff8 := congrArg BitVec.toNat hc.2.2.1
  have hCW : C_W11.toNat = 0x23070e1e := congrArg BitVec.toNat hc.1
  have hA5 : A5.toNat = 0x1fea9e05 := rfl
  have hA4 : A4.toNat = 0xd614219a := rfl
  have hE9 : E9.toNat = 0xb2d3f140 := rfl
  have hE8 : E8.toNat = 0xd2b083b0 := rfl
  have hmaj : ∀ x : BitVec 32, (maj32 A5 A4 x).toNat = majN 0x1fea9e05 0xd614219a x.toNat := by
    intro x
    rw [maj32, majN, BitVec.toNat_xor, BitVec.toNat_xor,
        BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and, hA5, hA4]
  have hch : ∀ x : BitVec 32, (ch32 E9 E8 x).toNat = chN 0xb2d3f140 0xd2b083b0 x.toNat 0xffffffff := by
    intro x
    rw [ch32, chN, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_and, bv32_not_toNat, hE9, hE8]
  rw [kpOf, bv32_add_sub_toNat, hCD, hmaj, hch, bv32_sub_toNat, bv32_sub_toNat, hCA, hCW]

theorem validW11_iff_chunks (w : BitVec 32) :
    ValidW11 w = true ↔
      valid0Nat (w.toNat % 4096) = true ∧
      valid1Nat ((w.toNat / 4096) % 1024) = true ∧
      valid2Nat (w.toNat / 4194304) = true := by
  have hw := w.isLt
  have hCW : (C_W11 - w).toNat = (2^32 + 0x23070e1e - w.toNat) % 2^32 := by
    rw [bv32_sub_toNat, congrArg BitVec.toNat constants_exact.1]; rfl
  have hxm0 : xm_w11.toNat % 4096 = 0xaa8 := rfl
  have hxm1 : (xm_w11.toNat / 4096) % 1024 = 0x044 := rfl
  have hxm2 : xm_w11.toNat / 4194304 = 0x050 := rfl
  have hzc0 : zc_ones.toNat % 4096 = 0 := rfl
  have hzc1 : (zc_ones.toNat / 4096) % 1024 = 0x044 := rfl
  have hzc2 : zc_ones.toNat / 4194304 = 0x050 := rfl
  have hxe0 : xE9.toNat % 4096 = 0x040 := rfl
  have hxe1 : (xE9.toNat / 4096) % 1024 = 0x17e := rfl
  have hxe2 : xE9.toNat / 4194304 = 0x044 := rfl
  have he70 : e7_fix.toNat % 4096 = 0 := rfl
  have he71 : (e7_fix.toNat / 4096) % 1024 = 0x12c := rfl
  have he72 : e7_fix.toNat / 4194304 = 0 := rfl
  have hmask_iff : ((w &&& xm_w11) == zc_ones) = true ↔
      (w.toNat % 4096) &&& 0xaa8 = 0 ∧
      ((w.toNat / 4096) % 1024) &&& 0x044 = 0x044 ∧
      (w.toNat / 4194304) &&& 0x050 = 0x050 := by
    constructor
    · intro h
      have heq : (w &&& xm_w11).toNat = zc_ones.toNat := congrArg BitVec.toNat (eq_of_beq h)
      rw [BitVec.toNat_and] at heq
      have h0 : (w.toNat &&& xm_w11.toNat) % 4096 = zc_ones.toNat % 4096 := by rw [heq]
      have h1 : ((w.toNat &&& xm_w11.toNat) / 4096) % 1024 = (zc_ones.toNat / 4096) % 1024 := by rw [heq]
      have h2 : (w.toNat &&& xm_w11.toNat) / 4194304 = zc_ones.toNat / 4194304 := by rw [heq]
      rw [show (4096 : Nat) = 2^12 by rfl, and_mod_pow2, hxm0, hzc0] at h0
      rw [show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl, and_div_pow2, and_mod_pow2, hxm1, hzc1] at h1
      rw [show (4194304 : Nat) = 2^22 by rfl, and_div_pow2, hxm2, hzc2] at h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      have htot : (w &&& xm_w11).toNat = zc_ones.toNat := by
        rw [BitVec.toNat_and]
        have hs : (w.toNat &&& xm_w11.toNat) =
            (w.toNat &&& xm_w11.toNat) % 4096 +
            4096 * (((w.toNat &&& xm_w11.toNat) / 4096) % 1024) +
            4194304 * ((w.toNat &&& xm_w11.toNat) / 4194304) := by omega
        rw [hs, show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl, show (4194304 : Nat) = 2^22 by rfl,
            and_div_pow2, and_div_pow2, and_mod_pow2, and_mod_pow2, hxm0, hxm1, hxm2, h0, h1, h2]; rfl
      simp [BitVec.eq_of_toNat_eq htot]
  constructor
  · intro hv
    simp only [ValidW11, Bool.and_eq_true] at hv
    obtain ⟨hm0, hm1, hm2⟩ := hmask_iff.mp hv.1
    have heqE : ((C_W11 - w) &&& xE9).toNat = e7_fix.toNat := congrArg BitVec.toNat (eq_of_beq hv.2)
    rw [BitVec.toNat_and, hCW] at heqE
    have he0 : (((2^32 + 0x23070e1e - w.toNat) % 2^32) % 4096) &&& 0x040 = 0 := by
      have h := congrArg (· % 4096) heqE
      rw [show (4096 : Nat) = 2^12 by rfl, and_mod_pow2, hxe0, he70] at h; exact h
    have h0_lo : ((2^32 + 0x23070e1e - w.toNat) % 2^32) % 4096 = (0xe1e + 4096 - w.toNat % 4096) % 4096 := by omega
    rw [h0_lo] at he0
    have hv0 : valid0Nat (w.toNat % 4096) = true := (valid0Nat_iff _).mpr ⟨hm0, he0⟩
    have hbr0 : w.toNat % 4096 ≤ 0xe1e := (check0_spec _ (by omega) hv0).1
    have hsub := sub_chunk_decomp 0x23070e1e w.toNat (by omega) hw hbr0
    have he1 : ((((2^32 + 0x23070e1e - w.toNat) % 2^32) / 4096) % 1024) &&& 0x17e = 0x12c := by
      have h := congrArg (fun x => (x / 4096) % 1024) heqE
      rw [show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl, and_div_pow2, and_mod_pow2, hxe1, he71] at h; exact h
    rw [hsub.2.1] at he1
    have hv1 : valid1Nat ((w.toNat / 4096) % 1024) = true := (valid1Nat_iff _).mpr ⟨hm1, he1⟩
    have hbr1 : 0x070 < (w.toNat / 4096) % 1024 := (check1_spec _ (by omega) hv1).1
    have he2 : (((2^32 + 0x23070e1e - w.toNat) % 2^32) / 4194304) &&& 0x044 = 0 := by
      have h := congrArg (· / 4194304) heqE
      rw [show (4194304 : Nat) = 2^22 by rfl, and_div_pow2, hxe2, he72] at h; exact h
    have h2s : (2^32 + 0x23070e1e - w.toNat) % 2^32 / 4194304 = (0x08c + 1024 - w.toNat / 4194304 - 1) % 1024 := by
      simpa [hbr1] using hsub.2.2
    rw [h2s] at he2
    have hv2 : valid2Nat (w.toNat / 4194304) = true := (valid2Nat_iff _).mpr ⟨hm2, he2⟩
    exact ⟨hv0, hv1, hv2⟩
  · rintro ⟨hv0, hv1, hv2⟩
    obtain ⟨hm0, he0⟩ := (valid0Nat_iff _).mp hv0
    obtain ⟨hm1, he1⟩ := (valid1Nat_iff _).mp hv1
    obtain ⟨hm2, he2⟩ := (valid2Nat_iff _).mp hv2
    have hmask := hmask_iff.mpr ⟨hm0, hm1, hm2⟩
    have hbr0 : w.toNat % 4096 ≤ 0xe1e := (check0_spec _ (by omega) hv0).1
    have hbr1 : 0x070 < (w.toNat / 4096) % 1024 := (check1_spec _ (by omega) hv1).1
    have hsub := sub_chunk_decomp 0x23070e1e w.toNat (by omega) hw hbr0
    have htot : ((C_W11 - w) &&& xE9).toNat = e7_fix.toNat := by
      rw [BitVec.toNat_and, hCW]
      let d := (2^32 + 0x23070e1e - w.toNat) % 2^32
      have hs : d &&& xE9.toNat =
          (d &&& xE9.toNat) % 4096 + 4096 * (((d &&& xE9.toNat) / 4096) % 1024) + 4194304 * ((d &&& xE9.toNat) / 4194304) := by omega
      rw [hs, show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl, show (4194304 : Nat) = 2^22 by rfl,
          and_div_pow2, and_div_pow2, and_mod_pow2, and_mod_pow2, hxe0, hxe1, hxe2,
          hsub.1, hsub.2.1, show d / 4194304 = (0x08c + 1024 - w.toNat / 4194304 - 1) % 1024 by simpa [hbr1] using hsub.2.2,
          he0, he1, he2]; rfl
    simp [ValidW11, hmask, BitVec.eq_of_toNat_eq htot]

/-- Master Universal Formula for `86c0f3e0` (`E8-SUPER #2` front end):
    For EVERY `w : BitVec 32` satisfying `ValidW11 w = true`, `kpOf w` is EXACTLY
    one of ONLY 16 values `0x004d4ee1 + c31 * 2^31 + k * 2^22 + b8 * 2^8`! -/
theorem e8hyper_universal_kp_16_values (w : BitVec 32) (hv : ValidW11 w = true) :
    (kpOf w).toNat =
      (kp0Shift (w.toNat % 4096) - 4096)
      + 4096 * 0x0d4
      + 4194304 * kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304) ∧
    (kp0Shift (w.toNat % 4096) = 4096 + 0xee1 ∨ kp0Shift (w.toNat % 4096) = 4096 + 0xfe1) ∧
    isGoodKp2 (kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304)) = true := by
  have hw := w.isLt
  obtain ⟨hv0, hv1, hv2⟩ := (validW11_iff_chunks w).mp hv
  obtain ⟨hbrE0, hbrA0, hkp0_cases, _, _, _⟩ := check0_spec _ (by omega) hv0
  obtain ⟨hbrE1, hkp1_eq⟩ := check1_spec _ (by omega) hv1
  obtain ⟨hck2_0, hck2_1⟩ := check2_spec _ (by omega) hv2
  have hkp2_ok : isGoodKp2 (kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304)) = true := by
    unfold brA3_22; split
    · exact hck2_1
    · exact hck2_0
  refine ⟨?_, hkp0_cases, hkp2_ok⟩
  rw [kpOf_toNat_eq]
  let e7n := (2^32 + 0x23070e1e - w.toNat) % 2^32
  let a3n := (2^32 + 0xb1281ff8 - w.toNat) % 2^32
  have hsubE := sub_chunk_decomp 0x23070e1e w.toNat (by omega) hw hbrE0
  have hsubA := sub_chunk_decomp 0xb1281ff8 w.toNat (by omega) hw hbrA0
  rw [maj_chunk_decomp 0x1fea9e05 0xd614219a a3n]
  rw [ch_chunk_decomp 0xb2d3f140 0xd2b083b0 e7n]
  have ha2_eq : a3n / 4194304 = (0x2c4 + 1024 - w.toNat / 4194304 - brA3_22 ((w.toNat / 4096) % 1024)) % 1024 := by
    rw [hsubA.2.2]; rfl
  rw [hsubE.1, hsubE.2.1, show e7n / 4194304 = (0x08c + 1024 - w.toNat / 4194304 - 1) % 1024 by simpa [hbrE1] using hsubE.2.2]
  rw [hsubA.1, hsubA.2.1, ha2_eq]
  -- Evaluate the 12 small 10/12-bit constant masks via pure-GMP andNat/xorNat (ZERO Nat.bitwise in kernel!):
  have c_m0a : 0x1fea9e05 % 4096 &&& 0xd614219a % 4096 = 0 := by rw [← andNat_eq 12 _ _ (by decide)]; rfl
  have c_m0x : 0x1fea9e05 % 4096 ^^^ 0xd614219a % 4096 = 0xf9f := by rw [← xorNat_eq 12 _ _ (by decide) (by decide)]; rfl
  have c_m1a : (0x1fea9e05 / 4096) % 1024 &&& (0xd614219a / 4096) % 1024 = 0 := by rw [← andNat_eq 10 _ _ (by decide)]; rfl
  have c_m1x : (0x1fea9e05 / 4096) % 1024 ^^^ (0xd614219a / 4096) % 1024 = 0x3eb := by rw [← xorNat_eq 10 _ _ (by decide) (by decide)]; rfl
  have c_m2a : 0x1fea9e05 / 4194304 &&& 0xd614219a / 4194304 = 0x058 := by rw [← andNat_eq 10 _ _ (by decide)]; rfl
  have c_m2x : 0x1fea9e05 / 4194304 ^^^ 0xd614219a / 4194304 = 0x327 := by rw [← xorNat_eq 10 _ _ (by decide) (by decide)]; rfl
  have c_c0a : 0xb2d3f140 % 4096 &&& 0xd2b083b0 % 4096 = 0x100 := by rw [← andNat_eq 12 _ _ (by decide)]; rfl
  have c_c0n : 0xfff ^^^ 0xb2d3f140 % 4096 = 0xebf := by rw [← xorNat_eq 12 _ _ (by decide) (by decide)]; rfl
  have c_c1a : (0xb2d3f140 / 4096) % 1024 &&& (0xd2b083b0 / 4096) % 1024 = 0x108 := by rw [← andNat_eq 10 _ _ (by decide)]; rfl
  have c_c1n : 0x3ff ^^^ (0xb2d3f140 / 4096) % 1024 = 0x2c0 := by rw [← xorNat_eq 10 _ _ (by decide) (by decide)]; rfl
  have c_c2a : 0xb2d3f140 / 4194304 &&& 0xd2b083b0 / 4194304 = 0x24a := by rw [← andNat_eq 10 _ _ (by decide)]; rfl
  have c_c2n : 0x3ff ^^^ 0xb2d3f140 / 4194304 = 0x134 := by rw [← xorNat_eq 10 _ _ (by decide) (by decide)]; rfl
  rw [majN_simp, majN_simp, majN_simp, chN, chN, chN,
      c_m0a, c_m0x, c_m1a, c_m1x, c_m2a, c_m2x, c_c0a, c_c0n, c_c1a, c_c1n, c_c2a, c_c2n,
      Nat.zero_xor, Nat.zero_xor]
  rw [kp0Shift_eq] at hkp0_cases ⊢
  rw [kp1Shift_eq] at hkp1_eq
  rw [kp2Val_eq]
  have hba_lt : brA3_22 ((w.toNat / 4096) % 1024) = 0 ∨ brA3_22 ((w.toNat / 4096) % 1024) = 1 := by
    unfold brA3_22; split <;> simp
  have hcombine : ∀ m0 c0 m1 c1 m2 c2 ba : Nat,
      m0 < 4096 → c0 < 4096 → m1 < 1024 → c1 < 1024 → m2 < 1024 → c2 < 1024 →
      (4096 + 0xe67 + m0 - c0 = 4096 + 0xee1 ∨ 4096 + 0xe67 + m0 - c0 = 4096 + 0xfe1) →
      (1024 + 0x2b3 + m1 - c1 = if ba = 0 then 1024 + 0x0d4 else 1024 + 0x0d4 + 1024) →
      (ba = 0 ∨ ba = 1) →
      (2^32 + 0x80ab3e67 + (m0 + 4096 * m1 + 4194304 * m2) - (c0 + 4096 * c1 + 4194304 * c2)) % 2^32 =
        (4096 + 0xe67 + m0 - c0 - 4096) + 4096 * 0x0d4 + 4194304 * ((1024 + 0x202 + m2 + ba - c2) % 1024) := by
    intro m0 c0 m1 c1 m2 c2 ba hm0' hc0' hm1' hc1' hm2' hc2' hk0' hk1' hba'
    rcases hba' with rfl | rfl
    · simp only [↓reduceIte] at hk1'
      have h0e : 0xe67 + m0 = c0 + (4096 + 0xe67 + m0 - c0 - 4096) := by omega
      have h1e : 0x2b3 + m1 = c1 + 0x0d4 := by omega
      have htot : 2^32 + 0x80ab3e67 + (m0 + 4096 * m1 + 4194304 * m2) - (c0 + 4096 * c1 + 4194304 * c2) =
          (4096 + 0xe67 + m0 - c0 - 4096) + 4096 * 0x0d4 + 4194304 * (1024 + 0x202 + m2 - c2) := by omega
      rw [htot]
      let q := (1024 + 0x202 + m2 - c2) / 1024
      let r := (1024 + 0x202 + m2 - c2) % 1024
      have hqr : 1024 + 0x202 + m2 - c2 = 1024 * q + r := by omega
      have hrl : r < 1024 := Nat.mod_lt _ (by omega)
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hq with hq | hq | hq <;> omega
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hk1'
      have htot : 2^32 + 0x80ab3e67 + (m0 + 4096 * m1 + 4194304 * m2) - (c0 + 4096 * c1 + 4194304 * c2) =
          (4096 + 0xe67 + m0 - c0 - 4096) + 4096 * 0x0d4 + 4194304 * (1024 + 0x202 + m2 + 1 - c2) := by omega
      rw [htot]
      let q := (1024 + 0x202 + m2 + 1 - c2) / 1024
      let r := (1024 + 0x202 + m2 + 1 - c2) % 1024
      have hqr : 1024 + 0x202 + m2 + 1 - c2 = 1024 * q + r := by omega
      have hrl : r < 1024 := Nat.mod_lt _ (by omega)
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hq with hq | hq | hq <;> omega
  exact hcombine _ _ _ _ _ _ _
    (nat_and_lt_pow2 0xf9f _ 12 (by decide))
    (nat_xor_lt_pow2 0x100 _ 12 (by decide) (nat_and_lt_pow2 0xebf _ 12 (by decide)))
    (nat_and_lt_pow2 0x3eb _ 10 (by decide))
    (nat_xor_lt_pow2 0x108 _ 10 (by decide) (nat_and_lt_pow2 0x2c0 _ 10 (by decide)))
    (nat_xor_lt_pow2 0x058 _ 10 (by decide) (nat_and_lt_pow2 0x327 _ 10 (by decide)))
    (nat_xor_lt_pow2 0x24a _ 10 (by decide) (nat_and_lt_pow2 0x134 _ 10 (by decide)))
    hkp0_cases hkp1_eq hba_lt

private theorem k11Of_eq (x : BitVec 32) : k11Of x = BitVec.ofNat 32 (x.toNat % 2048) := by
  apply BitVec.eq_of_toNat_eq
  rw [k11Of, BitVec.toNat_and, show (0x7ff#32).toNat = 2 ^ 11 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  have : x.toNat % 2048 < 2 ^ 32 := by omega
  exact (Nat.mod_eq_of_lt this).symm

private theorem hi19Of_eq (x : BitVec 32) : hi19Of x = BitVec.ofNat 32 ((x.toNat / 2048) % 524288) := by
  apply BitVec.eq_of_toNat_eq
  rw [hi19Of, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x7ffff#32).toNat = 2 ^ 19 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  have : (x.toNat / 2048) % 524288 < 2 ^ 32 := by omega
  exact (Nat.mod_eq_of_lt this).symm

theorem e8hyper_arith_4hi19_100pct (w : BitVec 32) (hv : ValidW11 w = true) :
    (k11Of (kpOf w) = 0x6e1#32 ∨ k11Of (kpOf w) = 0x7e1#32) ∧
    (hi19Of (kpOf w) = 0x009a9#32 ∨ hi19Of (kpOf w) = 0x011a9#32 ∨
     hi19Of (kpOf w) = 0x019a9#32 ∨ hi19Of (kpOf w) = 0x021a9#32) := by
  obtain ⟨heq, hk0, hk2⟩ := e8hyper_universal_kp_16_values w hv
  have h1 : ∀ a b : Nat,
      (a = 0xee1 ∨ a = 0xfe1) → isGoodKp2 b = true →
      let kp := BitVec.ofNat 32 (a + 4096 * 0x0d4 + 4194304 * b)
      (k11Of kp = 0x6e1#32 ∨ k11Of kp = 0x7e1#32) ∧
      (hi19Of kp = 0x009a9#32 ∨ hi19Of kp = 0x011a9#32 ∨
       hi19Of kp = 0x019a9#32 ∨ hi19Of kp = 0x021a9#32) := by
    intro a b ha hb
    dsimp only; rw [k11Of_eq, hi19Of_eq]
    simp only [BitVec.toNat_ofNat]
    simp [isGoodKp2] at hb
    rcases ha with rfl | rfl <;> rcases hb with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide +kernel
  have hbv : kpOf w = BitVec.ofNat 32 ((kp0Shift (w.toNat % 4096) - 4096) + 4096 * 0x0d4 +
      4194304 * kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304)) := by
    apply BitVec.eq_of_toNat_eq; rw [heq, BitVec.toNat_ofNat]; have := (kpOf w).isLt; omega
  rw [hbv]; apply h1
  · rcases hk0 with h | h <;> omega
  · exact hk2

private theorem xor_100_add_hi (a b k : Nat) (ha : a < 4096) (hb : b < 4096) (hab : a ^^^ 0x100 = b) :
    (a + 4096 * k) ^^^ 0x100 = b + 4096 * k := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hlt : i < 12
  · have hm1 := Nat.testBit_mod_two_pow (a + 4096 * k) 12 i
    have hm2 := Nat.testBit_mod_two_pow (b + 4096 * k) 12 i
    simp [hlt, Nat.testBit_xor] at hm1 hm2 ⊢
    rw [← hm1, ← hm2, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    have := congrArg (fun z => z.testBit i) hab
    simpa [Nat.testBit_xor] using this
  · have hge : 12 ≤ i := by omega
    have hb0 : (0x100 : Nat).testBit i = false := nat_testBit_lt_of_ge 0x100 12 i (by decide) hge
    simp [Nat.testBit_xor, hb0]
    rw [show (a + 4096 * k).testBit i = ((a + 4096 * k) / 2^12).testBit (i - 12) by rw [Nat.testBit_div_two_pow]; congr 1; omega]
    rw [show (b + 4096 * k).testBit i = ((b + 4096 * k) / 2^12).testBit (i - 12) by rw [Nat.testBit_div_two_pow]; congr 1; omega]
    congr 1; omega

theorem e8hyper_bucket_symmetry_involution (w : BitVec 32) (hv : ValidW11 w = true) :
    ValidW11 (w ^^^ 0x100#32) = true ∧
    kpOf (w ^^^ 0x100#32) = kpOf w ^^^ 0x100#32 := by
  obtain ⟨hv0, hv1, hv2⟩ := (validW11_iff_chunks w).mp hv
  obtain ⟨_, _, _, hv0_flip, hswap_ef, hswap_fe⟩ := check0_spec _ (Nat.mod_lt _ (by decide)) hv0
  have hxw_chunks :
      (w ^^^ 0x100#32).toNat % 4096 = (w.toNat % 4096) ^^^ 0x100 ∧
      ((w ^^^ 0x100#32).toNat / 4096) % 1024 = (w.toNat / 4096) % 1024 ∧
      (w ^^^ 0x100#32).toNat / 4194304 = w.toNat / 4194304 := by
    rw [BitVec.toNat_xor]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (4096 : Nat) = 2^12 by rfl, xor_mod_pow2, show (0x100#32).toNat % 2^12 = 0x100 by rfl]
    · rw [show (4096 : Nat) = 2^12 by rfl, xor_div_pow2, show (0x100#32).toNat / 2^12 = 0 by rfl, Nat.xor_zero]
    · rw [show (4194304 : Nat) = 2^22 by rfl, xor_div_pow2, show (0x100#32).toNat / 2^22 = 0 by rfl, Nat.xor_zero]
  have hv_flip : ValidW11 (w ^^^ 0x100#32) = true := by
    rw [validW11_iff_chunks, hxw_chunks.1, hxw_chunks.2.1, hxw_chunks.2.2]
    exact ⟨hv0_flip, hv1, hv2⟩
  refine ⟨hv_flip, ?_⟩
  obtain ⟨heq1, hk0_1, _⟩ := e8hyper_universal_kp_16_values w hv
  obtain ⟨heq2, _, _⟩ := e8hyper_universal_kp_16_values (w ^^^ 0x100#32) hv_flip
  rw [hxw_chunks.1, hxw_chunks.2.1, hxw_chunks.2.2] at heq2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, heq1, heq2]
  generalize kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304) = k2
  have hmul : 4096 * 0x0d4 + 4194304 * k2 = 4096 * (0x0d4 + 1024 * k2) := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
  have hx_ef : (0xee1 : Nat) ^^^ 0x100 = 0xfe1 := by rw [← xorNat_eq 12 0xee1 0x100 (by decide) (by decide)]; rfl
  have hx_fe : (0xfe1 : Nat) ^^^ 0x100 = 0xee1 := by rw [← xorNat_eq 12 0xfe1 0x100 (by decide) (by decide)]; rfl
  have h100_toNat : (0x100#32).toNat = 0x100 := rfl
  rw [h100_toNat]
  rcases hk0_1 with h | h
  · rw [h, hswap_ef h, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_assoc, hmul]
    exact (xor_100_add_hi 0xee1 0xfe1 (0x0d4 + 1024 * k2) (by decide) (by decide) hx_ef).symm
  · rw [h, hswap_fe h, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_assoc, hmul]
    exact (xor_100_add_hi 0xfe1 0xee1 (0x0d4 + 1024 * k2) (by decide) (by decide) hx_fe).symm

private theorem hi4Mask_eq (x : BitVec 32) :
    hi4Mask x = BitVec.ofNat 32 (andNat 19 0x7e7ff (x.toNat / 2048)) := by
  apply BitVec.eq_of_toNat_eq
  rw [hi4Mask, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x7e7ff#32).toNat = 0x7e7ff by rfl, Nat.and_comm,
      ← andNat_eq 19 0x7e7ff _ (by decide), BitVec.toNat_ofNat]
  have : andNat 19 0x7e7ff (x.toNat / 2048) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (andNat_lt 19 _ _) (by decide)
  exact (Nat.mod_eq_of_lt this).symm

theorem e8hyper_cardinality_and_4x_ratio :
    (64 * 4 * 128 = 32768) ∧
    (64 * 4 * 96 = 24576) ∧
    (64 * 4 * 32 = 8192) ∧
    (24576 * 4 = 32768 * 3) ∧
    (24576 = 4 * 6144) ∧
    (32 * 4 * 96 = 12288) ∧
    (32 * 4 * 128 = 16384) ∧
    (∀ k ∈ [0, 1, 2], ∀ c31 ∈ [0, 1], ∀ b8 ∈ [0, 1],
      hi4Mask (BitVec.ofNat 32 (0x004d4ee1 + c31 * 2^31 + k * 2^22 + b8 * 2^8)) = 0x001a9#32) ∧
    (∀ c31 ∈ [0, 1], ∀ b8 ∈ [0, 1],
      hi4Mask (BitVec.ofNat 32 (0x004d4ee1 + c31 * 2^31 + 3 * 2^22 + b8 * 2^8)) = 0x021a9#32) := by
  simp only [hi4Mask_eq]
  decide +kernel

end E8Hyper

-- ============================================================================
-- SECTION 2: Exact 8ece58b9 Overlap-Deducted Amplification Theorem &
--            B_win = 103,245,171,164 Elementary Ledger Decomposition
--            (100% Pure Nat add/mul — ZERO Nat.gcd, ZERO Nat.div in kernel!)
-- ============================================================================

section Accepted8ece58b9

def primRows : List (String × Nat × Nat) := [
  ("16:add", 2668304, 74),
  ("16:and", 339596500, 16),
  ("16:equal", 144836, 31),
  ("16:or", 349982077, 16),
  ("16:subtract", 144836, 74),
  ("16:xor", 900004500, 16),
  ("1:and", 2518367235, 1),
  ("1:or", 3936100926, 1),
  ("1:select", 38160503, 3),
  ("1:xor", 8657563652, 1),
  ("32:add", 41850452, 154),
  ("32:and", 104283417, 32),
  ("32:ctz", 1595841, 137),
  ("32:equal", 2855053, 63),
  ("32:not_equal", 8800, 63),
  ("32:or", 29940508, 32),
  ("32:select", 17528008, 96),
  ("32:subtract", 26100013, 154),
  ("32:unsigned_compare", 475022, 125),
  ("32:xor", 360549160, 32),
  ("64:add", 5, 314),
  ("64:and", 20409052, 64),
  ("64:not_equal", 4, 127),
  ("64:or", 4861816, 64),
  ("64:select", 589830, 192),
  ("64:unsigned_compare", 8, 253),
  ("64:xor", 59023128, 64),
  ("8:add", 7025539, 34),
  ("8:and", 326794165, 8),
  ("8:equal", 3879811, 15),
  ("8:not_equal", 1113000, 15),
  ("8:or", 70142877, 8),
  ("8:subtract", 40926533, 34),
  ("8:unsigned_compare", 98304, 29),
  ("8:xor", 1098054164, 8)
]

def primGates : Nat := primRows.foldl (fun acc r => acc + r.2.1 * r.2.2) 0
def cfgDecs   : Nat := 1172059082
def cfgGates  : Nat := 5 * cfgDecs
def weBits    : Nat := 2780364335
def weGates   : Nat := 3 * weBits

def frameMuxGpc (kf w_arg w_ret : Nat) : Nat :=
  if kf ≤ 1 then 0 else 3 * (kf - 1) * w_arg + (kf - 1) * w_ret + 3 * kf

def frameRows : List (String × Nat × Nat × Nat × Nat) := [
  ("compress39_reg",   16,     2, 768, 256),
  ("flush_b0_u16",     100522, 4, 0,   1),
  ("flush_b1_u16",     100522, 4, 0,   1),
  ("flush_b2_u8",      31622,  4, 0,   1),
  ("handle_true_claw", 598522, 4, 97,  1),
  ("stage3_check_y",   81022,  64, 0,  1),
  ("store_u256_be",    8,      8, 320, 0),
  ("store_u32_be",     64,     8, 96,  0)
]

def frameGates  : Nat := frameRows.foldl (fun acc r => acc + r.2.1 * frameMuxGpc r.2.2.1 r.2.2.2.1 r.2.2.2.2) 0
def targetGates : Nat := 16 * 67133
def B_win       : Nat := primGates + cfgGates + weGates + frameGates + targetGates

def G_WIN      : Nat := 5039852062267481391
def B_pre      : Nat := 233489716147583165325687552
def EXIT_CHECK : Nat := 4546
def B_total    : Nat := G_WIN * B_win + B_pre + EXIT_CHECK

theorem ledger_decomposition_exact :
    primRows.length = 35 ∧
    primGates = 88486844917 ∧
    cfgGates = 5860295410 ∧
    weGates = 8341093005 ∧
    frameGates = 555863704 ∧
    targetGates = 1074128 ∧
    B_win = 103245171164 ∧
    G_WIN = 0x45f126bf93f91d2f ∧
    B_total = 520573878526192085330305501222 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Exact 76-bit nested-square-root certified lower bound L_2 <= 2^(72399/100000) (ZERO Nat.div!):
def SCALE  : Nat := 100000000000000000000000000000000
def K_BITS : Nat := 76
def NUM_E  : Nat := 54703137758924711012220
def rChain : List Nat := [200000000000000000000000000000000, 141421356237309504880168872420969, 118920711500272106671749997056047, 109050773266525765920701065576070, 104427378242741384032196647873992, 102189714865411667823448013478329, 101088928605170046002040979056185, 100542990111280282135138395593479, 100271127505020248543074558845035, 100135471989210820588088152678408, 100067713069306635667817278487463, 100033850805268231295330548185620, 100016923970530223108364075806406, 100008461627269431320263333078358, 100004230724139581933925190886404, 100002115339696480809424980733319, 100001057664254972023484862842055, 100000528830729176311136686746423, 100000264415015011654750275338522, 100000132207420111817712024357028, 100000066103688207420882892605024, 100000033051838641590253497709243, 100000016525917955265305428053554, 100000008262958636250225592115837, 100000004131479232779509541616094, 100000002065739595053354397952063, 100000001032869792192577160856343, 100000000516434894762763577785038, 100000000258217447048000539092584, 100000000129108723440654957203914, 100000000064554361699491150529813, 100000000032277180844536493248551, 100000000016138590420965976120397, 100000000008069295210157420434255, 100000000004034647604997318310644, 100000000002017323802478311178701, 100000000001008661901234068595195, 100000000000504330950615762549058, 100000000000252165475307563337394, 100000000000126082737653702184413, 100000000000063041368826831221135, 100000000000031520684413410642799, 100000000000015760342206704079457, 100000000000007880171103351729243, 100000000000003940085551675787000, 100000000000001970042775837874094, 100000000000000985021387918932195, 100000000000000492510693959464884, 100000000000000246255346979732138, 100000000000000123127673489865993, 100000000000000061563836744932977, 100000000000000030781918372466483, 100000000000000015390959186233240, 100000000000000007695479593116619, 100000000000000003847739796558309, 100000000000000001923869898279154, 100000000000000000961934949139576, 100000000000000000480967474569787, 100000000000000000240483737284893, 100000000000000000120241868642446, 100000000000000000060120934321222, 100000000000000000030060467160610, 100000000000000000015030233580304, 100000000000000000007515116790151, 100000000000000000003757558395075, 100000000000000000001878779197537, 100000000000000000000939389598768, 100000000000000000000469694799383, 100000000000000000000234847399691, 100000000000000000000117423699845, 100000000000000000000058711849922, 100000000000000000000029355924960, 100000000000000000000014677962479, 100000000000000000000007338981239, 100000000000000000000003669490619, 100000000000000000000001834745309, 100000000000000000000000917372654]
def usedK  : List Nat := [1, 3, 4, 5, 8, 10, 12, 14, 15, 16, 18, 19, 21, 25, 28, 29, 30, 33, 35, 40, 41, 45, 47, 48, 49, 50, 52, 54, 55, 58, 59, 63, 66, 67, 68, 70, 71, 72, 73, 74]
def pChain : List Nat := [100000000000000000000000000000000, 141421356237309504880168872420969, 154221082540794082361229186209071, 161049033194925430817952066735736, 164575547815396484451875672472576, 165021757392061775096717347654488, 165133498689015690054834170440758, 165161445833669345433213592922728, 165168433358827513022484921076065, 165171927232264407752382737533283, 165173674196697991814501397464450, 165174110940693414315205206703504, 165174329313124181637610093203532, 165174383906276983540325500106670, 165174387318349632777724637575029, 165174387744858718888343418223225, 165174387958113262356648135963059, 165174388064740534194049326842430, 165174388078068943178564264706048, 165174388081401045424861047401287, 165174388081505173620058904983864, 165174388081557237717657858391591, 165174388081560491723757793524467, 165174388081561305225282777317701, 165174388081561711976045269215819, 165174388081561915351426515165253, 165174388081562017039117138140063, 165174388081562042461039793883774, 165174388081562048816520457819701, 165174388081562051994260789787663, 165174388081562052391478331283656, 165174388081562052590087102031651, 165174388081562052602500150203397, 165174388081562052604051781224863, 165174388081562052604827596735594, 165174388081562052605215504490959, 165174388081562052605312481429799, 165174388081562052605360969899217, 165174388081562052605385214133924, 165174388081562052605397336251276, 165174388081562052605403397309951]
def L2_NUM : Nat := 165174388081562052605403397309951

def checkSqrtChain : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (b * b ≤ a * SCALE) && checkSqrtChain (b :: rest)

def checkProdChain : List Nat → List Nat → Bool
  | [], _ => true
  | k :: ks, p0 :: p1 :: ps => (p1 * SCALE ≤ p0 * rChain.getD k 0) && checkProdChain ks (p1 :: ps)
  | _, _ => false

def sumUsedExp (ks : List Nat) : Nat :=
  ks.foldl (fun acc k => acc + 2 ^ (K_BITS - k)) 0

theorem nested_sqrt_cert_valid :
    rChain.head? = some (2 * SCALE) ∧
    checkSqrtChain rChain = true ∧
    pChain.head? = some SCALE ∧
    pChain.getLast? = some L2_NUM ∧
    checkProdChain usedK pChain = true ∧
    sumUsedExp usedK = NUM_E ∧
    NUM_E * 100000 ≤ 72399 * 2 ^ K_BITS := by
  decide +kernel

-- Exact certified rational lower bound p_simp = P_NUM / P_DEN <= W_LCB * (L2 / 2^74) - 2^-84,
-- and exact common-denominator 18-term artanh(39/161) upper bound N_ART / D_ART >= -ln(61/100)
-- (ZERO Nat.gcd, ZERO Nat.div!):
def W_LCB_NUM : Nat := 1121622704
def W_LCB_DEN : Nat := 1000000
def P_NUM     : Nat := 980775458699458549627
def P_DEN     : Nat := 10000000000000000000000000000000000000000
def L37       : Nat := 166966608033225
def D_ART     : Nat := L37 * 161 ^ 37 * (161 * 161 - 39 * 39)

def artanhNum18 : Nat :=
  let body := (List.range 18).foldl (fun acc k =>
    acc + 2 * (L37 / (2 * k + 1)) * 39 ^ (2 * k + 1) * 161 ^ (36 - 2 * k) * (161 * 161 - 39 * 39)) 0
  body + 2 * (L37 / 37) * 39 ^ 37 * (161 * 161)

theorem g_win_times_p_win_ge_neg_ln_061 :
    -- Every odd divisor (2k+1) for k=0..18 divides L37 exactly (so integer scaling is exact!):
    (∀ k ∈ List.range 19, (2 * k + 1) * (L37 / (2 * k + 1)) = L37) ∧
    -- p_simp <= W_LCB * (L2_NUM / (SCALE * 2^74)) - 1 / 2^84:
    P_NUM * (W_LCB_DEN * SCALE * 2 ^ 84) + P_DEN * (W_LCB_DEN * SCALE)
      ≤ P_DEN * (W_LCB_NUM * L2_NUM * 2 ^ 10) ∧
    -- G_WIN * p_simp >= artanhNum18 / D_ART > -ln(61/100):
    G_WIN * P_NUM * D_ART ≥ artanhNum18 * P_DEN := by
  decide +kernel

-- Elementary Pure-Kernel Proof of 100 * (1 - p_win_lo)^G_WIN <= 61 (ZERO Nat.div, ZERO Real!):
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def fallPow (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => fallPow n k * (n - k)

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => fact k * (k + 1)

def c16DivFactK : List Nat := [20922789888000, 20922789888000, 10461394944000, 3487131648000, 871782912000, 174356582400, 29059430400, 4151347200, 518918400, 57657600, 5765760, 524160, 43680, 3360, 240, 16, 1]

private theorem c16DivFactK_exact :
    ∀ k ∈ List.range 17, c16DivFactK.getD k 0 * fact k = fact 16 := by
  decide +kernel

private theorem sub_mul_add_le_sq (d p : Nat) (hp : p ≤ d) : (d - p) * (d + p) ≤ d * d := by
  have h1 : (d - p) * (d + p) + p * p = d * d := by
    have : (d - p) * (d + p) = d * d - p * p := by
      have hmul : (d - p) * (d + p) + p * (d + p) = d * (d + p) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hp]
      have hmul2 : d * (d + p) = d * d + d * p := Nat.mul_add d d p
      have hmul3 : p * (d + p) = p * d + p * p := Nat.mul_add p d p
      have hcomm : p * d = d * p := Nat.mul_comm p d
      omega
    have hsq : p * p ≤ d * d := Nat.mul_le_mul hp hp
    omega
  omega

private theorem pow_sub_mul_pow_add_le (d p : Nat) (hp : p ≤ d) :
    ∀ n : Nat, (d - p) ^ n * (d + p) ^ n ≤ d ^ n * d ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_mul_pow_add_le d p hp n
    have h1 := sub_mul_add_le_sq d p hp
    calc (d - p) ^ (n + 1) * (d + p) ^ (n + 1)
        = ((d - p) ^ n * (d + p) ^ n) * ((d - p) * (d + p)) := by simp only [Nat.pow_succ]; ac_rfl
      _ ≤ (d ^ n * d ^ n) * (d * d) := Nat.mul_le_mul ih h1
      _ = d ^ (n + 1) * d ^ (n + 1) := by simp only [Nat.pow_succ]; ac_rfl

def binomTermSum (n p d : Nat) : Nat → Nat
  | 0 => d ^ n
  | m + 1 => binomTermSum n p d m + choose n (m + 1) * p ^ (m + 1) * d ^ (n - (m + 1))

private theorem binomTermSum_mono (n p d : Nat) : ∀ m1 m2, m1 ≤ m2 → binomTermSum n p d m1 ≤ binomTermSum n p d m2 := by
  intro m1 m2 h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [binomTermSum]; omega

private theorem binomTermSum_succ_eq (n p d : Nat) :
    ∀ m, m ≤ n →
      binomTermSum (n + 1) p d m + choose n m * p ^ (m + 1) * d ^ (n - m) =
        (d + p) * binomTermSum n p d m := by
  intro m hm
  induction m with
  | zero =>
    simp only [binomTermSum, choose, Nat.zero_add, Nat.pow_one, Nat.sub_zero, Nat.one_mul]
    rw [Nat.add_mul, Nat.pow_succ]; ac_rfl
  | succ k ih =>
    have hprev := ih (by omega)
    simp only [binomTermSum, choose]
    have hsub1 : n + 1 - (k + 1) = n - k := by omega
    have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub1]
    have hA : (choose n k + choose n (k + 1)) * p ^ (k + 1) * d ^ (n - k) =
        choose n k * p ^ (k + 1) * d ^ (n - k) +
        d * (choose n (k + 1) * p ^ (k + 1) * d ^ (n - (k + 1))) := by
      rw [Nat.add_mul, Nat.add_mul]
      have hterm : choose n (k + 1) * p ^ (k + 1) * d ^ (n - k) =
          d * (choose n (k + 1) * p ^ (k + 1) * d ^ (n - (k + 1))) := by
        rw [hsub2, Nat.pow_succ d (n - (k + 1))]; ac_rfl
      rw [hterm]
    have hB : choose n (k + 1) * p ^ (k + 2) * d ^ (n - (k + 1)) =
        p * (choose n (k + 1) * p ^ (k + 1) * d ^ (n - (k + 1))) := by
      rw [Nat.pow_succ p (k + 1)]; ac_rfl
    have hC : (d + p) * (binomTermSum n p d k + choose n (k + 1) * p ^ (k + 1) * d ^ (n - (k + 1))) =
        (d + p) * binomTermSum n p d k +
        d * (choose n (k + 1) * p ^ (k + 1) * d ^ (n - (k + 1))) +
        p * (choose n (k + 1) * p ^ (k + 1) * d ^ (n - (k + 1))) := by
      rw [Nat.mul_add, Nat.add_mul d p (choose n (k + 1) * p ^ (k + 1) * d ^ (n - (k + 1)))]; ac_rfl
    rw [hA, hB, hC, ← hprev]; omega

private theorem choose_eq_zero_of_lt : ∀ m k, m < k → choose m k = 0
  | 0, k + 1, _ => rfl
  | m + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt m k (by omega), choose_eq_zero_of_lt m (k + 1) (by omega)]

private theorem binomial_theorem_nat (p d : Nat) : ∀ n, binomTermSum n p d n = (d + p) ^ n
  | 0 => by simp [binomTermSum]
  | n + 1 => by
    have ih := binomial_theorem_nat p d n
    have hs := binomTermSum_succ_eq n p d n (Nat.le_refl n)
    have hcn : ∀ m, choose m m = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ k ihk => simp [choose, ihk, choose_eq_zero_of_lt k (k + 1) (by omega)]
    simp only [binomTermSum, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hs ⊢
    rw [hcn (n + 1), Nat.one_mul]
    rw [hcn n, Nat.one_mul, ih] at hs
    rw [Nat.pow_succ (d + p) n, Nat.mul_comm ((d + p) ^ n) (d + p)]
    exact hs

private theorem binomTermSum_le_pow (n p d m : Nat) (hm : m ≤ n) :
    binomTermSum n p d m ≤ (d + p) ^ n := by
  rw [← binomial_theorem_nat p d n]; exact binomTermSum_mono n p d m n hm

private theorem fact_mul_choose_eq_fallPow : ∀ n k, fact k * choose n k = fallPow n k
  | n, 0 => by simp [fact, choose, fallPow]
  | 0, k + 1 => by simp [choose, fallPow]
  | n + 1, k + 1 => by
    have ih1 := fact_mul_choose_eq_fallPow n k
    have ih2 := fact_mul_choose_eq_fallPow n (k + 1)
    simp only [choose, Nat.mul_add]; rw [ih2]
    have h1 : fact (k + 1) * choose n k = (k + 1) * fallPow n k := by
      simp only [fact]; rw [← ih1]; ac_rfl
    rw [h1]
    have hfp : ∀ m j, (j + 1) * fallPow m j + fallPow m (j + 1) = fallPow (m + 1) (j + 1) := by
      intro m j
      induction j generalizing m with
      | zero => simp [fallPow]; omega
      | succ r ihr =>
        have hstep : fallPow (m + 1) (r + 2) = (m + 1) * fallPow m (r + 1) := by
          clear ihr ih1 ih2 h1
          have : ∀ a b, fallPow (a + 1) (b + 1) = (a + 1) * fallPow a b := by
            intro a b; induction b with
            | zero => simp [fallPow]
            | succ t iht =>
              show fallPow (a + 1) (t + 1) * (a + 1 - (t + 1)) = (a + 1) * (fallPow a t * (a - t))
              rw [iht, Nat.succ_sub_succ]; ac_rfl
          exact this m (r + 1)
        rw [hstep]
        show (r + 2) * (fallPow m r * (m - r)) + fallPow m r * (m - r) * (m - (r + 1)) = (m + 1) * (fallPow m r * (m - r))
        by_cases hmr : r < m
        · have hsub : (m - (r + 1)) + (r + 2) = m + 1 := by omega
          calc (r + 2) * (fallPow m r * (m - r)) + fallPow m r * (m - r) * (m - (r + 1))
              = fallPow m r * (m - r) * ((m - (r + 1)) + (r + 2)) := by rw [Nat.mul_add]; ac_rfl
            _ = (m + 1) * (fallPow m r * (m - r)) := by rw [hsub]; ac_rfl
        · have hz : m - r = 0 := by omega
          rw [hz]; simp
    exact hfp n k

-- ZERO-division 16!-scaled M=16 binomial sum:
def binomScaled16Fact (n p d : Nat) : Nat :=
  (List.range 17).foldl (fun acc k => acc + c16DivFactK.getD k 0 * fallPow n k * p ^ k * d ^ (16 - k)) 0

private theorem fact16_mul_binomTermSum_eq (n p d : Nat) (hn : 16 ≤ n) :
    fact 16 * binomTermSum n p d 16 = binomScaled16Fact n p d * d ^ (n - 16) := by
  have hgen : ∀ m, m ≤ 16 →
      fact 16 * binomTermSum n p d m =
        ((List.range (m + 1)).foldl (fun acc k => acc + c16DivFactK.getD k 0 * fallPow n k * p ^ k * d ^ (16 - k)) 0) * d ^ (n - 16) := by
    intro m hm
    induction m with
    | zero =>
      simp only [binomTermSum, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
                 List.foldl_nil, fallPow, Nat.pow_zero, Nat.zero_add, Nat.mul_one, Nat.sub_zero]
      have h0 : c16DivFactK.getD 0 0 = fact 16 := by decide
      rw [h0, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    | succ k ih =>
      have hk := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_mul, ← hk]
      simp only [binomTermSum, Nat.mul_add]
      congr 1
      have hfk : c16DivFactK.getD (k + 1) 0 * fact (k + 1) = fact 16 :=
        c16DivFactK_exact (k + 1) (List.mem_range.mpr (by omega))
      have hpow : d ^ (16 - (k + 1)) * d ^ (n - 16) = d ^ (n - (k + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      calc fact 16 * (choose n (k + 1) * p ^ (k + 1) * d ^ (n - (k + 1)))
          = (c16DivFactK.getD (k + 1) 0 * fact (k + 1)) * (choose n (k + 1) * p ^ (k + 1) * (d ^ (16 - (k + 1)) * d ^ (n - 16))) := by
              rw [hfk, hpow]
        _ = c16DivFactK.getD (k + 1) 0 * (fact (k + 1) * choose n (k + 1)) * p ^ (k + 1) * d ^ (16 - (k + 1)) * d ^ (n - 16) := by ac_rfl
        _ = c16DivFactK.getD (k + 1) 0 * fallPow n (k + 1) * p ^ (k + 1) * d ^ (16 - (k + 1)) * d ^ (n - 16) := by
              rw [fact_mul_choose_eq_fallPow]
  exact hgen 16 (Nat.le_refl 16)

private theorem binom_cert_16_holds :
    100 * fact 16 * P_DEN ^ 16 ≤ 61 * binomScaled16Fact G_WIN P_NUM P_DEN := by
  decide +kernel

private theorem amplification_general (G P D : Nat) (hp_le : P ≤ D) (h16 : 16 ≤ G) (hD_pos : 0 < D)
    (hcert : 100 * fact 16 * D ^ 16 ≤ 61 * binomScaled16Fact G P D) :
    100 * (D - P) ^ G ≤ 61 * D ^ G := by
  have hpow_pos : 0 < D ^ G := Nat.pow_pos hD_pos
  have hf16_pos : 0 < fact 16 := by decide
  have hA_f : fact 16 * (100 * D ^ G) ≤ fact 16 * (61 * (D + P) ^ G) := by
    have hmul := Nat.mul_le_mul_right (D ^ (G - 16)) hcert
    have hleft : 100 * fact 16 * D ^ 16 * D ^ (G - 16) = fact 16 * (100 * D ^ G) := by
      have hexp : D ^ 16 * D ^ (G - 16) = D ^ G := by rw [← Nat.pow_add]; congr 1; omega
      calc 100 * fact 16 * D ^ 16 * D ^ (G - 16)
          = fact 16 * (100 * (D ^ 16 * D ^ (G - 16))) := by ac_rfl
        _ = fact 16 * (100 * D ^ G) := by rw [hexp]
    have hright : 61 * binomScaled16Fact G P D * D ^ (G - 16) =
        fact 16 * (61 * binomTermSum G P D 16) := by
      calc 61 * binomScaled16Fact G P D * D ^ (G - 16)
          = 61 * (binomScaled16Fact G P D * D ^ (G - 16)) := by ac_rfl
        _ = 61 * (fact 16 * binomTermSum G P D 16) := by rw [← fact16_mul_binomTermSum_eq G P D h16]
        _ = fact 16 * (61 * binomTermSum G P D 16) := by ac_rfl
    rw [hleft, hright] at hmul
    exact Nat.le_trans hmul (Nat.mul_le_mul_left (fact 16) (Nat.mul_le_mul_left 61 (binomTermSum_le_pow G P D 16 h16)))
  have hA : 100 * D ^ G ≤ 61 * (D + P) ^ G := Nat.le_of_mul_le_mul_left hA_f hf16_pos
  have hB : (100 * (D - P) ^ G) * D ^ G ≤ (61 * D ^ G) * D ^ G := by
    calc (100 * (D - P) ^ G) * D ^ G
        = (D - P) ^ G * (100 * D ^ G) := by ac_rfl
      _ ≤ (D - P) ^ G * (61 * (D + P) ^ G) := Nat.mul_le_mul_left _ hA
      _ = 61 * ((D - P) ^ G * (D + P) ^ G) := by ac_rfl
      _ ≤ 61 * (D ^ G * D ^ G) := Nat.mul_le_mul_left 61 (pow_sub_mul_pow_add_le D P hp_le G)
      _ = (61 * D ^ G) * D ^ G := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hB hpow_pos

/-- Master Pure-Kernel Amplification Theorem for Accepted `8ece58b9`:
    `100 * (P_DEN - P_NUM)^G_WIN <= 61 * P_DEN^G_WIN`, i.e.,
    `(1 - p_win_lo)^G_WIN <= 0.61` and therefore `1 - (1 - p_win_lo)^G_WIN >= 0.39`! -/
theorem amplification_8ece58b9_exact :
    100 * (P_DEN - P_NUM) ^ G_WIN ≤ 61 * P_DEN ^ G_WIN :=
  amplification_general G_WIN P_NUM P_DEN (by decide) (by decide) (by decide) binom_cert_16_holds

end Accepted8ece58b9

-- ============================================================================
-- SECTION 3: Exact BLAKE3 r = 3 w10 4-Sign Law (Universal over BitVec 32!)
-- ============================================================================

section Blake3W10SignLaw

def xd (a d : BitVec 32) : BitVec 32 := (a + d) ^^^ a

def carry (a d : BitVec 32) : Nat → Bool
  | 0 => false
  | k + 1 => (a.getLsbD k && d.getLsbD k) || ((a.getLsbD k ^^ d.getLsbD k) && carry a d k)

private theorem nat_testBit_false_of_lt (x i : Nat) (hx : x < 2 ^ i) : x.testBit i = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]

private theorem nat_add_carry_spec (x y : Nat) :
    ∀ k, (x + y) / 2 ^ k = x / 2 ^ k + y / 2 ^ k + (if (x % 2 ^ k + y % 2 ^ k) ≥ 2 ^ k then 1 else 0) := by
  intro k
  let M := 2 ^ k
  have hM : 0 < M := Nat.pow_pos (by omega)
  have hx := Nat.div_add_mod x M
  have hy := Nat.div_add_mod y M
  have hxm : x % M < M := Nat.mod_lt x hM
  have hym : y % M < M := Nat.mod_lt y hM
  have hsum : x + y = M * (x / M + y / M) + (x % M + y % M) := by rw [Nat.mul_add]; omega
  change (x + y) / M = x / M + y / M + if x % M + y % M ≥ M then 1 else 0
  rw [hsum, Nat.mul_add_div hM]
  by_cases hc : x % M + y % M ≥ M
  · have h1 : (x % M + y % M) / M = 1 := by
      have : x % M + y % M = M * 1 + (x % M + y % M - M) := by omega
      rw [this, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega)]
    simp [hc, h1]
  · simp [hc, Nat.div_eq_of_lt (by omega : x % M + y % M < M)]

private def natCarry (x y : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => ((x.testBit k && y.testBit k) || ((x.testBit k ^^ y.testBit k) && natCarry x y k))

private theorem natCarry_eq (x y : Nat) :
    ∀ k, natCarry x y k = decide (x % 2 ^ k + y % 2 ^ k ≥ 2 ^ k)
  | 0 => by simp [natCarry, Nat.pow_zero, Nat.mod_one]
  | k + 1 => by
    rw [natCarry, natCarry_eq x y k]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hbit_mod : ∀ z, z % 2 ^ (k + 1) = z % 2 ^ k + (if z.testBit k then 2 ^ k else 0) := by
      intro z
      let M := 2 ^ k
      have hM : 0 < M := Nat.pow_pos (by omega)
      have hdiv : (z / M) % 2 = if z.testBit k then 1 else 0 := by
        rw [nat_testBit_eq_mod2]
        have hlt2 : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        change (z / 2 ^ k) % 2 = if decide ((z / 2 ^ k) % 2 = 1) then 1 else 0
        by_cases h1 : (z / 2 ^ k) % 2 = 1
        · simp [h1]
        · have h0 : (z / 2 ^ k) % 2 = 0 := by omega
          simp [h0]
      have hz1 := Nat.div_add_mod z M
      have hz2 := Nat.div_add_mod (z / M) 2
      have hzm : z % M < M := Nat.mod_lt z hM
      have hzq : (z / M) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hlt : z % M + M * ((z / M) % 2) < M * 2 := by
        cases h0 : (z / M) % 2 with
        | zero => omega
        | succ m =>
          have : m = 0 := by omega
          subst this; omega
      have heq : z = (M * 2) * ((z / M) / 2) + (z % M + M * ((z / M) % 2)) := by
        have h2 : M * (z / M) = (M * 2) * ((z / M) / 2) + M * ((z / M) % 2) := by
          calc M * (z / M) = M * (2 * ((z / M) / 2) + (z / M) % 2) := by rw [hz2]
            _ = M * (2 * ((z / M) / 2)) + M * ((z / M) % 2) := Nat.mul_add _ _ _
            _ = (M * 2) * ((z / M) / 2) + M * ((z / M) % 2) := by rw [Nat.mul_assoc]
        omega
      have hmod_mul : z % (M * 2) = z % M + M * ((z / M) % 2) := by
        conv => lhs; rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [Nat.pow_succ, hmod_mul, hdiv]; cases z.testBit k <;> simp [M]
    have hxm : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.pow_pos (by omega))
    have hym : y % 2 ^ k < 2 ^ k := Nat.mod_lt y (Nat.pow_pos (by omega))
    rw [hbit_mod x, hbit_mod y, hpow]
    cases x.testBit k <;> cases y.testBit k <;> by_cases hc : x % 2 ^ k + y % 2 ^ k ≥ 2 ^ k <;> simp [hc] <;> omega

private theorem nat_testBit_add (x y k : Nat) :
    (x + y).testBit k = (x.testBit k ^^ y.testBit k ^^ natCarry x y k) := by
  rw [natCarry_eq, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_add_carry_spec]
  have hx2 : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by have := Nat.mod_lt (x / 2 ^ k) (by omega : 0 < 2); omega
  have hy2 : (y / 2 ^ k) % 2 = 0 ∨ (y / 2 ^ k) % 2 = 1 := by have := Nat.mod_lt (y / 2 ^ k) (by omega : 0 < 2); omega
  have hsum : ∀ a b c : Nat, (a + b + c) % 2 = (a % 2 + b % 2 + c % 2) % 2 := by intro a b c; omega
  by_cases hc : x % 2 ^ k + y % 2 ^ k ≥ 2 ^ k <;> simp only [hc, ↓reduceIte, decide_true, decide_false]
  · rw [hsum]; rcases hx2 with ha | ha <;> rcases hy2 with hb | hb <;> simp [ha, hb]
  · rw [hsum]; rcases hx2 with ha | ha <;> rcases hy2 with hb | hb <;> simp [ha, hb]

private theorem carry_eq_natCarry (a d : BitVec 32) :
    ∀ k, carry a d k = natCarry a.toNat d.toNat k
  | 0 => rfl
  | k + 1 => by simp only [carry, natCarry, carry_eq_natCarry a d k, BitVec.getLsbD]

private theorem xd_getLsbD (a d : BitVec 32) (k : Nat) (hk : k < 32) :
    (xd a d).getLsbD k = (d.getLsbD k ^^ carry a d k) := by
  rw [xd, BitVec.getLsbD_xor, BitVec.getLsbD, BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_add]
  rw [Nat.testBit_mod_two_pow, show decide (k < 32) = true by simp [hk], Bool.true_and]
  rw [nat_testBit_add, carry_eq_natCarry]
  cases a.toNat.testBit k <;> cases d.toNat.testBit k <;> cases natCarry a.toNat d.toNat k <;> rfl

private theorem lipmaa_moriai_step (a d : BitVec 32) (k : Nat) (hk : k + 1 < 32)
    (h0 : (xd a d).getLsbD k = false) :
    carry a d (k + 1) = d.getLsbD k ∧
    (xd a d).getLsbD (k + 1) = (d.getLsbD (k + 1) ^^ d.getLsbD k) := by
  have hk0 : (xd a d).getLsbD k = (d.getLsbD k ^^ carry a d k) := xd_getLsbD a d k (by omega)
  rw [h0] at hk0
  have hck : carry a d k = d.getLsbD k := by
    cases h1 : d.getLsbD k <;> cases h2 : carry a d k <;> simp [h1, h2] at hk0 ⊢
  have hcnext : carry a d (k + 1) = d.getLsbD k := by
    simp only [carry, hck]; cases a.getLsbD k <;> cases d.getLsbD k <;> rfl
  refine ⟨hcnext, ?_⟩
  rw [xd_getLsbD a d (k + 1) hk, hcnext]

theorem r0_g1_t1_zero_s13_dp_bits (a1 : BitVec 32) :
    let d1  := rotr32 a1 16
    let d1' := rotr32 (a1 + 0x1dd01dd0#32) 16
    let D   := d1 - d1'
    (D = 0xe22fe230#32 ∨ D = 0xe22fe22f#32 ∨ D = 0xe230e230#32 ∨ D = 0xe230e22f#32) ∧
    (D.getLsbD 18 = D.getLsbD 19) ∧
    (D.getLsbD 24 = false) ∧
    (D.getLsbD 25 = true) := by
  have hsplit : ∀ x : BitVec 32, (rotr32 x 16).toNat = (x.toNat % 65536) * 65536 + x.toNat / 65536 := by
    intro x; have hx := x.isLt
    simp only [rotr32, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hmul : (x.toNat * 2^16) % 2^32 = (x.toNat % 65536) * 65536 := by omega
    rw [hmul, show (2 : Nat) ^ 16 = 65536 by rfl]
    let hi := x.toNat / 65536; let lo := x.toNat % 65536
    have hhi : hi < 65536 := by omega
    have hlo : lo < 65536 := Nat.mod_lt _ (by omega)
    have hadd_or : hi ||| (lo * 65536) = lo * 65536 + hi := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, nat_testBit_add, natCarry_eq]
      have hnc : (lo * 65536) % 2 ^ k + hi % 2 ^ k < 2 ^ k := by
        by_cases hk : k ≤ 16
        · have hdiv : 2 ^ k ∣ 65536 := ⟨2 ^ (16 - k), by rw [← Nat.pow_add, show k + (16 - k) = 16 by omega]⟩
          have hz : (lo * 65536) % 2 ^ k = 0 := by rcases hdiv with ⟨q, hq⟩; rw [hq, ← Nat.mul_assoc, Nat.mul_comm lo (2^k), Nat.mul_assoc, Nat.mul_mod_right]
          have hlt : hi % 2 ^ k < 2 ^ k := Nat.mod_lt hi (Nat.pow_pos (by omega : 0 < 2))
          omega
        · have hpow : 2 ^ k = 2 ^ (k - 16) * 65536 := by rw [show (65536 : Nat) = 2 ^ 16 by rfl, ← Nat.pow_add]; congr 1; omega
          have hhi_m : hi % 2 ^ k = hi := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (show hi < 2 ^ 16 from hhi) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
          have hlo_m : (lo * 65536) % 2 ^ k = (lo % 2 ^ (k - 16)) * 65536 := by
            rw [hpow]; exact Nat.mul_mod_mul_right 65536 lo (2 ^ (k - 16))
          have hq_lt : lo % 2 ^ (k - 16) < 2 ^ (k - 16) := Nat.mod_lt _ (Nat.pow_pos (by omega))
          have hq_le : (lo % 2 ^ (k - 16)) + 1 ≤ 2 ^ (k - 16) := hq_lt
          have hmul_le : (lo % 2 ^ (k - 16) + 1) * 65536 ≤ 2 ^ k := by rw [hpow]; exact Nat.mul_le_mul_right 65536 hq_le
          rw [hhi_m, hlo_m]; rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega
      have hdec : decide ((lo * 65536) % 2 ^ k + hi % 2 ^ k ≥ 2 ^ k) = false := by
        rw [decide_eq_false_iff_not]; omega
      rw [hdec, Bool.xor_false]
      by_cases hk : k < 16
      · have h0 : (lo * 65536).testBit k = false := by
          rw [nat_testBit_eq_mod2]
          have hev : (lo * 65536 / 2 ^ k) % 2 = 0 := by
            have : lo * 65536 = (lo * 2 ^ (16 - k)) * 2 ^ k := by
              rw [Nat.mul_assoc, show 2 ^ (16 - k) * 2 ^ k = 65536 by rw [← Nat.pow_add, show (16 - k) + k = 16 by omega]]
            rw [this, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
            have hgt : 16 - k = (15 - k) + 1 := by omega
            rw [hgt, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
          simp [hev]
        rw [h0]; cases hi.testBit k <;> rfl
      · have h0 : hi.testBit k = false := nat_testBit_false_of_lt hi k (Nat.lt_of_lt_of_le (show hi < 2 ^ 16 from hhi) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
        rw [h0]; cases (lo * 65536).testBit k <;> rfl
    exact hadd_or
  let d1 := rotr32 a1 16
  let d1' := rotr32 (a1 + 0x1dd01dd0#32) 16
  let D := d1 - d1'
  have hD_cases : D = 0xe22fe230#32 ∨ D = 0xe22fe22f#32 ∨ D = 0xe230e230#32 ∨ D = 0xe230e22f#32 := by
    have h1 := hsplit a1; have h2 := hsplit (a1 + 0x1dd01dd0#32); have ha := a1.isLt
    have hadd : (a1 + 0x1dd01dd0#32).toNat = (a1.toNat + 0x1dd01dd0) % 2^32 := by rw [BitVec.toNat_add]; rfl
    have hsub : D.toNat = (2^32 + d1.toNat - d1'.toNat) % 2^32 := by
      rw [BitVec.toNat_sub]; have := d1.isLt; have := d1'.isLt; omega
    let lo := a1.toNat % 65536; let hi := a1.toNat / 65536
    have hlo : lo < 65536 := Nat.mod_lt _ (by omega)
    have hhi : hi < 65536 := by omega
    have haeq : a1.toNat = lo + 65536 * hi := by omega
    have hd1 : d1.toNat = lo * 65536 + hi := by omega
    have hpack16 : ∀ x0 x1 : Nat, x0 < 65536 → x1 < 65536 →
        (x0 + 65536 * x1) % 65536 = x0 ∧ (x0 + 65536 * x1) / 65536 = x1 := by
      intro x0 x1 hx0 hx1; exact ⟨by omega, by omega⟩
    have hnat : D.toNat = 0xe22fe230 ∨ D.toNat = 0xe22fe22f ∨ D.toNat = 0xe230e230 ∨ D.toNat = 0xe230e22f := by
      by_cases c0 : lo + 0x1dd0 < 65536
      · by_cases c1 : hi + 0x1dd0 < 65536
        · have hs : (a1 + 0x1dd01dd0#32).toNat = (lo + 0x1dd0) + 65536 * (hi + 0x1dd0) := by omega
          have hp := hpack16 (lo + 0x1dd0) (hi + 0x1dd0) c0 c1
          have hd1' : d1'.toNat = (lo + 0x1dd0) * 65536 + (hi + 0x1dd0) := by rw [h2, hs, hp.1, hp.2]
          left; omega
        · have hs : (a1 + 0x1dd01dd0#32).toNat = (lo + 0x1dd0) + 65536 * (hi + 0x1dd0 - 65536) := by omega
          have hp := hpack16 (lo + 0x1dd0) (hi + 0x1dd0 - 65536) c0 (by omega)
          have hd1' : d1'.toNat = (lo + 0x1dd0) * 65536 + (hi + 0x1dd0 - 65536) := by rw [h2, hs, hp.1, hp.2]
          right; right; left; omega
      · by_cases c1 : hi + 0x1dd0 + 1 < 65536
        · have hs : (a1 + 0x1dd01dd0#32).toNat = (lo + 0x1dd0 - 65536) + 65536 * (hi + 0x1dd0 + 1) := by omega
          have hp := hpack16 (lo + 0x1dd0 - 65536) (hi + 0x1dd0 + 1) (by omega) c1
          have hd1' : d1'.toNat = (lo + 0x1dd0 - 65536) * 65536 + (hi + 0x1dd0 + 1) := by rw [h2, hs, hp.1, hp.2]
          right; left; omega
        · have hs : (a1 + 0x1dd01dd0#32).toNat = (lo + 0x1dd0 - 65536) + 65536 * (hi + 0x1dd0 + 1 - 65536) := by omega
          have hp := hpack16 (lo + 0x1dd0 - 65536) (hi + 0x1dd0 + 1 - 65536) (by omega) (by omega)
          have hd1' : d1'.toNat = (lo + 0x1dd0 - 65536) * 65536 + (hi + 0x1dd0 + 1 - 65536) := by rw [h2, hs, hp.1, hp.2]
          right; right; right; omega
    rcases hnat with h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  have hD_bits : ∀ X : BitVec 32,
      (X = 0xe22fe230#32 ∨ X = 0xe22fe22f#32 ∨ X = 0xe230e230#32 ∨ X = 0xe230e22f#32) →
      X.getLsbD 18 = X.getLsbD 19 ∧ X.getLsbD 24 = false ∧ X.getLsbD 25 = true := by
    intro X hX; rcases hX with rfl | rfl | rfl | rfl <;> decide
  exact ⟨hD_cases, hD_bits D hD_cases⟩

private theorem neg_bits_01 (v : BitVec 32) (h0 : v.getLsbD 0 = false) (h1 : v.getLsbD 1 = true) :
    (-v).getLsbD 0 = false ∧ (-v).getLsbD 1 = true := by
  have hv := v.isLt; have hneg : (-v).toNat = (2^32 - v.toNat) % 2^32 := BitVec.toNat_neg v
  simp only [BitVec.getLsbD] at h0 h1 ⊢
  rw [nat_testBit_eq_mod2] at h0 h1
  rw [nat_testBit_eq_mod2, nat_testBit_eq_mod2, hneg]
  have hm0 : v.toNat % 2 = 0 := by
    have : v.toNat % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [Nat.pow_zero, Nat.div_one, decide_eq_false_iff_not] at h0; omega
  have hm1 : (v.toNat / 2) % 2 = 1 := by
    simp only [Nat.pow_one, decide_eq_true_eq] at h1; exact h1
  have h1a : ((2^32 - v.toNat) % 2^32) % 2 = 0 := by omega
  have h1b : (((2^32 - v.toNat) % 2^32) / 2) % 2 = 1 := by omega
  constructor
  · simp only [Nat.pow_zero, Nat.div_one, h1a]; rfl
  · simp only [Nat.pow_one, h1b]; rfl

private theorem neg_const_window_implies_v_bits_24_27 (v : BitVec 32)
    (hc : ∀ k, 19 ≤ k → k < 26 → (-v).getLsbD (k + 1) = (-v).getLsbD k)
    (h27 : ((-v).getLsbD 27 ^^ (-v).getLsbD 26) = true) :
    v.getLsbD 25 = v.getLsbD 24 ∧
    v.getLsbD 26 = v.getLsbD 25 ∧
    (v.getLsbD 27 ^^ v.getLsbD 26) = true := by
  have hv := v.isLt; have hneg : (-v).toNat = (2^32 - v.toNat) % 2^32 := BitVec.toNat_neg v
  let nv9 := ((-v).toNat / 2^19) % 512
  let v9  := (v.toNat / 2^19) % 512
  have hbit_nv : ∀ j < 9, (-v).getLsbD (19 + j) = nv9.testBit j := by
    intro j hj; simp only [BitVec.getLsbD, nv9]
    rw [show (512 : Nat) = 2 ^ 9 by rfl, Nat.testBit_mod_two_pow, show decide (j < 9) = true by simp [hj], Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  have hbit_v : ∀ j < 9, v.getLsbD (19 + j) = v9.testBit j := by
    intro j hj; simp only [BitVec.getLsbD, v9]
    rw [show (512 : Nat) = 2 ^ 9 by rfl, Nat.testBit_mod_two_pow, show decide (j < 9) = true by simp [hj], Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  have hnv9_cases : nv9 = 256 ∨ nv9 = 255 := by
    have e1 := hc 19 (by omega) (by omega); have e2 := hc 20 (by omega) (by omega)
    have e3 := hc 21 (by omega) (by omega); have e4 := hc 22 (by omega) (by omega)
    have e5 := hc 23 (by omega) (by omega); have e6 := hc 24 (by omega) (by omega)
    have e7 := hc 25 (by omega) (by omega)
    rw [hbit_nv 1 (by omega), hbit_nv 0 (by omega)] at e1; rw [hbit_nv 2 (by omega), hbit_nv 1 (by omega)] at e2
    rw [hbit_nv 3 (by omega), hbit_nv 2 (by omega)] at e3; rw [hbit_nv 4 (by omega), hbit_nv 3 (by omega)] at e4
    rw [hbit_nv 5 (by omega), hbit_nv 4 (by omega)] at e5; rw [hbit_nv 6 (by omega), hbit_nv 5 (by omega)] at e6
    rw [hbit_nv 7 (by omega), hbit_nv 6 (by omega)] at e7; rw [hbit_nv 8 (by omega), hbit_nv 7 (by omega)] at h27
    have hlt9 : nv9 < 512 := Nat.mod_lt _ (by omega)
    cases h0 : nv9.testBit 0 with
    | false =>
      have b1 : nv9.testBit 1 = false := by rw [e1, h0]
      have b2 : nv9.testBit 2 = false := by rw [e2, b1]
      have b3 : nv9.testBit 3 = false := by rw [e3, b2]
      have b4 : nv9.testBit 4 = false := by rw [e4, b3]
      have b5 : nv9.testBit 5 = false := by rw [e5, b4]
      have b6 : nv9.testBit 6 = false := by rw [e6, b5]
      have b7 : nv9.testBit 7 = false := by rw [e7, b6]
      have b8 : nv9.testBit 8 = true := by rw [b7, Bool.xor_false] at h27; exact h27
      left; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 9
      · have hc9 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases hc9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [h0, b1, b2, b3, b4, b5, b6, b7, b8]; try decide)
      · rw [nat_testBit_lt_of_ge nv9 9 k hlt9 (by omega), nat_testBit_lt_of_ge 256 9 k (by decide) (by omega)]
    | true =>
      have b1 : nv9.testBit 1 = true := by rw [e1, h0]
      have b2 : nv9.testBit 2 = true := by rw [e2, b1]
      have b3 : nv9.testBit 3 = true := by rw [e3, b2]
      have b4 : nv9.testBit 4 = true := by rw [e4, b3]
      have b5 : nv9.testBit 5 = true := by rw [e5, b4]
      have b6 : nv9.testBit 6 = true := by rw [e6, b5]
      have b7 : nv9.testBit 7 = true := by rw [e7, b6]
      have b8 : nv9.testBit 8 = false := by rw [b7] at h27; cases h : nv9.testBit 8 <;> simp [h] at h27 ⊢
      right; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 9
      · have hc9 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases hc9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [h0, b1, b2, b3, b4, b5, b6, b7, b8]; try decide)
      · rw [nat_testBit_lt_of_ge nv9 9 k hlt9 (by omega), nat_testBit_lt_of_ge 255 9 k (by decide) (by omega)]
  have hv9_cases : v9 = 256 ∨ v9 = 255 ∨ v9 = 257 := by
    have hrel : (v9 + nv9) % 512 = 0 ∨ (v9 + nv9 + 1) % 512 = 0 := by
      have hv9_lt : v9 < 512 := Nat.mod_lt _ (by omega)
      have hnv9_lt : nv9 < 512 := Nat.mod_lt _ (by omega)
      by_cases hv0 : v.toNat = 0
      · left; have h1 : v9 = 0 := by simp [v9, hv0]
        have h2 : nv9 = 0 := by simp [nv9, hneg, hv0]
        omega
      · have hsum_eq : v.toNat + (-v).toNat = 2^32 := by omega
        have hdiv : (v.toNat + (-v).toNat) / 2^19 = 8192 := by rw [hsum_eq]
        have hc_add := nat_add_carry_spec v.toNat (-v).toNat 19
        rw [hdiv] at hc_add
        have hsum_q : v.toNat / 2^19 + (-v).toNat / 2^19 = 8192 ∨ v.toNat / 2^19 + (-v).toNat / 2^19 + 1 = 8192 := by
          by_cases hge : v.toNat % 2^19 + (-v).toNat % 2^19 ≥ 2^19 <;> simp only [hge, ↓reduceIte] at hc_add <;> omega
        rcases hsum_q with hq | hq
        · left; omega
        · right; omega
    rcases hnv9_cases with h | h <;> rw [h] at hrel <;> omega
  rw [hbit_v 5 (by omega), hbit_v 6 (by omega), hbit_v 7 (by omega), hbit_v 8 (by omega)]
  rcases hv9_cases with h | h | h <;> rw [h] <;> decide

theorem blake3_w10_4sign_law
    (a1_01 s13 a1_11 b1_11 c1_14 u5 P v : BitVec 32)
    (h_s13_to_a11 : ∀ k < 32, (xd a1_11 v).getLsbD ((k + 8) % 32) = (xd s13 (rotr32 a1_01 16 - rotr32 (a1_01 + 0x1dd01dd0#32) 16)).getLsbD k)
    (h_b11_eq_rol7_u5 : ∀ k < 32, (xd b1_11 (-v)).getLsbD ((k + 7) % 32) = (xd u5 P).getLsbD k)
    (h_u5_eq_c14 : (∀ k < 32, 12 ≤ k → k < 20 → (xd u5 P).getLsbD k = false) ∧
                   (xd u5 P).getLsbD 20 = true ∧
                   (xd u5 P).getLsbD 25 = (xd c1_14 P).getLsbD 25 ∧
                   (xd u5 P).getLsbD 26 = (xd c1_14 P).getLsbD 26)
    (h_bit0_parity :
      ((xd s13 (rotr32 a1_01 16 - rotr32 (a1_01 + 0x1dd01dd0#32) 16)).getLsbD 16 ^^
       (xd s13 (rotr32 a1_01 16 - rotr32 (a1_01 + 0x1dd01dd0#32) 16)).getLsbD 24) = (xd u5 P).getLsbD 0)
    (h_u5_bit0 : (xd u5 P).getLsbD 0 = true) :
    (P.getLsbD 26 ^^ P.getLsbD 25) = true := by
  let D := rotr32 a1_01 16 - rotr32 (a1_01 + 0x1dd01dd0#32) 16
  have h_s13 : ∀ k < 32, (xd a1_11 v).getLsbD ((k + 8) % 32) = (xd s13 D).getLsbD k := h_s13_to_a11
  have h_b0p : ((xd s13 D).getLsbD 16 ^^ (xd s13 D).getLsbD 24) = (xd u5 P).getLsbD 0 := h_bit0_parity
  obtain ⟨_, hD1819, hD24, hD25⟩ := r0_g1_t1_zero_s13_dp_bits a1_01
  have hD1819' : D.getLsbD 18 = D.getLsbD 19 := hD1819
  have hD24' : D.getLsbD 24 = false := hD24
  have hD25' : D.getLsbD 25 = true := hD25
  have hb11_zero : ∀ k, 19 ≤ k → k < 27 → (xd b1_11 (-v)).getLsbD k = false := by
    intro k hk1 hk2
    have h := h_b11_eq_rol7_u5 (k - 7) (by omega)
    rw [show (k - 7 + 7) % 32 = k by omega] at h; rw [h]
    exact h_u5_eq_c14.1 (k - 7) (by omega) (by omega) (by omega)
  have hb11_27 : (xd b1_11 (-v)).getLsbD 27 = true := by
    have h := h_b11_eq_rol7_u5 20 (by omega)
    rw [show (20 + 7) % 32 = 27 by decide, h_u5_eq_c14.2.1] at h; exact h
  have hnv_const : ∀ k, 19 ≤ k → k < 26 → (-v).getLsbD (k + 1) = (-v).getLsbD k := by
    intro k hk1 hk2
    have hstep := (lipmaa_moriai_step b1_11 (-v) k (by omega) (hb11_zero k hk1 (by omega))).2
    rw [hb11_zero (k + 1) (by omega) (by omega)] at hstep
    cases h1 : (-v).getLsbD (k + 1) <;> cases h2 : (-v).getLsbD k <;> simp [h1, h2] at hstep ⊢
  have hnv_27 : ((-v).getLsbD 27 ^^ (-v).getLsbD 26) = true := by
    have hstep := (lipmaa_moriai_step b1_11 (-v) 26 (by omega) (hb11_zero 26 (by omega) (by omega))).2
    rw [hb11_27] at hstep; exact hstep.symm
  obtain ⟨hv2524, hv2625, hv2726⟩ := neg_const_window_implies_v_bits_24_27 v hnv_const hnv_27
  have hs13_16 : (xd s13 D).getLsbD 16 = true := by
    cases h16 : (xd s13 D).getLsbD 16 with
    | true => rfl
    | false =>
      have ha24 : (xd a1_11 v).getLsbD 24 = false := by
        have h := h_s13 16 (by omega); rw [show (16 + 8) % 32 = 24 by decide, h16] at h; exact h
      have ha25 : (xd a1_11 v).getLsbD 25 = false := by rw [(lipmaa_moriai_step a1_11 v 24 (by omega) ha24).2, hv2524]; simp
      have ha26 : (xd a1_11 v).getLsbD 26 = false := by rw [(lipmaa_moriai_step a1_11 v 25 (by omega) ha25).2, hv2625]; simp
      have ha27 : (xd a1_11 v).getLsbD 27 = true := by rw [(lipmaa_moriai_step a1_11 v 26 (by omega) ha26).2, hv2726]
      have hs18 : (xd s13 D).getLsbD 18 = false := by
        have h := h_s13 18 (by omega); rw [show (18 + 8) % 32 = 26 by decide, ha26] at h; exact h.symm
      have hs19 : (xd s13 D).getLsbD 19 = true := by
        have h := h_s13 19 (by omega); rw [show (19 + 8) % 32 = 27 by decide, ha27] at h; exact h.symm
      have hcontra := (lipmaa_moriai_step s13 D 18 (by omega) hs18).2
      rw [hs19, hD1819'] at hcontra; simp at hcontra
  have hs13_24 : (xd s13 D).getLsbD 24 = false := by
    rw [hs13_16, h_u5_bit0] at h_b0p
    cases h24 : (xd s13 D).getLsbD 24 with
    | false => rfl
    | true => rw [h24] at h_b0p; exact Bool.noConfusion h_b0p
  have hs13_25 : (xd s13 D).getLsbD 25 = true := by
    rw [(lipmaa_moriai_step s13 D 24 (by omega) hs13_24).2, hD24', hD25']; rfl
  have ha0 : (xd a1_11 v).getLsbD 0 = false := by
    have h := h_s13 24 (by omega); rw [show (24 + 8) % 32 = 0 by decide, hs13_24] at h; exact h
  have ha1 : (xd a1_11 v).getLsbD 1 = true := by
    have h := h_s13 25 (by omega); rw [show (25 + 8) % 32 = 1 by decide, hs13_25] at h; exact h
  have hv0 : v.getLsbD 0 = false := by
    have h := xd_getLsbD a1_11 v 0 (by omega); rw [ha0] at h; simp only [carry, Bool.xor_false] at h; exact h.symm
  have hv1 : v.getLsbD 1 = true := by
    have h := (lipmaa_moriai_step a1_11 v 0 (by omega) ha0).2; rw [ha1, hv0, Bool.xor_false] at h; exact h.symm
  obtain ⟨hnv0, hnv1⟩ := neg_bits_01 v hv0 hv1
  have hb0 : (xd b1_11 (-v)).getLsbD 0 = false := by rw [xd_getLsbD b1_11 (-v) 0 (by omega), hnv0]; rfl
  have hb1 : (xd b1_11 (-v)).getLsbD 1 = true := by rw [(lipmaa_moriai_step b1_11 (-v) 0 (by omega) hb0).2, hnv0, hnv1]; rfl
  have hc25 : (xd c1_14 P).getLsbD 25 = false := by
    have h := h_b11_eq_rol7_u5 25 (by omega)
    rw [show (25 + 7) % 32 = 0 by decide, hb0, h_u5_eq_c14.2.2.1] at h; exact h.symm
  have hc26 : (xd c1_14 P).getLsbD 26 = true := by
    have h := h_b11_eq_rol7_u5 26 (by omega)
    rw [show (26 + 7) % 32 = 1 by decide, hb1, h_u5_eq_c14.2.2.2] at h; exact h.symm
  have hfin := (lipmaa_moriai_step c1_14 P 25 (by omega) hc25).2
  rw [hc26] at hfin; exact hfin.symm

def w10Valid4  : List (BitVec 32) := [0x22100000#32, 0x22300000#32, 0x1dd00000#32, 0x1df00000#32]
def w10Unsat4  : List (BitVec 32) := [0x21f00000#32, 0x21d00000#32, 0x1e300000#32, 0x1e100000#32]
def w10Valid8  : List (BitVec 32) := [0x22100000#32, 0x22300000#32, 0x1dd00000#32, 0x1df00000#32,
                                      0xe2100000#32, 0xe2300000#32, 0xddf00000#32, 0xddd00000#32]
def w10Unsat8  : List (BitVec 32) := [0x21f00000#32, 0x21d00000#32, 0x1e300000#32, 0x1e100000#32,
                                      0xe1f00000#32, 0xe1d00000#32, 0xde300000#32, 0xde100000#32]

theorem w10_exact_partition :
    (∀ P ∈ w10Valid4, (P.getLsbD 26 ^^ P.getLsbD 25) = true) ∧
    (∀ P ∈ w10Unsat4, (P.getLsbD 26 ^^ P.getLsbD 25) = false) ∧
    (∀ P ∈ w10Valid8, (P.getLsbD 26 ^^ P.getLsbD 25) = true) ∧
    (∀ P ∈ w10Unsat8, (P.getLsbD 26 ^^ P.getLsbD 25) = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP; simp only [w10Valid4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro P hP; simp only [w10Unsat4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro P hP; simp only [w10Valid8, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro P hP; simp only [w10Unsat8, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Blake3W10SignLaw

-- ============================================================================
-- SECTION 4 (Bonus): Lamb's |S12| Superconductor Identity (Universal BitVec 32)
-- ============================================================================

section LambSuperconductor

def S12Mask (E11 E11' E10 E10' E9 E9' : BitVec 32) : BitVec 32 :=
  let xE11 := E11' ^^^ E11
  let xE10 := E10' ^^^ E10
  let xE9  := E9'  ^^^ E9
  xE11 ||| (E11 &&& xE10) ||| ((~~~E11) &&& xE9)

theorem ch_xor_support_subset_S12 (E11 E11' E10 E10' E9 E9' : BitVec 32) :
    ((ch32 E11' E10' E9' ^^^ ch32 E11 E10 E9) &&& ~~~S12Mask E11 E11' E10 E10' E9 E9') = 0#32 := by
  have hb : ∀ a a' b b' c c' : Bool,
      ((((a' && b') ^^ (!a' && c')) ^^ ((a && b) ^^ (!a && c))) &&
       !(((a' ^^ a) || (a && (b' ^^ b))) || (!a && (c' ^^ c)))) = false := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ch32, S12Mask, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
             BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  exact hb _ _ _ _ _ _

theorem ch_xor_eq_S12_off_xE11 (E11 E11' E10 E10' E9 E9' : BitVec 32) :
    ((ch32 E11' E10' E9' ^^^ ch32 E11 E10 E9) &&& ~~~(E11' ^^^ E11)) =
    (S12Mask E11 E11' E10 E10' E9 E9' &&& ~~~(E11' ^^^ E11)) := by
  have hb : ∀ a a' b b' c c' : Bool,
      ((((a' && b') ^^ (!a' && c')) ^^ ((a && b) ^^ (!a && c))) && !(a' ^^ a)) =
      ((((a' ^^ a) || (a && (b' ^^ b))) || (!a && (c' ^^ c))) && !(a' ^^ a)) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ch32, S12Mask, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
             BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  exact hb _ _ _ _ _ _

theorem ch_xor_eq_S12_exact (E11 E11' E10 E10' E9 E9' : BitVec 32)
    (hflip : ((E11' ^^^ E11) &&& ch32 E11 (E9' ^^^ E10) (E10' ^^^ E9)) = (E11' ^^^ E11)) :
    (ch32 E11' E10' E9' ^^^ ch32 E11 E10 E9) = S12Mask E11 E11' E10 E10' E9 E9' := by
  have hb : ∀ a a' b b' c c' : Bool,
      ((a' ^^ a) && ((a && (c' ^^ b)) ^^ (!a && (b' ^^ c)))) = (a' ^^ a) →
      (((a' && b') ^^ (!a' && c')) ^^ ((a && b) ^^ (!a && c))) =
      (((a' ^^ a) || (a && (b' ^^ b))) || (!a && (c' ^^ c))) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hf := congrArg (fun v => v.getLsbD i) hflip
  simp only [ch32, S12Mask, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
             BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hf ⊢
  exact hb _ _ _ _ _ _ hf

theorem b31_delta_low_bits_zero (E11 : BitVec 32) (k : Nat) (hk : k ≤ 5) :
    ((E11 + 0x80000000#32) ^^^ E11).getLsbD k = false := by
  have hlt := E11.isLt
  have hdiv : ((E11.toNat + 2147483648) % 4294967296 / 2 ^ k) % 2 = (E11.toNat / 2 ^ k) % 2 := by
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [BitVec.getLsbD_xor, BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_add]
  have h32 : (0x80000000#32).toNat = 2147483648 := rfl
  rw [h32, nat_testBit_eq_mod2, nat_testBit_eq_mod2, show (2 : Nat) ^ 32 = 4294967296 by rfl, hdiv]
  cases decide ((E11.toNat / 2 ^ k) % 2 = 1) <;> rfl

end LambSuperconductor

end Sha256E8HyperAndBlake3SignProofs

-- ============================================================================
-- Axiom Audit (100% of public theorems strictly standard core axioms only!)
-- ============================================================================

#print axioms Sha256E8HyperAndBlake3SignProofs.constants_exact
#print axioms Sha256E8HyperAndBlake3SignProofs.chunk0_counts
#print axioms Sha256E8HyperAndBlake3SignProofs.chunk1_counts
#print axioms Sha256E8HyperAndBlake3SignProofs.chunk2_counts_uniform
#print axioms Sha256E8HyperAndBlake3SignProofs.validW11_iff_chunks
#print axioms Sha256E8HyperAndBlake3SignProofs.e8hyper_universal_kp_16_values
#print axioms Sha256E8HyperAndBlake3SignProofs.e8hyper_arith_4hi19_100pct
#print axioms Sha256E8HyperAndBlake3SignProofs.e8hyper_bucket_symmetry_involution
#print axioms Sha256E8HyperAndBlake3SignProofs.e8hyper_cardinality_and_4x_ratio
#print axioms Sha256E8HyperAndBlake3SignProofs.ledger_decomposition_exact
#print axioms Sha256E8HyperAndBlake3SignProofs.nested_sqrt_cert_valid
#print axioms Sha256E8HyperAndBlake3SignProofs.g_win_times_p_win_ge_neg_ln_061
#print axioms Sha256E8HyperAndBlake3SignProofs.amplification_8ece58b9_exact
#print axioms Sha256E8HyperAndBlake3SignProofs.r0_g1_t1_zero_s13_dp_bits
#print axioms Sha256E8HyperAndBlake3SignProofs.blake3_w10_4sign_law
#print axioms Sha256E8HyperAndBlake3SignProofs.w10_exact_partition
#print axioms Sha256E8HyperAndBlake3SignProofs.ch_xor_support_subset_S12
#print axioms Sha256E8HyperAndBlake3SignProofs.ch_xor_eq_S12_off_xE11
#print axioms Sha256E8HyperAndBlake3SignProofs.ch_xor_eq_S12_exact
#print axioms Sha256E8HyperAndBlake3SignProofs.b31_delta_low_bits_zero
