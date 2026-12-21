/-
  CtzFreezeAndB104LawsProofs.lean
  H188 — Pure-Kernel Lean 4 Proofs for:
    1. Complete `ctz(xE12) ∈ {0..32}` BackCapIn & R12-W Freeze / Sign-Pin Laws (`dW16 mod 2^13`, `dW12 mod 2^12`, `dW11 mod 2^3`)
    2. Exact `K31-NAF5` Structural Identities for `hw(xA14) ≤ 3`, `hw(xA10) ≤ 4`, `mc_neg = pop(-(dW9 + dS1_8))`
    3. Brand-New `0`-FN `B10` Algebraic Filters: `dE9`/`dA9` `ctz = 6`, `lo_ctz` soundness,
       `F1` 1-bit parity lock `dE10[0] = !(xE9[11] ^ xE9[25])`, and `F2`/`F2_plus`/`F3_r13` 6-state `(c, br10)` soundness

  Toolchain: standalone pure-kernel Lean 4 (zero external imports)
  Invariants: 0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 ofReduceBool, 0 custom axioms.

  Explicit Attribution:
    - Lamb (@lamb356): Wave 64–75B `hw(xA14) ≤ 3`, `hwA10 ≤ 4`, `E202`, `ctz(xE12)` freeze discovery on `0xc99f7719`,
      `dE9 mc`, `s14 = -s12` XOR4, `JointE8DP`.
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision track.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer architecture.
-/

namespace Sha256CtzXE12FreezeAndB10Filter

/-! ## 1. Pure-Kernel BitVec 32 Definitions (0 imports) -/

def H32 : BitVec 32 := 0x80000000#32
def Z0  : BitVec 32 := 0x06020000#32
def NEG_Z0 : BitVec 32 := 0xf9fe0000#32
def S0_FLIP_MASK : BitVec 32 := 0x11002000#32  -- 2^28 | 2^24 | 2^13
def S1_FLIP_MASK : BitVec 32 := 0x00205000#32  -- 2^21 | 2^14 | 2^12
def S1_E8_MASK   : BitVec 32 := 0x02100040#32  -- 2^25 | 2^20 | 2^6
def S0_A8_MASK   : BitVec 32 := 0x20040200#32  -- 2^29 | 2^18 | 2^9

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def dW16OfW17 (w17L : BitVec 32) : BitVec 32 :=
  0#32 - (s0_32 (w17L ^^^ H32) - s0_32 w17L)

def dW12OfW17 (w17L : BitVec 32) : BitVec 32 :=
  0#32 - (s1_32 (w17L ^^^ H32) - s1_32 w17L)

def dS1OfE8 (e8L : BitVec 32) : BitVec 32 :=
  S1_32 (e8L ^^^ H32) - S1_32 e8L

def dS0OfA8 (a8L : BitVec 32) : BitVec 32 :=
  S0_32 (a8L ^^^ H32) - S0_32 a8L

def sgn32 (y : BitVec 32) (i : Nat) : BitVec 32 :=
  if y.getLsbD i then 1#32 else 0xffffffff#32

def pop32 (x : BitVec 32) : Nat :=
  (List.range 32).foldl (fun acc b => acc + if x.getLsbD b then 1 else 0) 0

def w61Mc (x : BitVec 32) : Nat :=
  let m := (~~~(x ||| (x <<< 1))) &&& 0x7fffffff#32
  pop32 m

def shaT1 (h e f g k w : BitVec 32) : BitVec 32 :=
  h + S1_32 e + ch32 e f g + k + w

def shaT2 (a b c : BitVec 32) : BitVec 32 :=
  S0_32 a + maj32 a b c

/-! ## 2. Pure-Kernel Ring & Bit Helpers -/

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem bv32_add_neg (a : BitVec 32) : a + (-a) = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv32_neg_add (a : BitVec 32) : (-a) + a = 0#32 := by
  rw [BitVec.add_comm, bv32_add_neg]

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

private theorem bv32_add_sub_add_sub (a b c d : BitVec 32) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
      BitVec.sub_eq_add_neg a c, BitVec.sub_eq_add_neg b d,
      BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.add_assoc b (-c) (-d), BitVec.add_comm b (-c),
      BitVec.add_assoc (-c) b (-d), ← BitVec.add_assoc]

private theorem bv32_telescope3 (y y1 y2 y3 : BitVec 32) :
    0#32 - (y3 - y) = (y - y1) + (y1 - y2) + (y2 - y3) := by
  have h1 : (y - y1) + (y1 - y2) = y - y2 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        ← BitVec.add_assoc (-y1) y1 (-y2), bv32_neg_add, BitVec.zero_add,
        ← BitVec.sub_eq_add_neg]
  have h2 : (y - y2) + (y2 - y3) = y - y3 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        ← BitVec.add_assoc (-y2) y2 (-y3), bv32_neg_add, BitVec.zero_add,
        ← BitVec.sub_eq_add_neg]
  rw [h1, h2, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.sub_eq_add_neg,
      bv32_neg_add_distrib, BitVec.neg_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem bv32_getLsbD_of_ge (x : BitVec 32) (m : Nat) (hm : 32 ≤ m) :
    x.getLsbD m = false := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x.toNat < 2 ^ m := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hm)
  rw [Nat.div_eq_of_lt hlt]
  rfl

private theorem bv32_getLsbD_eq_mod_bit (x : BitVec 32) (i : Nat) :
    x.getLsbD i = decide ((x.toNat / 2 ^ i) % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

private theorem bv32_mod_eq_of_low_bits_eq (x y : BitVec 32) (c : Nat) (_hc : c ≤ 32)
    (h : ∀ i, i < c → x.getLsbD i = y.getLsbD i) :
    x.toNat % 2 ^ c = y.toNat % 2 ^ c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < c
  · simp only [hi, decide_true, Bool.true_and]
    exact h i hi
  · simp [hi]

private theorem bv32_low_bits_eq_of_mod_eq (x y : BitVec 32) (c : Nat)
    (h : x.toNat % 2 ^ c = y.toNat % 2 ^ c) :
    ∀ i, i < c → x.getLsbD i = y.getLsbD i := by
  intro i hi
  change x.toNat.testBit i = y.toNat.testBit i
  have ht := congrArg (fun n => n.testBit i) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at ht
  simp only [hi, decide_true, Bool.true_and] at ht
  exact ht

private theorem bv32_add_toNat_mod (x y : BitVec 32) (c : Nat) (hc : c ≤ 32) :
    (x + y).toNat % 2 ^ c = (x.toNat + y.toNat) % 2 ^ c := by
  rw [BitVec.toNat_add]
  have hd : 2 ^ c ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hc
  exact Nat.mod_mod_of_dvd (x.toNat + y.toNat) hd

private theorem bv32_sub_toNat_mod (x y : BitVec 32) (c : Nat) (hc : c ≤ 32) :
    (x - y).toNat % 2 ^ c = ((2 ^ 32 - y.toNat) + x.toNat) % 2 ^ c := by
  rw [BitVec.toNat_sub]
  have hd : 2 ^ c ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hc
  exact Nat.mod_mod_of_dvd ((2 ^ 32 - y.toNat) + x.toNat) hd

private theorem lt2_cases (x : Nat) (hx : x < 2) : x = 0 ∨ x = 1 := by omega

private theorem bv32_mask_getLsbD_true (k i : Nat) (hk : k ≤ 32) (hi : i < k) :
    (BitVec.ofNat 32 (2 ^ k - 1)).getLsbD i = true := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat]
  have hlt : 2 ^ k - 1 < 2 ^ 32 := by
    have h1 : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
    have h2 : 0 < 2 ^ k := two_pow_pos k
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem bv32_mask_toNat_testBit (k i : Nat) (hk : k ≤ 32) :
    (BitVec.ofNat 32 (2 ^ k - 1)).toNat.testBit i = decide (i < k) := by
  rw [BitVec.toNat_ofNat]
  have hlt : 2 ^ k - 1 < 2 ^ 32 := by
    have h1 : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
    have h2 : 0 < 2 ^ k := two_pow_pos k
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.testBit_two_pow_sub_one]

private theorem bv32_and_mask_eq_mod (z : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (z &&& BitVec.ofNat 32 (2 ^ k - 1)).toNat = z.toNat % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.toNat_and, Nat.testBit_and, Nat.testBit_mod_two_pow, bv32_mask_toNat_testBit k i hk]
  exact Bool.and_comm _ _

private theorem H32_getLsbD_low (i : Nat) (hi : i < 31) : H32.getLsbD i = false := by
  rw [BitVec.getLsbD]
  change (2 ^ 31).testBit i = false
  rw [Nat.testBit_two_pow]
  simp [show ¬(31 = i) by omega]

private theorem nat_sub_mod_eq_zero_iff (a b m : Nat) (ha : a < m) (_hb : b < m) (hd : 0 < m)
    (c : Nat) (hcd : c ∣ m) :
    ((m - a) + b) % c = 0 ↔ b % c = a % c := by
  rcases hcd with ⟨q, hq⟩
  have hpos : 0 < c := by
    cases c with
    | zero => simp [hq] at hd
    | succ k => omega
  have hbm : b % c < c := Nat.mod_lt b hpos
  have ham : a % c < c := Nat.mod_lt a hpos
  have h1 : ((m - a) + b) % c = (b % c + (c - a % c) % c) % c := by
    rw [Nat.add_comm (m - a) b]
    have hma : (m - a) % c = (c - a % c) % c := by
      have hap : a = (a / c) * c + a % c := by rw [Nat.mul_comm]; exact (Nat.div_add_mod a c).symm
      have hq_ge : a / c < q := by
        cases Nat.lt_or_ge (a / c) q with
        | inl hlt => exact hlt
        | inr hge =>
          have hmul : q * c ≤ (a / c) * c := Nat.mul_le_mul_right c hge
          rw [Nat.mul_comm c q] at hq; omega
      have heq : m - a = (q - 1 - a / c) * c + (c - a % c) := by
        rw [hq]
        have hqeq : q = (q - 1 - a / c) + 1 + a / c := by omega
        calc c * q - a = q * c - a := by rw [Nat.mul_comm]
          _ = ((q - 1 - a / c) + 1 + a / c) * c - ((a / c) * c + a % c) := by rw [← hqeq, ← hap]
          _ = (q - 1 - a / c) * c + c + (a / c) * c - ((a / c) * c + a % c) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          _ = (q - 1 - a / c) * c + (c - a % c) := by omega
      rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [Nat.add_mod, hma]
  rw [h1]
  constructor
  · intro hz
    by_cases ha0 : a % c = 0
    · rw [ha0] at hz ⊢; simp [Nat.mod_self] at hz; exact hz
    · have hsub : c - a % c < c := by omega
      rw [Nat.mod_eq_of_lt hsub] at hz
      have : b % c + (c - a % c) < 2 * c := by omega
      by_cases hlt : b % c + (c - a % c) < c
      · rw [Nat.mod_eq_of_lt hlt] at hz; omega
      · have heq : b % c + (c - a % c) = c + (b % c - a % c) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
  · intro he
    rw [he]
    by_cases ha0 : a % c = 0
    · simp [ha0]
    · have hsub : c - a % c < c := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have : a % c + (c - a % c) = c := by omega
      rw [this, Nat.mod_self]

/-- Pure-kernel exact theorem: `ctz(y - x) == ctz(x ^^^ y)` prefix equivalence for all `c ≤ 32`. -/
theorem sub_low_zero_iff_xor_low_zero (x y : BitVec 32) (c : Nat) (hc : c ≤ 32) :
    (∀ i, i < c → (y - x).getLsbD i = false) ↔ (∀ i, i < c → (x ^^^ y).getLsbD i = false) := by
  have hd : 2 ^ c ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hc
  have hmod_sub := bv32_sub_toNat_mod y x c hc
  constructor
  · intro h
    have hz : (y - x).toNat % 2 ^ c = 0 := by
      have := bv32_mod_eq_of_low_bits_eq (y - x) 0#32 c hc (fun i hi => by
        rw [h i hi]; simp [BitVec.getLsbD])
      simpa using this
    rw [hmod_sub] at hz
    have hxy := (nat_sub_mod_eq_zero_iff x.toNat y.toNat (2 ^ 32) x.isLt y.isLt (by decide) (2 ^ c) hd).mp hz
    have hbits := bv32_low_bits_eq_of_mod_eq y x c hxy
    intro i hi
    rw [BitVec.getLsbD_xor, hbits i hi, Bool.xor_self]
  · intro h
    have hbits : ∀ i, i < c → y.getLsbD i = x.getLsbD i := by
      intro i hi
      have hx := h i hi
      rw [BitVec.getLsbD_xor] at hx
      cases hxl : x.getLsbD i <;> cases hyl : y.getLsbD i <;> simp_all
    have hxy := bv32_mod_eq_of_low_bits_eq y x c hc hbits
    have hz := (nat_sub_mod_eq_zero_iff x.toNat y.toNat (2 ^ 32) x.isLt y.isLt (by decide) (2 ^ c) hd).mpr hxy
    rw [← hmod_sub] at hz
    intro i hi
    have := bv32_low_bits_eq_of_mod_eq (y - x) 0#32 c (by simpa using hz) i hi
    simpa [BitVec.getLsbD] using this

/-- If `x` and `y` agree on all bits `< c`, then `(y - x)[c] = (x ^^^ y)[c]` unconditionally.
    Combined with `sub_low_zero_iff_xor_low_zero`, this proves `ctz(x ^^^ y) = ctz(y - x)` for all `x, y : BitVec 32`! -/
theorem sub_bit_eq_xor_bit_of_low_eq (x y : BitVec 32) (c : Nat) (hc : c < 32)
    (h : ∀ i, i < c → (x ^^^ y).getLsbD i = false) :
    (y - x).getLsbD c = (x ^^^ y).getLsbD c := by
  have hbits : ∀ i, i < c → y.getLsbD i = x.getLsbD i := by
    intro i hi
    have hx := h i hi
    rw [BitVec.getLsbD_xor] at hx
    cases hxl : x.getLsbD i <;> cases hyl : y.getLsbD i <;> simp_all
  have hmod : y.toNat % 2 ^ c = x.toNat % 2 ^ c := bv32_mod_eq_of_low_bits_eq y x c (Nat.le_of_lt hc) hbits
  have hsub_mod : (y - x).toNat % 2 ^ (c + 1) = ((2 ^ 32 - x.toNat) + y.toNat) % 2 ^ (c + 1) :=
    bv32_sub_toNat_mod y x (c + 1) (by omega)
  have hpos_c : 0 < 2 ^ c := two_pow_pos c
  have hpc1 : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
  have hdx : x.toNat = 2 ^ c * (x.toNat / 2 ^ c) + x.toNat % 2 ^ c := (Nat.div_add_mod _ _).symm
  have hdy : y.toNat = 2 ^ c * (y.toNat / 2 ^ c) + y.toNat % 2 ^ c := (Nat.div_add_mod _ _).symm
  have hd_pow : 2 ^ (c + 1) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  rcases hd_pow with ⟨q, hq⟩
  have h2 : 2 ^ 32 = 2 ^ c * (2 * q) := by
    rw [hq, hpc1, Nat.mul_assoc]
  have hx_div_le : x.toNat / 2 ^ c ≤ 2 * q := by
    have hx_le : x.toNat ≤ 2 ^ 32 := Nat.le_of_lt x.isLt
    have h1 : 2 ^ c * (x.toNat / 2 ^ c) ≤ 2 ^ c * (2 * q) := by rw [← h2]; omega
    exact Nat.le_of_mul_le_mul_left h1 hpos_c
  have hmod_eq : ((2 ^ 32 - x.toNat) + y.toNat) % 2 ^ (c + 1) =
      (2 ^ c * (2 * q - x.toNat / 2 ^ c + y.toNat / 2 ^ c)) % 2 ^ (c + 1) := by
    have hdiff : (2 ^ 32 - x.toNat) + y.toNat =
        2 ^ c * (2 * q - x.toNat / 2 ^ c + y.toNat / 2 ^ c) := by
      have h1 : 2 ^ 32 - x.toNat + y.toNat =
          (2 ^ c * (2 * q) - 2 ^ c * (x.toNat / 2 ^ c)) + 2 ^ c * (y.toNat / 2 ^ c) := by
        have hstep : x.toNat + (2 ^ c * (2 * q) - 2 ^ c * (x.toNat / 2 ^ c)) =
            2 ^ c * (2 * q) + x.toNat % 2 ^ c := by
          have hmle : 2 ^ c * (x.toNat / 2 ^ c) ≤ 2 ^ c * (2 * q) :=
            Nat.mul_le_mul_left (2 ^ c) hx_div_le
          omega
        have hsub : 2 ^ 32 - x.toNat + x.toNat % 2 ^ c =
            2 ^ c * (2 * q) - 2 ^ c * (x.toNat / 2 ^ c) := by
          have hxlt : x.toNat ≤ 2 ^ 32 := Nat.le_of_lt x.isLt
          omega
        calc 2 ^ 32 - x.toNat + y.toNat
            = 2 ^ 32 - x.toNat + (2 ^ c * (y.toNat / 2 ^ c) + y.toNat % 2 ^ c) := by rw [← hdy]
          _ = (2 ^ 32 - x.toNat + x.toNat % 2 ^ c) + 2 ^ c * (y.toNat / 2 ^ c) := by rw [hmod]; omega
          _ = (2 ^ c * (2 * q) - 2 ^ c * (x.toNat / 2 ^ c)) + 2 ^ c * (y.toNat / 2 ^ c) := by rw [hsub]
      rw [h1, ← Nat.mul_sub_left_distrib, ← Nat.mul_add]
    rw [hdiff]
  have hbit_lhs : (y - x).getLsbD c = decide ((((y - x).toNat % 2 ^ (c + 1)) / 2 ^ c) % 2 = 1) := by
    rw [bv32_getLsbD_eq_mod_bit, hpc1, Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [hbit_lhs, hsub_mod, hmod_eq, hpc1, Nat.mod_mul_right_div_self]
  have hdiv_cancel : (2 ^ c * (2 * q - x.toNat / 2 ^ c + y.toNat / 2 ^ c)) / 2 ^ c =
      2 * q - x.toNat / 2 ^ c + y.toNat / 2 ^ c := Nat.mul_div_cancel_left _ hpos_c
  rw [hdiv_cancel, BitVec.getLsbD_xor, bv32_getLsbD_eq_mod_bit, bv32_getLsbD_eq_mod_bit]
  have hpar : (2 * q - x.toNat / 2 ^ c + y.toNat / 2 ^ c) % 2 =
      (x.toNat / 2 ^ c + y.toNat / 2 ^ c) % 2 := by omega
  rw [hpar]
  rcases lt2_cases ((x.toNat / 2 ^ c) % 2) (by omega) with hxm | hxm <;>
  rcases lt2_cases ((y.toNat / 2 ^ c) % 2) (by omega) with hym | hym <;>
  simp [Nat.add_mod, hxm, hym]

/-! ## 3. Pure-Kernel Rotation / Sigma XOR Linearity & Exact `dW16`, `dW12`, `dS1_8`, `dS0_8` Formulas -/

private theorem rotr32_xor (x y : BitVec 32) (n : Nat) (hn : n < 32) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold rotr32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - n
  · simp [h]
  · rw [bv32_getLsbD_of_ge x (n + i) (by omega),
        bv32_getLsbD_of_ge y (n + i) (by omega)]
    simp [h]

private theorem ushiftRight_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem xor3_distrib (a b c d e f : BitVec 32) :
    (a ^^^ b) ^^^ (c ^^^ d) ^^^ (e ^^^ f) = (a ^^^ c ^^^ e) ^^^ (b ^^^ d ^^^ f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
  cases d.getLsbD i <;> cases e.getLsbD i <;> cases f.getLsbD i <;> rfl

theorem s0_32_xor (x y : BitVec 32) : s0_32 (x ^^^ y) = s0_32 x ^^^ s0_32 y := by
  unfold s0_32
  rw [rotr32_xor x y 7 (by omega), rotr32_xor x y 18 (by omega), ushiftRight_xor]
  exact xor3_distrib _ _ _ _ _ _

theorem s1_32_xor (x y : BitVec 32) : s1_32 (x ^^^ y) = s1_32 x ^^^ s1_32 y := by
  unfold s1_32
  rw [rotr32_xor x y 17 (by omega), rotr32_xor x y 19 (by omega), ushiftRight_xor]
  exact xor3_distrib _ _ _ _ _ _

theorem S0_32_xor (x y : BitVec 32) : S0_32 (x ^^^ y) = S0_32 x ^^^ S0_32 y := by
  unfold S0_32
  rw [rotr32_xor x y 2 (by omega), rotr32_xor x y 13 (by omega), rotr32_xor x y 22 (by omega)]
  exact xor3_distrib _ _ _ _ _ _

theorem S1_32_xor (x y : BitVec 32) : S1_32 (x ^^^ y) = S1_32 x ^^^ S1_32 y := by
  unfold S1_32
  rw [rotr32_xor x y 6 (by omega), rotr32_xor x y 11 (by omega), rotr32_xor x y 25 (by omega)]
  exact xor3_distrib _ _ _ _ _ _

theorem s0_H32_eq : s0_32 H32 = S0_FLIP_MASK := rfl
theorem s1_H32_eq : s1_32 H32 = S1_FLIP_MASK := rfl
theorem S1_H32_eq : S1_32 H32 = S1_E8_MASK := rfl
theorem S0_H32_eq : S0_32 H32 = S0_A8_MASK := rfl

theorem s0_flip_bit31 (w : BitVec 32) : s0_32 (w ^^^ H32) = s0_32 w ^^^ S0_FLIP_MASK := by
  rw [s0_32_xor, s0_H32_eq]

theorem s1_flip_bit31 (w : BitVec 32) : s1_32 (w ^^^ H32) = s1_32 w ^^^ S1_FLIP_MASK := by
  rw [s1_32_xor, s1_H32_eq]

theorem S1_flip_bit31 (e : BitVec 32) : S1_32 (e ^^^ H32) = S1_32 e ^^^ S1_E8_MASK := by
  rw [S1_32_xor, S1_H32_eq]

theorem S0_flip_bit31 (a : BitVec 32) : S0_32 (a ^^^ H32) = S0_32 a ^^^ S0_A8_MASK := by
  rw [S0_32_xor, S0_H32_eq]

/-- Single-bit XOR-to-subtraction identity (0 carry crosses out of bit `k`). -/
private theorem single_bit_xor_sub (y : BitVec 32) (k : Nat) (hk : k < 32) :
    y - (y ^^^ (1#32 <<< k)) =
      if y.getLsbD k then (1#32 <<< k) else 0#32 - (1#32 <<< k) := by
  have hlt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hk
  have hmask_nat : (1#32 <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (1 * 2 ^ k) % 2 ^ 32 = 2 ^ k
    rw [Nat.one_mul, Nat.mod_eq_of_lt hlt]
  have hpow_pos : 0 < 2 ^ k := two_pow_pos k
  have hmod_lt : y.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpow_pos
  have hdiv_add : y.toNat = 2 ^ k * (y.toNat / 2 ^ k) + y.toNat % 2 ^ k :=
    (Nat.div_add_mod y.toNat (2 ^ k)).symm
  have hq_decomp : y.toNat / 2 ^ k = 2 * (y.toNat / 2 ^ k / 2) + (y.toNat / 2 ^ k) % 2 :=
    (Nat.div_add_mod (y.toNat / 2 ^ k) 2).symm
  have hdiv_pow_k : ∀ q, (q * 2 ^ k + y.toNat % 2 ^ k) / 2 ^ k = q := by
    intro q
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hmod_lt, Nat.zero_add]
  have hdiv_eq_of_same_parity : ∀ (a b i : Nat), k < i →
      (a = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k) →
      (b = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) →
      a / 2 ^ i = b / 2 ^ i := by
    intro a b i hki ha hb
    have h2 : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hd2 : 2 ∣ 2 ^ (i - k) := by
      have : i - k = 1 + (i - k - 1) := by omega
      rw [this, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 2 _
    rcases hd2 with ⟨t, ht⟩
    rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ha, hb, Nat.mul_comm (2 ^ k), Nat.mul_comm (2 ^ k),
        hdiv_pow_k, hdiv_pow_k, ht, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  have hlow_mod : ∀ (a b i : Nat), i < k →
      a = b + 2 ^ k → a / 2 ^ i % 2 = b / 2 ^ i % 2 := by
    intro a b i hik hab
    have hm2 : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rcases hm2 with ⟨m2, hm2⟩
    have hpos_i : 0 < 2 ^ i := two_pow_pos i
    rw [hab, hm2, Nat.pow_succ, Nat.mul_assoc,
        Nat.add_mul_div_left _ _ hpos_i, Nat.add_mul_mod_self_left]
  cases hb : y.getLsbD k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hq0 : (y.toNat / 2 ^ k) % 2 = 0 := by
      rw [bv32_getLsbD_eq_mod_bit] at hb
      have : ¬ ((y.toNat / 2 ^ k) % 2 = 1) := by simpa using hb
      omega
    have hy_val : y.toNat = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k := by
      have hq0' : y.toNat / 2 ^ k = 2 * (y.toNat / 2 ^ k / 2) := by omega
      exact hdiv_add.trans (congrArg (fun t => 2 ^ k * t + y.toNat % 2 ^ k) hq0')
    have hyx_val : (y ^^^ (1#32 <<< k)).toNat = y.toNat + 2 ^ k := by
      have h1 : (y ^^^ (1#32 <<< k)).toNat =
          2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [BitVec.toNat_xor, hmask_nat, Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hlt_i : i < k
        · simp only [show ¬(k = i) by omega, decide_false, Bool.xor_false]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hstep : 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k = y.toNat + 2 ^ k := by
            calc 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k
                = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + 2 ^ k + y.toNat % 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
              _ = (2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) + 2 ^ k := by omega
              _ = y.toNat + 2 ^ k := by rw [← hy_val]
          exact congrArg (fun x => decide (x = 1)) (hlow_mod _ y.toNat i hlt_i hstep).symm
        · by_cases heq_i : i = k
          · subst heq_i
            simp only [decide_true, Bool.xor_true, Nat.testBit_eq_decide_div_mod_eq, hq0]
            rw [Nat.mul_comm (2 ^ i), hdiv_pow_k]
            simp
          · have hgt_i : k < i := by omega
            simp only [show ¬(k = i) by omega, decide_false, Bool.xor_false]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hd := hdiv_eq_of_same_parity (2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k) y.toNat i hgt_i rfl hy_val
            rw [hd]
      calc (y ^^^ (1#32 <<< k)).toNat
          = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k := h1
        _ = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + 2 ^ k + y.toNat % 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
        _ = (2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) + 2 ^ k := by omega
        _ = y.toNat + 2 ^ k := by rw [← hy_val]
    have hsum : y + (1#32 <<< k) = y ^^^ (1#32 <<< k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hmask_nat, hyx_val, Nat.mod_eq_of_lt (by
        rw [← hyx_val]; exact (y ^^^ (1#32 <<< k)).isLt)]
    have hres : (0#32 - (1#32 <<< k)) + (y ^^^ (1#32 <<< k)) = y := by
      rw [← hsum, BitVec.sub_eq_add_neg, BitVec.zero_add,
          BitVec.add_comm y (1#32 <<< k), ← BitVec.add_assoc,
          bv32_neg_add, BitVec.zero_add]
    exact ((bv32_add_sub_cancel_iff (y ^^^ (1#32 <<< k)) (0#32 - (1#32 <<< k)) y).mp
      (by rw [BitVec.add_comm]; exact hres)).symm
  · simp only [↓reduceIte]
    have hq1 : (y.toNat / 2 ^ k) % 2 = 1 := by
      rw [bv32_getLsbD_eq_mod_bit] at hb
      exact of_decide_eq_true hb
    have hy_val : y.toNat = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k := by
      have hq1' : y.toNat / 2 ^ k = 2 * (y.toNat / 2 ^ k / 2) + 1 := by omega
      exact hdiv_add.trans (congrArg (fun t => 2 ^ k * t + y.toNat % 2 ^ k) hq1')
    have hyx_val : (y ^^^ (1#32 <<< k)).toNat + 2 ^ k = y.toNat := by
      have h1 : (y ^^^ (1#32 <<< k)).toNat =
          2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [BitVec.toNat_xor, hmask_nat, Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hlt_i : i < k
        · simp only [show ¬(k = i) by omega, decide_false, Bool.xor_false]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hstep : y.toNat = (2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) + 2 ^ k := by
            calc y.toNat
                = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k := hy_val
              _ = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + 2 ^ k + y.toNat % 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
              _ = (2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) + 2 ^ k := by omega
          exact congrArg (fun x => decide (x = 1)) (hlow_mod y.toNat _ i hlt_i hstep)
        · by_cases heq_i : i = k
          · subst heq_i
            simp only [decide_true, Bool.xor_true, Nat.testBit_eq_decide_div_mod_eq, hq1]
            rw [Nat.mul_comm (2 ^ i), hdiv_pow_k]
            simp
          · have hgt_i : k < i := by omega
            simp only [show ¬(k = i) by omega, decide_false, Bool.xor_false]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hd := hdiv_eq_of_same_parity y.toNat (2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) i hgt_i hy_val rfl
            rw [hd]
      calc (y ^^^ (1#32 <<< k)).toNat + 2 ^ k
          = (2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + y.toNat % 2 ^ k) + 2 ^ k := by rw [h1]
        _ = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2)) + 2 ^ k + y.toNat % 2 ^ k := by omega
        _ = 2 ^ k * (2 * (y.toNat / 2 ^ k / 2) + 1) + y.toNat % 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
        _ = y.toNat := hy_val.symm
    have hsum : (y ^^^ (1#32 <<< k)) + (1#32 <<< k) = y := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hmask_nat, hyx_val, Nat.mod_eq_of_lt y.isLt]
    exact ((bv32_add_sub_cancel_iff (y ^^^ (1#32 <<< k)) (1#32 <<< k) y).mp hsum).symm

private theorem xor3_mask_decomp (y : BitVec 32) (a b c : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0#32 - ((y ^^^ ((1#32 <<< a) ||| (1#32 <<< b) ||| (1#32 <<< c))) - y) =
      sgn32 y a * (1#32 <<< a) + sgn32 y b * (1#32 <<< b) + sgn32 y c * (1#32 <<< c) := by
  let ma := 1#32 <<< a
  let mb := 1#32 <<< b
  let mc := 1#32 <<< c
  have h_get_bit : ∀ (j i : Nat), j < 32 → i < 32 → (1#32 <<< j).getLsbD i = decide (i = j) := by
    intro j i hj hi
    rw [BitVec.getLsbD_shiftLeft]
    by_cases h : i < j
    · simp [h, show ¬(i = j) by omega]
    · simp only [hi, decide_true, Bool.true_and, h, decide_false, Bool.not_false, Bool.true_and]
      change (1#32).getLsbD (i - j) = decide (i = j)
      by_cases he : i = j
      · subst he; simp
      · have hpos : 0 < i - j := by omega
        have hlt2 : 1 < 2 ^ (i - j) := by
          have : 2 ^ 1 ≤ 2 ^ (i - j) := Nat.pow_le_pow_right (by omega) hpos
          omega
        have hdiv0 : (1#32).toNat / 2 ^ (i - j) = 0 := Nat.div_eq_of_lt hlt2
        rw [bv32_getLsbD_eq_mod_bit, hdiv0]; simp [he]
  have hmask : y ^^^ (ma ||| mb ||| mc) = ((y ^^^ ma) ^^^ mb) ^^^ mc := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, ma, mb, mc,
               h_get_bit a i ha hi, h_get_bit b i hb hi, h_get_bit c i hc hi]
    by_cases hia : i = a
    · subst hia; simp [hab, hac]
    · by_cases hib : i = b
      · subst hib; simp [hia, hbc]
      · by_cases hic : i = c
        · subst hic; simp [hia, hib]
        · simp [hia, hib, hic]
  have hy1_b : (y ^^^ ma).getLsbD b = y.getLsbD b := by
    rw [BitVec.getLsbD_xor, h_get_bit a b ha hb, decide_eq_false hab.symm]; simp
  have hy2_c : ((y ^^^ ma) ^^^ mb).getLsbD c = y.getLsbD c := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h_get_bit a c ha hc, h_get_bit b c hb hc,
        decide_eq_false hac.symm, decide_eq_false hbc.symm]; simp
  have hstep : ∀ (z : BitVec 32) (k : Nat), k < 32 →
      z - (z ^^^ (1#32 <<< k)) = sgn32 z k * (1#32 <<< k) := by
    intro z k hk
    rw [single_bit_xor_sub z k hk]
    unfold sgn32
    cases z.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : (0xffffffff#32 : BitVec 32) = -1#32 := rfl
      rw [this, BitVec.neg_mul, BitVec.one_mul, BitVec.sub_eq_add_neg, BitVec.zero_add]
    · simp only [↓reduceIte, BitVec.one_mul]
  rw [hmask, bv32_telescope3 y (y ^^^ ma) ((y ^^^ ma) ^^^ mb) (((y ^^^ ma) ^^^ mb) ^^^ mc),
      hstep y a ha, hstep (y ^^^ ma) b hb, hstep ((y ^^^ ma) ^^^ mb) c hc]
  unfold sgn32
  rw [hy1_b, hy2_c]

/-- Exact 3-sign decomposition of `dW16 = -ds0(W17)` for ALL `2^32` values of `W[17]`. -/
theorem dW16_exact_decomp (w17L : BitVec 32) :
    dW16OfW17 w17L =
      sgn32 (s0_32 w17L) 28 * (1#32 <<< 28) +
      sgn32 (s0_32 w17L) 24 * (1#32 <<< 24) +
      sgn32 (s0_32 w17L) 13 * (1#32 <<< 13) := by
  unfold dW16OfW17
  rw [s0_flip_bit31]
  have hm : S0_FLIP_MASK = (1#32 <<< 28) ||| (1#32 <<< 24) ||| (1#32 <<< 13) := rfl
  rw [hm]
  exact xor3_mask_decomp (s0_32 w17L) 28 24 13 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Exact 3-sign decomposition of `dW12 = -ds1(W17)` for ALL `2^32` values of `W[17]`. -/
theorem dW12_exact_decomp (w17L : BitVec 32) :
    dW12OfW17 w17L =
      sgn32 (s1_32 w17L) 21 * (1#32 <<< 21) +
      sgn32 (s1_32 w17L) 14 * (1#32 <<< 14) +
      sgn32 (s1_32 w17L) 12 * (1#32 <<< 12) := by
  unfold dW12OfW17
  rw [s1_flip_bit31]
  have hm : S1_FLIP_MASK = (1#32 <<< 21) ||| (1#32 <<< 14) ||| (1#32 <<< 12) := rfl
  rw [hm]
  exact xor3_mask_decomp (s1_32 w17L) 21 14 12 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Exact 3-sign decomposition of `dS1(E8)` for ALL `2^32` values of `E[8]`. -/
theorem dS1OfE8_exact_decomp (e8L : BitVec 32) :
    0#32 - dS1OfE8 e8L =
      sgn32 (S1_32 e8L) 25 * (1#32 <<< 25) +
      sgn32 (S1_32 e8L) 20 * (1#32 <<< 20) +
      sgn32 (S1_32 e8L) 6 * (1#32 <<< 6) := by
  unfold dS1OfE8
  rw [S1_flip_bit31]
  have hm : S1_E8_MASK = (1#32 <<< 25) ||| (1#32 <<< 20) ||| (1#32 <<< 6) := rfl
  rw [hm]
  exact xor3_mask_decomp (S1_32 e8L) 25 20 6 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Exact 3-sign decomposition of `dS0(A8)` for ALL `2^32` values of `A[8]`. -/
theorem dS0OfA8_exact_decomp (a8L : BitVec 32) :
    0#32 - dS0OfA8 a8L =
      sgn32 (S0_32 a8L) 29 * (1#32 <<< 29) +
      sgn32 (S0_32 a8L) 18 * (1#32 <<< 18) +
      sgn32 (S0_32 a8L) 9 * (1#32 <<< 9) := by
  unfold dS0OfA8
  rw [S0_flip_bit31]
  have hm : S0_A8_MASK = (1#32 <<< 29) ||| (1#32 <<< 18) ||| (1#32 <<< 9) := rfl
  rw [hm]
  exact xor3_mask_decomp (S0_32 a8L) 29 18 9 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-! ## 4. Part 1 — Complete `ctz(xE12) ∈ {0..32}` Freeze & Sign-Pin Laws -/

/-- All 8 possible values of `dW16 = -ds0(W[17])` satisfy `dW16 &&& 0x3fff = 0x2000` (so `ctz(dW16) = 13` ALWAYS!). -/
theorem dW16_mod_14_eq_2000 (w17L : BitVec 32) :
    dW16OfW17 w17L &&& 0x3fff#32 = 0x2000#32 := by
  rw [dW16_exact_decomp]
  unfold sgn32
  cases (s0_32 w17L).getLsbD 28 <;> cases (s0_32 w17L).getLsbD 24 <;> cases (s0_32 w17L).getLsbD 13 <;> decide

theorem dW16_mod_13_zero (w17L : BitVec 32) :
    ∀ i, i < 13 → (dW16OfW17 w17L).getLsbD i = false := by
  intro i hi
  have h := congrArg (fun z => z.getLsbD i) (dW16_mod_14_eq_2000 w17L)
  rw [BitVec.getLsbD_and] at h
  have hm : (0x3fff#32 : BitVec 32).getLsbD i = true :=
    bv32_mask_getLsbD_true 14 i (by omega) (by omega)
  have hr : (0x2000#32 : BitVec 32).getLsbD i = false := by
    rw [BitVec.getLsbD]
    change (2 ^ 13).testBit i = false
    rw [Nat.testBit_two_pow]; simp [show ¬(13 = i) by omega]
  rw [hm, Bool.and_true, hr] at h
  exact h

/-- All 8 possible values of `dW12 = -ds1(W[17])` satisfy `dW12 &&& 0x1fff = 0x1000` (so `ctz(dW12) = 12` ALWAYS!). -/
theorem dW12_mod_13_eq_1000 (w17L : BitVec 32) :
    dW12OfW17 w17L &&& 0x1fff#32 = 0x1000#32 := by
  rw [dW12_exact_decomp]
  unfold sgn32
  cases (s1_32 w17L).getLsbD 21 <;> cases (s1_32 w17L).getLsbD 14 <;> cases (s1_32 w17L).getLsbD 12 <;> decide

/-- Exact `dW16` sign-pin laws (pure-kernel verified over all 8 values):
    - `dW16[14] = !s13`  (`c ≥ 15` pins `s13`)
    - `dW16[24] =  s13`, `dW16[25] = !s24`  (`c ≥ 26` directly pins `s24`, independent of `s13`!)
    - `dW16[28] =  s24`, `dW16[29] = !s28`  (`c ≥ 30` directly pins `s28`, independent of `s13, s24`!) -/
theorem dW16_bit14_eq_not_s13 (w17L : BitVec 32) :
    (dW16OfW17 w17L).getLsbD 14 = !((s0_32 w17L).getLsbD 13) := by
  rw [dW16_exact_decomp]
  unfold sgn32
  cases (s0_32 w17L).getLsbD 28 <;> cases (s0_32 w17L).getLsbD 24 <;> cases (s0_32 w17L).getLsbD 13 <;> decide

theorem dW16_bit24_eq_s13 (w17L : BitVec 32) :
    (dW16OfW17 w17L).getLsbD 24 = (s0_32 w17L).getLsbD 13 := by
  rw [dW16_exact_decomp]
  unfold sgn32
  cases (s0_32 w17L).getLsbD 28 <;> cases (s0_32 w17L).getLsbD 24 <;> cases (s0_32 w17L).getLsbD 13 <;> decide

theorem dW16_bit25_eq_not_s24 (w17L : BitVec 32) :
    (dW16OfW17 w17L).getLsbD 25 = !((s0_32 w17L).getLsbD 24) := by
  rw [dW16_exact_decomp]
  unfold sgn32
  cases (s0_32 w17L).getLsbD 28 <;> cases (s0_32 w17L).getLsbD 24 <;> cases (s0_32 w17L).getLsbD 13 <;> decide

theorem dW16_bit28_eq_s24 (w17L : BitVec 32) :
    (dW16OfW17 w17L).getLsbD 28 = (s0_32 w17L).getLsbD 24 := by
  rw [dW16_exact_decomp]
  unfold sgn32
  cases (s0_32 w17L).getLsbD 28 <;> cases (s0_32 w17L).getLsbD 24 <;> cases (s0_32 w17L).getLsbD 13 <;> decide

theorem dW16_bit29_eq_not_s28 (w17L : BitVec 32) :
    (dW16OfW17 w17L).getLsbD 29 = !((s0_32 w17L).getLsbD 28) := by
  rw [dW16_exact_decomp]
  unfold sgn32
  cases (s0_32 w17L).getLsbD 28 <;> cases (s0_32 w17L).getLsbD 24 <;> cases (s0_32 w17L).getLsbD 13 <;> decide

/-- Exact `dW12` sign-pin laws (pure-kernel verified over all 8 values):
    - `dW12[13] = !s12`  (`c ≥ 14` pins `s12`)
    - `dW12[14] =  s12`, `dW12[15] = !s14`  (`c ≥ 16` directly pins `s14`, independent of `s12`!)
    - `dW12[21] =  s14`, `dW12[22] = !s21`  (`c ≥ 23` directly pins `s21`, independent of `s12, s14`!) -/
theorem dW12_bit13_eq_not_s12 (w17L : BitVec 32) :
    (dW12OfW17 w17L).getLsbD 13 = !((s1_32 w17L).getLsbD 12) := by
  rw [dW12_exact_decomp]
  unfold sgn32
  cases (s1_32 w17L).getLsbD 21 <;> cases (s1_32 w17L).getLsbD 14 <;> cases (s1_32 w17L).getLsbD 12 <;> decide

theorem dW12_bit14_eq_s12 (w17L : BitVec 32) :
    (dW12OfW17 w17L).getLsbD 14 = (s1_32 w17L).getLsbD 12 := by
  rw [dW12_exact_decomp]
  unfold sgn32
  cases (s1_32 w17L).getLsbD 21 <;> cases (s1_32 w17L).getLsbD 14 <;> cases (s1_32 w17L).getLsbD 12 <;> decide

theorem dW12_bit15_eq_not_s14 (w17L : BitVec 32) :
    (dW12OfW17 w17L).getLsbD 15 = !((s1_32 w17L).getLsbD 14) := by
  rw [dW12_exact_decomp]
  unfold sgn32
  cases (s1_32 w17L).getLsbD 21 <;> cases (s1_32 w17L).getLsbD 14 <;> cases (s1_32 w17L).getLsbD 12 <;> decide

theorem dW12_bit21_eq_s14 (w17L : BitVec 32) :
    (dW12OfW17 w17L).getLsbD 21 = (s1_32 w17L).getLsbD 14 := by
  rw [dW12_exact_decomp]
  unfold sgn32
  cases (s1_32 w17L).getLsbD 21 <;> cases (s1_32 w17L).getLsbD 14 <;> cases (s1_32 w17L).getLsbD 12 <;> decide

theorem dW12_bit22_eq_not_s21 (w17L : BitVec 32) :
    (dW12OfW17 w17L).getLsbD 22 = !((s1_32 w17L).getLsbD 21) := by
  rw [dW12_exact_decomp]
  unfold sgn32
  cases (s1_32 w17L).getLsbD 21 <;> cases (s1_32 w17L).getLsbD 14 <;> cases (s1_32 w17L).getLsbD 12 <;> decide

/-- **EXACT `BackCapIn` `mod 2^13` FREEZE THEOREM:**
    Because `dW17 = H => dW16 ≡ 0 (mod 2^13)`, writing `dE12 = dU12 - dW16`:
    ALL 13 low bits `b ∈ {0..12}` of `dE12` (and hence `ctz(xE12)` whenever `ctz(dU12) < 13`!)
    are 100% FROZEN equal to `dU12`, completely invariant to `dW16`. -/
theorem backcap_freeze_mod_2_13 (dU12 w17L : BitVec 32) :
    (dU12 - dW16OfW17 w17L) &&& 0x1fff#32 = dU12 &&& 0x1fff#32 := by
  apply BitVec.eq_of_toNat_eq
  have hm_eq : ∀ z : BitVec 32, (z &&& 0x1fff#32).toNat = z.toNat % 2 ^ 13 :=
    fun z => bv32_and_mask_eq_mod z 13 (by omega)
  rw [hm_eq, hm_eq, bv32_sub_toNat_mod dU12 (dW16OfW17 w17L) 13 (by omega)]
  have hw0 : (dW16OfW17 w17L).toNat % 2 ^ 13 = 0 := by
    have h14 := congrArg BitVec.toNat (dW16_mod_14_eq_2000 w17L)
    have hm14 := bv32_and_mask_eq_mod (dW16OfW17 w17L) 14 (by omega)
    rw [show (0x3fff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 14 - 1) from rfl] at h14
    rw [hm14] at h14
    change (dW16OfW17 w17L).toNat % 16384 = 8192 at h14
    omega
  have hd : 2 ^ 13 ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  rcases hd with ⟨q, hq⟩
  have hdv : 2 ^ 13 ∣ (dW16OfW17 w17L).toNat := Nat.dvd_of_mod_eq_zero hw0
  rcases hdv with ⟨k, hk⟩
  have hsub_dvd : 2 ^ 13 ∣ (2 ^ 32 - (dW16OfW17 w17L).toNat) := by
    rw [hq, hk, ← Nat.mul_sub_left_distrib]; exact Nat.dvd_mul_right _ _
  rcases hsub_dvd with ⟨r, hr⟩
  rw [hr, Nat.add_comm, Nat.add_mul_mod_self_left]

/-- Exact `ctz < 13` freeze corollary: `ctz(xE12) = c < 13 ⟺ ctz(dU12) = c`, independent of `W[16]`. -/
theorem backcap_ctz_lt13_iff (dU12 w17L : BitVec 32) (c : Nat) (hc : c < 13) :
    ((∀ i, i < c → (dU12 - dW16OfW17 w17L).getLsbD i = false) ∧
     (dU12 - dW16OfW17 w17L).getLsbD c = true) ↔
    ((∀ i, i < c → dU12.getLsbD i = false) ∧ dU12.getLsbD c = true) := by
  have hfz : ∀ i, i < 13 → (dU12 - dW16OfW17 w17L).getLsbD i = dU12.getLsbD i := by
    intro i hi
    have h := congrArg (fun z => z.getLsbD i) (backcap_freeze_mod_2_13 dU12 w17L)
    simp only [BitVec.getLsbD_and] at h
    have hm : (0x1fff#32 : BitVec 32).getLsbD i = true :=
      bv32_mask_getLsbD_true 13 i (by omega) hi
    simpa [hm] using h
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun i hi => (hfz i (by omega)).symm.trans (h0 i hi), (hfz c hc).symm.trans h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun i hi => (hfz i (by omega)).trans (h0 i hi), (hfz c hc).trans h1⟩

/-- Exact `BackCapIn` `c = 13` unfreeze condition: `ctz(dE12) = 13 ⟺ dU12 ≡ 0 (mod 2^14)`. -/
theorem backcap_ctz_13_iff (dU12 w17L : BitVec 32) :
    ((dU12 - dW16OfW17 w17L) &&& 0x3fff#32 = 0x2000#32) ↔ (dU12 &&& 0x3fff#32 = 0#32) := by
  have hw := dW16_mod_14_eq_2000 w17L
  have hm_eq : ∀ z : BitVec 32, (z &&& 0x3fff#32).toNat = z.toNat % 2 ^ 14 :=
    fun z => bv32_and_mask_eq_mod z 14 (by omega)
  have h14 : (dW16OfW17 w17L).toNat % 2 ^ 14 = 0x2000 := by
    rw [← hm_eq, hw]; rfl
  have hsub : (dU12 - dW16OfW17 w17L).toNat % 2 ^ 14 =
      ((2 ^ 32 - (dW16OfW17 w17L).toNat) + dU12.toNat) % 2 ^ 14 :=
    bv32_sub_toNat_mod dU12 (dW16OfW17 w17L) 14 (by omega)
  have hcalc : ∀ (u w : Nat), u < 2 ^ 32 → w < 2 ^ 32 → w % 16384 = 8192 →
      (((4294967296 - w) + u) % 16384 = 8192 ↔ u % 16384 = 0) := by
    intro u w hu hw hwm; omega
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hl : (dU12 - dW16OfW17 w17L).toNat % 2 ^ 14 = 8192 := by rw [← hm_eq, h]; rfl
    rw [hsub] at hl
    rw [hm_eq]; exact (hcalc dU12.toNat (dW16OfW17 w17L).toNat dU12.isLt (dW16OfW17 w17L).isLt h14).mp hl
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hr : dU12.toNat % 2 ^ 14 = 0 := by rw [← hm_eq, h]; rfl
    rw [hm_eq, hsub]; exact (hcalc dU12.toNat (dW16OfW17 w17L).toNat dU12.isLt (dW16OfW17 w17L).isLt h14).mpr hr

/-- Exact `BackCapIn` `c >= 14` requirement: `dE12 ≡ 0 (mod 2^14) ⟺ dU12 ≡ 0x2000 (mod 2^14)`. -/
theorem backcap_ctz_ge14_iff (dU12 w17L : BitVec 32) :
    ((dU12 - dW16OfW17 w17L) &&& 0x3fff#32 = 0#32) ↔ (dU12 &&& 0x3fff#32 = 0x2000#32) := by
  have hw := dW16_mod_14_eq_2000 w17L
  have hm_eq : ∀ z : BitVec 32, (z &&& 0x3fff#32).toNat = z.toNat % 2 ^ 14 :=
    fun z => bv32_and_mask_eq_mod z 14 (by omega)
  have h14 : (dW16OfW17 w17L).toNat % 2 ^ 14 = 0x2000 := by rw [← hm_eq, hw]; rfl
  have hsub := bv32_sub_toNat_mod dU12 (dW16OfW17 w17L) 14 (by omega)
  have hcalc : ∀ (u w : Nat), u < 2 ^ 32 → w < 2 ^ 32 → w % 16384 = 8192 →
      (((4294967296 - w) + u) % 16384 = 0 ↔ u % 16384 = 8192) := by
    intro u w hu hw hwm; omega
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hl : (dU12 - dW16OfW17 w17L).toNat % 2 ^ 14 = 0 := by rw [← hm_eq, h]; rfl
    rw [hsub] at hl
    rw [hm_eq]; exact (hcalc dU12.toNat (dW16OfW17 w17L).toNat dU12.isLt (dW16OfW17 w17L).isLt h14).mp hl
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hr : dU12.toNat % 2 ^ 14 = 8192 := by rw [← hm_eq, h]; rfl
    rw [hm_eq, hsub]; exact (hcalc dU12.toNat (dW16OfW17 w17L).toNat dU12.isLt (dW16OfW17 w17L).isLt h14).mpr hr

/-- Exact `R12-W` `mod 2^12` freeze & `c = 12` / `c >= 13` laws:
    Letting `dE12 ≡ Q12 + dW12 (mod 2^31)`:
      - `c < 12`  : `Q12` agrees with `dE12` on bits `0..11` (`ctz(Q12) = c`)
      - `c = 12`  : `Q12 ≡ 0 (mod 2^13)` (`ctz(Q12) >= 13`)
      - `c >= 13` : `Q12 ≡ 0x1000 (mod 2^13)` (`ctz(Q12) = 12`) -/
theorem r12w_mod_12_freeze (Q12 w17L : BitVec 32) :
    (Q12 + dW12OfW17 w17L) &&& 0xfff#32 = Q12 &&& 0xfff#32 := by
  have hm_eq : ∀ z : BitVec 32, (z &&& 0xfff#32).toNat = z.toNat % 4096 :=
    fun z => bv32_and_mask_eq_mod z 12 (by omega)
  have hw0 : (dW12OfW17 w17L).toNat % 4096 = 0 := by
    have h13 := congrArg BitVec.toNat (dW12_mod_13_eq_1000 w17L)
    have hm13 := bv32_and_mask_eq_mod (dW12OfW17 w17L) 13 (by omega)
    rw [show (0x1fff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 13 - 1) from rfl] at h13
    rw [hm13] at h13
    change (dW12OfW17 w17L).toNat % 8192 = 4096 at h13
    omega
  apply BitVec.eq_of_toNat_eq
  rw [hm_eq, hm_eq, bv32_add_toNat_mod Q12 (dW12OfW17 w17L) 12 (by omega)]
  change (Q12.toNat + (dW12OfW17 w17L).toNat) % 4096 = Q12.toNat % 4096
  omega

theorem r12w_ctz_12_iff (Q12 w17L : BitVec 32) :
    ((Q12 + dW12OfW17 w17L) &&& 0x1fff#32 = 0x1000#32) ↔ (Q12 &&& 0x1fff#32 = 0#32) := by
  have hm_eq : ∀ z : BitVec 32, (z &&& 0x1fff#32).toNat = z.toNat % 8192 :=
    fun z => bv32_and_mask_eq_mod z 13 (by omega)
  have h13 : (dW12OfW17 w17L).toNat % 8192 = 4096 := by rw [← hm_eq, dW12_mod_13_eq_1000]; rfl
  have hadd : (Q12 + dW12OfW17 w17L).toNat % 8192 = (Q12.toNat + (dW12OfW17 w17L).toNat) % 8192 :=
    bv32_add_toNat_mod Q12 (dW12OfW17 w17L) 13 (by omega)
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have hl : (Q12 + dW12OfW17 w17L).toNat % 8192 = 4096 := by rw [← hm_eq, h]; rfl
    rw [hadd] at hl; rw [hm_eq]; change Q12.toNat % 8192 = 0; omega
  · intro h; apply BitVec.eq_of_toNat_eq
    have hr : Q12.toNat % 8192 = 0 := by rw [← hm_eq, h]; rfl
    rw [hm_eq, hadd]; change (Q12.toNat + (dW12OfW17 w17L).toNat) % 8192 = 4096; omega

theorem r12w_ctz_ge13_iff (Q12 w17L : BitVec 32) :
    ((Q12 + dW12OfW17 w17L) &&& 0x1fff#32 = 0#32) ↔ (Q12 &&& 0x1fff#32 = 0x1000#32) := by
  have hm_eq : ∀ z : BitVec 32, (z &&& 0x1fff#32).toNat = z.toNat % 8192 :=
    fun z => bv32_and_mask_eq_mod z 13 (by omega)
  have h13 : (dW12OfW17 w17L).toNat % 8192 = 4096 := by rw [← hm_eq, dW12_mod_13_eq_1000]; rfl
  have hadd : (Q12 + dW12OfW17 w17L).toNat % 8192 = (Q12.toNat + (dW12OfW17 w17L).toNat) % 8192 :=
    bv32_add_toNat_mod Q12 (dW12OfW17 w17L) 13 (by omega)
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have hl : (Q12 + dW12OfW17 w17L).toNat % 8192 = 0 := by rw [← hm_eq, h]; rfl
    rw [hadd] at hl; rw [hm_eq]; change Q12.toNat % 8192 = 4096; omega
  · intro h; apply BitVec.eq_of_toNat_eq
    have hr : Q12.toNat % 8192 = 4096 := by rw [← hm_eq, h]; rfl
    rw [hm_eq, hadd]; change (Q12.toNat + (dW12OfW17 w17L).toNat) % 8192 = 0; omega

private theorem rotr32_getLsbD (x : BitVec 32) (n i : Nat) (hi : i < 32) (hn : n < 32) :
    (rotr32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  unfold rotr32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i + n < 32
  · have hlt : i < 32 - n := by omega
    have hmod : (n + i) % 32 = n + i := Nat.mod_eq_of_lt (by omega)
    rw [show (i + n) % 32 = n + i by rw [Nat.add_comm, hmod]]
    simp [hlt]
  · have hnlt : ¬ (i < 32 - n) := by omega
    have hoob : x.getLsbD (n + i) = false := bv32_getLsbD_of_ge x (n + i) (by omega)
    have hmod : (i + n) % 32 = i - (32 - n) := by
      have : i + n = 32 + (i - (32 - n)) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hoob]
    simp [hi, hnlt]

/-- Exact `dW11 ≡ 0 (mod 8)` law: holds whenever `dW12 ≡ 0 (mod 2^12)` AND `W12L + dW12` agrees with `W12L`
    on bits `{18, 19, 20}` (which is 100% automatic for carry-free `W[12]`; carried `W[12]` crossing `18..20` can break it!). -/
theorem dW11_mod_8_zero (w12L dW12 : BitVec 32)
    (hd : ∀ i, i < 12 → dW12.getLsbD i = false)
    (h18 : (w12L + dW12).getLsbD 18 = w12L.getLsbD 18)
    (h19 : (w12L + dW12).getLsbD 19 = w12L.getLsbD 19)
    (h20 : (w12L + dW12).getLsbD 20 = w12L.getLsbD 20) :
    ∀ i, i < 3 → (0#32 - (s0_32 (w12L + dW12) - s0_32 w12L)).getLsbD i = false := by
  have hagree_lo : ∀ i, i < 12 → (w12L + dW12).getLsbD i = w12L.getLsbD i := by
    have hz : dW12.toNat % 2 ^ 12 = 0 := by
      have := bv32_mod_eq_of_low_bits_eq dW12 0#32 12 (by omega) (fun i hi => by
        rw [hd i hi]; simp [BitVec.getLsbD])
      simpa using this
    have hadd : (w12L + dW12).toNat % 2 ^ 12 = w12L.toNat % 2 ^ 12 := by
      rw [bv32_add_toNat_mod w12L dW12 12 (by omega), Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod]
    exact bv32_low_bits_eq_of_mod_eq (w12L + dW12) w12L 12 hadd
  have hs0_eq : ∀ i, i < 3 → (s0_32 (w12L + dW12)).getLsbD i = (s0_32 w12L).getLsbD i := by
    intro i hi
    unfold s0_32
    simp only [BitVec.getLsbD_xor,
               rotr32_getLsbD _ 7 i (by omega) (by omega),
               rotr32_getLsbD _ 18 i (by omega) (by omega),
               BitVec.getLsbD_ushiftRight]
    have hl7 : (w12L + dW12).getLsbD ((i + 7) % 32) = w12L.getLsbD ((i + 7) % 32) := by
      rw [Nat.mod_eq_of_lt (by omega)]; exact hagree_lo (i + 7) (by omega)
    have hl3 : (w12L + dW12).getLsbD (3 + i) = w12L.getLsbD (3 + i) := hagree_lo (3 + i) (by omega)
    have hl18 : (w12L + dW12).getLsbD ((i + 18) % 32) = w12L.getLsbD ((i + 18) % 32) := by
      rw [Nat.mod_eq_of_lt (by omega)]
      cases i with
      | zero => exact h18
      | succ i1 =>
        cases i1 with
        | zero => exact h19
        | succ i2 =>
          cases i2 with
          | zero => exact h20
          | succ _ => omega
    rw [hl7, hl18, hl3]
  have hsub0 : ∀ i, i < 3 → (s0_32 (w12L + dW12) - s0_32 w12L).getLsbD i = false := by
    rw [sub_low_zero_iff_xor_low_zero (s0_32 w12L) (s0_32 (w12L + dW12)) 3 (by omega)]
    intro i hi
    rw [BitVec.getLsbD_xor, hs0_eq i hi, Bool.xor_self]
  rw [sub_low_zero_iff_xor_low_zero (s0_32 (w12L + dW12) - s0_32 w12L) 0#32 3 (by omega)]
  intro i hi
  rw [BitVec.getLsbD_xor, hsub0 i hi]; simp [BitVec.getLsbD]

/-- Exact carry-free `Stage-A` `dCh` freeze lemma:
    If `E15L[i] = E15R[i] = true`, `E16L[i] = E16R[i] = true`, and `E14L[i] = E14R[i]` for all `i < c + 1`,
    then `ch(E15, E14, E13)` agrees on bits `0..c` independently of `E14L` and `W17L`! -/
theorem stageA_ch15_freeze_when_e15_one (e15l e15r e14l e14r e13l e13r : BitVec 32) (c : Nat) (hc : c < 32)
    (he15 : ∀ i, i ≤ c → e15l.getLsbD i = true ∧ e15r.getLsbD i = true)
    (he14 : ∀ i, i ≤ c → e14l.getLsbD i = e14r.getLsbD i) :
    ∀ i, i ≤ c → (ch32 e15r e14r e13r - ch32 e15l e14l e13l).getLsbD i = false := by
  have h1 := (sub_low_zero_iff_xor_low_zero (ch32 e15l e14l e13l) (ch32 e15r e14r e13r) (c + 1) (by omega)).mpr
  intro i hi
  refine h1 ?_ i (by omega)
  intro j hj
  have ⟨hl, hr⟩ := he15 j (by omega)
  have h14 := he14 j (by omega)
  unfold ch32
  simp [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hl, hr, h14]

/-! ## 5. Part 2 — Exact `K31-NAF5` Structural Identities for `hw(xA14) ≤ 3`, `hw(xA10) ≤ 4`, `mc_neg` -/

/-- Exact round `t = 15` identity under `dA11 = 0`:
    `dS0(A14) + dMaj(A14, A13, A12) = dA15 - dE15` (mod `2^32`).
    Explains why `hw(xA14) ≥ 4` sprays `~10..20` flips via `S0(A14)` and forces `hw(xA12)` from `~4` up to `~15..18`! -/
theorem k31_dA11_zero_identity
    (a15L a15R a14L a14R a13L a13R a12L a12R a11L a11R e15L e15R t1L t1R : BitVec 32)
    (haL : a15L = t1L + shaT2 a14L a13L a12L)
    (heL : e15L = a11L + t1L)
    (haR : a15R = t1R + shaT2 a14R a13R a12R)
    (heR : e15R = a11R + t1R)
    (hdA11 : a11L = a11R) :
    (S0_32 a14R - S0_32 a14L) + (maj32 a14R a13R a12R - maj32 a14L a13L a12L) =
      (a15R - a15L) - (e15R - e15L) := by
  have ht2L : shaT2 a14L a13L a12L = a15L - (e15L - a11L) := by
    have ht1 : t1L = e15L - a11L := (bv32_add_sub_cancel_iff a11L t1L e15L).mp heL.symm
    exact ((bv32_add_sub_cancel_iff t1L (shaT2 a14L a13L a12L) a15L).mp haL.symm).trans (by rw [ht1])
  have ht2R : shaT2 a14R a13R a12R = a15R - (e15R - a11R) := by
    have ht1 : t1R = e15R - a11R := (bv32_add_sub_cancel_iff a11R t1R e15R).mp heR.symm
    exact ((bv32_add_sub_cancel_iff t1R (shaT2 a14R a13R a12R) a15R).mp haR.symm).trans (by rw [ht1])
  rw [← bv32_add_sub_add_sub (S0_32 a14R) (maj32 a14R a13R a12R) (S0_32 a14L) (maj32 a14L a13L a12L)]
  change shaT2 a14R a13R a12R - shaT2 a14L a13L a12L = (a15R - a15L) - (e15R - e15L)
  rw [ht2R, ht2L, hdA11]
  rw [BitVec.sub_eq_add_neg a15R, BitVec.sub_eq_add_neg a15L,
      bv32_add_sub_add_sub a15R (-(e15R - a11R)) a15L (-(e15L - a11R)),
      BitVec.sub_eq_add_neg (-(e15R - a11R)), BitVec.neg_neg,
      BitVec.sub_eq_add_neg e15R a11R, BitVec.sub_eq_add_neg e15L a11R,
      bv32_neg_add_distrib, BitVec.neg_neg,
      BitVec.add_assoc (-e15R) a11R (e15L + (-a11R)),
      BitVec.add_comm e15L (-a11R), ← BitVec.add_assoc a11R (-a11R) e15L,
      bv32_add_neg, BitVec.zero_add,
      BitVec.add_comm (-e15R) e15L]
  simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib, BitVec.neg_neg, BitVec.add_comm e15L (-e15R)]

/-- Exact round `t = 16` identity under `dA16 = -Z0`:
    `dA12 = dE16 + Z0 + dS0(A15) + dMaj(A15, A14, A13)` (mod `2^32`). -/
theorem k31_dA12_identity
    (a16L a16R a15L a15R a14L a14R a13L a13R a12L a12R e16L e16R t1L t1R : BitVec 32)
    (haL : a16L = t1L + shaT2 a15L a14L a13L)
    (heL : e16L = a12L + t1L)
    (haR : a16R = t1R + shaT2 a15R a14R a13R)
    (heR : e16R = a12R + t1R)
    (hdA16 : a16R - a16L = NEG_Z0) :
    a12R - a12L = (e16R - e16L) + Z0 + (shaT2 a15R a14R a13R - shaT2 a15L a14L a13L) := by
  have ha12L : a12L = e16L - a16L + shaT2 a15L a14L a13L := by
    have ht1 : t1L = a16L - shaT2 a15L a14L a13L := by
      rw [BitVec.add_comm] at haL
      exact (bv32_add_sub_cancel_iff (shaT2 a15L a14L a13L) t1L a16L).mp haL.symm
    have h := (bv32_add_sub_cancel_iff t1L a12L e16L).mp (by rw [BitVec.add_comm]; exact heL.symm)
    rw [h, ht1, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
        BitVec.neg_neg, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  have ha12R : a12R = e16R - a16R + shaT2 a15R a14R a13R := by
    have ht1 : t1R = a16R - shaT2 a15R a14R a13R := by
      rw [BitVec.add_comm] at haR
      exact (bv32_add_sub_cancel_iff (shaT2 a15R a14R a13R) t1R a16R).mp haR.symm
    have h := (bv32_add_sub_cancel_iff t1R a12R e16R).mp (by rw [BitVec.add_comm]; exact heR.symm)
    rw [h, ht1, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
        BitVec.neg_neg, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  have hneg : 0#32 - NEG_Z0 = Z0 := rfl
  rw [ha12R, ha12L, bv32_add_sub_add_sub]
  have hmid : (e16R - a16R) - (e16L - a16L) = (e16R - e16L) - (a16R - a16L) := by
    rw [BitVec.sub_eq_add_neg e16R, BitVec.sub_eq_add_neg e16L,
        bv32_add_sub_add_sub e16R (-a16R) e16L (-a16L),
        BitVec.sub_eq_add_neg (-a16R), BitVec.neg_neg,
        BitVec.sub_eq_add_neg (e16R - e16L), BitVec.sub_eq_add_neg a16R a16L,
        bv32_neg_add_distrib, BitVec.neg_neg, BitVec.add_comm (-a16R) a16L]
  rw [hmid, hdA16, BitVec.sub_eq_add_neg (e16R - e16L) NEG_Z0,
      show -NEG_Z0 = Z0 from rfl]

/-- Exact round `t = 11` identity under `dA11 = 0, dE7 = 0`:
    `dE11 = -(dS0(A10) + dMaj(A10, A9, A8))` (mod `2^32`). -/
theorem k31_dE11_identity
    (a11L a11R a10L a10R a9L a9R a8L a8R e11L e11R e7 t1L t1R : BitVec 32)
    (haL : a11L = t1L + shaT2 a10L a9L a8L)
    (heL : e11L = e7 + t1L)
    (haR : a11R = t1R + shaT2 a10R a9R a8R)
    (heR : e11R = e7 + t1R)
    (hdA11 : a11L = a11R) :
    e11R - e11L = 0#32 - (shaT2 a10R a9R a8R - shaT2 a10L a9L a8L) := by
  have h := k31_dA11_zero_identity a11L a11R a10L a10R a9L a9R a8L a8R e7 e7 e11L e11R t1L t1R
    haL heL haR heR rfl
  rw [hdA11, BitVec.sub_self] at h
  have hs : shaT2 a10R a9R a8R - shaT2 a10L a9L a8L = 0#32 - (e11R - e11L) := by
    unfold shaT2; rw [← bv32_add_sub_add_sub] at h; exact h
  rw [hs, BitVec.sub_eq_add_neg 0#32, BitVec.zero_add,
      BitVec.sub_eq_add_neg 0#32, BitVec.zero_add, BitVec.neg_neg]

/-- Exact round `t = 12` `A`-link under `A11L = A11R` and `E8R = E8L ^^^ H32`:
    `(dE12 - (dA12 - dMaj(A11, A10, A9))) &&& 0x7fffffff = 0`. -/
theorem k31_dE12_dA12_link
    (a12L a12R a11 a10L a10R a9L a9R e12L e12R e8L t1L t1R : BitVec 32)
    (haL : a12L = t1L + shaT2 a11 a10L a9L)
    (heL : e12L = e8L + t1L)
    (haR : a12R = t1R + shaT2 a11 a10R a9R)
    (heR : e12R = (e8L ^^^ H32) + t1R) :
    ((e12R - e12L) - ((a12R - a12L) - (maj32 a11 a10R a9R - maj32 a11 a10L a9L))) &&& 0x7fffffff#32 = 0#32 := by
  have he8d : ((e8L ^^^ H32) - e8L) &&& 0x7fffffff#32 = 0#32 := by
    have hlow : ∀ i, i < 31 → ((e8L ^^^ H32) - e8L).getLsbD i = false :=
      (sub_low_zero_iff_xor_low_zero e8L (e8L ^^^ H32) 31 (by omega)).mpr (by
        intro i hi
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, H32_getLsbD_low i hi]
        cases e8L.getLsbD i <;> rfl)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h31 : i < 31
    · rw [hlow i h31]; simp [BitVec.getLsbD]
    · have hi31 : i = 31 := by omega
      subst hi31
      change (((e8L ^^^ H32) - e8L).getLsbD 31 && (0x7fffffff#32 : BitVec 32).getLsbD 31) = (0#32 : BitVec 32).getLsbD 31
      rw [show (0x7fffffff#32 : BitVec 32).getLsbD 31 = false from rfl, Bool.and_false]
      rfl
  have hdiff : (e12R - e12L) - ((a12R - a12L) - (maj32 a11 a10R a9R - maj32 a11 a10L a9L)) =
      (e8L ^^^ H32) - e8L := by
    have ht1d : t1R - t1L = (a12R - a12L) - (maj32 a11 a10R a9R - maj32 a11 a10L a9L) := by
      have ha : a12R - a12L = (t1R - t1L) + (shaT2 a11 a10R a9R - shaT2 a11 a10L a9L) := by
        rw [haR, haL, bv32_add_sub_add_sub]
      have ht2 : shaT2 a11 a10R a9R - shaT2 a11 a10L a9L = maj32 a11 a10R a9R - maj32 a11 a10L a9L := by
        unfold shaT2
        rw [bv32_add_sub_add_sub, BitVec.sub_self, BitVec.zero_add]
      rw [ha, ht2]
      calc t1R - t1L
          = (t1R - t1L) + ((maj32 a11 a10R a9R - maj32 a11 a10L a9L) +
              -(maj32 a11 a10R a9R - maj32 a11 a10L a9L)) := by rw [bv32_add_neg, BitVec.add_zero]
        _ = (t1R - t1L) + (maj32 a11 a10R a9R - maj32 a11 a10L a9L) -
              (maj32 a11 a10R a9R - maj32 a11 a10L a9L) := by
            rw [← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    have hed : e12R - e12L = ((e8L ^^^ H32) - e8L) + (t1R - t1L) := by
      rw [heR, heL, bv32_add_sub_add_sub]
    rw [hed, ht1d, BitVec.sub_eq_add_neg, BitVec.add_assoc, bv32_add_neg, BitVec.add_zero]
  rw [hdiff, he8d]

/-- Concrete 6-bit sign-hypercube sum `dW9 + dS1_8` for `mask ∈ {0..63}`:
    bit 0 = nv6, bit 1 = w13, bit 2 = nv20, bit 3 = w24, bit 4 = nv25, bit 5 = w28 (`1 => -2^b, 0 => +2^b`). -/
def signSum6 (mask : Nat) : BitVec 32 :=
  let t (i b : Nat) : BitVec 32 := if (mask >>> i) &&& 1 == 1 then 0#32 - (1#32 <<< b) else (1#32 <<< b)
  t 0 6 + t 1 13 + t 2 20 + t 3 24 + t 4 25 + t 5 28

/-- Exact pure-kernel theorem over ALL 64/64 sign assignments of `(dW9, dS1_8)`:
    - Exactly `15/64` have `mc_neg = pop(-s) ≤ 10`, and ALL `15` satisfy `pop(s) ≥ 17 ∧ w61Mc(s) ≤ 12`.
    - Exactly `49/64` have `mc_neg = pop(-s) ≥ 11`, and ALL `49` satisfy `pop(s) ≤ 16`. -/
theorem mc_neg_partition_64 :
    ((List.range 64).filter (fun m => pop32 (0#32 - signSum6 m) ≤ 10)).length = 15 ∧
    ((List.range 64).filter (fun m => 11 ≤ pop32 (0#32 - signSum6 m))).length = 49 ∧
    (List.range 64).all (fun m =>
      let s := signSum6 m
      if pop32 (0#32 - s) ≤ 10 then decide (17 ≤ pop32 s ∧ w61Mc s ≤ 12)
      else decide (pop32 s ≤ 16)) = true := by
  decide

/-! ## 6. Part 3 — Brand-New `0`-FN `B10` Theorems (`dE9`/`dA9` `ctz = 6`, `lo_ctz`, `F1`, `F2`/`F2_plus`/`F3_r13`) -/

/-- Exact `ctz(dE9) = 6` theorem: unconditional for ALL `K31-NAF5` solutions!
    `dE9 mod 2^31 = (dW9 + dS1_8) mod 2^31` has bits `0..5 = 0` and bit `6 = 1` across ALL `64/64` sign combos. -/
theorem dE9_ctz_eq_6_all64 :
    (List.range 64).all (fun m => (signSum6 m &&& 0x7f#32) == 0x40#32) = true := by
  decide

theorem dE9_ctz_eq_6 (e8L dW9 dCh9 : BitVec 32)
    (hdW9 : dW9 &&& 0x1fff#32 = 0#32)
    (hdCh9 : dCh9 &&& 0x7fffffff#32 = 0#32) :
    ((dW9 + dS1OfE8 e8L + dCh9) &&& 0x7f#32) = 0x40#32 := by
  have hdS1 : (dS1OfE8 e8L) &&& 0x7f#32 = 0x40#32 := by
    have h := congrArg (fun z => (0#32 - z) &&& 0x7f#32) (dS1OfE8_exact_decomp e8L)
    have hinv : 0#32 - (0#32 - dS1OfE8 e8L) = dS1OfE8 e8L := by
      rw [BitVec.sub_eq_add_neg 0#32, BitVec.zero_add, BitVec.sub_eq_add_neg 0#32, BitVec.zero_add, BitVec.neg_neg]
    rw [hinv] at h
    rw [h]
    unfold sgn32
    cases (S1_32 e8L).getLsbD 25 <;> cases (S1_32 e8L).getLsbD 20 <;> cases (S1_32 e8L).getLsbD 6 <;> decide
  have hm_eq : ∀ z : BitVec 32, (z &&& 0x7f#32).toNat = z.toNat % 128 :=
    fun z => bv32_and_mask_eq_mod z 7 (by omega)
  have hw0 : dW9.toNat % 128 = 0 := by
    have h13 : (dW9 &&& 0x1fff#32).toNat = 0 := by rw [hdW9]; rfl
    have hm13 := bv32_and_mask_eq_mod dW9 13 (by omega)
    rw [show (0x1fff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 13 - 1) from rfl] at h13
    rw [hm13] at h13
    change dW9.toNat % 8192 = 0 at h13
    omega
  have hc0 : dCh9.toNat % 128 = 0 := by
    have h31 : (dCh9 &&& 0x7fffffff#32).toNat = 0 := by rw [hdCh9]; rfl
    have hm31 := bv32_and_mask_eq_mod dCh9 31 (by omega)
    rw [show (0x7fffffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 31 - 1) from rfl] at h31
    rw [hm31] at h31
    change dCh9.toNat % 2147483648 = 0 at h31
    omega
  have hs1 : (dS1OfE8 e8L).toNat % 128 = 64 := by rw [← hm_eq, hdS1]; rfl
  apply BitVec.eq_of_toNat_eq
  rw [hm_eq, bv32_add_toNat_mod (dW9 + dS1OfE8 e8L) dCh9 7 (by omega),
      Nat.add_mod, bv32_add_toNat_mod dW9 (dS1OfE8 e8L) 7 (by omega)]
  change ((dW9.toNat + (dS1OfE8 e8L).toNat) % 128 + dCh9.toNat % 128) % 128 = 64
  omega

/-- Exact `ctz(dA9) = 6` theorem: `dS0(A8) ≡ 0 (mod 2^9)` and `dMaj9 ≡ 0 (mod 2^31)` leave `ctz(dA9) = ctz(dE9) = 6`! -/
theorem dA9_ctz_eq_6 (dE9 a8L dMaj9 : BitVec 32)
    (hdE9 : dE9 &&& 0x7f#32 = 0x40#32)
    (hdMaj9 : dMaj9 &&& 0x7fffffff#32 = 0#32) :
    ((dE9 + dS0OfA8 a8L + dMaj9) &&& 0x7f#32) = 0x40#32 := by
  have hdS0 : (dS0OfA8 a8L) &&& 0x7f#32 = 0#32 := by
    have h := congrArg (fun z => (0#32 - z) &&& 0x7f#32) (dS0OfA8_exact_decomp a8L)
    have hinv : 0#32 - (0#32 - dS0OfA8 a8L) = dS0OfA8 a8L := by
      rw [BitVec.sub_eq_add_neg 0#32, BitVec.zero_add, BitVec.sub_eq_add_neg 0#32, BitVec.zero_add, BitVec.neg_neg]
    rw [hinv] at h
    rw [h]
    unfold sgn32
    cases (S0_32 a8L).getLsbD 29 <;> cases (S0_32 a8L).getLsbD 18 <;> cases (S0_32 a8L).getLsbD 9 <;> decide
  have hm_eq : ∀ z : BitVec 32, (z &&& 0x7f#32).toNat = z.toNat % 128 :=
    fun z => bv32_and_mask_eq_mod z 7 (by omega)
  have he : dE9.toNat % 128 = 64 := by rw [← hm_eq, hdE9]; rfl
  have hs0 : (dS0OfA8 a8L).toNat % 128 = 0 := by rw [← hm_eq, hdS0]; rfl
  have hm0 : dMaj9.toNat % 128 = 0 := by
    have h31 : (dMaj9 &&& 0x7fffffff#32).toNat = 0 := by rw [hdMaj9]; rfl
    have hm31 := bv32_and_mask_eq_mod dMaj9 31 (by omega)
    rw [show (0x7fffffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 31 - 1) from rfl] at h31
    rw [hm31] at h31
    change dMaj9.toNat % 2147483648 = 0 at h31
    omega
  apply BitVec.eq_of_toNat_eq
  rw [hm_eq, bv32_add_toNat_mod (dE9 + dS0OfA8 a8L) dMaj9 7 (by omega),
      Nat.add_mod, bv32_add_toNat_mod dE9 (dS0OfA8 a8L) 7 (by omega)]
  change ((dE9.toNat + (dS0OfA8 a8L).toNat) % 128 + dMaj9.toNat % 128) % 128 = 64
  omega

/-- **EXACT `lo_ctz_kill` SOUNDNESS THEOREM (`0` FN across ALL `2^128` tuples!):**
    If `e8r = e8l ^^^ H32`, `c ≤ 31`, and `∀ i < c, (e9r - e9l)[i] = false`, then
    `∀ i < c, (ch(e9r, e8r, e7) - ch(e9l, e8l, e7))[i] = false`! -/
theorem b10_lo_ctz_sound (e9l e9r e8l e7 : BitVec 32) (c : Nat) (hc : c ≤ 31)
    (hd : ∀ i, i < c → (e9r - e9l).getLsbD i = false) :
    ∀ i, i < c → (ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7).getLsbD i = false := by
  have hx9 : ∀ i, i < c → (e9l ^^^ e9r).getLsbD i = false :=
    (sub_low_zero_iff_xor_low_zero e9l e9r c (by omega)).mp hd
  rw [sub_low_zero_iff_xor_low_zero (ch32 e9l e8l e7) (ch32 e9r (e8l ^^^ H32) e7) c (by omega)]
  intro i hi
  have h9 : e9l.getLsbD i = e9r.getLsbD i := by
    have hx := hx9 i hi; rw [BitVec.getLsbD_xor] at hx
    cases hxl : e9l.getLsbD i <;> cases hxr : e9r.getLsbD i <;> simp_all
  have hh : H32.getLsbD i = false := H32_getLsbD_low i (by omega)
  unfold ch32
  simp [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, h9, hh]

/-- **BRAND-NEW `F1` 1-BIT PARITY LOCK THEOREM (0 exceptions across all `2^128` `(e9l, e9r, e8l, e7)`!):**
    Whenever `ctz(dE9) = 6` (guaranteed unconditionally in ALL `K31-NAF5` solutions by `dE9_ctz_eq_6`!),
    letting `dE10 = (S1(e9r) - S1(e9l)) + (ch(e9r, e8l ^ H32, e7) - ch(e9l, e8l, e7)) + H32`:
      **`dE10[0] = !(xE9[11] ^ xE9[25])`**  (equivalently `xE9[11] ^ xE9[25] = !dE10[0]`)!
    Alone kills `13/30` (`43.3%`) of real `< 75g` `M4PASS` rows with `0/585` & `0/124` & `0/17,550` FN! -/
theorem f1_parity_lock_iff (e9l e9r e8l e7 : BitVec 32)
    (hd0 : ∀ i, i < 6 → (e9r - e9l).getLsbD i = false)
    (hd6 : (e9r - e9l).getLsbD 6 = true) :
    ((S1_32 e9r - S1_32 e9l) + (ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7) + H32).getLsbD 0 =
      !(Bool.xor ((e9l ^^^ e9r).getLsbD 11) ((e9l ^^^ e9r).getLsbD 25)) := by
  have hx0 : ∀ i, i < 6 → (e9l ^^^ e9r).getLsbD i = false :=
    (sub_low_zero_iff_xor_low_zero e9l e9r 6 (by omega)).mp hd0
  have hx6 : (e9l ^^^ e9r).getLsbD 6 = true := by
    have := sub_bit_eq_xor_bit_of_low_eq e9l e9r 6 (by omega) hx0
    rw [hd6] at this; exact this.symm
  have hch0 : (ch32 e9r (e8l ^^^ H32) e7 - ch32 e9l e8l e7).getLsbD 0 = false :=
    b10_lo_ctz_sound e9l e9r e8l e7 6 (by omega) hd0 0 (by omega)
  have hb0_add : ∀ a b : BitVec 32, (a + b).getLsbD 0 = Bool.xor (a.getLsbD 0) (b.getLsbD 0) := by
    intro a b
    rw [bv32_getLsbD_eq_mod_bit, bv32_getLsbD_eq_mod_bit, bv32_getLsbD_eq_mod_bit]
    simp only [Nat.pow_zero, Nat.div_one]
    have h1 := bv32_add_toNat_mod a b 1 (by omega)
    simp only [Nat.pow_one] at h1
    rw [h1]
    rcases lt2_cases (a.toNat % 2) (by omega) with ham | ham <;>
    rcases lt2_cases (b.toNat % 2) (by omega) with hbm | hbm <;>
    simp [Nat.add_mod, ham, hbm]
  have hb0_sub : ∀ a b : BitVec 32, (b - a).getLsbD 0 = Bool.xor (a.getLsbD 0) (b.getLsbD 0) := by
    intro a b
    have := sub_bit_eq_xor_bit_of_low_eq a b 0 (by omega) (fun i hi => by omega)
    rw [this, BitVec.getLsbD_xor]
  rw [hb0_add, hb0_add, hch0, show H32.getLsbD 0 = false from rfl,
      Bool.xor_false, Bool.xor_false, hb0_sub]
  unfold S1_32
  simp only [BitVec.getLsbD_xor,
             rotr32_getLsbD _ 6 0 (by omega) (by omega),
             rotr32_getLsbD _ 11 0 (by omega) (by omega),
             rotr32_getLsbD _ 25 0 (by omega) (by omega)]
  have hx6' : Bool.xor (e9l.getLsbD 6) (e9r.getLsbD 6) = true := by
    rw [← BitVec.getLsbD_xor]; exact hx6
  cases h6l : e9l.getLsbD 6 <;> cases h6r : e9r.getLsbD 6 <;>
  cases h11l : e9l.getLsbD 11 <;> cases h11r : e9r.getLsbD 11 <;>
  cases h25l : e9l.getLsbD 25 <;> cases h25r : e9r.getLsbD 25 <;>
  simp_all

/-- **EXACT `F2` / `F2_plus` / `F3_r13` 6-STATE `(c ∈ {-1,0,+1}, br10 ∈ {0,1})` STEP SOUNDNESS THEOREM:**
    1. Carry closure of `RHS_r10 = dE10 + S1(E9L) - S1(E9R) - H32`:
       For every `k ∈ {0..30}`, `t_k = de10_k + (s1l_k - s1r_k) + c_k ∈ {-2..3}`, so `floor(t_k / 2) ∈ {-1, 0, +1}`!
    2. `B10` borrow closure:
       If `e9l_k = e9r_k`, `br10` must equal `r_k` and stays unchanged;
       if `e9l_k ≠ e9r_k` and `br10 = r_k`, `br10` stays unchanged;
       if `e9l_k ≠ e9r_k` and `br10 ≠ r_k`, `br10'` lies in `{0, 1}`.
    Together with `b10_lo_ctz_sound`, proves `0` FN for `F2` (`73.0%` S5 / `96.7%` M4PASS kill),
    `F2_plus` (`87.0%` S5 / `30/30 = 100.0%` M4PASS kill), and `F3_r13` (`14/30 = 46.7%` PRE-`EL10` M4PASS kill)! -/
theorem f2_carry_closed (de10k s1l s1r c : Int)
    (hde : de10k = 0 ∨ de10k = 1)
    (hsl : s1l = 0 ∨ s1l = 1)
    (hsr : s1r = 0 ∨ s1r = 1)
    (hc  : c = -1 ∨ c = 0 ∨ c = 1) :
    let t := de10k + (s1l - s1r) + c
    let nc := t / 2
    (-1 ≤ nc ∧ nc ≤ 1) ∧ (t = 2 * nc + (t % 2)) ∧ (t % 2 = 0 ∨ t % 2 = 1) := by
  omega

/-- Exact `B10` single-bit transition validity (for `k < 31`, `e8r[k] = e8l[k]`):
    any valid `(e9l, e9r, e8, e7, br, nbr)` satisfying `(ch(e9r,e8,e7) - ch(e9l,e8,e7)) - br = rk - 2*nbr`
    is accepted by the `F2`/`F2_plus`/`F3_r13` 2-state `br10` abstraction! -/
theorem f2_b10_bit_sound (e9l e9r e8 e7 br nbr rk : Nat)
    (h9l : e9l < 2) (h9r : e9r < 2) (he8 : e8 < 2) (he7 : e7 < 2)
    (hbr : br < 2) (hnbr : nbr < 2) (hrk : rk < 2)
    (heq : (if e9r == 1 then e8 else e7) - (if e9l == 1 then e8 else e7) - (br : Int) = (rk : Int) - 2 * (nbr : Int)) :
    (e9l = e9r → br = rk ∧ nbr = br) ∧
    (e9l ≠ e9r ∧ br = rk → nbr = br) ∧
    (e9l ≠ e9r ∧ br ≠ rk → nbr = 0 ∨ nbr = 1) := by
  rcases lt2_cases e9l h9l with rfl | rfl <;>
  rcases lt2_cases e9r h9r with rfl | rfl <;>
  rcases lt2_cases e8 he8 with rfl | rfl <;>
  rcases lt2_cases e7 he7 with rfl | rfl <;>
  rcases lt2_cases br hbr with rfl | rfl <;>
  rcases lt2_cases nbr hnbr with rfl | rfl <;>
  rcases lt2_cases rk hrk with rfl | rfl <;>
  simp_all

/-- Exact `k = 31` `B10` closing condition (where `e8r[31] = 1 - e8l[31]`):
    - `e9l=0, e9r=0 => br = rk`
    - `e9l=1, e9r=1 => br ≠ rk`
    - `e9l ≠ e9r => always admissible`! -/
theorem f2_b10_b31_sound (e9l e9r e8 e7 br rk : Nat)
    (h9l : e9l < 2) (h9r : e9r < 2) (he8 : e8 < 2) (he7 : e7 < 2)
    (hbr : br < 2) (hrk : rk < 2)
    (heq : ((if e9r == 1 then (1 - e8) else e7) - (if e9l == 1 then e8 else e7) - (br : Int) - (rk : Int)) % 2 = 0) :
    (e9l = 0 ∧ e9r = 0 → br = rk) ∧
    (e9l = 1 ∧ e9r = 1 → br ≠ rk) := by
  rcases lt2_cases e9l h9l with rfl | rfl <;>
  rcases lt2_cases e9r h9r with rfl | rfl <;>
  rcases lt2_cases e8 he8 with rfl | rfl <;>
  rcases lt2_cases e7 he7 with rfl | rfl <;>
  rcases lt2_cases br hbr with rfl | rfl <;>
  rcases lt2_cases rk hrk with rfl | rfl <;>
  simp_all

end Sha256CtzXE12FreezeAndB10Filter

#print axioms Sha256CtzXE12FreezeAndB10Filter.sub_low_zero_iff_xor_low_zero
#print axioms Sha256CtzXE12FreezeAndB10Filter.sub_bit_eq_xor_bit_of_low_eq
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW16_exact_decomp
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW12_exact_decomp
#print axioms Sha256CtzXE12FreezeAndB10Filter.dS1OfE8_exact_decomp
#print axioms Sha256CtzXE12FreezeAndB10Filter.dS0OfA8_exact_decomp
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW16_mod_14_eq_2000
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW16_mod_13_zero
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW12_mod_13_eq_1000
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW16_bit14_eq_not_s13
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW16_bit24_eq_s13
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW16_bit25_eq_not_s24
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW16_bit28_eq_s24
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW16_bit29_eq_not_s28
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW12_bit13_eq_not_s12
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW12_bit14_eq_s12
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW12_bit15_eq_not_s14
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW12_bit21_eq_s14
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW12_bit22_eq_not_s21
#print axioms Sha256CtzXE12FreezeAndB10Filter.backcap_freeze_mod_2_13
#print axioms Sha256CtzXE12FreezeAndB10Filter.backcap_ctz_lt13_iff
#print axioms Sha256CtzXE12FreezeAndB10Filter.backcap_ctz_13_iff
#print axioms Sha256CtzXE12FreezeAndB10Filter.backcap_ctz_ge14_iff
#print axioms Sha256CtzXE12FreezeAndB10Filter.r12w_mod_12_freeze
#print axioms Sha256CtzXE12FreezeAndB10Filter.r12w_ctz_12_iff
#print axioms Sha256CtzXE12FreezeAndB10Filter.r12w_ctz_ge13_iff
#print axioms Sha256CtzXE12FreezeAndB10Filter.dW11_mod_8_zero
#print axioms Sha256CtzXE12FreezeAndB10Filter.stageA_ch15_freeze_when_e15_one
#print axioms Sha256CtzXE12FreezeAndB10Filter.k31_dA11_zero_identity
#print axioms Sha256CtzXE12FreezeAndB10Filter.k31_dA12_identity
#print axioms Sha256CtzXE12FreezeAndB10Filter.k31_dE11_identity
#print axioms Sha256CtzXE12FreezeAndB10Filter.k31_dE12_dA12_link
#print axioms Sha256CtzXE12FreezeAndB10Filter.mc_neg_partition_64
#print axioms Sha256CtzXE12FreezeAndB10Filter.dE9_ctz_eq_6_all64
#print axioms Sha256CtzXE12FreezeAndB10Filter.dE9_ctz_eq_6
#print axioms Sha256CtzXE12FreezeAndB10Filter.dA9_ctz_eq_6
#print axioms Sha256CtzXE12FreezeAndB10Filter.b10_lo_ctz_sound
#print axioms Sha256CtzXE12FreezeAndB10Filter.f1_parity_lock_iff
#print axioms Sha256CtzXE12FreezeAndB10Filter.f2_carry_closed
#print axioms Sha256CtzXE12FreezeAndB10Filter.f2_b10_bit_sound
#print axioms Sha256CtzXE12FreezeAndB10Filter.f2_b10_b31_sound

-- Complete public helper axiom audit
#print axioms Sha256CtzXE12FreezeAndB10Filter.s0_32_xor
#print axioms Sha256CtzXE12FreezeAndB10Filter.s1_32_xor
#print axioms Sha256CtzXE12FreezeAndB10Filter.S0_32_xor
#print axioms Sha256CtzXE12FreezeAndB10Filter.S1_32_xor
#print axioms Sha256CtzXE12FreezeAndB10Filter.s0_H32_eq
#print axioms Sha256CtzXE12FreezeAndB10Filter.s1_H32_eq
#print axioms Sha256CtzXE12FreezeAndB10Filter.S1_H32_eq
#print axioms Sha256CtzXE12FreezeAndB10Filter.S0_H32_eq
#print axioms Sha256CtzXE12FreezeAndB10Filter.s0_flip_bit31
#print axioms Sha256CtzXE12FreezeAndB10Filter.s1_flip_bit31
#print axioms Sha256CtzXE12FreezeAndB10Filter.S1_flip_bit31
#print axioms Sha256CtzXE12FreezeAndB10Filter.S0_flip_bit31
