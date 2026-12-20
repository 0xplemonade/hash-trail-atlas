/-!
# Sha256SuperconductorAndD11Proofs.lean

Standalone, zero-import, pure-kernel Lean 4.35.0 formalization of four structural
SHA-256 `R = 39` (`b = 31`) theorems from December 19–20, 2026:

1. **Lamb's `|S12|` "Superconductor" `Ch` Support Theorem & Algebraic `ctz ≥ 6` Catch:**
   - Exact bit-mask containment `(ch e11R e10R e9R ^^^ ch e11L e10L e9L) &&& (~~~S12 ...) = 0`,
   - Exact bit-level characterization of active `Ch_12` output bits (`i ∈ S12`, exact iff when
     `xE11[i] = 0`, and exact cross-bit condition when `xE11[i] = 1`),
   - Cardinality upper bound `popcount32 (ch_R ^^^ ch_L) ≤ popcount32 S12`,
   - Exact `b = 31` Step-9 `ctz(dE9) = ctz(dA9) = 6` theorem and Step-11 algebraic `ctz(dE11) ≥ 6`
     catch when `A10L = A10R` (`xA10 = 0`) and `A11L = A11R` (`dA11 = 0`), with bit-6 sharpness,
     low-6-bit `S12` collapse, and concrete non-vacuity witnesses.

2. **Cyberaxe's `D11 == 0 ↔ dA7 == 0` Step-11..15 Cancellation Theorem:**
   - Exact closed-form `BitVec 32` cancellation eliminating `E11` between FIPS-180-4 Step 11 and
     Step 15 (`D11 = dA7 + dW15`), yielding `D11 = 0 ↔ dA7 = 0` whenever `W15L = W15R`,
   - Equivalent `dE15`-link identity,
   - Concrete FIPS-180-4 witness check on both `190324` (`E8-SUPER #2`) and `86c0f3e0` (`E8-HYPER`).

3. **`lift_dc_pruned` Exact `b = 31` Algebraic `c31` Recovery Theorem:**
   - Certifies `derive_b31_c31_bit` over all `2^224` inputs `(a5, e5, e6, e7, e8L, w9L, dw9)`:
     `((e9R - e9L - (S1 e8R - S1 e8L) - dw9) >>> 31) = ((e7 ^^^ e6) >>> 31)`.

4. **Safe 4-Bitplane `sign_only` Soundness & Monotonicity Theorem:**
   - Proves `safe_sign_only` is a sound, idempotent over-approximation preserving `'?'` (`0xF`)
     and all partial/active masks,
   - Exhibits the `m = 0xF` counterexample and exact 9-mask violation set (`0xF` plus all 8
     strict partial masks with `(m &&& 9) ≠ 0 ∧ (m &&& 6) ≠ 0`) for `buggy_sign_only`.

**Attribution:**
- **Dariia Porechna (`@dariolina`)** — valid Yukon submission `ef0e26f8-c821-488c-9326-8eaf0b223028`
  and SHA-256 Double-Claw / `< 2^80` foundation.
- **Lamb (`@lamb356`)** — `|S12|` "Superconductor" `Ch` support upper bound and `b = 31` `ctz ≥ 6`
  algebraic catch.
- **Cyberaxe (`@Jbenisek`)** — `D11 == 0 ↔ dA7 == 0` Step-11..15 cancellation law and early-filter
  architecture.

**Kernel hygiene:** zero imports, pure `BitVec 32` / `BitVec 4` / `Nat` / `Bool`, compatible with
`verify_lean.py` (single closed namespace, `#print axioms` on every public
theorem, strictly standard Lean core axioms).
-/

namespace Sha256SuperconductorAndD11Proofs

/-! ## FIPS-180-4 SHA-256 Primitives -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  BitVec.rotateRight x n

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def K9  : BitVec 32 := 0x12835b01#32
def K11 : BitVec 32 := 0x550c7dc3#32
def K15 : BitVec 32 := 0xc19bf174#32
def H31 : BitVec 32 := 0x80000000#32

/-! ## Low-Bit Modular & Abelian-Group Helpers (Private) -/

private theorem bv_add_neg_cancel (a : BitVec 32) : a + (-a) = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_cancel (a : BitVec 32) : (-a) + a = 0#32 := by
  rw [BitVec.add_comm, bv_add_neg_cancel]

private theorem bv_neg_add_eq (a b : BitVec 32) : -(a + b) = (-a) + (-b) := by
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem bv_add_sub_add (a b c d : BitVec 32) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      bv_neg_add_eq, BitVec.add_assoc, ← BitVec.add_assoc b (-c) (-d),
      BitVec.add_comm b (-c), BitVec.add_assoc (-c) b (-d), ← BitVec.add_assoc]

private theorem bv_add_sub_add_left (a b c : BitVec 32) :
    (a + b) - (a + c) = b - c := by
  rw [bv_add_sub_add, BitVec.sub_self, BitVec.zero_add]

private theorem bv_add_sub_add_right (a b c : BitVec 32) :
    (a + c) - (b + c) = a - b := by
  rw [bv_add_sub_add, BitVec.sub_self, BitVec.add_zero]

private theorem bv_sub_sub_add_right (a b c : BitVec 32) :
    (a + b) - c = a + (b - c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv_add_sub_cancel (a b : BitVec 32) :
    (a + b) - b = a := by
  rw [bv_sub_sub_add_right, BitVec.sub_self, BitVec.add_zero]

private theorem bv_add_sub_cancel_left (a b : BitVec 32) :
    (a + b) - a = b := by
  rw [BitVec.add_comm a b, bv_add_sub_cancel]

private theorem bv_sub_add_cancel (a b : BitVec 32) :
    (a - b) + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_neg_add_cancel, BitVec.add_zero]

private theorem bv_sub_sub (a b c : BitVec 32) :
    a - b - c = a - (b + c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      bv_neg_add_eq, BitVec.add_assoc]

private theorem bv_sub_sub_sub_right (a b c : BitVec 32) :
    (a - c) - (b - c) = a - b := by
  rw [BitVec.sub_eq_add_neg a c, BitVec.sub_eq_add_neg b c, bv_add_sub_add_right]

private theorem bv_sub_eq_zero_iff (a b : BitVec 32) :
    a - b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    simpa [bv_sub_add_cancel, BitVec.zero_add] using h1
  · intro h; subst h; exact BitVec.sub_self a

private theorem bv_eq_neg_of_add_eq_zero (a b : BitVec 32) (h : a + b = 0#32) :
    a = -b := by
  have h1 := congrArg (· + (-b)) h
  simpa [BitVec.add_assoc, bv_add_neg_cancel, BitVec.add_zero, BitVec.zero_add] using h1

private theorem bv_getLsbD_of_ge (x : BitVec 32) {i : Nat} (hi : 32 ≤ i) :
    x.getLsbD i = false := by
  have hlt : x.toNat < 2 ^ i :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_lt_two_pow hlt

private theorem getLsbD_eq_decide_div_mod (x : BitVec 32) (j : Nat) :
    x.getLsbD j = decide ((x.toNat / 2 ^ j) % 2 = 1) := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm 1 _, Nat.and_one_is_mod]
  cases h : (x.toNat / 2 ^ j) % 2 with
  | zero => rfl
  | succ n =>
    have hlt : (x.toNat / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hn : n = 0 := by omega
    subst hn; rfl

private theorem bv_split_bit6 (x : BitVec 32) :
    x.toNat % 128 = x.toNat % 64 + 64 * (if x.getLsbD 6 then 1 else 0) := by
  rw [getLsbD_eq_decide_div_mod x 6]
  have h64 : (2 ^ 6 : Nat) = 64 := by decide
  rw [h64]
  by_cases h : (x.toNat / 64) % 2 = 1
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

private theorem bv_split_bit31 (x : BitVec 32) :
    x.toNat = x.toNat % 2 ^ 31 + 2 ^ 31 * (if x.getLsbD 31 then 1 else 0) := by
  rw [getLsbD_eq_decide_div_mod x 31]
  have hx := x.isLt
  by_cases h : (x.toNat / 2 ^ 31) % 2 = 1
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

private theorem getLsbD_mask_low (x : BitVec 32) (k : Nat) (hk : k ≤ 32) (i : Nat) :
    (x &&& BitVec.ofNat 32 (2 ^ k - 1)).getLsbD i = (decide (i < k) && x.getLsbD i) := by
  by_cases hi : i < 32
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have hpow : (2 ^ k - 1) % 2 ^ 32 = 2 ^ k - 1 := by
      have hle : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    have htest : Nat.testBit (2 ^ k - 1) i = decide (i < k) := by
      rw [Nat.testBit_two_pow_sub_one]
    rw [htest, Bool.and_comm]
  · have hik : ¬ (i < k) := by omega
    simp [bv_getLsbD_of_ge _ (Nat.le_of_not_lt hi), hik]

private theorem toNat_mod_eq_of_low_bits_eq (x y : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (h : ∀ i, i < k → x.getLsbD i = y.getLsbD i) :
    x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hik : i < k
  · have hi32 : i < 32 := Nat.lt_of_lt_of_le hik hk
    simpa [hik, BitVec.getLsbD, hi32] using h i hik
  · simp [hik]

private theorem sub_low_bits_zero_of_mod_eq (x y : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (hmod : x.toNat % 2 ^ k = y.toNat % 2 ^ k) :
    (x - y).toNat % 2 ^ k = 0 := by
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have hsub : (x - y).toNat = (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, Nat.add_comm]
  rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
  have hadd : (x.toNat + (2 ^ 32 - y.toNat)) + y.toNat = x.toNat + 2 ^ 32 := by omega
  have h1 : ((x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ k + y.toNat % 2 ^ k) % 2 ^ k =
      (x.toNat % 2 ^ k + 0) % 2 ^ k := by
    rw [← Nat.add_mod, hadd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
  have hlt1 : (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlt2 : y.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt hlt2] at h1
  by_cases hlt : (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ k + y.toNat % 2 ^ k < 2 ^ k
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

private theorem mask_eq_zero_iff_toNat_mod_zero (z : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    z &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32 ↔ z.toNat % 2 ^ k = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hik : i < k
    · have hb := congrArg (fun v => v.getLsbD i) h
      rw [getLsbD_mask_low z k hk i] at hb
      simpa [hik, BitVec.getLsbD] using hb
    · simp [hik]
  · intro hmod
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem]
    rw [getLsbD_mask_low z k hk i]
    by_cases hik : i < k
    · have htb := congrArg (fun n => Nat.testBit n i) hmod
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit] at htb
      simpa [hik, BitVec.getLsbD] using htb
    · simp [hik]

private theorem mask_eq_of_toNat_mod_eq (z c : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (hmod : z.toNat % 2 ^ k = c.toNat % 2 ^ k) :
    z &&& BitVec.ofNat 32 (2 ^ k - 1) = c &&& BitVec.ofNat 32 (2 ^ k - 1) := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  rw [getLsbD_mask_low z k hk i, getLsbD_mask_low c k hk i]
  by_cases hik : i < k
  · have htb := congrArg (fun n => Nat.testBit n i) hmod
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
    simpa [hik, BitVec.getLsbD] using htb
  · simp [hik]

private theorem toNat_add_mod_pow (a b : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (a + b).toNat % 2 ^ k = (a.toNat + b.toNat) % 2 ^ k := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

private theorem toNat_sub_mod_pow (a b : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (a - b).toNat % 2 ^ k = (a.toNat + (2 ^ 32 - b.toNat)) % 2 ^ k := by
  have hsub : (a - b).toNat = (a.toNat + (2 ^ 32 - b.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, Nat.add_comm]
  rw [hsub, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

private theorem toNat_neg_mod_pow (a : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (-a).toNat % 2 ^ k = (2 ^ 32 - a.toNat) % 2 ^ k := by
  have hneg : (-a).toNat = (2 ^ 32 - a.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_neg]
  rw [hneg, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

private theorem getLsbD_xor_mask_zero (x y : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (h : (x - y) &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32) :
    (x ^^^ y) &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32 := by
  have hmod : (x - y).toNat % 2 ^ k = 0 := (mask_eq_zero_iff_toNat_mod_zero (x - y) k hk).1 h
  have hsub := toNat_sub_mod_pow x y k hk
  rw [hsub] at hmod
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have hadd : (x.toNat + (2 ^ 32 - y.toNat)) + y.toNat = x.toNat + 2 ^ 32 := by omega
  have h1 : ((x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ k + y.toNat % 2 ^ k) % 2 ^ k =
      (x.toNat % 2 ^ k + 0) % 2 ^ k := by
    rw [← Nat.add_mod, hadd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
  rw [hmod] at h1
  have hlt_x : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlt_y : y.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  rw [Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hlt_y, Nat.mod_eq_of_lt hlt_x] at h1
  have hxy_mod : x.toNat % 2 ^ k = y.toNat % 2 ^ k := h1.symm
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  rw [getLsbD_mask_low (x ^^^ y) k hk i]
  by_cases hik : i < k
  · have htb := congrArg (fun n => Nat.testBit n i) hxy_mod
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
    have hbit : x.getLsbD i = y.getLsbD i := by simpa [hik, BitVec.getLsbD] using htb
    simp [hik, hbit]
  · simp [hik]

/-! ## Part 1: Lamb's `|S12|` "Superconductor" `Ch` Support Theorem & `ctz ≥ 6` Catch -/

/-- Lamb's `S12` superconductor support mask for `Ch(E11, E10, E9)`. -/
def S12 (e11L xE11 xE10 xE9 : BitVec 32) : BitVec 32 :=
  xE11 ||| (e11L &&& xE10) ||| ((~~~e11L) &&& xE9)

/-- Exact Hamming weight (popcount) of the low `k` bits of a 32-bit word. -/
def popcountAux (x : BitVec 32) : Nat → Nat
  | 0 => 0
  | k + 1 => popcountAux x k + (if x.getLsbD k then 1 else 0)

/-- Exact Hamming weight (popcount) of a 32-bit word. -/
def popcount32 (x : BitVec 32) : Nat :=
  popcountAux x 32

private theorem popcountAux_le_of_mask_zero (a b : BitVec 32)
    (h : a &&& (~~~b) = 0#32) : ∀ k, k ≤ 32 → popcountAux a k ≤ popcountAux b k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    have ih := popcountAux_le_of_mask_zero a b h k (Nat.le_of_succ_le hk)
    have hbit := congrArg (fun v => v.getLsbD k) h
    have hk32 : k < 32 := Nat.lt_of_succ_le hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk32,
      decide_true, Bool.true_and] at hbit
    unfold popcountAux
    cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all <;> omega

/-- **Theorem 1a (Lamb's `|S12|` Superconductor `Ch` Support Containment):**
    For ALL 32-bit states `(e11L, e11R, e10L, e10R, e9L, e9R)`, every bit where
    `ch e11R e10R e9R` differs from `ch e11L e10L e9L` lies inside `S12`. -/
theorem lamb_s12_ch_support_mask_containment
    (e11L e11R e10L e10R e9L e9R : BitVec 32) :
    (ch e11R e10R e9R ^^^ ch e11L e10L e9L) &&&
      (~~~S12 e11L (e11L ^^^ e11R) (e10L ^^^ e10R) (e9L ^^^ e9R)) = 0#32 := by
  have hb : ∀ a b c d e f : Bool,
      ((((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) &&
        !(((a ^^ b) || (a && (c ^^ d))) || (!a && (e ^^ f)))) = false := by decide +kernel
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  simp only [ch, S12, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or,
    BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  exact hb (e11L.getLsbD i) (e11R.getLsbD i) (e10L.getLsbD i)
    (e10R.getLsbD i) (e9L.getLsbD i) (e9R.getLsbD i)

/-- **Theorem 1b (Exact Bit-Level Characterization of `Ch_12` Activity on `S12`):**
    At every bit `i < 32`:
    1. Activity implies `i ∈ S12`;
    2. When `xE11[i] = 0`, `Ch_12` is active at bit `i` **iff** `i ∈ S12`;
    3. When `xE11[i] = 1`, `Ch_12` is active at bit `i` **iff** the cross-inputs disagree
       (`e10L[i] ≠ e9R[i]` if `e11L[i] = 1`, `e10R[i] ≠ e9L[i]` if `e11L[i] = 0`);
    4. In particular, when `xE11[i] = 1` and `xE10[i] = xE9[i] = 0`, `Ch_12` is active at `i`
       **iff** `e10L[i] ≠ e9L[i]`. -/
theorem lamb_s12_ch_bit_characterization
    (e11L e11R e10L e10R e9L e9R : BitVec 32) (i : Nat) (hi : i < 32) :
    ((ch e11R e10R e9R ^^^ ch e11L e10L e9L).getLsbD i = true →
      (S12 e11L (e11L ^^^ e11R) (e10L ^^^ e10R) (e9L ^^^ e9R)).getLsbD i = true) ∧
    ((e11L ^^^ e11R).getLsbD i = false →
      (ch e11R e10R e9R ^^^ ch e11L e10L e9L).getLsbD i =
        (S12 e11L (e11L ^^^ e11R) (e10L ^^^ e10R) (e9L ^^^ e9R)).getLsbD i) ∧
    ((e11L ^^^ e11R).getLsbD i = true →
      (ch e11R e10R e9R ^^^ ch e11L e10L e9L).getLsbD i =
        if e11L.getLsbD i then (e10L.getLsbD i != e9R.getLsbD i)
        else (e10R.getLsbD i != e9L.getLsbD i)) ∧
    ((e11L ^^^ e11R).getLsbD i = true →
      (e10L ^^^ e10R).getLsbD i = false →
      (e9L ^^^ e9R).getLsbD i = false →
      (ch e11R e10R e9R ^^^ ch e11L e10L e9L).getLsbD i =
        (e10L.getLsbD i != e9L.getLsbD i)) := by
  have hb : ∀ a b c d e f : Bool,
      ((((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) = true →
        (((a ^^ b) || (a && (c ^^ d))) || (!a && (e ^^ f))) = true) ∧
      ((a ^^ b) = false →
        (((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) =
          (((a ^^ b) || (a && (c ^^ d))) || (!a && (e ^^ f)))) ∧
      ((a ^^ b) = true →
        (((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) =
          if a then (c != f) else (d != e)) ∧
      ((a ^^ b) = true → (c ^^ d) = false → (e ^^ f) = false →
        (((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) = (c != e)) := by decide +kernel
  simp only [ch, S12, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  exact hb (e11L.getLsbD i) (e11R.getLsbD i) (e10L.getLsbD i)
    (e10R.getLsbD i) (e9L.getLsbD i) (e9R.getLsbD i)

/-- **Theorem 1c (`|S12|` Cardinality Upper Bound):**
    The number of active `Ch_12` output bits is bounded above by `|S12| = popcount32 S12`. -/
theorem lamb_s12_ch_popcount_le
    (e11L e11R e10L e10R e9L e9R : BitVec 32) :
    popcount32 (ch e11R e10R e9R ^^^ ch e11L e10L e9L) ≤
      popcount32 (S12 e11L (e11L ^^^ e11R) (e10L ^^^ e10R) (e9L ^^^ e9R)) :=
  popcountAux_le_of_mask_zero _ _
    (lamb_s12_ch_support_mask_containment e11L e11R e10L e10R e9L e9R) 32 (Nat.le_refl 32)

private theorem rotr32_xor (x y : BitVec 32) (n : Nat) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  simp only [rotr32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - n % 32 <;> simp [h]

private theorem bool_xor3_distrib (a b c d e f : Bool) :
    (((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) = (((a ^^ c) ^^ e) ^^ ((b ^^ d) ^^ f)) := by
  revert a b c d e f; decide +kernel

private theorem S0_xor_H31 (x : BitVec 32) : S0 (x ^^^ H31) = S0 x ^^^ 0x20040200#32 := by
  have hconst : S0 H31 = 0x20040200#32 := by decide +kernel
  have hlin : S0 (x ^^^ H31) = S0 x ^^^ S0 H31 := by
    unfold S0
    rw [rotr32_xor, rotr32_xor, rotr32_xor]
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor]
    exact bool_xor3_distrib _ _ _ _ _ _
  rw [hlin, hconst]

private theorem S1_xor_H31 (x : BitVec 32) : S1 (x ^^^ H31) = S1 x ^^^ 0x02100040#32 := by
  have hconst : S1 H31 = 0x02100040#32 := by decide +kernel
  have hlin : S1 (x ^^^ H31) = S1 x ^^^ S1 H31 := by
    unfold S1
    rw [rotr32_xor, rotr32_xor, rotr32_xor]
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor]
    exact bool_xor3_distrib _ _ _ _ _ _
  rw [hlin, hconst]

private theorem s0_xor_H31 (x : BitVec 32) : s0 (x ^^^ H31) = s0 x ^^^ 0x11002000#32 := by
  have hconst : s0 H31 = 0x11002000#32 := by decide +kernel
  have hlin : s0 (x ^^^ H31) = s0 x ^^^ s0 H31 := by
    unfold s0
    rw [rotr32_xor, rotr32_xor]
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
    exact bool_xor3_distrib _ _ _ _ _ _
  rw [hlin, hconst]

private theorem xor_const_low_mod (x c : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (hc : c &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32) :
    (x ^^^ c).toNat % 2 ^ k = x.toNat % 2 ^ k := by
  apply toNat_mod_eq_of_low_bits_eq _ _ k hk
  intro i hik
  have hb := congrArg (fun v => v.getLsbD i) hc
  rw [getLsbD_mask_low c k hk i] at hb
  have hci : c.getLsbD i = false := by simpa [hik] using hb
  simp [BitVec.getLsbD_xor, hci]

private theorem toNat_add_mod128 (a b : BitVec 32) :
    (a + b).toNat % 128 = (a.toNat % 128 + b.toNat % 128) % 128 := by
  rw [show (128 : Nat) = 2 ^ 7 from rfl, toNat_add_mod_pow _ _ 7 (by decide), Nat.add_mod]

private theorem toNat_sub_mod128 (a b : BitVec 32) :
    (a - b).toNat % 128 = (a.toNat % 128 + (128 - b.toNat % 128)) % 128 := by
  have h1 := toNat_sub_mod_pow a b 7 (by decide)
  change (a - b).toNat % 128 = (a.toNat + (2 ^ 32 - b.toNat)) % 128 at h1
  rw [h1]
  have hb : b.toNat < 2 ^ 32 := b.isLt
  omega

private theorem b31_S1_diff_mod128 (e8L : BitVec 32) :
    (S1 (e8L ^^^ H31) - S1 e8L).toNat % 128 = 64 := by
  rw [S1_xor_H31, toNat_sub_mod128]
  have hlo6 : (S1 e8L ^^^ 0x02100040#32).toNat % 64 = (S1 e8L).toNat % 64 :=
    xor_const_low_mod _ _ 6 (by decide +kernel) (by decide +kernel)
  have hbit6 : (S1 e8L ^^^ 0x02100040#32).getLsbD 6 = !(S1 e8L).getLsbD 6 := by
    have hc : (0x02100040#32 : BitVec 32).getLsbD 6 = true := by decide +kernel
    rw [BitVec.getLsbD_xor, hc, Bool.xor_true]
  have hsplit_a := bv_split_bit6 (S1 e8L ^^^ 0x02100040#32)
  have hsplit_b := bv_split_bit6 (S1 e8L)
  rw [hlo6, hbit6] at hsplit_a
  rw [hsplit_a, hsplit_b]
  cases (S1 e8L).getLsbD 6 <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> omega

private theorem b31_ch_flip_eq (e8L e7 e6 : BitVec 32) :
    ch (e8L ^^^ H31) e7 e6 = ch e8L e7 e6 ^^^ ((e7 ^^^ e6) &&& H31) := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  simp only [ch, H31, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  by_cases h31 : i = 31
  · subst h31
    have hh : (0x80000000#32 : BitVec 32).getLsbD 31 = true := rfl
    rw [hh]
    cases e8L.getLsbD 31 <;> cases e7.getLsbD 31 <;> cases e6.getLsbD 31 <;> rfl
  · have hh : (0x80000000#32 : BitVec 32).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm h31)
    rw [hh]
    cases e8L.getLsbD i <;> cases e7.getLsbD i <;> cases e6.getLsbD i <;> rfl

private theorem b31_maj_flip_eq (a8L a7 a6 : BitVec 32) :
    maj (a8L ^^^ H31) a7 a6 = maj a8L a7 a6 ^^^ ((a7 ^^^ a6) &&& H31) := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  simp only [maj, H31, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases h31 : i = 31
  · subst h31
    have hh : (0x80000000#32 : BitVec 32).getLsbD 31 = true := rfl
    rw [hh]
    cases a8L.getLsbD 31 <;> cases a7.getLsbD 31 <;> cases a6.getLsbD 31 <;> rfl
  · have hh : (0x80000000#32 : BitVec 32).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm h31)
    rw [hh]
    cases a8L.getLsbD i <;> cases a7.getLsbD i <;> cases a6.getLsbD i <;> rfl

private theorem flip_H31_sub_eq (x m : BitVec 32) :
    (x ^^^ (m &&& H31)) - x = m &&& H31 := by
  by_cases hm : m.getLsbD 31 = true
  · have hmh : m &&& H31 = H31 := by
      ext i hi
      simp only [← BitVec.getLsbD_eq_getElem, H31, BitVec.getLsbD_and]
      by_cases h31 : i = 31
      · subst h31; simp [hm]
      · have hh : (0x80000000#32 : BitVec 32).getLsbD i = false := by
          simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
          have : (0x80000000 : Nat) = 2 ^ 31 := rfl
          rw [this, Nat.testBit_two_pow]
          exact decide_eq_false (Ne.symm h31)
        simp [hh]
    rw [hmh]
    apply BitVec.eq_of_toNat_eq
    have hlo : (x ^^^ H31).toNat % 2 ^ 31 = x.toNat % 2 ^ 31 := by
      apply toNat_mod_eq_of_low_bits_eq _ _ 31 (by decide)
      intro i hi31
      have hi32 : i < 32 := by omega
      have hh : H31.getLsbD i = false := by
        simp only [H31, BitVec.getLsbD_ofNat, hi32, decide_true, Bool.true_and]
        have : (0x80000000 : Nat) = 2 ^ 31 := by decide +kernel
        rw [this, Nat.testBit_two_pow]
        exact decide_eq_false (by omega)
      simp [BitVec.getLsbD_xor, hh]
    have hbit31 : (x ^^^ H31).getLsbD 31 = !x.getLsbD 31 := by
      have hh : H31.getLsbD 31 = true := by decide +kernel
      rw [BitVec.getLsbD_xor, hh, Bool.xor_true]
    have hx_split := bv_split_bit31 x
    have hxh_split := bv_split_bit31 (x ^^^ H31)
    rw [hlo, hbit31] at hxh_split
    have hH31 : H31.toNat = 2 ^ 31 := by decide +kernel
    have hrem : x.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (Nat.two_pow_pos 31)
    have hlt31 : (2 ^ 31 : Nat) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by decide)
    rw [BitVec.toNat_sub, hH31]
    generalize x.toNat % 2 ^ 31 = r at hx_split hxh_split hrem
    rw [hx_split, hxh_split]
    cases x.getLsbD 31
    · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
      have heq : 2 ^ 32 - (r + 2 ^ 31 * 0) + (r + 2 ^ 31 * 1) = 2 ^ 31 + 2 ^ 32 := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt31]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      have heq : 2 ^ 32 - (r + 2 ^ 31 * 1) + (r + 2 ^ 31 * 0) = 2 ^ 31 := by omega
      rw [heq, Nat.mod_eq_of_lt hlt31]
  · have hmf : m.getLsbD 31 = false := by
      cases h : m.getLsbD 31
      · rfl
      · exact absurd h hm
    have hmh : m &&& H31 = 0#32 := by
      ext i hi
      simp only [← BitVec.getLsbD_eq_getElem, H31, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h31 : i = 31
      · subst h31; rw [hmf]; rfl
      · have hh : (0x80000000#32 : BitVec 32).getLsbD i = false := by
          simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
          have : (0x80000000 : Nat) = 2 ^ 31 := rfl
          rw [this, Nat.testBit_two_pow]
          exact decide_eq_false (Ne.symm h31)
        rw [hh]; simp
    rw [hmh]
    simp

private theorem neg_mod128_zero (n : Nat) (h : n % 128 = 0) (hlt : n < 2 ^ 32) :
    (2 ^ 32 - n) % 128 = 0 := by omega

private theorem neg_mod64_zero (n : Nat) (h : n % 64 = 0) (hlt : n < 2 ^ 32) :
    (2 ^ 32 - n) % 64 = 0 := by omega

private theorem neg_mod128_eq (n : Nat) (hlt : n < 2 ^ 32) :
    (2 ^ 32 - n) % 128 = (128 - n % 128) % 128 := by omega

private theorem mod64_zero_of_mod128_eq64 (n : Nat) (h : n % 128 = 64) :
    n % 64 = 0 := by omega

private theorem div64_mod2_eq_mod128_div64 (n : Nat) :
    (n / 64) % 2 = (n % 128) / 64 := by omega

/-- **Theorem 1d (Step-9 Exact `ctz(dE9) = ctz(dA9) = 6` Law for `b = 31`):**
    Under `b = 31` (`dA8 = dE8 = dW8 = 2^31`, `dW9 = -(s0(W8R) - s0(W8L))`, pre-Step-8 equality),
    BOTH `dE9 = E9R - E9L` and `dA9 = A9R - A9L` vanish identically on bits `0..5` and have
    bit `6` unconditionally equal to `1` (`ctz(dE9) = ctz(dA9) = 6`). -/
theorem lamb_b31_step9_exact_ctz6
    (a5 e5 a6 e6 a7 e7 a8L e8L w8L w9L : BitVec 32) :
    let a8R := a8L ^^^ H31
    let e8R := e8L ^^^ H31
    let w8R := w8L ^^^ H31
    let dw9 := -(s0 w8R - s0 w8L)
    let w9R := w9L + dw9
    let t1L := e5 + S1 e8L + ch e8L e7 e6 + K9 + w9L
    let t1R := e5 + S1 e8R + ch e8R e7 e6 + K9 + w9R
    let e9L := a5 + t1L
    let e9R := a5 + t1R
    let a9L := t1L + S0 a8L + maj a8L a7 a6
    let a9R := t1R + S0 a8R + maj a8R a7 a6
    ((e9R - e9L) &&& 0x3F#32 = 0#32 ∧ (e9R - e9L) &&& 0x7F#32 = 0x40#32) ∧
    ((a9R - a9L) &&& 0x3F#32 = 0#32 ∧ (a9R - a9L) &&& 0x7F#32 = 0x40#32) := by
  intro a8R e8R w8R dw9 w9R t1L t1R e9L e9R a9L a9R
  have hd_dw9 : dw9.toNat % 128 = 0 := by
    have hsw : (s0 w8R - s0 w8L).toNat % 128 = 0 := by
      apply sub_low_bits_zero_of_mod_eq _ _ 7 (by decide)
      rw [show w8R = w8L ^^^ H31 from rfl, s0_xor_H31]
      exact xor_const_low_mod _ _ 7 (by decide +kernel) (by decide +kernel)
    have hneg := toNat_neg_mod_pow (s0 w8R - s0 w8L) 7 (by decide)
    change (-(s0 w8R - s0 w8L)).toNat % 128 = 0
    rw [hneg]
    exact neg_mod128_zero _ hsw (s0 w8R - s0 w8L).isLt
  have hd_ch : (ch e8R e7 e6 - ch e8L e7 e6).toNat % 128 = 0 := by
    rw [show e8R = e8L ^^^ H31 from rfl, b31_ch_flip_eq, flip_H31_sub_eq]
    have h31 : H31 &&& 0x7F#32 = 0#32 := by decide +kernel
    have hzero : ((e7 ^^^ e6) &&& H31) &&& 0x7F#32 = 0#32 := by
      rw [BitVec.and_assoc, h31, BitVec.and_zero]
    exact (mask_eq_zero_iff_toNat_mod_zero _ 7 (by decide)).1 hzero
  have hd_S1 : (S1 e8R - S1 e8L).toNat % 128 = 64 := b31_S1_diff_mod128 e8L
  have he9_eq : e9R - e9L = (S1 e8R - S1 e8L) + (ch e8R e7 e6 - ch e8L e7 e6) + dw9 := by
    simp only [e9R, e9L, t1R, t1L, w9R]
    rw [bv_add_sub_add_left]
    rw [bv_add_sub_add, bv_add_sub_cancel_left]
    rw [bv_add_sub_add_right, bv_add_sub_add, bv_add_sub_add_left]
  have he9_mod128 : (e9R - e9L).toNat % 128 = 64 := by
    rw [he9_eq, toNat_add_mod128, toNat_add_mod128, hd_S1, hd_ch, hd_dw9]
  have hd_S0 : (S0 a8R - S0 a8L).toNat % 128 = 0 := by
    apply sub_low_bits_zero_of_mod_eq _ _ 7 (by decide)
    rw [show a8R = a8L ^^^ H31 from rfl, S0_xor_H31]
    exact xor_const_low_mod _ _ 7 (by decide +kernel) (by decide +kernel)
  have hd_maj : (maj a8R a7 a6 - maj a8L a7 a6).toNat % 128 = 0 := by
    rw [show a8R = a8L ^^^ H31 from rfl, b31_maj_flip_eq, flip_H31_sub_eq]
    have h31 : H31 &&& 0x7F#32 = 0#32 := by decide +kernel
    have hzero : ((a7 ^^^ a6) &&& H31) &&& 0x7F#32 = 0#32 := by
      rw [BitVec.and_assoc, h31, BitVec.and_zero]
    exact (mask_eq_zero_iff_toNat_mod_zero _ 7 (by decide)).1 hzero
  have ha9_eq : a9R - a9L = (e9R - e9L) + (S0 a8R - S0 a8L) + (maj a8R a7 a6 - maj a8L a7 a6) := by
    simp only [a9R, a9L, e9R, e9L]
    rw [bv_add_sub_add_left a5 t1R t1L, bv_add_sub_add, bv_add_sub_add]
  have ha9_mod128 : (a9R - a9L).toNat % 128 = 64 := by
    rw [ha9_eq, toNat_add_mod128, toNat_add_mod128, he9_mod128, hd_S0, hd_maj]
  have hc64 : (0x40#32 : BitVec 32).toNat % 2 ^ 7 = 64 := by decide +kernel
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (mask_eq_zero_iff_toNat_mod_zero _ 6 (by decide)).2 (mod64_zero_of_mod128_eq64 _ he9_mod128)
  · exact mask_eq_of_toNat_mod_eq (e9R - e9L) 0x40#32 7 (by decide) (he9_mod128.trans hc64.symm)
  · exact (mask_eq_zero_iff_toNat_mod_zero _ 6 (by decide)).2 (mod64_zero_of_mod128_eq64 _ ha9_mod128)
  · exact mask_eq_of_toNat_mod_eq (a9R - a9L) 0x40#32 7 (by decide) (ha9_mod128.trans hc64.symm)

private theorem step11_ctz6_core
    (a7 a8L a9L a9R a10 a11 e11L e11R e9L e9R xE10 : BitVec 32)
    (he9_lo6 : (e9R - e9L) &&& 0x3F#32 = 0#32)
    (ha9_lo6 : (a9R - a9L) &&& 0x3F#32 = 0#32)
    (ha9_lo7 : (a9R - a9L) &&& 0x7F#32 = 0x40#32)
    (h11L : a11 = (e11L - a7) + S0 a10 + maj a10 a9L a8L)
    (h11R : a11 = (e11R - a7) + S0 a10 + maj a10 a9R (a8L ^^^ H31)) :
    (e11R - e11L) &&& 0x3F#32 = 0#32 ∧
    (e11R ^^^ e11L) &&& 0x3F#32 = 0#32 ∧
    (e11R - e11L).getLsbD 6 = (a10.getLsbD 6 != a8L.getLsbD 6) ∧
    (S12 e11L (e11L ^^^ e11R) xE10 (e9L ^^^ e9R) &&& 0x3F#32 = (e11L &&& xE10) &&& 0x3F#32) := by
  have ha9_xor6 : (a9R ^^^ a9L) &&& 0x3F#32 = 0#32 :=
    getLsbD_xor_mask_zero a9R a9L 6 (by decide) ha9_lo6
  have he9_xor6 : (e9R ^^^ e9L) &&& 0x3F#32 = 0#32 :=
    getLsbD_xor_mask_zero e9R e9L 6 (by decide) he9_lo6
  have ha9_bits_lt6 : ∀ i, i < 6 → a9R.getLsbD i = a9L.getLsbD i := by
    intro i hi6
    have hb := congrArg (fun v => v.getLsbD i) ha9_xor6
    rw [getLsbD_mask_low (a9R ^^^ a9L) 6 (by decide) i] at hb
    simp [hi6, BitVec.getLsbD_xor] at hb
    exact hb
  have ha8_bits_lt7 : ∀ i, i < 7 → (a8L ^^^ H31).getLsbD i = a8L.getLsbD i := by
    intro i hi7
    have hh : H31.getLsbD i = false := by
      have hi32 : i < 32 := by omega
      simp only [H31, BitVec.getLsbD_ofNat, hi32, decide_true, Bool.true_and]
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    simp [BitVec.getLsbD_xor, hh]
  have ha9_bit6 : a9R.getLsbD 6 = !a9L.getLsbD 6 := by
    have hmod : (a9R - a9L).toNat % 128 = 64 := by
      have hm := congrArg (fun v => v.toNat) ha9_lo7
      have h7 : ∀ v : BitVec 32, (v &&& 0x7F#32).toNat = v.toNat % 128 := by
        intro v
        apply Nat.eq_of_testBit_eq
        intro j
        rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow]
        have h1 := getLsbD_mask_low v 7 (by decide) j
        simpa [BitVec.getLsbD] using h1
      rw [h7] at hm; simpa using hm
    have ha9_m6 : a9R.toNat % 64 = a9L.toNat % 64 :=
      toNat_mod_eq_of_low_bits_eq a9R a9L 6 (by decide) ha9_bits_lt6
    rw [toNat_sub_mod128] at hmod
    have hsplitR := bv_split_bit6 a9R
    have hsplitL := bv_split_bit6 a9L
    rw [hsplitR, hsplitL, ha9_m6] at hmod
    cases hR : a9R.getLsbD 6 <;> cases hL : a9L.getLsbD 6 <;>
      simp only [hR, hL, Bool.false_eq_true, ite_true, ite_false] at hmod <;> first | rfl | omega
  have hde11 : e11R - e11L = -(maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L) := by
    have heq : (e11R - a7) + S0 a10 + maj a10 a9R (a8L ^^^ H31) =
        (e11L - a7) + S0 a10 + maj a10 a9L a8L := by
      rw [← h11R, ← h11L]
    have hsub0 : ((e11R - a7) + S0 a10 + maj a10 a9R (a8L ^^^ H31)) -
        ((e11L - a7) + S0 a10 + maj a10 a9L a8L) = 0#32 := by
      rw [heq, BitVec.sub_self]
    rw [bv_add_sub_add, bv_add_sub_add_right, bv_sub_sub_sub_right] at hsub0
    exact bv_eq_neg_of_add_eq_zero _ _ hsub0
  have hmaj_lt6 : ∀ i, i < 6 →
      (maj a10 a9R (a8L ^^^ H31)).getLsbD i = (maj a10 a9L a8L).getLsbD i := by
    intro i hi6
    simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      ha9_bits_lt6 i hi6, ha8_bits_lt7 i (by omega)]
  have hmaj_mod6 : (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).toNat % 64 = 0 :=
    sub_low_bits_zero_of_mod_eq _ _ 6 (by decide)
      (toNat_mod_eq_of_low_bits_eq _ _ 6 (by decide) hmaj_lt6)
  have hde11_lo6 : (e11R - e11L) &&& 0x3F#32 = 0#32 := by
    apply (mask_eq_zero_iff_toNat_mod_zero _ 6 (by decide)).2
    rw [hde11, toNat_neg_mod_pow _ 6 (by decide)]
    exact neg_mod64_zero _ hmaj_mod6 (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).isLt
  have hxe11_lo6 : (e11R ^^^ e11L) &&& 0x3F#32 = 0#32 :=
    getLsbD_xor_mask_zero e11R e11L 6 (by decide) hde11_lo6
  have hbit6 : (e11R - e11L).getLsbD 6 = (a10.getLsbD 6 != a8L.getLsbD 6) := by
    have hmaj_b6 : (maj a10 a9R (a8L ^^^ H31)).getLsbD 6 =
        if (a10.getLsbD 6 != a8L.getLsbD 6) then !(maj a10 a9L a8L).getLsbD 6
        else (maj a10 a9L a8L).getLsbD 6 := by
      simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha9_bit6, ha8_bits_lt7 6 (by decide)]
      have hb : ∀ p q r : Bool,
          (((p && !q) ^^ (p && r)) ^^ (!q && r)) =
            (if (p != r) then !(((p && q) ^^ (p && r)) ^^ (q && r))
            else (((p && q) ^^ (p && r)) ^^ (q && r))) := by decide +kernel
      exact hb (a10.getLsbD 6) (a9L.getLsbD 6) (a8L.getLsbD 6)
    have hm6_eq : (maj a10 a9R (a8L ^^^ H31)).toNat % 64 = (maj a10 a9L a8L).toNat % 64 :=
      toNat_mod_eq_of_low_bits_eq _ _ 6 (by decide) hmaj_lt6
    have hsplitM1 := bv_split_bit6 (maj a10 a9R (a8L ^^^ H31))
    have hsplitM0 := bv_split_bit6 (maj a10 a9L a8L)
    have hmod_dmaj : (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).toNat % 128 =
        if (a10.getLsbD 6 != a8L.getLsbD 6) then 64 else 0 := by
      rw [toNat_sub_mod128, hsplitM1, hsplitM0, hm6_eq, hmaj_b6]
      cases (a10.getLsbD 6 != a8L.getLsbD 6) <;> cases (maj a10 a9L a8L).getLsbD 6 <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> omega
    have hmod_de11 : (e11R - e11L).toNat % 128 =
        if (a10.getLsbD 6 != a8L.getLsbD 6) then 64 else 0 := by
      rw [hde11, toNat_neg_mod_pow _ 7 (by decide)]
      change (2 ^ 32 - (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).toNat) % 128 = _
      rw [neg_mod128_eq _ (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).isLt, hmod_dmaj]
      cases (a10.getLsbD 6 != a8L.getLsbD 6) <;> decide
    have htb : (e11R - e11L).getLsbD 6 = decide (((e11R - e11L).toNat % 128) / 64 = 1) := by
      rw [getLsbD_eq_decide_div_mod]
      have h64 : (2 ^ 6 : Nat) = 64 := by decide
      rw [h64, div64_mod2_eq_mod128_div64]
    rw [htb, hmod_de11]
    cases (a10.getLsbD 6 != a8L.getLsbD 6) <;> decide
  have hs12_lo6 :
      S12 e11L (e11L ^^^ e11R) xE10 (e9L ^^^ e9R) &&& 0x3F#32 = (e11L &&& xE10) &&& 0x3F#32 := by
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem]
    have h1 := congrArg (fun v => v.getLsbD i) hxe11_lo6
    have h2 := congrArg (fun v => v.getLsbD i) he9_xor6
    rw [getLsbD_mask_low _ 6 (by decide) i] at h1 h2
    rw [getLsbD_mask_low _ 6 (by decide) i, getLsbD_mask_low _ 6 (by decide) i]
    by_cases hi6 : i < 6
    · simp only [hi6, decide_true, Bool.true_and, BitVec.getLsbD_zero] at h1 h2 ⊢
      simp only [S12, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
      have h1' : (e11L.getLsbD i ^^ e11R.getLsbD i) = false := by
        rw [Bool.xor_comm]; simpa [BitVec.getLsbD_xor] using h1
      have h2' : (e9L.getLsbD i ^^ e9R.getLsbD i) = false := by
        rw [Bool.xor_comm]; simpa [BitVec.getLsbD_xor] using h2
      simp [h1', h2']
    · simp [hi6]
  exact ⟨hde11_lo6, hxe11_lo6, hbit6, hs12_lo6⟩

/-- **Theorem 1e (Lamb's Algebraic `ctz(dE11) ≥ 6` Catch for `b = 31` with `xA10 = 0, dA11 = 0`):**
    Under `b = 31` Step-9 propagation (`dA8 = dE8 = dW8 = 2^31`, `dW9 = -(s0 W8R - s0 W8L)`),
    if `A10L = A10R` (`xA10 = 0`), `A11L = A11R` (`dA11 = 0`), `A7L = A7R`, and `(E11L, E11R)`
    satisfy the FIPS-180-4 Step-11 `A11 - E11 = T2_11 - A7` relation, then:
    1. `(e11R - e11L) &&& 0x3F#32 = 0#32` (`ctz(dE11) ≥ 6` — low 6 bits of `dE11` vanish!);
    2. `(e11R ^^^ e11L) &&& 0x3F#32 = 0#32` (`ctz(xE11) ≥ 6`);
    3. Exact bit-6 sharpness: `(e11R - e11L).getLsbD 6 = (a10.getLsbD 6 != a8L.getLsbD 6)`;
    4. Low-6-bit `S12` collapse: for any `xE10`, `S12 e11L (e11L ^^^ e11R) xE10 (e9L ^^^ e9R) &&& 0x3F#32 = (e11L &&& xE10) &&& 0x3F#32`. -/
theorem lamb_b31_xA10_zero_dE11_ctz_ge_6
    (a5 e5 a6 e6 a7 e7 a8L e8L w8L w9L a10 a11 e11L e11R xE10 : BitVec 32)
    (h11L : a11 = (e11L - a7) + S0 a10 +
      maj a10 ((e5 + S1 e8L + ch e8L e7 e6 + K9 + w9L) + S0 a8L + maj a8L a7 a6) a8L)
    (h11R : a11 = (e11R - a7) + S0 a10 +
      maj a10 ((e5 + S1 (e8L ^^^ H31) + ch (e8L ^^^ H31) e7 e6 + K9 +
        (w9L + (-(s0 (w8L ^^^ H31) - s0 w8L)))) + S0 (a8L ^^^ H31) +
        maj (a8L ^^^ H31) a7 a6) (a8L ^^^ H31)) :
    let e9L := a5 + (e5 + S1 e8L + ch e8L e7 e6 + K9 + w9L)
    let e9R := a5 + (e5 + S1 (e8L ^^^ H31) + ch (e8L ^^^ H31) e7 e6 + K9 +
      (w9L + (-(s0 (w8L ^^^ H31) - s0 w8L))))
    (e11R - e11L) &&& 0x3F#32 = 0#32 ∧
    (e11R ^^^ e11L) &&& 0x3F#32 = 0#32 ∧
    (e11R - e11L).getLsbD 6 = (a10.getLsbD 6 != a8L.getLsbD 6) ∧
    (S12 e11L (e11L ^^^ e11R) xE10 (e9L ^^^ e9R) &&& 0x3F#32 = (e11L &&& xE10) &&& 0x3F#32) := by
  have hstep9 := lamb_b31_step9_exact_ctz6 a5 e5 a6 e6 a7 e7 a8L e8L w8L w9L
  exact step11_ctz6_core a7 a8L _ _ a10 a11 e11L e11R _ _ xE10
    hstep9.1.1 hstep9.2.1 hstep9.2.2 h11L h11R

/-- **Theorem 1f (Non-Vacuity & Sharpness Witnesses for Lamb's `ctz ≥ 6` Catch):**
    Constructs two concrete valid `b = 31, xA10 = 0, dA11 = 0` Step-9/11 witnesses:
    - Witness 1 (`a10 = 0x40, a8L = 0`): achieves `ctz(dE11) = 6` (`dE11 &&& 0x7F = 0x40`);
    - Witness 2 (`a10 = 0, a8L = 0`): achieves `ctz(dE11) ≥ 7` (`dE11 &&& 0x7F = 0`). -/
theorem lamb_b31_ctz6_sharpness_witnesses :
    (∃ (a10 e11L e11R : BitVec 32),
      let a9L := (0#32 + S1 0#32 + ch 0#32 0#32 0#32 + K9 + 0#32) + S0 0#32 + maj 0#32 0#32 0#32
      let a9R := (0#32 + S1 (0#32 ^^^ H31) + ch (0#32 ^^^ H31) 0#32 0#32 + K9 +
          (0#32 + (-(s0 (0#32 ^^^ H31) - s0 0#32)))) + S0 (0#32 ^^^ H31) + maj (0#32 ^^^ H31) 0#32 0#32
      0#32 = (e11L - 0#32) + S0 a10 + maj a10 a9L 0#32 ∧
      0#32 = (e11R - 0#32) + S0 a10 + maj a10 a9R (0#32 ^^^ H31) ∧
      (e11R - e11L) &&& 0x7F#32 = 0x40#32) ∧
    (∃ (a10 e11L e11R : BitVec 32),
      let a9L := (0#32 + S1 0#32 + ch 0#32 0#32 0#32 + K9 + 0#32) + S0 0#32 + maj 0#32 0#32 0#32
      let a9R := (0#32 + S1 (0#32 ^^^ H31) + ch (0#32 ^^^ H31) 0#32 0#32 + K9 +
          (0#32 + (-(s0 (0#32 ^^^ H31) - s0 0#32)))) + S0 (0#32 ^^^ H31) + maj (0#32 ^^^ H31) 0#32 0#32
      0#32 = (e11L - 0#32) + S0 a10 + maj a10 a9L 0#32 ∧
      0#32 = (e11R - 0#32) + S0 a10 + maj a10 a9R (0#32 ^^^ H31) ∧
      (e11R - e11L) &&& 0x7F#32 = 0#32) := by
  have ha9L : (0#32 + S1 0#32 + ch 0#32 0#32 0#32 + K9 + 0#32) + S0 0#32 + maj 0#32 0#32 0#32 =
      0x12835b01#32 := by decide +kernel
  have ha9R : (0#32 + S1 (0#32 ^^^ H31) + ch (0#32 ^^^ H31) 0#32 0#32 + K9 +
      (0#32 + (-(s0 (0#32 ^^^ H31) - s0 0#32)))) + S0 (0#32 ^^^ H31) +
      maj (0#32 ^^^ H31) 0#32 0#32 = 0x23973d41#32 := by decide +kernel
  refine ⟨⟨0x40#32, 0xfdfefff0#32, 0xfdfeffb0#32, ?_, ?_, by decide +kernel⟩,
    ⟨0#32, 0#32, 0#32, ?_, ?_, by decide +kernel⟩⟩
  · rw [ha9L]; decide +kernel
  · rw [ha9R]; decide +kernel
  · rw [ha9L]; decide +kernel
  · rw [ha9R]; decide +kernel

/-! ## Part 2: Cyberaxe's `D11 == 0 ↔ dA7 == 0` Step-11..15 Cancellation Theorem -/

/-- Exact FIPS-180-4 single-round SHA-256 compression relation at step `r`. -/
abbrev Sha256Round
    (a_m1 a_m2 a_m3 a_m4 e_m1 e_m2 e_m3 e_m4 k w a_out e_out : BitVec 32) : Prop :=
  let t1 := e_m4 + S1 e_m1 + ch e_m1 e_m2 e_m3 + k + w
  let t2 := S0 a_m1 + maj a_m1 a_m2 a_m3
  a_out = t1 + t2 ∧ e_out = a_m4 + t1

/-- Cyberaxe's pure Step-11..15 differential observable `D11` (independent of `E11`, `A7`, `W11..W14`). -/
def D11_expr
    (a15L a15R a14L a14R a13L a13R a12L a12R
     a11L a11R a10L a10R a9L a9R a8L a8R
     e14L e14R e13L e13R e12L e12R : BitVec 32) : BitVec 32 :=
  ((a15R - a15L) - (S0 a14R - S0 a14L) - (maj a14R a13R a12R - maj a14L a13L a12L))
  - ((S1 e14R - S1 e14L) + (ch e14R e13R e12R - ch e14L e13L e12L))
  + ((S0 a10R - S0 a10L) + (maj a10R a9R a8R - maj a10L a9L a8L))
  - (a11R - a11L)

/-- **Theorem 2a (Cyberaxe's Exact `D11 = dA7 + dW15` Step-11..15 Cancellation Identity):**
    For ALL states satisfying FIPS-180-4 compression updates at Steps 11 and 15 on both L and R,
    `E11` cancels identically and `D11_expr = (a7R - a7L) + (w15R - w15L)`. -/
theorem cyberaxe_d11_exact_identity
    (a15L a15R a14L a14R a13L a13R a12L a12R
     a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
     e15L e15R e14L e14R e13L e13R e12L e12R
     e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
     w11L w11R w15L w15R : BitVec 32)
    (h11L : Sha256Round a10L a9L a8L a7L e10L e9L e8L e7L K11 w11L a11L e11L)
    (h11R : Sha256Round a10R a9R a8R a7R e10R e9R e8R e7R K11 w11R a11R e11R)
    (h15L : Sha256Round a14L a13L a12L a11L e14L e13L e12L e11L K15 w15L a15L e15L)
    (h15R : Sha256Round a14R a13R a12R a11R e14R e13R e12R e11R K15 w15R a15R e15R) :
    D11_expr a15L a15R a14L a14R a13L a13R a12L a12R
      a11L a11R a10L a10R a9L a9R a8L a8R
      e14L e14R e13L e13R e12L e12R =
      (a7R - a7L) + (w15R - w15L) := by
  rcases h11L with ⟨ha11L, he11L⟩
  rcases h11R with ⟨ha11R, he11R⟩
  rcases h15L with ⟨ha15L, _⟩
  rcases h15R with ⟨ha15R, _⟩
  unfold D11_expr
  have h15_t1 : (a15R - a15L) - (S0 a14R - S0 a14L) - (maj a14R a13R a12R - maj a14L a13L a12L) =
      ((e11R - e11L) + (w15R - w15L)) +
        ((S1 e14R - S1 e14L) + (ch e14R e13R e12R - ch e14L e13L e12L)) := by
    rw [ha15R, ha15L, bv_add_sub_add,
        bv_add_sub_add (S0 a14R) (maj a14R a13R a12R) (S0 a14L) (maj a14L a13L a12L),
        bv_sub_sub, bv_add_sub_cancel]
    rw [bv_add_sub_add, bv_add_sub_add_right, bv_add_sub_add, bv_add_sub_add]
    rw [BitVec.add_assoc (e11R - e11L) (S1 e14R - S1 e14L) (ch e14R e13R e12R - ch e14L e13L e12L)]
    rw [BitVec.add_assoc (e11R - e11L),
        BitVec.add_comm ((S1 e14R - S1 e14L) + (ch e14R e13R e12R - ch e14L e13L e12L)) (w15R - w15L),
        ← BitVec.add_assoc]
  rw [h15_t1, bv_add_sub_cancel]
  have h11_cancel : (e11R - e11L) +
      ((S0 a10R - S0 a10L) + (maj a10R a9R a8R - maj a10L a9L a8L)) - (a11R - a11L) =
      a7R - a7L := by
    rw [he11R, he11L, ha11R, ha11L,
        bv_add_sub_add a7R _ a7L _,
        bv_add_sub_add _ (S0 a10R + maj a10R a9R a8R) _ (S0 a10L + maj a10L a9L a8L),
        bv_add_sub_add (S0 a10R) (maj a10R a9R a8R) (S0 a10L) (maj a10L a9L a8L)]
    rw [BitVec.add_assoc (a7R - a7L), bv_add_sub_cancel]
  rw [BitVec.add_comm (e11R - e11L) (w15R - w15L), BitVec.add_assoc (w15R - w15L),
      bv_sub_sub_add_right, h11_cancel, BitVec.add_comm]

/-- **Theorem 2b (Cyberaxe's `D11 == 0 ↔ dA7 == 0` Zero-`dW15` Equivalence):**
    Whenever `w15R = w15L` (`dW15 = 0`, as in all standard `b = 31` 39-round trails),
    `D11 = 0 ↔ a7R - a7L = 0 ↔ a7R = a7L`. -/
theorem cyberaxe_d11_zero_iff_dA7_zero
    (a15L a15R a14L a14R a13L a13R a12L a12R
     a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
     e15L e15R e14L e14R e13L e13R e12L e12R
     e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
     w11L w11R w15 : BitVec 32)
    (h11L : Sha256Round a10L a9L a8L a7L e10L e9L e8L e7L K11 w11L a11L e11L)
    (h11R : Sha256Round a10R a9R a8R a7R e10R e9R e8R e7R K11 w11R a11R e11R)
    (h15L : Sha256Round a14L a13L a12L a11L e14L e13L e12L e11L K15 w15 a15L e15L)
    (h15R : Sha256Round a14R a13R a12R a11R e14R e13R e12R e11R K15 w15 a15R e15R) :
    D11_expr a15L a15R a14L a14R a13L a13R a12L a12R
      a11L a11R a10L a10R a9L a9R a8L a8R
      e14L e14R e13L e13R e12L e12R = 0#32 ↔ a7R = a7L := by
  have hid := cyberaxe_d11_exact_identity
    a15L a15R a14L a14R a13L a13R a12L a12R
    a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
    e15L e15R e14L e14R e13L e13R e12L e12R
    e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
    w11L w11R w15 w15 h11L h11R h15L h15R
  rw [hid, BitVec.sub_self, BitVec.add_zero]
  exact bv_sub_eq_zero_iff a7R a7L

/-- **Theorem 2c (Step-15 `dE15` Link Equivalence):**
    The Step-15 update `E15 = A11 + T1_15` yields `(e15R - e15L) - (a11R - a11L) = dA15 - dT2_15`,
    giving the equivalent `dE15` cancellation law. -/
theorem cyberaxe_d11_e15_link_identity
    (a15L a15R a14L a14R a13L a13R a12L a12R
     a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
     e15L e15R e14L e14R e13L e13R e12L e12R
     e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
     w11L w11R w15L w15R : BitVec 32)
    (h11L : Sha256Round a10L a9L a8L a7L e10L e9L e8L e7L K11 w11L a11L e11L)
    (h11R : Sha256Round a10R a9R a8R a7R e10R e9R e8R e7R K11 w11R a11R e11R)
    (h15L : Sha256Round a14L a13L a12L a11L e14L e13L e12L e11L K15 w15L a15L e15L)
    (h15R : Sha256Round a14R a13R a12R a11R e14R e13R e12R e11R K15 w15R a15R e15R) :
    ((e15R - e15L) - (a11R - a11L) =
      (a15R - a15L) - (S0 a14R - S0 a14L) - (maj a14R a13R a12R - maj a14L a13L a12L)) ∧
    ((e15R - e15L) - ((S1 e14R - S1 e14L) + (ch e14R e13R e12R - ch e14L e13L e12L))
      + ((S0 a10R - S0 a10L) + (maj a10R a9R a8R - maj a10L a9L a8L))
      - (a11R - a11L) - (a11R - a11L) = (a7R - a7L) + (w15R - w15L)) := by
  have hid := cyberaxe_d11_exact_identity
    a15L a15R a14L a14R a13L a13R a12L a12R
    a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
    e15L e15R e14L e14R e13L e13R e12L e12R
    e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
    w11L w11R w15L w15R h11L h11R h15L h15R
  rcases h15L with ⟨ha15L, he15L⟩
  rcases h15R with ⟨ha15R, he15R⟩
  have hlink : (e15R - e15L) - (a11R - a11L) =
      (a15R - a15L) - (S0 a14R - S0 a14L) - (maj a14R a13R a12R - maj a14L a13L a12L) := by
    rw [he15R, he15L, ha15R, ha15L]
    rw [bv_add_sub_add a11R _ a11L _, bv_add_sub_cancel_left]
    rw [bv_add_sub_add _ (S0 a14R + maj a14R a13R a12R) _ (S0 a14L + maj a14L a13L a12L),
        bv_add_sub_add (S0 a14R) (maj a14R a13R a12R) (S0 a14L) (maj a14L a13L a12L),
        bv_sub_sub, bv_add_sub_cancel]
  refine ⟨hlink, ?_⟩
  unfold D11_expr at hid
  rw [← hlink] at hid
  rw [← hid]
  have hmove : ∀ u v w : BitVec 32, (u - v) + w = (u + w) - v := by
    intro u v w
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-v) w,
        ← BitVec.add_assoc]
  have hsub2 : ∀ u v w : BitVec 32, (u - v) - w = (u - w) - v := by
    intro u v w
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.add_comm (-v) (-w), ← BitVec.add_assoc]
  rw [hsub2 (e15R - e15L) (a11R - a11L), hmove _ (a11R - a11L)]

/-- **Theorem 2d (Concrete `190324` (`E8-SUPER #2`) & `86c0f3e0` (`E8-HYPER`) Witness Verification):**
    Verifies both FIPS-180-4 Step 11 & Step 15 rounds, `D11 = 0`, `dA7 = 0`, and `|S12| = 23 ≥ 16 = |dCh_12|`
    on the concrete `190324` (`E8-SUPER #2`) and `86c0f3e0` (`E8-HYPER`) verified cores. -/
theorem cyberaxe_d11_190324_concrete_witness :
    -- Canonical 190324 (E8-SUPER #2) Step 11 & Step 15 + D11 = 0
    (Sha256Round 0x6158f41e#32 0x73c8d62f#32 0x44f877b9#32 0xf0b4f3e8#32
      0x78c59f89#32 0xb2d3f140#32 0x93b081f8#32 0xcd3ac9d8#32
      K11 0x54cc4406#32 0x9e572c06#32 0xd1bddb6a#32 ∧
     Sha256Round 0x6158f41f#32 0x84bcf3ef#32 0xc4f877b9#32 0xf0b4f3e8#32
      0xe636123e#32 0xa3c41100#32 0x13b081f8#32 0xcd3ac9d8#32
      K11 0x40c80eae#32 0x9e572c06#32 0xae95ddea#32 ∧
     Sha256Round 0x305a4209#32 0x56d038ae#32 0xd2390199#32 0x9e572c06#32
      0xab3e0ba8#32 0x5bf933d9#32 0x08c72183#32 0xd1bddb6a#32
      K15 0xa720efdc#32 0x16df6319#32 0x2d875805#32 ∧
     Sha256Round 0xb0524249#32 0x044330b9#32 0xdbb90199#32 0x9e572c06#32
      0xab3e0ba9#32 0x0f8005c9#32 0x81432182#32 0xae95ddea#32
      K15 0xa720efdc#32 0x36d36159#32 0x0d875805#32 ∧
     D11_expr 0x16df6319#32 0x36d36159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f877b9#32 0xc4f877b9#32
      0xab3e0ba8#32 0xab3e0ba9#32 0x5bf933d9#32 0x0f8005c9#32
      0x08c72183#32 0x81432182#32 = 0#32) ∧
    -- E8-HYPER (86c0f3e0) Step 11 & Step 15 + D11 = 0 + S12 = 23 >= 16 = |dCh12|
    (Sha256Round 0x6158f41e#32 0x73c8d62f#32 0x44f837b9#32 0xf0b4f3e8#32
      0x78c59f89#32 0xb2d3f140#32 0xd2b083b0#32 0x84f2cd17#32
      K11 0x9e144107#32 0x9e572c06#32 0xd1bddb6a#32 ∧
     Sha256Round 0x6158f41f#32 0x84bcf3ef#32 0xc4f837b9#32 0xf0b4f3e8#32
      0xe636123e#32 0xa3c41100#32 0x52b083b0#32 0x84f2cd17#32
      K11 0x8a100baf#32 0x9e572c06#32 0xae95ddea#32 ∧
     Sha256Round 0x305a4209#32 0x56d038ae#32 0xd2390199#32 0x9e572c06#32
      0xab3e0ba8#32 0x5bf933d9#32 0x08c72183#32 0xd1bddb6a#32
      K15 0xa7212fdc#32 0x16dfa319#32 0x2d879805#32 ∧
     Sha256Round 0xb0524249#32 0x044330b9#32 0xdbb90199#32 0x9e572c06#32
      0xab3e0ba9#32 0x0f8005c9#32 0x81432182#32 0xae95ddea#32
      K15 0xa7212fdc#32 0x36d3a159#32 0x0d879805#32 ∧
     D11_expr 0x16dfa319#32 0x36d3a159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f837b9#32 0xc4f837b9#32
      0xab3e0ba8#32 0xab3e0ba9#32 0x5bf933d9#32 0x0f8005c9#32
      0x08c72183#32 0x81432182#32 = 0#32 ∧
     popcount32 (ch 0xae95ddea#32 0xe636123e#32 0xa3c41100#32 ^^^
       ch 0xd1bddb6a#32 0x78c59f89#32 0xb2d3f140#32) = 16 ∧
     popcount32 (S12 0xd1bddb6a#32 (0xd1bddb6a#32 ^^^ 0xae95ddea#32)
       (0x78c59f89#32 ^^^ 0xe636123e#32) (0xb2d3f140#32 ^^^ 0xa3c41100#32)) = 23) := by
  have ha11L : Sha256Round 0x6158f41e#32 0x73c8d62f#32 0x44f877b9#32 0xf0b4f3e8#32
      0x78c59f89#32 0xb2d3f140#32 0x93b081f8#32 0xcd3ac9d8#32
      K11 0x54cc4406#32 0x9e572c06#32 0xd1bddb6a#32 := ⟨by decide +kernel, by decide +kernel⟩
  have ha11R : Sha256Round 0x6158f41f#32 0x84bcf3ef#32 0xc4f877b9#32 0xf0b4f3e8#32
      0xe636123e#32 0xa3c41100#32 0x13b081f8#32 0xcd3ac9d8#32
      K11 0x40c80eae#32 0x9e572c06#32 0xae95ddea#32 := ⟨by decide +kernel, by decide +kernel⟩
  have ha15L : Sha256Round 0x305a4209#32 0x56d038ae#32 0xd2390199#32 0x9e572c06#32
      0xab3e0ba8#32 0x5bf933d9#32 0x08c72183#32 0xd1bddb6a#32
      K15 0xa720efdc#32 0x16df6319#32 0x2d875805#32 := ⟨by decide +kernel, by decide +kernel⟩
  have ha15R : Sha256Round 0xb0524249#32 0x044330b9#32 0xdbb90199#32 0x9e572c06#32
      0xab3e0ba9#32 0x0f8005c9#32 0x81432182#32 0xae95ddea#32
      K15 0xa720efdc#32 0x36d36159#32 0x0d875805#32 := ⟨by decide +kernel, by decide +kernel⟩
  have haD11 : D11_expr 0x16df6319#32 0x36d36159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f877b9#32 0xc4f877b9#32
      0xab3e0ba8#32 0xab3e0ba9#32 0x5bf933d9#32 0x0f8005c9#32
      0x08c72183#32 0x81432182#32 = 0#32 :=
    (cyberaxe_d11_zero_iff_dA7_zero
      0x16df6319#32 0x36d36159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f877b9#32 0xc4f877b9#32
      0xf0b4f3e8#32 0xf0b4f3e8#32
      0x2d875805#32 0x0d875805#32 0xab3e0ba8#32 0xab3e0ba9#32
      0x5bf933d9#32 0x0f8005c9#32 0x08c72183#32 0x81432182#32
      0xd1bddb6a#32 0xae95ddea#32 0x78c59f89#32 0xe636123e#32
      0xb2d3f140#32 0xa3c41100#32 0x93b081f8#32 0x13b081f8#32
      0xcd3ac9d8#32 0xcd3ac9d8#32
      0x54cc4406#32 0x40c80eae#32 0xa720efdc#32 ha11L ha11R ha15L ha15R).2 rfl
  have hb11L : Sha256Round 0x6158f41e#32 0x73c8d62f#32 0x44f837b9#32 0xf0b4f3e8#32
      0x78c59f89#32 0xb2d3f140#32 0xd2b083b0#32 0x84f2cd17#32
      K11 0x9e144107#32 0x9e572c06#32 0xd1bddb6a#32 := ⟨by decide +kernel, by decide +kernel⟩
  have hb11R : Sha256Round 0x6158f41f#32 0x84bcf3ef#32 0xc4f837b9#32 0xf0b4f3e8#32
      0xe636123e#32 0xa3c41100#32 0x52b083b0#32 0x84f2cd17#32
      K11 0x8a100baf#32 0x9e572c06#32 0xae95ddea#32 := ⟨by decide +kernel, by decide +kernel⟩
  have hb15L : Sha256Round 0x305a4209#32 0x56d038ae#32 0xd2390199#32 0x9e572c06#32
      0xab3e0ba8#32 0x5bf933d9#32 0x08c72183#32 0xd1bddb6a#32
      K15 0xa7212fdc#32 0x16dfa319#32 0x2d879805#32 := ⟨by decide +kernel, by decide +kernel⟩
  have hb15R : Sha256Round 0xb0524249#32 0x044330b9#32 0xdbb90199#32 0x9e572c06#32
      0xab3e0ba9#32 0x0f8005c9#32 0x81432182#32 0xae95ddea#32
      K15 0xa7212fdc#32 0x36d3a159#32 0x0d879805#32 := ⟨by decide +kernel, by decide +kernel⟩
  have hbD11 : D11_expr 0x16dfa319#32 0x36d3a159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f837b9#32 0xc4f837b9#32
      0xab3e0ba8#32 0xab3e0ba9#32 0x5bf933d9#32 0x0f8005c9#32
      0x08c72183#32 0x81432182#32 = 0#32 :=
    (cyberaxe_d11_zero_iff_dA7_zero
      0x16dfa319#32 0x36d3a159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f837b9#32 0xc4f837b9#32
      0xf0b4f3e8#32 0xf0b4f3e8#32
      0x2d879805#32 0x0d879805#32 0xab3e0ba8#32 0xab3e0ba9#32
      0x5bf933d9#32 0x0f8005c9#32 0x08c72183#32 0x81432182#32
      0xd1bddb6a#32 0xae95ddea#32 0x78c59f89#32 0xe636123e#32
      0xb2d3f140#32 0xa3c41100#32 0xd2b083b0#32 0x52b083b0#32
      0x84f2cd17#32 0x84f2cd17#32
      0x9e144107#32 0x8a100baf#32 0xa7212fdc#32 hb11L hb11R hb15L hb15R).2 rfl
  have hch : ch 0xae95ddea#32 0xe636123e#32 0xa3c41100#32 ^^^
      ch 0xd1bddb6a#32 0x78c59f89#32 0xb2d3f140#32 = 0xd593ab22#32 := by decide +kernel
  have hs12 : S12 0xd1bddb6a#32 (0xd1bddb6a#32 ^^^ 0xae95ddea#32)
      (0x78c59f89#32 ^^^ 0xe636123e#32) (0xb2d3f140#32 ^^^ 0xa3c41100#32) = 0xffbbafa2#32 := by decide +kernel
  refine ⟨⟨ha11L, ha11R, ha15L, ha15R, haD11⟩,
    ⟨hb11L, hb11R, hb15L, hb15R, hbD11, ?_, ?_⟩⟩
  · rw [hch]; decide +kernel
  · rw [hs12]; decide +kernel

/-! ## Part 3: `lift_dc_pruned` Exact `b = 31` Algebraic `c31` Recovery Theorem -/

/-- **Theorem 3a (Exact MSB `Ch` Differential Identity for `b = 31`):**
    Flipping bit 31 of `e8L` changes `ch e8L e7 e6` modulo `2^32` by exactly `(e7 ^^^ e6) &&& 2^31`. -/
theorem b31_ch_msb_flip_diff (e8L e7 e6 : BitVec 32) :
    ch (e8L ^^^ 0x80000000#32) e7 e6 - ch e8L e7 e6 = (e7 ^^^ e6) &&& 0x80000000#32 := by
  rw [show (0x80000000#32 : BitVec 32) = H31 from rfl, b31_ch_flip_eq, flip_H31_sub_eq]

/-- **Theorem 3b (`lift_dc_pruned` `derive_b31_c31_bit` Exact Universal Soundness):**
    For ALL `2^224` inputs `(a5, e5, e6, e7, e8L, w9L, dw9) : (BitVec 32)^7` with
    `e8R = e8L ^^^ 0x80000000#32`, `w9R = w9L + dw9`, and FIPS-180-4 Step-9 `e9L, e9R`:
    `((e9R - e9L - (S1 e8R - S1 e8L) - dw9) >>> 31) = ((e7 ^^^ e6) >>> 31)`. -/
theorem lift_dc_pruned_b31_c31_recovery
    (a5 e5 e6 e7 e8L w9L dw9 : BitVec 32) :
    let e8R := e8L ^^^ 0x80000000#32
    let w9R := w9L + dw9
    let e9L := a5 + e5 + S1 e8L + ch e8L e7 e6 + K9 + w9L
    let e9R := a5 + e5 + S1 e8R + ch e8R e7 e6 + K9 + w9R
    ((e9R - e9L - (S1 e8R - S1 e8L) - dw9) >>> 31) = ((e7 ^^^ e6) >>> 31) := by
  intro e8R w9R e9L e9R
  have hcancel : e9R - e9L - (S1 e8R - S1 e8L) - dw9 = ch e8R e7 e6 - ch e8L e7 e6 := by
    simp only [e9R, e9L, w9R]
    rw [bv_add_sub_add, bv_add_sub_cancel_left, bv_add_sub_add_right,
        bv_add_sub_add, bv_add_sub_add_left]
    rw [bv_sub_sub, BitVec.add_comm (S1 e8R - S1 e8L) (ch e8R e7 e6 - ch e8L e7 e6),
        BitVec.add_assoc (ch e8R e7 e6 - ch e8L e7 e6), bv_add_sub_cancel]
  rw [hcancel, show e8R = e8L ^^^ 0x80000000#32 from rfl, b31_ch_msb_flip_diff]
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  by_cases hi0 : i = 0
  · subst hi0
    simp
  · have hge : 32 ≤ 31 + i := by omega
    simp [bv_getLsbD_of_ge _ hge]

/-! ## Part 4: Safe 4-Bitplane `sign_only` Soundness Theorem -/

/-- Semantics of a 4-bitplane mask `m : BitVec 4`: bit `(lb + 2*rb)` allows `(L, R) = (lb, rb)`. -/
def allows4bp (m : BitVec 4) (lb rb : Bool) : Bool :=
  m.getLsbD (lb.toNat + 2 * rb.toNat)

/-- Safe `sign_only` widening: widens concrete equal-bit masks `{0 (1), 1 (8), - (9)} -> '-' (9)`
    while preserving `'?'` (`0xF`) and all partial / active masks. -/
def safe_sign_only (m : BitVec 4) : BitVec 4 :=
  if m == 1#4 || m == 8#4 || m == 9#4 then 9#4 else m

/-- Buggy `sign_only` that collapses any mask intersecting `0x9` down to `0x9`, dropping active pairs. -/
def buggy_sign_only (m : BitVec 4) : BitVec 4 :=
  if (m &&& 9#4) != 0#4 then 9#4 else m

/-- **Theorem 4a (Monotone Over-Approximation of `safe_sign_only`):**
    For all `m : BitVec 4`, `m ⊆ safe_sign_only m` (`(m &&& safe_sign_only m) = m`),
    so `safe_sign_only` NEVER drops any satisfying bit-pair and NEVER introduces false UNSAT. -/
theorem safe_sign_only_monotone (m : BitVec 4) :
    (m &&& safe_sign_only m) = m := by
  revert m; decide +kernel

/-- **Theorem 4b (Semantic Soundness of `safe_sign_only` on `(L, R)` Pairs):** -/
theorem safe_sign_only_sound_semantics (m : BitVec 4) (lb rb : Bool) :
    allows4bp m lb rb = true → allows4bp (safe_sign_only m) lb rb = true := by
  revert m lb rb; decide +kernel

/-- **Theorem 4c (Strict Preservation of `'?'` (`0xF`), Partial Masks, and Idempotence):** -/
theorem safe_sign_only_preserves_open_partial_and_idempotent :
    safe_sign_only 0xF#4 = 0xF#4 ∧
    safe_sign_only 0#4 = 0#4 ∧
    (∀ m : BitVec 4, (m &&& 6#4) ≠ 0#4 → safe_sign_only m = m) ∧
    (∀ m : BitVec 4, safe_sign_only (safe_sign_only m) = safe_sign_only m) := by
  decide +kernel

/-- **Theorem 4d (Counterexample & Exact Violation Characterization of `buggy_sign_only`):**
    `buggy_sign_only` violates monotonicity on `'?'` (`0xF#4`, dropping `(true, false)` and `(false, true)`),
    and fails on EXACTLY the 9 masks with `(m &&& 9#4) ≠ 0#4 ∧ (m &&& 6#4) ≠ 0#4` —
    namely `0xF#4` (`'?'`) together with all 8 strict partial masks `{3, 5, 7, 10, 11, 12, 13, 14}`. -/
theorem buggy_sign_only_counterexample_and_exact_violations :
    ((0xF#4 &&& buggy_sign_only 0xF#4) ≠ 0xF#4 ∧
     allows4bp 0xF#4 true false = true ∧
     allows4bp (buggy_sign_only 0xF#4) true false = false) ∧
    (∀ m : BitVec 4,
      (m &&& buggy_sign_only m) ≠ m ↔ ((m &&& 9#4) ≠ 0#4 ∧ (m &&& 6#4) ≠ 0#4)) ∧
    ((List.finRange 16).filter (fun i =>
      let m := BitVec.ofNat 4 i.val; (m &&& buggy_sign_only m) != m)).length = 9 ∧
    ((List.finRange 16).filter (fun i =>
      let m := BitVec.ofNat 4 i.val; m != 0xF#4 && (m &&& buggy_sign_only m) != m)).length = 8 := by
  decide +kernel

/-! ## Axiom Verification (Strict `verify_lean.py` Inventory Match) -/

#print axioms lamb_s12_ch_support_mask_containment
#print axioms lamb_s12_ch_bit_characterization
#print axioms lamb_s12_ch_popcount_le
#print axioms lamb_b31_step9_exact_ctz6
#print axioms lamb_b31_xA10_zero_dE11_ctz_ge_6
#print axioms lamb_b31_ctz6_sharpness_witnesses
#print axioms cyberaxe_d11_exact_identity
#print axioms cyberaxe_d11_zero_iff_dA7_zero
#print axioms cyberaxe_d11_e15_link_identity
#print axioms cyberaxe_d11_190324_concrete_witness
#print axioms b31_ch_msb_flip_diff
#print axioms lift_dc_pruned_b31_c31_recovery
#print axioms safe_sign_only_monotone
#print axioms safe_sign_only_sound_semantics
#print axioms safe_sign_only_preserves_open_partial_and_idempotent
#print axioms buggy_sign_only_counterexample_and_exact_violations

end Sha256SuperconductorAndD11Proofs
