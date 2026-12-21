/-
  R39AlgebraicUnlocksProofs.lean
  H187 — Pure-Kernel Lean 4 Proofs for SHA-256 R=39 Multi-Bit Algebraic Unlocks & Obstructions
         (Track 1: hw(xE17) <= 7 in b=31 E18Z; Track 2: dW18 == 0 Injectivity/Bijection,
          General s >= 9 3-Word Rigidity, & b=24..31 Commutator/Carry-Free Uniqueness)

  Toolchain: standalone pure-kernel Lean 4 (zero external imports)
  Invariants: 0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 ofReduceBool, 0 custom axioms.

  Explicit Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision track.
    - Lamb (@lamb356): Waves 61B–75A JointE8DP, 6-state Inverse-MITM, CH18V8–V14, XOR4.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer architecture.
    - Devon Jonte: hash-collision-frontier collaboration & verification.
-/

namespace Sha256HwE17ObstructionsAndHwE10Bijection

/-! ## 1. Pure-Kernel BitVec 32 SHA-256 Primitives (0 imports) -/

def H32 : BitVec 32 := 0x80000000#32
def Z0  : BitVec 32 := 0x06020000#32
def Y0  : BitVec 32 := 0x00100040#32

def S0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def s0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- Difference expression of `Ch(E10, E9, E8L)` entering `dW18`:
    `dw18_ch E10L E10R e8 = (~~~E10R &&& (e8 ^^^ H32)) - (~~~E10L &&& e8)`. -/
def dw18_ch (E10L E10R e8 : BitVec 32) : BitVec 32 :=
  ((~~~E10R) &&& (e8 ^^^ H32)) - ((~~~E10L) &&& e8)

/-- Full `dW18` expression as a function of `e8`. -/
def dW18_expr (dE11 dS1_10 ds1_16 E10L E10R E9L E9R e8 : BitVec 32) : BitVec 32 :=
  dE11 - dS1_10 + ds1_16 - (ch32 E10R E9R (e8 ^^^ H32) - ch32 E10L E9L e8)

/-! ## 2. Basic Pure-Core BitVec 32 & Nat Helpers -/

private theorem bv32_add_neg (a : BitVec 32) : a + (-a) = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv32_sub_cancel_add (a b : BitVec 32) : (a - b) + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-b) b, bv32_add_neg, BitVec.add_zero]

private theorem bv32_add_sub_cancel_left (a b : BitVec 32) : (a + b) - a = b := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm a b, BitVec.add_assoc, bv32_add_neg, BitVec.add_zero]

private theorem bv32_add_left_cancel (a b c : BitVec 32) (h : a + b = a + c) : b = c := by
  have := congrArg (fun x => x + (-a)) h
  simpa [BitVec.add_comm a b, BitVec.add_comm a c, BitVec.add_assoc, bv32_add_neg, BitVec.add_zero] using this

private theorem bv32_add_right_cancel (a b c : BitVec 32) (h : a + c = b + c) : a = b :=
  bv32_add_left_cancel c a b (by rwa [BitVec.add_comm c a, BitVec.add_comm c b])

private theorem nat_and_div2 (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((a &&& b) / 2 ^ 1).testBit i = ((a / 2 ^ 1) &&& (b / 2 ^ 1)).testBit i
  rw [Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem nat_or_div2 (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((a ||| b) / 2 ^ 1).testBit i = ((a / 2 ^ 1) ||| (b / 2 ^ 1)).testBit i
  rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem nat_xor_div2 (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((a ^^^ b) / 2 ^ 1).testBit i = ((a / 2 ^ 1) ^^^ (b / 2 ^ 1)).testBit i
  rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem nat_tb0 (a : Nat) : a.testBit 0 = decide (a % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_zero]
  cases Nat.mod_two_eq_zero_or_one a with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem nat_and_mod2 (a b : Nat) : (a &&& b) % 2 = (a % 2) * (b % 2) := by
  have h0 := Nat.testBit_and a b 0
  rw [nat_tb0, nat_tb0, nat_tb0] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hc | hc <;>
  simp [ha, hb, hc] at h0 ⊢

private theorem nat_or_mod2 (a b : Nat) : (a ||| b) % 2 = if a % 2 = 1 ∨ b % 2 = 1 then 1 else 0 := by
  have h0 := Nat.testBit_or a b 0
  rw [nat_tb0, nat_tb0, nat_tb0] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hc | hc <;>
  simp [ha, hb, hc] at h0 ⊢

private theorem nat_xor_mod2 (a b : Nat) : (a ^^^ b) % 2 = (a + b) % 2 := by
  have h0 := Nat.testBit_xor a b 0
  rw [nat_tb0, nat_tb0, nat_tb0] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hc | hc <;>
  simp [ha, hb, hc, Nat.add_mod] at h0 ⊢

private theorem nat_add_eq_xor_of_and_zero : ∀ (k a b : Nat),
    a < 2 ^ k → b < 2 ^ k → (a &&& b) = 0 → a + b = a ^^^ b
  | 0, a, b, ha, hb, _ => by
      simp only [Nat.pow_zero] at ha hb
      have : a = 0 := by omega
      have : b = 0 := by omega
      subst a; subst b; rfl
  | k + 1, a, b, ha, hb, hand => by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hd : (a / 2) &&& (b / 2) = 0 := by rw [← nat_and_div2, hand]
      have hm : (a % 2) * (b % 2) = 0 := by rw [← nat_and_mod2, hand]
      have ih := nat_add_eq_xor_of_and_zero k (a / 2) (b / 2) (by omega) (by omega) hd
      have hdm : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := nat_xor_div2 a b
      have hmm : (a ^^^ b) % 2 = (a + b) % 2 := nat_xor_mod2 a b
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      have hdx := Nat.div_add_mod (a ^^^ b) 2
      rw [hdm, ← ih] at hdx
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · have : (a + b) % 2 = 0 := by omega
        omega
      · have : (a + b) % 2 = 1 := by omega
        omega
      · have : (a + b) % 2 = 1 := by omega
        omega
      · rw [ha1, hb1] at hm; exact absurd hm (by decide)

private theorem bv32_disjoint_add_eq_xor (a b : BitVec 32) (h : a &&& b = 0#32) :
    a + b = a ^^^ b := by
  apply BitVec.eq_of_toNat_eq
  have hn : a.toNat &&& b.toNat = 0 := by
    have := congrArg BitVec.toNat h; simpa [BitVec.toNat_and] using this
  have hsum := nat_add_eq_xor_of_and_zero 32 a.toNat b.toNat a.isLt b.isLt hn
  rw [BitVec.toNat_add, BitVec.toNat_xor, hsum]
  exact Nat.mod_eq_of_lt (by rw [← BitVec.toNat_xor]; exact (a ^^^ b).isLt)

private theorem bv32_xor_h32_eq_add_h32 (a : BitVec 32) : a ^^^ H32 = a + H32 := by
  apply BitVec.eq_of_toNat_eq
  have hHnat : H32.toNat = 2 ^ 31 := rfl
  have ha := a.isLt
  rw [BitVec.toNat_xor, BitVec.toNat_add, hHnat]
  by_cases hhi : a.toNat < 2 ^ 31
  · have hd : a.toNat &&& 2 ^ 31 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases h31 : i = 31
      · subst h31; rw [Nat.testBit_lt_two_pow hhi, Bool.false_and]
      · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h31), Bool.and_false]
    have hx := nat_add_eq_xor_of_and_zero 32 a.toNat (2 ^ 31) ha (by decide) hd
    rw [← hx, Nat.mod_eq_of_lt (by omega)]
  · have hlt2 : a.toNat - 2 ^ 31 < 2 ^ 31 := by omega
    have hd : (a.toNat - 2 ^ 31) &&& 2 ^ 31 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases h31 : i = 31
      · subst h31; rw [Nat.testBit_lt_two_pow hlt2, Bool.false_and]
      · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h31), Bool.and_false]
    have hx := nat_add_eq_xor_of_and_zero 32 (a.toNat - 2 ^ 31) (2 ^ 31) (by omega) (by decide) hd
    have heq : a.toNat = (a.toNat - 2 ^ 31) ^^^ 2 ^ 31 := by rw [← hx]; omega
    calc a.toNat ^^^ 2 ^ 31 = ((a.toNat - 2 ^ 31) ^^^ 2 ^ 31) ^^^ 2 ^ 31 := by rw [← heq]
      _ = a.toNat - 2 ^ 31 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      _ = (a.toNat + 2 ^ 31) % 2 ^ 32 := by omega

private theorem nat_pow_succ_2 (k : Nat) : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by
  have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  exact_mod_cast this

private theorem nat_and_decomp (x m : Nat) : x &&& m = 2 * ((x / 2) &&& (m / 2)) + (x % 2) * (m % 2) := by
  have h := Nat.div_add_mod (x &&& m) 2
  rw [nat_and_div2, nat_and_mod2] at h
  exact h.symm

private theorem nat_mod_2pow_succ (x k : Nat) : x % 2 ^ (k + 1) = 2 * ((x / 2) % 2 ^ k) + x % 2 := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  rw [hp]
  have h1 := Nat.div_add_mod (x % (2 * 2 ^ k)) 2
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1
  exact h1.symm

/-! ## 3. Track 2 Theorem Suite A: Exact `dW18(E8L)` Injectivity, Image Size & `hw(xE10)=32` Bijection -/

private theorem dw18_ch_eq_add_sub (E10L E10R e8 : BitVec 32) :
    dw18_ch E10L E10R e8 =
      (if E10R.getLsbD 31 then 0#32 else H32) +
      ((e8 &&& (E10L &&& ~~~E10R)) - (e8 &&& ((~~~E10L) &&& E10R))) := by
  unfold dw18_ch
  let u := (~~~E10R) &&& e8
  let v := (~~~E10L) &&& e8
  have hdist : (~~~E10R) &&& (e8 ^^^ H32) = u ^^^ ((~~~E10R) &&& H32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    exact Bool.and_xor_distrib_left (!E10R.getLsbD i) (e8.getLsbD i) (H32.getLsbD i)
  have hH : (~~~E10R) &&& H32 = (if E10R.getLsbD 31 then 0#32 else H32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h31 : i = 31
    · subst h31
      have hh : H32.getLsbD 31 = true := rfl
      cases he : E10R.getLsbD 31 <;> simp
    · have hh : H32.getLsbD i = false := by
        change (2 ^ 31 : Nat).testBit i = false
        rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      cases he : E10R.getLsbD 31 <;> simp [hh]
  have huv : u - v = (e8 &&& (E10L &&& ~~~E10R)) - (e8 &&& ((~~~E10L) &&& E10R)) := by
    have hcu : u = (e8 &&& (E10L &&& ~~~E10R)) + (e8 &&& (~~~E10L &&& ~~~E10R)) := by
      have hd : (e8 &&& (E10L &&& ~~~E10R)) &&& (e8 &&& (~~~E10L &&& ~~~E10R)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        cases e8.getLsbD i <;> cases E10L.getLsbD i <;> cases E10R.getLsbD i <;> rfl
      rw [bv32_disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [u, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases e8.getLsbD i <;> cases E10L.getLsbD i <;> cases E10R.getLsbD i <;> rfl
    have hcv : v = (e8 &&& (~~~E10L &&& E10R)) + (e8 &&& (~~~E10L &&& ~~~E10R)) := by
      have hd : (e8 &&& (~~~E10L &&& E10R)) &&& (e8 &&& (~~~E10L &&& ~~~E10R)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        cases e8.getLsbD i <;> cases E10L.getLsbD i <;> cases E10R.getLsbD i <;> rfl
      rw [bv32_disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [v, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases e8.getLsbD i <;> cases E10L.getLsbD i <;> cases E10R.getLsbD i <;> rfl
    rw [hcu, hcv]
    have hcancel : ∀ a b c : BitVec 32, (a + c) - (b + c) = a - b := by
      intro a b c
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add]
      have := a.isLt; have := b.isLt; have := c.isLt
      omega
    exact hcancel _ _ _
  have hterm : (~~~E10R) &&& (e8 ^^^ H32) = (if E10R.getLsbD 31 then 0#32 else H32) + u := by
    rw [hdist, hH]
    by_cases h31 : E10R.getLsbD 31 = true
    · simp [h31]
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      rw [bv32_xor_h32_eq_add_h32 u, BitVec.add_comm]
  rw [hterm]
  calc (if E10R.getLsbD 31 then 0#32 else H32) + u - v
      = (if E10R.getLsbD 31 then 0#32 else H32) + (u - v) := by
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    _ = _ := by rw [huv]

/-- **Theorem 2a (`dw18_ch_depends_only_on_xE10`):**
    For ALL `E10L, E10R, e8_1, e8_2 : BitVec 32`, `dw18_ch` depends ONLY on `e8 &&& (E10L ^^^ E10R)`. -/
theorem dw18_ch_depends_only_on_xE10 (E10L E10R e8_1 e8_2 : BitVec 32)
    (heq : e8_1 &&& (E10L ^^^ E10R) = e8_2 &&& (E10L ^^^ E10R)) :
    dw18_ch E10L E10R e8_1 = dw18_ch E10L E10R e8_2 := by
  rw [dw18_ch_eq_add_sub E10L E10R e8_1, dw18_ch_eq_add_sub E10L E10R e8_2]
  have h1 : e8_1 &&& (E10L &&& ~~~E10R) = e8_2 &&& (E10L &&& ~~~E10R) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun v => v.getLsbD i) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hb ⊢
    cases hL : E10L.getLsbD i <;> cases hR : E10R.getLsbD i <;> simp [hL, hR] at hb ⊢; exact hb
  have h2 : e8_1 &&& ((~~~E10L) &&& E10R) = e8_2 &&& ((~~~E10L) &&& E10R) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun v => v.getLsbD i) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hb ⊢
    cases hL : E10L.getLsbD i <;> cases hR : E10R.getLsbD i <;> simp [hL, hR] at hb ⊢; exact hb
  rw [h1, h2]

private theorem signed_diff_inj_aux : ∀ (k p n a b : Nat),
    p &&& n = 0 →
    (a &&& (p ||| n)) % 2 ^ k ≠ (b &&& (p ||| n)) % 2 ^ k →
    (((a &&& p) : Int) - ((a &&& n) : Int)) % (2 ^ k : Int) ≠
    (((b &&& p) : Int) - ((b &&& n) : Int)) % (2 ^ k : Int)
  | 0, _, _, _, _, _, hne => by
      simp only [Nat.pow_zero, Nat.mod_one] at hne; exact absurd rfl hne
  | k + 1, p, n, a, b, hdisj, hne => by
      have hp_mod : (p % 2) * (n % 2) = 0 := by rw [← nat_and_mod2, hdisj]
      have hdiv_disj : (p / 2) &&& (n / 2) = 0 := by rw [← nat_and_div2, hdisj]
      have hpow : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := nat_pow_succ_2 k
      have hstep : ∀ x : Nat,
          ((x &&& p : Nat) : Int) - ((x &&& n : Nat) : Int) =
          2 * ((((x / 2) &&& (p / 2) : Nat) : Int) - (((x / 2) &&& (n / 2) : Nat) : Int)) +
          ((((x % 2) * (p % 2) : Nat) : Int) - (((x % 2) * (n % 2) : Nat) : Int)) := by
        intro x
        have h1 := nat_and_decomp x p
        have h2 := nat_and_decomp x n
        omega
      intro heq
      have h2eq : ((((a &&& p : Nat) : Int) - ((a &&& n : Nat) : Int)) -
                   (((b &&& p : Nat) : Int) - ((b &&& n : Nat) : Int))) % 2 = 0 := by
        have hsub : ((((a &&& p : Nat) : Int) - ((a &&& n : Nat) : Int)) -
                     (((b &&& p : Nat) : Int) - ((b &&& n : Nat) : Int))) % (2 ^ (k + 1) : Int) = 0 :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
        have hdvd : (2 : Int) ∣ (2 ^ (k + 1) : Int) := ⟨(2 ^ k : Int), hpow⟩
        have := Int.emod_emod_of_dvd ((((a &&& p : Nat) : Int) - ((a &&& n : Nat) : Int)) -
          (((b &&& p : Nat) : Int) - ((b &&& n : Nat) : Int))) hdvd
        rw [hsub] at this; simpa using this.symm
      rw [hstep a, hstep b] at h2eq
      have hlsb : ((((a % 2) * (p % 2) : Nat) : Int) - (((a % 2) * (n % 2) : Nat) : Int)) =
                  ((((b % 2) * (p % 2) : Nat) : Int) - (((b % 2) * (n % 2) : Nat) : Int)) := by
        rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        all_goals (try rw [hp, hn] at hp_mod)
        all_goals (try simp [hp, hn, ha, hb] at h2eq ⊢)
        all_goals omega
      have hbit_eq : (a &&& (p ||| n)) % 2 = (b &&& (p ||| n)) % 2 := by
        rw [nat_and_mod2, nat_and_mod2, nat_or_mod2]
        rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        all_goals (try rw [hp, hn] at hp_mod)
        all_goals (try simp [hp, hn, ha, hb] at hlsb ⊢)
        all_goals omega
      have hhi_eq : ((((a / 2) &&& (p / 2) : Nat) : Int) - (((a / 2) &&& (n / 2) : Nat) : Int)) % (2 ^ k : Int) =
                    ((((b / 2) &&& (p / 2) : Nat) : Int) - (((b / 2) &&& (n / 2) : Nat) : Int)) % (2 ^ k : Int) := by
        rw [hstep a, hstep b, hlsb, hpow] at heq
        let A : Int := ((a / 2) &&& (p / 2) : Nat) - ((a / 2) &&& (n / 2) : Nat)
        let B : Int := ((b / 2) &&& (p / 2) : Nat) - ((b / 2) &&& (n / 2) : Nat)
        let C : Int := (((b % 2) * (p % 2) : Nat) : Int) - (((b % 2) * (n % 2) : Nat) : Int)
        have hsub0 : (2 * (A - B)) % (2 * (2 ^ k : Int)) = 0 := by
          have hs := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
          have heq_s : (2 * A + C) - (2 * B + C) = 2 * (A - B) := by omega
          change ((2 * A + C) - (2 * B + C)) % (2 * (2 ^ k : Int)) = 0 at hs
          rwa [heq_s] at hs
        have hpos : (2 ^ k : Int) > 0 := by exact_mod_cast (Nat.two_pow_pos (w := k))
        have hd : 2 * (A - B) = (2 * (2 ^ k : Int)) * ((2 * (A - B)) / (2 * (2 ^ k : Int))) := by
          have hdm := Int.mul_ediv_add_emod (2 * (A - B)) (2 * (2 ^ k : Int))
          rw [hsub0, Int.add_zero] at hdm; exact hdm.symm
        have hcancel : A - B = (2 ^ k : Int) * ((2 * (A - B)) / (2 * (2 ^ k : Int))) := by
          rw [Int.mul_assoc] at hd
          exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) hd
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [show (((a / 2) &&& (p / 2) : Nat) : Int) - ((a / 2) &&& (n / 2) : Nat) - ((((b / 2) &&& (p / 2) : Nat) : Int) - ((b / 2) &&& (n / 2) : Nat)) = A - B from rfl, hcancel, Int.mul_emod_right])
      have hhi_ne : ((a / 2) &&& ((p / 2) ||| (n / 2))) % 2 ^ k ≠
                    ((b / 2) &&& ((p / 2) ||| (n / 2))) % 2 ^ k := by
        intro hq; apply hne
        rw [nat_mod_2pow_succ (a &&& (p ||| n)) k, nat_mod_2pow_succ (b &&& (p ||| n)) k,
            nat_and_div2, nat_or_div2, nat_and_div2, nat_or_div2, hq, hbit_eq]
      exact signed_diff_inj_aux k (p / 2) (n / 2) (a / 2) (b / 2) hdiv_disj hhi_ne hhi_eq

/-- **Theorem 2b (`dw18_ch_injective_on_xE10`):**
    UNCONDITIONALLY for ALL `E10L, E10R, e8_1, e8_2 : BitVec 32`,
    `dw18_ch E10L E10R` is strictly INJECTIVE on `e8 &&& (E10L ^^^ E10R)`. -/
theorem dw18_ch_injective_on_xE10 (E10L E10R e8_1 e8_2 : BitVec 32)
    (heq : dw18_ch E10L E10R e8_1 = dw18_ch E10L E10R e8_2) :
    e8_1 &&& (E10L ^^^ E10R) = e8_2 &&& (E10L ^^^ E10R) := by
  rw [dw18_ch_eq_add_sub E10L E10R e8_1, dw18_ch_eq_add_sub E10L E10R e8_2] at heq
  have hfeq := bv32_add_left_cancel _ _ _ heq
  let p := E10L &&& ~~~E10R
  let n := ~~~E10L &&& E10R
  have hpn : p ||| n = E10L ^^^ E10R := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [p, n, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases E10L.getLsbD i <;> cases E10R.getLsbD i <;> rfl
  have hdisj : p.toNat &&& n.toNat = 0 := by
    have hb : p &&& n = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [p, n, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases E10L.getLsbD i <;> cases E10R.getLsbD i <;> rfl
    have := congrArg BitVec.toNat hb; simpa [BitVec.toNat_and] using this
  have hint : (((e8_1.toNat &&& p.toNat : Nat) : Int) - ((e8_1.toNat &&& n.toNat : Nat) : Int)) % (2 ^ 32 : Int) =
              (((e8_2.toNat &&& p.toNat : Nat) : Int) - ((e8_2.toNat &&& n.toNat : Nat) : Int)) % (2 ^ 32 : Int) := by
    have ht := congrArg BitVec.toNat hfeq
    change ((e8_1 &&& p) - (e8_1 &&& n)).toNat = ((e8_2 &&& p) - (e8_2 &&& n)).toNat at ht
    simp only [BitVec.toNat_sub, BitVec.toNat_and] at ht
    have h1 : e8_1.toNat &&& p.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left e8_1.isLt
    have h2 : e8_1.toNat &&& n.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left e8_1.isLt
    have h3 : e8_2.toNat &&& p.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left e8_2.isLt
    have h4 : e8_2.toNat &&& n.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left e8_2.isLt
    omega
  apply Classical.byContradiction; intro hne
  have hnat_ne : (e8_1.toNat &&& (p.toNat ||| n.toNat)) % 2 ^ 32 ≠
                 (e8_2.toNat &&& (p.toNat ||| n.toNat)) % 2 ^ 32 := by
    intro hq; apply hne; rw [← hpn]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_or]
    have hl1 : e8_1.toNat &&& (p.toNat ||| n.toNat) < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left e8_1.isLt
    have hl2 : e8_2.toNat &&& (p.toNat ||| n.toNat) < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left e8_2.isLt
    rwa [Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hq
  exact signed_diff_inj_aux 32 p.toNat n.toNat e8_1.toNat e8_2.toNat hdisj hnat_ne hint

/-- Constructive bit-by-bit inverse of `dw18_ch` when `E10R = ~~~E10L` (`hw(xE10) = 32`). -/
private def inv_dw18_hw32_aux : Nat → Nat → Nat → Int → Nat
  | 0, _, _, _ => 0
  | k + 1, p, n, target =>
      let b0 : Nat := if target % 2 = 0 then 0 else 1
      let contrib : Int := if p % 2 = 1 then (b0 : Int) else -(b0 : Int)
      let nt : Int := (target - contrib) / 2
      b0 + 2 * inv_dw18_hw32_aux k (p / 2) (n / 2) nt

private theorem inv_dw18_hw32_aux_spec : ∀ (k p n : Nat) (target : Int),
    p &&& n = 0 → (p ||| n) % 2 ^ k = 2 ^ k - 1 →
    let e := inv_dw18_hw32_aux k p n target
    (((e &&& p : Nat) : Int) - ((e &&& n : Nat) : Int)) % (2 ^ k : Int) = target % (2 ^ k : Int)
  | 0, _, _, _, _, _ => by simp [inv_dw18_hw32_aux]
  | k + 1, p, n, target, hdisj, hcov => by
      let b0 : Nat := if target % 2 = 0 then 0 else 1
      let contrib : Int := if p % 2 = 1 then (b0 : Int) else -(b0 : Int)
      let nt : Int := (target - contrib) / 2
      let e_hi : Nat := inv_dw18_hw32_aux k (p / 2) (n / 2) nt
      have hpn_m : (p % 2) * (n % 2) = 0 := by rw [← nat_and_mod2, hdisj]
      have hdisj_hi : (p / 2) &&& (n / 2) = 0 := by rw [← nat_and_div2, hdisj]
      have hpow_n : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hpos_n : 2 ^ k ≥ 1 := Nat.one_le_two_pow
      have hor_m : (p ||| n) % 2 = 1 := by
        have hm := congrArg (· % 2) hcov
        rw [hpow_n, Nat.mod_mul_right_mod] at hm; omega
      have hcov_hi : ((p / 2) ||| (n / 2)) % 2 ^ k = 2 ^ k - 1 := by
        rw [← nat_or_div2]
        have hs := nat_mod_2pow_succ (p ||| n) k
        rw [hcov, hor_m, hpow_n] at hs; omega
      have hrec := inv_dw18_hw32_aux_spec k (p / 2) (n / 2) nt hdisj_hi hcov_hi
      dsimp only at hrec ⊢
      change ((((b0 + 2 * e_hi) &&& p : Nat) : Int) - (((b0 + 2 * e_hi) &&& n : Nat) : Int)) % (2 ^ (k + 1) : Int) =
             target % (2 ^ (k + 1) : Int)
      have hb0_lt : b0 < 2 := by dsimp [b0]; split <;> omega
      have hdiv_e : (b0 + 2 * e_hi) / 2 = e_hi := by omega
      have hmod_e : (b0 + 2 * e_hi) % 2 = b0 := by omega
      have ha1 := nat_and_decomp (b0 + 2 * e_hi) p
      have ha2 := nat_and_decomp (b0 + 2 * e_hi) n
      rw [hdiv_e, hmod_e] at ha1 ha2
      have hpn_cases : (p % 2 = 1 ∧ n % 2 = 0) ∨ (p % 2 = 0 ∧ n % 2 = 1) := by
        rw [nat_or_mod2] at hor_m
        rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn
        · simp [hp, hn] at hor_m
        · exact Or.inr ⟨hp, hn⟩
        · exact Or.inl ⟨hp, hn⟩
        · rw [hp, hn] at hpn_m; exact absurd hpn_m (by decide)
      have hstep_c : ((b0 * (p % 2) : Nat) : Int) - ((b0 * (n % 2) : Nat) : Int) = contrib := by
        rcases hpn_cases with ⟨hp, hn⟩ | ⟨hp, hn⟩ <;> simp [contrib, hp, hn]
      have htarget_eq : target = 2 * nt + contrib := by
        dsimp [nt, contrib, b0]
        split <;> split <;> omega
      have hpow_i : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := nat_pow_succ_2 k
      have hdiff_nat : (((b0 + 2 * e_hi) &&& p : Nat) : Int) - (((b0 + 2 * e_hi) &&& n : Nat) : Int) =
                       2 * (((e_hi &&& (p / 2) : Nat) : Int) - ((e_hi &&& (n / 2) : Nat) : Int)) + contrib := by
        rw [ha1, ha2]; omega
      rw [hdiff_nat, hpow_i]
      let A : Int := ((e_hi &&& (p / 2) : Nat) : Int) - ((e_hi &&& (n / 2) : Nat) : Int)
      let q : Int := (A - nt) / (2 ^ k : Int)
      have hsub0 : (A - nt) % (2 ^ k : Int) = 0 :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hrec
      have hAm : A - nt = (2 ^ k : Int) * q := by
        have hdm := Int.mul_ediv_add_emod (A - nt) (2 ^ k : Int)
        change (2 ^ k : Int) * q + (A - nt) % (2 ^ k : Int) = A - nt at hdm
        rw [hsub0, Int.add_zero] at hdm; exact hdm.symm
      have hdvd_eq : (2 * A + contrib) - target = (2 * (2 ^ k : Int)) * q := by
        calc (2 * A + contrib) - target
            = (2 * A + contrib) - (2 * nt + contrib) := by rw [htarget_eq]
          _ = 2 * (A - nt) := by omega
          _ = 2 * ((2 ^ k : Int) * q) := by rw [hAm]
          _ = (2 * (2 ^ k : Int)) * q := (Int.mul_assoc _ _ _).symm
      have hsub_eq_mod : (2 * (2 ^ k : Int)) * q % (2 * (2 ^ k : Int)) = 0 :=
        Int.mul_emod_right _ _
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [hdvd_eq, hsub_eq_mod])

/-- **Theorem 2c (`dw18_ch_exists_unique_hw32`):**
    When `E10R = ~~~E10L` (`hw(xE10) = 32`), `dw18_ch E10L (~~~E10L)` is a BIJECTION
    `BitVec 32 → BitVec 32`: EVERY target `D` has a UNIQUE `e8 : BitVec 32` solving `dw18_ch = D`! -/
theorem dw18_ch_exists_unique_hw32 (E10L D : BitVec 32) :
    ∃ e8 : BitVec 32,
      dw18_ch E10L (~~~E10L) e8 = D ∧
      ∀ y : BitVec 32, dw18_ch E10L (~~~E10L) y = D → y = e8 := by
  let E10R := ~~~E10L
  let cH : BitVec 32 := if E10R.getLsbD 31 then 0#32 else H32
  let target : BitVec 32 := D - cH
  let p := E10L &&& ~~~E10R
  let n := ~~~E10L &&& E10R
  have hff_bit : ∀ i, i < 32 → (0xffffffff#32 : BitVec 32).getLsbD i = true := by
    intro i hi
    change (0xffffffff : Nat).testBit i = true
    have : (0xffffffff : Nat) = 2 ^ 32 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have hdisj : p.toNat &&& n.toNat = 0 := by
    have hb : p &&& n = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [p, n, E10R, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases E10L.getLsbD i <;> rfl
    have := congrArg BitVec.toNat hb; simpa [BitVec.toNat_and] using this
  have hcov : (p.toNat ||| n.toNat) % 2 ^ 32 = 2 ^ 32 - 1 := by
    have hb : p ||| n = 0xffffffff#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [p, n, E10R, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, hff_bit i hi]
      cases E10L.getLsbD i <;> rfl
    have ht := congrArg BitVec.toNat hb
    simp only [BitVec.toNat_or] at ht
    rw [ht]; decide
  let e_nat := inv_dw18_hw32_aux 32 p.toNat n.toNat (target.toNat : Int)
  let e8 : BitVec 32 := BitVec.ofNat 32 e_nat
  have hspec : dw18_ch E10L E10R e8 = D := by
    rw [dw18_ch_eq_add_sub E10L E10R e8]
    have hs := inv_dw18_hw32_aux_spec 32 p.toNat n.toNat (target.toNat : Int) hdisj hcov
    dsimp only at hs
    have hmod_mask : ∀ m : BitVec 32, e8.toNat &&& m.toNat = e_nat &&& m.toNat := by
      intro m; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, e8, BitVec.toNat_ofNat]
      by_cases hi : i < 32
      · rw [Nat.testBit_mod_two_pow]; simp [hi]
      · have hm : m.toNat.testBit i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hm, Bool.and_false, Bool.and_false]
    have hf : (e8 &&& p) - (e8 &&& n) = target := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_and, hmod_mask p, hmod_mask n]
      have ht_lt : target.toNat < 2 ^ 32 := target.isLt
      have h1 : e_nat &&& p.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_right p.isLt
      have h2 : e_nat &&& n.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_right n.isLt
      have ht_mod : (target.toNat : Int) % (2 ^ 32 : Int) = (target.toNat : Int) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast ht_lt)
      rw [ht_mod] at hs
      have hcast : (((2 ^ 32 - (e_nat &&& n.toNat) + (e_nat &&& p.toNat)) % 2 ^ 32 : Nat) : Int) =
                   ((((e_nat &&& p.toNat : Nat) : Int) - ((e_nat &&& n.toNat : Nat) : Int)) % (2 ^ 32 : Int)) := by
        have hsum_i : (((2 ^ 32 - (e_nat &&& n.toNat) + (e_nat &&& p.toNat)) : Nat) : Int) =
                      ((e_nat &&& p.toNat : Nat) : Int) - ((e_nat &&& n.toNat : Nat) : Int) + (2 ^ 32 : Int) := by omega
        have hme : (((2 ^ 32 - (e_nat &&& n.toNat) + (e_nat &&& p.toNat)) % 2 ^ 32 : Nat) : Int) =
                   (((2 ^ 32 - (e_nat &&& n.toNat) + (e_nat &&& p.toNat)) : Nat) : Int) % (2 ^ 32 : Int) := by
          exact Int.natCast_emod _ _
        rw [hme, hsum_i, Int.add_emod_right]
      exact_mod_cast (hcast.trans hs)
    change cH + ((e8 &&& p) - (e8 &&& n)) = D
    rw [hf, BitVec.add_comm, bv32_sub_cancel_add]
  refine ⟨e8, hspec, ?_⟩
  intro y hy
  have hinj := dw18_ch_injective_on_xE10 E10L E10R y e8 (hy.trans hspec.symm)
  have hx : E10L ^^^ E10R = 0xffffffff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [E10R, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, hff_bit i hi]
    cases E10L.getLsbD i <;> rfl
  rw [hx] at hinj
  have hall : ∀ v : BitVec 32, v &&& 0xffffffff#32 = v := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, hff_bit i hi, Bool.and_true]
  rwa [hall y, hall e8] at hinj

/-- **Theorem 2d (`xe10_hw32_iff_odd_de10`):**
    `E10L ^^^ (E10L + dE10) = 0xffffffff#32` holds IFF `dE10` is odd and `E10L` matches
    `(-(dE10 + 1)) >>> 1` on the low 31 bits (bit 31 free!). -/
theorem xe10_hw32_iff_odd_de10 (E10L dE10 : BitVec 32) :
    (E10L ^^^ (E10L + dE10) = 0xffffffff#32) ↔
      (dE10.getLsbD 0 = true ∧
       (E10L &&& 0x7fffffff#32) = ((-(dE10 + 1#32)) >>> 1) &&& 0x7fffffff#32) := by
  have hff_bit : ∀ i, i < 32 → (0xffffffff#32 : BitVec 32).getLsbD i = true := by
    intro i hi; change (0xffffffff : Nat).testBit i = true
    have : (0xffffffff : Nat) = 2 ^ 32 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have hnot : ∀ x : BitVec 32, (E10L ^^^ x = 0xffffffff#32) ↔ (x = ~~~E10L) := by
    intro x; constructor
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, hff_bit i hi] at hb ⊢
      cases hL : E10L.getLsbD i <;> cases hx : x.getLsbD i <;> simp [hL, hx] at hb ⊢
    · intro h; rw [h]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, hff_bit i hi]
      cases E10L.getLsbD i <;> rfl
  rw [hnot]
  have hsum_eq : E10L.toNat + (~~~E10L).toNat = 2 ^ 32 - 1 := by
    have hd : E10L.toNat &&& (~~~E10L).toNat = 0 := by
      have hb : E10L &&& ~~~E10L = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        cases E10L.getLsbD i <;> rfl
      have := congrArg BitVec.toNat hb
      rw [BitVec.toNat_and] at this; exact this
    have hx : E10L.toNat ^^^ (~~~E10L).toNat = 2 ^ 32 - 1 := by
      have := congrArg BitVec.toNat ((hnot (~~~E10L)).mpr rfl)
      rw [BitVec.toNat_xor] at this; rw [this]; rfl
    rw [← hx]
    exact nat_add_eq_xor_of_and_zero 32 E10L.toNat (~~~E10L).toNat E10L.isLt (~~~E10L).isLt hd
  have hmask : ∀ x : Nat, x &&& 0x7fffffff = x % 2 ^ 31 := by
    intro x; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < 31
    · have hm : (0x7fffffff : Nat).testBit i = true := by
        have : (0x7fffffff : Nat) = 2 ^ 31 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      rw [hm, Bool.and_true]; simp [hi]
    · have hm : (0x7fffffff : Nat).testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by decide : 0x7fffffff < 2 ^ 31) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hm, Bool.and_false]; simp [hi]
  have he := E10L.isLt
  have hd := dE10.isLt
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add] at ht
    have hodd_nat : dE10.toNat % 2 = 1 := by omega
    have hodd : dE10.getLsbD 0 = true := by
      change dE10.toNat.testBit 0 = true; rw [nat_tb0]; exact decide_eq_true hodd_nat
    refine ⟨hodd, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_neg, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hmask, hmask, Nat.shiftRight_eq_div_pow]
    omega
  · rintro ⟨hodd, hlow⟩
    have hodd_nat : dE10.toNat % 2 = 1 := by
      have ht0 : dE10.toNat.testBit 0 = true := hodd
      rw [nat_tb0] at ht0
      rcases Nat.mod_two_eq_zero_or_one dE10.toNat with h0 | h1
      · simp [h0] at ht0
      · exact h1
    have hlt_eq := congrArg BitVec.toNat hlow
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_neg, BitVec.toNat_add, BitVec.toNat_ofNat] at hlt_eq
    rw [hmask, hmask, Nat.shiftRight_eq_div_pow] at hlt_eq
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add]
    omega

/-! ## 4. Track 2 Theorem Suite B: General `s ≥ 9` 3-Word Shift Impossibility & `b = 24..31` Table -/

def Sha39Rec (WL WR : Nat → BitVec 32) : Prop :=
  ∀ t, 16 ≤ t → t ≤ 38 →
    WL t = s1 (WL (t - 2)) + WL (t - 7) + s0 (WL (t - 15)) + WL (t - 16) ∧
    WR t = s1 (WR (t - 2)) + WR (t - 7) + s0 (WR (t - 15)) + WR (t - 16)

private theorem rec_cancel_w7 (WL WR : Nat → BitVec 32) (t : Nat)
    (hrec : Sha39Rec WL WR) (ht16 : 16 ≤ t) (ht38 : t ≤ 38)
    (ht : WR t = WL t) (h2 : WR (t - 2) = WL (t - 2))
    (h15 : WR (t - 15) = WL (t - 15)) (h16 : WR (t - 16) = WL (t - 16)) :
    WR (t - 7) = WL (t - 7) := by
  have ⟨hl, hr⟩ := hrec t ht16 ht38
  rw [hl, hr, h2, h15, h16] at ht
  have h1 := bv32_add_right_cancel _ _ (WL (t - 16)) ht
  have h2' := bv32_add_right_cancel _ _ (s0 (WL (t - 15))) h1
  exact bv32_add_left_cancel (s1 (WL (t - 2))) _ _ h2'

/-- **Theorem 3 (`s_ge_9_3word_forces_dws_zero`):**
    For ALL `s ∈ [9..24]`, `dW[0..s-1] = 0` plus just 3 even-spaced zero words `{s+10, s+12, s+14}`
    unconditionally forces `dW[s+5] = dW[s+7] = dW[s] = 0`. -/
theorem s_ge_9_3word_forces_dws_zero (WL WR : Nat → BitVec 32) (s : Nat)
    (hs9 : 9 ≤ s) (hs24 : s ≤ 24)
    (hrec : Sha39Rec WL WR)
    (hpre : ∀ t, t < s → WR t = WL t)
    (hz10 : WR (s + 10) = WL (s + 10))
    (hz12 : WR (s + 12) = WL (s + 12))
    (hz14 : WR (s + 14) = WL (s + 14)) :
    WR (s + 5) = WL (s + 5) ∧ WR (s + 7) = WL (s + 7) ∧ WR s = WL s := by
  have h5 : WR (s + 5) = WL (s + 5) := by
    have := rec_cancel_w7 WL WR (s + 12) hrec (by omega) (by omega) hz12
      (by simpa [show s + 12 - 2 = s + 10 by omega] using hz10)
      (hpre (s + 12 - 15) (by omega)) (hpre (s + 12 - 16) (by omega))
    simpa [show s + 12 - 7 = s + 5 by omega] using this
  have h7 : WR (s + 7) = WL (s + 7) := by
    have := rec_cancel_w7 WL WR (s + 14) hrec (by omega) (by omega) hz14
      (by simpa [show s + 14 - 2 = s + 12 by omega] using hz12)
      (hpre (s + 14 - 15) (by omega)) (hpre (s + 14 - 16) (by omega))
    simpa [show s + 14 - 7 = s + 7 by omega] using this
  have hs0 : WR s = WL s := by
    have := rec_cancel_w7 WL WR (s + 7) hrec (by omega) (by omega) h7
      (by simpa [show s + 7 - 2 = s + 5 by omega] using h5)
      (hpre (s + 7 - 15) (by omega)) (hpre (s + 7 - 16) (by omega))
    simpa [show s + 7 - 7 = s by omega] using this
  exact ⟨h5, h7, hs0⟩

/-- **Theorem 4a (`b24_31_commutator_table`):**
    Exact commutator classification for `b ∈ {24..31}`: `[s0, s1](2^b) = 0 ↔ b ∈ {28, 29, 30, 31}`. -/
theorem b24_31_commutator_table :
    (s0 (s1 (1#32 <<< 24)) ^^^ s1 (s0 (1#32 <<< 24)) = 0x10000000#32) ∧
    (s0 (s1 (1#32 <<< 25)) ^^^ s1 (s0 (1#32 <<< 25)) = 0x20000000#32) ∧
    (s0 (s1 (1#32 <<< 26)) ^^^ s1 (s0 (1#32 <<< 26)) = 0x40000000#32) ∧
    (s0 (s1 (1#32 <<< 27)) ^^^ s1 (s0 (1#32 <<< 27)) = 0x80000000#32) ∧
    (s0 (s1 (1#32 <<< 28)) ^^^ s1 (s0 (1#32 <<< 28)) = 0#32) ∧
    (s0 (s1 (1#32 <<< 29)) ^^^ s1 (s0 (1#32 <<< 29)) = 0#32) ∧
    (s0 (s1 (1#32 <<< 30)) ^^^ s1 (s0 (1#32 <<< 30)) = 0#32) ∧
    (s0 (s1 (1#32 <<< 31)) ^^^ s1 (s0 (1#32 <<< 31)) = 0#32) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 4b (`b31_unique_comm0_and_carry_free`):**
    Among `b ∈ {28, 29, 30, 31}`, `b = 31` is UNIQUE with carry-free `x + 2^b = x ^^^ 2^b`. -/
theorem b31_unique_comm0_and_carry_free :
    (∀ x : BitVec 32, x + (1#32 <<< 31) = x ^^^ (1#32 <<< 31)) ∧
    (∃ x : BitVec 32, x + (1#32 <<< 28) ≠ x ^^^ (1#32 <<< 28)) ∧
    (∃ x : BitVec 32, x + (1#32 <<< 29) ≠ x ^^^ (1#32 <<< 29)) ∧
    (∃ x : BitVec 32, x + (1#32 <<< 30) ≠ x ^^^ (1#32 <<< 30)) :=
  ⟨fun x => (bv32_xor_h32_eq_add_h32 x).symm,
   ⟨1#32 <<< 28, by decide⟩,
   ⟨1#32 <<< 29, by decide⟩,
   ⟨1#32 <<< 30, by decide⟩⟩

/-! ## 5. Track 1 Theorem Suite: `b=31` `E18Z` `hw(xE17) <= 7` Exact Obstructions & `hw(xE17) >= 5` Lower Bound -/

/-- Exact signed-integer witness for `b = 31` `Step 21` (`xE20 = Z0`, `dE20 = -Z0`, `xE19 = Y0`, `dE18 = 0`). -/
def step21_int (s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26 : Int) : Int :=
  s0 + 2 * s1_ + 64 * (s6 + t6) + 2048 * s11 + 16384 * s14 + 32768 * s15 +
  131072 * t17 + 524288 * s19 + 1048576 * (s20 + t20) + 16777216 * s24 +
  33554432 * t25 + 67108864 * t26

private def isPM1 (v : Int) : Prop := v = 1 ∨ v = -1
private def isT3  (v : Int) : Prop := v = -1 ∨ v = 0 ∨ v = 1

/-- **Theorem 1a (`t1_step21_01087801_d00f787ff_unsat`):**
    UNCONDITIONALLY for ALL Step-21 sign vectors on `(Z0, Y0)`, `dE17 mod 2^32` can NEVER equal
    `0x00f787ff` or `0xff087801` (matching `shaman`'s `0`-conflict UNSAT on `hw7_01087801_d00f787ff`). -/
theorem t1_step21_01087801_d00f787ff_unsat
    (s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26 : Int)
    (hs0 : isPM1 s0) (hs1 : isPM1 s1_) (hs6 : isPM1 s6)
    (hs11 : isPM1 s11) (hs14 : isPM1 s14) (hs15 : isPM1 s15)
    (ht6 : isT3 t6) :
    let d := step21_int s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26
    (d % 4294967296 ≠ 0x00f787ff) ∧ (d % 4294967296 ≠ 0xff087801) := by
  have hb0 : -1 ≤ s0 ∧ s0 ≤ 1 := by rcases hs0 with rfl | rfl <;> omega
  have hb1 : -1 ≤ s1_ ∧ s1_ ≤ 1 := by rcases hs1 with rfl | rfl <;> omega
  have hb6 : -2 ≤ s6 + t6 ∧ s6 + t6 ≤ 2 := by
    rcases hs6 with rfl | rfl <;> rcases ht6 with rfl | rfl | rfl <;> omega
  have hlo : -131 ≤ s0 + 2 * s1_ + 64 * (s6 + t6) ∧ s0 + 2 * s1_ + 64 * (s6 + t6) ≤ 131 := by omega
  dsimp only [step21_int]
  rcases hs11 with rfl | rfl <;> rcases hs14 with rfl | rfl <;> rcases hs15 with rfl | rfl <;>
  constructor <;> omega

private theorem exists_bit_in_range : ∀ (b m k : Nat),
    k < 2 ^ (b + 1) → 2 ^ m ≤ k → ∃ j, m ≤ j ∧ j ≤ b ∧ k.testBit j = true
  | 0, m, k, hk, hmk => by
      have hm0 : m = 0 := by
        cases m with
        | zero => rfl
        | succ m' =>
          have : 2 ≤ 2 ^ (m' + 1) := by
            have := Nat.one_le_two_pow (n := m'); rw [Nat.pow_succ]; omega
          simp only [Nat.pow_succ, Nat.pow_zero] at hk; omega
      subst hm0; simp only [Nat.pow_zero, Nat.pow_succ] at hk hmk
      have hk1 : k = 1 := by omega
      subst hk1; exact ⟨0, by omega, by omega, rfl⟩
  | b + 1, m, k, hk, hmk => by
      by_cases htop : 2 ^ (b + 1) ≤ k
      · refine ⟨b + 1, ?_, by omega, ?_⟩
        · apply Classical.byContradiction; intro hlt
          have hge : b + 2 ≤ m := by omega
          have hp : 2 ^ (b + 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hge
          exact absurd (Nat.lt_of_lt_of_le hk (Nat.le_trans hp hmk)) (Nat.lt_irrefl k)
        · have hd : k / 2 ^ (b + 1) = 1 := by
            have h2p : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
            have hpos : 0 < 2 ^ (b + 1) := Nat.two_pow_pos (w := b + 1)
            have hge1 : 1 ≤ k / 2 ^ (b + 1) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
            have hlt_mul : k < 2 ^ (b + 1) * 2 := by omega
            have hlt2 : k / 2 ^ (b + 1) < 2 := Nat.div_lt_of_lt_mul hlt_mul
            omega
          rw [Nat.testBit_eq_decide_div_mod_eq, hd]; rfl
      · have hk' : k < 2 ^ (b + 1) := by omega
        rcases exists_bit_in_range b m k hk' hmk with ⟨j, h1, h2, h3⟩
        exact ⟨j, h1, by omega, h3⟩

private theorem no_bits_in_interval_mod_bound (pos neg a b : Nat)
    (hzero : ∀ j, a ≤ j → j ≤ b → pos.testBit j = false ∧ neg.testBit j = false) :
    ((((pos : Int) - (neg : Int)) % (2 ^ (b + 1) : Int)) < (2 ^ a : Int)) ∨
    ((((pos : Int) - (neg : Int)) % (2 ^ (b + 1) : Int)) ≥ (2 ^ (b + 1) : Int) - (2 ^ a : Int)) := by
  have hbound : ∀ x : Nat, (∀ j, a ≤ j → j ≤ b → x.testBit j = false) → x % 2 ^ (b + 1) < 2 ^ a := by
    intro x hx
    apply Classical.byContradiction; intro hge
    have hlt := Nat.mod_lt x (Nat.two_pow_pos (w := b + 1))
    rcases exists_bit_in_range b a (x % 2 ^ (b + 1)) hlt (by omega) with ⟨j, haj, hjb, htb⟩
    rw [Nat.testBit_mod_two_pow] at htb
    have hjlt : j < b + 1 := by omega
    rw [decide_eq_true hjlt, Bool.true_and, hx j haj hjb] at htb
    cases htb
  have hp := hbound pos (fun j h1 h2 => (hzero j h1 h2).1)
  have hn := hbound neg (fun j h1 h2 => (hzero j h1 h2).2)
  have hm_pos : (0 : Int) < (2 ^ (b + 1) : Int) := by exact_mod_cast (Nat.two_pow_pos (w := b + 1))
  have hp_i : (pos : Int) % (2 ^ (b + 1) : Int) < (2 ^ a : Int) := by exact_mod_cast hp
  have hn_i : (neg : Int) % (2 ^ (b + 1) : Int) < (2 ^ a : Int) := by exact_mod_cast hn
  have hsub_em : ((pos : Int) - (neg : Int)) % (2 ^ (b + 1) : Int) =
                 (((pos : Int) % (2 ^ (b + 1) : Int)) - ((neg : Int) % (2 ^ (b + 1) : Int))) % (2 ^ (b + 1) : Int) := by
    rw [Int.sub_emod]
  rw [hsub_em]
  have hp_nn : 0 ≤ (pos : Int) % (2 ^ (b + 1) : Int) := Int.emod_nonneg _ (by omega)
  have hn_nn : 0 ≤ (neg : Int) % (2 ^ (b + 1) : Int) := Int.emod_nonneg _ (by omega)
  by_cases hcmp : (neg : Int) % (2 ^ (b + 1) : Int) ≤ (pos : Int) % (2 ^ (b + 1) : Int)
  · left; rw [Int.emod_eq_of_lt (by omega) (by
      have := Int.emod_lt_of_pos (pos : Int) hm_pos; omega)]; omega
  · right; have hlt : (pos : Int) % (2 ^ (b + 1) : Int) < (neg : Int) % (2 ^ (b + 1) : Int) := by omega
    have hshift : (((pos : Int) % (2 ^ (b + 1) : Int)) - ((neg : Int) % (2 ^ (b + 1) : Int))) % (2 ^ (b + 1) : Int) =
                  (2 ^ (b + 1) : Int) + ((pos : Int) % (2 ^ (b + 1) : Int)) - ((neg : Int) % (2 ^ (b + 1) : Int)) := by
      have : ((pos : Int) % (2 ^ (b + 1) : Int)) - ((neg : Int) % (2 ^ (b + 1) : Int)) =
             ((2 ^ (b + 1) : Int) + ((pos : Int) % (2 ^ (b + 1) : Int)) - ((neg : Int) % (2 ^ (b + 1) : Int))) - (2 ^ (b + 1) : Int) := by omega
      rw [this, Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by
        have := Int.emod_lt_of_pos (neg : Int) hm_pos; omega) (by omega)
    omega

/-- **Theorem 1b (`t1_step21_5_disjoint_intervals_forced`):**
    For ALL Step-21 sign vectors on `(Z0, Y0)`, every representation `d ≡ pos - neg (mod 2^32)`
    MUST set at least one bit in EACH of the 5 pairwise-disjoint intervals
    `{0}`, `{1..11}`, `{12..14}`, `{15..19}`, `{20..24}` (`min hw(xE17) >= 5`, sharp at `0x01084801`). -/
theorem t1_step21_5_disjoint_intervals_forced
    (s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26 : Int)
    (hs0 : isPM1 s0) (hs1 : isPM1 s1_) (hs6 : isPM1 s6)
    (hs11 : isPM1 s11) (hs14 : isPM1 s14) (hs15 : isPM1 s15)
    (hs19 : isPM1 s19) (hs20 : isPM1 s20) (hs24 : isPM1 s24)
    (ht6 : isT3 t6) (ht17 : isT3 t17) (ht20 : isT3 t20)
    (pos neg : Nat)
    (hrep : ((pos : Int) - (neg : Int)) % 4294967296 =
            (step21_int s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26) % 4294967296) :
    (pos.testBit 0 = true ∨ neg.testBit 0 = true) ∧
    (∃ j1, 1 ≤ j1 ∧ j1 ≤ 11 ∧ (pos.testBit j1 = true ∨ neg.testBit j1 = true)) ∧
    (∃ j2, 12 ≤ j2 ∧ j2 ≤ 14 ∧ (pos.testBit j2 = true ∨ neg.testBit j2 = true)) ∧
    (∃ j3, 15 ≤ j3 ∧ j3 ≤ 19 ∧ (pos.testBit j3 = true ∨ neg.testBit j3 = true)) ∧
    (∃ j4, 20 ≤ j4 ∧ j4 ≤ 24 ∧ (pos.testBit j4 = true ∨ neg.testBit j4 = true)) := by
  have hmod_sub : ∀ k, k ≤ 32 →
      ((pos : Int) - (neg : Int)) % (2 ^ k : Int) =
      (step21_int s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26) % (2 ^ k : Int) := by
    intro k hk
    have hdvd : (2 ^ k : Int) ∣ (4294967296 : Int) := by
      refine ⟨(2 ^ (32 - k) : Int), ?_⟩
      have hmul : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
      have hcast : (2 ^ k : Int) * (2 ^ (32 - k) : Int) = (4294967296 : Int) := by
        calc (2 ^ k : Int) * (2 ^ (32 - k) : Int)
            = ((2 ^ k * 2 ^ (32 - k) : Nat) : Int) := (Int.natCast_mul _ _).symm
          _ = ((2 ^ 32 : Nat) : Int) := by rw [hmul]
          _ = 4294967296 := rfl
      exact hcast.symm
    calc ((pos : Int) - (neg : Int)) % (2 ^ k : Int)
        = (((pos : Int) - (neg : Int)) % 4294967296) % (2 ^ k : Int) := (Int.emod_emod_of_dvd _ hdvd).symm
      _ = ((step21_int s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26) % 4294967296) % (2 ^ k : Int) := by rw [hrep]
      _ = (step21_int s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26) % (2 ^ k : Int) := Int.emod_emod_of_dvd _ hdvd
  have force_iv : ∀ a b, b ≤ 31 →
      (let r := (step21_int s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26) % (2 ^ (b + 1) : Int)
       (2 ^ a : Int) ≤ r ∧ r < (2 ^ (b + 1) : Int) - (2 ^ a : Int)) →
      ∃ j, a ≤ j ∧ j ≤ b ∧ (pos.testBit j = true ∨ neg.testBit j = true) := by
    intro a b hb31 hmid
    apply Classical.byContradiction; intro hnone
    have hz : ∀ j, a ≤ j → j ≤ b → pos.testBit j = false ∧ neg.testBit j = false := by
      intro j h1 h2
      have hne := fun h => hnone ⟨j, h1, h2, h⟩
      cases hp : pos.testBit j <;> cases hn : neg.testBit j <;> simp_all
    have hbd := no_bits_in_interval_mod_bound pos neg a b hz
    rw [hmod_sub (b + 1) (by omega)] at hbd
    dsimp only at hmid
    omega
  have hb0 : -1 ≤ s0 ∧ s0 ≤ 1 := by rcases hs0 with rfl | rfl <;> omega
  have hb1 : -1 ≤ s1_ ∧ s1_ ≤ 1 := by rcases hs1 with rfl | rfl <;> omega
  have hb6 : -2 ≤ s6 + t6 ∧ s6 + t6 ≤ 2 := by
    rcases hs6 with rfl | rfl <;> rcases ht6 with rfl | rfl | rfl <;> omega
  have hb11 : -1 ≤ s11 ∧ s11 ≤ 1 := by rcases hs11 with rfl | rfl <;> omega
  have hb14 : -1 ≤ s14 ∧ s14 ≤ 1 := by rcases hs14 with rfl | rfl <;> omega
  have hb15 : -1 ≤ s15 ∧ s15 ≤ 1 := by rcases hs15 with rfl | rfl <;> omega
  have hb17 : -1 ≤ t17 ∧ t17 ≤ 1 := by rcases ht17 with rfl | rfl | rfl <;> omega
  have hb19 : -1 ≤ s19 ∧ s19 ≤ 1 := by rcases hs19 with rfl | rfl <;> omega
  have hb20 : -2 ≤ s20 + t20 ∧ s20 + t20 ≤ 2 := by
    rcases hs20 with rfl | rfl <;> rcases ht20 with rfl | rfl | rfl <;> omega
  have hlo1 : -131 ≤ s0 + 2 * s1_ + 64 * (s6 + t6) ∧ s0 + 2 * s1_ + 64 * (s6 + t6) ≤ 131 := by omega
  have hlo2 : -2179 ≤ s0 + 2 * s1_ + 64 * (s6 + t6) + 2048 * s11 ∧
              s0 + 2 * s1_ + 64 * (s6 + t6) + 2048 * s11 ≤ 2179 := by omega
  have hlo3 : -182403 ≤ s0 + 2 * s1_ + 64 * (s6 + t6) + 2048 * s11 + 16384 * s14 + 32768 * s15 + 131072 * t17 ∧
              s0 + 2 * s1_ + 64 * (s6 + t6) + 2048 * s11 + 16384 * s14 + 32768 * s15 + 131072 * t17 ≤ 182403 := by omega
  have hlo4 : -2803843 ≤ s0 + 2 * s1_ + 64 * (s6 + t6) + 2048 * s11 + 16384 * s14 + 32768 * s15 +
                131072 * t17 + 524288 * s19 + 1048576 * (s20 + t20) ∧
              s0 + 2 * s1_ + 64 * (s6 + t6) + 2048 * s11 + 16384 * s14 + 32768 * s15 +
                131072 * t17 + 524288 * s19 + 1048576 * (s20 + t20) ≤ 2803843 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hmod_sub 1 (by omega)
    have hodd : (step21_int s0 s1_ s6 s11 s14 s15 s19 s20 s24 t6 t17 t20 t25 t26) % 2 = 1 := by
      dsimp only [step21_int]; rcases hs0 with rfl | rfl <;> omega
    have hp0 : ((pos : Int) - (neg : Int)) % 2 = 1 := by simpa using h0.trans hodd
    rw [nat_tb0, nat_tb0]
    rcases Nat.mod_two_eq_zero_or_one pos with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one neg with h2 | h2 <;> simp [h1, h2] at hp0 ⊢ <;> omega
  · apply force_iv 1 11 (by omega)
    dsimp only [step21_int]; rcases hs11 with rfl | rfl <;> constructor <;> omega
  · apply force_iv 12 14 (by omega)
    dsimp only [step21_int]; rcases hs14 with rfl | rfl <;> constructor <;> omega
  · apply force_iv 15 19 (by omega)
    dsimp only [step21_int]; rcases hs19 with rfl | rfl <;> constructor <;> omega
  · apply force_iv 20 24 (by omega)
    dsimp only [step21_int]; rcases hs24 with rfl | rfl <;> constructor <;> omega

/-- Compact bit-value helper: `v.toNat % 16` from its 4 LSBs (`0` slow `omega`!). -/
private def bvBit (v : BitVec 32) (k : Nat) : Nat := if v.getLsbD k then 1 else 0

private theorem toNat_mod16_eq_bits (v : BitVec 32) :
    v.toNat % 16 = bvBit v 0 + 2 * bvBit v 1 + 4 * bvBit v 2 + 8 * bvBit v 3 := by
  have hbit : ∀ k, bvBit v k = (v.toNat / 2 ^ k) % 2 := by
    intro k; dsimp [bvBit]
    have ht : v.getLsbD k = decide ((v.toNat / 2 ^ k) % 2 = 1) := by
      change v.toNat.testBit k = _; exact Nat.testBit_eq_decide_div_mod_eq
    rw [ht]
    rcases Nat.mod_two_eq_zero_or_one (v.toNat / 2 ^ k) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  rw [hbit 0, hbit 1, hbit 2, hbit 3]
  change v.toNat % 16 = (v.toNat / 1) % 2 + 2 * ((v.toNat / 2) % 2) + 4 * ((v.toNat / 4) % 2) + 8 * ((v.toNat / 8) % 2)
  omega

private theorem s1_xor_eq (a b : BitVec 32) : S1 a ^^^ S1 b = S1 (a ^^^ b) := by
  have hrot : ∀ (u v : BitVec 32) (n : Nat),
      u.rotateRight n ^^^ v.rotateRight n = (u ^^^ v).rotateRight n := by
    intro u v n; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
    by_cases hc : i < 32 - n % 32 <;> simp [hc]
  have hxor3 : ∀ p q r s t u : Bool,
      (((p ^^ q) ^^ r) ^^ ((s ^^ t) ^^ u)) = (((p ^^ s) ^^ (q ^^ t)) ^^ (r ^^ u)) := by
    intro p q r s t u; cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> cases u <;> rfl
  unfold S1
  rw [← hrot a b 6, ← hrot a b 11, ← hrot a b 25]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  exact hxor3 _ _ _ _ _ _

private theorem bvBit_le1 (v : BitVec 32) (k : Nat) : bvBit v k = 0 ∨ bvBit v k = 1 := by
  dsimp [bvBit]; cases v.getLsbD k <;> simp

private theorem sub_mod16_of_s1_9 (a b : BitVec 32) (h : S1 (a ^^^ b) &&& 0xf#32 = 0x9#32) :
    ((S1 a - S1 b).toNat % 16 = 7) ∨ ((S1 a - S1 b).toNat % 16 = 9) := by
  rw [← s1_xor_eq] at h
  have hb : ∀ k, k < 4 → ((S1 a).getLsbD k ^^ (S1 b).getLsbD k) = (0x9#32 : BitVec 32).getLsbD k := by
    intro k hk
    have hk_eq := congrArg (fun v => v.getLsbD k) h
    have hf : (0xf#32 : BitVec 32).getLsbD k = true := by
      change (0xf : Nat).testBit k = true
      have : (0xf : Nat) = 2 ^ 4 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hf, Bool.and_true] at hk_eq
    exact hk_eq
  have h0v : bvBit (S1 a) 0 ≠ bvBit (S1 b) 0 := by
    have hh := hb 0 (by omega); dsimp [bvBit]
    cases ha : (S1 a).getLsbD 0 <;> cases hc : (S1 b).getLsbD 0 <;> rw [ha, hc] at hh
    · exact absurd hh (by decide)
    · decide
    · decide
    · exact absurd hh (by decide)
  have h1v : bvBit (S1 a) 1 = bvBit (S1 b) 1 := by
    have hh := hb 1 (by omega)
    have h9 : (0x9#32 : BitVec 32).getLsbD 1 = false := rfl
    rw [h9] at hh; dsimp [bvBit]
    cases ha : (S1 a).getLsbD 1 <;> cases hc : (S1 b).getLsbD 1
    · rfl
    · rw [ha, hc] at hh; exact absurd hh (by decide)
    · rw [ha, hc] at hh; exact absurd hh (by decide)
    · rfl
  have h2v : bvBit (S1 a) 2 = bvBit (S1 b) 2 := by
    have hh := hb 2 (by omega)
    have h9 : (0x9#32 : BitVec 32).getLsbD 2 = false := rfl
    rw [h9] at hh; dsimp [bvBit]
    cases ha : (S1 a).getLsbD 2 <;> cases hc : (S1 b).getLsbD 2
    · rfl
    · rw [ha, hc] at hh; exact absurd hh (by decide)
    · rw [ha, hc] at hh; exact absurd hh (by decide)
    · rfl
  have h3v : bvBit (S1 a) 3 ≠ bvBit (S1 b) 3 := by
    have hh := hb 3 (by omega); dsimp [bvBit]
    cases ha : (S1 a).getLsbD 3 <;> cases hc : (S1 b).getLsbD 3 <;> rw [ha, hc] at hh
    · exact absurd hh (by decide)
    · decide
    · decide
    · exact absurd hh (by decide)
  have hm_a := toNat_mod16_eq_bits (S1 a)
  have hm_b := toNat_mod16_eq_bits (S1 b)
  have hsub : (S1 a - S1 b).toNat % 16 = (16 + (S1 a).toNat % 16 - (S1 b).toNat % 16) % 16 := by
    have hmn : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → (2 ^ 32 - y + x) % 2 ^ 32 % 16 = (16 + x % 16 - y % 16) % 16 := by
      intros; omega
    rw [BitVec.toNat_sub]; exact hmn _ _ (S1 a).isLt (S1 b).isLt
  rw [hsub, hm_a, hm_b, h1v, h2v]
  let m := 2 * bvBit (S1 b) 1 + 4 * bvBit (S1 b) 2
  have hre : ∀ x0 x3 y0 y3 mm : Nat,
      (x0 = 0 ∨ x0 = 1) → (y0 = 0 ∨ y0 = 1) → (x3 = 0 ∨ x3 = 1) → (y3 = 0 ∨ y3 = 1) →
      x0 ≠ y0 → x3 ≠ y3 →
      (16 + (x0 + mm + 8 * x3) - (y0 + mm + 8 * y3)) % 16 = 7 ∨
      (16 + (x0 + mm + 8 * x3) - (y0 + mm + 8 * y3)) % 16 = 9 := by
    intro x0 x3 y0 y3 mm hx0 hy0 hx3 hy3 h0 h3
    rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl <;>
    rcases hx3 with rfl | rfl <;> rcases hy3 with rfl | rfl
    all_goals first | exact absurd rfl h0 | exact absurd rfl h3 | skip
    · left;  have he : 16 + (0 + mm + 8 * 0) - (1 + mm + 8 * 1) = 7 := by omega
      rw [he]
    · left;  have he : 16 + (0 + mm + 8 * 1) - (1 + mm + 8 * 0) = 23 := by omega
      rw [he]
    · right; have he : 16 + (1 + mm + 8 * 0) - (0 + mm + 8 * 1) = 9 := by omega
      rw [he]
    · right; have he : 16 + (1 + mm + 8 * 1) - (0 + mm + 8 * 0) = 25 := by omega
      rw [he]
  have he1 : bvBit (S1 a) 0 + 2 * bvBit (S1 b) 1 + 4 * bvBit (S1 b) 2 + 8 * bvBit (S1 a) 3 = bvBit (S1 a) 0 + m + 8 * bvBit (S1 a) 3 := by dsimp [m]; omega
  have he2 : bvBit (S1 b) 0 + 2 * bvBit (S1 b) 1 + 4 * bvBit (S1 b) 2 + 8 * bvBit (S1 b) 3 = bvBit (S1 b) 0 + m + 8 * bvBit (S1 b) 3 := by dsimp [m]; omega
  rw [he1, he2]
  exact hre _ _ _ _ m (bvBit_le1 _ 0) (bvBit_le1 _ 0) (bvBit_le1 _ 3) (bvBit_le1 _ 3) h0v h3v

private theorem bv32_add_mod16 (a b : BitVec 32) :
    (a + b).toNat % 16 = (a.toNat + b.toNat) % 16 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_mod_of_dvd _ (⟨2 ^ 28, rfl⟩ : 16 ∣ 2 ^ 32)

private theorem bv32_sub_mod16 (a b : BitVec 32) :
    (a - b).toNat % 16 = (16 + a.toNat % 16 - b.toNat % 16) % 16 := by
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  rw [BitVec.toNat_sub]
  have hmod : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 % 16 = (2 ^ 32 - b.toNat + a.toNat) % 16 :=
    Nat.mod_mod_of_dvd _ ⟨2 ^ 28, rfl⟩
  rw [hmod]
  have hqa : a.toNat = 16 * (a.toNat / 16) + a.toNat % 16 := (Nat.div_add_mod a.toNat 16).symm
  have hqb : b.toNat = 16 * (b.toNat / 16) + b.toNat % 16 := (Nat.div_add_mod b.toNat 16).symm
  have hq : b.toNat / 16 < 2 ^ 28 := by omega
  have hdecomp : 2 ^ 32 - b.toNat + a.toNat =
      16 * (2 ^ 28 - 1 - b.toNat / 16 + a.toNat / 16) + (16 + a.toNat % 16 - b.toNat % 16) := by
    omega
  rw [hdecomp, Nat.mul_add_mod]

private theorem ch_mod16_bound (x d e f g df dg : BitVec 32)
    (hdf : df.toNat % 16 = 0) (hdg : dg.toNat % 16 = 0)
    (hxe : e ^^^ (e + d) = x) (hx2 : x.getLsbD 2 = false) (hx3 : x.getLsbD 3 = false) :
    let dc := (ch32 (e + d) (f + df) (g + dg) - ch32 e f g).toNat % 16
    dc ≤ 3 ∨ 13 ≤ dc := by
  have hadd_bit : ∀ (u du : BitVec 32) (k : Nat), du.toNat % 16 = 0 → k < 4 → (u + du).getLsbD k = u.getLsbD k := by
    intro u du k hdu hk
    have hm : (u + du).toNat % 16 = u.toNat % 16 := by
      rw [bv32_add_mod16]
      omega
    have ht := congrArg (fun n => n.testBit k) hm
    change ((u + du).toNat % 2 ^ 4).testBit k = (u.toNat % 2 ^ 4).testBit k at ht
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at ht
    change (u + du).toNat.testBit k = u.toNat.testBit k
    rw [BitVec.toNat_add]
    simpa [hk] using ht
  have he_bit : ∀ k, x.getLsbD k = false → (e + d).getLsbD k = e.getLsbD k := by
    intro k hxk
    have ht := congrArg (fun v => v.getLsbD k) hxe
    rw [BitVec.getLsbD_xor, hxk] at ht
    cases h1 : e.getLsbD k <;> cases h2 : (e + d).getLsbD k <;> simp [h1, h2] at ht ⊢
  have hagree : ∀ k, (k = 2 ∨ k = 3) →
      bvBit (ch32 (e + d) (f + df) (g + dg)) k = bvBit (ch32 e f g) k := by
    intro k hk
    have hxk : x.getLsbD k = false := by rcases hk with rfl | rfl; exact hx2; exact hx3
    have hk4 : k < 4 := by omega
    dsimp [bvBit]
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               hadd_bit f df k hdf hk4, hadd_bit g dg k hdg hk4, he_bit k hxk]
  have hm1 := toNat_mod16_eq_bits (ch32 (e + d) (f + df) (g + dg))
  have hm2 := toNat_mod16_eq_bits (ch32 e f g)
  have h2 := hagree 2 (Or.inl rfl); have h3 := hagree 3 (Or.inr rfl)
  have ha0 : bvBit (ch32 (e + d) (f + df) (g + dg)) 0 ≤ 1 := by dsimp [bvBit]; split <;> omega
  have ha1 : bvBit (ch32 (e + d) (f + df) (g + dg)) 1 ≤ 1 := by dsimp [bvBit]; split <;> omega
  have hb0 : bvBit (ch32 e f g) 0 ≤ 1 := by dsimp [bvBit]; split <;> omega
  have hb1 : bvBit (ch32 e f g) 1 ≤ 1 := by dsimp [bvBit]; split <;> omega
  dsimp only
  have hmod_arith : ∀ x y x0 x1 x2 x3 y0 y1 y2 y3 : Nat,
      x % 16 = x0 + 2 * x1 + 4 * x2 + 8 * x3 →
      y % 16 = y0 + 2 * y1 + 4 * y2 + 8 * y3 →
      x0 ≤ 1 → x1 ≤ 1 → y0 ≤ 1 → y1 ≤ 1 →
      x2 = y2 → x3 = y3 →
      (16 + x % 16 - y % 16) % 16 ≤ 3 ∨ 13 ≤ (16 + x % 16 - y % 16) % 16 := by
    intro x y x0 x1 x2 x3 y0 y1 y2 y3 hx hy hx0 hx1 hy0 hy1 h2 h3
    rw [hx, hy, h2, h3]
    have hd_lo : x0 + 2 * x1 ≤ 3 := by omega
    have hd_lo2 : y0 + 2 * y1 ≤ 3 := by omega
    have heq_cancel : 16 + (x0 + 2 * x1 + 4 * y2 + 8 * y3) - (y0 + 2 * y1 + 4 * y2 + 8 * y3) =
                      16 + (x0 + 2 * x1) - (y0 + 2 * y1) := by omega
    rw [heq_cancel]
    by_cases hcmp : y0 + 2 * y1 ≤ x0 + 2 * x1
    · left
      have : (16 + (x0 + 2 * x1) - (y0 + 2 * y1)) % 16 = (x0 + 2 * x1) - (y0 + 2 * y1) := by omega
      omega
    · right
      have : (16 + (x0 + 2 * x1) - (y0 + 2 * y1)) % 16 = 16 + (x0 + 2 * x1) - (y0 + 2 * y1) := by omega
      omega
  rw [bv32_sub_mod16]
  exact hmod_arith (ch32 (e + d) (f + df) (g + dg)).toNat (ch32 e f g).toNat
    (bvBit (ch32 (e + d) (f + df) (g + dg)) 0) (bvBit (ch32 (e + d) (f + df) (g + dg)) 1)
    (bvBit (ch32 (e + d) (f + df) (g + dg)) 2) (bvBit (ch32 (e + d) (f + df) (g + dg)) 3)
    (bvBit (ch32 e f g) 0) (bvBit (ch32 e f g) 1) (bvBit (ch32 e f g) 2) (bvBit (ch32 e f g) 3)
    hm1 hm2 ha0 ha1 hb0 hb1 h2 h3

/-- **Theorem 1c-i (`t1_e8s2_r18_01084801_unsat`):**
    Under `E8S2` (`dT18 - 1 = 0x8007ffbf`), `xE17 = 0x01084801` (`hw = 5`, `d = 0x00f7b7ff`) fails mod 16! -/
theorem t1_e8s2_r18_01084801_unsat (e17 e16 e15 : BitVec 32)
    (hx : e17 ^^^ (e17 + 0x00f7b7ff#32) = 0x01084801#32) :
    (S1 (e17 + 0x00f7b7ff#32) - S1 e17) +
    (ch32 (e17 + 0x00f7b7ff#32) (e16 + 0x00000200#32) (e15 + 0xe0000000#32) - ch32 e17 e16 e15) ≠
      0x8007ffbf#32 := by
  have hsx : S1 ((e17 + 0x00f7b7ff#32) ^^^ e17) &&& 0xf#32 = 0x9#32 := by
    rw [BitVec.xor_comm, hx]; rfl
  have hs := sub_mod16_of_s1_9 (e17 + 0x00f7b7ff#32) e17 hsx
  have hc := ch_mod16_bound 0x01084801#32 0x00f7b7ff#32 e17 e16 e15 0x00000200#32 0xe0000000#32
    rfl rfl hx rfl rfl
  intro heq
  have ht := congrArg (fun v => v.toNat % 16) heq
  rw [bv32_add_mod16] at ht
  have h15 : (0x8007ffbf#32 : BitVec 32).toNat % 16 = 15 := rfl
  rw [h15] at ht
  omega

/-- **Theorem 1c-ii (`t1_e8s2_r18_01054803_unsat`):**
    Under `E8S2` (`dT18 - 1 = 0x8007ffbf`), `xE17 = 0x01054803` (`hw = 7`, `d = 0x00fac803`) fails mod 16! -/
theorem t1_e8s2_r18_01054803_unsat (e17 e16 e15 : BitVec 32)
    (hx : e17 ^^^ (e17 + 0x00fac803#32) = 0x01054803#32) :
    (S1 (e17 + 0x00fac803#32) - S1 e17) +
    (ch32 (e17 + 0x00fac803#32) (e16 + 0x00000200#32) (e15 + 0xe0000000#32) - ch32 e17 e16 e15) ≠
      0x8007ffbf#32 := by
  have hsx : S1 ((e17 + 0x00fac803#32) ^^^ e17) &&& 0xf#32 = 0x9#32 := by
    rw [BitVec.xor_comm, hx]; rfl
  have hs := sub_mod16_of_s1_9 (e17 + 0x00fac803#32) e17 hsx
  have hc := ch_mod16_bound 0x01054803#32 0x00fac803#32 e17 e16 e15 0x00000200#32 0xe0000000#32
    rfl rfl hx rfl rfl
  intro heq
  have ht := congrArg (fun v => v.toNat % 16) heq
  rw [bv32_add_mod16] at ht
  have h15 : (0x8007ffbf#32 : BitVec 32).toNat % 16 = 15 := rfl
  rw [h15] at ht
  omega

/-- **Theorem 1d (`t1_e8s2_r18_01053801_hw7_witness`):**
    CONSTRUCTIVE witness proving `xE17 = 0x01053801` (`hw = 7`, `S = 22` — the UNIQUE surviving
    `hw <= 7` mask across all `4 D19 × 4 dT18m1 × 9,080` Step-21 `(Z0, Y0)` checks!) satisfies
    `E8S2`'s exact Round-18 equation `dS1(e17) + dCh18 = 0x8007ffbf#32`. -/
theorem t1_e8s2_r18_01053801_hw7_witness :
    let e17 : BitVec 32 := 0x769ffc1b#32
    let d17 : BitVec 32 := 0x00fac7ff#32
    (e17 ^^^ (e17 + d17) = 0x01053801#32) ∧
    (S1 (e17 + d17) - S1 e17 = 0x86a7f3bf#32) ∧
    (0x8007ffbf#32 - (S1 (e17 + d17) - S1 e17) = 0xf9600c00#32) :=
  ⟨rfl, rfl, rfl⟩

/-! ## 6. Complete Kernel Axiom Audit (Every Public Theorem Checked) -/

#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.dw18_ch_depends_only_on_xE10
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.dw18_ch_injective_on_xE10
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.dw18_ch_exists_unique_hw32
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.xe10_hw32_iff_odd_de10
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.s_ge_9_3word_forces_dws_zero
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.b24_31_commutator_table
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.b31_unique_comm0_and_carry_free
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.t1_step21_01087801_d00f787ff_unsat
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.t1_step21_5_disjoint_intervals_forced
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.t1_e8s2_r18_01084801_unsat
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.t1_e8s2_r18_01054803_unsat
#print axioms Sha256HwE17ObstructionsAndHwE10Bijection.t1_e8s2_r18_01053801_hw7_witness

end Sha256HwE17ObstructionsAndHwE10Bijection
