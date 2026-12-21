/-
  Sha256R39Dw18ModNaf1CarryAutomatonProofs.lean
  ---------------------------------------------------------------------------
  Pure-kernel Lean 4 formalization for C2 (H269):
    Exact O(32) bit-parallel carry-automaton and O(1) algebraic preimage
    inverters for SHA-256 R=39 dW[18] across T = 0 and all 64 distinct
    mod_naf <= 1 targets ({0} union {+-2^j : 0 <= j < 32}), exact affine fiber
    cardinality 2^(32 - hw(xE10)), exact R10 dCh10 carry intersection (with
    bit-31 E8R[31] = ~E8L[31]), and constructive real-core witnesses.

  Zero imports, zero sorry/admit/native_decide/bv_decide/ofReduceBool/sorryAx,
  zero maxHeartbeats, zero custom axioms. Verified with `leap --offline --wfail lean`.

  Attribution:
    - Lamb (@lamb356): Waves 64-83 JointE8DP, eq_d27z, ctz freeze, and dW[18]
      Inverse-MITM telescope.
    - CyberAxe (@Jbenisek): start_step=13 6-stage zero-rotation closer.
    - Dariia Porechna (@dariolina, valid Yukon submission
      ef0e26f8-c821-488c-9326-8eaf0b223028): foundational SHA-256
      Double-Claw / < 2^80 collision track.
-/

namespace Sha256R39Dw18ModNaf1CarryAutomatonProofs

abbrev W32 := BitVec 32

def H32 : W32 := 0x80000000#32

def ch32 (e f g : W32) : W32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def dw18ChTerm (el10 er10 e8l : W32) : W32 :=
  ((~~~er10) &&& (e8l ^^^ H32)) - ((~~~el10) &&& e8l)

def xE10Mask (el10 er10 : W32) : W32 := el10 ^^^ er10
def pMask (el10 er10 : W32) : W32 := el10 &&& (~~~er10)
def mMask (el10 er10 : W32) : W32 := (~~~el10) &&& er10
def z31Mask (el10 er10 : W32) : W32 := ((~~~el10) &&& (~~~er10)) &&& H32
def flipMask (el10 er10 : W32) : W32 := mMask el10 er10 ||| (pMask el10 er10 &&& H32)
def s0Param (el10 er10 rBase : W32) : W32 := (0#32 - rBase) + mMask el10 er10 - z31Mask el10 er10

def t0InvCheck (el10 er10 rBase : W32) : Bool :=
  (s0Param el10 er10 rBase &&& (~~~xE10Mask el10 er10)) == 0#32

def t0InvVal (el10 er10 rBase : W32) : W32 :=
  (s0Param el10 er10 rBase ^^^ flipMask el10 er10) &&& xE10Mask el10 er10

def isModNafLe1 (d : W32) : Prop :=
  d = 0#32 ∨ ∃ j : Nat, j < 32 ∧ (d = (1#32 <<< j) ∨ d = (0#32 - (1#32 <<< j)))

/- ---------- O(32) T = 0 borrow automaton ---------- -/

def t0AutoStep (nlk nrk tk : Bool) (m : Nat) : Nat :=
  let stepOne (bw : Nat) : Nat :=
    let v0 : Int := 0 - bw
    let v1 : Int := (if nrk then 1 else 0) - (if nlk then 1 else 0) - bw
    let t : Int := if tk then 1 else 0
    let o0 := if (v0 + 4) % 2 == t then (1 <<< (if v0 < 0 then 1 else 0)) else 0
    let o1 := if (v1 + 4) % 2 == t then (1 <<< (if v1 < 0 then 1 else 0)) else 0
    o0 ||| o1
  (if (m &&& 1) != 0 then stepOne 0 else 0) |||
  (if (m &&& 2) != 0 then stepOne 1 else 0)

def t0AutoRun (nl nr tgt : W32) : Nat → Nat
  | 0 => 1
  | k + 1 => t0AutoStep (nl.getLsbD k) (nr.getLsbD k) (tgt.getLsbD k) (t0AutoRun nl nr tgt k)

def t0AutoCheck (el10 er10 rBase : W32) : Bool :=
  let nl := ~~~el10
  let nr := ~~~er10
  let tgt := 0#32 - rBase
  let m31 := t0AutoRun nl nr tgt 31
  let nl31 := nl.getLsbD 31
  let nr31 := nr.getLsbD 31
  let t31 : Int := if tgt.getLsbD 31 then 1 else 0
  let okBw (bw : Nat) : Bool :=
    ((m31 &&& (1 <<< bw)) != 0) &&
    ([false, true].any fun u =>
      let v : Int := (if nr31 && !u then 1 else 0) - (if nl31 && u then 1 else 0) - bw
      (v + 4) % 2 == t31)
  okBw 0 || okBw 1

/- ---------- O(32) 5-state mod_naf <= 1 carry/borrow automaton ---------- -/

def modNaf1Step (sb xb : Bool) (st : Nat) : Nat :=
  let s : Nat := if sb then 1 else 0
  let n0 :=
    if (st &&& 1) != 0 then
      (if (!sb || xb) then 1 else 0) |||
      (if (sb || xb) then (1 <<< (1 + s)) else 0) |||
      (if (sb || xb) then (1 <<< (3 + (1 - s))) else 0)
    else 0
  let n1 := if (st &&& 2) != 0 && (!sb || xb) then 2 else 0
  let n2 := if (st &&& 4) != 0 && (sb || xb) then (1 <<< (1 + s)) else 0
  let n3 := if (st &&& 8) != 0 && (!sb || xb) then 8 else 0
  let n4 := if (st &&& 16) != 0 && (sb || xb) then (1 <<< (3 + (1 - s))) else 0
  n0 ||| n1 ||| n2 ||| n3 ||| n4

def modNaf1Run (s0 xe10 : W32) : Nat → Nat
  | 0 => 1
  | k + 1 => modNaf1Step (s0.getLsbD k) (xe10.getLsbD k) (modNaf1Run s0 xe10 k)

def modNaf1Dp (el10 er10 rBase : W32) : Bool :=
  modNaf1Run (s0Param el10 er10 rBase) (xE10Mask el10 er10) 32 != 0

/- ---------- Fiber cardinality helpers ---------- -/

def popcntLo (m : W32) : Nat → Nat
  | 0 => 0
  | k + 1 => popcntLo m k + (if m.getLsbD k then 1 else 0)

def countFiberLo (m : W32) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let prev := countFiberLo m k
    if m.getLsbD k then prev else 2 * prev

/- ---------- Joint R10 exact-b31 masked dCh10 carry automaton ---------- -/

def r10Dch10MaskedStep (l9 r9 rb fx fv : Bool) (m : Nat) : Nat :=
  let o0 :=
    if (m &&& 1) != 0 then
      if l9 == r9 then (if rb then 1 else 0)
      else if !fx then (if !rb then 3 else 1)
      else if l9 != fv then (if !rb then 2 else 1)
      else 1
    else 0
  let o1 :=
    if (m &&& 2) != 0 then
      if l9 == r9 then (if !rb then 2 else 0)
      else if !fx then (if !rb then 2 else 3)
      else if l9 != fv then 2
      else (if !rb then 2 else 1)
    else 0
  o0 ||| o1

def r10Dch10MaskedRun (e9l e9r rem10 mask val : W32) : Nat → Nat
  | 0 => 2
  | k + 1 =>
    r10Dch10MaskedStep (e9l.getLsbD k) (e9r.getLsbD k) (rem10.getLsbD k)
      (mask.getLsbD k) (val.getLsbD k) (r10Dch10MaskedRun e9l e9r rem10 mask val k)

def r10Dch10MaskedOk (e9l e9r rem10 mask val : W32) : Bool :=
  let m31 := r10Dch10MaskedRun e9l e9r rem10 mask val 31
  let l9 := e9l.getLsbD 31
  let r9 := e9r.getLsbD 31
  let rb := rem10.getLsbD 31
  if l9 != r9 then m31 != 0
  else
    let needOdd : Nat := if l9 then 1 else 0
    let rbn : Nat := if rb then 1 else 0
    (((m31 &&& 1) != 0) && ((rbn + 1 + needOdd) % 2 == 0)) ||
    (((m31 &&& 2) != 0) && ((rbn + needOdd) % 2 == 0))

def dw18T0WithR10Dp (el10 er10 e9l e9r rBase rem10 : W32) : Bool :=
  t0InvCheck el10 er10 rBase &&
  r10Dch10MaskedOk e9l e9r rem10 (xE10Mask el10 er10) (t0InvVal el10 er10 rBase)

/- ---------- Compact private helpers (stock-Lean-4.35 safe) ---------- -/

private theorem h32_lt31 (b : Nat) (hb : b < 31) : H32.getLsbD b = false := by
  change Nat.testBit (2^31) b = false
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_div (by omega) (by decide)]
  have h1 : 31 - b = (30 - b) + 1 := by omega
  rw [h1, Nat.pow_succ]; simp

private theorem h32_31 : H32.getLsbD 31 = true := by decide

private theorem bv_not_bit (a : W32) (i : Nat) (hi : i < 32) : (~~~a).getLsbD i = !(a.getLsbD i) := by
  rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]

private theorem mod32_of_add_eq (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    (a = b) ∨ (a + 2^32 = b) → a = b % 2^32 := by
  rintro (rfl | h)
  · exact (Nat.mod_eq_of_lt hb).symm
  · rw [← h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem w32_add_neg (a : W32) : a + -a = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_neg]
  change (a.toNat + (2^32 - a.toNat) % 2^32) % 2^32 = 0
  by_cases ha : a.toNat = 0
  · simp [ha]
  · rw [Nat.mod_eq_of_lt (by have := a.isLt; omega : 2^32 - a.toNat < 2^32),
        show a.toNat + (2^32 - a.toNat) = 2^32 by have := a.isLt; omega]

private theorem w32_neg_add (a : W32) : -a + a = 0#32 := by
  rw [BitVec.add_comm, w32_add_neg]

private theorem w32_sub_eq (a b : W32) : a - b = a + -b := BitVec.sub_eq_add_neg a b

private theorem w32_rearr_sub (a b c d e : W32) :
    (a + (b + e)) - (d + (c + e)) = a + (b - c) - d := by
  simp only [w32_sub_eq, BitVec.neg_add, BitVec.add_assoc]
  have h1 : e + (-d + (-c + -e)) = -d + -c := by
    calc e + (-d + (-c + -e)) = (-d + -c) + (e + -e) := by ac_rfl
      _ = (-d + -c) + 0#32 := by rw [w32_add_neg]
      _ = -d + -c := BitVec.add_zero _
  rw [h1]; ac_rfl

private theorem w32_rearr_m (a z m1 m2 : W32) :
    a + z - m1 = (a + m2) - (m1 + m2) + z := by
  simp only [w32_sub_eq, BitVec.neg_add, BitVec.add_assoc]
  have h1 : m2 + (-m1 + (-m2 + z)) = -m1 + z := by
    calc m2 + (-m1 + (-m2 + z)) = (-m1 + z) + (m2 + -m2) := by ac_rfl
      _ = (-m1 + z) + 0#32 := by rw [w32_add_neg]
      _ = -m1 + z := BitVec.add_zero _
  rw [h1]; ac_rfl

private theorem w32_solve_iff (z m z3 r d : W32) :
    z - m + z3 + r = d ↔ z = (0#32 - r) + m - z3 + d := by
  simp only [w32_sub_eq]
  constructor
  · intro h
    have h1 := congrArg (fun w : W32 => w + (-r) + m + (-z3)) h
    have hL : z + -m + z3 + r + -r + m + -z3 = z := by
      calc z + -m + z3 + r + -r + m + -z3
          = z + ((-m + m) + ((z3 + -z3) + (r + -r))) := by ac_rfl
        _ = z := by rw [w32_neg_add, w32_add_neg, w32_add_neg]; simp
    have hR : d + -r + m + -z3 = 0#32 + -r + m + -z3 + d := by
      rw [BitVec.zero_add]; ac_rfl
    simpa [hL, hR] using h1
  · intro h
    rw [h, BitVec.zero_add]
    calc -r + m + -z3 + d + -m + z3 + r
        = d + ((-r + r) + ((m + -m) + (-z3 + z3))) := by ac_rfl
      _ = d := by rw [w32_neg_add, w32_add_neg, w32_neg_add]; simp

private theorem split_mod_pow2_succ (x k : Nat) :
    x % 2^(k + 1) = x % 2^k + (if x.testBit k then 2^k else 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
  have h1 : x % (2^k * 2) = x % 2^k + 2^k * (x / 2^k % 2) := by
    rw [Nat.mod_mul]
  rw [h1]
  have hlt : x / 2^k % 2 < 2 := Nat.mod_lt _ (by decide)
  match x / 2^k % 2, hlt with
  | 0, _ => simp
  | 1, _ => simp

private theorem nat_add_eq_or_of_and_zero (a b k : Nat)
    (h : ∀ i, i < k → (a.testBit i && b.testBit i) = false) :
    a % 2^k + b % 2^k = (a ||| b) % 2^k := by
  induction k with
  | zero => simp only [Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    rw [split_mod_pow2_succ a k, split_mod_pow2_succ b k, split_mod_pow2_succ (a ||| b) k,
        Nat.testBit_or, ← ih (fun i hi => h i (by omega))]
    have hk := h k (by omega)
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp [ha, hb] at hk ⊢ <;> omega

private theorem bitvec_or_eq_add_of_and_zero (a b : W32) (h : a &&& b = 0#32) :
    a ||| b = a + b := by
  have hnat : a.toNat + b.toNat = a.toNat ||| b.toNat := by
    have h1 := nat_add_eq_or_of_and_zero a.toNat b.toNat 32 (fun i hi => by
      have hb := congrArg (fun w : W32 => w.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
      exact hb)
    have hlt_or : a.toNat ||| b.toNat < 2^32 := by
      have := (a ||| b).isLt; rwa [BitVec.toNat_or] at this
    rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt hlt_or] at h1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, hnat]
  have hlt : a.toNat ||| b.toNat < 2^32 := by
    have := (a ||| b).isLt; rwa [BitVec.toNat_or] at this
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem z31_sub_self_and (z e : W32) (hz : ∀ b, b < 31 → z.getLsbD b = false) :
    (z ^^^ (z &&& e)) - (z &&& e) = z := by
  have hdiv : z = 0#32 ∨ z = H32 := by
    cases h31 : z.getLsbD 31
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_zero]
      by_cases hi31 : i = 31
      · subst hi31; exact h31
      · exact hz i (by omega)
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; rw [h31, h32_31]
      · rw [hz i (by omega), h32_lt31 i (by omega)]
  rcases hdiv with rfl | rfl
  · simp
  · cases he31 : e.getLsbD 31
    · have hze : H32 &&& e = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases hi31 : i = 31
        · subst hi31; rw [h32_31, he31]; rfl
        · rw [h32_lt31 i (by omega)]; rfl
      rw [hze]; decide
    · have hze : H32 &&& e = H32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and]
        by_cases hi31 : i = 31
        · subst hi31; rw [h32_31, he31]; rfl
        · rw [h32_lt31 i (by omega)]; rfl
      rw [hze]; decide

private theorem one_shift_toNat (j : Nat) (hj : j < 32) :
    (1#32 <<< j).toNat = 2^j := by
  rw [BitVec.toNat_shiftLeft]
  change (1 <<< j) % 2^32 = 2^j
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hj)

private theorem testBit_two_pow_eq (j k : Nat) : (2^j).testBit k = (j == k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : j = k
  · subst h; rw [Nat.div_self (Nat.two_pow_pos j)]; simp
  · by_cases hlt : j < k
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)]; simp [h]
    · rw [Nat.pow_div (by omega) (by decide)]
      have he : j - k = (j - k - 1) + 1 := by omega
      rw [he, Nat.pow_succ]; simp [h]

private theorem testBit_eq_of_mod_eq (a b k n : Nat) (hk : k < n) (h : a % 2^n = b % 2^n) :
    a.testBit k = b.testBit k := by
  have ht : ∀ x : Nat, (x % 2^n).testBit k = x.testBit k := fun x => by
    rw [Nat.testBit_mod_two_pow]; simp [hk]
  rw [← ht a, ← ht b, h]

private theorem mod_eq_of_testBit_lt (a b n : Nat) (h : ∀ k, k < n → a.testBit k = b.testBit k) :
    a % 2^n = b % 2^n := by
  induction n with
  | zero => simp only [Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [split_mod_pow2_succ a n, split_mod_pow2_succ b n, ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem add_pow2_tb_lt (x k i : Nat) (fl : Bool) (h : i < k) :
    (x % 2^k + (if fl then 2^k else 0)).testBit i = x.testBit i := by
  cases fl
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Nat.testBit_mod_two_pow]; simp [h]
  · simp only [↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have he : 2^k = 2^i * 2^(k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have h1 : x % 2^k + 2^k = 2^i * 2^(k - i) + x % 2^k := by rw [he, Nat.add_comm]
    rw [h1, Nat.mul_add_div (Nat.two_pow_pos i)]
    have h2 : k - i = (k - i - 1) + 1 := by omega
    rw [h2, Nat.pow_succ]
    have hmod : (2^(k - i - 1) * 2 + (x % 2^k) / 2^i) % 2 = ((x % 2^k) / 2^i) % 2 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_mod_two_pow]; simp [h]

private theorem add_pow2_tb_eq (x k : Nat) (fl : Bool) :
    (x % 2^k + (if fl then 2^k else 0)).testBit k = fl := by
  cases fl
  · simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.mod_lt x (Nat.two_pow_pos k))]
  · simp only [↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (Nat.mod_lt x (Nat.two_pow_pos k))]; simp

private theorem add_pow2_lt_succ (x k : Nat) (fl : Bool) :
    x % 2^k + (if fl then 2^k else 0) < 2^(k + 1) := by
  have := Nat.mod_lt x (Nat.two_pow_pos k)
  rw [Nat.pow_succ]; cases fl <;> simp <;> omega

private theorem add_pow2_raw_tb_lt (x k i : Nat) (fl : Bool) (h : i < k) :
    (x + (if fl then 2^k else 0)).testBit i = x.testBit i := by
  cases fl
  · simp
  · simp only [↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have he : 2^k = 2^i * 2^(k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have h1 : x + 2^k = 2^i * 2^(k - i) + x := by rw [he, Nat.add_comm]
    rw [h1, Nat.mul_add_div (Nat.two_pow_pos i)]
    have h2 : k - i = (k - i - 1) + 1 := by omega
    rw [h2, Nat.pow_succ, Nat.add_comm, Nat.add_mul_mod_self_right, ← Nat.testBit_eq_decide_div_mod_eq]

private theorem add_pow2_raw_tb_eq (x k : Nat) (hx : x < 2^k) (fl : Bool) :
    (x + (if fl then 2^k else 0)).testBit k = fl := by
  have h := add_pow2_tb_eq x k fl
  rwa [Nat.mod_eq_of_lt hx] at h

private theorem mask_bit_eq (m i : Nat) : ((m &&& (1 <<< i)) != 0) = m.testBit i := by
  have h1 : (m &&& (1 <<< i)).testBit i = m.testBit i := by
    rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, testBit_two_pow_eq]; simp
  have ho : ∀ k, k ≠ i → (m &&& (1 <<< i)).testBit k = false := fun k hk => by
    rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, testBit_two_pow_eq]; simp [Ne.symm hk]
  cases hm : m.testBit i
  · have hz : m &&& (1 <<< i) = 0 := Nat.eq_of_testBit_eq fun k => by
      by_cases hk : k = i
      · subst hk; simp [h1, hm]
      · simp [ho k hk]
    simp [hz]
  · have hne : m &&& (1 <<< i) ≠ 0 := fun hz => by
      have : (m &&& (1 <<< i)).testBit i = true := by rw [h1, hm]
      rw [hz] at this; simp at this
    simp [hne]

private def modNaf1StepB (sb xb b0 b1 b2 b3 b4 : Bool) : Nat :=
  let s : Nat := if sb then 1 else 0
  let n0 :=
    if b0 then
      (if (!sb || xb) then 1 else 0) |||
      (if (sb || xb) then (1 <<< (1 + s)) else 0) |||
      (if (sb || xb) then (1 <<< (3 + (1 - s))) else 0)
    else 0
  let n1 := if b1 && (!sb || xb) then 2 else 0
  let n2 := if b2 && (sb || xb) then (1 <<< (1 + s)) else 0
  let n3 := if b3 && (!sb || xb) then 8 else 0
  let n4 := if b4 && (sb || xb) then (1 <<< (3 + (1 - s))) else 0
  n0 ||| n1 ||| n2 ||| n3 ||| n4

private theorem modNaf1Step_eq_B (sb xb : Bool) (st : Nat) :
    modNaf1Step sb xb st =
      modNaf1StepB sb xb (st.testBit 0) (st.testBit 1) (st.testBit 2) (st.testBit 3) (st.testBit 4) := by
  unfold modNaf1Step modNaf1StepB
  have m0 : ((st &&& 1) != 0) = st.testBit 0 := mask_bit_eq st 0
  have m1 : ((st &&& 2) != 0) = st.testBit 1 := mask_bit_eq st 1
  have m2 : ((st &&& 4) != 0) = st.testBit 2 := mask_bit_eq st 2
  have m3 : ((st &&& 8) != 0) = st.testBit 3 := mask_bit_eq st 3
  have m4 : ((st &&& 16) != 0) = st.testBit 4 := mask_bit_eq st 4
  rw [m0, m1, m2, m3, m4]

private theorem modNaf1StepB_lt32 (sb xb b0 b1 b2 b3 b4 : Bool) :
    modNaf1StepB sb xb b0 b1 b2 b3 b4 < 32 := by
  cases sb <;> cases xb <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem modNaf1StepB_bit (sb xb b0 b1 b2 b3 b4 : Bool) :
    ((modNaf1StepB sb xb b0 b1 b2 b3 b4).testBit 0 = (b0 && (!sb || xb))) ∧
    ((modNaf1StepB sb xb b0 b1 b2 b3 b4).testBit 1 = ((b0 && !sb && xb) || (b1 && (!sb || xb)) || (b2 && !sb && xb))) ∧
    ((modNaf1StepB sb xb b0 b1 b2 b3 b4).testBit 2 = ((b0 && sb) || (b2 && sb))) ∧
    ((modNaf1StepB sb xb b0 b1 b2 b3 b4).testBit 3 = ((b0 && sb) || (b3 && (!sb || xb)) || (b4 && sb))) ∧
    ((modNaf1StepB sb xb b0 b1 b2 b3 b4).testBit 4 = ((b0 && !sb && xb) || (b4 && !sb && xb))) := by
  cases sb <;> cases xb <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem modNaf1Step_spec (sb xb : Bool) (st i : Nat) (hi : i < 5) :
    (modNaf1Step sb xb st).testBit i = true ↔
      match i with
      | 0 => st.testBit 0 = true ∧ (!sb || xb) = true
      | 1 => (st.testBit 0 = true ∧ sb = false ∧ xb = true) ∨
             (st.testBit 1 = true ∧ (!sb || xb) = true) ∨
             (st.testBit 2 = true ∧ sb = false ∧ xb = true)
      | 2 => (st.testBit 0 = true ∧ sb = true) ∨
             (st.testBit 2 = true ∧ sb = true)
      | 3 => (st.testBit 0 = true ∧ sb = true) ∨
             (st.testBit 3 = true ∧ (!sb || xb) = true) ∨
             (st.testBit 4 = true ∧ sb = true)
      | 4 => (st.testBit 0 = true ∧ sb = false ∧ xb = true) ∨
             (st.testBit 4 = true ∧ sb = false ∧ xb = true)
      | _ => False := by
  rw [modNaf1Step_eq_B]
  rcases modNaf1StepB_bit sb xb (st.testBit 0) (st.testBit 1) (st.testBit 2) (st.testBit 3) (st.testBit 4)
    with ⟨h0, h1, h2, h3, h4⟩
  match i, hi with
  | 0, _ =>
    change (modNaf1StepB sb xb (st.testBit 0) (st.testBit 1) (st.testBit 2) (st.testBit 3) (st.testBit 4)).testBit 0 = true ↔ _
    rw [h0]; exact Iff.of_eq (Bool.and_eq_true _ _)
  | 1, _ =>
    change (modNaf1StepB sb xb (st.testBit 0) (st.testBit 1) (st.testBit 2) (st.testBit 3) (st.testBit 4)).testBit 1 = true ↔ _
    rw [h1]
    have hq : ∀ a b c d e : Bool, ((a && !b && c) || (d && (!b || c)) || (e && !b && c)) = true ↔
        (a = true ∧ b = false ∧ c = true) ∨ (d = true ∧ (!b || c) = true) ∨ (e = true ∧ b = false ∧ c = true) :=
      fun a b c d e => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
    exact hq _ _ _ _ _
  | 2, _ =>
    change (modNaf1StepB sb xb (st.testBit 0) (st.testBit 1) (st.testBit 2) (st.testBit 3) (st.testBit 4)).testBit 2 = true ↔ _
    rw [h2]
    have hq : ∀ a b c : Bool, ((a && b) || (c && b)) = true ↔ (a = true ∧ b = true) ∨ (c = true ∧ b = true) :=
      fun a b c => by cases a <;> cases b <;> cases c <;> decide
    exact hq _ _ _
  | 3, _ =>
    change (modNaf1StepB sb xb (st.testBit 0) (st.testBit 1) (st.testBit 2) (st.testBit 3) (st.testBit 4)).testBit 3 = true ↔ _
    rw [h3]
    have hq : ∀ a b c d e : Bool, ((a && b) || (d && (!b || c)) || (e && b)) = true ↔
        (a = true ∧ b = true) ∨ (d = true ∧ (!b || c) = true) ∨ (e = true ∧ b = true) :=
      fun a b c d e => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
    exact hq _ _ _ _ _
  | 4, _ =>
    change (modNaf1StepB sb xb (st.testBit 0) (st.testBit 1) (st.testBit 2) (st.testBit 3) (st.testBit 4)).testBit 4 = true ↔ _
    rw [h4]
    have hq : ∀ a b c d : Bool, ((a && !b && c) || (d && !b && c)) = true ↔
        (a = true ∧ b = false ∧ c = true) ∨ (d = true ∧ b = false ∧ c = true) :=
      fun a b c d => by cases a <;> cases b <;> cases c <;> cases d <;> decide
    exact hq _ _ _ _

private theorem step_z_mask (xe : W32) (n : Nat) (z : Nat) (fl : Bool)
    (hzm : ∀ k, k < n → z.testBit k = true → xe.getLsbD k = true)
    (hfl : fl = true → xe.getLsbD n = true) :
    ∀ k, k < n + 1 → (z % 2^n + (if fl then 2^n else 0)).testBit k = true → xe.getLsbD k = true := by
  intro k hk hzk
  by_cases hkn : k < n
  · rw [add_pow2_tb_lt z n k fl hkn] at hzk; exact hzm k hkn hzk
  · have hk_eq : k = n := by omega
    rw [hk_eq] at hzk ⊢; rw [add_pow2_tb_eq z n fl] at hzk; exact hfl hzk

private theorem modNaf1_inv (s0 xe10 : W32) (n : Nat) :
    ((modNaf1Run s0 xe10 n).testBit 0 = true ↔
      (∀ k, k < n → s0.getLsbD k = true → xe10.getLsbD k = true)) ∧
    ((modNaf1Run s0 xe10 n).testBit 1 = true ↔
      ∃ j z : Nat, j < n ∧
        (∀ k, k < n → z.testBit k = true → xe10.getLsbD k = true) ∧
        s0.toNat % 2^n + 2^j = z % 2^n) ∧
    ((modNaf1Run s0 xe10 n).testBit 2 = true ↔
      ∃ j z : Nat, j < n ∧
        (∀ k, k < n → z.testBit k = true → xe10.getLsbD k = true) ∧
        s0.toNat % 2^n + 2^j = z % 2^n + 2^n) ∧
    ((modNaf1Run s0 xe10 n).testBit 3 = true ↔
      ∃ j z : Nat, j < n ∧
        (∀ k, k < n → z.testBit k = true → xe10.getLsbD k = true) ∧
        z % 2^n + 2^j = s0.toNat % 2^n) ∧
    ((modNaf1Run s0 xe10 n).testBit 4 = true ↔
      ∃ j z : Nat, j < n ∧
        (∀ k, k < n → z.testBit k = true → xe10.getLsbD k = true) ∧
        z % 2^n + 2^j = s0.toNat % 2^n + 2^n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro _ k hk; omega
      · intro _; simp [modNaf1Run]
    · simp only [modNaf1Run]; exact ⟨fun h => absurd h (by decide), fun ⟨_, _, hj, _, _⟩ => by omega⟩
    · simp only [modNaf1Run]; exact ⟨fun h => absurd h (by decide), fun ⟨_, _, hj, _, _⟩ => by omega⟩
    · simp only [modNaf1Run]; exact ⟨fun h => absurd h (by decide), fun ⟨_, _, hj, _, _⟩ => by omega⟩
    · simp only [modNaf1Run]; exact ⟨fun h => absurd h (by decide), fun ⟨_, _, hj, _, _⟩ => by omega⟩
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3, ih4⟩
    have hpow : 2^(n + 1) = 2^n * 2 := Nat.pow_succ 2 n
    have hsp := split_mod_pow2_succ s0.toNat n
    have hsn_tb : s0.toNat.testBit n = s0.getLsbD n := rfl
    rw [hsn_tb] at hsp
    have hslt : s0.toNat % 2^n < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have s0' := modNaf1Step_spec (s0.getLsbD n) (xe10.getLsbD n) (modNaf1Run s0 xe10 n) 0 (by decide)
    have s1' := modNaf1Step_spec (s0.getLsbD n) (xe10.getLsbD n) (modNaf1Run s0 xe10 n) 1 (by decide)
    have s2' := modNaf1Step_spec (s0.getLsbD n) (xe10.getLsbD n) (modNaf1Run s0 xe10 n) 2 (by decide)
    have s3' := modNaf1Step_spec (s0.getLsbD n) (xe10.getLsbD n) (modNaf1Run s0 xe10 n) 3 (by decide)
    have s4' := modNaf1Step_spec (s0.getLsbD n) (xe10.getLsbD n) (modNaf1Run s0 xe10 n) 4 (by decide)
    have hlow_prev : ∀ (z : Nat),
        (∀ k, k < n → z.testBit k = true → xe10.getLsbD k = true) →
        z % 2^n = s0.toNat % 2^n →
        ∀ k, k < n → s0.getLsbD k = true → xe10.getLsbD k = true := by
      intro z hzm hz k hk hsk
      have htb := testBit_eq_of_mod_eq z s0.toNat k n hk hz
      exact hzm k hk (htb.trans hsk)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- bit 0
      change (modNaf1Step _ _ _).testBit 0 = true ↔ _; rw [s0', ih0]; constructor
      · rintro ⟨hp, hc⟩ k hk hsk
        by_cases hkn : k < n
        · exact hp k hkn hsk
        · have hk_eq : k = n := by omega
          rw [hk_eq] at hsk ⊢; rw [hsk] at hc; simpa using hc
      · intro h
        refine ⟨fun k hk => h k (by omega), ?_⟩
        cases hs : s0.getLsbD n
        · rfl
        · simp [h n (by omega) hs]
    · -- bit 1: s0 % 2^(n+1) + 2^j = z % 2^(n+1)
      change (modNaf1Step _ _ _).testBit 1 = true ↔ _; rw [s1', ih0, ih1, ih2]; constructor
      · rintro (⟨hp, hs, hx⟩ | ⟨⟨j, z, hj, hzm, heq⟩, hc⟩ | ⟨⟨j, z, hj, hzm, heq⟩, hs, hx⟩)
        · refine ⟨n, s0.toNat % 2^n + 2^n, by omega,
            step_z_mask xe10 n s0.toNat true (fun k hk hzk => hp k hk hzk) (fun _ => hx), ?_⟩
          have hltz : s0.toNat % 2^n + 2^n < 2^(n + 1) := by have := add_pow2_lt_succ s0.toNat n true; simpa using this
          rw [Nat.mod_eq_of_lt hltz, hsp, hs]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        · refine ⟨j, z % 2^n + (if s0.getLsbD n then 2^n else 0), by omega,
            step_z_mask xe10 n z (s0.getLsbD n) hzm (fun hs => by simp [hs] at hc; exact hc), ?_⟩
          have hltz : z % 2^n + (if s0.getLsbD n then 2^n else 0) < 2^(n + 1) := add_pow2_lt_succ z n (s0.getLsbD n)
          rw [Nat.mod_eq_of_lt hltz, hsp]
          cases hs : s0.getLsbD n <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
        · refine ⟨j, z % 2^n + 2^n, by omega,
            by simpa using step_z_mask xe10 n z true hzm (fun _ => hx), ?_⟩
          have hltz : z % 2^n + 2^n < 2^(n + 1) := by have := add_pow2_lt_succ z n true; simpa using this
          rw [Nat.mod_eq_of_lt hltz, hsp, hs]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      · rintro ⟨j, z, hj, hzm, heq⟩
        have hzsp := split_mod_pow2_succ z n
        have hzlt : z % 2^n < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
        by_cases hjn : j = n
        · left; rw [hjn] at heq
          have hsn : s0.getLsbD n = false := by
            cases hs : s0.getLsbD n
            · rfl
            · cases hz : z.testBit n <;> simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq <;> omega
          have hzn : z.testBit n = true := by
            cases hz : z.testBit n
            · simp only [hsn, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq; omega
            · rfl
          have hzeq : z % 2^n = s0.toNat % 2^n := by
            simp only [hsn, hzn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq; omega
          exact ⟨hlow_prev z (fun k hk => hzm k (by omega)) hzeq, hsn, hzm n (by omega) hzn⟩
        · have hjlt : j < n := by omega
          have h2j : 2^j < 2^n := Nat.pow_lt_pow_right (by decide : 1 < 2) hjlt
          by_cases hno : s0.toNat % 2^n + 2^j < 2^n
          · right; left
            have hsame : s0.getLsbD n = z.testBit n := by
              rw [hsp, hzsp] at heq
              cases hs : s0.getLsbD n <;> cases hz : z.testBit n
              · rfl
              · simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq; omega
              · simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
                exact absurd (heq ▸ hzlt) (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
              · rfl
            have heq' : s0.toNat % 2^n + 2^j = z % 2^n := by
              rw [hsp, hzsp, hsame] at heq
              cases hz : z.testBit n <;> simp only [hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq <;> omega
            refine ⟨⟨j, z, hjlt, fun k hk => hzm k (by omega), heq'⟩, ?_⟩
            cases hs : s0.getLsbD n
            · rfl
            · rw [hs] at hsame; simp [hzm n (by omega) hsame.symm]
          · right; right
            have hsn : s0.getLsbD n = false := by
              have hz_lt2 : z % 2^(n+1) < 2^(n+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
              rw [hsp, hzsp] at heq
              cases hs : s0.getLsbD n
              · rfl
              · cases hz : z.testBit n <;> simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq hzsp hpow ⊢ <;> omega
            have hzn : z.testBit n = true := by
              cases hz : z.testBit n <;> simp only [hsn, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq ⊢ <;> (try rfl) <;> omega
            exact ⟨⟨j, z, hjlt, fun k hk => hzm k (by omega),
                    by simp only [hsn, hzn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq; omega⟩, hsn, hzm n (by omega) hzn⟩
    · -- bit 2: s0 % 2^(n+1) + 2^j = z % 2^(n+1) + 2^(n+1)
      change (modNaf1Step _ _ _).testBit 2 = true ↔ _; rw [s2', ih0, ih2]; constructor
      · rintro (⟨hp, hs⟩ | ⟨⟨j, z, hj, hzm, heq⟩, hs⟩)
        · refine ⟨n, s0.toNat % 2^n, by omega,
            by simpa using step_z_mask xe10 n s0.toNat false (fun k hk hzk => hp k hk hzk) (by simp), ?_⟩
          have hltz : s0.toNat % 2^n < 2^(n + 1) := by simpa using add_pow2_lt_succ s0.toNat n false
          rw [Nat.mod_eq_of_lt hltz, hsp, hs, hpow]
          simp only [↓reduceIte]; omega
        · refine ⟨j, z % 2^n, by omega,
            by simpa using step_z_mask xe10 n z false hzm (by simp), ?_⟩
          have hltz : z % 2^n < 2^(n + 1) := by simpa using add_pow2_lt_succ z n false
          rw [Nat.mod_eq_of_lt hltz, hsp, hs, hpow]
          simp only [↓reduceIte]; omega
      · rintro ⟨j, z, hj, hzm, heq⟩
        have hzsp := split_mod_pow2_succ z n
        have hzlt : z % 2^n < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
        have h2j : 2^j ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hsn : s0.getLsbD n = true := by
          cases hs : s0.getLsbD n <;> cases hz : z.testBit n <;> simp only [hs, hz, hpow, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq ⊢ <;> (try rfl) <;> omega
        have hzn : z.testBit n = false := by
          cases hz : z.testBit n <;> simp only [hsn, hz, hpow, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq ⊢ <;> (try rfl) <;> omega
        by_cases hjn : j = n
        · left; rw [hjn] at heq
          have hzeq : z % 2^n = s0.toNat % 2^n := by simp only [hsn, hzn, hpow, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq; omega
          exact ⟨hlow_prev z (fun k hk => hzm k (by omega)) hzeq, hsn⟩
        · right
          exact ⟨⟨j, z, by omega, fun k hk => hzm k (by omega),
                  by simp only [hsn, hzn, hpow, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq; omega⟩, hsn⟩
    · -- bit 3: z % 2^(n+1) + 2^j = s0 % 2^(n+1)
      change (modNaf1Step _ _ _).testBit 3 = true ↔ _; rw [s3', ih0, ih3, ih4]; constructor
      · rintro (⟨hp, hs⟩ | ⟨⟨j, z, hj, hzm, heq⟩, hc⟩ | ⟨⟨j, z, hj, hzm, heq⟩, hs⟩)
        · refine ⟨n, s0.toNat % 2^n, by omega,
            by simpa using step_z_mask xe10 n s0.toNat false hp (by simp), ?_⟩
          have hltz : s0.toNat % 2^n < 2^(n + 1) := by simpa using add_pow2_lt_succ s0.toNat n false
          rw [Nat.mod_eq_of_lt hltz, hsp, hs]
          simp only [↓reduceIte]
        · refine ⟨j, z % 2^n + (if s0.getLsbD n then 2^n else 0), by omega,
            step_z_mask xe10 n z (s0.getLsbD n) hzm (fun hs => by simp [hs] at hc; exact hc), ?_⟩
          have hltz : z % 2^n + (if s0.getLsbD n then 2^n else 0) < 2^(n + 1) := add_pow2_lt_succ z n (s0.getLsbD n)
          rw [Nat.mod_eq_of_lt hltz, hsp]
          cases hs : s0.getLsbD n <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
        · refine ⟨j, z % 2^n, by omega,
            by simpa using step_z_mask xe10 n z false hzm (by simp), ?_⟩
          have hltz : z % 2^n < 2^(n + 1) := by simpa using add_pow2_lt_succ z n false
          rw [Nat.mod_eq_of_lt hltz, hsp, hs]
          simp only [↓reduceIte]; omega
      · rintro ⟨j, z, hj, hzm, heq⟩
        have hzsp := split_mod_pow2_succ z n
        have hzlt : z % 2^n < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
        by_cases hjn : j = n
        · left; rw [hjn] at heq
          have hsn : s0.getLsbD n = true := by
            rw [hsp, hzsp] at heq
            cases hs : s0.getLsbD n
            · cases hz : z.testBit n <;> simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq ⊢ <;> omega
            · rfl
          have hzn : z.testBit n = false := by
            cases hz : z.testBit n <;> simp only [hsn, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq ⊢ <;> (try rfl) <;> omega
          have hzeq : z % 2^n = s0.toNat % 2^n := by simp only [hsn, hzn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq; omega
          exact ⟨hlow_prev z (fun k hk => hzm k (by omega)) hzeq, hsn⟩
        · have hjlt : j < n := by omega
          have h2j : 2^j < 2^n := Nat.pow_lt_pow_right (by decide : 1 < 2) hjlt
          by_cases hno : z % 2^n + 2^j < 2^n
          · right; left
            have hsame : s0.getLsbD n = z.testBit n := by
              rw [hsp, hzsp] at heq
              cases hs : s0.getLsbD n <;> cases hz : z.testBit n
              · rfl
              · simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
                exact absurd (heq ▸ hslt) (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
              · simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq; omega
              · rfl
            have heq' : z % 2^n + 2^j = s0.toNat % 2^n := by
              rw [hsp, hzsp, hsame] at heq
              cases hz : z.testBit n <;> simp only [hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq <;> omega
            refine ⟨⟨j, z, hjlt, fun k hk => hzm k (by omega), heq'⟩, ?_⟩
            cases hs : s0.getLsbD n
            · rfl
            · rw [hs] at hsame; simp [hzm n (by omega) hsame.symm]
          · right; right
            have hsn : s0.getLsbD n = true := by
              rw [hsp, hzsp] at heq
              cases hs : s0.getLsbD n
              · cases hz : z.testBit n <;> simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq ⊢ <;> omega
              · rfl
            have hzn : z.testBit n = false := by
              cases hz : z.testBit n <;> simp only [hsn, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq ⊢ <;> (try rfl) <;> omega
            exact ⟨⟨j, z, hjlt, fun k hk => hzm k (by omega),
                    by simp only [hsn, hzn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq; omega⟩, hsn⟩
    · -- bit 4: z % 2^(n+1) + 2^j = s0 % 2^(n+1) + 2^(n+1)
      change (modNaf1Step _ _ _).testBit 4 = true ↔ _; rw [s4', ih0, ih4]; constructor
      · rintro (⟨hp, hs, hx⟩ | ⟨⟨j, z, hj, hzm, heq⟩, hs, hx⟩)
        · refine ⟨n, s0.toNat % 2^n + 2^n, by omega,
            by simpa using step_z_mask xe10 n s0.toNat true hp (fun _ => hx), ?_⟩
          rw [Nat.mod_eq_of_lt (show s0.toNat % 2^n + 2^n < 2^(n + 1) by rw [hpow]; omega), hsp, hs, hpow]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        · refine ⟨j, z % 2^n + 2^n, by omega,
            by simpa using step_z_mask xe10 n z true hzm (fun _ => hx), ?_⟩
          rw [Nat.mod_eq_of_lt (show z % 2^n + 2^n < 2^(n + 1) by have := Nat.mod_lt z (Nat.two_pow_pos n); rw [hpow]; omega), hsp, hs, hpow]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      · rintro ⟨j, z, hj, hzm, heq⟩
        have hzsp := split_mod_pow2_succ z n
        have hzlt : z % 2^n < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
        have h2j : 2^j ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hsn : s0.getLsbD n = false := by
          cases hs : s0.getLsbD n <;> cases hz : z.testBit n <;> simp only [hs, hz, hpow, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq ⊢ <;> (try rfl) <;> omega
        have hzn : z.testBit n = true := by
          cases hz : z.testBit n <;> simp only [hsn, hz, hpow, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq ⊢ <;> (try rfl) <;> omega
        by_cases hjn : j = n
        · left; rw [hjn] at heq
          have hzeq : z % 2^n = s0.toNat % 2^n := by simp only [hsn, hzn, hpow, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq; omega
          exact ⟨hlow_prev z (fun k hk => hzm k (by omega)) hzeq, hsn, hzm n (by omega) hzn⟩
        · right
          exact ⟨⟨j, z, by omega, fun k hk => hzm k (by omega),
                  by simp only [hsn, hzn, hpow, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsp hzsp heq; omega⟩, hsn, hzm n (by omega) hzn⟩

/- ==========================================================================
   THEOREM 1: Exact affine rewrite of dw18ChTerm across ALL 32 bits
   ========================================================================== -/
/--
Exact 32-bit algebraic rewrite of `dw18ChTerm(E10L, E10R, E8L)` with zero
bit-31 exception:
`((~E10R) & (E8L ^ H32)) - ((~E10L) & E8L) = ((E8L ^ flip) & xE10) - M + Z31`.

Practical Use: Collapses SHA-256 R=39 Round-11 `dW[18]` inversion into a
3-instruction affine bijection on `xE10 = E10L ^^^ E10R`.
-/
theorem dw18_ch_term_affine_rewrite (el10 er10 e8l : W32) :
    dw18ChTerm el10 er10 e8l =
      ((e8l ^^^ flipMask el10 er10) &&& xE10Mask el10 er10) - mMask el10 er10 + z31Mask el10 er10 := by
  let p := pMask el10 er10
  let m := mMask el10 er10
  let z31 := z31Mask el10 er10
  let c := (~~~el10) &&& (~~~er10) &&& (~~~H32)
  have hbit : ∀ i, i < 32 → (H32.getLsbD i = if i = 31 then true else false) := fun i hi => by
    by_cases h : i = 31
    · subst i; simp [h32_31]
    · simp [h, h32_lt31 i (by omega)]
  have hbL : ∀ a b e h : Bool, ((!b && (e ^^ h)) = ((a && !b && (e ^^ h)) || (((!a && !b && h) ^^ ((!a && !b && h) && e)) || (!a && !b && !h && e)))) :=
    fun a b e h => by cases a <;> cases b <;> cases e <;> cases h <;> decide
  have hbL0 : ∀ a b e h : Bool, ((a && !b && (e ^^ h)) && (((!a && !b && h) ^^ ((!a && !b && h) && e)) || (!a && !b && !h && e))) = false :=
    fun a b e h => by cases a <;> cases b <;> cases e <;> cases h <;> decide
  have hbL1 : ∀ a b e h : Bool, (((!a && !b && h) ^^ ((!a && !b && h) && e)) && (!a && !b && !h && e)) = false :=
    fun a b e h => by cases a <;> cases b <;> cases e <;> cases h <;> decide
  have hbR : ∀ a b e h : Bool, ((!a && e) = ((!a && b && e) || ((!a && !b && h && e) || (!a && !b && !h && e)))) :=
    fun a b e h => by cases a <;> cases b <;> cases e <;> cases h <;> decide
  have hbR0 : ∀ a b e h : Bool, ((!a && b && e) && ((!a && !b && h && e) || (!a && !b && !h && e))) = false :=
    fun a b e h => by cases a <;> cases b <;> cases e <;> cases h <;> decide
  have hbR1 : ∀ a b e h : Bool, ((!a && !b && h && e) && (!a && !b && !h && e)) = false :=
    fun a b e h => by cases a <;> cases b <;> cases e <;> cases h <;> decide
  have hpm : ∀ a b e h : Bool, ((a && !b && (e ^^ h)) || (!a && b && !e)) = ((e ^^ ((!a && b) || (a && !b && h))) && (a ^^ b)) :=
    fun a b e h => by cases a <;> cases b <;> cases e <;> cases h <;> decide
  have hpm0 : ∀ a b e h : Bool, ((a && !b && (e ^^ h)) && (!a && b && !e)) = false :=
    fun a b e h => by cases a <;> cases b <;> cases e <;> cases h <;> decide
  have hL_add : (~~~er10) &&& (e8l ^^^ H32) = (p &&& (e8l ^^^ H32)) + ((z31 ^^^ (z31 &&& e8l)) + (c &&& e8l)) := by
    rw [← bitvec_or_eq_add_of_and_zero (z31 ^^^ (z31 &&& e8l)) (c &&& e8l), ← bitvec_or_eq_add_of_and_zero]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [p, z31, c, pMask, z31Mask, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, bv_not_bit _ i hi]
      exact hbL (el10.getLsbD i) (er10.getLsbD i) (e8l.getLsbD i) (H32.getLsbD i)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [p, z31, c, pMask, z31Mask, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, bv_not_bit _ i hi, BitVec.getLsbD_zero]
      exact hbL0 (el10.getLsbD i) (er10.getLsbD i) (e8l.getLsbD i) (H32.getLsbD i)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [z31, c, z31Mask, BitVec.getLsbD_and, BitVec.getLsbD_xor, bv_not_bit _ i hi, BitVec.getLsbD_zero]
      exact hbL1 (el10.getLsbD i) (er10.getLsbD i) (e8l.getLsbD i) (H32.getLsbD i)
  have hR_add : (~~~el10) &&& e8l = (m &&& e8l) + ((z31 &&& e8l) + (c &&& e8l)) := by
    rw [← bitvec_or_eq_add_of_and_zero (z31 &&& e8l) (c &&& e8l), ← bitvec_or_eq_add_of_and_zero]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [m, z31, c, mMask, z31Mask, BitVec.getLsbD_and, BitVec.getLsbD_or, bv_not_bit _ i hi]
      exact hbR (el10.getLsbD i) (er10.getLsbD i) (e8l.getLsbD i) (H32.getLsbD i)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [m, z31, c, mMask, z31Mask, BitVec.getLsbD_and, BitVec.getLsbD_or, bv_not_bit _ i hi, BitVec.getLsbD_zero]
      exact hbR0 (el10.getLsbD i) (er10.getLsbD i) (e8l.getLsbD i) (H32.getLsbD i)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [z31, c, z31Mask, BitVec.getLsbD_and, bv_not_bit _ i hi, BitVec.getLsbD_zero]
      exact hbR1 (el10.getLsbD i) (er10.getLsbD i) (e8l.getLsbD i) (H32.getLsbD i)
  have hz31 : (z31 ^^^ (z31 &&& e8l)) - (z31 &&& e8l) = z31 :=
    z31_sub_self_and z31 e8l (fun b hb => by simp [z31, z31Mask, h32_lt31 b hb])
  have hm_split : m = (m &&& e8l) + (m &&& (~~~e8l)) := by
    rw [← bitvec_or_eq_add_of_and_zero]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, bv_not_bit _ i hi]
      cases m.getLsbD i <;> cases e8l.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, bv_not_bit _ i hi, BitVec.getLsbD_zero]
      cases m.getLsbD i <;> cases e8l.getLsbD i <;> rfl
  have hpm_add : (p &&& (e8l ^^^ H32)) + (m &&& (~~~e8l)) = (e8l ^^^ flipMask el10 er10) &&& xE10Mask el10 er10 := by
    rw [← bitvec_or_eq_add_of_and_zero]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [p, m, pMask, mMask, flipMask, xE10Mask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, bv_not_bit _ i hi]
      exact hpm (el10.getLsbD i) (er10.getLsbD i) (e8l.getLsbD i) (H32.getLsbD i)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [p, m, pMask, mMask, BitVec.getLsbD_and, BitVec.getLsbD_xor, bv_not_bit _ i hi, BitVec.getLsbD_zero]
      exact hpm0 (el10.getLsbD i) (er10.getLsbD i) (e8l.getLsbD i) (H32.getLsbD i)
  rw [dw18ChTerm, hL_add, hR_add, w32_rearr_sub, hz31,
      w32_rearr_m (p &&& (e8l ^^^ H32)) z31 (m &&& e8l) (m &&& (~~~e8l)), ← hm_split, hpm_add]

#print axioms dw18_ch_term_affine_rewrite

/- ==========================================================================
   THEOREM 2: Exact equivalence dw18ChTerm + rBase = d <-> z = s0 + d
   ========================================================================== -/
/--
For every target `d : W32`, `dw18ChTerm(E10L, E10R, E8L) + rBase = d` holds
iff `((E8L ^ flip) & xE10) = s0Param(E10L, E10R, rBase) + d`.

Practical Use: Unifies `T = 0` and all `mod_naf <= 1` targets as masked
sub-word membership of `s0 + d` inside `xE10`.
-/
theorem dw18_target_iff_masked_s0 (el10 er10 rBase e8l d : W32) :
    dw18ChTerm el10 er10 e8l + rBase = d ↔
      ((e8l ^^^ flipMask el10 er10) &&& xE10Mask el10 er10) = s0Param el10 er10 rBase + d := by
  rw [dw18_ch_term_affine_rewrite]; exact w32_solve_iff _ _ _ _ _

#print axioms dw18_target_iff_masked_s0

/- ==========================================================================
   THEOREM 3: Soundness & completeness of O(1) dw18_exact_t0_inv
   ========================================================================== -/
/--
There exists `E8L : W32` with `dw18ChTerm(E10L, E10R, E8L) + rBase = 0` iff
`t0InvCheck(E10L, E10R, rBase) = true`.

Practical Use: Certifies the 3-instruction `O(1)` (`~1.8 ns`) exact `T = 0`
inverter `dw18_exact_t0_inv` in `src/dw18_modnaf1_inv.h`.
-/
theorem dw18_exact_t0_inv_iff (el10 er10 rBase : W32) :
    (∃ e8l : W32, dw18ChTerm el10 er10 e8l + rBase = 0#32) ↔
      t0InvCheck el10 er10 rBase = true := by
  unfold t0InvCheck; rw [beq_iff_eq]; constructor
  · rintro ⟨e8l, h⟩
    rw [dw18_target_iff_masked_s0, BitVec.add_zero] at h; rw [← h]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    cases (xE10Mask el10 er10).getLsbD k <;> simp
  · intro h
    refine ⟨s0Param el10 er10 rBase ^^^ flipMask el10 er10, ?_⟩
    rw [dw18_target_iff_masked_s0, BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hb := congrArg (fun w : W32 => w.getLsbD k) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hk] at hb ⊢
    have _ := hb
    have hx := (xE10Mask el10 er10).getLsbD k; cases hx' : (xE10Mask el10 er10).getLsbD k <;> cases hs' : (s0Param el10 er10 rBase).getLsbD k <;> cases hf' : (flipMask el10 er10).getLsbD k <;> simp_all

#print axioms dw18_exact_t0_inv_iff

/- ==========================================================================
   THEOREM 4: Exact affine fiber characterization for T = 0
   ========================================================================== -/
/--
Whenever `t0InvCheck(E10L, E10R, rBase) = true`, every `E8L : W32` satisfies
`dw18ChTerm(E10L, E10R, E8L) + rBase = 0` iff `(E8L & xE10) = t0InvVal`.

Practical Use: Justifies passing `(fixed_mask = xE10, fixed_val = t0InvVal)`
directly into downstream `R10` / `JointE8DP` filters with zero lost solutions.
-/
theorem dw18_exact_t0_inv_fiber_exact (el10 er10 rBase e8l : W32)
    (hsat : t0InvCheck el10 er10 rBase = true) :
    dw18ChTerm el10 er10 e8l + rBase = 0#32 ↔
      (e8l &&& xE10Mask el10 er10) = t0InvVal el10 er10 rBase := by
  have hz : s0Param el10 er10 rBase &&& (~~~xE10Mask el10 er10) = 0#32 := by
    simpa [t0InvCheck] using hsat
  rw [dw18_target_iff_masked_s0, BitVec.add_zero]; unfold t0InvVal; constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hb := congrArg (fun w : W32 => w.getLsbD k) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hb ⊢
    cases hx' : (xE10Mask el10 er10).getLsbD k <;> cases he' : e8l.getLsbD k <;> cases hf' : (flipMask el10 er10).getLsbD k <;> cases hs' : (s0Param el10 er10 rBase).getLsbD k <;> simp_all
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hb := congrArg (fun w : W32 => w.getLsbD k) h
    have hzk := congrArg (fun w : W32 => w.getLsbD k) hz
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk] at hb hzk ⊢
    cases hx' : (xE10Mask el10 er10).getLsbD k <;> cases he' : e8l.getLsbD k <;> cases hf' : (flipMask el10 er10).getLsbD k <;> cases hs' : (s0Param el10 er10 rBase).getLsbD k <;> simp_all

#print axioms dw18_exact_t0_inv_fiber_exact

/- ==========================================================================
   THEOREM 5: Exact affine fiber cardinality 2^(32 - hw(xE10))
   ========================================================================== -/
/--
For every mask `m : W32`, `countFiberLo m 32 = 2^(32 - popcntLo m 32)`, and
whenever `(v & ~m) = 0` there is an explicit bijection between
`[0, 2^(32 - popcntLo m 32))` and `{e8l : W32 | (e8l & m) = v}`.

Practical Use: Proves the exact constant fiber multiplicity `2^(32 - hw(xE10))`
returned by `dw18_exact_t0_inv` and `dw18i_fiber_card`.
-/
theorem dw18_exact_t0_fiber_card_eq (m v : W32) (hv : v &&& (~~~m) = 0#32) :
    countFiberLo m 32 = 2^(32 - popcntLo m 32) ∧
    ∃ f : Nat → W32,
      (∀ i, i < 2^(32 - popcntLo m 32) → (f i &&& m) = v) ∧
      (∀ i j, i < 2^(32 - popcntLo m 32) → j < 2^(32 - popcntLo m 32) → f i = f j → i = j) ∧
      (∀ e8l : W32, (e8l &&& m) = v → ∃ i, i < 2^(32 - popcntLo m 32) ∧ f i = e8l) := by
  have hpop_le : ∀ k, popcntLo m k ≤ k := by
    intro k; induction k with
    | zero => simp [popcntLo]
    | succ k ih => unfold popcntLo; cases m.getLsbD k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hcnt : ∀ k, countFiberLo m k = 2^(k - popcntLo m k) := by
    intro k; induction k with
    | zero => simp [countFiberLo, popcntLo]
    | succ k ih =>
      have := hpop_le k; unfold countFiberLo popcntLo
      cases m.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [ih, show k + 1 - popcntLo m k = (k - popcntLo m k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      · simp only [↓reduceIte]; rw [ih]; congr 1; omega
  have hbij : ∀ k : Nat, ∃ g : Nat → Nat,
      (∀ i, i < 2^(k - popcntLo m k) →
        g i < 2^k ∧ (∀ b, b < k → m.getLsbD b = true → (g i).testBit b = v.getLsbD b)) ∧
      (∀ i j, i < 2^(k - popcntLo m k) → j < 2^(k - popcntLo m k) → g i = g j → i = j) ∧
      (∀ x, x < 2^k → (∀ b, b < k → m.getLsbD b = true → x.testBit b = v.getLsbD b) →
        ∃ i, i < 2^(k - popcntLo m k) ∧ g i = x) := by
    intro k; induction k with
    | zero => exact ⟨fun _ => 0, fun i hi => by simp only [popcntLo, Nat.sub_zero, Nat.pow_zero] at hi; exact ⟨by change 0 < 1; decide, fun b hb => by omega⟩,
                     fun i j hi hj _ => by simp [popcntLo] at hi hj; omega,
                     fun x hx _ => ⟨0, by show 0 < 1; decide, by dsimp; simp only [Nat.pow_zero] at hx; omega⟩⟩
    | succ k ih =>
      rcases ih with ⟨g, hg_ok, hg_inj, hg_surj⟩
      have hle := hpop_le k
      have hpow : 2^(k + 1) = 2^k * 2 := Nat.pow_succ 2 k
      unfold popcntLo
      cases hm : m.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [show k + 1 - popcntLo m k = (k - popcntLo m k) + 1 by omega, Nat.pow_succ]
        let g' (i : Nat) : Nat := g (i / 2) + (if decide (i % 2 = 1) then 2^k else 0)
        refine ⟨g', ?_, ?_, ?_⟩
        · intro i hi
          have hq : i / 2 < 2^(k - popcntLo m k) := by omega
          rcases hg_ok (i / 2) hq with ⟨hglt, hgbit⟩
          refine ⟨by dsimp [g']; rw [hpow]; cases decide (i % 2 = 1) <;> simp <;> omega, ?_⟩
          intro b hb hmb
          have hbn : b < k := by
            by_cases hg : b < k
            · exact hg
            · have hb_eq : b = k := by omega
              rw [hb_eq, hm] at hmb; cases hmb
          have htb : (g' i).testBit b = (g (i / 2)).testBit b :=
            add_pow2_raw_tb_lt (g (i / 2)) k b (decide (i % 2 = 1)) hbn
          rw [htb]; exact hgbit b hbn hmb
        · intro i j hi hj heq
          have hqi : i / 2 < 2^(k - popcntLo m k) := by omega
          have hqj : j / 2 < 2^(k - popcntLo m k) := by omega
          have hli := (hg_ok (i / 2) hqi).1; have hlj := (hg_ok (j / 2) hqj).1
          dsimp [g'] at heq
          have hmod : i % 2 = j % 2 := by
            by_cases oi : i % 2 = 1 <;> by_cases oj : j % 2 = 1 <;> simp [oi, oj] at heq <;> omega
          have hgeq : g (i / 2) = g (j / 2) := by
            by_cases oi : i % 2 = 1 <;> by_cases oj : j % 2 = 1 <;> simp [oi, oj] at heq <;> omega
          have := hg_inj (i / 2) (j / 2) hqi hqj hgeq; omega
        · intro x hx hxb
          rcases hg_surj (x % 2^k) (Nat.mod_lt x (Nat.two_pow_pos k)) (fun b hb hmb => by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]; exact hxb b (by omega) hmb) with ⟨i, hi, hgi⟩
          have hbit := split_mod_pow2_succ x k; rw [Nat.mod_eq_of_lt hx] at hbit
          refine ⟨2 * i + (if x.testBit k then 1 else 0), by cases x.testBit k <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega, ?_⟩
          dsimp [g']; cases hx_k : x.testBit k <;> simp only [hx_k, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbit ⊢
          · rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega, hgi]; simp only [show ¬(0 = 1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hbit.symm
          · rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega, hgi]; simp only [decide_true, ↓reduceIte]; exact hbit.symm
      · simp only [↓reduceIte]
        rw [show k + 1 - (popcntLo m k + 1) = k - popcntLo m k by omega]
        let g' (i : Nat) : Nat := g i + (if v.getLsbD k then 2^k else 0)
        refine ⟨g', ?_, ?_, ?_⟩
        · intro i hi
          rcases hg_ok i hi with ⟨hglt, hgbit⟩
          refine ⟨by dsimp [g']; rw [hpow]; cases v.getLsbD k <;> simp <;> omega, ?_⟩
          intro b hb hmb
          by_cases hbk : b = k
          · subst hbk; exact add_pow2_raw_tb_eq (g i) b hglt (v.getLsbD b)
          · rw [add_pow2_raw_tb_lt (g i) k b (v.getLsbD k) (by omega)]; exact hgbit b (by omega) hmb
        · intro i j hi hj heq; dsimp [g'] at heq
          exact hg_inj i j hi hj (by cases v.getLsbD k <;> simp at heq <;> omega)
        · intro x hx hxb
          rcases hg_surj (x % 2^k) (Nat.mod_lt x (Nat.two_pow_pos k)) (fun b hb hmb => by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]; exact hxb b (by omega) hmb) with ⟨i, hi, hgi⟩
          have hbit := split_mod_pow2_succ x k; rw [Nat.mod_eq_of_lt hx, hxb k (by omega) hm] at hbit
          exact ⟨i, hi, by dsimp [g']; rw [hgi]; exact hbit.symm⟩
  refine ⟨hcnt 32, ?_⟩
  rcases hbij 32 with ⟨g, hg_ok, hg_inj, hg_surj⟩
  refine ⟨fun i => BitVec.ofNat 32 (g i), ?_, ?_, ?_⟩
  · intro i hi; apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hvb := congrArg (fun w : W32 => w.getLsbD b) hv
    simp only [BitVec.getLsbD_and, bv_not_bit _ b hb,
               BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and] at hvb ⊢
    cases hmb : m.getLsbD b
    · cases hv2 : v.getLsbD b <;> simp_all
    · simp [(hg_ok i hi).2 b hb hmb]
  · intro i j hi hj heq
    have hn := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hn
    rw [Nat.mod_eq_of_lt (hg_ok i hi).1, Nat.mod_eq_of_lt (hg_ok j hj).1] at hn
    exact hg_inj i j hi hj hn
  · intro e8l he8l
    rcases hg_surj e8l.toNat e8l.isLt (fun b _ hmb => by
      have hb := congrArg (fun w : W32 => w.getLsbD b) he8l
      simp only [BitVec.getLsbD_and, hmb, Bool.and_true] at hb
      exact hb) with ⟨i, hi, hgi⟩
    exact ⟨i, hi, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hgi, Nat.mod_eq_of_lt e8l.isLt])⟩

#print axioms dw18_exact_t0_fiber_card_eq

/- ==========================================================================
   THEOREM 6: Direct O(32) 2-state borrow automaton soundness & completeness
   ========================================================================== -/
/--
The direct `O(32)` 2-state borrow automaton `t0AutoCheck` returns `true` iff
there exists `E8L : W32` with `dw18ChTerm(E10L, E10R, E8L) + rBase = 0`.

Practical Use: Certifies that `dw18_exact_t0_inv_auto` and the `O(1)`
closed-form `dw18_exact_t0_inv` decide the exact same language.
-/
theorem dw18_exact_t0_inv_auto_iff (el10 er10 rBase : W32) :
    t0AutoCheck el10 er10 rBase = true ↔
      ∃ e8l : W32, dw18ChTerm el10 er10 e8l + rBase = 0#32 := by
  let nl := ~~~el10
  let nr := ~~~er10
  let tgt := 0#32 - rBase
  have hstep : ∀ st : Nat, ∀ nlk nrk tk : Bool, ∀ bw' : Nat, bw' < 2 →
      ((t0AutoStep nlk nrk tk st).testBit bw' = true ↔
        ∃ pbw : Nat, pbw < 2 ∧ st.testBit pbw = true ∧
          ∃ u : Bool,
            let v : Int := (if nrk && u then 1 else 0) - (if nlk && u then 1 else 0) - pbw
            (v + 4) % 2 = (if tk then 1 else 0) ∧
            (if v < 0 then 1 else 0) = bw') := fun st nlk nrk tk bw' hbw' => by
    have hm0 : ((st &&& 1) != 0) = st.testBit 0 := mask_bit_eq st 0
    have hm1 : ((st &&& 2) != 0) = st.testBit 1 := mask_bit_eq st 1
    let fB (b0 b1 : Bool) : Nat :=
      (if b0 then
        (let v0 : Int := 0; let v1 : Int := (if nrk then 1 else 0) - (if nlk then 1 else 0);
         let t : Int := if tk then 1 else 0;
         (if (v0 + 4) % 2 == t then 1 <<< (if v0 < 0 then 1 else 0) else 0) |||
         (if (v1 + 4) % 2 == t then 1 <<< (if v1 < 0 then 1 else 0) else 0)) else 0) |||
      (if b1 then
        (let v0 : Int := -1; let v1 : Int := (if nrk then 1 else 0) - (if nlk then 1 else 0) - 1;
         let t : Int := if tk then 1 else 0;
         (if (v0 + 4) % 2 == t then 1 <<< (if v0 < 0 then 1 else 0) else 0) |||
         (if (v1 + 4) % 2 == t then 1 <<< (if v1 < 0 then 1 else 0) else 0)) else 0)
    have hB : ∀ b0 b1 : Bool, (fB b0 b1).testBit bw' = true ↔
          ∃ pbw : Nat, pbw < 2 ∧ (if pbw == 0 then b0 else b1) = true ∧
            ∃ u : Bool,
              let v : Int := (if nrk && u then 1 else 0) - (if nlk && u then 1 else 0) - pbw
              (v + 4) % 2 = (if tk then 1 else 0) ∧ (if v < 0 then 1 else 0) = bw' := fun b0 b1 => by
      cases b0 <;> cases b1 <;> cases nlk <;> cases nrk <;> cases tk <;>
        rcases (by omega : bw' = 0 ∨ bw' = 1) with rfl | rfl <;> decide
    have hres := hB (st.testBit 0) (st.testBit 1)
    have heqB : t0AutoStep nlk nrk tk st = fB (st.testBit 0) (st.testBit 1) := by
      unfold t0AutoStep; rw [hm0, hm1]; dsimp only [fB]
      cases st.testBit 0 <;> cases st.testBit 1 <;> cases nlk <;> cases nrk <;> cases tk <;> rfl
    rw [heqB, hres]; constructor
    · rintro ⟨pbw, hpb, hs, rest⟩; exact ⟨pbw, hpb, by rcases (by omega : pbw = 0 ∨ pbw = 1) with rfl | rfl <;> simpa using hs, rest⟩
    · rintro ⟨pbw, hpb, hs, rest⟩; exact ⟨pbw, hpb, by rcases (by omega : pbw = 0 ∨ pbw = 1) with rfl | rfl <;> simpa using hs, rest⟩
  have hinv : ∀ k bw : Nat, bw < 2 →
      ((t0AutoRun nl nr tgt k).testBit bw = true ↔
        ∃ a b : Nat,
          (∀ i, i < k → ∃ u : Bool, a.testBit i = (nr.getLsbD i && u) ∧ b.testBit i = (nl.getLsbD i && u)) ∧
          a % 2^k + bw * 2^k = b % 2^k + tgt.toNat % 2^k) := by
    intro k; induction k with
    | zero =>
      intro bw hbw
      rcases (by omega : bw = 0 ∨ bw = 1) with rfl | rfl
      · exact ⟨fun _ => ⟨0, 0, fun i hi => by omega, by simp [Nat.mod_one]⟩, fun _ => by simp only [t0AutoRun]; decide⟩
      · exact ⟨fun h => by simp only [t0AutoRun] at h; exact absurd h (by decide), fun ⟨_, _, _, heq⟩ => by simp [Nat.mod_one] at heq⟩
    | succ k ih =>
      intro bw hbw
      have hpow : 2^(k + 1) = 2^k * 2 := Nat.pow_succ 2 k
      change (t0AutoStep _ _ _ _).testBit bw = true ↔ _
      rw [hstep _ _ _ _ bw hbw]; constructor
      · rintro ⟨pbw, hpbw, hst, u, hpar, hnbw⟩
        rcases (ih pbw hpbw).mp hst with ⟨a, b, hab, heq⟩
        refine ⟨a % 2^k + (if nr.getLsbD k && u then 2^k else 0),
                b % 2^k + (if nl.getLsbD k && u then 2^k else 0), ?_, ?_⟩
        · intro i hi; by_cases hik : i < k
          · rcases hab i hik with ⟨ui, hau, hbu⟩
            exact ⟨ui, (add_pow2_tb_lt a k i _ hik).trans hau, (add_pow2_tb_lt b k i _ hik).trans hbu⟩
          · have hi_eq : i = k := by omega
            subst hi_eq
            exact ⟨u, add_pow2_tb_eq a i (nr.getLsbD i && u), add_pow2_tb_eq b i (nl.getLsbD i && u)⟩
        · rw [Nat.mod_eq_of_lt (add_pow2_lt_succ a k _), Nat.mod_eq_of_lt (add_pow2_lt_succ b k _),
              split_mod_pow2_succ tgt.toNat k, show tgt.toNat.testBit k = tgt.getLsbD k from rfl]
          rcases (by omega : pbw = 0 ∨ pbw = 1) with rfl | rfl <;>
            cases hnr : nr.getLsbD k && u <;> cases hnl : nl.getLsbD k && u <;>
            cases ht : tgt.getLsbD k <;> simp [hnr, hnl, ht] at hpar hnbw ⊢ <;>
            subst hnbw <;> rw [hpow] <;> omega
      · rintro ⟨a, b, hab, heq⟩
        rcases hab k (by omega) with ⟨uk, hauk, hbuk⟩
        have halt := Nat.mod_lt a (Nat.two_pow_pos k)
        have hblt := Nat.mod_lt b (Nat.two_pow_pos k)
        have htlt := Nat.mod_lt tgt.toNat (Nat.two_pow_pos k)
        have hspa := split_mod_pow2_succ a k; rw [hauk] at hspa
        have hspb := split_mod_pow2_succ b k; rw [hbuk] at hspb
        have hspt := split_mod_pow2_succ tgt.toNat k; rw [show tgt.toNat.testBit k = tgt.getLsbD k from rfl] at hspt
        have hpex : ∃ pbw : Nat, pbw < 2 ∧ a % 2^k + pbw * 2^k = b % 2^k + tgt.toNat % 2^k := by
          have hor : a % 2^k + 0 * 2^k = b % 2^k + tgt.toNat % 2^k ∨
                     a % 2^k + 1 * 2^k = b % 2^k + tgt.toNat % 2^k := by
            rcases (by omega : bw = 0 ∨ bw = 1) with rfl | rfl <;>
              cases hnr : nr.getLsbD k && uk <;> cases hnl : nl.getLsbD k && uk <;>
              cases ht : tgt.getLsbD k <;> simp [hnr, hnl, ht, hpow] at hspa hspb hspt heq <;> omega
          rcases hor with h0 | h1; exact ⟨0, by decide, h0⟩; exact ⟨1, by decide, h1⟩
        rcases hpex with ⟨pbw, hpbw, hpbe⟩
        refine ⟨pbw, hpbw, (ih pbw hpbw).mpr ⟨a, b, fun i hi => hab i (by omega), hpbe⟩, uk, ?_, ?_⟩ <;>
          (rcases (by omega : pbw = 0 ∨ pbw = 1) with rfl | rfl <;>
           rcases (by omega : bw = 0 ∨ bw = 1) with rfl | rfl <;>
           cases hnr : nr.getLsbD k && uk <;> cases hnl : nl.getLsbD k && uk <;>
           cases ht : tgt.getLsbD k <;> simp [hnr, hnl, ht, hpow] at hspa hspb hspt heq hpbe ⊢ <;> omega)
  have htgt_iff : ∀ e8l : W32, (dw18ChTerm el10 er10 e8l + rBase = 0#32) ↔
      ((nr &&& (e8l ^^^ H32)) - (nl &&& e8l) = tgt) := fun e8l => by
    unfold dw18ChTerm; constructor
    · intro h; have := congrArg (fun w : W32 => w - rBase) h
      simpa [nl, nr, tgt, w32_sub_eq, BitVec.add_assoc, w32_add_neg] using this
    · intro h; change ((nr &&& (e8l ^^^ H32)) - (nl &&& e8l)) + rBase = 0#32
      rw [h]; simp [tgt, w32_neg_add]
  have hmk : ∀ (a b : Nat) (u31 : Bool),
      (∀ i, i < 31 → ∃ u : Bool, a.testBit i = (nr.getLsbD i && u) ∧ b.testBit i = (nl.getLsbD i && u)) →
      ∃ e8l : W32, e8l.getLsbD 31 = u31 ∧
        (nr &&& (e8l ^^^ H32)).toNat % 2^31 = a % 2^31 ∧
        (nl &&& e8l).toNat % 2^31 = b % 2^31 := fun a b u31 hab => by
    have hrec : ∀ k, k ≤ 31 → ∃ x : Nat, x < 2^k ∧
        (∀ i, i < k → a.testBit i = (nr.getLsbD i && x.testBit i) ∧ b.testBit i = (nl.getLsbD i && x.testBit i)) := fun k hk => by
      induction k with
      | zero => exact ⟨0, by decide, fun i hi => by omega⟩
      | succ k ih =>
        rcases ih (by omega) with ⟨x, hxlt, hxb⟩; rcases hab k (by omega) with ⟨uk, hau, hbu⟩
        refine ⟨x + (if uk then 2^k else 0), by cases uk <;> simp <;> rw [Nat.pow_succ] <;> omega, fun i hi => ?_⟩
        by_cases hik : i < k
        · rw [add_pow2_raw_tb_lt x k i uk hik]; exact hxb i hik
        · have hi_eq : i = k := by omega
          rw [hi_eq, add_pow2_raw_tb_eq x k hxlt uk]
          exact ⟨hau, hbu⟩
    rcases hrec 31 (by omega) with ⟨x, hxlt, hxb⟩
    have h232 : 2^32 = 2^31 * 2 := by decide
    have hlt32 : x + (if u31 then 2^31 else 0) < 2^32 := by rw [h232]; cases u31 <;> simp <;> omega
    let e8l : W32 := BitVec.ofNat 32 (x + (if u31 then 2^31 else 0))
    have htb_lt : ∀ i, i < 31 → e8l.getLsbD i = x.testBit i := fun i hi => by
      change ((x + (if u31 then 2^31 else 0)) % 2^32).testBit i = x.testBit i
      rw [Nat.mod_eq_of_lt hlt32]; exact add_pow2_raw_tb_lt x 31 i u31 hi
    refine ⟨e8l, ?_, mod_eq_of_testBit_lt _ _ 31 fun i hi => ?_, mod_eq_of_testBit_lt _ _ 31 fun i hi => ?_⟩
    · change ((x + (if u31 then 2^31 else 0)) % 2^32).testBit 31 = u31
      rw [Nat.mod_eq_of_lt hlt32]; exact add_pow2_raw_tb_eq x 31 hxlt u31
    · change (nr &&& (e8l ^^^ H32)).getLsbD i = a.testBit i
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, htb_lt i hi, h32_lt31 i hi, Bool.xor_false]; exact (hxb i hi).1.symm
    · change (nl &&& e8l).getLsbD i = b.testBit i
      rw [BitVec.getLsbD_and, htb_lt i hi]; exact (hxb i hi).2.symm
  unfold t0AutoCheck
  change ((t0AutoRun nl nr tgt 31 &&& 1 != 0) && _ || (t0AutoRun nl nr tgt 31 &&& 2 != 0) && _) = true ↔ _
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, show ((_ &&& 1) != 0) = _ from mask_bit_eq _ 0, show ((_ &&& 2) != 0) = _ from mask_bit_eq _ 1]
  constructor
  · intro hor
    have hex : ∃ bw : Nat, bw < 2 ∧ (t0AutoRun nl nr tgt 31).testBit bw = true ∧
        ∃ u31 : Bool, ((if nr.getLsbD 31 && !u31 then (1 : Int) else 0) -
          (if nl.getLsbD 31 && u31 then 1 else 0) - bw + 4) % 2 = (if tgt.getLsbD 31 then 1 else 0) := by
      rcases hor with ⟨h0, hu⟩ | ⟨h1, hu⟩
      · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hu
        rcases hu with h | h; exact ⟨0, by decide, h0, false, h⟩; exact ⟨0, by decide, h0, true, h⟩
      · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hu
        rcases hu with h | h; exact ⟨1, by decide, h1, false, h⟩; exact ⟨1, by decide, h1, true, h⟩
    rcases hex with ⟨bw, hbw, hrun, u31, hpar⟩
    rcases (hinv 31 bw hbw).mp hrun with ⟨a, b, hab, heq⟩
    rcases hmk a b u31 hab with ⟨e8l, he31, ha_eq, hb_eq⟩
    refine ⟨e8l, (htgt_iff e8l).mpr ?_⟩
    have hspA := split_mod_pow2_succ (nr &&& (e8l ^^^ H32)).toNat 31
    have hspB := split_mod_pow2_succ (nl &&& e8l).toNat 31
    have hspT := split_mod_pow2_succ tgt.toNat 31
    rw [Nat.mod_eq_of_lt (nr &&& (e8l ^^^ H32)).isLt, ha_eq,
        show (nr &&& (e8l ^^^ H32)).toNat.testBit 31 = (nr.getLsbD 31 && !u31) by
          change (nr &&& (e8l ^^^ H32)).getLsbD 31 = _
          rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, he31, h32_31]; cases u31 <;> rfl] at hspA
    rw [Nat.mod_eq_of_lt (nl &&& e8l).isLt, hb_eq,
        show (nl &&& e8l).toNat.testBit 31 = (nl.getLsbD 31 && u31) by
          change (nl &&& e8l).getLsbD 31 = _; rw [BitVec.getLsbD_and, he31]] at hspB
    rw [Nat.mod_eq_of_lt tgt.isLt, show tgt.toNat.testBit 31 = tgt.getLsbD 31 from rfl] at hspT
    have hadd : nr &&& (e8l ^^^ H32) = (nl &&& e8l) + tgt := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]
      have h232 : 2^32 = 2^31 * 2 := by decide
      have hA_lo : a % 2^31 < 2^31 := Nat.mod_lt a (Nat.two_pow_pos 31)
      have hB_lo : b % 2^31 < 2^31 := Nat.mod_lt b (Nat.two_pow_pos 31)
      have hT_lo : tgt.toNat % 2^31 < 2^31 := Nat.mod_lt tgt.toNat (Nat.two_pow_pos 31)
      have hsum : (nr &&& (e8l ^^^ H32)).toNat = (nl &&& e8l).toNat + tgt.toNat ∨
                  (nr &&& (e8l ^^^ H32)).toNat + 2^32 = (nl &&& e8l).toNat + tgt.toNat := by
        rcases (by omega : bw = 0 ∨ bw = 1) with rfl | rfl <;>
          cases hnr : nr.getLsbD 31 && !u31 <;> cases hnl : nl.getLsbD 31 && u31 <;>
          cases ht : tgt.getLsbD 31 <;> simp only [hnr, hnl, ht, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpar hspA hspB hspT ⊢ <;> omega
      rcases hsum with h | h
      · rw [h, Nat.mod_eq_of_lt (by rw [← h]; exact (nr &&& (e8l ^^^ H32)).isLt)]
      · rw [← h, Nat.add_mod_right, Nat.mod_eq_of_lt (nr &&& (e8l ^^^ H32)).isLt]
    rw [hadd]; simp only [w32_sub_eq]; rw [BitVec.add_comm (nl &&& e8l), BitVec.add_assoc, w32_add_neg, BitVec.add_zero]
  · rintro ⟨e8l, he8l⟩
    have hsub := (htgt_iff e8l).mp he8l
    have hadd : (nr &&& (e8l ^^^ H32)).toNat = ((nl &&& e8l).toNat + tgt.toNat) % 2^32 := by
      have h1 : nr &&& (e8l ^^^ H32) = (nl &&& e8l) + tgt := by
        rw [← hsub]; simp only [w32_sub_eq]; rw [BitVec.add_comm (nl &&& e8l), BitVec.add_assoc, w32_neg_add, BitVec.add_zero]
      have := congrArg BitVec.toNat h1; rwa [BitVec.toNat_add] at this
    let A := (nr &&& (e8l ^^^ H32)).toNat; let B := (nl &&& e8l).toNat
    have hspA := split_mod_pow2_succ A 31; rw [Nat.mod_eq_of_lt (nr &&& (e8l ^^^ H32)).isLt] at hspA
    have hspB := split_mod_pow2_succ B 31; rw [Nat.mod_eq_of_lt (nl &&& e8l).isLt] at hspB
    have hspT := split_mod_pow2_succ tgt.toNat 31; rw [Nat.mod_eq_of_lt tgt.isLt, show tgt.toNat.testBit 31 = tgt.getLsbD 31 from rfl] at hspT
    have hab31 : ∀ i, i < 31 → ∃ u : Bool, A.testBit i = (nr.getLsbD i && u) ∧ B.testBit i = (nl.getLsbD i && u) := fun i hi =>
      ⟨e8l.getLsbD i,
       by change (nr &&& (e8l ^^^ H32)).getLsbD i = _; rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, h32_lt31 i hi, Bool.xor_false],
       by change (nl &&& e8l).getLsbD i = _; rw [BitVec.getLsbD_and]⟩
    have hA31 : A.testBit 31 = (nr.getLsbD 31 && !e8l.getLsbD 31) := by
      change (nr &&& (e8l ^^^ H32)).getLsbD 31 = _; rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, h32_31]; cases e8l.getLsbD 31 <;> rfl
    have hB31 : B.testBit 31 = (nl.getLsbD 31 && e8l.getLsbD 31) := by
      change (nl &&& e8l).getLsbD 31 = _; rw [BitVec.getLsbD_and]
    have hsum_eq : A = B + tgt.toNat ∨ A + 2^32 = B + tgt.toNat := by
      have hB_lt : B < 2^32 := (nl &&& e8l).isLt; have hT_lt : tgt.toNat < 2^32 := tgt.isLt
      by_cases hlt : B + tgt.toNat < 2^32
      · left; rwa [Nat.mod_eq_of_lt hlt] at hadd
      · right
        have hsub_lt : B + tgt.toNat - 2^32 < 2^32 := by omega
        have hm : (B + tgt.toNat) % 2^32 = B + tgt.toNat - 2^32 := by
          have hadd_eq : B + tgt.toNat = (B + tgt.toNat - 2^32) + 2^32 := by omega
          have hm1 := congrArg (· % 2^32) hadd_eq
          rwa [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hm1
        rw [hm] at hadd; omega
    have hbw_or : (A % 2^31 + 0 * 2^31 = B % 2^31 + tgt.toNat % 2^31) ∨
                  (A % 2^31 + 1 * 2^31 = B % 2^31 + tgt.toNat % 2^31) := by
      have h232 : 2^32 = 2^31 * 2 := by decide
      have := Nat.mod_lt A (Nat.two_pow_pos 31); have := Nat.mod_lt B (Nat.two_pow_pos 31)
      have := Nat.mod_lt tgt.toNat (Nat.two_pow_pos 31)
      rcases hsum_eq with hs | hs <;>
        cases ha : (nr &&& (e8l ^^^ H32)).toNat.testBit 31 <;> cases hb : (nl &&& e8l).toNat.testBit 31 <;> cases ht : tgt.getLsbD 31 <;>
        simp [ht] at hspA hspB hspT hs <;> omega
    have hp_aux : ∀ (bw : Nat), bw < 2 →
        A % 2^31 + bw * 2^31 = B % 2^31 + tgt.toNat % 2^31 →
        ((if A.testBit 31 then (1 : Int) else 0) - (if B.testBit 31 then 1 else 0) - bw + 4) % 2 =
          (if tgt.getLsbD 31 then 1 else 0) := fun bw hbw hbeq => by
      have h232 : 2^32 = 2^31 * 2 := by decide
      have hgen : ∀ (am bm tm : Nat) (ba bb bt : Bool),
          am + (if ba then 2^31 else 0) = (bm + (if bb then 2^31 else 0)) + (tm + (if bt then 2^31 else 0)) ∨
          (am + (if ba then 2^31 else 0)) + 2^32 = (bm + (if bb then 2^31 else 0)) + (tm + (if bt then 2^31 else 0)) →
          am + bw * 2^31 = bm + tm →
          ((if ba then (1 : Int) else 0) - (if bb then 1 else 0) - bw + 4) % 2 = (if bt then 1 else 0) := by
        intro am bm tm ba bb bt hor he
        rcases (by omega : bw = 0 ∨ bw = 1) with rfl | rfl
        · rcases hor with hs | hs <;> cases ba <;> cases bb <;> cases bt <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mul] at hs he ⊢ <;>
            first | decide | omega
        · rcases hor with hs | hs <;> cases ba <;> cases bb <;> cases bt <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.one_mul] at hs he ⊢ <;>
            first | decide | omega
      have hs' := hsum_eq
      dsimp only [A, B] at hs' hbeq ⊢
      rw [hspA, hspB, hspT] at hs'
      exact hgen _ _ _ _ _ _ hs' hbeq
    rcases hbw_or with hb0 | hb1
    · left; refine ⟨(hinv 31 0 (by decide)).mpr ⟨A, B, hab31, hb0⟩, ?_⟩
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
      have hp := hp_aux 0 (by decide) hb0; rw [hA31, hB31] at hp
      cases hu : e8l.getLsbD 31
      · left; simp only [hu, Bool.not_false, Bool.and_true, Bool.and_false] at hp ⊢; exact hp
      · right; simp only [hu, Bool.not_true, Bool.and_true, Bool.and_false] at hp ⊢; exact hp
    · right; refine ⟨(hinv 31 1 (by decide)).mpr ⟨A, B, hab31, hb1⟩, ?_⟩
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
      have hp := hp_aux 1 (by decide) hb1; rw [hA31, hB31] at hp
      cases hu : e8l.getLsbD 31
      · left; simp only [hu, Bool.not_false, Bool.and_true, Bool.and_false] at hp ⊢; exact hp
      · right; simp only [hu, Bool.not_true, Bool.and_true, Bool.and_false] at hp ⊢; exact hp

#print axioms dw18_exact_t0_inv_auto_iff

/- ==========================================================================
   THEOREM 7: Soundness & completeness of O(32) 5-state dw18_modnaf1_dp
   ========================================================================== -/
/--
The 5-state `O(32)` carry/borrow automaton `modNaf1Dp` returns `true` iff
there exists `E8L : W32` with `isModNafLe1 (dw18ChTerm + rBase)`.

Practical Use: Certifies `dw18_modnaf1_dp` in `src/dw18_modnaf1_inv.h` as exact
(0-FN, 0-FP) across all `2^96` triples.
-/
theorem dw18_modnaf1_dp_iff_exists_target (el10 er10 rBase : W32) :
    modNaf1Dp el10 er10 rBase = true ↔
      ∃ e8l : W32, isModNafLe1 (dw18ChTerm el10 er10 e8l + rBase) := by
  let xe := xE10Mask el10 er10
  let s0 := s0Param el10 er10 rBase
  rcases modNaf1_inv s0 xe 32 with ⟨h0, h1, h2, h3, h4⟩
  unfold modNaf1Dp
  have hlt : modNaf1Run s0 xe 32 < 32 := by
    have hb : ∀ n, modNaf1Run s0 xe n < 32 := fun n => by
      induction n with
      | zero => simp [modNaf1Run]
      | succ n _ =>
        change modNaf1Step (s0.getLsbD n) (xe.getLsbD n) (modNaf1Run s0 xe n) < 32
        rw [modNaf1Step_eq_B]; exact modNaf1StepB_lt32 _ _ _ _ _ _ _
    exact hb 32
  have hne : (modNaf1Run s0 xe 32 != 0) = true ↔
      (modNaf1Run s0 xe 32).testBit 0 = true ∨ (modNaf1Run s0 xe 32).testBit 1 = true ∨
      (modNaf1Run s0 xe 32).testBit 2 = true ∨ (modNaf1Run s0 xe 32).testBit 3 = true ∨
      (modNaf1Run s0 xe 32).testBit 4 = true := by
    constructor
    · intro hn
      cases b0 : (modNaf1Run s0 xe 32).testBit 0
      · cases b1 : (modNaf1Run s0 xe 32).testBit 1
        · cases b2 : (modNaf1Run s0 xe 32).testBit 2
          · cases b3 : (modNaf1Run s0 xe 32).testBit 3
            · cases b4 : (modNaf1Run s0 xe 32).testBit 4
              · have hz : modNaf1Run s0 xe 32 = 0 := Nat.eq_of_testBit_eq fun k => by
                  by_cases hk : k < 5
                  · match k, hk with
                    | 0, _ => simpa using b0 | 1, _ => simpa using b1 | 2, _ => simpa using b2
                    | 3, _ => simpa using b3 | 4, _ => simpa using b4
                  · rw [Nat.testBit_eq_decide_div_mod_eq,
                        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k by omega)))]
                    simp
                rw [hz] at hn; cases hn
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · intro hr; have hnz : modNaf1Run s0 xe 32 ≠ 0 := fun hz => by
        rcases hr with h | h | h | h | h <;> rw [hz] at h <;> simp at h
      simpa using hnz
  change (modNaf1Run s0 xe 32 != 0) = true ↔ _
  rw [hne, h0, h1, h2, h3, h4]
  have hs0_lt : s0.toNat % 2^32 = s0.toNat := Nat.mod_eq_of_lt s0.isLt
  have hmk : ∀ z : Nat, (∀ k, k < 32 → z.testBit k = true → xe.getLsbD k = true) →
      ((BitVec.ofNat 32 z ^^^ flipMask el10 er10) ^^^ flipMask el10 er10) &&& xe = BitVec.ofNat 32 z := fun z hzm => by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
    cases hz : z.testBit k
    · simp
    · simpa [hz] using hzm k hk hz
  constructor
  · rintro (hz0 | ⟨j, z, hj, hzm, heq⟩ | ⟨j, z, hj, hzm, heq⟩ | ⟨j, z, hj, hzm, heq⟩ | ⟨j, z, hj, hzm, heq⟩)
    · refine ⟨s0 ^^^ flipMask el10 er10, Or.inl ?_⟩
      rw [dw18_target_iff_masked_s0, BitVec.add_zero]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases hx : xe.getLsbD k <;> cases hs : s0.getLsbD k <;> cases (flipMask el10 er10).getLsbD k <;>
        simp_all
    · refine ⟨BitVec.ofNat 32 z ^^^ flipMask el10 er10, Or.inr ⟨j, hj, Or.inl ?_⟩⟩
      rw [dw18_target_iff_masked_s0, hmk z hzm]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, one_shift_toNat j hj, ← hs0_lt, heq,
          Nat.mod_eq_of_lt (Nat.mod_lt z (Nat.two_pow_pos 32))]
    · refine ⟨BitVec.ofNat 32 z ^^^ flipMask el10 er10, Or.inr ⟨j, hj, Or.inl ?_⟩⟩
      rw [dw18_target_iff_masked_s0, hmk z hzm]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, one_shift_toNat j hj, ← hs0_lt, heq, Nat.add_mod_right,
          Nat.mod_eq_of_lt (Nat.mod_lt z (Nat.two_pow_pos 32))]
    · refine ⟨BitVec.ofNat 32 z ^^^ flipMask el10 er10, Or.inr ⟨j, hj, Or.inr ?_⟩⟩
      rw [dw18_target_iff_masked_s0, hmk z hzm]; apply BitVec.eq_of_toNat_eq
      have h2j : 2^j < 2^32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
      have h2j_pos : 0 < 2^j := Nat.two_pow_pos j
      rw [hs0_lt] at heq
      have hsub_toNat : (0#32 - (1#32 <<< j)).toNat = 2^32 - 2^j := by
        rw [BitVec.toNat_sub, one_shift_toNat j hj]; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide : 0 < 2^32), Nat.add_zero, Nat.mod_eq_of_lt (by omega : 2^32 - 2^j < 2^32)]
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, hsub_toNat, ← heq,
          show z % 2^32 + 2^j + (2^32 - 2^j) = z % 2^32 + 2^32 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (Nat.mod_lt z (Nat.two_pow_pos 32))]
    · refine ⟨BitVec.ofNat 32 z ^^^ flipMask el10 er10, Or.inr ⟨j, hj, Or.inr ?_⟩⟩
      rw [dw18_target_iff_masked_s0, hmk z hzm]; apply BitVec.eq_of_toNat_eq
      have h2j : 2^j < 2^32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
      have h2j_pos : 0 < 2^j := Nat.two_pow_pos j
      rw [hs0_lt] at heq
      have hsub_eq : s0.toNat + (2^32 - 2^j) = z % 2^32 := by
        have hz_lt := Nat.mod_lt z (Nat.two_pow_pos 32); omega
      have hsub_toNat : (0#32 - (1#32 <<< j)).toNat = 2^32 - 2^j := by
        rw [BitVec.toNat_sub, one_shift_toNat j hj]; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide : 0 < 2^32), Nat.add_zero, Nat.mod_eq_of_lt (by omega : 2^32 - 2^j < 2^32)]
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, hsub_toNat, hsub_eq,
          Nat.mod_eq_of_lt (Nat.mod_lt z (Nat.two_pow_pos 32))]
  · rintro ⟨e8l, hd⟩
    let z := (e8l ^^^ flipMask el10 er10) &&& xe
    have hzm : ∀ k, k < 32 → z.toNat.testBit k = true → xe.getLsbD k = true := fun k _ hzk => by
      have h1 : z.getLsbD k = true := hzk; simp only [z, BitVec.getLsbD_and] at h1
      exact (Bool.and_eq_true _ _).mp h1 |>.2
    rcases hd with hd0 | ⟨j, hj, hd1 | hd2⟩
    · left; rw [dw18_target_iff_masked_s0, BitVec.add_zero] at hd0
      intro k hk hsk; exact hzm k hk ((congrArg (fun w : W32 => w.getLsbD k) hd0).trans hsk)
    · rw [dw18_target_iff_masked_s0] at hd1
      have h2j : 2^j < 2^32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
      have h2j_pos : 0 < 2^j := Nat.two_pow_pos j
      have hnat : z.toNat = (s0.toNat + 2^j) % 2^32 := by
        have := congrArg BitVec.toNat hd1; rwa [BitVec.toNat_add, one_shift_toNat j hj] at this
      by_cases hc : s0.toNat + 2^j < 2^32
      · right; left; exact ⟨j, z.toNat, hj, hzm, by rw [hs0_lt, Nat.mod_eq_of_lt z.isLt, hnat, Nat.mod_eq_of_lt hc]⟩
      · right; right; left; refine ⟨j, z.toNat, hj, hzm, ?_⟩
        rw [hs0_lt, Nat.mod_eq_of_lt z.isLt, hnat,
            show s0.toNat + 2^j = (s0.toNat + 2^j - 2^32) + 2^32 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by have := s0.isLt; omega)]
    · rw [dw18_target_iff_masked_s0] at hd2
      have h2j : 2^j < 2^32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
      have h2j_pos : 0 < 2^j := Nat.two_pow_pos j
      have hsub_toNat : (0#32 - (1#32 <<< j)).toNat = 2^32 - 2^j := by
        rw [BitVec.toNat_sub, one_shift_toNat j hj]; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide : 0 < 2^32), Nat.add_zero, Nat.mod_eq_of_lt (by omega : 2^32 - 2^j < 2^32)]
      have hnat : z.toNat = (s0.toNat + (2^32 - 2^j)) % 2^32 := by
        have := congrArg BitVec.toNat hd2; rwa [BitVec.toNat_add, hsub_toNat] at this
      by_cases hb : 2^j ≤ s0.toNat
      · right; right; right; left; refine ⟨j, z.toNat, hj, hzm, ?_⟩
        rw [hs0_lt, Nat.mod_eq_of_lt z.isLt, hnat,
            show s0.toNat + (2^32 - 2^j) = (s0.toNat - 2^j) + 2^32 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by have := s0.isLt; omega)]
        omega
      · right; right; right; right; refine ⟨j, z.toNat, hj, hzm, ?_⟩
        rw [hs0_lt, Nat.mod_eq_of_lt z.isLt, hnat,
            Nat.mod_eq_of_lt (by have := s0.isLt; omega : s0.toNat + (2^32 - 2^j) < 2^32)]
        omega

#print axioms dw18_modnaf1_dp_iff_exists_target

/- ==========================================================================
   THEOREM 8: Exact equivalence of H219 subtraction sign and C2 addition sign
   ========================================================================== -/
/--
Negating `dW[18]` leaves `isModNafLe1` invariant:
`isModNafLe1(rBaseH219 - dw18ChTerm) ↔ isModNafLe1(dw18ChTerm + (-rBaseH219))`.

Practical Use: Certifies that `dw18_modnaf1_dp` and `dw18_modnaf1_fast` work
identically on both the C2 (`+r_base`) and H219 (`r_base_h219 - dw18ChTerm`) APIs.
-/
theorem dw18_modnaf1_symmetric_h219_sign (el10 er10 rBaseH219 e8l : W32) :
    isModNafLe1 (rBaseH219 - dw18ChTerm el10 er10 e8l) ↔
      isModNafLe1 (dw18ChTerm el10 er10 e8l + (0#32 - rBaseH219)) := by
  have hneg : rBaseH219 - dw18ChTerm el10 er10 e8l =
      0#32 - (dw18ChTerm el10 er10 e8l + (0#32 - rBaseH219)) := by
    simp only [w32_sub_eq, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]; ac_rfl
  rw [hneg]; generalize dw18ChTerm el10 er10 e8l + (0#32 - rBaseH219) = x
  unfold isModNafLe1; constructor
  · rintro (h | ⟨j, hj, h | h⟩)
    · left; simpa [w32_sub_eq, BitVec.neg_neg] using congrArg (fun w : W32 => 0#32 - w) h
    · right; exact ⟨j, hj, Or.inr (by simpa [w32_sub_eq, BitVec.neg_neg] using congrArg (fun w : W32 => 0#32 - w) h)⟩
    · right; exact ⟨j, hj, Or.inl (by simpa [w32_sub_eq, BitVec.neg_neg] using congrArg (fun w : W32 => 0#32 - w) h)⟩
  · rintro (rfl | ⟨j, hj, rfl | rfl⟩)
    · left; decide
    · right; exact ⟨j, hj, Or.inr rfl⟩
    · right; exact ⟨j, hj, Or.inl (by simp)⟩

#print axioms dw18_modnaf1_symmetric_h219_sign

/- ==========================================================================
   THEOREM 9: Exact R10 masked dCh10 carry automaton (incl. bit-31 E8R=~E8L)
   ========================================================================== -/
/--
The 2-state masked `R10` `dCh10` carry automaton `r10Dch10MaskedOk` returns
`true` iff there exist `(E8L, E7L)` matching `(E8L & mask) = (val & mask)` such
that `ch32(E9R, E8L ^ H32, E7L) - ch32(E9L, E8L, E7L) = rem10` (mod `2^32`),
exact at bit 31 (`E9L[31] = E9R[31] = 1 => d_31 = 1 - 2*u`).

Practical Use: Certifies `dw18i_r10_dch10_masked_ok`, giving `84.03%` (`6.26x`)
extra kill on top of `R10 mod64` + `T = 0`.
-/
theorem r10_dch10_masked_ok_iff (e9l e9r rem10 mask val : W32) :
    r10Dch10MaskedOk e9l e9r rem10 mask val = true ↔
      ∃ e8l e7l : W32,
        (e8l &&& mask) = (val &&& mask) ∧
        ch32 e9r (e8l ^^^ H32) e7l - ch32 e9l e8l e7l = rem10 := by
  let r10StepB (l9 r9 rb fx fv b0 b1 : Bool) : Nat :=
    (if b0 then
      if l9 == r9 then (if rb then 1 else 0)
      else if !fx then (if !rb then 3 else 1)
      else if l9 != fv then (if !rb then 2 else 1)
      else 1
    else 0) |||
    (if b1 then
      if l9 == r9 then (if !rb then 2 else 0)
      else if !fx then (if !rb then 2 else 3)
      else if l9 != fv then 2
      else (if !rb then 2 else 1)
    else 0)
  have hr10_eq : ∀ st l9 r9 rb fx fv,
      r10Dch10MaskedStep l9 r9 rb fx fv st = r10StepB l9 r9 rb fx fv (st.testBit 0) (st.testBit 1) := by
    intro st l9 r9 rb fx fv; unfold r10Dch10MaskedStep; dsimp only [r10StepB]
    have hm0 : ((st &&& 1) != 0) = st.testBit 0 := mask_bit_eq st 0
    have hm1 : ((st &&& 2) != 0) = st.testBit 1 := mask_bit_eq st 1
    rw [hm0, hm1]
  have hstep : ∀ (st : Nat) (l9 r9 rb fx fv : Bool) (nci : Nat), nci < 2 →
      ((r10Dch10MaskedStep l9 r9 rb fx fv st).testBit nci = true ↔
        ∃ ci : Nat, ci < 2 ∧ st.testBit ci = true ∧
          ∃ u e7 : Bool,
            (fx = true → u = fv) ∧
            (if r9 then u else e7).toNat + ci + 1 =
              (if l9 then u else e7).toNat + rb.toNat + 2 * nci) := fun st l9 r9 rb fx fv nci hnci => by
    rw [hr10_eq]
    have h0_ok : ∀ (l9 r9 rb fx fv : Bool) (nci : Nat), nci < 2 →
        ((if l9 == r9 then (if rb then 1 else 0)
          else if !fx then (if !rb then 3 else 1)
          else if l9 != fv then (if !rb then 2 else 1) else 1).testBit nci = true ↔
          ∃ u e7 : Bool, (fx = true → u = fv) ∧
            (if r9 then u else e7).toNat + 0 + 1 =
              (if l9 then u else e7).toNat + rb.toNat + 2 * nci) := by
      intro l9 r9 rb fx fv nci hnci
      cases l9 <;> cases r9 <;> cases rb <;> cases fx <;> cases fv <;>
        rcases (by omega : nci = 0 ∨ nci = 1) with rfl | rfl <;> decide
    have h1_ok : ∀ (l9 r9 rb fx fv : Bool) (nci : Nat), nci < 2 →
        ((if l9 == r9 then (if !rb then 2 else 0)
          else if !fx then (if !rb then 2 else 3)
          else if l9 != fv then 2
          else (if !rb then 2 else 1)).testBit nci = true ↔
          ∃ u e7 : Bool, (fx = true → u = fv) ∧
            (if r9 then u else e7).toNat + 1 + 1 =
              (if l9 then u else e7).toNat + rb.toNat + 2 * nci) := by
      intro l9 r9 rb fx fv nci hnci
      cases l9 <;> cases r9 <;> cases rb <;> cases fx <;> cases fv <;>
        rcases (by omega : nci = 0 ∨ nci = 1) with rfl | rfl <;> decide
    have hB : ∀ b0 b1 : Bool,
        (r10StepB l9 r9 rb fx fv b0 b1).testBit nci = true ↔
          ∃ ci : Nat, ci < 2 ∧ (if ci == 0 then b0 else b1) = true ∧
            ∃ u e7 : Bool, (fx = true → u = fv) ∧
              (if r9 then u else e7).toNat + ci + 1 =
                (if l9 then u else e7).toNat + rb.toNat + 2 * nci := fun b0 b1 => by
      dsimp only [r10StepB]; rw [Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro (ha | hb)
        · cases b0; simp at ha; exact ⟨0, by decide, rfl, (h0_ok l9 r9 rb fx fv nci hnci).mp (by simpa using ha)⟩
        · cases b1; simp at hb; exact ⟨1, by decide, rfl, (h1_ok l9 r9 rb fx fv nci hnci).mp (by simpa using hb)⟩
      · rintro ⟨ci, hci, hbc, rest⟩
        rcases (by omega : ci = 0 ∨ ci = 1) with rfl | rfl
        · left; simp only [beq_self_eq_true, ↓reduceIte] at hbc; rw [hbc]; exact (h0_ok l9 r9 rb fx fv nci hnci).mpr rest
        · right; simp only [show ((1 == 0) = false) by decide, Bool.false_eq_true, ↓reduceIte] at hbc; rw [hbc]; exact (h1_ok l9 r9 rb fx fv nci hnci).mpr rest
    have hres := hB (st.testBit 0) (st.testBit 1)
    rw [hres]; constructor
    · rintro ⟨ci, hci, hs, rest⟩; exact ⟨ci, hci, by rcases (by omega : ci = 0 ∨ ci = 1) with rfl | rfl <;> simpa using hs, rest⟩
    · rintro ⟨ci, hci, hs, rest⟩; exact ⟨ci, hci, by rcases (by omega : ci = 0 ∨ ci = 1) with rfl | rfl <;> simpa using hs, rest⟩
  have hinv : ∀ k ci : Nat, ci < 2 →
      ((r10Dch10MaskedRun e9l e9r rem10 mask val k).testBit ci = true ↔
        ∃ cR cL : Nat,
          (∀ i, i < k → ∃ u e7 : Bool,
            (mask.getLsbD i = true → u = val.getLsbD i) ∧
            cR.testBit i = (if e9r.getLsbD i then u else e7) ∧
            cL.testBit i = (if e9l.getLsbD i then u else e7)) ∧
          cR % 2^k + 2^k = cL % 2^k + rem10.toNat % 2^k + ci * 2^k) := by
    intro k; induction k with
    | zero =>
      intro ci hci
      rcases (by omega : ci = 0 ∨ ci = 1) with rfl | rfl
      · exact ⟨fun h => by simp only [r10Dch10MaskedRun] at h; exact absurd h (by decide), fun ⟨_, _, _, heq⟩ => by simp [Nat.mod_one] at heq⟩
      · exact ⟨fun _ => ⟨0, 0, fun i hi => by omega, by simp [Nat.mod_one]⟩, fun _ => by simp only [r10Dch10MaskedRun]; decide⟩
    | succ k ih =>
      intro ci hci
      have hpow : 2^(k + 1) = 2^k * 2 := Nat.pow_succ 2 k
      change (r10Dch10MaskedStep _ _ _ _ _ _).testBit ci = true ↔ _
      rw [hstep _ _ _ _ _ _ ci hci]; constructor
      · rintro ⟨pci, hpci, hst, u, e7, hfx, heq_b⟩
        rcases (ih pci hpci).mp hst with ⟨cR, cL, hbits, heq_p⟩
        let fR := if e9r.getLsbD k then u else e7
        let fL := if e9l.getLsbD k then u else e7
        refine ⟨cR % 2^k + (if fR then 2^k else 0), cL % 2^k + (if fL then 2^k else 0), ?_, ?_⟩
        · intro i hi; by_cases hik : i < k
          · rcases hbits i hik with ⟨ui, e7i, hfxi, hRi, hLi⟩
            exact ⟨ui, e7i, hfxi, (add_pow2_tb_lt cR k i fR hik).trans hRi, (add_pow2_tb_lt cL k i fL hik).trans hLi⟩
          · have hi_eq : i = k := by omega
            rw [hi_eq]
            exact ⟨u, e7, hfx, add_pow2_tb_eq cR k fR, add_pow2_tb_eq cL k fL⟩
        · rw [Nat.mod_eq_of_lt (add_pow2_lt_succ cR k fR), Nat.mod_eq_of_lt (add_pow2_lt_succ cL k fL),
              split_mod_pow2_succ rem10.toNat k, show rem10.toNat.testBit k = rem10.getLsbD k from rfl]
          rcases (by omega : pci = 0 ∨ pci = 1) with rfl | rfl <;>
            rcases (by omega : ci = 0 ∨ ci = 1) with rfl | rfl <;>
            cases hfr : fR <;> cases hfl : fL <;> cases hrb : rem10.getLsbD k <;>
            simp [fR, fL, hfr, hfl, hrb] at heq_b ⊢ <;> (try rw [hpow]) <;> omega
      · rintro ⟨cR, cL, hbits, heq_n⟩
        rcases hbits k (by omega) with ⟨uk, e7k, hfxk, hRk, hLk⟩
        have hspR := split_mod_pow2_succ cR k; rw [hRk] at hspR
        have hspL := split_mod_pow2_succ cL k; rw [hLk] at hspL
        have hspM := split_mod_pow2_succ rem10.toNat k; rw [show rem10.toNat.testBit k = rem10.getLsbD k from rfl] at hspM
        have := Nat.mod_lt cR (Nat.two_pow_pos k); have := Nat.mod_lt cL (Nat.two_pow_pos k)
        have := Nat.mod_lt rem10.toNat (Nat.two_pow_pos k)
        have hpex : ∃ pci : Nat, pci < 2 ∧ cR % 2^k + 2^k = cL % 2^k + rem10.toNat % 2^k + pci * 2^k := by
          have hor : cR % 2^k + 2^k = cL % 2^k + rem10.toNat % 2^k + 0 * 2^k ∨
                     cR % 2^k + 2^k = cL % 2^k + rem10.toNat % 2^k + 1 * 2^k := by
            rcases (by omega : ci = 0 ∨ ci = 1) with rfl | rfl <;>
              cases hfr : (if e9r.getLsbD k then uk else e7k) <;>
              cases hfl : (if e9l.getLsbD k then uk else e7k) <;>
              cases hrb : rem10.getLsbD k <;> simp [hfr, hfl, hrb, hpow] at hspR hspL hspM heq_n <;> omega
          rcases hor with h0 | h1; exact ⟨0, by decide, h0⟩; exact ⟨1, by decide, h1⟩
        rcases hpex with ⟨pci, hpci, hpce⟩
        refine ⟨pci, hpci, (ih pci hpci).mpr ⟨cR, cL, fun i hi => hbits i (by omega), hpce⟩, uk, e7k, hfxk, ?_⟩
        rcases (by omega : pci = 0 ∨ pci = 1) with rfl | rfl <;>
          rcases (by omega : ci = 0 ∨ ci = 1) with rfl | rfl <;>
          cases hfr : (if e9r.getLsbD k then uk else e7k) <;>
          cases hfl : (if e9l.getLsbD k then uk else e7k) <;>
          cases hrb : rem10.getLsbD k <;> simp [hfr, hfl, hrb, hpow] at hspR hspL hspM heq_n hpce ⊢ <;> omega
  have hch_lt : ∀ (e f g : W32) (i : Nat), i < 31 →
      (ch32 e f g).getLsbD i = (if e.getLsbD i then f.getLsbD i else g.getLsbD i) := fun e f g i hi => by
    unfold ch32; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, bv_not_bit _ i (by omega)]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl
  have hmk : ∀ (cR cL : Nat) (u31 e731 : Bool),
      (mask.getLsbD 31 = true → u31 = val.getLsbD 31) →
      (∀ i, i < 31 → ∃ u e7 : Bool,
        (mask.getLsbD i = true → u = val.getLsbD i) ∧
        cR.testBit i = (if e9r.getLsbD i then u else e7) ∧
        cL.testBit i = (if e9l.getLsbD i then u else e7)) →
      ∃ e8l e7l : W32, (e8l &&& mask) = (val &&& mask) ∧
        e8l.getLsbD 31 = u31 ∧ e7l.getLsbD 31 = e731 ∧
        (ch32 e9r (e8l ^^^ H32) e7l).toNat % 2^31 = cR % 2^31 ∧
        (ch32 e9l e8l e7l).toNat % 2^31 = cL % 2^31 := fun cR cL u31 e731 hfx31 hbits => by
    have hrec : ∀ k, k ≤ 31 → ∃ x y : Nat, x < 2^k ∧ y < 2^k ∧
        (∀ i, i < k → (mask.getLsbD i = true → x.testBit i = val.getLsbD i) ∧
          cR.testBit i = (if e9r.getLsbD i then x.testBit i else y.testBit i) ∧
          cL.testBit i = (if e9l.getLsbD i then x.testBit i else y.testBit i)) := fun k hk => by
      induction k with
      | zero => exact ⟨0, 0, by decide, by decide, fun i hi => by omega⟩
      | succ k ih =>
        rcases ih (by omega) with ⟨x, y, hxlt, hylt, hxy⟩; rcases hbits k (by omega) with ⟨uk, e7k, hfxk, hRk, hLk⟩
        refine ⟨x + (if uk then 2^k else 0), y + (if e7k then 2^k else 0),
                by cases uk <;> simp <;> rw [Nat.pow_succ] <;> omega,
                by cases e7k <;> simp <;> rw [Nat.pow_succ] <;> omega, fun i hi => ?_⟩
        by_cases hik : i < k
        · rw [add_pow2_raw_tb_lt x k i uk hik, add_pow2_raw_tb_lt y k i e7k hik]; exact hxy i hik
        · have hi_eq : i = k := by omega
          rw [hi_eq, add_pow2_raw_tb_eq x k hxlt uk, add_pow2_raw_tb_eq y k hylt e7k]; exact ⟨hfxk, hRk, hLk⟩
    rcases hrec 31 (by omega) with ⟨x, y, hxlt, hylt, hxy⟩
    have h232 : 2^32 = 2^31 * 2 := by decide
    have hx32 : x + (if u31 then 2^31 else 0) < 2^32 := by rw [h232]; cases u31 <;> simp <;> omega
    have hy32 : y + (if e731 then 2^31 else 0) < 2^32 := by rw [h232]; cases e731 <;> simp <;> omega
    let e8l : W32 := BitVec.ofNat 32 (x + (if u31 then 2^31 else 0))
    let e7l : W32 := BitVec.ofNat 32 (y + (if e731 then 2^31 else 0))
    have hlow_x : ∀ i, i < 31 → e8l.getLsbD i = x.testBit i := fun i hi => by
      change ((x + (if u31 then 2^31 else 0)) % 2^32).testBit i = x.testBit i
      rw [Nat.mod_eq_of_lt hx32]; exact add_pow2_raw_tb_lt x 31 i u31 hi
    have hlow_y : ∀ i, i < 31 → e7l.getLsbD i = y.testBit i := fun i hi => by
      change ((y + (if e731 then 2^31 else 0)) % 2^32).testBit i = y.testBit i
      rw [Nat.mod_eq_of_lt hy32]; exact add_pow2_raw_tb_lt y 31 i e731 hi
    have htop_x : e8l.getLsbD 31 = u31 := by
      change ((x + (if u31 then 2^31 else 0)) % 2^32).testBit 31 = u31
      rw [Nat.mod_eq_of_lt hx32]; exact add_pow2_raw_tb_eq x 31 hxlt u31
    have htop_y : e7l.getLsbD 31 = e731 := by
      change ((y + (if e731 then 2^31 else 0)) % 2^32).testBit 31 = e731
      rw [Nat.mod_eq_of_lt hy32]; exact add_pow2_raw_tb_eq y 31 hylt e731
    refine ⟨e8l, e7l, ?_, htop_x, htop_y, mod_eq_of_testBit_lt _ _ 31 fun i hi => ?_, mod_eq_of_testBit_lt _ _ 31 fun i hi => ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
      cases hm : mask.getLsbD i
      · simp
      · simp only [Bool.and_true]; by_cases hi31 : i = 31
        · subst hi31; rw [htop_x]; exact hfx31 hm
        · rw [hlow_x i (by omega)]; exact (hxy i (by omega)).1 hm
    · change (ch32 e9r (e8l ^^^ H32) e7l).getLsbD i = cR.testBit i
      rw [hch_lt _ _ _ i hi, BitVec.getLsbD_xor, h32_lt31 i hi, Bool.xor_false, hlow_x i hi, hlow_y i hi]
      exact (hxy i hi).2.1.symm
    · change (ch32 e9l e8l e7l).getLsbD i = cL.testBit i
      rw [hch_lt _ _ _ i hi, hlow_x i hi, hlow_y i hi]; exact (hxy i hi).2.2.symm
  unfold r10Dch10MaskedOk; constructor
  · intro hok
    have hci_ex : ∃ ci : Nat, ci < 2 ∧ (r10Dch10MaskedRun e9l e9r rem10 mask val 31).testBit ci = true ∧
        ∃ u31 e731 : Bool, (mask.getLsbD 31 = true → u31 = val.getLsbD 31) ∧
          ((if e9r.getLsbD 31 then !u31 else e731).toNat + (if e9l.getLsbD 31 then u31 else e731).toNat +
            (rem10.getLsbD 31).toNat + ci + 1) % 2 = 0 := by
      let m31 := r10Dch10MaskedRun e9l e9r rem10 mask val 31
      by_cases hl : e9l.getLsbD 31 != e9r.getLsbD 31
      · simp only [hl, ↓reduceIte] at hok
        have hlt31 : m31 < 4 := by
          have hb : ∀ n, r10Dch10MaskedRun e9l e9r rem10 mask val n < 4 := fun n => by
            induction n with
            | zero => simp [r10Dch10MaskedRun]
            | succ n _ =>
              change r10Dch10MaskedStep _ _ _ _ _ _ < 4; rw [hr10_eq]
              have hor4 : ∀ a b : Nat, a < 4 → b < 4 → (a ||| b) < 4 := fun a b ha hb =>
                Nat.or_lt_two_pow (n := 2) ha hb
              have hb4 : ∀ l9 r9 rb fx fv b0 b1 : Bool, r10StepB l9 r9 rb fx fv b0 b1 < 4 :=
                fun l9 r9 rb fx fv b0 b1 => by
                  dsimp only [r10StepB]
                  refine hor4 _ _ ?_ ?_
                  · cases b0 <;> cases (l9 == r9) <;> cases rb <;> cases (!fx) <;> cases (l9 != fv) <;> decide
                  · cases b1 <;> cases (l9 == r9) <;> cases rb <;> cases (!fx) <;> cases (l9 != fv) <;> decide
              exact hb4 _ _ _ _ _ _ _
          exact hb 31
        have hbit : m31.testBit 0 = true ∨ m31.testBit 1 = true := by
          cases b0 : m31.testBit 0
          · cases b1 : m31.testBit 1
            · have hz : m31 = 0 := Nat.eq_of_testBit_eq fun k => by
                by_cases hk : k < 2
                · match k, hk with | 0, _ => simpa using b0 | 1, _ => simpa using b1
                · rw [Nat.testBit_eq_decide_div_mod_eq,
                      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt31 (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)))]; simp
              rw [show r10Dch10MaskedRun e9l e9r rem10 mask val 31 = m31 from rfl, hz] at hok; cases hok
            · exact Or.inr rfl
          · exact Or.inl rfl
        rcases hbit with h0 | h1
        · refine ⟨0, by decide, h0, val.getLsbD 31, ?_⟩
          cases hl9 : e9l.getLsbD 31 <;> cases hr9 : e9r.getLsbD 31
          · rw [hl9, hr9] at hl; cases hl
          · cases hrb : rem10.getLsbD 31 <;> cases hv : val.getLsbD 31 <;>
              first | exact ⟨false, fun _ => rfl, by decide⟩ | exact ⟨true, fun _ => rfl, by decide⟩
          · cases hrb : rem10.getLsbD 31 <;> cases hv : val.getLsbD 31 <;>
              first | exact ⟨false, fun _ => rfl, by decide⟩ | exact ⟨true, fun _ => rfl, by decide⟩
          · rw [hl9, hr9] at hl; cases hl
        · refine ⟨1, by decide, h1, val.getLsbD 31, ?_⟩
          cases hl9 : e9l.getLsbD 31 <;> cases hr9 : e9r.getLsbD 31
          · rw [hl9, hr9] at hl; cases hl
          · cases hrb : rem10.getLsbD 31 <;> cases hv : val.getLsbD 31 <;>
              first | exact ⟨false, fun _ => rfl, by decide⟩ | exact ⟨true, fun _ => rfl, by decide⟩
          · cases hrb : rem10.getLsbD 31 <;> cases hv : val.getLsbD 31 <;>
              first | exact ⟨false, fun _ => rfl, by decide⟩ | exact ⟨true, fun _ => rfl, by decide⟩
          · rw [hl9, hr9] at hl; cases hl
      · have heq9 : e9l.getLsbD 31 = e9r.getLsbD 31 := by
          cases hl9 : e9l.getLsbD 31 <;> cases hr9 : e9r.getLsbD 31
          · rfl
          · rw [hl9, hr9] at hl; exact absurd (by decide : (false != true) = true) hl
          · rw [hl9, hr9] at hl; exact absurd (by decide : (true != false) = true) hl
          · rfl
        rw [ite_eq_right (fun h => absurd h hl)] at hok
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
            show ((_ &&& 1) != 0) = _ from mask_bit_eq _ 0, show ((_ &&& 2) != 0) = _ from mask_bit_eq _ 1] at hok
        rcases hok with ⟨h0, hp0⟩ | ⟨h1, hp1⟩
        · refine ⟨0, by decide, h0, val.getLsbD 31, false, fun _ => rfl, ?_⟩
          rw [heq9] at hp0 ⊢
          cases hr9 : e9r.getLsbD 31 <;> cases hrb : rem10.getLsbD 31 <;> cases hv : val.getLsbD 31 <;>
            simp only [hr9, hrb, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at hp0 ⊢ <;> omega
        · refine ⟨1, by decide, h1, val.getLsbD 31, false, fun _ => rfl, ?_⟩
          rw [heq9] at hp1 ⊢
          cases hr9 : e9r.getLsbD 31 <;> cases hrb : rem10.getLsbD 31 <;> cases hv : val.getLsbD 31 <;>
            simp only [hr9, hrb, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at hp1 ⊢ <;> omega
    rcases hci_ex with ⟨ci, hci, hrun, u31, e731, hfx31, hpar31⟩
    rcases (hinv 31 ci hci).mp hrun with ⟨cR, cL, hbits, heq31⟩
    rcases hmk cR cL u31 e731 hfx31 hbits with ⟨e8l, e7l, hm_ok, he8_31, he7_31, hR_eq, hL_eq⟩
    refine ⟨e8l, e7l, hm_ok, ?_⟩
    have hspR := split_mod_pow2_succ (ch32 e9r (e8l ^^^ H32) e7l).toNat 31
    have hspL := split_mod_pow2_succ (ch32 e9l e8l e7l).toNat 31
    have hspM := split_mod_pow2_succ rem10.toNat 31
    rw [Nat.mod_eq_of_lt (ch32 e9r (e8l ^^^ H32) e7l).isLt, hR_eq] at hspR
    rw [Nat.mod_eq_of_lt (ch32 e9l e8l e7l).isLt, hL_eq] at hspL
    rw [Nat.mod_eq_of_lt rem10.isLt, show rem10.toNat.testBit 31 = rem10.getLsbD 31 from rfl] at hspM
    have hR31 : (ch32 e9r (e8l ^^^ H32) e7l).toNat.testBit 31 = (if e9r.getLsbD 31 then !u31 else e731) := by
      change (ch32 e9r (e8l ^^^ H32) e7l).getLsbD 31 = _; unfold ch32
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, he8_31, he7_31, h32_31]
      cases e9r.getLsbD 31 <;> cases u31 <;> cases e731 <;> rfl
    have hL31 : (ch32 e9l e8l e7l).toNat.testBit 31 = (if e9l.getLsbD 31 then u31 else e731) := by
      change (ch32 e9l e8l e7l).getLsbD 31 = _; unfold ch32
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, he8_31, he7_31]
      cases e9l.getLsbD 31 <;> cases u31 <;> cases e731 <;> rfl
    rw [hR31] at hspR; rw [hL31] at hspL
    have hadd : ch32 e9r (e8l ^^^ H32) e7l = ch32 e9l e8l e7l + rem10 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]
      have h232 : 2^32 = 2^31 * 2 := by decide
      have := Nat.mod_lt cR (Nat.two_pow_pos 31); have := Nat.mod_lt cL (Nat.two_pow_pos 31)
      have := Nat.mod_lt rem10.toNat (Nat.two_pow_pos 31)
      have hRc : (ch32 e9r (e8l ^^^ H32) e7l).toNat = cR % 2^31 + (if (if e9r.getLsbD 31 then !u31 else e731) then 2^31 else 0) := hspR
      have hLc : (ch32 e9l e8l e7l).toNat = cL % 2^31 + (if (if e9l.getLsbD 31 then u31 else e731) then 2^31 else 0) := hspL
      rw [hRc, hLc, hspM]
      generalize hR_m : cR % 2^31 = rm at *
      generalize hL_m : cL % 2^31 = lm at *
      generalize hM_m : rem10.toNat % 2^31 = mm at *
      have hLlt : (if (if e9l.getLsbD 31 then u31 else e731) then lm + 2^31 else lm) < 2^32 := by
        cases (if e9l.getLsbD 31 then u31 else e731) <;> simp [h232] <;> omega
      have hRlt : (if (if e9r.getLsbD 31 then !u31 else e731) then rm + 2^31 else rm) < 2^32 := by
        cases (if e9r.getLsbD 31 then !u31 else e731) <;> simp [h232] <;> omega
      have hmod2 : ∀ a b : Nat, a < 2^32 → (a = b ∨ a + 2^32 = b) → a = b % 2^32 := fun a b ha hor => by
        rcases hor with rfl | h
        · exact (Nat.mod_eq_of_lt ha).symm
        · have hm := congrArg (· % 2^32) h; rwa [Nat.add_mod_right, Nat.mod_eq_of_lt ha] at hm
      refine hmod2 _ _ (by cases hfr : (if e9r.getLsbD 31 then !u31 else e731) <;> simp [h232] <;> omega) ?_
      rcases (by omega : ci = 0 ∨ ci = 1) with rfl | rfl <;>
        cases hfr : (if e9r.getLsbD 31 then !u31 else e731) <;>
        cases hfl : (if e9l.getLsbD 31 then u31 else e731) <;>
        cases hrb : rem10.getLsbD 31 <;>
        simp only [hfr, hfl, hrb, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpar31 heq31 ⊢ <;>
        omega
    rw [hadd]; simp only [w32_sub_eq]; rw [BitVec.add_comm (ch32 e9l e8l e7l), BitVec.add_assoc, w32_add_neg, BitVec.add_zero]
  · rintro ⟨e8l, e7l, hm_ok, heq⟩
    have hadd : (ch32 e9r (e8l ^^^ H32) e7l).toNat = ((ch32 e9l e8l e7l).toNat + rem10.toNat) % 2^32 := by
      have h1 : ch32 e9r (e8l ^^^ H32) e7l = ch32 e9l e8l e7l + rem10 := by
        rw [← heq]; simp only [w32_sub_eq]; rw [BitVec.add_comm (ch32 e9l e8l e7l), BitVec.add_assoc, w32_neg_add, BitVec.add_zero]
      have := congrArg BitVec.toNat h1; rwa [BitVec.toNat_add] at this
    let R := (ch32 e9r (e8l ^^^ H32) e7l).toNat; let L := (ch32 e9l e8l e7l).toNat
    have hspR := split_mod_pow2_succ R 31; rw [Nat.mod_eq_of_lt (ch32 e9r (e8l ^^^ H32) e7l).isLt] at hspR
    have hspL := split_mod_pow2_succ L 31; rw [Nat.mod_eq_of_lt (ch32 e9l e8l e7l).isLt] at hspL
    have hspM := split_mod_pow2_succ rem10.toNat 31; rw [Nat.mod_eq_of_lt rem10.isLt, show rem10.toNat.testBit 31 = rem10.getLsbD 31 from rfl] at hspM
    have hbits : ∀ i, i < 31 → ∃ u e7 : Bool,
        (mask.getLsbD i = true → u = val.getLsbD i) ∧
        R.testBit i = (if e9r.getLsbD i then u else e7) ∧
        L.testBit i = (if e9l.getLsbD i then u else e7) := fun i hi =>
      ⟨e8l.getLsbD i, e7l.getLsbD i,
       fun hmi => by simpa [hmi] using congrArg (fun w : W32 => w.getLsbD i) hm_ok,
       by change (ch32 e9r (e8l ^^^ H32) e7l).getLsbD i = _; rw [hch_lt _ _ _ i hi, BitVec.getLsbD_xor, h32_lt31 i hi, Bool.xor_false],
       by change (ch32 e9l e8l e7l).getLsbD i = _; exact hch_lt _ _ _ i hi⟩
    have hci_or : (R % 2^31 + 2^31 = L % 2^31 + rem10.toNat % 2^31 + 0 * 2^31) ∨
                  (R % 2^31 + 2^31 = L % 2^31 + rem10.toNat % 2^31 + 1 * 2^31) := by
      have h232 : 2^32 = 2^31 * 2 := by decide
      have := Nat.mod_lt R (Nat.two_pow_pos 31); have := Nat.mod_lt L (Nat.two_pow_pos 31)
      have := Nat.mod_lt rem10.toNat (Nat.two_pow_pos 31)
      cases hR31 : R.testBit 31 <;> cases hL31 : L.testBit 31 <;> cases hM31 : rem10.getLsbD 31 <;>
        simp [hR31, hL31, hM31] at hspR hspL hspM hadd <;> omega
    have hR31_eq : R.testBit 31 = (if e9r.getLsbD 31 then !(e8l.getLsbD 31) else e7l.getLsbD 31) := by
      change (ch32 e9r (e8l ^^^ H32) e7l).getLsbD 31 = _; unfold ch32
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, h32_31]
      cases e9r.getLsbD 31 <;> cases e8l.getLsbD 31 <;> cases e7l.getLsbD 31 <;> rfl
    have hL31_eq : L.testBit 31 = (if e9l.getLsbD 31 then e8l.getLsbD 31 else e7l.getLsbD 31) := by
      change (ch32 e9l e8l e7l).getLsbD 31 = _; unfold ch32
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
      cases e9l.getLsbD 31 <;> cases e8l.getLsbD 31 <;> cases e7l.getLsbD 31 <;> rfl
    by_cases hl : e9l.getLsbD 31 != e9r.getLsbD 31
    · simp only [hl, ↓reduceIte]
      rcases hci_or with hc0 | hc1
      · have htb := (hinv 31 0 (by decide)).mpr ⟨R, L, hbits, hc0⟩
        simpa using (fun hz => by rw [hz] at htb; simp at htb : r10Dch10MaskedRun e9l e9r rem10 mask val 31 ≠ 0)
      · have htb := (hinv 31 1 (by decide)).mpr ⟨R, L, hbits, hc1⟩
        simpa using (fun hz => by rw [hz] at htb; simp at htb : r10Dch10MaskedRun e9l e9r rem10 mask val 31 ≠ 0)
    · have heq9 : e9l.getLsbD 31 = e9r.getLsbD 31 := by
        cases hl9 : e9l.getLsbD 31 <;> cases hr9 : e9r.getLsbD 31
        · rfl
        · rw [hl9, hr9] at hl; exact absurd (by decide : (false != true) = true) hl
        · rw [hl9, hr9] at hl; exact absurd (by decide : (true != false) = true) hl
        · rfl
      have hsum_eq : R = L + rem10.toNat ∨ R + 2^32 = L + rem10.toNat := by
        have hL_lt : L < 2^32 := (ch32 e9l e8l e7l).isLt; have hM_lt : rem10.toNat < 2^32 := rem10.isLt
        by_cases hlt : L + rem10.toNat < 2^32
        · left; rwa [Nat.mod_eq_of_lt hlt] at hadd
        · right
          have hsub_lt : L + rem10.toNat - 2^32 < 2^32 := by omega
          have hm : (L + rem10.toNat) % 2^32 = L + rem10.toNat - 2^32 := by
            have hadd_eq : L + rem10.toNat = (L + rem10.toNat - 2^32) + 2^32 := by omega
            have hm1 := congrArg (· % 2^32) hadd_eq
            rwa [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hm1
          rw [hm] at hadd; omega
      have h232 : 2^32 = 2^31 * 2 := by decide
      have := Nat.mod_lt R (Nat.two_pow_pos 31); have := Nat.mod_lt L (Nat.two_pow_pos 31)
      have := Nat.mod_lt rem10.toNat (Nat.two_pow_pos 31)
      rw [hR31_eq] at hspR; rw [hL31_eq] at hspL
      rw [ite_eq_right (fun h => absurd h hl), Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
          show ((_ &&& 1) != 0) = _ from mask_bit_eq _ 0, show ((_ &&& 2) != 0) = _ from mask_bit_eq _ 1]
      rcases hci_or with hc0 | hc1
      · left; refine ⟨(hinv 31 0 (by decide)).mpr ⟨R, L, hbits, hc0⟩, ?_⟩
        rw [heq9] at hspL ⊢
        rcases hsum_eq with hs | hs <;>
          cases hr9 : e9r.getLsbD 31 <;> cases hu : e8l.getLsbD 31 <;> cases he7 : e7l.getLsbD 31 <;>
          cases hrb : rem10.getLsbD 31 <;>
          simp only [hr9, hu, he7, hrb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mul] at hspR hspL hspM hc0 hs ⊢ <;>
          first | decide | omega
      · right; refine ⟨(hinv 31 1 (by decide)).mpr ⟨R, L, hbits, hc1⟩, ?_⟩
        rw [heq9] at hspL ⊢
        rcases hsum_eq with hs | hs <;>
          cases hr9 : e9r.getLsbD 31 <;> cases hu : e8l.getLsbD 31 <;> cases he7 : e7l.getLsbD 31 <;>
          cases hrb : rem10.getLsbD 31 <;>
          simp only [hr9, hu, he7, hrb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.one_mul] at hspR hspL hspM hc1 hs ⊢ <;>
          first | decide | omega

#print axioms r10_dch10_masked_ok_iff

/- ==========================================================================
   THEOREM 10: Joint dW[18] == 0 + R10 exact dCh10 soundness & completeness
   ========================================================================== -/
/--
The joint inverter `dw18T0WithR10Dp` returns `true` iff there exist
`(E8L, E7L)` satisfying BOTH `dw18ChTerm(E10L, E10R, E8L) + rBase = 0` AND
`ch32(E9R, E8L ^ H32, E7L) - ch32(E9L, E8L, E7L) = rem10` (mod `2^32`).

Practical Use: Certifies `dw18_t0_with_r10_carry_dp` in `src/dw18_modnaf1_inv.h`
as exact (0-FN, 0-FP) across all `2^192` 6-word inputs.
-/
theorem dw18_t0_with_r10_carry_dp_iff (el10 er10 e9l e9r rBase rem10 : W32) :
    dw18T0WithR10Dp el10 er10 e9l e9r rBase rem10 = true ↔
      ∃ e8l e7l : W32,
        dw18ChTerm el10 er10 e8l + rBase = 0#32 ∧
        ch32 e9r (e8l ^^^ H32) e7l - ch32 e9l e8l e7l = rem10 := by
  unfold dw18T0WithR10Dp; rw [Bool.and_eq_true, r10_dch10_masked_ok_iff]
  have hval : t0InvVal el10 er10 rBase &&& xE10Mask el10 er10 = t0InvVal el10 er10 rBase := by
    unfold t0InvVal; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and]; cases (xE10Mask el10 er10).getLsbD k <;> simp
  constructor
  · rintro ⟨ht0, e8l, e7l, hm, hr10⟩; rw [hval] at hm
    exact ⟨e8l, e7l, (dw18_exact_t0_inv_fiber_exact el10 er10 rBase e8l ht0).mpr hm, hr10⟩
  · rintro ⟨e8l, e7l, hd, hr10⟩
    have ht0 := (dw18_exact_t0_inv_iff el10 er10 rBase).mp ⟨e8l, hd⟩
    refine ⟨ht0, e8l, e7l, ?_, hr10⟩; rw [hval]
    exact (dw18_exact_t0_inv_fiber_exact el10 er10 rBase e8l ht0).mp hd

#print axioms dw18_t0_with_r10_carry_dp_iff

/- ==========================================================================
   THEOREM 11: Constructive real-core #0, mod_naf == 1, and UNSAT witnesses
   ========================================================================== -/
/--
Kernel-verified witnesses on real SHA-256 R=39 verified core #0 (`cores_585`
row 0: `EL10=0xf8c59781, ER10=0x66360a36, E9L=0xb253f164, E9R=0x23441124,
E8L=0x3024f156, rBase=0x701f6f16, rem10=0x6f163fc0`):
  1. `T = 0` inverter returns `true`, pinned fiber matches true `E8L`,
     `dw18ChTerm + rBase = 0`, `modNaf1Dp = true`, and joint `R10 + T=0`
     returns `true`.
  2. Perturbing `rBase` by `+8` hits `mod_naf == 1` (`d = +8`) while failing `T = 0`.
  3. Perturbing `rBase` by `^ 0x55aa33cc` kills all 64 `mod_naf <= 1` targets.

Practical Use: Concrete end-to-end kernel regression anchor tying the abstract
theorems directly to a verified 39-round SHA-256 collision core.
-/
private def modNaf1Step4 (s0 xe10 : W32) (k st : Nat) : Nat :=
  let s1 := modNaf1Step (s0.getLsbD k) (xe10.getLsbD k) st
  let s2 := modNaf1Step (s0.getLsbD (k + 1)) (xe10.getLsbD (k + 1)) s1
  let s3 := modNaf1Step (s0.getLsbD (k + 2)) (xe10.getLsbD (k + 2)) s2
  modNaf1Step (s0.getLsbD (k + 3)) (xe10.getLsbD (k + 3)) s3

private theorem modNaf1Run_step4 (s0 xe10 : W32) (k : Nat) :
    modNaf1Run s0 xe10 (k + 4) = modNaf1Step4 s0 xe10 k (modNaf1Run s0 xe10 k) := rfl

private theorem real_core0_r10_ok :
    r10Dch10MaskedOk 0xb253f164#32 0x23441124#32 0x6f163fc0#32
      (xE10Mask 0xf8c59781#32 0x66360a36#32)
      (t0InvVal 0xf8c59781#32 0x66360a36#32 0x701f6f16#32) = true := by
  let e9l : W32 := 0xb253f164#32
  let e9r : W32 := 0x23441124#32
  let rem : W32 := 0x6f163fc0#32
  let msk : W32 := 0x9ef39db7#32
  let val : W32 := 0x10209116#32
  have hmsk : xE10Mask 0xf8c59781#32 0x66360a36#32 = msk := by decide
  have hval : t0InvVal 0xf8c59781#32 0x66360a36#32 0x701f6f16#32 = val := by decide
  rw [hmsk, hval]
  have h8 : r10Dch10MaskedRun e9l e9r rem msk val 8 = 1 := by
    change r10Dch10MaskedRun e9l e9r rem msk val 8 = 1; decide
  have h16 : r10Dch10MaskedRun e9l e9r rem msk val 16 = 3 := by
    have : r10Dch10MaskedRun e9l e9r rem msk val 16 =
        r10Dch10MaskedStep (e9l.getLsbD 15) (e9r.getLsbD 15) (rem.getLsbD 15) (msk.getLsbD 15) (val.getLsbD 15)
        (r10Dch10MaskedStep (e9l.getLsbD 14) (e9r.getLsbD 14) (rem.getLsbD 14) (msk.getLsbD 14) (val.getLsbD 14)
        (r10Dch10MaskedStep (e9l.getLsbD 13) (e9r.getLsbD 13) (rem.getLsbD 13) (msk.getLsbD 13) (val.getLsbD 13)
        (r10Dch10MaskedStep (e9l.getLsbD 12) (e9r.getLsbD 12) (rem.getLsbD 12) (msk.getLsbD 12) (val.getLsbD 12)
        (r10Dch10MaskedStep (e9l.getLsbD 11) (e9r.getLsbD 11) (rem.getLsbD 11) (msk.getLsbD 11) (val.getLsbD 11)
        (r10Dch10MaskedStep (e9l.getLsbD 10) (e9r.getLsbD 10) (rem.getLsbD 10) (msk.getLsbD 10) (val.getLsbD 10)
        (r10Dch10MaskedStep (e9l.getLsbD 9) (e9r.getLsbD 9) (rem.getLsbD 9) (msk.getLsbD 9) (val.getLsbD 9)
        (r10Dch10MaskedStep (e9l.getLsbD 8) (e9r.getLsbD 8) (rem.getLsbD 8) (msk.getLsbD 8) (val.getLsbD 8) (r10Dch10MaskedRun e9l e9r rem msk val 8)))))))) := rfl
    rw [this, h8]; decide
  have h24 : r10Dch10MaskedRun e9l e9r rem msk val 24 = 2 := by
    have : r10Dch10MaskedRun e9l e9r rem msk val 24 =
        r10Dch10MaskedStep (e9l.getLsbD 23) (e9r.getLsbD 23) (rem.getLsbD 23) (msk.getLsbD 23) (val.getLsbD 23)
        (r10Dch10MaskedStep (e9l.getLsbD 22) (e9r.getLsbD 22) (rem.getLsbD 22) (msk.getLsbD 22) (val.getLsbD 22)
        (r10Dch10MaskedStep (e9l.getLsbD 21) (e9r.getLsbD 21) (rem.getLsbD 21) (msk.getLsbD 21) (val.getLsbD 21)
        (r10Dch10MaskedStep (e9l.getLsbD 20) (e9r.getLsbD 20) (rem.getLsbD 20) (msk.getLsbD 20) (val.getLsbD 20)
        (r10Dch10MaskedStep (e9l.getLsbD 19) (e9r.getLsbD 19) (rem.getLsbD 19) (msk.getLsbD 19) (val.getLsbD 19)
        (r10Dch10MaskedStep (e9l.getLsbD 18) (e9r.getLsbD 18) (rem.getLsbD 18) (msk.getLsbD 18) (val.getLsbD 18)
        (r10Dch10MaskedStep (e9l.getLsbD 17) (e9r.getLsbD 17) (rem.getLsbD 17) (msk.getLsbD 17) (val.getLsbD 17)
        (r10Dch10MaskedStep (e9l.getLsbD 16) (e9r.getLsbD 16) (rem.getLsbD 16) (msk.getLsbD 16) (val.getLsbD 16) (r10Dch10MaskedRun e9l e9r rem msk val 16)))))))) := rfl
    rw [this, h16]; decide
  have h31 : r10Dch10MaskedRun e9l e9r rem msk val 31 = 1 := by
    have : r10Dch10MaskedRun e9l e9r rem msk val 31 =
        r10Dch10MaskedStep (e9l.getLsbD 30) (e9r.getLsbD 30) (rem.getLsbD 30) (msk.getLsbD 30) (val.getLsbD 30)
        (r10Dch10MaskedStep (e9l.getLsbD 29) (e9r.getLsbD 29) (rem.getLsbD 29) (msk.getLsbD 29) (val.getLsbD 29)
        (r10Dch10MaskedStep (e9l.getLsbD 28) (e9r.getLsbD 28) (rem.getLsbD 28) (msk.getLsbD 28) (val.getLsbD 28)
        (r10Dch10MaskedStep (e9l.getLsbD 27) (e9r.getLsbD 27) (rem.getLsbD 27) (msk.getLsbD 27) (val.getLsbD 27)
        (r10Dch10MaskedStep (e9l.getLsbD 26) (e9r.getLsbD 26) (rem.getLsbD 26) (msk.getLsbD 26) (val.getLsbD 26)
        (r10Dch10MaskedStep (e9l.getLsbD 25) (e9r.getLsbD 25) (rem.getLsbD 25) (msk.getLsbD 25) (val.getLsbD 25)
        (r10Dch10MaskedStep (e9l.getLsbD 24) (e9r.getLsbD 24) (rem.getLsbD 24) (msk.getLsbD 24) (val.getLsbD 24) (r10Dch10MaskedRun e9l e9r rem msk val 24))))))) := rfl
    rw [this, h24]; decide
  unfold r10Dch10MaskedOk; change (let m31 := r10Dch10MaskedRun e9l e9r rem msk val 31; _); rw [h31]; decide

theorem real_core0_and_modnaf1_constructive_witness :
    let el10 : W32 := 0xf8c59781#32
    let er10 : W32 := 0x66360a36#32
    let e9l  : W32 := 0xb253f164#32
    let e9r  : W32 := 0x23441124#32
    let e8l  : W32 := 0x3024f156#32
    let rb   : W32 := 0x701f6f16#32
    let rem  : W32 := 0x6f163fc0#32
    t0InvCheck el10 er10 rb = true ∧
    (e8l &&& xE10Mask el10 er10) = t0InvVal el10 er10 rb ∧
    dw18ChTerm el10 er10 e8l + rb = 0#32 ∧
    modNaf1Dp el10 er10 rb = true ∧
    dw18T0WithR10Dp el10 er10 e9l e9r rb rem = true ∧
    (t0InvCheck el10 er10 (rb + 8#32) = false ∧ modNaf1Dp el10 er10 (rb + 8#32) = true) ∧
    modNaf1Dp el10 er10 (rb ^^^ 0x55aa33cc#32) = false := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ⟨by decide, ?_⟩, ?_⟩
  · exact (dw18_modnaf1_dp_iff_exists_target _ _ _).mpr ⟨0x3024f156#32, Or.inl (by decide)⟩
  · unfold dw18T0WithR10Dp; rw [Bool.and_eq_true]; exact ⟨by decide, real_core0_r10_ok⟩
  · exact (dw18_modnaf1_dp_iff_exists_target _ _ _).mpr
      ⟨0x3024f156#32, Or.inr ⟨3, by decide, Or.inl (by decide)⟩⟩
  · unfold modNaf1Dp
    let s0 := s0Param 0xf8c59781#32 0x66360a36#32 (0x701f6f16#32 ^^^ 0x55aa33cc#32)
    let xe := xE10Mask 0xf8c59781#32 0x66360a36#32
    have h4  : modNaf1Run s0 xe 4 = modNaf1Step4 s0 xe 0 1 := rfl
    have h8  : modNaf1Run s0 xe 8 = modNaf1Step4 s0 xe 4 (modNaf1Run s0 xe 4) := rfl
    have h12 : modNaf1Run s0 xe 12 = modNaf1Step4 s0 xe 8 (modNaf1Run s0 xe 8) := rfl
    have h16 : modNaf1Run s0 xe 16 = modNaf1Step4 s0 xe 12 (modNaf1Run s0 xe 12) := rfl
    have h20 : modNaf1Run s0 xe 20 = modNaf1Step4 s0 xe 16 (modNaf1Run s0 xe 16) := rfl
    have h24 : modNaf1Run s0 xe 24 = modNaf1Step4 s0 xe 20 (modNaf1Run s0 xe 20) := rfl
    have h28 : modNaf1Run s0 xe 28 = modNaf1Step4 s0 xe 24 (modNaf1Run s0 xe 24) := rfl
    have h32 : modNaf1Run s0 xe 32 = modNaf1Step4 s0 xe 28 (modNaf1Run s0 xe 28) := rfl
    have hs0 : s0 = s0Param 0xf8c59781#32 0x66360a36#32 (0x701f6f16#32 ^^^ 0x55aa33cc#32) := rfl
    change (modNaf1Run s0 xe 32 != 0) = false
    rw [h32, h28, h24, h20, h16, h12, h8, h4]
    have c4 : modNaf1Step4 s0 xe 0 1 = 12 := by decide
    have c8 : modNaf1Step4 s0 xe 4 12 = 0 := by decide
    rw [c4, c8]; simp [modNaf1Step4, modNaf1Step]

#print axioms real_core0_and_modnaf1_constructive_witness

end Sha256R39Dw18ModNaf1CarryAutomatonProofs
