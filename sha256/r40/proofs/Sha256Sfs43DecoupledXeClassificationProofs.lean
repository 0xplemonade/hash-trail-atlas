/-!
  Sfs43DecoupledXeClassificationProofs.lean

  Pure-kernel Lean 4 formalization (0 imports, 0 sorry, 0 axiom, 0 native_decide, 0 bv_omega)
  of the H174 / H190 SHA-256 SFS decoupled (xA, xE) r = K - 3 classification theorems:

  1. Exact FIPS 180-4 r = K - 3 5-state carry-reachability DP (`CMask` / `canCancelS1Ch`)
     and complete soundness theorem `s1ChEq_implies_canCancelS1Ch` / `rK3Eq_implies_canCancelS1Ch`.
  2. Formal proof that `DK = 0x0007f03f, xE = 0x00081041` (pop = 4) is unconditionally
     UNSAT at r = K - 3 (both via carry-DP and via direct magnitude bound).
  3. Complete classification over ALL `E : BitVec 32` of `popcount32 (E ^^^ (E + 0x0007f03f#32)) ≤ 6`
     into the exact 15 masks, proving `xE = 0x00083043#32` is the UNIQUE pop ≤ 6 SAT mask at
     r = K - 3 (with explicit witness and exact factored 16/256 S1 sign-pattern count), and
     `xA = 0x00081041#32` is the UNIQUE minimum-weight (pop = 4) mask for `DK = 0x0007f03f#32`.
  4. Complete classification of ALL 32 cyclic rotations of `0x00fe07e0#32` at r = K - 3:
     - 0/32 rotations of `xA = 0x01020820#32` (pop = 4) are SAT.
     - Exactly 28/32 rotations of `xE = 0x01060860#32` (pop = 6) are SAT (explicit witnesses),
       and exactly 4/32 (`r ∈ {5, 6, 7, 25}`) are unconditionally UNSAT mod 2^32.
  5. Concrete decoupled `(xA_pop4, xE_pop6)` FIPS 180-4 `C1..C5` + `r = K - 3` witnesses for:
     - `rot25+ #3` (`DK = 0x0007f03f, xA = 0x00081041, xE = 0x00083043`)
     - `43R_H190_103f0008` (`DK = 0x103f0008, xA = 0x10410008, xE = 0x30430008`)
     - `43R_H190_103efff8` (`DK = 0x103efff8, xA = 0x10410008, xE = 0x30430008`)
     - `43R_H121_ROT11-`   (`DK = 0x0fc0fff8, xA = 0x10410008, xE = 0x30430008`)

  Explicit Attributions:
    - Jeremy Benisek (CyberAxe @Jbenisek, Jbenisek/sha256-42r-sfs-collision, FUSE-29, rot25+_e1f7)
    - Dariia Porechna (@dariolina, valid Yukon ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Lamb (@lamb356)
    - AIMind (40R FUSE-27)
    - Li-Liu-Wang (39R SFS, EUROCRYPT 2024)
    - Mendel-Nad-Schlaeffer (38R SFS, EUROCRYPT 2013)
-/

namespace Sha256Sfs43DecoupledXeClassification

/-! ## Section 1: Exact FIPS 180-4 Primitives -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  let k := n % 32
  if k = 0 then x else (x >>> k) ||| (x <<< (32 - k))

def rotl32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  let k := n % 32
  if k = 0 then x else (x <<< k) ||| (x >>> (32 - k))

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def Ch (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def Maj (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def popcountNat (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if x.testBit n then 1 else 0) + popcountNat x n

def popcountFast : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, x, acc => popcountFast n (x / 2) (acc + x % 2)

def popcount32 (x : BitVec 32) : Nat :=
  popcountFast 32 x.toNat 0

private theorem testBit0_eq (y : Nat) : y.testBit 0 = (y % 2 == 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [Nat.pow_zero, Nat.div_one]
  cases h : y % 2 with
  | zero => simp
  | succ k =>
      have hk : y % 2 < 2 := Nat.mod_lt y (by decide)
      have : k = 0 := by omega
      subst this; simp

private theorem popcountNat_bit0_ge1 (y n : Nat) (hn : 1 ≤ n) (h0 : y.testBit 0 = true) :
    1 ≤ popcountNat y n := by
  induction n with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simp [popcountNat, h0]
      | succ r =>
          have hih : 1 ≤ popcountNat y (r + 1) := ih (by omega)
          change 1 ≤ (if y.testBit (r + 1) then 1 else 0) + popcountNat y (r + 1)
          omega

private theorem popcountNat_div2 (m y : Nat) :
    popcountNat (y / 2) m =
      (if y.testBit 0 then popcountNat y (m + 1) - 1 else popcountNat y (m + 1)) := by
  induction m with
  | zero =>
      rw [testBit0_eq]
      simp only [popcountNat]
      have hb : y % 2 < 2 := Nat.mod_lt y (by decide)
      rcases Nat.eq_zero_or_pos (y % 2) with h | h
      · simp [h]
      · have h1 : y % 2 = 1 := by omega
        simp [h1]
  | succ j ihj =>
      have htb : (y / 2).testBit j = y.testBit (j + 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.div_div_eq_div_mul]
      have hstep : popcountNat y (j + 2) =
          (if y.testBit (j + 1) then 1 else 0) + popcountNat y (j + 1) := rfl
      rw [show popcountNat (y / 2) (j + 1) = (if (y / 2).testBit j then 1 else 0) + popcountNat (y / 2) j from rfl,
          htb, ihj, hstep]
      cases h0 : y.testBit 0
      · simp
      · have hge1 : 1 ≤ popcountNat y (j + 1) := popcountNat_bit0_ge1 y (j + 1) (by omega) h0
        simp only [↓reduceIte]; omega

private theorem popcountFast_eq_aux (n : Nat) :
    ∀ (x acc : Nat), popcountFast n x acc = acc + popcountNat x n := by
  induction n with
  | zero => intro x acc; simp [popcountFast, popcountNat]
  | succ k ih =>
      intro x acc
      simp only [popcountFast]
      rw [ih (x / 2) (acc + x % 2), popcountNat_div2 k x, testBit0_eq]
      have hb : x % 2 < 2 := Nat.mod_lt x (by decide)
      rcases Nat.eq_zero_or_pos (x % 2) with h | h
      · simp [h]
      · have hx1 : x % 2 = 1 := by omega
        have ht0 : x.testBit 0 = true := by rw [testBit0_eq, hx1]; rfl
        have hge1 : 1 ≤ popcountNat x (k + 1) := popcountNat_bit0_ge1 x (k + 1) (by omega) ht0
        simp only [hx1, beq_self_eq_true, ↓reduceIte]; omega

private theorem popcount32_eq_popcountNat (x : BitVec 32) :
    popcount32 x = popcountNat x.toNat 32 := by
  unfold popcount32
  simpa using popcountFast_eq_aux 32 x.toNat 0

/-- Exact r = K - 3 differential cancellation predicate for additive difference `dk`. -/
def rK3Eq (dk e23 e22 e21 : BitVec 32) : Prop :=
  (S1 (e23 + dk) - S1 e23) + (Ch (e23 + dk) e22 e21 - Ch e23 e22 e21) = 0#32

/-- Exact r = K - 3 differential cancellation predicate for XOR mask `x`. -/
def s1ChEq (x e1 f g : BitVec 32) : Prop :=
  (S1 (e1 ^^^ x) - S1 e1) + (Ch (e1 ^^^ x) f g - Ch e1 f g) = 0#32

/-- Exact C1..C5 Stage-0 constraints with decoupled `xA` at r = tp + 3. -/
def c1c5Ok (dk xa dw17 a_p3 a_p2 a_p1 a_p0 a_m1 a_m2 e_p2 e_p1 e_p0 e_m1 e_m2 : BitVec 32) : Bool :=
  let a2_p3 := a_p3 + dk
  let X := (S0 a_p3 + Maj a_p3 a_p2 a_p1) - (S0 a2_p3 + Maj a2_p3 a_p2 a_p1)
  let a2_p0 := a_p0 - X
  let e2_p0 := e_p0 + X
  ((a_p3 ^^^ a2_p3) == xa) &&
  (X != 0#32) &&
  ((Maj a_p2 a_p1 a_p0 - Maj a_p2 a_p1 a2_p0) == (0#32 - dk)) &&
  (Ch e_p2 e_p1 e_p0 == Ch e_p2 e_p1 e2_p0) &&
  (Maj a_p1 a_p0 a_m1 == Maj a_p1 a2_p0 a_m1) &&
  ((Ch e_p1 e_p0 e_m1 - Ch e_p1 e2_p0 e_m1) == dk) &&
  (a_m2 == (e_p2 - (a_p2 - (S0 a_p1 + Maj a_p1 a_p0 a_m1)))) &&
  ((S0 a_p0 + Maj a_p0 a_m1 a_m2) == (S0 a2_p0 + Maj a2_p0 a_m1 a_m2)) &&
  (((S1 e2_p0 + Ch e2_p0 e_m1 e_m2) - (S1 e_p0 + Ch e_p0 e_m1 e_m2)) == dw17)

theorem rK3Eq_to_s1ChEq (dk e23 e22 e21 : BitVec 32) (h : rK3Eq dk e23 e22 e21) :
    s1ChEq (e23 ^^^ (e23 + dk)) e23 e22 e21 := by
  unfold s1ChEq rK3Eq at *
  have hx : e23 ^^^ (e23 ^^^ (e23 + dk)) = e23 + dk := by
    ext i; simp [BitVec.getElem_xor]
  simpa [hx] using h

/-! ## Section 2: Exact Mod 2^32 5-State Carry DP (`CMask`) & Soundness Proof -/

structure CMask where
  c0 : Bool
  c1 : Bool
  c2 : Bool
  c3 : Bool
  c4 : Bool

def CMask.get (m : CMask) : Int → Bool
  | -2 => m.c0
  | -1 => m.c1
  |  0 => m.c2
  |  1 => m.c3
  |  2 => m.c4
  |  _ => false

def CMask.any (m : CMask) : Bool :=
  m.c0 || m.c1 || m.c2 || m.c3 || m.c4

def stepCM (hs hx : Bool) (m : CMask) : CMask :=
  match hs, hx with
  | false, false => ⟨false, m.c0, m.c2, m.c4, false⟩
  | false, true  => ⟨false, m.c0 || m.c1, m.c1 || m.c2 || m.c3, m.c3 || m.c4, false⟩
  | true,  false => ⟨false, m.c1, m.c1 || m.c3, m.c3, false⟩
  | true,  true  => ⟨m.c0, m.c0 || m.c1 || m.c2, m.c0 || m.c1 || m.c2 || m.c3 || m.c4, m.c2 || m.c3 || m.c4, m.c4⟩

def runCM : Nat → Nat → Nat → CMask → CMask
  | 0, _, _, m => m
  | n + 1, sx, x, m => runCM n (sx / 2) (x / 2) (stepCM (sx % 2 == 1) (x % 2 == 1) m)

def runCMHead (sx x : Nat) : Nat → CMask → CMask
  | 0, m => m
  | b + 1, m => stepCM ((sx / 2 ^ b) % 2 == 1) ((x / 2 ^ b) % 2 == 1) (runCMHead sx x b m)

private theorem runCM_eq_head (n : Nat) :
    ∀ (sx x : Nat) (m : CMask), runCM n sx x m = runCMHead sx x n m := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
      intro sx x m
      simp only [runCM]
      rw [ih (sx / 2) (x / 2)]
      have hshift : ∀ (j : Nat) (s y : Nat) (a : CMask),
          runCMHead (s / 2) (y / 2) j (stepCM (s % 2 == 1) (y % 2 == 1) a) =
          runCMHead s y (j + 1) a := by
        intro j s y a
        induction j with
        | zero => simp [runCMHead]
        | succ r ihr =>
            simp only [runCMHead, ihr, Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.div_div_eq_div_mul]
      exact hshift k sx x m

/-- Exact mod 2^32 necessary condition for `ΔS1(x) + ΔCh(x) ≡ 0 (mod 2^32)` (`c0 = 0`). -/
def canCancelS1Ch (x : BitVec 32) : Bool :=
  (runCM 32 (S1 x).toNat x.toNat ⟨false, false, true, false, false⟩).any

private theorem get_stepCM_of_mem
    (hs hx : Bool) (m : CMask) (ci sv cv : Int)
    (hci_lo : -2 ≤ ci) (hci_hi : ci ≤ 2)
    (hm : m.get ci = true)
    (hsv : if hs then sv = -1 ∨ sv = 1 else sv = 0)
    (hcv : if hx then cv = -1 ∨ cv = 0 ∨ cv = 1 else cv = 0)
    (heven : (ci + sv + cv) % 2 = 0) :
    (stepCM hs hx m).get ((ci + sv + cv) / 2) = true := by
  have hci_cases : ci = -2 ∨ ci = -1 ∨ ci = 0 ∨ ci = 1 ∨ ci = 2 := by omega
  rcases hci_cases with rfl | rfl | rfl | rfl | rfl <;>
  cases hs <;> cases hx <;>
  simp only [↓reduceIte, Bool.false_eq_true] at hsv hcv <;>
  (try rcases hsv with rfl | rfl) <;>
  (try subst hsv) <;>
  (try rcases hcv with rfl | rfl | rfl) <;>
  (try subst hcv) <;>
  first | omega | (simp_all [stepCM, CMask.get])

private theorem any_true_of_get (m : CMask) (ci : Int) (hlo : -2 ≤ ci) (hhi : ci ≤ 2)
    (hg : m.get ci = true) : m.any = true := by
  have hcases : ci = -2 ∨ ci = -1 ∨ ci = 0 ∨ ci = 1 ∨ ci = 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp_all [CMask.any, CMask.get]

private theorem rotr32_xor (a b : BitVec 32) (n : Nat) :
    rotr32 (a ^^^ b) n = rotr32 a n ^^^ rotr32 b n := by
  unfold rotr32
  dsimp only
  by_cases h0 : n % 32 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hk_lt : n % 32 < 32 := Nat.mod_lt n (by decide)
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft]
    by_cases h1 : i < 32 - n % 32
    · by_cases h2 : i < n % 32
      · simp [h1]
      · simp [h1]
    · by_cases h2 : i < n % 32
      · have hge : 32 ≤ n % 32 + i := by omega
        have ha0 : a.getLsbD (n % 32 + i) = false := BitVec.getLsbD_of_ge a (n % 32 + i) hge
        have hb0 : b.getLsbD (n % 32 + i) = false := BitVec.getLsbD_of_ge b (n % 32 + i) hge
        simp [h1, ha0, hb0]
      · have hge : 32 ≤ n % 32 + i := by omega
        have ha0 : a.getLsbD (n % 32 + i) = false := BitVec.getLsbD_of_ge a (n % 32 + i) hge
        have hb0 : b.getLsbD (n % 32 + i) = false := BitVec.getLsbD_of_ge b (n % 32 + i) hge
        simp [h1, ha0, hb0]

private theorem S1_xor (a b : BitVec 32) : S1 (a ^^^ b) = S1 a ^^^ S1 b := by
  unfold S1
  rw [rotr32_xor a b 6, rotr32_xor a b 11, rotr32_xor a b 25]
  ext i hi
  simp only [BitVec.getElem_xor]
  cases (rotr32 a 6)[i] <;> cases (rotr32 b 6)[i] <;>
  cases (rotr32 a 11)[i] <;> cases (rotr32 b 11)[i] <;>
  cases (rotr32 a 25)[i] <;> cases (rotr32 b 25)[i] <;> rfl

private def diffPrefix (a b : BitVec 32) : Nat → Int
  | 0 => 0
  | n + 1 =>
      diffPrefix a b n +
        ((if a.getLsbD n then (1 : Int) else 0) - (if b.getLsbD n then (1 : Int) else 0)) *
        (2 ^ n : Nat)

private theorem nat_mod_pow2_succ (x k : Nat) :
    x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := by
  have h1 : x = x % 2 ^ k + 2 ^ k * (x / 2 ^ k) := (Nat.mod_add_div x (2 ^ k)).symm
  have h2 : x / 2 ^ k = (x / 2 ^ k) % 2 + 2 * ((x / 2 ^ k) / 2) := (Nat.mod_add_div (x / 2 ^ k) 2).symm
  have ha : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
  have hb : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlt : x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) < 2 ^ k * 2 := by
    have hcases : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
    rcases hcases with h | h <;> rw [h] <;> omega
  rw [Nat.pow_succ]
  have heq : x = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) + (2 ^ k * 2) * ((x / 2 ^ k) / 2) := by
    calc x = x % 2 ^ k + 2 ^ k * (x / 2 ^ k) := h1
      _ = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2 + 2 * ((x / 2 ^ k) / 2)) := by rw [← h2]
      _ = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) + (2 ^ k * 2) * ((x / 2 ^ k) / 2) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  have hstep : (x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) + (2 ^ k * 2) * ((x / 2 ^ k) / 2)) % (2 ^ k * 2) =
      x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  calc x % (2 ^ k * 2)
      = (x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) + (2 ^ k * 2) * ((x / 2 ^ k) / 2)) % (2 ^ k * 2) :=
          congrArg (· % (2 ^ k * 2)) heq
    _ = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := hstep

private theorem bv_getLsbD_eq_div_mod (w : BitVec 32) (k : Nat) (hk : k < 32) :
    w.getLsbD k = ((w.toNat / 2 ^ k) % 2 == 1) := by
  rw [BitVec.getLsbD_eq_getElem hk, BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq]
  cases h : (w.toNat / 2 ^ k) % 2 with
  | zero => simp
  | succ r =>
      have hb : (w.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have : r = 0 := by omega
      subst this; simp

private theorem prefix_eq_mod (w : BitVec 32) (k : Nat) (hk : k < 32) :
    (w.toNat % 2 ^ (k + 1) : Nat) =
      (w.toNat % 2 ^ k) + (if w.getLsbD k then 2 ^ k else 0) := by
  rw [nat_mod_pow2_succ, bv_getLsbD_eq_div_mod w k hk]
  have hb : (w.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases Nat.eq_zero_or_pos ((w.toNat / 2 ^ k) % 2) with h0 | h1
  · simp [h0]
  · have h1' : (w.toNat / 2 ^ k) % 2 = 1 := by omega
    simp [h1']

private theorem diffPrefix_eq_sub_mod (a b : BitVec 32) :
    ∀ n, n ≤ 32 → diffPrefix a b n = ((a.toNat % 2 ^ n : Nat) : Int) - ((b.toNat % 2 ^ n : Nat) : Int)
  | 0, _ => by simp [diffPrefix]
  | k + 1, hk => by
      simp only [diffPrefix]
      rw [diffPrefix_eq_sub_mod a b k (by omega)]
      rw [prefix_eq_mod a k (by omega), prefix_eq_mod b k (by omega)]
      cases a.getLsbD k <;> cases b.getLsbD k <;> simp <;> omega

private theorem diffPrefix_32_eq_int (a b : BitVec 32) :
    diffPrefix a b 32 = (a.toNat : Int) - (b.toNat : Int) := by
  have h := diffPrefix_eq_sub_mod a b 32 (by omega)
  have ha : a.toNat % 2 ^ 32 = a.toNat := Nat.mod_eq_of_lt a.isLt
  have hb : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt b.isLt
  simpa [ha, hb] using h

private theorem s1ChEq_dvd_pow2 (x e1 f g : BitVec 32) (h : s1ChEq x e1 f g) :
    ((2 ^ 32 : Nat) : Int) ∣
      (diffPrefix (S1 (e1 ^^^ x)) (S1 e1) 32 + diffPrefix (Ch (e1 ^^^ x) f g) (Ch e1 f g) 32) := by
  rw [diffPrefix_32_eq_int, diffPrefix_32_eq_int]
  unfold s1ChEq at h
  have hn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_zero] at hn
  let a1 := (S1 (e1 ^^^ x)).toNat
  let b1 := (S1 e1).toNat
  let a2 := (Ch (e1 ^^^ x) f g).toNat
  let b2 := (Ch e1 f g).toNat
  have ha1 : a1 < 2 ^ 32 := (S1 (e1 ^^^ x)).isLt
  have hb1 : b1 < 2 ^ 32 := (S1 e1).isLt
  have ha2 : a2 < 2 ^ 32 := (Ch (e1 ^^^ x) f g).isLt
  have hb2 : b2 < 2 ^ 32 := (Ch e1 f g).isLt
  have hadd : (2 ^ 32 - b1 + a1 + (2 ^ 32 - b2 + a2)) % 2 ^ 32 = 0 := by
    have hL := Nat.add_mod (2 ^ 32 - b1 + a1) (2 ^ 32 - b2 + a2) (2 ^ 32)
    rw [hL]; exact hn
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hadd
  refine ⟨(k : Int) - 2, ?_⟩
  omega

/-- Exact soundness theorem: any mod 2^32 `ΔS1 + ΔCh = 0` solution forces `canCancelS1Ch x = true`. -/
theorem s1ChEq_implies_canCancelS1Ch (x e1 f g : BitVec 32) (h : s1ChEq x e1 f g) :
    canCancelS1Ch x = true := by
  have hdvd32 := s1ChEq_dvd_pow2 x e1 f g h
  let d (n : Nat) : Int :=
    diffPrefix (S1 (e1 ^^^ x)) (S1 e1) n + diffPrefix (Ch (e1 ^^^ x) f g) (Ch e1 f g) n
  have hbit_bound : ∀ n, n < 32 →
      let sv : Int := (if (S1 (e1 ^^^ x)).getLsbD n then 1 else 0) - (if (S1 e1).getLsbD n then 1 else 0)
      let cv : Int := (if (Ch (e1 ^^^ x) f g).getLsbD n then 1 else 0) - (if (Ch e1 f g).getLsbD n then 1 else 0)
      (if (S1 x).getLsbD n then sv = -1 ∨ sv = 1 else sv = 0) ∧
      (if x.getLsbD n then cv = -1 ∨ cv = 0 ∨ cv = 1 else cv = 0) := by
    intro n hn
    have hxor_s : (S1 (e1 ^^^ x)).getLsbD n = ((S1 e1).getLsbD n != (S1 x).getLsbD n) := by
      rw [S1_xor]; simp [BitVec.getLsbD_xor]
    have hch_eq : x.getLsbD n = false → (Ch (e1 ^^^ x) f g).getLsbD n = (Ch e1 f g).getLsbD n := by
      intro hx0
      rw [BitVec.getLsbD_eq_getElem hn] at hx0 ⊢
      rw [BitVec.getLsbD_eq_getElem hn]
      simp only [Ch, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not, hx0, Bool.xor_false]
    constructor
    · rw [hxor_s]
      cases (S1 x).getLsbD n <;> cases (S1 e1).getLsbD n <;> simp
    · cases hx : x.getLsbD n
      · simp [hch_eq hx]
      · cases (Ch (e1 ^^^ x) f g).getLsbD n <;> cases (Ch e1 f g).getLsbD n <;> simp
  have hd_step : ∀ n,
      d (n + 1) = d n +
        (((if (S1 (e1 ^^^ x)).getLsbD n then (1 : Int) else 0) - (if (S1 e1).getLsbD n then 1 else 0)) +
         ((if (Ch (e1 ^^^ x) f g).getLsbD n then (1 : Int) else 0) - (if (Ch e1 f g).getLsbD n then 1 else 0))) *
        (2 ^ n : Nat) := by
    intro n
    simp only [d, diffPrefix]
    rw [Int.add_mul]
    omega
  have hdiv_step : ∀ n, n ≤ 32 →
      (((2 ^ n : Nat) : Int) ∣ d n) ∧ (-2 ≤ d n / (2 ^ n : Nat) ∧ d n / (2 ^ n : Nat) ≤ 2) ∧
      (runCMHead (S1 x).toNat x.toNat n ⟨false, false, true, false, false⟩).get (d n / (2 ^ n : Nat)) = true := by
    intro n hn
    induction n with
    | zero =>
        refine ⟨by simp [d, diffPrefix], by simp [d, diffPrefix], ?_⟩
        simp [d, diffPrefix, runCMHead, CMask.get]
    | succ k ih =>
        obtain ⟨hdvd_k, ⟨hlo_k, hhi_k⟩, htb_k⟩ := ih (by omega)
        let ci : Int := d k / (2 ^ k : Nat)
        have hdk : d k = ci * (2 ^ k : Nat) := (Int.ediv_mul_cancel hdvd_k).symm
        let sv : Int := (if (S1 (e1 ^^^ x)).getLsbD k then 1 else 0) - (if (S1 e1).getLsbD k then 1 else 0)
        let cv : Int := (if (Ch (e1 ^^^ x) f g).getLsbD k then 1 else 0) - (if (Ch e1 f g).getLsbD k then 1 else 0)
        have hdk1 : d (k + 1) = (ci + sv + cv) * (2 ^ k : Nat) := by
          rw [hd_step k, hdk, ← Int.add_mul, ← Int.add_assoc]
        have hdvd_k1 : ((2 ^ (k + 1) : Nat) : Int) ∣ d (k + 1) := by
          have hgen : ∀ m, k + 1 ≤ m → ((2 ^ (k + 1) : Nat) : Int) ∣ (d m - d (k + 1)) := by
            intro m hm
            induction m with
            | zero => omega
            | succ j ihj =>
                by_cases hjeq : j = k
                · subst hjeq; simp
                · have hjm : k + 1 ≤ j := by omega
                  have hj := ihj hjm
                  have hstep : d (j + 1) - d (k + 1) = (d j - d (k + 1)) +
                      (((if (S1 (e1 ^^^ x)).getLsbD j then (1 : Int) else 0) - (if (S1 e1).getLsbD j then 1 else 0)) +
                       ((if (Ch (e1 ^^^ x) f g).getLsbD j then (1 : Int) else 0) - (if (Ch e1 f g).getLsbD j then 1 else 0))) *
                      (2 ^ j : Nat) := by
                    rw [hd_step j]; omega
                  rw [hstep]
                  have hpow : ((2 ^ (k + 1) : Nat) : Int) ∣ (2 ^ j : Nat) :=
                    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hjm)
                  exact Int.dvd_add hj (Int.dvd_mul_of_dvd_right hpow)
          have hrem := hgen 32 hn
          have h32 : ((2 ^ (k + 1) : Nat) : Int) ∣ d 32 :=
            Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hn)) hdvd32
          have hsub : d (k + 1) = d 32 - (d 32 - d (k + 1)) := by omega
          rw [hsub]
          exact Int.dvd_sub h32 hrem
        have hp_pos : (0 : Int) < (2 ^ k : Nat) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
        have hp_ne : ((2 ^ k : Nat) : Int) ≠ 0 := Int.ne_of_gt hp_pos
        have heven : (ci + sv + cv) % 2 = 0 := by
          obtain ⟨q, hq⟩ := hdvd_k1
          rw [hdk1, Nat.pow_succ, Int.natCast_mul] at hq
          have hq' : (ci + sv + cv) * (2 ^ k : Nat) = (2 * q) * (2 ^ k : Nat) := by
            rw [hq, show ((2 : Nat) : Int) = 2 from rfl,
                Int.mul_comm ((2 ^ k : Nat) : Int) (2 : Int), Int.mul_assoc,
                Int.mul_comm ((2 ^ k : Nat) : Int) q, ← Int.mul_assoc]
          have heq := Int.eq_of_mul_eq_mul_right hp_ne hq'
          omega
        have hnc_eq : d (k + 1) / (2 ^ (k + 1) : Nat) = (ci + sv + cv) / 2 := by
          rw [hdk1, Nat.pow_succ, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]
          have hq : ci + sv + cv = 2 * ((ci + sv + cv) / 2) := by omega
          have hm : (ci + sv + cv) * (2 ^ k : Nat) = ((ci + sv + cv) / 2) * (((2 ^ k : Nat) : Int) * 2) := by
            calc (ci + sv + cv) * ((2 ^ k : Nat) : Int)
                = (2 * ((ci + sv + cv) / 2)) * ((2 ^ k : Nat) : Int) := congrArg (· * ((2 ^ k : Nat) : Int)) hq
              _ = ((ci + sv + cv) / 2) * (2 * ((2 ^ k : Nat) : Int)) := by rw [Int.mul_comm 2, Int.mul_assoc]
              _ = ((ci + sv + cv) / 2) * (((2 ^ k : Nat) : Int) * 2) := by rw [Int.mul_comm 2 ((2 ^ k : Nat) : Int)]
          rw [hm, Int.mul_ediv_cancel _ (by omega)]
        obtain ⟨hsv_b, hcv_b⟩ := hbit_bound k (by omega)
        have hsv_abs : -1 ≤ sv ∧ sv ≤ 1 := by
          cases hsk : (S1 x).getLsbD k <;> simp only [hsk, ↓reduceIte, Bool.false_eq_true] at hsv_b
          · omega
          · rcases hsv_b with h1 | h1 <;> omega
        have hcv_abs : -1 ≤ cv ∧ cv ≤ 1 := by
          cases hxk : x.getLsbD k <;> simp only [hxk, ↓reduceIte, Bool.false_eq_true] at hcv_b
          · omega
          · rcases hcv_b with h1 | h1 | h1 <;> omega
        have hnc_lo : -2 ≤ (ci + sv + cv) / 2 := by omega
        have hnc_hi : (ci + sv + cv) / 2 ≤ 2 := by omega
        refine ⟨hdvd_k1, by rw [hnc_eq]; exact ⟨hnc_lo, hnc_hi⟩, ?_⟩
        rw [hnc_eq]
        simp only [runCMHead, ← bv_getLsbD_eq_div_mod (S1 x) k (by omega), ← bv_getLsbD_eq_div_mod x k (by omega)]
        exact get_stepCM_of_mem ((S1 x).getLsbD k) (x.getLsbD k) _ ci sv cv hlo_k hhi_k htb_k hsv_b hcv_b heven
  obtain ⟨_, ⟨hlo32, hhi32⟩, htb32⟩ := hdiv_step 32 (by omega)
  unfold canCancelS1Ch
  rw [runCM_eq_head]
  exact any_true_of_get _ (d 32 / (2 ^ 32 : Nat)) hlo32 hhi32 htb32

theorem rK3Eq_implies_canCancelS1Ch (dk e23 e22 e21 : BitVec 32) (h : rK3Eq dk e23 e22 e21) :
    canCancelS1Ch (e23 ^^^ (e23 + dk)) = true :=
  s1ChEq_implies_canCancelS1Ch _ _ _ _ (rK3Eq_to_s1ChEq dk e23 e22 e21 h)

/-! ## Section 3: H174 Proof — `DK = 0x0007f03f, xE = 0x00081041` (`pop = 4`) is UNSAT at `r = K - 3` -/

theorem s1_0x00081041 : S1 0x00081041#32 = 0x082801c3#32 := rfl
theorem s1_0x00083043 : S1 0x00083043#32 = 0x00780047#32 := rfl

theorem canCancel_0x00081041_false : canCancelS1Ch 0x00081041#32 = false := rfl
theorem canCancel_0x00083043_true  : canCancelS1Ch 0x00083043#32 = true  := rfl

theorem dk_rot25_xA_rkm3_unsat :
    ¬ ∃ e23 e22 e21 : BitVec 32,
      (e23 ^^^ (e23 + 0x0007f03f#32)) = 0x00081041#32 ∧
      rK3Eq 0x0007f03f#32 e23 e22 e21 := by
  rintro ⟨e23, e22, e21, hx, hr⟩
  have h := rK3Eq_implies_canCancelS1Ch 0x0007f03f#32 e23 e22 e21 hr
  rw [hx, canCancel_0x00081041_false] at h
  cases h

/-! ## Section 4: Complete `∀ E : BitVec 32` Classification of `pop ≤ 6` Masks for `DK = 0x0007f03f` -/

def rot25PopLe6List : List (BitVec 32) :=
  [ 0x00081041#32, 0x00081043#32, 0x00081047#32, 0x000810c1#32, 0x000810c3#32,
    0x000811c1#32, 0x00083041#32, 0x00083043#32, 0x000830c1#32, 0x00087041#32,
    0x00181041#32, 0x00181043#32, 0x001810c1#32, 0x00183041#32, 0x00381041#32 ]

def rot25PopLe6Other14 : List (BitVec 32) :=
  [ 0x00081041#32, 0x00081043#32, 0x00081047#32, 0x000810c1#32, 0x000810c3#32,
    0x000811c1#32, 0x00083041#32, 0x000830c1#32, 0x00087041#32, 0x00181041#32,
    0x00181043#32, 0x001810c1#32, 0x00183041#32, 0x00381041#32 ]

private theorem popcountNat_add (x a b : Nat) :
    popcountNat x (a + b) = popcountNat x a + popcountNat (x >>> a) b := by
  induction b with
  | zero => simp [popcountNat]
  | succ k ih =>
      rw [Nat.add_succ]
      simp only [popcountNat, Nat.testBit_shiftRight]
      rw [ih]; omega

private theorem popcountNat_congr (x y n : Nat) (h : ∀ k, k < n → x.testBit k = y.testBit k) :
    popcountNat x n = popcountNat y n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [popcountNat]
      rw [h k (by omega), ih (fun j hj => h j (by omega))]

private theorem popcountNat_all_true (x n : Nat) (h : ∀ k, k < n → x.testBit k = true) :
    popcountNat x n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [popcountNat, h k (by omega), ↓reduceIte]
      rw [ih (fun j hj => h j (by omega))]; omega

private theorem pow2_split (w k : Nat) (hk : k ≤ w) :
    2 ^ w = 2 ^ k * 2 ^ (w - k) := by
  have hw : w = k + (w - k) := by omega
  calc 2 ^ w = 2 ^ (k + (w - k)) := congrArg (2 ^ ·) hw
    _ = 2 ^ k * 2 ^ (w - k) := Nat.pow_add 2 k (w - k)

private theorem testBit_add_mul_pow2_lo (a b w k : Nat) (_ha : a < 2 ^ w) (hk : k < w) :
    (a + 2 ^ w * b).testBit k = a.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hd := pow2_split w k (by omega)
  have h2 : 2 ∣ 2 ^ (w - k) := by
    have : w - k = 1 + (w - k - 1) := by omega
    rw [this, Nat.pow_add]; exact ⟨2 ^ (w - k - 1), by simp⟩
  obtain ⟨q, hq⟩ := h2
  have hdiv : (a + 2 ^ w * b) / 2 ^ k = a / 2 ^ k + 2 * (q * b) := by
    have hmul : 2 ^ w * b = 2 ^ k * (2 * (q * b)) := by
      rw [hd, hq, Nat.mul_assoc, Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
  rw [hdiv]; simp [Nat.add_mul_mod_self_left]

private theorem testBit_add_mul_pow2_hi (a b w k : Nat) (ha : a < 2 ^ w) (hk : w ≤ k) :
    (a + 2 ^ w * b).testBit k = b.testBit (k - w) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [pow2_split k w hk, ← Nat.div_div_eq_div_mul]
  have hdiv : (a + 2 ^ w * b) / 2 ^ w = b := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hdiv]

private theorem popcountNat_split_add (a b w m : Nat) (ha : a < 2 ^ w) :
    popcountNat (a + 2 ^ w * b) (w + m) = popcountNat a w + popcountNat b m := by
  rw [popcountNat_add]
  congr 1
  · exact popcountNat_congr _ _ w (fun k hk => testBit_add_mul_pow2_lo a b w k ha hk)
  · apply popcountNat_congr
    intro k _
    rw [Nat.testBit_shiftRight, testBit_add_mul_pow2_hi a b w (w + k) ha (by omega)]
    simp

private theorem xor_add_split_window (u v w : Nat) (hu_pos : 1 ≤ u) (hu_lt : u < 2 ^ w) :
    (u + 2 ^ w * v) ^^^ ((u + 2 ^ w * v) + (2 ^ w - 1)) =
      (u ^^^ (u - 1)) + 2 ^ w * (v ^^^ (v + 1)) := by
  have hadd : (u + 2 ^ w * v) + (2 ^ w - 1) = (u - 1) + 2 ^ w * (v + 1) := by
    rw [Nat.mul_succ]; omega
  rw [hadd]
  have hxu : u ^^^ (u - 1) < 2 ^ w := Nat.xor_lt_two_pow hu_lt (by omega)
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < w
  · rw [Nat.testBit_xor,
        testBit_add_mul_pow2_lo u v w k hu_lt hk,
        testBit_add_mul_pow2_lo (u - 1) (v + 1) w k (by omega) hk,
        testBit_add_mul_pow2_lo _ _ w k hxu hk, Nat.testBit_xor]
  · rw [Nat.testBit_xor,
        testBit_add_mul_pow2_hi u v w k hu_lt (by omega),
        testBit_add_mul_pow2_hi (u - 1) (v + 1) w k (by omega) (by omega),
        testBit_add_mul_pow2_hi _ _ w k hxu (by omega), Nat.testBit_xor]

private theorem testBit_two_pow_sub1 (w k : Nat) (hk : k < w) :
    (2 ^ w - 1).testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hp := pow2_split w k (by omega)
  have hge2 : 2 ≤ 2 ^ (w - k) := by
    have : 2 ^ 1 ≤ 2 ^ (w - k) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hsub : 2 ^ w - 1 = 2 ^ k * (2 ^ (w - k) - 1) + (2 ^ k - 1) := by
    rw [hp, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hpos := Nat.two_pow_pos k
    have hmul : 2 ^ k ≤ 2 ^ k * 2 ^ (w - k) := by
      simpa using Nat.mul_le_mul_left (2 ^ k) (by omega : 1 ≤ 2 ^ (w - k))
    omega
  have hlt : 2 ^ k - 1 < 2 ^ k := by have := Nat.two_pow_pos k; omega
  rw [hsub, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hodd : (2 ^ (w - k) - 1) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ (w - k) := by
      have : w - k = 1 + (w - k - 1) := by omega
      rw [this, Nat.pow_add]; exact ⟨2 ^ (w - k - 1), by simp⟩
    omega
  simp [hodd]

private theorem xor_add_zero_pop_ge (v w : Nat) :
    popcountNat ((2 ^ w * v) ^^^ (2 ^ w * v + (2 ^ w - 1))) w = w := by
  apply popcountNat_all_true
  intro k hk
  rw [Nat.testBit_xor]
  have h0 : (2 ^ w * v).testBit k = false := by
    simpa using testBit_add_mul_pow2_lo 0 v w k (Nat.two_pow_pos w) hk
  have h1 : (2 ^ w * v + (2 ^ w - 1)).testBit k = true := by
    have heq : 2 ^ w * v + (2 ^ w - 1) = (2 ^ w - 1) + 2 ^ w * v := by omega
    rw [heq, testBit_add_mul_pow2_lo (2 ^ w - 1) v w k (by have := Nat.two_pow_pos w; omega) hk]
    exact testBit_two_pow_sub1 w k hk
  rw [h0, h1]; rfl

private theorem popcountNat_xor_sub1_ge1 (u n : Nat) (hu_pos : 1 ≤ u) (hn : 1 ≤ n) :
    1 ≤ popcountNat (u ^^^ (u - 1)) n := by
  apply popcountNat_bit0_ge1 _ n hn
  rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
  cases h : u % 2 with
  | zero =>
      have h1 : (u - 1) % 2 = 1 := by omega
      simp [h1]
  | succ r =>
      have hb : u % 2 < 2 := Nat.mod_lt u (by decide)
      have hr : r = 0 := by omega
      subst hr
      have h1 : (u - 1) % 2 = 0 := by omega
      simp [h1]

private theorem popcountNat_xor_add1_ge1 (v n : Nat) (hn : 1 ≤ n) :
    1 ≤ popcountNat (v ^^^ (v + 1)) n := by
  apply popcountNat_bit0_ge1 _ n hn
  rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
  cases h : v % 2 with
  | zero =>
      have h1 : (v + 1) % 2 = 1 := by omega
      simp [h1]
  | succ r =>
      have hb : v % 2 < 2 := Nat.mod_lt v (by decide)
      have hr : r = 0 := by omega
      subst hr
      have h1 : (v + 1) % 2 = 0 := by omega
      simp [h1]

private theorem testBit_eq_false_of_lt_pow2 (x k : Nat) (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl

private theorem xor_sub1_eq_of_pop_le3 (u w : Nat) (hw : 4 ≤ w) (hu_pos : 1 ≤ u)
    (hp : popcountNat (u ^^^ (u - 1)) w ≤ 3) :
    u ^^^ (u - 1) = 1 ∨ u ^^^ (u - 1) = 3 ∨ u ^^^ (u - 1) = 7 := by
  by_cases hb0 : u % 2 = 1
  · left
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
        rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
        have h1 : (u - 1) % 2 = 0 := by omega
        simp [hb0, h1]
    | succ r =>
        rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hd : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        have hq : u / 2 = (u - 1) / 2 := by omega
        rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]
        have h1 : (1 : Nat).testBit (r + 1) = false :=
          testBit_eq_false_of_lt_pow2 1 (r + 1) (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r + 1); omega)
        rw [h1]; simp
  · by_cases hb1 : u % 4 = 2
    · right; left
      apply Nat.eq_of_testBit_eq; intro k
      match k with
      | 0 =>
          rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
          have ha : u % 2 = 0 := by omega
          have hb : (u - 1) % 2 = 1 := by omega
          simp [ha, hb]
      | 1 =>
          rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have ha : u / 2 % 2 = 1 := by omega
          have hb : (u - 1) / 2 % 2 = 0 := by omega
          simp [ha, hb]; rfl
      | r + 2 =>
          rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hd : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [Nat.pow_add]; simp [Nat.mul_comm]
          have hq : u / 4 = (u - 1) / 4 := by omega
          rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]
          have h3 : (3 : Nat).testBit (r + 2) = false :=
            testBit_eq_false_of_lt_pow2 3 (r + 2) (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ r + 2); omega)
          rw [h3]; simp
    · by_cases hb2 : u % 8 = 4
      · right; right
        apply Nat.eq_of_testBit_eq; intro k
        match k with
        | 0 =>
            rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
            have ha : u % 2 = 0 := by omega
            have hb : (u - 1) % 2 = 1 := by omega
            simp [ha, hb]
        | 1 =>
            rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have ha : u / 2 % 2 = 0 := by omega
            have hb : (u - 1) / 2 % 2 = 1 := by omega
            simp [ha, hb]; rfl
        | 2 =>
            rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have ha : u / 4 % 2 = 1 := by omega
            have hb : (u - 1) / 4 % 2 = 0 := by omega
            simp [ha, hb]; rfl
        | r + 3 =>
            rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hd : 2 ^ (r + 3) = 8 * 2 ^ r := by rw [Nat.pow_add]; simp [Nat.mul_comm]
            have hq : u / 8 = (u - 1) / 8 := by omega
            rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]
            have h7 : (7 : Nat).testBit (r + 3) = false :=
              testBit_eq_false_of_lt_pow2 7 (r + 3) (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ r + 3); omega)
            rw [h7]; simp
      · exfalso
        have hmod8 : u % 8 = 0 := by omega
        have hge4 : ∀ k, k < 4 → (u ^^^ (u - 1)).testBit k = true := by
          intro k hk
          match k with
          | 0 =>
              rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
              have ha : u % 2 = 0 := by omega
              have hb : (u - 1) % 2 = 1 := by omega
              simp [ha, hb]
          | 1 =>
              rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have ha : u / 2 % 2 = 0 := by omega
              have hb : (u - 1) / 2 % 2 = 1 := by omega
              simp [ha, hb]
          | 2 =>
              rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have ha : u / 4 % 2 = 0 := by omega
              have hb : (u - 1) / 4 % 2 = 1 := by omega
              simp [ha, hb]
          | 3 =>
              rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have hq : (u - 1) / 8 = u / 8 - 1 := by omega
              have hpos : 1 ≤ u / 8 := by omega
              rw [hq]
              cases hA : u / 8 % 2 with
              | zero =>
                  have hB : (u / 8 - 1) % 2 = 1 := by omega
                  simp [hB]
              | succ r =>
                  have hlt : u / 8 % 2 < 2 := Nat.mod_lt _ (by decide)
                  have hr : r = 0 := by omega
                  subst hr
                  have hB : (u / 8 - 1) % 2 = 0 := by omega
                  simp [hB]
        have h4 : popcountNat (u ^^^ (u - 1)) 4 = 4 := popcountNat_all_true _ 4 hge4
        have hsplit : popcountNat (u ^^^ (u - 1)) w =
            popcountNat (u ^^^ (u - 1)) 4 + popcountNat ((u ^^^ (u - 1)) >>> 4) (w - 4) := by
          simpa [Nat.add_sub_of_le hw] using popcountNat_add (u ^^^ (u - 1)) 4 (w - 4)
        omega

private theorem xor_add1_eq_of_pop_le3 (v w : Nat) (hw : 4 ≤ w)
    (hp : popcountNat (v ^^^ (v + 1)) w ≤ 3) :
    v ^^^ (v + 1) = 1 ∨ v ^^^ (v + 1) = 3 ∨ v ^^^ (v + 1) = 7 := by
  by_cases hb0 : v % 2 = 0
  · left
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
        rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
        have h1 : (v + 1) % 2 = 1 := by omega
        simp [hb0, h1]
    | succ r =>
        rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hd : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        have hq : v / 2 = (v + 1) / 2 := by omega
        rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]
        have h1 : (1 : Nat).testBit (r + 1) = false :=
          testBit_eq_false_of_lt_pow2 1 (r + 1) (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r + 1); omega)
        rw [h1]; simp
  · by_cases hb1 : v % 4 = 1
    · right; left
      apply Nat.eq_of_testBit_eq; intro k
      match k with
      | 0 =>
          rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
          have ha : v % 2 = 1 := by omega
          have hb : (v + 1) % 2 = 0 := by omega
          simp [ha, hb]
      | 1 =>
          rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have ha : v / 2 % 2 = 0 := by omega
          have hb : (v + 1) / 2 % 2 = 1 := by omega
          simp [ha, hb]; rfl
      | r + 2 =>
          rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hd : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [Nat.pow_add]; simp [Nat.mul_comm]
          have hq : v / 4 = (v + 1) / 4 := by omega
          rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]
          have h3 : (3 : Nat).testBit (r + 2) = false :=
            testBit_eq_false_of_lt_pow2 3 (r + 2) (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ r + 2); omega)
          rw [h3]; simp
    · by_cases hb2 : v % 8 = 3
      · right; right
        apply Nat.eq_of_testBit_eq; intro k
        match k with
        | 0 =>
            rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
            have ha : v % 2 = 1 := by omega
            have hb : (v + 1) % 2 = 0 := by omega
            simp [ha, hb]
        | 1 =>
            rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have ha : v / 2 % 2 = 1 := by omega
            have hb : (v + 1) / 2 % 2 = 0 := by omega
            simp [ha, hb]; rfl
        | 2 =>
            rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have ha : v / 4 % 2 = 0 := by omega
            have hb : (v + 1) / 4 % 2 = 1 := by omega
            simp [ha, hb]; rfl
        | r + 3 =>
            rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hd : 2 ^ (r + 3) = 8 * 2 ^ r := by rw [Nat.pow_add]; simp [Nat.mul_comm]
            have hq : v / 8 = (v + 1) / 8 := by omega
            rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]
            have h7 : (7 : Nat).testBit (r + 3) = false :=
              testBit_eq_false_of_lt_pow2 7 (r + 3) (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ r + 3); omega)
            rw [h7]; simp
      · exfalso
        have hmod8 : v % 8 = 7 := by omega
        have hge4 : ∀ k, k < 4 → (v ^^^ (v + 1)).testBit k = true := by
          intro k hk
          match k with
          | 0 =>
              rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
              have ha : v % 2 = 1 := by omega
              have hb : (v + 1) % 2 = 0 := by omega
              simp [ha, hb]
          | 1 =>
              rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have ha : v / 2 % 2 = 1 := by omega
              have hb : (v + 1) / 2 % 2 = 0 := by omega
              simp [ha, hb]
          | 2 =>
              rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have ha : v / 4 % 2 = 1 := by omega
              have hb : (v + 1) / 4 % 2 = 0 := by omega
              simp [ha, hb]
          | 3 =>
              rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have hq : (v + 1) / 8 = v / 8 + 1 := by omega
              rw [hq]
              cases hA : v / 8 % 2 with
              | zero =>
                  have hB : (v / 8 + 1) % 2 = 1 := by omega
                  simp [hB]
              | succ r =>
                  have hlt : v / 8 % 2 < 2 := Nat.mod_lt _ (by decide)
                  have hr : r = 0 := by omega
                  subst hr
                  have hB : (v / 8 + 1) % 2 = 0 := by omega
                  simp [hB]
        have h4 : popcountNat (v ^^^ (v + 1)) 4 = 4 := popcountNat_all_true _ 4 hge4
        have hsplit : popcountNat (v ^^^ (v + 1)) w =
            popcountNat (v ^^^ (v + 1)) 4 + popcountNat ((v ^^^ (v + 1)) >>> 4) (w - 4) := by
          simpa [Nat.add_sub_of_le hw] using popcountNat_add (v ^^^ (v + 1)) 4 (w - 4)
        omega

/-- Split `E + 0x0007f03f` cleanly at bit 12 (`0x0007f03f = 63 + 4096 * 127`). -/
private theorem popcount_rot25_split (E : BitVec 32)
    (hp : popcount32 (E ^^^ (E + 0x0007f03f#32)) ≤ 6) :
    let lo := E.toNat % 4096
    let hi := E.toNat / 4096
    let u1 := lo % 64
    let v1 := lo / 64
    let u2 := hi % 128
    let v2 := hi / 128
    1 ≤ u1 ∧ u1 < 64 ∧ v1 < 63 ∧ 1 ≤ u2 ∧ u2 < 128 ∧ v2 < 8191 ∧
    (E ^^^ (E + 0x0007f03f#32)).toNat =
      ((u1 ^^^ (u1 - 1)) + 64 * (v1 ^^^ (v1 + 1))) +
      4096 * ((u2 ^^^ (u2 - 1)) + 128 * (v2 ^^^ (v2 + 1))) := by
  intro lo hi u1 v1 u2 v2
  have hE_lt : E.toNat < 2 ^ 32 := E.isLt
  have hE_decomp : E.toNat = lo + 4096 * hi := by omega
  have hlo_lt : lo < 4096 := Nat.mod_lt _ (by decide)
  have hhi_lt : hi < 1048576 := by omega
  have hu1_lt : u1 < 64 := Nat.mod_lt _ (by decide)
  have hv1_lt : v1 < 64 := by omega
  have hu2_lt : u2 < 128 := Nat.mod_lt _ (by decide)
  have hv2_lt : v2 < 8192 := by omega
  have hadd_val : (E + 0x0007f03f#32).toNat = (E.toNat + 0x0007f03f) % 4294967296 := by
    simp [BitVec.toNat_add]
  have hxor_val : (E ^^^ (E + 0x0007f03f#32)).toNat = E.toNat ^^^ ((E.toNat + 0x0007f03f) % 4294967296) := by
    simp [BitVec.toNat_xor, hadd_val]
  have hno_carry12 : lo + 63 < 4096 := by
    rcases Nat.lt_or_ge (lo + 63) 4096 with hlt | hc
    · exact hlt
    · exfalso
      have hv1_eq : v1 = 63 := by omega
      have hu1_pos : 1 ≤ u1 := by omega
      have hlo_eq : ∀ k, k < 12 → (E ^^^ (E + 0x0007f03f#32)).toNat.testBit k =
          (lo ^^^ ((lo + 63) % 4096)).testBit k := by
        intro k hk
        rw [hxor_val, Nat.testBit_xor, Nat.testBit_xor]
        have he1 : E.toNat = lo + 2 ^ 12 * hi := by simpa using hE_decomp
        have he2 : (E.toNat + 0x0007f03f) % 4294967296 =
            ((lo + 63) % 4096) + 2 ^ 12 * (((E.toNat + 0x0007f03f) % 4294967296) / 4096) := by
          have hm : ((E.toNat + 0x0007f03f) % 4294967296) % 4096 = (lo + 63) % 4096 := by omega
          omega
        have hmlt : (lo + 63) % 4096 < 2 ^ 12 := Nat.mod_lt _ (by decide)
        rw [he2, he1,
            testBit_add_mul_pow2_lo lo hi 12 k hlo_lt hk,
            testBit_add_mul_pow2_lo ((lo + 63) % 4096) _ 12 k hmlt hk]
      have hpop_lo : popcountNat (lo ^^^ ((lo + 63) % 4096)) 12 ≥ 7 := by
        have hv_split : lo = u1 + 64 * 63 := by omega
        have hmod : (lo + 63) % 4096 = u1 - 1 := by omega
        rw [hmod, hv_split]
        have hbits : ∀ k, 6 ≤ k → k < 12 → ((u1 + 64 * 63) ^^^ (u1 - 1)).testBit k = true := by
          intro k hk1 hk2
          rw [Nat.testBit_xor, testBit_add_mul_pow2_hi u1 63 6 k hu1_lt hk1]
          have hlo0 : (u1 - 1).testBit k = false :=
            testBit_eq_false_of_lt_pow2 (u1 - 1) k (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk1; omega)
          have h63 : (63 : Nat).testBit (k - 6) = true := by
            match k with | 6 | 7 | 8 | 9 | 10 | 11 => decide
          rw [hlo0, h63]; rfl
        have h0 : ((u1 + 64 * 63) ^^^ (u1 - 1)).testBit 0 = true := by
          rw [Nat.testBit_xor, testBit_add_mul_pow2_lo u1 63 6 0 hu1_lt (by decide), testBit0_eq, testBit0_eq]
          cases h : u1 % 2 with
          | zero =>
              have h1 : (u1 - 1) % 2 = 1 := by omega
              simp [h1]
          | succ r =>
              have hb : u1 % 2 < 2 := Nat.mod_lt u1 (by decide)
              have hr : r = 0 := by omega
              subst hr
              have h1 : (u1 - 1) % 2 = 0 := by omega
              simp [h1]
        have h6 : popcountNat (((u1 + 64 * 63) ^^^ (u1 - 1)) >>> 6) 6 = 6 := by
          apply popcountNat_all_true; intro k hk
          rw [Nat.testBit_shiftRight]; exact hbits (6 + k) (by omega) (by omega)
        have h1 : 1 ≤ popcountNat ((u1 + 64 * 63) ^^^ (u1 - 1)) 6 :=
          popcountNat_bit0_ge1 _ 6 (by decide) h0
        have hsp : popcountNat ((u1 + 64 * 63) ^^^ (u1 - 1)) 12 =
            popcountNat ((u1 + 64 * 63) ^^^ (u1 - 1)) 6 +
            popcountNat (((u1 + 64 * 63) ^^^ (u1 - 1)) >>> 6) 6 :=
          popcountNat_add ((u1 + 64 * 63) ^^^ (u1 - 1)) 6 6
        omega
      have hpc : popcountNat (E ^^^ (E + 0x0007f03f#32)).toNat 12 =
          popcountNat (lo ^^^ ((lo + 63) % 4096)) 12 := popcountNat_congr _ _ 12 hlo_eq
      rw [popcount32_eq_popcountNat] at hp
      have hsp : popcountNat (E ^^^ (E + 0x0007f03f#32)).toNat 32 =
          popcountNat (E ^^^ (E + 0x0007f03f#32)).toNat 12 +
          popcountNat ((E ^^^ (E + 0x0007f03f#32)).toNat >>> 12) 20 :=
        popcountNat_add (E ^^^ (E + 0x0007f03f#32)).toNat 12 20
      omega
  have hlo_eq_clean : (E.toNat + 0x0007f03f) = (lo + 63) + 4096 * (hi + 127) := by omega
  have hadd_mod : (E.toNat + 0x0007f03f) % 4294967296 = (lo + 63) + 4096 * ((hi + 127) % 1048576) := by
    rw [hlo_eq_clean]
    have hlt_lhs : (lo + 63) + 4096 * ((hi + 127) % 1048576) < 4096 * 1048576 := by
      have := Nat.mod_lt (hi + 127) (by decide : 0 < 1048576); omega
    have heq : (lo + 63) + 4096 * (hi + 127) =
        ((lo + 63) + 4096 * ((hi + 127) % 1048576)) + (4096 * 1048576) * ((hi + 127) / 1048576) := by
      calc (lo + 63) + 4096 * (hi + 127)
          = (lo + 63) + 4096 * ((hi + 127) % 1048576 + 1048576 * ((hi + 127) / 1048576)) :=
              congrArg (fun t => (lo + 63) + 4096 * t) (Nat.mod_add_div (hi + 127) 1048576).symm
        _ = ((lo + 63) + 4096 * ((hi + 127) % 1048576)) + (4096 * 1048576) * ((hi + 127) / 1048576) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
    have h4g : (4294967296 : Nat) = 4096 * 1048576 := by rfl
    rw [heq, h4g, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_lhs]
  have hxor_split12 : (E ^^^ (E + 0x0007f03f#32)).toNat =
      (lo ^^^ (lo + 63)) + 4096 * (hi ^^^ ((hi + 127) % 1048576)) := by
    rw [hxor_val, hadd_mod, hE_decomp]
    have hxlo : lo ^^^ (lo + 63) < 2 ^ 12 := Nat.xor_lt_two_pow (n := 12) hlo_lt hno_carry12
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 12
    · rw [Nat.testBit_xor,
          testBit_add_mul_pow2_lo lo hi 12 k hlo_lt hk,
          testBit_add_mul_pow2_lo (lo + 63) _ 12 k hno_carry12 hk,
          testBit_add_mul_pow2_lo _ _ 12 k hxlo hk, Nat.testBit_xor]
    · rw [Nat.testBit_xor,
          testBit_add_mul_pow2_hi lo hi 12 k hlo_lt (by omega),
          testBit_add_mul_pow2_hi (lo + 63) _ 12 k hno_carry12 (by omega),
          testBit_add_mul_pow2_hi _ _ 12 k hxlo (by omega), Nat.testBit_xor]
  have hpop12 : popcount32 (E ^^^ (E + 0x0007f03f#32)) =
      popcountNat (lo ^^^ (lo + 63)) 12 + popcountNat (hi ^^^ ((hi + 127) % 1048576)) 20 := by
    rw [popcount32_eq_popcountNat, hxor_split12]
    exact popcountNat_split_add _ _ 12 20 (Nat.xor_lt_two_pow (n := 12) hlo_lt hno_carry12)
  rw [hpop12] at hp
  have hu1_pos : 1 ≤ u1 := by
    rcases Nat.eq_zero_or_pos u1 with h0 | hpos
    · exfalso
      have hlo_eq : lo = 64 * v1 := by omega
      have hlo6 : popcountNat (lo ^^^ (lo + 63)) 12 ≥ 6 := by
        rw [hlo_eq]
        have h6 : popcountNat ((64 * v1) ^^^ (64 * v1 + 63)) 6 = 6 := xor_add_zero_pop_ge v1 6
        have hsp : popcountNat ((64 * v1) ^^^ (64 * v1 + 63)) 12 =
            popcountNat ((64 * v1) ^^^ (64 * v1 + 63)) 6 +
            popcountNat (((64 * v1) ^^^ (64 * v1 + 63)) >>> 6) 6 :=
          popcountNat_add ((64 * v1) ^^^ (64 * v1 + 63)) 6 6
        omega
      have hhi_ge1 : 1 ≤ popcountNat (hi ^^^ ((hi + 127) % 1048576)) 20 := by
        apply popcountNat_bit0_ge1 _ 20 (by decide)
        rw [Nat.testBit_xor, testBit0_eq, testBit0_eq]
        cases h : hi % 2 with
        | zero =>
            have h1 : ((hi + 127) % 1048576) % 2 = 1 := by omega
            simp [h1]
        | succ r =>
            have hb : hi % 2 < 2 := Nat.mod_lt hi (by decide)
            have hr : r = 0 := by omega
            subst hr
            have h1 : ((hi + 127) % 1048576) % 2 = 0 := by omega
            simp [h1]
      omega
    · exact hpos
  have hv1_lt63 : v1 < 63 := by omega
  have hlo_xor : lo ^^^ (lo + 63) = (u1 ^^^ (u1 - 1)) + 64 * (v1 ^^^ (v1 + 1)) := by
    have := xor_add_split_window u1 v1 6 hu1_pos hu1_lt
    have hl : lo = u1 + 64 * v1 := by omega
    rw [hl]; exact this
  have hpop_lo : popcountNat (lo ^^^ (lo + 63)) 12 =
      popcountNat (u1 ^^^ (u1 - 1)) 6 + popcountNat (v1 ^^^ (v1 + 1)) 6 := by
    rw [hlo_xor]
    exact popcountNat_split_add _ _ 6 6 (Nat.xor_lt_two_pow (n := 6) hu1_lt (by omega))
  have hpop_lo_ge2 : 2 ≤ popcountNat (lo ^^^ (lo + 63)) 12 := by
    rw [hpop_lo]
    have h1 := popcountNat_xor_sub1_ge1 u1 6 hu1_pos (by decide)
    have h2 := popcountNat_xor_add1_ge1 v1 6 (by decide)
    omega
  have hno_wrap20 : hi + 127 < 1048576 := by
    rcases Nat.lt_or_ge (hi + 127) 1048576 with hlt | hw
    · exact hlt
    · exfalso
      have hv2_eq : v2 = 8191 := by omega
      have hu2_pos : 1 ≤ u2 := by omega
      have hmod_hi : (hi + 127) % 1048576 = u2 - 1 := by omega
      have hbits : ∀ k, 7 ≤ k → k < 20 → (hi ^^^ (u2 - 1)).testBit k = true := by
        intro k hk1 hk2
        rw [Nat.testBit_xor]
        have hhi_eq : hi = u2 + 128 * 8191 := by omega
        rw [hhi_eq, testBit_add_mul_pow2_hi u2 8191 7 k hu2_lt hk1]
        have h0 : (u2 - 1).testBit k = false :=
          testBit_eq_false_of_lt_pow2 (u2 - 1) k
            (Nat.lt_of_lt_of_le (by show u2 - 1 < 128; omega)
              (Nat.pow_le_pow_right (by decide : 0 < 2) hk1))
        have h8191 : (8191 : Nat).testBit (k - 7) = true :=
          testBit_two_pow_sub1 13 (k - 7) (by omega)
        rw [h0, h8191]; rfl
      have h13 : popcountNat ((hi ^^^ (u2 - 1)) >>> 7) 13 = 13 := by
        apply popcountNat_all_true; intro k hk
        rw [Nat.testBit_shiftRight]; exact hbits (7 + k) (by omega) (by omega)
      rw [hmod_hi] at hp
      have hsp : popcountNat (hi ^^^ (u2 - 1)) 20 =
          popcountNat (hi ^^^ (u2 - 1)) 7 + popcountNat ((hi ^^^ (u2 - 1)) >>> 7) 13 :=
        popcountNat_add (hi ^^^ (u2 - 1)) 7 13
      omega
  have hmod_id : (hi + 127) % 1048576 = hi + 127 := Nat.mod_eq_of_lt hno_wrap20
  rw [hmod_id] at hxor_split12 hp
  have hu2_pos : 1 ≤ u2 := by
    rcases Nat.eq_zero_or_pos u2 with h0 | hpos
    · exfalso
      have hhi_eq : hi = 128 * v2 := by omega
      rw [hhi_eq] at hp
      have h7 : popcountNat ((128 * v2) ^^^ (128 * v2 + 127)) 7 = 7 := xor_add_zero_pop_ge v2 7
      have hsp : popcountNat ((128 * v2) ^^^ (128 * v2 + 127)) 20 =
          popcountNat ((128 * v2) ^^^ (128 * v2 + 127)) 7 +
          popcountNat (((128 * v2) ^^^ (128 * v2 + 127)) >>> 7) 13 :=
        popcountNat_add ((128 * v2) ^^^ (128 * v2 + 127)) 7 13
      omega
    · exact hpos
  have hv2_lt8191 : v2 < 8191 := by omega
  have hhi_xor : hi ^^^ (hi + 127) = (u2 ^^^ (u2 - 1)) + 128 * (v2 ^^^ (v2 + 1)) := by
    have := xor_add_split_window u2 v2 7 hu2_pos hu2_lt
    have hh : hi = u2 + 128 * v2 := by omega
    rw [hh]; exact this
  refine ⟨hu1_pos, hu1_lt, hv1_lt63, hu2_pos, hu2_lt, hv2_lt8191, ?_⟩
  rw [hxor_split12, hlo_xor, hhi_xor]

/-- Complete theorem over ALL `2^32` values of `E : BitVec 32`:
    `popcount32 (E ^^^ (E + 0x0007f03f#32)) ≤ 6` implies membership in the exact 15 masks! -/
theorem dk_rot25_pop_le6_mem_15 (E : BitVec 32)
    (hp : popcount32 (E ^^^ (E + 0x0007f03f#32)) ≤ 6) :
    (E ^^^ (E + 0x0007f03f#32)) ∈ rot25PopLe6List := by
  obtain ⟨hu1_pos, hu1_lt, hv1_lt, hu2_pos, hu2_lt, hv2_lt, hval⟩ := popcount_rot25_split E hp
  let lo := E.toNat % 4096
  let hi := E.toNat / 4096
  let u1 := lo % 64
  let v1 := lo / 64
  let u2 := hi % 128
  let v2 := hi / 128
  let x1 := u1 ^^^ (u1 - 1)
  let y1 := v1 ^^^ (v1 + 1)
  let x2 := u2 ^^^ (u2 - 1)
  let y2 := v2 ^^^ (v2 + 1)
  have hx1_lt : x1 < 64 := Nat.xor_lt_two_pow (n := 6) hu1_lt (by omega)
  have hx2_lt : x2 < 128 := Nat.xor_lt_two_pow (n := 7) hu2_lt (by omega)
  have hy1_lt : y1 < 64 := Nat.xor_lt_two_pow (n := 6) (by omega) (by omega)
  have hpop_eq : popcount32 (E ^^^ (E + 0x0007f03f#32)) =
      popcountNat x1 6 + popcountNat y1 6 + (popcountNat x2 7 + popcountNat y2 13) := by
    rw [popcount32_eq_popcountNat, hval]
    have hxlo_lt : x1 + 64 * y1 < 2 ^ 12 := by omega
    have h32 := popcountNat_split_add (x1 + 64 * y1) (x2 + 128 * y2) 12 20 hxlo_lt
    have hlo := popcountNat_split_add x1 y1 6 6 hx1_lt
    have hhi := popcountNat_split_add x2 y2 7 13 hx2_lt
    exact h32.trans (by rw [hlo, hhi])
  rw [hpop_eq] at hp
  have g1 : 1 ≤ popcountNat x1 6 := popcountNat_xor_sub1_ge1 u1 6 hu1_pos (by decide)
  have g2 : 1 ≤ popcountNat y1 6 := popcountNat_xor_add1_ge1 v1 6 (by decide)
  have g3 : 1 ≤ popcountNat x2 7 := popcountNat_xor_sub1_ge1 u2 7 hu2_pos (by decide)
  have g4 : 1 ≤ popcountNat y2 13 := popcountNat_xor_add1_ge1 v2 13 (by decide)
  have c1 := xor_sub1_eq_of_pop_le3 u1 6 (by decide) hu1_pos (show popcountNat x1 6 ≤ 3 by omega)
  have c2 := xor_add1_eq_of_pop_le3 v1 6 (by decide) (show popcountNat y1 6 ≤ 3 by omega)
  have c3 := xor_sub1_eq_of_pop_le3 u2 7 (by decide) hu2_pos (show popcountNat x2 7 ≤ 3 by omega)
  have c4 := xor_add1_eq_of_pop_le3 v2 13 (by decide) (show popcountNat y2 13 ≤ 3 by omega)
  have hy2_lt : y2 < 8192 := by rcases c4 with h | h | h <;> omega
  have hbv : E ^^^ (E + 0x0007f03f#32) =
      BitVec.ofNat 32 ((x1 + 64 * y1) + 4096 * (x2 + 128 * y2)) := by
    apply BitVec.eq_of_toNat_eq
    have hlt32 : (x1 + 64 * y1) + 4096 * (x2 + 128 * y2) < 2 ^ 32 := by omega
    rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
  rw [hbv]
  dsimp only [x1, y1, x2, y2] at hp ⊢
  rcases c1 with h1 | h1 | h1 <;> rcases c2 with h2 | h2 | h2 <;>
  rcases c3 with h3 | h3 | h3 <;> rcases c4 with h4 | h4 | h4
  all_goals
    simp only [h1, h2, h3, h4, show popcountNat 1 6 = 1 from rfl, show popcountNat 3 6 = 2 from rfl,
               show popcountNat 7 6 = 3 from rfl, show popcountNat 1 7 = 1 from rfl,
               show popcountNat 3 7 = 2 from rfl, show popcountNat 7 7 = 3 from rfl,
               show popcountNat 1 13 = 1 from rfl, show popcountNat 3 13 = 2 from rfl,
               show popcountNat 7 13 = 3 from rfl] at hp ⊢
    first | omega | decide

/-- Minimum Hamming weight theorem: EVERY `A : BitVec 32` satisfies `pop(A ^^^ (A + 0x0007f03f#32)) ≥ 4`. -/
theorem dk_rot25_pop_ge4 (A : BitVec 32) :
    4 ≤ popcount32 (A ^^^ (A + 0x0007f03f#32)) := by
  rcases Nat.lt_or_ge (popcount32 (A ^^^ (A + 0x0007f03f#32))) 4 with hlt | hge
  · exfalso
    have hmem := dk_rot25_pop_le6_mem_15 A (by omega)
    simp only [rot25PopLe6List, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h] at hlt; exact absurd (by decide : 4 ≤ popcount32 _) (Nat.not_le_of_gt hlt))
  · exact hge

/-- Unique minimum-weight `xA` theorem: `pop(A ^^^ (A + 0x0007f03f#32)) = 4 → xA = 0x00081041#32`. -/
theorem dk_rot25_xA_eq_00081041_of_pop4 (A : BitVec 32)
    (hp : popcount32 (A ^^^ (A + 0x0007f03f#32)) = 4) :
    A ^^^ (A + 0x0007f03f#32) = 0x00081041#32 := by
  have hmem := dk_rot25_pop_le6_mem_15 A (by omega)
  simp only [rot25PopLe6List, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  first | exact h | (rw [h] at hp; exact absurd hp (by decide))

/-- All 14 masks in `rot25PopLe6List` other than `0x00083043#32` fail `canCancelS1Ch` (pure kernel `rfl`!). -/
theorem rot25_other14_canCancel_false :
    rot25PopLe6Other14.all (fun x => !canCancelS1Ch x) = true := rfl

theorem rot25_mem_eq_00083043_of_canCancel (x : BitVec 32)
    (hmem : x ∈ rot25PopLe6List) (hcan : canCancelS1Ch x = true) :
    x = 0x00083043#32 := by
  simp only [rot25PopLe6List, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | (have h := rot25_other14_canCancel_false; simp [rot25PopLe6Other14, hcan] at h)

/-- MAIN UNIQUENESS THEOREM: `xE = 0x00083043#32` is the UNIQUE `pop ≤ 6` `SAT` mask at `r = K - 3`
    for `DK = 0x0007f03f#32` across ALL `E, e22, e21 : BitVec 32`! -/
theorem dk_rot25_unique_pop_le6_xE (e23 e22 e21 : BitVec 32)
    (hp : popcount32 (e23 ^^^ (e23 + 0x0007f03f#32)) ≤ 6)
    (hr : rK3Eq 0x0007f03f#32 e23 e22 e21) :
    e23 ^^^ (e23 + 0x0007f03f#32) = 0x00083043#32 :=
  rot25_mem_eq_00083043_of_canCancel _
    (dk_rot25_pop_le6_mem_15 e23 hp)
    (rK3Eq_implies_canCancelS1Ch 0x0007f03f#32 e23 e22 e21 hr)

/-- Concrete FIPS 180-4 `r = K - 3` witness proving `DK = 0x0007f03f, xE = 0x00083043` is `SAT`. -/
theorem dk_rot25_xE_00083043_sat :
    (0xc2002002#32 ^^^ (0xc2002002#32 + 0x0007f03f#32)) = 0x00083043#32 ∧
    rK3Eq 0x0007f03f#32 0xc2002002#32 0x00080041#32 0x00000002#32 := by
  refine ⟨rfl, ?_⟩
  unfold rK3Eq S1 rotr32 Ch; rfl

/-- Exact factored 16-of-256 sign-pattern proof for `xE = 0x00083043#32` (`S1(xE)` = `{0,1,2,6,19,20,21,22}`):
    Low block (`[0,1,2,6]`, `ΔCh ∈ [-1,0,1]` on `{0,1,6}`): `8 / 16` sign patterns yield `0`.
    High block (`[19,20,21,22]`, `ΔCh ∈ [-1,0,1]` on `{12,13,19}`): `2 / 16` sign patterns yield `0`.
    Total: `8 × 2 = 16 / 256`! -/
private def sgnInt (b : Bool) : Int := if b then 1 else -1

private def loSum00083043 (m : Nat) : Int :=
  sgnInt (m.testBit 0) * 1 + sgnInt (m.testBit 1) * 2 +
  sgnInt (m.testBit 2) * 4 + sgnInt (m.testBit 3) * 64

private def canCancelLo00083043 (s : Int) : Bool :=
  [-1, 0, 1].any fun c0 =>
    [-1, 0, 1].any fun c1 =>
      [-1, 0, 1].any fun c6 =>
        s + c0 * 1 + c1 * 2 + c6 * 64 == 0

private def hiSum00083043 (m : Nat) : Int :=
  sgnInt (m.testBit 0) * 524288 + sgnInt (m.testBit 1) * 1048576 +
  sgnInt (m.testBit 2) * 2097152 + sgnInt (m.testBit 3) * 4194304

private def canCancelHi00083043 (s : Int) : Bool :=
  [-1, 0, 1].any fun c12 =>
    [-1, 0, 1].any fun c13 =>
      [-1, 0, 1].any fun c19 =>
        s + c12 * 4096 + c13 * 8192 + c19 * 524288 == 0

theorem dk_rot25_xE_00083043_lo_8_of_16 :
    ((List.range 16).filter (fun m => canCancelLo00083043 (loSum00083043 m))).length = 8 := rfl

theorem dk_rot25_xE_00083043_hi_2_of_16 :
    ((List.range 16).filter (fun m => canCancelHi00083043 (hiSum00083043 m))).length = 2 := rfl

theorem dk_rot25_xE_00083043_exact_16_of_256 :
    ((List.range 16).filter (fun m => canCancelLo00083043 (loSum00083043 m))).length *
    ((List.range 16).filter (fun m => canCancelHi00083043 (hiSum00083043 m))).length = 16 := rfl

/-- Direct magnitude proof: ALL `256` S1 sign patterns of `xA = 0x00081041#32` fail mod `2^32`
    because `±2^27` dominates `2^21 + 2^19 + 2^8 + 2^7 + 2^6 + 2^1 + 2^0 + (2^19 + 2^12 + 2^6 + 2^0)`! -/
theorem dk_rot25_xA_00081041_magnitude_gap (s27 : Bool) (rest ch : Int)
    (hrest : -2621891 ≤ rest ∧ rest ≤ 2621891)
    (hch   : -528449 ≤ ch ∧ ch ≤ 528449) :
    (sgnInt s27 * 134217728 + rest + ch) % 4294967296 ≠ 0 := by
  cases s27 <;> simp [sgnInt] <;> omega

/-- Combined uniqueness of the minimum-weight decoupled `(xA, xE)` pair for `DK = 0x0007f03f#32`. -/
theorem dk_rot25_unique_min_decoupled_pair
    (A E e22 e21 : BitVec 32)
    (hpA : popcount32 (A ^^^ (A + 0x0007f03f#32)) = 4)
    (hpE : popcount32 (E ^^^ (E + 0x0007f03f#32)) ≤ 6)
    (hrE : rK3Eq 0x0007f03f#32 E e22 e21) :
    (A ^^^ (A + 0x0007f03f#32)) = 0x00081041#32 ∧
    (E ^^^ (E + 0x0007f03f#32)) = 0x00083043#32 :=
  ⟨dk_rot25_xA_eq_00081041_of_pop4 A hpA,
   dk_rot25_unique_pop_le6_xE E e22 e21 hpE hrE⟩

/-! ## Section 5: Complete Classification of ALL 32 Cyclic Rotations of `0x00fe07e0#32` at `r = K - 3` -/

theorem fe07e0_all32_xA_canCancel_false :
    (List.range 32).all (fun r => !canCancelS1Ch (rotl32 0x01020820#32 r)) = true := rfl

/-- ALL 32 cyclic rotations of `xA = 0x01020820#32` (pop = 4) are unconditionally UNSAT at `r = K - 3`. -/
theorem fe07e0_all32_xA_rkm3_unsat (r : Fin 32) :
    ¬ ∃ e f g : BitVec 32, s1ChEq (rotl32 0x01020820#32 r.val) e f g := by
  rintro ⟨e, f, g, h⟩
  have hcan := s1ChEq_implies_canCancelS1Ch _ _ _ _ h
  have hall := fe07e0_all32_xA_canCancel_false
  rw [List.all_eq_true] at hall
  have hf := hall r.val (List.mem_range.mpr r.isLt)
  simp [hcan] at hf

def fe07e0SatWitness (r : Nat) : Option (BitVec 32 × BitVec 32 × BitVec 32) :=
  match r with
  |  0 => some (0xc0480000#32, 0x00000800#32, 0x01000020#32)
  |  1 => some (0x001e4000#32, 0x00001000#32, 0x02000040#32)
  |  2 => some (0x003c8000#32, 0x00002000#32, 0x04000080#32)
  |  3 => some (0x00790000#32, 0x00004000#32, 0x08000100#32)
  |  4 => some (0x01f20000#32, 0x00008000#32, 0x10000200#32)
  |  8 => some (0x0f200000#32, 0x00080000#32, 0x00002001#32)
  |  9 => some (0x1e400000#32, 0x00100000#32, 0x00004002#32)
  | 10 => some (0x3c800000#32, 0x00200000#32, 0x00008004#32)
  | 11 => some (0x79000000#32, 0x00400000#32, 0x00010008#32)
  | 12 => some (0xf2000000#32, 0x00800000#32, 0x00020010#32)
  | 13 => some (0xe4040000#32, 0x01040000#32, 0x00000020#32)
  | 14 => some (0x440e0000#32, 0x02080000#32, 0x00000040#32)
  | 15 => some (0x881c0000#32, 0x04100000#32, 0x00000080#32)
  | 16 => some (0x18380000#32, 0x00200000#32, 0x08000100#32)
  | 17 => some (0x30700000#32, 0x00400000#32, 0x10000200#32)
  | 18 => some (0x60e00000#32, 0x00800000#32, 0x20000400#32)
  | 19 => some (0xc1c00000#32, 0x01000000#32, 0x40000800#32)
  | 20 => some (0x82880400#32, 0x82000000#32, 0x00001000#32)
  | 21 => some (0x04180800#32, 0x04000001#32, 0x00002000#32)
  | 22 => some (0x08301000#32, 0x08000002#32, 0x00004000#32)
  | 23 => some (0x10602000#32, 0x10000004#32, 0x00008000#32)
  | 24 => some (0x01c04000#32, 0x00000008#32, 0x20010000#32)
  | 26 => some (0x83010000#32, 0x80000020#32, 0x00040001#32)
  | 27 => some (0x06024000#32, 0x00000040#32, 0x00080001#32)
  | 28 => some (0x0c048000#32, 0x00000080#32, 0x00100002#32)
  | 29 => some (0x18090000#32, 0x00000100#32, 0x00200004#32)
  | 30 => some (0x30120000#32, 0x00000200#32, 0x00400008#32)
  | 31 => some (0x60240000#32, 0x00000400#32, 0x00800010#32)
  | _  => none

private def checkRotWitness (r : Nat) : Bool :=
  let xe := rotl32 0x01060860#32 r
  match fe07e0SatWitness r with
  | none => !canCancelS1Ch xe
  | some (e, f, g) => ((S1 (e ^^^ xe) - S1 e) + (Ch (e ^^^ xe) f g - Ch e f g)) == 0#32

theorem fe07e0_all32_xE_check_true :
    (List.range 32).all checkRotWitness = true := rfl

theorem fe07e0_all32_xE_4_unsat (r : Nat) (hr : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 25) :
    ¬ ∃ e f g : BitVec 32, s1ChEq (rotl32 0x01060860#32 r) e f g := by
  rintro ⟨e, f, g, h⟩
  have hcan := s1ChEq_implies_canCancelS1Ch _ _ _ _ h
  have hall := fe07e0_all32_xE_check_true
  rw [List.all_eq_true] at hall
  rcases hr with rfl | rfl | rfl | rfl
  · have hc := hall 5 (by decide); unfold checkRotWitness fe07e0SatWitness at hc; simp [hcan] at hc
  · have hc := hall 6 (by decide); unfold checkRotWitness fe07e0SatWitness at hc; simp [hcan] at hc
  · have hc := hall 7 (by decide); unfold checkRotWitness fe07e0SatWitness at hc; simp [hcan] at hc
  · have hc := hall 25 (by decide); unfold checkRotWitness fe07e0SatWitness at hc; simp [hcan] at hc

theorem fe07e0_all32_xE_28_sat (r : Fin 32) (hr : r.val ≠ 5 ∧ r.val ≠ 6 ∧ r.val ≠ 7 ∧ r.val ≠ 25) :
    ∃ e f g : BitVec 32, s1ChEq (rotl32 0x01060860#32 r.val) e f g := by
  have hall := fe07e0_all32_xE_check_true
  rw [List.all_eq_true] at hall
  have hc := hall r.val (List.mem_range.mpr r.isLt)
  unfold checkRotWitness at hc
  cases hw : fe07e0SatWitness r.val with
  | none =>
      exfalso
      have hlt : r.val < 32 := r.isLt
      have hnone : r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨ r.val = 25 := by
        have hsub : ∀ k, k < 32 → fe07e0SatWitness k = none → (k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 25) := by decide
        exact hsub r.val hlt hw
      omega
  | some w =>
      obtain ⟨e, f, g⟩ := w
      refine ⟨e, f, g, ?_⟩
      simp only [hw, beq_iff_eq] at hc
      exact hc

theorem fe07e0_rkm3_sat_count_eq_28 :
    ((List.range 32).filter (fun r => (fe07e0SatWitness r).isSome)).length = 28 := rfl

theorem fe07e0_rkm3_unsat_count_eq_4 :
    ((List.range 32).filter (fun r => !(fe07e0SatWitness r).isSome)).length = 4 := rfl

/-! ## Section 6: Concrete Decoupled `(xA_pop4, xE_pop6)` FIPS 180-4 Witnesses -/

/-- `rot25+ #3` (`DK = 0x0007f03f, xA = 0x00081041, xE = 0x00083043`):
    verified Stage-0 `C1..C5` (`r5b_5_c4500`) + `r = K - 3` witness! -/
theorem witness_rot25_5w_decoupled_c1c5_and_rkm3 :
    c1c5Ok 0x0007f03f#32 0x00081041#32 0x63419a09#32
      0x015553ab#32 0xe9dc2b52#32 0x68e4549d#32 0xce999ffa#32 0xe9e4c49d#32 0x25e8cd68#32
      0xb75ffc77#32 0x0da8b44b#32 0x9a8ed846#32 0x705ddffa#32 0xe8123f39#32 = true ∧
    (0xc2002002#32 ^^^ (0xc2002002#32 + 0x0007f03f#32)) = 0x00083043#32 ∧
    rK3Eq 0x0007f03f#32 0xc2002002#32 0x00080041#32 0x00000002#32 := by
  refine ⟨rfl, rfl, ?_⟩
  unfold rK3Eq S1 rotr32 Ch; rfl

/-- `43R_H190_103f0008` (#1 H190 `43R` trail: `50.671 b` E2E, `|W[28]| = 1,559,552`):
    concrete `r = K - 3` witness with `xE = 0x30430008#32` (`xA = 0x10410008#32`, `pop = 4`). -/
theorem witness_43r_h190_103f0008_rkm3 :
    (0x19824000#32 ^^^ (0x19824000#32 + 0x103f0008#32)) = 0x30430008#32 ∧
    rK3Eq 0x103f0008#32 0x19824000#32 0x00410008#32 0x00020000#32 := by
  refine ⟨rfl, ?_⟩
  unfold rK3Eq S1 rotr32 Ch; rfl

/-- `43R_H190_103efff8` (`42.524 b` 1c SumF, `50.712 b` E2E, `|W[28]| = 1,495,040`):
    concrete `r = K - 3` witness with `xE = 0x30430008#32`. -/
theorem witness_43r_h190_103efff8_rkm3 :
    (0x19824008#32 ^^^ (0x19824008#32 + 0x103efff8#32)) = 0x30430008#32 ∧
    rK3Eq 0x103efff8#32 0x19824008#32 0x00410000#32 0x00020008#32 := by
  refine ⟨rfl, ?_⟩
  unfold rK3Eq S1 rotr32 Ch; rfl

/-- `43R_H121_ROT11-` (`DK = 0x0fc0fff8`, `42.543 b` 1c SumF, `50.784 b` E2E):
    concrete `r = K - 3` witness with `xE = 0x30430008#32`. -/
theorem witness_43r_h121_0fc0fff8_rkm3 :
    (0xd1c14008#32 ^^^ (0xd1c14008#32 + 0x0fc0fff8#32)) = 0x30430008#32 ∧
    rK3Eq 0x0fc0fff8#32 0xd1c14008#32 0x00020000#32 0x00410008#32 := by
  refine ⟨rfl, ?_⟩
  unfold rK3Eq S1 rotr32 Ch; rfl

/-! ## Section 7: Exact Axiom Audit (1-to-1 with Public Theorems) -/

#print axioms rK3Eq_to_s1ChEq
#print axioms s1ChEq_implies_canCancelS1Ch
#print axioms rK3Eq_implies_canCancelS1Ch
#print axioms s1_0x00081041
#print axioms s1_0x00083043
#print axioms canCancel_0x00081041_false
#print axioms canCancel_0x00083043_true
#print axioms dk_rot25_xA_rkm3_unsat
#print axioms dk_rot25_pop_le6_mem_15
#print axioms dk_rot25_pop_ge4
#print axioms dk_rot25_xA_eq_00081041_of_pop4
#print axioms rot25_other14_canCancel_false
#print axioms rot25_mem_eq_00083043_of_canCancel
#print axioms dk_rot25_unique_pop_le6_xE
#print axioms dk_rot25_xE_00083043_sat
#print axioms dk_rot25_xE_00083043_lo_8_of_16
#print axioms dk_rot25_xE_00083043_hi_2_of_16
#print axioms dk_rot25_xE_00083043_exact_16_of_256
#print axioms dk_rot25_xA_00081041_magnitude_gap
#print axioms dk_rot25_unique_min_decoupled_pair
#print axioms fe07e0_all32_xA_canCancel_false
#print axioms fe07e0_all32_xA_rkm3_unsat
#print axioms fe07e0_all32_xE_check_true
#print axioms fe07e0_all32_xE_4_unsat
#print axioms fe07e0_all32_xE_28_sat
#print axioms fe07e0_rkm3_sat_count_eq_28
#print axioms fe07e0_rkm3_unsat_count_eq_4
#print axioms witness_rot25_5w_decoupled_c1c5_and_rkm3
#print axioms witness_43r_h190_103f0008_rkm3
#print axioms witness_43r_h190_103efff8_rkm3
#print axioms witness_43r_h121_0fc0fff8_rkm3

end Sha256Sfs43DecoupledXeClassification
