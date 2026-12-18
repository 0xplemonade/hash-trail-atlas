/-
Wild10_Lamb_P1D1_P1D8_Rot1K31.lean
Pure-kernel Lean 4 formalization of four algebraic breakthroughs (credited to Lamb,
2026-12-15) stacking directly onto K_31-CF3 / EXMAN R=39 SHA-256:

  1. P1-D1 (`lamb_p1d1_w18_single_variable_law`):
     On any fixed (cv, a0, a1, a2) with W11 = ca3_base - a3,
       W18(a3) = C18 + F_odd(a3 + c3),   F_odd(x) = s0(x) - x,
     where both c3 and C18 are 100% independent of a3.
  2. P1-D8 (`lamb_p1d8_cv4_7_independence_of_e0_e7_and_w4_w11`, `lamb_p1d8_w3_linear_cv4_shift`):
     In the Double-Claw Steps 0..11 reconstruction, (e0..e7, W4..W11) are 100% independent
     of (cv4, cv5, cv6, cv7), and W3 shifts linearly as -cv4 (enabling 1-per-CV stopping
     to lift cleanly from Step 17 to Step 18 without correlation assumptions).
  3. G2_ASYM_CHAR_CORE (`lamb_s1_01084801_exact`, `lamb_s1_01084801_inside_s1_xz`):
     S1(0x01084801) = 0x800000a9 (weight 5) and 0x01084801 is 100% contained in
     S1(0x06020000), restoring dE14 = 0 on b=31 (K_31-NAF5 / K_31-CF3) with zero
     bits outside S1(xZ).
  4. Exact `rol1` Equivariance & Bit-0 Carry Wrap-Around Defect Law
     (`rol1_equivariance_S0/S1/ch32/maj32`, `rol1_add_bit0_defect_law`, `b31_bit31_add_eq_xor`):
     S0, S1, ch32, maj32 commute identically with rol1, and modular addition under rol1
     incurs ONLY the pure bit-0 defect `msb32(x + y) - msb32(x) - msb32(y) ∈ {-2,-1,0,+1}`.

Verification policy:
  - Pure Lean 4 kernel proofs ONLY (NO sorry, NO bv_decide, NO native_decide,
    NO custom axioms, NO maxRecDepth overrides).
  - Checked via `#print axioms` on every public theorem.
-/

namespace Wild10LambR39

abbrev W32 := BitVec 32

def ror32 (x : W32) (n : Nat) : W32 :=
  BitVec.rotateRight x n

def rol1 (x : W32) : W32 :=
  BitVec.rotateLeft x 1

def S0 (x : W32) : W32 :=
  ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22

def S1 (x : W32) : W32 :=
  ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25

def s0 (x : W32) : W32 :=
  ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)

def s1 (x : W32) : W32 :=
  ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)

def ch32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def F_odd (x : W32) : W32 :=
  s0 x - x

def msb32 (x : W32) : W32 :=
  if x.getLsbD 31 then 1#32 else 0#32

-- ============================================================================
-- Helper modular W32 & bit-level lemmas (100% pure kernel)
-- ============================================================================

private theorem w32_add_comm (a b : W32) : a + b = b + a := BitVec.add_comm a b
private theorem w32_add_assoc (a b c : W32) : a + b + c = a + (b + c) := BitVec.add_assoc a b c
private theorem w32_sub_eq (a b : W32) : a - b = a + (-b) := BitVec.sub_eq_add_neg a b

private theorem w32_add_neg_self (b : W32) : b + (-b) = 0#32 := by
  rw [← w32_sub_eq, BitVec.sub_self]

private theorem ror32_getLsbD (x : W32) (n i : Nat) (hi : i < 32) :
    (ror32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  have hm : (i + n) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hm]
  simp only [ror32, BitVec.getElem_rotateRight]
  split
  · congr 1; omega
  · congr 1; omega

private theorem rol1_getLsbD (x : W32) (i : Nat) (hi : i < 32) :
    (rol1 x).getLsbD i = x.getLsbD ((i + 31) % 32) := by
  have hm : (i + 31) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hm]
  simp only [rol1, BitVec.getElem_rotateLeft]
  split
  · congr 1; omega
  · congr 1; omega

private theorem ror32_rol1_comm (x : W32) (n : Nat) :
    ror32 (rol1 x) n = rol1 (ror32 x n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm1 : (i + n) % 32 < 32 := Nat.mod_lt _ (by decide)
  have hm2 : (i + 31) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [ror32_getLsbD _ n i hi, rol1_getLsbD _ _ hm1,
      rol1_getLsbD _ i hi, ror32_getLsbD _ n _ hm2]
  congr 1
  omega

private theorem w32_add_sub_cancel_pairs (A B mx my mxy : W32) :
    (A + B + mxy) - (A + mx + (B + my)) = mxy - mx - my := by
  simp only [w32_sub_eq, BitVec.neg_add, w32_add_assoc]
  have h1 : A + (B + (mxy + (-A + (-mx + (-B + -my))))) =
            (A + -A) + ((B + -B) + (mxy + (-mx + -my))) := by
    rw [w32_add_comm mxy (-A + (-mx + (-B + -my))),
        w32_add_assoc (-A) (-mx + (-B + -my)) mxy,
        w32_add_comm B (-A + ((-mx + (-B + -my)) + mxy)),
        w32_add_assoc (-A) (((-mx + (-B + -my)) + mxy)) B,
        ← w32_add_assoc A (-A)]
    congr 1
    rw [w32_add_comm (-mx) (-B + -my),
        w32_add_assoc (-B) (-my) (-mx),
        w32_add_assoc (-B) (-my + -mx) mxy,
        w32_add_assoc (-B) ((-my + -mx) + mxy) B,
        w32_add_comm ((-my + -mx) + mxy) B,
        ← w32_add_assoc (-B) B ((-my + -mx) + mxy),
        w32_add_comm (-B) B]
    congr 1
    rw [w32_add_comm (-my + -mx) mxy, w32_add_comm (-my) (-mx)]
  exact h1.trans (by rw [w32_add_neg_self, w32_add_neg_self, BitVec.zero_add, BitVec.zero_add])

-- ============================================================================
-- Theorem 1 (Lamb P1-D1): Exact Single-Variable Row-18 Identity on a3-Mate Cubes
-- ============================================================================

/--
Lamb's `P1-D1` exact identity:
Under the SHA-256 Step-3 and Step-18 equations with `W11 = ca3_base - a3`,
`W18(a3) = C18 + F_odd(a3 + c3)` universally for all 32-bit words, where
`c3` and `C18` are completely independent of `a3` (and `cv0` cancels identically!).
-/
theorem lamb_p1d1_w18_single_variable_law
    (a3 cv0 cv4 a0 a1 a2 e0 e1 e2 K3 W2 W16 ca3_base : W32) :
    let e3  := a3 + cv0 - S0 a2 - maj32 a2 a1 a0
    let W3  := e3 - cv0 - cv4 - S1 e2 - ch32 e2 e1 e0 - K3
    let W11 := ca3_base - a3
    let W18 := s1 W16 + W11 + s0 W3 + W2
    let c3  := -S0 a2 - maj32 a2 a1 a0 - cv4 - S1 e2 - ch32 e2 e1 e0 - K3
    let C18 := s1 W16 + ca3_base + W2 + c3
    W18 = C18 + F_odd (a3 + c3) := by
  intro e3 W3 W11 W18 c3 C18
  have hW3 : W3 = a3 + c3 := by
    dsimp only [W3, e3, c3]
    simp only [w32_sub_eq, w32_add_assoc]
    have hc : cv0 + (-S0 a2 + (-maj32 a2 a1 a0 + (-cv0 + (-cv4 + (-S1 e2 + (-ch32 e2 e1 e0 + -K3)))))) =
              -S0 a2 + (-maj32 a2 a1 a0 + (-cv4 + (-S1 e2 + (-ch32 e2 e1 e0 + -K3)))) := by
      rw [← w32_add_assoc (-S0 a2), ← w32_add_assoc cv0, w32_add_comm cv0 (-S0 a2 + -maj32 a2 a1 a0),
          w32_add_assoc (-S0 a2 + -maj32 a2 a1 a0) cv0, ← w32_add_assoc cv0 (-cv0),
          w32_add_neg_self, BitVec.zero_add, w32_add_assoc]
    exact congrArg (a3 + ·) hc
  dsimp only [W18, W11, C18, F_odd]
  rw [hW3]
  simp only [w32_sub_eq, BitVec.neg_add]
  have hcancel : c3 + (s0 (a3 + c3) + (-a3 + -c3)) = -a3 + s0 (a3 + c3) := by
    rw [w32_add_comm (-a3) (-c3), ← w32_add_assoc (s0 (a3 + c3)) (-c3) (-a3),
        w32_add_comm (s0 (a3 + c3) + -c3) (-a3), ← w32_add_assoc c3 (-a3),
        w32_add_comm c3 (-a3), w32_add_assoc (-a3) c3, w32_add_comm (s0 (a3 + c3)) (-c3),
        ← w32_add_assoc c3 (-c3), w32_add_neg_self, BitVec.zero_add]
  rw [w32_add_assoc (s1 W16 + ca3_base + W2) c3, hcancel]
  rw [w32_add_assoc (s1 W16 + ca3_base) W2 (-a3 + s0 (a3 + c3)),
      w32_add_comm W2 (-a3 + s0 (a3 + c3)),
      ← w32_add_assoc (s1 W16 + ca3_base) (-a3 + s0 (a3 + c3)) W2,
      ← w32_add_assoc (s1 W16 + ca3_base) (-a3) (s0 (a3 + c3)),
      w32_add_assoc (s1 W16) ca3_base (-a3)]

-- ============================================================================
-- Theorem 2 (Lamb P1-D8): Exact (cv4..cv7) Independence of (e0..e7, W4..W11)
--                         and Linear -cv4 Shift of W3
-- ============================================================================

structure ClawStep0to11 where
  e0 : W32
  e1 : W32
  e2 : W32
  e3 : W32
  e4 : W32
  e5 : W32
  e6 : W32
  e7 : W32
  W4 : W32
  W5 : W32
  W6 : W32
  W7 : W32
  W8 : W32
  W9 : W32
  W10 : W32
  W11 : W32
  deriving DecidableEq

/-- Exact Steps 0..11 reconstruction matching `r39_v51_freestanding.c:2091-2110`. -/
def reconstructSteps0to11
    (cv0 cv1 cv2 cv3 _cv4 _cv5 _cv6 _cv7 : W32)
    (a0 a1 a2 a3 coreA4 coreA5 coreA6 coreA7 coreE8 coreE9 coreE10 coreE11 : W32)
    (K4 K5 K6 K7 K8 K9 K10 K11 : W32) : ClawStep0to11 :=
  let e0 := a0 + cv3 - S0 cv0 - maj32 cv0 cv1 cv2
  let e1 := a1 + cv2 - S0 a0  - maj32 a0 cv0 cv1
  let e2 := a2 + cv1 - S0 a1  - maj32 a1 a0 cv0
  let e3 := a3 + cv0 - S0 a2  - maj32 a2 a1 a0
  let e4 := coreA4 + a0 - S0 a3     - maj32 a3 a2 a1
  let e5 := coreA5 + a1 - S0 coreA4 - maj32 coreA4 a3 a2
  let e6 := coreA6 + a2 - S0 coreA5 - maj32 coreA5 coreA4 a3
  let e7 := coreA7 + a3 - S0 coreA6 - maj32 coreA6 coreA5 coreA4
  let W4  := e4      - a0     - e0 - S1 e3      - ch32 e3 e2 e1           - K4
  let W5  := e5      - a1     - e1 - S1 e4      - ch32 e4 e3 e2           - K5
  let W6  := e6      - a2     - e2 - S1 e5      - ch32 e5 e4 e3           - K6
  let W7  := e7      - a3     - e3 - S1 e6      - ch32 e6 e5 e4           - K7
  let W8  := coreE8  - coreA4 - e4 - S1 e7      - ch32 e7 e6 e5           - K8
  let W9  := coreE9  - coreA5 - e5 - S1 coreE8  - ch32 coreE8 e7 e6       - K9
  let W10 := coreE10 - coreA6 - e6 - S1 coreE9  - ch32 coreE9 coreE8 e7   - K10
  let W11 := coreE11 - coreA7 - e7 - S1 coreE10 - ch32 coreE10 coreE9 coreE8 - K11
  { e0, e1, e2, e3, e4, e5, e6, e7, W4, W5, W6, W7, W8, W9, W10, W11 }

def reconstructW3
    (cv0 cv1 cv2 cv3 cv4 : W32) (a0 a1 a2 a3 K3 : W32) : W32 :=
  let e0 := a0 + cv3 - S0 cv0 - maj32 cv0 cv1 cv2
  let e1 := a1 + cv2 - S0 a0  - maj32 a0 cv0 cv1
  let e2 := a2 + cv1 - S0 a1  - maj32 a1 a0 cv0
  let e3 := a3 + cv0 - S0 a2  - maj32 a2 a1 a0
  e3 - cv0 - cv4 - S1 e2 - ch32 e2 e1 e0 - K3

/--
Lamb's `P1-D8` exact independence theorem:
All 8 reconstructed state words `(e0..e7)` and all 8 reconstructed message words `(W4..W11)`
are 100% independent of `(cv4, cv5, cv6, cv7)` (in particular `E_{-1} = cv4`).
-/
theorem lamb_p1d8_cv4_7_independence_of_e0_e7_and_w4_w11
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 cv4' cv5' cv6' cv7' : W32)
    (a0 a1 a2 a3 coreA4 coreA5 coreA6 coreA7 coreE8 coreE9 coreE10 coreE11 : W32)
    (K4 K5 K6 K7 K8 K9 K10 K11 : W32) :
    reconstructSteps0to11 cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7
      a0 a1 a2 a3 coreA4 coreA5 coreA6 coreA7 coreE8 coreE9 coreE10 coreE11
      K4 K5 K6 K7 K8 K9 K10 K11 =
    reconstructSteps0to11 cv0 cv1 cv2 cv3 cv4' cv5' cv6' cv7'
      a0 a1 a2 a3 coreA4 coreA5 coreA6 coreA7 coreE8 coreE9 coreE10 coreE11
      K4 K5 K6 K7 K8 K9 K10 K11 := rfl

private theorem w32_linear_sub_shift (B C x y : W32) :
    (B - y + C) - (B - x + C) = x - y := by
  simp only [w32_sub_eq, BitVec.neg_add, BitVec.neg_neg, w32_add_assoc]
  have h1 : B + (-y + (C + (-B + (x + -C)))) = (B + -B) + ((C + -C) + (x + -y)) := by
    rw [w32_add_comm (-B) (x + -C), w32_add_assoc x (-C) (-B),
        w32_add_comm C (x + (-C + -B)), w32_add_assoc x (-C + -B) C,
        w32_add_comm (-C + -B) C, ← w32_add_assoc C (-C) (-B),
        w32_add_comm x (C + -C + -B),
        w32_add_comm (-y) ((C + -C + -B) + x),
        w32_add_assoc (C + -C) (-B) x,
        w32_add_assoc (C + -C) (-B + x) (-y),
        w32_add_comm (C + -C) (-B + x + -y),
        w32_add_assoc (-B) x (-y),
        w32_add_assoc (-B) (x + -y) (C + -C),
        ← w32_add_assoc B (-B) ((x + -y) + (C + -C)),
        w32_add_comm (x + -y) (C + -C)]
  exact h1.trans (by rw [w32_add_neg_self, w32_add_neg_self, BitVec.zero_add, BitVec.zero_add])

/--
Lamb's `P1-D8` companion linear-shift law:
Changing `cv4` (`E_{-1}`) to `cv4'` shifts `W3` purely linearly by `cv4 - cv4'`,
with zero effect on `(e0..e7, W4..W11)`.
-/
theorem lamb_p1d8_w3_linear_cv4_shift
    (cv0 cv1 cv2 cv3 cv4 cv4' a0 a1 a2 a3 K3 : W32) :
    reconstructW3 cv0 cv1 cv2 cv3 cv4' a0 a1 a2 a3 K3 -
    reconstructW3 cv0 cv1 cv2 cv3 cv4  a0 a1 a2 a3 K3 = cv4 - cv4' := by
  unfold reconstructW3
  dsimp only
  let e0 := a0 + cv3 - S0 cv0 - maj32 cv0 cv1 cv2
  let e1 := a1 + cv2 - S0 a0  - maj32 a0 cv0 cv1
  let e2 := a2 + cv1 - S0 a1  - maj32 a1 a0 cv0
  let e3 := a3 + cv0 - S0 a2  - maj32 a2 a1 a0
  have h1 : ∀ z : W32, e3 - cv0 - z - S1 e2 - ch32 e2 e1 e0 - K3 =
            (e3 - cv0) - z + (-S1 e2 - ch32 e2 e1 e0 - K3) := by
    intro z; simp only [w32_sub_eq, w32_add_assoc]
  rw [h1 cv4', h1 cv4]
  exact w32_linear_sub_shift (e3 - cv0) (-S1 e2 - ch32 e2 e1 e0 - K3) cv4 cv4'

-- ============================================================================
-- Theorem 3 (Lamb G2_ASYM_CHAR_CORE): S1(0x01084801) = 0x800000a9 & S1(xZ) Containment
-- ============================================================================

/-- Exact weight-5 `S1` image enabling algebraic `dE14 = 0` restoration on `b = 31`. -/
theorem lamb_s1_01084801_exact :
    S1 0x01084801#32 = 0x800000a9#32 := by decide

/-- `0x01084801` lies 100% inside `S1(0x06020000)` (zero extra `Ch21` bits on `K_31-CF3`). -/
theorem lamb_s1_01084801_inside_s1_xz :
    (0x01084801#32 &&& ~~~(S1 0x06020000#32)) = 0#32 := by decide

-- ============================================================================
-- Theorem 4: Exact `rol1` Equivariance & Bit-0 Modular Addition Defect Law
-- ============================================================================

theorem rol1_equivariance_S0 (x : W32) : S0 (rol1 x) = rol1 (S0 x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [S0, BitVec.getLsbD_xor]
  rw [rol1_getLsbD _ i hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  rw [ror32_rol1_comm, ror32_rol1_comm, ror32_rol1_comm]
  rw [rol1_getLsbD _ i hi, rol1_getLsbD _ i hi, rol1_getLsbD _ i hi]

theorem rol1_equivariance_S1 (x : W32) : S1 (rol1 x) = rol1 (S1 x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [S1, BitVec.getLsbD_xor]
  rw [rol1_getLsbD _ i hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  rw [ror32_rol1_comm, ror32_rol1_comm, ror32_rol1_comm]
  rw [rol1_getLsbD _ i hi, rol1_getLsbD _ i hi, rol1_getLsbD _ i hi]

theorem rol1_equivariance_ch32 (x y z : W32) :
    ch32 (rol1 x) (rol1 y) (rol1 z) = rol1 (ch32 x y z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (i + 31) % 32 < 32 := Nat.mod_lt _ (by decide)
  simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
             rol1_getLsbD _ i hi, hi, hm, decide_true, Bool.true_and]

theorem rol1_equivariance_maj32 (x y z : W32) :
    maj32 (rol1 x) (rol1 y) (rol1 z) = rol1 (maj32 x y z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, rol1_getLsbD _ i hi]

/-- Exact decomposition `rol1 x = (x <<< 1) + msb32 x` for all `x : BitVec 32`. -/
theorem rol1_eq_shl1_add_msb (x : W32) :
    rol1 x = (x <<< 1) + msb32 x := by
  have h1 : (x <<< 1).toNat = (2 * x.toNat) % 2^32 := by
    simp [BitVec.toNat_shiftLeft]; omega
  have hmsb_nat : (msb32 x).toNat = if x.getLsbD 31 then 1 else 0 := by
    unfold msb32; cases x.getLsbD 31 <;> rfl
  have hmsb_le : (msb32 x).toNat ≤ 1 := by
    rw [hmsb_nat]; split <;> omega
  have hlt_sum : (2 * x.toNat) % 2^32 + (msb32 x).toNat < 2^32 := by omega
  have h2 : (rol1 x).toNat = (2 * x.toNat) % 2^32 + (msb32 x).toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 32
    · change (rol1 x).getLsbD i = ((2 * x.toNat) % 2^32 + (msb32 x).toNat).testBit i
      rw [rol1_getLsbD x i hi]
      cases i with
      | zero =>
        have h31 : (0 + 31) % 32 = 31 := by decide
        rw [h31, Nat.testBit_zero, hmsb_nat]
        cases x.getLsbD 31 <;> simp <;> omega
      | succ j =>
        have hidx : (j + 1 + 31) % 32 = j := by omega
        rw [hidx, hmsb_nat]
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv : ((2 * x.toNat) % 2^32 + if x.getLsbD 31 then 1 else 0) / (2 * 2 ^ j) =
                    ((2 * x.toNat) % 2^32) / (2 * 2 ^ j) := by
          have h01 : (if x.getLsbD 31 then 1 else 0) < 2 := by split <;> omega
          have hev : ((2 * x.toNat) % 2^32) % 2 = 0 := by omega
          have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
          have hq : ((2 * x.toNat) % 2^32) = 2 * (((2 * x.toNat) % 2^32) / 2) := by omega
          have hstep1 : ((2 * x.toNat) % 2^32 + if x.getLsbD 31 then 1 else 0) / 2 =
                        ((2 * x.toNat) % 2^32) / 2 := by omega
          rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep1]
        have hrhs : ((2 * x.toNat) % 2^32 + if x.getLsbD 31 then 1 else 0).testBit (j + 1) =
                    ((x <<< 1).toNat).testBit (j + 1) := by
          rw [h1]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, hdiv]
        rw [hrhs]
        change x.getLsbD j = (x <<< 1).getLsbD (j + 1)
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
                   show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false,
                   Nat.add_sub_cancel]
    · have hlt1 : (rol1 x).toNat < 2^32 := (rol1 x).isLt
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_sum (Nat.pow_le_pow_right (by decide) (by omega)))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h1, h2]
  exact (Nat.mod_eq_of_lt hlt_sum).symm

/--
Exact bit-0 modular addition defect law under `rol1`:
For ALL `x, y : BitVec 32`,
  `rol1 (x + y) - (rol1 x + rol1 y) = msb32 (x + y) - msb32 x - msb32 y`.
In particular, EVERY modular addition defect of `rotl1(CORE_351)` is purely a
bit-0 wrap-around defect in `{-2, -1, 0, +1}`!
-/
theorem rol1_add_bit0_defect_law (x y : W32) :
    rol1 (x + y) - (rol1 x + rol1 y) = msb32 (x + y) - msb32 x - msb32 y := by
  have hshl : ((x + y) <<< 1) = (x <<< 1) + (y <<< 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add]
    omega
  rw [rol1_eq_shl1_add_msb (x + y), rol1_eq_shl1_add_msb x, rol1_eq_shl1_add_msb y, hshl]
  exact w32_add_sub_cancel_pairs (x <<< 1) (y <<< 1) (msb32 x) (msb32 y) (msb32 (x + y))

-- ============================================================================
-- Theorem 5: b = 31 Zero-Carry Sign-Blindness (`+ 2^31 = XOR 2^31`)
-- ============================================================================

private theorem testBit_add_pow31_lt (y i : Nat) (hi : i < 31) :
    (y + 2^31).testBit i = y.testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h31 : 2^31 = 2^i * (2 * 2^(30 - i)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1; omega
  have hpos : 0 < 2^i := Nat.pow_pos (by decide)
  rw [h31, Nat.add_mul_div_left _ _ hpos]
  have hmod : (y / 2^i + 2 * 2^(30 - i)) % 2 = (y / 2^i) % 2 := by omega
  rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, hmod]

theorem b31_bit31_add_eq_xor (x : W32) :
    x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_xor]
  have h80 : (0x80000000#32).toNat = 2^31 := by decide
  rw [h80]
  have hlt : x.toNat < 2^32 := x.isLt
  by_cases hhi : x.toNat < 2^31
  · have hmod : (x.toNat + 2^31) % 2^32 = x.toNat + 2^31 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    by_cases hi : i = 31
    · subst hi
      have hx31 : x.toNat.testBit 31 = false := Nat.testBit_lt_two_pow hhi
      have h231 : (2^31 : Nat).testBit 31 = true := by decide
      have hsum : (x.toNat + 2^31).testBit 31 = true := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : (x.toNat + 2^31) / 2^31 = 1 := by omega
        rw [this]; decide
      rw [hx31, h231, hsum]; rfl
    · have h2i : (2^31 : Nat).testBit i = false := by
        rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hi)
      rw [h2i, Bool.xor_false]
      by_cases hlt31 : i < 31
      · exact testBit_add_pow31_lt x.toNat i hlt31
      · have hgt31 : 32 ≤ i := by omega
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : x.toNat + 2^31 < 2^32) (Nat.pow_le_pow_right (by decide) hgt31)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hgt31))]
  · have hge : 2^31 ≤ x.toNat := by omega
    have hmod : (x.toNat + 2^31) % 2^32 = x.toNat - 2^31 := by omega
    rw [hmod]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    by_cases hi : i = 31
    · subst hi
      have hx31 : x.toNat.testBit 31 = true := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : x.toNat / 2^31 = 1 := by omega
        rw [this]; decide
      have h231 : (2^31 : Nat).testBit 31 = true := by decide
      have hsub : (x.toNat - 2^31).testBit 31 = false := Nat.testBit_lt_two_pow (by omega)
      rw [hx31, h231, hsub]; rfl
    · have h2i : (2^31 : Nat).testBit i = false := by
        rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hi)
      rw [h2i, Bool.xor_false]
      by_cases hlt31 : i < 31
      · have hxy : x.toNat = (x.toNat - 2^31) + 2^31 := by omega
        conv => rhs; rw [hxy]
        exact (testBit_add_pow31_lt (x.toNat - 2^31) i hlt31).symm
      · have hgt31 : 32 ≤ i := by omega
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : x.toNat - 2^31 < 2^32) (Nat.pow_le_pow_right (by decide) hgt31)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hgt31))]

-- Axiom audit on every public theorem
#print axioms lamb_p1d1_w18_single_variable_law
#print axioms lamb_p1d8_cv4_7_independence_of_e0_e7_and_w4_w11
#print axioms lamb_p1d8_w3_linear_cv4_shift
#print axioms lamb_s1_01084801_exact
#print axioms lamb_s1_01084801_inside_s1_xz
#print axioms rol1_equivariance_S0
#print axioms rol1_equivariance_S1
#print axioms rol1_equivariance_ch32
#print axioms rol1_equivariance_maj32
#print axioms rol1_eq_shl1_add_msb
#print axioms rol1_add_bit0_defect_law
#print axioms b31_bit31_add_eq_xor

end Wild10LambR39
