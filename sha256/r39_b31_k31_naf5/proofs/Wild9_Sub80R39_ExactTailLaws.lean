/-
Wild9_Sub80R39_ExactTailLaws.lean
Pure-kernel Lean 4 formalization of the exact sub-2^80 SHA-256 R=39 tail collapse laws,
EXMAN witness soundness, W[17] modular invariance, and Double-Claw a3 perturbation laws.

Verification policy:
  - Pure Lean 4 kernel proofs ONLY (NO sorry, NO bv_decide, NO native_decide, NO custom axioms, NO maxRecDepth overrides).
  - Checked via `#print axioms` on every public theorem.
-/

namespace Wild9Sub80R39

abbrev W32 := BitVec 32

def ror32 (x : W32) (n : Nat) : W32 :=
  BitVec.rotateRight x n

def S0 (x : W32) : W32 :=
  ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22

def S1 (x : W32) : W32 :=
  ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25

def ch32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : W32) : W32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

structure ShaState where
  a : W32
  b : W32
  c : W32
  d : W32
  e : W32
  f : W32
  g : W32
  h : W32
  deriving DecidableEq, Repr

def shaStep (s : ShaState) (k w : W32) : ShaState :=
  let t1 := s.h + S1 s.e + ch32 s.e s.f s.g + k + w
  let t2 := S0 s.a + maj32 s.a s.b s.c
  { a := t1 + t2
    b := s.a
    c := s.b
    d := s.c
    e := s.d + t1
    f := s.e
    g := s.f
    h := s.g }

-- ============================================================================
-- Helper bit-level & modular W32 ring lemmas (100% pure kernel, fast!)
-- ============================================================================

private theorem ror32_getLsbD (x : W32) (n i : Nat) (hi : i < 32) :
    (ror32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  have hm : (i + n) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hm]
  simp only [ror32, BitVec.getElem_rotateRight]
  split
  · congr 1; omega
  · congr 1; omega

private theorem w32_eq_of_getLsbD {x y : W32}
    (h : ∀ i, i < 32 → x.getLsbD i = y.getLsbD i) : x = y :=
  BitVec.eq_of_getLsbD_eq h

private theorem w32_add_comm (a b : W32) : a + b = b + a := BitVec.add_comm a b
private theorem w32_add_assoc (a b c : W32) : a + b + c = a + (b + c) := BitVec.add_assoc a b c
private theorem w32_sub_eq (a b : W32) : a - b = a + (-b) := BitVec.sub_eq_add_neg a b

private theorem w32_add_neg_self (b : W32) : b + (-b) = 0#32 := by
  rw [← w32_sub_eq, BitVec.sub_self]

private theorem w32_neg_add_self (b : W32) : (-b) + b = 0#32 := by
  rw [w32_add_comm, w32_add_neg_self]

private theorem w32_sub_add_cancel (a b : W32) : (a - b) + b = a := by
  rw [w32_sub_eq, w32_add_assoc, w32_neg_add_self, BitVec.add_zero]

private theorem w32_add_sub_add_right (a b c : W32) : (a + c) - (b + c) = a - b := by
  rw [w32_sub_eq, BitVec.neg_add, w32_sub_eq (-b) c, w32_add_assoc, ← w32_add_assoc c (-b) (-c),
      w32_add_comm c (-b), w32_add_assoc (-b) c (-c), w32_add_neg_self,
      BitVec.add_zero, ← w32_sub_eq]

private theorem w32_sub_add_sub (a b c d : W32) : (a + c) - (b + d) = (a - b) + (c - d) := by
  rw [w32_sub_eq, BitVec.neg_add, w32_sub_eq (-b) d, w32_sub_eq a b, w32_sub_eq c d]
  rw [w32_add_assoc, ← w32_add_assoc c (-b) (-d), w32_add_comm c (-b),
      w32_add_assoc (-b) c (-d), ← w32_add_assoc a (-b)]

private theorem w32_eq_of_sub_eq_zero {a b : W32} (h : a - b = 0#32) : a = b := by
  have h1 := congrArg (· + b) h
  simpa [w32_sub_add_cancel, BitVec.zero_add] using h1

theorem S1_xor (x y : W32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  apply w32_eq_of_getLsbD
  intro i hi
  simp only [S1, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi]
  cases x.getLsbD ((i + 6) % 32) <;> cases y.getLsbD ((i + 6) % 32) <;>
  cases x.getLsbD ((i + 11) % 32) <;> cases y.getLsbD ((i + 11) % 32) <;>
  cases x.getLsbD ((i + 25) % 32) <;> cases y.getLsbD ((i + 25) % 32) <;> rfl

-- ============================================================================
-- THEOREM 1: Universal Step-23 / R19 S1 6-to-4 Bit Collapse Identity!
-- For EVERY 32-bit word x, S1(ror(x, 11) ^^^ ror(x, 25)) collapses from 6 terms
-- to EXACTLY 4 terms because ror(ror(x, 11), 25) = ror(ror(x, 25), 11) cancels!
-- ============================================================================

theorem sha256_S1_comm_rot_collapse_law (x : W32) :
    S1 (ror32 x 11 ^^^ ror32 x 25) =
      ror32 x 17 ^^^ ror32 x 22 ^^^ ror32 x 31 ^^^ ror32 x 18 := by
  apply w32_eq_of_getLsbD
  intro i hi
  have h6  : (i + 6) % 32 < 32  := Nat.mod_lt _ (by decide)
  have h11 : (i + 11) % 32 < 32 := Nat.mod_lt _ (by decide)
  have h25 : (i + 25) % 32 < 32 := Nat.mod_lt _ (by decide)
  simp only [S1, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi,
             ror32_getLsbD _ _ ((i + 6) % 32) h6,
             ror32_getLsbD _ _ ((i + 11) % 32) h11,
             ror32_getLsbD _ _ ((i + 25) % 32) h25]
  have e1 : ((i + 6) % 32 + 11) % 32 = (i + 17) % 32 := by omega
  have e2 : ((i + 6) % 32 + 25) % 32 = (i + 31) % 32 := by omega
  have e3 : ((i + 11) % 32 + 11) % 32 = (i + 22) % 32 := by omega
  have e4 : ((i + 11) % 32 + 25) % 32 = (i + 4) % 32 := by omega
  have e5 : ((i + 25) % 32 + 11) % 32 = (i + 4) % 32 := by omega
  have e6 : ((i + 25) % 32 + 25) % 32 = (i + 18) % 32 := by omega
  rw [e1, e2, e3, e4, e5, e6]
  cases x.getLsbD ((i + 17) % 32) <;> cases x.getLsbD ((i + 31) % 32) <;>
  cases x.getLsbD ((i + 22) % 32) <;> cases x.getLsbD ((i + 4) % 32) <;>
  cases x.getLsbD ((i + 18) % 32) <;> rfl

theorem sha256_S1_comm_rot_collapse_6_11 (x : W32) :
    S1 (ror32 x 6 ^^^ ror32 x 11) =
      ror32 x 12 ^^^ ror32 x 22 ^^^ ror32 x 31 ^^^ ror32 x 4 := by
  apply w32_eq_of_getLsbD
  intro i hi
  have h6  : (i + 6) % 32 < 32  := Nat.mod_lt _ (by decide)
  have h11 : (i + 11) % 32 < 32 := Nat.mod_lt _ (by decide)
  have h25 : (i + 25) % 32 < 32 := Nat.mod_lt _ (by decide)
  simp only [S1, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi,
             ror32_getLsbD _ _ ((i + 6) % 32) h6,
             ror32_getLsbD _ _ ((i + 11) % 32) h11,
             ror32_getLsbD _ _ ((i + 25) % 32) h25]
  have e1 : ((i + 6) % 32 + 6) % 32 = (i + 12) % 32 := by omega
  have e2 : ((i + 6) % 32 + 11) % 32 = (i + 17) % 32 := by omega
  have e3 : ((i + 11) % 32 + 6) % 32 = (i + 17) % 32 := by omega
  have e4 : ((i + 11) % 32 + 11) % 32 = (i + 22) % 32 := by omega
  have e5 : ((i + 25) % 32 + 6) % 32 = (i + 31) % 32 := by omega
  have e6 : ((i + 25) % 32 + 11) % 32 = (i + 4) % 32 := by omega
  rw [e1, e2, e3, e4, e5, e6]
  cases x.getLsbD ((i + 12) % 32) <;> cases x.getLsbD ((i + 17) % 32) <;>
  cases x.getLsbD ((i + 22) % 32) <;> cases x.getLsbD ((i + 31) % 32) <;>
  cases x.getLsbD ((i + 4) % 32) <;> rfl

theorem sha256_k30_D19_S1_4bit_exact :
    S1 (0x00080020#32) = 0x80003100#32 := by
  decide

theorem sha256_k31_D19_S1_4bit_exact :
    S1 (0x00100040#32) = 0x00006201#32 := by
  decide

-- ============================================================================
-- THEOREM 2: Magic Law A — Shared-Sign Zero-Cost E[18] Ch Absorption!
-- ============================================================================

theorem sha256_ch_shared_bit_zero_cost_law
    (e18 yL yR zL zR M : W32)
    (hL : (yL &&& M) = (zL &&& M))
    (hR : (yR &&& M) = (zR &&& M)) :
    ((ch32 e18 yR zR ^^^ ch32 e18 yL zL) &&& M) = ((yR ^^^ yL) &&& M) := by
  apply w32_eq_of_getLsbD
  intro i hi
  have hLi := congrArg (fun v => v.getLsbD i) hL
  have hRi := congrArg (fun v => v.getLsbD i) hR
  simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hLi hRi ⊢
  cases hMi : M.getLsbD i
  · simp
  · simp only [hMi, Bool.and_true] at hLi hRi ⊢
    rw [← hLi, ← hRi]
    cases e18.getLsbD i <;> cases yL.getLsbD i <;> cases yR.getLsbD i <;> rfl

theorem sha256_ch_shared_mask_value_independent
    (e18 e18' y z M : W32)
    (h : (y &&& M) = (z &&& M)) :
    (ch32 e18 y z &&& M) = (ch32 e18' y z &&& M) := by
  apply w32_eq_of_getLsbD
  intro i hi
  have hmi := congrArg (fun v => v.getLsbD i) h
  simp only [ch32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hmi ⊢
  cases hMi : M.getLsbD i
  · simp
  · simp only [hMi, Bool.and_true] at hmi ⊢
    rw [← hmi]
    cases e18.getLsbD i <;> cases e18'.getLsbD i <;> cases y.getLsbD i <;> rfl

-- ============================================================================
-- THEOREM 3: Exact Containment of SURG_hw4 (k=30) and K31_807c (k=31) in S1(xZ)
-- ============================================================================

theorem sha256_k30_SURG_hw4_inside_S1xZ :
    let xZ : W32 := 0x03010000#32
    let xE17 : W32 := (0x80044001#32) ^^^ (0x00882400#32)
    (xE17 &&& (~~~(S1 xZ))) = 0#32 := by
  decide

theorem sha256_k31_807c_rol1_inside_S1xZ :
    let xZ : W32 := 0x06020000#32
    let xE17 : W32 := (0x00080000#32) ^^^ (0x0100c803#32)
    (xE17 &&& (~~~(S1 xZ))) = 0#32 := by
  decide

-- ============================================================================
-- THEOREM 4: W[17] Common-Perturbation Modular Invariance Law!
-- ============================================================================

theorem sha256_step17_w17_modular_invariance
    (sL sR : ShaState) (k17 w17L w17R delta : W32) :
    let nL  := shaStep sL k17 w17L
    let nR  := shaStep sR k17 w17R
    let nL' := shaStep sL k17 (w17L + delta)
    let nR' := shaStep sR k17 (w17R + delta)
    (nR'.a - nL'.a = nR.a - nL.a) ∧ (nR'.e - nL'.e = nR.e - nL.e) := by
  dsimp only [shaStep]
  generalize sL.h + S1 sL.e + ch32 sL.e sL.f sL.g + k17 = pL
  generalize sR.h + S1 sR.e + ch32 sR.e sR.f sR.g + k17 = pR
  generalize S0 sL.a + maj32 sL.a sL.b sL.c = t2L
  generalize S0 sR.a + maj32 sR.a sR.b sR.c = t2R
  rw [← w32_add_assoc pR w17R delta, ← w32_add_assoc pL w17L delta]
  constructor
  · rw [w32_add_assoc (pR + w17R) delta t2R, w32_add_comm delta t2R, ← w32_add_assoc (pR + w17R) t2R delta,
        w32_add_assoc (pL + w17L) delta t2L, w32_add_comm delta t2L, ← w32_add_assoc (pL + w17L) t2L delta,
        w32_add_sub_add_right]
  · rw [← w32_add_assoc sR.d (pR + w17R) delta, ← w32_add_assoc sL.d (pL + w17L) delta, w32_add_sub_add_right]

-- ============================================================================
-- THEOREM 5: EXMAN Exact R19 + R20 + R21 Witness Soundness Theorems!
-- ============================================================================

theorem sha256_exman_step19_exact_soundness
    (a18L a18R a17 a16L a16R a15L a15R : W32)
    (e18 e17L e17R e16L e16R e15L e15R : W32)
    (k19 w19 D19 : W32)
    (h_r19_T1 : (e15R + ch32 e18 e17R e16R) - (e15L + ch32 e18 e17L e16L) =
                (S0 a18L + maj32 a18L a17 a16L) - (S0 a18R + maj32 a18R a17 a16R))
    (h_r19_E : (a15R - a15L) + ((e15R + ch32 e18 e17R e16R) - (e15L + ch32 e18 e17L e16L)) = D19) :
    let s18L : ShaState := { a := a18L, b := a17, c := a16L, d := a15L, e := e18, f := e17L, g := e16L, h := e15L }
    let s18R : ShaState := { a := a18R, b := a17, c := a16R, d := a15R, e := e18, f := e17R, g := e16R, h := e15R }
    let s19L := shaStep s18L k19 w19
    let s19R := shaStep s18R k19 w19
    (s19R.a = s19L.a) ∧ (s19R.e - s19L.e = D19) := by
  dsimp only [shaStep]
  have ht1L : e15L + S1 e18 + ch32 e18 e17L e16L + k19 + w19 = (e15L + ch32 e18 e17L e16L) + (S1 e18 + k19 + w19) := by
    rw [w32_add_assoc e15L (S1 e18) (ch32 e18 e17L e16L), w32_add_comm (S1 e18) (ch32 e18 e17L e16L),
        ← w32_add_assoc e15L (ch32 e18 e17L e16L) (S1 e18), w32_add_assoc, w32_add_assoc, ← w32_add_assoc (S1 e18) k19 w19]
  have ht1R : e15R + S1 e18 + ch32 e18 e17R e16R + k19 + w19 = (e15R + ch32 e18 e17R e16R) + (S1 e18 + k19 + w19) := by
    rw [w32_add_assoc e15R (S1 e18) (ch32 e18 e17R e16R), w32_add_comm (S1 e18) (ch32 e18 e17R e16R),
        ← w32_add_assoc e15R (ch32 e18 e17R e16R) (S1 e18), w32_add_assoc, w32_add_assoc, ← w32_add_assoc (S1 e18) k19 w19]
  rw [ht1L, ht1R]
  constructor
  · apply w32_eq_of_sub_eq_zero
    rw [w32_sub_add_sub, w32_add_sub_add_right, h_r19_T1, ← w32_sub_add_sub,
        w32_add_comm (S0 a18L + maj32 a18L a17 a16L) (S0 a18R + maj32 a18R a17 a16R), BitVec.sub_self]
  · rw [w32_sub_add_sub, w32_add_sub_add_right, h_r19_E]

theorem sha256_exman_step20_exact_soundness
    (a19 a18L a18R a17 a16L a16R : W32)
    (e19L e19R e18 e17L e17R e16L e16R : W32)
    (k20 w20 Z : W32)
    (h_dA16 : a16R - a16L = Z)
    (h_r20_T1 : e16R + S1 e19R + ch32 e19R e18 e17R = e16L + S1 e19L + ch32 e19L e18 e17L)
    (h_r20_maj : maj32 a19 a18R a17 = maj32 a19 a18L a17) :
    let s19L : ShaState := { a := a19, b := a18L, c := a17, d := a16L, e := e19L, f := e18, g := e17L, h := e16L }
    let s19R : ShaState := { a := a19, b := a18R, c := a17, d := a16R, e := e19R, f := e18, g := e17R, h := e16R }
    let s20L := shaStep s19L k20 w20
    let s20R := shaStep s19R k20 w20
    (s20R.a = s20L.a) ∧ (s20R.e - s20L.e = Z) := by
  dsimp only [shaStep]
  rw [h_r20_T1, h_r20_maj]
  constructor
  · rfl
  · rw [w32_add_sub_add_right, h_dA16]

theorem sha256_exman_step21_exact_soundness
    (a20 a19 a18L a18R a17 : W32)
    (e20L e20R e19L e19R e18 e17L e17R : W32)
    (k21 w21 : W32)
    (h_r21_T1 : e17R + S1 e20R + ch32 e20R e19R e18 = e17L + S1 e20L + ch32 e20L e19L e18)
    (h_r21_maj : maj32 a20 a19 a18R = maj32 a20 a19 a18L) :
    let s20L : ShaState := { a := a20, b := a19, c := a18L, d := a17, e := e20L, f := e19L, g := e18, h := e17L }
    let s20R : ShaState := { a := a20, b := a19, c := a18R, d := a17, e := e20R, f := e19R, g := e18, h := e17R }
    let s21L := shaStep s20L k21 w21
    let s21R := shaStep s20R k21 w21
    (s21R.a = s21L.a) ∧ (s21R.e = s21L.e) := by
  dsimp only [shaStep]
  rw [h_r21_T1, h_r21_maj]
  exact ⟨rfl, rfl⟩

-- ============================================================================
-- THEOREM 6: Double-Claw a3 Maj-Invariance & S0 Linearity
-- ============================================================================

theorem sha256_double_claw_a3_maj_invariant
    (a5 a4 a3 d : W32)
    (hd : (d &&& (a5 ^^^ a4)) = 0#32) :
    maj32 a5 a4 (a3 ^^^ d) = maj32 a5 a4 a3 := by
  apply w32_eq_of_getLsbD
  intro i hi
  have hdi := congrArg (fun v => v.getLsbD i) hd
  simp only [maj32, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hdi ⊢
  rw [BitVec.getLsbD_eq_getElem hi] at hdi ⊢
  cases h5 : a5[i] <;> cases h4 : a4[i] <;> cases h3 : a3[i] <;> cases hd0 : d[i] <;> simp_all

theorem sha256_S0_xor (x y : W32) : S0 (x ^^^ y) = S0 x ^^^ S0 y := by
  apply w32_eq_of_getLsbD
  intro i hi
  simp only [S0, BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi]
  cases x.getLsbD ((i + 2) % 32) <;> cases y.getLsbD ((i + 2) % 32) <;>
  cases x.getLsbD ((i + 13) % 32) <;> cases y.getLsbD ((i + 13) % 32) <;>
  cases x.getLsbD ((i + 22) % 32) <;> cases y.getLsbD ((i + 22) % 32) <;> rfl

-- Explicit GF(2)[R]/(R^32 - 1) inverses of SHA-256 S0 and S1!
def xorRots (x : W32) : List Nat → W32
  | [] => 0#32
  | r :: rs => ror32 x r ^^^ xorRots x rs

def S0_inv (x : W32) : W32 :=
  xorRots x [0, 1, 2, 5, 7, 8, 9, 10, 12, 16, 17, 19, 22, 23, 25, 29, 30]

def S1_inv (x : W32) : W32 :=
  xorRots x [2, 3, 5, 7, 9, 11, 12, 13, 18, 21, 22, 23, 24, 26, 27, 29, 30]

private theorem xorRots_xor (x y : W32) : ∀ rs, xorRots (x ^^^ y) rs = xorRots x rs ^^^ xorRots y rs
  | [] => by simp [xorRots]
  | r :: rs => by
    have hror : ror32 (x ^^^ y) r = ror32 x r ^^^ ror32 y r := by
      apply w32_eq_of_getLsbD; intro i hi
      simp [BitVec.getLsbD_xor, ror32_getLsbD _ _ i hi]
    simp only [xorRots, hror, xorRots_xor x y rs]
    apply w32_eq_of_getLsbD; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases (ror32 x r).getLsbD i <;> cases (ror32 y r).getLsbD i <;>
    cases (xorRots x rs).getLsbD i <;> cases (xorRots y rs).getLsbD i <;> rfl

private theorem xorRots_zero : ∀ rs, xorRots 0#32 rs = 0#32
  | [] => rfl
  | r :: rs => by
    have h0 : ror32 0#32 r = 0#32 := by
      apply w32_eq_of_getLsbD; intro i hi
      simp [ror32_getLsbD _ _ i hi]
    simp [xorRots, h0, xorRots_zero rs]

private def bitBuild (x : W32) : Nat → W32
  | 0 => 0#32
  | k + 1 => bitBuild x k ^^^ (if x.getLsbD k then (1#32 <<< k) else 0#32)

private theorem lin_id_of_basis (f : W32 → W32)
    (h_zero : f 0#32 = 0#32)
    (h_xor : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (h_basis : ∀ k : Fin 32, f (1#32 <<< k.val) = 1#32 <<< k.val) :
    ∀ x : W32, f x = x := by
  intro x
  have hf : ∀ n, n ≤ 32 → f (bitBuild x n) = bitBuild x n := by
    intro n hn
    induction n with
    | zero => exact h_zero
    | succ k ih =>
      simp only [bitBuild, h_xor]
      rw [ih (by omega)]
      split
      · rw [h_basis ⟨k, by omega⟩]
      · rw [h_zero]
  have hbuild : ∀ n i, n ≤ 32 → i < 32 → (bitBuild x n).getLsbD i = (if i < n then x.getLsbD i else false) := by
    intro n
    induction n with
    | zero => intro i _ hi; simp [bitBuild]
    | succ k ih =>
      intro i hn hi
      simp only [bitBuild, BitVec.getLsbD_xor, ih i (by omega) hi]
      by_cases hik : i = k
      · subst hik
        have hlt : ¬(i < i) := Nat.lt_irrefl i
        have hlt2 : i < i + 1 := Nat.lt_succ_self i
        simp only [hlt, hlt2, ite_false, ite_true, Bool.false_xor]
        cases hx : x.getLsbD i
        · simp
        · simp [hi]
      · have hiff : (i < k + 1) ↔ (i < k) := by omega
        by_cases hxk : x.getLsbD k
        · simp only [hxk, ite_true, hiff]
          have hbit : (1#32 <<< k).getLsbD i = false := by
            simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
            by_cases hge : k ≤ i
            · have hne : i - k ≠ 0 := by omega
              simp [BitVec.getLsbD_one, hne]
            · simp [hge]
          simp [hbit]
        · simp [hxk, hiff]
  have hx_eq : bitBuild x 32 = x := by
    apply w32_eq_of_getLsbD; intro i hi
    rw [hbuild 32 i (Nat.le_refl 32) hi]
    simp [hi]
  rw [← hx_eq]
  exact hf 32 (Nat.le_refl 32)

theorem sha256_S0_left_inv (x : W32) : S0_inv (S0 x) = x := by
  apply lin_id_of_basis (fun z => S0_inv (S0 z))
  · decide
  · intro a b; rw [sha256_S0_xor, S0_inv, xorRots_xor]; rfl
  · decide

theorem sha256_S0_injective {x y : W32} (h : S0 x = S0 y) : x = y := by
  have := congrArg S0_inv h
  rwa [sha256_S0_left_inv, sha256_S0_left_inv] at this

theorem sha256_S1_left_inv (x : W32) : S1_inv (S1 x) = x := by
  apply lin_id_of_basis (fun z => S1_inv (S1 z))
  · decide
  · intro a b; rw [S1_xor, S1_inv, xorRots_xor]; rfl
  · decide

theorem sha256_S1_injective {x y : W32} (h : S1 x = S1 y) : x = y := by
  have := congrArg S1_inv h
  rwa [sha256_S1_left_inv, sha256_S1_left_inv] at this

theorem sha256_double_claw_a3_S0_obstruction (a3 d : W32) :
    S0 (a3 ^^^ d) = S0 a3 ↔ d = 0#32 := by
  constructor
  · intro h
    have h1 : a3 ^^^ d = a3 := sha256_S0_injective h
    have h2 := congrArg (a3 ^^^ ·) h1
    apply w32_eq_of_getLsbD; intro i hi
    have h3 := congrArg (fun v => v.getLsbD i) h2
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h3 ⊢
    rw [BitVec.getLsbD_eq_getElem hi] at h3 ⊢
    cases h_a : a3[i] <;> cases h_d : d[i] <;> simp_all
  · intro hd; subst hd; simp

end Wild9Sub80R39

#print axioms Wild9Sub80R39.sha256_S1_comm_rot_collapse_law
#print axioms Wild9Sub80R39.sha256_S1_comm_rot_collapse_6_11
#print axioms Wild9Sub80R39.sha256_k30_D19_S1_4bit_exact
#print axioms Wild9Sub80R39.sha256_k31_D19_S1_4bit_exact
#print axioms Wild9Sub80R39.sha256_ch_shared_bit_zero_cost_law
#print axioms Wild9Sub80R39.sha256_ch_shared_mask_value_independent
#print axioms Wild9Sub80R39.sha256_k30_SURG_hw4_inside_S1xZ
#print axioms Wild9Sub80R39.sha256_k31_807c_rol1_inside_S1xZ
#print axioms Wild9Sub80R39.sha256_step17_w17_modular_invariance
#print axioms Wild9Sub80R39.sha256_exman_step19_exact_soundness
#print axioms Wild9Sub80R39.sha256_exman_step20_exact_soundness
#print axioms Wild9Sub80R39.sha256_exman_step21_exact_soundness
#print axioms Wild9Sub80R39.sha256_double_claw_a3_maj_invariant
#print axioms Wild9Sub80R39.sha256_S0_xor
#print axioms Wild9Sub80R39.sha256_S0_left_inv
#print axioms Wild9Sub80R39.sha256_S0_injective
#print axioms Wild9Sub80R39.sha256_S1_left_inv
#print axioms Wild9Sub80R39.sha256_S1_injective
#print axioms Wild9Sub80R39.sha256_double_claw_a3_S0_obstruction

-- Complete direct axiom audit for all helper lemmas/theorems:
#print axioms Wild9Sub80R39.S1_xor
