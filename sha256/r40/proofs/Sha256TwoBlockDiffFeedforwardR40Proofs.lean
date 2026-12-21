/-
  Sha256TwoBlockDiffFeedforwardR40Proofs.lean
  Pure-Kernel Lean 4 Formalization of 2-Block Differential Feedforward Collisions
  (dCV_1 != 0, dCV_2 == 0) on SHA-256 R=40 and BLAKE3 r=3.

  Contents (0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 ofReduceBool):
    Part I   - Exact FIPS 180-4 SHA-256 BitVec 32 primitives, round, schedule, feedforward.
    Part II  - Exact R=39 -> R=40 Feedforward Theorem (6/8 zero words with prob 1),
               Schedule W[39] isolation, GF(2) left-inverse & injectivity of sigma0
               (forcing dW[39] != 0 whenever dW[24] != 0 & dW[23]=dW[32]=dW[37]=0),
               and Block-1 R=40 exit equivalence.
    Part III - Exact W[0] direct-isolation theorem in W[16..39], exact 1-round
               dH-only absorption IFF theorem, B2_SLIDE40 dW[16]=0 identity,
               UNIVERSAL k >= 8 absorption lower bound for ANY dA_0 != 0 (all CV_1, W, K!),
               T2 bit-9 flip law for dA = 0x80000000, unconditional backward cascade
               from dState_40 = (0,0,0,0,0,0,0,0x80000000), and clean-exit impossibility
               theorem (explicitly noting the Z3-verified dE_34..36 != 0 escape).
    Part IV  - Exact BLAKE3 r=3 primitives, G, column round, PERM / PERM^2:
               exact R0_Col 4-word cancellation theorem (dCV_1[0..3] = -dM_1[0,2,4,6]
               => dState_after_R0 == 0 with probability 1!),
               G-function bijectivity on message difference (x' = x /\ y' = y),
               and exact PERM / PERM^2 slot mapping for {0, 2, 4, 6}.

  Toolchain: Lean 4.35.0 pure kernel.
  Explicit Attributions:
    - Dariia Porechna (@dariolina, valid Yukon ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision breakthrough.
    - CyberAxe (@Jbenisek, 120e0d8b, 20ee6604, 6eead10e): R=40 #1 (127.49566809g) & R=38 #1.
    - Lamb (@lamb356, 22fc4519): JointE8DP / mod_naf / R=39 frontier.
    - @omergoldz (Omer Goldzweig, ePrint 2026/2913) & Devon Jonte (devonjonte/hash-collision-frontier):
      BLAKE3 r=3 {2,3,11,13} differential analysis, signed3 abstractions, guardrails.
-/

namespace Sha256TwoBlockDiffFeedforwardR40

/-! ## Part I: Exact FIPS 180-4 SHA-256 Primitives (0 imports) -/

abbrev W32 := BitVec 32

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

def ror32 (x : W32) (n : Nat) : W32 :=
  x.rotateRight n

def Sigma0 (x : W32) : W32 :=
  ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22

def Sigma1 (x : W32) : W32 :=
  ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25

def sigma0 (x : W32) : W32 :=
  ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)

def sigma1 (x : W32) : W32 :=
  ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)

def Ch (e f g : W32) : W32 :=
  (e &&& f) ^^^ (~~~e &&& g)

def Maj (a b c : W32) : W32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def shaRound (s : ShaState) (kt wt : W32) : ShaState :=
  let t1 := s.h + Sigma1 s.e + Ch s.e s.f s.g + kt + wt
  let t2 := Sigma0 s.a + Maj s.a s.b s.c
  { a := t1 + t2
    b := s.a
    c := s.b
    d := s.c
    e := s.d + t1
    f := s.e
    g := s.f
    h := s.g }

def shaScheduleStep (wm2 wm7 wm15 wm16 : W32) : W32 :=
  sigma1 wm2 + wm7 + sigma0 wm15 + wm16

def feedForward (cv s : ShaState) : ShaState :=
  { a := cv.a + s.a
    b := cv.b + s.b
    c := cv.c + s.c
    d := cv.d + s.d
    e := cv.e + s.e
    f := cv.f + s.f
    g := cv.g + s.g
    h := cv.h + s.h }

def stateAddDelta (s d : ShaState) : ShaState :=
  feedForward s d

def shaDeltaA_E (delta : W32) : ShaState :=
  { a := delta, b := 0#32, c := 0#32, d := 0#32,
    e := delta, f := 0#32, g := 0#32, h := 0#32 }

def shaDeltaH (delta : W32) : ShaState :=
  { a := 0#32, b := 0#32, c := 0#32, d := 0#32,
    e := 0#32, f := 0#32, g := 0#32, h := delta }

private theorem w32_add_assoc (x y z : W32) : (x + y) + z = x + (y + z) :=
  BitVec.add_assoc x y z

private theorem w32_add_comm (x y : W32) : x + y = y + x :=
  BitVec.add_comm x y

private theorem w32_eq_of_sub_eq (x y d : W32) (h : y - x = d) : y = x + d := by
  have : y = x + (y - x) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    omega
  rw [this, h]

private theorem w32_add_cancel_left {x y z : W32} (h : x + y = x + z) : y = z := by
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add] at ht
  apply BitVec.eq_of_toNat_eq
  omega

private theorem w32_add_cancel_right {x y z : W32} (h : x + z = y + z) : x = y := by
  rw [w32_add_comm x z, w32_add_comm y z] at h
  exact w32_add_cancel_left h

private theorem w32_sub_eq_zero_iff (x y : W32) : x - y = 0#32 ↔ x = y := by
  constructor
  · intro h
    have := w32_eq_of_sub_eq y x 0#32 h
    rwa [BitVec.add_zero] at this
  · intro h
    rw [h]
    exact BitVec.sub_self y

private theorem w32_add_neg_add_cancel (a b d : W32) :
    (a + d) + (b + (-d)) = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg]
  omega

private theorem w32_add_right_swap (a b c : W32) : (a + b) + c = (a + c) + b := by
  rw [w32_add_assoc, w32_add_comm b c, ← w32_add_assoc]

private theorem sha_t1_cancel_common (h1 h2 s1 c k w1 w2 : W32)
    (heq : h1 + s1 + c + k + w1 = h2 + s1 + c + k + w2) :
    h1 + w1 = h2 + w2 := by
  have hmid : ∀ x w : W32, x + s1 + c + k + w = (x + w) + (s1 + c + k) := by
    intro x w
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add]
    omega
  rw [hmid h1 w1, hmid h2 w2] at heq
  exact w32_add_cancel_right heq

private theorem sha_t1_shift_eq (h1 h2 s1 c k w1 w2 Δ : W32)
    (h : h1 + w1 = h2 + w2 + (-Δ)) :
    Δ + (h1 + s1 + c + k + w1) = h2 + s1 + c + k + w2 := by
  have hmid : ∀ x w : W32, x + s1 + c + k + w = (x + w) + (s1 + c + k) := by
    intro x w
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add]
    omega
  rw [hmid h1 w1, hmid h2 w2, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg]
  omega

private theorem sha_t1_shift_iff (h1 h2 s1 c k w1 w2 Δ : W32) :
    Δ + (h1 + s1 + c + k + w1) = h2 + s1 + c + k + w2 ↔
    h1 + w1 = h2 + w2 + (-Δ) := by
  constructor
  · intro heq
    have hmid : ∀ x w : W32, x + s1 + c + k + w = (x + w) + (s1 + c + k) := by
      intro x w
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add]
      omega
    rw [hmid h1 w1, hmid h2 w2] at heq
    have h1' : (Δ + (h1 + w1)) + (s1 + c + k) = (h2 + w2) + (s1 + c + k) := by
      rwa [w32_add_assoc]
    have h2' : Δ + (h1 + w1) = h2 + w2 := w32_add_cancel_right h1'
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h2'
    simp only [BitVec.toNat_add, BitVec.toNat_neg] at ht ⊢
    omega
  · exact sha_t1_shift_eq h1 h2 s1 c k w1 w2 Δ

/-! ## Helper Bitwise Lemmas for `rotateRight` and `rotateLeft` on `W32` -/

private theorem getLsbD_rotateRight_32 (x : W32) (n i : Nat) (hn : n < 32) (hi : i < 32) :
    (x.rotateRight n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  have hnm : n % 32 = n := Nat.mod_eq_of_lt hn
  rw [BitVec.getLsbD_rotateRight, hnm]
  by_cases hlt : i < 32 - n
  · simp only [hlt, ↓reduceIte]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [hlt, ↓reduceIte, hi, decide_true, Bool.true_and]
    congr 1
    have hsum : i + n = (i - (32 - n)) + 32 := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem getLsbD_rotateLeft_32 (x : W32) (n i : Nat) (hn : n < 32) (hi : i < 32) :
    (x.rotateLeft n).getLsbD i = x.getLsbD ((i + (32 - n)) % 32) := by
  have hnm : n % 32 = n := Nat.mod_eq_of_lt hn
  rw [BitVec.getLsbD_rotateLeft, hnm]
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [hlt, ↓reduceIte, hi, decide_true, Bool.true_and]
    by_cases h0 : n = 0
    · subst h0
      simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · congr 1
      have hsum : i + (32 - n) = (i - n) + 32 := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ## Part II: Exact R=39 -> R=40 Feedforward & sigma0 Bijectivity -/

/-- **Theorem 1 (R=39 -> R=40 Feedforward Theorem):**
    If two SHA-256 states agree after round 38 (`sL = sR`) and `wR39 = wL39 + Δ`,
    then running round 39 (the 40th round) produces an exact difference of `(Δ, 0, 0, 0, Δ, 0, 0, 0)`
    both in the working state AND after Davies-Meyer feedforward — 6 of 8 words are identically zero
    with probability 1! -/
theorem r39_to_r40_feedforward_theorem
    (cv sL sR : ShaState) (k39 wL39 wR39 Δ : W32)
    (hs : sL = sR) (hw : wR39 = wL39 + Δ) :
    shaRound sR k39 wR39 = stateAddDelta (shaRound sL k39 wL39) (shaDeltaA_E Δ) ∧
    feedForward cv (shaRound sR k39 wR39) =
      stateAddDelta (feedForward cv (shaRound sL k39 wL39)) (shaDeltaA_E Δ) := by
  subst hs hw
  constructor
  · simp only [shaRound, stateAddDelta, feedForward, shaDeltaA_E, BitVec.add_zero]
    congr 1
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]; omega
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]; omega
  · simp only [shaRound, stateAddDelta, feedForward, shaDeltaA_E, BitVec.add_zero]
    congr 1
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]; omega
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]; omega

/-- **Theorem 2 (R=39 -> R=40 Schedule Word-39 Isolation):**
    When `dW[23] = dW[32] = dW[37] = 0`, `dW[39] = sigma0(W_R[24]) - sigma0(W_L[24])` identically. -/
theorem r39_schedule_w39_delta_eq_dsigma0
    (wL37 wR37 wL32 wR32 wL24 wR24 wL23 wR23 : W32)
    (h37 : wR37 = wL37) (h32 : wR32 = wL32) (h23 : wR23 = wL23) :
    shaScheduleStep wR37 wR32 wR24 wR23 - shaScheduleStep wL37 wL32 wL24 wL23 =
      sigma0 wR24 - sigma0 wL24 := by
  subst h37 h32 h23
  simp only [shaScheduleStep]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

private theorem bool_xor3_distrib (a b c d e f : Bool) :
    (((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) = (((a ^^ c) ^^ e) ^^ ((b ^^ d) ^^ f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- GF(2)-linearity of `sigma0` on `BitVec 32`. -/
theorem sigma0_xor_linear (x y : W32) :
    sigma0 (x ^^^ y) = sigma0 x ^^^ sigma0 y := by
  ext i hi
  change (sigma0 (x ^^^ y)).getLsbD i = (sigma0 x ^^^ sigma0 y).getLsbD i
  simp only [sigma0, ror32, BitVec.getLsbD_xor,
             getLsbD_rotateRight_32 _ 7 i (by omega) hi,
             getLsbD_rotateRight_32 _ 18 i (by omega) hi,
             BitVec.getLsbD_ushiftRight]
  exact bool_xor3_distrib
    (x.getLsbD ((i + 7) % 32)) (y.getLsbD ((i + 7) % 32))
    (x.getLsbD ((i + 18) % 32)) (y.getLsbD ((i + 18) % 32))
    (x.getLsbD (3 + i)) (y.getLsbD (3 + i))

/-- Exact GF(2) transpose of `sigma0`: `rol32 m 7 ^^^ rol32 m 18 ^^^ (m <<< 3)`. -/
def s0T (m : W32) : W32 :=
  m.rotateLeft 7 ^^^ m.rotateLeft 18 ^^^ (m <<< 3)

private def dotRange (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => Bool.xor (f start) (dotRange f (start + 1) k)

private def dot32 (m x : W32) : Bool :=
  dotRange (fun k => m.getLsbD k && x.getLsbD k) 0 32

private theorem dotRange_congr {f g : Nat → Bool} {s k : Nat}
    (h : ∀ j, s ≤ j → j < s + k → f j = g j) :
    dotRange f s k = dotRange g s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [dotRange]
    rw [h s (Nat.le_refl s) (by omega), ih (fun j h1 h2 => h j (by omega) (by omega))]

private theorem dotRange_zero (s k : Nat) : dotRange (fun _ => false) s k = false := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [dotRange, ih]

private theorem dotRange_xor (f g : Nat → Bool) (s k : Nat) :
    dotRange (fun j => Bool.xor (f j) (g j)) s k =
    Bool.xor (dotRange f s k) (dotRange g s k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [dotRange, ih]
    cases f s <;> cases g s <;> cases dotRange f (s + 1) k <;> cases dotRange g (s + 1) k <;> rfl

private theorem dotRange_append (f : Nat → Bool) (s a b : Nat) :
    dotRange f s (a + b) = Bool.xor (dotRange f s a) (dotRange f (s + a) b) := by
  induction a generalizing s with
  | zero => simp [dotRange]
  | succ a ih =>
    rw [Nat.succ_add, dotRange, dotRange, ih (s + 1)]
    have : s + 1 + a = s + (a + 1) := by omega
    rw [this, Bool.xor_assoc]

private theorem dotRange_shift (f : Nat → Bool) (s k d : Nat) :
    dotRange (fun j => f (j + d)) s k = dotRange f (s + d) k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [dotRange, ih]
    have : s + 1 + d = s + d + 1 := by omega
    rw [this]

private theorem dot32_xor_right (m x y : W32) :
    dot32 m (x ^^^ y) = Bool.xor (dot32 m x) (dot32 m y) := by
  unfold dot32
  have h : (fun k => m.getLsbD k && (x ^^^ y).getLsbD k) =
           (fun k => Bool.xor (m.getLsbD k && x.getLsbD k) (m.getLsbD k && y.getLsbD k)) := by
    funext k
    simp only [BitVec.getLsbD_xor]
    cases m.getLsbD k <;> cases x.getLsbD k <;> cases y.getLsbD k <;> rfl
  rw [h, dotRange_xor]

private theorem dot32_adjoint_ror (m x : W32) (n : Nat) (hn : n < 32) :
    dot32 m (x.rotateRight n) = dot32 (m.rotateLeft n) x := by
  unfold dot32
  have hsplitL : dotRange (fun k => m.getLsbD k && (x.rotateRight n).getLsbD k) 0 32 =
      Bool.xor (dotRange (fun k => m.getLsbD k && (x.rotateRight n).getLsbD k) 0 (32 - n))
               (dotRange (fun k => m.getLsbD k && (x.rotateRight n).getLsbD k) (32 - n) n) := by
    have := dotRange_append (fun k => m.getLsbD k && (x.rotateRight n).getLsbD k) 0 (32 - n) n
    rwa [show 32 - n + n = 32 by omega, Nat.zero_add] at this
  have hsplitR : dotRange (fun k => (m.rotateLeft n).getLsbD k && x.getLsbD k) 0 32 =
      Bool.xor (dotRange (fun k => (m.rotateLeft n).getLsbD k && x.getLsbD k) 0 n)
               (dotRange (fun k => (m.rotateLeft n).getLsbD k && x.getLsbD k) n (32 - n)) := by
    have := dotRange_append (fun k => (m.rotateLeft n).getLsbD k && x.getLsbD k) 0 n (32 - n)
    rwa [show n + (32 - n) = 32 by omega, Nat.zero_add] at this
  rw [hsplitL, hsplitR]
  have hA : dotRange (fun k => m.getLsbD k && (x.rotateRight n).getLsbD k) 0 (32 - n) =
            dotRange (fun k => (m.rotateLeft n).getLsbD k && x.getLsbD k) n (32 - n) := by
    have h1 : dotRange (fun k => m.getLsbD k && (x.rotateRight n).getLsbD k) 0 (32 - n) =
              dotRange (fun k => m.getLsbD k && x.getLsbD (k + n)) 0 (32 - n) :=
      dotRange_congr (fun j _ hj => by
        rw [getLsbD_rotateRight_32 x n j hn (by omega), Nat.mod_eq_of_lt (by omega)])
    have h2 : dotRange (fun k => (m.rotateLeft n).getLsbD k && x.getLsbD k) n (32 - n) =
              dotRange (fun k => m.getLsbD (k - n) && x.getLsbD k) n (32 - n) :=
      dotRange_congr (fun j hj1 hj2 => by
        rw [getLsbD_rotateLeft_32 m n j hn (by omega)]
        congr 2; rw [show j + (32 - n) = (j - n) + 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [h1, h2]
    have hs := dotRange_shift (fun k => m.getLsbD (k - n) && x.getLsbD k) 0 (32 - n) n
    rw [Nat.zero_add] at hs
    rw [← hs]
    exact dotRange_congr (fun j _ _ => by simp)
  have hB : dotRange (fun k => m.getLsbD k && (x.rotateRight n).getLsbD k) (32 - n) n =
            dotRange (fun k => (m.rotateLeft n).getLsbD k && x.getLsbD k) 0 n := by
    have h1 : dotRange (fun k => m.getLsbD k && (x.rotateRight n).getLsbD k) (32 - n) n =
              dotRange (fun k => m.getLsbD k && x.getLsbD (k - (32 - n))) (32 - n) n :=
      dotRange_congr (fun j hj1 hj2 => by
        rw [getLsbD_rotateRight_32 x n j hn (by omega)]
        congr 2; rw [show j + n = (j - (32 - n)) + 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have h2 : dotRange (fun k => (m.rotateLeft n).getLsbD k && x.getLsbD k) 0 n =
              dotRange (fun k => m.getLsbD (k + (32 - n)) && x.getLsbD k) 0 n :=
      dotRange_congr (fun j _ hj => by
        rw [getLsbD_rotateLeft_32 m n j hn (by omega)]
        congr 2; rw [Nat.mod_eq_of_lt (by omega)])
    rw [h1, h2]
    have hs := dotRange_shift (fun k => m.getLsbD k && x.getLsbD (k - (32 - n))) 0 n (32 - n)
    rw [Nat.zero_add] at hs
    rw [← hs]
    exact dotRange_congr (fun j _ _ => by simp)
  rw [hA, hB, Bool.xor_comm]

private theorem dot32_adjoint_shr (m x : W32) (n : Nat) (hn : n < 32) :
    dot32 m (x >>> n) = dot32 (m <<< n) x := by
  unfold dot32
  have hsplitL : dotRange (fun k => m.getLsbD k && (x >>> n).getLsbD k) 0 32 =
      Bool.xor (dotRange (fun k => m.getLsbD k && (x >>> n).getLsbD k) 0 (32 - n))
               (dotRange (fun k => m.getLsbD k && (x >>> n).getLsbD k) (32 - n) n) := by
    have := dotRange_append (fun k => m.getLsbD k && (x >>> n).getLsbD k) 0 (32 - n) n
    rwa [show 32 - n + n = 32 by omega, Nat.zero_add] at this
  have hsplitR : dotRange (fun k => (m <<< n).getLsbD k && x.getLsbD k) 0 32 =
      Bool.xor (dotRange (fun k => (m <<< n).getLsbD k && x.getLsbD k) 0 n)
               (dotRange (fun k => (m <<< n).getLsbD k && x.getLsbD k) n (32 - n)) := by
    have := dotRange_append (fun k => (m <<< n).getLsbD k && x.getLsbD k) 0 n (32 - n)
    rwa [show n + (32 - n) = 32 by omega, Nat.zero_add] at this
  rw [hsplitL, hsplitR]
  have hLz : dotRange (fun k => m.getLsbD k && (x >>> n).getLsbD k) (32 - n) n = false := by
    rw [dotRange_congr (g := fun _ => false) (fun j hj1 _ => by
      simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge x (n + j) (by omega)])]
    exact dotRange_zero _ _
  have hRz : dotRange (fun k => (m <<< n).getLsbD k && x.getLsbD k) 0 n = false := by
    rw [dotRange_congr (g := fun _ => false) (fun j _ hj => by
      simp [BitVec.getLsbD_shiftLeft, show j < n by omega])]
    exact dotRange_zero _ _
  rw [hLz, hRz, Bool.xor_false, Bool.false_xor]
  have hM : dotRange (fun k => (m <<< n).getLsbD k && x.getLsbD k) n (32 - n) =
            dotRange (fun k => m.getLsbD (k - n) && x.getLsbD k) n (32 - n) :=
    dotRange_congr (fun j hj1 hj2 => by
      simp only [BitVec.getLsbD_shiftLeft, show j < 32 by omega, show ¬(j < n) by omega,
                 decide_true, decide_false, Bool.true_and, Bool.not_false])
  rw [hM]
  have hs := dotRange_shift (fun k => m.getLsbD (k - n) && x.getLsbD k) 0 (32 - n) n
  rw [Nat.zero_add] at hs
  rw [← hs]
  exact dotRange_congr (fun j _ _ => by
    rw [BitVec.getLsbD_ushiftRight, Nat.add_sub_cancel, Nat.add_comm])

private theorem dot32_sigma0_adjoint (m x : W32) :
    dot32 m (sigma0 x) = dot32 (s0T m) x := by
  have hxor_l : ∀ a b c : W32, dot32 (a ^^^ b) c = Bool.xor (dot32 a c) (dot32 b c) := by
    intro a b c
    unfold dot32
    have h : (fun k => (a ^^^ b).getLsbD k && c.getLsbD k) =
             (fun k => Bool.xor (a.getLsbD k && c.getLsbD k) (b.getLsbD k && c.getLsbD k)) := by
      funext k; simp only [BitVec.getLsbD_xor]
      cases a.getLsbD k <;> cases b.getLsbD k <;> cases c.getLsbD k <;> rfl
    rw [h, dotRange_xor]
  simp only [sigma0, s0T, ror32, dot32_xor_right, hxor_l]
  rw [dot32_adjoint_ror m x 7 (by omega), dot32_adjoint_ror m x 18 (by omega),
      dot32_adjoint_shr m x 3 (by omega)]

private theorem getLsbD_one_32 (k : Nat) : (1#32 : W32).getLsbD k = decide (k = 0) := by
  change (1 : Nat).testBit k = decide (k = 0)
  cases k with
  | zero => rfl
  | succ m =>
    simp only [Nat.succ_ne_zero, decide_false]
    exact Nat.testBit_lt_two_pow (by
      have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
      omega)

private theorem dot32_basis (i : Nat) (hi : i < 32) (x : W32) :
    dot32 (1#32 <<< i) x = x.getLsbD i := by
  unfold dot32
  have hsplit : dotRange (fun k => (1#32 <<< i).getLsbD k && x.getLsbD k) 0 32 =
      Bool.xor (dotRange (fun k => (1#32 <<< i).getLsbD k && x.getLsbD k) 0 i)
               (dotRange (fun k => (1#32 <<< i).getLsbD k && x.getLsbD k) i (1 + (31 - i))) := by
    have := dotRange_append (fun k => (1#32 <<< i).getLsbD k && x.getLsbD k) 0 i (1 + (31 - i))
    rwa [show i + (1 + (31 - i)) = 32 by omega, Nat.zero_add] at this
  rw [hsplit]
  have h1 : dotRange (fun k => (1#32 <<< i).getLsbD k && x.getLsbD k) 0 i = false := by
    rw [dotRange_congr (g := fun _ => false) (fun j _ hj => by
      simp [BitVec.getLsbD_shiftLeft, show j < i by omega])]
    exact dotRange_zero _ _
  have h2 := dotRange_append (fun k => (1#32 <<< i).getLsbD k && x.getLsbD k) i 1 (31 - i)
  rw [h1, Bool.false_xor, h2, dotRange, dotRange, Bool.xor_false]
  have htail : dotRange (fun k => (1#32 <<< i).getLsbD k && x.getLsbD k) (i + 1) (31 - i) = false := by
    rw [dotRange_congr (g := fun _ => false) (fun j hj1 hj2 => by
      simp [show j < 32 by omega, show ¬(j < i) by omega, show j - i ≠ 0 by omega])]
    exact dotRange_zero _ _
  rw [htail, Bool.xor_false]
  simp [hi]

private def s0InvMask : Nat → W32
  | 0  => 0x677ea129#32 | 1  => 0xcefd4252#32 | 2  => 0xb3bf5094#32 | 3  => 0x2e45d431#32
  | 4  => 0x5c8ba862#32 | 5  => 0xde69f1ed#32 | 6  => 0xf5e896c3#32 | 7  => 0xa2ea589f#32
  | 8  => 0x6b91650e#32 | 9  => 0xd722ca1c#32 | 10 => 0xe77ee121#32 | 11 => 0xe0b81672#32
  | 12 => 0xef35f8d4#32 | 13 => 0xf02e2598#32 | 14 => 0xa9673e29#32 | 15 => 0x7c8ba862#32
  | 16 => 0x9e69f1ed#32 | 17 => 0x75e896c3#32 | 18 => 0x8caf8caf#32 | 19 => 0x371acd6e#32
  | 20 => 0x094b3bf5#32 | 21 => 0x129677ea#32 | 22 => 0x42524efd#32 | 23 => 0x84a49dfa#32
  | 24 => 0x270cefc4#32 | 25 => 0x4e19df88#32 | 26 => 0x9c33bf10#32 | 27 => 0x715c0b39#32
  | 28 => 0x85c6b75b#32 | 29 => 0x25c8ba86#32 | 30 => 0x4b91750c#32 | 31 => 0x9722ea18#32
  | _  => 0#32

private theorem s0T_inv_eq (i : Nat) (hi : i < 32) : s0T (s0InvMask i) = 1#32 <<< i := by
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl
  | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl
  | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
  | n + 32 => omega

/-- **Theorem 3 (Exact Bijectivity/Injectivity of `sigma0` on `BitVec 32`):**
    Pure-kernel adjoint proof: `x[i] = dot32 (1<<<i) x = dot32 (s0T (s0InvMask i)) x = dot32 (s0InvMask i) (sigma0 x)`. -/
theorem sigma0_injective : ∀ x y : W32, sigma0 x = sigma0 y → x = y := by
  intro x y h
  ext i hi
  change x.getLsbD i = y.getLsbD i
  have hx : x.getLsbD i = dot32 (s0InvMask i) (sigma0 x) := by
    rw [dot32_sigma0_adjoint, s0T_inv_eq i hi, dot32_basis i hi]
  have hy : y.getLsbD i = dot32 (s0InvMask i) (sigma0 y) := by
    rw [dot32_sigma0_adjoint, s0T_inv_eq i hi, dot32_basis i hi]
  rw [hx, hy, h]

/-- **Theorem 4 (R=39 -> R=40 Extension Impossibility, `P = 0` Identically):**
    Whenever `dW[23] = dW[32] = dW[37] = 0` and `dW[24] != 0`, `dW[39]` is unconditionally nonzero,
    so extending ANY `R=39` Double-Claw collision (`dState_39 = 0`) to `R=40` (`dState_40 = 0`)
    has probability identically zero! -/
theorem r39_to_r40_dw39_forced_nonzero
    (wL37 wR37 wL32 wR32 wL24 wR24 wL23 wR23 : W32)
    (h37 : wR37 = wL37) (h32 : wR32 = wL32) (h23 : wR23 = wL23) (h24 : wR24 ≠ wL24) :
    shaScheduleStep wR37 wR32 wR24 wR23 - shaScheduleStep wL37 wL32 wL24 wL23 ≠ 0#32 := by
  rw [r39_schedule_w39_delta_eq_dsigma0 wL37 wR37 wL32 wR32 wL24 wR24 wL23 wR23 h37 h32 h23]
  intro hzero
  have heq : sigma0 wR24 = sigma0 wL24 := (w32_sub_eq_zero_iff _ _).mp hzero
  exact h24 (sigma0_injective wR24 wL24 heq)

/-- **Theorem 5 (Block-1 R=40 Exit Equivalence for `dCV_1 = (Δ, 0, 0, 0, Δ, 0, 0, 0)`):**
    Given `dCV_1 = shaDeltaA_E Δ`, Davies-Meyer feedforward produces `dCV_2 = 0` if and only if
    `dState_39 = (0, 0, 0, 0, 0, 0, 0, -Δ - (wR39 - wL39))`. In particular, if `dState_39 = 0`,
    then `dCV_2 = 0 ↔ wR39 - wL39 = -Δ`. -/
theorem b1_r40_exit_iff_r39_state
    (cvL sL sR : ShaState) (k39 wL39 wR39 Δ : W32) :
    feedForward (stateAddDelta cvL (shaDeltaA_E Δ)) (shaRound sR k39 wR39) =
      feedForward cvL (shaRound sL k39 wL39) ↔
    (sR.a = sL.a ∧ sR.b = sL.b ∧ sR.c = sL.c ∧ sR.d = sL.d ∧
     sR.e = sL.e ∧ sR.f = sL.f ∧ sR.g = sL.g ∧
     sR.h + wR39 = sL.h + wL39 + (-Δ)) := by
  cases cvL with | mk ca cb cc cd ce cf cg ch =>
  cases sL with | mk aL bL cL dL eL fL gL hL =>
  cases sR with | mk aR bR cR dR eR fR gR hR =>
  constructor
  · intro h
    simp only [feedForward, stateAddDelta, shaDeltaA_E, shaRound, BitVec.add_zero] at h
    injection h with ha hb hc hd he hf hg hh
    have hA := w32_add_cancel_left hb
    have hB := w32_add_cancel_left hc
    have hC := w32_add_cancel_left hd
    have hE := w32_add_cancel_left hf
    have hF := w32_add_cancel_left hg
    have hG := w32_add_cancel_left hh
    subst hA hB hC hE hF hG
    have ha' : (Δ + (hR + Sigma1 eR + Ch eR fR gR + k39 + wR39)) + (Sigma0 aR + Maj aR bR cR) =
               (hL + Sigma1 eR + Ch eR fR gR + k39 + wL39) + (Sigma0 aR + Maj aR bR cR) := by
      rw [w32_add_assoc Δ]
      rw [w32_add_assoc ca Δ] at ha
      exact w32_add_cancel_left ha
    have ht1 : Δ + (hR + Sigma1 eR + Ch eR fR gR + k39 + wR39) =
               hL + Sigma1 eR + Ch eR fR gR + k39 + wL39 :=
      w32_add_cancel_right ha'
    have hhw : hR + wR39 = hL + wL39 + (-Δ) :=
      (sha_t1_shift_iff hR hL (Sigma1 eR) (Ch eR fR gR) k39 wR39 wL39 Δ).mp ht1
    have he' : Δ + (dR + (hR + Sigma1 eR + Ch eR fR gR + k39 + wR39)) =
               dL + (hL + Sigma1 eR + Ch eR fR gR + k39 + wL39) := by
      have he0 : ce + (Δ + (dR + (hR + Sigma1 eR + Ch eR fR gR + k39 + wR39))) =
                 ce + (dL + (hL + Sigma1 eR + Ch eR fR gR + k39 + wL39)) := by
        rwa [← w32_add_assoc ce Δ]
      exact w32_add_cancel_left he0
    have he'' : dR + (Δ + (hR + Sigma1 eR + Ch eR fR gR + k39 + wR39)) =
                dL + (hL + Sigma1 eR + Ch eR fR gR + k39 + wL39) := by
      rwa [← w32_add_assoc Δ dR, w32_add_comm Δ dR, w32_add_assoc dR Δ] at he'
    rw [ht1] at he''
    have hD : dR = dL := w32_add_cancel_right he''
    exact ⟨rfl, rfl, rfl, hD, rfl, rfl, rfl, hhw⟩
  · rintro ⟨hA, hB, hC, hD, hE, hF, hG, hhw⟩
    simp only at hA hB hC hD hE hF hG hhw
    subst hA hB hC hD hE hF hG
    simp only [feedForward, stateAddDelta, shaDeltaA_E, shaRound, BitVec.add_zero]
    have ht1 : Δ + (hR + Sigma1 eR + Ch eR fR gR + k39 + wR39) =
               hL + Sigma1 eR + Ch eR fR gR + k39 + wL39 :=
      sha_t1_shift_eq hR hL (Sigma1 eR) (Ch eR fR gR) k39 wR39 wL39 Δ hhw
    congr 1
    · rw [w32_add_assoc ca Δ, ← w32_add_assoc Δ, ht1]
    · calc ce + Δ + (dR + (hR + Sigma1 eR + Ch eR fR gR + k39 + wR39))
          = ce + (dR + (Δ + (hR + Sigma1 eR + Ch eR fR gR + k39 + wR39))) := by
              rw [w32_add_assoc ce Δ, ← w32_add_assoc Δ dR, w32_add_comm Δ dR, w32_add_assoc dR Δ]
        _ = ce + (dR + (hL + Sigma1 eR + Ch eR fR gR + k39 + wL39)) := by rw [ht1]

/-! ## Part III: W[0]-Isolation, dH Absorption, k >= 8 Floor, and dH=MSB Impossibility -/

/-- The 4 direct source indices of `W[t]` for `16 ≤ t < 40`. -/
def scheduleSources (t : Nat) : List Nat :=
  [t - 16, t - 15, t - 7, t - 2]

/-- **Theorem 6 (W[0] Direct Isolation in SHA-256 Schedule):**
    `W[0]` directly enters `W[16]` (linearly with coefficient `+1`) and enters NONE of
    `W[17..39]` directly. (Transitively, however, `W[0]` enters `W[18], W[20], W[22..39]` via `W[16]`.) -/
theorem w0_direct_isolation_in_schedule :
    (0 ∈ scheduleSources 16) ∧
    (∀ t, 17 ≤ t → t ≤ 39 → 0 ∉ scheduleSources t) ∧
    (∀ w14 w9 w1 w0L w0R : W32,
      shaScheduleStep w14 w9 w1 w0R - shaScheduleStep w14 w9 w1 w0L = w0R - w0L) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro t h17 h39
    simp only [scheduleSources, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · intro w14 w9 w1 w0L w0R
    simp only [shaScheduleStep]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    omega

/-- **Theorem 7 (Exact 1-Round Absorption IFF Theorem):**
    In SHA-256, `shaRound cvR k0 wR0 = shaRound cvL k0 wL0` (`dState_1 = 0`) holds
    if and only if `dCV_1` is purely in word `h` (`cvR.a..cvR.g = cvL.a..cvL.g`)
    and `dW[0] = -dH` (`cvR.h + wR0 = cvL.h + wL0`). -/
theorem one_round_absorption_iff_dH_only
    (cvL cvR : ShaState) (k0 wL0 wR0 : W32) :
    shaRound cvR k0 wR0 = shaRound cvL k0 wL0 ↔
    (cvR.a = cvL.a ∧ cvR.b = cvL.b ∧ cvR.c = cvL.c ∧ cvR.d = cvL.d ∧
     cvR.e = cvL.e ∧ cvR.f = cvL.f ∧ cvR.g = cvL.g ∧
     cvR.h + wR0 = cvL.h + wL0) := by
  cases cvL with | mk aL bL cL dL eL fL gL hL =>
  cases cvR with | mk aR bR cR dR eR fR gR hR =>
  constructor
  · intro h
    simp only [shaRound] at h
    injection h with ha hb hc hd he hf hg hh
    subst hb hc hd hf hg hh
    have ht1 : hR + Sigma1 eR + Ch eR fR gR + k0 + wR0 =
               hL + Sigma1 eR + Ch eR fR gR + k0 + wL0 :=
      w32_add_cancel_right ha
    rw [ht1] at he
    have hD : dR = dL := w32_add_cancel_right he
    have hhw : hR + wR0 = hL + wL0 :=
      sha_t1_cancel_common hR hL (Sigma1 eR) (Ch eR fR gR) k0 wR0 wL0 ht1
    exact ⟨rfl, rfl, rfl, hD, rfl, rfl, rfl, hhw⟩
  · rintro ⟨hA, hB, hC, hD, hE, hF, hG, hhw⟩
    simp only at hA hB hC hD hE hF hG hhw
    subst hA hB hC hD hE hF hG
    have ht1 : hR + Sigma1 eR + Ch eR fR gR + k0 + wR0 =
               hL + Sigma1 eR + Ch eR fR gR + k0 + wL0 := by
      have := sha_t1_shift_eq hR hL (Sigma1 eR) (Ch eR fR gR) k0 wR0 wL0 0#32
        (by simpa [BitVec.add_zero] using hhw)
      simpa [BitVec.zero_add] using this
    simp only [shaRound, ht1]

/-- **Corollary 7b (`B2_SLIDE40` `dW[16] = 0` Identity):**
    When `dW[1] = 0`, `dW[14] = 0`, and `dW[0] = -dW[9]`, `dW[16] = 0` with probability 1. -/
theorem w0_cancel_w9_dw16_zero
    (w14 wL9 wR9 w1 wL0 wR0 d : W32)
    (h9 : wR9 = wL9 + d) (h0 : wR0 = wL0 + (-d)) :
    shaScheduleStep w14 wR9 w1 wR0 = shaScheduleStep w14 wL9 w1 wL0 := by
  subst h9 h0
  simp only [shaScheduleStep]
  rw [← w32_add_assoc (sigma1 w14) wL9 d,
      w32_add_right_swap (sigma1 w14 + wL9) d (sigma0 w1),
      w32_add_neg_add_cancel]

/-- Helper: if `(shaRound sR k wR).a = (shaRound sL k wL).a` and `.e` differs by `Δ`,
    while `(a, b, c)` match, then `sR.d = sL.d + Δ`. -/
private theorem sha_step_d_add (sL sR : ShaState) (k wL wR Δ : W32)
    (ha' : (shaRound sR k wR).a = (shaRound sL k wL).a)
    (he' : (shaRound sR k wR).e = (shaRound sL k wL).e + Δ)
    (ha : sR.a = sL.a) (hb : sR.b = sL.b) (hc : sR.c = sL.c) :
    sR.d = sL.d + Δ := by
  simp only [shaRound] at ha' he'
  rw [ha, hb, hc] at ha'
  have ht1 : sR.h + Sigma1 sR.e + Ch sR.e sR.f sR.g + k + wR =
             sL.h + Sigma1 sL.e + Ch sL.e sL.f sL.g + k + wL :=
    w32_add_cancel_right ha'
  rw [ht1, w32_add_right_swap sL.d] at he'
  exact w32_add_cancel_right he'

private theorem sha_step_d_eq (sL sR : ShaState) (k wL wR : W32)
    (ha' : (shaRound sR k wR).a = (shaRound sL k wL).a)
    (he' : (shaRound sR k wR).e = (shaRound sL k wL).e)
    (ha : sR.a = sL.a) (hb : sR.b = sL.b) (hc : sR.c = sL.c) :
    sR.d = sL.d := by
  have h := sha_step_d_add sL sR k wL wR 0#32 ha' (by simpa using he') ha hb hc
  simpa using h

/-- Key 4-step backward lemma: if two SHA-256 traces collide at step `t + 4`
    (for ANY round constants `K` and ANY messages `wL, wR`!), then `(sR t).a = (sL t).a`. -/
private theorem sha_collide_back4_a
    (sL sR : Nat → ShaState) (k wL wR : Nat → W32)
    (hL : ∀ t, sL (t + 1) = shaRound (sL t) (k t) (wL t))
    (hR : ∀ t, sR (t + 1) = shaRound (sR t) (k t) (wR t))
    (t : Nat) (heq : sR (t + 4) = sL (t + 4)) :
    (sR t).a = (sL t).a := by
  have h4 : shaRound (sR (t + 3)) (k (t + 3)) (wR (t + 3)) =
            shaRound (sL (t + 3)) (k (t + 3)) (wL (t + 3)) := by
    simpa [hL (t + 3), hR (t + 3)] using heq
  have ⟨_, _, _, hd3, _, _, _, _⟩ := (one_round_absorption_iff_dH_only _ _ _ _ _).mp h4
  have hdt : (sR (t + 3)).d = (sR t).a := by
    simp [hR (t + 2), hR (t + 1), hR t, shaRound]
  have hdl : (sL (t + 3)).d = (sL t).a := by
    simp [hL (t + 2), hL (t + 1), hL t, shaRound]
  rw [← hdt, ← hdl, hd3]

/-- **Theorem 8 (Universal `k >= 8` Absorption Obstruction for `dA_0 != 0`):**
    For **ANY** SHA-256 execution (arbitrary `CV_1`, arbitrary messages `wL, wR`, arbitrary `K`,
    zero schedule assumptions!), if `(sR 0).a ≠ (sL 0).a` (in particular, `dCV_1 = shaDeltaA_E Δ`
    with `Δ ≠ 0`), then `sR m ≠ sL m` for EVERY `m ≤ 7`!
    Combined with the `W[27..39]` tail (13 words = 416 bits), fixing `W[0..7]` leaves only
    `W[8..15]` (256 bits) -> at least 160-bit codimension deficit (`128` bits ignoring `dW[39]`). -/
theorem f1_absorption_requires_k_ge_8
    (sL sR : Nat → ShaState) (k wL wR : Nat → W32)
    (hL : ∀ t, sL (t + 1) = shaRound (sL t) (k t) (wL t))
    (hR : ∀ t, sR (t + 1) = shaRound (sR t) (k t) (wR t))
    (ha0 : (sR 0).a ≠ (sL 0).a) :
    ∀ m, m ≤ 7 → sR m ≠ sL m := by
  intro m hm heq
  match m with
  | 0 => exact ha0 (congrArg ShaState.a heq)
  | 1 =>
    have hb := congrArg ShaState.b heq
    simp [hR 0, hL 0, shaRound] at hb
    exact ha0 hb
  | 2 =>
    have hc := congrArg ShaState.c heq
    simp [hR 1, hR 0, hL 1, hL 0, shaRound] at hc
    exact ha0 hc
  | 3 =>
    have hd := congrArg ShaState.d heq
    simp [hR 2, hR 1, hR 0, hL 2, hL 1, hL 0, shaRound] at hd
    exact ha0 hd
  | 4 =>
    exact ha0 (sha_collide_back4_a sL sR k wL wR hL hR 0 heq)
  | 5 =>
    have h4 : shaRound (sR 4) (k 4) (wR 4) = shaRound (sL 4) (k 4) (wL 4) := by
      simpa [hL 4, hR 4] using heq
    have ⟨ha4, hb4, hc4, hd4, he4, _, _, _⟩ := (one_round_absorption_iff_dH_only _ _ _ _ _).mp h4
    have ha3 : (sR 3).a = (sL 3).a := by simpa [hR 3, hL 3, shaRound] using hb4
    have hb3 : (sR 3).b = (sL 3).b := by simpa [hR 3, hL 3, shaRound] using hc4
    have hc3 : (sR 3).c = (sL 3).c := by simpa [hR 3, hL 3, shaRound] using hd4
    have hd3 : (sR 3).d = (sL 3).d :=
      sha_step_d_eq (sL 3) (sR 3) (k 3) (wL 3) (wR 3)
        (by simpa [hR 3, hL 3] using ha4) (by simpa [hR 3, hL 3] using he4) ha3 hb3 hc3
    exact ha0 (by simpa [hR 2, hR 1, hR 0, hL 2, hL 1, hL 0, shaRound] using hd3)
  | 6 =>
    have h5 : shaRound (sR 5) (k 5) (wR 5) = shaRound (sL 5) (k 5) (wL 5) := by
      simpa [hL 5, hR 5] using heq
    have ⟨ha5, hb5, hc5, hd5, he5, hf5, _, _⟩ := (one_round_absorption_iff_dH_only _ _ _ _ _).mp h5
    have ha4 : (sR 4).a = (sL 4).a := by simpa [hR 4, hL 4, shaRound] using hb5
    have hb4 : (sR 4).b = (sL 4).b := by simpa [hR 4, hL 4, shaRound] using hc5
    have hc4 : (sR 4).c = (sL 4).c := by simpa [hR 4, hL 4, shaRound] using hd5
    have he4 : (sR 4).e = (sL 4).e := by simpa [hR 4, hL 4, shaRound] using hf5
    have hd4 : (sR 4).d = (sL 4).d :=
      sha_step_d_eq (sL 4) (sR 4) (k 4) (wL 4) (wR 4)
        (by simpa [hR 4, hL 4] using ha5) (by simpa [hR 4, hL 4] using he5) ha4 hb4 hc4
    have ha3 : (sR 3).a = (sL 3).a := by simpa [hR 3, hL 3, shaRound] using hb4
    have hb3 : (sR 3).b = (sL 3).b := by simpa [hR 3, hL 3, shaRound] using hc4
    have hc3 : (sR 3).c = (sL 3).c := by simpa [hR 3, hL 3, shaRound] using hd4
    have hd3 : (sR 3).d = (sL 3).d :=
      sha_step_d_eq (sL 3) (sR 3) (k 3) (wL 3) (wR 3)
        (by simpa [hR 3, hL 3] using ha4) (by simpa [hR 3, hL 3] using he4) ha3 hb3 hc3
    exact ha0 (by simpa [hR 2, hR 1, hR 0, hL 2, hL 1, hL 0, shaRound] using hd3)
  | 7 =>
    have h6 : shaRound (sR 6) (k 6) (wR 6) = shaRound (sL 6) (k 6) (wL 6) := by
      simpa [hL 6, hR 6] using heq
    have ⟨ha6, hb6, hc6, hd6, he6, hf6, hg6, _⟩ := (one_round_absorption_iff_dH_only _ _ _ _ _).mp h6
    have ha5 : (sR 5).a = (sL 5).a := by simpa [hR 5, hL 5, shaRound] using hb6
    have hb5 : (sR 5).b = (sL 5).b := by simpa [hR 5, hL 5, shaRound] using hc6
    have hc5 : (sR 5).c = (sL 5).c := by simpa [hR 5, hL 5, shaRound] using hd6
    have he5 : (sR 5).e = (sL 5).e := by simpa [hR 5, hL 5, shaRound] using hf6
    have hf5 : (sR 5).f = (sL 5).f := by simpa [hR 5, hL 5, shaRound] using hg6
    have hd5 : (sR 5).d = (sL 5).d :=
      sha_step_d_eq (sL 5) (sR 5) (k 5) (wL 5) (wR 5)
        (by simpa [hR 5, hL 5] using ha6) (by simpa [hR 5, hL 5] using he6) ha5 hb5 hc5
    have ha4 : (sR 4).a = (sL 4).a := by simpa [hR 4, hL 4, shaRound] using hb5
    have hb4 : (sR 4).b = (sL 4).b := by simpa [hR 4, hL 4, shaRound] using hc5
    have hc4 : (sR 4).c = (sL 4).c := by simpa [hR 4, hL 4, shaRound] using hd5
    have he4 : (sR 4).e = (sL 4).e := by simpa [hR 4, hL 4, shaRound] using hf5
    have hd4 : (sR 4).d = (sL 4).d :=
      sha_step_d_eq (sL 4) (sR 4) (k 4) (wL 4) (wR 4)
        (by simpa [hR 4, hL 4] using ha5) (by simpa [hR 4, hL 4] using he5) ha4 hb4 hc4
    have ha3 : (sR 3).a = (sL 3).a := by simpa [hR 3, hL 3, shaRound] using hb4
    have hb3 : (sR 3).b = (sL 3).b := by simpa [hR 3, hL 3, shaRound] using hc4
    have hc3 : (sR 3).c = (sL 3).c := by simpa [hR 3, hL 3, shaRound] using hd4
    have hd3 : (sR 3).d = (sL 3).d :=
      sha_step_d_eq (sL 3) (sR 3) (k 3) (wL 3) (wR 3)
        (by simpa [hR 3, hL 3] using ha4) (by simpa [hR 3, hL 3] using he4) ha3 hb3 hc3
    exact ha0 (by simpa [hR 2, hR 1, hR 0, hL 2, hL 1, hL 0, shaRound] using hd3)

private theorem msb_testBit_low (i : Nat) (hi : i < 31) :
    (2147483648 : Nat).testBit i = false := by
  have h : (2147483648 : Nat) = 2 ^ 31 := rfl
  rw [h, Nat.testBit_two_pow]
  have hne : 31 ≠ i := by omega
  simp [hne]

private theorem msb_getLsbD_low (i : Nat) (hi : i < 31) :
    (0x80000000#32 : W32).getLsbD i = false := by
  change (2147483648 : Nat).testBit i = false
  exact msb_testBit_low i hi

private theorem msb_getLsbD_31 : (0x80000000#32 : W32).getLsbD 31 = true := rfl

private theorem nat_testBit_div2 (x i : Nat) : (x / 2).testBit i = x.testBit (i + 1) := by
  have h := Nat.testBit_div_two_pow (n := 1) x i
  rw [Nat.pow_one] at h
  exact h

private theorem nat_mod2_xor (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h0 := Nat.testBit_xor a b 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hx | hx <;>
  rw [ha, hb, hx] at h0 ⊢ <;> first | rfl | exact absurd h0 (by decide)

private theorem nat_mod2_and (a b : Nat) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  have h0 := Nat.testBit_and a b 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hx | hx <;>
  rw [ha, hb, hx] at h0 ⊢ <;> first | rfl | exact absurd h0 (by decide)

private theorem nat_add_eq_xor_add_2and : ∀ (n a b : Nat), a < 2 ^ n → b < 2 ^ n →
    a + b = (a ^^^ b) + 2 * (a &&& b)
  | 0, a, b, ha, hb => by
    rw [Nat.pow_zero] at ha hb
    rw [Nat.lt_one_iff.mp ha, Nat.lt_one_iff.mp hb]
    rfl
  | n + 1, a, b, ha, hb => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have ha' : a / 2 < 2 ^ n := Nat.div_lt_of_lt_mul (hpow ▸ ha)
    have hb' : b / 2 < 2 ^ n := Nat.div_lt_of_lt_mul (hpow ▸ hb)
    have ih := nat_add_eq_xor_add_2and n (a / 2) (b / 2) ha' hb'
    have hxd : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [nat_testBit_div2, Nat.testBit_xor, Nat.testBit_xor, nat_testBit_div2, nat_testBit_div2]
    have had : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [nat_testBit_div2, Nat.testBit_and, Nat.testBit_and, nat_testBit_div2, nat_testBit_div2]
    have hbit : a % 2 + b % 2 = ((a % 2) ^^^ (b % 2)) + 2 * ((a % 2) &&& (b % 2)) := by
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha0 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0 <;>
      rw [ha0, hb0] <;> rfl
    calc a + b
        = (2 * (a / 2) + a % 2) + (2 * (b / 2) + b % 2) := by
            rw [Nat.div_add_mod a 2, Nat.div_add_mod b 2]
      _ = 2 * (a / 2 + b / 2) + (a % 2 + b % 2) := by
            rw [Nat.mul_add, Nat.add_assoc (2 * (a / 2)), Nat.add_left_comm (a % 2), Nat.add_assoc]
      _ = 2 * (((a / 2) ^^^ (b / 2)) + 2 * ((a / 2) &&& (b / 2))) +
            (((a % 2) ^^^ (b % 2)) + 2 * ((a % 2) &&& (b % 2))) := by
            rw [ih, hbit]
      _ = (2 * ((a ^^^ b) / 2) + (a ^^^ b) % 2) +
            2 * (2 * ((a &&& b) / 2) + (a &&& b) % 2) := by
            rw [← hxd, ← had, ← nat_mod2_xor, ← nat_mod2_and, Nat.mul_add, Nat.mul_add]
            rw [Nat.add_assoc (2 * ((a ^^^ b) / 2)),
                Nat.add_left_comm (2 * (2 * ((a &&& b) / 2))),
                ← Nat.add_assoc (2 * ((a ^^^ b) / 2))]
      _ = (a ^^^ b) + 2 * (a &&& b) := by
            rw [Nat.div_add_mod (a ^^^ b) 2, Nat.div_add_mod (a &&& b) 2]

private theorem add_msb_eq_xor_msb_gen (w : Nat) (a : BitVec (w + 1)) :
    a + BitVec.ofNat (w + 1) (2 ^ w) = a ^^^ BitVec.ofNat (w + 1) (2 ^ w) := by
  have hm_lt : (2 ^ w : Nat) < 2 ^ (w + 1) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self w)
  have hm_toNat : (BitVec.ofNat (w + 1) (2 ^ w)).toNat = 2 ^ w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
  have hand_cases : a.toNat &&& 2 ^ w = 0 ∨ a.toNat &&& 2 ^ w = 2 ^ w := by
    cases hb : a.toNat.testBit w with
    | false =>
      left; apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
      cases Nat.decEq w i with
      | isTrue h => subst h; rw [hb]; rfl
      | isFalse h => rw [decide_eq_false h, Bool.and_false]
    | true =>
      right; apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      cases Nat.decEq w i with
      | isTrue h => subst h; rw [hb, decide_eq_true rfl, Bool.true_and]
      | isFalse h => rw [decide_eq_false h, Bool.and_false]
  have hcarry0 : (2 * (a.toNat &&& 2 ^ w)) % 2 ^ (w + 1) = 0 := by
    rcases hand_cases with h0 | h1
    · rw [h0, Nat.mul_zero, Nat.zero_mod]
    · rw [h1, Nat.mul_comm, ← Nat.pow_succ, Nat.mod_self]
  have hsum := nat_add_eq_xor_add_2and (w + 1) a.toNat (2 ^ w) a.isLt hm_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_xor, hm_toNat, hsum, Nat.add_mod, hcarry0,
      Nat.add_zero, Nat.mod_mod, ← hm_toNat, ← BitVec.toNat_xor,
      Nat.mod_eq_of_lt (a ^^^ BitVec.ofNat (w + 1) (2 ^ w)).isLt]

/-- Helper: adding `0x80000000#32` equals XORing bit 31 (via carry-free `add_msb_eq_xor_msb_gen`). -/
private theorem add_msb_eq_xor_msb (a : W32) :
    a + 0x80000000#32 = a ^^^ 0x80000000#32 := by
  have hpow31 : (0x80000000 : Nat) = 2 ^ 31 := by
    have h1 : (2 ^ 1 : Nat) = 2 := by rw [Nat.pow_one]
    have h2 : (2 ^ 2 : Nat) = 4 := by rw [Nat.pow_succ, h1]
    have h4 : (2 ^ 4 : Nat) = 16 := by rw [show 4 = 2 + 2 from rfl, Nat.pow_add, h2]
    have h8 : (2 ^ 8 : Nat) = 256 := by rw [show 8 = 4 + 4 from rfl, Nat.pow_add, h4]
    have h16 : (2 ^ 16 : Nat) = 65536 := by rw [show 16 = 8 + 8 from rfl, Nat.pow_add, h8]
    have h24 : (2 ^ 24 : Nat) = 16777216 := by rw [show 24 = 16 + 8 from rfl, Nat.pow_add, h16, h8]
    rw [show 31 = 24 + 4 + 2 + 1 from rfl, Nat.pow_add, Nat.pow_add, Nat.pow_add, h24, h4, h2, h1]
  have hbv : (0x80000000#32 : W32) = BitVec.ofNat 32 (2 ^ 31) := by
    rw [← hpow31]
  rw [hbv]
  exact add_msb_eq_xor_msb_gen 31 a

/-- **Theorem 9a (Universal `T2` Bit-9 Flip Law for `dA = 0x80000000`):**
    For ALL `a b c : W32`, adding `0x80000000` to `a` leaves bits `0..8` of BOTH `Sigma0 a`
    and `Maj a b c` unchanged, and flips bit `9` of `Sigma0 a` (`31 - 22 = 9`)!
    Hence carry-in at bit `9` is unchanged and bit `9` of `T2` ALWAYS flips — `dT2 ≠ 0` unconditionally! -/
theorem t2_msb_diff_nonzero (a b c : W32) :
    Sigma0 (a + 0x80000000#32) + Maj (a + 0x80000000#32) b c ≠ Sigma0 a + Maj a b c := by
  rw [add_msb_eq_xor_msb]
  let a' : W32 := a ^^^ 0x80000000#32
  have hmaj_low : ∀ i : Nat, i < 31 → (Maj a' b c).getLsbD i = (Maj a b c).getLsbD i := by
    intro i hi
    simp only [Maj, a', BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_getLsbD_low i hi, Bool.xor_false]
  have hs0_9 : (Sigma0 a').getLsbD 9 = !(Sigma0 a).getLsbD 9 := by
    simp only [Sigma0, ror32, a', BitVec.getLsbD_xor,
               getLsbD_rotateRight_32 _ 2 9 (by omega) (by omega),
               getLsbD_rotateRight_32 _ 13 9 (by omega) (by omega),
               getLsbD_rotateRight_32 _ 22 9 (by omega) (by omega),
               show (9 + 2) % 32 = 11 from rfl,
               show (9 + 13) % 32 = 22 from rfl,
               show (9 + 22) % 32 = 31 from rfl,
               msb_getLsbD_low 11 (by omega),
               msb_getLsbD_low 22 (by omega),
               msb_getLsbD_31]
    cases a.getLsbD 11 <;> cases a.getLsbD 22 <;> cases a.getLsbD 31 <;> rfl
  have hmod1024_maj : (Maj a' b c).toNat % 1024 = (Maj a b c).toNat % 1024 := by
    apply Nat.eq_of_testBit_eq
    intro i
    change ((Maj a' b c).toNat % 2 ^ 10).testBit i = ((Maj a b c).toNat % 2 ^ 10).testBit i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 10
    · simp only [decide_eq_true hi, Bool.true_and]
      exact hmaj_low i (by omega)
    · simp only [decide_eq_false hi, Bool.false_and]
  intro heq
  have ht := congrArg (fun v : W32 => v.toNat % 1024) heq
  simp only [BitVec.toNat_add] at ht
  have hdvd : 1024 ∣ 4294967296 := ⟨4194304, rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at ht
  have hsum : ((Sigma0 a').toNat % 1024 + (Maj a' b c).toNat % 1024) % 1024 =
              ((Sigma0 a).toNat % 1024 + (Maj a b c).toNat % 1024) % 1024 := by
    rw [← Nat.add_mod, ← Nat.add_mod]; exact ht
  rw [hmod1024_maj] at hsum
  have hdiv : (Sigma0 a').toNat % 1024 = (Sigma0 a).toNat % 1024 := by omega
  have hb9 := congrArg (fun n => n.testBit 9) hdiv
  change ((Sigma0 a').toNat % 2 ^ 10).testBit 9 = ((Sigma0 a).toNat % 2 ^ 10).testBit 9 at hb9
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at hb9
  simp only [show (9 : Nat) < 10 by omega, decide_true, Bool.true_and] at hb9
  have hcontra : (Sigma0 a').getLsbD 9 = (Sigma0 a).getLsbD 9 := hb9
  rw [hs0_9] at hcontra
  generalize (Sigma0 a).getLsbD 9 = z at hcontra
  cases z <;> cases hcontra

/-- **Theorem 9b (Unconditional Backward Cascade from `dState_40 = shaDeltaH 0x80000000`):**
    Under ZERO schedule or `E`-channel assumptions, ANY 40-round SHA-256 pair exiting with
    `dState_40 = (0, 0, 0, 0, 0, 0, 0, 0x80000000)` unconditionally forces:
      `dE_37 = dD_36 = dC_35 = dB_34 = dA_33 = 0x80000000`, `dA_34 = 0`. -/
theorem dState_40_eq_dH_msb_cascade
    (sL sR : Nat → ShaState) (k wL wR : Nat → W32)
    (hL : ∀ t, sL (t + 1) = shaRound (sL t) (k t) (wL t))
    (hR : ∀ t, sR (t + 1) = shaRound (sR t) (k t) (wR t))
    (h40 : sR 40 = stateAddDelta (sL 40) (shaDeltaH 0x80000000#32)) :
    (sR 37).e = (sL 37).e + 0x80000000#32 ∧
    (sR 36).d = (sL 36).d + 0x80000000#32 ∧
    (sR 35).c = (sL 35).c + 0x80000000#32 ∧
    (sR 34).b = (sL 34).b + 0x80000000#32 ∧
    (sR 33).a = (sL 33).a + 0x80000000#32 ∧
    (sR 34).a = (sL 34).a := by
  have hr39 : shaRound (sR 39) (k 39) (wR 39) =
              stateAddDelta (shaRound (sL 39) (k 39) (wL 39)) (shaDeltaH 0x80000000#32) := by
    simpa [hL 39, hR 39] using h40
  simp only [shaRound, stateAddDelta, feedForward, shaDeltaH, BitVec.add_zero] at hr39
  injection hr39 with ha40 hb40 hc40 hd40 he40 hf40 hg40 hh40
  have ha39 := hb40
  have hb39 := hc40
  have hc39 := hd40
  have he39 := hf40
  have hf39 := hg40
  have hg39 : (sR 39).g = (sL 39).g + 0x80000000#32 := hh40
  have hd39 : (sR 39).d = (sL 39).d :=
    sha_step_d_eq (sL 39) (sR 39) (k 39) (wL 39) (wR 39)
      (by simpa [shaRound] using ha40) (by simpa [shaRound] using he40) ha39 hb39 hc39
  have ha38 : (sR 38).a = (sL 38).a := by simpa [hR 38, hL 38, shaRound] using hb39
  have hb38 : (sR 38).b = (sL 38).b := by simpa [hR 38, hL 38, shaRound] using hc39
  have hc38 : (sR 38).c = (sL 38).c := by simpa [hR 38, hL 38, shaRound] using hd39
  have he38 : (sR 38).e = (sL 38).e := by simpa [hR 38, hL 38, shaRound] using hf39
  have hd38 : (sR 38).d = (sL 38).d :=
    sha_step_d_eq (sL 38) (sR 38) (k 38) (wL 38) (wR 38)
      (by simpa [hR 38, hL 38] using ha39) (by simpa [hR 38, hL 38] using he39) ha38 hb38 hc38
  have ha37 : (sR 37).a = (sL 37).a := by simpa [hR 37, hL 37, shaRound] using hb38
  have hb37 : (sR 37).b = (sL 37).b := by simpa [hR 37, hL 37, shaRound] using hc38
  have hc37 : (sR 37).c = (sL 37).c := by simpa [hR 37, hL 37, shaRound] using hd38
  have he37 : (sR 37).e = (sL 37).e + 0x80000000#32 := by
    simpa [hR 38, hL 38, hR 37, hL 37, shaRound] using hg39
  have hd37 : (sR 37).d = (sL 37).d :=
    sha_step_d_eq (sL 37) (sR 37) (k 37) (wL 37) (wR 37)
      (by simpa [hR 37, hL 37] using ha38) (by simpa [hR 37, hL 37] using he38) ha37 hb37 hc37
  have ha36 : (sR 36).a = (sL 36).a := by simpa [hR 36, hL 36, shaRound] using hb37
  have hb36 : (sR 36).b = (sL 36).b := by simpa [hR 36, hL 36, shaRound] using hc37
  have hc36 : (sR 36).c = (sL 36).c := by simpa [hR 36, hL 36, shaRound] using hd37
  have hd36 : (sR 36).d = (sL 36).d + 0x80000000#32 :=
    sha_step_d_add (sL 36) (sR 36) (k 36) (wL 36) (wR 36) 0x80000000#32
      (by simpa [hR 36, hL 36] using ha37) (by simpa [hR 36, hL 36] using he37) ha36 hb36 hc36
  have hc35 : (sR 35).c = (sL 35).c + 0x80000000#32 := by simpa [hR 35, hL 35, shaRound] using hd36
  have hb34 : (sR 34).b = (sL 34).b + 0x80000000#32 := by simpa [hR 34, hL 34, shaRound] using hc35
  have ha33 : (sR 33).a = (sL 33).a + 0x80000000#32 := by simpa [hR 33, hL 33, shaRound] using hb34
  have ha34 : (sR 34).a = (sL 34).a := by simpa [hR 35, hL 35, hR 34, hL 34, shaRound] using hc36
  exact ⟨he37, hd36, hc35, hb34, ha33, ha34⟩

/-- **Theorem 9c (No Clean `dH`-Only `R=40` Exit with `dCV_1 = (0,0,0,0,0,0,0,0x80000000)`):**
    Whenever the trail holds `dB_33 = dC_33 = dD_33 = 0` and `dE_34 = 0` (no extra round-33..36
    `dW`-compensated `E`-channel perturbation — note Lean's kernel caught the exact Z3-witnessed
    `dW[33..39]` compensation escape when `dE_34..36 ≠ 0`!), exiting Round 40 with
    `dState_40 = shaDeltaH 0x80000000` is strictly impossible via `t2_msb_diff_nonzero`! -/
theorem dState_40_eq_dH_msb_impossible_clean
    (sL sR : Nat → ShaState) (k wL wR : Nat → W32)
    (hL : ∀ t, sL (t + 1) = shaRound (sL t) (k t) (wL t))
    (hR : ∀ t, sR (t + 1) = shaRound (sR t) (k t) (wR t))
    (hb33 : (sR 33).b = (sL 33).b)
    (hc33 : (sR 33).c = (sL 33).c)
    (hd33 : (sR 33).d = (sL 33).d)
    (he34 : (sR 34).e = (sL 34).e) :
    sR 40 ≠ stateAddDelta (sL 40) (shaDeltaH 0x80000000#32) := by
  intro h40
  have ⟨_, _, _, _, ha33, ha34⟩ := dState_40_eq_dH_msb_cascade sL sR k wL wR hL hR h40
  have he' : (sR 33).d + ((sR 33).h + Sigma1 (sR 33).e + Ch (sR 33).e (sR 33).f (sR 33).g + k 33 + wR 33) =
             (sL 33).d + ((sL 33).h + Sigma1 (sL 33).e + Ch (sL 33).e (sL 33).f (sL 33).g + k 33 + wL 33) := by
    simpa [hR 33, hL 33, shaRound] using he34
  rw [hd33] at he'
  have ht1 : (sR 33).h + Sigma1 (sR 33).e + Ch (sR 33).e (sR 33).f (sR 33).g + k 33 + wR 33 =
             (sL 33).h + Sigma1 (sL 33).e + Ch (sL 33).e (sL 33).f (sL 33).g + k 33 + wL 33 :=
    w32_add_cancel_left he'
  have ha' : ((sR 33).h + Sigma1 (sR 33).e + Ch (sR 33).e (sR 33).f (sR 33).g + k 33 + wR 33) +
             (Sigma0 (sR 33).a + Maj (sR 33).a (sR 33).b (sR 33).c) =
             ((sL 33).h + Sigma1 (sL 33).e + Ch (sL 33).e (sL 33).f (sL 33).g + k 33 + wL 33) +
             (Sigma0 (sL 33).a + Maj (sL 33).a (sL 33).b (sL 33).c) := by
    simpa [hR 33, hL 33, shaRound] using ha34
  rw [ht1, ha33, hb33, hc33] at ha'
  have ht2 := w32_add_cancel_left ha'
  exact t2_msb_diff_nonzero (sL 33).a (sL 33).b (sL 33).c ht2

/-! ## Part IV: Exact BLAKE3 r=3 2-Block Differential Theorems -/

structure B3State16 where
  v0 : W32
  v1 : W32
  v2 : W32
  v3 : W32
  v4 : W32
  v5 : W32
  v6 : W32
  v7 : W32
  v8 : W32
  v9 : W32
  v10 : W32
  v11 : W32
  v12 : W32
  v13 : W32
  v14 : W32
  v15 : W32
deriving DecidableEq, Repr

def b3G (a b c d x y : W32) : W32 × W32 × W32 × W32 :=
  let a1 := a + b + x
  let d1 := ror32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := ror32 (b ^^^ c1) 12
  let a2 := a1 + b1 + y
  let d2 := ror32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := ror32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

def b3Col (s : B3State16) (m0 m1 m2 m3 m4 m5 m6 m7 : W32) : B3State16 :=
  let (v0, v4, v8, v12)  := b3G s.v0 s.v4 s.v8 s.v12 m0 m1
  let (v1, v5, v9, v13)  := b3G s.v1 s.v5 s.v9 s.v13 m2 m3
  let (v2, v6, v10, v14) := b3G s.v2 s.v6 s.v10 s.v14 m4 m5
  let (v3, v7, v11, v15) := b3G s.v3 s.v7 s.v11 s.v15 m6 m7
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-- **Theorem 10 (BLAKE3 2-Block `R0_Col` 4-Word Exact Cancellation Theorem):**
    For ANY `CV_1`, ANY `M_1`, ANY `(d0, d1, d2, d3) : (W32)^4`, and ANY IV/counter/flags `v8..v15`,
    if `dCV_1 = (d0, d1, d2, d3, 0, 0, 0, 0)` and `dM_1[0,2,4,6] = (-d0, -d1, -d2, -d3)`
    (all other 12 message words equal), then ALL 16 state words after `R0_Col` (and therefore
    after the full `R0` round!) collide identically with probability 1! -/
theorem blake3_r0_cancel_exact
    (s : B3State16) (m0 m1 m2 m3 m4 m5 m6 m7 d0 d1 d2 d3 : W32) :
    let sR : B3State16 := { s with v0 := s.v0 + d0, v1 := s.v1 + d1, v2 := s.v2 + d2, v3 := s.v3 + d3 }
    b3Col sR (m0 + (-d0)) m1 (m2 + (-d1)) m3 (m4 + (-d2)) m5 (m6 + (-d3)) m7 =
      b3Col s m0 m1 m2 m3 m4 m5 m6 m7 := by
  simp only [b3Col, b3G]
  have hcancel : ∀ v b m d : W32, v + d + b + (m + -d) = v + b + m := by
    intro v b m d
    rw [w32_add_right_swap v d b, w32_add_neg_add_cancel]
  rw [hcancel s.v0 s.v4 m0 d0, hcancel s.v1 s.v5 m2 d1,
      hcancel s.v2 s.v6 m4 d2, hcancel s.v3 s.v7 m6 d3]

private theorem ror32_inj (n : Nat) (hn : n < 32) {x y : W32} (h : ror32 x n = ror32 y n) : x = y := by
  ext i hi
  change x.getLsbD i = y.getLsbD i
  have hj := congrArg (fun v : W32 => v.getLsbD ((i + 32 - n) % 32)) h
  unfold ror32 at hj
  rw [getLsbD_rotateRight_32 x n _ hn (by omega),
      getLsbD_rotateRight_32 y n _ hn (by omega)] at hj
  have hidx : ((i + 32 - n) % 32 + n) % 32 = i := by
    rw [Nat.mod_add_mod, show i + 32 - n + n = i + 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rwa [hidx] at hj

/-- **Theorem 11 (BLAKE3 `G`-Function Message-Difference Bijectivity):**
    For fixed input state `(a, b, c, d)` and fixed `x, y`, `b3G a b c d x' y' = b3G a b c d x y`
    implies `x' = x ∧ y' = y`. Thus NO nonzero `dM_1[0,2,4,6]` can cancel inside its `R1_Col` `G`-call! -/
theorem blake3_g_bijective_on_msg
    (a b c d x y x' y' : W32)
    (h : b3G a b c d x' y' = b3G a b c d x y) :
    x' = x ∧ y' = y := by
  simp only [b3G, Prod.mk.injEq] at h
  rcases h with ⟨ha2, _hb2, _hc2, hd2⟩
  have hd1_xor_a2 := ror32_inj 8 (by omega) hd2
  rw [ha2] at hd1_xor_a2
  have hd1 : ror32 (d ^^^ (a + b + x')) 16 = ror32 (d ^^^ (a + b + x)) 16 := by
    have := congrArg (fun v => v ^^^ (a + b + x + ror32 (b ^^^ (c + ror32 (d ^^^ (a + b + x)) 16)) 12 + y)) hd1_xor_a2
    simpa [BitVec.xor_assoc] using this
  have ha1 : a + b + x' = a + b + x := by
    have hdx := ror32_inj 16 (by omega) hd1
    have := congrArg (fun v => d ^^^ v) hdx
    simpa [BitVec.xor_assoc, ← BitVec.xor_assoc d d] using this
  have hx : x' = x := w32_add_cancel_left ha1
  subst hx
  have hy : y' = y := w32_add_cancel_left ha2
  exact ⟨rfl, hy⟩

/-- Exact BLAKE3 message permutation `PERM` and its square `PERM^2`. -/
def b3Perm : Array Nat := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def b3Perm2 : Array Nat := #[3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1]

/-- **Theorem 12 (Exact R1/R2 Slot Mapping for `{0, 2, 4, 6}`):**
    Under `b3Perm`, ALL 4 even words `{0, 2, 4, 6}` cancelable by `dCV_1[0..3]` land strictly in
    `R1_Col` slots `{5, 0, 6, 1}` (columns `C2.y, C0.x, C3.x, C0.y` — zero in `R1_Diag`),
    and under `b3Perm^2` they land in `R2` slots `{11, 5, 1, 8}` (`D1.y, C2.y, C0.y, D0.x`). -/
theorem blake3_perm_even_indices_r1_r2 :
    (b3Perm[5]! = 0 ∧ b3Perm[0]! = 2 ∧ b3Perm[6]! = 4 ∧ b3Perm[1]! = 6) ∧
    (b3Perm2[11]! = 0 ∧ b3Perm2[5]! = 2 ∧ b3Perm2[1]! = 4 ∧ b3Perm2[8]! = 6) ∧
    (∀ i, i < 16 → b3Perm2[i]! = b3Perm[b3Perm[i]!]!) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro i hi
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | n + 16 => omega

/-! ## Part V: Axiom Audit (standard Lean axioms only; 0 sorry, 0 ofReduceBool) -/

#print axioms r39_to_r40_feedforward_theorem
#print axioms r39_schedule_w39_delta_eq_dsigma0
#print axioms sigma0_xor_linear
#print axioms sigma0_injective
#print axioms r39_to_r40_dw39_forced_nonzero
#print axioms b1_r40_exit_iff_r39_state
#print axioms w0_direct_isolation_in_schedule
#print axioms one_round_absorption_iff_dH_only
#print axioms w0_cancel_w9_dw16_zero
#print axioms f1_absorption_requires_k_ge_8
#print axioms t2_msb_diff_nonzero
#print axioms dState_40_eq_dH_msb_cascade
#print axioms dState_40_eq_dH_msb_impossible_clean
#print axioms blake3_r0_cancel_exact
#print axioms blake3_g_bijective_on_msg
#print axioms blake3_perm_even_indices_r1_r2

end Sha256TwoBlockDiffFeedforwardR40
