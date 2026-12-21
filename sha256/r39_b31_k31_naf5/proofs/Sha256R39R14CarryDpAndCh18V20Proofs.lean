/-
  Sha256R39R14CarryDpAndCh18V20Proofs.lean
  H213 (Moonshot N) — Pure-Kernel Lean 4 Proofs of Lamb Wave 80A's
    R14 (dW[14] == 0) 99.6%–100% Birth-Kill Obstruction, Minimal Carry-DP
    Closures (4-state dCh, 8-state Free-A7 R14, 16-state Coupled-A7 R14),
    and CH18V20 (R13 + R14 + R15 + T2[11] + T2[10]) Soundness.

  Toolchain: Lean 4.35.0 pure kernel (`leap lean <FILE>`)
  Invariants: 0 imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide,
              0 ofReduceBool, 0 custom axioms, explicit #print axioms on every
              headline theorem, 0 heavy BitVec 32 omega coercions.

  Explicit Attribution:
    - Lamb (@lamb356): Wave 80A R14 (dW14==0) Carry-DP 99.6%–100% root-cause
      discovery, CH18V19 (10.0x / 19.3x via hw(xE15)=4 + hw(xA15) in {8,9}),
      and CH18V20 (R13+R14+T2[11]+T2[10] with 2 fresh 32-bit vars e11L, e10L).
    - CyberAxe (@Jbenisek): xA14[31]==1 zero-carry MSB law, start_step=13
      closer architecture, b18 gap-jump.
    - Dariia Porechna (@dariolina, valid Yukon submission
      ef0e26f8-c821-488c-9326-8eaf0b223028): foundational SHA-256
      Double-Claw / < 2^80 collision track.

  Practical Use: Zero-FN R14 carry-DP pruning (coupled 16-state -> free 8-state & 4-state dCh), exact bit-0 kill counts (16/64, 64/512, 256/1024, 64/128), and verified CH18V20 ctz==14 live witness for R=39 < 75g solvers.

  Additional Attribution:
    - Devon Jonte (devonjonte/hash-collision-frontier)
    - Omer Goldzweig (@omergoldz)
    - Zz-Crypt (SHA-3-256 r=6, PR #1963)
-/

namespace H213R14CarryDpAndCh18V20

/-! ## 1. Pure-Kernel BitVec 32 SHA-256 Primitives (0 imports) -/

def H32 : BitVec 32 := 0x80000000#32

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def T2 (a b c : BitVec 32) : BitVec 32 :=
  S0 a + maj32 a b c

def T1 (h e f g k w : BitVec 32) : BitVec 32 :=
  h + S1 e + ch32 e f g + k + w

def roundA (h a b c e f g k w : BitVec 32) : BitVec 32 :=
  T1 h e f g k w + T2 a b c

def roundE (d h e f g k w : BitVec 32) : BitVec 32 :=
  d + T1 h e f g k w

/-! ## 2. Basic BitVec 32 Abelian Group Lemmas (pure ordered rewriting, zero omega) -/

private theorem bv32_add_neg (a : BitVec 32) : a + (-a) = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv32_neg_add (a : BitVec 32) : (-a) + a = 0#32 := by
  rw [BitVec.add_comm, bv32_add_neg]

private theorem bv32_add_left_comm (a b c : BitVec 32) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

private theorem bv32_add_neg_left (a b : BitVec 32) : a + (-a + b) = b := by
  rw [← BitVec.add_assoc, bv32_add_neg, BitVec.zero_add]

private theorem bv32_neg_add_left (a b : BitVec 32) : -a + (a + b) = b := by
  rw [← BitVec.add_assoc, bv32_neg_add, BitVec.zero_add]

private theorem bv32_neg_add_distrib (a b : BitVec 32) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0#32 := by
    rw [BitVec.add_assoc, ← BitVec.add_assoc b (-a) (-b),
        BitVec.add_comm b (-a), BitVec.add_assoc (-a) b (-b),
        bv32_add_neg, BitVec.add_zero, bv32_add_neg]
  calc -(a + b) = -(a + b) + 0#32 := (BitVec.add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-a) + (-b) := bv32_neg_add_left (a + b) ((-a) + (-b))

private theorem bv32_add_neg_cancel_lc (a b : BitVec 32) : a + (b + (-a)) = b := by
  rw [BitVec.add_comm b (-a), bv32_add_neg_left]

private theorem bv32_neg_add_cancel_lc (a b : BitVec 32) : -a + (b + a) = b := by
  rw [BitVec.add_comm b a, bv32_neg_add_left]

private theorem bv32_sub_cancel_add (a b : BitVec 32) : (a - b) + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv32_neg_add, BitVec.add_zero]

private theorem bv32_eq_add_of_sub_eq {a b c : BitVec 32} (h : a - b = c) : a = c + b := by
  rw [← h, bv32_sub_cancel_add]

-- Normalizing group equations via ordered AC + inverse cancellation:
-- move everything to `a - b = 0#32`, then cancel opposite pairs with `simp`.
private theorem bv32_eq_of_sub_zero {a b : BitVec 32} (h : a + (-b) = 0#32) : a = b := by
  calc a = a + 0#32 := (BitVec.add_zero a).symm
    _ = a + ((-b) + b) := by rw [bv32_neg_add]
    _ = (a + (-b)) + b := (BitVec.add_assoc _ _ _).symm
    _ = b := by rw [h, BitVec.zero_add]

private theorem bv32_grp_sub_zero (x y : BitVec 32)
    (h : x + (-y) = 0#32) : x = y := bv32_eq_of_sub_zero h

private theorem bv32_add_comm_lr (a b c : BitVec 32) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

/-! ## 3. Headline Theorem 1 — Exact R14/R13/R15 (dW==0) & T2[11]/T2[10] Identities -/

/-- Whenever `wL = wR` (`dW[t] == 0`), `dT1[t]` cancels both `K[t]` and `W[t]`. -/
private theorem bv32_sub_eq_add_neg_pair (a b : BitVec 32) : a - b = a + -b :=
  BitVec.sub_eq_add_neg a b

private theorem bv32_cancel_mid (a b c : BitVec 32) : (a + b) - (a + c) = b - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
      BitVec.add_assoc, bv32_add_left_comm b (-a) (-c), bv32_add_neg_left]

private theorem bv32_cancel_pair (a b : BitVec 32) : (a + b) + (-a + -b) = 0#32 := by
  rw [BitVec.add_assoc, bv32_add_left_comm b (-a) (-b), bv32_add_neg, BitVec.add_zero, bv32_add_neg]

/-- Whenever `wL = wR` (`dW[t] == 0`), `dT1[t]` cancels both `K[t]` and `W[t]`. -/
theorem t1_diff_of_dw_zero
    (hL hR eL eR fL fR gL gR k wL wR : BitVec 32) (hw : wL = wR) :
    T1 hR eR fR gR k wR - T1 hL eL fL gL k wL =
      (hR - hL) + (S1 eR - S1 eL) + (ch32 eR fR gR - ch32 eL fL gL) := by
  subst hw
  unfold T1
  have hL_eq : hL + S1 eL + ch32 eL fL gL + k + wL =
      (k + wL) + (hL + S1 eL + ch32 eL fL gL) := by
    simp only [BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]
  have hR_eq : hR + S1 eR + ch32 eR fR gR + k + wL =
      (k + wL) + (hR + S1 eR + ch32 eR fR gR) := by
    simp only [BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]
  rw [hL_eq, hR_eq, bv32_cancel_mid]
  simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
             BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]

/-- Exact Round `t = 14` (`dW[14] == 0`) difference identity:
    `dE[14] - dA[10] = dA[14] - dT2[14] = dE[10] + dS1(E[13]) + dCh(E[13], E[12], E[11])`. -/
theorem r14_round_diff_identity
    (a10L a10R a13L a13R a12L a12R a11L a11R
     e10L e10R e13L e13R e12L e12R e11L e11R k14 w14L w14R : BitVec 32)
    (hw14 : w14L = w14R) :
    let t1L := T1 e10L e13L e12L e11L k14 w14L
    let t1R := T1 e10R e13R e12R e11R k14 w14R
    let a14L := roundA e10L a13L a12L a11L e13L e12L e11L k14 w14L
    let a14R := roundA e10R a13R a12R a11R e13R e12R e11R k14 w14R
    let e14L := roundE a10L e10L e13L e12L e11L k14 w14L
    let e14R := roundE a10R e10R e13R e12R e11R k14 w14R
    let t2L := T2 a13L a12L a11L
    let t2R := T2 a13R a12R a11R
    (e14R - e14L) - (a10R - a10L) = t1R - t1L ∧
    (a14R - a14L) - (t2R - t2L) = t1R - t1L ∧
    (e14R - e14L) - (a10R - a10L) =
      (e10R - e10L) + (S1 e13R - S1 e13L) + (ch32 e13R e12R e11R - ch32 e13L e12L e11L) := by
  have hdiff_add : ∀ xL xR yL yR : BitVec 32, ((xR + yR) - (xL + yL)) - (xR - xL) = yR - yL := by
    intro xL xR yL yR
    have h1 : (xR + yR) - (xL + yL) = (xR - xL) + (yR - yL) := by
      simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
                 BitVec.add_assoc, bv32_add_left_comm]
    rw [h1, BitVec.add_comm (xR - xL) (yR - yL), BitVec.sub_eq_add_neg,
        BitVec.add_assoc, bv32_add_neg, BitVec.add_zero]
  have h1 : (roundE a10R e10R e13R e12R e11R k14 w14R -
             roundE a10L e10L e13L e12L e11L k14 w14L) - (a10R - a10L) =
            T1 e10R e13R e12R e11R k14 w14R - T1 e10L e13L e12L e11L k14 w14L :=
    hdiff_add a10L a10R _ _
  have h2 : (roundA e10R a13R a12R a11R e13R e12R e11R k14 w14R -
             roundA e10L a13L a12L a11L e13L e12L e11L k14 w14L) -
              (T2 a13R a12R a11R - T2 a13L a12L a11L) =
            T1 e10R e13R e12R e11R k14 w14R - T1 e10L e13L e12L e11L k14 w14L := by
    dsimp [roundA]
    rw [BitVec.add_comm (T1 e10R e13R e12R e11R k14 w14R),
        BitVec.add_comm (T1 e10L e13L e12L e11L k14 w14L)]
    exact hdiff_add _ _ _ _
  refine ⟨h1, h2, ?_⟩
  rw [h1]
  exact t1_diff_of_dw_zero e10L e10R e13L e13R e12L e12R e11L e11R k14 w14L w14R hw14

private theorem bv32_solve_e (a e t2 x : BitVec 32) (h : a - e = t2 - x) :
    e = a - t2 + x := by
  have h1 : a = (t2 - x) + e := bv32_eq_add_of_sub_eq h
  symm
  rw [h1]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc (t2 + -x + e) (-t2) x,
      BitVec.add_assoc (t2 + -x) e (-t2 + x),
      BitVec.add_comm e (-t2 + x),
      ← BitVec.add_assoc (t2 + -x) (-t2 + x) e]
  have h4 : (t2 + -x) + (-t2 + x) = 0#32 := by
    rw [BitVec.add_assoc, bv32_add_left_comm (-x) (-t2) x, bv32_neg_add,
        BitVec.add_zero, bv32_add_neg]
  rw [h4, BitVec.zero_add]

private theorem bv32_solve_x (a e t2 x : BitVec 32) (h : a - e = t2 - x) :
    x = e + t2 - a := by
  have he := bv32_solve_e a e t2 x h
  rw [he]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc (a + -t2) x t2, BitVec.add_comm x t2,
      ← BitVec.add_assoc (a + -t2) t2 x, BitVec.add_assoc a (-t2) t2,
      bv32_neg_add, BitVec.add_zero,
      BitVec.add_comm a x, BitVec.add_assoc x a (-a), bv32_add_neg, BitVec.add_zero]

private theorem bv32_diff_solve (aL aR t2L t2R x : BitVec 32) :
    (aR - t2R + x) - (aL - t2L + x) = (aR - aL) - (t2R - t2L) := by
  simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib, BitVec.neg_neg]
  rw [BitVec.add_assoc (aR + -t2R) x (-aL + t2L + -x),
      BitVec.add_comm (-aL) t2L,
      ← BitVec.add_assoc x (t2L + -aL) (-x),
      BitVec.add_assoc x (t2L + -aL) (-x),
      BitVec.add_comm (t2L + -aL) (-x),
      bv32_add_neg_left x (t2L + -aL),
      ]
  simp only [BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]

/-- `T2[11]` elimination with `dA[11] = dA[7] = 0`:
    1. `dE[11] = T2[11]L - T2[11]R`, and
    2. `A[7] = e11L + T2[11]L - A[11]` (ZERO extra free variables for `A[7]`!). -/
theorem t2_11_elimination
    (a11L a11R a7L a7R e11L e11R t2_11L t2_11R : BitVec 32)
    (h11L : a11L - e11L = t2_11L - a7L)
    (h11R : a11R - e11R = t2_11R - a7R)
    (hdA11 : a11L = a11R) (hdA7 : a7L = a7R) :
    e11R - e11L = t2_11L - t2_11R ∧ a7L = e11L + t2_11L - a11L := by
  subst hdA11; subst hdA7
  constructor
  · rw [bv32_solve_e _ _ _ _ h11L, bv32_solve_e _ _ _ _ h11R, bv32_diff_solve,
        BitVec.sub_self, BitVec.sub_eq_add_neg, BitVec.zero_add,
        BitVec.sub_eq_add_neg, bv32_neg_add_distrib, BitVec.neg_neg,
        BitVec.add_comm, BitVec.sub_eq_add_neg]
  · exact bv32_solve_x _ _ _ _ h11L

/-- `T2[10]` elimination with `dA[6] = 0`:
    1. `dE[10] = (A[10]R - A[10]L) - (T2[10]R - T2[10]L)`, and
    2. `A[6] = e10L + T2[10]L - A[10]L` (ZERO extra free variables for `A[6]`!). -/
theorem t2_10_elimination
    (a10L a10R a6L a6R e10L e10R t2_10L t2_10R : BitVec 32)
    (h10L : a10L - e10L = t2_10L - a6L)
    (h10R : a10R - e10R = t2_10R - a6R)
    (hdA6 : a6L = a6R) :
    e10R - e10L = (a10R - a10L) - (t2_10R - t2_10L) ∧
    a6L = e10L + t2_10L - a10L := by
  subst hdA6
  exact ⟨by rw [bv32_solve_e _ _ _ _ h10L, bv32_solve_e _ _ _ _ h10R, bv32_diff_solve],
         bv32_solve_x _ _ _ _ h10L⟩

/-- Eliminated `R14` (`dW[14] == 0`) Carry-DP equation linking `dCh(E13, E12, E11) - dMaj(A9, A8, A7)`
    directly to `rhs10 = dE14 - 2*dA10 + dS0(A9) - dS1(E13)`. -/
theorem r14_eliminated_identity
    (a10L a10R a9L a9R a8L a8R a7
     e14L e14R e13L e13R e12L e12R e11L e11R e10L e10R
     a6L a6R k14 w14 : BitVec 32)
    (h14L : e14L = roundE a10L e10L e13L e12L e11L k14 w14)
    (h14R : e14R = roundE a10R e10R e13R e12R e11R k14 w14)
    (h10L : a10L - e10L = T2 a9L a8L a7 - a6L)
    (h10R : a10R - e10R = T2 a9R a8R a7 - a6R)
    (hdA6 : a6L = a6R) :
    ch32 e13R e12R e11R - ch32 e13L e12L e11L -
      (maj32 a9R a8R a7 - maj32 a9L a8L a7) =
    (e14R - e14L) - ((a10R - a10L) + (a10R - a10L)) +
      (S0 a9R - S0 a9L) - (S1 e13R - S1 e13L) := by
  have hdE10 := (t2_10_elimination a10L a10R a6L a6R e10L e10R
                  (T2 a9L a8L a7) (T2 a9R a8R a7) h10L h10R hdA6).1
  have hr14 := (r14_round_diff_identity a10L a10R 0#32 0#32 0#32 0#32 0#32 0#32
                  e10L e10R e13L e13R e12L e12R e11L e11R k14 w14 w14 rfl).2.2
  change (roundE a10R e10R e13R e12R e11R k14 w14 -
          roundE a10L e10L e13L e12L e11L k14 w14) - (a10R - a10L) =
         (e10R - e10L) + (S1 e13R - S1 e13L) + (ch32 e13R e12R e11R - ch32 e13L e12L e11L) at hr14
  rw [← h14L, ← h14R, hdE10] at hr14
  unfold T2 at hr14
  have hrhs : (e14R - e14L) - (a10R - a10L) - (a10R - a10L) + (S0 a9R - S0 a9L) - (S1 e13R - S1 e13L) =
      (e14R - e14L) - ((a10R - a10L) + (a10R - a10L)) + (S0 a9R - S0 a9L) - (S1 e13R - S1 e13L) := by
    simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib, BitVec.add_assoc]
  rw [← hrhs, hr14]
  have ht2 : (S0 a9R + maj32 a9R a8R a7) - (S0 a9L + maj32 a9L a8L a7) =
      (S0 a9R - S0 a9L) + (maj32 a9R a8R a7 - maj32 a9L a8L a7) := by
    simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib,
               BitVec.add_assoc, bv32_add_left_comm]
  rw [ht2]
  rw [show (a10R - a10L) - ((S0 a9R - S0 a9L) + (maj32 a9R a8R a7 - maj32 a9L a8L a7)) +
            (S1 e13R - S1 e13L) + (ch32 e13R e12R e11R - ch32 e13L e12L e11L) -
            (a10R - a10L) + (S0 a9R - S0 a9L) - (S1 e13R - S1 e13L) =
            (ch32 e13R e12R e11R - ch32 e13L e12L e11L) - (maj32 a9R a8R a7 - maj32 a9L a8L a7) by
    generalize (a10R - a10L) = da
    generalize (S0 a9R - S0 a9L) = ds0
    generalize (maj32 a9R a8R a7 - maj32 a9L a8L a7) = dm
    generalize (S1 e13R - S1 e13L) = ds1
    generalize (ch32 e13R e12R e11R - ch32 e13L e12L e11L) = dc
    simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib]
    rw [show da + (-ds0 + -dm) + ds1 + dc + -da + ds0 + -ds1 =
          (da + -da) + (-ds0 + ds0) + (ds1 + -ds1) + (dc + -dm) by
        simp only [BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]]
    rw [bv32_add_neg, bv32_neg_add, bv32_add_neg,
        BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]]

/-- `CH18V20` exact soundness theorem: ANY real `dA[11]=dA[7]=dA[6]=dA[5]=dW[13]=dW[14]=dW[15]=0`
    trajectory satisfies ALL FIVE `CH18V20` equations (`T2[11]`, `T2[10]`, `R14`, `R13`, `R15`)
    using ONLY the 2 fresh 32-bit state variables `(e11L, e10L)`! -/
theorem ch18v20_sound
    (a11 a10L a10R a9L a9R a8L a8R a7 a6 a5
     e15L e15R e14L e14R e13L e13R e12L e12R e11L e11R e10L e10R e9L e9R
     k15 k14 k13 w15 w14 w13 : BitVec 32)
    (h11L : a11 - e11L = T2 a10L a9L a8L - a7)
    (h11R : a11 - e11R = T2 a10R a9R a8R - a7)
    (h10L : a10L - e10L = T2 a9L a8L a7 - a6)
    (h10R : a10R - e10R = T2 a9R a8R a7 - a6)
    (h9L  : a9L  - e9L  = T2 a8L a7 a6 - a5)
    (h9R  : a9R  - e9R  = T2 a8R a7 a6 - a5)
    (h15L : e15L = roundE a11 e11L e14L e13L e12L k15 w15)
    (h15R : e15R = roundE a11 e11R e14R e13R e12R k15 w15)
    (h14L : e14L = roundE a10L e10L e13L e12L e11L k14 w14)
    (h14R : e14R = roundE a10R e10R e13R e12R e11R k14 w14)
    (h13L : e13L = roundE a9L e9L e12L e11L e10L k13 w13)
    (h13R : e13R = roundE a9R e9R e12R e11R e10R k13 w13) :
    e11R + T2 a10R a9R a8R = e11L + T2 a10L a9L a8L ∧
    a7 + a11 = e11L + T2 a10L a9L a8L ∧
    e10R + a10L + T2 a9R a8R a7 = e10L + a10R + T2 a9L a8L a7 ∧
    a6 + a10L = e10L + T2 a9L a8L a7 ∧
    e14R + a10L + e10L + S1 e13L + ch32 e13L e12L e11L =
      e14L + a10R + e10R + S1 e13R + ch32 e13R e12R e11R ∧
    e13R + (a9L + a9L) + T2 a8R a7 a6 + S1 e12L + ch32 e12L e11L e10L =
      e13L + (a9R + a9R) + T2 a8L a7 a6 + S1 e12R + ch32 e12R e11R e10R ∧
    e15R + T2 a10R a9R a8R + S1 e14L + ch32 e14L e13L e12L =
      e15L + T2 a10L a9L a8L + S1 e14R + ch32 e14R e13R e12R := by
  have ht11 := t2_11_elimination a11 a11 a7 a7 e11L e11R (T2 a10L a9L a8L) (T2 a10R a9R a8R) h11L h11R rfl rfl
  have ht10 := t2_10_elimination a10L a10R a6 a6 e10L e10R (T2 a9L a8L a7) (T2 a9R a8R a7) h10L h10R rfl
  have ht9  := t2_10_elimination a9L a9R a5 a5 e9L e9R (T2 a8L a7 a6) (T2 a8R a7 a6) h9L h9R rfl
  have hde11 : e11R + T2 a10R a9R a8R = e11L + T2 a10L a9L a8L := by
    have h1 : e11R = (T2 a10L a9L a8L - T2 a10R a9R a8R) + e11L := bv32_eq_add_of_sub_eq ht11.1
    rw [h1, BitVec.sub_eq_add_neg,
        BitVec.add_assoc (T2 a10L a9L a8L + -T2 a10R a9R a8R) e11L (T2 a10R a9R a8R),
        BitVec.add_comm e11L (T2 a10R a9R a8R),
        ← BitVec.add_assoc (T2 a10L a9L a8L + -T2 a10R a9R a8R) (T2 a10R a9R a8R) e11L,
        BitVec.add_assoc (T2 a10L a9L a8L) (-T2 a10R a9R a8R) (T2 a10R a9R a8R),
        bv32_neg_add, BitVec.add_zero, BitVec.add_comm]
  have hde_gen : ∀ aL aR eL eR tL tR : BitVec 32,
      eR - eL = (aR - aL) - (tR - tL) → eR + aL + tR = eL + aR + tL := by
    intro aL aR eL eR tL tR h
    have h1 : eR = (aR - aL) - (tR - tL) + eL := bv32_eq_add_of_sub_eq h
    rw [h1]; simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib, BitVec.neg_neg]
    calc (aR + -aL) + (-tR + tL) + eL + aL + tR
        = ((aR + -aL) + aL) + ((-tR + tL) + tR) + eL := by
            simp only [BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]
      _ = aR + tL + eL := by
            rw [BitVec.add_assoc aR (-aL) aL, bv32_neg_add, BitVec.add_zero,
                BitVec.add_comm (-tR) tL, BitVec.add_assoc tL (-tR) tR,
                bv32_neg_add, BitVec.add_zero]
      _ = eL + aR + tL := by simp only [bv32_add_left_comm, BitVec.add_comm]
  have hax_gen : ∀ a e t x : BitVec 32, x = e + t - a → x + a = e + t := by
    intro a e t x h; rw [h, bv32_sub_cancel_add]
  have hde9 := hde_gen a9L a9R e9L e9R (T2 a8L a7 a6) (T2 a8R a7 a6) ht9.1
  refine ⟨hde11, hax_gen _ _ _ _ ht11.2, hde_gen _ _ _ _ _ _ ht10.1, hax_gen _ _ _ _ ht10.2, ?_, ?_, ?_⟩
  · rw [h14L, h14R]; dsimp [roundE, T1]
    simp only [bv32_add_left_comm, BitVec.add_comm]
  · rw [h13L, h13R]; dsimp [roundE, T1]
    calc (a9R + (e9R + S1 e12R + ch32 e12R e11R e10R + k13 + w13)) + (a9L + a9L) +
          T2 a8R a7 a6 + S1 e12L + ch32 e12L e11L e10L
        = (e9R + a9L + T2 a8R a7 a6) + a9R + a9L + S1 e12R + ch32 e12R e11R e10R +
          k13 + w13 + S1 e12L + ch32 e12L e11L e10L := by
            simp only [BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]
      _ = (e9L + a9R + T2 a8L a7 a6) + a9R + a9L + S1 e12R + ch32 e12R e11R e10R +
          k13 + w13 + S1 e12L + ch32 e12L e11L e10L := by rw [hde9]
      _ = (a9L + (e9L + S1 e12L + ch32 e12L e11L e10L + k13 + w13)) + (a9R + a9R) +
          T2 a8L a7 a6 + S1 e12R + ch32 e12R e11R e10R := by
            simp only [BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]
  · rw [h15L, h15R]; dsimp [roundE, T1]
    calc (a11 + (e11R + S1 e14R + ch32 e14R e13R e12R + k15 + w15)) +
          T2 a10R a9R a8R + S1 e14L + ch32 e14L e13L e12L
        = a11 + (e11R + T2 a10R a9R a8R) + S1 e14R + ch32 e14R e13R e12R +
          k15 + w15 + S1 e14L + ch32 e14L e13L e12L := by
            simp only [bv32_add_left_comm, BitVec.add_comm]
      _ = a11 + (e11L + T2 a10L a9L a8L) + S1 e14R + ch32 e14R e13R e12R +
          k15 + w15 + S1 e14L + ch32 e14L e13L e12L := by rw [hde11]
      _ = (a11 + (e11L + S1 e14L + ch32 e14L e13L e12L + k15 + w15)) +
          T2 a10L a9L a8L + S1 e14R + ch32 e14R e13R e12R := by
            simp only [bv32_add_left_comm, BitVec.add_comm]

/-! ## 4. Pure-Kernel Bit-Level Helpers & Headline Theorem 2 (Bit-0 Obstructions) -/

def bInt (b : Bool) : Int := if b then 1 else 0
def chBit (e f g : Bool) : Bool := if e then f else g
def majBit (a b c : Bool) : Bool := (a && b) ^^ (a && c) ^^ (b && c)

private theorem bv32_lsb0_add (a b : BitVec 32) :
    (a + b).getLsbD 0 = xor (a.getLsbD 0) (b.getLsbD 0) := by
  simp only [BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_zero]
  rw [Nat.mod_mod_of_dvd (a.toNat + b.toNat) (by decide : 2 ∣ 2 ^ 32)]
  cases Nat.mod_two_eq_zero_or_one a.toNat with
  | inl ha =>
    cases Nat.mod_two_eq_zero_or_one b.toNat with
    | inl hb => simp [ha, hb, Nat.add_mod]
    | inr hb => simp [ha, hb, Nat.add_mod]
  | inr ha =>
    cases Nat.mod_two_eq_zero_or_one b.toNat with
    | inl hb => simp [ha, hb, Nat.add_mod]
    | inr hb => simp [ha, hb, Nat.add_mod]

private theorem bv32_lsb0_sub (a b : BitVec 32) :
    (a - b).getLsbD 0 = xor (a.getLsbD 0) (b.getLsbD 0) := by
  have h := bv32_lsb0_add (a - b) b
  rw [bv32_sub_cancel_add] at h
  rw [h]
  cases (a - b).getLsbD 0 <;> cases b.getLsbD 0 <;> rfl

private theorem bv32_lsb0_ch32 (e f g : BitVec 32) :
    (ch32 e f g).getLsbD 0 = chBit (e.getLsbD 0) (f.getLsbD 0) (g.getLsbD 0) := by
  unfold ch32 chBit
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases e.getLsbD 0 <;> cases f.getLsbD 0 <;> cases g.getLsbD 0 <;> decide

private theorem bv32_lsb0_maj32 (a b c : BitVec 32) :
    (maj32 a b c).getLsbD 0 = majBit (a.getLsbD 0) (b.getLsbD 0) (c.getLsbD 0) := by
  unfold maj32 majBit
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]

private theorem H32_lsb0 : H32.getLsbD 0 = false := by decide

/-- Exact Bit-0 Parity Obstruction for `dCh(E13, E12, E11)`. -/
theorem r14_dch_bit0_obstruction
    (e13L e13R e12L e12R e11L dE11 rhs : BitVec 32)
    (hE13 : e13L.getLsbD 0 = e13R.getLsbD 0)
    (hBad : rhs.getLsbD 0 ≠
      if e13L.getLsbD 0 then xor (e12R.getLsbD 0) (e12L.getLsbD 0) else dE11.getLsbD 0) :
    ch32 e13R e12R (e11L + dE11) - ch32 e13L e12L e11L ≠ rhs := by
  intro heq; apply hBad
  rw [← heq, bv32_lsb0_sub, bv32_lsb0_ch32, bv32_lsb0_ch32, bv32_lsb0_add, ← hE13]
  unfold chBit
  cases e13L.getLsbD 0 <;> cases e12R.getLsbD 0 <;> cases e12L.getLsbD 0 <;>
    cases e11L.getLsbD 0 <;> cases dE11.getLsbD 0 <;> decide

/-- Exact Full-`R14` Bit-0 Parity Obstruction (kills ALL `e11L` and ALL `a7` simultaneously!). -/
theorem r14_full_bit0_obstruction
    (a9L a9R a8L a8R a7 e13L e13R e12L e12R e11L dE11 rhs10 : BitVec 32)
    (hA8 : a8R = a8L ^^^ H32)
    (hA9 : a9L.getLsbD 0 = a9R.getLsbD 0)
    (hE13 : e13L.getLsbD 0 = e13R.getLsbD 0)
    (hBad : rhs10.getLsbD 0 ≠
      if e13L.getLsbD 0 then xor (e12R.getLsbD 0) (e12L.getLsbD 0) else dE11.getLsbD 0) :
    (ch32 e13R e12R (e11L + dE11) - ch32 e13L e12L e11L) -
      (maj32 a9R a8R a7 - maj32 a9L a8L a7) ≠ rhs10 := by
  intro heq; apply hBad
  have ha8_0 : a8R.getLsbD 0 = a8L.getLsbD 0 := by
    rw [hA8, BitVec.getLsbD_xor, H32_lsb0, Bool.xor_false]
  rw [← heq, bv32_lsb0_sub, bv32_lsb0_sub, bv32_lsb0_sub,
      bv32_lsb0_ch32, bv32_lsb0_ch32, bv32_lsb0_maj32, bv32_lsb0_maj32,
      bv32_lsb0_add, ha8_0, ← hA9, ← hE13]
  unfold chBit majBit
  cases a9L.getLsbD 0 <;> cases a8L.getLsbD 0 <;> cases a7.getLsbD 0 <;>
    cases e13L.getLsbD 0 <;> cases e12R.getLsbD 0 <;> cases e12L.getLsbD 0 <;>
    cases e11L.getLsbD 0 <;> cases dE11.getLsbD 0 <;> decide

-- Clean low-recursion boolean-counter helpers (avoid deep nested foldl reduction!).
private def bitOf (n b : Nat) : Bool := (n >>> b) &&& 1 == 1

private def countRange (n : Nat) (p : Nat → Bool) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (if p k then acc + 1 else acc)
  go n 0

def dchBit0KillAt (m : Nat) : Bool :=
  let eL := bitOf m 0; let eR := bitOf m 1; let fL := bitOf m 2
  let fR := bitOf m 3; let dg := bitOf m 4; let rb := bitOf m 5
  !(xor (xor (chBit eR fR (xor false dg)) (chBit eL fL false)) rb == false ||
    xor (xor (chBit eR fR (xor true  dg)) (chBit eL fL true )) rb == false)

def r14FreeBit0KillAt (m : Nat) : Bool :=
  let eL := bitOf m 0; let eR := bitOf m 1; let fL := bitOf m 2
  let fR := bitOf m 3; let dg := bitOf m 4; let rb := bitOf m 5
  let a9L := bitOf m 6; let a9R := bitOf m 7; let a8 := bitOf m 8
  let ok (gL a7 : Bool) : Bool :=
    let dch := bInt (chBit eR fR (xor gL dg)) - bInt (chBit eL fL gL)
    let dmaj := bInt (majBit a9R a8 a7) - bInt (majBit a9L a8 a7)
    (dch - dmaj - bInt rb) % 2 == 0
  !(ok false false || ok false true || ok true false || ok true true)

def r14CoupledBit0KillAt (m : Nat) : Bool :=
  let eL := bitOf m 0; let eR := bitOf m 1; let fL := bitOf m 2
  let fR := bitOf m 3; let dg := bitOf m 4; let ka7 := bitOf m 5
  let rb := bitOf m 6; let a9L := bitOf m 7; let a9R := bitOf m 8; let a8 := bitOf m 9
  let ok (gL : Bool) : Bool :=
    let a7 := xor gL ka7
    let dch := bInt (chBit eR fR (xor gL dg)) - bInt (chBit eL fL gL)
    let dmaj := bInt (majBit a9R a8 a7) - bInt (majBit a9L a8 a7)
    (dch - dmaj - bInt rb) % 2 == 0
  !(ok false || ok true)

def r14EqLsbBit0KillAt (m : Nat) : Bool :=
  let e := bitOf m 0; let fL := bitOf m 1; let fR := bitOf m 2
  let dg := bitOf m 3; let rb := bitOf m 4; let a9 := bitOf m 5; let a8 := bitOf m 6
  let ok (gL a7 : Bool) : Bool :=
    let dch := bInt (chBit e fR (xor gL dg)) - bInt (chBit e fL gL)
    let dmaj := bInt (majBit a9 a8 a7) - bInt (majBit a9 a8 a7)
    (dch - dmaj - bInt rb) % 2 == 0
  !(ok false false || ok false true || ok true false || ok true true)

-- Sum in chunks of 64 so Lean kernel depth stays tiny (< 70).
private def countChunks (nChunks : Nat) (p : Nat → Bool) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | c + 1, acc => go c (acc + countRange 64 (fun i => p (c * 64 + i)))
  go nChunks 0

theorem dch_bit0_kill_count_eq_16_of_64 :
    countRange 64 dchBit0KillAt = 16 := by decide

theorem r14_free_bit0_kill_count_eq_64_of_512 :
    countChunks 8 r14FreeBit0KillAt = 64 := by decide

theorem r14_coupled_bit0_kill_count_eq_256_of_1024 :
    countChunks 16 r14CoupledBit0KillAt = 256 := by decide

theorem r14_eq_lsb_bit0_kill_count_eq_64_of_128 :
    countChunks 2 r14EqLsbBit0KillAt = 64 := by decide

/-! ## 5. Headline Theorem 3 — Minimal Carry-Interval Closures & Tightness -/

theorem dch_borrow_range_closed
    (bw : Int) (hbw : bw = 0 ∨ bw = 1) (cL cR rhs : Bool)
    (heven : (bInt cR - bInt cL - bInt rhs - bw) % 2 = 0) :
    let nbw := -((bInt cR - bInt cL - bInt rhs - bw) / 2)
    nbw = 0 ∨ nbw = 1 := by
  rcases hbw with rfl | rfl <;> cases cL <;> cases cR <;> cases rhs <;>
    simp [bInt] at heven ⊢

theorem r14_carry_range_closed
    (cin : Int) (hcin : -2 ≤ cin ∧ cin ≤ 1) (chL chR majL majR rhs : Bool)
    (heven : (cin + (bInt chR - bInt chL) - (bInt majR - bInt majL) - bInt rhs) % 2 = 0) :
    -2 ≤ (cin + (bInt chR - bInt chL) - (bInt majR - bInt majL) - bInt rhs) / 2 ∧
    (cin + (bInt chR - bInt chL) - (bInt majR - bInt majL) - bInt rhs) / 2 ≤ 1 := by
  cases chL <;> cases chR <;> cases majL <;> cases majR <;> cases rhs <;>
    simp only [bInt] at heven ⊢ <;> omega

/-- Strict tightness of `{-2, -1, 0, 1}`: both endpoints `-2` and `+1` are attained! -/
theorem r14_carry_range_tight :
    ((-2 : Int) + (bInt false - bInt true) - (bInt true - bInt false) - bInt false) / 2 = -2 ∧
    ((1 : Int) + (bInt true - bInt false) - (bInt false - bInt true) - bInt true) / 2 = 1 ∧
    ((-2 : Int) + (bInt false - bInt true) - (bInt true - bInt false) - bInt false) % 2 = 0 ∧
    ((1 : Int) + (bInt true - bInt false) - (bInt false - bInt true) - bInt true) % 2 = 0 := by
  decide

/-! ## 6. Exact 32-Bit Carry-DP Soundness (0 FN) & Coupled-to-Free Monotonicity -/

private theorem foldl_or_testBit {α : Type} (xs : List α) (f : α → Nat) (init idx : Nat) :
    (xs.foldl (fun acc x => acc ||| f x) init).testBit idx =
      (init.testBit idx || xs.any (fun x => (f x).testBit idx)) := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Bool.or_assoc]

private theorem testBit_one_shl (a b : Nat) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem mod_pow2_succ (x k : Nat) :
    x % 2 ^ (k + 1) = x % 2 ^ k + (if x.testBit k then 1 else 0) * 2 ^ k := by
  have h1 : x % 2 ^ (k + 1) = (x % 2 ^ (k + 1)) % 2 ^ k + (x % 2 ^ (k + 1)) / 2 ^ k * 2 ^ k := by
    have hm := Nat.mod_add_div (x % 2 ^ (k + 1)) (2 ^ k)
    rw [Nat.mul_comm (2 ^ k)] at hm
    exact hm.symm
  have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, by rw [Nat.pow_succ]⟩
  have hmod : (x % 2 ^ (k + 1)) % 2 ^ k = x % 2 ^ k := Nat.mod_mod_of_dvd x hdvd
  have hdiv : (x % 2 ^ (k + 1)) / 2 ^ k = (x / 2 ^ k) % 2 := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  have hbit : (x / 2 ^ k) % 2 = if x.testBit k then 1 else 0 := by
    have ht : x.testBit k = ((x / 2 ^ k) % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [ht]
    cases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with
    | inl h => simp [h]
    | inr h => simp [h]
  rw [h1, hmod, hdiv, hbit]

private theorem mod_pow2_succ_int (x k : Nat) :
    ((x % 2 ^ (k + 1) : Nat) : Int) =
      ((x % 2 ^ k : Nat) : Int) + bInt (x.testBit k) * ((2 ^ k : Nat) : Int) := by
  rw [mod_pow2_succ x k]
  cases x.testBit k <;> simp [bInt]

private theorem add_carry_step_exact (a b s k c : Nat) (hc : c = 0 ∨ c = 1)
    (hprev : a % 2 ^ k + b % 2 ^ k = s % 2 ^ k + c * 2 ^ k)
    (hmod : s % 2 ^ (k + 1) = (a + b) % 2 ^ (k + 1)) :
    let ab := if a.testBit k then 1 else 0
    let bb := if b.testBit k then 1 else 0
    let sb := if s.testBit k then 1 else 0
    (ab + bb + c) % 2 = sb ∧
    ((ab + bb + c) / 2 = 0 ∨ (ab + bb + c) / 2 = 1) ∧
    a % 2 ^ (k + 1) + b % 2 ^ (k + 1) =
      s % 2 ^ (k + 1) + ((ab + bb + c) / 2) * 2 ^ (k + 1) := by
  intro ab bb sb
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsum : a % 2 ^ (k + 1) + b % 2 ^ (k + 1) = s % 2 ^ k + (ab + bb + c) * 2 ^ k := by
    rw [mod_pow2_succ a k, mod_pow2_succ b k]
    calc (a % 2 ^ k + ab * 2 ^ k) + (b % 2 ^ k + bb * 2 ^ k)
        = (a % 2 ^ k + b % 2 ^ k) + (ab * 2 ^ k + bb * 2 ^ k) := by omega
      _ = (s % 2 ^ k + c * 2 ^ k) + (ab * 2 ^ k + bb * 2 ^ k) := by rw [hprev]
      _ = s % 2 ^ k + (ab + bb + c) * 2 ^ k := by
            rw [Nat.add_mul, Nat.add_mul]; omega
  have hs : s % 2 ^ (k + 1) = s % 2 ^ k + sb * 2 ^ k := mod_pow2_succ s k
  have hmod_eq : (a % 2 ^ (k + 1) + b % 2 ^ (k + 1)) % 2 ^ (k + 1) = s % 2 ^ (k + 1) := by
    rw [← Nat.add_mod, ← hmod]
  have hs_lt : s % 2 ^ k < 2 ^ k := Nat.mod_lt s hp
  have hsb_lt : sb < 2 := by dsimp [sb]; split <;> omega
  have hq : (ab + bb + c) % 2 = sb := by
    have h1 : s % 2 ^ k + (ab + bb + c) * 2 ^ k =
        (s % 2 ^ k + ((ab + bb + c) % 2) * 2 ^ k) + ((ab + bb + c) / 2) * 2 ^ (k + 1) := by
      have hm := Nat.mod_add_div (ab + bb + c) 2
      rw [hpow]
      calc s % 2 ^ k + (ab + bb + c) * 2 ^ k
          = s % 2 ^ k + ((ab + bb + c) % 2 + 2 * ((ab + bb + c) / 2)) * 2 ^ k := by rw [hm]
        _ = (s % 2 ^ k + ((ab + bb + c) % 2) * 2 ^ k) + ((ab + bb + c) / 2) * (2 * 2 ^ k) := by
            rw [Nat.add_mul, Nat.mul_comm 2 ((ab + bb + c) / 2), Nat.mul_assoc]; omega
    have h2 : s % 2 ^ k + ((ab + bb + c) % 2) * 2 ^ k < 2 ^ (k + 1) := by
      have hm : (ab + bb + c) % 2 ≤ 1 := by omega
      have hle : ((ab + bb + c) % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hm
      omega
    rw [hsum, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2, hs] at hmod_eq
    have heqm : ((ab + bb + c) % 2) * 2 ^ k = sb * 2 ^ k := by omega
    exact Nat.eq_of_mul_eq_mul_right hp heqm
  have hdiv_rng : (ab + bb + c) / 2 = 0 ∨ (ab + bb + c) / 2 = 1 := by
    have hab : ab ≤ 1 := by dsimp [ab]; split <;> omega
    have hbb : bb ≤ 1 := by dsimp [bb]; split <;> omega
    rcases hc with rfl | rfl <;> omega
  refine ⟨hq, hdiv_rng, ?_⟩
  rw [hsum, hs, ← hq, hpow]
  have hm := Nat.mod_add_div (ab + bb + c) 2
  calc s % 2 ^ k + (ab + bb + c) * 2 ^ k
      = s % 2 ^ k + ((ab + bb + c) % 2 + 2 * ((ab + bb + c) / 2)) * 2 ^ k := by rw [hm]
    _ = s % 2 ^ k + ((ab + bb + c) % 2) * 2 ^ k + ((ab + bb + c) / 2) * (2 * 2 ^ k) := by
        rw [Nat.add_mul, Nat.mul_comm 2 ((ab + bb + c) / 2), Nat.mul_assoc]; omega

private theorem bv32_testBit_eq_lsb (x : BitVec 32) (k : Nat) :
    x.toNat.testBit k = x.getLsbD k := rfl

private theorem ch32_testBit (e f g : BitVec 32) (k : Nat) (hk : k < 32) :
    (ch32 e f g).toNat.testBit k = chBit (e.toNat.testBit k) (f.toNat.testBit k) (g.toNat.testBit k) := by
  rw [bv32_testBit_eq_lsb]; unfold ch32 chBit
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not]
  simp only [hk, decide_true, Bool.true_and, ← bv32_testBit_eq_lsb]
  cases e.toNat.testBit k <;> cases f.toNat.testBit k <;> cases g.toNat.testBit k <;> rfl

private theorem maj32_testBit (a b c : BitVec 32) (k : Nat) (_hk : k < 32) :
    (maj32 a b c).toNat.testBit k = majBit (a.toNat.testBit k) (b.toNat.testBit k) (c.toNat.testBit k) := by
  rw [bv32_testBit_eq_lsb]; unfold maj32 majBit
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and]
  simp only [← bv32_testBit_eq_lsb]

private theorem bv32_eq_add_mod (a b s : BitVec 32) (h : a + b = s) (k : Nat) (hk : k ≤ 32) :
    s.toNat % 2 ^ k = (a.toNat + b.toNat) % 2 ^ k := by
  rw [← h, BitVec.toNat_add]
  exact Nat.mod_mod_of_dvd (a.toNat + b.toNat) (Nat.pow_dvd_pow 2 hk)

private theorem bv32_r14_int_mod_pow2
    (chL chR majL majR rhs10 : BitVec 32)
    (heq : chR - chL - (majR - majL) = rhs10) (k : Nat) (hk : k ≤ 32) :
    ∃ c : Int, -2 ≤ c ∧ c ≤ 1 ∧
      ((chR.toNat % 2 ^ k : Nat) : Int) - ((chL.toNat % 2 ^ k : Nat) : Int) -
        (((majR.toNat % 2 ^ k : Nat) : Int) - ((majL.toNat % 2 ^ k : Nat) : Int)) -
        ((rhs10.toNat % 2 ^ k : Nat) : Int) = c * ((2 ^ k : Nat) : Int) := by
  have hadd : chR + majL = chL + majR + rhs10 := by
    rw [← heq]
    have h1 : chR - chL - (majR - majL) = (chR + majL) - (chL + majR) := by
      simp only [BitVec.sub_eq_add_neg, bv32_neg_add_distrib, BitVec.neg_neg,
                 BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]
    rw [h1, BitVec.add_comm (chL + majR) ((chR + majL) - (chL + majR)),
        bv32_sub_cancel_add]
  have hmod : (chR.toNat + majL.toNat) % 2 ^ k = (chL.toNat + majR.toNat + rhs10.toNat) % 2 ^ k := by
    have h1 := congrArg BitVec.toNat hadd
    simp only [BitVec.toNat_add] at h1
    have h2 : (chR.toNat + majL.toNat) % 2 ^ 32 % 2 ^ k =
        ((chL.toNat + majR.toNat) % 2 ^ 32 + rhs10.toNat) % 2 ^ 32 % 2 ^ k := by rw [h1]
    have hd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
    rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd] at h2
    rw [h2, Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]
  let p := 2 ^ k
  have hp : 0 < p := Nat.two_pow_pos k
  let a := chR.toNat % p
  let b := majL.toNat % p
  let c1 := chL.toNat % p
  let c2 := majR.toNat % p
  let c3 := rhs10.toNat % p
  have ha : a < p := Nat.mod_lt _ hp
  have hb : b < p := Nat.mod_lt _ hp
  have hc1 : c1 < p := Nat.mod_lt _ hp
  have hc2 : c2 < p := Nat.mod_lt _ hp
  have hc3 : c3 < p := Nat.mod_lt _ hp
  have hm2 : (a + b) % p = (c1 + c2 + c3) % p := by
    have h1 : (chR.toNat + majL.toNat) % p = (a + b) % p := by
      dsimp [a, b]; rw [Nat.add_mod]
    have h2 : (chL.toNat + majR.toNat + rhs10.toNat) % p = (c1 + c2 + c3) % p := by
      dsimp [c1, c2, c3]
      calc (chL.toNat + majR.toNat + rhs10.toNat) % p
          = ((chL.toNat + majR.toNat) % p + rhs10.toNat % p) % p := Nat.add_mod _ _ _
        _ = ((chL.toNat % p + majR.toNat % p) % p + (rhs10.toNat % p) % p) % p := by
              rw [Nat.add_mod chL.toNat majR.toNat, Nat.mod_mod]
        _ = ((chL.toNat % p + majR.toNat % p) + rhs10.toNat % p) % p := by
              rw [← Nat.add_mod]
    rw [← h1, ← h2]; exact hmod
  have hdiv1 := Nat.mod_add_div (a + b) p
  have hdiv2 := Nat.mod_add_div (c1 + c2 + c3) p
  let q : Int := ((a + b) / p : Nat) - ((c1 + c2 + c3) / p : Nat)
  have hdiff : (a : Int) - c1 - ((c2 : Int) - b) - c3 = q * (p : Int) := by
    have hd1 : ((a + b : Nat) : Int) = (((a + b) % p : Nat) : Int) + (p : Int) * (((a + b) / p : Nat) : Int) := by
      exact_mod_cast hdiv1.symm
    have hd2 : ((c1 + c2 + c3 : Nat) : Int) = (((c1 + c2 + c3) % p : Nat) : Int) + (p : Int) * (((c1 + c2 + c3) / p : Nat) : Int) := by
      exact_mod_cast hdiv2.symm
    rw [hm2] at hd1
    have hmul : q * (p : Int) = (p : Int) * (((a + b) / p : Nat) : Int) - (p : Int) * (((c1 + c2 + c3) / p : Nat) : Int) := by
      dsimp [q]; rw [Int.sub_mul, Int.mul_comm _ (p : Int), Int.mul_comm _ (p : Int)]
    rw [hmul]; omega
  have hpi : (0 : Int) < (p : Int) := Int.natCast_pos.mpr hp
  have hlo : -2 ≤ q := by
    have hltp : (-3 : Int) * (p : Int) < q * (p : Int) := by rw [← hdiff]; omega
    have hlt : (-3 : Int) < q := Int.lt_of_mul_lt_mul_right hltp (Int.le_of_lt hpi)
    omega
  have hhi : q ≤ 1 := by
    have hltp : q * (p : Int) < (2 : Int) * (p : Int) := by rw [← hdiff]; omega
    have hlt : q < (2 : Int) := Int.lt_of_mul_lt_mul_right hltp (Int.le_of_lt hpi)
    omega
  exact ⟨q, hlo, hhi, hdiff⟩

/-! ### 6A. Exact 16-State Coupled `(c_e11, c_a7, c_r14)` Carry-DP (matches `s2_det16_step`) -/

def idx16 (ce ca : Nat) (cr : Int) : Nat := ce * 8 + ca * 4 + (cr + 2).toNat

def r14CoupledCell (mask ce ca : Nat) (cr : Int) (e11l : Bool)
    (dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b : Bool) : Nat :=
  if !mask.testBit (idx16 ce ca cr) then 0
  else
    let se := (if e11l then 1 else 0) + (if dE11b then 1 else 0) + ce
    let sa := (if e11l then 1 else 0) + (if ka7b then 1 else 0) + ca
    let dch := bInt (chBit e13r e12r (decide (se % 2 = 1))) - bInt (chBit e13l e12l e11l)
    let dmaj := bInt (majBit a9r a8r (decide (sa % 2 = 1))) - bInt (majBit a9l a8l (decide (sa % 2 = 1)))
    let tot := cr + dch - dmaj - bInt rhs10b
    if tot % 2 = 0 then
      let ncr := tot / 2
      if -2 ≤ ncr ∧ ncr ≤ 1 then 1 <<< idx16 (se / 2) (sa / 2) ncr else 0
    else 0

def r14CoupledStep (mask : Nat)
    (dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b : Bool) : Nat :=
  if mask = 0 then 0 else
  [0, 1].foldl (fun acc ce => acc |||
    [0, 1].foldl (fun acc ca => acc |||
      [-2, -1, 0, 1].foldl (fun acc cr => acc |||
        [false, true].foldl (fun acc e11l => acc |||
          r14CoupledCell mask ce ca cr e11l dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b)
        0) 0) 0) 0

def r14CoupledRun (k : Nat) (e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 : BitVec 32) : Nat :=
  (List.range k).foldl (fun m b =>
    r14CoupledStep m
      (dE11.toNat.testBit b) (kA7.toNat.testBit b)
      (e13L.toNat.testBit b) (e12L.toNat.testBit b)
      (e13R.toNat.testBit b) (e12R.toNat.testBit b)
      (a9L.toNat.testBit b)  (a8L.toNat.testBit b)
      (a9R.toNat.testBit b)  (a8R.toNat.testBit b)
      (rhs10.toNat.testBit b)) (1 <<< idx16 0 0 0)

def r14CoupledDP (e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 : BitVec 32) : Bool :=
  r14CoupledRun 32 e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 != 0

private theorem r14CoupledStep_zero
    (dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b : Bool) :
    r14CoupledStep 0 dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b = 0 := rfl

private theorem r14CoupledStep_testBit_iff (mask idx : Nat)
    (dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b : Bool) :
    (r14CoupledStep mask dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b).testBit idx = true ↔
      ∃ ce ∈ ([0, 1] : List Nat), ∃ ca ∈ ([0, 1] : List Nat),
        ∃ cr ∈ ([-2, -1, 0, 1] : List Int), ∃ e11l ∈ ([false, true] : List Bool),
          (r14CoupledCell mask ce ca cr e11l dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b).testBit idx = true := by
  unfold r14CoupledStep
  by_cases hm : mask = 0
  · simp [hm, r14CoupledCell, Nat.zero_testBit]
  · simp only [hm, ite_false, foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]

/-- **Headline Theorem 3A (0-FN Soundness of 16-State Coupled-`A7` `R14` Carry-DP).** -/
theorem r14_coupled16_dp_sound
    (e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 e11L : BitVec 32)
    (hsat : ch32 e13R e12R (e11L + dE11) - ch32 e13L e12L e11L -
      (maj32 a9R a8R (e11L + kA7) - maj32 a9L a8L (e11L + kA7)) = rhs10) :
    r14CoupledDP e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 = true := by
  let e11R := e11L + dE11
  let a7 := e11L + kA7
  let chL := ch32 e13L e12L e11L
  let chR := ch32 e13R e12R e11R
  let mjL := maj32 a9L a8L a7
  let mjR := maj32 a9R a8R a7
  have hinv : ∀ k, k ≤ 32 →
      ∃ ce ca : Nat, ∃ cr : Int,
        (ce = 0 ∨ ce = 1) ∧ (ca = 0 ∨ ca = 1) ∧ (-2 ≤ cr ∧ cr ≤ 1) ∧
        e11L.toNat % 2 ^ k + dE11.toNat % 2 ^ k = e11R.toNat % 2 ^ k + ce * 2 ^ k ∧
        e11L.toNat % 2 ^ k + kA7.toNat % 2 ^ k = a7.toNat % 2 ^ k + ca * 2 ^ k ∧
        ((chR.toNat % 2 ^ k : Nat) : Int) - ((chL.toNat % 2 ^ k : Nat) : Int) -
          (((mjR.toNat % 2 ^ k : Nat) : Int) - ((mjL.toNat % 2 ^ k : Nat) : Int)) -
          ((rhs10.toNat % 2 ^ k : Nat) : Int) = cr * ((2 ^ k : Nat) : Int) ∧
        (r14CoupledRun k e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10).testBit
          (idx16 ce ca cr) = true := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, 0, 0, Or.inl rfl, Or.inl rfl, ⟨by decide, by decide⟩,
             by simp [Nat.mod_one], by simp [Nat.mod_one], by simp [Nat.mod_one],
             by simp [r14CoupledRun]⟩
    | succ k ih =>
      intro hk1
      have hk : k < 32 := Nat.lt_of_succ_le hk1
      rcases ih (Nat.le_of_lt hk) with ⟨ce, ca, cr, hce, hca, hcr, he11, ha7, hrel, hbit⟩
      have hse := add_carry_step_exact e11L.toNat dE11.toNat e11R.toNat k ce hce he11
        (bv32_eq_add_mod e11L dE11 e11R rfl (k + 1) hk1)
      have hsa := add_carry_step_exact e11L.toNat kA7.toNat a7.toNat k ca hca ha7
        (bv32_eq_add_mod e11L kA7 a7 rfl (k + 1) hk1)
      rcases bv32_r14_int_mod_pow2 chL chR mjL mjR rhs10 hsat (k + 1) hk1 with ⟨cr', hlo', hhi', hrel'⟩
      have hpow_int : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
        rw [Nat.pow_succ]; omega
      have hstep_eq :
          (cr + (bInt (chR.toNat.testBit k) - bInt (chL.toNat.testBit k)) -
            (bInt (mjR.toNat.testBit k) - bInt (mjL.toNat.testBit k)) -
            bInt (rhs10.toNat.testBit k)) = 2 * cr' := by
        have hp_pos : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
        have hs := hrel'
        rw [mod_pow2_succ_int chR.toNat k, mod_pow2_succ_int chL.toNat k,
            mod_pow2_succ_int mjR.toNat k, mod_pow2_succ_int mjL.toNat k,
            mod_pow2_succ_int rhs10.toNat k, hpow_int] at hs
        have hmul :
            (cr + (bInt (chR.toNat.testBit k) - bInt (chL.toNat.testBit k)) -
              (bInt (mjR.toNat.testBit k) - bInt (mjL.toNat.testBit k)) -
              bInt (rhs10.toNat.testBit k)) * ((2 ^ k : Nat) : Int) =
            (2 * cr') * ((2 ^ k : Nat) : Int) := by
          have hlin :
              (cr + (bInt (chR.toNat.testBit k) - bInt (chL.toNat.testBit k)) -
                (bInt (mjR.toNat.testBit k) - bInt (mjL.toNat.testBit k)) -
                bInt (rhs10.toNat.testBit k)) * ((2 ^ k : Nat) : Int) =
              cr * ((2 ^ k : Nat) : Int) +
                (bInt (chR.toNat.testBit k) * ((2 ^ k : Nat) : Int) -
                 bInt (chL.toNat.testBit k) * ((2 ^ k : Nat) : Int) -
                 (bInt (mjR.toNat.testBit k) * ((2 ^ k : Nat) : Int) -
                  bInt (mjL.toNat.testBit k) * ((2 ^ k : Nat) : Int)) -
                 bInt (rhs10.toNat.testBit k) * ((2 ^ k : Nat) : Int)) := by
            simp only [Int.add_mul, Int.sub_mul]
            omega
          rw [hlin, ← hrel]
          have hr : cr' * (2 * ((2 ^ k : Nat) : Int)) = (2 * cr') * ((2 ^ k : Nat) : Int) := by
            rw [Int.mul_comm cr' (2 * _), Int.mul_assoc, Int.mul_comm ((2 ^ k : Nat) : Int) cr', ← Int.mul_assoc]
          rw [← hr, ← hs]
          omega
        exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hp_pos) hmul
      have hchL_b := ch32_testBit e13L e12L e11L k hk
      have hchR_b := ch32_testBit e13R e12R e11R k hk
      have hmjL_b := maj32_testBit a9L a8L a7 k hk
      have hmjR_b := maj32_testBit a9R a8R a7 k hk
      have he11R_b : e11R.toNat.testBit k =
          decide (((if e11L.toNat.testBit k then 1 else 0) + (if dE11.toNat.testBit k then 1 else 0) + ce) % 2 = 1) := by
        have hq := hse.1
        cases ht : e11R.toNat.testBit k <;> simp [ht] at hq <;> simp [hq]
      have ha7_b : a7.toNat.testBit k =
          decide (((if e11L.toNat.testBit k then 1 else 0) + (if kA7.toNat.testBit k then 1 else 0) + ca) % 2 = 1) := by
        have hq := hsa.1
        cases ht : a7.toNat.testBit k <;> simp [ht] at hq <;> simp [hq]
      let nce := ((if e11L.toNat.testBit k then 1 else 0) + (if dE11.toNat.testBit k then 1 else 0) + ce) / 2
      let nca := ((if e11L.toNat.testBit k then 1 else 0) + (if kA7.toNat.testBit k then 1 else 0) + ca) / 2
      refine ⟨nce, nca, cr', hse.2.1, hsa.2.1, ⟨hlo', hhi'⟩, hse.2.2, hsa.2.2, hrel', ?_⟩
      unfold r14CoupledRun at hbit ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [r14CoupledStep_testBit_iff]
      refine ⟨ce, by rcases hce with rfl | rfl <;> simp,
              ca, by rcases hca with rfl | rfl <;> simp,
              cr, by
                have hcases : cr = -2 ∨ cr = -1 ∨ cr = 0 ∨ cr = 1 := by omega
                rcases hcases with rfl | rfl | rfl | rfl <;> simp,
              e11L.toNat.testBit k, by cases e11L.toNat.testBit k <;> simp, ?_⟩
      unfold r14CoupledCell
      have hhe : (cr + (bInt (chBit (e13R.toNat.testBit k) (e12R.toNat.testBit k)
                    (decide (((if e11L.toNat.testBit k then 1 else 0) + (if dE11.toNat.testBit k then 1 else 0) + ce) % 2 = 1)))
                  - bInt (chBit (e13L.toNat.testBit k) (e12L.toNat.testBit k) (e11L.toNat.testBit k)))
                  - (bInt (majBit (a9R.toNat.testBit k) (a8R.toNat.testBit k)
                    (decide (((if e11L.toNat.testBit k then 1 else 0) + (if kA7.toNat.testBit k then 1 else 0) + ca) % 2 = 1)))
                  - bInt (majBit (a9L.toNat.testBit k) (a8L.toNat.testBit k)
                    (decide (((if e11L.toNat.testBit k then 1 else 0) + (if kA7.toNat.testBit k then 1 else 0) + ca) % 2 = 1))))
                  - bInt (rhs10.toNat.testBit k)) = 2 * cr' := by
        rw [← he11R_b, ← ha7_b, ← hchR_b, ← hchL_b, ← hmjR_b, ← hmjL_b, hstep_eq]
      simp only [hbit, Bool.not_true, Bool.false_eq_true, ite_false]
      have hdiv : (2 * cr') / 2 = cr' := by omega
      have hmod2 : (2 * cr') % 2 = 0 := by omega
      simp only [hhe, hmod2, ite_true, hdiv, hlo', hhi', and_self, testBit_one_shl, decide_eq_true_eq]
      rfl
  rcases hinv 32 (Nat.le_refl 32) with ⟨ce, ca, cr, _, _, _, _, _, _, hbit⟩
  unfold r14CoupledDP
  cases hnz : (r14CoupledRun 32 e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 != 0) with
  | true => rfl
  | false =>
    have hz : r14CoupledRun 32 e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 = 0 := by
      simpa using hnz
    rw [hz, Nat.zero_testBit] at hbit
    contradiction

/-! ### 6B. Exact 8-State Free-`A7` `(c_e11, c_r14)` Carry-DP & Monotonicity -/

def idx8 (ce : Nat) (cr : Int) : Nat := ce * 4 + (cr + 2).toNat

def r14FreeCell (mask ce : Nat) (cr : Int) (e11l a7b : Bool)
    (dE11b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b : Bool) : Nat :=
  if !mask.testBit (idx8 ce cr) then 0
  else
    let se := (if e11l then 1 else 0) + (if dE11b then 1 else 0) + ce
    let dch := bInt (chBit e13r e12r (decide (se % 2 = 1))) - bInt (chBit e13l e12l e11l)
    let dmaj := bInt (majBit a9r a8r a7b) - bInt (majBit a9l a8l a7b)
    let tot := cr + dch - dmaj - bInt rhs10b
    if tot % 2 = 0 then
      let ncr := tot / 2
      if -2 ≤ ncr ∧ ncr ≤ 1 then 1 <<< idx8 (se / 2) ncr else 0
    else 0

def r14FreeStep (mask : Nat)
    (dE11b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b : Bool) : Nat :=
  if mask = 0 then 0 else
  [0, 1].foldl (fun acc ce => acc |||
    [-2, -1, 0, 1].foldl (fun acc cr => acc |||
      [false, true].foldl (fun acc e11l => acc |||
        [false, true].foldl (fun acc a7b => acc |||
          r14FreeCell mask ce cr e11l a7b dE11b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b)
        0) 0) 0) 0

def r14FreeRun (k : Nat) (e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 : BitVec 32) : Nat :=
  (List.range k).foldl (fun m b =>
    r14FreeStep m
      (dE11.toNat.testBit b)
      (e13L.toNat.testBit b) (e12L.toNat.testBit b)
      (e13R.toNat.testBit b) (e12R.toNat.testBit b)
      (a9L.toNat.testBit b)  (a8L.toNat.testBit b)
      (a9R.toNat.testBit b)  (a8R.toNat.testBit b)
      (rhs10.toNat.testBit b)) (1 <<< idx8 0 0)

def r14FreeDP (e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 : BitVec 32) : Bool :=
  r14FreeRun 32 e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 != 0

private theorem r14FreeStep_testBit_iff (mask idx : Nat)
    (dE11b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b : Bool) :
    (r14FreeStep mask dE11b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b).testBit idx = true ↔
      ∃ ce ∈ ([0, 1] : List Nat), ∃ cr ∈ ([-2, -1, 0, 1] : List Int),
        ∃ e11l ∈ ([false, true] : List Bool), ∃ a7b ∈ ([false, true] : List Bool),
          (r14FreeCell mask ce cr e11l a7b dE11b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b).testBit idx = true := by
  unfold r14FreeStep
  by_cases hm : mask = 0
  · simp [hm, r14FreeCell, Nat.zero_testBit]
  · simp only [hm, ite_false, foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]

/-- **Headline Theorem 3B (Exact Monotonicity `Coupled-16 ⇒ Free-8`).** -/
theorem r14_coupled16_imp_free8
    (e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 : BitVec 32)
    (h : r14CoupledDP e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 = true) :
    r14FreeDP e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 = true := by
  have hidx16_inj : ∀ ce1 ce2 ca1 ca2 : Nat, ∀ cr1 cr2 : Int,
      (ce1 = 0 ∨ ce1 = 1) → (ce2 = 0 ∨ ce2 = 1) →
      (ca1 = 0 ∨ ca1 = 1) → (ca2 = 0 ∨ ca2 = 1) →
      (-2 ≤ cr1 ∧ cr1 ≤ 1) → (-2 ≤ cr2 ∧ cr2 ≤ 1) →
      idx16 ce1 ca1 cr1 = idx16 ce2 ca2 cr2 →
      ce1 = ce2 ∧ ca1 = ca2 ∧ cr1 = cr2 := by
    intro ce1 ce2 ca1 ca2 cr1 cr2 hce1 hce2 hca1 hca2 hcr1 hcr2 heq
    unfold idx16 at heq
    rcases hce1 with rfl | rfl <;> rcases hce2 with rfl | rfl <;>
      rcases hca1 with rfl | rfl <;> rcases hca2 with rfl | rfl <;> omega
  have hcell_iff : ∀ (mask ce ca : Nat) (cr : Int) (e11l : Bool)
      (dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b : Bool) (idx : Nat),
      (r14CoupledCell mask ce ca cr e11l dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b).testBit idx = true ↔
      mask.testBit (idx16 ce ca cr) = true ∧
      let se := (if e11l then 1 else 0) + (if dE11b then 1 else 0) + ce
      let sa := (if e11l then 1 else 0) + (if ka7b then 1 else 0) + ca
      let tot := cr + (bInt (chBit e13r e12r (decide (se % 2 = 1))) - bInt (chBit e13l e12l e11l))
                    - (bInt (majBit a9r a8r (decide (sa % 2 = 1))) - bInt (majBit a9l a8l (decide (sa % 2 = 1))))
                    - bInt rhs10b
      tot % 2 = 0 ∧ (-2 ≤ tot / 2 ∧ tot / 2 ≤ 1) ∧ idx = idx16 (se / 2) (sa / 2) (tot / 2) := by
    intro mask ce ca cr e11l dE11b ka7b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b idx
    unfold r14CoupledCell
    cases hm : mask.testBit (idx16 ce ca cr) with
    | false => simp [Nat.zero_testBit]
    | true =>
      dsimp only
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and]
      generalize (cr + (bInt (chBit e13r e12r (decide (((if e11l then 1 else 0) + (if dE11b then 1 else 0) + ce) % 2 = 1))) - bInt (chBit e13l e12l e11l))
                    - (bInt (majBit a9r a8r (decide (((if e11l then 1 else 0) + (if ka7b then 1 else 0) + ca) % 2 = 1))) - bInt (majBit a9l a8l (decide (((if e11l then 1 else 0) + (if ka7b then 1 else 0) + ca) % 2 = 1))))
                    - bInt rhs10b) = tot
      by_cases hev : tot % 2 = 0
      · simp only [hev, ite_true, true_and]
        by_cases hrng : -2 ≤ tot / 2 ∧ tot / 2 ≤ 1
        · simp only [hrng, ite_true, true_and, testBit_one_shl, decide_eq_true_eq]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        · simp [hrng]
      · simp [hev]
  have hfcell_iff : ∀ (mask ce : Nat) (cr : Int) (e11l a7b : Bool)
      (dE11b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b : Bool) (idx : Nat),
      (r14FreeCell mask ce cr e11l a7b dE11b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b).testBit idx = true ↔
      mask.testBit (idx8 ce cr) = true ∧
      let se := (if e11l then 1 else 0) + (if dE11b then 1 else 0) + ce
      let tot := cr + (bInt (chBit e13r e12r (decide (se % 2 = 1))) - bInt (chBit e13l e12l e11l))
                    - (bInt (majBit a9r a8r a7b) - bInt (majBit a9l a8l a7b))
                    - bInt rhs10b
      tot % 2 = 0 ∧ (-2 ≤ tot / 2 ∧ tot / 2 ≤ 1) ∧ idx = idx8 (se / 2) (tot / 2) := by
    intro mask ce cr e11l a7b dE11b e13l e12l e13r e12r a9l a8l a9r a8r rhs10b idx
    unfold r14FreeCell
    cases hm : mask.testBit (idx8 ce cr) with
    | false => simp [Nat.zero_testBit]
    | true =>
      dsimp only
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and]
      generalize (cr + (bInt (chBit e13r e12r (decide (((if e11l then 1 else 0) + (if dE11b then 1 else 0) + ce) % 2 = 1))) - bInt (chBit e13l e12l e11l))
                    - (bInt (majBit a9r a8r a7b) - bInt (majBit a9l a8l a7b))
                    - bInt rhs10b) = tot
      by_cases hev : tot % 2 = 0
      · simp only [hev, ite_true, true_and]
        by_cases hrng : -2 ≤ tot / 2 ∧ tot / 2 ≤ 1
        · simp only [hrng, ite_true, true_and, testBit_one_shl, decide_eq_true_eq]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        · simp [hrng]
      · simp [hev]
  have hproj : ∀ k, ∀ ce ∈ ([0, 1] : List Nat), ∀ ca ∈ ([0, 1] : List Nat), ∀ cr ∈ ([-2, -1, 0, 1] : List Int),
      (r14CoupledRun k e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10).testBit (idx16 ce ca cr) = true →
      (r14FreeRun k e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10).testBit (idx8 ce cr) = true := by
    intro k
    induction k with
    | zero =>
      intro ce hce ca hca cr hcr hb
      simp only [r14CoupledRun, List.range_zero, List.foldl_nil, testBit_one_shl, decide_eq_true_eq] at hb
      have hinj := hidx16_inj 0 ce 0 ca 0 cr (Or.inl rfl) (by simpa using hce)
        (Or.inl rfl) (by simpa using hca) ⟨by decide, by decide⟩
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr; rcases hcr with rfl | rfl | rfl | rfl <;> decide) hb
      rw [← hinj.1, ← hinj.2.2]
      simp only [r14FreeRun, List.range_zero, List.foldl_nil, testBit_one_shl, decide_true]
    | succ k ih =>
      intro ce' hce' ca' hca' cr' hcr' hb
      unfold r14CoupledRun at hb
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, r14CoupledStep_testBit_iff] at hb
      rcases hb with ⟨ce, hce, ca, hca, cr, hcr, e11l, he11l, hcell⟩
      rw [hcell_iff] at hcell
      rcases hcell with ⟨hm_c, hev, hrng, hidx_eq⟩
      have hm_f := ih ce hce ca hca cr hcr hm_c
      let se := (if e11l then 1 else 0) + (if dE11.toNat.testBit k then 1 else 0) + ce
      let sa := (if e11l then 1 else 0) + (if kA7.toNat.testBit k then 1 else 0) + ca
      have hnce_ok : se / 2 = 0 ∨ se / 2 = 1 := by
        dsimp [se]; rcases (by simpa using hce : ce = 0 ∨ ce = 1) with rfl | rfl <;>
          cases e11l <;> cases dE11.toNat.testBit k <;> decide
      have hnca_ok : sa / 2 = 0 ∨ sa / 2 = 1 := by
        dsimp [sa]; rcases (by simpa using hca : ca = 0 ∨ ca = 1) with rfl | rfl <;>
          cases e11l <;> cases kA7.toNat.testBit k <;> decide
      have hcr'_ok : -2 ≤ cr' ∧ cr' ≤ 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr'; rcases hcr' with rfl | rfl | rfl | rfl <;> decide
      have hinj := hidx16_inj ce' (se / 2) ca' (sa / 2) cr' _
        (by simpa using hce') hnce_ok (by simpa using hca') hnca_ok hcr'_ok hrng hidx_eq
      unfold r14FreeRun
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, r14FreeStep_testBit_iff]
      refine ⟨ce, hce, cr, hcr, e11l, he11l, decide (sa % 2 = 1), by cases decide (sa % 2 = 1) <;> simp, ?_⟩
      rw [hfcell_iff]
      exact ⟨hm_f, hev, hrng, by rw [hinj.1, hinj.2.2]⟩
  have hbound : ∀ k, ∀ idx,
      (r14CoupledRun k e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10).testBit idx = true →
      ∃ ce ∈ ([0, 1] : List Nat), ∃ ca ∈ ([0, 1] : List Nat), ∃ cr ∈ ([-2, -1, 0, 1] : List Int),
        idx = idx16 ce ca cr := by
    intro k
    cases k with
    | zero =>
      intro idx hb
      simp only [r14CoupledRun, List.range_zero, List.foldl_nil, testBit_one_shl, decide_eq_true_eq] at hb
      exact ⟨0, by simp, 0, by simp, 0, by simp, hb.symm⟩
    | succ k =>
      intro idx hb
      unfold r14CoupledRun at hb
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, r14CoupledStep_testBit_iff] at hb
      rcases hb with ⟨ce, hce, ca, hca, cr, hcr, e11l, _, hcell⟩
      rw [hcell_iff] at hcell
      rcases hcell with ⟨_, _, hrng, hidx_eq⟩
      have hnce : ((if e11l then 1 else 0) + (if dE11.toNat.testBit k then 1 else 0) + ce) / 2 ∈ ([0, 1] : List Nat) := by
        rcases (by simpa using hce : ce = 0 ∨ ce = 1) with rfl | rfl <;>
          cases e11l <;> cases dE11.toNat.testBit k <;> decide
      have hnca : ((if e11l then 1 else 0) + (if kA7.toNat.testBit k then 1 else 0) + ca) / 2 ∈ ([0, 1] : List Nat) := by
        rcases (by simpa using hca : ca = 0 ∨ ca = 1) with rfl | rfl <;>
          cases e11l <;> cases kA7.toNat.testBit k <;> decide
      have hmem_int : ∀ x : Int, -2 ≤ x ∧ x ≤ 1 → x ∈ ([-2, -1, 0, 1] : List Int) := by
        intro x hx
        have hcases : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> simp
      exact ⟨_, hnce, _, hnca, _, hmem_int _ hrng, hidx_eq⟩
  unfold r14CoupledDP at h
  have hne : r14CoupledRun 32 e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 ≠ 0 := by
    simpa using h
  have hex_bit : ∃ idx, (r14CoupledRun 32 e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10).testBit idx = true := by
    apply Classical.byContradiction
    intro hnone
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.zero_testBit]
    cases ht : (r14CoupledRun 32 e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10).testBit i with
    | false => rfl
    | true => exact False.elim (hnone ⟨i, ht⟩)
  rcases hex_bit with ⟨idx, hidx⟩
  rcases hbound 32 idx hidx with ⟨ce, hce, ca, hca, cr, hcr, rfl⟩
  have hfree_bit := hproj 32 ce hce ca hca cr hcr hidx
  unfold r14FreeDP
  cases hnz : (r14FreeRun 32 e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 != 0) with
  | true => rfl
  | false =>
    have hz : r14FreeRun 32 e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 = 0 := by simpa using hnz
    rw [hz, Nat.zero_testBit] at hfree_bit; cases hfree_bit

/-- **Headline Theorem 3C (0-FN Soundness of 8-State Free-`A7` `R14` Carry-DP).** -/
theorem r14_free8_dp_sound
    (e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 e11L a7 : BitVec 32)
    (hsat : ch32 e13R e12R (e11L + dE11) - ch32 e13L e12L e11L -
      (maj32 a9R a8R a7 - maj32 a9L a8L a7) = rhs10) :
    r14FreeDP e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 = true := by
  have hca : e11L + (a7 - e11L) = a7 := by
    rw [BitVec.add_comm, bv32_sub_cancel_add]
  have hc := r14_coupled16_dp_sound e13L e13R e12L e12R a9L a9R a8L a8R dE11 (a7 - e11L) rhs10 e11L
    (by rw [hca]; exact hsat)
  exact r14_coupled16_imp_free8 e13L e13R e12L e12R a9L a9R a8L a8R dE11 (a7 - e11L) rhs10 hc

/-! ### 6C. Exact 4-State `(cg, bw)` Carry-DP for `dCh(E, F, G_L + dG) = target` -/

def idx4 (cg bw : Nat) : Nat := cg * 2 + bw

def dch4Cell (mask cg bw : Nat) (gL eL eR fL fR dg tb : Bool) : Nat :=
  if !mask.testBit (idx4 cg bw) then 0
  else
    let sg := (if gL then 1 else 0) + (if dg then 1 else 0) + cg
    let diff := bInt (chBit eR fR (decide (sg % 2 = 1))) - bInt (chBit eL fL gL) - (bw : Int) - bInt tb
    if diff % 2 = 0 then
      let nbw := -(diff / 2)
      if nbw = 0 ∨ nbw = 1 then 1 <<< idx4 (sg / 2) nbw.toNat else 0
    else 0

def dch4Step (mask : Nat) (eL eR fL fR dg tb : Bool) : Nat :=
  if mask = 0 then 0 else
  [0, 1].foldl (fun acc cg => acc |||
    [0, 1].foldl (fun acc bw => acc |||
      [false, true].foldl (fun acc gL => acc ||| dch4Cell mask cg bw gL eL eR fL fR dg tb) 0) 0) 0

def dch4Run (k : Nat) (eL eR fL fR dG target : BitVec 32) : Nat :=
  (List.range k).foldl (fun m b =>
    dch4Step m
      (eL.toNat.testBit b) (eR.toNat.testBit b)
      (fL.toNat.testBit b) (fR.toNat.testBit b)
      (dG.toNat.testBit b) (target.toNat.testBit b)) (1 <<< idx4 0 0)

def dch4DP (eL eR fL fR dG target : BitVec 32) : Bool :=
  dch4Run 32 eL eR fL fR dG target != 0

private theorem dch4Step_testBit_iff (mask idx : Nat) (eL eR fL fR dg tb : Bool) :
    (dch4Step mask eL eR fL fR dg tb).testBit idx = true ↔
      ∃ cg ∈ ([0, 1] : List Nat), ∃ bw ∈ ([0, 1] : List Nat), ∃ gL ∈ ([false, true] : List Bool),
        (dch4Cell mask cg bw gL eL eR fL fR dg tb).testBit idx = true := by
  unfold dch4Step
  by_cases hm : mask = 0
  · simp [hm, dch4Cell, Nat.zero_testBit]
  · simp only [hm, ite_false, foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]

private theorem bv32_dch_bw_mod_pow2 (chL chR target : BitVec 32)
    (heq : chR - chL = target) (k : Nat) (hk : k ≤ 32) :
    ∃ bw : Nat, (bw = 0 ∨ bw = 1) ∧
      ((chR.toNat % 2 ^ k : Nat) : Int) - ((chL.toNat % 2 ^ k : Nat) : Int) -
        ((target.toNat % 2 ^ k : Nat) : Int) = -(bw : Int) * ((2 ^ k : Nat) : Int) := by
  have hadd : chR = chL + target := by
    rw [bv32_eq_add_of_sub_eq heq, BitVec.add_comm]
  have hmod : chR.toNat % 2 ^ k = (chL.toNat + target.toNat) % 2 ^ k :=
    bv32_eq_add_mod chL target chR hadd.symm k hk
  let p := 2 ^ k
  have hp : 0 < p := Nat.two_pow_pos k
  have hr : chR.toNat % p < p := Nat.mod_lt _ hp
  have hl : chL.toNat % p < p := Nat.mod_lt _ hp
  have ht : target.toNat % p < p := Nat.mod_lt _ hp
  have hm : chR.toNat % p = (chL.toNat % p + target.toNat % p) % p := by
    rw [hmod, Nat.add_mod]
  have hdiv := Nat.mod_add_div (chL.toNat % p + target.toNat % p) p
  let bw := (chL.toNat % p + target.toNat % p) / p
  have hbw : bw = 0 ∨ bw = 1 := by
    have hp2 : p * 2 = p + p := by rw [Nat.mul_two]
    have hsum_lt : chL.toNat % p + target.toNat % p < p * 2 := by rw [hp2]; exact Nat.add_lt_add hl ht
    have hdiv_lt : (chL.toNat % p + target.toNat % p) / p < 2 := Nat.div_lt_of_lt_mul hsum_lt
    have hbw_lt : bw < 2 := hdiv_lt
    exact (match hbv : bw with
      | 0 => Or.inl rfl
      | 1 => Or.inr rfl
      | n + 2 => False.elim (by omega))
  refine ⟨bw, hbw, ?_⟩
  have hdi : ((chL.toNat % p : Nat) : Int) + ((target.toNat % p : Nat) : Int) =
      ((chR.toNat % p : Nat) : Int) + (bw : Int) * (p : Int) := by
    have heq' : chL.toNat % p + target.toNat % p = chR.toNat % p + bw * p := by
      have hd := Nat.mod_add_div (chL.toNat % p + target.toNat % p) p
      rw [← hm, Nat.mul_comm p] at hd; exact hd.symm
    have hci : ((chL.toNat % p + target.toNat % p : Nat) : Int) = ((chR.toNat % p + bw * p : Nat) : Int) :=
      congrArg (fun n : Nat => (n : Int)) heq'
    simpa only [Int.natCast_add, Int.natCast_mul] using hci
  calc ((chR.toNat % p : Nat) : Int) - ((chL.toNat % p : Nat) : Int) - ((target.toNat % p : Nat) : Int)
      = ((chR.toNat % p : Nat) : Int) - (((chL.toNat % p : Nat) : Int) + ((target.toNat % p : Nat) : Int)) := by omega
    _ = ((chR.toNat % p : Nat) : Int) - (((chR.toNat % p : Nat) : Int) + (bw : Int) * (p : Int)) := by rw [hdi]
    _ = -((bw : Int) * (p : Int)) := by omega
    _ = -(bw : Int) * (p : Int) := by rw [Int.neg_mul]

/-- **Headline Theorem 3D (0-FN Soundness of 4-State `(cg, bw)` `dCh` Carry-DP).** -/
theorem dch_4state_dp_sound (eL eR fL fR dG target gL : BitVec 32)
    (hsat : ch32 eR fR (gL + dG) - ch32 eL fL gL = target) :
    dch4DP eL eR fL fR dG target = true := by
  let gR := gL + dG
  let chL := ch32 eL fL gL
  let chR := ch32 eR fR gR
  have hinv : ∀ k, k ≤ 32 →
      ∃ cg bw : Nat, (cg = 0 ∨ cg = 1) ∧ (bw = 0 ∨ bw = 1) ∧
        gL.toNat % 2 ^ k + dG.toNat % 2 ^ k = gR.toNat % 2 ^ k + cg * 2 ^ k ∧
        ((chR.toNat % 2 ^ k : Nat) : Int) - ((chL.toNat % 2 ^ k : Nat) : Int) -
          ((target.toNat % 2 ^ k : Nat) : Int) = -(bw : Int) * ((2 ^ k : Nat) : Int) ∧
        (dch4Run k eL eR fL fR dG target).testBit (idx4 cg bw) = true := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simp [Nat.mod_one], by simp [Nat.mod_one], by simp [dch4Run]⟩
    | succ k ih =>
      intro hk1
      have hk : k < 32 := Nat.lt_of_succ_le hk1
      rcases ih (Nat.le_of_lt hk) with ⟨cg, bw, hcg, hbw, hadd, hrel, hbit⟩
      have hsg := add_carry_step_exact gL.toNat dG.toNat gR.toNat k cg hcg hadd
        (bv32_eq_add_mod gL dG gR rfl (k + 1) hk1)
      rcases bv32_dch_bw_mod_pow2 chL chR target hsat (k + 1) hk1 with ⟨bw', hbw', hrel'⟩
      have hpow_int : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
        rw [Nat.pow_succ]; omega
      have hdiff_eq :
          (bInt (chR.toNat.testBit k) - bInt (chL.toNat.testBit k) - (bw : Int) - bInt (target.toNat.testBit k)) =
            -2 * (bw' : Int) := by
        have hp_pos : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
        have hs := hrel'
        rw [mod_pow2_succ_int chR.toNat k, mod_pow2_succ_int chL.toNat k,
            mod_pow2_succ_int target.toNat k, hpow_int] at hs
        have hmul :
            (bInt (chR.toNat.testBit k) - bInt (chL.toNat.testBit k) - (bw : Int) -
              bInt (target.toNat.testBit k)) * ((2 ^ k : Nat) : Int) =
            (-2 * (bw' : Int)) * ((2 ^ k : Nat) : Int) := by
          have hlin :
              (bInt (chR.toNat.testBit k) - bInt (chL.toNat.testBit k) - (bw : Int) -
                bInt (target.toNat.testBit k)) * ((2 ^ k : Nat) : Int) =
              (-(bw : Int) * ((2 ^ k : Nat) : Int)) +
                (bInt (chR.toNat.testBit k) * ((2 ^ k : Nat) : Int) -
                 bInt (chL.toNat.testBit k) * ((2 ^ k : Nat) : Int) -
                 bInt (target.toNat.testBit k) * ((2 ^ k : Nat) : Int)) := by
            rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.neg_mul]
            omega
          rw [hlin, ← hrel]
          have hr : -(bw' : Int) * (2 * ((2 ^ k : Nat) : Int)) = (-2 * (bw' : Int)) * ((2 ^ k : Nat) : Int) := by
            simp only [Int.neg_mul]
            rw [Int.mul_comm (bw' : Int) (2 * _), Int.mul_assoc, Int.mul_comm ((2 ^ k : Nat) : Int) (bw' : Int), ← Int.mul_assoc]
          rw [← hr, ← hs]; omega
        exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hp_pos) hmul
      have hchL_b := ch32_testBit eL fL gL k hk
      have hchR_b := ch32_testBit eR fR gR k hk
      have hgR_b : gR.toNat.testBit k =
          decide (((if gL.toNat.testBit k then 1 else 0) + (if dG.toNat.testBit k then 1 else 0) + cg) % 2 = 1) := by
        have hq := hsg.1
        cases ht : gR.toNat.testBit k <;> simp [ht] at hq <;> simp [hq]
      refine ⟨_, bw', hsg.2.1, hbw', hsg.2.2, hrel', ?_⟩
      unfold dch4Run at hbit ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, dch4Step_testBit_iff]
      refine ⟨cg, by rcases hcg with rfl | rfl <;> simp,
              bw, by rcases hbw with rfl | rfl <;> simp,
              gL.toNat.testBit k, by cases gL.toNat.testBit k <;> simp, ?_⟩
      unfold dch4Cell
      simp only [hbit, Bool.not_true, Bool.false_eq_true, ite_false]
      have hd : (bInt (chBit (eR.toNat.testBit k) (fR.toNat.testBit k)
                    (decide (((if gL.toNat.testBit k then 1 else 0) + (if dG.toNat.testBit k then 1 else 0) + cg) % 2 = 1)))
                  - bInt (chBit (eL.toNat.testBit k) (fL.toNat.testBit k) (gL.toNat.testBit k))
                  - (bw : Int) - bInt (target.toNat.testBit k)) = -2 * (bw' : Int) := by
        rw [← hgR_b, ← hchR_b, ← hchL_b, hdiff_eq]
      have hmod2 : (-2 * (bw' : Int)) % 2 = 0 := by omega
      have hnbw : -((-2 * (bw' : Int)) / 2) = (bw' : Int) := by omega
      have hnbw_ok : (bw' : Int) = 0 ∨ (bw' : Int) = 1 := by rcases hbw' with rfl | rfl <;> simp
      simp only [hd, hmod2, ite_true, hnbw, hnbw_ok, Int.toNat_natCast, testBit_one_shl, decide_true]
  rcases hinv 32 (Nat.le_refl 32) with ⟨cg, bw, _, _, _, _, hbit⟩
  unfold dch4DP
  cases hnz : (dch4Run 32 eL eR fL fR dG target != 0) with
  | true => rfl
  | false =>
    have hz : dch4Run 32 eL eR fL fR dG target = 0 := by simpa using hnz
    rw [hz, Nat.zero_testBit] at hbit; contradiction

/-! ## 7. Headline Theorem 4 — Concrete Verified Witnesses (`kat190324` + `v16_ctz14` Kills) -/

/-- Verified real 39R witness `kat190324` (`core_kat190324_win001.json`):
    satisfies the exact eliminated `R14` equation AND passes both `r14CoupledDP` and `r14FreeDP`! -/
theorem kat190324_r14_witness_passes :
    let e13L  : BitVec 32 := 0x5bf933d9#32
    let e13R  : BitVec 32 := 0x0f8005c9#32
    let e12L  : BitVec 32 := 0x08c76183#32
    let e12R  : BitVec 32 := 0x81436182#32
    let a9L   : BitVec 32 := 0x73c8d62f#32
    let a9R   : BitVec 32 := 0x84bcf3ef#32
    let a8L   : BitVec 32 := 0x44f877b9#32
    let a8R   : BitVec 32 := 0xc4f877b9#32
    let dE11  : BitVec 32 := 0xdcd80280#32
    let kA7   : BitVec 32 := 0x1ef7187e#32
    let rhs10 : BitVec 32 := 0xc48bf3bf#32
    let e11L  : BitVec 32 := 0xd1bddb6a#32
    (a8R = a8L ^^^ H32) ∧
    (ch32 e13R e12R (e11L + dE11) - ch32 e13L e12L e11L -
      (maj32 a9R a8R (e11L + kA7) - maj32 a9L a8L (e11L + kA7)) = rhs10) ∧
    (r14CoupledDP e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 = true) ∧
    (r14FreeDP e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 = true) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact r14_coupled16_dp_sound _ _ _ _ _ _ _ _ _ _ _ 0xd1bddb6a#32 (by decide)
  · exact r14_free8_dp_sound _ _ _ _ _ _ _ _ _ _ 0xd1bddb6a#32 (0xd1bddb6a#32 + 0x1ef7187e#32) (by decide)

/-- Live fresh `CH18V20` (`fullqb_ctz14_s1`, `R13 + R14 + R15 + T2[11] + T2[10]`,
    `ctz(xE12) == 14`, `hw(xE15) = 4`, `hw(xA15) = 9`, `hw(xA14) = 2`, `xA14[31] = 1`,
    `xE14 = 0x2c`, `w16[13] = 1`, `mc = 10`, `dE16 = 0xffffe202`, `s2L = 52`, `da6 = 2`)
    SAT witness solved in `33.10s` by `shaman_d897 --joint-delta`:
    satisfies `a8R = a8L ^^^ H32`, odd `dE11`, exact eliminated `R14`, `T2[11]`/`T2[10]`
    closure (`e11L, e10L`), `R13`, `dW[12] = -ds1(W[17]) = 0x001fd000`, AND passes both
    `r14CoupledDP` and `r14FreeDP`! -/
theorem ch18v20_ctz14_live_witness_passes :
    let e13L  : BitVec 32 := 0xdddbfc53#32
    let e13R  : BitVec 32 := 0xb46187d1#32
    let e12L  : BitVec 32 := 0x6cb5f39b#32
    let e12R  : BitVec 32 := 0x6380339b#32
    let a9L   : BitVec 32 := 0xa0112bb0#32
    let a9R   : BitVec 32 := 0xaf0509f0#32
    let a8L   : BitVec 32 := 0x2dcb3416#32
    let a8R   : BitVec 32 := 0xadcb3416#32
    let dE11  : BitVec 32 := 0xb9745c0b#32
    let kA7   : BitVec 32 := 0x59e08026#32
    let rhs10 : BitVec 32 := 0xdc028a48#32
    let e11L  : BitVec 32 := 0x55800154#32
    (a8R = a8L ^^^ H32) ∧
    (dE11 &&& 1#32 = 1#32) ∧
    ((e12L ^^^ e12R) &&& 0x3fff#32 = 0#32) ∧
    ((e12L ^^^ e12R) &&& 0x4000#32 = 0x4000#32) ∧
    (ch32 e13R e12R (e11L + dE11) - ch32 e13L e12L e11L -
      (maj32 a9R a8R (e11L + kA7) - maj32 a9L a8L (e11L + kA7)) = rhs10) ∧
    (r14CoupledDP e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 = true) ∧
    (r14FreeDP e13L e13R e12L e12R a9L a9R a8L a8R dE11 rhs10 = true) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact r14_coupled16_dp_sound _ _ _ _ _ _ _ _ _ _ _ 0x55800154#32 (by decide)
  · exact r14_free8_dp_sound _ _ _ _ _ _ _ _ _ _ 0x55800154#32 (0x55800154#32 + 0x59e08026#32) (by decide)

/-- Live decoupled `CH18V16 ctz==14` counterexample (`v16_ctz14 si=4`, `R15 = OK`!):
    killed IMMEDIATELY at bit 0 across ALL `2^64` `(e11L, a7)` pairs by `r14_full_bit0_obstruction`! -/
theorem v16_ctz14_si4_killed_at_bit0 :
    ∀ e11L a7 : BitVec 32,
      (ch32 0x36fd370e#32 0x1af304b3#32 (e11L + 0x37dd297b#32) -
        ch32 0xb3ae64a2#32 0xe45b44b3#32 e11L) -
      (maj32 0xfe6b9f1c#32 0xb6f252d0#32 a7 -
        maj32 0x4b5fc0dc#32 0x36f252d0#32 a7) ≠ 0x21f03c22#32 := by
  intro e11L a7
  exact r14_full_bit0_obstruction
    0x4b5fc0dc#32 0xfe6b9f1c#32 0x36f252d0#32 0xb6f252d0#32 a7
    0xb3ae64a2#32 0x36fd370e#32 0xe45b44b3#32 0x1af304b3#32 e11L 0x37dd297b#32 0x21f03c22#32
    (by decide) (by decide) (by decide) (by decide)

private theorem r14CoupledRun_zero_absorbing
    (e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 : BitVec 32) (n : Nat) :
    ∀ m, (r14CoupledRun 4 e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 = 0) →
    (List.range n).foldl (fun acc i =>
      r14CoupledStep acc
        (dE11.toNat.testBit (m + i)) (kA7.toNat.testBit (m + i))
        (e13L.toNat.testBit (m + i)) (e12L.toNat.testBit (m + i))
        (e13R.toNat.testBit (m + i)) (e12R.toNat.testBit (m + i))
        (a9L.toNat.testBit (m + i))  (a8L.toNat.testBit (m + i))
        (a9R.toNat.testBit (m + i))  (a8R.toNat.testBit (m + i))
        (rhs10.toNat.testBit (m + i))) 0 = 0 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro m hz
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih m hz]
    exact r14CoupledStep_zero _ _ _ _ _ _ _ _ _ _ _

/-- Live decoupled `CH18V16 ctz==14` counterexample (`v16_ctz14 si=3`, `R15 = OK`!):
    survives bits `0..2`, killed at bit `3` (`r14CoupledRun 4 = 0`, `r14CoupledDP = false`),
    hence NO `e11L ∈ BitVec 32` satisfies coupled `R14` by `r14_coupled16_dp_sound`! -/
theorem v16_ctz14_si3_killed_at_bit3 :
    let e13L  : BitVec 32 := 0x92ba7405#32
    let e13R  : BitVec 32 := 0x5130c733#32
    let e12L  : BitVec 32 := 0x5b91f7b0#32
    let e12R  : BitVec 32 := 0xbb00b7b0#32
    let a9L   : BitVec 32 := 0xb9e04026#32
    let a9R   : BitVec 32 := 0x2cf42266#32
    let a8L   : BitVec 32 := 0x1d7ebb44#32
    let a8R   : BitVec 32 := 0x9d7ebb44#32
    let dE11  : BitVec 32 := 0x1f824063#32
    let kA7   : BitVec 32 := 0xd5ab8ac4#32
    let rhs10 : BitVec 32 := 0x433be94a#32
    (r14CoupledRun 4 e13L e13R e12L e12R a9L a9R a8L a8R dE11 kA7 rhs10 = 0) ∧
    (∀ e11L : BitVec 32,
      ch32 e13R e12R (e11L + dE11) - ch32 e13L e12L e11L -
        (maj32 a9R a8R (e11L + kA7) - maj32 a9L a8L (e11L + kA7)) ≠ rhs10) := by
  have hr4 : r14CoupledRun 4 0x92ba7405#32 0x5130c733#32 0x5b91f7b0#32 0xbb00b7b0#32
               0xb9e04026#32 0x2cf42266#32 0x1d7ebb44#32 0x9d7ebb44#32
               0x1f824063#32 0xd5ab8ac4#32 0x433be94a#32 = 0 := by decide
  refine ⟨hr4, ?_⟩
  intro e11L hsat
  have hdp := r14_coupled16_dp_sound _ _ _ _ _ _ _ _ _ _ _ e11L hsat
  have hrun32 : r14CoupledRun 32 0x92ba7405#32 0x5130c733#32 0x5b91f7b0#32 0xbb00b7b0#32
                  0xb9e04026#32 0x2cf42266#32 0x1d7ebb44#32 0x9d7ebb44#32
                  0x1f824063#32 0xd5ab8ac4#32 0x433be94a#32 = 0 := by
    have hsplit : List.range 32 = List.range 4 ++ (List.range 28).map (fun i => 4 + i) := by decide
    unfold r14CoupledRun
    rw [hsplit, List.foldl_append]
    change (List.map (fun i => 4 + i) (List.range 28)).foldl _ (r14CoupledRun 4 _ _ _ _ _ _ _ _ _ _ _) = 0
    rw [hr4, List.foldl_map]
    exact r14CoupledRun_zero_absorbing _ _ _ _ _ _ _ _ _ _ _ 28 4 hr4
  unfold r14CoupledDP at hdp
  rw [hrun32] at hdp
  contradiction

/-! ## 8. Axiom Audit (must be strictly standard Lean axioms only) -/

#print axioms t1_diff_of_dw_zero
#print axioms r14_round_diff_identity
#print axioms t2_11_elimination
#print axioms t2_10_elimination
#print axioms r14_eliminated_identity
#print axioms ch18v20_sound
#print axioms r14_dch_bit0_obstruction
#print axioms r14_full_bit0_obstruction
#print axioms dch_bit0_kill_count_eq_16_of_64
#print axioms r14_free_bit0_kill_count_eq_64_of_512
#print axioms r14_coupled_bit0_kill_count_eq_256_of_1024
#print axioms r14_eq_lsb_bit0_kill_count_eq_64_of_128
#print axioms dch_borrow_range_closed
#print axioms r14_carry_range_closed
#print axioms r14_carry_range_tight
#print axioms r14_coupled16_dp_sound
#print axioms r14_coupled16_imp_free8
#print axioms r14_free8_dp_sound
#print axioms dch_4state_dp_sound
#print axioms kat190324_r14_witness_passes
#print axioms ch18v20_ctz14_live_witness_passes
#print axioms v16_ctz14_si4_killed_at_bit0
#print axioms v16_ctz14_si3_killed_at_bit3

end H213R14CarryDpAndCh18V20
