/-!
# SHA-3-256 r=6 v5 Selective Passive Linearization Proofs

Pure-kernel Lean 4 formalization (`0` imports, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`) of the exact algebraic characterization of 1-bit (`dim = 4`)
and 2-bit (`dim = 3`) affine-flat linearization of Keccak's 5-bit `chi5` S-box
used in the Moonshot V (H230 / H230b) analysis of `v4` vs `v5` passive `R0` rows.

Practical Use:
  Certifies why `v4`'s 2-bit passive linearization (`pas_cost = 2*n_lm31`) cannot
  be bypassed by selective `1`-bit (`dim = 4`) exact affine flats on any trail
  where `R1 + polar0` hits passive rows with `lm_pc >= 3`, proves the exact
  `10/31` parity-mask criterion, proves that fixing 1 coordinate bit `a_k = r`
  linearizes exactly 2 adjacent outputs (leaving quadratic rank 3), proves the
  necessity of `dim = 3` (`2`-bit) flats to achieve quadratic rank 1 (leaving 1
  quadratic term, as exploited by `Zz-Crypt`'s `v4` engine), and proves the
  exact `n_red - nq = n_orig - n_eq_tot` degree-of-freedom accounting law.

  Optimization (H230b): Proves `d2Par_eq_bilin` algebraically in pure core Lean
  so `qvec4` and `qvec3` reduce to `a0`-independent 5-bit alternating bilinear
  forms (`qvec4Fast`, `qvec3Fast`), slashing kernel verification time and
  ensuring fast CI compilation without `maxHeartbeats` risk.

Attributions:
  - `Zz-Crypt` (`70c2235d` / `PR #1963`, `103.88710g` `v4` period-32 `vOW`)
  - Dariia Porechna (`@dariolina`, `ef0e26f8-c821-488c-9326-8eaf0b223028`)
  - Lamb (`@lamb356`), CyberAxe (`@Jbenisek`), Devon Jonte, H206, H214, and H226.
-/

namespace Sha3R6V5Passive

/-- Extract bit `i` (`0..4`) of a 5-bit word encoded in `Nat`. -/
def bit5 (x i : Nat) : Bool := ((x >>> i) &&& 1) == 1

/-- 5-bit parity `<m, x>` over `GF(2)`. -/
def dot5 (m x : Nat) : Bool :=
  let v := m &&& x
  xor (xor (xor (bit5 v 0) (bit5 v 1)) (xor (bit5 v 2) (bit5 v 3))) (bit5 v 4)

/-- Keccak `chi5` output bit `k` (`0..4`) on 5-bit input `a`:
    `y_k = a_k xor ((not a_{k+1}) and a_{k+2})`. -/
def chi5Bit (a k : Nat) : Bool :=
  let b0 := bit5 a (k % 5)
  let b1 := bit5 a ((k + 1) % 5)
  let b2 := bit5 a ((k + 2) % 5)
  xor b0 ((!b1) && b2)

/-- Full 5-bit `chi5` S-box over `0..31`. -/
def chi5 (a : Nat) : Nat :=
  (if chi5Bit a 0 then 1 else 0) +
  (if chi5Bit a 1 then 2 else 0) +
  (if chi5Bit a 2 then 4 else 0) +
  (if chi5Bit a 3 then 8 else 0) +
  (if chi5Bit a 4 then 16 else 0)

/-- Output parity `<gm, chi5(a)>` over `GF(2)`. -/
def chi5Par (gm a : Nat) : Bool := dot5 gm (chi5 a)

/-- Second-order finite difference `f(a0) ^ f(a0^u) ^ f(a0^v) ^ f(a0^u^v)`. -/
def d2 (f : Nat → Bool) (a0 u v : Nat) : Bool :=
  xor (xor (f a0) (f (a0 ^^^ u))) (xor (f (a0 ^^^ v)) (f (a0 ^^^ u ^^^ v)))

/-- Exact second-order difference of `gm · chi5(a)` at base `a0` along `u, v`. -/
def d2Par (gm a0 u v : Nat) : Bool :=
  d2 (chi5Par gm) a0 u v

/-- Alternating bilinear pair `u_i v_j xor u_j v_i`. -/
def bilinPair (u v i j : Nat) : Bool :=
  xor (bit5 u i && bit5 v j) (bit5 u j && bit5 v i)

/-- `a0`-independent alternating bilinear form equal to `d2Par gm a0 u v`. -/
def chi5ParBilin (gm u v : Nat) : Bool :=
  xor
    (xor
      (xor (bit5 gm 0 && bilinPair u v 1 2) (bit5 gm 1 && bilinPair u v 2 3))
      (xor (bit5 gm 2 && bilinPair u v 3 4) (bit5 gm 3 && bilinPair u v 4 0)))
    (bit5 gm 4 && bilinPair u v 0 1)

/-- Compact 5-bit mask of which output bits have nonzero `d2` along `(u, v)`. -/
def chi5QuadMask (u v : Nat) : Nat :=
  (if bilinPair u v 1 2 then 1 else 0) +
  (if bilinPair u v 2 3 then 2 else 0) +
  (if bilinPair u v 3 4 then 4 else 0) +
  (if bilinPair u v 4 0 then 8 else 0) +
  (if bilinPair u v 0 1 then 16 else 0)

/-! ### Pure-Kernel Algebraic Reduction of `d2Par` to `chi5ParBilin` -/

private theorem and1_beq1_eq_bne0 (n : Nat) : ((n &&& 1) == 1) = ((n &&& 1) != 0) := by
  have h : n &&& 1 < 2 := by
    rw [Nat.and_one_is_mod]
    exact Nat.mod_lt n (by decide)
  match n &&& 1, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, h => omega

private theorem bit5_eq_testBit (x i : Nat) : bit5 x i = x.testBit i := by
  unfold bit5 Nat.testBit
  rw [Nat.and_comm 1 (x >>> i)]
  exact and1_beq1_eq_bne0 (x >>> i)

private theorem bit5_xor (x y i : Nat) : bit5 (x ^^^ y) i = xor (bit5 x i) (bit5 y i) := by
  simp only [bit5_eq_testBit, Nat.testBit_xor]

private theorem bit5_and (x y i : Nat) : bit5 (x &&& y) i = (bit5 x i && bit5 y i) := by
  simp only [bit5_eq_testBit, Nat.testBit_and]

private theorem bit5_chi5_pack (b0 b1 b2 b3 b4 : Bool) :
    let w := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
             (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)
    bit5 w 0 = b0 ∧ bit5 w 1 = b1 ∧ bit5 w 2 = b2 ∧ bit5 w 3 = b3 ∧ bit5 w 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem chi5Par_eq_bits (gm a : Nat) :
    chi5Par gm a =
      xor
        (xor
          (xor (bit5 gm 0 && chi5Bit a 0) (bit5 gm 1 && chi5Bit a 1))
          (xor (bit5 gm 2 && chi5Bit a 2) (bit5 gm 3 && chi5Bit a 3)))
        (bit5 gm 4 && chi5Bit a 4) := by
  unfold chi5Par dot5 chi5
  have h := bit5_chi5_pack (chi5Bit a 0) (chi5Bit a 1) (chi5Bit a 2) (chi5Bit a 3) (chi5Bit a 4)
  dsimp only at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  simp only [bit5_and, h0, h1, h2, h3, h4]

private theorem d2_congr {f g : Nat → Bool} (h : ∀ a, f a = g a) (a0 u v : Nat) :
    d2 f a0 u v = d2 g a0 u v := by
  simp only [d2, h]

private theorem d2_xor (f g : Nat → Bool) (a0 u v : Nat) :
    d2 (fun a => xor (f a) (g a)) a0 u v = xor (d2 f a0 u v) (d2 g a0 u v) := by
  unfold d2; dsimp only
  cases f a0 <;> cases g a0 <;> cases f (a0 ^^^ u) <;> cases g (a0 ^^^ u) <;>
  cases f (a0 ^^^ v) <;> cases g (a0 ^^^ v) <;> cases f (a0 ^^^ u ^^^ v) <;> cases g (a0 ^^^ u ^^^ v) <;> rfl

private theorem d2_and_const (c : Bool) (f : Nat → Bool) (a0 u v : Nat) :
    d2 (fun a => c && f a) a0 u v = (c && d2 f a0 u v) := by
  cases c <;> simp [d2]

private theorem d2_bit5 (i a0 u v : Nat) :
    d2 (fun a => bit5 a i) a0 u v = false := by
  unfold d2
  simp only [bit5_xor]
  cases bit5 a0 i <;> cases bit5 u i <;> cases bit5 v i <;> rfl

private theorem d2_not_and_bit5 (i j a0 u v : Nat) :
    d2 (fun a => (!bit5 a i) && bit5 a j) a0 u v = bilinPair u v i j := by
  unfold d2 bilinPair
  simp only [bit5_xor]
  cases bit5 a0 i <;> cases bit5 a0 j <;>
  cases bit5 u i <;> cases bit5 u j <;>
  cases bit5 v i <;> cases bit5 v j <;> rfl

private theorem d2_chi5Bit_eq (k a0 u v : Nat) :
    d2 (fun a => chi5Bit a k) a0 u v = bilinPair u v ((k + 1) % 5) ((k + 2) % 5) := by
  unfold chi5Bit
  rw [d2_xor, d2_bit5, d2_not_and_bit5]
  exact Bool.false_xor _

/-- Exact algebraic theorem: `d2Par gm a0 u v` is independent of `a0` and equals
    the 5-bit alternating bilinear form `chi5ParBilin gm u v`.

    Practical Use: Certifies that quadratic rank on any affine flat depends
    strictly on its linear direction subspace, never on its constant RHS shift. -/
theorem d2Par_eq_bilin (gm a0 u v : Nat) :
    d2Par gm a0 u v = chi5ParBilin gm u v := by
  unfold d2Par
  rw [d2_congr (fun a => chi5Par_eq_bits gm a)]
  simp only [d2_xor, d2_and_const, d2_chi5Bit_eq]
  rfl

private theorem chi5ParBilin_eq_dot (gm u v : Nat) :
    chi5ParBilin gm u v = dot5 gm (chi5QuadMask u v) := by
  unfold chi5ParBilin dot5 chi5QuadMask
  have h := bit5_chi5_pack (bilinPair u v 1 2) (bilinPair u v 2 3)
                           (bilinPair u v 3 4) (bilinPair u v 4 0) (bilinPair u v 0 1)
  dsimp only at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  simp only [bit5_and, h0, h1, h2, h3, h4]

/-- A basis of the 4-dimensional linear subspace `{x < 32 | <m, x> = 0}` given
    `m != 0`: remove the highest set bit `p = msb(m)` and map each remaining
    coordinate `j != p` to `(1 << j) | (bit5 m j ? (1 << p) : 0)`. -/
def msb5 (m : Nat) : Nat :=
  if bit5 m 4 then 4
  else if bit5 m 3 then 3
  else if bit5 m 2 then 2
  else if bit5 m 1 then 1
  else 0

def flat1Base (m r : Nat) : Nat :=
  if r == 0 then 0 else (1 <<< msb5 m)

def flat1Basis (m : Nat) : List Nat :=
  let p := msb5 m
  ([0, 1, 2, 3, 4].filter (fun j => j != p)).map (fun j =>
    (1 <<< j) ||| (if bit5 m j then (1 <<< p) else 0))

/-- Exact 6-bit quadratic-form vector (indexed by pairs `0 <= i < j < 4`) of
    `gm · chi5(a)` restricted to the `dim = 4` affine flat `<m, a> = r`. -/
def qvec4 (m r gm : Nat) : Nat :=
  let a0 := flat1Base m r
  match flat1Basis m with
  | [v0, v1, v2, v3] =>
    (if d2Par gm a0 v0 v1 then 1 else 0) +
    (if d2Par gm a0 v0 v2 then 2 else 0) +
    (if d2Par gm a0 v0 v3 then 4 else 0) +
    (if d2Par gm a0 v1 v2 then 8 else 0) +
    (if d2Par gm a0 v1 v3 then 16 else 0) +
    (if d2Par gm a0 v2 v3 then 32 else 0)
  | _ => 0

/-- `r`-independent fast equivalent of `qvec4`. -/
def qvec4Fast (m gm : Nat) : Nat :=
  match flat1Basis m with
  | [v0, v1, v2, v3] =>
    (if chi5ParBilin gm v0 v1 then 1 else 0) +
    (if chi5ParBilin gm v0 v2 then 2 else 0) +
    (if chi5ParBilin gm v0 v3 then 4 else 0) +
    (if chi5ParBilin gm v1 v2 then 8 else 0) +
    (if chi5ParBilin gm v1 v3 then 16 else 0) +
    (if chi5ParBilin gm v2 v3 then 32 else 0)
  | _ => 0

private theorem qvec4_eq_fast (m r gm : Nat) : qvec4 m r gm = qvec4Fast m gm := by
  unfold qvec4 qvec4Fast
  simp only [d2Par_eq_bilin]

/-- Insert a vector into a GF(2) echelon basis (for `Nat` bitmasks `< 64`). -/
def msb6 (x : Nat) : Nat :=
  if ((x >>> 5) &&& 1) == 1 then 5
  else if ((x >>> 4) &&& 1) == 1 then 4
  else if ((x >>> 3) &&& 1) == 1 then 3
  else if ((x >>> 2) &&& 1) == 1 then 2
  else if ((x >>> 1) &&& 1) == 1 then 1
  else 0

def insertBasis (piv : List Nat) (v : Nat) : List Nat :=
  let rec reduce (ps : List Nat) (x : Nat) : Nat :=
    match ps with
    | [] => x
    | p :: rest =>
      if x != 0 && msb6 x == msb6 p then reduce rest (x ^^^ p) else reduce rest x
  let r := reduce piv v
  if r == 0 then piv else r :: piv

/-- GF(2) rank of a list of 6-bit vectors. -/
def gf2Rank6 (vs : List Nat) : Nat :=
  (vs.foldl insertBasis []).length

/-- Quadratic rank of all 5 `chi5` output bits on the `dim = 4` flat `<m, a> = r`. -/
def chi5QuadRankDim4 (m r : Nat) : Nat :=
  gf2Rank6 [qvec4 m r 1, qvec4 m r 2, qvec4 m r 4, qvec4 m r 8, qvec4 m r 16]

/-- Number of individual output bits of `chi5` made affine on `<m, a> = r`. -/
def chi5AffineOutCountDim4 (m r : Nat) : Nat :=
  ([1, 2, 4, 8, 16].filter (fun g => qvec4 m r g == 0)).length

/-- Test whether a `dim = 4` flat `<m, a> = r` linearizes a parity mask `gm`. -/
def isLinByDim4 (gm : Nat) : Bool :=
  (List.range 31).any (fun mi =>
    let m := mi + 1
    qvec4 m 0 gm == 0 || qvec4 m 1 gm == 0)

/-- The exact 10 output parity masks `gm in 1..31` linearizable by 1 bit:
    the 5 single-bit masks and 5 cyclically adjacent 2-bit masks. -/
def isWeight1OrAdj2 (gm : Nat) : Bool :=
  gm == 1 || gm == 2 || gm == 4 || gm == 8 || gm == 16 ||
  gm == 3 || gm == 6 || gm == 12 || gm == 24 || gm == 17

/-- Fast `dim = 4` linearizability test using pre-extracted 5-bit quad masks. -/
private def dim4QuadMasks (m : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match flat1Basis m with
  | [v0, v1, v2, v3] =>
    (chi5QuadMask v0 v1, chi5QuadMask v0 v2, chi5QuadMask v0 v3,
     chi5QuadMask v1 v2, chi5QuadMask v1 v3, chi5QuadMask v2 v3)
  | _ => (0, 0, 0, 0, 0, 0)

private def isLinByDim4Fast (gm : Nat) : Bool :=
  (List.range 31).any (fun mi =>
    let (m0, m1, m2, m3, m4, m5) := dim4QuadMasks (mi + 1)
    !(dot5 gm m0 || dot5 gm m1 || dot5 gm m2 || dot5 gm m3 || dot5 gm m4 || dot5 gm m5))

private theorem qvec4Fast_eq_zero_iff (m gm : Nat) :
    (qvec4Fast m gm == 0) =
      (let (m0, m1, m2, m3, m4, m5) := dim4QuadMasks m
       !(dot5 gm m0 || dot5 gm m1 || dot5 gm m2 || dot5 gm m3 || dot5 gm m4 || dot5 gm m5)) := by
  unfold qvec4Fast dim4QuadMasks
  cases flat1Basis m with
  | nil => simp [dot5, bit5]
  | cons v0 rest =>
    cases rest with
    | nil => simp [dot5, bit5]
    | cons v1 rest =>
      cases rest with
      | nil => simp [dot5, bit5]
      | cons v2 rest =>
        cases rest with
        | nil => simp [dot5, bit5]
        | cons v3 rest =>
          cases rest with
          | cons _ _ => simp [dot5, bit5]
          | nil =>
            simp only [chi5ParBilin_eq_dot]
            cases dot5 gm (chi5QuadMask v0 v1) <;> cases dot5 gm (chi5QuadMask v0 v2) <;>
            cases dot5 gm (chi5QuadMask v0 v3) <;> cases dot5 gm (chi5QuadMask v1 v2) <;>
            cases dot5 gm (chi5QuadMask v1 v3) <;> cases dot5 gm (chi5QuadMask v2 v3) <;> rfl

/-- Helper: verify the 4-bit coordinate-plane formulas for fixing `a_k = r`. -/
def checkSingleBitFormula (k : Nat) (r : Bool) (a : Nat) : Bool :=
  let y_m2 := chi5Bit a ((k + 3) % 5)
  let y_m1 := chi5Bit a ((k + 4) % 5)
  let a_m2 := bit5 a ((k + 3) % 5)
  let a_m1 := bit5 a ((k + 4) % 5)
  let a_p1 := bit5 a ((k + 1) % 5)
  let exp_m2 := if r then xor a_m2 (!a_m1) else a_m2
  let exp_m1 := if r then a_m1 else xor a_m1 a_p1
  (bit5 a (k % 5) != r) || (y_m2 == exp_m2 && y_m1 == exp_m1)

/-- Theorem 1: Fixing any single coordinate bit `a_k = r` (`k in 0..4`) makes the
    two adjacent output bits `y_{k+3 mod 5}` and `y_{k+4 mod 5}` strictly affine,
    with exact formulas:
    - `a_k = 0`: `y_{k-2} = a_{k-2}`,             `y_{k-1} = a_{k-1} xor a_{k+1}`
    - `a_k = 1`: `y_{k-2} = a_{k-2} xor !a_{k-1}`, `y_{k-1} = a_{k-1}`.

    Practical Use: Establishes the exact 1-bit passive linearization rule for `v5`
    (2 output bits linearized per 1 input bit fixed, leaving 3 quadratic terms). -/
theorem chi5_single_bit_linearizes_two_outputs :
    (List.range 5).all (fun k =>
      [false, true].all (fun r =>
        (List.range 32).all (fun a => checkSingleBitFormula k r a))) = true := by
  decide

/-- Theorem 2: Fixing the parity `a_{k+1} xor a_{k+2} = c` linearizes output `y_k`
    (`c = false => y_k = a_k`, `c = true => y_k = a_k xor a_{k+2}`).

    Practical Use: Shows the 5 non-coordinate `dim = 4` affine linearizers used
    to explain why `gm` of Hamming weight 1 has 6 `dim = 4` linearizing flats
    (2 coordinate pairs + 1 parity pair). -/
theorem chi5_parity_constraint_linearizes_one_output :
    (List.range 5).all (fun k =>
      [false, true].all (fun c =>
        (List.range 32).all (fun a =>
          let a0 := bit5 a (k % 5)
          let a1 := bit5 a ((k + 1) % 5)
          let a2 := bit5 a ((k + 2) % 5)
          (xor a1 a2 != c) ||
            (chi5Bit a k == (if c then xor a0 a2 else a0))))) = true := by
  decide

/-- Theorem 3: Across ALL 62 `dim = 4` (`1`-bit) affine flats `<m, a> = r`
    (`m in 1..31, r in 0..1`), the quadratic rank of the 5 outputs of `chi5` is
    ALWAYS `>= 3`, at most 2 individual outputs are affine, and rank 3 is achieved
    EXACTLY by the 10 single-coordinate hyperplanes `m in {1,2,4,8,16}`.

    Practical Use: Proves that no `1`-bit constraint can leave fewer than 3
    independent quadratic terms on a `lm == 31` (or `gm_rk == 5`) passive row,
    and no `1`-bit constraint can make any 3 individual outputs simultaneously affine. -/
theorem chi5_dim4_min_quad_rank_is_3 :
    ((List.range 31).all (fun mi =>
      let m := mi + 1
      [0, 1].all (fun r =>
        let rk := chi5QuadRankDim4 m r
        let aff := chi5AffineOutCountDim4 m r
        let isCoord := m == 1 || m == 2 || m == 4 || m == 8 || m == 16
        rk >= 3 && aff <= 2 && ((rk == 3) == isCoord) && ((aff == 2) == isCoord)))) = true := by
  simp only [chi5QuadRankDim4, chi5AffineOutCountDim4, qvec4_eq_fast]
  decide

/-- Theorem 4: A nonzero output parity mask `gm in 1..31` can be linearized by a
    single linear constraint `<m, a> = r` (`dim = 4` flat) IF AND ONLY IF `gm` is
    one of the 10 masks of weight 1 or two cyclically adjacent bits.

    Practical Use: Certifies why every passive row hit by `R1 + polar0` with
    non-adjacent masks (or `>= 3` outputs) requires either 2-bit linearization
    (`v4`) or retention of quadratic terms in a joint `v5` solver. -/
theorem chi5_single_mask_1bit_iff_wt1_or_adj2 :
    (List.range 31).all (fun gi =>
      let gm := gi + 1
      isLinByDim4 gm == isWeight1OrAdj2 gm) = true := by
  have heq : ∀ gm, isLinByDim4 gm = isLinByDim4Fast gm := by
    intro gm
    unfold isLinByDim4 isLinByDim4Fast
    simp only [qvec4_eq_fast, Bool.or_self, qvec4Fast_eq_zero_iff]
  simp only [heq]
  decide

/-- Theorem 5: Exact `v4` 2-bit non-adjacent coordinate plane identity: fixing
    `a_k = r1` and `a_{k+2} = r2` linearizes outputs `k, k+1, k+3, k+4` and leaves
    EXACTLY ONE quadratic term `(!a_{k+3}) && a_{k+4}` in output `y_{k+2}` (matching
    `dc_eval_pas_out5_v256` in `sha3_r6_vow_v4_gen.c`).

    Practical Use: Formally validates `Zz-Crypt` `v4`'s 2-bit passive linearization
    rule and `dc_solve_eq5` output evaluation for every `(k, r1, r2)`. -/
theorem chi5_v4_2bit_exact_eval :
    (List.range 5).all (fun k =>
      [false, true].all (fun r1 =>
        [false, true].all (fun r2 =>
          (List.range 32).all (fun a =>
            let a0 := bit5 a (k % 5)
            let a1 := bit5 a ((k + 1) % 5)
            let a2 := bit5 a ((k + 2) % 5)
            let a3 := bit5 a ((k + 3) % 5)
            let a4 := bit5 a ((k + 4) % 5)
            let ok := (a0 == r1) && (a2 == r2)
            let e0 := if r2 then xor (!r1) a1 else r1
            let e1 := if r2 then a1 else xor a1 a3
            let e2 := xor r2 ((!a3) && a4)
            let e3 := if r1 then xor a3 (!a4) else a3
            let e4 := if r1 then a4 else xor a4 a1
            (!ok) || (chi5Bit a (k % 5) == e0 &&
                      chi5Bit a ((k + 1) % 5) == e1 &&
                      chi5Bit a ((k + 2) % 5) == e2 &&
                      chi5Bit a ((k + 3) % 5) == e3 &&
                      chi5Bit a ((k + 4) % 5) == e4))))) = true := by
  decide

/-- Theorem 6: `chi5` is surjective (hence bijective) on `0..31` (all 32 distinct
    5-bit outputs appear as images of `0..31`). Paired with `d2Par_eq_bilin`,
    this rules out any off-by-one bug in the `chi5` / `d2Par` / `qvec4` model.

    Practical Use: Sanity check on the formal `chi5` S-box encoding. -/
theorem chi5_is_bijection :
    ((List.range 32).all (fun y => (List.range 32).any (fun x => chi5 x == y))) = true := by
  decide

/-- Theorem 7: Degree-of-freedom cancellation identity for `v4`/`v5` GF(2)
    elimination of `n_eq` equations in `n_orig` free variables with quadratic
    pivot rank `nq <= n_eq`:
    if `nlp = n_eq - nq` and `n_red = n_orig - nlp` (with `nlp <= n_orig`), then
    `n_red + n_eq = n_orig + nq` (i.e., `n_red - nq = n_orig - n_eq` over `Z`),
    and the peeling exponent `Deff = 2*nq - n_red` satisfies
    `Deff + n_orig = nq + n_eq` whenever `2*nq >= n_red`.

    Practical Use: Proves that adding 2 independent passive quadratic terms to
    save 1 linear passive bit (`n_orig -> n_orig + 1`, `nq -> nq + 2`) strictly
    increases `Deff = 2*nq - n_red` by `+1` even as it improves `n_red - nq`
    by `+1` — formalizing the exact `v5` `1`-bit trade-off observed on `T0/T6/T1/T3`. -/
theorem v5_dof_and_deff_law
    (n_orig n_eq nq : Nat)
    (h_nq : nq ≤ n_eq)
    (h_nlp : n_eq - nq ≤ n_orig) :
    let nlp := n_eq - nq
    let n_red := n_orig - nlp
    n_red + n_eq = n_orig + nq ∧
    (2 * nq - n_red) + n_orig = nq + n_eq + (if 2 * nq ≥ n_red then 0 else n_red - 2 * nq) := by
  dsimp
  split <;> omega

/-- Corollary (`v5` `1`-bit trade-off step): When `2*nq >= n_red`, saving 1 linear
    bit (`n_orig + 1`) at the cost of `dk` additional independent quadratic pivots
    (`nq + dk`) shifts `n_red - nq` by `+1` and `Deff` by `dk - 1`. In particular,
    `dk = 2` (1-bit coordinate fixing `q_rk: 1 -> 3`) improves `n_red - nq` by `+1`
    while increasing `Deff` by `+1`.

    Practical Use: Explains why `1`-bit passive fixing improves feasibility (`n_red - nq`)
    without shrinking `v4`'s linearizing-peel exponent `Deff`. -/
theorem v5_1bit_tradeoff_shift
    (n_orig n_eq nq dk : Nat)
    (h_nq : nq + dk ≤ n_eq)
    (h_nlp : n_eq - nq ≤ n_orig)
    (h_deff : 2 * nq ≥ n_orig - (n_eq - nq))
    (h_dk : dk ≥ 1) :
    let n_red0 := n_orig - (n_eq - nq)
    let deff0 := 2 * nq - n_red0
    let n_red1 := (n_orig + 1) - (n_eq - (nq + dk))
    let deff1 := 2 * (nq + dk) - n_red1
    n_red1 + nq = n_red0 + (nq + dk) + 1 ∧
    deff1 + 1 = deff0 + dk := by
  dsimp
  omega

/-- Canonical base point of a `dim = 3` affine flat defined by RREF rows `(e1, e2, r1, r2)`. -/
def flat2Base (e1 e2 r1 r2 : Nat) : Nat :=
  let p1 := msb5 e1
  let p2 := msb5 e2
  (if r1 == 1 then 1 <<< p1 else 0) ||| (if r2 == 1 then 1 <<< p2 else 0)

/-- Basis of the `dim = 3` linear subspace `{x < 32 | <e1, x> = 0 ∧ <e2, x> = 0}`. -/
def flat2Basis (e1 e2 : Nat) : List Nat :=
  let p1 := msb5 e1
  let p2 := msb5 e2
  ([0, 1, 2, 3, 4].filter (fun j => j != p1 && j != p2)).map (fun j =>
    (1 <<< j) |||
    (if bit5 e1 j then (1 <<< p1) else 0) |||
    (if bit5 e2 j then (1 <<< p2) else 0))

/-- Exact 3-bit quadratic-form vector (indexed by pairs `0 <= i < j < 3`) of
    `gm · chi5(a)` restricted to the `dim = 3` affine flat. -/
def qvec3 (e1 e2 r1 r2 gm : Nat) : Nat :=
  let a0 := flat2Base e1 e2 r1 r2
  match flat2Basis e1 e2 with
  | [v0, v1, v2] =>
    (if d2Par gm a0 v0 v1 then 1 else 0) +
    (if d2Par gm a0 v0 v2 then 2 else 0) +
    (if d2Par gm a0 v1 v2 then 4 else 0)
  | _ => 0

/-- `(r1, r2)`-independent fast equivalent of `qvec3`. -/
def qvec3Fast (e1 e2 gm : Nat) : Nat :=
  match flat2Basis e1 e2 with
  | [v0, v1, v2] =>
    (if chi5ParBilin gm v0 v1 then 1 else 0) +
    (if chi5ParBilin gm v0 v2 then 2 else 0) +
    (if chi5ParBilin gm v1 v2 then 4 else 0)
  | _ => 0

private theorem qvec3_eq_fast (e1 e2 r1 r2 gm : Nat) :
    qvec3 e1 e2 r1 r2 gm = qvec3Fast e1 e2 gm := by
  unfold qvec3 qvec3Fast
  simp only [d2Par_eq_bilin]

/-- Quadratic rank of all 5 `chi5` output bits on a `dim = 3` flat. -/
def chi5QuadRankDim3 (e1 e2 r1 r2 : Nat) : Nat :=
  gf2Rank6 [qvec3 e1 e2 r1 r2 1, qvec3 e1 e2 r1 r2 2, qvec3 e1 e2 r1 r2 4,
            qvec3 e1 e2 r1 r2 8, qvec3 e1 e2 r1 r2 16]

/-- The 5 non-adjacent coordinate pairs `(k, k+2 mod 5)` in canonical RREF order. -/
def isNonAdjCoordPair (e1 e2 : Nat) : Bool :=
  (e1 == 1 && e2 == 4) || (e1 == 2 && e2 == 8) || (e1 == 4 && e2 == 16) ||
  (e1 == 1 && e2 == 8) || (e1 == 2 && e2 == 16)

/-- Theorem 8: Exhaustive `dim = 3` (`2`-bit) lower bound on the quadratic rank
    of all 5 outputs of `chi5` — checked across every canonical 2-row RREF
    constraint `(e1, e2, r1, r2)` (`e1 < e2`, `msb5 e1 < msb5 e2`, bit `msb5 e1`
    cleared in `e2`, covering all 155 codimension-2 subspaces × 4 RHS = 620 flats).
    Confirms `quad_rank >= 1` for all 620 flats, and `quad_rank = 1` is achieved
    EXACTLY by the 20 flats from the 5 non-adjacent coordinate pairs (`v4`'s family).

    Practical Use: Proves that `Zz-Crypt` `v4`'s 20 options per `lm == 31` passive
    row are the UNIQUE `dim = 3` flats achieving minimum quadratic rank 1, and no
    `dim = 3` flat can linearize all 5 outputs of `chi5`. -/
theorem chi5_dim3_min_quad_rank_is_1_unique_20 :
    ((List.range 31).all (fun i1 =>
      let e1 := i1 + 1
      let p1 := msb5 e1
      (List.range 31).all (fun i2 =>
        let e2 := i2 + 1
        let p2 := msb5 e2
        if !(e1 < e2 && p1 < p2 && !bit5 e2 p1) then true
        else
          [0, 1].all (fun r1 =>
            [0, 1].all (fun r2 =>
              let rk := chi5QuadRankDim3 e1 e2 r1 r2
              rk >= 1 && ((rk == 1) == isNonAdjCoordPair e1 e2)))))) = true := by
  simp only [chi5QuadRankDim3, qvec3_eq_fast]
  decide

#print axioms d2Par_eq_bilin
#print axioms chi5_single_bit_linearizes_two_outputs
#print axioms chi5_parity_constraint_linearizes_one_output
#print axioms chi5_dim4_min_quad_rank_is_3
#print axioms chi5_single_mask_1bit_iff_wt1_or_adj2
#print axioms chi5_v4_2bit_exact_eval
#print axioms chi5_is_bijection
#print axioms v5_dof_and_deff_law
#print axioms v5_1bit_tradeoff_shift
#print axioms chi5_dim3_min_quad_rank_is_1_unique_20

end Sha3R6V5Passive
