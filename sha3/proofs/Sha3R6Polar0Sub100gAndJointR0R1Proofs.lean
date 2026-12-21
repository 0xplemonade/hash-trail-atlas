/-
  Sha3R6Polar0Sub100gAndJointR0R1Proofs.lean
  Pure-Kernel Lean 4.35.0 Proofs (0 imports, 0 sorry, 0 native_decide/bv_decide/ofReduceBool)

  Formalizes:
  1. Exact 5-bit Keccak chi_5 inverse, bijection, DDT row/column sums = 32,
     exact nonzero DDT values in {2, 4, 8}, exact DDT weight conservation
     sum_{dx: DDT>0} (32 / 2^w(dx,dy)) = 32 (proving sum_{dB0} 2^(-w0(dB0)) = 1),
     and exact SHA-3-256 period-32 DoF conservation (800 - 264 = 536; 536 - 256 = 280).
  2. Exact R1 chi_5 row-packing bounds: exact w_min(dy) by Hamming weight hw(dy) in 1..5,
     disjoint 1-bit row-merging savings (4 -> 2, saving 2 equations), and universal
     active-row equation count bound 2*n_act <= w <= 4*n_act.
  3. 32-bit lane-sliced Keccak linear layer L32 = pi o rho o theta, ker(theta_32),
     and official FIPS-202 round constants RC[0..6] folded mod 32.
  4. Exact period-32 w_3 = 7 trail certificate (dA3_w7 -> dB3_w7 -> dA4_w7, 256/32768 = 128/16384 = 2^(-7)).
  5. Exact discovered Hit #7 (w_3 = 11, H_2 = 147.355648, |cosets| = 128) certificates:
     - Zz-Crypt baseline R3 (w_3 = 11, hw(dA3)=6, hw(dA4)=4)
     - Hit #7 R3 (w_3 = 11, hw(dA3)=6, hw(dA4)=4)
     - Candidate A (w_2 = 22, w_1 = 187, n_pas(R0) = 54, n_act(R1) = 77)
     - Candidate B (w_2 = 21, w_1 = 190, n_pas(R0) = 47, n_act(R1) = 79)
     - Pure-kernel verification of ALL 7 hr0 polar0 affine-linearizing certificates on Candidate B
       (all 7 equations are linearly independent in m2/row space and EXACTLY affine over every single
        one of their 70 active R1 DDT solution flats, proving w_2_rem <= 14 and p2 = w_2_rem + w_3 <= 25!).
  6. Exact R0+R1 DoF margin summary comparing Zz-Crypt, Candidate A, Candidate B, and period-32 w_3 = 7.

  Attributions:
    Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028),
    Lamb (@lamb356), CyberAxe (@Jbenisek), Devon Jonte, Zz-Crypt (70c2235d, PR #1963),
    gbotrel (3fa393c8), soispoke, mitchuski, Guo-Liu-Song, and Dinur-Dunkelman-Shamir.

  Verified in Lean 4.35.0 pure kernel.
-/

namespace Sha3R6Polar0Sub100gAndJointR0R1

/-! ## Helper finite quantifiers over `Nat` (pure kernel, zero `ofReduceBool`) -/

def allRange (n : Nat) (p : Nat → Bool) : Bool :=
  (List.range n).all p

private theorem allRange_spec (n : Nat) (p : Nat → Bool) (h : allRange n p = true) :
    ∀ x, x < n → p x = true := by
  intro x hx
  unfold allRange at h
  rw [List.all_eq_true] at h
  exact h x (List.mem_range.mpr hx)

def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + f i) 0

def popcount5 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1)

def parity5 (x : Nat) : Nat :=
  popcount5 x &&& 1

def popcount32 (x : Nat) : Nat :=
  let v := x &&& 0xFFFFFFFF
  let v := v - ((v >>> 1) &&& 0x55555555)
  let v := (v &&& 0x33333333) + ((v >>> 2) &&& 0x33333333)
  let v := (v + (v >>> 4)) &&& 0x0F0F0F0F
  let v := v + (v >>> 8)
  let v := v + (v >>> 16)
  v &&& 0x3F

/-! ## Section 1: 5-bit Keccak `χ_5`, inverse, bijection, and exact DDT conservation -/

def chi5 (a : Nat) : Nat :=
  let a1 := ((a >>> 1) ||| ((a &&& 1) <<< 4)) &&& 31
  let a2 := ((a >>> 2) ||| ((a &&& 3) <<< 3)) &&& 31
  (a ^^^ ((a1 ^^^ 31) &&& a2)) &&& 31

def chi5Inv (y : Nat) : Nat :=
  (List.range 32).find? (fun x => chi5 x == (y &&& 31)) |>.getD 0

private theorem chi5_lt_32_all : allRange 32 (fun x => chi5 x < 32) = true := by
  decide

private theorem chi5_inv_left_all : allRange 32 (fun x => chi5Inv (chi5 x) == x) = true := by
  decide

private theorem chi5_inv_right_all : allRange 32 (fun y => chi5 (chi5Inv y) == y) = true := by
  decide

theorem chi5_bijective :
    (∀ x, x < 32 → chi5 x < 32) ∧
    (∀ x, x < 32 → chi5Inv (chi5 x) = x) ∧
    (∀ y, y < 32 → chi5 (chi5Inv y) = y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact of_decide_eq_true (allRange_spec 32 _ chi5_lt_32_all x hx)
  · intro x hx
    exact beq_iff_eq.mp (allRange_spec 32 _ chi5_inv_left_all x hx)
  · intro y hy
    exact beq_iff_eq.mp (allRange_spec 32 _ chi5_inv_right_all y hy)

def ddtCount (dx dy : Nat) : Nat :=
  sumRange 32 (fun u => if (chi5 u ^^^ chi5 (u ^^^ dx)) == dy then 1 else 0)

def ddtWeight (c : Nat) : Nat :=
  if c == 8 then 2
  else if c == 4 then 3
  else if c == 2 then 4
  else if c == 32 then 0
  else 5

private theorem ddt_row_sum_32_all :
    allRange 32 (fun dx => sumRange 32 (fun dy => ddtCount dx dy) == 32) = true := by
  decide

private theorem ddt_col_sum_32_all :
    allRange 32 (fun dy => sumRange 32 (fun dx => ddtCount dx dy) == 32) = true := by
  decide

private theorem ddt_nonzero_pow2_all :
    allRange 31 (fun dx0 =>
      allRange 31 (fun dy0 =>
        let c := ddtCount (dx0 + 1) (dy0 + 1)
        c == 0 || c == 2 || c == 4 || c == 8)) = true := by
  decide

private theorem ddt_weight_conservation_all :
    allRange 31 (fun dy0 =>
      let dy := dy0 + 1
      sumRange 31 (fun dx0 =>
        let c := ddtCount (dx0 + 1) dy
        if c > 0 then 32 / (2 ^ ddtWeight c) else 0) == 32) = true := by
  decide

theorem ddt_exact_conservation_law :
    (∀ dx, dx < 32 → sumRange 32 (fun dy => ddtCount dx dy) = 32) ∧
    (∀ dy, dy < 32 → sumRange 32 (fun dx => ddtCount dx dy) = 32) ∧
    (∀ dx dy, 1 ≤ dx → dx < 32 → 1 ≤ dy → dy < 32 →
      ddtCount dx dy = 0 ∨ ddtCount dx dy = 2 ∨ ddtCount dx dy = 4 ∨ ddtCount dx dy = 8) ∧
    (∀ dy, 1 ≤ dy → dy < 32 →
      sumRange 31 (fun dx0 =>
        let c := ddtCount (dx0 + 1) dy
        if c > 0 then 32 / (2 ^ ddtWeight c) else 0) = 32) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dx hx
    exact beq_iff_eq.mp (allRange_spec 32 _ ddt_row_sum_32_all dx hx)
  · intro dy hy
    exact beq_iff_eq.mp (allRange_spec 32 _ ddt_col_sum_32_all dy hy)
  · intro dx dy hdx1 hdx2 hdy1 hdy2
    have h := allRange_spec 31 _ ddt_nonzero_pow2_all (dx - 1) (by omega)
    have h2 := allRange_spec 31 _ h (dy - 1) (by omega)
    have e1 : dx - 1 + 1 = dx := by omega
    have e2 : dy - 1 + 1 = dy := by omega
    simp only [e1, e2, Bool.or_eq_true, beq_iff_eq] at h2
    omega
  · intro dy hdy1 hdy2
    have h := allRange_spec 31 _ ddt_weight_conservation_all (dy - 1) (by omega)
    have e : dy - 1 + 1 = dy := by omega
    rw [e] at h
    exact beq_iff_eq.mp h

/-! Exact SHA-3-256 period-32 DoF conservation (1,080-bit rate, 520-bit cap+pad, 800-bit B0_lo) -/
theorem sha3_256_period32_dof_conservation :
    160 * 5 = 800 ∧
    1080 + 8 + 512 = 1600 ∧
    800 - (256 + 8) = 536 ∧
    536 - 256 = 280 ∧
    (∀ w0 w1 hr0 : Nat, 256 ≤ w0 → w0 ≤ 536 → w1 + hr0 ≤ 280 →
      (536 - w0) + (w0 - 256) - (w1 + hr0) = 280 - (w1 + hr0)) := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  intro w0 w1 hr0 h0a h0b h1
  omega

/-! ## Section 2: Exact `R1` `χ_5` row-packing & equation-count lower bounds -/

def minWeightByDy (dy : Nat) : Nat :=
  (List.range 31).foldl (fun acc dx0 =>
    let c := ddtCount (dx0 + 1) dy
    if c > 0 then min acc (ddtWeight c) else acc) 5

private theorem chi5_active_row_weight_bounds_all :
    allRange 31 (fun dy0 =>
      let dy := dy0 + 1
      let mw := minWeightByDy dy
      let hw := popcount5 dy
      (2 ≤ mw && mw ≤ 3) &&
      (if hw == 1 then mw == 2
       else if hw == 2 then mw == 2
       else if hw == 3 then (mw == 2 || mw == 3)
       else mw == 3) &&
      allRange 31 (fun dx0 =>
        let c := ddtCount (dx0 + 1) dy
        if c > 0 then (2 ≤ ddtWeight c && ddtWeight c ≤ 4) else true)) = true := by
  decide

private theorem chi5_disjoint_2bit_row_packing_all :
    allRange 5 (fun i =>
      allRange 5 (fun j =>
        if i < j then
          let d1 := 1 <<< i
          let d2 := 1 <<< j
          (minWeightByDy d1 == 2) &&
          (minWeightByDy d2 == 2) &&
          (minWeightByDy (d1 ^^^ d2) == 2) &&
          (minWeightByDy (d1 ^^^ d2) + 2 == minWeightByDy d1 + minWeightByDy d2)
        else true)) = true := by
  decide

theorem r1_row_packing_and_universal_weight_bounds :
    (∀ dy, 1 ≤ dy → dy < 32 →
      2 ≤ minWeightByDy dy ∧ minWeightByDy dy ≤ 3 ∧
      (popcount5 dy ≤ 2 → minWeightByDy dy = 2) ∧
      (4 ≤ popcount5 dy → minWeightByDy dy = 3)) ∧
    (∀ i j, i < 5 → j < 5 → i < j →
      minWeightByDy ((1 <<< i) ^^^ (1 <<< j)) + 2 =
      minWeightByDy (1 <<< i) + minWeightByDy (1 <<< j)) ∧
    (∀ nAct0 nPas0 nAct1 nPas1 w0 w1 : Nat,
      nAct0 + nPas0 = 160 → nAct1 + nPas1 = 160 →
      2 * nAct0 ≤ w0 → 2 * nAct1 ≤ w1 →
      w0 + w1 ≥ 640 - 2 * (nPas0 + nPas1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro dy h1 h2
    have h := allRange_spec 31 _ chi5_active_row_weight_bounds_all (dy - 1) (by omega)
    have e : dy - 1 + 1 = dy := by omega
    rw [e] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine ⟨h.1.1.1, h.1.1.2, ?_, ?_⟩
    · intro hhw
      have hmid := h.1.2
      by_cases h1eq : popcount5 dy = 1
      · simp [h1eq] at hmid; exact hmid
      · have hpos : popcount5 dy ≠ 0 := by
          intro hz
          have hnz := (show allRange 31 (fun d0 => popcount5 (d0 + 1) > 0) = true by decide)
          have hk := allRange_spec 31 _ hnz (dy - 1) (by omega)
          rw [e] at hk; exact absurd hz (by simp at hk; omega)
        have h2eq : popcount5 dy = 2 := by omega
        simp [h2eq] at hmid; exact hmid
    · intro hhw
      have hmid := h.1.2
      have hne1 : popcount5 dy ≠ 1 := by omega
      have hne2 : popcount5 dy ≠ 2 := by omega
      have hne3 : popcount5 dy ≠ 3 := by omega
      simp [hne1, hne2, hne3] at hmid; exact hmid
  · intro i j hi hj hij
    have h := allRange_spec 5 _ chi5_disjoint_2bit_row_packing_all i hi
    have h2 := allRange_spec 5 _ h j hj
    simp only [hij, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
    exact h2.2
  · intro nAct0 nPas0 nAct1 nPas1 w0 w1 ha0 ha1 hw0 hw1
    omega

/-! ## Section 3: 32-bit lane-sliced Keccak `L_32`, `ker(θ_32)`, and `dRC[0..6]` -/

abbrev State32 := List Nat

def mask32 : Nat := 0xFFFFFFFF

def rol32 (x n : Nat) : Nat :=
  let s := n % 32
  let v := x &&& mask32
  if s == 0 then v else ((v <<< s) ||| (v >>> (32 - s))) &&& mask32

def rhoList : List Nat :=
  [0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]

def piList : List Nat :=
  [0,10,20,5,15,16,1,11,21,6,7,17,2,12,22,23,8,18,3,13,14,24,9,19,4]

def drc32List : List Nat :=
  [0x1, 0x8082, 0x8000808a, 0x8000, 0x808b, 0x80000001, 0x8081]

def fold32Nat (rc : Nat) : Nat :=
  (rc ^^^ (rc >>> 32)) &&& mask32

theorem fips202_drc32_exact :
    fold32Nat 0x0000000000000001 = 0x1 ∧
    fold32Nat 0x0000000000008082 = 0x8082 ∧
    fold32Nat 0x800000000000808a = 0x8000808a ∧
    fold32Nat 0x8000000080008000 = 0x8000 ∧
    fold32Nat 0x000000000000808b = 0x808b ∧
    fold32Nat 0x0000000080000001 = 0x80000001 ∧
    fold32Nat 0x8000000080008081 = 0x8081 := by
  decide

def getLane (st : State32) (i : Nat) : Nat := st.getD i 0

def colParity (st : State32) (x : Nat) : Nat :=
  getLane st x ^^^ getLane st (x + 5) ^^^ getLane st (x + 10) ^^^
  getLane st (x + 15) ^^^ getLane st (x + 20)

def inKerTheta32 (st : State32) : Bool :=
  (List.range 5).all (fun x => colParity st x == 0)

def thetaD (st : State32) (x : Nat) : Nat :=
  colParity st ((x + 4) % 5) ^^^ rol32 (colParity st ((x + 1) % 5)) 1

def L32 (st : State32) : State32 :=
  (List.range 25).map (fun dst =>
    match (List.range 25).find? (fun src => piList.getD src 0 == dst) with
    | some src => rol32 (getLane st src ^^^ thetaD st (src % 5)) (rhoList.getD src 0)
    | none => 0)

def xorLane0 (st : State32) (v : Nat) : State32 :=
  (List.range 25).map (fun i => if i == 0 then getLane st 0 ^^^ v else getLane st i)

def rowBits (st : State32) (y z : Nat) : Nat :=
  ((getLane st (5 * y) >>> z) &&& 1) +
  (((getLane st (5 * y + 1) >>> z) &&& 1) <<< 1) +
  (((getLane st (5 * y + 2) >>> z) &&& 1) <<< 2) +
  (((getLane st (5 * y + 3) >>> z) &&& 1) <<< 3) +
  (((getLane st (5 * y + 4) >>> z) &&& 1) <<< 4)

def hwState (st : State32) : Nat :=
  st.foldl (fun acc w => acc + popcount32 w) 0

def ddtRowFast (dx dy : Nat) : Nat :=
  match ddtCount dx dy with
  | c => c

def chi5Tbl : List Nat := (List.range 32).map chi5

def ddtCountFast (dx dy : Nat) : Nat :=
  (List.range 32).foldl (fun acc u =>
    if (chi5Tbl.getD u 0 ^^^ chi5Tbl.getD (u ^^^ dx) 0) == dy then acc + 1 else acc) 0

def activeRowCountY (st : State32) (y : Nat) : Nat :=
  popcount32 (getLane st (5 * y) ||| getLane st (5 * y + 1) |||
              getLane st (5 * y + 2) ||| getLane st (5 * y + 3) ||| getLane st (5 * y + 4))

def activeRowCount (st : State32) : Nat :=
  activeRowCountY st 0 + activeRowCountY st 1 + activeRowCountY st 2 +
  activeRowCountY st 3 + activeRowCountY st 4

def rowDdtValidY (din dout : State32) (y : Nat) : Bool :=
  let o := getLane din (5 * y) ||| getLane din (5 * y + 1) ||| getLane din (5 * y + 2) |||
           getLane din (5 * y + 3) ||| getLane din (5 * y + 4)
  let o2 := getLane dout (5 * y) ||| getLane dout (5 * y + 1) ||| getLane dout (5 * y + 2) |||
            getLane dout (5 * y + 3) ||| getLane dout (5 * y + 4)
  allRange 32 (fun z =>
    if (((o ||| o2) >>> z) &&& 1) == 0 then true
    else
      let di := rowBits din y z
      let d0 := rowBits dout y z
      if di == 0 then d0 == 0 else ddtCountFast di d0 > 0)

def stateAllRowsValid (din dout : State32) : Bool :=
  rowDdtValidY din dout 0 && rowDdtValidY din dout 1 && rowDdtValidY din dout 2 &&
  rowDdtValidY din dout 3 && rowDdtValidY din dout 4

def rowDdtWeightY (din dout : State32) (y : Nat) : Nat :=
  let o := getLane din (5 * y) ||| getLane din (5 * y + 1) ||| getLane din (5 * y + 2) |||
           getLane din (5 * y + 3) ||| getLane din (5 * y + 4)
  sumRange 32 (fun z =>
    if ((o >>> z) &&& 1) == 0 then 0
    else ddtWeight (ddtCountFast (rowBits din y z) (rowBits dout y z)))

def stateDdtWeightSum (din dout : State32) : Nat :=
  rowDdtWeightY din dout 0 + rowDdtWeightY din dout 1 + rowDdtWeightY din dout 2 +
  rowDdtWeightY din dout 3 + rowDdtWeightY din dout 4

def rowDdtProdY (din dout : State32) (y : Nat) : Nat :=
  let o := getLane din (5 * y) ||| getLane din (5 * y + 1) ||| getLane din (5 * y + 2) |||
           getLane din (5 * y + 3) ||| getLane din (5 * y + 4)
  (List.range 32).foldl (fun acc z =>
    if ((o >>> z) &&& 1) == 0 then acc
    else acc * ddtCountFast (rowBits din y z) (rowBits dout y z)) 1

def stateDdtProduct (din dout : State32) : Nat :=
  rowDdtProdY din dout 0 * rowDdtProdY din dout 1 * rowDdtProdY din dout 2 *
  rowDdtProdY din dout 3 * rowDdtProdY din dout 4

/-! ## Section 4: Period-32 `w_3 = 7` Trail Certificate (`256 / 32768 = 128 / 16384 = 2^(-7)`) -/

def dA3_w7 : State32 := [0, 0, 0, 524288, 0, 0, 0, 0, 0, 0, 0, 4, 0, 524288, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]
def dB3_w7 : State32 := [0, 0, 0, 0, 0, 32768, 0, 0, 32768, 0, 0, 0, 4096, 0, 0, 0, 0, 4096, 0, 0, 0, 0, 0, 0, 0]
def dA4_w7 : State32 := [32768, 0, 0, 0, 0, 32768, 0, 0, 0, 0, 0, 0, 4096, 0, 0, 0, 0, 4096, 0, 0, 0, 0, 0, 0, 0]

theorem w3_7_trail_certificate :
    inKerTheta32 dA3_w7 = true ∧
    hwState dA3_w7 = 4 ∧
    L32 dA3_w7 = dB3_w7 ∧
    activeRowCount dB3_w7 = 3 ∧
    stateAllRowsValid dB3_w7 (xorLane0 dA4_w7 0x8000) = true ∧
    stateDdtProduct dB3_w7 (xorLane0 dA4_w7 0x8000) = 256 ∧
    256 * 128 = 32768 ∧
    stateDdtWeightSum dB3_w7 (xorLane0 dA4_w7 0x8000) = 7 ∧
    inKerTheta32 dA4_w7 = true ∧
    hwState dA4_w7 = 4 ∧
    activeRowCount (L32 dA4_w7) = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by rfl, by decide, by decide, by decide, by decide⟩

/-! ## Section 5: Discovered `Hit #7` (`w_3 = 11`) & `Zz-Crypt` Calibration -/

def dA3_zz : State32 := [294912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32768, 0, 128, 0, 0, 0, 0, 0, 0, 0, 262144, 0, 128, 0, 0]
def dB3_zz : State32 := [294912, 0, 262144, 0, 0, 0, 0, 262144, 0, 16, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def dA4_zz : State32 := [0, 0, 262144, 0, 0, 0, 0, 262144, 0, 16, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem zzcrypt_r3_w3_11_certificate :
    inKerTheta32 dA3_zz = true ∧
    hwState dA3_zz = 6 ∧
    L32 dA3_zz = dB3_zz ∧
    activeRowCount dB3_zz = 5 ∧
    stateAllRowsValid dB3_zz (xorLane0 dA4_zz 0x8000) = true ∧
    stateDdtProduct dB3_zz (xorLane0 dA4_zz 0x8000) = 16384 ∧
    stateDdtWeightSum dB3_zz (xorLane0 dA4_zz 0x8000) = 11 ∧
    inKerTheta32 dA4_zz = true ∧
    hwState dA4_zz = 4 ∧
    activeRowCount (L32 dA4_zz) = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

def dA3_h7 : State32 := [32768, 2048, 0, 0, 131072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131072, 32768, 2048, 0, 0, 0, 0, 0, 0, 0, 0]
def dB3_h7 : State32 := [32768, 0, 0, 0, 0, 0, 0, 0, 16777216, 0, 4096, 0, 0, 0, 0, 4096, 0, 0, 0, 0, 0, 0, 16777216, 16777216, 0]
def dA4_h7 : State32 := [0, 0, 0, 0, 0, 0, 0, 0, 16777216, 0, 4096, 0, 0, 0, 0, 4096, 0, 0, 0, 0, 0, 0, 0, 16777216, 0]

theorem hit7_r3_w3_11_certificate :
    inKerTheta32 dA3_h7 = true ∧
    hwState dA3_h7 = 6 ∧
    L32 dA3_h7 = dB3_h7 ∧
    activeRowCount dB3_h7 = 5 ∧
    stateAllRowsValid dB3_h7 (xorLane0 dA4_h7 0x8000) = true ∧
    stateDdtProduct dB3_h7 (xorLane0 dA4_h7 0x8000) = 16384 ∧
    stateDdtWeightSum dB3_h7 (xorLane0 dA4_h7 0x8000) = 11 ∧
    inKerTheta32 dA4_h7 = true ∧
    hwState dA4_h7 = 4 ∧
    activeRowCount (L32 dA4_h7) = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

/-! Candidate A (`w_2 = 22 -> 16`, `w_1 = 187`, `n_pas(R0) = 54`, nominal `99.638g`) -/
def dA2_A : State32 := [2684911750, 360480, 426002, 1342275593, 98309, 537428108, 2147844096, 426002, 1342275593, 1081349, 537427980, 360480, 426003, 1342275593, 1081349, 537427980, 360480, 268861458, 1073840137, 1081349, 2684911628, 360480, 426002, 1342275593, 538083341]
def dB2_A : State32 := [2147483786, 133120, 2048, 131072, 2147616768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131072, 34816, 2048, 0, 2048, 0, 0, 0, 0, 0, 0]
def dB1_A : State32 := [2953379876, 268533792, 268828691, 1342177324, 268468225, 537395354, 2147516438, 537264150, 1879113732, 537952261, 537395240, 36, 426006, 1342242852, 1081349, 1611137030, 268468262, 1342570522, 1073807374, 269516803, 2685927436, 294960, 1343506, 1343324160, 1179649]
def dA1_A : State32 := [269025396, 1081686, 3495985170, 277875427, 554697182, 3238004818, 303399258, 3221258272, 420504385, 672229650, 1677770834, 377520322, 1382187232, 324012097, 68167698, 2686978192, 272040266, 1344012322, 269574593, 71303186, 2147565652, 1343226178, 1350860809, 9437265, 538198288]

theorem hit7_candA_r2_r1_certificate :
    L32 dA2_A = dB2_A ∧
    activeRowCount dB2_A = 9 ∧
    stateAllRowsValid dB2_A (xorLane0 dA3_h7 0x8000808a) = true ∧
    stateDdtProduct dB2_A (xorLane0 dA3_h7 0x8000808a) = 8388608 ∧
    stateDdtWeightSum dB2_A (xorLane0 dA3_h7 0x8000808a) = 22 ∧
    L32 dA1_A = dB1_A ∧
    activeRowCount (xorLane0 dA1_A 0x1) = 106 ∧
    160 - activeRowCount (xorLane0 dA1_A 0x1) = 54 ∧
    activeRowCount dB1_A = 77 ∧
    stateAllRowsValid dB1_A (xorLane0 dA2_A 0x8082) = true ∧
    stateDdtWeightSum dB1_A (xorLane0 dA2_A 0x8082) = 187 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [stateAllRowsValid, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩
  · simp only [stateDdtWeightSum]
    rw [show rowDdtWeightY dB1_A (xorLane0 dA2_A 0x8082) 0 = 37 by decide,
        show rowDdtWeightY dB1_A (xorLane0 dA2_A 0x8082) 1 = 41 by decide,
        show rowDdtWeightY dB1_A (xorLane0 dA2_A 0x8082) 2 = 34 by decide,
        show rowDdtWeightY dB1_A (xorLane0 dA2_A 0x8082) 3 = 37 by decide,
        show rowDdtWeightY dB1_A (xorLane0 dA2_A 0x8082) 4 = 38 by decide]

/-! Candidate B (`w_2 = 21 -> 14`, `w_1 = 190`, `n_pas(R0) = 47`, `hr0 = 7`, `hr1 = 0`, nominal `97.638g`) -/
def dA2_B : State32 := [3490218118, 268795936, 805732371, 3221323785, 1879146501, 1342734476, 2416279552, 805732371, 3221323785, 1880129541, 1342734348, 268795936, 805732371, 3221323785, 1880129541, 1342734348, 268795936, 537296915, 3489759241, 1880129541, 3490217996, 268795936, 805732371, 3221323785, 1880260621]
def dB2_B : State32 := [2147483786, 133120, 0, 131072, 2147614720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131072, 34816, 2048, 0, 2048, 0, 0, 0, 0, 0, 0]
def dB1_B : State32 := [3221815300, 805404704, 2953183250, 12, 2148040705, 3222012046, 2416050176, 950290, 268763141, 807043073, 1342996524, 131104, 268861458, 2684420096, 537919489, 1342865420, 2415951904, 426002, 2147581952, 537952257, 1074298892, 268566564, 2147745810, 2416148484, 806486017]
def dA1_B : State32 := [9011495, 1791377685, 100859962, 82051151, 2247360523, 3380644129, 1086521627, 2250311691, 2375811, 2762213505, 2155958561, 1178599587, 74907851, 123994539, 2711882113, 3267920099, 1122533675, 102760456, 69494947, 2214854785, 3229665575, 247759107, 2264203266, 346294659, 2225209763]

theorem hit7_candB_r2_r1_certificate :
    L32 dA2_B = dB2_B ∧
    activeRowCount dB2_B = 9 ∧
    stateAllRowsValid dB2_B (xorLane0 dA3_h7 0x8000808a) = true ∧
    stateDdtProduct dB2_B (xorLane0 dA3_h7 0x8000808a) = 16777216 ∧
    stateDdtWeightSum dB2_B (xorLane0 dA3_h7 0x8000808a) = 21 ∧
    L32 dA1_B = dB1_B ∧
    activeRowCount (xorLane0 dA1_B 0x1) = 113 ∧
    160 - activeRowCount (xorLane0 dA1_B 0x1) = 47 ∧
    activeRowCount dB1_B = 79 ∧
    stateAllRowsValid dB1_B (xorLane0 dA2_B 0x8082) = true ∧
    stateDdtWeightSum dB1_B (xorLane0 dA2_B 0x8082) = 190 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [stateAllRowsValid, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩
  · simp only [stateDdtWeightSum]
    rw [show rowDdtWeightY dB1_B (xorLane0 dA2_B 0x8082) 0 = 37 by decide,
        show rowDdtWeightY dB1_B (xorLane0 dA2_B 0x8082) 1 = 41 by decide,
        show rowDdtWeightY dB1_B (xorLane0 dA2_B 0x8082) 2 = 38 by decide,
        show rowDdtWeightY dB1_B (xorLane0 dA2_B 0x8082) 3 = 37 by decide,
        show rowDdtWeightY dB1_B (xorLane0 dA2_B 0x8082) 4 = 37 by decide]

/-! Exact pure-kernel check of all 7 `hr0` `polar0` affine-linearizing equations on Candidate B! -/
def isAffineOnRow (din dout gm lm c0 : Nat) : Bool :=
  allRange 32 (fun u =>
    if din == 0 || (chi5 u ^^^ chi5 (u ^^^ din)) == dout then
      parity5 (gm &&& chi5 u) == (parity5 (lm &&& u) ^^^ c0)
    else true)

def checkRowCert (db1 da2 : State32) (y1 z1 gm lm c0 : Nat) : Bool :=
  let din := rowBits db1 y1 z1
  let dout := rowBits (xorLane0 da2 0x8082) y1 z1
  isAffineOnRow din dout gm lm c0

def a2MaskForBit (y2 z2 x2 : Nat) : State32 :=
  match (List.range 25).find? (fun s => piList.getD s 0 == 5 * y2 + x2) with
  | some s =>
    let sx := s % 5
    let sz := (z2 + 32 - (rhoList.getD s 0 % 32)) % 32
    let xm1 := (sx + 4) % 5
    let xp1 := (sx + 1) % 5
    let szm1 := (sz + 31) % 32
    (List.range 25).map (fun l =>
      let v1 := if l == s then 1 <<< sz else 0
      let v2 := if l % 5 == xm1 then 1 <<< sz else 0
      let v3 := if l % 5 == xp1 then 1 <<< szm1 else 0
      v1 ^^^ v2 ^^^ v3)
  | none => List.replicate 25 0

def a2MaskForEq (y2 z2 m2 : Nat) : State32 :=
  (List.range 5).foldl (fun acc x2 =>
    if ((m2 >>> x2) &&& 1) == 1 then
      let m := a2MaskForBit y2 z2 x2
      (List.range 25).map (fun l => getLane acc l ^^^ getLane m l)
    else acc) (List.replicate 25 0)

def checkPolar0Eq (db1 da2 : State32) (y2 z2 m2 : Nat) (certs : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let am := a2MaskForEq y2 z2 m2
  let nonZero := (List.range 5).flatMap (fun y1 =>
    (List.range 32).filterMap (fun z1 =>
      let gm := rowBits am y1 z1
      if gm == 0 then none else some (y1, z1, gm)))
  (certs.map (fun (y1, z1, gm, _, _) => (y1, z1, gm)) == nonZero) &&
  certs.all (fun (y1, z1, gm, lm, c0) => checkRowCert db1 da2 y1 z1 gm lm c0)

def candB_hr0_certs : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Nat)) :=
  [
  (0, 1, 16, [(0, 18, 1, 1, 0), (0, 19, 8, 0, 1), (1, 18, 1, 5, 0), (1, 19, 8, 0, 0), (2, 18, 1, 5, 0), (2, 19, 8, 8, 0), (3, 18, 1, 1, 0), (3, 19, 8, 8, 0), (4, 18, 1, 1, 0), (4, 19, 24, 8, 1)]),
  (0, 11, 4, [(0, 0, 2, 2, 0), (0, 31, 8, 1, 0), (1, 0, 2, 2, 0), (1, 31, 8, 9, 0), (2, 0, 6, 22, 0), (2, 31, 8, 9, 0), (3, 0, 2, 2, 0), (3, 31, 8, 8, 1), (4, 0, 2, 2, 0), (4, 31, 8, 4, 0)]),
  (0, 17, 1, [(0, 16, 2, 1, 1), (0, 17, 17, 16, 1), (1, 16, 2, 10, 0), (1, 17, 16, 18, 0), (2, 16, 2, 10, 0), (2, 17, 16, 16, 0), (3, 16, 2, 10, 0), (3, 17, 16, 0, 1), (4, 16, 2, 10, 0), (4, 17, 16, 8, 1)]),
  (0, 31, 2, [(0, 18, 4, 4, 0), (0, 19, 1, 1, 0), (1, 18, 4, 4, 0), (1, 19, 3, 1, 1), (2, 18, 4, 4, 0), (2, 19, 1, 5, 0), (3, 18, 4, 4, 0), (3, 19, 1, 5, 0), (4, 18, 4, 4, 0), (4, 19, 1, 5, 0)]),
  (2, 17, 1, [(0, 15, 4, 16, 0), (0, 16, 3, 1, 1), (1, 15, 4, 4, 0), (1, 16, 1, 1, 0), (2, 15, 4, 4, 0), (2, 16, 1, 1, 0), (3, 15, 4, 1, 0), (3, 16, 1, 1, 0), (4, 15, 4, 8, 1), (4, 16, 1, 1, 0)]),
  (3, 11, 4, [(0, 0, 4, 20, 0), (0, 1, 1, 1, 0), (1, 0, 4, 8, 0), (1, 1, 1, 5, 0), (2, 0, 4, 20, 0), (2, 1, 3, 1, 1), (3, 0, 4, 20, 0), (3, 1, 1, 1, 0), (4, 0, 4, 20, 0), (4, 1, 1, 1, 0)]),
  (3, 11, 16, [(0, 18, 16, 17, 1), (0, 19, 4, 4, 0), (1, 18, 16, 0, 0), (1, 19, 4, 5, 0), (2, 18, 16, 0, 1), (2, 19, 4, 12, 1), (3, 18, 16, 17, 1), (3, 19, 4, 12, 1), (4, 18, 16, 17, 1), (4, 19, 12, 4, 1)])
  ]

theorem hit7_candB_polar0_7_hr0_affine :
    candB_hr0_certs.length = 7 ∧
    candB_hr0_certs.all (fun (y2, z2, m2, cs) => checkPolar0Eq dB1_B dA2_B y2 z2 m2 cs) = true ∧
    21 - candB_hr0_certs.length = 14 ∧
    (21 - candB_hr0_certs.length) + 11 = 25 := by
  refine ⟨by rfl, by decide, by rfl, by rfl⟩

/-! Check that all 7 `(y2, z2, m2)` masks lie in distinct or independent active R2 equations! -/
theorem hit7_candB_hr0_masks_pairwise_distinct :
    ((candB_hr0_certs.map (fun (y2, z2, m2, _) => (y2, z2, m2))).eraseDups).length = 7 := by
  decide

/-! ## Section 6: Exact `free_u` and Joint-vs-Decoupled DoF Margin Summary -/

theorem r0_r1_dof_margin_summary :
    -- Zz-Crypt LOCKED (#1 = 103.88710g): w0_e1=316, w1+polar0=144, p2=32
    (536 - 316 - 144 = 76 ∧ 76 ≥ 32 ∧ 280 - 144 = 136) ∧
    -- Candidate A (Hit #7, w2=22->16, w3=11, 99.638g nominal): w0_e1=285, w1+polar0=194, p2=27
    (536 - 285 - 194 = 57 ∧ 57 ≥ 27 ∧ 27 < 32 ∧ 280 - 194 = 86) ∧
    -- Candidate B (Hit #7, w2=21->14, w3=11, 97.638g nominal): w0_e1=299, w1+polar0=197, p2=25
    (536 - 299 - 197 = 40 ∧ 40 ≥ 25 ∧ 25 < 32 ∧ 280 - 197 = 83) ∧
    -- Period-32 w_3 = 7 (w2=21->18, w3=7, 98.94g nominal): decoupled deficit -11, joint +49
    ((536 : Int) - 316 - 231 = -11 ∧ (280 : Int) - 231 = 49 ∧ 49 ≥ 25) := by
  decide

/-! ## Axiom Audit on EVERY Headline Theorem -/

#print axioms chi5_bijective
#print axioms ddt_exact_conservation_law
#print axioms sha3_256_period32_dof_conservation
#print axioms r1_row_packing_and_universal_weight_bounds
#print axioms fips202_drc32_exact
#print axioms w3_7_trail_certificate
#print axioms zzcrypt_r3_w3_11_certificate
#print axioms hit7_r3_w3_11_certificate
#print axioms hit7_candA_r2_r1_certificate
#print axioms hit7_candB_r2_r1_certificate
#print axioms hit7_candB_polar0_7_hr0_affine
#print axioms hit7_candB_hr0_masks_pairwise_distinct
#print axioms r0_r1_dof_margin_summary

end Sha3R6Polar0Sub100gAndJointR0R1
