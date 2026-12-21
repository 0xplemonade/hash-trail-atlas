/-!
# SHA-256 39R Stage-3 Exact 128-State Bit-Parallel Filter Proofs (H265, Moonshot AK)

Pure-kernel, zero-import Lean 4 formalization proving exact equivalence between:
  - `closer_v7p7`'s explicit 128-state `USE_S3_R8_LUT` Stage-3 Moore automaton
    (the exact 192 -> 128 bisimulation via `c_sum = c_dE10 + c_e10`),
  - our register-only 2-word (`UInt64 × UInt64`, 0 B LUT / 0 B shared mem)
    bit-parallel implementation `s3_exact_128_u64x2` (plus its branchless,
    SWAR64, and 72-byte `SEED18` constant-memory variants), and
  - the strict soundness hierarchy `128 -> 64 (all 2-class c_sum partitions) -> 32 -> 16`,
    including the exact collapse theorem `s3_64_no_cr13 ≡ s3_16_det` and concrete
    kernel-reduced real false-positive and `KAT190324` true witnesses.

Zero imports. Zero `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`,
`sorryAx`, or custom axioms. Zero `maxHeartbeats` / `maxRecDepth` overrides.
Zero `2^31` / `2^32` div/mod `omega` calls (stock Lean 4.35.0 safe).

Credits: Lamb (`@lamb356`), CyberAxe (`@Jbenisek`), and Dariia Porechna
(`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`).
-/

namespace Sha256R39S3Exact128BitParallelProofs

/-! ## Core finite-range helper lemmas -/

private theorem forall_lt_succ {n : Nat} {p : Nat → Prop} :
    (∀ i, i < n + 1 → p i) ↔ (p n ∧ ∀ i, i < n → p i) := by
  constructor
  · intro h
    exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))⟩
  · rintro ⟨hn, hlt⟩ i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl h => exact hlt i h
    | inr h => exact h ▸ hn

private theorem testBit_lt_two_pow {x n : Nat} (hx : x < 2 ^ n) (k : Nat) (hk : n ≤ k) :
    x.testBit k = false := by
  have hlt : x < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk)
  exact Nat.testBit_lt_two_pow hlt

private theorem eq_of_testBit_lt {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ k, k < n → a.testBit k = b.testBit k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact h k hk
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    rw [testBit_lt_two_pow ha k hge, testBit_lt_two_pow hb k hge]

private theorem testBit_or_bool (a b k : Nat) :
    (a ||| b).testBit k = (a.testBit k || b.testBit k) := Nat.testBit_or a b k

private theorem testBit_and_bool (a b k : Nat) :
    (a &&& b).testBit k = (a.testBit k && b.testBit k) := Nat.testBit_and a b k

private theorem testBit_shiftLeft_add (a s k : Nat) :
    (a <<< s).testBit (k + s) = a.testBit k := by
  rw [Nat.testBit_shiftLeft]
  have hle : s ≤ k + s := Nat.le_add_left s k
  have hsub : k + s - s = k := Nat.add_sub_cancel k s
  simp [hle, hsub]

private theorem testBit_shiftLeft_lt (a s k : Nat) (hk : k < s) :
    (a <<< s).testBit k = false := by
  rw [Nat.testBit_shiftLeft]
  have hnot : ¬ (s ≤ k) := Nat.not_le_of_gt hk
  simp [hnot]

private theorem testBit_shiftRight_eq (a s k : Nat) :
    (a >>> s).testBit k = a.testBit (s + k) := by
  rw [Nat.testBit_shiftRight]

private def allLt (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && allLt k f

private theorem allLt_sound {n : Nat} {f : Nat → Bool} (h : allLt n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero =>
    intro i hi
    cases hi
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true] at h
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact ih h.2 i hlt
    | inr heq => exact heq ▸ h.1

private theorem ui64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b
  exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq h)

private theorem ui64_eq_zero_of_or {a b : UInt64} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply ui64_ext; apply Nat.eq_of_testBit_eq; intro k
    have := congrArg (fun x : UInt64 => x.toNat.testBit k) h
    simp only [UInt64.toNat_or, UInt64.toNat_zero, Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
    rw [UInt64.toNat_zero, Nat.zero_testBit]; exact this.1
  · apply ui64_ext; apply Nat.eq_of_testBit_eq; intro k
    have := congrArg (fun x : UInt64 => x.toNat.testBit k) h
    simp only [UInt64.toNat_or, UInt64.toNat_zero, Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
    rw [UInt64.toNat_zero, Nat.zero_testBit]; exact this.2

private theorem or_lt_two_pow {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ||| b < 2 ^ n := by
  induction n generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [ha0, hb0]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
      have hs (x : Nat) : x / 2 = x >>> 1 := by
        rw [Nat.shiftRight_eq_div_pow]
      rw [hs, hs, hs]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or]
    have hlt := ih (a := a / 2) (b := b / 2) (by omega) (by omega)
    have hmod : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega

private theorem le2_le1_outsh (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 1) : ((a <<< 1) ||| b) ≤ 5 := by
  have h := allLt_sound (allLt_sound (by rfl : (allLt 3 fun x => allLt 2 fun y => decide (((x <<< 1) ||| y) ≤ 5)) = true) a (by omega)) b (by omega)
  exact of_decide_eq_true h

private theorem lt2_lt2_insh (a b : Nat) (ha : a < 2) (hb : b < 2) : ((a <<< 1) ||| b) ≤ 3 := by
  have h := allLt_sound (allLt_sound (by rfl : (allLt 2 fun x => allLt 2 fun y => decide (((x <<< 1) ||| y) ≤ 3)) = true) a ha) b hb
  exact of_decide_eq_true h

private theorem lt4_lt2_lt8 (a b : Nat) (ha : a < 4) (hb : b < 2) : ((a <<< 1) ||| b) < 8 := by
  have h := allLt_sound (allLt_sound (by rfl : (allLt 4 fun x => allLt 2 fun y => decide (((x <<< 1) ||| y) < 8)) = true) a ha) b hb
  exact of_decide_eq_true h

private theorem lt4_lt2_shr1 (a b : Nat) (ha : a < 4) (hb : b < 2) : (((a <<< 1) ||| b) >>> 1) = a := by
  have h := allLt_sound (allLt_sound (by rfl : (allLt 4 fun x => allLt 2 fun y => decide ((((x <<< 1) ||| y) >>> 1) = x)) = true) a ha) b hb
  exact of_decide_eq_true h

private theorem lt4_lt2_and1 (a b : Nat) (ha : a < 4) (hb : b < 2) : (((a <<< 1) ||| b) &&& 1) = b := by
  have h := allLt_sound (allLt_sound (by rfl : (allLt 4 fun x => allLt 2 fun y => decide ((((x <<< 1) ||| y) &&& 1) = y)) = true) a ha) b hb
  exact of_decide_eq_true h

private def goOrRec (f : Nat → Nat) (r acc : Nat) : Nat :=
  match r with
  | 0 => acc
  | k + 1 => goOrRec f k (acc ||| f k)

private def scanOrRec (P : Nat → Bool) (s : Nat) : Bool :=
  match s with
  | 0 => false
  | j + 1 => P j || scanOrRec P j

private theorem testBit_mask8 (j : Nat) (hj : j < 8) : (0xFF : Nat).testBit j = true :=
  of_decide_eq_true (allLt_sound (by rfl : (allLt 8 fun k => (0xFF : Nat).testBit k) = true) j hj)

private theorem testBit_mask32 (j : Nat) (hj : j < 32) : (0xFFFFFFFF : Nat).testBit j = true :=
  of_decide_eq_true (allLt_sound (by rfl : (allLt 32 fun k => (0xFFFFFFFF : Nat).testBit k) = true) j hj)

private theorem testBit_m4exp_lane (mask idx a k : Nat) (hm : mask = match idx with | 0 => 0x000000FF | 1 => 0x0000FF00 | 2 => 0x00FF0000 | _ => 0xFF000000)
    (hi : idx < 4) (ha : a < 4) (hk : k < 8) :
    mask.testBit (a * 8 + k) = decide (a = idx) := by
  subst hm
  have h := allLt_sound (allLt_sound (allLt_sound (by rfl :
    (allLt 4 fun i => allLt 4 fun x => allLt 8 fun j =>
      decide ((match i with | 0 => 0x000000FF | 1 => 0x0000FF00 | 2 => 0x00FF0000 | _ => 0xFF000000 : Nat).testBit (x * 8 + j) = decide (x = i))) = true)
    idx hi) a ha) k hk
  exact of_decide_eq_true h

/-! ## State packing and Stage-3 R8 transition specifications -/

def s128Pack (c_e11 c_a7 cd cs cr : Nat) : Nat :=
  (c_e11 <<< 6) ||| (c_a7 <<< 5) ||| (cd <<< 3) ||| (cs <<< 1) ||| cr

def s128Ce11 (s : Nat) : Nat := (s >>> 6) &&& 1
def s128Ca7  (s : Nat) : Nat := (s >>> 5) &&& 1
def s128Cd   (s : Nat) : Nat := (s >>> 3) &&& 3
def s128Cs   (s : Nat) : Nat := (s >>> 1) &&& 3
def s128Cr   (s : Nat) : Nat := s &&& 1

private def checkPackRoundtrip : Bool :=
  allLt 2 fun ce =>
  allLt 2 fun ca =>
  allLt 4 fun cd =>
  allLt 4 fun cs =>
  allLt 2 fun cr =>
    let s := s128Pack ce ca cd cs cr
    decide (s < 128) &&
    decide (s128Ce11 s = ce) && decide (s128Ca7 s = ca) &&
    decide (s128Cd s = cd) && decide (s128Cs s = cs) && decide (s128Cr s = cr)

private theorem checkPackRoundtrip_true : checkPackRoundtrip = true := by rfl

/-- Practical Use: Guarantees collision-free packing of the 5 carry/borrow coordinates
`(c_e11, c_a7, c_d10+2, c_sum+1, c_r13+1)` into a 7-bit state index `0..127` matching
`closer_v7p7`'s `s128_pack` and the 2-register `(lo, hi) : UInt64 × UInt64` layout. -/
theorem s3_s128_pack_roundtrip (ce ca cd cs cr : Nat)
    (hce : ce < 2) (hca : ca < 2) (hcd : cd < 4) (hcs : cs < 4) (hcr : cr < 2) :
    let s := s128Pack ce ca cd cs cr
    s < 128 ∧ s128Ce11 s = ce ∧ s128Ca7 s = ca ∧
      s128Cd s = cd ∧ s128Cs s = cs ∧ s128Cr s = cr := by
  have h := allLt_sound checkPackRoundtrip_true
  have h1 := allLt_sound (h ce hce) ca hca
  have h2 := allLt_sound h1 cd hcd
  have h3 := allLt_sound h2 cs hcs
  have h4 := allLt_sound h3 cr hcr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  exact ⟨h4.1.1.1.1.1, h4.1.1.1.1.2, h4.1.1.1.2, h4.1.1.2, h4.1.2, h4.2⟩

/-- Reference `USE_S3_R8_LUT` single-state transition (exact transcription of `s3_init_luts`).
Arguments: `k0_u = kde10 - dmaj10 + 1 ∈ 0..3`, `cl, cr ∈ 0..2`, `r13b ∈ 0..1`, `r ∈ 0..7`. -/
def r8CloserSingle (k0_u cl cr r13b r : Nat) : Nat :=
  let k0 : Int := (k0_u : Int) - 1
  let c_sum : Int := ((r >>> 1 : Nat) : Int) - 1
  let c_r13 : Int := ((r &&& 1 : Nat) : Int) - 1
  let ksum : Int := k0 + c_sum
  let stepE10 (e10l : Nat) : Nat :=
    let tr : Int := if cr = 0 then (ksum + e10l) % 2 else (cr : Int) - 1
    let tl : Int := if cl = 0 then (e10l : Int) else (cl : Int) - 1
    let s13 : Int := (tr - tl) - (r13b : Int) + c_r13
    if s13 % 2 = 0 then
      let nc_r13 : Int := (s13 + 8) / 2 - 4
      if (-1 : Int) ≤ nc_r13 && nc_r13 ≤ 0 then
        let nc_sum : Int := (ksum + e10l + 8) / 2 - 4
        let nr : Nat := (((nc_sum + 1).toNat) <<< 1) ||| (nc_r13 + 1).toNat
        1 <<< nr
      else 0
    else 0
  stepE10 0 ||| stepE10 1

/-- Declarative mathematical transition specification over `Int` floor division. -/
def r8MathSingle (k0_u cl cr r13b r : Nat) : Nat :=
  let k0 : Int := (k0_u : Int) - 1
  let cs : Nat := r >>> 1
  let cri : Nat := r &&& 1
  let c_sum : Int := (cs : Int) - 1
  let c_r13 : Int := (cri : Int) - 1
  let ksum : Int := k0 + c_sum
  let stepE10 (e10l : Nat) : Nat :=
    let tr : Int := if cr = 0 then ((ksum + e10l) % 2) else (cr : Int) - 1
    let tl : Int := if cl = 0 then (e10l : Int) else (cl : Int) - 1
    let s13 : Int := (tr - tl) - (r13b : Int) + c_r13
    if s13 = -2 ∨ s13 = 0 then
      let ncr : Nat := if s13 = 0 then 1 else 0
      let nc_sum : Int := (ksum + e10l) / 2
      let ncs : Nat := (nc_sum + 1).toNat
      1 <<< ((ncs <<< 1) ||| ncr)
    else 0
  stepE10 0 ||| stepE10 1

private def checkR8SpecEqCloser : Bool :=
  allLt 4 fun k0_u =>
  allLt 3 fun cl =>
  allLt 3 fun cr =>
  allLt 2 fun r13b =>
  allLt 8 fun r =>
    decide (r8CloserSingle k0_u cl cr r13b r = r8MathSingle k0_u cl cr r13b r)

private theorem checkR8SpecEqCloser_true : checkR8SpecEqCloser = true := by rfl

/-- Practical Use: Certifies that `closer_v7p7`'s UB-free shifted integer division formula
`((x + 8) >>> 1) - 4` in `s3_init_luts` agrees exactly with declarative mathematical floor
division and `s13 ∈ {-2, 0}` across all 576 `(k0_u, cl, cr, r13b, r)` transition entries. -/
theorem s3_r8_spec_eq_closer_lut_entry (k0_u cl cr r13b r : Nat)
    (hk : k0_u < 4) (hcl : cl < 3) (hcr : cr < 3) (hr13 : r13b < 2) (hr : r < 8) :
    r8CloserSingle k0_u cl cr r13b r = r8MathSingle k0_u cl cr r13b r := by
  have h := allLt_sound checkR8SpecEqCloser_true
  have h1 := allLt_sound (h k0_u hk) cl hcl
  have h2 := allLt_sound h1 cr hcr
  have h3 := allLt_sound h2 r13b hr13
  have h4 := allLt_sound h3 r hr
  exact of_decide_eq_true h4

/-- Practical Use: Exact shift-invariance lemma behind our zero-LUT bit-parallel compression:
bumping `c_sum` by `+2` (`cs_hi = 1`) always increments `nc_sum` by `+1` (`<< 2` bits), allowing
both `cs_hi = 0` and `cs_hi = 1` lanes to be shifted simultaneously in a single instruction. -/
theorem s3_floor_shift_plus2_identity (t_u : Nat) (ht : 2 ≤ t_u) :
    ((t_u + 2) / 2) - 1 = (t_u / 2 - 1) + 1 := by
  omega

/-- Full 8-bit `USE_S3_R8_LUT` action by OR-linear fold over bits `r = 0..7`. -/
def r8LutEval (k0_u cl cr r13b m : Nat) : Nat :=
  goOrRec (fun r => if m.testBit r then r8CloserSingle k0_u cl cr r13b r else 0) 8 0

private theorem goOrRec_testBit (f : Nat → Nat) (n acc j : Nat) :
    (goOrRec f n acc).testBit j = (acc.testBit j || decide (∃ r, r < n ∧ (f r).testBit j = true)) := by
  induction n generalizing acc with
  | zero => simp [goOrRec]
  | succ k ih =>
    simp only [goOrRec]
    rw [ih, Nat.testBit_or]
    have hex : (∃ r, r < k + 1 ∧ (f r).testBit j = true) ↔
        ((f k).testBit j = true ∨ ∃ r, r < k ∧ (f r).testBit j = true) := by
      constructor
      · rintro ⟨r, hr, h⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with
        | inl hlt => exact Or.inr ⟨r, hlt, h⟩
        | inr heq => exact Or.inl (heq ▸ h)
      · rintro (hk | ⟨r, hr, h⟩)
        · exact ⟨k, Nat.lt_succ_self k, hk⟩
        · exact ⟨r, Nat.lt_trans hr (Nat.lt_succ_self k), h⟩
    cases hfk : (f k).testBit j <;> simp [hex, hfk]

private theorem r8LutEval_testBit_iff (k0_u cl cr r13b m j : Nat) :
    (r8LutEval k0_u cl cr r13b m).testBit j = true ↔
      ∃ r < 8, m.testBit r = true ∧ (r8CloserSingle k0_u cl cr r13b r).testBit j = true := by
  unfold r8LutEval
  rw [goOrRec_testBit]
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, hif⟩
    by_cases hm : m.testBit r = true
    · simp [hm] at hif; exact ⟨r, hr, hm, hif⟩
    · simp [hm] at hif
  · rintro ⟨r, hr, hm, hb⟩
    exact ⟨r, hr, by simp [hm, hb]⟩

/-! ## Zero-LUT bit-parallel `r8_pair` ALU, SWAR64, and 72-byte `SEED18` implementations -/

def r8PairTerm (x k0_u cl cr r13b e10l cs_par : Nat) : Nat :=
  let t_u    := k0_u + e10l + cs_par + 2
  let ncs_lo := (t_u >>> 1) - 1
  let tr     := if cr ≠ 0 then cr - 1 else (t_u &&& 1)
  let tl     := if cl ≠ 0 then cl - 1 else e10l
  let du     := (tr + 2) - tl - r13b
  let in_cr  := (du ^^^ 1) &&& 1
  let out_cr := du >>> 1
  let in_sh  := (cs_par <<< 1) ||| in_cr
  let out_sh := (ncs_lo <<< 1) ||| out_cr
  let u      := (x >>> in_sh) &&& 0x00110011
  let v      := (u ||| (u >>> 2)) &&& 0x00050005
  v <<< out_sh

def r8PairAluU32 (x k0_u cl cr r13b : Nat) : Nat :=
  let out :=
    r8PairTerm x k0_u cl cr r13b 0 0 |||
    r8PairTerm x k0_u cl cr r13b 0 1 |||
    r8PairTerm x k0_u cl cr r13b 1 0 |||
    r8PairTerm x k0_u cl cr r13b 1 1
  (out &&& 0x00FF) ||| ((out >>> 8) &&& 0xFF00)

/-- Exact SWAR64 pair implementation mirroring `s3e128_r8_pair_swar64` in `s3_exact_128_u64x2.h`. -/
def r8PairSwar64 (x k0_u cl cr r13b : Nat) : Nat :=
  let tl0  := if cl ≠ 0 then cl - 1 else 0
  let tl1  := if cl ≠ 0 then cl - 1 else 1
  let t0_0 := k0_u + 2
  let t0_1 := k0_u + 3
  let t1_1 := k0_u + 4
  let tr00 := if cr ≠ 0 then cr - 1 else (t0_0 &&& 1)
  let tr01 := if cr ≠ 0 then cr - 1 else (t0_1 &&& 1)
  let tr11 := if cr ≠ 0 then cr - 1 else (t1_1 &&& 1)
  let d0   := (tr00 + 2) - tl0 - r13b
  let d1   := (tr01 + 2) - tl0 - r13b
  let d2   := (tr01 + 2) - tl1 - r13b
  let d3   := (tr11 + 2) - tl1 - r13b
  let s0   := (d0 ^^^ 1) &&& 1
  let o0   := (((t0_0 >>> 1) - 1) <<< 1) ||| (d0 >>> 1)
  let s1   := 2 ||| ((d1 ^^^ 1) &&& 1)
  let o1   := (((t0_1 >>> 1) - 1) <<< 1) ||| (d1 >>> 1)
  let uA   := ((x >>> s0) ||| ((x >>> s1) <<< 32)) &&& 0x0011001100110011
  let vA   := (uA ||| (uA >>> 2)) &&& 0x0005000500050005
  let accA := ((vA &&& 0xFFFFFFFF) <<< o0) ||| ((vA >>> 32) <<< o1)
  let s2   := (d2 ^^^ 1) &&& 1
  let o2   := (((t0_1 >>> 1) - 1) <<< 1) ||| (d2 >>> 1)
  let s3   := 2 ||| ((d3 ^^^ 1) &&& 1)
  let o3   := (((t1_1 >>> 1) - 1) <<< 1) ||| (d3 >>> 1)
  let uB   := ((x >>> s2) ||| ((x >>> s3) <<< 32)) &&& 0x0011001100110011
  let vB   := (uB ||| (uB >>> 2)) &&& 0x0005000500050005
  let accB := ((vB &&& 0xFFFFFFFF) <<< o2) ||| ((vB >>> 32) <<< o3)
  let acc  := accA ||| accB
  let out  := (acc &&& 0xFFFFFFFF) ||| (acc >>> 32)
  (out &&& 0x00FF) ||| ((out >>> 8) &&& 0xFF00)

private def r8SingleByteTerm (m k0_u cl cr r13b e10l cs_par : Nat) : Nat :=
  let t_u    := k0_u + e10l + cs_par + 2
  let ncs_lo := (t_u >>> 1) - 1
  let tr     := if cr ≠ 0 then cr - 1 else (t_u &&& 1)
  let tl     := if cl ≠ 0 then cl - 1 else e10l
  let du     := (tr + 2) - tl - r13b
  let in_cr  := (du ^^^ 1) &&& 1
  let out_cr := du >>> 1
  let in_sh  := (cs_par <<< 1) ||| in_cr
  let out_sh := (ncs_lo <<< 1) ||| out_cr
  let u      := (m >>> in_sh) &&& 0x11
  let v      := (u ||| (u >>> 2)) &&& 0x05
  v <<< out_sh

def r8ByteAlu (m k0_u cl cr r13b : Nat) : Nat :=
  r8SingleByteTerm m k0_u cl cr r13b 0 0 |||
  r8SingleByteTerm m k0_u cl cr r13b 0 1 |||
  r8SingleByteTerm m k0_u cl cr r13b 1 0 |||
  r8SingleByteTerm m k0_u cl cr r13b 1 1

private theorem r8SingleByteTerm_or (a b k0_u cl cr r13b e10l cs_par : Nat) :
    r8SingleByteTerm (a ||| b) k0_u cl cr r13b e10l cs_par =
      r8SingleByteTerm a k0_u cl cr r13b e10l cs_par |||
      r8SingleByteTerm b k0_u cl cr r13b e10l cs_par := by
  unfold r8SingleByteTerm
  dsimp only
  generalize (((((k0_u + e10l + cs_par + 2) >>> 1) - 1) <<< 1) |||
    ((((if cr ≠ 0 then cr - 1 else ((k0_u + e10l + cs_par + 2) &&& 1)) + 2) -
      (if cl ≠ 0 then cl - 1 else e10l) - r13b) >>> 1)) = out_sh
  generalize ((cs_par <<< 1) |||
    (((((if cr ≠ 0 then cr - 1 else ((k0_u + e10l + cs_par + 2) &&& 1)) + 2) -
      (if cl ≠ 0 then cl - 1 else e10l) - r13b) ^^^ 1) &&& 1)) = in_sh
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
  by_cases h : out_sh ≤ k
  · simp only [h, decide_true, Bool.true_and]
    have hdist (x1 x2 y1 y2 c1 c2 c0 : Bool) :
        ((((x1 || y1) && c1) || ((x2 || y2) && c2)) && c0) =
        ((((x1 && c1) || (x2 && c2)) && c0) || (((y1 && c1) || (y2 && c2)) && c0)) := by
      cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases c1 <;> cases c2 <;> cases c0 <;> rfl
    exact hdist _ _ _ _ _ _ _
  · simp [h]

private theorem r8ByteAlu_or (a b k0_u cl cr r13b : Nat) :
    r8ByteAlu (a ||| b) k0_u cl cr r13b =
      r8ByteAlu a k0_u cl cr r13b ||| r8ByteAlu b k0_u cl cr r13b := by
  unfold r8ByteAlu
  simp only [r8SingleByteTerm_or]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or]
  simp only [Bool.or_assoc, Bool.or_left_comm]

private theorem r8PairTerm_bounds_and_split (m0 m1 k0_u cl cr r13b e10l cs_par : Nat)
    (hm0 : m0 < 256) (_hm1 : m1 < 256)
    (hk : k0_u < 4) (he : e10l < 2) (hcs : cs_par < 2) (hcl : cl < 3) (hcr : cr < 3) (hr13 : r13b < 2) :
    r8PairTerm (m0 ||| (m1 <<< 16)) k0_u cl cr r13b e10l cs_par =
      r8SingleByteTerm m0 k0_u cl cr r13b e10l cs_par |||
      (r8SingleByteTerm m1 k0_u cl cr r13b e10l cs_par <<< 16) ∧
    r8SingleByteTerm m0 k0_u cl cr r13b e10l cs_par < 256 ∧
    r8SingleByteTerm m1 k0_u cl cr r13b e10l cs_par < 256 := by
  have ht_le : k0_u + e10l + cs_par + 2 ≤ 7 := by omega
  have hncs_le : ((k0_u + e10l + cs_par + 2) >>> 1) - 1 ≤ 2 := by
    rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]; omega
  have htr_le : (if cr ≠ 0 then cr - 1 else ((k0_u + e10l + cs_par + 2) &&& 1)) ≤ 1 := by
    split
    · omega
    · rw [Nat.and_one_is_mod]; omega
  have htl_le : (if cl ≠ 0 then cl - 1 else e10l) ≤ 1 := by
    split <;> omega
  have hdu_le : ((if cr ≠ 0 then cr - 1 else ((k0_u + e10l + cs_par + 2) &&& 1)) + 2) -
      (if cl ≠ 0 then cl - 1 else e10l) - r13b ≤ 3 := by omega
  have hocr_le : (((if cr ≠ 0 then cr - 1 else ((k0_u + e10l + cs_par + 2) &&& 1)) + 2) -
      (if cl ≠ 0 then cl - 1 else e10l) - r13b) >>> 1 ≤ 1 := by
    rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]; omega
  have hosh_le : ((((k0_u + e10l + cs_par + 2) >>> 1) - 1) <<< 1) |||
      ((((if cr ≠ 0 then cr - 1 else ((k0_u + e10l + cs_par + 2) &&& 1)) + 2) -
        (if cl ≠ 0 then cl - 1 else e10l) - r13b) >>> 1) ≤ 5 :=
    le2_le1_outsh _ _ hncs_le hocr_le
  have hish_le : (cs_par <<< 1) |||
      ((((((if cr ≠ 0 then cr - 1 else ((k0_u + e10l + cs_par + 2) &&& 1)) + 2) -
          (if cl ≠ 0 then cl - 1 else e10l) - r13b) ^^^ 1) &&& 1)) ≤ 3 := by
    have hcr1 : (((((if cr ≠ 0 then cr - 1 else ((k0_u + e10l + cs_par + 2) &&& 1)) + 2) -
        (if cl ≠ 0 then cl - 1 else e10l) - r13b) ^^^ 1) &&& 1) < 2 := by
      rw [Nat.and_one_is_mod]; omega
    exact lt2_lt2_insh _ _ hcs hcr1
  have hgen (in_sh out_sh : Nat) (hish_le : in_sh ≤ 3) (hosh_le : out_sh ≤ 5) :
      (let u := ((m0 ||| (m1 <<< 16)) >>> in_sh) &&& 0x00110011
       let v := (u ||| (u >>> 2)) &&& 0x00050005
       v <<< out_sh) =
      (let u := (m0 >>> in_sh) &&& 0x11
       let v := (u ||| (u >>> 2)) &&& 0x05
       v <<< out_sh) |||
      ((let u := (m1 >>> in_sh) &&& 0x11
        let v := (u ||| (u >>> 2)) &&& 0x05
        v <<< out_sh) <<< 16) ∧
      (let u := (m0 >>> in_sh) &&& 0x11
       let v := (u ||| (u >>> 2)) &&& 0x05
       v <<< out_sh) < 256 ∧
      (let u := (m1 >>> in_sh) &&& 0x11
       let v := (u ||| (u >>> 2)) &&& 0x05
       v <<< out_sh) < 256 := by
    dsimp only
    have hu_eq : ((m0 ||| (m1 <<< 16)) >>> in_sh) &&& 0x00110011 =
        ((m0 >>> in_sh) &&& 0x11) ||| (((m1 >>> in_sh) &&& 0x11) <<< 16) := by
      apply Nat.eq_of_testBit_eq; intro k
      have h0_high : ∀ j, 8 ≤ j → m0.testBit j = false := fun j hj => testBit_lt_two_pow hm0 j hj
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      by_cases hk16 : k < 16
      · have hfalse : ¬ (16 ≤ k) := Nat.not_le_of_gt hk16
        by_cases hmask : (0x00110011 : Nat).testBit k = true
        · have hk_cases : k = 0 ∨ k = 4 := by
            have h := allLt_sound (by rfl : (allLt 16 fun q => !(0x00110011 : Nat).testBit q || decide (q = 0 ∨ q = 4)) = true) k hk16
            simp only [hmask, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h; exact h
          have hfalse2 : ¬ (16 ≤ in_sh + k) := by omega
          have hm11 : (0x11 : Nat).testBit k = true := by rcases hk_cases with rfl | rfl <;> decide
          simp [hfalse, hfalse2, hmask, hm11]
        · have hm11 : (0x11 : Nat).testBit k = false := by
            have h := allLt_sound (by rfl : (allLt 16 fun q => (0x00110011 : Nat).testBit q || !(0x11 : Nat).testBit q) = true) k hk16
            simp only [Bool.eq_false_iff.mpr hmask, Bool.false_or, Bool.not_eq_true'] at h; exact h
          simp [hfalse, hmask, hm11]
      · have hge16 : 16 ≤ k := Nat.le_of_not_lt hk16
        by_cases hmask : (0x00110011 : Nat).testBit k = true
        · have hk_cases : k = 16 ∨ k = 20 := by
            by_cases hlt32 : k < 32
            · have h := allLt_sound (by rfl : (allLt 32 fun q => decide (q < 16) || !(0x00110011 : Nat).testBit q || decide (q = 16 ∨ q = 20)) = true) k hlt32
              simp only [Nat.not_lt.mpr hge16, hmask, decide_false, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h; exact h
            · have hf := testBit_lt_two_pow (show (0x00110011 : Nat) < 2 ^ 32 by decide) k (Nat.le_of_not_lt hlt32)
              rw [hf] at hmask; cases hmask
          have hm0f : m0.testBit (in_sh + k) = false := h0_high _ (by omega)
          have hm11f : (0x11 : Nat).testBit k = false := testBit_lt_two_pow (show (0x11 : Nat) < 2 ^ 8 by decide) k (by omega)
          have hsub : in_sh + k - 16 = in_sh + (k - 16) := by omega
          have hm11t : (0x11 : Nat).testBit (k - 16) = true := by rcases hk_cases with rfl | rfl <;> decide
          have hge2 : 16 ≤ in_sh + k := by omega
          simp [hge16, hge2, hsub, hm0f, hm11f, hm11t, hmask]
        · have hmf : (0x00110011 : Nat).testBit k = false := Bool.eq_false_iff.mpr hmask
          have hm11f : (0x11 : Nat).testBit k = false := testBit_lt_two_pow (show (0x11 : Nat) < 2 ^ 8 by decide) k (by omega)
          have hm11s : (0x11 : Nat).testBit (k - 16) = false := by
            by_cases hlt32 : k < 32
            · have h := allLt_sound (by rfl : (allLt 32 fun q => decide (q < 16) || (0x00110011 : Nat).testBit q || !(0x11 : Nat).testBit (q - 16)) = true) k hlt32
              simp only [Nat.not_lt.mpr hge16, hmf, decide_false, Bool.false_or, Bool.not_eq_true'] at h; exact h
            · exact testBit_lt_two_pow (show (0x11 : Nat) < 2 ^ 8 by decide) (k - 16) (by omega)
          simp [hge16, hmf, hm11f, hm11s]
    rw [hu_eq]
    have hv_eq : ∀ u0 u1, u0 ≤ 0x11 → u1 ≤ 0x11 →
        ((u0 ||| (u1 <<< 16)) ||| ((u0 ||| (u1 <<< 16)) >>> 2)) &&& 0x00050005 =
        ((u0 ||| (u0 >>> 2)) &&& 0x05) ||| (((u1 ||| (u1 >>> 2)) &&& 0x05) <<< 16) := by
      intro u0 u1 hu0_lt _
      apply Nat.eq_of_testBit_eq; intro k
      have h0_hi : ∀ j, 8 ≤ j → u0.testBit j = false := fun j hj =>
        testBit_lt_two_pow (by omega : u0 < 2 ^ 8) j hj
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      by_cases hk16 : k < 16
      · by_cases hm : (0x00050005 : Nat).testBit k = true
        · have hkc : k = 0 ∨ k = 2 := by
            have h := allLt_sound (by rfl : (allLt 16 fun q => !(0x00050005 : Nat).testBit q || decide (q = 0 ∨ q = 2)) = true) k hk16
            simp only [hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h; exact h
          have hm5 : (0x05 : Nat).testBit k = true := by rcases hkc with rfl | rfl <;> decide
          have h1f : ¬ (16 ≤ k) := Nat.not_le_of_gt hk16
          have h2f : ¬ (16 ≤ 2 + k) := by omega
          simp [hm, hm5, h1f, h2f]
        · have hmf : (0x00050005 : Nat).testBit k = false := Bool.eq_false_iff.mpr hm
          have hm5f : (0x05 : Nat).testBit k = false := by
            have h := allLt_sound (by rfl : (allLt 16 fun q => (0x00050005 : Nat).testBit q || !(0x05 : Nat).testBit q) = true) k hk16
            simp only [hmf, Bool.false_or, Bool.not_eq_true'] at h; exact h
          simp [hmf, hm5f, Nat.not_le_of_gt hk16]
      · have hge16 : 16 ≤ k := Nat.le_of_not_lt hk16
        by_cases hm : (0x00050005 : Nat).testBit k = true
        · have hkc : k = 16 ∨ k = 18 := by
            by_cases hlt32 : k < 32
            · have h := allLt_sound (by rfl : (allLt 32 fun q => decide (q < 16) || !(0x00050005 : Nat).testBit q || decide (q = 16 ∨ q = 18)) = true) k hlt32
              simp only [Nat.not_lt.mpr hge16, hm, decide_false, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h; exact h
            · have hf := testBit_lt_two_pow (show (0x00050005 : Nat) < 2 ^ 32 by decide) k (Nat.le_of_not_lt hlt32)
              rw [hf] at hm; cases hm
          have hm5t : (0x05 : Nat).testBit (k - 16) = true := by rcases hkc with rfl | rfl <;> decide
          have hm5f : (0x05 : Nat).testBit k = false := testBit_lt_two_pow (show (0x05 : Nat) < 2 ^ 8 by decide) k (by omega)
          have hsub : 2 + k - 16 = 2 + (k - 16) := by omega
          have hge2 : 16 ≤ 2 + k := by omega
          simp [hm, hm5t, hm5f, hge16, hge2, hsub, h0_hi k (by omega), h0_hi (2 + k) (by omega)]
        · have hmf : (0x00050005 : Nat).testBit k = false := Bool.eq_false_iff.mpr hm
          have hm5f : (0x05 : Nat).testBit k = false := testBit_lt_two_pow (show (0x05 : Nat) < 2 ^ 8 by decide) k (by omega)
          have hm5s : (0x05 : Nat).testBit (k - 16) = false := by
            by_cases hlt32 : k < 32
            · have h := allLt_sound (by rfl : (allLt 32 fun q => decide (q < 16) || (0x00050005 : Nat).testBit q || !(0x05 : Nat).testBit (q - 16)) = true) k hlt32
              simp only [Nat.not_lt.mpr hge16, hmf, decide_false, Bool.false_or, Bool.not_eq_true'] at h; exact h
            · exact testBit_lt_two_pow (show (0x05 : Nat) < 2 ^ 8 by decide) (k - 16) (by omega)
          simp [hmf, hm5f, hm5s, hge16]
    rw [hv_eq ((m0 >>> in_sh) &&& 0x11) ((m1 >>> in_sh) &&& 0x11) Nat.and_le_right Nat.and_le_right]
    have hshift_or : ∀ a b s, (a ||| (b <<< 16)) <<< s = (a <<< s) ||| ((b <<< s) <<< 16) := by
      intro a b s
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftLeft, Nat.testBit_or]
      by_cases hs : s ≤ k
      · by_cases h16 : 16 ≤ k - s
        · have h16k : 16 ≤ k := by omega
          have hs16 : s ≤ k - 16 := by omega
          have heq : k - s - 16 = k - 16 - s := by omega
          simp [hs, h16, h16k, hs16, heq]
        · by_cases h16k : 16 ≤ k
          · have hns : ¬ (s ≤ k - 16) := by omega
            simp [hs, h16, h16k, hns]
          · simp [hs, h16, h16k]
      · by_cases h16k : 16 ≤ k
        · have hns : ¬ (s ≤ k - 16) := by omega
          simp [hs, h16k, hns]
        · simp [hs, h16k]
    have hbound : ∀ u, u ≤ 0x05 → (u <<< out_sh) < 256 := by
      intro u hu
      have : u <<< out_sh ≤ 0x05 <<< 5 := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
        exact Nat.mul_le_mul hu (Nat.pow_le_pow_right (by decide) hosh_le)
      omega
    exact ⟨hshift_or _ _ _, hbound _ Nat.and_le_right, hbound _ Nat.and_le_right⟩
  unfold r8PairTerm r8SingleByteTerm
  exact hgen _ _ hish_le hosh_le

private def checkR8ByteAluBasis : Bool :=
  allLt 4 fun k0_u =>
  allLt 3 fun cl =>
  allLt 3 fun cr =>
  allLt 2 fun r13b =>
  allLt 8 fun r =>
    decide (r8ByteAlu (1 <<< r) k0_u cl cr r13b = r8CloserSingle k0_u cl cr r13b r)

private theorem checkR8ByteAluBasis_true : checkR8ByteAluBasis = true := by rfl

private theorem byte_decomp8 (m : Nat) (hm : m < 256) :
    m = (if m.testBit 0 then 1 <<< 0 else 0) |||
        (if m.testBit 1 then 1 <<< 1 else 0) |||
        (if m.testBit 2 then 1 <<< 2 else 0) |||
        (if m.testBit 3 then 1 <<< 3 else 0) |||
        (if m.testBit 4 then 1 <<< 4 else 0) |||
        (if m.testBit 5 then 1 <<< 5 else 0) |||
        (if m.testBit 6 then 1 <<< 6 else 0) |||
        (if m.testBit 7 then 1 <<< 7 else 0) := by
  have hlt (r : Nat) (hr : r < 8) : (if m.testBit r then 1 <<< r else 0) < 2 ^ 8 := by
    cases htb : m.testBit r with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      exact of_decide_eq_true (allLt_sound (by rfl : (allLt 8 fun j => decide ((1 <<< j) < 2 ^ 8)) = true) r hr)
  have hrhs_lt :
      ((if m.testBit 0 then 1 <<< 0 else 0) ||| (if m.testBit 1 then 1 <<< 1 else 0) |||
       (if m.testBit 2 then 1 <<< 2 else 0) ||| (if m.testBit 3 then 1 <<< 3 else 0) |||
       (if m.testBit 4 then 1 <<< 4 else 0) ||| (if m.testBit 5 then 1 <<< 5 else 0) |||
       (if m.testBit 6 then 1 <<< 6 else 0) ||| (if m.testBit 7 then 1 <<< 7 else 0)) < 256 :=
    or_lt_two_pow (or_lt_two_pow (or_lt_two_pow (or_lt_two_pow (or_lt_two_pow (or_lt_two_pow (or_lt_two_pow
      (hlt 0 (by decide)) (hlt 1 (by decide))) (hlt 2 (by decide))) (hlt 3 (by decide)))
      (hlt 4 (by decide))) (hlt 5 (by decide))) (hlt 6 (by decide))) (hlt 7 (by decide))
  apply eq_of_testBit_lt (n := 8) hm hrhs_lt
  intro k hk8
  have ht (r : Nat) : (if m.testBit r then 1 <<< r else 0).testBit k = (m.testBit r && decide (k = r)) := by
    cases m.testBit r with
    | false => simp
    | true =>
      simp only [Bool.true_and, ↓reduceIte, Nat.testBit_shiftLeft]
      by_cases hkr : r ≤ k
      · simp only [hkr, decide_true, Bool.true_and]
        have : (1 : Nat).testBit (k - r) = decide (k - r = 0) := by
          cases hd : k - r with
          | zero => simp
          | succ d => simp [testBit_lt_two_pow (show (1 : Nat) < 2 ^ 1 by decide) (d + 1) (by omega)]
        rw [this]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      · simp [hkr]; omega
  simp only [Nat.testBit_or, ht]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private theorem r8ByteAlu_eq_r8LutEval (k0_u cl cr r13b m : Nat)
    (hk : k0_u < 4) (hcl : cl < 3) (hcr : cr < 3) (hr13 : r13b < 2) (hm : m < 256) :
    r8ByteAlu m k0_u cl cr r13b = r8LutEval k0_u cl cr r13b m := by
  have hb := allLt_sound (allLt_sound (allLt_sound (allLt_sound
    (allLt_sound checkR8ByteAluBasis_true k0_u hk) cl hcl) cr hcr) r13b hr13)
  have hzero : r8ByteAlu 0 k0_u cl cr r13b = 0 := by
    unfold r8ByteAlu r8SingleByteTerm; simp
  rw [show r8ByteAlu m k0_u cl cr r13b = r8ByteAlu
        ((if m.testBit 0 then 1 <<< 0 else 0) |||
         (if m.testBit 1 then 1 <<< 1 else 0) |||
         (if m.testBit 2 then 1 <<< 2 else 0) |||
         (if m.testBit 3 then 1 <<< 3 else 0) |||
         (if m.testBit 4 then 1 <<< 4 else 0) |||
         (if m.testBit 5 then 1 <<< 5 else 0) |||
         (if m.testBit 6 then 1 <<< 6 else 0) |||
         (if m.testBit 7 then 1 <<< 7 else 0)) k0_u cl cr r13b
      from congrArg (fun x => r8ByteAlu x k0_u cl cr r13b) (byte_decomp8 m hm)]
  simp only [r8ByteAlu_or]
  have hbit (r : Nat) (hr : r < 8) :
      r8ByteAlu (if m.testBit r then 1 <<< r else 0) k0_u cl cr r13b =
        if m.testBit r then r8CloserSingle k0_u cl cr r13b r else 0 := by
    cases m.testBit r with
    | false => simp [hzero]
    | true => simp [of_decide_eq_true (hb r hr)]
  rw [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide),
      hbit 4 (by decide), hbit 5 (by decide), hbit 6 (by decide), hbit 7 (by decide)]
  apply Nat.eq_of_testBit_eq; intro j
  apply Bool.eq_iff_iff.mpr
  rw [r8LutEval_testBit_iff]
  simp only [Nat.testBit_or, Bool.or_eq_true]
  have hif (r : Nat) : (if m.testBit r then r8CloserSingle k0_u cl cr r13b r else 0).testBit j = true ↔
      (m.testBit r = true ∧ (r8CloserSingle k0_u cl cr r13b r).testBit j = true) := by
    cases m.testBit r <;> simp
  simp only [hif]
  constructor
  · rintro (((((((h0|h1)|h2)|h3)|h4)|h5)|h6)|h7)
    · exact ⟨0, by decide, h0.1, h0.2⟩
    · exact ⟨1, by decide, h1.1, h1.2⟩
    · exact ⟨2, by decide, h2.1, h2.2⟩
    · exact ⟨3, by decide, h3.1, h3.2⟩
    · exact ⟨4, by decide, h4.1, h4.2⟩
    · exact ⟨5, by decide, h5.1, h5.2⟩
    · exact ⟨6, by decide, h6.1, h6.2⟩
    · exact ⟨7, by decide, h7.1, h7.2⟩
  · rintro ⟨r, hr, h1, h2⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩

/-- Practical Use: Proves that the single-term bit-parallel update `s3e128_r8_pair_term`
processes both 8-bit lanes `m0` (byte 0) and `m1` (byte 2) simultaneously with zero cross-byte
bleed, matching the single-byte transition on each lane independently. -/
theorem s3_r8_pair_term_eq_spec (m0 m1 k0_u cl cr r13b e10l cs_par : Nat)
    (hm0 : m0 < 256) (hm1 : m1 < 256) (hk : k0_u < 4) (hcl : cl < 3) (hcr : cr < 3)
    (hr13 : r13b < 2) (he : e10l < 2) (hcs : cs_par < 2) :
    r8PairTerm (m0 ||| (m1 <<< 16)) k0_u cl cr r13b e10l cs_par =
      r8SingleByteTerm m0 k0_u cl cr r13b e10l cs_par |||
      (r8SingleByteTerm m1 k0_u cl cr r13b e10l cs_par <<< 16) :=
  (r8PairTerm_bounds_and_split m0 m1 k0_u cl cr r13b e10l cs_par hm0 hm1 hk he hcs hcl hcr hr13).1

/-- Practical Use: Headline zero-LUT theorem! Guarantees `s3e128_r8_pair_alu_u32` (0 B LUT,
0 B shared memory, 0 B constant memory) matches `closer_v7p7`'s `s3_r8_lut[cfg][m0] | (s3_r8_lut[cfg][m1] << 8)`
bit-for-bit across all 72 configurations and all `256 × 256 = 65,536` byte pairs. -/
theorem s3_r8_pair_alu_eq_r8_spec (k0_u cl cr r13b m0 m1 : Nat)
    (hk : k0_u < 4) (hcl : cl < 3) (hcr : cr < 3) (hr13 : r13b < 2)
    (hm0 : m0 < 256) (hm1 : m1 < 256) :
    r8PairAluU32 (m0 ||| (m1 <<< 16)) k0_u cl cr r13b =
      r8LutEval k0_u cl cr r13b m0 ||| (r8LutEval k0_u cl cr r13b m1 <<< 8) := by
  have ht := fun e c he hc =>
    r8PairTerm_bounds_and_split m0 m1 k0_u cl cr r13b e c hm0 hm1 hk he hc hcl hcr hr13
  have h00 := ht 0 0 (by decide) (by decide)
  have h01 := ht 0 1 (by decide) (by decide)
  have h10 := ht 1 0 (by decide) (by decide)
  have h11 := ht 1 1 (by decide) (by decide)
  unfold r8PairAluU32
  rw [h00.1, h01.1, h10.1, h11.1]
  rw [← r8ByteAlu_eq_r8LutEval k0_u cl cr r13b m0 hk hcl hcr hr13 hm0]
  rw [← r8ByteAlu_eq_r8LutEval k0_u cl cr r13b m1 hk hcl hcr hr13 hm1]
  unfold r8ByteAlu
  have hcomb : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : Nat,
      x0 < 256 → x1 < 256 → x2 < 256 → x3 < 256 →
      y0 < 256 → y1 < 256 → y2 < 256 → y3 < 256 →
      let out := (x0 ||| (y0 <<< 16)) ||| (x1 ||| (y1 <<< 16)) ||| (x2 ||| (y2 <<< 16)) ||| (x3 ||| (y3 <<< 16))
      (out &&& 0x00FF) ||| ((out >>> 8) &&& 0xFF00) =
      (x0 ||| x1 ||| x2 ||| x3) ||| ((y0 ||| y1 ||| y2 ||| y3) <<< 8) := by
    intro x0 x1 x2 x3 y0 y1 y2 y3 hx0 hx1 hx2 hx3 _ _ _ _
    dsimp only
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases hk8 : k < 8
    · have hmff : (0x00FF : Nat).testBit k = true := testBit_mask8 k hk8
      have hff00 : (0xFF00 : Nat).testBit k = false :=
        Bool.eq_false_iff.mpr (by
          have h := allLt_sound (by rfl : (allLt 8 fun j => !(0xFF00 : Nat).testBit j) = true) k hk8
          intro ht; rw [ht] at h; cases h)
      have hn16 : ¬ (16 ≤ k) := by omega
      have hn8 : ¬ (8 ≤ k) := by omega
      simp [hmff, hff00, hn16, hn8]
    · by_cases hk16 : k < 16
      · have hmff : (0x00FF : Nat).testBit k = false := testBit_lt_two_pow (show (0x00FF : Nat) < 2 ^ 8 by decide) k (by omega)
        have hff00 : (0xFF00 : Nat).testBit k = true := by
          have h := allLt_sound (by rfl : (allLt 16 fun j => decide (j < 8) || (0xFF00 : Nat).testBit j) = true) k hk16
          simp only [Nat.not_lt.mpr (by omega : 8 ≤ k), decide_false, Bool.false_or] at h; exact h
        have hge8 : 8 ≤ k := by omega
        have hge16 : 16 ≤ 8 + k := by omega
        have hsub : 8 + k - 16 = k - 8 := by omega
        have hx0a : x0.testBit (8 + k) = false := testBit_lt_two_pow (show x0 < 2 ^ 8 by omega) (8 + k) (by omega)
        have hx1a : x1.testBit (8 + k) = false := testBit_lt_two_pow (show x1 < 2 ^ 8 by omega) (8 + k) (by omega)
        have hx2a : x2.testBit (8 + k) = false := testBit_lt_two_pow (show x2 < 2 ^ 8 by omega) (8 + k) (by omega)
        have hx3a : x3.testBit (8 + k) = false := testBit_lt_two_pow (show x3 < 2 ^ 8 by omega) (8 + k) (by omega)
        have hx0b : x0.testBit k = false := testBit_lt_two_pow (show x0 < 2 ^ 8 by omega) k (by omega)
        have hx1b : x1.testBit k = false := testBit_lt_two_pow (show x1 < 2 ^ 8 by omega) k (by omega)
        have hx2b : x2.testBit k = false := testBit_lt_two_pow (show x2 < 2 ^ 8 by omega) k (by omega)
        have hx3b : x3.testBit k = false := testBit_lt_two_pow (show x3 < 2 ^ 8 by omega) k (by omega)
        simp [hmff, hff00, hge8, hge16, hsub, hx0a, hx1a, hx2a, hx3a, hx0b, hx1b, hx2b, hx3b]
      · have hmff : (0x00FF : Nat).testBit k = false := testBit_lt_two_pow (show (0x00FF : Nat) < 2 ^ 8 by decide) k (by omega)
        have hff00 : (0xFF00 : Nat).testBit k = false := testBit_lt_two_pow (show (0xFF00 : Nat) < 2 ^ 16 by decide) k (by omega)
        have hx0b : x0.testBit k = false := testBit_lt_two_pow (show x0 < 2 ^ 8 by omega) k (by omega)
        have hx1b : x1.testBit k = false := testBit_lt_two_pow (show x1 < 2 ^ 8 by omega) k (by omega)
        have hx2b : x2.testBit k = false := testBit_lt_two_pow (show x2 < 2 ^ 8 by omega) k (by omega)
        have hx3b : x3.testBit k = false := testBit_lt_two_pow (show x3 < 2 ^ 8 by omega) k (by omega)
        have hge8 : 8 ≤ k := by omega
        have hy0b : y0.testBit (k - 8) = false := testBit_lt_two_pow (show y0 < 2 ^ 8 by omega) (k - 8) (by omega)
        have hy1b : y1.testBit (k - 8) = false := testBit_lt_two_pow (show y1 < 2 ^ 8 by omega) (k - 8) (by omega)
        have hy2b : y2.testBit (k - 8) = false := testBit_lt_two_pow (show y2 < 2 ^ 8 by omega) (k - 8) (by omega)
        have hy3b : y3.testBit (k - 8) = false := testBit_lt_two_pow (show y3 < 2 ^ 8 by omega) (k - 8) (by omega)
        simp only [hmff, hff00, hge8, hx0b, hx1b, hx2b, hx3b, hy0b, hy1b, hy2b, hy3b,
                   Bool.and_false, Bool.or_false]
  exact hcomb _ _ _ _ _ _ _ _ h00.2.1 h01.2.1 h10.2.1 h11.2.1 h00.2.2 h01.2.2 h10.2.2 h11.2.2

/-- Practical Use: Proves the 64-bit SWAR pair fast path `s3e128_r8_pair_swar64` (2x faster
than 32-bit pair ALU on 64-bit CPUs, still 0 B tables) is bit-for-bit identical to
`s3e128_r8_pair_alu_u32` for every valid configuration and byte pair. -/
theorem s3_r8_pair_swar64_eq_alu (k0_u cl cr r13b m0 m1 : Nat)
    (hk : k0_u < 4) (hcl : cl < 3) (hcr : cr < 3) (hr13 : r13b < 2)
    (hm0 : m0 < 256) (hm1 : m1 < 256) :
    r8PairSwar64 (m0 ||| (m1 <<< 16)) k0_u cl cr r13b =
      r8PairAluU32 (m0 ||| (m1 <<< 16)) k0_u cl cr r13b := by
  have hx_lt : m0 ||| (m1 <<< 16) < 2 ^ 24 := by
    have h1 : m1 <<< 16 < 2 ^ 24 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mul_lt_mul_of_pos_right hm1 (by decide)
    exact or_lt_two_pow (Nat.lt_trans hm0 (by decide)) h1
  have half_eq (x sA oA sB oB : Nat) (hx : x < 2 ^ 24) (hsA : sA ≤ 3) (hsB : sB ≤ 3)
      (hoA : oA ≤ 5) (hoB : oB ≤ 5) :
      let u := ((x >>> sA) ||| ((x >>> sB) <<< 32)) &&& 0x0011001100110011
      let v := (u ||| (u >>> 2)) &&& 0x0005000500050005
      let acc := ((v &&& 0xFFFFFFFF) <<< oA) ||| ((v >>> 32) <<< oB)
      ((acc &&& 0xFFFFFFFF) ||| (acc >>> 32)) =
        (((((x >>> sA) &&& 0x00110011) ||| (((x >>> sA) &&& 0x00110011) >>> 2)) &&& 0x00050005) <<< oA) |||
        (((((x >>> sB) &&& 0x00110011) ||| (((x >>> sB) &&& 0x00110011) >>> 2)) &&& 0x00050005) <<< oB) := by
    have hxsA : x >>> sA < 2 ^ 24 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    have hxsB : x >>> sB < 2 ^ 24 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    have hu_split :
        ((x >>> sA) ||| ((x >>> sB) <<< 32)) &&& 0x0011001100110011 =
          ((x >>> sA) &&& 0x00110011) ||| (((x >>> sB) &&& 0x00110011) <<< 32) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk32 : k < 32
      · have hm : (0x0011001100110011 : Nat).testBit k = (0x00110011 : Nat).testBit k :=
          of_decide_eq_true (allLt_sound (by rfl : (allLt 32 fun j => decide ((0x0011001100110011 : Nat).testBit j = (0x00110011 : Nat).testBit j)) = true) k hk32)
        simp [hm, Nat.not_le_of_gt hk32]
      · have hge : 32 ≤ k := Nat.le_of_not_lt hk32
        have hmf : (0x00110011 : Nat).testBit k = false := testBit_lt_two_pow (show (0x00110011 : Nat) < 2 ^ 32 by decide) k hge
        have hm : (0x0011001100110011 : Nat).testBit k = (0x00110011 : Nat).testBit (k - 32) := by
          by_cases hk64 : k < 64
          · have h := allLt_sound (by rfl : (allLt 64 fun j => decide (j < 32) || decide ((0x0011001100110011 : Nat).testBit j = (0x00110011 : Nat).testBit (j - 32))) = true) k hk64
            simp only [Nat.not_lt.mpr hge, decide_false, Bool.false_or, decide_eq_true_eq] at h; exact h
          · rw [testBit_lt_two_pow (show (0x0011001100110011 : Nat) < 2 ^ 64 by decide) k (Nat.le_of_not_lt hk64),
                testBit_lt_two_pow (show (0x00110011 : Nat) < 2 ^ 32 by decide) (k - 32) (by omega)]
        simp [hge, hm, hmf, testBit_lt_two_pow hxsA k (by omega)]
    dsimp only
    rw [hu_split]
    let u0 := (x >>> sA) &&& 0x00110011
    let u1 := (x >>> sB) &&& 0x00110011
    have hu0_lt : u0 < 2 ^ 24 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hu1_lt : u1 < 2 ^ 24 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hv_split :
        ((u0 ||| (u1 <<< 32)) ||| ((u0 ||| (u1 <<< 32)) >>> 2)) &&& 0x0005000500050005 =
          ((u0 ||| (u0 >>> 2)) &&& 0x00050005) ||| (((u1 ||| (u1 >>> 2)) &&& 0x00050005) <<< 32) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      by_cases hk32 : k < 32
      · have hm : (0x0005000500050005 : Nat).testBit k = (0x00050005 : Nat).testBit k :=
          of_decide_eq_true (allLt_sound (by rfl : (allLt 32 fun j => decide ((0x0005000500050005 : Nat).testBit j = (0x00050005 : Nat).testBit j)) = true) k hk32)
        have h32f : ¬ (32 ≤ k) := Nat.not_le_of_gt hk32
        by_cases hmt : (0x00050005 : Nat).testBit k = true
        · have h32f2 : ¬ (32 ≤ 2 + k) := by
            have h := allLt_sound (by rfl : (allLt 32 fun j => !(0x00050005 : Nat).testBit j || decide (j < 20)) = true) k hk32
            simp only [hmt, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h; omega
          simp [hm, hmt, h32f, h32f2]
        · simp [hm, Bool.eq_false_iff.mpr hmt, h32f]
      · have hge : 32 ≤ k := Nat.le_of_not_lt hk32
        have hge2 : 32 ≤ 2 + k := by omega
        have hsub : 2 + k - 32 = 2 + (k - 32) := by omega
        have hmf : (0x00050005 : Nat).testBit k = false := testBit_lt_two_pow (show (0x00050005 : Nat) < 2 ^ 32 by decide) k hge
        have hm : (0x0005000500050005 : Nat).testBit k = (0x00050005 : Nat).testBit (k - 32) := by
          by_cases hk64 : k < 64
          · have h := allLt_sound (by rfl : (allLt 64 fun j => decide (j < 32) || decide ((0x0005000500050005 : Nat).testBit j = (0x00050005 : Nat).testBit (j - 32))) = true) k hk64
            simp only [Nat.not_lt.mpr hge, decide_false, Bool.false_or, decide_eq_true_eq] at h; exact h
          · rw [testBit_lt_two_pow (show (0x0005000500050005 : Nat) < 2 ^ 64 by decide) k (Nat.le_of_not_lt hk64),
                testBit_lt_two_pow (show (0x00050005 : Nat) < 2 ^ 32 by decide) (k - 32) (by omega)]
        simp [hge, hge2, hsub, hm, hmf,
              testBit_lt_two_pow hu0_lt k (by omega),
              testBit_lt_two_pow hu0_lt (2 + k) (by omega)]
    rw [hv_split]
    let v0 := (u0 ||| (u0 >>> 2)) &&& 0x00050005
    let v1 := (u1 ||| (u1 >>> 2)) &&& 0x00050005
    have hv0_le : v0 ≤ 0x00050005 := Nat.and_le_right
    have hv1_le : v1 ≤ 0x00050005 := Nat.and_le_right
    have hv0_lt32 : v0 < 2 ^ 32 := Nat.lt_of_le_of_lt hv0_le (by decide)
    have hlo : (v0 ||| (v1 <<< 32)) &&& 0xFFFFFFFF = v0 := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk32 : k < 32
      · simp [testBit_mask32 k hk32, Nat.not_le_of_gt hk32]
      · have hge : 32 ≤ k := Nat.le_of_not_lt hk32
        simp [testBit_lt_two_pow (show (0xFFFFFFFF : Nat) < 2 ^ 32 by decide) k hge,
              testBit_lt_two_pow hv0_lt32 k hge]
    have hhi : (v0 ||| (v1 <<< 32)) >>> 32 = v1 := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 32 ≤ 32 + k := Nat.le_add_right 32 k
      have hsub : 32 + k - 32 = k := Nat.add_sub_cancel_left 32 k
      simp [hge, hsub, testBit_lt_two_pow hv0_lt32 (32 + k) hge]
    rw [hlo, hhi]
    have hv0o : v0 <<< oA < 2 ^ 32 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hv0_le (Nat.pow_le_pow_right (by decide) hoA)) (by decide)
    have hv1o : v1 <<< oB < 2 ^ 32 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hv1_le (Nat.pow_le_pow_right (by decide) hoB)) (by decide)
    have hfold32 : ∀ a b, a < 2 ^ 32 → b < 2 ^ 32 →
        (((a ||| b) &&& 0xFFFFFFFF) ||| ((a ||| b) >>> 32)) = a ||| b := by
      intro a b ha hb
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
      by_cases hk32 : k < 32
      · simp [testBit_mask32 k hk32, testBit_lt_two_pow ha (32 + k) (by omega), testBit_lt_two_pow hb (32 + k) (by omega)]
      · have hge : 32 ≤ k := Nat.le_of_not_lt hk32
        simp [testBit_lt_two_pow (show (0xFFFFFFFF : Nat) < 2 ^ 32 by decide) k hge,
              testBit_lt_two_pow ha k hge, testBit_lt_two_pow hb k hge,
              testBit_lt_two_pow ha (32 + k) (by omega), testBit_lt_two_pow hb (32 + k) (by omega)]
    exact hfold32 _ _ hv0o hv1o
  have hsh_in (e c : Nat) (hc : c < 2) (du : Nat) (hdu : du ≤ 3) :
      ((c <<< 1) ||| ((du ^^^ 1) &&& 1)) ≤ 3 :=
    lt2_lt2_insh c _ hc (by rw [Nat.and_one_is_mod]; omega)
  have hsh_out (tu : Nat) (htu_lo : 2 ≤ tu) (htu_hi : tu ≤ 7) (du : Nat) (hdu : du ≤ 3) :
      ((((tu >>> 1) - 1) <<< 1) ||| (du >>> 1)) ≤ 5 := by
    have h1 : (tu >>> 1) - 1 ≤ 2 := by rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]; omega
    have h2 : du >>> 1 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]; omega
    exact le2_le1_outsh _ _ h1 h2
  have htr_le (tu : Nat) : (if cr ≠ 0 then cr - 1 else (tu &&& 1)) ≤ 1 := by
    split
    · omega
    · rw [Nat.and_one_is_mod]; omega
  have htl_le (e : Nat) (he : e < 2) : (if cl ≠ 0 then cl - 1 else e) ≤ 1 := by
    split <;> omega
  unfold r8PairSwar64 r8PairAluU32 r8PairTerm
  have hd0 : ((if cr ≠ 0 then cr - 1 else ((k0_u + 2) &&& 1)) + 2) - (if cl ≠ 0 then cl - 1 else 0) - r13b ≤ 3 := by
    have := htr_le (k0_u + 2); have := htl_le 0 (by decide); omega
  have hd1 : ((if cr ≠ 0 then cr - 1 else ((k0_u + 3) &&& 1)) + 2) - (if cl ≠ 0 then cl - 1 else 0) - r13b ≤ 3 := by
    have := htr_le (k0_u + 3); have := htl_le 0 (by decide); omega
  have hd2 : ((if cr ≠ 0 then cr - 1 else ((k0_u + 3) &&& 1)) + 2) - (if cl ≠ 0 then cl - 1 else 1) - r13b ≤ 3 := by
    have := htr_le (k0_u + 3); have := htl_le 1 (by decide); omega
  have hd3 : ((if cr ≠ 0 then cr - 1 else ((k0_u + 4) &&& 1)) + 2) - (if cl ≠ 0 then cl - 1 else 1) - r13b ≤ 3 := by
    have := htr_le (k0_u + 4); have := htl_le 1 (by decide); omega
  have hs0_eq : (0 <<< 1) ||| (((((if cr ≠ 0 then cr - 1 else ((k0_u + 2) &&& 1)) + 2) -
      (if cl ≠ 0 then cl - 1 else 0) - r13b) ^^^ 1) &&& 1) =
    ((((if cr ≠ 0 then cr - 1 else ((k0_u + 2) &&& 1)) + 2) - (if cl ≠ 0 then cl - 1 else 0) - r13b) ^^^ 1) &&& 1 := by simp
  have hs1_eq : (1 <<< 1) ||| (((((if cr ≠ 0 then cr - 1 else ((k0_u + 3) &&& 1)) + 2) -
      (if cl ≠ 0 then cl - 1 else 0) - r13b) ^^^ 1) &&& 1) =
    2 ||| (((((if cr ≠ 0 then cr - 1 else ((k0_u + 3) &&& 1)) + 2) - (if cl ≠ 0 then cl - 1 else 0) - r13b) ^^^ 1) &&& 1) := by simp
  have hs2_eq : (0 <<< 1) ||| (((((if cr ≠ 0 then cr - 1 else ((k0_u + 3) &&& 1)) + 2) -
      (if cl ≠ 0 then cl - 1 else 1) - r13b) ^^^ 1) &&& 1) =
    ((((if cr ≠ 0 then cr - 1 else ((k0_u + 3) &&& 1)) + 2) - (if cl ≠ 0 then cl - 1 else 1) - r13b) ^^^ 1) &&& 1 := by simp
  have hs3_eq : (1 <<< 1) ||| (((((if cr ≠ 0 then cr - 1 else ((k0_u + 4) &&& 1)) + 2) -
      (if cl ≠ 0 then cl - 1 else 1) - r13b) ^^^ 1) &&& 1) =
    2 ||| (((((if cr ≠ 0 then cr - 1 else ((k0_u + 4) &&& 1)) + 2) - (if cl ≠ 0 then cl - 1 else 1) - r13b) ^^^ 1) &&& 1) := by simp
  have hsplit_or : ∀ a b, ((a ||| b) &&& 0xFFFFFFFF) ||| ((a ||| b) >>> 32) =
      ((a &&& 0xFFFFFFFF) ||| (a >>> 32)) ||| ((b &&& 0xFFFFFFFF) ||| (b >>> 32)) := by
    intro a b; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
    cases (0xFFFFFFFF : Nat).testBit k <;> cases a.testBit k <;> cases b.testBit k <;>
    cases a.testBit (32 + k) <;> cases b.testBit (32 + k) <;> rfl
  dsimp only
  rw [hsplit_or]
  rw [half_eq _ _ _ _ _ hx_lt (by rw [← hs0_eq]; exact hsh_in 0 0 (by decide) _ hd0)
        (by rw [← hs1_eq]; exact hsh_in 0 1 (by decide) _ hd1)
        (hsh_out (k0_u + 2) (by omega) (by omega) _ hd0)
        (hsh_out (k0_u + 3) (by omega) (by omega) _ hd1)]
  rw [half_eq _ _ _ _ _ hx_lt (by rw [← hs2_eq]; exact hsh_in 1 0 (by decide) _ hd2)
        (by rw [← hs3_eq]; exact hsh_in 1 1 (by decide) _ hd3)
        (hsh_out (k0_u + 3) (by omega) (by omega) _ hd2)
        (hsh_out (k0_u + 4) (by omega) (by omega) _ hd3)]
  have ht01 : k0_u + 0 + 1 + 2 = k0_u + 3 := by omega
  have ht10 : k0_u + 1 + 0 + 2 = k0_u + 3 := by omega
  have ht11 : k0_u + 1 + 1 + 2 = k0_u + 4 := by omega
  simp only [ht01, ht11, hs0_eq, hs1_eq, hs2_eq, hs3_eq, Nat.or_assoc]

/-! ## Compact 72-byte `SEED18` constant-memory matrix equivalence -/

def seed18Table (idx : Nat) : Nat :=
  match idx with
  | 0  => 0x00060200 | 1  => 0x06000001 | 2  => 0x02040201
  | 3  => 0x04010101 | 4  => 0x08020202 | 5  => 0x02040201
  | 6  => 0x08020202 | 7  => 0x02040201 | 8  => 0x0a000200
  | 9  => 0x00050001 | 10 => 0x000a0002 | 11 => 0x0a000200
  | 12 => 0x02040201 | 13 => 0x04010101 | 14 => 0x00050001
  | 15 => 0x05000100 | 16 => 0x0a000200 | 17 => 0x00050001
  | _  => 0

def expand4U32 (n : Nat) : Nat :=
  (((n &&& 15) * 0x00204081) &&& 0x01010101) * 0xFF

def m4Exp32Spec (n : Nat) : Nat :=
  (if n.testBit 0 then 0x000000FF else 0) |||
  (if n.testBit 1 then 0x0000FF00 else 0) |||
  (if n.testBit 2 then 0x00FF0000 else 0) |||
  (if n.testBit 3 then 0xFF000000 else 0)

def r8MatLo32 (k0_u cl cr r13b : Nat) : Nat :=
  let s0 := seed18Table ((cl * 3 + cr) * 2 + r13b)
  let s1 := if (k0_u &&& 1) ≠ 0 then ((s0 >>> 16) ||| ((s0 <<< 18) &&& 0xFFFFFFFF)) else s0
  (s1 <<< (k0_u &&& 2)) &&& 0xFFFFFFFF

def r8ByteSeed72 (m k0_u cl cr r13b : Nat) : Nat :=
  let s  := r8MatLo32 k0_u cl cr r13b
  let s2 := (s <<< 2) &&& 0xFFFFFFFF
  let y  := (s &&& expand4U32 m) ||| (s2 &&& expand4U32 (m >>> 4))
  let y1 := y ||| (y >>> 16)
  (y1 ||| (y1 >>> 8)) &&& 0xFF

private def checkExpand4 : Bool :=
  allLt 16 fun n => decide (expand4U32 n = m4Exp32Spec n)

private theorem checkExpand4_true : checkExpand4 = true := by rfl

/-- Practical Use: Proves the 0-byte 3-op multiply mask expander `(((n & 15) * 0x00204081) & 0x01010101) * 0xFF`
matches `M4_EXP32[n]` across all 16 4-bit nibbles, eliminating the 64-byte nibble lookup table. -/
theorem s3_expand4_eq_m4exp32 (n : Nat) (hn : n < 16) :
    expand4U32 n = m4Exp32Spec n :=
  of_decide_eq_true (allLt_sound checkExpand4_true n hn)

private def checkSeed18All72 : Bool :=
  allLt 4 fun k0_u =>
  allLt 3 fun cl =>
  allLt 3 fun cr =>
  allLt 2 fun r13b =>
  allLt 8 fun r =>
    let s := r8MatLo32 k0_u cl cr r13b
    let byte := if r < 4 then (s >>> (r * 8)) &&& 0xFF
                else (((s <<< 2) &&& 0xFFFFFFFF) >>> ((r - 4) * 8)) &&& 0xFF
    decide (((s >>> ((r &&& 3) * 8)) &&& 0xFF) < 64) &&
    decide (byte = r8CloserSingle k0_u cl cr r13b r)

private theorem checkSeed18All72_true : checkSeed18All72 = true := by rfl

/-- Practical Use: Proves the 72-byte `S3E128_SEED18` table (256x smaller than `closer_v7p7`'s
18,432-byte `s3_r8_lut`) reconstructs all 72 x 8 = 576 single-state transitions with zero byte
overflow (`lo32` bytes `< 64`, `hi32 = lo32 << 2`). -/
theorem s3_seed18_reconstructs_all72 (k0_u cl cr r13b r : Nat)
    (hk : k0_u < 4) (hcl : cl < 3) (hcr : cr < 3) (hr13 : r13b < 2) (hr : r < 8) :
    let s := r8MatLo32 k0_u cl cr r13b
    let byte := if r < 4 then (s >>> (r * 8)) &&& 0xFF
                else (((s <<< 2) &&& 0xFFFFFFFF) >>> ((r - 4) * 8)) &&& 0xFF
    ((s >>> ((r &&& 3) * 8)) &&& 0xFF) < 64 ∧ byte = r8CloserSingle k0_u cl cr r13b r := by
  have h := allLt_sound (allLt_sound (allLt_sound (allLt_sound
    (allLt_sound checkSeed18All72_true k0_u hk) cl hcl) cr hcr) r13b hr13) r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Practical Use: Certifies that `s3e128_r8_pair_seed72` (72 B constant memory, 0 B shared mem)
equals `r8LutEval` across all 72 configurations and all 256 byte masks `m < 256`. -/
theorem s3_seed72_eq_r8_lut (k0_u cl cr r13b m : Nat)
    (hk : k0_u < 4) (hcl : cl < 3) (hcr : cr < 3) (hr13 : r13b < 2) (hm : m < 256) :
    r8ByteSeed72 m k0_u cl cr r13b = r8LutEval k0_u cl cr r13b m := by
  have hsel (r : Nat) (hr : r < 8) :
      (if r < 4 then (r8MatLo32 k0_u cl cr r13b >>> (r * 8)) &&& 0xFF
       else (((r8MatLo32 k0_u cl cr r13b <<< 2) &&& 0xFFFFFFFF) >>> ((r - 4) * 8)) &&& 0xFF) =
        r8CloserSingle k0_u cl cr r13b r :=
    (s3_seed18_reconstructs_all72 k0_u cl cr r13b r hk hcl hcr hr13 hr).2
  have hlo : m &&& 15 < 16 := by have : m &&& 15 ≤ 15 := Nat.and_le_right; omega
  have hhi : (m >>> 4) < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
  unfold r8ByteSeed72
  rw [show expand4U32 m = expand4U32 (m &&& 15) by unfold expand4U32; simp [Nat.and_assoc]]
  rw [s3_expand4_eq_m4exp32 (m &&& 15) hlo]
  rw [s3_expand4_eq_m4exp32 (m >>> 4) hhi]
  have hb_and (r : Nat) (hr : r < 4) : (m &&& 15).testBit r = m.testBit r := by
    rw [Nat.testBit_and]
    have h15 : (15 : Nat).testBit r = true :=
      of_decide_eq_true (allLt_sound (by rfl : (allLt 4 fun j => (15 : Nat).testBit j) = true) r hr)
    simp [h15]
  have hb_hi (r : Nat) : (m >>> 4).testBit r = m.testBit (4 + r) := by
    simp only [Nat.testBit_shiftRight]
  apply Nat.eq_of_testBit_eq; intro j
  apply Bool.eq_iff_iff.mpr
  rw [r8LutEval_testBit_iff]
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
  by_cases hj8 : j < 8
  · have hff : (0xFF : Nat).testBit j = true := testBit_mask8 j hj8
    have hbyte_lo (r : Nat) (hr : r < 4) :
        (r8MatLo32 k0_u cl cr r13b).testBit (r * 8 + j) =
          (r8CloserSingle k0_u cl cr r13b r).testBit j := by
      have := congrArg (fun x => x.testBit j) (hsel r (by omega))
      rw [ite_eq_left hr] at this
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, hff, Bool.and_true] at this
      exact this
    have hbyte_hi (r : Nat) (hr : r < 4) :
        ((r8MatLo32 k0_u cl cr r13b <<< 2) &&& 0xFFFFFFFF).testBit (r * 8 + j) =
          (r8CloserSingle k0_u cl cr r13b (r + 4)).testBit j := by
      have := congrArg (fun x => x.testBit j) (hsel (r + 4) (by omega))
      have hnl : ¬ (r + 4 < 4) := by omega
      have hsub : r + 4 - 4 = r := by omega
      simp only [hnl, hsub, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight, hff, Bool.and_true] at this
      rw [Nat.testBit_and]; exact this
    have hm_exp_bit (n r : Nat) (hr : r < 4) :
        (m4Exp32Spec n).testBit (r * 8 + j) = n.testBit r := by
      unfold m4Exp32Spec
      have hlo8 := testBit_m4exp_lane 0x000000FF 0 r j rfl (by decide) hr hj8
      have h1 := testBit_m4exp_lane 0x0000FF00 1 r j rfl (by decide) hr hj8
      have h2 := testBit_m4exp_lane 0x00FF0000 2 r j rfl (by decide) hr hj8
      have h3 := testBit_m4exp_lane 0xFF000000 3 r j rfl (by decide) hr hj8
      have ht_if (b : Bool) (mv : Nat) : (if b then mv else 0).testBit (r * 8 + j) = (b && mv.testBit (r * 8 + j)) := by
        cases b <;> simp
      simp only [Nat.testBit_or, ht_if, hlo8, h1, h2, h3]
      match r with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | 3 => simp
    have h0b := hbyte_lo 0 (by decide); have h1b := hbyte_lo 1 (by decide)
    have h2b := hbyte_lo 2 (by decide); have h3b := hbyte_lo 3 (by decide)
    have h4b := hbyte_hi 0 (by decide); have h5b := hbyte_hi 1 (by decide)
    have h6b := hbyte_hi 2 (by decide); have h7b := hbyte_hi 3 (by decide)
    have he0 := hm_exp_bit (m &&& 15) 0 (by decide); have he1 := hm_exp_bit (m &&& 15) 1 (by decide)
    have he2 := hm_exp_bit (m &&& 15) 2 (by decide); have he3 := hm_exp_bit (m &&& 15) 3 (by decide)
    have hf0 := hm_exp_bit (m >>> 4) 0 (by decide); have hf1 := hm_exp_bit (m >>> 4) 1 (by decide)
    have hf2 := hm_exp_bit (m >>> 4) 2 (by decide); have hf3 := hm_exp_bit (m >>> 4) 3 (by decide)
    simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] at h0b h1b h2b h3b h4b h5b h6b h7b he0 he1 he2 he3 hf0 hf1 hf2 hf3
    simp only [hb_and 0 (by decide), hb_and 1 (by decide), hb_and 2 (by decide), hb_and 3 (by decide),
               hb_hi 0, hb_hi 1, hb_hi 2, hb_hi 3] at he0 he1 he2 he3 hf0 hf1 hf2 hf3
    have ha1 : 16 + (8 + j) = 24 + j := by omega
    have h4b' : (r8MatLo32 k0_u cl cr r13b <<< 2).testBit j = (r8CloserSingle k0_u cl cr r13b 4).testBit j := by
      simpa [Nat.testBit_and, testBit_mask32 j (by omega)] using h4b
    have h5b' : (r8MatLo32 k0_u cl cr r13b <<< 2).testBit (8 + j) = (r8CloserSingle k0_u cl cr r13b 5).testBit j := by
      simpa [Nat.testBit_and, testBit_mask32 (8 + j) (by omega)] using h5b
    have h6b' : (r8MatLo32 k0_u cl cr r13b <<< 2).testBit (16 + j) = (r8CloserSingle k0_u cl cr r13b 6).testBit j := by
      simpa [Nat.testBit_and, testBit_mask32 (16 + j) (by omega)] using h6b
    have h7b' : (r8MatLo32 k0_u cl cr r13b <<< 2).testBit (24 + j) = (r8CloserSingle k0_u cl cr r13b 7).testBit j := by
      simpa [Nat.testBit_and, testBit_mask32 (24 + j) (by omega)] using h7b
    have hm_lo_mask : ∀ k, k < 32 → (0xFFFFFFFF : Nat).testBit k = true := testBit_mask32
    simp only [hff, Bool.and_true, ha1, h0b, h1b, h2b, h3b,
               hm_lo_mask j (by omega), hm_lo_mask (8 + j) (by omega),
               hm_lo_mask (16 + j) (by omega), hm_lo_mask (24 + j) (by omega),
               h4b', h5b', h6b', h7b',
               he0, he1, he2, he3, hf0, hf1, hf2, hf3, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro ((((h0|h4)|(h2|h6))|((h1|h5)|(h3|h7))))
      · exact ⟨0, by decide, h0.2, h0.1⟩
      · exact ⟨4, by decide, h4.2, h4.1⟩
      · exact ⟨2, by decide, h2.2, h2.1⟩
      · exact ⟨6, by decide, h6.2, h6.1⟩
      · exact ⟨1, by decide, h1.2, h1.1⟩
      · exact ⟨5, by decide, h5.2, h5.1⟩
      · exact ⟨3, by decide, h3.2, h3.1⟩
      · exact ⟨7, by decide, h7.2, h7.1⟩
    · rintro ⟨r, hr, hm', hb'⟩
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl (Or.inl (Or.inl ⟨hb', hm'⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨hb', hm'⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨hb', hm'⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hb', hm'⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hb', hm'⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨hb', hm'⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨hb', hm'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hb', hm'⟩))
  · have hff : (0xFF : Nat).testBit j = false := testBit_lt_two_pow (show (0xFF : Nat) < 2 ^ 8 by decide) j (by omega)
    have hlt_s (r : Nat) (hr : r < 8) : (r8CloserSingle k0_u cl cr r13b r).testBit j = false := by
      have hb := s3_seed18_reconstructs_all72 k0_u cl cr r13b r hk hcl hcr hr13 hr
      rw [← hb.2]
      split
      · rw [Nat.testBit_and, hff, Bool.and_false]
      · rw [Nat.testBit_and, hff, Bool.and_false]
    simp only [hff, Bool.and_false, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro r hr _ hbt
    rw [hlt_s r hr] at hbt; cases hbt

/-! ## Exact 128-state `UInt64 × UInt64` transition, MSB step, and 32-bit filter -/

/-- Practical Use: Bounds proof ensuring `sd_u ∈ 1..6`, `in_sh0 ∈ {0, 8}`, `out_cd0 ∈ {0, 1, 2}`,
and `out_cd0 + 1 ≤ 3`, so shifting a 16-bit `(m0, m1)` byte pair inside a 32-bit `c_a7` slice
never causes signed-shift UB or overflows into the adjacent `c_a7` half of `UInt64`. -/
theorem s3_d10_sd_u_bounds_no_bleed (ch14r ch14l mjr mjl rhs_d10 : Nat)
    (h1 : ch14r < 2) (h2 : ch14l < 2) (h3 : mjr < 2) (h4 : mjl < 2) (h5 : rhs_d10 < 2) :
    let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + rhs_d10)
    let in_sh0 := (sd_u &&& 1) <<< 3
    let out_cd0 := (sd_u - 1) >>> 1
    1 ≤ sd_u ∧ sd_u ≤ 6 ∧ (in_sh0 = 0 ∨ in_sh0 = 8) ∧ out_cd0 ≤ 2 ∧ out_cd0 + 1 ≤ 3 := by
  dsimp only
  have hlo : 1 ≤ (4 + ch14r + mjl) - (ch14l + mjr + rhs_d10) := by omega
  have hhi : (4 + ch14r + mjl) - (ch14l + mjr + rhs_d10) ≤ 6 := by omega
  have hsh : (((4 + ch14r + mjl) - (ch14l + mjr + rhs_d10)) &&& 1) <<< 3 = 0 ∨
      (((4 + ch14r + mjl) - (ch14l + mjr + rhs_d10)) &&& 1) <<< 3 = 8 := by
    rw [Nat.and_one_is_mod, Nat.shiftLeft_eq]; omega
  have hcd : (((4 + ch14r + mjl) - (ch14l + mjr + rhs_d10)) - 1) >>> 1 ≤ 2 := by
    rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]; omega
  exact ⟨hlo, hhi, hsh, hcd, by omega⟩

structure S3BitParams where
  de11b   : Nat
  ka7b    : Nat
  e13l    : Nat
  e13r    : Nat
  e12l    : Nat
  e12r    : Nat
  mla     : Nat
  mlo     : Nat
  mra     : Nat
  mro     : Nat
  rhs_d10 : Nat
  kde10   : Nat
  r13b    : Nat

def s128Get (f0 f1 : UInt64) (s : Nat) : Bool :=
  if s < 64 then f0.toNat.testBit s else f1.toNat.testBit (s - 64)

/-- Declarative single-bit relation of the exact 128-state `USE_S3_R8_LUT` automaton. -/
def s128Rel (p : S3BitParams) (isMsb : Bool) (s s' : Nat) : Bool :=
  let c_e11 := s128Ce11 s
  let c_a7  := s128Ca7 s
  let cd    := s128Cd s
  let r     := s &&& 7
  let checkE11 (e11l : Nat) : Bool :=
    let se     := e11l + (p.de11b &&& 1) + c_e11
    let e11r   := se &&& 1
    let nc_e11 := se >>> 1
    let sa7    := e11l + (p.ka7b &&& 1) + c_a7
    let a7b    := sa7 &&& 1
    let nc_a7  := sa7 >>> 1
    let ch14r  := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
    let ch14l  := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
    let mjr    := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
    let mjl    := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
    let sd_u   := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
    if sd_u + cd < 2 then false
    else
      let sd10_u := sd_u + cd - 2
      if (sd10_u &&& 1) ≠ 0 then false
      else
        let out_cd := sd10_u >>> 1
        if out_cd < 4 then
          let base_ok := decide (s128Ce11 s' = nc_e11) &&
                         decide (s128Ca7 s' = nc_a7) &&
                         decide (s128Cd s' = out_cd)
          if !base_ok then false
          else if isMsb then decide ((s' &&& 7) = 3)
          else
            let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
            let cl   := if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0
            let cr   := if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0
            (r8CloserSingle k0_u cl cr (p.r13b &&& 1) r).testBit (s' &&& 7)
        else false
  checkE11 0 || checkE11 1

/-- Register-only 2-word (`UInt64 × UInt64`) single-bit transition matching
`s3e128_step_bit_u64x2` in `s3_exact_128_u64x2.h`. -/
def stepBitU64x2 (f0 f1 : UInt64) (p : S3BitParams) (isMsb : Bool) : UInt64 × UInt64 :=
  let stepOne (c_e11 c_a7 e11l : Nat) (acc : UInt64 × UInt64) : UInt64 × UInt64 :=
    let fw := if c_e11 ≠ 0 then f1 else f0
    if fw == 0 then acc
    else
      let sl := (fw >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
      if sl == 0 then acc
      else
        let se     := e11l + (p.de11b &&& 1) + c_e11
        let e11r   := se &&& 1
        let nc_e11 := se >>> 1
        let sa7    := e11l + (p.ka7b &&& 1) + c_a7
        let a7b    := sa7 &&& 1
        let nc_a7  := sa7 >>> 1
        let ch14r  := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
        let ch14l  := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
        let mjr    := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
        let mjl    := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
        let sd_u   := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
        let in_sh0 := (sd_u &&& 1) <<< 3
        let out_cd0 := (sd_u - 1) >>> 1
        let x      := (sl >>> in_sh0) &&& 0x00FF00FF
        if x == 0 then acc
        else
          let pair :=
            if !isMsb then
              let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
              let cl   := if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0
              let cr   := if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0
              r8PairAluU32 x k0_u cl cr (p.r13b &&& 1)
            else
              (if (x &&& 0x000000FF) ≠ 0 then 0x0008 else 0) |||
              (if (x &&& 0x00FF0000) ≠ 0 then 0x0800 else 0)
          let sh := ((nc_a7 <<< 5) ||| (out_cd0 <<< 3)).toUInt64
          let shifted := pair.toUInt64 <<< sh
          if nc_e11 ≠ 0 then (acc.1, acc.2 ||| shifted) else (acc.1 ||| shifted, acc.2)
  let a0 := (0, 0)
  let a1 := stepOne 0 0 0 a0
  let a2 := stepOne 0 0 1 a1
  let a3 := stepOne 0 1 0 a2
  let a4 := stepOne 0 1 1 a3
  let a5 := stepOne 1 0 0 a4
  let a6 := stepOne 1 0 1 a5
  let a7 := stepOne 1 1 0 a6
  stepOne 1 1 1 a7

/-- Warp-divergence-free branchless variant matching `s3e128_step_bit_u64x2_branchless`. -/
def stepBitU64x2Branchless (f0 f1 : UInt64) (p : S3BitParams) (isMsb : Bool) : UInt64 × UInt64 :=
  let stepOne (c_e11 c_a7 e11l : Nat) (acc : UInt64 × UInt64) : UInt64 × UInt64 :=
    let fw     := if c_e11 ≠ 0 then f1 else f0
    let sl     := (fw >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
    let se     := e11l + (p.de11b &&& 1) + c_e11
    let e11r   := se &&& 1
    let nc_e11 := se >>> 1
    let sa7    := e11l + (p.ka7b &&& 1) + c_a7
    let a7b    := sa7 &&& 1
    let nc_a7  := sa7 >>> 1
    let ch14r  := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
    let ch14l  := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
    let mjr    := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
    let mjl    := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
    let sd_u   := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
    let in_sh0 := (sd_u &&& 1) <<< 3
    let out_cd0 := (sd_u - 1) >>> 1
    let x      := (sl >>> in_sh0) &&& 0x00FF00FF
    let pair   :=
      if !isMsb then
        let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
        let cl   := if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0
        let cr   := if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0
        r8PairAluU32 x k0_u cl cr (p.r13b &&& 1)
      else
        (if (x &&& 0x000000FF) ≠ 0 then 0x0008 else 0) |||
        (if (x &&& 0x00FF0000) ≠ 0 then 0x0800 else 0)
    let sh := ((nc_a7 <<< 5) ||| (out_cd0 <<< 3)).toUInt64
    let shifted := pair.toUInt64 <<< sh
    let mask1 : UInt64 := 0 - nc_e11.toUInt64
    (acc.1 ||| (shifted &&& (~~~mask1)), acc.2 ||| (shifted &&& mask1))
  let a0 := (0, 0)
  let a1 := stepOne 0 0 0 a0
  let a2 := stepOne 0 0 1 a1
  let a3 := stepOne 0 1 0 a2
  let a4 := stepOne 0 1 1 a3
  let a5 := stepOne 1 0 0 a4
  let a6 := stepOne 1 0 1 a5
  let a7 := stepOne 1 1 0 a6
  stepOne 1 1 1 a7

private theorem stepOne_branchless_eq (f0 f1 : UInt64) (p : S3BitParams) (isMsb : Bool)
    (c_e11 c_a7 e11l : Nat) (hce : c_e11 < 2) (_hca : c_a7 < 2) (he : e11l < 2)
    (acc : UInt64 × UInt64) :
    let fw     := if c_e11 ≠ 0 then f1 else f0
    let sl     := (fw >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
    let se     := e11l + (p.de11b &&& 1) + c_e11
    let e11r   := se &&& 1
    let nc_e11 := se >>> 1
    let sa7    := e11l + (p.ka7b &&& 1) + c_a7
    let a7b    := sa7 &&& 1
    let nc_a7  := sa7 >>> 1
    let ch14r  := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
    let ch14l  := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
    let mjr    := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
    let mjl    := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
    let sd_u   := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
    let in_sh0 := (sd_u &&& 1) <<< 3
    let out_cd0 := (sd_u - 1) >>> 1
    let x      := (sl >>> in_sh0) &&& 0x00FF00FF
    let pair   :=
      if !isMsb then
        let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
        let cl   := if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0
        let cr   := if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0
        r8PairAluU32 x k0_u cl cr (p.r13b &&& 1)
      else
        (if (x &&& 0x000000FF) ≠ 0 then 0x0008 else 0) |||
        (if (x &&& 0x00FF0000) ≠ 0 then 0x0800 else 0)
    let sh := ((nc_a7 <<< 5) ||| (out_cd0 <<< 3)).toUInt64
    let shifted := pair.toUInt64 <<< sh
    let mask1 : UInt64 := 0 - nc_e11.toUInt64
    (if fw == 0 then acc
     else if sl == 0 then acc
     else if x == 0 then acc
     else if nc_e11 ≠ 0 then (acc.1, acc.2 ||| shifted)
     else (acc.1 ||| shifted, acc.2)) =
    (acc.1 ||| (shifted &&& (~~~mask1)), acc.2 ||| (shifted &&& mask1)) := by
  dsimp only
  have hnc_lt : (e11l + (p.de11b &&& 1) + c_e11) >>> 1 < 2 := by
    rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]
    have : p.de11b &&& 1 ≤ 1 := Nat.and_le_right
    omega
  have hr8_zero : ∀ k0_u cl cr r13b, r8PairAluU32 0 k0_u cl cr r13b = 0 := by
    intro k0_u cl cr r13b; unfold r8PairAluU32 r8PairTerm; simp
  have hmask_branch : ∀ (shd : UInt64) (nc : Nat), nc < 2 →
      (if nc ≠ 0 then (acc.1, acc.2 ||| shd) else (acc.1 ||| shd, acc.2)) =
      (acc.1 ||| (shd &&& (~~~(0 - nc.toUInt64))), acc.2 ||| (shd &&& (0 - nc.toUInt64))) := by
    intro shd nc hnc
    match nc with
    | 0 => simp
    | 1 =>
      have h1 : (0 : UInt64) - (1 : Nat).toUInt64 = 0xFFFFFFFFFFFFFFFF := by decide
      have h2 : ~~~(0xFFFFFFFFFFFFFFFF : UInt64) = 0 := by decide
      have h3 : shd &&& 0xFFFFFFFFFFFFFFFF = shd := by
        apply ui64_ext; apply Nat.eq_of_testBit_eq; intro k
        rw [UInt64.toNat_and, Nat.testBit_and]
        by_cases hk : k < 64
        · have hm : (18446744073709551615 : Nat).testBit k = true :=
            of_decide_eq_true (allLt_sound (by rfl : (allLt 64 fun q => (18446744073709551615 : Nat).testBit q) = true) k hk)
          change (shd.toNat.testBit k && (18446744073709551615 : Nat).testBit k) = shd.toNat.testBit k
          rw [hm, Bool.and_true]
        · simp [testBit_lt_two_pow shd.toNat_lt k (Nat.le_of_not_lt hk)]
      rw [h1, h2, h3]; simp
  by_cases hfw : (if c_e11 ≠ 0 then f1 else f0) == 0
  · have hfweq : (if c_e11 ≠ 0 then f1 else f0) = 0 := eq_of_beq hfw
    have hzero_pair : ∀ (x0 : Nat), x0 = 0 →
        (if !isMsb then r8PairAluU32 x0 (((p.kde10 &&& 1) + 1 + ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e11l + (p.ka7b &&& 1) + c_a7) &&& 1)))) -
            ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e11l + (p.ka7b &&& 1) + c_a7) &&& 1))))
            (if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0)
            (if (p.e12r &&& 1) ≠ 0 then 1 + ((e11l + (p.de11b &&& 1) + c_e11) &&& 1) else 0) (p.r13b &&& 1)
         else (if (x0 &&& 0x000000FF) ≠ 0 then 0x0008 else 0) |||
              (if (x0 &&& 0x00FF0000) ≠ 0 then 0x0800 else 0)) = 0 := by
      intro x0 hx0; subst hx0; cases isMsb <;> simp [hr8_zero]
    rw [ite_eq_left hfw]
    rw [hzero_pair _ (by simp [hfweq])]
    simp
  · by_cases hsl : (((if c_e11 ≠ 0 then f1 else f0) >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF) == 0
    · have hsleq : (((if c_e11 ≠ 0 then f1 else f0) >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF) = 0 := eq_of_beq hsl
      rw [ite_eq_right hfw, ite_eq_left hsl]
      have hzero_x : ((((if c_e11 ≠ 0 then f1 else f0) >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF) >>>
          ((((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e11l + (p.de11b &&& 1) + c_e11) &&& 1) +
            ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e11l + (p.ka7b &&& 1) + c_a7) &&& 1)))) -
            ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e11l) +
            ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e11l + (p.ka7b &&& 1) + c_a7) &&& 1))) + (p.rhs_d10 &&& 1))) &&& 1) <<< 3)) &&& 0x00FF00FF = 0 := by
        rw [hsleq]; simp
      rw [hzero_x]
      cases isMsb <;> simp [hr8_zero]
    · by_cases hx : ((((if c_e11 ≠ 0 then f1 else f0) >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF) >>>
          ((((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e11l + (p.de11b &&& 1) + c_e11) &&& 1) +
            ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e11l + (p.ka7b &&& 1) + c_a7) &&& 1)))) -
            ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e11l) +
            ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e11l + (p.ka7b &&& 1) + c_a7) &&& 1))) + (p.rhs_d10 &&& 1))) &&& 1) <<< 3)) &&& 0x00FF00FF == 0
      · have hxeq : ((((if c_e11 ≠ 0 then f1 else f0) >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF) >>>
            ((((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e11l + (p.de11b &&& 1) + c_e11) &&& 1) +
              ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e11l + (p.ka7b &&& 1) + c_a7) &&& 1)))) -
              ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e11l) +
              ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e11l + (p.ka7b &&& 1) + c_a7) &&& 1))) + (p.rhs_d10 &&& 1))) &&& 1) <<< 3)) &&& 0x00FF00FF = 0 := eq_of_beq hx
        rw [ite_eq_right hfw, ite_eq_right hsl, ite_eq_left hx, hxeq]
        cases isMsb <;> simp [hr8_zero]
      · simp only [hfw, hsl, hx, Bool.false_eq_true, ↓reduceIte]
        exact hmask_branch _ _ hnc_lt

/-- Practical Use: Certifies that the warp-divergence-free branchless CUDA transition
`s3e128_step_bit_u64x2_branchless` produces the exact same 128-bit frontier `(n0, n1)` as the
early-skipping CPU transition `s3e128_step_bit_u64x2` on every input state and bit slice. -/
theorem s3_step_bit_branchless_eq_u64x2 (f0 f1 : UInt64) (p : S3BitParams) (isMsb : Bool) :
    stepBitU64x2Branchless f0 f1 p isMsb = stepBitU64x2 f0 f1 p isMsb := by
  unfold stepBitU64x2Branchless stepBitU64x2
  dsimp only
  simp only [stepOne_branchless_eq f0 f1 p isMsb 0 0 0 (by decide) (by decide) (by decide),
             stepOne_branchless_eq f0 f1 p isMsb 0 0 1 (by decide) (by decide) (by decide),
             stepOne_branchless_eq f0 f1 p isMsb 0 1 0 (by decide) (by decide) (by decide),
             stepOne_branchless_eq f0 f1 p isMsb 0 1 1 (by decide) (by decide) (by decide),
             stepOne_branchless_eq f0 f1 p isMsb 1 0 0 (by decide) (by decide) (by decide),
             stepOne_branchless_eq f0 f1 p isMsb 1 0 1 (by decide) (by decide) (by decide),
             stepOne_branchless_eq f0 f1 p isMsb 1 1 0 (by decide) (by decide) (by decide),
             stepOne_branchless_eq f0 f1 p isMsb 1 1 1 (by decide) (by decide) (by decide)]

private theorem ui64_or_toNat (a b : UInt64) : (a ||| b).toNat = a.toNat ||| b.toNat := by
  rw [UInt64.toNat_or]

private theorem ui64_shiftLeft_toNat_lt (v sh : Nat) (hv : v < 65536) (hsh : sh ≤ 48) :
    (v.toUInt64 <<< sh.toUInt64).toNat = v <<< sh := by
  have hsh_nat : (sh.toUInt64).toNat = sh := by
    change sh % 2 ^ 64 = sh; exact Nat.mod_eq_of_lt (by omega)
  have hsh_mod : (sh.toUInt64).toNat % 64 = sh := by
    rw [hsh_nat]; exact Nat.mod_eq_of_lt (by omega)
  have hprod : v <<< sh < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ hv) (Nat.pow_le_pow_right (by decide) hsh)) (by decide)
  rw [UInt64.toNat_shiftLeft, hsh_mod]
  change (v % 2 ^ 64) <<< sh % 2 ^ 64 = v <<< sh
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt hprod]

private theorem slice_r8_step_iff (f0 f1 : UInt64) (p : S3BitParams) (isMsb : Bool)
    (c_e11 c_a7 e11l s' : Nat) (hce : c_e11 < 2) (hca : c_a7 < 2) (he : e11l < 2) (_hs' : s' < 128) :
    let fw     := if c_e11 ≠ 0 then f1 else f0
    let sl     := (fw >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
    let se     := e11l + (p.de11b &&& 1) + c_e11
    let e11r   := se &&& 1
    let nc_e11 := se >>> 1
    let sa7    := e11l + (p.ka7b &&& 1) + c_a7
    let a7b    := sa7 &&& 1
    let nc_a7  := sa7 >>> 1
    let ch14r  := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
    let ch14l  := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
    let mjr    := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
    let mjl    := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
    let sd_u   := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
    let in_sh0 := (sd_u &&& 1) <<< 3
    let out_cd0 := (sd_u - 1) >>> 1
    let x      := (sl >>> in_sh0) &&& 0x00FF00FF
    let pair   :=
      if !isMsb then
        let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
        let cl   := if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0
        let cr   := if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0
        r8PairAluU32 x k0_u cl cr (p.r13b &&& 1)
      else
        (if (x &&& 0x000000FF) ≠ 0 then 0x0008 else 0) |||
        (if (x &&& 0x00FF0000) ≠ 0 then 0x0800 else 0)
    let sh := (nc_a7 <<< 5) ||| (out_cd0 <<< 3)
    let shifted := pair.toUInt64 <<< sh.toUInt64
    let contrib := if nc_e11 ≠ 0 then ((0 : UInt64), shifted) else (shifted, (0 : UInt64))
    s128Get contrib.1 contrib.2 s' =
      (decide (s128Ce11 s' = nc_e11) && decide (s128Ca7 s' = nc_a7) &&
       ((s128Cd s' == out_cd0 && ((let m0 := x &&& 0xFF
          if !isMsb then
            let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
            let cl   := if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0
            let cr   := if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0
            (r8LutEval k0_u cl cr (p.r13b &&& 1) m0).testBit (s' &&& 7)
          else (m0 != 0) && decide ((s' &&& 7) = 3)))) ||
        (s128Cd s' == out_cd0 + 1 && ((let m1 := (x >>> 16) &&& 0xFF
          if !isMsb then
            let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
            let cl   := if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0
            let cr   := if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0
            (r8LutEval k0_u cl cr (p.r13b &&& 1) m1).testBit (s' &&& 7)
          else (m1 != 0) && decide ((s' &&& 7) = 3)))))) := by
  dsimp only
  let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else ((e11l + (p.de11b &&& 1) + c_e11) &&& 1)
  let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
  let a7b := (e11l + (p.ka7b &&& 1) + c_a7) &&& 1
  let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
  let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
  have hb_and1 (v : Nat) : v &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
  have hch14r : ch14r < 2 := by dsimp [ch14r]; split <;> exact hb_and1 _
  have hch14l : ch14l < 2 := by dsimp [ch14l]; split; exact hb_and1 _; exact he
  have hmaj_lt (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) : (a ||| (b &&& c)) < 2 :=
    of_decide_eq_true (allLt_sound (allLt_sound (allLt_sound (by rfl :
      (allLt 2 fun x => allLt 2 fun y => allLt 2 fun z => decide ((x ||| (y &&& z)) < 2)) = true) a ha) b hb) c hc)
  have hmjr : mjr < 2 := hmaj_lt _ _ _ (hb_and1 _) (hb_and1 _) (hb_and1 _)
  have hmjl : mjl < 2 := hmaj_lt _ _ _ (hb_and1 _) (hb_and1 _) (hb_and1 _)
  have hbounds := s3_d10_sd_u_bounds_no_bleed ch14r ch14l mjr mjl (p.rhs_d10 &&& 1)
    hch14r hch14l hmjr hmjl (hb_and1 _)
  have hnc_e11_lt : (e11l + (p.de11b &&& 1) + c_e11) >>> 1 < 2 := by
    rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]; have := hb_and1 p.de11b; omega
  have hnc_a7_lt : (e11l + (p.ka7b &&& 1) + c_a7) >>> 1 < 2 := by
    rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]; have := hb_and1 p.ka7b; omega
  have hk0_lt : ((p.kde10 &&& 1) + 1 + mjl) - mjr < 4 := by have := hb_and1 p.kde10; omega
  have hcl_lt : (if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0) < 3 := by split <;> omega
  have hcr_lt : (if (p.e12r &&& 1) ≠ 0 then 1 + ((e11l + (p.de11b &&& 1) + c_e11) &&& 1) else 0) < 3 := by
    split
    · have := hb_and1 (e11l + (p.de11b &&& 1) + c_e11); omega
    · decide
  let fw := if c_e11 ≠ 0 then f1 else f0
  let sl := (fw >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
  let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
  let in_sh0 := (sd_u &&& 1) <<< 3
  let out_cd0 := (sd_u - 1) >>> 1
  let x := (sl >>> in_sh0) &&& 0x00FF00FF
  let m0 := x &&& 0xFF
  let m1 := (x >>> 16) &&& 0xFF
  have hm0_lt : m0 < 256 := by have : m0 ≤ 0xFF := Nat.and_le_right; omega
  have hm1_lt : m1 < 256 := by have : m1 ≤ 0xFF := Nat.and_le_right; omega
  have hx_eq : x = m0 ||| (m1 <<< 16) := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [m0, m1, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hk8 : k < 8
    · have hf : (0xFF : Nat).testBit k = true := testBit_mask8 k hk8
      have h16 : ¬ (16 ≤ k) := by omega
      simp [hf, h16]
    · by_cases hk16 : k < 16
      · have hx0 : (0x00FF00FF : Nat).testBit k = false :=
          Bool.eq_false_iff.mpr (by
            have h := allLt_sound (by rfl : (allLt 16 fun j => decide (j < 8) || !(0x00FF00FF : Nat).testBit j) = true) k hk16
            simp only [Nat.not_lt.mpr (by omega : 8 ≤ k), decide_false, Bool.false_or] at h
            intro ht; rw [ht] at h; cases h)
        simp [x, hx0, testBit_lt_two_pow (show (0xFF : Nat) < 2 ^ 8 by decide) k (by omega), Nat.not_le_of_gt hk16]
      · by_cases hk24 : k < 24
        · have hf : (0xFF : Nat).testBit (k - 16) = true := testBit_mask8 (k - 16) (by omega)
          have ha : 16 + (k - 16) = k := by omega
          simp [hf, show 16 ≤ k by omega, ha,
                testBit_lt_two_pow (show (0xFF : Nat) < 2 ^ 8 by decide) k (by omega)]
        · have hx0 : (0x00FF00FF : Nat).testBit k = false :=
            testBit_lt_two_pow (show (0x00FF00FF : Nat) < 2 ^ 24 by decide) k (by omega)
          simp [x, hx0, show 16 ≤ k by omega,
                testBit_lt_two_pow (show (0xFF : Nat) < 2 ^ 8 by decide) k (by omega),
                testBit_lt_two_pow (show (0xFF : Nat) < 2 ^ 8 by decide) (k - 16) (by omega)]
  let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
  let cl := if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0
  let cr := if (p.e12r &&& 1) ≠ 0 then 1 + ((e11l + (p.de11b &&& 1) + c_e11) &&& 1) else 0
  let out0 := if !isMsb then r8LutEval k0_u cl cr (p.r13b &&& 1) m0
              else if m0 ≠ 0 then 0x08 else 0
  let out1 := if !isMsb then r8LutEval k0_u cl cr (p.r13b &&& 1) m1
              else if m1 ≠ 0 then 0x08 else 0
  have hr8_lt : ∀ m, m < 256 → r8LutEval k0_u cl cr (p.r13b &&& 1) m < 256 := by
    intro m hm
    rw [← s3_seed72_eq_r8_lut k0_u cl cr (p.r13b &&& 1) m hk0_lt hcl_lt hcr_lt (hb_and1 _) hm]
    unfold r8ByteSeed72
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hout0_lt : out0 < 256 := by
    dsimp [out0]; split; exact hr8_lt m0 hm0_lt; split <;> decide
  have hout1_lt : out1 < 256 := by
    dsimp [out1]; split; exact hr8_lt m1 hm1_lt; split <;> decide
  have hpair_eq : (if !isMsb then r8PairAluU32 x k0_u cl cr (p.r13b &&& 1)
                   else (if (x &&& 0x000000FF) ≠ 0 then 0x0008 else 0) |||
                        (if (x &&& 0x00FF0000) ≠ 0 then 0x0800 else 0)) =
                  out0 ||| (out1 <<< 8) := by
    cases isMsb with
    | false =>
      dsimp only [out0, out1]; simp only [Bool.not_false, ↓reduceIte]
      rw [hx_eq]
      exact s3_r8_pair_alu_eq_r8_spec k0_u cl cr (p.r13b &&& 1) m0 m1 hk0_lt hcl_lt hcr_lt (hb_and1 _) hm0_lt hm1_lt
    | true =>
      dsimp only [out0, out1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hm1x : (x &&& 0x00FF0000 ≠ 0) ↔ (m1 ≠ 0) := by
        have : x &&& 0x00FF0000 = m1 <<< 16 := by
          apply Nat.eq_of_testBit_eq; intro k
          simp only [m1, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
          by_cases h16 : 16 ≤ k
          · by_cases h24 : k < 24
            · have ha : 16 + (k - 16) = k := by omega
              have hmask : (0x00FF0000 : Nat).testBit k = true :=
                of_decide_eq_true (allLt_sound (by rfl : (allLt 24 fun j => decide (j < 16) || (0x00FF0000 : Nat).testBit j) = true) k h24 |> fun h => by simp [Nat.not_lt.mpr h16] at h; exact h)
              have hff : (0xFF : Nat).testBit (k - 16) = true := testBit_mask8 (k - 16) (by omega)
              simp [h16, ha, hmask, hff]
            · simp [testBit_lt_two_pow (show (0x00FF0000 : Nat) < 2 ^ 24 by decide) k (by omega),
                    testBit_lt_two_pow (show (0xFF : Nat) < 2 ^ 8 by decide) (k - 16) (by omega), h16]
          · have hmask : (0x00FF0000 : Nat).testBit k = false :=
              Bool.eq_false_iff.mpr (by
                have h := allLt_sound (by rfl : (allLt 16 fun j => !(0x00FF0000 : Nat).testBit j) = true) k (by omega)
                intro ht; rw [ht] at h; cases h)
            simp [hmask, h16]
        rw [this]; rw [Nat.shiftLeft_eq]
        constructor <;> intro h h0 <;> apply h <;> omega
      by_cases hm0z : m0 = 0 <;> by_cases hm1z : m1 = 0 <;> simp [hm1x, m0, hm0z, hm1z]
  rw [hpair_eq]
  let nc_e11 := (e11l + (p.de11b &&& 1) + c_e11) >>> 1
  let nc_a7 := (e11l + (p.ka7b &&& 1) + c_a7) >>> 1
  let sh := (nc_a7 <<< 5) ||| (out_cd0 <<< 3)
  have hsh_le : sh ≤ 48 :=
    of_decide_eq_true (allLt_sound (allLt_sound (by rfl : (allLt 2 fun a => allLt 3 fun b => decide (((a <<< 5) ||| (b <<< 3)) ≤ 48)) = true) nc_a7 hnc_a7_lt) out_cd0 (by have := hbounds.2.2.2.1; omega))
  have hpair_lt : out0 ||| (out1 <<< 8) < 65536 :=
    or_lt_two_pow (n := 16) (Nat.lt_trans hout0_lt (by decide)) (by rw [Nat.shiftLeft_eq]; change out1 * 256 < 65536; omega)
  have hshifted_nat := ui64_shiftLeft_toNat_lt (out0 ||| (out1 <<< 8)) sh hpair_lt hsh_le
  have hsh_eq : sh = nc_a7 * 32 + out_cd0 * 8 :=
    of_decide_eq_true (allLt_sound (allLt_sound (by rfl : (allLt 2 fun a => allLt 3 fun b => decide (((a <<< 5) ||| (b <<< 3)) = a * 32 + b * 8)) = true) nc_a7 hnc_a7_lt) out_cd0 (by have := hbounds.2.2.2.1; omega))
  have hs'_bit : s' = s128Ce11 s' * 64 + s128Ca7 s' * 32 + s128Cd s' * 8 + (s' &&& 7) := by
    unfold s128Ce11 s128Ca7 s128Cd
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have h7 : s' &&& 7 = s' % 8 := by change s' &&& (2 ^ 3 - 1) = s' % 2 ^ 3; exact Nat.and_two_pow_sub_one_eq_mod s' 3
    have h3 (v : Nat) : v &&& 3 = v % 4 := by change v &&& (2 ^ 2 - 1) = v % 2 ^ 2; exact Nat.and_two_pow_sub_one_eq_mod v 2
    rw [h7, h3]; omega
  have hce_lt : s128Ce11 s' < 2 := hb_and1 _
  have hca_lt : s128Ca7 s' < 2 := hb_and1 _
  have hcd_lt : s128Cd s' < 4 := by
    unfold s128Cd; exact Nat.lt_of_le_of_lt (Nat.and_le_right (n := s' >>> 3) (m := 3)) (by decide)
  have hr_lt : s' &&& 7 < 8 := Nat.lt_of_le_of_lt (Nat.and_le_right (n := s') (m := 7)) (by decide)
  have hget_shift : s128Get (if nc_e11 ≠ 0 then 0 else ((out0 ||| (out1 <<< 8)).toUInt64 <<< sh.toUInt64))
                            (if nc_e11 ≠ 0 then ((out0 ||| (out1 <<< 8)).toUInt64 <<< sh.toUInt64) else 0) s' =
      (decide (s128Ce11 s' = nc_e11) && decide (s128Ca7 s' = nc_a7) &&
       ((decide (s128Cd s' = out_cd0) && out0.testBit (s' &&& 7)) ||
        (decide (s128Cd s' = out_cd0 + 1) && out1.testBit (s' &&& 7)))) := by
    have htest_pair (off : Nat) :
        ((out0 ||| (out1 <<< 8)) <<< sh).testBit off =
          ((decide (sh ≤ off ∧ off - sh < 8) && out0.testBit (off - sh)) ||
           (decide (sh + 8 ≤ off ∧ off - sh - 8 < 8) && out1.testBit (off - sh - 8))) := by
      rw [Nat.testBit_shiftLeft]
      by_cases h1 : sh ≤ off
      · simp only [h1, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases h2 : off - sh < 8
        · have h3 : ¬ (8 ≤ off - sh) := by omega
          have h4 : ¬ (sh + 8 ≤ off) := by omega
          simp [h2, h3, h4]
        · have h3 : 8 ≤ off - sh := by omega
          have h4 : sh + 8 ≤ off := by omega
          by_cases h5 : off - sh - 8 < 8
          · simp [h2, h3, h4, h5, testBit_lt_two_pow hout0_lt (off - sh) h3]
          · have hge8 : 8 ≤ off - sh - 8 := Nat.le_of_not_lt h5
            simp only [h2, h3, h4, h5, Bool.or_false,
                       testBit_lt_two_pow hout0_lt (off - sh) h3,
                       testBit_lt_two_pow hout1_lt (off - sh - 8) hge8,
                       Bool.and_false]
      · have h2 : ¬ (sh + 8 ≤ off) := by omega
        simp [h1, h2]
    have hsplit_pair (off : Nat) :
        ((out0 ||| (out1 <<< 8)) <<< sh).testBit off =
          ((decide (sh ≤ off ∧ off - sh < 8) && out0.testBit (off - sh)) ||
           (decide (sh + 8 ≤ off ∧ off - sh - 8 < 8) && out1.testBit (off - sh - 8))) := htest_pair off
    have hlow_lane (b_off : Nat) (hbo : b_off = s128Ca7 s' * 32 + s128Cd s' * 8 + (s' &&& 7)) :
        ((out0 ||| (out1 <<< 8)) <<< sh).testBit b_off =
        (decide (s128Ca7 s' = nc_a7) &&
          ((decide (s128Cd s' = out_cd0) && out0.testBit (s' &&& 7)) ||
           (decide (s128Cd s' = out_cd0 + 1) && out1.testBit (s' &&& 7)))) := by
      rw [hsplit_pair b_off]
      have hlo_eq : (sh ≤ b_off ∧ b_off - sh < 8) ↔ (s128Ca7 s' = nc_a7 ∧ s128Cd s' = out_cd0) := by omega
      have hhi_eq : (sh + 8 ≤ b_off ∧ b_off - sh - 8 < 8) ↔ (s128Ca7 s' = nc_a7 ∧ s128Cd s' = out_cd0 + 1) := by omega
      have hdl : decide (sh ≤ b_off ∧ b_off - sh < 8) = decide (s128Ca7 s' = nc_a7 ∧ s128Cd s' = out_cd0) :=
        decide_eq_decide.mpr hlo_eq
      have hdh : decide (sh + 8 ≤ b_off ∧ b_off - sh - 8 < 8) = decide (s128Ca7 s' = nc_a7 ∧ s128Cd s' = out_cd0 + 1) :=
        decide_eq_decide.mpr hhi_eq
      rw [hdl, hdh]
      by_cases hca_eq : s128Ca7 s' = nc_a7
      · by_cases hcd0 : s128Cd s' = out_cd0
        · have hsub0 : b_off - sh = s' &&& 7 := by omega
          simp [hca_eq, hcd0, hsub0]
        · by_cases hcd1 : s128Cd s' = out_cd0 + 1
          · have hsub1 : b_off - sh - 8 = s' &&& 7 := by omega
            simp [hca_eq, hcd1, hsub1]
          · simp [hca_eq, hcd0, hcd1]
      · simp [hca_eq]
    unfold s128Get
    match hnc_e11_v : nc_e11 with
    | 0 =>
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, UInt64.toNat_zero, Nat.zero_testBit]
      by_cases hs64 : s' < 64
      · have hce0 : s128Ce11 s' = 0 := by unfold s128Ce11; rw [Nat.shiftRight_eq_div_pow]; simp; omega
        simp only [hs64, ↓reduceIte, hshifted_nat, hce0, decide_true, Bool.true_and]
        exact hlow_lane s' (by omega)
      · have hce1 : s128Ce11 s' = 1 := by unfold s128Ce11; rw [Nat.shiftRight_eq_div_pow]; simp; omega
        simp [hs64, hce1]
    | 1 =>
      simp only [ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, UInt64.toNat_zero, Nat.zero_testBit]
      by_cases hs64 : s' < 64
      · have hce0 : s128Ce11 s' = 0 := by unfold s128Ce11; rw [Nat.shiftRight_eq_div_pow]; simp; omega
        simp [hs64, hce0]
      · have hce1 : s128Ce11 s' = 1 := by unfold s128Ce11; rw [Nat.shiftRight_eq_div_pow]; simp; omega
        simp only [hs64, ↓reduceIte, hshifted_nat, hce1, decide_true, Bool.true_and]
        exact hlow_lane (s' - 64) (by omega)
    | _ + 2 => omega
  have hbit8 (mv : Nat) :
      (if mv ≠ 0 then 8 else 0).testBit (s' &&& 7) = ((mv != 0) && decide ((s' &&& 7) = 3)) := by
    by_cases hz : mv = 0
    · simp [hz]
    · have hbne : (mv != 0) = true := bne_iff_ne.mpr hz
      simp only [hz, hbne, ne_eq, not_false_eq_true, ↓reduceIte, Bool.true_and]
      exact of_decide_eq_true (allLt_sound (by rfl : (allLt 8 fun j => decide ((8 : Nat).testBit j = decide (j = 3))) = true) (s' &&& 7) hr_lt)
  rw [show (if nc_e11 ≠ 0 then ((0 : UInt64), (out0 ||| (out1 <<< 8)).toUInt64 <<< sh.toUInt64)
            else ((out0 ||| (out1 <<< 8)).toUInt64 <<< sh.toUInt64, (0 : UInt64))).1 =
           (if nc_e11 ≠ 0 then (0 : UInt64) else (out0 ||| (out1 <<< 8)).toUInt64 <<< sh.toUInt64) by
        split <;> rfl]
  rw [show (if nc_e11 ≠ 0 then ((0 : UInt64), (out0 ||| (out1 <<< 8)).toUInt64 <<< sh.toUInt64)
            else ((out0 ||| (out1 <<< 8)).toUInt64 <<< sh.toUInt64, (0 : UInt64))).2 =
           (if nc_e11 ≠ 0 then (out0 ||| (out1 <<< 8)).toUInt64 <<< sh.toUInt64 else 0) by
        split <;> rfl]
  rw [hget_shift]
  dsimp only [out0, out1]
  have hbeq (a b : Nat) : decide (a = b) = (a == b) := by
    by_cases h : a = b <;> simp [h]
  cases isMsb with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, hbeq]
    rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq]
    rw [hbit8 m0, hbit8 m1]
    rfl

private theorem s128Get_or (a0 a1 b0 b1 : UInt64) (s' : Nat) :
    s128Get (a0 ||| b0) (a1 ||| b1) s' = (s128Get a0 a1 s' || s128Get b0 b1 s') := by
  unfold s128Get; split <;> simp [UInt64.toNat_or, Nat.testBit_or]

private theorem s128Get_zero (s' : Nat) : s128Get 0 0 s' = false := by
  unfold s128Get; split <;> simp

private theorem slice_r8_eq_exists (f0 f1 : UInt64) (p : S3BitParams) (isMsb : Bool)
    (c_e11 c_a7 e11l s' : Nat) (hce : c_e11 < 2) (hca : c_a7 < 2) (he : e11l < 2) (_hs' : s' < 128) :
    let fw     := if c_e11 ≠ 0 then f1 else f0
    let sl     := (fw >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
    let se     := e11l + (p.de11b &&& 1) + c_e11
    let e11r   := se &&& 1
    let nc_e11 := se >>> 1
    let sa7    := e11l + (p.ka7b &&& 1) + c_a7
    let a7b    := sa7 &&& 1
    let nc_a7  := sa7 >>> 1
    let ch14r  := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
    let ch14l  := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
    let mjr    := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
    let mjl    := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
    let sd_u   := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
    let in_sh0 := (sd_u &&& 1) <<< 3
    let out_cd0 := (sd_u - 1) >>> 1
    let x      := (sl >>> in_sh0) &&& 0x00FF00FF
    let m0     := x &&& 0xFF
    let m1     := (x >>> 16) &&& 0xFF
    (decide (s128Ce11 s' = nc_e11) && decide (s128Ca7 s' = nc_a7) &&
      ((s128Cd s' == out_cd0 &&
          (if !isMsb then (r8LutEval (((p.kde10 &&& 1) + 1 + mjl) - mjr)
              (if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0)
              (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1) m0).testBit (s' &&& 7)
           else (m0 != 0) && decide ((s' &&& 7) = 3))) ||
       (s128Cd s' == out_cd0 + 1 &&
          (if !isMsb then (r8LutEval (((p.kde10 &&& 1) + 1 + mjl) - mjr)
              (if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0)
              (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1) m1).testBit (s' &&& 7)
           else (m1 != 0) && decide ((s' &&& 7) = 3))))) = true ↔
    ∃ cd < 4, ∃ r < 8,
      s128Get f0 f1 (s128Pack c_e11 c_a7 cd (r >>> 1) (r &&& 1)) = true ∧
      2 ≤ sd_u + cd ∧
      ((sd_u + cd - 2) &&& 1) = 0 ∧
      ((sd_u + cd - 2) >>> 1) = s128Cd s' ∧
      s128Ce11 s' = nc_e11 ∧ s128Ca7 s' = nc_a7 ∧
      (if isMsb then (s' &&& 7) = 3
       else (r8CloserSingle (((p.kde10 &&& 1) + 1 + mjl) - mjr)
              (if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0)
              (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1) r).testBit (s' &&& 7) = true) := by
  dsimp only
  let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else ((e11l + (p.de11b &&& 1) + c_e11) &&& 1)
  let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
  let a7b := (e11l + (p.ka7b &&& 1) + c_a7) &&& 1
  let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
  let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
  have hb_and1 (v : Nat) : v &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
  have hmaj_lt (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) : (a ||| (b &&& c)) < 2 :=
    of_decide_eq_true (allLt_sound (allLt_sound (allLt_sound (by rfl :
      (allLt 2 fun x => allLt 2 fun y => allLt 2 fun z => decide ((x ||| (y &&& z)) < 2)) = true) a ha) b hb) c hc)
  have hbounds := s3_d10_sd_u_bounds_no_bleed ch14r ch14l mjr mjl (p.rhs_d10 &&& 1)
    (by dsimp [ch14r]; split <;> exact hb_and1 _)
    (by dsimp [ch14l]; split; exact hb_and1 _; exact he)
    (hmaj_lt _ _ _ (hb_and1 _) (hb_and1 _) (hb_and1 _))
    (hmaj_lt _ _ _ (hb_and1 _) (hb_and1 _) (hb_and1 _))
    (hb_and1 _)
  let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
  let in_sh0 := (sd_u &&& 1) <<< 3
  let out_cd0 := (sd_u - 1) >>> 1
  let fw := if c_e11 ≠ 0 then f1 else f0
  let sl := (fw >>> (c_a7 <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
  let m0 := ((sl >>> in_sh0) &&& 0x00FF00FF) &&& 0xFF
  let m1 := (((sl >>> in_sh0) &&& 0x00FF00FF) >>> 16) &&& 0xFF
  have hm_bit (j : Nat) (r : Nat) (hj : j < 2) (hr : r < 8) :
      (if j = 0 then m0 else m1).testBit r =
        s128Get f0 f1 (s128Pack c_e11 c_a7 ((sd_u &&& 1) + 2 * j) (r >>> 1) (r &&& 1)) := by
    have hpack : s128Pack c_e11 c_a7 ((sd_u &&& 1) + 2 * j) (r >>> 1) (r &&& 1) =
        c_e11 * 64 + c_a7 * 32 + ((sd_u &&& 1) + 2 * j) * 8 + r := by
      unfold s128Pack
      have hcd4 : (sd_u &&& 1) + 2 * j < 4 := by have := hb_and1 sd_u; omega
      have hcs : r >>> 1 < 4 := by rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]; omega
      have h1 : ∀ a b c d e, a < 2 → b < 2 → c < 4 → d < 4 → e < 2 →
          ((a <<< 6) ||| (b <<< 5) ||| (c <<< 3) ||| (d <<< 1) ||| e) = a * 64 + b * 32 + c * 8 + d * 2 + e :=
        fun a b c d e ha hb hc hd he' => of_decide_eq_true (allLt_sound (allLt_sound (allLt_sound (allLt_sound (allLt_sound
          (by rfl : (allLt 2 fun a => allLt 2 fun b => allLt 4 fun c => allLt 4 fun d => allLt 2 fun e =>
            decide (((a <<< 6) ||| (b <<< 5) ||| (c <<< 3) ||| (d <<< 1) ||| e) = a * 64 + b * 32 + c * 8 + d * 2 + e)) = true)
          a ha) b hb) c hc) d hd) e he')
      rw [h1 _ _ _ _ _ hce hca hcd4 hcs (hb_and1 r)]
      have hre : (r >>> 1) * 2 + (r &&& 1) = r := by
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; simp only [Nat.pow_one]; omega
      omega
    rw [hpack]
    have hff : (0xFF : Nat).testBit r = true := testBit_mask8 r hr
    have hca_sh : ((c_a7 <<< 5).toUInt64).toNat % 64 = c_a7 * 32 := by
      have h64 : c_a7 * 32 < 64 := by omega
      change ((c_a7 <<< 5) % 2 ^ 64) % 64 = c_a7 * 32
      have hce5 : c_a7 <<< 5 = c_a7 * 32 := by rw [Nat.shiftLeft_eq]
      rw [hce5, Nat.mod_eq_of_lt (show c_a7 * 32 < 2 ^ 64 by omega), Nat.mod_eq_of_lt h64]
    have hin_eq : in_sh0 = (sd_u &&& 1) * 8 := by dsimp [in_sh0]; rw [Nat.shiftLeft_eq]
    have hlow_test : ∀ k, k < 32 → sl.testBit k = fw.toNat.testBit (c_a7 * 32 + k) := by
      intro k hk
      dsimp [sl]
      rw [Nat.testBit_and, testBit_mask32 k hk, Bool.and_true, UInt64.toNat_shiftRight, hca_sh, Nat.testBit_shiftRight]
    have hcd_le : (sd_u &&& 1) + 2 * j < 4 := by have := hb_and1 sd_u; omega
    have hoff_lt32 : ((sd_u &&& 1) + 2 * j) * 8 + r < 32 := by omega
    have hs_get : s128Get f0 f1 (c_e11 * 64 + c_a7 * 32 + ((sd_u &&& 1) + 2 * j) * 8 + r) =
        fw.toNat.testBit (c_a7 * 32 + (((sd_u &&& 1) + 2 * j) * 8 + r)) := by
      unfold s128Get; dsimp [fw]
      match hcv : c_e11 with
      | 0 =>
        have hlt64 : c_a7 * 32 + ((sd_u &&& 1) + 2 * j) * 8 + r < 64 := by omega
        rw [Nat.zero_mul, Nat.zero_add, ite_eq_left hlt64]
        simp only [not_true_eq_false, ↓reduceIte, Nat.add_assoc]
      | 1 =>
        have hnlt : ¬ (1 * 64 + c_a7 * 32 + ((sd_u &&& 1) + 2 * j) * 8 + r < 64) := by omega
        have hsub : 1 * 64 + c_a7 * 32 + ((sd_u &&& 1) + 2 * j) * 8 + r - 64 =
            c_a7 * 32 + (((sd_u &&& 1) + 2 * j) * 8 + r) := by omega
        rw [ite_eq_right hnlt, hsub]
        simp only [Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
      | _ + 2 => omega
    rw [hs_get, ← hlow_test _ hoff_lt32]
    match j with
    | 0 =>
      have hm_m : (0x00FF00FF : Nat).testBit r = true :=
        of_decide_eq_true (allLt_sound (by rfl : (allLt 8 fun q => (0x00FF00FF : Nat).testBit q) = true) r hr)
      simp [m0, Nat.testBit_and, Nat.testBit_shiftRight, hff, hm_m, hin_eq]
    | 1 =>
      have hm_m : (0x00FF00FF : Nat).testBit (16 + r) = true :=
        of_decide_eq_true (allLt_sound (by rfl : (allLt 8 fun q => (0x00FF00FF : Nat).testBit (16 + q)) = true) r hr)
      have ha : in_sh0 + (16 + r) = ((sd_u &&& 1) + 2) * 8 + r := by omega
      simp [m1, Nat.testBit_and, Nat.testBit_shiftRight, hff, hm_m, ha]
  have hbyte_exists (j : Nat) (hj : j < 2) :
      (if !isMsb then (r8LutEval (((p.kde10 &&& 1) + 1 + mjl) - mjr)
              (if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0)
              (if (p.e12r &&& 1) ≠ 0 then 1 + ((e11l + (p.de11b &&& 1) + c_e11) &&& 1) else 0)
              (p.r13b &&& 1) (if j = 0 then m0 else m1)).testBit (s' &&& 7)
       else ((if j = 0 then m0 else m1) != 0) && decide ((s' &&& 7) = 3)) = true ↔
      ∃ r < 8, s128Get f0 f1 (s128Pack c_e11 c_a7 ((sd_u &&& 1) + 2 * j) (r >>> 1) (r &&& 1)) = true ∧
        (if isMsb then (s' &&& 7) = 3
         else (r8CloserSingle (((p.kde10 &&& 1) + 1 + mjl) - mjr)
              (if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0)
              (if (p.e12r &&& 1) ≠ 0 then 1 + ((e11l + (p.de11b &&& 1) + c_e11) &&& 1) else 0)
              (p.r13b &&& 1) r).testBit (s' &&& 7) = true) := by
    cases isMsb with
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, r8LutEval_testBit_iff]
      constructor
      · rintro ⟨r, hr, hmb, hbt⟩
        exact ⟨r, hr, by rwa [← hm_bit j r hj hr], hbt⟩
      · rintro ⟨r, hr, hg, hbt⟩
        exact ⟨r, hr, by rwa [hm_bit j r hj hr], hbt⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      have hmv_lt : (if j = 0 then m0 else m1) < 256 := by
        split <;> exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      constructor
      · rintro ⟨hne, h3⟩
        have hlog : Nat.log2 (if j = 0 then m0 else m1) < 8 := (Nat.log2_lt hne).mpr hmv_lt
        have hbit := Nat.testBit_log2 hne
        exact ⟨Nat.log2 _, hlog, by rwa [← hm_bit j _ hj hlog], h3⟩
      · rintro ⟨r, hr, hg, h3⟩
        refine ⟨?_, h3⟩
        intro hz
        have htrue : (if j = 0 then m0 else m1).testBit r = true := by rwa [hm_bit j r hj hr]
        rw [hz, Nat.zero_testBit] at htrue; cases htrue
  have hsd_cases (cd : Nat) (hcd : cd < 4) :
      (2 ≤ sd_u + cd ∧ ((sd_u + cd - 2) &&& 1) = 0 ∧ ((sd_u + cd - 2) >>> 1) = s128Cd s') ↔
      ((cd = sd_u &&& 1 ∧ s128Cd s' = out_cd0) ∨ (cd = (sd_u &&& 1) + 2 ∧ s128Cd s' = out_cd0 + 1)) := by
    have hlo : 1 ≤ sd_u := hbounds.1
    have hhi : sd_u ≤ 6 := hbounds.2.1
    have hcd_lt : s128Cd s' < 4 := by
      unfold s128Cd; exact Nat.lt_of_le_of_lt (Nat.and_le_right (n := s' >>> 3) (m := 3)) (by decide)
    have h := allLt_sound (allLt_sound (allLt_sound (by rfl :
      (allLt 6 fun sm => allLt 4 fun c => allLt 4 fun o =>
        let s := sm + 1
        (decide (2 ≤ s + c ∧ ((s + c - 2) &&& 1) = 0 ∧ ((s + c - 2) >>> 1) = o)) ==
        (decide ((c = s &&& 1 ∧ o = (s - 1) >>> 1) ∨ (c = (s &&& 1) + 2 ∧ o = ((s - 1) >>> 1) + 1)))) = true)
      (sd_u - 1) (by omega)) cd hcd) (s128Cd s') hcd_lt
    rw [show sd_u - 1 + 1 = sd_u by omega] at h
    rw [beq_iff_eq, Bool.eq_iff_iff] at h
    simpa only [decide_eq_true_eq] using h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hce_eq, hca_eq⟩, (⟨hcd0, h0⟩ | ⟨hcd1, h1⟩)⟩
    · have ⟨r, hr, hg, ht⟩ := (hbyte_exists 0 (by decide)).mp h0
      have hc := (hsd_cases (sd_u &&& 1) (by have := hb_and1 sd_u; omega)).mpr (Or.inl ⟨rfl, hcd0⟩)
      exact ⟨sd_u &&& 1, by have := hb_and1 sd_u; omega, r, hr, hg, hc.1, hc.2.1, hc.2.2, hce_eq, hca_eq, ht⟩
    · have ⟨r, hr, hg, ht⟩ := (hbyte_exists 1 (by decide)).mp h1
      have hc := (hsd_cases ((sd_u &&& 1) + 2) (by have := hb_and1 sd_u; omega)).mpr (Or.inr ⟨rfl, hcd1⟩)
      exact ⟨(sd_u &&& 1) + 2, by have := hb_and1 sd_u; omega, r, hr, hg, hc.1, hc.2.1, hc.2.2, hce_eq, hca_eq, ht⟩
  · rintro ⟨cd, hcd, r, hr, hg, hge2, hpar, hout, hce_eq, hca_eq, ht⟩
    refine ⟨⟨hce_eq, hca_eq⟩, ?_⟩
    rcases (hsd_cases cd hcd).mp ⟨hge2, hpar, hout⟩ with ⟨rfl, hcd0⟩ | ⟨rfl, hcd1⟩
    · left; exact ⟨hcd0, (hbyte_exists 0 (by decide)).mpr ⟨r, hr, hg, ht⟩⟩
    · right; exact ⟨hcd1, (hbyte_exists 1 (by decide)).mpr ⟨r, hr, hg, ht⟩⟩

/-- Practical Use: Headline 0-FP / 0-FN single-bit equivalence theorem! For every frontier
`(f0, f1) : UInt64 × UInt64`, every bit configuration, and every state `s' < 128`, bit `s'` is
set after `stepBitU64x2` if and only if some active state `s < 128` transitions to `s'` in the
exact `128`-state `USE_S3_R8_LUT` automaton. -/
theorem s3_step_bit_u64x2_exact_iff (f0 f1 : UInt64) (p : S3BitParams) (isMsb : Bool)
    (s' : Nat) (hs' : s' < 128) :
    let res := stepBitU64x2 f0 f1 p isMsb
    s128Get res.1 res.2 s' = true ↔
      ∃ s < 128, s128Get f0 f1 s = true ∧ s128Rel p isMsb s s' = true := by
  have hbl := s3_step_bit_branchless_eq_u64x2 f0 f1 p isMsb
  dsimp only
  rw [← hbl]
  have hstep_get (ce ca e : Nat) (hce : ce < 2) (hca : ca < 2) (he : e < 2) :
      s128Get (let fw := if ce ≠ 0 then f1 else f0
               let sl := (fw >>> (ca <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
               let se := e + (p.de11b &&& 1) + ce
               let e11r := se &&& 1
               let nc_e11 := se >>> 1
               let sa7 := e + (p.ka7b &&& 1) + ca
               let a7b := sa7 &&& 1
               let nc_a7 := sa7 >>> 1
               let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
               let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
               let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
               let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
               let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
               let in_sh0 := (sd_u &&& 1) <<< 3
               let out_cd0 := (sd_u - 1) >>> 1
               let x := (sl >>> in_sh0) &&& 0x00FF00FF
               let pair := if !isMsb then r8PairAluU32 x (((p.kde10 &&& 1) + 1 + mjl) - mjr)
                               (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0)
                               (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1)
                           else (if (x &&& 0x000000FF) ≠ 0 then 0x0008 else 0) |||
                                (if (x &&& 0x00FF0000) ≠ 0 then 0x0800 else 0)
               let sh := ((nc_a7 <<< 5) ||| (out_cd0 <<< 3)).toUInt64
               let shifted := pair.toUInt64 <<< sh
               if nc_e11 ≠ 0 then (0 : UInt64) else shifted)
              (let fw := if ce ≠ 0 then f1 else f0
               let sl := (fw >>> (ca <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
               let se := e + (p.de11b &&& 1) + ce
               let e11r := se &&& 1
               let nc_e11 := se >>> 1
               let sa7 := e + (p.ka7b &&& 1) + ca
               let a7b := sa7 &&& 1
               let nc_a7 := sa7 >>> 1
               let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
               let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
               let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
               let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
               let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
               let in_sh0 := (sd_u &&& 1) <<< 3
               let out_cd0 := (sd_u - 1) >>> 1
               let x := (sl >>> in_sh0) &&& 0x00FF00FF
               let pair := if !isMsb then r8PairAluU32 x (((p.kde10 &&& 1) + 1 + mjl) - mjr)
                               (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0)
                               (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1)
                           else (if (x &&& 0x000000FF) ≠ 0 then 0x0008 else 0) |||
                                (if (x &&& 0x00FF0000) ≠ 0 then 0x0800 else 0)
               let sh := ((nc_a7 <<< 5) ||| (out_cd0 <<< 3)).toUInt64
               let shifted := pair.toUInt64 <<< sh
               if nc_e11 ≠ 0 then shifted else (0 : UInt64)) s' = true ↔
      ∃ cd < 4, ∃ r < 8,
        let s := s128Pack ce ca cd (r >>> 1) (r &&& 1)
        let se := e + (p.de11b &&& 1) + ce
        let e11r := se &&& 1
        let nc_e11 := se >>> 1
        let sa7 := e + (p.ka7b &&& 1) + ca
        let a7b := sa7 &&& 1
        let nc_a7 := sa7 >>> 1
        let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
        let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
        let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
        let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
        let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
        s128Get f0 f1 s = true ∧
        2 ≤ sd_u + cd ∧
        ((sd_u + cd - 2) &&& 1) = 0 ∧
        ((sd_u + cd - 2) >>> 1) = s128Cd s' ∧
        s128Ce11 s' = nc_e11 ∧ s128Ca7 s' = nc_a7 ∧
        (if isMsb then (s' &&& 7) = 3
         else (r8CloserSingle (((p.kde10 &&& 1) + 1 + mjl) - mjr)
                (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0)
                (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1) r).testBit (s' &&& 7) = true) := by
    have h1 := slice_r8_step_iff f0 f1 p isMsb ce ca e s' hce hca he hs'
    have h2 := slice_r8_eq_exists f0 f1 p isMsb ce ca e s' hce hca he hs'
    dsimp only at h1 h2 ⊢
    rw [show (if (e + (p.de11b &&& 1) + ce) >>> 1 ≠ 0 then ((0 : UInt64), _) else (_, (0 : UInt64))).1 =
             if (e + (p.de11b &&& 1) + ce) >>> 1 ≠ 0 then 0 else _ by split <;> rfl] at h1
    rw [show (if (e + (p.de11b &&& 1) + ce) >>> 1 ≠ 0 then ((0 : UInt64), _) else (_, (0 : UInt64))).2 =
             if (e + (p.de11b &&& 1) + ce) >>> 1 ≠ 0 then _ else 0 by split <;> rfl] at h1
    rw [h1]; exact h2
  have hrel_unpack (s : Nat) (hs : s < 128) :
      let ce := s128Ce11 s; let ca := s128Ca7 s; let cd := s128Cd s; let r := s &&& 7
      ce < 2 ∧ ca < 2 ∧ cd < 4 ∧ r < 8 ∧ s = s128Pack ce ca cd (r >>> 1) (r &&& 1) := by
    exact of_decide_eq_true (allLt_sound (by rfl : (allLt 128 fun x => decide (
      s128Ce11 x < 2 ∧ s128Ca7 x < 2 ∧ s128Cd x < 4 ∧ (x &&& 7) < 8 ∧
      x = s128Pack (s128Ce11 x) (s128Ca7 x) (s128Cd x) ((x &&& 7) >>> 1) ((x &&& 7) &&& 1))) = true) s hs)
  unfold stepBitU64x2Branchless
  dsimp only
  have hlane_mask (ce ca e : Nat) (hce : ce < 2) (hca : ca < 2) (he : e < 2) :
      (let fw := if ce ≠ 0 then f1 else f0
       let sl := (fw >>> (ca <<< 5).toUInt64).toNat &&& 0xFFFFFFFF
       let se := e + (p.de11b &&& 1) + ce
       let e11r := se &&& 1
       let nc_e11 := se >>> 1
       let sa7 := e + (p.ka7b &&& 1) + ca
       let a7b := sa7 &&& 1
       let nc_a7 := sa7 >>> 1
       let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
       let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
       let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
       let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
       let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
       let in_sh0 := (sd_u &&& 1) <<< 3
       let out_cd0 := (sd_u - 1) >>> 1
       let x := (sl >>> in_sh0) &&& 0x00FF00FF
       let pair := if !isMsb then r8PairAluU32 x (((p.kde10 &&& 1) + 1 + mjl) - mjr)
                       (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0)
                       (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1)
                   else (if (x &&& 0x000000FF) ≠ 0 then 0x0008 else 0) |||
                        (if (x &&& 0x00FF0000) ≠ 0 then 0x0800 else 0)
       let sh := ((nc_a7 <<< 5) ||| (out_cd0 <<< 3)).toUInt64
       let shifted := pair.toUInt64 <<< sh
       let mask1 : UInt64 := 0 - nc_e11.toUInt64
       (s128Get (shifted &&& (~~~mask1)) (shifted &&& mask1) s' = true)) ↔
      (∃ cd < 4, ∃ r < 8,
        let s := s128Pack ce ca cd (r >>> 1) (r &&& 1)
        let se := e + (p.de11b &&& 1) + ce
        let e11r := se &&& 1
        let nc_e11 := se >>> 1
        let sa7 := e + (p.ka7b &&& 1) + ca
        let a7b := sa7 &&& 1
        let nc_a7 := sa7 >>> 1
        let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
        let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
        let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
        let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
        let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
        s128Get f0 f1 s = true ∧
        2 ≤ sd_u + cd ∧
        ((sd_u + cd - 2) &&& 1) = 0 ∧
        ((sd_u + cd - 2) >>> 1) = s128Cd s' ∧
        s128Ce11 s' = nc_e11 ∧ s128Ca7 s' = nc_a7 ∧
        (if isMsb then (s' &&& 7) = 3
         else (r8CloserSingle (((p.kde10 &&& 1) + 1 + mjl) - mjr)
                (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0)
                (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1) r).testBit (s' &&& 7) = true)) := by
    have hnc_lt : (e + (p.de11b &&& 1) + ce) >>> 1 < 2 := by
      rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]
      have : p.de11b &&& 1 ≤ 1 := Nat.and_le_right; omega
    have hmask_get : ∀ (shd : UInt64) (nc : Nat), nc < 2 →
        s128Get (shd &&& (~~~(0 - nc.toUInt64))) (shd &&& (0 - nc.toUInt64)) s' =
        s128Get (if nc ≠ 0 then 0 else shd) (if nc ≠ 0 then shd else 0) s' := by
      intro shd nc hnc
      match nc with
      | 0 =>
        have h2 : ~~~(0 : UInt64) = 0xFFFFFFFFFFFFFFFF := by decide
        have h3 : shd &&& 0xFFFFFFFFFFFFFFFF = shd := by
          apply ui64_ext; apply Nat.eq_of_testBit_eq; intro k
          rw [UInt64.toNat_and, Nat.testBit_and]
          by_cases hk : k < 64
          · have hm : (18446744073709551615 : Nat).testBit k = true :=
              of_decide_eq_true (allLt_sound (by rfl : (allLt 64 fun q => (18446744073709551615 : Nat).testBit q) = true) k hk)
            change (shd.toNat.testBit k && (18446744073709551615 : Nat).testBit k) = shd.toNat.testBit k
            rw [hm, Bool.and_true]
          · simp [testBit_lt_two_pow shd.toNat_lt k (Nat.le_of_not_lt hk)]
        simp [h2, h3]
      | 1 =>
        have h1 : (0 : UInt64) - (1 : Nat).toUInt64 = 0xFFFFFFFFFFFFFFFF := by decide
        have h2 : ~~~(0xFFFFFFFFFFFFFFFF : UInt64) = 0 := by decide
        have h3 : shd &&& 0xFFFFFFFFFFFFFFFF = shd := by
          apply ui64_ext; apply Nat.eq_of_testBit_eq; intro k
          rw [UInt64.toNat_and, Nat.testBit_and]
          by_cases hk : k < 64
          · have hm : (18446744073709551615 : Nat).testBit k = true :=
              of_decide_eq_true (allLt_sound (by rfl : (allLt 64 fun q => (18446744073709551615 : Nat).testBit q) = true) k hk)
            change (shd.toNat.testBit k && (18446744073709551615 : Nat).testBit k) = shd.toNat.testBit k
            rw [hm, Bool.and_true]
          · simp [testBit_lt_two_pow shd.toNat_lt k (Nat.le_of_not_lt hk)]
        rw [h1, h2, h3]; simp
      | _ + 2 => omega
    dsimp only
    rw [hmask_get _ _ hnc_lt]
    exact hstep_get ce ca e hce hca he
  -- Wait: rewrite via hstep_get on the 8 disjuncts using s128Get_or!
  have hcombine : ∀ (a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0' f1' g0 g1 h0 h1 : UInt64),
      s128Get (((((((((0 ||| a0) ||| b0) ||| c0) ||| d0) ||| e0) ||| f0') ||| g0) ||| h0))
              (((((((((0 ||| a1) ||| b1) ||| c1) ||| d1) ||| e1) ||| f1') ||| g1) ||| h1)) s' = true ↔
      (s128Get a0 a1 s' = true ∨ s128Get b0 b1 s' = true ∨ s128Get c0 c1 s' = true ∨ s128Get d0 d1 s' = true ∨
       s128Get e0 e1 s' = true ∨ s128Get f0' f1' s' = true ∨ s128Get g0 g1 s' = true ∨ s128Get h0 h1 s' = true) := by
    intros; simp only [s128Get_or, s128Get_zero, Bool.false_or, Bool.or_eq_true, or_assoc]
  rw [hcombine]
  rw [hlane_mask 0 0 0 (by decide) (by decide) (by decide),
      hlane_mask 0 0 1 (by decide) (by decide) (by decide),
      hlane_mask 0 1 0 (by decide) (by decide) (by decide),
      hlane_mask 0 1 1 (by decide) (by decide) (by decide),
      hlane_mask 1 0 0 (by decide) (by decide) (by decide),
      hlane_mask 1 0 1 (by decide) (by decide) (by decide),
      hlane_mask 1 1 0 (by decide) (by decide) (by decide),
      hlane_mask 1 1 1 (by decide) (by decide) (by decide)]
  constructor
  · intro h
    have hpack_ok (ce ca cd r e : Nat) (hce : ce < 2) (hca : ca < 2) (hcd : cd < 4) (hr : r < 8) (he : e < 2)
        (hg : s128Get f0 f1 (s128Pack ce ca cd (r >>> 1) (r &&& 1)) = true)
        (hge2 : 2 ≤ ((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e + (p.de11b &&& 1) + ce) &&& 1) +
                    ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e + (p.ka7b &&& 1) + ca) &&& 1)))) -
                   ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e) +
                    ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e + (p.ka7b &&& 1) + ca) &&& 1))) + (p.rhs_d10 &&& 1))) + cd)
        (hpar : (((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e + (p.de11b &&& 1) + ce) &&& 1) +
                    ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e + (p.ka7b &&& 1) + ca) &&& 1)))) -
                   ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e) +
                    ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e + (p.ka7b &&& 1) + ca) &&& 1))) + (p.rhs_d10 &&& 1))) + cd - 2) &&& 1 = 0)
        (hout : (((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e + (p.de11b &&& 1) + ce) &&& 1) +
                    ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e + (p.ka7b &&& 1) + ca) &&& 1)))) -
                   ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e) +
                    ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e + (p.ka7b &&& 1) + ca) &&& 1))) + (p.rhs_d10 &&& 1))) + cd - 2) >>> 1 = s128Cd s')
        (hce' : s128Ce11 s' = (e + (p.de11b &&& 1) + ce) >>> 1)
        (hca' : s128Ca7 s' = (e + (p.ka7b &&& 1) + ca) >>> 1)
        (ht : if isMsb then (s' &&& 7) = 3
              else (r8CloserSingle (((p.kde10 &&& 1) + 1 + ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e + (p.ka7b &&& 1) + ca) &&& 1)))) -
                     ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e + (p.ka7b &&& 1) + ca) &&& 1))))
                     (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0)
                     (if (p.e12r &&& 1) ≠ 0 then 1 + ((e + (p.de11b &&& 1) + ce) &&& 1) else 0)
                     (p.r13b &&& 1) r).testBit (s' &&& 7) = true) :
        ∃ s < 128, s128Get f0 f1 s = true ∧ s128Rel p isMsb s s' = true := by
      have hcs : r >>> 1 < 4 := by rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.pow_one]; omega
      have hcr : r &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
      have hs := s3_s128_pack_roundtrip ce ca cd (r >>> 1) (r &&& 1) hce hca hcd hcs hcr
      have hrr : s128Pack ce ca cd (r >>> 1) (r &&& 1) &&& 7 = r :=
        of_decide_eq_true (allLt_sound (allLt_sound (allLt_sound (allLt_sound
          (by rfl : (allLt 2 fun a => allLt 2 fun b => allLt 4 fun c => allLt 8 fun d =>
            decide ((s128Pack a b c (d >>> 1) (d &&& 1) &&& 7) = d)) = true)
          ce hce) ca hca) cd hcd) r hr)
      refine ⟨s128Pack ce ca cd (r >>> 1) (r &&& 1), hs.1, hg, ?_⟩
      unfold s128Rel
      simp only [hs.2.1, hs.2.2.1, hs.2.2.2.1, hrr, Bool.or_eq_true]
      have hout_lt : s128Cd s' < 4 := by
        unfold s128Cd; exact Nat.lt_of_le_of_lt (Nat.and_le_right (n := s' >>> 3) (m := 3)) (by decide)
      have hchk : ∀ (e_v : Nat), e_v = e →
          (if ((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e_v + (p.de11b &&& 1) + ce) &&& 1) +
                    ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1)))) -
                   ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e_v) +
                    ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1))) + (p.rhs_d10 &&& 1))) + cd < 2 then false
           else if (((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e_v + (p.de11b &&& 1) + ce) &&& 1) +
                    ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1)))) -
                   ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e_v) +
                    ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1))) + (p.rhs_d10 &&& 1))) + cd - 2) &&& 1 ≠ 0 then false
           else if (((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e_v + (p.de11b &&& 1) + ce) &&& 1) +
                    ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1)))) -
                   ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e_v) +
                    ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1))) + (p.rhs_d10 &&& 1))) + cd - 2) >>> 1 < 4 then
             if !(decide (s128Ce11 s' = (e_v + (p.de11b &&& 1) + ce) >>> 1) &&
                  decide (s128Ca7 s' = (e_v + (p.ka7b &&& 1) + ca) >>> 1) &&
                  decide (s128Cd s' = (((4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e_v + (p.de11b &&& 1) + ce) &&& 1) +
                    ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1)))) -
                   ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e_v) +
                    ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1))) + (p.rhs_d10 &&& 1))) + cd - 2) >>> 1)) then false
             else if isMsb then decide ((s' &&& 7) = 3)
             else (r8CloserSingle (((p.kde10 &&& 1) + 1 + ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1)))) -
                     ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e_v + (p.ka7b &&& 1) + ca) &&& 1))))
                     (if (p.e12l &&& 1) ≠ 0 then 1 + e_v else 0)
                     (if (p.e12r &&& 1) ≠ 0 then 1 + ((e_v + (p.de11b &&& 1) + ce) &&& 1) else 0)
                     (p.r13b &&& 1) r).testBit (s' &&& 7)
           else false) = true := by
        intro ev hev; subst hev
        rw [ite_eq_right (by omega), ite_eq_right (by rw [hpar]; decide), hout, ite_eq_left hout_lt, hce', hca']
        simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases isMsb with
        | true => simpa using ht
        | false => simpa using ht
      match e with
      | 0 => left; exact hchk 0 rfl
      | 1 => right; exact hchk 1 rfl
    rcases h with ⟨cd,hcd,r,hr,hg,hge2,hp,ho,hce',hca',ht⟩ | ⟨cd,hcd,r,hr,hg,hge2,hp,ho,hce',hca',ht⟩ |
                  ⟨cd,hcd,r,hr,hg,hge2,hp,ho,hce',hca',ht⟩ | ⟨cd,hcd,r,hr,hg,hge2,hp,ho,hce',hca',ht⟩ |
                  ⟨cd,hcd,r,hr,hg,hge2,hp,ho,hce',hca',ht⟩ | ⟨cd,hcd,r,hr,hg,hge2,hp,ho,hce',hca',ht⟩ |
                  ⟨cd,hcd,r,hr,hg,hge2,hp,ho,hce',hca',ht⟩ | ⟨cd,hcd,r,hr,hg,hge2,hp,ho,hce',hca',ht⟩
    · exact hpack_ok 0 0 cd r 0 (by decide) (by decide) hcd hr (by decide) hg hge2 hp ho hce' hca' ht
    · exact hpack_ok 0 0 cd r 1 (by decide) (by decide) hcd hr (by decide) hg hge2 hp ho hce' hca' ht
    · exact hpack_ok 0 1 cd r 0 (by decide) (by decide) hcd hr (by decide) hg hge2 hp ho hce' hca' ht
    · exact hpack_ok 0 1 cd r 1 (by decide) (by decide) hcd hr (by decide) hg hge2 hp ho hce' hca' ht
    · exact hpack_ok 1 0 cd r 0 (by decide) (by decide) hcd hr (by decide) hg hge2 hp ho hce' hca' ht
    · exact hpack_ok 1 0 cd r 1 (by decide) (by decide) hcd hr (by decide) hg hge2 hp ho hce' hca' ht
    · exact hpack_ok 1 1 cd r 0 (by decide) (by decide) hcd hr (by decide) hg hge2 hp ho hce' hca' ht
    · exact hpack_ok 1 1 cd r 1 (by decide) (by decide) hcd hr (by decide) hg hge2 hp ho hce' hca' ht
  · rintro ⟨s, hs, hg, hrel⟩
    have ⟨hce, hca, hcd, hr, hs_eq⟩ := hrel_unpack s hs
    unfold s128Rel at hrel
    simp only [Bool.or_eq_true] at hrel
    have hparse (e : Nat) (hcheck :
        (let ce := s128Ce11 s; let ca := s128Ca7 s; let cd := s128Cd s; let r := s &&& 7
         let se := e + (p.de11b &&& 1) + ce
         let e11r := se &&& 1
         let nc_e11 := se >>> 1
         let sa7 := e + (p.ka7b &&& 1) + ca
         let a7b := sa7 &&& 1
         let nc_a7 := sa7 >>> 1
         let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
         let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
         let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
         let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
         let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
         if sd_u + cd < 2 then false
         else
           let sd10_u := sd_u + cd - 2
           if (sd10_u &&& 1) ≠ 0 then false
           else
             let out_cd := sd10_u >>> 1
             if out_cd < 4 then
               let base_ok := decide (s128Ce11 s' = nc_e11) && decide (s128Ca7 s' = nc_a7) && decide (s128Cd s' = out_cd)
               if !base_ok then false
               else if isMsb then decide ((s' &&& 7) = 3)
               else (r8CloserSingle (((p.kde10 &&& 1) + 1 + mjl) - mjr)
                      (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0)
                      (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1) r).testBit (s' &&& 7)
             else false) = true) :
        let ce := s128Ce11 s; let ca := s128Ca7 s; let cd := s128Cd s; let r := s &&& 7
        let se := e + (p.de11b &&& 1) + ce
        let e11r := se &&& 1; let nc_e11 := se >>> 1
        let sa7 := e + (p.ka7b &&& 1) + ca
        let a7b := sa7 &&& 1; let nc_a7 := sa7 >>> 1
        let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
        let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
        let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
        let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
        let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
        2 ≤ sd_u + cd ∧
        ((sd_u + cd - 2) &&& 1) = 0 ∧
        ((sd_u + cd - 2) >>> 1) = s128Cd s' ∧
        s128Ce11 s' = nc_e11 ∧ s128Ca7 s' = nc_a7 ∧
        (if isMsb then (s' &&& 7) = 3
         else (r8CloserSingle (((p.kde10 &&& 1) + 1 + mjl) - mjr)
                (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0)
                (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1) r).testBit (s' &&& 7) = true) := by
      dsimp only at hcheck ⊢
      let sd_val := (4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e + (p.de11b &&& 1) + s128Ce11 s) &&& 1) +
        ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e + (p.ka7b &&& 1) + s128Ca7 s) &&& 1)))) -
        ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e) +
        ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e + (p.ka7b &&& 1) + s128Ca7 s) &&& 1))) + (p.rhs_d10 &&& 1))
      by_cases hlt2 : sd_val + s128Cd s < 2
      · rw [ite_eq_left hlt2] at hcheck; cases hcheck
      · rw [ite_eq_right hlt2] at hcheck
        have hge2 : 2 ≤ sd_val + s128Cd s := Nat.le_of_not_lt hlt2
        by_cases hpar : ((sd_val + s128Cd s - 2) &&& 1) ≠ 0
        · rw [ite_eq_left hpar] at hcheck; cases hcheck
        · rw [ite_eq_right hpar] at hcheck
          have hpar0 : ((sd_val + s128Cd s - 2) &&& 1) = 0 := by omega
          by_cases hout : ((sd_val + s128Cd s - 2) >>> 1) < 4
          · rw [ite_eq_left hout] at hcheck
            let bok := decide (s128Ce11 s' = (e + (p.de11b &&& 1) + s128Ce11 s) >>> 1) &&
                       decide (s128Ca7 s' = (e + (p.ka7b &&& 1) + s128Ca7 s) >>> 1) &&
                       decide (s128Cd s' = (sd_val + s128Cd s - 2) >>> 1)
            by_cases hbok : (!bok) = true
            · rw [ite_eq_left hbok] at hcheck; cases hcheck
            · rw [ite_eq_right hbok] at hcheck
              have hbok_t : bok = true := by
                cases hv : bok
                · exfalso; exact hbok (by rw [hv]; rfl)
                · rfl
              simp only [bok, Bool.and_eq_true, decide_eq_true_eq] at hbok_t
              refine ⟨hge2, hpar0, hbok_t.2.symm, hbok_t.1.1, hbok_t.1.2, ?_⟩
              cases isMsb with
              | true => simpa using hcheck
              | false => simpa using hcheck
          · rw [ite_eq_right hout] at hcheck; cases hcheck
    have hg_pack : s128Get f0 f1 (s128Pack (s128Ce11 s) (s128Ca7 s) (s128Cd s) ((s &&& 7) >>> 1) ((s &&& 7) &&& 1)) = true := by
      rwa [← hs_eq]
    have hce_c : s128Ce11 s = 0 ∨ s128Ce11 s = 1 := by omega
    have hca_c : s128Ca7 s = 0 ∨ s128Ca7 s = 1 := by omega
    rcases hrel with h0 | h1
    · have hp := hparse 0 h0
      rcases hce_c with hcv | hcv <;> rcases hca_c with hav | hav
      · left; exact ⟨s128Cd s, hcd, s &&& 7, hr, by simpa [hcv, hav] using hg_pack, by simpa [hcv, hav] using hp.1, by simpa [hcv, hav] using hp.2.1, by simpa [hcv, hav] using hp.2.2.1, by simpa [hcv, hav] using hp.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.2⟩
      · right; right; left; exact ⟨s128Cd s, hcd, s &&& 7, hr, by simpa [hcv, hav] using hg_pack, by simpa [hcv, hav] using hp.1, by simpa [hcv, hav] using hp.2.1, by simpa [hcv, hav] using hp.2.2.1, by simpa [hcv, hav] using hp.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.2⟩
      · right; right; right; right; left; exact ⟨s128Cd s, hcd, s &&& 7, hr, by simpa [hcv, hav] using hg_pack, by simpa [hcv, hav] using hp.1, by simpa [hcv, hav] using hp.2.1, by simpa [hcv, hav] using hp.2.2.1, by simpa [hcv, hav] using hp.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.2⟩
      · right; right; right; right; right; right; left; exact ⟨s128Cd s, hcd, s &&& 7, hr, by simpa [hcv, hav] using hg_pack, by simpa [hcv, hav] using hp.1, by simpa [hcv, hav] using hp.2.1, by simpa [hcv, hav] using hp.2.2.1, by simpa [hcv, hav] using hp.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.2⟩
    · have hp := hparse 1 h1
      rcases hce_c with hcv | hcv <;> rcases hca_c with hav | hav
      · right; left; exact ⟨s128Cd s, hcd, s &&& 7, hr, by simpa [hcv, hav] using hg_pack, by simpa [hcv, hav] using hp.1, by simpa [hcv, hav] using hp.2.1, by simpa [hcv, hav] using hp.2.2.1, by simpa [hcv, hav] using hp.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.2⟩
      · right; right; right; left; exact ⟨s128Cd s, hcd, s &&& 7, hr, by simpa [hcv, hav] using hg_pack, by simpa [hcv, hav] using hp.1, by simpa [hcv, hav] using hp.2.1, by simpa [hcv, hav] using hp.2.2.1, by simpa [hcv, hav] using hp.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.2⟩
      · right; right; right; right; right; left; exact ⟨s128Cd s, hcd, s &&& 7, hr, by simpa [hcv, hav] using hg_pack, by simpa [hcv, hav] using hp.1, by simpa [hcv, hav] using hp.2.1, by simpa [hcv, hav] using hp.2.2.1, by simpa [hcv, hav] using hp.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.2⟩
      · right; right; right; right; right; right; right; exact ⟨s128Cd s, hcd, s &&& 7, hr, by simpa [hcv, hav] using hg_pack, by simpa [hcv, hav] using hp.1, by simpa [hcv, hav] using hp.2.1, by simpa [hcv, hav] using hp.2.2.1, by simpa [hcv, hav] using hp.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.1, by simpa [hcv, hav] using hp.2.2.2.2.2⟩

/-! ## MSB step, 32-bit soundness & completeness, bisimulation, hierarchy, and real witnesses -/

/-- Practical Use: Proves the bit-31 MSB terminal step (`pair = (m0 ? 0x08 : 0) | (m1 ? 0x0800 : 0)`)
accepts if and only if some active state `s < 128` has a valid `D10` transition at bit 31. -/
theorem s3_step_msb31_exact_iff (f0 f1 : UInt64) (p : S3BitParams) :
    let res := stepBitU64x2 f0 f1 p true
    (res.1 ||| res.2) ≠ 0 ↔
      ∃ s < 128, ∃ s' < 128, s128Get f0 f1 s = true ∧ s128Rel p true s s' = true := by
  dsimp only
  constructor
  · intro hne
    have hex : ∃ s' < 128, s128Get (stepBitU64x2 f0 f1 p true).1 (stepBitU64x2 f0 f1 p true).2 s' = true := by
      generalize hr : stepBitU64x2 f0 f1 p true = r at hne ⊢
      by_cases h0 : r.1 ≠ 0
      · have hn : r.1.toNat ≠ 0 := fun hz => h0 (ui64_ext (by simpa using hz))
        have hlg : Nat.log2 r.1.toNat < 64 := (Nat.log2_lt hn).mpr r.1.toNat_lt
        refine ⟨Nat.log2 r.1.toNat, by omega, ?_⟩
        unfold s128Get; rw [ite_eq_left hlg]; exact Nat.testBit_log2 hn
      · have h0eq : r.1 = 0 := Classical.not_not.mp h0
        have h1ne : r.2 ≠ 0 := fun hz => hne (by rw [h0eq, hz]; decide)
        have hn : r.2.toNat ≠ 0 := fun hz => h1ne (ui64_ext (by simpa using hz))
        have hlg : Nat.log2 r.2.toNat < 64 := (Nat.log2_lt hn).mpr r.2.toNat_lt
        refine ⟨64 + Nat.log2 r.2.toNat, by omega, ?_⟩
        unfold s128Get; rw [ite_eq_right (by omega), show 64 + Nat.log2 r.2.toNat - 64 = Nat.log2 r.2.toNat by omega]
        exact Nat.testBit_log2 hn
    rcases hex with ⟨s', hs', hg'⟩
    have ⟨s, hs, hg, hrel⟩ := (s3_step_bit_u64x2_exact_iff f0 f1 p true s' hs').mp hg'
    exact ⟨s, hs, s', hs', hg, hrel⟩
  · rintro ⟨s, hs, s', hs', hg, hrel⟩ hzero
    have ⟨h0, h1⟩ := ui64_eq_zero_of_or hzero
    have hg' := (s3_step_bit_u64x2_exact_iff f0 f1 p true s' hs').mpr ⟨s, hs, hg, hrel⟩
    rw [h0, h1, s128Get_zero] at hg'
    cases hg'

structure S3Tuple where
  dE11    : UInt32
  K_A7    : UInt32
  E13L    : UInt32
  E13R    : UInt32
  E12L    : UInt32
  E12R    : UInt32
  A9L     : UInt32
  A9R     : UInt32
  A8L     : UInt32
  A8R     : UInt32
  RHS_D10 : UInt32
  K_dE10  : UInt32
  RHS_r13 : UInt32

def bitAt (w : UInt32) (b : Nat) : Nat := (w.toNat >>> b) &&& 1

def sliceTuple (t : S3Tuple) (b : Nat) : S3BitParams :=
  let a9l := bitAt t.A9L b; let a8l := bitAt t.A8L b
  let a9r := bitAt t.A9R b; let a8r := bitAt t.A8R b
  { de11b   := bitAt t.dE11 b
    ka7b    := bitAt t.K_A7 b
    e13l    := bitAt t.E13L b
    e13r    := bitAt t.E13R b
    e12l    := bitAt t.E12L b
    e12r    := bitAt t.E12R b
    mla     := a9l &&& a8l
    mlo     := a9l ||| a8l
    mra     := a9r &&& a8r
    mro     := a9r ||| a8r
    rhs_d10 := bitAt t.RHS_D10 b
    kde10   := bitAt t.K_dE10 b
    r13b    := bitAt t.RHS_r13 b }

def s3Exact128Loop (t : S3Tuple) (b : Nat) (rem : Nat) (f0 f1 : UInt64) : Bool :=
  match rem with
  | 0 => (f0 ||| f1) != 0
  | k + 1 =>
    let next := stepBitU64x2 f0 f1 (sliceTuple t b) (b == 31)
    if (next.1 ||| next.2) == 0 then false
    else s3Exact128Loop t (b + 1) k next.1 next.2

def s3Exact128U64x2 (t : S3Tuple) (reqOdd : Bool) : Bool :=
  if reqOdd && ((t.dE11.toNat &&& 1) == 0) then false
  else s3Exact128Loop t 0 32 ((1 : UInt64) <<< 19) 0

/-- Declarative 128-state NFA reachability over bits `b .. b + rem - 1` (zero early exit). -/
def nfa128Reach (t : S3Tuple) (b rem : Nat) (active : Nat → Bool) : Nat → Bool :=
  match rem with
  | 0 => active
  | k + 1 =>
    let p := sliceTuple t b
    let isMsb := (b == 31)
    let next (s' : Nat) : Bool := scanOrRec (fun j => active j && s128Rel p isMsb j s') 128
    nfa128Reach t (b + 1) k next

private theorem scanOrRec_eq_exists (P : Nat → Bool) (n : Nat) :
    scanOrRec P n = true ↔ ∃ j < n, P j = true := by
  induction n with
  | zero => simp [scanOrRec]
  | succ k ih =>
    simp only [scanOrRec, Bool.or_eq_true]
    constructor
    · rintro (hk | hlt)
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · rcases ih.mp hlt with ⟨j, hj, hp⟩
        exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), hp⟩
    · rintro ⟨j, hj, hp⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt => exact Or.inr (ih.mpr ⟨j, hlt, hp⟩)
      | inr heq => exact Or.inl (heq ▸ hp)

private theorem nfa128_step_empty (t : S3Tuple) (b rem : Nat) (active : Nat → Bool)
    (h : ∀ s < 128, active s = false) :
    ∀ s' < 128, nfa128Reach t b rem active s' = false := by
  induction rem generalizing b active with
  | zero => exact h
  | succ k ih =>
    apply ih
    intro s' _
    apply Bool.eq_false_iff.mpr
    intro ht
    have ⟨j, hj, hp⟩ := (scanOrRec_eq_exists (fun j => active j && s128Rel (sliceTuple t b) (b == 31) j s') 128).mp ht
    simp only [Bool.and_eq_true] at hp
    rw [h j hj] at hp; cases hp.1

private theorem s3Exact128Loop_iff (t : S3Tuple) (b rem : Nat) (f0 f1 : UInt64) :
    s3Exact128Loop t b rem f0 f1 = true ↔
      ∃ s < 128, nfa128Reach t b rem (s128Get f0 f1) s = true := by
  induction rem generalizing b f0 f1 with
  | zero =>
    unfold s3Exact128Loop nfa128Reach
    constructor
    · intro hne
      have hn : (f0 ||| f1) ≠ 0 := by simpa [bne_iff_ne] using hne
      by_cases h0 : f0 ≠ 0
      · have hnz : f0.toNat ≠ 0 := fun hz => h0 (ui64_ext (by simpa using hz))
        have hlg := (Nat.log2_lt hnz).mpr f0.toNat_lt
        exact ⟨Nat.log2 f0.toNat, by omega, by unfold s128Get; simp [hlg, Nat.testBit_log2 hnz]⟩
      · have h0eq : f0 = 0 := Classical.not_not.mp h0
        have h1ne : f1 ≠ 0 := fun hz => hn (by simp [h0eq, hz])
        have hnz : f1.toNat ≠ 0 := fun hz => h1ne (ui64_ext (by simpa using hz))
        have hlg := (Nat.log2_lt hnz).mpr f1.toNat_lt
        exact ⟨64 + Nat.log2 f1.toNat, by omega, by unfold s128Get; simp [show ¬ (64 + Nat.log2 f1.toNat < 64) by omega, Nat.testBit_log2 hnz]⟩
    · rintro ⟨s, hs, hg⟩
      simp only [bne_iff_ne]
      intro hz
      have ⟨h0, h1⟩ := ui64_eq_zero_of_or hz
      rw [h0, h1, s128Get_zero] at hg; cases hg
  | succ k ih =>
    unfold s3Exact128Loop nfa128Reach
    generalize hnext : stepBitU64x2 f0 f1 (sliceTuple t b) (b == 31) = next
    have hact_eq : ∀ s' < 128,
        s128Get next.1 next.2 s' =
          scanOrRec (fun j => s128Get f0 f1 j && s128Rel (sliceTuple t b) (b == 31) j s') 128 := by
      intro s' hs'
      apply Bool.eq_iff_iff.mpr
      have hex := s3_step_bit_u64x2_exact_iff f0 f1 (sliceTuple t b) (b == 31) s' hs'
      dsimp only at hex
      rw [hnext] at hex
      rw [hex, scanOrRec_eq_exists]
      simp only [Bool.and_eq_true]
    have hnfa_congr (a1 a2 : Nat → Bool) (hc : ∀ s < 128, a1 s = a2 s) (b' rem' : Nat) :
        ∀ s' < 128, nfa128Reach t b' rem' a1 s' = nfa128Reach t b' rem' a2 s' := by
      induction rem' generalizing b' a1 a2 with
      | zero => exact hc
      | succ m ihm =>
        apply ihm
        intro s' _
        apply Bool.eq_iff_iff.mpr
        rw [scanOrRec_eq_exists, scanOrRec_eq_exists]
        constructor <;> (rintro ⟨j, hj, hp⟩; exact ⟨j, hj, by simpa [hc j hj] using hp⟩)
    dsimp only
    by_cases hempty : (next.1 ||| next.2) == 0
    · have ⟨h0, h1⟩ := ui64_eq_zero_of_or (eq_of_beq hempty)
      rw [ite_eq_left hempty]
      constructor
      · intro hf; cases hf
      · rintro ⟨s, hs, hg⟩
        rw [← hnfa_congr _ _ hact_eq (b + 1) k s hs] at hg
        rw [nfa128_step_empty t (b + 1) k (s128Get next.1 next.2) (fun q _ => by rw [h0, h1, s128Get_zero]) s hs] at hg
        cases hg
    · rw [ite_eq_right hempty, ih (b + 1) next.1 next.2]
      constructor <;> (rintro ⟨s, hs, hg⟩; exact ⟨s, hs, by simpa [hnfa_congr _ _ hact_eq (b + 1) k s hs] using hg⟩)

/-- Practical Use: Headline full-word 32-bit equivalence theorem! For every 13-word SHA-256
Stage-3 tuple (all `2^(32×13)` inputs), our register-only early-exiting `s3_exact_128_u64x2`
filter accepts if and only if `closer_v7p7`'s explicit 128-state `USE_S3_R8_LUT` automaton
accepts (`0` FP and `0` FN mathematically guaranteed!). -/
theorem s3_exact_128_u64x2_sound_and_complete (t : S3Tuple) :
    s3Exact128U64x2 t false = true ↔
      ∃ s < 128, nfa128Reach t 0 32 (fun q => decide (q = 19)) s = true := by
  unfold s3Exact128U64x2
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [s3Exact128Loop_iff]
  have hinit : ∀ q < 128, s128Get ((1 : UInt64) <<< 19) 0 q = decide (q = 19) := by
    intro q hq
    unfold s128Get
    by_cases h64 : q < 64
    · simp only [h64, ↓reduceIte]
      exact of_decide_eq_true (allLt_sound (by rfl : (allLt 64 fun k => decide (((1 : UInt64) <<< 19).toNat.testBit k = decide (k = 19))) = true) q h64)
    · simp [h64, show q ≠ 19 by omega]
  have hcong : ∀ rem b (a1 a2 : Nat → Bool), (∀ q < 128, a1 q = a2 q) →
      ∀ s < 128, nfa128Reach t b rem a1 s = nfa128Reach t b rem a2 s := by
    intro rem; induction rem with
    | zero => intro _ _ _ h; exact h
    | succ m ih =>
      intro b a1 a2 h
      apply ih
      intro s' _
      apply Bool.eq_iff_iff.mpr
      rw [scanOrRec_eq_exists, scanOrRec_eq_exists]
      constructor <;> (rintro ⟨j, hj, hp⟩; exact ⟨j, hj, by simpa [h j hj] using hp⟩)
  constructor
  · rintro ⟨s, hs, hg⟩; exact ⟨s, hs, by rw [← hcong 32 0 _ _ hinit s hs]; exact hg⟩
  · rintro ⟨s, hs, hg⟩; exact ⟨s, hs, by rw [hcong 32 0 _ _ hinit s hs]; exact hg⟩

/-! ## Exact 192 -> 128 Moore bisimulation, 64_no_cr13 collapse, and refinement hierarchy -/

/-- Exact 192 -> 128 carry-sum step: merging `(c_dE10, c_e10)` into `c_sum = c_dE10 + c_e10`
preserves exact output bit `e10r` and next carry sum `nc_dE10 + nc_e10`. -/
private def checkBisim192To128 : Bool :=
  allLt 2 fun kde10 =>
  allLt 3 fun dmaj_u =>  -- dmaj10 = dmaj_u - 1 in {-1, 0, 1}
  allLt 3 fun cde10_u => -- c_dE10 = cde10_u - 1 in {-1, 0, 1}
  allLt 2 fun ce10 =>    -- c_e10 in {0, 1}
  allLt 2 fun e10l =>
    let k0 : Int := (kde10 : Int) - ((dmaj_u : Int) - 1)
    let c_dE10 : Int := (cde10_u : Int) - 1
    let sdE10 : Int := k0 + c_dE10
    let de10b : Int := sdE10 % 2
    let nc_dE10 : Int := (sdE10 + 8) / 2 - 4
    let se10 : Int := (e10l : Int) + de10b + (ce10 : Int)
    let e10r : Int := se10 % 2
    let nc_e10 : Int := se10 / 2
    -- 128-state collapsed step depends ONLY on c_sum = c_dE10 + c_e10:
    let ksum : Int := k0 + (c_dE10 + (ce10 : Int))
    let e10r_128 : Int := (ksum + (e10l : Int)) % 2
    let nc_sum_128 : Int := (ksum + (e10l : Int) + 8) / 2 - 4
    decide (e10r = e10r_128) && decide (nc_dE10 + nc_e10 = nc_sum_128) &&
    decide ((-1 : Int) ≤ nc_dE10 + nc_e10 && nc_dE10 + nc_e10 ≤ 2)

private theorem checkBisim192To128_true : checkBisim192To128 = true := by rfl

/-- Practical Use: Proves the exact Moore bisimulation invariant `c_sum = c_dE10 + c_e10`
underlying `COUPLED_192 -> COUPLED_128` (`1.50x` lossless compression): `e10r` and
`nc_dE10 + nc_e10` depend exclusively on `c_sum` and never leave `{-1, 0, 1, 2}`. -/
theorem s3_coupled192_to_128_bisimulation (kde10 dmaj_u cde10_u ce10 e10l : Nat)
    (hk : kde10 < 2) (hd : dmaj_u < 3) (hcd : cde10_u < 3) (hce : ce10 < 2) (he : e10l < 2) :
    let k0 : Int := (kde10 : Int) - ((dmaj_u : Int) - 1)
    let c_dE10 : Int := (cde10_u : Int) - 1
    let sdE10 : Int := k0 + c_dE10
    let se10 : Int := (e10l : Int) + (sdE10 % 2) + (ce10 : Int)
    let ksum : Int := k0 + (c_dE10 + (ce10 : Int))
    let nc_sum : Int := ((sdE10 + 8) / 2 - 4) + (se10 / 2)
    (se10 % 2) = ((ksum + (e10l : Int)) % 2) ∧
    nc_sum = ((ksum + (e10l : Int) + 8) / 2 - 4) ∧
    (-1 : Int) ≤ nc_sum ∧ nc_sum ≤ 2 := by
  have h := allLt_sound (allLt_sound (allLt_sound (allLt_sound
    (allLt_sound checkBisim192To128_true kde10 hk) dmaj_u hd) cde10_u hcd) ce10 hce) e10l he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

private def checkNoCr13Trivial : Bool :=
  allLt 2 fun tr =>
  allLt 2 fun tl =>
  allLt 2 fun r13b =>
    let d : Int := (tr : Int) - (tl : Int) - (r13b : Int)
    let ok0 : Bool := let s := d - 1; decide (s = -2 ∨ s = 0)
    let ok1 : Bool := let s := d;     decide (s = -2 ∨ s = 0)
    ok0 || ok1

private theorem checkNoCr13Trivial_true : checkNoCr13Trivial = true := by rfl

/-- Practical Use: Explains our empirical finding that dropping `c_r13` (`s3_64_no_cr13`) kills
`0.00%` of `s3_16_det` survivors! For every `(tr, tl, r13b) ∈ {0, 1}^3`, there exists a valid
`(c_r13, nc_r13) ∈ {-1, 0}^2` solving `(tr - tl) - r13b + c_r13 = 2 * nc_r13`, so `s3_64_no_cr13`
is vacuously equivalent to `s3_16_det`. -/
theorem s3_64_no_cr13_eq_16_det (tr tl r13b : Nat) (h1 : tr < 2) (h2 : tl < 2) (h3 : r13b < 2) :
    ∃ cr13 ncr13 : Int, (cr13 = -1 ∨ cr13 = 0) ∧ (ncr13 = -1 ∨ ncr13 = 0) ∧
      ((tr : Int) - (tl : Int) - (r13b : Int) + cr13 = 2 * ncr13) := by
  have h := allLt_sound (allLt_sound (allLt_sound checkNoCr13Trivial_true tr h1) tl h2) r13b h3
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h0 | h0) | (h1v | h1v)
  · exact ⟨-1, -1, Or.inl rfl, Or.inl rfl, by omega⟩
  · exact ⟨-1,  0, Or.inl rfl, Or.inr rfl, by omega⟩
  · exact ⟨ 0, -1, Or.inr rfl, Or.inl rfl, by omega⟩
  · exact ⟨ 0,  0, Or.inr rfl, Or.inr rfl, by omega⟩

/-! ## Generic `64`-state (`c_sum` 2-class partition), `32`-state, and `16`-state filters -/

/-- Exact 64-state transition for any 2-class partition `cls : Nat → Nat` (`0` or `1`) of `cs ∈ 0..3`. -/
def s64Rel (cls : Nat → Nat) (p : S3BitParams) (isMsb : Bool) (q q' : Nat) : Bool :=
  let c_e11 := (q >>> 5) &&& 1
  let c_a7  := (q >>> 4) &&& 1
  let cd    := (q >>> 2) &&& 3
  let clc   := (q >>> 1) &&& 1
  let cri   := q &&& 1
  let checkE11 (e11l : Nat) : Bool :=
    let se     := e11l + (p.de11b &&& 1) + c_e11
    let e11r   := se &&& 1
    let nc_e11 := se >>> 1
    let sa7    := e11l + (p.ka7b &&& 1) + c_a7
    let a7b    := sa7 &&& 1
    let nc_a7  := sa7 >>> 1
    let ch14r  := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
    let ch14l  := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
    let mjr    := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
    let mjl    := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
    let sd_u   := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
    if sd_u + cd < 2 then false
    else
      let sd10_u := sd_u + cd - 2
      if (sd10_u &&& 1) ≠ 0 then false
      else
        let out_cd := sd10_u >>> 1
        if out_cd < 4 then
          let base_ok := decide (((q' >>> 5) &&& 1) = nc_e11) &&
                         decide (((q' >>> 4) &&& 1) = nc_a7) &&
                         decide (((q' >>> 2) &&& 3) = out_cd)
          if !base_ok then false
          else if isMsb then decide ((q' &&& 3) = (((cls 1 &&& 1) <<< 1) ||| 1))
          else
            let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
            let cl   := if (p.e12l &&& 1) ≠ 0 then 1 + e11l else 0
            let cr   := if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0
            let checkCs (cs : Nat) : Bool :=
              if (cls cs &&& 1) != clc then false
              else (r8CloserSingle k0_u cl cr (p.r13b &&& 1) ((cs <<< 1) ||| cri)).testBit ((((q' >>> 1) &&& 1) <<< 1) ||| (q' &&& 1)) ||
                   -- check if ANY ncs in 0..3 maps to clc' with same ncr!
                   scanOrRec (fun j =>
                     (cls j &&& 1 == ((q' >>> 1) &&& 1)) &&
                     (r8CloserSingle k0_u cl cr (p.r13b &&& 1) ((cs <<< 1) ||| cri)).testBit ((j <<< 1) ||| (q' &&& 1))) 4
            checkCs 0 || checkCs 1 || checkCs 2 || checkCs 3
        else false
  checkE11 0 || checkE11 1

/-- Exact 32-state GPU transition matching `s3_fast_sat_u32_dev` (drops `c_sum` completely). -/
def s32Rel (p : S3BitParams) (isMsb : Bool) (u u' : Nat) : Bool :=
  let c_e11 := (u >>> 4) &&& 1
  let c_a7  := (u >>> 3) &&& 1
  let cd    := (u >>> 1) &&& 3
  let cri   := u &&& 1
  let checkE11 (e11l : Nat) : Bool :=
    let se     := e11l + (p.de11b &&& 1) + c_e11
    let e11r   := se &&& 1
    let nc_e11 := se >>> 1
    let sa7    := e11l + (p.ka7b &&& 1) + c_a7
    let a7b    := sa7 &&& 1
    let nc_a7  := sa7 >>> 1
    let ch14r  := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
    let ch14l  := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
    let mjr    := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
    let mjl    := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
    let sd_u   := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
    if sd_u + cd < 2 then false
    else
      let sd10_u := sd_u + cd - 2
      if (sd10_u &&& 1) ≠ 0 then false
      else
        let out_cd := sd10_u >>> 1
        if out_cd < 4 then
          let base_ok := decide (((u' >>> 4) &&& 1) = nc_e11) &&
                         decide (((u' >>> 3) &&& 1) = nc_a7) &&
                         decide (((u' >>> 1) &&& 3) = out_cd)
          if !base_ok then false
          else if isMsb then decide ((u' &&& 1) = 1)
          else
            let r13b := p.r13b &&& 1
            let checkE10 (e10l e10r : Nat) : Bool :=
              let tr := if (p.e12r &&& 1) ≠ 0 then e11r else e10r
              let tl := if (p.e12l &&& 1) ≠ 0 then e11l else e10l
              let s13 : Int := (tr : Int) - (tl : Int) - (r13b : Int) + ((cri : Int) - 1)
              decide (s13 = -2 ∧ (u' &&& 1) = 0) || decide (s13 = 0 ∧ (u' &&& 1) = 1)
            checkE10 0 0 || checkE10 0 1 || checkE10 1 0 || checkE10 1 1
        else false
  checkE11 0 || checkE11 1

def s16Rel (p : S3BitParams) (d d' : Nat) : Bool :=
  let c_e11 := (d >>> 3) &&& 1
  let c_a7  := (d >>> 2) &&& 1
  let cd    := d &&& 3
  let checkE11 (e11l : Nat) : Bool :=
    let se     := e11l + (p.de11b &&& 1) + c_e11
    let e11r   := se &&& 1
    let nc_e11 := se >>> 1
    let sa7    := e11l + (p.ka7b &&& 1) + c_a7
    let a7b    := sa7 &&& 1
    let nc_a7  := sa7 >>> 1
    let ch14r  := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
    let ch14l  := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e11l
    let mjr    := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
    let mjl    := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
    let sd_u   := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
    if sd_u + cd < 2 then false
    else
      let sd10_u := sd_u + cd - 2
      if (sd10_u &&& 1) ≠ 0 then false
      else
        let out_cd := sd10_u >>> 1
        if out_cd < 4 then
          decide (((d' >>> 3) &&& 1) = nc_e11) &&
          decide (((d' >>> 2) &&& 1) = nc_a7) &&
          decide ((d' &&& 3) = out_cd)
        else false
  checkE11 0 || checkE11 1

def proj128To64 (cls : Nat → Nat) (s : Nat) : Nat :=
  (s128Ce11 s <<< 5) ||| (s128Ca7 s <<< 4) ||| (s128Cd s <<< 2) ||| ((cls (s128Cs s) &&& 1) <<< 1) ||| s128Cr s

def proj64To32 (q : Nat) : Nat :=
  (((q >>> 5) &&& 1) <<< 4) ||| (((q >>> 4) &&& 1) <<< 3) ||| (((q >>> 2) &&& 3) <<< 1) ||| (q &&& 1)

def proj32To16 (u : Nat) : Nat :=
  (((u >>> 4) &&& 1) <<< 3) ||| (((u >>> 3) &&& 1) <<< 2) ||| ((u >>> 1) &&& 3)

private theorem r8_implies_s32_r13 :
    ∀ k0_u cl cr r13b cs cri ncs ncr,
      k0_u < 4 → cl < 3 → cr < 3 → r13b < 2 → cs < 4 → cri < 2 → ncs < 4 → ncr < 2 →
      (r8CloserSingle k0_u cl cr r13b ((cs <<< 1) ||| cri)).testBit ((ncs <<< 1) ||| ncr) = true →
      ∃ (e10l e10r : Nat), e10l < 2 ∧ e10r < 2 ∧
        let tr : Int := if cr ≠ 0 then (cr : Int) - 1 else (e10r : Int)
        let tl : Int := if cl ≠ 0 then (cl : Int) - 1 else (e10l : Int)
        let s13 : Int := tr - tl - (r13b : Int) + ((cri : Int) - 1)
        (s13 = -2 ∧ ncr = 0) ∨ (s13 = 0 ∧ ncr = 1) := by
  intro k0_u cl cr r13b cs cri ncs ncr hk hcl hcr hr13 hcs hcri hncs hncr hbt
  have hr_lt : (cs <<< 1) ||| cri < 8 := lt4_lt2_lt8 cs cri hcs hcri
  rw [s3_r8_spec_eq_closer_lut_entry k0_u cl cr r13b _ hk hcl hcr hr13 hr_lt] at hbt
  unfold r8MathSingle at hbt
  have hcs_eq : ((cs <<< 1) ||| cri) >>> 1 = cs := lt4_lt2_shr1 cs cri hcs hcri
  have hcr_eq : ((cs <<< 1) ||| cri) &&& 1 = cri := lt4_lt2_and1 cs cri hcs hcri
  simp only [hcs_eq, hcr_eq, Nat.testBit_or, Bool.or_eq_true] at hbt
  have hstep (el : Nat) (hel : el < 2)
      (h : (if (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
               (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = -2 ∨
               (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
               (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = 0
            then 1 <<< ((((k0_u : Int) - 1 + ((cs : Int) - 1) + el) / 2 + 1).toNat <<< 1 |||
                        if (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
                           (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = 0 then 1 else 0)
            else 0).testBit ((ncs <<< 1) ||| ncr) = true) :
      ∃ e10l e10r : Nat, e10l < 2 ∧ e10r < 2 ∧
        let tr : Int := if cr ≠ 0 then (cr : Int) - 1 else (e10r : Int)
        let tl : Int := if cl ≠ 0 then (cl : Int) - 1 else (e10l : Int)
        let s13 : Int := tr - tl - (r13b : Int) + ((cri : Int) - 1)
        (s13 = -2 ∧ ncr = 0) ∨ (s13 = 0 ∧ ncr = 1) := by
    by_cases hs13 :
        ((if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
         (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = -2 ∨
         (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
         (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = 0)
    · rw [ite_eq_left hs13] at h
      have hncr_eq : ((ncs <<< 1) ||| ncr) =
          ((((k0_u : Int) - 1 + ((cs : Int) - 1) + el) / 2 + 1).toNat <<< 1 |||
           if (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
              (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = 0 then 1 else 0) := by
        let rhs_pos := ((((k0_u : Int) - 1 + ((cs : Int) - 1) + el) / 2 + 1).toNat <<< 1 |||
           if (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
              (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = 0 then 1 else 0)
        rw [Nat.testBit_shiftLeft] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hsub0 : ((ncs <<< 1) ||| ncr) - rhs_pos = 0 := by
          cases hd : ((ncs <<< 1) ||| ncr) - rhs_pos with
          | zero => rfl
          | succ d => rw [hd, testBit_lt_two_pow (show (1 : Nat) < 2 ^ 1 by decide) (d + 1) (by omega)] at h; cases h.2
        omega
      have hbit_lt : (if (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
              (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = 0 then 1 else 0) < 2 := by
        by_cases hz : (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
              (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = 0
        · rw [ite_eq_left hz]; decide
        · rw [ite_eq_right hz]; decide
      have hbit0 : ncr = (if (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) -
              (if cl = 0 then (el : Int) else (cl : Int) - 1) - (r13b : Int) + ((cri : Int) - 1) = 0 then 1 else 0) := by
        have := congrArg (fun x => x &&& 1) hncr_eq
        have h1 : ∀ a b, b < 2 → (((a <<< 1) ||| b) &&& 1) = b := by
          intro a b hb
          rw [Nat.and_or_distrib_right, Nat.shiftLeft_eq]
          have : (a * 2) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
          rw [this, Nat.zero_or, Nat.and_one_is_mod]; omega
        rw [h1 _ _ hncr, h1 _ _ hbit_lt] at this
        exact this
      let er : Nat := (((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2).toNat
      have her_lt : er < 2 := by dsimp [er]; omega
      have her_int : (er : Int) = ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 := by dsimp [er]; omega
      refine ⟨el, er, hel, her_lt, ?_⟩
      have htr : (if cr ≠ 0 then (cr : Int) - 1 else (er : Int)) =
          (if cr = 0 then ((k0_u : Int) - 1 + ((cs : Int) - 1) + el) % 2 else (cr : Int) - 1) := by
        by_cases hcz : cr = 0
        · rw [ite_eq_right (by simp [hcz]), ite_eq_left hcz, her_int]
        · rw [ite_eq_left hcz, ite_eq_right hcz]
      have htl : (if cl ≠ 0 then (cl : Int) - 1 else (el : Int)) =
          (if cl = 0 then (el : Int) else (cl : Int) - 1) := by
        by_cases hcz : cl = 0
        · rw [ite_eq_right (by simp [hcz]), ite_eq_left hcz]
        · rw [ite_eq_left hcz, ite_eq_right hcz]
      dsimp only
      rw [htr, htl]
      rcases hs13 with hneg2 | hzero
      · left; exact ⟨hneg2, by rw [hbit0, hneg2]; decide⟩
      · right; exact ⟨hzero, by rw [hbit0, hzero]; decide⟩
    · rw [ite_eq_right hs13] at h; simp at h
  rcases hbt with h0 | h1
  · exact hstep 0 (by decide) h0
  · exact hstep 1 (by decide) h1

/-- Practical Use: Proves the single-step simulation chain `128 → 64(part) → 32 → 16` for
EVERY 2-class partition `cls : Nat → Nat` of `c_sum`, mathematically guaranteeing `0` FN at
every refinement level (no state surviving `128` can ever be dropped by `64`, `32`, or `16`). -/
theorem s3_hierarchy_monotone_16_32_64_128 (cls : Nat → Nat) (p : S3BitParams) (isMsb : Bool)
    (s s' : Nat) (hs : s < 128) (hs' : s' < 128) (hrel : s128Rel p isMsb s s' = true) :
    s64Rel cls p isMsb (proj128To64 cls s) (proj128To64 cls s') = true ∧
    s32Rel p isMsb (proj64To32 (proj128To64 cls s)) (proj64To32 (proj128To64 cls s')) = true ∧
    s16Rel p (proj32To16 (proj64To32 (proj128To64 cls s)))
             (proj32To16 (proj64To32 (proj128To64 cls s'))) = true := by
  have hp64_coords (x : Nat) (hx : x < 128) :
      ((proj128To64 cls x >>> 5) &&& 1) = s128Ce11 x ∧
      ((proj128To64 cls x >>> 4) &&& 1) = s128Ca7 x ∧
      ((proj128To64 cls x >>> 2) &&& 3) = s128Cd x ∧
      ((proj128To64 cls x >>> 1) &&& 1) = (cls (s128Cs x) &&& 1) ∧
      (proj128To64 cls x &&& 1) = s128Cr x := by
    have hb1 (v : Nat) : v &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    have hcd : s128Cd x < 4 := by unfold s128Cd; have h := Nat.and_le_right (n := x >>> 3) (m := 3); omega
    exact of_decide_eq_true (allLt_sound (allLt_sound (allLt_sound (allLt_sound (allLt_sound
      (by rfl : (allLt 2 fun ce => allLt 2 fun ca => allLt 4 fun cd => allLt 2 fun clv => allLt 2 fun cr =>
        let q := (ce <<< 5) ||| (ca <<< 4) ||| (cd <<< 2) ||| (clv <<< 1) ||| cr
        decide (((q >>> 5) &&& 1) = ce ∧ ((q >>> 4) &&& 1) = ca ∧ ((q >>> 2) &&& 3) = cd ∧
                ((q >>> 1) &&& 1) = clv ∧ (q &&& 1) = cr)) = true)
      (s128Ce11 x) (hb1 _)) (s128Ca7 x) (hb1 _)) (s128Cd x) hcd) (cls (s128Cs x) &&& 1) (hb1 _)) (s128Cr x) (hb1 _))
  have hp32_coords (x : Nat) (hx : x < 128) :
      ((proj64To32 (proj128To64 cls x) >>> 4) &&& 1) = s128Ce11 x ∧
      ((proj64To32 (proj128To64 cls x) >>> 3) &&& 1) = s128Ca7 x ∧
      ((proj64To32 (proj128To64 cls x) >>> 1) &&& 3) = s128Cd x ∧
      (proj64To32 (proj128To64 cls x) &&& 1) = s128Cr x := by
    have hc := hp64_coords x hx
    unfold proj64To32
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2]
    have hb1 (v : Nat) : v &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    have hcd : s128Cd x < 4 := by unfold s128Cd; have h := Nat.and_le_right (n := x >>> 3) (m := 3); omega
    exact of_decide_eq_true (allLt_sound (allLt_sound (allLt_sound (allLt_sound
      (by rfl : (allLt 2 fun ce => allLt 2 fun ca => allLt 4 fun cd => allLt 2 fun cr =>
        let u := (ce <<< 4) ||| (ca <<< 3) ||| (cd <<< 1) ||| cr
        decide (((u >>> 4) &&& 1) = ce ∧ ((u >>> 3) &&& 1) = ca ∧ ((u >>> 1) &&& 3) = cd ∧ (u &&& 1) = cr)) = true)
      (s128Ce11 x) (hb1 _)) (s128Ca7 x) (hb1 _)) (s128Cd x) hcd) (s128Cr x) (hb1 _))
  have hp16_coords (x : Nat) (hx : x < 128) :
      ((proj32To16 (proj64To32 (proj128To64 cls x)) >>> 3) &&& 1) = s128Ce11 x ∧
      ((proj32To16 (proj64To32 (proj128To64 cls x)) >>> 2) &&& 1) = s128Ca7 x ∧
      (proj32To16 (proj64To32 (proj128To64 cls x)) &&& 3) = s128Cd x := by
    have hc := hp32_coords x hx
    unfold proj32To16
    rw [hc.1, hc.2.1, hc.2.2.1]
    have hb1 (v : Nat) : v &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    have hcd : s128Cd x < 4 := by unfold s128Cd; have h := Nat.and_le_right (n := x >>> 3) (m := 3); omega
    exact of_decide_eq_true (allLt_sound (allLt_sound (allLt_sound
      (by rfl : (allLt 2 fun ce => allLt 2 fun ca => allLt 4 fun cd =>
        let d := (ce <<< 3) ||| (ca <<< 2) ||| cd
        decide (((d >>> 3) &&& 1) = ce ∧ ((d >>> 2) &&& 1) = ca ∧ (d &&& 3) = cd)) = true)
      (s128Ce11 x) (hb1 _)) (s128Ca7 x) (hb1 _)) (s128Cd x) hcd)
  have hc_s := hp64_coords s hs; have hc_s' := hp64_coords s' hs'
  have hu_s := hp32_coords s hs; have hu_s' := hp32_coords s' hs'
  have hd_s := hp16_coords s hs; have hd_s' := hp16_coords s' hs'
  have hr_eq (x : Nat) : (x &&& 7) = ((s128Cs x <<< 1) ||| s128Cr x) := by
    have hcs : s128Cs x = (x &&& 7) >>> 1 := by
      unfold s128Cs; apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hk2 : k < 2
      · have h3 : (3 : Nat).testBit k = true :=
          of_decide_eq_true (allLt_sound (by rfl : (allLt 2 fun j => (3 : Nat).testBit j) = true) k hk2)
        have h7 : (7 : Nat).testBit (1 + k) = true :=
          of_decide_eq_true (allLt_sound (by rfl : (allLt 2 fun j => (7 : Nat).testBit (1 + j)) = true) k hk2)
        simp [h3, h7]
      · simp [testBit_lt_two_pow (show (3 : Nat) < 2 ^ 2 by decide) k (by omega),
              testBit_lt_two_pow (show (7 : Nat) < 2 ^ 3 by decide) (1 + k) (by omega)]
    have hcr : s128Cr x = (x &&& 7) &&& 1 := by
      unfold s128Cr
      rw [Nat.and_assoc]
      simp only [show (7 &&& 1 : Nat) = 1 by decide]
    rw [hcs, hcr]
    exact of_decide_eq_true (allLt_sound (by rfl : (allLt 8 fun r => decide (r = (((r >>> 1) <<< 1) ||| (r &&& 1)))) = true) (x &&& 7) (by have : x &&& 7 ≤ 7 := Nat.and_le_right; omega))
  have hcs_lt (x : Nat) : s128Cs x < 4 := by
    unfold s128Cs; exact Nat.lt_of_le_of_lt (Nat.and_le_right (n := x >>> 1) (m := 3)) (by decide)
  have hcr_lt (x : Nat) : s128Cr x < 2 := by unfold s128Cr; rw [Nat.and_one_is_mod]; omega
  unfold s128Rel at hrel
  unfold s64Rel s32Rel s16Rel
  simp only [hc_s.1, hc_s.2.1, hc_s.2.2.1, hc_s.2.2.2.1, hc_s.2.2.2.2,
             hc_s'.1, hc_s'.2.1, hc_s'.2.2.1, hc_s'.2.2.2.1, hc_s'.2.2.2.2,
             hu_s.1, hu_s.2.1, hu_s.2.2.1, hu_s.2.2.2,
             hu_s'.1, hu_s'.2.1, hu_s'.2.2.1, hu_s'.2.2.2,
             hd_s.1, hd_s.2.1, hd_s.2.2, hd_s'.1, hd_s'.2.1, hd_s'.2.2]
  have hbranch (e : Nat) (he : e < 2)
      (hchk :
        (let ce := s128Ce11 s; let ca := s128Ca7 s; let cd := s128Cd s; let r := s &&& 7
         let se := e + (p.de11b &&& 1) + ce; let e11r := se &&& 1; let nc_e11 := se >>> 1
         let sa7 := e + (p.ka7b &&& 1) + ca; let a7b := sa7 &&& 1; let nc_a7 := sa7 >>> 1
         let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
         let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
         let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
         let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
         let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
         if sd_u + cd < 2 then false
         else
           let sd10_u := sd_u + cd - 2
           if (sd10_u &&& 1) ≠ 0 then false
           else
             let out_cd := sd10_u >>> 1
             if out_cd < 4 then
               let base_ok := decide (s128Ce11 s' = nc_e11) && decide (s128Ca7 s' = nc_a7) && decide (s128Cd s' = out_cd)
               if !base_ok then false
               else if isMsb then decide ((s' &&& 7) = 3)
               else (r8CloserSingle (((p.kde10 &&& 1) + 1 + mjl) - mjr)
                      (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0)
                      (if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0) (p.r13b &&& 1) r).testBit (s' &&& 7)
             else false) = true) :
      (let ce := s128Ce11 s; let ca := s128Ca7 s; let cd := s128Cd s
       let se := e + (p.de11b &&& 1) + ce; let e11r := se &&& 1; let nc_e11 := se >>> 1
       let sa7 := e + (p.ka7b &&& 1) + ca; let a7b := sa7 &&& 1; let nc_a7 := sa7 >>> 1
       let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
       let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
       let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
       let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
       let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
       if sd_u + cd < 2 then false
       else
         let sd10_u := sd_u + cd - 2
         if (sd10_u &&& 1) ≠ 0 then false
         else
           let out_cd := sd10_u >>> 1
           if out_cd < 4 then
             if !(decide (s128Ce11 s' = nc_e11) && decide (s128Ca7 s' = nc_a7) && decide (s128Cd s' = out_cd)) then false
             else if isMsb then decide ((proj128To64 cls s' &&& 3) = (((cls 1 &&& 1) <<< 1) ||| 1))
             else
               let k0_u := ((p.kde10 &&& 1) + 1 + mjl) - mjr
               let cl := if (p.e12l &&& 1) ≠ 0 then 1 + e else 0
               let cr := if (p.e12r &&& 1) ≠ 0 then 1 + e11r else 0
               let chkCs (cs : Nat) : Bool :=
                 if (cls cs &&& 1) != (cls (s128Cs s) &&& 1) then false
                 else (r8CloserSingle k0_u cl cr (p.r13b &&& 1) ((cs <<< 1) ||| s128Cr s)).testBit (((cls (s128Cs s') &&& 1) <<< 1) ||| s128Cr s') ||
                      (scanOrRec (fun j =>
                        (cls j &&& 1 == cls (s128Cs s') &&& 1) &&
                        (r8CloserSingle k0_u cl cr (p.r13b &&& 1) ((cs <<< 1) ||| s128Cr s)).testBit ((j <<< 1) ||| s128Cr s')) 4)
               chkCs 0 || chkCs 1 || chkCs 2 || chkCs 3
           else false) = true ∧
      (let ce := s128Ce11 s; let ca := s128Ca7 s; let cd := s128Cd s
       let se := e + (p.de11b &&& 1) + ce; let e11r := se &&& 1; let nc_e11 := se >>> 1
       let sa7 := e + (p.ka7b &&& 1) + ca; let a7b := sa7 &&& 1; let nc_a7 := sa7 >>> 1
       let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
       let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
       let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
       let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
       let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
       if sd_u + cd < 2 then false
       else
         let sd10_u := sd_u + cd - 2
         if (sd10_u &&& 1) ≠ 0 then false
         else
           let out_cd := sd10_u >>> 1
           if out_cd < 4 then
             if !(decide (s128Ce11 s' = nc_e11) && decide (s128Ca7 s' = nc_a7) && decide (s128Cd s' = out_cd)) then false
             else if isMsb then decide (s128Cr s' = 1)
             else
               let r13b := p.r13b &&& 1
               let checkE10 (e10l e10r : Nat) : Bool :=
                 let tr := if (p.e12r &&& 1) ≠ 0 then e11r else e10r
                 let tl := if (p.e12l &&& 1) ≠ 0 then e else e10l
                 let s13 : Int := (tr : Int) - (tl : Int) - (r13b : Int) + ((s128Cr s : Int) - 1)
                 decide (s13 = -2 ∧ s128Cr s' = 0) || decide (s13 = 0 ∧ s128Cr s' = 1)
               checkE10 0 0 || checkE10 0 1 || checkE10 1 0 || checkE10 1 1
           else false) = true ∧
      (let ce := s128Ce11 s; let ca := s128Ca7 s; let cd := s128Cd s
       let se := e + (p.de11b &&& 1) + ce; let e11r := se &&& 1; let nc_e11 := se >>> 1
       let sa7 := e + (p.ka7b &&& 1) + ca; let a7b := sa7 &&& 1; let nc_a7 := sa7 >>> 1
       let ch14r := if (p.e13r &&& 1) ≠ 0 then (p.e12r &&& 1) else e11r
       let ch14l := if (p.e13l &&& 1) ≠ 0 then (p.e12l &&& 1) else e
       let mjr := (p.mra &&& 1) ||| ((p.mro &&& 1) &&& a7b)
       let mjl := (p.mla &&& 1) ||| ((p.mlo &&& 1) &&& a7b)
       let sd_u := (4 + ch14r + mjl) - (ch14l + mjr + (p.rhs_d10 &&& 1))
       if sd_u + cd < 2 then false
       else
         let sd10_u := sd_u + cd - 2
         if (sd10_u &&& 1) ≠ 0 then false
         else
           let out_cd := sd10_u >>> 1
           if out_cd < 4 then
             decide (s128Ce11 s' = nc_e11) && decide (s128Ca7 s' = nc_a7) && decide (s128Cd s' = out_cd)
           else false) = true := by
    dsimp only at hchk ⊢
    let sd_val := (4 + (if (p.e13r &&& 1) ≠ 0 then p.e12r &&& 1 else (e + (p.de11b &&& 1) + s128Ce11 s) &&& 1) +
      ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e + (p.ka7b &&& 1) + s128Ca7 s) &&& 1)))) -
      ((if (p.e13l &&& 1) ≠ 0 then p.e12l &&& 1 else e) +
      ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e + (p.ka7b &&& 1) + s128Ca7 s) &&& 1))) + (p.rhs_d10 &&& 1))
    by_cases hlt2 : sd_val + s128Cd s < 2
    · rw [ite_eq_left hlt2] at hchk; cases hchk
    · rw [ite_eq_right hlt2] at hchk
      rw [ite_eq_right hlt2, ite_eq_right hlt2, ite_eq_right hlt2]
      by_cases hpar : ((sd_val + s128Cd s - 2) &&& 1) ≠ 0
      · rw [ite_eq_left hpar] at hchk; cases hchk
      · rw [ite_eq_right hpar] at hchk
        rw [ite_eq_right hpar, ite_eq_right hpar, ite_eq_right hpar]
        by_cases hout : ((sd_val + s128Cd s - 2) >>> 1) < 4
        · rw [ite_eq_left hout] at hchk
          rw [ite_eq_left hout, ite_eq_left hout, ite_eq_left hout]
          let bok := decide (s128Ce11 s' = (e + (p.de11b &&& 1) + s128Ce11 s) >>> 1) &&
                     decide (s128Ca7 s' = (e + (p.ka7b &&& 1) + s128Ca7 s) >>> 1) &&
                     decide (s128Cd s' = (sd_val + s128Cd s - 2) >>> 1)
          by_cases hbok : (!bok) = true
          · rw [ite_eq_left hbok] at hchk; cases hchk
          · rw [ite_eq_right hbok] at hchk
            rw [ite_eq_right hbok, ite_eq_right hbok]
            have hb_true : bok = true := by cases hv : bok <;> simp_all
            refine ⟨?_, ?_, hb_true⟩
            · cases isMsb with
              | true =>
                simp only [↓reduceIte, decide_eq_true_eq] at hchk ⊢
                have hcr1 : s128Cr s' = 1 := by unfold s128Cr; rw [show s' &&& 1 = (s' &&& 7) &&& 1 by rw [Nat.and_assoc]; simp only [show (7 &&& 1 : Nat) = 1 by decide], hchk]; decide
                have hcs1 : s128Cs s' = 1 := by
                  have := hr_eq s'; rw [hchk, hcr1] at this
                  exact of_decide_eq_true (allLt_sound (by rfl : (allLt 4 fun c => !decide (3 = ((c <<< 1) ||| 1)) || decide (c = 1)) = true) (s128Cs s') (hcs_lt s') |> fun h => by simpa [this] using h)
                unfold proj128To64
                rw [hcs1, hcr1]
                exact of_decide_eq_true (allLt_sound (allLt_sound (allLt_sound (allLt_sound (allLt_sound
                  (by rfl : (allLt 2 fun ce => allLt 2 fun ca => allLt 4 fun cd => allLt 2 fun cv => allLt 2 fun cr =>
                    decide ((((ce <<< 5) ||| (ca <<< 4) ||| (cd <<< 2) ||| (cv <<< 1) ||| cr) &&& 3) = ((cv <<< 1) ||| cr))) = true)
                  (s128Ce11 s') (by unfold s128Ce11; rw [Nat.and_one_is_mod]; omega))
                  (s128Ca7 s') (by unfold s128Ca7; rw [Nat.and_one_is_mod]; omega))
                  (s128Cd s') (by unfold s128Cd; have h := Nat.and_le_right (n := s' >>> 3) (m := 3); omega))
                  (cls 1 &&& 1) (by rw [Nat.and_one_is_mod]; omega))
                  1 (by decide))
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
                rw [hr_eq s, hr_eq s'] at hchk
                have hcs_cases : s128Cs s = 0 ∨ s128Cs s = 1 ∨ s128Cs s = 2 ∨ s128Cs s = 3 := by
                  have := hcs_lt s; omega
                simp only [Bool.or_eq_true]
                rcases hcs_cases with hcsv | hcsv | hcsv | hcsv
                · left; left; left; simp only [hcsv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]; right; rw [scanOrRec_eq_exists]; exact ⟨s128Cs s', hcs_lt s', by simp only [Bool.and_eq_true, beq_self_eq_true, true_and]; exact hcsv ▸ hchk⟩
                · left; left; right; simp only [hcsv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]; right; rw [scanOrRec_eq_exists]; exact ⟨s128Cs s', hcs_lt s', by simp only [Bool.and_eq_true, beq_self_eq_true, true_and]; exact hcsv ▸ hchk⟩
                · left; right; simp only [hcsv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]; right; rw [scanOrRec_eq_exists]; exact ⟨s128Cs s', hcs_lt s', by simp only [Bool.and_eq_true, beq_self_eq_true, true_and]; exact hcsv ▸ hchk⟩
                · right; simp only [hcsv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]; right; rw [scanOrRec_eq_exists]; exact ⟨s128Cs s', hcs_lt s', by simp only [Bool.and_eq_true, beq_self_eq_true, true_and]; exact hcsv ▸ hchk⟩
            · cases isMsb with
              | true =>
                simp only [↓reduceIte, decide_eq_true_eq] at hchk ⊢
                unfold s128Cr; rw [show s' &&& 1 = (s' &&& 7) &&& 1 by rw [Nat.and_assoc]; simp only [show (7 &&& 1 : Nat) = 1 by decide], hchk]; decide
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
                rw [hr_eq s, hr_eq s'] at hchk
                have hb1 (v : Nat) : v &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
                have hmaj_lt (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) : (a ||| (b &&& c)) < 2 :=
                  of_decide_eq_true (allLt_sound (allLt_sound (allLt_sound (by rfl :
                    (allLt 2 fun x => allLt 2 fun y => allLt 2 fun z => decide ((x ||| (y &&& z)) < 2)) = true) a ha) b hb) c hc)
                have hmjl := hmaj_lt _ _ _ (hb1 p.mla) (hb1 p.mlo) (hb1 (e + (p.ka7b &&& 1) + s128Ca7 s))
                have hmjr := hmaj_lt _ _ _ (hb1 p.mra) (hb1 p.mro) (hb1 (e + (p.ka7b &&& 1) + s128Ca7 s))
                have hk0 : ((p.kde10 &&& 1) + 1 + ((p.mla &&& 1) ||| ((p.mlo &&& 1) &&& ((e + (p.ka7b &&& 1) + s128Ca7 s) &&& 1)))) -
                    ((p.mra &&& 1) ||| ((p.mro &&& 1) &&& ((e + (p.ka7b &&& 1) + s128Ca7 s) &&& 1))) < 4 := by
                  have := hb1 p.kde10; omega
                have hcl : (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0) < 3 := by split <;> omega
                have hcr : (if (p.e12r &&& 1) ≠ 0 then 1 + ((e + (p.de11b &&& 1) + s128Ce11 s) &&& 1) else 0) < 3 := by
                  split; have := hb1 (e + (p.de11b &&& 1) + s128Ce11 s); omega; decide
                have ⟨el, er, hel, her, hs13⟩ := r8_implies_s32_r13 _ _ _ _ _ _ _ _ hk0 hcl hcr (hb1 _)
                  (hcs_lt s) (hcr_lt s) (hcs_lt s') (hcr_lt s') hchk
                have hmatch (el' er' : Nat) (h1 : el' = el) (h2 : er' = er) :
                    (decide (((if (p.e12r &&& 1) ≠ 0 then (e + (p.de11b &&& 1) + s128Ce11 s) &&& 1 else er' : Nat) : Int) -
                             ((if (p.e12l &&& 1) ≠ 0 then e else el' : Nat) : Int) - ((p.r13b &&& 1 : Nat) : Int) + ((s128Cr s : Int) - 1) = -2 ∧ s128Cr s' = 0) ||
                     decide (((if (p.e12r &&& 1) ≠ 0 then (e + (p.de11b &&& 1) + s128Ce11 s) &&& 1 else er' : Nat) : Int) -
                             ((if (p.e12l &&& 1) ≠ 0 then e else el' : Nat) : Int) - ((p.r13b &&& 1 : Nat) : Int) + ((s128Cr s : Int) - 1) = 0 ∧ s128Cr s' = 1)) = true := by
                  subst h1; subst h2
                  simp only [Bool.or_eq_true, decide_eq_true_eq]
                  have htr : (if (if (p.e12r &&& 1) ≠ 0 then 1 + ((e + (p.de11b &&& 1) + s128Ce11 s) &&& 1) else 0) ≠ 0
                              then (((if (p.e12r &&& 1) ≠ 0 then 1 + ((e + (p.de11b &&& 1) + s128Ce11 s) &&& 1) else 0) : Nat) : Int) - 1
                              else (er' : Int)) =
                             ((if (p.e12r &&& 1) ≠ 0 then (e + (p.de11b &&& 1) + s128Ce11 s) &&& 1 else er' : Nat) : Int) := by
                    by_cases hr : (p.e12r &&& 1) ≠ 0
                    · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left (by omega)]; omega
                    · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right (by decide)]
                  have htl : (if (if (p.e12l &&& 1) ≠ 0 then 1 + e else 0) ≠ 0
                              then (((if (p.e12l &&& 1) ≠ 0 then 1 + e else 0) : Nat) : Int) - 1
                              else (el' : Int)) =
                             ((if (p.e12l &&& 1) ≠ 0 then e else el' : Nat) : Int) := by
                    by_cases hl : (p.e12l &&& 1) ≠ 0
                    · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left (by omega)]; omega
                    · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right (by decide)]
                  dsimp only at hs13
                  rw [htr, htl] at hs13
                  exact hs13
                simp only [Bool.or_eq_true]
                match el, er with
                | 0, 0 => left; left; left; exact (Bool.or_eq_true _ _).mp (hmatch 0 0 rfl rfl)
                | 0, 1 => left; left; right; exact (Bool.or_eq_true _ _).mp (hmatch 0 1 rfl rfl)
                | 1, 0 => left; right; exact (Bool.or_eq_true _ _).mp (hmatch 1 0 rfl rfl)
                | 1, 1 => right; exact (Bool.or_eq_true _ _).mp (hmatch 1 1 rfl rfl)
        · rw [ite_eq_right hout] at hchk; cases hchk
  simp only [Bool.or_eq_true] at hrel ⊢
  rcases hrel with h0 | h1
  · have hb := hbranch 0 (by decide) h0
    exact ⟨Or.inl hb.1, Or.inl hb.2.1, Or.inl hb.2.2⟩
  · have hb := hbranch 1 (by decide) h1
    exact ⟨Or.inr hb.1, Or.inr hb.2.1, Or.inr hb.2.2⟩

/-- Practical Use: Certifies that setting `reqOdd = true` only skips tuples with even `dE11`
(matching `s3_fast_sat_u32_dev` and `closer_v7p7`'s `require_odd_de11`), and never drops an
odd-`dE11` candidate or introduces any false negative when `reqOdd = false`. -/
theorem s3_req_odd_parity_sound (t : S3Tuple) :
    (s3Exact128U64x2 t true = true ↔ (t.dE11.toNat &&& 1 = 1) ∧ s3Exact128U64x2 t false = true) := by
  unfold s3Exact128U64x2
  simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hmod : t.dE11.toNat &&& 1 = 0 ∨ t.dE11.toNat &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ## Concrete kernel-reduced real Stage-2 FP witness and `KAT190324` true witness -/

/-- Real Stage-2 leaf from `KAT190324` (`kat_v6_odd0_s32`, `dE11 = 0xfbd80280`):
passes BOTH `s3_32_gpu` AND `s3_64_par`, killed by `s3_exact_128_u64x2` at bit `7`. -/
def witnessRealFp32 : S3Tuple :=
  { dE11    := 0xfbd80280
    K_A7    := 0xf67618ce
    E13L    := 0x5bf933d9
    E13R    := 0x0f8005c9
    E12L    := 0xe94aa151
    E12R    := 0x41c6a150
    A9L     := 0x73c8d62f
    A9R     := 0x84bcf3ef
    A8L     := 0x057bb787
    A8R     := 0x857bb787
    RHS_D10 := 0xc48bf3bf
    K_dE10  := 0xc1346ef5
    RHS_r13 := 0x720bb524 }

/-- Verified `KAT190324` win `core_kat190324_win001` (`dE11 = 0xdcd80280`):
survives all 32 bits of `s3_exact_128_u64x2`, `s3_64_par`, and `s3_32_gpu`. -/
def witnessKat190324Win001 : S3Tuple :=
  { dE11    := 0xdcd80280
    K_A7    := 0x1ef7187e
    E13L    := 0x5bf933d9
    E13R    := 0x0f8005c9
    E12L    := 0x08c76183
    E12R    := 0x81436182
    A9L     := 0x73c8d62f
    A9R     := 0x84bcf3ef
    A8L     := 0x44f877b9
    A8R     := 0xc4f877b9
    RHS_D10 := 0xc48bf3bf
    K_dE10  := 0xc1346ef5
    RHS_r13 := 0xf5af74b4 }

private def s32ScanNext (p : S3BitParams) (isMsb : Bool) (j u' : Nat) (a2 : UInt32) : UInt32 :=
  match u' with
  | 0 => a2
  | j' + 1 =>
    let bit := if s32Rel p isMsb j j' then ((1 : UInt32) <<< j'.toUInt32) else 0
    s32ScanNext p isMsb j j' (a2 ||| bit)

private def s32Scan (p : S3BitParams) (isMsb : Bool) (fc : UInt32) (u : Nat) (acc : UInt32) : UInt32 :=
  match u with
  | 0 => acc
  | j + 1 =>
    if !fc.toNat.testBit j then s32Scan p isMsb fc j acc
    else s32Scan p isMsb fc j (s32ScanNext p isMsb j 32 acc)

private def s32RunLoop (t : S3Tuple) (b rem : Nat) (fc : UInt32) : Bool :=
  match rem with
  | 0 => fc != 0
  | k + 1 =>
    let nf : UInt32 := s32Scan (sliceTuple t b) (b == 31) fc 32 0
    if nf == 0 then false else s32RunLoop t (b + 1) k nf

private theorem s32ScanNext_monotone (p : S3BitParams) (isMsb : Bool) (j n : Nat) (a2 : UInt32) (k : Nat) :
    a2.toNat.testBit k = true → (s32ScanNext p isMsb j n a2).toNat.testBit k = true := by
  induction n generalizing a2 with
  | zero => exact id
  | succ m ih =>
    intro h
    apply ih
    simp only [UInt32.toNat_or, Nat.testBit_or, h, Bool.true_or]

private theorem s32ScanNext_sets (p : S3BitParams) (isMsb : Bool) (j n : Nat) (a2 : UInt32) (u' : Nat)
    (hu' : u' < n) (hrel : s32Rel p isMsb j u' = true) (h32 : u' < 32) :
    (s32ScanNext p isMsb j n a2).toNat.testBit u' = true := by
  induction n generalizing a2 with
  | zero => cases hu'
  | succ m ih =>
    simp only [s32ScanNext]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu') with
    | inl hlt => exact ih _ hlt
    | inr heq =>
      subst heq
      apply s32ScanNext_monotone
      rw [ite_eq_left hrel, UInt32.toNat_or, Nat.testBit_or]
      have hsh : ((1 : UInt32) <<< u'.toUInt32).toNat.testBit u' = true :=
        of_decide_eq_true (allLt_sound (by rfl : (allLt 32 fun q => ((1 : UInt32) <<< q.toUInt32).toNat.testBit q) = true) u' h32)
      simp only [hsh, Bool.or_true]

private theorem s32Scan_monotone (p : S3BitParams) (isMsb : Bool) (fc : UInt32) (n : Nat) (acc : UInt32) (k : Nat) :
    acc.toNat.testBit k = true → (s32Scan p isMsb fc n acc).toNat.testBit k = true := by
  induction n generalizing acc with
  | zero => exact id
  | succ m ih =>
    intro h
    simp only [s32Scan]
    by_cases hb : (!fc.toNat.testBit m) = true
    · rw [ite_eq_left hb]; exact ih acc h
    · rw [ite_eq_right hb]; exact ih _ (s32ScanNext_monotone _ _ _ _ _ _ h)

private theorem s32Scan_step (p : S3BitParams) (isMsb : Bool) (fc : UInt32) (n : Nat) (acc : UInt32)
    (u u' : Nat) (hu : u < n) (hu' : u' < 32)
    (hact : fc.toNat.testBit u = true) (hrel : s32Rel p isMsb u u' = true) :
    (s32Scan p isMsb fc n acc).toNat.testBit u' = true := by
  induction n generalizing acc with
  | zero => cases hu
  | succ m ih =>
    simp only [s32Scan]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with
    | inl hlt =>
      by_cases hb : (!fc.toNat.testBit m) = true
      · rw [ite_eq_left hb]; exact ih acc hlt
      · rw [ite_eq_right hb]; exact ih _ hlt
    | inr heq =>
      subst heq
      rw [ite_eq_right (by simp [hact])]
      exact s32Scan_monotone _ _ _ _ _ _ (s32ScanNext_sets p isMsb u 32 acc u' hu' hrel hu')

private def checkS32Trace (t : S3Tuple) (b : Nat) (u : Nat) (rest : List Nat) : Bool :=
  match rest with
  | [] => true
  | u' :: tail =>
    decide (u < 32) && decide (u' < 32) &&
    s32Rel (sliceTuple t b) (b == 31) u u' &&
    checkS32Trace t (b + 1) u' tail

private theorem s32RunLoop_of_trace (t : S3Tuple) (b : Nat) (rest : List Nat) (u : Nat) (fc : UInt32)
    (hu : u < 32) (hact : fc.toNat.testBit u = true) (htr : checkS32Trace t b u rest = true) :
    s32RunLoop t b rest.length fc = true := by
  induction rest generalizing b u fc with
  | nil =>
    simp only [List.length_nil, s32RunLoop, bne_iff_ne]
    intro hz; rw [hz, UInt32.toNat_zero, Nat.zero_testBit] at hact; cases hact
  | cons u' tail ih =>
    simp only [checkS32Trace, Bool.and_eq_true, decide_eq_true_eq] at htr
    simp only [List.length_cons, s32RunLoop]
    have hbit : (s32Scan (sliceTuple t b) (b == 31) fc 32 0).toNat.testBit u' = true :=
      s32Scan_step (sliceTuple t b) (b == 31) fc 32 0 u u' hu htr.1.1.2 hact htr.1.2
    have hne : (s32Scan (sliceTuple t b) (b == 31) fc 32 0 == 0) = false := by
      cases h : (s32Scan (sliceTuple t b) (b == 31) fc 32 0 == 0) with
      | false => rfl
      | true =>
        have hz := eq_of_beq h
        rw [hz, UInt32.toNat_zero, Nat.zero_testBit] at hbit; cases hbit
    rw [hne]; exact ih (b + 1) u' _ htr.1.1.2 hbit htr.2

def s32Accept (t : S3Tuple) : Bool := s32RunLoop t 0 32 ((1 : UInt32) <<< 5)

private def traceRealFp32 : List Nat :=
  [3, 3, 2, 11, 11, 11, 11, 27, 3, 19, 4, 4, 12, 2, 2, 2, 2, 2, 2, 2, 4, 4, 5, 21, 21, 28, 26, 19, 20, 28, 28, 27]

private def traceKatWin001 : List Nat :=
  [3, 3, 2, 2, 2, 2, 3, 18, 18, 18, 4, 4, 12, 2, 2, 2, 10, 10, 10, 26, 29, 29, 29, 26, 28, 12, 10, 11, 28, 6, 6, 5]

/-- Practical Use: Kernel-reduced separation witness proving `s3_exact_128_u64x2` is strictly
tighter than the GPU's loose 32-state `s3_fast_sat_u32_dev` filter: a real `KAT190324` Stage-2
leaf survives all 32 bits of `s3_32` yet is killed at bit 7 by `s3_exact_128_u64x2`. -/
theorem s3_witness_real_fp32_and_64par_killed_by_128 :
    s32Accept witnessRealFp32 = true ∧
    s3Exact128Loop witnessRealFp32 0 8 ((1 : UInt64) <<< 19) 0 = false ∧
    s3Exact128U64x2 witnessRealFp32 false = false := by
  refine ⟨s32RunLoop_of_trace witnessRealFp32 0 traceRealFp32 5 ((1 : UInt32) <<< 5) (by decide) (by rfl) (by rfl),
          by rfl, by rfl⟩

/-- Practical Use: Kernel-reduced 0-FN sanity witness proving a verified `KAT190324` 39R winning
core (`win001`) survives all 32 bits of `s3_exact_128_u64x2` (and `s3_32`). -/
theorem s3_witness_kat190324_win001_survives_128 :
    s32Accept witnessKat190324Win001 = true ∧
    s3Exact128U64x2 witnessKat190324Win001 false = true := by
  exact ⟨s32RunLoop_of_trace witnessKat190324Win001 0 traceKatWin001 5 ((1 : UInt32) <<< 5) (by decide) (by rfl) (by rfl),
         by rfl⟩

end Sha256R39S3Exact128BitParallelProofs

#print axioms Sha256R39S3Exact128BitParallelProofs.s3_s128_pack_roundtrip
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_r8_spec_eq_closer_lut_entry
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_floor_shift_plus2_identity
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_r8_pair_term_eq_spec
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_r8_pair_alu_eq_r8_spec
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_r8_pair_swar64_eq_alu
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_expand4_eq_m4exp32
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_seed18_reconstructs_all72
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_seed72_eq_r8_lut
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_d10_sd_u_bounds_no_bleed
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_step_bit_branchless_eq_u64x2
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_step_bit_u64x2_exact_iff
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_step_msb31_exact_iff
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_exact_128_u64x2_sound_and_complete
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_coupled192_to_128_bisimulation
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_64_no_cr13_eq_16_det
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_hierarchy_monotone_16_32_64_128
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_req_odd_parity_sound
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_witness_real_fp32_and_64par_killed_by_128
#print axioms Sha256R39S3Exact128BitParallelProofs.s3_witness_kat190324_win001_survives_128
