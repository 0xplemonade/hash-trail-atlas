/-
Pure-kernel Lean 4 module for Double-Claw v7.0 (39-round SHA-256 reduced-round circuit),
`190324_W12_E18Z` (`b = 31`).  Standalone: no imports, no external dependencies.

Proof discipline (same as `Sha256R39B31V61Proofs.lean`):
  * no placeholder proofs, no SAT-solver reflection, no native-code evaluation;
  * the only automation is Lean-core `decide` (kernel), `omega`, `bv_omega` and `simp`;
  * a `#print axioms` line follows EVERY theorem/lemma (see the block at the end of the file);
    each must report a subset of `[propext, Classical.choice, Quot.sound]`.

What this file proves (and what it does NOT prove)
  1. `fhi1213_fusion`        : 4-HI19 (`FHI1213`) exact 2-stream fusion theorem, for ALL
                               `c2h : BitVec 19` and ALL `q0 q1 : Bool`.
  2. `s2p_blk_exact`         : the 9-gate `S2P_BLK (p, q, pq)` threshold block, for ALL four input
                               bits (`s2p_blk_old10_eq_new9` ties it to the earlier 10-op `(p, q)`).
  3. `top2_ne_two_gate`      : `top2 != 2` pre-Stage-2 filter gate, for ALL `fib : BitVec 32`.
  4. `stage3_w11_bit22_23_law`: the `w11[23:22]` law of the four buckets
                               `{0x001aa, 0x009aa, 0x011aa, 0x019aa}`.  SCOPE: it quantifies over
                               the 8192-point affine family `Fam famVecs famBase` that the engine's
                               Tier-1 enumeration produces (verified here to be exactly the 8192
                               W11 that pass the engine's `r2` mask and Tier-1 `f11` filter, 3584 of
                               them in the four buckets: 512 + 1024 + 1024 + 1024).  That every
                               valid W11 of the engine's enumeration cube lies in this family is the
                               engine's own enumeration claim and is NOT re-proved here.
  5. `truncSum_le_sum`, `sumSq_mod_two`, ...: truncation monotonicity and the parity of the
                               sum of squares used by the pre-registered Maurer-Pontil check.
-/
namespace Sha256R39B31V70Proofs

-- ============================================================================
-- SECTION 0: FIPS-180-4 primitives (verbatim copy of the V61 definitions)
-- ============================================================================

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := x.rotateRight n

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

-- ============================================================================
-- SECTION 1: 4-HI19 (`FHI1213`) exact 2-stream fusion theorem
-- ============================================================================

/-- Offset of bucket `(q1, q0)`: `H(q1,q0) = 0x001aa + (q0 << 11) + (q1 << 12)` over `BitVec 19`. -/
def hiOff (q1 q0 : Bool) : BitVec 19 :=
  0x001aa#19 + (if q0 then 0x00800#19 else 0#19) + (if q1 then 0x01000#19 else 0#19)

/-- `r_base = c2h - 0x001aa`. -/
def rBase (c2h : BitVec 19) : BitVec 19 := c2h - 0x001aa#19

/-- `r(q1, q0) = c2h - (0x001aa + [q0]·0x00800 + [q1]·0x01000)`. -/
def rBucket (c2h : BitVec 19) (q1 q0 : Bool) : BitVec 19 := c2h - hiOff q1 q0

theorem rBucket_def (c2h : BitVec 19) (q1 q0 : Bool) :
    rBucket c2h q1 q0 =
      c2h - (0x001aa#19 + (if q0 then 0x00800#19 else 0#19) + (if q1 then 0x01000#19 else 0#19)) :=
  rfl

/-- The four buckets `hiOff q1 q0` for `(q1,q0) = (0,0), (0,1), (1,0), (1,1)` are exactly
`0x001aa, 0x009aa, 0x011aa, 0x019aa`. -/
theorem hiOff_values :
    hiOff false false = 0x001aa#19 ∧ hiOff false true = 0x009aa#19 ∧
    hiOff true false = 0x011aa#19 ∧ hiOff true true = 0x019aa#19 := by
  decide

/-- Borrow out of bit 12 when subtracting `q0 + 2·q1` from the 2-bit field `rb[12:11]`
(classical form `(~rb12 & (q1 | br12)) | (q1 & br12)` with `br12 = q0 & ~rb11`). -/
def borrow13 (rb12 q1 br12 : Bool) : Bool := ((!rb12) && (q1 || br12)) || (q1 && br12)

/-- The single-bit borrow in the gate form `((m12 ^ rb12) | (br12 ^ rb12)) ^ rb12`,
with `m12 = rb12 ^ q1 ^ br12` the new bit 12. -/
def borrow13Gate (rb12 q1 br12 : Bool) : Bool :=
  let m12 := rb12 ^^ q1 ^^ br12
  ((m12 ^^ rb12) || (br12 ^^ rb12)) ^^ rb12

/-- `br12 = q0 & ~rb11`. -/
def br12Of (c2h : BitVec 19) (q0 : Bool) : Bool := q0 && !(rBase c2h).getLsbD 11

/-- `m12 = rb12 ^ q1 ^ br12`. -/
def m12Of (c2h : BitVec 19) (q1 q0 : Bool) : Bool :=
  (rBase c2h).getLsbD 12 ^^ q1 ^^ br12Of c2h q0

/-- `br13` in classical form. -/
def br13Of (c2h : BitVec 19) (q1 q0 : Bool) : Bool :=
  borrow13 ((rBase c2h).getLsbD 12) q1 (br12Of c2h q0)

/-- `br13` in the gate form `((m12 ^ rb12) | (br12 ^ rb12)) ^ rb12`. -/
def br13GateOf (c2h : BitVec 19) (q1 q0 : Bool) : Bool :=
  ((m12Of c2h q1 q0 ^^ (rBase c2h).getLsbD 12) || (br12Of c2h q0 ^^ (rBase c2h).getLsbD 12))
    ^^ (rBase c2h).getLsbD 12

theorem borrow13_gate_form (rb12 q1 br12 : Bool) :
    borrow13 rb12 q1 br12 = borrow13Gate rb12 q1 br12 := by
  cases rb12 <;> cases q1 <;> cases br12 <;> decide

/-- The borrow in the engine's gate form `((m12 ^ rb12) | (br12 ^ rb12)) ^ rb12`
equals the classical borrow, for every claw. -/
theorem br13_gate_eq (c2h : BitVec 19) (q1 q0 : Bool) :
    br13GateOf c2h q1 q0 = br13Of c2h q1 q0 := by
  unfold br13GateOf br13Of m12Of
  generalize (rBase c2h).getLsbD 12 = rb12
  generalize br12Of c2h q0 = br12
  cases rb12 <;> cases q1 <;> cases br12 <;> decide

/-- The four scalar `(rb11, rb12)` cases of the borrow: `0`, `q1`, `q0 & q1`, `q0 | q1`. -/
theorem br13_case_table (c2h : BitVec 19) (q1 q0 : Bool) :
    ((rBase c2h).getLsbD 12 = true → (rBase c2h).getLsbD 11 = true → br13Of c2h q1 q0 = false) ∧
    ((rBase c2h).getLsbD 12 = false → (rBase c2h).getLsbD 11 = true → br13Of c2h q1 q0 = q1) ∧
    ((rBase c2h).getLsbD 12 = true → (rBase c2h).getLsbD 11 = false → br13Of c2h q1 q0 = (q0 && q1)) ∧
    ((rBase c2h).getLsbD 12 = false → (rBase c2h).getLsbD 11 = false → br13Of c2h q1 q0 = (q0 || q1)) := by
  unfold br13Of br12Of
  generalize (rBase c2h).getLsbD 12 = rb12
  generalize (rBase c2h).getLsbD 11 = rb11
  cases rb12 <;> cases rb11 <;> cases q1 <;> cases q0 <;> decide

theorem rBucket_toNat (c2h : BitVec 19) (q1 q0 : Bool) :
    (rBucket c2h q1 q0).toNat =
      ((rBase c2h).toNat + 524288 - (q0.toNat * 2048 + q1.toNat * 4096)) % 524288 := by
  unfold rBucket rBase
  cases q0 <;> cases q1 <;> simp [hiOff] <;> bv_omega

theorem getLsbD_div {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = decide (x.toNat / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq

theorem getLsbD_eq_of_mod {w : Nat} (x y : BitVec w) (j i : Nat) (hi : i < j)
    (h : x.toNat % 2 ^ j = y.toNat % 2 ^ j) : x.getLsbD i = y.getLsbD i := by
  have hx : x.getLsbD i = (x.toNat % 2 ^ j).testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [hi, BitVec.getLsbD]
  have hy : y.getLsbD i = (y.toNat % 2 ^ j).testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [hi, BitVec.getLsbD]
  rw [hx, hy, h]

/-- Bits `0..10` of every bucket's `r` coincide with `r_base`. -/
theorem fhi_low_bits (c2h : BitVec 19) (q1 q0 : Bool) (i : Nat) (hi : i < 11) :
    (rBucket c2h q1 q0).getLsbD i = (rBase c2h).getLsbD i := by
  have h := rBucket_toNat c2h q1 q0
  generalize rBase c2h = rb at *
  generalize rBucket c2h q1 q0 = r at *
  apply getLsbD_eq_of_mod r rb 11 i hi
  have := rb.isLt
  cases q0 <;> cases q1 <;> simp at h <;> omega

/-- Bit 11 of `r(q1, q0)` is `rb11 ^ q0`. -/
theorem fhi_bit11 (c2h : BitVec 19) (q1 q0 : Bool) :
    (rBucket c2h q1 q0).getLsbD 11 = ((rBase c2h).getLsbD 11 ^^ q0) := by
  have h := rBucket_toNat c2h q1 q0
  generalize rBase c2h = rb at *
  generalize rBucket c2h q1 q0 = r at *
  have := rb.isLt
  rw [getLsbD_div, getLsbD_div]
  cases q0 <;> cases q1 <;> simp [← decide_not, decide_eq_decide] at h ⊢ <;> omega

/-- Bit 12 of `r(q1, q0)` is `rb12 ^ q1 ^ br12` with `br12 = q0 & ~rb11`. -/
theorem fhi_bit12 (c2h : BitVec 19) (q1 q0 : Bool) :
    (rBucket c2h q1 q0).getLsbD 12 = m12Of c2h q1 q0 := by
  have h := rBucket_toNat c2h q1 q0
  unfold m12Of br12Of
  generalize rBase c2h = rb at *
  generalize rBucket c2h q1 q0 = r at *
  have := rb.isLt
  rw [getLsbD_div, getLsbD_div, getLsbD_div]
  cases q0 <;> cases q1 <;> by_cases p11 : rb.toNat / 2 ^ 11 % 2 = 1 <;>
    by_cases p12 : rb.toNat / 2 ^ 12 % 2 = 1 <;> simp [p11, p12] at h ⊢ <;> omega

/-- `br13` equals the true borrow of the 2-bit field subtraction `rb[12:11] - (q0 + 2·q1)`. -/
theorem br13_eq_borrow (c2h : BitVec 19) (q1 q0 : Bool) :
    br13Of c2h q1 q0 =
      decide ((rBase c2h).toNat / 2048 % 4 < q0.toNat + 2 * q1.toNat) := by
  unfold br13Of borrow13 br12Of
  generalize rBase c2h = rb at *
  have := rb.isLt
  rw [getLsbD_div, getLsbD_div]
  cases q0 <;> cases q1 <;> by_cases p11 : rb.toNat / 2 ^ 11 % 2 = 1 <;>
    by_cases p12 : rb.toNat / 2 ^ 12 % 2 = 1 <;> simp [p11, p12] <;> omega

/-- Bits `13..18`: `r[13..18] = r_base[13..18] - br13` (a single one-bit borrow, 6-bit wrap). -/
theorem fhi_hi6 (c2h : BitVec 19) (q1 q0 : Bool) :
    (rBucket c2h q1 q0).extractLsb' 13 6 =
      (rBase c2h).extractLsb' 13 6 - (if br13Of c2h q1 q0 then 1#6 else 0#6) := by
  have h := rBucket_toNat c2h q1 q0
  rw [br13_eq_borrow]
  generalize rBase c2h = rb at *
  generalize rBucket c2h q1 q0 = r at *
  have := rb.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_sub]
  simp only [BitVec.extractLsb'_toNat]
  cases q0 <;> cases q1 <;> simp [Nat.shiftRight_eq_div_pow] at h ⊢ <;> (try split) <;>
    (try simp) <;> omega

/-- **4-HI19 (`FHI1213`) Exact 2-Stream Fusion Theorem.**  For all `c2h : BitVec 19` and all
`q0 q1 : Bool`, with `r_base = c2h - 0x001aa`, `r(q1, q0) = c2h - (0x001aa + [q0]·0x00800 + [q1]·0x01000)`:
  * `r` agrees with `r_base` on bits `0..10`;
  * bit 11 of `r` is `rb11 ^ q0`;
  * bit 12 of `r` is `rb12 ^ q1 ^ br12` with `br12 = q0 & ~rb11`;
  * bits `13..18` of `r` are `r_base[13..18] - br13` (6-bit wrap), and
    `br13 = ((m12 ^ rb12) | (br12 ^ rb12)) ^ rb12` with `m12 = rb12 ^ q1 ^ br12`
    (equal to the classical `(~rb12 & (q1 | br12)) | (q1 & br12)` and to the true borrow). -/
theorem fhi1213_fusion (c2h : BitVec 19) (q1 q0 : Bool) :
    (∀ i, i < 11 → (rBucket c2h q1 q0).getLsbD i = (rBase c2h).getLsbD i) ∧
    (rBucket c2h q1 q0).getLsbD 11 = ((rBase c2h).getLsbD 11 ^^ q0) ∧
    (rBucket c2h q1 q0).getLsbD 12 =
      ((rBase c2h).getLsbD 12 ^^ q1 ^^ (q0 && !(rBase c2h).getLsbD 11)) ∧
    (rBucket c2h q1 q0).extractLsb' 13 6 =
      (rBase c2h).extractLsb' 13 6 - (if br13Of c2h q1 q0 then 1#6 else 0#6) ∧
    br13Of c2h q1 q0 =
      (((m12Of c2h q1 q0 ^^ (rBase c2h).getLsbD 12) ||
          (br12Of c2h q0 ^^ (rBase c2h).getLsbD 12)) ^^ (rBase c2h).getLsbD 12) ∧
    br13Of c2h q1 q0 =
      ((!(rBase c2h).getLsbD 12 && (q1 || br12Of c2h q0)) || (q1 && br12Of c2h q0)) := by
  refine ⟨fhi_low_bits c2h q1 q0, fhi_bit11 c2h q1 q0, ?_, fhi_hi6 c2h q1 q0, ?_, rfl⟩
  · have := fhi_bit12 c2h q1 q0
    simpa [m12Of, br12Of] using this
  · exact (br13_gate_eq c2h q1 q0).symm

/-- Corollary: `r[0..10]` is identical across all four buckets. -/
theorem fhi_low_bits_bucket_invariant (c2h : BitVec 19) (q1 q0 q1' q0' : Bool) (i : Nat)
    (hi : i < 11) :
    (rBucket c2h q1 q0).getLsbD i = (rBucket c2h q1' q0').getLsbD i := by
  rw [fhi_low_bits c2h q1 q0 i hi, fhi_low_bits c2h q1' q0' i hi]

/-- `q0` is uniquely determined by bit 11 of `r`. -/
theorem fhi_q0_determined (c2h : BitVec 19) (q1 q0 q1' q0' : Bool)
    (h : (rBucket c2h q1 q0).getLsbD 11 = (rBucket c2h q1' q0').getLsbD 11) : q0 = q0' := by
  rw [fhi_bit11, fhi_bit11] at h
  revert h
  generalize (rBase c2h).getLsbD 11 = b
  cases b <;> cases q0 <;> cases q0' <;> decide

/-- Given `q0`, `q1` is uniquely determined by bit 12 of `r`. -/
theorem fhi_q1_determined (c2h : BitVec 19) (q1 q0 q1' : Bool)
    (h : (rBucket c2h q1 q0).getLsbD 12 = (rBucket c2h q1' q0).getLsbD 12) : q1 = q1' := by
  rw [fhi_bit12, fhi_bit12] at h
  unfold m12Of at h
  revert h
  generalize (rBase c2h).getLsbD 12 = b
  generalize br12Of c2h q0 = c
  cases b <;> cases c <;> cases q1 <;> cases q1' <;> decide

/-- Full reassembly: `r.toNat = r_base[10:0] + 2^11·b11 + 2^12·m12 + 2^13·hi6`. -/
theorem fhi1213_reassemble (c2h : BitVec 19) (q1 q0 : Bool) :
    (rBucket c2h q1 q0).toNat =
      (rBase c2h).toNat % 2048 +
      2048 * ((rBase c2h).getLsbD 11 ^^ q0).toNat +
      4096 * (m12Of c2h q1 q0).toNat +
      8192 * ((rBase c2h).extractLsb' 13 6 -
                (if br13Of c2h q1 q0 then 1#6 else 0#6)).toNat := by
  have hlo : ∀ r : BitVec 19, r.toNat =
      r.toNat % 2048 + 2048 * (r.getLsbD 11).toNat + 4096 * (r.getLsbD 12).toNat +
        8192 * (r.extractLsb' 13 6).toNat := by
    intro r
    have := r.isLt
    rw [getLsbD_div, getLsbD_div, BitVec.extractLsb'_toNat]
    by_cases p11 : r.toNat / 2 ^ 11 % 2 = 1 <;> by_cases p12 : r.toNat / 2 ^ 12 % 2 = 1 <;>
      simp [p11, p12, Nat.shiftRight_eq_div_pow] <;> omega
  have h1 := hlo (rBucket c2h q1 q0)
  have hm : (rBucket c2h q1 q0).toNat % 2048 = (rBase c2h).toNat % 2048 := by
    have h := rBucket_toNat c2h q1 q0
    have := (rBase c2h).isLt
    cases q0 <;> cases q1 <;> simp at h <;> omega
  rw [fhi_bit11, fhi_bit12, fhi_hi6, hm] at h1
  exact h1

-- ============================================================================
-- SECTION 2: 9-gate `S2P_BLK (p, q, pq)` exact equivalence
-- ============================================================================

/-- The nine 2-input gates of `S2P_BLK`: `g0, o0, g1, o1, t1, t2, p, q, pq`. -/
def s2pBlk (a b c d : Bool) : Bool × Bool × Bool :=
  let g0 := a && b
  let o0 := a || b
  let g1 := c && d
  let o1 := c || d
  let t1 := o0 && o1
  let t2 := g0 || g1
  (t1 || t2, t1 && t2, t1 ^^ t2)

/-- **9-gate `S2P_BLK` exact equivalence**: with `S = a + b + c + d`,
`p = (S >= 2)`, `q = (S >= 3)`, `pq = (S == 2)`, for all 16 inputs. -/
theorem s2p_blk_exact (a b c d : Bool) :
    (s2pBlk a b c d).1 = decide (2 ≤ a.toNat + b.toNat + c.toNat + d.toNat) ∧
    (s2pBlk a b c d).2.1 = decide (3 ≤ a.toNat + b.toNat + c.toNat + d.toNat) ∧
    (s2pBlk a b c d).2.2 = decide (a.toNat + b.toNat + c.toNat + d.toNat = 2) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The earlier 10-op `S2P_BLK (p, q)` on `(d11, cds, ncu, sm11)`. -/
def s2pBlkOld10 (d11 cds ncu sm11 : Bool) : Bool × Bool :=
  let gd := d11 && cds
  let td := d11 ^^ cds
  let s3 := td ^^ ncu
  let c1 := gd || (td && ncu)
  (c1 || (s3 && sm11), c1 && (s3 || sm11))

/-- The 10-op `(p, q)` and the 9-gate `(p, q, pq)` agree on `(p, q)` for all 16 inputs. -/
theorem s2p_blk_old10_eq_new9 (a b c d : Bool) :
    s2pBlkOld10 a b c d = ((s2pBlk a b c d).1, (s2pBlk a b c d).2.1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- ============================================================================
-- SECTION 3: `top2 != 2` pre-Stage-2 filter gate
-- ============================================================================

/-- `top2 == 2` on the two top bits of `fib` is the two-gate `fib[31] & ~fib[30]`. -/
theorem top2_ne_two_gate (fib : BitVec 32) :
    (fib.extractLsb' 30 2 == 2#2) = (fib.getLsbD 31 && !fib.getLsbD 30) := by
  have h : ∀ t : BitVec 2, (t == 2#2) = (t.getLsbD 1 && !t.getLsbD 0) := by decide
  have := h (fib.extractLsb' 30 2)
  simpa [BitVec.getLsbD_extractLsb'] using this

/-- Hence the filter `top2 != 2` is `~(fib[31] & ~fib[30])`. -/
theorem top2_ne_two_filter (fib : BitVec 32) :
    (fib.extractLsb' 30 2 != 2#2) = !(fib.getLsbD 31 && !fib.getLsbD 30) := by
  have := top2_ne_two_gate fib
  simp only [bne, this]

-- ============================================================================
-- SECTION 4: 4-HI19 Stage-3 `w11[23:22]` law on `190324_W12_E18Z`
-- ============================================================================

def cA4 : BitVec 32 := 0x97141fe2#32
def cA5 : BitVec 32 := 0x1fea9e05#32
def cA6 : BitVec 32 := 0xd736b916#32
def cA7 : BitVec 32 := 0xf0b4f3e8#32
def cE8 : BitVec 32 := 0x93b081f8#32
def cE9 : BitVec 32 := 0xb2d3f140#32
def cE10 : BitVec 32 := 0x78c59f89#32
def cE11 : BitVec 32 := 0xd1bddb6a#32
def k10 : BitVec 32 := 0x243185be#32
def k11 : BitVec 32 := 0x550c7dc3#32
def dW11 : BitVec 32 := 0xebfbcaa8#32

/-- Engine constants `C_W11`, `E7_BASE`, `C_E6_BASE`, `s1e9`, `R2_MASK_R`, `R2_VAL_R`. -/
def cW11 : BitVec 32 := 0x22070dde#32
def e7Base : BitVec 32 := 0xb1df0836#32
def cE6Base : BitVec 32 := 0xb98c6c6c#32
def s1e9 : BitVec 32 := 0x4325b5e2#32
def r2Mask : BitVec 32 := 0x1117e040#32
def r2Val : BitVec 32 := 0x0112c040#32

/-- The literal engine constants are exactly the FIPS-derived expressions of the core front. -/
theorem stage3_consts_derived :
    cW11 = cE11 - cA7 - S1 cE10 - ch32 cE10 cE9 cE8 - k11 ∧
    e7Base = cA7 - S0 cA6 - maj32 cA6 cA5 cA4 ∧
    cE6Base = cA6 - S0 cA5 ∧ s1e9 = S1 cE9 := by
  decide +kernel

/-- Tier-1 `f11` difference set. -/
def tier1Delta (d : BitVec 32) : Bool :=
  d == 0x3ffe7cbf#32 || d == 0x3ffe7cc1#32 || d == 0x40017cbf#32 || d == 0x40017cc1#32 ||
  d == 0xbffe7cbf#32 || d == 0xbffe7cc1#32 || d == 0xc0017cbf#32 || d == 0xc0017cc1#32

def f11Tier1 (w : BitVec 32) : Bool := tier1Delta (s0 (w + dW11) - s0 w)

/-- `(e7 & R2_MASK_R) == R2_VAL_R` with `e7 = C_W11 - w11`. -/
def maskOk (w : BitVec 32) : Bool := ((cW11 - w) &&& r2Mask) == r2Val

/-- `kp = E10 - A6 - c6 - s1e9 - ch(E9,E8,e7) - K[10]`, `a3 = e7 - E7_BASE`, `c6 = C_E6_BASE - maj(A5,A4,a3)`. -/
def kpOf (e7 : BitVec 32) : BitVec 32 :=
  let a3 := e7 - e7Base
  let c6 := cE6Base - maj32 cA5 cA4 a3
  cE10 - cA6 - c6 - s1e9 - ch32 cE9 cE8 e7 - k10

/-- The 19-bit bucket index of `kp`: `(kp >> 11) & 0x7ffff`. -/
def hi19Of (kp : BitVec 32) : BitVec 32 := (kp >>> 11) &&& 0x7ffff#32

def inFourBuckets (hi : BitVec 32) : Bool :=
  hi == 0x001aa#32 || hi == 0x009aa#32 || hi == 0x011aa#32 || hi == 0x019aa#32

/-- The law: `wd22 = b22`, `wd23 = b22 ^ b23` (`b22, b23` = bits 22, 23 of `kp`), and the
bucket table `0x001aa -> (0,0)`, `0x009aa -> (1,1)`, `0x011aa -> (0,1)`, `0x019aa -> (1,0)`
for `(w11[22], w11[23])` (with `(b22, b23)` = `(0,0), (1,0), (0,1), (1,1)`). -/
def lawHolds (w kp : BitVec 32) : Bool :=
  let hi := hi19Of kp
  let b22 := kp.getLsbD 22
  let b23 := kp.getLsbD 23
  let w22 := w.getLsbD 22
  let w23 := w.getLsbD 23
  (w22 == b22) && (w23 == (b22 ^^ b23)) &&
  (if hi == 0x001aa#32 then !b22 && !b23 && !w22 && !w23
   else if hi == 0x009aa#32 then b22 && !b23 && w22 && w23
   else if hi == 0x011aa#32 then !b22 && b23 && !w22 && w23
   else if hi == 0x019aa#32 then b22 && b23 && w22 && !w23
   else false)

structure Tally where
  nMask : Nat
  nTier : Nat
  nB00 : Nat
  nB01 : Nat
  nB10 : Nat
  nB11 : Nat
  nViol : Nat
deriving DecidableEq, Repr

def Tally.add (x y : Tally) : Tally :=
  ⟨x.nMask + y.nMask, x.nTier + y.nTier, x.nB00 + y.nB00, x.nB01 + y.nB01, x.nB10 + y.nB10,
   x.nB11 + y.nB11, x.nViol + y.nViol⟩

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Per-point record: mask pass, Tier-1 pass, per-bucket membership, and law violation. -/
def leaf (w : BitVec 32) : Tally :=
  if maskOk w then
    if f11Tier1 w then
      let kp := kpOf (cW11 - w)
      let hi := hi19Of kp
      ⟨1, 1, b2n (hi == 0x001aa#32), b2n (hi == 0x009aa#32), b2n (hi == 0x011aa#32),
        b2n (hi == 0x019aa#32), b2n (inFourBuckets hi && !lawHolds w kp)⟩
    else ⟨1, 0, 0, 0, 0, 0, 0⟩
  else ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- The 13 affine basis vectors (reduced row-echelon, pivots 0,2,4,8,20,21,22,23,25,27,29,30,31). -/
def famVecs : List (BitVec 32) :=
  [0x00000001#32, 0x00000004#32, 0x00000010#32, 0x00000100#32, 0x00180002#32, 0x00200000#32,
   0x00400002#32, 0x00800000#32, 0x02000400#32, 0x08000000#32, 0x20000000#32, 0x40000000#32,
   0x80000000#32]
def famBase : BitVec 32 := 0x140c4400#32

/-- Affine span membership: `Fam vs w w'` iff `w'` is `w` xor'ed with a sub-list of `vs`. -/
inductive Fam : List (BitVec 32) → BitVec 32 → BitVec 32 → Prop
  | nil (w : BitVec 32) : Fam [] w w
  | skip (v : BitVec 32) (vs : List (BitVec 32)) (w w' : BitVec 32) :
      Fam vs w w' → Fam (v :: vs) w w'
  | take (v : BitVec 32) (vs : List (BitVec 32)) (w w' : BitVec 32) :
      Fam vs (w ^^^ v) w' → Fam (v :: vs) w w'

def famTally : List (BitVec 32) → BitVec 32 → Tally
  | [], w => leaf w
  | v :: vs, w => (famTally vs w).add (famTally vs (w ^^^ v))

/-- Exhaustive kernel evaluation of the 2^13 = 8192 family points: all 8192 pass the `r2` mask,
all 8192 pass Tier-1, the four buckets hold 512, 1024, 1024, 1024 of them
(`0x001aa`, `0x009aa`, `0x011aa`, `0x019aa`), and the law has 0 violations. -/
theorem fam_tally :
    famTally famVecs famBase = ⟨8192, 8192, 512, 1024, 1024, 1024, 0⟩ := by
  decide +kernel

theorem famTally_viol_zero :
    ∀ (vs : List (BitVec 32)) (w w' : BitVec 32), Fam vs w w' →
      (famTally vs w).nViol = 0 → (leaf w').nViol = 0 := by
  intro vs w w' h
  induction h with
  | nil w => intro hv; simpa [famTally] using hv
  | skip v vs w w' _ ih =>
    intro hv
    apply ih
    simp only [famTally, Tally.add] at hv
    omega
  | take v vs w w' _ ih =>
    intro hv
    apply ih
    simp only [famTally, Tally.add] at hv
    omega

theorem leaf_viol_zero_law (w : BitVec 32) (hm : maskOk w = true) (ht : f11Tier1 w = true)
    (hb : inFourBuckets (hi19Of (kpOf (cW11 - w))) = true) (h : (leaf w).nViol = 0) :
    lawHolds w (kpOf (cW11 - w)) = true := by
  simp only [leaf, hm, ht, ite_true, b2n, hb, Bool.true_and] at h
  revert h
  generalize lawHolds w (kpOf (cW11 - w)) = l
  cases l <;> simp

/-- **4-HI19 Stage-3 `w11[23:22]` law.**  For every `w11` of the engine's 8192-point Tier-1 family
(`Fam famVecs famBase`) that passes the `r2` mask and the Tier-1 filter and whose `kp` lies in one of
the buckets `{0x001aa, 0x009aa, 0x011aa, 0x019aa}`: `w11[22] = b22` and `w11[23] = b22 ^ b23`, and
the per-bucket table `0x001aa -> (0,0)`, `0x009aa -> (1,1)`, `0x011aa -> (0,1)`, `0x019aa -> (1,0)`
holds, where `b22, b23` are bits 22, 23 of `kp` (= bits 11, 12 of the bucket index). -/
theorem stage3_w11_bit22_23_law (w : BitVec 32) (hF : Fam famVecs famBase w)
    (hm : maskOk w = true) (ht : f11Tier1 w = true)
    (hb : inFourBuckets (hi19Of (kpOf (cW11 - w))) = true) :
    lawHolds w (kpOf (cW11 - w)) = true :=
  leaf_viol_zero_law w hm ht hb (famTally_viol_zero famVecs famBase w hF (by rw [fam_tally]))

/-- Unpacked form of the law for the four buckets. -/
theorem stage3_w11_law_explicit (w : BitVec 32) (hF : Fam famVecs famBase w)
    (hm : maskOk w = true) (ht : f11Tier1 w = true)
    (hb : inFourBuckets (hi19Of (kpOf (cW11 - w))) = true) :
    w.getLsbD 22 = (kpOf (cW11 - w)).getLsbD 22 ∧
    w.getLsbD 23 = ((kpOf (cW11 - w)).getLsbD 22 ^^ (kpOf (cW11 - w)).getLsbD 23) := by
  have h := stage3_w11_bit22_23_law w hF hm ht hb
  unfold lawHolds at h
  generalize kpOf (cW11 - w) = kp at *
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2⟩

-- ============================================================================
-- SECTION 5: Truncated empirical-Bernstein monotonicity and sum-of-squares parity
-- ============================================================================

/-- `∑ min(X_i, b)` over a finite sequence of naturals. -/
def truncSum (b : Nat) (xs : List Nat) : Nat := (xs.map (fun x => min x b)).sum

/-- `∑ X_i^2` over a finite sequence of naturals. -/
def sqSum (xs : List Nat) : Nat := (xs.map (fun x => x ^ 2)).sum

/-- **Truncation monotonicity**: `∑ min(X_i, b) ≤ ∑ X_i`. -/
theorem truncSum_le_sum (b : Nat) (xs : List Nat) : truncSum b xs ≤ xs.sum := by
  induction xs with
  | nil => simp [truncSum]
  | cons x xs ih =>
    simp only [truncSum, List.map_cons, List.sum_cons] at ih ⊢
    have := Nat.min_le_left x b
    omega

/-- Truncation never exceeds `n · b`: `∑ min(X_i, b) ≤ n · b`. -/
theorem truncSum_le_len_mul (b : Nat) (xs : List Nat) : truncSum b xs ≤ xs.length * b := by
  induction xs with
  | nil => simp [truncSum]
  | cons x xs ih =>
    simp only [truncSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := Nat.min_le_right x b
    rw [Nat.succ_mul]
    omega

/-- If every `X_i ≤ b`, truncation is the identity on the sum. -/
theorem truncSum_eq_sum_of_le (b : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x ≤ b) :
    truncSum b xs = xs.sum := by
  induction xs with
  | nil => simp [truncSum]
  | cons x xs ih =>
    simp only [truncSum, List.map_cons, List.sum_cons] at ih ⊢
    have hx : x ≤ b := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y ≤ b := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [Nat.min_eq_left hx]
    have := ih hxs
    omega

theorem sq_mod_two (x : Nat) : x ^ 2 % 2 = x % 2 := by
  rw [Nat.pow_two, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]

/-- **Sum-of-squares parity**: `(∑ X_i^2) % 2 = (∑ X_i) % 2`. -/
theorem sumSq_mod_two (xs : List Nat) : sqSum xs % 2 = xs.sum % 2 := by
  induction xs with
  | nil => simp [sqSum]
  | cons x xs ih =>
    simp only [sqSum, List.map_cons, List.sum_cons] at ih ⊢
    have := sq_mod_two x
    omega

/-- Equivalent form used by the integer checker: `Q ≡ T (mod 2)` so `Q` has the parity of `T`. -/
theorem sumSq_parity_eq (xs : List Nat) : sqSum xs % 2 = xs.sum % 2 := sumSq_mod_two xs

/-- Parity also holds for the truncated sequence `Y_i = min(X_i, b)`. -/
theorem truncated_sumSq_mod_two (b : Nat) (xs : List Nat) :
    sqSum (xs.map (fun x => min x b)) % 2 = truncSum b xs % 2 := by
  have := sumSq_mod_two (xs.map (fun x => min x b))
  simpa [truncSum] using this

-- ============================================================================
-- Pure-kernel axiom audit: EVERY theorem/lemma above
-- ============================================================================

#print axioms rBucket_def
#print axioms hiOff_values
#print axioms borrow13_gate_form
#print axioms br13_gate_eq
#print axioms br13_case_table
#print axioms rBucket_toNat
#print axioms getLsbD_div
#print axioms getLsbD_eq_of_mod
#print axioms fhi_low_bits
#print axioms fhi_bit11
#print axioms fhi_bit12
#print axioms br13_eq_borrow
#print axioms fhi_hi6
#print axioms fhi1213_fusion
#print axioms fhi_low_bits_bucket_invariant
#print axioms fhi_q0_determined
#print axioms fhi_q1_determined
#print axioms fhi1213_reassemble
#print axioms s2p_blk_exact
#print axioms s2p_blk_old10_eq_new9
#print axioms top2_ne_two_gate
#print axioms top2_ne_two_filter
#print axioms stage3_consts_derived
#print axioms fam_tally
#print axioms famTally_viol_zero
#print axioms leaf_viol_zero_law
#print axioms stage3_w11_bit22_23_law
#print axioms stage3_w11_law_explicit
#print axioms truncSum_le_sum
#print axioms truncSum_le_len_mul
#print axioms truncSum_eq_sum_of_le
#print axioms sq_mod_two
#print axioms sumSq_mod_two
#print axioms sumSq_parity_eq
#print axioms truncated_sumSq_mod_two

end Sha256R39B31V70Proofs
