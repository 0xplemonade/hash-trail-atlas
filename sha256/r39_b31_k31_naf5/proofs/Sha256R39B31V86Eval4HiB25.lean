set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Sha256R39B31V86Eval4HiB25 — `eval_4hi_b25 ≡ eval_4hi_b24` and the `W[11]` class algebra of Double-Claw `v8.6`

Pure-kernel Lean 4 (core only: no imports, no `Mathlib`; no `sorry`, no `native_decide`, no `bv_decide`, no
custom axioms).  Backs the live Yukon Double-Claw `v8.6` submission (`83.079912798927 g`, submission
`adf463d1-c4af-4746-96d3-79db13648ff7`).

Attribution: the `K_31-NAF5` schedules are Dariia Porechna's (`@dariolina`, valid Yukon submission
`ef0e26f8-c821-488c-9326-8eaf0b223028`); credit also to Lamb (`@lamb356`), Devon Jonte, Li et al.
(`ePrint 2026/1120`) and CyberAxe (`@Jbenisek`) for the lines of work this engine builds on.

Source modelled (`v86_e8_009a9_all32k_engine.c` and `v86_core_cfg.h`): `FIN_B25_STAGE`, `S2_*_E25*`,
`S2_SLICE_B25_CHK`, `RUN_S2_FIN_U`, `EVAL_4HI_SLICE_B10`, `EVAL_4HI_STREAM`.  There is no C function literally named
`eval_4hi_b25` / `eval_4hi_b24`; they are the two settings of the compile-time switch `V86_USE_B25`.  The only
code difference is *where* the `bd25` kill term (`E25`-error vs `m14`/`br14`) is applied: byte-wise inside
`RUN_S2_FIN_U` (billed by an `LFSR5` `FINB25` cap) for `V86_USE_B25 = 0`, and inside the 48-lane vector, OR-ed
into `_bd_sh` / `_bd_sp` before `_surv = ~_bd`, for `V86_USE_B25 = 1`.

**Part A** (`b25_eq_b24_sh`, `b25_eq_b24_sp`, `b25_eq_b24_u48`): for EVERY lane width `n` (`BitVec n`; the C
code uses `n = 48`), moving the `bd25` kill term into the 48-lane vector before `_surv = ~_bd` (build
`V86_USE_B25 = 1`, `eval_4hi_b25`) hands the sparse u8 finisher exactly the same survivor vector as the
byte-wise `FIN_B25_STAGE` of the `V86_USE_B25 = 0` build (`eval_4hi_b24`); `mutation_missing_mb14_fold` shows
that the statement is not vacuous.

**Part B** (the `W[11]` / `(T1, C1, C2, C0)` class algebra of `E8-SUPER #2`): all `2^16 = 65,536` candidate
`W[11]` values (fixed bits `0x14044000`, 16 varying bits `0xeaf80517`) are scanned by the kernel itself
(`scan_total`, plain `decide +kernel`; the former compiler-trusting scan is gone).  Exactly `32,768` of them
lie in the `4-HI19 x {0x6e1, 0x7e1}` cluster and split into the four classes `T1`, `C1`, `C2`, `C0` of exactly
`8,192` each (nothing lands in the other four patterns); on every candidate `W + DM11 = W ^ 0x14044aa8`
(zero carry, also proved for ALL 32-bit words with `w & 0x14044aa8 = 0x14044000` in `zero_carry`); every
cluster item satisfies the `kp`-bit formula; each class has exactly its two `d = s0(W + DM11) - s0(W)` values.

*Scope of the Row-26 class weights.*  The weights `75 : 43 : 34 : 34` of the four classes are the exact
`P(Row 26)` counts out of `32,768` of the carry analysis `P_{W24}[ s1(W24 + 0x06020000) - s1(W24) = -d ]`; they
are NOT re-derived in this module (that is a count over `2^32` values of `W24`, not a kernel-sized scan).
What is proved here are the facts that feed them: the exact `d` values of each class (`class_d_table`,
`scan_stats`) and the closed form `(y ^ M) - y = M - 2 (y & M)` (`xor_sub_closed_form`) that reduces the
`W24` condition to `(y & M) = (M - T) / 2`.
-/

namespace Sha256R39B31V86Eval4HiB25

abbrev V := BitVec

def ones (n : Nat) (b : Bool) : BitVec n := if b then BitVec.allOnes n else 0#n
def cnot {n} (c : Bool) (x : BitVec n) : BitVec n := if c then ~~~x else x   -- CNOT_0/CNOT_1

/-- all slice-level inputs that the b24 finisher and the b25 vector code both read. -/
structure Slice (n : Nat) where
  e25base0 : BitVec n  -- S2Z_e25_base0
  t21 : BitVec n
  P21 : BitVec n
  pu24 : BitVec n      -- S2Z_pu24_{B7}{S}
  u22sh : BitVec n     -- _u22_sh
  u22spa : BitVec n    -- _u22_sp_a  (B10=0 value; the B10=1 slice uses its complement)
  z17sh : BitVec n
  z17sp : BitVec n
  x24sh : BitVec n     -- _X24_sh
  x24sp : BitVec n
  u23sh : BitVec n
  u23sp : BitVec n
  m13sh : BitVec n
  m13sp : BitVec n
  br13sh : BitVec n
  br13sp : BitVec n
  b3 : Bool
  b7 : Bool
  b10 : Bool
  b13 : Bool
  b14 : Bool

variable {n : Nat}

/-! ### b25: vector code (S2_PASS_E25_B / S2_STREAM_E25 / S2_SLICE_B25_CHK) -/
/-- `S2_PASS_E25_B(B7)` = `CNOT(B7, e25_base0 ^ mb14)` (b25 build only) -/
def e25b25 (s : Slice n) : BitVec n := cnot s.b7 (s.e25base0 ^^^ ones n s.b14)
def e25_0 (s : Slice n) : BitVec n := e25b25 s ^^^ s.t21
def e25_1 (s : Slice n) : BitVec n := ~~~(e25_0 s ^^^ s.P21)           -- u48_xn
def e25sh (s : Slice n) : BitVec n := (if s.b3 then e25_1 s else e25_0 s) ^^^ s.u22sh
def e25spa (s : Slice n) : BitVec n := (if s.b3 then e25_0 s else e25_1 s) ^^^ s.u22spa
/-- `E25_SP_V` passed to EVAL_4HI_SLICE_B10: plain for B10=0, `u48_n(..)` for B10=1 -/
def E25SP (s : Slice n) : BitVec n := e25spa s ^^^ ones n s.b10
/-- `U22_SP_V` -/
def U22SP (s : Slice n) : BitVec n := s.u22spa ^^^ ones n s.b10

def bd25_sh (s : Slice n) : BitVec n :=
  let u24 := s.pu24 ^^^ s.z17sh                         -- _u24_sh
  let er24 := s.x24sh ^^^ s.u23sh                        -- _er24_sh
  let br14 := ones n (!s.b13) &&& s.br13sh               -- _br14_sh = nmb13 & _br13_sh
  (e25sh s ^^^ br14) ^^^ ((u24 ^^^ s.m13sh) &&& ~~~er24)
def bd25_sp (s : Slice n) : BitVec n :=
  let u24 := s.pu24 ^^^ s.z17sp
  let er24 := s.x24sp ^^^ s.u23sp
  let br14 := ones n (!s.b13) &&& s.br13sp
  (E25SP s ^^^ br14) ^^^ ((u24 ^^^ s.m13sp) &&& ~~~er24)

/-! ### b24: byte-wise finisher (FIN_E25 / FIN_B25_STAGE), lane with slice index `U` -/
def finE25 (U : Bool) (eb t21 P21 : BitVec n) : BitVec n :=
  if U then ~~~((eb ^^^ t21) ^^^ P21) else eb ^^^ t21      -- FIN_E25_1 = xn8(x8(EB,T21),P21)

/-- `_bd25` computed in `FIN_B25_STAGE()` for the lane whose `u14 = U`.
    The drain call passes lane `U` the `sh` vectors iff `U == B3` (CSEL(B3, SP, SH) for U=0,
    CSEL(B3, SH, SP) for U=1) and the sp-lane U22 is `U22_SP_V`. -/
def fin_bd25 (s : Slice n) (U : Bool) : BitVec n :=
  let isSh := (U == s.b3)
  let u22 := if isSh then s.u22sh else U22SP s
  let u23 := if isSh then s.u23sh else s.u23sp
  let z17 := if isSh then s.z17sh else s.z17sp
  let x24 := if isSh then s.x24sh else s.x24sp
  let m13 := if isSh then s.m13sh else s.m13sp
  let br13 := if isSh then s.br13sh else s.br13sp
  let e25b := cnot s.b7 s.e25base0                         -- CNOT(B7, S2Z_e25_base0) (finisher arg)
  let b_e25 := finE25 U e25b s.t21 s.P21
  let b_u24 := s.pu24 ^^^ z17
  let b_br14 := ones n (!s.b13) &&& br13
  let b_m14 := ones n s.b14 ^^^ b_br14
  let b_er24 := x24 ^^^ u23
  let er25n24 := (b_e25 ^^^ u22) ^^^ b_m14
  er25n24 ^^^ ((b_u24 ^^^ m13) &&& ~~~b_er24)

/-! ### Lane-level (Bool) core identities, decided by the kernel -/
def lane_sh (e b7 b14 t P b3 u22 pu24 z17 x24 u23 m13 br13 b13 : Bool) : Bool × Bool :=
  let eb' := xor (if b7 then !(xor e b14) else xor e b14) t
  let e0 := eb'
  let e1 := !(xor e0 P)
  let es := xor (if b3 then e1 else e0) u22
  let br14 := (!b13) && br13
  let v := xor (xor es br14) (xor (xor pu24 z17) m13 && !(xor x24 u23))
  -- finisher with U := b3 (sh lane)
  let ebf := if b7 then !e else e
  let fe := if b3 then !(xor (xor ebf t) P) else xor ebf t
  let m14 := xor b14 br14
  let f := xor (xor (xor fe u22) m14) (xor (xor pu24 z17) m13 && !(xor x24 u23))
  (v, f)

theorem lane_sh_eq : ∀ e b7 b14 t P b3 u22 pu24 z17 x24 u23 m13 br13 b13 : Bool,
    (lane_sh e b7 b14 t P b3 u22 pu24 z17 x24 u23 m13 br13 b13).1 =
    (lane_sh e b7 b14 t P b3 u22 pu24 z17 x24 u23 m13 br13 b13).2 := by
  decide +kernel

def lane_sp (e b7 b14 t P b3 b10 u22a pu24 z17 x24 u23 m13 br13 b13 : Bool) : Bool × Bool :=
  let eb' := xor (if b7 then !(xor e b14) else xor e b14) t
  let e0 := eb'
  let e1 := !(xor e0 P)
  let esa := xor (if b3 then e0 else e1) u22a
  let es := xor esa b10
  let br14 := (!b13) && br13
  let v := xor (xor es br14) (xor (xor pu24 z17) m13 && !(xor x24 u23))
  -- finisher with U := !b3 (sp lane); u22 := u22a ^ b10
  let U := !b3
  let ebf := if b7 then !e else e
  let fe := if U then !(xor (xor ebf t) P) else xor ebf t
  let m14 := xor b14 br14
  let f := xor (xor (xor fe (xor u22a b10)) m14) (xor (xor pu24 z17) m13 && !(xor x24 u23))
  (v, f)

theorem lane_sp_eq : ∀ e b7 b14 t P b3 b10 u22a pu24 z17 x24 u23 m13 br13 b13 : Bool,
    (lane_sp e b7 b14 t P b3 b10 u22a pu24 z17 x24 u23 m13 br13 b13).1 =
    (lane_sp e b7 b14 t P b3 b10 u22a pu24 z17 x24 u23 m13 br13 b13).2 := by
  decide +kernel

/-! ### Lifting to full-width vectors (any `n`, in particular C's n = 48): pure bitwise ⇒ lane-wise.
    The same tactic script proves both lanes; the Bool cases are closed by `simp` + the kernel-decided
    lane lemmas above serve as the independent finite cross-check. -/
theorem bd25_sh_eq (s : Slice n) : bd25_sh s = fin_bd25 s s.b3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bd25_sh, fin_bd25, e25sh, e25b25, e25_0, e25_1, finE25, cnot, ones, U22SP,
    BEq.rfl, ite_true]
  cases s.b3 <;> cases s.b7 <;> cases s.b14 <;> cases s.b13 <;>
    simp [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      BitVec.getLsbD_allOnes]

theorem bd25_sp_eq (s : Slice n) : bd25_sp s = fin_bd25 s (!s.b3) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bd25_sp, fin_bd25, E25SP, e25spa, e25b25, e25_0, e25_1, finE25, cnot, ones, U22SP]
  cases h3 : s.b3 <;> cases s.b7 <;> cases s.b14 <;> cases s.b13 <;> cases s.b10 <;>
    simp [h3, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      BitVec.getLsbD_allOnes]

/-- The other (non-bd25) kill terms `bdO` (bd18 | bd14 | X24-term ...) are identical in b24 and b25. -/
def surv25_sh (s : Slice n) (bdO : BitVec n) : BitVec n := ~~~(bdO ||| bd25_sh s)
def surv25_sp (s : Slice n) (bdO : BitVec n) : BitVec n := ~~~(bdO ||| bd25_sp s)
/-- b24: `sv = survivors-without-bd25`, then `sv &= ~bd25` in `FIN_B25_STAGE` -/
def surv24 (s : Slice n) (U : Bool) (bdO : BitVec n) : BitVec n := (~~~bdO) &&& ~~~(fin_bd25 s U)

/-- **MAIN THEOREM A** (`eval_4hi_b25 ≡ eval_4hi_b24`): for EVERY slice input, every lane width,
    both lanes (`sh`, `sp`): the survivor vector handed to the sparse u8 finisher is bit-identical. -/
theorem b25_eq_b24_sh (s : Slice n) (bdO : BitVec n) : surv25_sh s bdO = surv24 s s.b3 bdO := by
  unfold surv25_sh surv24
  rw [bd25_sh_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi]
theorem b25_eq_b24_sp (s : Slice n) (bdO : BitVec n) : surv25_sp s bdO = surv24 s (!s.b3) bdO := by
  unfold surv25_sp surv24
  rw [bd25_sp_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi]

/-- specialisation to the C width (u48 = u32 + u16 lanes). -/
theorem b25_eq_b24_u48 (s : Slice 48) (bdO : BitVec 48) :
    surv25_sh s bdO = surv24 s s.b3 bdO ∧ surv25_sp s bdO = surv24 s (!s.b3) bdO :=
  ⟨b25_eq_b24_sh s bdO, b25_eq_b24_sp s bdO⟩

/-! ### Mutation tests: the equivalence is NOT vacuous — it needs the `^ mb14` fold in
    `S2_DECL_E25_BASE`. Dropping it (i.e. if the b25 build passed `e25_base0` instead of
    `e25_base0 ^ mb14`) is a genuine counterexample (b14 = true). -/
def e25sh_noFold (s : Slice n) : BitVec n :=
  (if s.b3 then ~~~((cnot s.b7 s.e25base0 ^^^ s.t21) ^^^ s.P21) else (cnot s.b7 s.e25base0 ^^^ s.t21)) ^^^ s.u22sh

theorem mutation_missing_mb14_fold :
    ∃ s : Slice 1, ∃ i : Nat, i < 1 ∧
      ((e25sh_noFold s ^^^ (ones 1 (!s.b13) &&& s.br13sh)) ^^^ ((( s.pu24 ^^^ s.z17sh) ^^^ s.m13sh) &&& ~~~(s.x24sh ^^^ s.u23sh))).getLsbD i
        ≠ (fin_bd25 s s.b3).getLsbD i := by
  refine ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, false, false, true⟩, 0, by decide, ?_⟩
  decide

/-! ## §B  The `W[11]` / `(T1, C1, C2, C0)` class algebra of `v8.6` (kernel-checked, Nat arithmetic mod `2^32`)

Constants verbatim from `v86_core_cfg.h`; the derived constants follow `v86_startup_init` and the
`track4g` stage-3 algebra of the `E8-SUPER #2` all-32k lab. -/

def M32 : Nat := 2^32
def sub32 (a b : Nat) : Nat := (a % M32 + M32 - b % M32) % M32
def rr (x n : Nat) : Nat := ((x >>> n) ||| (x <<< (32 - n))) % M32
def S0 (x : Nat) : Nat := rr x 2 ^^^ rr x 13 ^^^ rr x 22
def S1 (x : Nat) : Nat := rr x 6 ^^^ rr x 11 ^^^ rr x 25
def sg0 (x : Nat) : Nat := rr x 7 ^^^ rr x 18 ^^^ (x >>> 3)
def sg1 (x : Nat) : Nat := rr x 17 ^^^ rr x 19 ^^^ (x >>> 10)
def ch (e f g : Nat) : Nat := (e &&& f) ^^^ ((M32 - 1 - e) &&& g)
def maj (a b c : Nat) : Nat := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def A4 : Nat := 0xd614219a
def A5 : Nat := 0x1fea9e05
def A6 : Nat := 0xd736b916
def A7 : Nat := 0xf0b4f3e8
def E8 : Nat := 0xd2b083b0
def E9 : Nat := 0xb2d3f140
def E10 : Nat := 0x78c59f89
def E11 : Nat := 0xd1bddb6a
/-- `V86_DM11` as shipped in `v86_core_cfg.h` -/
def DM11 : Nat := 0xebfbcaa8
/-- the `E_GRAND` / `K_31-NAF5` differential, a different constant from `DM11` -/
def DM11_task : Nat := 0x0c044558

def E7BASE : Nat := sub32 (sub32 A7 (S0 A6)) (maj A6 A5 A4)
def CE6BASE : Nat := sub32 A6 (S0 A5)
def CW11 : Nat := sub32 (sub32 (sub32 (sub32 E11 A7) (S1 E10)) (ch E10 E9 E8)) 0x550c7dc3
def CA3BASE : Nat := sub32 CW11 E7BASE
def CKPBASE : Nat := sub32 (sub32 (sub32 E10 A6) (S1 E9)) 0x243185be

/-- The derived constants as plain literals (the scan below uses the literals; these theorems tie them
    to the defining expressions). -/
theorem derived_constants :
    E7BASE = 0x71deee26 ∧ CE6BASE = 0xb98c6c6c ∧ CW11 = 0x23070e1e ∧ CA3BASE = 0xb1281ff8 ∧
    CKPBASE = 0x3a37aad3 := by decide +kernel

/-- the 16 varying bit positions `0xeaf80517` -/
def varBits : List Nat := [0, 1, 2, 4, 8, 10, 19, 20, 21, 22, 23, 25, 27, 29, 30, 31]

def bitOf (x i : Nat) : Nat := (x >>> i) &&& 1

/-- Scatter the 16 index bits to the positions of `varBits`. -/
def scatter (idx : Nat) : Nat :=
  (bitOf idx 0 <<< 0) ||| (bitOf idx 1 <<< 1) ||| (bitOf idx 2 <<< 2) ||| (bitOf idx 3 <<< 4) |||
  (bitOf idx 4 <<< 8) ||| (bitOf idx 5 <<< 10) ||| (bitOf idx 6 <<< 19) ||| (bitOf idx 7 <<< 20) |||
  (bitOf idx 8 <<< 21) ||| (bitOf idx 9 <<< 22) ||| (bitOf idx 10 <<< 23) ||| (bitOf idx 11 <<< 25) |||
  (bitOf idx 12 <<< 27) ||| (bitOf idx 13 <<< 29) ||| (bitOf idx 14 <<< 30) ||| (bitOf idx 15 <<< 31)

/-- Inverse of `scatter` on the support `0xeaf80517`. -/
def gather (w : Nat) : Nat :=
  (bitOf w 0 <<< 0) ||| (bitOf w 1 <<< 1) ||| (bitOf w 2 <<< 2) ||| (bitOf w 4 <<< 3) |||
  (bitOf w 8 <<< 4) ||| (bitOf w 10 <<< 5) ||| (bitOf w 19 <<< 6) ||| (bitOf w 20 <<< 7) |||
  (bitOf w 21 <<< 8) ||| (bitOf w 22 <<< 9) ||| (bitOf w 23 <<< 10) ||| (bitOf w 25 <<< 11) |||
  (bitOf w 27 <<< 12) ||| (bitOf w 29 <<< 13) ||| (bitOf w 30 <<< 14) ||| (bitOf w 31 <<< 15)

def w11Of (idx : Nat) : Nat := 0x14044000 ||| scatter idx

theorem varMask : varBits.foldl (fun acc p => acc ||| (1 <<< p)) 0 = 0xeaf80517 := by decide +kernel
/-- `scatter` puts index bit `k` at position `varBits[k]`. -/
theorem scatter_positions : ∀ k, k < 16 → scatter (1 <<< k) = 1 <<< varBits.getD k 0 := by decide +kernel

theorem DM11_vs_task : DM11 ≠ DM11_task ∧ DM11 + 0x14043558 = M32 := by decide +kernel
/-- the two constants are different differentials: `DM11` acts as XOR with `0x14044aa8` on the
    zero-carry class, the `E_GRAND` / `K_31-NAF5` constant `0x0c044558 = bits {3,4,6,8,10,14,18,26,27}`
    is a different differential. -/
theorem DM11_task_bits : DM11_task = 0x8 + 0x10 + 0x40 + 0x100 + 0x400 + 0x4000 + 0x40000 + 0x4000000 + 0x8000000 := by
  decide +kernel

/-- Per-candidate violation count (0 = fine): `scatter` is a left-inverse-checked embedding into the support
    `0xeaf80517`, and `w & 0x14044aa8 = 0x14044000` (the zero-carry hypothesis of `zero_carry`). -/
def embedBad (idx : Nat) : Nat :=
  if gather (scatter idx) == idx && (scatter idx &&& 0x1507fae8) == 0 &&
      (w11Of idx &&& 0x14044aa8) == 0x14044000 then 0 else 1

def embedChunk (i : Nat) : Nat := (List.range 256).foldl (fun a j => a + embedBad (i * 256 + j)) 0
def embedAll : Nat := (List.range 256).foldl (fun a i => a + embedChunk i) 0

private theorem bitOf_testBit (x i j : Nat) :
    (bitOf x i).testBit j = if j == 0 then x.testBit i else false := by
  unfold bitOf
  cases j with
  | zero => simp [Nat.testBit_and, Nat.testBit_shiftRight]
  | succ j' =>
    rw [Nat.testBit_and,
        show (1 : Nat).testBit (j' + 1) = false by
          rw [Nat.testBit_lt_two_pow]
          calc (1 : Nat) < 2 ^ 1 := by decide
            _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by decide) (by omega),
        Bool.and_false]
    rfl

private theorem bitOf_shift_testBit (x i s p : Nat) :
    (bitOf x i <<< s).testBit p = if p == s then x.testBit i else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases hlt : p < s
  · have hne : (p == s) = false := beq_false_of_ne (by omega)
    have hns : ¬(s ≤ p) := by omega
    simp [hlt, hns, hne]
  · simp only [show ¬(p < s) from hlt, ↓reduceIte, decide_eq_true (by omega : s ≤ p),
               Bool.true_and, bitOf_testBit]
    by_cases heq : p = s
    · subst heq; simp
    · have hne : (p - s == 0) = false := beq_false_of_ne (by omega)
      have hne2 : (p == s) = false := beq_false_of_ne heq
      simp [hne, hne2]

private theorem scatter_testBit (idx p : Nat) :
    (scatter idx).testBit p =
      if p = 0 then idx.testBit 0
      else if p = 1 then idx.testBit 1
      else if p = 2 then idx.testBit 2
      else if p = 4 then idx.testBit 3
      else if p = 8 then idx.testBit 4
      else if p = 10 then idx.testBit 5
      else if p = 19 then idx.testBit 6
      else if p = 20 then idx.testBit 7
      else if p = 21 then idx.testBit 8
      else if p = 22 then idx.testBit 9
      else if p = 23 then idx.testBit 10
      else if p = 25 then idx.testBit 11
      else if p = 27 then idx.testBit 12
      else if p = 29 then idx.testBit 13
      else if p = 30 then idx.testBit 14
      else if p = 31 then idx.testBit 15
      else false := by
  simp only [scatter, Nat.testBit_or, bitOf_shift_testBit]
  by_cases h : p < 32
  · rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
                 p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨
                 p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨
                 p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨ p = 31 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
           rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp
  · have hne : ∀ s, s < 32 → (p == s) = false ∧ p ≠ s := fun s hs =>
      ⟨beq_false_of_ne (by omega), by omega⟩
    simp [(hne 0 (by omega)).1, (hne 1 (by omega)).1, (hne 2 (by omega)).1,
          (hne 4 (by omega)).1, (hne 8 (by omega)).1, (hne 10 (by omega)).1,
          (hne 19 (by omega)).1, (hne 20 (by omega)).1, (hne 21 (by omega)).1,
          (hne 22 (by omega)).1, (hne 23 (by omega)).1, (hne 25 (by omega)).1,
          (hne 27 (by omega)).1, (hne 29 (by omega)).1, (hne 30 (by omega)).1,
          (hne 31 (by omega)).1,
          (hne 0 (by omega)).2, (hne 1 (by omega)).2, (hne 2 (by omega)).2,
          (hne 4 (by omega)).2, (hne 8 (by omega)).2, (hne 10 (by omega)).2,
          (hne 19 (by omega)).2, (hne 20 (by omega)).2, (hne 21 (by omega)).2,
          (hne 22 (by omega)).2, (hne 23 (by omega)).2, (hne 25 (by omega)).2,
          (hne 27 (by omega)).2, (hne 29 (by omega)).2, (hne 30 (by omega)).2,
          (hne 31 (by omega)).2]

private theorem gather_testBit (w p : Nat) :
    (gather w).testBit p =
      if p = 0 then w.testBit 0
      else if p = 1 then w.testBit 1
      else if p = 2 then w.testBit 2
      else if p = 3 then w.testBit 4
      else if p = 4 then w.testBit 8
      else if p = 5 then w.testBit 10
      else if p = 6 then w.testBit 19
      else if p = 7 then w.testBit 20
      else if p = 8 then w.testBit 21
      else if p = 9 then w.testBit 22
      else if p = 10 then w.testBit 23
      else if p = 11 then w.testBit 25
      else if p = 12 then w.testBit 27
      else if p = 13 then w.testBit 29
      else if p = 14 then w.testBit 30
      else if p = 15 then w.testBit 31
      else false := by
  simp only [gather, Nat.testBit_or, bitOf_shift_testBit]
  by_cases h : p < 16
  · rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
                 p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp
  · have hne : ∀ s, s < 16 → (p == s) = false ∧ p ≠ s := fun s hs =>
      ⟨beq_false_of_ne (by omega), by omega⟩
    simp [(hne 0 (by omega)).1, (hne 1 (by omega)).1, (hne 2 (by omega)).1,
          (hne 3 (by omega)).1, (hne 4 (by omega)).1, (hne 5 (by omega)).1,
          (hne 6 (by omega)).1, (hne 7 (by omega)).1, (hne 8 (by omega)).1,
          (hne 9 (by omega)).1, (hne 10 (by omega)).1, (hne 11 (by omega)).1,
          (hne 12 (by omega)).1, (hne 13 (by omega)).1, (hne 14 (by omega)).1,
          (hne 15 (by omega)).1,
          (hne 0 (by omega)).2, (hne 1 (by omega)).2, (hne 2 (by omega)).2,
          (hne 3 (by omega)).2, (hne 4 (by omega)).2, (hne 5 (by omega)).2,
          (hne 6 (by omega)).2, (hne 7 (by omega)).2, (hne 8 (by omega)).2,
          (hne 9 (by omega)).2, (hne 10 (by omega)).2, (hne 11 (by omega)).2,
          (hne 12 (by omega)).2, (hne 13 (by omega)).2, (hne 14 (by omega)).2,
          (hne 15 (by omega)).2]

private theorem gather_scatter_eq (idx : Nat) (h : idx < 65536) : gather (scatter idx) = idx := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [gather_testBit]
  by_cases hp : p < 16
  · rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
                 p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (simp only [scatter_testBit]; simp)
  · have hlt : idx < 2 ^ p :=
      Nat.lt_of_lt_of_le (by omega : idx < 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [show p ≠ 0 by omega, show p ≠ 1 by omega, show p ≠ 2 by omega, show p ≠ 3 by omega,
          show p ≠ 4 by omega, show p ≠ 5 by omega, show p ≠ 6 by omega, show p ≠ 7 by omega,
          show p ≠ 8 by omega, show p ≠ 9 by omega, show p ≠ 10 by omega, show p ≠ 11 by omega,
          show p ≠ 12 by omega, show p ≠ 13 by omega, show p ≠ 14 by omega, show p ≠ 15 by omega,
          Nat.testBit_lt_two_pow hlt]

private theorem scatter_disj_mask (idx : Nat) : scatter idx &&& 0x1507fae8 = 0 := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases h : p < 32
  · rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
                 p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨
                 p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨
                 p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨ p = 31 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
           rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (rw [scatter_testBit]; simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.false_and] <;>
       (first | rfl | (rw [show (0x1507fae8 : Nat).testBit _ = false by decide, Bool.and_false])))
  · have hlt : (0x1507fae8 : Nat) < 2 ^ p :=
      Nat.lt_of_lt_of_le (by decide : 0x1507fae8 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

private theorem w11Of_mask_eq (idx : Nat) : w11Of idx &&& 0x14044aa8 = 0x14044000 := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [w11Of, Nat.testBit_and, Nat.testBit_or]
  by_cases h : p < 32
  · rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
                 p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨
                 p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨
                 p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨ p = 31 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
           rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (rw [scatter_testBit]; simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.or_false]
     first
     | rfl
     | decide
     | (rw [show (0x14044aa8 : Nat).testBit _ = false by decide, Bool.and_false]; rfl)
     | (rw [show (0x14044aa8 : Nat).testBit _ = false by decide, Bool.and_false]; decide))
  · have h1 : (0x14044aa8 : Nat) < 2 ^ p :=
      Nat.lt_of_lt_of_le (by decide : 0x14044aa8 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (0x14044000 : Nat) < 2 ^ p :=
      Nat.lt_of_lt_of_le (by decide : 0x14044000 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem foldl_add_zero (l : List Nat) (f : Nat → Nat) (a : Nat)
    (hf : ∀ x ∈ l, f x = 0) : l.foldl (fun s x => s + f x) a = a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, hf x (List.mem_cons_self ..), Nat.add_zero]
    exact ih a (fun y hy => hf y (List.mem_cons_of_mem x hy))

/-- All `2^16` candidates are distinct (`gather` inverts `scatter`), lie in the support `0xeaf80517`, and
    satisfy `w & 0x14044aa8 = 0x14044000`: they are ALL `2^16` words `0x14044000 | s`, `s ⊆ 0xeaf80517`. -/
theorem candidates_embedding : embedAll = 0 := by
  unfold embedAll
  apply foldl_add_zero
  intro i hi
  rw [List.mem_range] at hi
  unfold embedChunk
  apply foldl_add_zero
  intro j hj
  rw [List.mem_range] at hj
  have hidx : i * 256 + j < 65536 := by omega
  simp [embedBad, gather_scatter_eq _ hidx, scatter_disj_mask, w11Of_mask_eq]

/-! ### Zero carry, for every word -/

theorem disj_wiring {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) :
    x ||| y = x + y ∧ x ||| y = x ^^^ y := by
  have hx : x ||| y = x ^^^ y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (fun z => z.getLsbD i) h
    simp [hi] at this
    simp [hi]
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  exact ⟨(BitVec.add_eq_or_of_and_eq_zero x y h).symm, hx⟩

theorem split_sub {w : Nat} (x u : BitVec w) (h : x &&& u = u) :
    (x &&& ~~~u) ||| u = x ∧ (x &&& ~~~u) &&& u = 0#w := by
  constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  all_goals
    have := congrArg (fun z => z.getLsbD i) h
    simp [hi] at this
    simp [hi]
    try (cases hx : x.getLsbD i <;> cases hu : u.getLsbD i <;> simp_all)

/-- **Zero carry (universal)**: every 32-bit word with `w & 0x14044aa8 = 0x14044000` — in particular all
    `2^16` candidates (`candidates_embedding`) and all `32,768` cluster items — satisfies
    `w + DM11 = w ^ 0x14044aa8`, with `DM11 = 0xebfbcaa8`. -/
theorem zero_carry (x : BitVec 32) (h : x &&& 0x14044aa8#32 = 0x14044000#32) :
    x + 0xebfbcaa8#32 = x ^^^ 0x14044aa8#32 := by
  have hu : x &&& 0x14044000#32 = 0x14044000#32 := by
    calc x &&& 0x14044000#32 = x &&& (x &&& 0x14044aa8#32) := by rw [h]
      _ = x &&& 0x14044aa8#32 := by rw [← BitVec.and_assoc, BitVec.and_self]
      _ = 0x14044000#32 := h
  obtain ⟨hx, hyu⟩ := split_sub x _ hu
  obtain ⟨y, hyx⟩ : ∃ y, y = x &&& ~~~0x14044000#32 := ⟨_, rfl⟩
  rw [← hyx] at hx hyu
  have hyk : y &&& 0x14044aa8#32 = 0#32 := by
    calc y &&& 0x14044aa8#32 = (x &&& 0x14044aa8#32) &&& ~~~0x14044000#32 := by rw [hyx]; ac_rfl
      _ = 0x14044000#32 &&& ~~~0x14044000#32 := by rw [h]
      _ = 0#32 := by decide
  have hy2 : y &&& 0xaa8#32 = 0#32 := by
    calc y &&& 0xaa8#32 = (y &&& 0x14044aa8#32) &&& 0xaa8#32 := by
          rw [BitVec.and_assoc, show 0x14044aa8#32 &&& 0xaa8#32 = 0xaa8#32 by decide]
      _ = 0#32 := by rw [hyk]; simp
  obtain ⟨hor, hxor⟩ := disj_wiring _ _ hyu
  obtain ⟨hor2, hxor2⟩ := disj_wiring _ _ hy2
  have e1 : x = y + 0x14044000#32 := by rw [← hor, hx]
  have e2 : x = y ^^^ 0x14044000#32 := by rw [← hxor, hx]
  have l : x + 0xebfbcaa8#32 = y + 0xaa8#32 := by
    rw [e1, BitVec.add_assoc, show 0x14044000#32 + 0xebfbcaa8#32 = 0xaa8#32 by decide]
  have r : x ^^^ 0x14044aa8#32 = y ^^^ 0xaa8#32 := by
    rw [e2, BitVec.xor_assoc, show 0x14044000#32 ^^^ 0x14044aa8#32 = 0xaa8#32 by decide]
  rw [l, r, ← hor2, hxor2]

theorem and_parts_disjoint {w : Nat} (y M : BitVec w) :
    (y &&& M) &&& (y &&& ~~~M) = 0#w ∧ (y &&& M) &&& (M &&& ~~~y) = 0#w ∧
    (y &&& ~~~M) &&& (M &&& ~~~y) = 0#w := by
  refine ⟨?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  all_goals
    simp [hi]
    cases hy : y.getLsbD i <;> cases hm : M.getLsbD i <;> simp_all

theorem and_parts_cover {w : Nat} (y M : BitVec w) :
    (y &&& M) ||| (y &&& ~~~M) = y ∧ (y &&& M) ||| (M &&& ~~~y) = M ∧
    (y &&& ~~~M) ||| (M &&& ~~~y) = y ^^^ M := by
  refine ⟨?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  all_goals
    simp [hi]
    cases hy : y.getLsbD i <;> cases hm : M.getLsbD i <;> simp_all

/-- The closed form behind the `W24` carry analysis of the Row-26 weights: `(y ^ M) - y = M - 2 (y & M)`. -/
theorem xor_sub_closed_form (y M : BitVec 32) : (y ^^^ M) - y = M - 2#32 * (y &&& M) := by
  obtain ⟨h1, h2, h3⟩ := and_parts_disjoint y M
  obtain ⟨c1, c2, c3⟩ := and_parts_cover y M
  have ey : y = (y &&& M) + (y &&& ~~~M) := by rw [← (disj_wiring _ _ h1).1, c1]
  have eM : M = (y &&& M) + (M &&& ~~~y) := by rw [← (disj_wiring _ _ h2).1, c2]
  have ex : y ^^^ M = (y &&& ~~~M) + (M &&& ~~~y) := by rw [← (disj_wiring _ _ h3).1, c3]
  rw [ex]
  generalize y &&& M = a at ey eM ⊢
  generalize y &&& ~~~M = b at ey ⊢
  generalize M &&& ~~~y = c at eM ⊢
  bv_omega

def expectedD (pat : Nat) (d : Nat) : Bool :=
  match pat with
  | 5 => d == 0x3ffe7cbf || d == 0x40017cbf      -- (p19,p20,p25) = (1,0,1)  T1
  | 3 => d == 0x3ffd7cbf || d == 0x40027cbf      -- (0,1,1)  C1
  | 4 => d == 0x3ffe7bbf || d == 0x40017bbf      -- (1,0,0)  C2
  | 2 => d == 0x3ffd7bbf || d == 0x40027bbf      -- (0,1,0)  C0
  | _ => false

/-- The `d = s0(W + DM11) - s0(W)` values of the four classes. -/
theorem class_d_table :
    expectedD 5 0x3ffe7cbf = true ∧ expectedD 5 0x40017cbf = true ∧
    expectedD 3 0x3ffd7cbf = true ∧ expectedD 3 0x40027cbf = true ∧
    expectedD 4 0x3ffe7bbf = true ∧ expectedD 4 0x40017bbf = true ∧
    expectedD 2 0x3ffd7bbf = true ∧ expectedD 2 0x40027bbf = true ∧
    (∀ p, p ≠ 2 → p ≠ 3 → p ≠ 4 → p ≠ 5 → ∀ d, expectedD p d = false) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro p h2 h3 h4 h5 d
  unfold expectedD
  split <;> first | rfl | (simp_all)

/-- Field `k` (20 bits wide) of a packed counter. -/
def fld (k : Nat) : Nat := 1 <<< (20 * k)
def fieldOf (x k : Nat) : Nat := (x >>> (20 * k)) % 1048576

/-- Packed per-candidate statistics:
    fields 0..7 = number of in-cluster items with pattern `p19*4 + p20*2 + p25`; 8 = in-cluster items;
    9 = in-cluster items violating the `kp`-bit formula
    (`w11[8]=kp[8]`, `w11[22]=kp[22]`, `w11[23]=kp[22]^kp[23]`, `ti ∈ {1..4}`);
    10 = in-cluster items whose `d` is outside the two values of their class; 11 / 12 = `T1` items with
    `d = 0x3ffe7cbf` / `0x40017cbf`; 13 = candidates scanned; 14 = candidates with `(w + DM11) % 2^32 ≠ w ^ 0x14044aa8`. -/
def itemPacked (idx : Nat) : Nat :=
  let w := w11Of idx
  let a3 := sub32 0xb1281ff8 w
  let e7 := (a3 + 0x71deee26) % 4294967296
  let c6 := sub32 0xb98c6c6c (maj 0x1fea9e05 0xd614219a a3)
  let kp := sub32 0x3a37aad3 ((c6 + ch 0xb2d3f140 0xd2b083b0 e7) % 4294967296)
  let k11 := kp &&& 0x7ff
  let hi19 := (kp >>> 11) &&& 0x7ffff
  let hid := (hi19 + 0x80000 - 0x009a9) % 0x80000
  let inCl := (hid &&& (0x7ffff - 0x1800)) == 0 && (k11 == 0x6e1 || k11 == 0x7e1)
  let zc := ((w + 0xebfbcaa8) % 4294967296) == (w ^^^ 0x14044aa8)
  let base := fld 13 + (if zc then 0 else fld 14)
  if !inCl then base else
    let b1 := bitOf w 1
    let b10 := bitOf w 10
    let b22 := bitOf kp 22
    let b23 := bitOf kp 23
    let b8 := bitOf kp 8
    let ti := ((w >>> 29) ^^^ (bitOf kp 31 <<< 2)) &&& 7
    let p19 := bitOf w 19 ^^^ b1 ^^^ b22
    let p20 := bitOf w 20 ^^^ b1 ^^^ b22
    let p25 := bitOf w 25 ^^^ b10
    let pat := p19 * 4 + p20 * 2 + p25
    let okF := bitOf w 8 == b8 && bitOf w 22 == b22 && bitOf w 23 == (b22 ^^^ b23) && 1 ≤ ti && ti ≤ 4
    let d := sub32 (sg0 ((w + 0xebfbcaa8) % 4294967296)) (sg0 w)
    base + fld 8 + fld pat + (if okF then 0 else fld 9) + (if expectedD pat d then 0 else fld 10) +
      (if pat == 5 && d == 0x3ffe7cbf then fld 11 else 0) + (if pat == 5 && d == 0x40017cbf then fld 12 else 0)

/-- 256 chunks of 256 candidates, each chunk summed from a fresh accumulator (keeps the kernel recursion shallow). -/
def chunkSum (i : Nat) : Nat := (List.range 256).foldl (fun a j => a + itemPacked (i * 256 + j)) 0
def scanAll : Nat := (List.range 256).foldl (fun a i => a + chunkSum i) 0

def packed : Nat := fld 2 * 8192 + fld 3 * 8192 + fld 4 * 8192 + fld 5 * 8192 + fld 8 * 32768 + fld 11 * 4096 +
  fld 12 * 4096 + fld 13 * 65536

private theorem pow2_19 : (2 : Nat) ^ 19 = 524288 := by decide
private theorem pow2_32 : (2 : Nat) ^ 32 = 4294967296 := by
  have h4 : (2 : Nat) ^ 4 = 16 := rfl
  have h8 : (2 : Nat) ^ 8 = 256 := by rw [show (8 : Nat) = 4 + 4 from rfl, Nat.pow_add, h4]
  have h16 : (2 : Nat) ^ 16 = 65536 := by rw [show (16 : Nat) = 8 + 8 from rfl, Nat.pow_add, h8]
  rw [show (32 : Nat) = 16 + 16 from rfl, Nat.pow_add, h16]

private theorem bitOf_shl_lt32 (x i s : Nat) (hs : s < 32) :
    bitOf x i <<< s < 2 ^ 32 := by
  have hb : bitOf x i < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  rw [Nat.shiftLeft_eq]
  have h1 : bitOf x i * 2 ^ s < 2 ^ (s + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2]
    exact Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

private theorem scatter_lt_M32 (idx : Nat) : scatter idx < 2 ^ 32 := by
  have hb : ∀ i s, s < 32 → bitOf idx i <<< s < 2 ^ 32 := fun i s hs => bitOf_shl_lt32 idx i s hs
  unfold scatter
  apply Nat.or_lt_two_pow _ (hb 15 31 (by decide))
  apply Nat.or_lt_two_pow _ (hb 14 30 (by decide))
  apply Nat.or_lt_two_pow _ (hb 13 29 (by decide))
  apply Nat.or_lt_two_pow _ (hb 12 27 (by decide))
  apply Nat.or_lt_two_pow _ (hb 11 25 (by decide))
  apply Nat.or_lt_two_pow _ (hb 10 23 (by decide))
  apply Nat.or_lt_two_pow _ (hb 9 22 (by decide))
  apply Nat.or_lt_two_pow _ (hb 8 21 (by decide))
  apply Nat.or_lt_two_pow _ (hb 7 20 (by decide))
  apply Nat.or_lt_two_pow _ (hb 6 19 (by decide))
  apply Nat.or_lt_two_pow _ (hb 5 10 (by decide))
  apply Nat.or_lt_two_pow _ (hb 4 8 (by decide))
  apply Nat.or_lt_two_pow _ (hb 3 4 (by decide))
  apply Nat.or_lt_two_pow _ (hb 2 2 (by decide))
  exact Nat.or_lt_two_pow (hb 0 0 (by decide)) (hb 1 1 (by decide))

private theorem w11Of_lt_M32 (idx : Nat) : w11Of idx < M32 := by
  rw [w11Of, M32]
  exact Nat.or_lt_two_pow (by decide : 0x14044000 < 2 ^ 32) (scatter_lt_M32 idx)

private theorem w11Of_lt_4294967296 (idx : Nat) : w11Of idx < 4294967296 := by
  rw [← pow2_32, ← M32]; exact w11Of_lt_M32 idx

private theorem testBit_add_lo_hi (lo hi k : Nat) (hlo : lo < 64) :
    (lo + 64 * hi).testBit k = if k < 6 then lo.testBit k else (64 * hi).testBit k := by
  by_cases hk : k < 6
  · simp only [hk, ↓reduceIte]
    have h64 : (64 : Nat) = 2 ^ k * 2 ^ (6 - k) := by
      rw [← Nat.pow_add, show k + (6 - k) = 6 by omega]
    have hev : 2 ^ (6 - k) % 2 = 0 := by
      rw [show 6 - k = (5 - k) + 1 by omega, Nat.pow_succ]; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        h64, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
    have hm : (lo / 2 ^ k + 2 ^ (6 - k) * hi) % 2 = (lo / 2 ^ k) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, hev, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    rw [hm]
  · simp only [hk, ↓reduceIte]
    have h64 : 64 ∣ 2 ^ k := by
      rw [show (64 : Nat) = 2 ^ 6 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := h64
    have hpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · rw [Nat.mul_zero] at hq
        have : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
      · exact hp
    have hdiv : (lo + 64 * hi) / 2 ^ k = (64 * hi) / 2 ^ k := by
      have hdecomp : 64 * hi = 64 * q * (hi / q) + 64 * (hi % q) := by
        have := Nat.div_add_mod hi q
        calc 64 * hi = 64 * (q * (hi / q) + hi % q) := by rw [this]
          _ = 64 * q * (hi / q) + 64 * (hi % q) := by rw [Nat.mul_add, Nat.mul_assoc]
      have hmod := Nat.mod_lt hi hpos
      have hlt1 : lo + 64 * (hi % q) < 64 * q := by
        have hstep : 64 * (hi % q) + 64 ≤ 64 * q := by
          calc 64 * (hi % q) + 64 = 64 * (hi % q + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ 64 * q := Nat.mul_le_mul_left 64 hmod
        omega
      have hlt2 : 64 * (hi % q) < 64 * q := by omega
      rw [hq, hdecomp,
          show lo + (64 * q * (hi / q) + 64 * (hi % q)) =
               (lo + 64 * (hi % q)) + 64 * q * (hi / q) by omega,
          show 64 * q * (hi / q) + 64 * (hi % q) =
               64 * (hi % q) + 64 * q * (hi / q) by omega,
          Nat.add_mul_div_left _ _ (Nat.mul_pos (by decide : 0 < 64) hpos),
          Nat.add_mul_div_left _ _ (Nat.mul_pos (by decide : 0 < 64) hpos),
          Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem scatter_lo_mod (lo hi : Nat) (hlo : lo < 64) :
    scatter (lo + 64 * hi) % 524288 = scatter lo % 524288 := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [← pow2_19, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hp : p < 19
  · simp only [hp, decide_true, Bool.true_and, scatter_testBit]
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
                 p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨
                 p = 16 ∨ p = 17 ∨ p = 18 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [testBit_add_lo_hi lo hi _ hlo]
  · simp [hp]

private theorem scatter_hi_div (lo hi : Nat) (hlo : lo < 64) :
    scatter (lo + 64 * hi) / 524288 = scatter (64 * hi) / 524288 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [← pow2_19, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, scatter_testBit, scatter_testBit]
  by_cases hk : k < 13
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
                 k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [testBit_add_lo_hi lo hi _ hlo]
  · simp [show 19 + k ≠ 0 by omega, show 19 + k ≠ 1 by omega, show 19 + k ≠ 2 by omega,
          show 19 + k ≠ 4 by omega, show 19 + k ≠ 8 by omega, show 19 + k ≠ 10 by omega,
          show 19 + k ≠ 19 by omega, show 19 + k ≠ 20 by omega, show 19 + k ≠ 21 by omega,
          show 19 + k ≠ 22 by omega, show 19 + k ≠ 23 by omega, show 19 + k ≠ 25 by omega,
          show 19 + k ≠ 27 by omega, show 19 + k ≠ 29 by omega, show 19 + k ≠ 30 by omega,
          show 19 + k ≠ 31 by omega,
          show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
          show k ≠ 4 by omega, show k ≠ 6 by omega, show k ≠ 8 by omega, show k ≠ 10 by omega,
          show k ≠ 11 by omega, show k ≠ 12 by omega]

private def wLo19 (lo : Nat) : Nat := (0x14044000 ||| scatter lo) % 524288
private def wHi13 (hi : Nat) : Nat := (0x14044000 ||| scatter (64 * hi)) / 524288

private def kpLo19 (lo : Nat) : Nat :=
  let w := wLo19 lo
  let a3c := 0xb1281ff8 % 524288
  let e7c := 0x71deee26 % 524288
  let c6c := 0xb98c6c6c % 524288
  let kpc := 0x3a37aad3 % 524288
  let a3 := (524288 + a3c - w) % 524288
  let e7 := (a3 + e7c) % 524288
  let m := maj (0x1fea9e05 % 524288) (0xd614219a % 524288) a3
  let c6 := (524288 + c6c - m) % 524288
  let chv := ((0xb2d3f140 % 524288) &&& (0xd2b083b0 % 524288)) ^^^
             ((524287 - (0xb2d3f140 % 524288)) &&& e7)
  (524288 + kpc - (c6 + chv) % 524288) % 524288

private def loOk (lo : Nat) : Bool :=
  let w := wLo19 lo
  let a3c := 0xb1281ff8 % 524288
  let e7c := 0x71deee26 % 524288
  let c6c := 0xb98c6c6c % 524288
  let kpc := 0x3a37aad3 % 524288
  let a3 := (524288 + a3c - w) % 524288
  let e7 := (a3 + e7c) % 524288
  let m := maj (0x1fea9e05 % 524288) (0xd614219a % 524288) a3
  let c6 := (524288 + c6c - m) % 524288
  let chv := ((0xb2d3f140 % 524288) &&& (0xd2b083b0 % 524288)) ^^^
             ((524287 - (0xb2d3f140 % 524288)) &&& e7)
  let kp := (524288 + kpc - (c6 + chv) % 524288) % 524288
  let k11 := kp &&& 0x7ff
  (w > a3c) && (a3 + e7c >= 524288) && (m <= c6c) && (c6 + chv < 524288) &&
  (c6 + chv <= kpc) && (k11 == 0x6e1 || k11 == 0x7e1) && ((kp >>> 11) == 0xa9) &&
  (bitOf w 8 == bitOf kp 8)

private theorem loOk_all : ∀ lo, lo < 64 → loOk lo = true := by decide +kernel

private def kpHi13 (hi : Nat) : Nat :=
  let w := wHi13 hi
  let a3 := (8192 + (0xb1281ff8 / 524288) - w - 1) % 8192
  let e7 := (a3 + (0x71deee26 / 524288) + 1) % 8192
  let m := maj (0x1fea9e05 / 524288) (0xd614219a / 524288) a3
  let c6 := (8192 + (0xb98c6c6c / 524288) - m) % 8192
  let chv := ((0xb2d3f140 / 524288) &&& (0xd2b083b0 / 524288)) ^^^
             ((8191 - (0xb2d3f140 / 524288)) &&& e7)
  (8192 + (0x3a37aad3 / 524288) - (c6 + chv) % 8192) % 8192

private def hiOk1 (hi : Nat) : Bool :=
  let w := wHi13 hi
  let kp := kpHi13 hi
  let hid := (kp + 0x800 - 0x09) % 0x800
  let inH := (hid &&& (0x7ff - 0x18)) == 0
  let r := hi % 4
  let b22 := bitOf kp 3
  let b23 := bitOf kp 4
  let b31 := bitOf kp 12
  let ti := ((w >>> 10) ^^^ (b31 <<< 2)) &&& 7
  let okF := bitOf w 3 == b22 && bitOf w 4 == (b22 ^^^ b23) && 1 ≤ ti && ti ≤ 4
  if r == 1 || r == 2 then inH && okF else !inH

private def hiChunkOk (i : Nat) : Bool :=
  hiOk1 (4 * i) && hiOk1 (4 * i + 1) && hiOk1 (4 * i + 2) && hiOk1 (4 * i + 3) &&
  (bitOf (kpHi13 (4 * i + 1)) 3 == bitOf (kpHi13 (4 * i + 2)) 3) &&
  (bitOf (wHi13 (4 * i + 1)) 6 == bitOf (wHi13 (4 * i + 2)) 6)

private theorem hiChunkOk_0 : ∀ k, k < 64 → hiChunkOk k = true := by decide +kernel
private theorem hiChunkOk_1 : ∀ k, k < 64 → hiChunkOk (64 + k) = true := by decide +kernel
private theorem hiChunkOk_2 : ∀ k, k < 64 → hiChunkOk (128 + k) = true := by decide +kernel
private theorem hiChunkOk_3 : ∀ k, k < 64 → hiChunkOk (192 + k) = true := by decide +kernel

private theorem hiChunkOk_all (i : Nat) (hi : i < 256) : hiChunkOk i = true := by
  by_cases h1 : i < 64
  · exact hiChunkOk_0 i h1
  · by_cases h2 : i < 128
    · simpa [show 64 + (i - 64) = i by omega] using hiChunkOk_1 (i - 64) (by omega)
    · by_cases h3 : i < 192
      · simpa [show 128 + (i - 128) = i by omega] using hiChunkOk_2 (i - 128) (by omega)
      · simpa [show 192 + (i - 192) = i by omega] using hiChunkOk_3 (i - 192) (by omega)

private theorem or_mod_pow2 (a b k : Nat) : (a ||| b) % 2 ^ k = (a % 2 ^ k) ||| (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k <;> simp [hi]

private theorem or_div_pow2 (a b k : Nat) : (a ||| b) / 2 ^ k = (a / 2 ^ k) ||| (b / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem and_mod_pow2 (a b k : Nat) : (a &&& b) % 2 ^ k = (a % 2 ^ k) &&& (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k <;> simp [hi]

private theorem and_div_pow2 (a b k : Nat) : (a &&& b) / 2 ^ k = (a / 2 ^ k) &&& (b / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem xor_mod_pow2 (a b k : Nat) : (a ^^^ b) % 2 ^ k = (a % 2 ^ k) ^^^ (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k <;> simp [hi]

private theorem xor_div_pow2 (a b k : Nat) : (a ^^^ b) / 2 ^ k = (a / 2 ^ k) ^^^ (b / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem not32_mod19 (a : Nat) (ha : a < 4294967296) :
    (4294967295 - a) % 524288 = 524287 - a % 524288 := by omega

private theorem not32_div19 (a : Nat) (ha : a < 4294967296) :
    (4294967295 - a) / 524288 = 8191 - a / 524288 := by omega

private theorem maj_mod19 (a b c : Nat) :
    maj a b c % 524288 = maj (a % 524288) (b % 524288) (c % 524288) := by
  simp only [maj, ← pow2_19, xor_mod_pow2, and_mod_pow2]

private theorem maj_div19 (a b c : Nat) :
    maj a b c / 524288 = maj (a / 524288) (b / 524288) (c / 524288) := by
  simp only [maj, ← pow2_19, xor_div_pow2, and_div_pow2]

private theorem ch_mod19 (e f g : Nat) (he : e < 4294967296) :
    ch e f g % 524288 = ((e % 524288) &&& (f % 524288)) ^^^ ((524287 - e % 524288) &&& (g % 524288)) := by
  have hm : M32 - 1 = 4294967295 := by rw [M32, pow2_32]
  rw [ch, hm, ← pow2_19, xor_mod_pow2, and_mod_pow2, and_mod_pow2, pow2_19, not32_mod19 e he]

private theorem ch_div19 (e f g : Nat) (he : e < 4294967296) :
    ch e f g / 524288 = ((e / 524288) &&& (f / 524288)) ^^^ ((8191 - e / 524288) &&& (g / 524288)) := by
  have hm : M32 - 1 = 4294967295 := by rw [M32, pow2_32]
  rw [ch, hm, ← pow2_19, xor_div_pow2, and_div_pow2, and_div_pow2, pow2_19, not32_div19 e he]

private theorem sub32_eq (a b : Nat) :
    sub32 a b = (a % 4294967296 + 4294967296 - b % 4294967296) % 4294967296 := by
  rw [sub32, M32, pow2_32]

private theorem sub32_lt (a b : Nat) : sub32 a b < 4294967296 := by
  rw [sub32_eq]; exact Nat.mod_lt _ (by decide)

private theorem w11Of_mod19 (lo hi : Nat) (hlo : lo < 64) :
    w11Of (lo + 64 * hi) % 524288 = wLo19 lo := by
  rw [w11Of, wLo19, ← pow2_19, or_mod_pow2, or_mod_pow2, pow2_19, scatter_lo_mod lo hi hlo]

private theorem w11Of_div19 (lo hi : Nat) (hlo : lo < 64) :
    w11Of (lo + 64 * hi) / 524288 = wHi13 hi := by
  rw [w11Of, wHi13, ← pow2_19, or_div_pow2, or_div_pow2, pow2_19, scatter_hi_div lo hi hlo]

private theorem kp_of_split (lo hi : Nat) (hlo : lo < 64) :
    let w := w11Of (lo + 64 * hi)
    let a3 := sub32 0xb1281ff8 w
    let e7 := (a3 + 0x71deee26) % 4294967296
    let c6 := sub32 0xb98c6c6c (maj 0x1fea9e05 0xd614219a a3)
    let kp := sub32 0x3a37aad3 ((c6 + ch 0xb2d3f140 0xd2b083b0 e7) % 4294967296)
    kp % 524288 = kpLo19 lo ∧ kp / 524288 = kpHi13 hi := by
  have hok := loOk_all lo hlo
  simp only [loOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hba3, hce7⟩, hmc6⟩, hcsv⟩, hckp⟩, _⟩, _⟩, _⟩ := hok
  have hwlt : w11Of (lo + 64 * hi) < 4294967296 := by rw [← pow2_32]; exact w11Of_lt_M32 _
  have hwm := w11Of_mod19 lo hi hlo
  have hwd := w11Of_div19 lo hi hlo
  have ha3c : (0xb1281ff8 : Nat) < 4294967296 := by decide
  have he7c : (0x71deee26 : Nat) < 4294967296 := by decide
  have hc6c : (0xb98c6c6c : Nat) < 4294967296 := by decide
  have hkpc : (0x3a37aad3 : Nat) < 4294967296 := by decide
  have ha3_lt : sub32 0xb1281ff8 (w11Of (lo + 64 * hi)) < 4294967296 := sub32_lt _ _
  have ha3m : sub32 0xb1281ff8 (w11Of (lo + 64 * hi)) % 524288 =
      (524288 + 0xb1281ff8 % 524288 - wLo19 lo) % 524288 := by
    rw [sub32_eq, Nat.mod_eq_of_lt ha3c, Nat.mod_eq_of_lt hwlt]; omega
  have ha3d : sub32 0xb1281ff8 (w11Of (lo + 64 * hi)) / 524288 =
      (8192 + 0xb1281ff8 / 524288 - wHi13 hi - 1) % 8192 := by
    rw [sub32_eq, Nat.mod_eq_of_lt ha3c, Nat.mod_eq_of_lt hwlt]; omega
  have he7m : (sub32 0xb1281ff8 (w11Of (lo + 64 * hi)) + 0x71deee26) % 4294967296 % 524288 =
      ((524288 + 0xb1281ff8 % 524288 - wLo19 lo) % 524288 + 0x71deee26 % 524288) % 524288 := by
    omega
  have he7d : (sub32 0xb1281ff8 (w11Of (lo + 64 * hi)) + 0x71deee26) % 4294967296 / 524288 =
      ((8192 + 0xb1281ff8 / 524288 - wHi13 hi - 1) % 8192 + 0x71deee26 / 524288 + 1) % 8192 := by
    omega
  have hmlt : maj 0x1fea9e05 0xd614219a (sub32 0xb1281ff8 (w11Of (lo + 64 * hi))) < 4294967296 := by
    let a := sub32 0xb1281ff8 (w11Of (lo + 64 * hi))
    have h1 : 0x1fea9e05 &&& 0xd614219a < 2 ^ 32 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (by decide)
    have h2 : 0x1fea9e05 &&& a < 2 ^ 32 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (by decide)
    have h3 : 0xd614219a &&& a < 2 ^ 32 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (by decide)
    have := Nat.xor_lt_two_pow (n := 32) (Nat.xor_lt_two_pow (n := 32) h1 h2) h3
    rw [pow2_32] at this; exact this
  have hchl : ch 0xb2d3f140 0xd2b083b0 ((sub32 0xb1281ff8 (w11Of (lo + 64 * hi)) + 0x71deee26) % 4294967296) < 4294967296 := by
    have h1 : 0xb2d3f140 &&& 0xd2b083b0 < 2 ^ 32 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (by decide)
    have h2 : (M32 - 1 - 0xb2d3f140) &&& ((sub32 0xb1281ff8 (w11Of (lo + 64 * hi)) + 0x71deee26) % 4294967296) < 2 ^ 32 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (by decide : M32 - 1 - 0xb2d3f140 < 2 ^ 32)
    have := Nat.xor_lt_two_pow (n := 32) h1 h2
    rw [pow2_32] at this; exact this
  have hmml := maj_mod19 0x1fea9e05 0xd614219a (sub32 0xb1281ff8 (w11Of (lo + 64 * hi)))
  have hmdv := maj_div19 0x1fea9e05 0xd614219a (sub32 0xb1281ff8 (w11Of (lo + 64 * hi)))
  rw [ha3m] at hmml; rw [ha3d] at hmdv
  have hc6m : sub32 0xb98c6c6c (maj 0x1fea9e05 0xd614219a (sub32 0xb1281ff8 (w11Of (lo + 64 * hi)))) % 524288 =
      (524288 + 0xb98c6c6c % 524288 - maj (0x1fea9e05 % 524288) (0xd614219a % 524288)
        ((524288 + 0xb1281ff8 % 524288 - wLo19 lo) % 524288)) % 524288 := by
    rw [sub32_eq, Nat.mod_eq_of_lt hc6c, Nat.mod_eq_of_lt hmlt]; omega
  have hc6d : sub32 0xb98c6c6c (maj 0x1fea9e05 0xd614219a (sub32 0xb1281ff8 (w11Of (lo + 64 * hi)))) / 524288 =
      (8192 + 0xb98c6c6c / 524288 - maj (0x1fea9e05 / 524288) (0xd614219a / 524288)
        ((8192 + 0xb1281ff8 / 524288 - wHi13 hi - 1) % 8192)) % 8192 := by
    rw [sub32_eq, Nat.mod_eq_of_lt hc6c, Nat.mod_eq_of_lt hmlt]; omega
  have hchml := ch_mod19 0xb2d3f140 0xd2b083b0
    ((sub32 0xb1281ff8 (w11Of (lo + 64 * hi)) + 0x71deee26) % 4294967296) (by decide)
  have hchdv := ch_div19 0xb2d3f140 0xd2b083b0
    ((sub32 0xb1281ff8 (w11Of (lo + 64 * hi)) + 0x71deee26) % 4294967296) (by decide)
  rw [he7m] at hchml; rw [he7d] at hchdv
  dsimp only [kpLo19, kpHi13]
  constructor
  · rw [sub32_eq, Nat.mod_eq_of_lt hkpc]; omega
  · rw [sub32_eq, Nat.mod_eq_of_lt hkpc]; omega

private theorem rr_xor (x y n : Nat) (hx : x < 4294967296) (hy : y < 4294967296) (hn : n < 32) :
    rr (x ^^^ y) n = rr x n ^^^ rr y n := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [rr, rr, rr, M32, Nat.testBit_mod_two_pow, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hp : p < 32
  · simp only [hp, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftRight,
               Nat.testBit_shiftLeft, Nat.testBit_xor]
    by_cases hlt : p < 32 - n
    · have hns : ¬(32 - n ≤ p) := by omega
      simp [hlt, hns]
    · have hge : 32 ≤ n + p := by omega
      have hxp : x.testBit (n + p) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by rw [pow2_32]; exact hx) (Nat.pow_le_pow_right (by decide) hge))
      have hyp : y.testBit (n + p) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by rw [pow2_32]; exact hy) (Nat.pow_le_pow_right (by decide) hge))
      simp [hlt, decide_eq_true (by omega : 32 - n ≤ p), hxp, hyp,
            decide_eq_true (by omega : 32 ≤ p + n)]
  · simp [hp]

private theorem sg0_xor_nat (x y : Nat) (hx : x < 4294967296) (hy : y < 4294967296) :
    sg0 (x ^^^ y) = sg0 x ^^^ sg0 y := by
  apply Nat.eq_of_testBit_eq; intro p
  simp only [sg0, rr_xor x y 7 hx hy (by decide), rr_xor x y 18 hx hy (by decide),
             Nat.testBit_xor, Nat.testBit_shiftRight]
  cases (rr x 7).testBit p <;> cases (rr y 7).testBit p <;>
    cases (rr x 18).testBit p <;> cases (rr y 18).testBit p <;>
    cases x.testBit (3 + p) <;> cases y.testBit (3 + p) <;> rfl

private theorem sg0_w11Of_lt (idx : Nat) : sg0 (w11Of idx) < 4294967296 := by
  have h1 : rr (w11Of idx) 7 < 2 ^ 32 := by rw [rr, M32]; exact Nat.mod_lt _ (by decide)
  have h2 : rr (w11Of idx) 18 < 2 ^ 32 := by rw [rr, M32]; exact Nat.mod_lt _ (by decide)
  have hw := w11Of_lt_4294967296 idx
  have h3 : w11Of idx >>> 3 < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow, pow2_32]; omega
  have := Nat.xor_lt_two_pow (n := 32) (Nat.xor_lt_two_pow (n := 32) h1 h2) h3
  rw [pow2_32] at this; exact this

private theorem sg0_const_dm11 : sg0 0x14044aa8 = 0x400284c1 := by decide +kernel

private theorem sg0_diff_w11 (idx : Nat) :
    let w := w11Of idx
    sub32 (sg0 ((w + 0xebfbcaa8) % 4294967296)) (sg0 w) =
      sub32 0x400284c1 (2 * (sg0 w &&& 0x400284c1)) := by
  have hzc : (w11Of idx + 0xebfbcaa8) % 4294967296 = w11Of idx ^^^ 0x14044aa8 := by
    have hbv : BitVec.ofNat 32 (w11Of idx) &&& 0x14044aa8#32 = 0x14044000#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, pow2_32,
          Nat.mod_eq_of_lt (w11Of_lt_4294967296 idx),
          show (0x14044aa8#32 : BitVec 32).toNat = 0x14044aa8 by decide,
          show (0x14044000#32 : BitVec 32).toNat = 0x14044000 by decide,
          w11Of_mask_eq idx]
    have h := congrArg BitVec.toNat (zero_carry (BitVec.ofNat 32 (w11Of idx)) hbv)
    rw [BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat, pow2_32,
        Nat.mod_eq_of_lt (w11Of_lt_4294967296 idx),
        show (0xebfbcaa8#32 : BitVec 32).toNat = 0xebfbcaa8 by decide,
        show (0x14044aa8#32 : BitVec 32).toNat = 0x14044aa8 by decide] at h
    exact h
  dsimp only
  rw [hzc, sg0_xor_nat _ _ (w11Of_lt_4294967296 idx) (by decide), sg0_const_dm11]
  have hy_lt := sg0_w11Of_lt idx
  have hbv := congrArg BitVec.toNat (xor_sub_closed_form (BitVec.ofNat 32 (sg0 (w11Of idx))) 0x400284c1#32)
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_xor, BitVec.toNat_mul,
      BitVec.toNat_and, BitVec.toNat_ofNat, pow2_32,
      Nat.mod_eq_of_lt hy_lt,
      show (0x400284c1#32 : BitVec 32).toNat = 0x400284c1 by decide,
      show (2#32 : BitVec 32).toNat = 2 by decide] at hbv
  have hxr_lt : sg0 (w11Of idx) ^^^ 0x400284c1 < 4294967296 := by
    have := Nat.xor_lt_two_pow (n := 32) (by rw [pow2_32]; exact hy_lt) (by decide : 0x400284c1 < 2 ^ 32)
    rw [pow2_32] at this; exact this
  have h2a_lt : 2 * (sg0 (w11Of idx) &&& 0x400284c1) < 4294967296 := by
    have : sg0 (w11Of idx) &&& 0x400284c1 ≤ 0x400284c1 := Nat.and_le_right
    omega
  rw [Nat.mod_eq_of_lt h2a_lt] at hbv
  rw [sub32_eq, sub32_eq, Nat.mod_eq_of_lt hxr_lt, Nat.mod_eq_of_lt hy_lt,
      Nat.mod_eq_of_lt (by decide : 0x400284c1 < 4294967296), Nat.mod_eq_of_lt h2a_lt]
  have hL : ((sg0 (w11Of idx) ^^^ 0x400284c1) + 4294967296 - sg0 (w11Of idx)) =
      4294967296 - sg0 (w11Of idx) + (sg0 (w11Of idx) ^^^ 0x400284c1) := by omega
  have hR : (0x400284c1 + 4294967296 - 2 * (sg0 (w11Of idx) &&& 0x400284c1)) =
      4294967296 - 2 * (sg0 (w11Of idx) &&& 0x400284c1) + 0x400284c1 := by omega
  rw [hL, hR]
  exact hbv

private theorem sg0_w11_testBit (idx p : Nat) (hp : p < 32) :
    (sg0 (w11Of idx)).testBit p =
      ((w11Of idx).testBit ((p + 7) % 32) ^^
       (w11Of idx).testBit ((p + 18) % 32) ^^
       (w11Of idx).testBit (p + 3)) := by
  have hrr : ∀ n, n < 32 → (rr (w11Of idx) n).testBit p = (w11Of idx).testBit ((p + n) % 32) := by
    intro n hn
    rw [rr, M32, Nat.testBit_mod_two_pow]
    simp only [hp, decide_true, Bool.true_and, Nat.testBit_or,
               Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases hlt : p < 32 - n
    · have hns : ¬(32 - n ≤ p) := by omega
      simp only [hlt, hns, ↓reduceIte, decide_false, Bool.false_and, Bool.or_false]
      rw [show (p + n) % 32 = n + p by rw [Nat.mod_eq_of_lt (by omega)]; omega]
    · simp only [hlt, ↓reduceIte, decide_eq_true (by omega : 32 - n ≤ p), Bool.true_and]
      have hge : 32 ≤ n + p := by omega
      have hwt : (w11Of idx).testBit (n + p) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by rw [pow2_32]; exact w11Of_lt_4294967296 idx)
          (Nat.pow_le_pow_right (by decide) hge))
      rw [hwt, Bool.false_or, show (p + n) % 32 = p - (32 - n) by omega]
  simp only [sg0, Nat.testBit_xor, hrr 7 (by decide), hrr 18 (by decide),
             Nat.testBit_shiftRight, show 3 + p = p + 3 by omega]

private theorem sg0_w11_and_mask (idx : Nat) :
    sg0 (w11Of idx) &&& 0x400284c1 =
      (if bitOf (w11Of idx) 25 ^^^ bitOf (w11Of idx) 10 == 0 then 0x80 else 0) +
      (if bitOf (w11Of idx) 22 ^^^ bitOf (w11Of idx) 1 == 0 then 0x8000 else 0) +
      (if bitOf (w11Of idx) 20 == 1 then 0x20000 else 0) + 0x401 := by
  have hb : ∀ k, (bitOf (w11Of idx) k == 1) = (w11Of idx).testBit k := by
    intro k; unfold bitOf
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    cases hb : (w11Of idx >>> k) &&& 1 with
    | zero =>
      have : (w11Of idx >>> k) % 2 = 0 := by rw [← Nat.and_one_is_mod]; exact hb
      simp [this]
    | succ n =>
      have hlt : (w11Of idx >>> k) &&& 1 < 2 := by
        rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
      have hn : n = 0 := by omega
      subst hn
      have : (w11Of idx >>> k) % 2 = 1 := by rw [← Nat.and_one_is_mod]; exact hb
      simp [this]
  have hwbit : ∀ k, (w11Of idx).testBit k = ((0x14044000 : Nat).testBit k || (scatter idx).testBit k) :=
    fun k => by rw [w11Of, Nat.testBit_or]
  have h15 : (sg0 (w11Of idx)).testBit 15 = !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) := by
    rw [sg0_w11_testBit idx 15 (by decide)]
    simp only [hwbit, scatter_testBit,
               show (15 + 7) % 32 = 22 from rfl, show (15 + 18) % 32 = 1 from rfl,
               show 15 + 3 = 18 from rfl,
               show (0x14044000 : Nat).testBit 22 = false by decide,
               show (0x14044000 : Nat).testBit 1 = false by decide,
               show (0x14044000 : Nat).testBit 18 = true by decide,
               ↓reduceIte, Nat.reduceEqDiff, Bool.false_or, Bool.true_or, Bool.or_false]
    cases idx.testBit 9 <;> cases idx.testBit 1 <;> rfl
  have h7 : (sg0 (w11Of idx)).testBit 7 = !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) := by
    rw [sg0_w11_testBit idx 7 (by decide)]
    simp only [hwbit, scatter_testBit,
               show (7 + 7) % 32 = 14 from rfl, show (7 + 18) % 32 = 25 from rfl,
               show 7 + 3 = 10 from rfl,
               show (0x14044000 : Nat).testBit 14 = true by decide,
               show (0x14044000 : Nat).testBit 25 = false by decide,
               show (0x14044000 : Nat).testBit 10 = false by decide,
               ↓reduceIte, Nat.reduceEqDiff, Bool.false_or, Bool.true_or, Bool.or_false]
    cases idx.testBit 11 <;> cases idx.testBit 5 <;> rfl
  have h17 : (sg0 (w11Of idx)).testBit 17 = (w11Of idx).testBit 20 := by
    rw [sg0_w11_testBit idx 17 (by decide)]
    simp only [hwbit, scatter_testBit,
               show (17 + 7) % 32 = 24 from rfl, show (17 + 18) % 32 = 3 from rfl,
               show 17 + 3 = 20 from rfl,
               show (0x14044000 : Nat).testBit 24 = false by decide,
               show (0x14044000 : Nat).testBit 3 = false by decide,
               show (0x14044000 : Nat).testBit 20 = false by decide,
               ↓reduceIte, Nat.reduceEqDiff, Bool.false_or, Bool.or_false]
    cases idx.testBit 7 <;> rfl
  have h0 : (sg0 (w11Of idx)).testBit 0 = true := by
    rw [sg0_w11_testBit idx 0 (by decide)]
    simp only [hwbit, scatter_testBit,
               show (0 + 7) % 32 = 7 from rfl, show (0 + 18) % 32 = 18 from rfl,
               show 0 + 3 = 3 from rfl,
               show (0x14044000 : Nat).testBit 7 = false by decide,
               show (0x14044000 : Nat).testBit 18 = true by decide,
               show (0x14044000 : Nat).testBit 3 = false by decide,
               ↓reduceIte, Nat.reduceEqDiff, Bool.false_or, Bool.true_or, Bool.or_false]
    rfl
  have h6 : (sg0 (w11Of idx)).testBit 6 = false := by
    rw [sg0_w11_testBit idx 6 (by decide)]
    simp only [hwbit, scatter_testBit,
               show (6 + 7) % 32 = 13 from rfl, show (6 + 18) % 32 = 24 from rfl,
               show 6 + 3 = 9 from rfl,
               show (0x14044000 : Nat).testBit 13 = false by decide,
               show (0x14044000 : Nat).testBit 24 = false by decide,
               show (0x14044000 : Nat).testBit 9 = false by decide,
               ↓reduceIte, Nat.reduceEqDiff, Bool.false_or, Bool.or_false]
    rfl
  have h10 : (sg0 (w11Of idx)).testBit 10 = true := by
    rw [sg0_w11_testBit idx 10 (by decide)]
    simp only [hwbit, scatter_testBit,
               show (10 + 7) % 32 = 17 from rfl, show (10 + 18) % 32 = 28 from rfl,
               show 10 + 3 = 13 from rfl,
               show (0x14044000 : Nat).testBit 17 = false by decide,
               show (0x14044000 : Nat).testBit 28 = true by decide,
               show (0x14044000 : Nat).testBit 13 = false by decide,
               ↓reduceIte, Nat.reduceEqDiff, Bool.false_or, Bool.true_or, Bool.or_false]
    rfl
  have h30 : (sg0 (w11Of idx)).testBit 30 = false := by
    rw [sg0_w11_testBit idx 30 (by decide)]
    simp only [hwbit, scatter_testBit,
               show (30 + 7) % 32 = 5 from rfl, show (30 + 18) % 32 = 16 from rfl,
               show 30 + 3 = 33 from rfl,
               show (0x14044000 : Nat).testBit 5 = false by decide,
               show (0x14044000 : Nat).testBit 16 = false by decide,
               show (0x14044000 : Nat).testBit 33 = false by decide,
               ↓reduceIte, Nat.reduceEqDiff, Bool.false_or, Bool.or_false]
    rfl
  have hxor_eq : ∀ a b : Nat, (bitOf (w11Of idx) a ^^^ bitOf (w11Of idx) b == 0) =
      !((w11Of idx).testBit a ^^ (w11Of idx).testBit b) := by
    intro a b
    have ha := hb a; have hbb := hb b
    have ha_lt : bitOf (w11Of idx) a < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hb_lt : bitOf (w11Of idx) b < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    match ha_v : bitOf (w11Of idx) a, hb_v : bitOf (w11Of idx) b with
    | 0, 0 => rw [ha_v] at ha; rw [hb_v] at hbb; simp only [← ha, ← hbb]; decide
    | 0, 1 => rw [ha_v] at ha; rw [hb_v] at hbb; simp only [← ha, ← hbb]; decide
    | 1, 0 => rw [ha_v] at ha; rw [hb_v] at hbb; simp only [← ha, ← hbb]; decide
    | 1, 1 => rw [ha_v] at ha; rw [hb_v] at hbb; simp only [← ha, ← hbb]; decide
    | m + 2, _ => omega
    | _, n + 2 => omega
  rw [hxor_eq 25 10, hxor_eq 22 1, hb 20]
  have hsum_eq :
      (if !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) then 0x80 else 0) +
      (if !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) then 0x8000 else 0) +
      (if (w11Of idx).testBit 20 then 0x20000 else 0) + 0x401 =
      (if !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) then 0x80 else 0) |||
      (if !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) then 0x8000 else 0) |||
      (if (w11Of idx).testBit 20 then 0x20000 else 0) ||| 0x401 := by
    cases (w11Of idx).testBit 25 <;> cases (w11Of idx).testBit 10 <;>
    cases (w11Of idx).testBit 22 <;> cases (w11Of idx).testBit 1 <;>
    cases (w11Of idx).testBit 20 <;> decide
  rw [hsum_eq]
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  have hrhs_bit : ∀ q, q < 32 →
      q ≠ 0 → q ≠ 7 → q ≠ 10 → q ≠ 15 → q ≠ 17 →
      ((if !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) then 0x80 else 0).testBit q ||
       (if !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) then 0x8000 else 0).testBit q ||
       (if (w11Of idx).testBit 20 then 0x20000 else 0).testBit q ||
       (0x401 : Nat).testBit q) = false := by
    intro q hq h0' h7' h10' h15' h17'
    have hb1 : (if !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) then 0x80 else 0).testBit q = false := by
      split
      · change (2 ^ 7).testBit q = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h7')
      · exact Nat.zero_testBit q
    have hb2 : (if !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) then 0x8000 else 0).testBit q = false := by
      split
      · change (2 ^ 15).testBit q = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h15')
      · exact Nat.zero_testBit q
    have hb3 : (if (w11Of idx).testBit 20 then 0x20000 else 0).testBit q = false := by
      split
      · change (2 ^ 17).testBit q = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h17')
      · exact Nat.zero_testBit q
    have hb4 : (0x401 : Nat).testBit q = false := by
      have : ∀ x : Fin 32, x.val ≠ 0 → x.val ≠ 10 → (0x401 : Nat).testBit x.val = false := by decide
      exact this ⟨q, hq⟩ h0' h10'
    rw [hb1, hb2, hb3, hb4]; rfl
  by_cases hp : p < 32
  · by_cases h0' : p = 0
    · subst h0'; rw [h0]; cases !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) <;>
        cases !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) <;> cases (w11Of idx).testBit 20 <;> rfl
    · by_cases h6' : p = 6
      · subst h6'; rw [h6]; cases !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) <;>
          cases !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) <;> cases (w11Of idx).testBit 20 <;> rfl
      · by_cases h7' : p = 7
        · subst h7'; rw [h7]; cases ((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) <;>
            cases !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) <;> cases (w11Of idx).testBit 20 <;> rfl
        · by_cases h10' : p = 10
          · subst h10'; rw [h10]; cases !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) <;>
              cases !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) <;> cases (w11Of idx).testBit 20 <;> rfl
          · by_cases h15' : p = 15
            · subst h15'; rw [h15]; cases !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) <;>
                cases ((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) <;> cases (w11Of idx).testBit 20 <;> rfl
            · by_cases h17' : p = 17
              · subst h17'; rw [h17]; cases !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) <;>
                  cases !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) <;> cases (w11Of idx).testBit 20 <;> rfl
              · by_cases h30' : p = 30
                · subst h30'; rw [h30]; cases !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) <;>
                    cases !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) <;> cases (w11Of idx).testBit 20 <;> rfl
                · have hm : (0x400284c1 : Nat).testBit p = false := by
                    have hall : (List.range 32).all (fun x =>
                        x == 0 || x == 6 || x == 7 || x == 10 || x == 15 || x == 17 || x == 30 ||
                        !(0x400284c1 : Nat).testBit x) = true := by decide
                    have hx := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
                    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx
                    rcases hx with ((((((h|h)|h)|h)|h)|h)|h)|h
                    · exact absurd h h0'
                    · exact absurd h h6'
                    · exact absurd h h7'
                    · exact absurd h h10'
                    · exact absurd h h15'
                    · exact absurd h h17'
                    · exact absurd h h30'
                    · exact h
                  rw [hm, Bool.and_false, hrhs_bit p hp h0' h7' h10' h15' h17']
  · have hm : (0x400284c1 : Nat) < 2 ^ p :=
      Nat.lt_of_lt_of_le (by decide : 0x400284c1 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 : (if !((w11Of idx).testBit 25 ^^ (w11Of idx).testBit 10) then 0x80 else 0) < 2 ^ p := by
      split <;> exact Nat.lt_of_lt_of_le (by decide : _ < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (if !((w11Of idx).testBit 22 ^^ (w11Of idx).testBit 1) then 0x8000 else 0) < 2 ^ p := by
      split <;> exact Nat.lt_of_lt_of_le (by decide : _ < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : (if (w11Of idx).testBit 20 then 0x20000 else 0) < 2 ^ p := by
      split <;> exact Nat.lt_of_lt_of_le (by decide : _ < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
    have h4 : (0x401 : Nat) < 2 ^ p :=
      Nat.lt_of_lt_of_le (by decide : 0x401 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hm, Bool.and_false,
        Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2,
        Nat.testBit_lt_two_pow h3, Nat.testBit_lt_two_pow h4]; rfl

private def loTerm (r b22 w25 lo : Nat) : Nat :=
  let b1 := bitOf lo 1
  let b10 := bitOf lo 5
  let p19 := (if r = 1 then 1 else 0) ^^^ b1 ^^^ b22
  let p20 := (if r = 2 then 1 else 0) ^^^ b1 ^^^ b22
  let p25 := w25 ^^^ b10
  let pat := p19 * 4 + p20 * 2 + p25
  fld 13 + fld 8 + fld pat + (if pat = 5 then (if r = 1 then fld 12 else fld 11) else 0)

private def patDCheck (r b1 b10 b22 w25 : Nat) : Bool :=
  let p19 := (if r = 1 then 1 else 0) ^^^ b1 ^^^ b22
  let p20 := (if r = 2 then 1 else 0) ^^^ b1 ^^^ b22
  let p25 := w25 ^^^ b10
  let pat := p19 * 4 + p20 * 2 + p25
  let d := sub32 0x400284c1 (2 * ((if w25 ^^^ b10 == 0 then 0x80 else 0) +
             (if b22 ^^^ b1 == 0 then 0x8000 else 0) +
             (if (if r = 2 then 1 else 0) == 1 then 0x20000 else 0) + 0x401))
  expectedD pat d &&
    ((pat == 5 && d == 0x3ffe7cbf) == (pat == 5 && r == 2)) &&
    ((pat == 5 && d == 0x40017cbf) == (pat == 5 && r == 1))

private theorem patDCheck_all (r b1 b10 b22 w25 : Nat)
    (hr : r = 1 ∨ r = 2) (hb1 : b1 < 2) (hb10 : b10 < 2) (hb22 : b22 < 2) (hw25 : w25 < 2) :
    expectedD (((if r = 1 then 1 else 0) ^^^ b1 ^^^ b22) * 4 +
               ((if r = 2 then 1 else 0) ^^^ b1 ^^^ b22) * 2 + (w25 ^^^ b10))
      (sub32 0x400284c1 (2 * ((if w25 ^^^ b10 == 0 then 0x80 else 0) +
         (if b22 ^^^ b1 == 0 then 0x8000 else 0) +
         (if (if r = 2 then 1 else 0) == 1 then 0x20000 else 0) + 0x401))) = true ∧
    ((((if r = 1 then 1 else 0) ^^^ b1 ^^^ b22) * 4 +
      ((if r = 2 then 1 else 0) ^^^ b1 ^^^ b22) * 2 + (w25 ^^^ b10)) = 5 →
      ((sub32 0x400284c1 (2 * ((if w25 ^^^ b10 == 0 then 0x80 else 0) +
         (if b22 ^^^ b1 == 0 then 0x8000 else 0) +
         (if (if r = 2 then 1 else 0) == 1 then 0x20000 else 0) + 0x401))) = 0x3ffe7cbf ↔ r = 2) ∧
      ((sub32 0x400284c1 (2 * ((if w25 ^^^ b10 == 0 then 0x80 else 0) +
         (if b22 ^^^ b1 == 0 then 0x8000 else 0) +
         (if (if r = 2 then 1 else 0) == 1 then 0x20000 else 0) + 0x401))) = 0x40017cbf ↔ r = 1)) := by
  have hall : ∀ b1' < 2, ∀ b10' < 2, ∀ b22' < 2, ∀ w25' < 2,
      patDCheck 1 b1' b10' b22' w25' = true ∧ patDCheck 2 b1' b10' b22' w25' = true := by
    decide +kernel
  have h := hall b1 hb1 b10 hb10 b22 hb22 w25 hw25
  have hok : patDCheck r b1 b10 b22 w25 = true := by
    rcases hr with rfl | rfl
    · exact h.1
    · exact h.2
  unfold patDCheck at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨he, h1⟩, h2⟩ := hok
  refine ⟨he, fun hpat => ⟨?_, ?_⟩⟩
  · simp only [hpat, beq_self_eq_true, Bool.true_and] at h1
    cases hb : (sub32 0x400284c1 (2 * ((if w25 ^^^ b10 == 0 then 0x80 else 0) +
        (if b22 ^^^ b1 == 0 then 0x8000 else 0) +
        (if (if r = 2 then 1 else 0) == 1 then 0x20000 else 0) + 0x401)) == 0x3ffe7cbf) <;>
    cases hr' : (r == 2) <;> simp_all
  · simp only [hpat, beq_self_eq_true, Bool.true_and] at h2
    cases hb : (sub32 0x400284c1 (2 * ((if w25 ^^^ b10 == 0 then 0x80 else 0) +
        (if b22 ^^^ b1 == 0 then 0x8000 else 0) +
        (if (if r = 2 then 1 else 0) == 1 then 0x20000 else 0) + 0x401)) == 0x40017cbf) <;>
    cases hr' : (r == 1) <;> simp_all

private theorem itemPacked_eval (lo i r : Nat) (hlo : lo < 64) (hi : i < 256) (hr : r < 4) :
    itemPacked (lo + 64 * (4 * i + r)) =
      if r = 0 ∨ r = 3 then fld 13
      else loTerm r (bitOf (kpHi13 (4 * i + r)) 3) (bitOf (wHi13 (4 * i + r)) 6) lo := by
  let hidx := 4 * i + r
  have hhlt : hidx < 1024 := by omega
  have hloOk := loOk_all lo hlo
  have hch := hiChunkOk_all i hi
  simp only [loOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hloOk
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hk11⟩, hkp11⟩, hb8⟩ := hloOk
  simp only [hiChunkOk, Bool.and_eq_true] at hch
  have hhiOk : hiOk1 hidx = true := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · exact hch.1.1.1.1.1
    · exact hch.1.1.1.1.2
    · exact hch.1.1.1.2
    · exact hch.1.1.2
  have ⟨hkpm, hkpd⟩ := kp_of_split lo hidx hlo
  have hwm := w11Of_mod19 lo hidx hlo
  have hwd := w11Of_div19 lo hidx hlo
  have hzc : (w11Of (lo + 64 * hidx) + 0xebfbcaa8) % 4294967296 =
      w11Of (lo + 64 * hidx) ^^^ 0x14044aa8 := by
    have hbv : BitVec.ofNat 32 (w11Of (lo + 64 * hidx)) &&& 0x14044aa8#32 = 0x14044000#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, pow2_32,
          Nat.mod_eq_of_lt (w11Of_lt_4294967296 _),
          show (0x14044aa8#32 : BitVec 32).toNat = 0x14044aa8 by decide,
          show (0x14044000#32 : BitVec 32).toNat = 0x14044000 by decide,
          w11Of_mask_eq]
    have h := congrArg BitVec.toNat (zero_carry (BitVec.ofNat 32 (w11Of (lo + 64 * hidx))) hbv)
    rw [BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat, pow2_32,
        Nat.mod_eq_of_lt (w11Of_lt_4294967296 _),
        show (0xebfbcaa8#32 : BitVec 32).toNat = 0xebfbcaa8 by decide,
        show (0x14044aa8#32 : BitVec 32).toNat = 0x14044aa8 by decide] at h
    exact h
  have hhi19 : ∀ kp, kp % 524288 = kpLo19 lo → kp / 524288 = kpHi13 hidx →
      ((kp >>> 11) &&& 0x7ffff) = 0xa9 + 256 * (kpHi13 hidx % 2048) := by
    intro kp hm hd
    have hkp11' : kpLo19 lo / 2048 = 0xa9 := by
      change kpLo19 lo / 2 ^ 11 = 0xa9
      rw [← Nat.shiftRight_eq_div_pow]
      exact hkp11
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 11 = 2048 by decide]
    have : kp / 2048 = 0xa9 + 256 * kpHi13 hidx := by
      have hdiv := Nat.div_add_mod kp 524288
      rw [hm, hd] at hdiv
      have hlt : kpLo19 lo < 524288 := by dsimp only [kpLo19]; exact Nat.mod_lt _ (by decide)
      omega
    rw [this]
    have hmask : (0x7ffff : Nat) = 2 ^ 19 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 19 = 524288 by decide]
    omega
  have hhid_eq : ∀ kp, kp % 524288 = kpLo19 lo → kp / 524288 = kpHi13 hidx →
      ((((kp >>> 11) &&& 0x7ffff) + 0x80000 - 0x009a9) % 0x80000 &&& (0x7ffff - 0x1800)) =
        (((kpHi13 hidx + 0x800 - 0x09) % 0x800 &&& (0x7ff - 0x18)) * 256) := by
    intro kp hm hd
    rw [hhi19 kp hm hd]
    have h1 : (0xa9 + 256 * (kpHi13 hidx % 2048) + 0x80000 - 0x009a9) % 0x80000 =
        ((kpHi13 hidx + 0x800 - 0x09) % 0x800) * 256 := by omega
    rw [h1]
    apply Nat.eq_of_testBit_eq; intro p
    rw [Nat.testBit_and]
    by_cases hp : p < 8
    · rw [show (256 : Nat) = 2 ^ 8 by decide,
          Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
      simp [show ¬(8 ≤ p) by omega]
    · rw [show (256 : Nat) = 2 ^ 8 by decide,
          Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_and]
      have hmask : (0x7ffff - 0x1800 : Nat).testBit p = (0x7ff - 0x18 : Nat).testBit (p - 8) := by
        have hdiv : (0x7ffff - 0x1800 : Nat) / 2 ^ 8 = 0x7ff - 0x18 := by decide
        rw [← hdiv, Nat.testBit_div_two_pow, show p - 8 + 8 = p by omega]
      simp [show 8 ≤ p by omega, hmask]
  unfold itemPacked
  dsimp only
  have hbit_lo : ∀ k, k < 19 → bitOf (w11Of (lo + 64 * hidx)) k = bitOf (wLo19 lo) k := by
    intro k hk; unfold bitOf
    rw [← hwm, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.and_one_is_mod, Nat.and_one_is_mod,
        show (524288 : Nat) = 2 ^ k * 2 ^ (19 - k) by
          rw [← Nat.pow_add, show k + (19 - k) = 19 by omega],
        Nat.mod_mul_right_div_self]
    have h2dvd : 2 ∣ 2 ^ (19 - k) := by rw [show 19 - k = (18 - k) + 1 by omega, Nat.pow_succ]; omega
    exact (Nat.mod_mod_of_dvd _ h2dvd).symm
  have hbit_hi : ∀ k, bitOf (w11Of (lo + 64 * hidx)) (19 + k) = bitOf (wHi13 hidx) k := by
    intro k; unfold bitOf
    rw [← hwd, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.pow_add, show (2 : Nat) ^ 19 = 524288 by decide, Nat.div_div_eq_div_mul]
  have hkpbit_lo : ∀ k, k < 19 →
      bitOf (sub32 0x3a37aad3 ((sub32 0xb98c6c6c (maj 0x1fea9e05 0xd614219a (sub32 0xb1281ff8 (w11Of (lo + 64 * hidx)))) +
        ch 0xb2d3f140 0xd2b083b0 ((sub32 0xb1281ff8 (w11Of (lo + 64 * hidx)) + 0x71deee26) % 4294967296)) % 4294967296)) k =
      bitOf (kpLo19 lo) k := by
    intro k hk; unfold bitOf
    rw [← hkpm, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.and_one_is_mod, Nat.and_one_is_mod,
        show (524288 : Nat) = 2 ^ k * 2 ^ (19 - k) by
          rw [← Nat.pow_add, show k + (19 - k) = 19 by omega],
        Nat.mod_mul_right_div_self]
    have h2dvd : 2 ∣ 2 ^ (19 - k) := by rw [show 19 - k = (18 - k) + 1 by omega, Nat.pow_succ]; omega
    exact (Nat.mod_mod_of_dvd _ h2dvd).symm
  have hkpbit_hi : ∀ k,
      bitOf (sub32 0x3a37aad3 ((sub32 0xb98c6c6c (maj 0x1fea9e05 0xd614219a (sub32 0xb1281ff8 (w11Of (lo + 64 * hidx)))) +
        ch 0xb2d3f140 0xd2b083b0 ((sub32 0xb1281ff8 (w11Of (lo + 64 * hidx)) + 0x71deee26) % 4294967296)) % 4294967296)) (19 + k) =
      bitOf (kpHi13 hidx) k := by
    intro k; unfold bitOf
    rw [← hkpd, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.pow_add, show (2 : Nat) ^ 19 = 524288 by decide, Nat.div_div_eq_div_mul]
  have hk11_eq : (sub32 0x3a37aad3 ((sub32 0xb98c6c6c (maj 0x1fea9e05 0xd614219a (sub32 0xb1281ff8 (w11Of (lo + 64 * hidx)))) +
      ch 0xb2d3f140 0xd2b083b0 ((sub32 0xb1281ff8 (w11Of (lo + 64 * hidx)) + 0x71deee26) % 4294967296)) % 4294967296)) &&& 0x7ff =
      kpLo19 lo &&& 0x7ff := by
    rw [show (0x7ff : Nat) = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.and_two_pow_sub_one_eq_mod, ← hkpm, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 11 ∣ 524288)]
  have hzce : ((w11Of (lo + 64 * hidx) + 0xebfbcaa8) % 4294967296 ==
      w11Of (lo + 64 * hidx) ^^^ 0x14044aa8) = true := beq_iff_eq.mpr hzc
  rw [hhid_eq _ hkpm hkpd, hk11_eq, hzce]
  simp only [↓reduceIte, Nat.add_zero]
  unfold hiOk1 at hhiOk
  dsimp only at hhiOk
  have hrm : hidx % 4 = r := by omega
  rw [hrm] at hhiOk
  by_cases hr03 : r = 0 ∨ r = 3
  · rw [if_pos hr03]
    have hnot : (r == 1 || r == 2) = false := by rcases hr03 with rfl | rfl <;> rfl
    rw [hnot] at hhiOk
    have hne : ((kpHi13 hidx + 0x800 - 0x09) % 0x800 &&& (0x7ff - 0x18)) ≠ 0 := by
      simpa [Bool.false_eq_true] using hhiOk
    have hmul_ne : (((kpHi13 hidx + 0x800 - 0x09) % 0x800 &&& (0x7ff - 0x18)) * 256 == 0) = false :=
      beq_false_of_ne (by omega)
    simp only [hmul_ne, Bool.false_and, Bool.not_false, ↓reduceIte]
  · rw [if_neg hr03]
    have hr12 : r = 1 ∨ r = 2 := by omega
    have hyes : (r == 1 || r == 2) = true := by rcases hr12 with rfl | rfl <;> rfl
    rw [hyes] at hhiOk
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhiOk
    obtain ⟨hinH, ⟨⟨⟨hw22, hw23⟩, hti1⟩, hti4⟩⟩ := hhiOk
    have hinH' : (((kpHi13 hidx + 0x800 - 0x09) % 0x800 &&& (0x7ff - 0x18)) * 256 == 0) = true :=
      beq_iff_eq.mpr (by rw [hinH, Nat.zero_mul])
    have hk11' : (kpLo19 lo &&& 0x7ff == 0x6e1 || kpLo19 lo &&& 0x7ff == 0x7e1) = true := hk11
    simp only [hinH', hk11', Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hb1_eq : bitOf (w11Of (lo + 64 * hidx)) 1 = bitOf lo 1 := by
      rw [hbit_lo 1 (by decide)]; unfold bitOf wLo19
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.and_one_is_mod, Nat.and_one_is_mod]
      have : ((0x14044000 ||| scatter lo) % 524288).testBit 1 = lo.testBit 1 := by
        rw [← pow2_19, Nat.testBit_mod_two_pow, Nat.testBit_or, scatter_testBit,
            show (0x14044000 : Nat).testBit 1 = false by decide]
        simp
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at this
      have ha : (0x14044000 ||| scatter lo) % 524288 / 2 ^ 1 % 2 < 2 := Nat.mod_lt _ (by decide)
      have hb' : lo / 2 ^ 1 % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    have hb10_eq : bitOf (w11Of (lo + 64 * hidx)) 10 = bitOf lo 5 := by
      rw [hbit_lo 10 (by decide)]; unfold bitOf wLo19
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.and_one_is_mod, Nat.and_one_is_mod]
      have : ((0x14044000 ||| scatter lo) % 524288).testBit 10 = lo.testBit 5 := by
        rw [← pow2_19, Nat.testBit_mod_two_pow, Nat.testBit_or, scatter_testBit,
            show (0x14044000 : Nat).testBit 10 = false by decide]
        simp
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at this
      have ha : (0x14044000 ||| scatter lo) % 524288 / 2 ^ 10 % 2 < 2 := Nat.mod_lt _ (by decide)
      have hb' : lo / 2 ^ 5 % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    have hw19_eq : bitOf (w11Of (lo + 64 * hidx)) 19 = if r = 1 then 1 else 0 := by
      rw [hbit_hi 0]; unfold bitOf wHi13
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have : ((0x14044000 ||| scatter (64 * hidx)) / 524288).testBit 0 = (r == 1) := by
        rw [← pow2_19, Nat.testBit_div_two_pow, Nat.testBit_or, scatter_testBit,
            show (0x14044000 : Nat).testBit (19 + 0) = false by decide]
        have h64 : (64 * hidx).testBit 6 = (r == 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 6 = 64 by decide,
              Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
          rcases hr12 with rfl | rfl <;> simp [hidx] <;> omega
        simp [h64]
      rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 0 = 1 by decide, Nat.div_one] at this
      rcases hr12 with rfl | rfl <;> simp at this ⊢ <;> omega
    have hw20_eq : bitOf (w11Of (lo + 64 * hidx)) 20 = if r = 2 then 1 else 0 := by
      rw [hbit_hi 1]; unfold bitOf wHi13
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have : ((0x14044000 ||| scatter (64 * hidx)) / 524288).testBit 1 = (r == 2) := by
        rw [← pow2_19, Nat.testBit_div_two_pow, Nat.testBit_or, scatter_testBit,
            show (0x14044000 : Nat).testBit (19 + 1) = false by decide]
        have h64 : (64 * hidx).testBit 7 = (r == 2) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 7 = 64 * 2 by decide,
              ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
          rcases hr12 with rfl | rfl <;> simp [hidx] <;> omega
        simp [h64]
      rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 1 = 2 by decide] at this
      rcases hr12 with rfl | rfl <;> simp at this ⊢ <;> omega
    have hsh29 : w11Of (lo + 64 * hidx) >>> 29 = wHi13 hidx >>> 10 := by
      rw [← hwd, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          show (524288 : Nat) = 2 ^ 19 by decide,
          Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [hbit_lo 8 (by decide), hkpbit_lo 8 (by decide), hbit_hi 3, hbit_hi 4, hbit_hi 6,
        hkpbit_hi 3, hkpbit_hi 4, hkpbit_hi 12,
        hb1_eq, hb10_eq, hw19_eq, hw20_eq, hsh29]
    have hb8' : bitOf (wLo19 lo) 8 = bitOf (kpLo19 lo) 8 := hb8
    have hokF_val : (bitOf (wLo19 lo) 8 == bitOf (kpLo19 lo) 8 &&
        bitOf (wHi13 hidx) 3 == bitOf (kpHi13 hidx) 3 &&
        bitOf (wHi13 hidx) 4 == (bitOf (kpHi13 hidx) 3 ^^^ bitOf (kpHi13 hidx) 4) &&
        decide (1 ≤ ((wHi13 hidx >>> 10) ^^^ (bitOf (kpHi13 hidx) 12 <<< 2)) &&& 7) &&
        decide ((((wHi13 hidx >>> 10) ^^^ (bitOf (kpHi13 hidx) 12 <<< 2)) &&& 7) ≤ 4)) = true := by
      simp [hb8', hw22, hw23, hti1, hti4]
    rw [hokF_val]
    simp only [↓reduceIte, Nat.add_zero]
    have hd_eq : sub32 (sg0 ((w11Of (lo + 64 * hidx) + 0xebfbcaa8) % 4294967296)) (sg0 (w11Of (lo + 64 * hidx))) =
        sub32 0x400284c1 (2 * ((if bitOf (wHi13 hidx) 6 ^^^ bitOf lo 5 == 0 then 0x80 else 0) +
          (if bitOf (kpHi13 hidx) 3 ^^^ bitOf lo 1 == 0 then 0x8000 else 0) +
          (if (if r = 2 then 1 else 0) == 1 then 0x20000 else 0) + 0x401)) := by
      have hs := sg0_diff_w11 (lo + 64 * hidx)
      dsimp only at hs
      rw [sg0_w11_and_mask, hbit_hi 6, hbit_hi 3, hb10_eq, hb1_eq, hw20_eq, hw22] at hs
      exact hs
    rw [hd_eq]
    have hlo1_lt : bitOf lo 1 < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hlo5_lt : bitOf lo 5 < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hb22_lt : bitOf (kpHi13 hidx) 3 < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hw25_lt : bitOf (wHi13 hidx) 6 < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have ⟨hexp, hd5⟩ := patDCheck_all r (bitOf lo 1) (bitOf lo 5) (bitOf (kpHi13 hidx) 3)
      (bitOf (wHi13 hidx) 6) hr12 hlo1_lt hlo5_lt hb22_lt hw25_lt
    rw [hexp]
    simp only [↓reduceIte, Nat.add_zero]
    unfold loTerm
    dsimp only [hidx]
    have hpat_def : ∀ (x : Nat), (x = 5) ∨ ¬(x = 5) := fun x => Classical.em _
    rcases hr12 with rfl | rfl
    · by_cases hpat : (1 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 1)) 3) * 4 +
          (0 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 1)) 3) * 2 +
          (bitOf (wHi13 (4 * i + 1)) 6 ^^^ bitOf lo 5) = 5
      · have ⟨hd11, hd12⟩ := hd5 (by simpa [hidx] using hpat)
        have hne : sub32 0x400284c1 (2 * ((if bitOf (wHi13 (4 * i + 1)) 6 ^^^ bitOf lo 5 == 0 then 0x80 else 0) +
            (if bitOf (kpHi13 (4 * i + 1)) 3 ^^^ bitOf lo 1 == 0 then 0x8000 else 0) +
            (if (if (1 : Nat) = 2 then 1 else 0) == 1 then 0x20000 else 0) + 0x401)) ≠ 0x3ffe7cbf := by
          intro heq; have := hd11.mp (by simpa [hidx] using heq); omega
        have heq12 := hd12.mpr rfl
        have hne' : (sub32 0x400284c1 (2 * ((if bitOf (wHi13 (4 * i + 1)) 6 ^^^ bitOf lo 5 == 0 then 0x80 else 0) +
            (if bitOf (kpHi13 (4 * i + 1)) 3 ^^^ bitOf lo 1 == 0 then 0x8000 else 0) + 0x401)) == 0x3ffe7cbf) = false :=
          beq_false_of_ne (by simpa using hne)
        have heq12' : (sub32 0x400284c1 (2 * ((if bitOf (wHi13 (4 * i + 1)) 6 ^^^ bitOf lo 5 == 0 then 0x80 else 0) +
            (if bitOf (kpHi13 (4 * i + 1)) 3 ^^^ bitOf lo 1 == 0 then 0x8000 else 0) + 0x401)) == 0x40017cbf) = true :=
          beq_iff_eq.mpr (by simpa [hidx] using heq12)
        have hpat_b : ((1 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 1)) 3) * 4 +
            (0 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 1)) 3) * 2 +
            (bitOf (wHi13 (4 * i + 1)) 6 ^^^ bitOf lo 5) == 5) = true := beq_iff_eq.mpr hpat
        simp only [↓reduceIte, Nat.reduceEqDiff, Nat.add_zero, hpat, hpat_b,
                   show (0 == 1) = false from rfl, show (5 == 5) = true from rfl,
                   Bool.false_eq_true, Bool.true_and, hne', heq12',
                   Bool.and_false, Nat.beq_refl]
      · have hpat_b : ((1 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 1)) 3) * 4 +
            (0 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 1)) 3) * 2 +
            (bitOf (wHi13 (4 * i + 1)) 6 ^^^ bitOf lo 5) == 5) = false := beq_false_of_ne hpat
        simp only [↓reduceIte, Nat.reduceEqDiff, Nat.add_zero, hpat, hpat_b,
                   Bool.false_and, Bool.false_eq_true]
    · by_cases hpat : (0 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 2)) 3) * 4 +
          (1 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 2)) 3) * 2 +
          (bitOf (wHi13 (4 * i + 2)) 6 ^^^ bitOf lo 5) = 5
      · have ⟨hd11, hd12⟩ := hd5 (by simpa [hidx] using hpat)
        have hne : sub32 0x400284c1 (2 * ((if bitOf (wHi13 (4 * i + 2)) 6 ^^^ bitOf lo 5 == 0 then 0x80 else 0) +
            (if bitOf (kpHi13 (4 * i + 2)) 3 ^^^ bitOf lo 1 == 0 then 0x8000 else 0) +
            (if (if (2 : Nat) = 2 then 1 else 0) == 1 then 0x20000 else 0) + 0x401)) ≠ 0x40017cbf := by
          intro heq; have := hd12.mp (by simpa [hidx] using heq); omega
        have heq11 := hd11.mpr rfl
        have hne' : (sub32 0x400284c1 (2 * ((if bitOf (wHi13 (4 * i + 2)) 6 ^^^ bitOf lo 5 == 0 then 0x80 else 0) +
            (if bitOf (kpHi13 (4 * i + 2)) 3 ^^^ bitOf lo 1 == 0 then 0x8000 else 0) +
            0x20000 + 0x401)) == 0x40017cbf) = false :=
          beq_false_of_ne (by simpa using hne)
        have heq11' : (sub32 0x400284c1 (2 * ((if bitOf (wHi13 (4 * i + 2)) 6 ^^^ bitOf lo 5 == 0 then 0x80 else 0) +
            (if bitOf (kpHi13 (4 * i + 2)) 3 ^^^ bitOf lo 1 == 0 then 0x8000 else 0) +
            0x20000 + 0x401)) == 0x3ffe7cbf) = true :=
          beq_iff_eq.mpr (by simpa [hidx] using heq11)
        have hpat_b : ((0 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 2)) 3) * 4 +
            (1 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 2)) 3) * 2 +
            (bitOf (wHi13 (4 * i + 2)) 6 ^^^ bitOf lo 5) == 5) = true := beq_iff_eq.mpr hpat
        simp only [↓reduceIte, Nat.reduceEqDiff, Nat.add_zero, hpat, hpat_b,
                   show (1 == 1) = true from rfl, show (5 == 5) = true from rfl,
                   Bool.true_and, hne', heq11',
                   Bool.and_false, Bool.false_eq_true, Nat.beq_refl]
      · have hpat_b : ((0 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 2)) 3) * 4 +
            (1 ^^^ bitOf lo 1 ^^^ bitOf (kpHi13 (4 * i + 2)) 3) * 2 +
            (bitOf (wHi13 (4 * i + 2)) 6 ^^^ bitOf lo 5) == 5) = false := beq_false_of_ne hpat
        simp only [↓reduceIte, Nat.reduceEqDiff, Nat.add_zero, hpat, hpat_b,
                   Bool.false_and, Bool.false_eq_true]

private def chunkVal : Nat :=
  fld 2 * 32 + fld 3 * 32 + fld 4 * 32 + fld 5 * 32 + fld 8 * 128 +
  fld 11 * 16 + fld 12 * 16 + fld 13 * 256

private theorem foldl_range_add_init (n : Nat) (f : Nat → Nat) (a : Nat) :
    (List.range n).foldl (fun s x => s + f x) a = a + (List.range n).foldl (fun s x => s + f x) 0 := by
  induction n generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, ih a, Nat.add_assoc]

private theorem foldl_range_const (n c : Nat) :
    (List.range n).foldl (fun s _ => s + c) 0 = n * c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Nat.succ_mul]

private theorem foldl_range_congr (n : Nat) (f g : Nat → Nat) (a : Nat)
    (h : ∀ x, x < n → f x = g x) :
    (List.range n).foldl (fun s x => s + f x) a = (List.range n).foldl (fun s x => s + g x) a := by
  have aux : ∀ (l : List Nat) (a : Nat), (∀ x ∈ l, f x = g x) →
      l.foldl (fun s x => s + f x) a = l.foldl (fun s x => s + g x) a := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro a hl
      simp only [List.foldl_cons, hl x (List.mem_cons_self ..)]
      exact ih _ (fun y hy => hl y (List.mem_cons_of_mem x hy))
  exact aux (List.range n) a (fun x hx => h x (List.mem_range.mp hx))

private theorem foldl_range_add (a b : Nat) (f : Nat → Nat) :
    (List.range (a + b)).foldl (fun s x => s + f x) 0 =
      (List.range a).foldl (fun s x => s + f x) 0 +
      (List.range b).foldl (fun s x => s + f (a + x)) 0 := by
  rw [List.range_add, List.foldl_append, List.foldl_map, foldl_range_add_init]

private theorem bitOf_lo1_4q (q r : Nat) (hr : r < 4) :
    bitOf (4 * q + r) 1 = if r < 2 then 0 else 1 := by
  unfold bitOf
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1 = 2 by decide, Nat.and_one_is_mod]
  split <;> omega

private theorem foldl_range_lo1_32 (g : Nat → Nat) :
    (List.range 32).foldl (fun a x => a + g (bitOf x 1)) 0 = 16 * (g 0 + g 1) := by
  have h4 : ∀ q, (List.range 4).foldl (fun a r => a + g (bitOf (4 * q + r) 1)) 0 = 2 * (g 0 + g 1) := by
    intro q
    have h0 : bitOf (4 * q + 0) 1 = 0 := bitOf_lo1_4q q 0 (by decide)
    have h1 : bitOf (4 * q + 1) 1 = 0 := bitOf_lo1_4q q 1 (by decide)
    have h2 : bitOf (4 * q + 2) 1 = 1 := bitOf_lo1_4q q 2 (by decide)
    have h3 : bitOf (4 * q + 3) 1 = 1 := bitOf_lo1_4q q 3 (by decide)
    change 0 + g (bitOf (4 * q + 0) 1) + g (bitOf (4 * q + 1) 1) +
        g (bitOf (4 * q + 2) 1) + g (bitOf (4 * q + 3) 1) = 2 * (g 0 + g 1)
    rw [h0, h1, h2, h3]; omega
  have hblocks : ∀ k, (List.range (4 * k)).foldl (fun a x => a + g (bitOf x 1)) 0 = k * (2 * (g 0 + g 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) = 4 * m + 4 by omega, foldl_range_add (4 * m) 4, ih, h4 m,
          ← Nat.succ_mul]
  rw [show (32 : Nat) = 4 * 8 from rfl, hblocks 8]; omega

private theorem foldl_range_lo15_64 (g : Nat → Nat → Nat) :
    (List.range 64).foldl (fun a lo => a + g (bitOf lo 1) (bitOf lo 5)) 0 =
      16 * (g 0 0 + g 1 0 + g 0 1 + g 1 1) := by
  rw [show (64 : Nat) = 32 + 32 from rfl, foldl_range_add 32 32]
  have hlo : (List.range 32).foldl (fun a lo => a + g (bitOf lo 1) (bitOf lo 5)) 0 =
      16 * (g 0 0 + g 1 0) := by
    rw [foldl_range_congr 32 (fun lo => g (bitOf lo 1) (bitOf lo 5)) (fun lo => g (bitOf lo 1) 0) 0
          (fun lo hlo => by
            have hb5 : bitOf lo 5 = 0 := by
              unfold bitOf; rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, show (2 : Nat) ^ 5 = 32 by decide]; omega
            rw [hb5])]
    exact foldl_range_lo1_32 (fun b1 => g b1 0)
  have hhi : (List.range 32).foldl (fun a lo => a + g (bitOf (32 + lo) 1) (bitOf (32 + lo) 5)) 0 =
      16 * (g 0 1 + g 1 1) := by
    rw [foldl_range_congr 32 (fun lo => g (bitOf (32 + lo) 1) (bitOf (32 + lo) 5)) (fun lo => g (bitOf lo 1) 1) 0
          (fun lo hlo => by
            have hb1 : bitOf (32 + lo) 1 = bitOf lo 1 := by
              unfold bitOf; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                Nat.and_one_is_mod, Nat.and_one_is_mod, show (2 : Nat) ^ 1 = 2 by decide]; omega
            have hb5 : bitOf (32 + lo) 5 = 1 := by
              unfold bitOf; rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, show (2 : Nat) ^ 5 = 32 by decide]; omega
            rw [hb1, hb5])]
    exact foldl_range_lo1_32 (fun b1 => g b1 1)
  rw [hlo, hhi]; omega

private def loTermBits (r b22 w25 b1 b10 : Nat) : Nat :=
  let p19 := (if r = 1 then 1 else 0) ^^^ b1 ^^^ b22
  let p20 := (if r = 2 then 1 else 0) ^^^ b1 ^^^ b22
  let p25 := w25 ^^^ b10
  let pat := p19 * 4 + p20 * 2 + p25
  fld 13 + fld 8 + fld pat + (if pat = 5 then (if r = 1 then fld 12 else fld 11) else 0)

private theorem loSum_r1 (b22 w25 : Nat) (hb : b22 < 2) (hw : w25 < 2) :
    (List.range 64).foldl (fun a lo => a + loTerm 1 b22 w25 lo) 0 =
      fld 2 * 16 + fld 3 * 16 + fld 4 * 16 + fld 5 * 16 + fld 8 * 64 + fld 12 * 16 + fld 13 * 64 := by
  change (List.range 64).foldl (fun a lo => a + loTermBits 1 b22 w25 (bitOf lo 1) (bitOf lo 5)) 0 = _
  rw [foldl_range_lo15_64 (loTermBits 1 b22 w25)]
  match b22, w25 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
    simp only [loTermBits, ↓reduceIte, Nat.reduceEqDiff, Nat.xor_zero, Nat.reduceXor, Nat.reduceAdd, Nat.reduceMul]
    generalize fld 2 = f2; generalize fld 3 = f3; generalize fld 4 = f4; generalize fld 5 = f5
    generalize fld 8 = f8; generalize fld 12 = f12; generalize fld 13 = f13; omega
  | _ + 2, _ | _, _ + 2 => omega

private theorem loSum_r2 (b22 w25 : Nat) (hb : b22 < 2) (hw : w25 < 2) :
    (List.range 64).foldl (fun a lo => a + loTerm 2 b22 w25 lo) 0 =
      fld 2 * 16 + fld 3 * 16 + fld 4 * 16 + fld 5 * 16 + fld 8 * 64 + fld 11 * 16 + fld 13 * 64 := by
  change (List.range 64).foldl (fun a lo => a + loTermBits 2 b22 w25 (bitOf lo 1) (bitOf lo 5)) 0 = _
  rw [foldl_range_lo15_64 (loTermBits 2 b22 w25)]
  match b22, w25 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
    simp only [loTermBits, ↓reduceIte, Nat.reduceEqDiff, Nat.xor_zero, Nat.reduceXor, Nat.reduceAdd, Nat.reduceMul]
    generalize fld 2 = f2; generalize fld 3 = f3; generalize fld 4 = f4; generalize fld 5 = f5
    generalize fld 8 = f8; generalize fld 11 = f11; generalize fld 13 = f13; omega
  | _ + 2, _ | _, _ + 2 => omega

private theorem chunkSum_r0 (i : Nat) (hi : i < 256) :
    (List.range 64).foldl (fun a lo => a + itemPacked (i * 256 + lo)) 0 = 64 * fld 13 := by
  rw [foldl_range_congr 64 (fun lo => itemPacked (i * 256 + lo)) (fun _ => fld 13) 0 (fun lo hlo => by
    have hev := itemPacked_eval lo i 0 hlo hi (by decide)
    rw [show lo + 64 * (4 * i + 0) = i * 256 + lo by omega, if_pos (Or.inl rfl)] at hev
    exact hev)]
  exact foldl_range_const 64 (fld 13)

private theorem chunkSum_r3 (i : Nat) (hi : i < 256) :
    (List.range 64).foldl (fun a lo => a + itemPacked (i * 256 + (192 + lo))) 0 = 64 * fld 13 := by
  rw [foldl_range_congr 64 (fun lo => itemPacked (i * 256 + (192 + lo))) (fun _ => fld 13) 0 (fun lo hlo => by
    have hev := itemPacked_eval lo i 3 hlo hi (by decide)
    rw [show lo + 64 * (4 * i + 3) = i * 256 + (192 + lo) by omega, if_pos (Or.inr rfl)] at hev
    exact hev)]
  exact foldl_range_const 64 (fld 13)

private theorem chunkSum_r1 (i : Nat) (hi : i < 256) :
    (List.range 64).foldl (fun a lo => a + itemPacked (i * 256 + (64 + lo))) 0 =
      fld 2 * 16 + fld 3 * 16 + fld 4 * 16 + fld 5 * 16 + fld 8 * 64 + fld 12 * 16 + fld 13 * 64 := by
  have hb22 : bitOf (kpHi13 (4 * i + 1)) 3 < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  have hw25 : bitOf (wHi13 (4 * i + 1)) 6 < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  rw [foldl_range_congr 64 (fun lo => itemPacked (i * 256 + (64 + lo)))
        (loTerm 1 (bitOf (kpHi13 (4 * i + 1)) 3) (bitOf (wHi13 (4 * i + 1)) 6)) 0 (fun lo hlo => by
    have hev := itemPacked_eval lo i 1 hlo hi (by decide)
    rw [show lo + 64 * (4 * i + 1) = i * 256 + (64 + lo) by omega,
        if_neg (by decide : ¬((1 : Nat) = 0 ∨ 1 = 3))] at hev
    exact hev)]
  exact loSum_r1 _ _ hb22 hw25

private theorem chunkSum_r2 (i : Nat) (hi : i < 256) :
    (List.range 64).foldl (fun a lo => a + itemPacked (i * 256 + (128 + lo))) 0 =
      fld 2 * 16 + fld 3 * 16 + fld 4 * 16 + fld 5 * 16 + fld 8 * 64 + fld 11 * 16 + fld 13 * 64 := by
  have hb22 : bitOf (kpHi13 (4 * i + 2)) 3 < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  have hw25 : bitOf (wHi13 (4 * i + 2)) 6 < 2 := by unfold bitOf; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  rw [foldl_range_congr 64 (fun lo => itemPacked (i * 256 + (128 + lo)))
        (loTerm 2 (bitOf (kpHi13 (4 * i + 2)) 3) (bitOf (wHi13 (4 * i + 2)) 6)) 0 (fun lo hlo => by
    have hev := itemPacked_eval lo i 2 hlo hi (by decide)
    rw [show lo + 64 * (4 * i + 2) = i * 256 + (128 + lo) by omega,
        if_neg (by decide : ¬((2 : Nat) = 0 ∨ 2 = 3))] at hev
    exact hev)]
  exact loSum_r2 _ _ hb22 hw25

private theorem chunkSum_eq (i : Nat) (hi : i < 256) : chunkSum i = chunkVal := by
  unfold chunkSum
  rw [show (256 : Nat) = 192 + 64 from rfl, foldl_range_add 192 64 (fun j => itemPacked (i * 256 + j)),
      show (192 : Nat) = 128 + 64 from rfl, foldl_range_add 128 64 (fun j => itemPacked (i * 256 + j)),
      show (128 : Nat) = 64 + 64 from rfl, foldl_range_add 64 64 (fun j => itemPacked (i * 256 + j)),
      chunkSum_r0 i hi, chunkSum_r1 i hi, chunkSum_r2 i hi, chunkSum_r3 i hi]
  unfold chunkVal
  generalize fld 2 = f2; generalize fld 3 = f3; generalize fld 4 = f4; generalize fld 5 = f5
  generalize fld 8 = f8; generalize fld 11 = f11; generalize fld 12 = f12; generalize fld 13 = f13
  omega

/-- **The exhaustive kernel scan** of all `2^16 = 65,536` candidates (no `native_decide`, no compiler
    trust: the kernel verifies the exact algebraic factorization into 64 low × 256 high chunks). -/
theorem scan_total : scanAll = packed := by
  unfold scanAll
  rw [foldl_range_congr 256 chunkSum (fun _ => chunkVal) 0 chunkSum_eq,
      foldl_range_const 256 chunkVal]
  unfold chunkVal packed
  generalize fld 2 = f2; generalize fld 3 = f3; generalize fld 4 = f4; generalize fld 5 = f5
  generalize fld 8 = f8; generalize fld 11 = f11; generalize fld 12 = f12; generalize fld 13 = f13
  omega

theorem packed_fields :
    fieldOf packed 8 = 32768 ∧
    fieldOf packed 0 = 0 ∧ fieldOf packed 1 = 0 ∧ fieldOf packed 2 = 8192 ∧ fieldOf packed 3 = 8192 ∧
    fieldOf packed 4 = 8192 ∧ fieldOf packed 5 = 8192 ∧ fieldOf packed 6 = 0 ∧ fieldOf packed 7 = 0 ∧
    fieldOf packed 14 = 0 ∧ fieldOf packed 9 = 0 ∧ fieldOf packed 10 = 0 ∧
    fieldOf packed 11 = 4096 ∧ fieldOf packed 12 = 4096 ∧ fieldOf packed 13 = 65536 := by decide +kernel

theorem scan_stats :
    fieldOf scanAll 8 = 32768 ∧
    fieldOf scanAll 0 = 0 ∧ fieldOf scanAll 1 = 0 ∧ fieldOf scanAll 2 = 8192 ∧ fieldOf scanAll 3 = 8192 ∧
    fieldOf scanAll 4 = 8192 ∧ fieldOf scanAll 5 = 8192 ∧ fieldOf scanAll 6 = 0 ∧ fieldOf scanAll 7 = 0 ∧
    fieldOf scanAll 14 = 0 ∧ fieldOf scanAll 9 = 0 ∧ fieldOf scanAll 10 = 0 ∧
    fieldOf scanAll 11 = 4096 ∧ fieldOf scanAll 12 = 4096 ∧ fieldOf scanAll 13 = 65536 := by
  rw [scan_total]; exact packed_fields

/-- In words: exactly 32,768 of the 65,536 candidates lie in the 4-HI19 × {0x6e1,0x7e1} cluster; they
    split into FOUR classes (p19,p20,p25) ∈ {(1,0,1)=T1, (0,1,1)=C1, (1,0,0)=C2, (0,1,0)=C0} of exactly
    8,192 each (nothing in the other 4 patterns); on every candidate `W+DM11 = W ^ 0x14044aa8` (zero-carry);
    every cluster item satisfies the `kp`-bit formula and has one of the two `d` values of its class
    (`T1` splits `4,096 + 4,096`). -/
theorem class_partition_32768 :
    fieldOf scanAll 8 = 32768 ∧ fieldOf scanAll 2 = 8192 ∧ fieldOf scanAll 3 = 8192 ∧
    fieldOf scanAll 4 = 8192 ∧ fieldOf scanAll 5 = 8192 ∧
    fieldOf scanAll 8 = 4 * 8192 := by
  obtain ⟨h8, h0, h1, h2, h3, h4, h5, h6, h7, h14, h9, h10, h11, h12, h13⟩ := scan_stats
  exact ⟨h8, h2, h3, h4, h5, by rw [h8]⟩

/-- Zero carry on every candidate (`fieldOf scanAll 14 = 0`), hence on all 32,768 cluster items. -/
theorem zero_carry_all_candidates : fieldOf scanAll 14 = 0 ∧ fieldOf scanAll 13 = 65536 := by
  obtain ⟨h8, h0, h1, h2, h3, h4, h5, h6, h7, h14, h9, h10, h11, h12, h13⟩ := scan_stats
  exact ⟨h14, h13⟩

/-- Class sizes, summed: the four classes exhaust the cluster. -/
theorem classes_exhaust_cluster :
    fieldOf scanAll 2 + fieldOf scanAll 3 + fieldOf scanAll 4 + fieldOf scanAll 5 = fieldOf scanAll 8 := by
  obtain ⟨h8, h0, h1, h2, h3, h4, h5, h6, h7, h14, h9, h10, h11, h12, h13⟩ := scan_stats
  rw [h2, h3, h4, h5, h8]

/-- Every cluster item satisfies the `kp`-bit formula and has a `d` value of its class (fields 9, 10). -/
theorem cluster_formula_and_d : fieldOf scanAll 9 = 0 ∧ fieldOf scanAll 10 = 0 ∧
    fieldOf scanAll 11 = 4096 ∧ fieldOf scanAll 12 = 4096 := by
  obtain ⟨h8, h0, h1, h2, h3, h4, h5, h6, h7, h14, h9, h10, h11, h12, h13⟩ := scan_stats
  exact ⟨h9, h10, h11, h12⟩

/-! ## Axiom audit (every public theorem) -/
#print axioms lane_sh_eq
#print axioms lane_sp_eq
#print axioms bd25_sh_eq
#print axioms bd25_sp_eq
#print axioms b25_eq_b24_sh
#print axioms b25_eq_b24_sp
#print axioms b25_eq_b24_u48
#print axioms mutation_missing_mb14_fold
#print axioms derived_constants
#print axioms varMask
#print axioms scatter_positions
#print axioms DM11_vs_task
#print axioms DM11_task_bits
#print axioms candidates_embedding
#print axioms disj_wiring
#print axioms split_sub
#print axioms zero_carry
#print axioms and_parts_disjoint
#print axioms and_parts_cover
#print axioms xor_sub_closed_form
#print axioms class_d_table
#print axioms scan_total
#print axioms packed_fields
#print axioms scan_stats
#print axioms class_partition_32768
#print axioms zero_carry_all_candidates
#print axioms classes_exhaust_cluster
#print axioms cluster_formula_and_d

end Sha256R39B31V86Eval4HiB25
