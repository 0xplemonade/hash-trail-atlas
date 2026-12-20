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

/-- All `2^16` candidates are distinct (`gather` inverts `scatter`), lie in the support `0xeaf80517`, and
    satisfy `w & 0x14044aa8 = 0x14044000`: they are ALL `2^16` words `0x14044000 | s`, `s ⊆ 0xeaf80517`. -/
theorem candidates_embedding : embedAll = 0 := by decide +kernel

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

/-- **The exhaustive kernel scan** of all `2^16 = 65,536` candidates (no `native_decide`, no compiler
    trust: the kernel evaluates the whole sum). -/
theorem scan_total : scanAll = packed := by decide +kernel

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
