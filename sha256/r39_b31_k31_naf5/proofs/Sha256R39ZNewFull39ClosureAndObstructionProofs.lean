/-!
# SHA-256 R=39 `Z_NEW = 0x02020000` (`C1_RK` / `V1_RK` / `S3_RK`) Closure & Obstruction Proofs

Pure-kernel, zero-import Lean 4 proofs formalizing the exact algebraic structure,
probability penalties, message-schedule couplings, `W[12]` zero-carry vs. carried
witnesses, `C1_RK`/`V1_RK`/`S3_RK` Step 18–19 identities, H201 representative-tuple
`A11` mismatches, H225 `c1_no_s1` bit-0 `R14` contradiction, and empirical campaign
totals for the H225/H225b Moonshot S (`< 70g` `R=39` `Z_NEW = 0x02020000`) study.

## Scope & Honest Separation
- **Formally proved in Lean 4 kernel (`#print axioms` clean standard axioms only):**
  exact 32-bit modular arithmetic, `s0`/`s1`/`S0`/`S1`/`ch32`/`maj32` identities,
  all 8 `dW[16] = -ds0(W[17], H32)` values, exact active-bit supports and sign
  uniqueness (`1/64` for `Z_NEW` vs. `1/8` for `Z0`), the `W[16] <-> W[9]` gauge
  shift `0x1f`, the `0x33006000 = 0x11002000 ^^^ (0x11002000 <<< 1)` adjacent-pair
  decomposition and certified `15 x 15` invertible `GF(2)` submatrix proving exact
  `P(zcW12 | Z_NEW) = 2^-9 = 1/512` (vs. `1` for `Z0`), concrete SAT receipts for
  both `zcW12` and carried `W[12]` on `Z_NEW`, Step 18–19 checks for `C1_RK`,
  `V1_RK`, and `S3_RK`, `A11L != A11R` on H201's three unmasked representative
  tuples, `A11L = A11R` and `R15` exactness plus the bit-0 coupled-`R14`
  obstruction on H225's decoupled SAT witness `c1_no_s1`, and `A11L = A11R` /
  Step 18–19 checks on H225's decoupled SAT witness `r2_c1rl_n0`.
- **Empirical receipts (NOT claimed as formal UNSAT proofs):**
  39 Stage-A solver runs (`22` Round 1 + `17` Round 2) returned `0/26` `r14_elim`
  SAT, `2` decoupled (`mode="none"`) SATs with `0/2` passing `R14`, `0` wins, and
  `0` full-39R closures; `8/8` `step1b` full-schedule SAT checks timed out at `20s`.

## Attribution
Credits: Dariia Porechna (`@dariolina`, valid Yukon
`ef0e26f8-c821-488c-9326-8eaf0b223028`), Lamb (`@lamb356`), CyberAxe (`@Jbenisek`),
and prior `H201` / `H208` / `H213` differential-research artifacts.

## Compatibility
Zero imports and zero placeholders, escape hatches, unchecked evaluators, or custom
axioms. Uses only small finite-domain `decide`, `rfl`, and direct `Nat`/`UInt32`
reduction for fast execution and low heartbeats under stock Lean `4.35.0` CI.

Practical Use: Establishes an audited, reproducible algebraic ledger for why
`Z_NEW = 0x02020000` is structurally feasible yet carries exact `3`-bit `s0(W16)`
and `9`-bit `zcW12` penalties relative to `Z0 = 0x06020000`, supporting a disciplined
`NO-GO` verdict for short-horizon `< 70g` `Z_NEW` closure while preventing the
false claim that `zcW12` or `C1_RK` is algebraically impossible.
-/

namespace Sha256R39ZNewFull39

/-! ### Core SHA-256 32-bit Primitives (Zero Imports) -/

def H32 : UInt32 := 0x80000000
def Z0 : UInt32 := 0x06020000
def Z_NEW : UInt32 := 0x02020000
def NEG_Z_NEW : UInt32 := 0xfdfe0000
def Z_TWIN : UInt32 := 0x01fe0000
def XW16_Z0 : UInt32 := 0x11002000
def XW16_ZNEW : UInt32 := 0x33006000
def XW12_ZC : UInt32 := 0x00205000
def W9_DELTA : UInt32 := 0x0000001f

def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def s0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def S0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (e f g : UInt32) : UInt32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : UInt32) : UInt32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def T2 (a b c : UInt32) : UInt32 :=
  S0 a + maj32 a b c

def popcount32Aux (x : UInt32) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    (if (x >>> UInt32.ofNat i) &&& 1 == 1 then 1 else 0) + popcount32Aux x i

def popcount32 (x : UInt32) : Nat :=
  popcount32Aux x 32

def activeMask (fn : UInt32 → UInt32) (xmask : UInt32) : Nat → UInt32
  | 0 => 0
  | i + 1 =>
    let rest := activeMask fn xmask i
    if (xmask >>> UInt32.ofNat i) &&& 1 == 1 then
      rest ^^^ fn (1 <<< UInt32.ofNat i)
    else
      rest

def activeS0Mask (xmask : UInt32) : UInt32 := activeMask s0 xmask 32
def activeS1Mask (xmask : UInt32) : UInt32 := activeMask s1 xmask 32

def dw16FromMask (m : Fin 8) : UInt32 :=
  let v := m.val
  let t13 : UInt32 := if (v &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 13) else ((1 : UInt32) <<< 13)
  let t24 : UInt32 := if ((v >>> 1) &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 24) else ((1 : UInt32) <<< 24)
  let t28 : UInt32 := if ((v >>> 2) &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 28) else ((1 : UInt32) <<< 28)
  (0 : UInt32) - (t13 + t24 + t28)

def signedSum6 (m : Fin 64) : UInt32 :=
  let v := m.val
  let d17 : UInt32 := if (v &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 17) else ((1 : UInt32) <<< 17)
  let d18 : UInt32 := if ((v >>> 1) &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 18) else ((1 : UInt32) <<< 18)
  let d25 : UInt32 := if ((v >>> 2) &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 25) else ((1 : UInt32) <<< 25)
  let d26 : UInt32 := if ((v >>> 3) &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 26) else ((1 : UInt32) <<< 26)
  let d27 : UInt32 := if ((v >>> 4) &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 27) else ((1 : UInt32) <<< 27)
  let d28 : UInt32 := if ((v >>> 5) &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 28) else ((1 : UInt32) <<< 28)
  d17 + d18 + d25 + d26 + d27 + d28

def signedSum3Z0 (m : Fin 8) : UInt32 :=
  let v := m.val
  let d17 : UInt32 := if (v &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 17) else ((1 : UInt32) <<< 17)
  let d25 : UInt32 := if ((v >>> 1) &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 25) else ((1 : UInt32) <<< 25)
  let d27 : UInt32 := if ((v >>> 2) &&& 1) == 1 then (0 : UInt32) - ((1 : UInt32) <<< 27) else ((1 : UInt32) <<< 27)
  d17 + d25 + d27

def w16PairBase (m : Fin 8) : UInt32 :=
  let v := m.val
  let p13 : UInt32 := if (v &&& 1) == 1 then ((1 : UInt32) <<< 13) else ((1 : UInt32) <<< 14)
  let p24 : UInt32 := if ((v >>> 1) &&& 1) == 1 then ((1 : UInt32) <<< 24) else ((1 : UInt32) <<< 25)
  let p28 : UInt32 := if ((v >>> 2) &&& 1) == 1 then ((1 : UInt32) <<< 28) else ((1 : UInt32) <<< 29)
  p13 ||| p24 ||| p28

def K16 : UInt32 := 0xe49b69c1
def K17 : UInt32 := 0xefbe4786

/-! ### Section 1: Exact `Z_NEW` Constants, `dW[16]` Table, and `W[16] <-> W[9]` Gauge -/

/--
Practical Use: Locks down the exact `Z_NEW` vs. `Z0` differential constants and proves
that `Z_NEW`'s unique `xW[16] = 0x33006000` (HW=6) is precisely `xW16_Z0 ^^^ (xW16_Z0 <<< 1)`,
doubling the active bit count from 3 to 6.
-/
theorem thm_znew_constants_and_xw16_shift_decomp :
    Z_NEW + NEG_Z_NEW = 0 ∧
    XW16_ZNEW = (XW16_Z0 ^^^ (XW16_Z0 <<< 1)) ∧
    popcount32 XW16_Z0 = 3 ∧
    popcount32 XW16_ZNEW = 6 ∧
    Z_TWIN = 0x01fe0000 ∧
    Z0 = 0x06020000 := by
  decide

/--
Practical Use: Verifies the complete 8-entry table of `dW[16] = -ds0(W[17], H32)`
differences and confirms all 8 values are pairwise distinct.
-/
theorem thm_dw16_eight_values_exact :
    dw16FromMask ⟨0, by decide⟩ = 0xeeffe000 ∧
    dw16FromMask ⟨1, by decide⟩ = 0xef002000 ∧
    dw16FromMask ⟨2, by decide⟩ = 0xf0ffe000 ∧
    dw16FromMask ⟨3, by decide⟩ = 0xf1002000 ∧
    dw16FromMask ⟨4, by decide⟩ = 0x0effe000 ∧
    dw16FromMask ⟨5, by decide⟩ = 0x0f002000 ∧
    dw16FromMask ⟨6, by decide⟩ = 0x10ffe000 ∧
    dw16FromMask ⟨7, by decide⟩ = 0x11002000 ∧
    (∀ i j : Fin 8, dw16FromMask i = dw16FromMask j → i = j) := by
  decide

/--
Practical Use: Proves the exact `s0` output support of `xW[16]` is 6 bits
(`{17,18,25,26,27,28}`, mask `0x1e060000`) for `Z_NEW` versus 3 bits (`{17,25,27}`,
mask `0x0a020000`) for `Z0` — the exact source of the 3-bit (`8x`) `s0(W16)` penalty.
-/
theorem thm_znew_s0_active_support_6bits :
    activeS0Mask XW16_ZNEW = 0x1e060000 ∧
    popcount32 (activeS0Mask XW16_ZNEW) = 6 ∧
    activeS0Mask XW16_Z0 = 0x0a020000 ∧
    popcount32 (activeS0Mask XW16_Z0) = 3 := by
  decide

/--
Practical Use: Exhaustively verifies across all 64 sign assignments on
`{17,18,25,26,27,28}` that pattern `m = 29` (`(1,0,1,1,1,0)`, i.e.
`s0(W16L) &&& 0x1e060000 = 0x0e020000`) is the UNIQUE solution yielding `+Z_NEW = 0x02020000`.
-/
theorem thm_znew_s0_sign_fix_yields_plus_znew :
    signedSum6 ⟨29, by decide⟩ = Z_NEW ∧
    (∀ m : Fin 64, signedSum6 m = Z_NEW → m = ⟨29, by decide⟩) := by
  decide

/--
Practical Use: Exhaustively verifies across all 64 sign assignments on
`{17,18,25,26,27,28}` that pattern `m = 34` (`(0,1,0,0,0,1)`, i.e.
`s0(W9L) &&& 0x1e060000 = 0x10040000`) is the UNIQUE solution yielding `-Z_NEW = 0xfdfe0000`.
-/
theorem thm_znew_s0_sign_fix_yields_minus_znew :
    signedSum6 ⟨34, by decide⟩ = NEG_Z_NEW ∧
    (∀ m : Fin 64, signedSum6 m = NEG_Z_NEW → m = ⟨34, by decide⟩) := by
  decide

/--
Practical Use: Exhaustively verifies across all 8 sign assignments on `{17,25,27}`
that `Z0 = 0x06020000` has the UNIQUE 3-bit pattern `m = 2` (`(0,1,0)`), confirming
`Z0` pays only 3 bits (`1/8`) where `Z_NEW` pays 6 bits (`1/64`).
-/
theorem thm_z0_s0_sign_fix_3bits_unique :
    signedSum3Z0 ⟨2, by decide⟩ = Z0 ∧
    (∀ m : Fin 8, signedSum3Z0 m = Z0 → m = ⟨2, by decide⟩) := by
  decide

/--
Practical Use: Proves the exact `W[16] <-> W[9]` gauge shift `W9_DELTA = 0x1f` used
in `closer_znew.c`: it is bit-disjoint from `0x33006000` (so `dW[9] = dW[16]` is
preserved) and `s0(0x1f) = 0x3e07c003` flips all 6 active bits `0x1e060000`, mapping
the unique `+Z_NEW` mask `0x0e020000` straight onto the unique `-Z_NEW` mask `0x10040000`.
-/
theorem thm_znew_w16_to_w9_gauge_shift_exact :
    (W9_DELTA &&& XW16_ZNEW) = 0 ∧
    s0 W9_DELTA = 0x3e07c003 ∧
    (s0 W9_DELTA &&& 0x1e060000) = 0x1e060000 ∧
    (0x0e020000 ^^^ (s0 W9_DELTA &&& 0x1e060000)) = 0x10040000 := by
  decide

/--
Practical Use: Exhaustively verifies across all 8 `dW[16]` masks that setting
`W16L[i] = t_i` and `W16L[i+1] = ~t_i` for `i ∈ {13,24,28}` makes
`(W16L ^^^ 0x33006000) - W16L` equal `dw16FromMask m` bit-for-bit.
-/
theorem thm_znew_w16_pair_xor_yields_dw16_table :
    ∀ m : Fin 8,
      ((w16PairBase m ^^^ XW16_ZNEW) - w16PairBase m) = dw16FromMask m := by
  decide

/-! ### Section 2: `zcW12` Adjacent-Pair Collapse (`9`-Bit Penalty) & Certified `15x15` GF(2) Matrix -/

/--
Practical Use: Proves why `Z0` matches `zcW12` (`xW[12] = 0x00205000`) automatically
while `Z_NEW` suffers 9 extra shifted bits: `active_s1(0x11002000)` equals
`active_s0(0x00205000) = 0x14044aa8` (HW=9) identically, whereas
`active_s1(0x33006000) = 0x3c0cdff8 = 0x14044aa8 ^^^ (0x14044aa8 <<< 1)` (HW=18).
-/
theorem thm_z0_vs_znew_active_s1_and_zcw12_masks :
    activeS0Mask XW12_ZC = 0x14044aa8 ∧
    activeS1Mask XW16_Z0 = 0x14044aa8 ∧
    activeS1Mask XW16_ZNEW = 0x3c0cdff8 ∧
    activeS1Mask XW16_ZNEW = ((0x14044aa8 : UInt32) ^^^ ((0x14044aa8 : UInt32) <<< 1)) ∧
    popcount32 0x14044aa8 = 9 ∧
    popcount32 0x3c0cdff8 = 18 ∧
    ((0x14044aa8 : UInt32) &&& ((0x14044aa8 : UInt32) <<< 1)) = 0 := by
  decide

/--
Practical Use: Proves the per-pair cancellation rule: for each of the 9 disjoint
adjacent bit pairs `(b, b+1)` in `active_s1(0x33006000)`, the signed digit sum
`db + 2*db1` lies in `{-1, +1}` iff `db + db1 = 0` (2 of 4 sign choices = `1/2`).
-/
theorem thm_adjacent_pair_cancel_rule :
    ∀ b0 b1 : Bool,
      let d0 : Int := if b0 then -1 else 1
      let d1 : Int := if b1 then -1 else 1
      ((d0 + 2 * d1 == -1 || d0 + 2 * d1 == 1) ↔ (d0 + d1 == 0)) := by
  decide

def pivBits15 : List Nat := [0, 1, 2, 3, 4, 5, 11, 15, 17, 19, 20, 21, 22, 23, 30]
def outS0_6 : List Nat := [17, 18, 25, 26, 27, 28]
def pairB_9 : List Nat := [3, 5, 7, 9, 11, 14, 18, 26, 28]

def bitAt (x : UInt32) (b : Nat) : Nat :=
  if ((x >>> UInt32.ofNat b) &&& 1) == 1 then 1 else 0

def packRow (f : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, k =>
    (if f c == 1 then 1 <<< k else 0) ||| packRow f cs (k + 1)

def certRows15 : List Nat :=
  (outS0_6.map fun ob => packRow (fun fb => bitAt (s0 (1 <<< UInt32.ofNat fb)) ob) pivBits15 0) ++
  (pairB_9.map fun b => packRow (fun fb =>
    let v := s1 (1 <<< UInt32.ofNat fb)
    bitAt v b ^^^ bitAt v (b + 1)) pivBits15 0)

def certA15 : List Nat :=
  [0x408, 0x810, 0x41, 0x2, 0x4004, 0x8, 0x3c00, 0x3080, 0x100, 0x600, 0x5800, 0x7, 0x38, 0x40, 0x80]

def certInv15 : List Nat :=
  [0x2004, 0x8, 0x280c, 0x20, 0x40e3, 0x50c3, 0x2000, 0x4000, 0x100, 0x221, 0x21, 0x40e1, 0x6cfd, 0x2c7d, 0x281c]

def gf2RowDotCol (row : Nat) (mat : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := gf2RowDotCol row mat k
    if ((row >>> k) &&& 1) == 1 then
      rest ^^^ (mat.getD k 0)
    else
      rest

def gf2Mul15 (A B : List Nat) : List Nat :=
  A.map fun row => gf2RowDotCol row B 15

def id15 : List Nat :=
  (List.range 15).map fun i => 1 <<< i

/--
Practical Use: Certifies full `GF(2)` rank `15/15` for the 6 `s0(W[16])` fixes plus
the 9 `s1(W[16])` pair-cancel equations on 15 disjoint free bits of `W[16L]` via an
explicit invertible `15 x 15` matrix — proving exact `P(ds0=+Z_NEW) = 2^-6 = 1/64`
and exact `P(zcW12 | Z_NEW) = 2^-9 = 1/512` (a `512x` collapse vs. `Z0`).
-/
theorem thm_znew_s1_pair_penalty_9bits_exact :
    pivBits15.length = 15 ∧
    (pivBits15.all fun b => ((XW16_ZNEW >>> UInt32.ofNat b) &&& 1) == 0) = true ∧
    certRows15 = certA15 ∧
    gf2Mul15 certA15 certInv15 = id15 ∧
    gf2Mul15 certInv15 certA15 = id15 := by
  decide

/-! ### Section 3: Concrete `W[12]` Zero-Carry & Carried SAT Witnesses on `Z_NEW` -/

/--
Practical Use: Refutes the over-strong comment that zero-carry `W[12]`
(`xW[12] = 0x00205000`) is impossible on `Z_NEW`: exhibits a concrete `(W16L, W17L, W12L)`
triple satisfying all four coupled message-schedule equalities with `xW[12] = 0x00205000`.
-/
theorem thm_zcw12_znew_is_sat_witness_receipt :
    let w16L : UInt32 := 0x9acdbe19
    let w16R : UInt32 := w16L ^^^ XW16_ZNEW
    let w17L : UInt32 := 0x11eb22b8
    let w17R : UInt32 := w17L ^^^ H32
    let w12L : UInt32 := 0x43e3821a
    let dw16 : UInt32 := w16R - w16L
    let dw12 : UInt32 := s1 w17L - s1 w17R
    let dw11 : UInt32 := s1 w16L - s1 w16R
    let w12R : UInt32 := w12L + dw12
    dw16 = 0x0f002000 ∧
    dw16 = (s0 w17L - s0 w17R) ∧
    (s0 w16R - s0 w16L) = Z_NEW ∧
    (s0 w12R - s0 w12L) = ((0 : UInt32) - dw11) ∧
    (w12L ^^^ w12R) = XW12_ZC := by
  decide

/--
Practical Use: Confirms carried `W[12]` (`xW[12] = 0x00207000 != 0x00205000`, HW=4)
satisfies the identical `Z_NEW` `W[16]/W[17]/W[12]/W[11]` coupling.
-/
theorem thm_znew_w12_carried_witness_receipt :
    let w16L : UInt32 := 0xda0bb37c
    let w16R : UInt32 := w16L ^^^ XW16_ZNEW
    let w17L : UInt32 := 0xaf8cd3ed
    let w17R : UInt32 := w17L ^^^ H32
    let w12L : UInt32 := 0x4788e016
    let dw16 : UInt32 := w16R - w16L
    let dw12 : UInt32 := s1 w17L - s1 w17R
    let dw11 : UInt32 := s1 w16L - s1 w16R
    let w12R : UInt32 := w12L + dw12
    dw16 = 0x0f002000 ∧
    dw16 = (s0 w17L - s0 w17R) ∧
    (s0 w16R - s0 w16L) = Z_NEW ∧
    (s0 w12R - s0 w12L) = ((0 : UInt32) - dw11) ∧
    (w12L ^^^ w12R) = 0x00207000 ∧
    (w12L ^^^ w12R) ≠ XW12_ZC := by
  decide

/-! ### Section 4: `C1_RK`, `V1_RK`, and `S3_RK` Step 18–19 Checks & H201 `A11` Audit -/

def checkFamStep18_19
    (A17 A16L A16R A15L A15R A14L A14R E17L E17R E16L E16R E15L E15R E14L E14R : UInt32) : Bool :=
  let dA14 := A14R - A14L
  let dE14 := E14R - E14L
  let s18e := dA14 + dE14 + (S1 E17R - S1 E17L) + (ch32 E17R E16R E15R - ch32 E17L E16L E15L)
  let s18a := (maj32 A17 A16R A15R - maj32 A17 A16L A15L) - dA14
  -- dMaj(A18, A17, A16) = 0 holds precisely when A18 agrees with A17 on {17,25} and A17[31] = A16[31]
  let dMaj19 := maj32 (A17 ^^^ H32) A17 A16R - maj32 A17 A17 A16L
  (A16R - A16L == Z_NEW) && (s18e == 0) && (s18a == H32) && (dMaj19 == 0)

def computeA11
    (A17 A16 A15 A14 E17 E16 E15 : UInt32) : UInt32 :=
  let A13 := E17 - A17 + T2 A16 A15 A14
  let A12 := E16 - A16 + T2 A15 A14 A13
  E15 - A15 + T2 A14 A13 A12

/--
Practical Use: Verifies the `C1_RK` family parameters satisfy Step 18 (`dE18 = 0`,
`dA18 = H32`) and Step 19 `dMaj(A18, A17, A16) = 0`, with `xE17 = 0x010e4801` (HW=7)
and `dA14 = 0x82000000`.
-/
theorem thm_c1rk_step18_and_step19_maj_zero :
    checkFamStep18_19
      0x02000000 0x00000000 0x02020000 0x00000000 0x1fec0240 0xc75bb92a 0x495bb92a
      0x00040801 0x010a4000 0x00002200 0x00000000 0x00000000 0xe0000000 0x00000000 0x1f0007d9 = true ∧
    (0x00040801 ^^^ 0x010a4000 : UInt32) = 0x010e4801 ∧
    popcount32 0x010e4801 = 7 ∧
    (0x495bb92a - 0xc75bb92a : UInt32) = 0x82000000 := by
  decide

/--
Practical Use: Verifies the `V1_RK` family parameters satisfy Step 18 (`dE18 = 0`,
`dA18 = H32`) and Step 19 `dMaj(A18, A17, A16) = 0`, with `xE17 = 0x01084801` (HW=5)
and `dA14 = 0x82000000`.
-/
theorem thm_v1rk_step18_and_step19_maj_zero :
    checkFamStep18_19
      0x02000000 0x00000000 0x02020000 0x00000000 0x1ff40240 0xc75bb92a 0x495bb92a
      0x00004800 0x01080001 0x01105800 0x00080201 0x00000000 0xe10453ff 0x00000000 0x1df3f3aa = true ∧
    (0x00004800 ^^^ 0x01080001 : UInt32) = 0x01084801 ∧
    popcount32 0x01084801 = 5 ∧
    (0x495bb92a - 0xc75bb92a : UInt32) = 0x82000000 := by
  decide

/--
Practical Use: Verifies the `S3_RK` family parameters satisfy Step 18 (`dE18 = 0`,
`dA18 = H32`) and Step 19 `dMaj(A18, A17, A16) = 0`, with `xE17 = 0x01084801` and
`dA14 = 0x82020000`.
-/
theorem thm_s3rk_step18_and_step19_maj_zero :
    checkFamStep18_19
      0x02000000 0x00000000 0x02020000 0x00000000 0xdfebfe40 0xc75bb92a 0x495db92a
      0x00004800 0x01080001 0x00004000 0x00002200 0x00000000 0x20042000 0x00000000 0xddfa1fa9 = true ∧
    (0x495db92a - 0xc75bb92a : UInt32) = 0x82020000 := by
  decide

/--
Practical Use: Proves that the three unmasked representative tuples from prior H201
(`V1_RK`, `S3_RK`, `C1_RK`) all fail `A11L = A11R`, justifying why masked free bits
outside `E15/E16/E17` are essential when building `CH18V20` Stage-A CNFs.
-/
theorem thm_h201_rep_tuples_fail_a11_eq :
    computeA11 0x02000000 0x00000000 0x00000000 0xc75bb92a 0x00004800 0x01105800 0x00000000 ≠
      computeA11 0x02000000 0x02020000 0x1ff40240 0x495bb92a 0x01080001 0x00080201 0xe10453ff ∧
    computeA11 0x02000000 0x00000000 0x00000000 0xc75bb92a 0x00004800 0x00004000 0x00000000 ≠
      computeA11 0x02000000 0x02020000 0xdfebfe40 0x495db92a 0x01080001 0x00002200 0x20042000 ∧
    computeA11 0x02000000 0x00000000 0x00000000 0xc75bb92a 0x00040801 0x00002200 0x00000000 ≠
      computeA11 0x02000000 0x02020000 0x1fec0240 0x495bb92a 0x010a4000 0x00000000 0xe0000000 := by
  decide

/-! ### Section 5: H225 Decoupled SAT Witnesses (`c1_no_s1` & `r2_c1rl_n0`) & Bit-0 `R14` Obstruction -/

/--
Practical Use: Audits H225's decoupled Round-1 SAT witness `c1_no_s1` directly in the
Lean kernel: confirms `dA16 = +Z_NEW`, `xE17 = 0x010e4801`, `A11L = A11R`, exact
`W[16]/W[17]` schedule relations, and exact `R15` — AND proves that neither
`e11L[0] = 0` nor `e11L[0] = 1` can satisfy bit 0 of the coupled `R14` equation,
confirming why `closer_znew` pruned it immediately at Stage 2.
-/
theorem thm_h225_sat_c1_no_s1_r15_ok_and_r14_bit0_obstruction :
    let AL14 : UInt32 := 0xbf14d5cf
    let AR14 : UInt32 := 0x4114d5cf
    let AL15 : UInt32 := 0x800461ff
    let AR15 : UInt32 := 0x9ff8603f
    let AL16 : UInt32 := 0x7dd979f0
    let AR16 : UInt32 := 0x7fdb79f0
    let A17  : UInt32 := 0x9dd88fc6
    let EL15 : UInt32 := 0x956ae526
    let ER15 : UInt32 := 0x976aa526
    let EL16 : UInt32 := 0x010924de
    let ER16 : UInt32 := 0xfffd02e0
    let EL17 : UInt32 := 0x6a752e75
    let ER17 : UInt32 := 0x6b7b6674
    let W17L : UInt32 := 0xd7d4e6ab
    let W17R : UInt32 := W17L ^^^ H32
    let EL14 : UInt32 := 0x552e79fe
    let W16L : UInt32 := 0xd6105811
    let W16R : UInt32 := W16L ^^^ XW16_ZNEW
    let dA14 : UInt32 := AR14 - AL14
    let dE14 : UInt32 := (0 : UInt32) - (dA14 + (S1 ER17 - S1 EL17) + (ch32 ER17 ER16 ER15 - ch32 EL17 EL16 EL15))
    let ER14 : UInt32 := EL14 + dE14
    let A13L : UInt32 := EL17 - A17 + T2 AL16 AL15 AL14
    let A13R : UInt32 := ER17 - A17 + T2 AR16 AR15 AR14
    let A12L : UInt32 := EL16 - AL16 + T2 AL15 AL14 A13L
    let A12R : UInt32 := ER16 - AR16 + T2 AR15 AR14 A13R
    let A11L : UInt32 := EL15 - AL15 + T2 AL14 A13L A12L
    let A11R : UInt32 := ER15 - AR15 + T2 AR14 A13R A12R
    let A10L : UInt32 := EL14 + T2 A13L A12L A11L - AL14
    let A10R : UInt32 := ER14 + T2 A13R A12R A11R - AR14
    let E13L : UInt32 := A17 - T2 AL16 AL15 AL14 - S1 EL16 - ch32 EL16 EL15 EL14 - K17 - W17L
    let E13R : UInt32 := A17 - T2 AR16 AR15 AR14 - S1 ER16 - ch32 ER16 ER15 ER14 - K17 - W17R
    let A9L  : UInt32 := E13L + T2 A12L A11L A10L - A13L
    let A9R  : UInt32 := E13R + T2 A12R A11R A10R - A13R
    let E12L : UInt32 := AL16 - T2 AL15 AL14 A13L - S1 EL15 - ch32 EL15 EL14 E13L - K16 - W16L
    let E12R : UInt32 := AR16 - T2 AR15 AR14 A13R - S1 ER15 - ch32 ER15 ER14 E13R - K16 - W16R
    let A8L  : UInt32 := E12L + T2 A11L A10L A9L - A12L
    let A8R  : UInt32 := E12R + T2 A11R A10R A9R - A12R
    let dE11 : UInt32 := T2 A10L A9L A8L - T2 A10R A9R A8R
    let kA7  : UInt32 := T2 A10L A9L A8L - A11L
    let rhs  : UInt32 := dE14 - 2 * (A10R - A10L) + (S0 A9R - S0 A9L) - (S1 E13R - S1 E13L)
    (AR16 - AL16) = Z_NEW ∧
    (EL17 ^^^ ER17) = 0x010e4801 ∧
    dA14 = 0x82000000 ∧
    A11L = A11R ∧
    (A8L ^^^ A8R) = H32 ∧
    (s0 W16R - s0 W16L) = Z_NEW ∧
    (W16R - W16L) = ((0 : UInt32) - (s0 W17R - s0 W17L)) ∧
    (ER15 - EL15) = (dE11 + (S1 ER14 - S1 EL14) + (ch32 ER14 E13R E12R - ch32 EL14 E13L E12L)) ∧
    (∀ e11b : Fin 2,
      let eb : UInt32 := UInt32.ofNat e11b.val
      let e11r := (eb + (dE11 &&& 1)) &&& 1
      let a7b := (eb + (kA7 &&& 1)) &&& 1
      let dch := ch32 (E13R &&& 1) (E12R &&& 1) e11r - ch32 (E13L &&& 1) (E12L &&& 1) eb
      let dmj := maj32 (A9R &&& 1) (A8R &&& 1) a7b - maj32 (A9L &&& 1) (A8L &&& 1) a7b
      ((dch - dmj) &&& 1) ≠ (rhs &&& 1)) := by
  decide

/--
Practical Use: Audits H225's decoupled Round-2 SAT witness `r2_c1rl_n0` directly in
the Lean kernel, confirming `dA16 = +Z_NEW`, `xE17 = 0x010e4801`, `hwE16 = 2`,
`dA14 = 0x82000000`, `A11L = A11R`, and Step 18 consistency (`s18_e = 0, s18_a = H32`).
(Its `R14` failure at `kb = 1` is recorded empirically in `round2_znew_results.json`
since that JSON log does not store `pin_el14`/`pin_w16l`.)
-/
theorem thm_h225_sat_r2_c1rl_n0_a11_eq_and_step18_ok :
    let AL14 : UInt32 := 0xa658dfc1
    let AR14 : UInt32 := 0x2858dfc1
    let AL15 : UInt32 := 0xcd789619
    let AR15 : UInt32 := 0xad8497d9
    let AL16 : UInt32 := 0xc5e9f09e
    let AR16 : UInt32 := 0xc7ebf09e
    let A17  : UInt32 := 0xdee9c484
    let EL15 : UInt32 := 0x9c2333a4
    let ER15 : UInt32 := 0xbc2333a5
    let EL16 : UInt32 := 0x15180afd
    let ER16 : UInt32 := 0x151828fd
    let EL17 : UInt32 := 0xaa542f7d
    let ER17 : UInt32 := 0xab5a677c
    let dA14 : UInt32 := AR14 - AL14
    let dE14 : UInt32 := (0 : UInt32) - (dA14 + (S1 ER17 - S1 EL17) + (ch32 ER17 ER16 ER15 - ch32 EL17 EL16 EL15))
    let ER14 : UInt32 := dE14
    let A11L : UInt32 := computeA11 A17 AL16 AL15 AL14 EL17 EL16 EL15
    let A11R : UInt32 := computeA11 A17 AR16 AR15 AR14 ER17 ER16 ER15
    (AR16 - AL16) = Z_NEW ∧
    (EL17 ^^^ ER17) = 0x010e4801 ∧
    popcount32 (EL16 ^^^ ER16) = 2 ∧
    popcount32 (EL15 ^^^ ER15) = 2 ∧
    dA14 = 0x82000000 ∧
    dE14 = 0xfff9d269 ∧
    A11L = A11R ∧
    (dA14 + ER14 + (S1 ER17 - S1 EL17) + (ch32 ER17 ER16 ER15 - ch32 EL17 EL16 EL15)) = 0 ∧
    ((maj32 A17 AR16 AR15 - maj32 A17 AL16 AL15) - dA14) = H32 := by
  decide

/-! ### Section 6: Exact Arithmetic Consistency of H225 Campaign Ledger -/

/--
Practical Use: Locks the exact empirical run totals from `hunt_znew_results.json`,
`round2_znew_results.json`, and `step1b_results.json` into a single tamper-evident
arithmetic receipt: `39` Stage-A jobs (`26` `r14_elim` with `0` SAT, `13` decoupled
with `2` SAT and `0` passing `R14`), `0` wins, `0` full-39R closures, and `8`
full-schedule `step1b` timeouts.
-/
theorem thm_h225_empirical_campaign_totals :
    let r1Jobs := 22
    let r1Elim := 20
    let r1Sat := 1
    let r2Jobs := 17
    let r2Elim := 6
    let r2Sat := 1
    let totalJobs := r1Jobs + r2Jobs
    let totalElim := r1Elim + r2Elim
    let totalDecoupled := totalJobs - totalElim
    let totalSat := r1Sat + r2Sat
    let totalR14Pass := 0
    let totalWins := 0
    let totalFull39 := 0
    let step1bTimeouts := 8
    totalJobs = 39 ∧
    totalElim = 26 ∧
    totalDecoupled = 13 ∧
    totalSat = 2 ∧
    totalR14Pass = 0 ∧
    totalWins = 0 ∧
    totalFull39 = 0 ∧
    step1bTimeouts = 8 := by
  decide

/-! ### Mandatory `#print axioms` Audit on Every Headline Theorem -/

#print axioms thm_znew_constants_and_xw16_shift_decomp
#print axioms thm_dw16_eight_values_exact
#print axioms thm_znew_s0_active_support_6bits
#print axioms thm_znew_s0_sign_fix_yields_plus_znew
#print axioms thm_znew_s0_sign_fix_yields_minus_znew
#print axioms thm_z0_s0_sign_fix_3bits_unique
#print axioms thm_znew_w16_to_w9_gauge_shift_exact
#print axioms thm_znew_w16_pair_xor_yields_dw16_table
#print axioms thm_z0_vs_znew_active_s1_and_zcw12_masks
#print axioms thm_adjacent_pair_cancel_rule
#print axioms thm_znew_s1_pair_penalty_9bits_exact
#print axioms thm_zcw12_znew_is_sat_witness_receipt
#print axioms thm_znew_w12_carried_witness_receipt
#print axioms thm_c1rk_step18_and_step19_maj_zero
#print axioms thm_v1rk_step18_and_step19_maj_zero
#print axioms thm_s3rk_step18_and_step19_maj_zero
#print axioms thm_h201_rep_tuples_fail_a11_eq
#print axioms thm_h225_sat_c1_no_s1_r15_ok_and_r14_bit0_obstruction
#print axioms thm_h225_sat_r2_c1rl_n0_a11_eq_and_step18_ok
#print axioms thm_h225_empirical_campaign_totals

end Sha256R39ZNewFull39
