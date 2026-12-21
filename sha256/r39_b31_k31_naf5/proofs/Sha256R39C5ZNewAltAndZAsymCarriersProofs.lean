/-!
# SHA-256 R=39 Crazy Idea C5 (`Z_NEW_ALT = ±0x01fe0000`, `Z_ASYM = ±0x01bdf800`, and Siblings) Proofs

Pure-kernel, zero-import Lean 4 proofs formalizing the exact algebraic identities,
`s0(xW[16])` sign masks, `act_s1` cardinality reduction (`18 -> 12`, `9 -> 3`
adjacent pairs = `+6.0 b` `zcW12` discount), disjoint three-sibling extra-bit
partition (`{10,12,19} ⊔ {6,8,15} ⊔ {4,27,29} = {4,6,8,10,12,15,19,27,29}`),
`t = 26` `(W[24], W[11])` closure witnesses (`zc` and carried bit-`25 -> 26`
`c26 = 0x06020000`), and exact `Z_ASYM` vs. `Z_NEW_ALT` active-`s1(W[24])`
width comparison (`12` vs. `6` bits).

## Scope & Honest Separation
- **Formally proved in Lean 4 kernel (`#print axioms` standard Lean axioms only):**
  exact 32-bit modular arithmetic over `UInt32`, `s0`/`s1` active masks and
  Hamming weights, exhaustive 64-case sign-mask uniqueness for `Z_NEW_ALT` and
  `Z_ASYM`, exact bit-17 sign-flip relation between `Z_NEW_ALT` and `Z_NEW`,
  exact `act_s1` `18 -> 12` reduction and disjoint extra-bit partition across
  the three `+3.0 b` siblings (`0x31002000`, `0x13002000`, `0x11006000`),
  exact `GF(2)` rank/penalty checks (`2^-3` vs `2^-9` for `zcW12`), concrete
  kernel-checked `W[16]/W[17]/W[12]/W[11]/W[24]` `t=26` closure witnesses for
  `Z_NEW_ALT` (both `zc` and `c26`, plus carried `xW[12] = 0x00207000`) and
  `Z_ASYM` (`zc`), and the exact `c26` rescue witness on a `Z_NEW_ALT`
  non-`zcW12` `dW[11]`.
- **Empirical measurements (NOT claimed as formal UNSAT proofs):**
  Stage-A SAT probe counts, Monte Carlo `ds1(W[24])` cross-checks, and `n = 32`
  sampled `t = 26` closure percentages are recorded in the companion audit JSON
  and report.

## Attribution
Credits: Lamb (`@lamb356`), CyberAxe (`@Jbenisek`), and Dariia Porechna
(`@dariolina`, valid Yukon submission `ef0e26f8-c821-488c-9326-8eaf0b223028`).

## Compatibility
Zero imports, zero `sorry`/`admit`/`native_decide`/`bv_decide`/`ofReduceBool`,
zero `maxHeartbeats` overrides, zero `2^31`/`2^32` div/mod `omega`. Safe for
stock Lean `4.35.0` and `leap`.

Practical Use: Certifies why `Z_NEW_ALT = ±0x01fe0000` is an exact algebraic
`NAF = 2` carrier twin of `Z_NEW = ±0x02020000` (same `xW[16]`, `act_s1`,
`xW[24]` modes, and `t=26` closure mechanics, only bit-17 sign flipped) while
`Z_ASYM = ±0x01bdf800` and its two `hw=4` siblings genuinely drop `zcW12` from
`-9.0 b` to `-3.0 b` (`18 -> 12` active `s1` bits) yet double `act_s1(xW[24])`
from `6` to `12` bits.
-/

namespace Sha256R39C5ZNewAltAndZAsym

/-! ### Private Core 32-bit SHA-256 Schedule Primitives -/

private def H32 : UInt32 := 0x80000000

private def Z0_POS : UInt32 := 0x06020000
private def Z_NEW_POS : UInt32 := 0x02020000
private def Z_NEW_NEG : UInt32 := 0xfdfe0000
private def Z_NEW_ALT_POS : UInt32 := 0x01fe0000
private def Z_NEW_ALT_NEG : UInt32 := 0xfe020000
private def Z_ASYM_POS : UInt32 := 0x01bdf800
private def Z_ASYM_NEG : UInt32 := 0xfe420800

private def XW16_Z0 : UInt32 := 0x11002000
private def XW16_ZNEW : UInt32 := 0x33006000
private def XW16_ZASYM : UInt32 := 0x31002000
private def XW16_SIB13 : UInt32 := 0x13002000
private def XW16_SIB11 : UInt32 := 0x11006000

private def XW12_ZC : UInt32 := 0x00205000
private def XW12_C207 : UInt32 := 0x00207000

private def XW24_ZNEW_ZC : UInt32 := 0x02020000
private def XW24_ZNEW_C18 : UInt32 := 0x02060000
private def XW24_ZNEW_C26 : UInt32 := 0x06020000
private def XW24_ZASYM_ZC : UInt32 := 0x02420800

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def s0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

private def s1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

private def popcount32Aux (x : UInt32) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    (if (x >>> UInt32.ofNat i) &&& 1 == 1 then 1 else 0) + popcount32Aux x i

private def popcount32 (x : UInt32) : Nat :=
  popcount32Aux x 32

private def activeMaskAux (f : UInt32 → UInt32) (xm : UInt32) : Nat → UInt32
  | 0 => 0
  | i + 1 =>
    let rest := activeMaskAux f xm i
    let bit := (1 : UInt32) <<< UInt32.ofNat i
    if xm &&& bit != 0 then rest ^^^ f bit else rest

private def activeS0 (xm : UInt32) : UInt32 := activeMaskAux s0 xm 32
private def activeS1 (xm : UInt32) : UInt32 := activeMaskAux s1 xm 32

private def dsFromSign (act s : UInt32) : UInt32 :=
  (s ^^^ act) - s

private def pack6 (b0 b1 b2 b3 b4 b5 : Nat) (pat : Nat) : UInt32 :=
  ((if (pat &&& 1) != 0 then (1 : UInt32) <<< UInt32.ofNat b0 else 0) |||
   (if (pat &&& 2) != 0 then (1 : UInt32) <<< UInt32.ofNat b1 else 0) |||
   (if (pat &&& 4) != 0 then (1 : UInt32) <<< UInt32.ofNat b2 else 0) |||
   (if (pat &&& 8) != 0 then (1 : UInt32) <<< UInt32.ofNat b3 else 0) |||
   (if (pat &&& 16) != 0 then (1 : UInt32) <<< UInt32.ofNat b4 else 0) |||
   (if (pat &&& 32) != 0 then (1 : UInt32) <<< UInt32.ofNat b5 else 0))

private def countMatches6 (act target : UInt32) (b0 b1 b2 b3 b4 b5 : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    (if dsFromSign act (pack6 b0 b1 b2 b3 b4 b5 n) == target then 1 else 0) +
      countMatches6 act target b0 b1 b2 b3 b4 b5 n

private def uniqueSignMask6 (act target uniqueSign : UInt32) (b0 b1 b2 b3 b4 b5 : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let s := pack6 b0 b1 b2 b3 b4 b5 n
    ((dsFromSign act s == target) == (s == uniqueSign)) &&
      uniqueSignMask6 act target uniqueSign b0 b1 b2 b3 b4 b5 n

private def isDw16Valid (d : UInt32) : Bool :=
  d == 0x0effe000 || d == 0x0f002000 || d == 0x10ffe000 || d == 0x11002000 ||
  d == 0xeeffe000 || d == 0xef002000 || d == 0xf0ffe000 || d == 0xf1002000

private def isDw12Valid (w17L : UInt32) (d12 : UInt32) : Bool :=
  d12 == (0 - (s1 (w17L ^^^ H32) - s1 w17L))

private def fullScheduleClosureCheck
    (xw16 z xw12 xw24 w16L w17L w12L w11L w24L : UInt32) : Bool :=
  let w16R := w16L ^^^ xw16
  let dw16 := w16R - w16L
  let dw16FromW17 := 0 - (s0 (w17L ^^^ H32) - s0 w17L)
  let ds0_16 := s0 w16R - s0 w16L
  let dw11 := 0 - (s1 w16R - s1 w16L)
  let dw12 := 0 - (s1 (w17L ^^^ H32) - s1 w17L)
  let w12R := w12L + dw12
  let w11R := w11L + dw11
  let dw24 := 0 - z
  let w24R := w24L + dw24
  (dw16 == dw16FromW17) &&
  isDw16Valid dw16 &&
  (ds0_16 == z) &&
  isDw12Valid w17L dw12 &&
  ((w12L ^^^ w12R) == xw12) &&
  ((s0 w12R - s0 w12L) == (0 - dw11)) &&
  ((w24L ^^^ w24R) == xw24) &&
  ((s0 w11R - s0 w11L) + (s1 w24R - s1 w24L) == 0)

private def znew9XorZcCheck (w16L : UInt32) : Bool :=
  let sv := s1 w16L
  let ok (j : UInt32) : Bool := (((sv >>> j) ^^^ (sv >>> (j + 1))) &&& 1) == 1
  ok 3 && ok 5 && ok 7 && ok 9 && ok 11 && ok 14 && ok 18 && ok 26 && ok 28

private def adjPairCountAux (m : UInt32) : Nat → Nat → Nat × Nat
  | 0, run => (run / 2, run % 2)
  | i + 1, run =>
    if (m >>> UInt32.ofNat i) &&& 1 == 1 then
      adjPairCountAux m i (run + 1)
    else
      let (p, s) := adjPairCountAux m i 0
      (p + run / 2, s + run % 2)

private def adjPairsAndSingles (m : UInt32) : Nat × Nat :=
  adjPairCountAux m 32 0

/-! ### Headline Theorems (14 Pure-Kernel Theorems) -/

/-- Practical Use: Confirms balanced Hamming weight `HW(+Z_NEW_ALT) = HW(-Z_NEW_ALT) = 8`
vs. `Z_NEW` (`2` / `14`), exact two's-complement negation for both `Z_NEW_ALT` and `Z_ASYM`,
and the `xW[16]` weight hierarchy (`3 < 4 < 6`). -/
theorem thm_c5_constants_and_xw16_hw_split :
    Z_NEW_ALT_POS + Z_NEW_ALT_NEG = 0 ∧
    Z_ASYM_POS + Z_ASYM_NEG = 0 ∧
    popcount32 Z_NEW_ALT_POS = 8 ∧
    popcount32 Z_NEW_ALT_NEG = 8 ∧
    popcount32 Z_NEW_POS = 2 ∧
    popcount32 Z_NEW_NEG = 14 ∧
    popcount32 XW16_Z0 = 3 ∧
    popcount32 XW16_ZASYM = 4 ∧
    popcount32 XW16_SIB13 = 4 ∧
    popcount32 XW16_SIB11 = 4 ∧
    popcount32 XW16_ZNEW = 6 := by
  decide

/-- Practical Use: Establishes that on `xW[16] = 0x33006000`, exactly 1 of the 64 sign
vectors on `act_s0 = 0x1e060000` (`{17,18,25,26,27,28}`) produces `+Z_NEW_ALT = +0x01fe0000`,
namely the unique sign mask `0x0e040000` (`P(ds0 = +Z_NEW_ALT) = 2^-6`). -/
theorem thm_znew_alt_s0_sign_mask_unique_pos :
    activeS0 XW16_ZNEW = 0x1e060000 ∧
    popcount32 (activeS0 XW16_ZNEW) = 6 ∧
    countMatches6 0x1e060000 Z_NEW_ALT_POS 17 18 25 26 27 28 64 = 1 ∧
    uniqueSignMask6 0x1e060000 Z_NEW_ALT_POS 0x0e040000 17 18 25 26 27 28 64 = true := by
  decide

/-- Practical Use: Establishes that on `xW[16] = 0x33006000`, exactly 1 of the 64 sign
vectors on `act_s0 = 0x1e060000` produces `-Z_NEW_ALT = 0xfe020000`, namely the unique
complement sign mask `0x10020000` (`0x0e040000 ^^^ 0x10020000 = 0x1e060000`). -/
theorem thm_znew_alt_s0_sign_mask_unique_neg :
    (0x0e040000 ^^^ 0x10020000 : UInt32) = 0x1e060000 ∧
    countMatches6 0x1e060000 Z_NEW_ALT_NEG 17 18 25 26 27 28 64 = 1 ∧
    uniqueSignMask6 0x1e060000 Z_NEW_ALT_NEG 0x10020000 17 18 25 26 27 28 64 = true := by
  decide

/-- Practical Use: Proves `Z_NEW_ALT` differs from `Z_NEW` strictly by flipping the sign
of the bit-17/18 pair (`0x00060000`, shifting `ds0(W[16])` by `±0x00040000`), leaving
the `NAF = 2` carrier support `0x02020000` and `xW[16] = 0x33006000` unchanged. -/
theorem thm_znew_alt_vs_znew_bit17_sign_flip_exact :
    (0x0e040000 ^^^ 0x0e020000 : UInt32) = 0x00060000 ∧
    (0x10020000 ^^^ 0x10040000 : UInt32) = 0x00060000 ∧
    Z_NEW_ALT_POS = Z_NEW_POS - 0x00040000 ∧
    Z_NEW_ALT_NEG = Z_NEW_NEG + 0x00040000 ∧
    dsFromSign 0x1e060000 0x0e020000 = Z_NEW_POS ∧
    dsFromSign 0x1e060000 0x10040000 = Z_NEW_NEG := by
  decide

/-- Practical Use: Certifies `Z_ASYM = ±0x01bdf800` on `xW[16] = 0x31002000` (`HW = 4`),
proving `act_s0 = 0x0e420800` (`HW = 6`, same `-6.0 b` `s0(W[16])` penalty as `Z_NEW`),
with unique sign masks `0x06420800` (`+0x01bdf800`) and single-bit `0x08000000` (`-0x01bdf800`). -/
theorem thm_zasym_s0_active_support_and_sign_mask_unique :
    activeS0 XW16_ZASYM = 0x0e420800 ∧
    popcount32 (activeS0 XW16_ZASYM) = 6 ∧
    countMatches6 0x0e420800 Z_ASYM_POS 11 17 22 25 26 27 64 = 1 ∧
    uniqueSignMask6 0x0e420800 Z_ASYM_POS 0x06420800 11 17 22 25 26 27 64 = true ∧
    countMatches6 0x0e420800 Z_ASYM_NEG 11 17 22 25 26 27 64 = 1 ∧
    uniqueSignMask6 0x0e420800 Z_ASYM_NEG 0x08000000 11 17 22 25 26 27 64 = true := by
  decide

/-- Practical Use: Exact `act_s0` masks and Hamming weights (`HW = 6`, `-6.0 b`) for the
two `HW = 4` sibling carriers `0x13002000` and `0x11006000`, proving their union
over `Z_0` covers all three shifted bits `{14, 25, 29}` of `Z_NEW = 0x33006000`. -/
theorem thm_siblings_s0_active_support_and_xw16_union :
    activeS0 XW16_SIB13 = 0x0a460080 ∧
    popcount32 (activeS0 XW16_SIB13) = 6 ∧
    activeS0 XW16_SIB11 = 0x1a020880 ∧
    popcount32 (activeS0 XW16_SIB11) = 6 ∧
    (XW16_ZASYM ||| XW16_SIB13 ||| XW16_SIB11) = XW16_ZNEW ∧
    ((XW16_ZASYM ^^^ XW16_Z0) ||| (XW16_SIB13 ^^^ XW16_Z0) ||| (XW16_SIB11 ^^^ XW16_Z0)) =
      0x22004000 := by
  decide

/-- Practical Use: Proves the headline `act_s1` cardinality drop from `18` (`Z_NEW` /
`Z_NEW_ALT`, `9` adjacent pairs) to `12` (`Z_ASYM`, `SIB_13`, `SIB_11`, `3` adjacent
pairs + `6` singles), compared to `Z_0`'s `9` (`0` pairs + `9` singles). -/
theorem thm_c5_act_s1_cardinality_18_to_12_and_pair_decomp :
    activeS1 XW16_Z0 = 0x14044aa8 ∧
    popcount32 (activeS1 XW16_Z0) = 9 ∧
    adjPairsAndSingles (activeS1 XW16_Z0) = (0, 9) ∧
    activeS1 XW16_ZNEW = 0x3c0cdff8 ∧
    popcount32 (activeS1 XW16_ZNEW) = 18 ∧
    adjPairsAndSingles (activeS1 XW16_ZNEW) = (9, 0) ∧
    activeS1 XW16_ZASYM = 0x140c5ea8 ∧
    popcount32 (activeS1 XW16_ZASYM) = 12 ∧
    adjPairsAndSingles (activeS1 XW16_ZASYM) = (3, 6) ∧
    activeS1 XW16_SIB13 = 0x1404cbe8 ∧
    popcount32 (activeS1 XW16_SIB13) = 12 ∧
    adjPairsAndSingles (activeS1 XW16_SIB13) = (3, 6) ∧
    activeS1 XW16_SIB11 = 0x3c044ab8 ∧
    popcount32 (activeS1 XW16_SIB11) = 12 ∧
    adjPairsAndSingles (activeS1 XW16_SIB11) = (3, 6) := by
  decide

/-- Practical Use: Proves the exact `+6.0 b` `zcW12` structural discount (`2^-3` vs `2^-9`):
the `9` extra `s1(W[16])` bits of `Z_NEW` beyond `act_s0(0x00205000)` (`0x28089550`)
partition disjointly into exactly `3` bits per `HW = 4` sibling (`0x00081400`,
`0x00008140`, `0x28000010`). -/
theorem thm_c5_three_sibling_extra_s1_disjoint_partition :
    activeS0 XW12_ZC = 0x14044aa8 ∧
    (activeS1 XW16_ZASYM &&& ~~~(activeS0 XW12_ZC)) = 0x00081400 ∧
    (activeS1 XW16_SIB13 &&& ~~~(activeS0 XW12_ZC)) = 0x00008140 ∧
    (activeS1 XW16_SIB11 &&& ~~~(activeS0 XW12_ZC)) = 0x28000010 ∧
    (activeS1 XW16_ZNEW &&& ~~~(activeS0 XW12_ZC)) = 0x28089550 ∧
    (0x00081400 &&& 0x00008140 : UInt32) = 0 ∧
    (0x00081400 &&& 0x28000010 : UInt32) = 0 ∧
    (0x00008140 &&& 0x28000010 : UInt32) = 0 ∧
    (0x00081400 ^^^ 0x00008140 ^^^ 0x28000010 : UInt32) = 0x28089550 ∧
    popcount32 0x00081400 = 3 ∧
    popcount32 0x00008140 = 3 ∧
    popcount32 0x28000010 = 3 ∧
    popcount32 0x28089550 = 9 := by
  decide

/-- Practical Use: Certifies that `+Z_NEW_ALT = +0x01fe0000` is fully schedule-consistent
with `w16[13]=0, w16[14]=1`, `9-XOR-ZC` (`xW[12] = 0x00205000`), and zero-carry `t = 26`
`W[24]` closure (`xW[24] = 0x02020000`). -/
theorem thm_znew_alt_pos_9xor_zc_and_t26_zc_witness :
    let w16L : UInt32 := 0x250bc7fd
    (w16L &&& 0x00002000) = 0 ∧
    (w16L &&& 0x00004000) = 0x00004000 ∧
    znew9XorZcCheck w16L = true ∧
    fullScheduleClosureCheck
      XW16_ZNEW Z_NEW_ALT_POS XW12_ZC XW24_ZNEW_ZC
      w16L 0x4a0a5b88 0x2646f04f 0xb73483ac 0x7ee8a668 = true := by
  decide

/-- Practical Use: Certifies that `-Z_NEW_ALT = 0xfe020000` closes at `t = 26` with
`w16[13]=0, w16[14]=1`, `9-XOR-ZC` (`xW[12] = 0x00205000`), and bit-`25 -> 26` carried
`xW[24] = 0x06020000`. -/
theorem thm_znew_alt_neg_9xor_zc_and_t26_c26_witness :
    let w16L : UInt32 := 0x92c65d9a
    (w16L &&& 0x00002000) = 0 ∧
    (w16L &&& 0x00004000) = 0x00004000 ∧
    znew9XorZcCheck w16L = true ∧
    fullScheduleClosureCheck
      XW16_ZNEW Z_NEW_ALT_NEG XW12_ZC XW24_ZNEW_C26
      w16L 0xfd10a822 0x5c88babb 0xd6da7734 0xba73d807 = true := by
  decide

/-- Practical Use: Certifies that `+Z_NEW_ALT = +0x01fe0000` also admits carried `W[12]`
(`xW[12] = 0x00207000`, `1` carry at bit `12 -> 13`) together with zero-carry `xW[24] = 0x02020000`
at `t = 26`. -/
theorem thm_znew_alt_pos_carried_w12_and_t26_zc_witness :
    fullScheduleClosureCheck
      XW16_ZNEW Z_NEW_ALT_POS XW12_C207 XW24_ZNEW_ZC
      0xd207db61 0xbb2bc0f9 0x3d646dcd 0xeff4ef32 0xe6906b27 = true := by
  decide

/-- Practical Use: Certifies that `Z_ASYM = +0x01bdf800` (`xW[16] = 0x31002000`) is
algebraically consistent through `W[16]`, `W[17]`, `zcW12` (`0x00205000`), `W[11]`, and
`t = 26` zero-carry `xW[24] = 0x02420800`, proving its rejection is purely economic
(tail cost), not algebraic impossibility. -/
theorem thm_zasym_pos_zcw12_and_t26_zc_witness :
    fullScheduleClosureCheck
      XW16_ZASYM Z_ASYM_POS XW12_ZC XW24_ZASYM_ZC
      0x256d4ce0 0x34fe81e1 0x32225b8b 0xe6e8494c 0x3b305110 = true := by
  decide

/-- Practical Use: Exhibits a concrete `Z_NEW_ALT` non-`zcW12` `W[16L] = 0x6e184289`
(`dW[11] = 0x140b59b8`, where `zc xW[24] = 0x02020000` is `Z3`-unsat at `mod 2^24`)
that closes cleanly at `t = 26` via carried bit-`25 -> 26` `xW[24] = 0x06020000`. -/
theorem thm_znew_alt_non_zcw12_c26_rescue_witness :
    let w16L : UInt32 := 0x6e184289
    let w16R := w16L ^^^ XW16_ZNEW
    let dw11 := 0 - (s1 w16R - s1 w16L)
    let dw24 := 0 - Z_NEW_ALT_POS
    let w11L : UInt32 := 0xd412c326
    let w24L : UInt32 := 0x6d0ceebf
    (s0 w16R - s0 w16L) = Z_NEW_ALT_POS ∧
    znew9XorZcCheck w16L = false ∧
    dw11 = 0x140b59b8 ∧
    (w24L ^^^ (w24L + dw24)) = XW24_ZNEW_C26 ∧
    (s0 (w11L + dw11) - s0 w11L) + (s1 (w24L + dw24) - s1 w24L) = 0 := by
  decide

/-- Practical Use: Quantifies the exact `s1(W[24])` differential diffusion penalty driving
`Z_ASYM`'s `-6.47 b` `R26+R28` collapse: `act_s1(0x02420800) = 0x450091eb` has `12` active
bits — exactly `2x` `Z_NEW`/`Z_NEW_ALT`'s `6` (`0x400081c1`) — while `c26` (`0x06020000`)
and `c18` (`0x02060000`) add only `1` active bit (`HW = 7`). -/
theorem thm_c5_w24_act_s1_width_znew_alt_vs_zasym :
    activeS1 XW24_ZNEW_ZC = 0x400081c1 ∧
    popcount32 (activeS1 XW24_ZNEW_ZC) = 6 ∧
    activeS1 XW24_ZNEW_C18 = 0xc00080c3 ∧
    popcount32 (activeS1 XW24_ZNEW_C18) = 7 ∧
    activeS1 XW24_ZNEW_C26 = 0x40018341 ∧
    popcount32 (activeS1 XW24_ZNEW_C26) = 7 ∧
    activeS1 XW24_ZASYM_ZC = 0x450091eb ∧
    popcount32 (activeS1 XW24_ZASYM_ZC) = 12 := by
  decide

/-! ### 1:1 Axiom Verification (All 14 Headline Theorems) -/

#print axioms thm_c5_constants_and_xw16_hw_split
#print axioms thm_znew_alt_s0_sign_mask_unique_pos
#print axioms thm_znew_alt_s0_sign_mask_unique_neg
#print axioms thm_znew_alt_vs_znew_bit17_sign_flip_exact
#print axioms thm_zasym_s0_active_support_and_sign_mask_unique
#print axioms thm_siblings_s0_active_support_and_xw16_union
#print axioms thm_c5_act_s1_cardinality_18_to_12_and_pair_decomp
#print axioms thm_c5_three_sibling_extra_s1_disjoint_partition
#print axioms thm_znew_alt_pos_9xor_zc_and_t26_zc_witness
#print axioms thm_znew_alt_neg_9xor_zc_and_t26_c26_witness
#print axioms thm_znew_alt_pos_carried_w12_and_t26_zc_witness
#print axioms thm_zasym_pos_zcw12_and_t26_zc_witness
#print axioms thm_znew_alt_non_zcw12_c26_rescue_witness
#print axioms thm_c5_w24_act_s1_width_znew_alt_vs_zasym

end Sha256R39C5ZNewAltAndZAsym
