set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Sha256R39B31V86SwarUnpack — SWAR unpack wiring and `b = 31` schedule identities (Double-Claw `v8.6`)

Pure-kernel Lean 4 (core only: no imports, no `Mathlib`; no `sorry`, no `native_decide`, no `bv_decide`,
no custom axioms).  Backs the hardened SWAR bank unpack and schedule algebra of the live Yukon Double-Claw
`v8.6` submission (`83.079912798927 g`, submission `adf463d1-c4af-4746-96d3-79db13648ff7`).

Attribution: the `K_31-NAF5` schedules are Dariia Porechna's (`@dariolina`, valid Yukon submission
`ef0e26f8-c821-488c-9326-8eaf0b223028`); credit also to Lamb (`@lamb356`), Devon Jonte, Li et al.
(`ePrint 2026/1120`) and CyberAxe (`@Jbenisek`) for the lines of work this engine builds on.

Source modelled (read-only): the freestanding `v8.6` engine's `pack32_u1`, `pk2`, `spread32_even_v86`,
`TR64_PAIR`, `TRANSPOSE32X64` and `V86_UNPACK_BANKS`.  The 80 `TR64_PAIR` calls and every constant mask of
`spread32_even_v86` below are copied from the C text by script and compared with the definitions here.

Every `|` of `V86_UNPACK_BANKS` is one of: the five stage merges inside `spread32_even_v86`, the Morton
interleave `spread32_even_v86(a) | (spread32_even_v86(b) << 1)` (`yword`), or `pk2(lo, hi) = lo | (hi << 32)`;
the 80 `TR64_PAIR` calls of `TRANSPOSE32X64(t0_)` / `TRANSPOSE32X64(t1_)` contribute two `|` each.  All of them are
covered below for ALL inputs, so each is a fixed wire merge (`0` gates in caps-v7).

* **§1 Disjoint-support wiring law** (`disj_wiring`, `disj_wiring_forall`): for every width `w`,
  `x &&& y = 0 → x ||| y = x + y ∧ x ||| y = x ^^^ y`.  Used for the 32-term `|` chain of `pack32_u1`
  (`pack_step_disjoint`, `pack32_bit`: bit `i` of the result is exactly `b_i`) and for `pk2`
  (`pk2_disjoint`, `pk2_bit`).
* **§2 `spread32_even_v86`**: all five `|` stages join disjoint operands for EVERY 64-bit input
  (`spread_stages_disjoint`, `spread_stages_wiring`); bit `i < 32` of `x` lands in bit `2 i` and every odd bit
  is `0` (`spread_bit`, `spread_even`, `spread_odd`); the `UB_Y` Morton interleave
  `spread(x) | (spread(y) << 1)` is disjoint for all `x`, `y` (`interleave_disjoint`) and places `x_i` at bit
  `2 i`, `y_i` at bit `2 i + 1` (`yword_even`, `yword_odd`).
* **§3 `TR64_PAIR` / `TRANSPOSE32X64`**: both `|` of `TR64_PAIR` are disjoint for all `A`, `B` whenever
  `M & NM = 0` (`tr_pair_disjoint`, `tr_pair_wiring`), which holds for all 80 operations (`ops_wellformed`,
  `ops_disjoint`, `tr_masks_complementary`); each pair step is an involution (`tr_pair_involution_all`); the
  whole 80-step network is the exact `32 x 64` bit-matrix transpose, with bit `i` of the low (high) half of
  row `b` equal to bit `b` (`b + 32`) of limb `i` (`net_bit`), and it is an involution (`net_involution`).
* **§4 `b = 31` schedule identities**: `sigma0 (x ^^^ 0x80000000) = sigma0 x ^^^ 0x11002000`,
  `sigma1 (x ^^^ 0x80000000) = sigma1 x ^^^ 0x00205000`, and
  `sigma0 (sigma1 0x80000000) = sigma1 (sigma0 0x80000000) = 0x14044aa8`
  (`sigma0_flip31`, `sigma1_flip31`, `sigma_commute_top`, `sigma_commute_flip31`).
-/

namespace Sha256R39B31V86SwarUnpack

/-! ## §0  Finite case-split helper -/

theorem forall_lt64 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39) (h40 : P 40) (h41 : P 41) (h42 : P 42) (h43 : P 43) (h44 : P 44) (h45 : P 45) (h46 : P 46) (h47 : P 47) (h48 : P 48) (h49 : P 49) (h50 : P 50) (h51 : P 51) (h52 : P 52) (h53 : P 53) (h54 : P 54) (h55 : P 55) (h56 : P 56) (h57 : P 57) (h58 : P 58) (h59 : P 59) (h60 : P 60) (h61 : P 61) (h62 : P 62) (h63 : P 63) :
    ∀ j, j < 64 → P j := by
  intro j hj
  match j, hj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | 8, _ => exact h8
  | 9, _ => exact h9
  | 10, _ => exact h10
  | 11, _ => exact h11
  | 12, _ => exact h12
  | 13, _ => exact h13
  | 14, _ => exact h14
  | 15, _ => exact h15
  | 16, _ => exact h16
  | 17, _ => exact h17
  | 18, _ => exact h18
  | 19, _ => exact h19
  | 20, _ => exact h20
  | 21, _ => exact h21
  | 22, _ => exact h22
  | 23, _ => exact h23
  | 24, _ => exact h24
  | 25, _ => exact h25
  | 26, _ => exact h26
  | 27, _ => exact h27
  | 28, _ => exact h28
  | 29, _ => exact h29
  | 30, _ => exact h30
  | 31, _ => exact h31
  | 32, _ => exact h32
  | 33, _ => exact h33
  | 34, _ => exact h34
  | 35, _ => exact h35
  | 36, _ => exact h36
  | 37, _ => exact h37
  | 38, _ => exact h38
  | 39, _ => exact h39
  | 40, _ => exact h40
  | 41, _ => exact h41
  | 42, _ => exact h42
  | 43, _ => exact h43
  | 44, _ => exact h44
  | 45, _ => exact h45
  | 46, _ => exact h46
  | 47, _ => exact h47
  | 48, _ => exact h48
  | 49, _ => exact h49
  | 50, _ => exact h50
  | 51, _ => exact h51
  | 52, _ => exact h52
  | 53, _ => exact h53
  | 54, _ => exact h54
  | 55, _ => exact h55
  | 56, _ => exact h56
  | 57, _ => exact h57
  | 58, _ => exact h58
  | 59, _ => exact h59
  | 60, _ => exact h60
  | 61, _ => exact h61
  | 62, _ => exact h62
  | 63, _ => exact h63
  | j+64, h => exact absurd h (by omega)


/-! ## §1  Disjoint-support wiring law -/

/-- If two words have disjoint supports (`x &&& y = 0`), `|`, `+` and `^` coincide: the `|` is a fixed wire
    merge with no carry and no gate (`0` gates in caps-v7). -/
theorem disj_wiring {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) :
    x ||| y = x + y ∧ x ||| y = x ^^^ y := by
  have hx : x ||| y = x ^^^ y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (fun z => z.getLsbD i) h
    simp [hi] at this
    simp [hi]
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  exact ⟨(BitVec.add_eq_or_of_and_eq_zero x y h).symm, hx⟩

/-- The same law, universally quantified exactly as in the statement of the lab. -/
theorem disj_wiring_forall {w : Nat} :
    ∀ (x y : BitVec w), x &&& y = 0#w → (x ||| y = x + y ∧ x ||| y = x ^^^ y) :=
  fun x y h => disj_wiring x y h

/-! ### `pack32_u1`: the 32-way `|` of single-bit terms `(u32)b_i << i` -/

/-- Term `k` of `pack32_u1`: `(u32)b << k` for a one-bit value `b`. -/
def pterm (b : BitVec 1) (k : Nat) : BitVec 32 := b.setWidth 32 <<< k

/-- Left-fold of the first `n` terms (`t0 | t1 | ... | t_{n-1}`, C's left-associative `|` chain). -/
def packPrefix (b : Nat → BitVec 1) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 => packPrefix b n ||| pterm (b n) n

/-- `pack32_u1(b0, ..., b31)`: the full 32-term chain. -/
def pack32 (b : Nat → BitVec 1) : BitVec 32 := packPrefix b 32

theorem pterm_bit (b : BitVec 1) (k i : Nat) :
    (pterm b k).getLsbD i = (decide (i < 32) && decide (k ≤ i) && decide (i - k = 0) && b.getLsbD 0) := by
  simp only [pterm, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · by_cases hk : i < k
    · simp [h32, hk, show ¬ k ≤ i by omega]
    · by_cases h0 : i - k = 0
      · simp [h32, hk, h0, show k ≤ i by omega]
      · have : b.getLsbD (i - k) = false := BitVec.getLsbD_of_ge b (i - k) (by omega)
        simp [h32, hk, h0, this]
  · simp [h32]

/-- Every `|` of the chain is disjoint: the accumulated prefix only holds bits `< n`, term `n` only bit `n`. -/
theorem pack_step_disjoint (b : Nat → BitVec 1) (n : Nat) :
    packPrefix b n &&& pterm (b n) n = 0#32 := by
  have key : ∀ m i, (packPrefix b m).getLsbD i = true → i < m := by
    intro m
    induction m with
    | zero => intro i h; simp [packPrefix] at h
    | succ m ih =>
      intro i h
      simp only [packPrefix, BitVec.getLsbD_or, Bool.or_eq_true, pterm_bit] at h
      rcases h with h | h
      · have := ih i h; omega
      · simp at h; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, pterm_bit, BitVec.getLsbD_zero]
  by_cases h : (packPrefix b n).getLsbD i = true
  · have := key n i h
    have : ¬ (n ≤ i) := by omega
    simp [this]
  · simp at h; simp [h]

/-- Exact wire placement: bit `i < 32` of `pack32_u1` is exactly `b_i`; nothing else is set. -/
theorem packPrefix_bit (b : Nat → BitVec 1) (n i : Nat) :
    (packPrefix b n).getLsbD i = (decide (i < n) && decide (i < 32) && (b i).getLsbD 0) := by
  induction n with
  | zero => simp [packPrefix]
  | succ n ih =>
    simp only [packPrefix, BitVec.getLsbD_or, ih, pterm_bit]
    by_cases h : i = n
    · subst h; simp
    · by_cases h2 : i < n
      · have : i < n + 1 := by omega
        simp [h2, this, show ¬ (n ≤ i) by omega]
      · have : ¬ i < n + 1 := by omega
        simp [h2, this]
        intro _ _ _; omega

theorem pack32_bit (b : Nat → BitVec 1) (i : Nat) :
    (pack32 b).getLsbD i = (decide (i < 32) && (b i).getLsbD 0) := by
  simp [pack32, packPrefix_bit]

/-- Each step is a carry-free add and an xor (so the whole chain is a fixed wiring). -/
theorem pack_step_wiring (b : Nat → BitVec 1) (n : Nat) :
    packPrefix b n ||| pterm (b n) n = packPrefix b n + pterm (b n) n ∧
    packPrefix b n ||| pterm (b n) n = packPrefix b n ^^^ pterm (b n) n :=
  disj_wiring _ _ (pack_step_disjoint b n)

/-- The literal 32-argument form used in the C source. -/
def pack32_u1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 1) : BitVec 32 :=
  pterm b0 0 ||| pterm b1 1 ||| pterm b2 2 ||| pterm b3 3 ||| pterm b4 4 ||| pterm b5 5 ||| pterm b6 6 |||
  pterm b7 7 ||| pterm b8 8 ||| pterm b9 9 ||| pterm b10 10 ||| pterm b11 11 ||| pterm b12 12 |||
  pterm b13 13 ||| pterm b14 14 ||| pterm b15 15 ||| pterm b16 16 ||| pterm b17 17 ||| pterm b18 18 |||
  pterm b19 19 ||| pterm b20 20 ||| pterm b21 21 ||| pterm b22 22 ||| pterm b23 23 ||| pterm b24 24 |||
  pterm b25 25 ||| pterm b26 26 ||| pterm b27 27 ||| pterm b28 28 ||| pterm b29 29 ||| pterm b30 30 |||
  pterm b31 31

theorem pack32_u1_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 1) :
    pack32_u1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 =
    pack32 (fun i => [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31].getD i 0#1) := by
  simp [pack32_u1, pack32, packPrefix, List.getD]

/-! ### `pk2(lo, hi) = (u64)lo | ((u64)hi << 32)` -/

def pk2 (lo hi : BitVec 32) : BitVec 64 := lo.setWidth 64 ||| (hi.setWidth 64 <<< 32)

theorem pk2_disjoint (lo hi : BitVec 32) : lo.setWidth 64 &&& (hi.setWidth 64 <<< 32) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  by_cases h : i < 32
  · simp [h]
  · have : lo.getLsbD i = false := BitVec.getLsbD_of_ge lo i (by omega)
    simp [this]

theorem pk2_wiring (lo hi : BitVec 32) :
    pk2 lo hi = lo.setWidth 64 + (hi.setWidth 64 <<< 32) ∧ pk2 lo hi = lo.setWidth 64 ^^^ (hi.setWidth 64 <<< 32) :=
  disj_wiring _ _ (pk2_disjoint lo hi)

theorem pk2_bit (lo hi : BitVec 32) (i : Nat) :
    (pk2 lo hi).getLsbD i =
      (decide (i < 32) && lo.getLsbD i || decide (32 ≤ i) && decide (i < 64) && hi.getLsbD (i - 32)) := by
  simp only [pk2, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, show i < 64 by omega, show ¬ 32 ≤ i by omega]
  · have h1 : lo.getLsbD i = false := BitVec.getLsbD_of_ge lo i (by omega)
    by_cases h2 : i < 64
    · simp [h, h1, h2, show 32 ≤ i by omega, show i - 32 < 64 by omega]
    · simp [h, h1, h2]

/-! ## §2  `spread32_even_v86`: five disjoint-mask stages -/

/-- one stage `(a & M1) | ((a & M2) << k)`. -/
def sstage (M1 M2 : BitVec 64) (k : Nat) (a : BitVec 64) : BitVec 64 := (a &&& M1) ||| ((a &&& M2) <<< k)

/-- Generic stage disjointness: it only needs the *constant* fact `M1 & (M2 << k) = 0`. -/
theorem sstage_disj (M1 M2 : BitVec 64) (k : Nat) (h : M1 &&& (M2 <<< k) = 0#64) (a : BitVec 64) :
    (a &&& M1) &&& ((a &&& M2) <<< k) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun z => z.getLsbD i) h
  simp [hi] at this
  simp [hi, BitVec.getLsbD_shiftLeft] at this ⊢
  cases hx : a.getLsbD i <;> simp_all

/-- `spread32_even_v86(x)` exactly as in the C source (u32 `x` zero-extended to u64, five stages). -/
def spread32 (x : BitVec 32) : BitVec 64 :=
  let a := x.setWidth 64
  let a := sstage 0x000000000000ffff#64 0x00000000ffff0000#64 16 a
  let a := sstage 0x000000ff000000ff#64 0x0000ff000000ff00#64 8 a
  let a := sstage 0x000f000f000f000f#64 0x00f000f000f000f0#64 4 a
  let a := sstage 0x0303030303030303#64 0x0c0c0c0c0c0c0c0c#64 2 a
  sstage 0x1111111111111111#64 0x2222222222222222#64 1 a

/-- **Stage disjointness (universal)**: for EVERY 64-bit input, every one of the five `|` of
    `spread32_even_v86` joins two operands with disjoint supports. -/
theorem spread_stages_disjoint (a : BitVec 64) :
    (a &&& 0x000000000000ffff#64) &&& ((a &&& 0x00000000ffff0000#64) <<< 16) = 0#64 ∧
    (a &&& 0x000000ff000000ff#64) &&& ((a &&& 0x0000ff000000ff00#64) <<< 8) = 0#64 ∧
    (a &&& 0x000f000f000f000f#64) &&& ((a &&& 0x00f000f000f000f0#64) <<< 4) = 0#64 ∧
    (a &&& 0x0303030303030303#64) &&& ((a &&& 0x0c0c0c0c0c0c0c0c#64) <<< 2) = 0#64 ∧
    (a &&& 0x1111111111111111#64) &&& ((a &&& 0x2222222222222222#64) <<< 1) = 0#64 :=
  ⟨sstage_disj _ _ _ (by decide) a, sstage_disj _ _ _ (by decide) a, sstage_disj _ _ _ (by decide) a,
   sstage_disj _ _ _ (by decide) a, sstage_disj _ _ _ (by decide) a⟩

/-- Hence every `|` of the spread is also a carry-free `+` and an `^`. -/
theorem spread_stages_wiring (a : BitVec 64) :
    (a &&& 0x000000000000ffff#64) ||| ((a &&& 0x00000000ffff0000#64) <<< 16) =
      (a &&& 0x000000000000ffff#64) + ((a &&& 0x00000000ffff0000#64) <<< 16) ∧
    (a &&& 0x000000ff000000ff#64) ||| ((a &&& 0x0000ff000000ff00#64) <<< 8) =
      (a &&& 0x000000ff000000ff#64) ^^^ ((a &&& 0x0000ff000000ff00#64) <<< 8) ∧
    (a &&& 0x000f000f000f000f#64) ||| ((a &&& 0x00f000f000f000f0#64) <<< 4) =
      (a &&& 0x000f000f000f000f#64) + ((a &&& 0x00f000f000f000f0#64) <<< 4) ∧
    (a &&& 0x0303030303030303#64) ||| ((a &&& 0x0c0c0c0c0c0c0c0c#64) <<< 2) =
      (a &&& 0x0303030303030303#64) ^^^ ((a &&& 0x0c0c0c0c0c0c0c0c#64) <<< 2) ∧
    (a &&& 0x1111111111111111#64) ||| ((a &&& 0x2222222222222222#64) <<< 1) =
      (a &&& 0x1111111111111111#64) + ((a &&& 0x2222222222222222#64) <<< 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := spread_stages_disjoint a
  exact ⟨(disj_wiring _ _ h1).1, (disj_wiring _ _ h2).2, (disj_wiring _ _ h3).1,
    (disj_wiring _ _ h4).2, (disj_wiring _ _ h5).1⟩

/-- **Bit-exact spread**: result bit `j < 64` is `x[j/2]` for even `j` and `0` for odd `j`. -/
theorem spread_bit (x : BitVec 32) :
    ∀ j, j < 64 → (spread32 x).getLsbD j = (decide (j % 2 = 0) && x.getLsbD (j / 2)) := by
  apply forall_lt64 <;>
    simp [spread32, sstage, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]

/-- Bit `i < 32` of `x` lands in bit `2 i` of the result. -/
theorem spread_even (x : BitVec 32) (i : Nat) (hi : i < 32) : (spread32 x).getLsbD (2 * i) = x.getLsbD i := by
  rw [spread_bit x (2 * i) (by omega)]
  have : 2 * i / 2 = i := by omega
  simp [this]

/-- Every odd bit of the result is `0`. -/
theorem spread_odd (x : BitVec 32) (j : Nat) (hj : j % 2 = 1) : (spread32 x).getLsbD j = false := by
  by_cases h : j < 64
  · rw [spread_bit x j h]; simp [hj]
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- Spread is the exact even-bit interleave: all odd bits `0` ⇒ the support of `spread32 x` lies in the even mask. -/
theorem spread_and_even_mask (x : BitVec 32) : spread32 x &&& 0xaaaaaaaaaaaaaaaa#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  rw [spread_bit x j hj]
  revert j; apply forall_lt64 <;> simp

/-- Interleaving two spreads is disjoint (even lane vs odd lane) for every pair of inputs. -/
theorem interleave_disjoint (x y : BitVec 32) : spread32 x &&& (spread32 y <<< 1) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hj, decide_true,
    Bool.true_and]
  by_cases h0 : j = 0
  · simp [h0]
  · by_cases hp : j % 2 = 0
    · have : (spread32 y).getLsbD (j - 1) = false := spread_odd y (j - 1) (by omega)
      simp [this]
    · simp [spread_odd x j (by omega)]

/-- `UB_Y = u128_mk2((spread(x0) | (spread(y0) << 1)), ...)`: each 64-bit half is the Morton interleave. -/
def yword (x y : BitVec 32) : BitVec 64 := spread32 x ||| (spread32 y <<< 1)

theorem yword_wiring (x y : BitVec 32) :
    yword x y = spread32 x + (spread32 y <<< 1) ∧ yword x y = spread32 x ^^^ (spread32 y <<< 1) :=
  disj_wiring _ _ (interleave_disjoint x y)

theorem yword_even (x y : BitVec 32) (i : Nat) (hi : i < 32) : (yword x y).getLsbD (2 * i) = x.getLsbD i := by
  have h1 : (spread32 y <<< 1).getLsbD (2 * i) = false := by
    simp only [BitVec.getLsbD_shiftLeft]
    by_cases h : 2 * i = 0
    · simp [h]
    · simp [spread_odd y (2 * i - 1) (by omega)]
  simp [yword, BitVec.getLsbD_or, h1, spread_even x i hi]

theorem yword_odd (x y : BitVec 32) (i : Nat) (hi : i < 32) : (yword x y).getLsbD (2 * i + 1) = y.getLsbD i := by
  have h1 : (spread32 x).getLsbD (2 * i + 1) = false := spread_odd x _ (by omega)
  have h2 : (spread32 y <<< 1).getLsbD (2 * i + 1) = y.getLsbD i := by
    simp only [BitVec.getLsbD_shiftLeft]
    have : 2 * i + 1 - 1 = 2 * i := by omega
    simp [this, spread_even y i hi]
    omega
  simp [yword, BitVec.getLsbD_or, h1, h2]


/-! ## §3  `TR64_PAIR` and `TRANSPOSE32X64` -/

/-- New value of `A` in `TR64_PAIR(A, B, J, M, NM)`: `(A & M) | ((B << J) & NM)`. -/
def trA (A B M NM : BitVec 64) (J : Nat) : BitVec 64 := (A &&& M) ||| ((B <<< J) &&& NM)
/-- New value of `B`: `((A >> J) & M) | (B & NM)` (with the *old* `A`, `B`: C's `_tra`, `_trb`). -/
def trB (A B M NM : BitVec 64) (J : Nat) : BitVec 64 := ((A >>> J) &&& M) ||| (B &&& NM)

/-- Both `|` of `TR64_PAIR` join disjoint operands, for ALL 64-bit `A`, `B`, whenever `M & NM = 0`. -/
theorem tr_pair_disjoint (A B M NM : BitVec 64) (J : Nat) (h : M &&& NM = 0#64) :
    (A &&& M) &&& ((B <<< J) &&& NM) = 0#64 ∧ ((A >>> J) &&& M) &&& (B &&& NM) = 0#64 := by
  constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  all_goals
    have := congrArg (fun z => z.getLsbD i) h
    simp [hi] at this
    simp [hi, BitVec.getLsbD_shiftLeft]
    cases hm : M.getLsbD i <;> cases hn : NM.getLsbD i <;> simp_all

/-- ... hence both are carry-free `+` and `^` (fixed wiring). -/
theorem tr_pair_wiring (A B M NM : BitVec 64) (J : Nat) (h : M &&& NM = 0#64) :
    ((A &&& M) ||| ((B <<< J) &&& NM) = (A &&& M) + ((B <<< J) &&& NM) ∧
     (A &&& M) ||| ((B <<< J) &&& NM) = (A &&& M) ^^^ ((B <<< J) &&& NM)) ∧
    (((A >>> J) &&& M) ||| (B &&& NM) = ((A >>> J) &&& M) + (B &&& NM) ∧
     ((A >>> J) &&& M) ||| (B &&& NM) = ((A >>> J) &&& M) ^^^ (B &&& NM)) :=
  ⟨disj_wiring _ _ (tr_pair_disjoint A B M NM J h).1, disj_wiring _ _ (tr_pair_disjoint A B M NM J h).2⟩

/-- The five `(J, M, NM)` triples used by `TRANSPOSE32X64` all satisfy `M & NM = 0` (and `M | NM = ~0`). -/
theorem tr_masks_complementary :
    (0x0000ffff0000ffff#64 &&& 0xffff0000ffff0000#64 = 0#64 ∧ 0x0000ffff0000ffff#64 ||| 0xffff0000ffff0000#64 = ~~~0#64) ∧
    (0x00ff00ff00ff00ff#64 &&& 0xff00ff00ff00ff00#64 = 0#64 ∧ 0x00ff00ff00ff00ff#64 ||| 0xff00ff00ff00ff00#64 = ~~~0#64) ∧
    (0x0f0f0f0f0f0f0f0f#64 &&& 0xf0f0f0f0f0f0f0f0#64 = 0#64 ∧ 0x0f0f0f0f0f0f0f0f#64 ||| 0xf0f0f0f0f0f0f0f0#64 = ~~~0#64) ∧
    (0x3333333333333333#64 &&& 0xcccccccccccccccc#64 = 0#64 ∧ 0x3333333333333333#64 ||| 0xcccccccccccccccc#64 = ~~~0#64) ∧
    (0x5555555555555555#64 &&& 0xaaaaaaaaaaaaaaaa#64 = 0#64 ∧ 0x5555555555555555#64 ||| 0xaaaaaaaaaaaaaaaa#64 = ~~~0#64) := by
  decide

/-- Finite side facts about `(J, M, NM)` (all decided for the five concrete triples below). -/
structure Facts (J : Nat) (M NM : BitVec 64) : Prop where
  hM : ∀ c, c < 64 → M.getLsbD c = decide (c &&& J = 0)
  hN : ∀ c, c < 64 → NM.getLsbD c = !decide (c &&& J = 0)
  hc1 : ∀ c, c < 64 → c &&& J ≠ 0 → J ≤ c ∧ c - J = c ^^^ J ∧ (c - J) &&& J = 0
  hc0 : ∀ c, c < 64 → c &&& J = 0 → J + c = c ^^^ J ∧ J + c < 64 ∧ (J + c) &&& J ≠ 0
  hr1 : ∀ r, r < 32 → r &&& J ≠ 0 → J ≤ r ∧ r - J = r ^^^ J
  hr0 : ∀ r, r < 32 → r &&& J = 0 → r + J = r ^^^ J ∧ r + J < 32

theorem facts16 : Facts 16 0x0000ffff0000ffff#64 0xffff0000ffff0000#64 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem facts8 : Facts 8 0x00ff00ff00ff00ff#64 0xff00ff00ff00ff00#64 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem facts4 : Facts 4 0x0f0f0f0f0f0f0f0f#64 0xf0f0f0f0f0f0f0f0#64 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem facts2 : Facts 2 0x3333333333333333#64 0xcccccccccccccccc#64 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem facts1 : Facts 1 0x5555555555555555#64 0xaaaaaaaaaaaaaaaa#64 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **`TR64_PAIR` is an involution** (applying the pair step twice returns `(A, B)`), for every 64-bit
    `A`, `B` and each of the five stage parameters. -/
theorem tr_pair_involution {J : Nat} {M NM : BitVec 64} (hF : Facts J M NM) (A B : BitVec 64) :
    trA (trA A B M NM J) (trB A B M NM J) M NM J = A ∧
    trB (trA A B M NM J) (trB A B M NM J) M NM J = B := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro c hc
    by_cases h0 : c &&& J = 0
    · simp only [trA, trB, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hF.hM c hc, hF.hN c hc]
      simp [h0]
    · obtain ⟨h1, h2, h3⟩ := hF.hc1 c hc h0
      simp only [trA, trB, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, hF.hM c hc, hF.hN c hc, hF.hM (c - J) (by omega), hF.hN (c - J) (by omega)]
      simp [h0, h3, hc, show ¬ c < J by omega, show J + (c - J) = c by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro c hc
    by_cases h0 : c &&& J = 0
    · obtain ⟨h1, h2, h3⟩ := hF.hc0 c hc h0
      simp only [trA, trB, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, hF.hM c hc, hF.hN c hc, hF.hM (J + c) h2, hF.hN (J + c) h2]
      simp [h0, h3, h2, show ¬ J + c < J by omega, show J + c - J = c by omega]
    · simp only [trA, trB, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, hF.hM c hc, hF.hN c hc]
      simp [h0]

theorem tr_pair_involution_all (A B : BitVec 64) :
    (trA (trA A B 0x0000ffff0000ffff#64 0xffff0000ffff0000#64 16) (trB A B 0x0000ffff0000ffff#64 0xffff0000ffff0000#64 16)
        0x0000ffff0000ffff#64 0xffff0000ffff0000#64 16 = A ∧
     trB (trA A B 0x0000ffff0000ffff#64 0xffff0000ffff0000#64 16) (trB A B 0x0000ffff0000ffff#64 0xffff0000ffff0000#64 16)
        0x0000ffff0000ffff#64 0xffff0000ffff0000#64 16 = B) ∧
    (trA (trA A B 0x00ff00ff00ff00ff#64 0xff00ff00ff00ff00#64 8) (trB A B 0x00ff00ff00ff00ff#64 0xff00ff00ff00ff00#64 8)
        0x00ff00ff00ff00ff#64 0xff00ff00ff00ff00#64 8 = A ∧
     trB (trA A B 0x00ff00ff00ff00ff#64 0xff00ff00ff00ff00#64 8) (trB A B 0x00ff00ff00ff00ff#64 0xff00ff00ff00ff00#64 8)
        0x00ff00ff00ff00ff#64 0xff00ff00ff00ff00#64 8 = B) ∧
    (trA (trA A B 0x0f0f0f0f0f0f0f0f#64 0xf0f0f0f0f0f0f0f0#64 4) (trB A B 0x0f0f0f0f0f0f0f0f#64 0xf0f0f0f0f0f0f0f0#64 4)
        0x0f0f0f0f0f0f0f0f#64 0xf0f0f0f0f0f0f0f0#64 4 = A ∧
     trB (trA A B 0x0f0f0f0f0f0f0f0f#64 0xf0f0f0f0f0f0f0f0#64 4) (trB A B 0x0f0f0f0f0f0f0f0f#64 0xf0f0f0f0f0f0f0f0#64 4)
        0x0f0f0f0f0f0f0f0f#64 0xf0f0f0f0f0f0f0f0#64 4 = B) ∧
    (trA (trA A B 0x3333333333333333#64 0xcccccccccccccccc#64 2) (trB A B 0x3333333333333333#64 0xcccccccccccccccc#64 2)
        0x3333333333333333#64 0xcccccccccccccccc#64 2 = A ∧
     trB (trA A B 0x3333333333333333#64 0xcccccccccccccccc#64 2) (trB A B 0x3333333333333333#64 0xcccccccccccccccc#64 2)
        0x3333333333333333#64 0xcccccccccccccccc#64 2 = B) ∧
    (trA (trA A B 0x5555555555555555#64 0xaaaaaaaaaaaaaaaa#64 1) (trB A B 0x5555555555555555#64 0xaaaaaaaaaaaaaaaa#64 1)
        0x5555555555555555#64 0xaaaaaaaaaaaaaaaa#64 1 = A ∧
     trB (trA A B 0x5555555555555555#64 0xaaaaaaaaaaaaaaaa#64 1) (trB A B 0x5555555555555555#64 0xaaaaaaaaaaaaaaaa#64 1)
        0x5555555555555555#64 0xaaaaaaaaaaaaaaaa#64 1 = B) :=
  ⟨tr_pair_involution facts16 A B, tr_pair_involution facts8 A B, tr_pair_involution facts4 A B,
   tr_pair_involution facts2 A B, tr_pair_involution facts1 A B⟩

/-! ### The 80-operation network, literally as in the macro -/

structure Op where
  a : Nat
  b : Nat
  J : Nat
  M : BitVec 64
  NM : BitVec 64

/-- Row update of a 32-row state `Nat → BitVec 64`. -/
def upd (st : Nat → BitVec 64) (k : Nat) (v : BitVec 64) : Nat → BitVec 64 := fun r => if r = k then v else st r

/-- One `TR64_PAIR(P##a, P##b, J, M, NM)`: both new rows are computed from the OLD rows. -/
def runOp (o : Op) (st : Nat → BitVec 64) : Nat → BitVec 64 :=
  upd (upd st o.a (trA (st o.a) (st o.b) o.M o.NM o.J)) o.b (trB (st o.a) (st o.b) o.M o.NM o.J)

def runOps (os : List Op) (st : Nat → BitVec 64) : Nat → BitVec 64 := os.foldl (fun s o => runOp o s) st

def stage16 : List Op := [
  ⟨0, 16, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨1, 17, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨2, 18, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨3, 19, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨4, 20, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨5, 21, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨6, 22, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨7, 23, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨8, 24, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨9, 25, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨10, 26, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨11, 27, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨12, 28, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨13, 29, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨14, 30, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩,
  ⟨15, 31, 16, 0x0000ffff0000ffff#64, 0xffff0000ffff0000#64⟩]

def stage8 : List Op := [
  ⟨0, 8, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨1, 9, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨2, 10, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨3, 11, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨4, 12, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨5, 13, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨6, 14, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨7, 15, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨16, 24, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨17, 25, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨18, 26, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨19, 27, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨20, 28, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨21, 29, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨22, 30, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩,
  ⟨23, 31, 8, 0x00ff00ff00ff00ff#64, 0xff00ff00ff00ff00#64⟩]

def stage4 : List Op := [
  ⟨0, 4, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨1, 5, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨2, 6, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨3, 7, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨8, 12, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨9, 13, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨10, 14, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨11, 15, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨16, 20, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨17, 21, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨18, 22, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨19, 23, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨24, 28, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨25, 29, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨26, 30, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩,
  ⟨27, 31, 4, 0x0f0f0f0f0f0f0f0f#64, 0xf0f0f0f0f0f0f0f0#64⟩]

def stage2 : List Op := [
  ⟨0, 2, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨1, 3, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨4, 6, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨5, 7, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨8, 10, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨9, 11, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨12, 14, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨13, 15, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨16, 18, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨17, 19, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨20, 22, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨21, 23, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨24, 26, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨25, 27, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨28, 30, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩,
  ⟨29, 31, 2, 0x3333333333333333#64, 0xcccccccccccccccc#64⟩]

def stage1 : List Op := [
  ⟨0, 1, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨2, 3, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨4, 5, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨6, 7, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨8, 9, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨10, 11, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨12, 13, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨14, 15, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨16, 17, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨18, 19, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨20, 21, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨22, 23, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨24, 25, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨26, 27, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨28, 29, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩,
  ⟨30, 31, 1, 0x5555555555555555#64, 0xaaaaaaaaaaaaaaaa#64⟩]

/-- `TRANSPOSE32X64`: 16 + 16 + 16 + 16 + 16 `TR64_PAIR` steps, in macro order. -/
def ops : List Op := stage16 ++ stage8 ++ stage4 ++ stage2 ++ stage1
def net (st : Nat → BitVec 64) : Nat → BitVec 64 := runOps ops st

theorem ops_length : ops.length = 80 := by decide

/-- Every one of the 80 operations: distinct rows `< 32`, `b = a + J`, and `(J, M, NM)` one of the five triples
    (so `M & NM = 0`, i.e. every `|` of every `TR64_PAIR` of the network is a fixed wire merge). -/
def opOk (o : Op) : Bool :=
  decide (o.a < 32) && decide (o.b < 32) && decide (o.b = o.a + o.J) && decide (o.a &&& o.J = 0) &&
  ((decide (o.J = 16) && decide (o.M = 0x0000ffff0000ffff#64) && decide (o.NM = 0xffff0000ffff0000#64)) ||
   (decide (o.J = 8) && decide (o.M = 0x00ff00ff00ff00ff#64) && decide (o.NM = 0xff00ff00ff00ff00#64)) ||
   (decide (o.J = 4) && decide (o.M = 0x0f0f0f0f0f0f0f0f#64) && decide (o.NM = 0xf0f0f0f0f0f0f0f0#64)) ||
   (decide (o.J = 2) && decide (o.M = 0x3333333333333333#64) && decide (o.NM = 0xcccccccccccccccc#64)) ||
   (decide (o.J = 1) && decide (o.M = 0x5555555555555555#64) && decide (o.NM = 0xaaaaaaaaaaaaaaaa#64)))

theorem ops_wellformed : ops.all opOk = true := by decide +kernel

/-- Every op of the network has `M & NM = 0`, hence (by `tr_pair_wiring`) 0-gate wiring for all inputs. -/
theorem ops_disjoint : ops.all (fun o => decide (o.M &&& o.NM = 0#64)) = true := by decide +kernel

/-- Semantic stage `J` on rows `< 32`. -/
def stg (J : Nat) (M NM : BitVec 64) (st : Nat → BitVec 64) (r : Nat) : BitVec 64 :=
  if r &&& J = 0 then trA (st r) (st (r + J)) M NM J else trB (st (r - J)) (st r) M NM J

/-- A stage swaps bit `J` of the row index with bit `J` of the column index. -/
def fp (J : Nat) (p : Nat × Nat) : Nat × Nat :=
  if decide (p.1 &&& J = 0) = decide (p.2 &&& J = 0) then p else (p.1 ^^^ J, p.2 ^^^ J)

theorem stg_bit {J : Nat} {M NM : BitVec 64} (hF : Facts J M NM) (st : Nat → BitVec 64) (r c : Nat)
    (hr : r < 32) (hc : c < 64) :
    (stg J M NM st r).getLsbD c = (st (fp J (r, c)).1).getLsbD (fp J (r, c)).2 := by
  unfold stg fp
  by_cases hr0 : r &&& J = 0
  · simp only [hr0, ↓reduceIte]
    obtain ⟨e1, e2⟩ := hF.hr0 r hr hr0
    by_cases hc0 : c &&& J = 0
    · simp only [trA, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hF.hM c hc, hF.hN c hc]
      simp [hr0, hc0]
    · obtain ⟨d1, d2, d3⟩ := hF.hc1 c hc hc0
      simp only [trA, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hF.hM c hc, hF.hN c hc]
      simp [hr0, hc0, hc, show ¬ c < J by omega, ← e1, ← d2]
  · simp only [hr0, ↓reduceIte]
    obtain ⟨e1, e2⟩ := hF.hr1 r hr hr0
    by_cases hc0 : c &&& J = 0
    · obtain ⟨d1, d2, d3⟩ := hF.hc0 c hc hc0
      simp only [trB, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hF.hM c hc, hF.hN c hc]
      simp [hr0, hc0, ← e2, ← d1]
    · simp only [trB, BitVec.getLsbD_or, BitVec.getLsbD_and, hF.hM c hc, hF.hN c hc]
      simp [hr0, hc0]


/-! ### Stage semantics and the exact transpose -/

theorem stage16_row (st : Nat → BitVec 64) :
    ∀ r, r < 32 → runOps stage16 st r = stg 16 0x0000ffff0000ffff#64 0xffff0000ffff0000#64 st r := by
  have key : ∀ r, r < 64 → (r < 32 → runOps stage16 st r = stg 16 0x0000ffff0000ffff#64 0xffff0000ffff0000#64 st r) := by
    apply forall_lt64 <;>
      simp [runOps, runOp, upd, stg, stage16]
  intro r hr
  exact key r (by omega) hr

theorem stage16_bit (st : Nat → BitVec 64) (p : Nat × Nat) (hr : p.1 < 32) (hc : p.2 < 64) :
    (runOps stage16 st p.1).getLsbD p.2 = (st (fp 16 p).1).getLsbD (fp 16 p).2 := by
  rw [stage16_row st p.1 hr]
  exact stg_bit facts16 st p.1 p.2 hr hc

theorem stage8_row (st : Nat → BitVec 64) :
    ∀ r, r < 32 → runOps stage8 st r = stg 8 0x00ff00ff00ff00ff#64 0xff00ff00ff00ff00#64 st r := by
  have key : ∀ r, r < 64 → (r < 32 → runOps stage8 st r = stg 8 0x00ff00ff00ff00ff#64 0xff00ff00ff00ff00#64 st r) := by
    apply forall_lt64 <;>
      simp [runOps, runOp, upd, stg, stage8]
  intro r hr
  exact key r (by omega) hr

theorem stage8_bit (st : Nat → BitVec 64) (p : Nat × Nat) (hr : p.1 < 32) (hc : p.2 < 64) :
    (runOps stage8 st p.1).getLsbD p.2 = (st (fp 8 p).1).getLsbD (fp 8 p).2 := by
  rw [stage8_row st p.1 hr]
  exact stg_bit facts8 st p.1 p.2 hr hc

theorem stage4_row (st : Nat → BitVec 64) :
    ∀ r, r < 32 → runOps stage4 st r = stg 4 0x0f0f0f0f0f0f0f0f#64 0xf0f0f0f0f0f0f0f0#64 st r := by
  have key : ∀ r, r < 64 → (r < 32 → runOps stage4 st r = stg 4 0x0f0f0f0f0f0f0f0f#64 0xf0f0f0f0f0f0f0f0#64 st r) := by
    apply forall_lt64 <;>
      simp [runOps, runOp, upd, stg, stage4]
  intro r hr
  exact key r (by omega) hr

theorem stage4_bit (st : Nat → BitVec 64) (p : Nat × Nat) (hr : p.1 < 32) (hc : p.2 < 64) :
    (runOps stage4 st p.1).getLsbD p.2 = (st (fp 4 p).1).getLsbD (fp 4 p).2 := by
  rw [stage4_row st p.1 hr]
  exact stg_bit facts4 st p.1 p.2 hr hc

theorem stage2_row (st : Nat → BitVec 64) :
    ∀ r, r < 32 → runOps stage2 st r = stg 2 0x3333333333333333#64 0xcccccccccccccccc#64 st r := by
  have key : ∀ r, r < 64 → (r < 32 → runOps stage2 st r = stg 2 0x3333333333333333#64 0xcccccccccccccccc#64 st r) := by
    apply forall_lt64 <;>
      simp [runOps, runOp, upd, stg, stage2]
  intro r hr
  exact key r (by omega) hr

theorem stage2_bit (st : Nat → BitVec 64) (p : Nat × Nat) (hr : p.1 < 32) (hc : p.2 < 64) :
    (runOps stage2 st p.1).getLsbD p.2 = (st (fp 2 p).1).getLsbD (fp 2 p).2 := by
  rw [stage2_row st p.1 hr]
  exact stg_bit facts2 st p.1 p.2 hr hc

theorem stage1_row (st : Nat → BitVec 64) :
    ∀ r, r < 32 → runOps stage1 st r = stg 1 0x5555555555555555#64 0xaaaaaaaaaaaaaaaa#64 st r := by
  have key : ∀ r, r < 64 → (r < 32 → runOps stage1 st r = stg 1 0x5555555555555555#64 0xaaaaaaaaaaaaaaaa#64 st r) := by
    apply forall_lt64 <;>
      simp [runOps, runOp, upd, stg, stage1]
  intro r hr
  exact key r (by omega) hr

theorem stage1_bit (st : Nat → BitVec 64) (p : Nat × Nat) (hr : p.1 < 32) (hc : p.2 < 64) :
    (runOps stage1 st p.1).getLsbD p.2 = (st (fp 1 p).1).getLsbD (fp 1 p).2 := by
  rw [stage1_row st p.1 hr]
  exact stg_bit facts1 st p.1 p.2 hr hc

theorem net_eq (st : Nat → BitVec 64) :
    net st = runOps stage1 (runOps stage2 (runOps stage4 (runOps stage8 (runOps stage16 st)))) := by
  simp [net, ops, runOps, List.foldl_append]

/-- Every stage keeps `(row, column)` inside `32 x 64`. -/
theorem fp_lt : ∀ J, J ∈ [16, 8, 4, 2, 1] → ∀ r, r < 32 → ∀ c, c < 64 →
    (fp J (r, c)).1 < 32 ∧ (fp J (r, c)).2 < 64 := by decide +kernel

/-- Composition of the five bit swaps is the transpose index map `(r, c) -> (c mod 32, r + 32 (c / 32))`. -/
theorem fp_compose : ∀ r, r < 32 → ∀ c, c < 64 →
    fp 16 (fp 8 (fp 4 (fp 2 (fp 1 (r, c))))) = (c % 32, r + 32 * (c / 32)) := by decide +kernel

/-- **Exact bit-matrix transpose.** After `TRANSPOSE32X64`, for every row `b < 32` and column `c < 64`
    (`c = i + 32 h`, `h` the half), bit `c` of row `b` is bit `b + 32 h` of the original row `i`:
    bit `i` of the low (high) half of row `b` is bit `b` (`b + 32`) of limb `i`. -/
theorem net_bit (st : Nat → BitVec 64) (r c : Nat) (hr : r < 32) (hc : c < 64) :
    ((net st) r).getLsbD c = (st (c % 32)).getLsbD (r + 32 * (c / 32)) := by
  rw [net_eq]
  have b1 := fp_lt 1 (by simp) r hr c hc
  have e1 : (runOps stage1 (runOps stage2 (runOps stage4 (runOps stage8 (runOps stage16 st)))) r).getLsbD c =
      (runOps stage2 (runOps stage4 (runOps stage8 (runOps stage16 st))) (fp 1 (r, c)).1).getLsbD (fp 1 (r, c)).2 :=
    stage1_bit _ (r, c) hr hc
  have b2 := fp_lt 2 (by simp) _ b1.1 _ b1.2
  have e2 : (runOps stage2 (runOps stage4 (runOps stage8 (runOps stage16 st))) (fp 1 (r, c)).1).getLsbD (fp 1 (r, c)).2 =
      (runOps stage4 (runOps stage8 (runOps stage16 st)) (fp 2 (fp 1 (r, c))).1).getLsbD (fp 2 (fp 1 (r, c))).2 :=
    stage2_bit _ (fp 1 (r, c)) b1.1 b1.2
  have b3 := fp_lt 4 (by simp) _ b2.1 _ b2.2
  have e3 : (runOps stage4 (runOps stage8 (runOps stage16 st)) (fp 2 (fp 1 (r, c))).1).getLsbD (fp 2 (fp 1 (r, c))).2 =
      (runOps stage8 (runOps stage16 st) (fp 4 (fp 2 (fp 1 (r, c)))).1).getLsbD (fp 4 (fp 2 (fp 1 (r, c)))).2 :=
    stage4_bit _ (fp 2 (fp 1 (r, c))) b2.1 b2.2
  have b4 := fp_lt 8 (by simp) _ b3.1 _ b3.2
  have e4 : (runOps stage8 (runOps stage16 st) (fp 4 (fp 2 (fp 1 (r, c)))).1).getLsbD (fp 4 (fp 2 (fp 1 (r, c)))).2 =
      (runOps stage16 st (fp 8 (fp 4 (fp 2 (fp 1 (r, c))))).1).getLsbD (fp 8 (fp 4 (fp 2 (fp 1 (r, c))))).2 :=
    stage8_bit _ (fp 4 (fp 2 (fp 1 (r, c)))) b3.1 b3.2
  have b5 := fp_lt 16 (by simp) _ b4.1 _ b4.2
  have e5 : (runOps stage16 st (fp 8 (fp 4 (fp 2 (fp 1 (r, c))))).1).getLsbD (fp 8 (fp 4 (fp 2 (fp 1 (r, c))))).2 =
      (st (fp 16 (fp 8 (fp 4 (fp 2 (fp 1 (r, c)))))).1).getLsbD (fp 16 (fp 8 (fp 4 (fp 2 (fp 1 (r, c)))))).2 :=
    stage16_bit _ (fp 8 (fp 4 (fp 2 (fp 1 (r, c))))) b4.1 b4.2
  rw [e1, e2, e3, e4, e5, fp_compose r hr c hc]

/-- Transposing twice is the identity (on the 32 x 64 state): `TRANSPOSE32X64` is an involution. -/
theorem net_involution (st : Nat → BitVec 64) (r c : Nat) (hr : r < 32) (hc : c < 64) :
    ((net (net st)) r).getLsbD c = (st r).getLsbD c := by
  rw [net_bit (net st) r c hr hc]
  have h1 : c % 32 < 32 := by omega
  have h2 : r + 32 * (c / 32) < 64 := by omega
  rw [net_bit st (c % 32) (r + 32 * (c / 32)) h1 h2]
  have e1 : (r + 32 * (c / 32)) % 32 = r := by omega
  have e2 : c % 32 + 32 * ((r + 32 * (c / 32)) / 32) = c := by omega
  rw [e1, e2]

/-! ## §4  `v8.6` `b = 31` schedule identities -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := x.rotateRight n

def sigma0 (x : BitVec 32) : BitVec 32 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
def sigma1 (x : BitVec 32) : BitVec 32 := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

theorem rotr_xor (x y : BitVec 32) (n : Nat) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotr32, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  by_cases h : i < 32 - n % 32 <;> simp [h, hi]

theorem sigma0_xor (x y : BitVec 32) : sigma0 (x ^^^ y) = sigma0 x ^^^ sigma0 y := by
  simp only [sigma0, rotr_xor, BitVec.ushiftRight_xor_distrib]
  ac_rfl

theorem sigma1_xor (x y : BitVec 32) : sigma1 (x ^^^ y) = sigma1 x ^^^ sigma1 y := by
  simp only [sigma1, rotr_xor, BitVec.ushiftRight_xor_distrib]
  ac_rfl

/-- `sigma0` of the top bit. -/
theorem sigma0_top : sigma0 0x80000000#32 = 0x11002000#32 := by decide
/-- `sigma1` of the top bit. -/
theorem sigma1_top : sigma1 0x80000000#32 = 0x00205000#32 := by decide

/-- Flipping bit 31 of `x` changes `sigma0 x` by exactly `0x11002000`, for every `x`. -/
theorem sigma0_flip31 (x : BitVec 32) : sigma0 (x ^^^ 0x80000000#32) = sigma0 x ^^^ 0x11002000#32 := by
  rw [sigma0_xor, sigma0_top]

/-- Flipping bit 31 of `x` changes `sigma1 x` by exactly `0x00205000`, for every `x`. -/
theorem sigma1_flip31 (x : BitVec 32) : sigma1 (x ^^^ 0x80000000#32) = sigma1 x ^^^ 0x00205000#32 := by
  rw [sigma1_xor, sigma1_top]

/-- `sigma0` and `sigma1` commute on the top bit, with common value `0x14044aa8` (the XOR part of `DM11`). -/
theorem sigma_commute_top :
    sigma0 (sigma1 0x80000000#32) = 0x14044aa8#32 ∧ sigma1 (sigma0 0x80000000#32) = 0x14044aa8#32 ∧
    sigma0 (sigma1 0x80000000#32) = sigma1 (sigma0 0x80000000#32) := by decide

/-- The commutation on every input: the flip of bit 31 propagates through both orders of `sigma0 ∘ sigma1`
    as the same difference `0x14044aa8` (since both are `GF(2)`-linear). -/
theorem sigma_commute_flip31 (x : BitVec 32) :
    sigma0 (sigma1 (x ^^^ 0x80000000#32)) = sigma0 (sigma1 x) ^^^ 0x14044aa8#32 ∧
    sigma1 (sigma0 (x ^^^ 0x80000000#32)) = sigma1 (sigma0 x) ^^^ 0x14044aa8#32 := by
  constructor
  · rw [sigma1_flip31, sigma0_xor]
    have : sigma0 0x00205000#32 = 0x14044aa8#32 := by decide
    rw [this]
  · rw [sigma0_flip31, sigma1_xor]
    have : sigma1 0x11002000#32 = 0x14044aa8#32 := by decide
    rw [this]

/-! ## Axiom audit (every public theorem) -/
#print axioms forall_lt64
#print axioms disj_wiring
#print axioms disj_wiring_forall
#print axioms pterm_bit
#print axioms pack_step_disjoint
#print axioms packPrefix_bit
#print axioms pack32_bit
#print axioms pack_step_wiring
#print axioms pack32_u1_eq
#print axioms pk2_disjoint
#print axioms pk2_wiring
#print axioms pk2_bit
#print axioms sstage_disj
#print axioms spread_stages_disjoint
#print axioms spread_stages_wiring
#print axioms spread_bit
#print axioms spread_even
#print axioms spread_odd
#print axioms spread_and_even_mask
#print axioms interleave_disjoint
#print axioms yword_wiring
#print axioms yword_even
#print axioms yword_odd
#print axioms tr_pair_disjoint
#print axioms tr_pair_wiring
#print axioms tr_masks_complementary
#print axioms facts16
#print axioms facts8
#print axioms facts4
#print axioms facts2
#print axioms facts1
#print axioms tr_pair_involution
#print axioms tr_pair_involution_all
#print axioms ops_length
#print axioms ops_wellformed
#print axioms ops_disjoint
#print axioms stg_bit
#print axioms stage16_row
#print axioms stage16_bit
#print axioms stage8_row
#print axioms stage8_bit
#print axioms stage4_row
#print axioms stage4_bit
#print axioms stage2_row
#print axioms stage2_bit
#print axioms stage1_row
#print axioms stage1_bit
#print axioms net_eq
#print axioms fp_lt
#print axioms fp_compose
#print axioms net_bit
#print axioms net_involution
#print axioms rotr_xor
#print axioms sigma0_xor
#print axioms sigma1_xor
#print axioms sigma0_top
#print axioms sigma1_top
#print axioms sigma0_flip31
#print axioms sigma1_flip31
#print axioms sigma_commute_top
#print axioms sigma_commute_flip31

end Sha256R39B31V86SwarUnpack
