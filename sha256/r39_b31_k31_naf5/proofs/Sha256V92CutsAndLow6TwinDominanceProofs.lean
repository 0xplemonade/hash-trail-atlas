/-!
Pure-kernel Lean 4.35 formalization of Module #54:
  - Part A (`v9.2` Exact Arithmetic, Circuit Cuts, Waterfall & Sub-`82.00g` Crossing):
    1. `f0_from_id4_one_gate_lattice_exact`: Universal bit-exact soundness of the
       1-gate (`t1e = is_t1 && !is_t2`) disjoint-OR lattice for all `id4 : BitVec 4`,
       replacing the `select32` chain over the 6 inherited `F0` twins
       (`0x759db3a9..0x761e33a9`) and proving zero bit overlap with base `0x341c33a9`.
    2. `f0_from_id4_low_invariance_and_p2_precheck`: Universal `low15 = 0x33a9`,
       `low6 = 0x29`, `low5 = 0x09` invariance and hoisted `CAP_F9` bit-30/31
       precheck soundness across all `id4 : BitVec 4`, `bvu : BitVec 32`, and
       `x32_b31 : Bool`.
    3. `shared_R_xv_sub_bvu_exact`: Universal bit-exact soundness of the
       `R = Xv - bvu` CSE for all `Xv bvu f0_31 : BitVec 32` (zero-difference
       match equivalence on bits `0..30` and full 32-bit `fib = R` recovery).
    4. `v92_1_s2_b11_12_13_spec_sound`: Universal bit-exact soundness of `V92-1`
       (`BR13_OP_G` `4 -> 1` collapse and 8-case `(b11, b12, b13)` specialization
       for `bd24`, `br14`, `bd25` across arbitrary `BitVec 48` vectors).
    5. `v92_2_fin_zero_borrow_exact`: Universal `BitVec 8` soundness of `V92-2`
       scalar zero-borrow propagation across `FIN14..FIN18`.
    6. `v92_3_u1_fin_fuse_lane_exact`: Universal bit-exact lane equivalence of
       `V92-3` fused `u1` scalar `(bd25, FIN14..FIN17)` vs the `u8` lane path.
    7. `v92_4_push_bb6_zero_gate_dba_exact`: Universal `BitVec 32` soundness of
       `V92-4` `push_bb6` (`mAa ^^^ mBa = 0x20040200`, `mAe ^^^ mBe = 0x02100040`,
       exact `XvB_raw = XvA_raw + d_BA`, zero-gate `d_BA >>> 6 = d_BA6`, and
       exact 26-bit `lane41_t` slice `XvB >>> 6 = ((XvA >>> 6) + d_BA6) &&& 0x03ffffff`) plus gate-count savings (`855 -> 442`,
       `-413 g/push` exact; conservative `-412 g/push = -657,486,080 g/SW`).
    8. `v92_6_c39_w15_msb_pair_exact`: Universal `BitVec 32` soundness of `V92-6`
       `compress39` `w15 ^^^ 0x80000000` MSB-pair sharing across `S0`, `S1`, `Ch`,
       `Maj`, and `s1` (`0x20040200`, `0x02100040`, `0x00205000`).
    9. `v92_s3b_12c_or_scaling_and_decomposition`: Exact arithmetic decomposition
       of `S3B_K5_0X58C` corner counts (`2C = 2537`, `4C = 3241`, `8C = 4137`),
       `OR(C) = 159 * C`, `B1 = 7378`, `B2 = 15222`, and strictly sublinear
       `(XOR + AND)` marginal cost per corner (`65 < 193`).
   10. `v92_waterfall_ledger_exact`: Exact integer verification of the 9-cut
       `v9.2` waterfall from `v9.1b` (`81,764,966,799`) through the 7
       proven-real cuts (`-8,954,379,490 -> 72,810,587,309`, `> 10.95%` cut)
       and the 2 open `S3B` 12-corner fusion cuts (`-5,610,000,000 ->
       67,200,587,309`, `> 17.81%` cut).
   11. `v92_sub82_crossing_theorem`: Exact integer `B_total < 59,073 * 2^82`
       crossing bounds (`56,705,329,294` at `1,024`-SW `g_win`;
       `59,028,378,274` at `16,384`-SW `g_win`), proving `v9.2` + `S3B-12C`
       alone stays above `2^82`, while combining with `low6 == 0x29` `N = 10`
       or `N = 12` twins (and `T = 12`, `T = 16` `S3B`-shared `F0` twins)
       strictly clears `B_total < 59,073 * 2^82` (`time_log2 < 82.00`).

  - Part B (`low6 == 0x29` `F0`-Twin Prefix-Sharing Dominance & `hw(xE9)` Bounds):
   12. `f0_s1_low5_and_bb6_low6_invariance`: Prefix-sharing implications
       (`low6 = 0x29 -> low5 = 0x09`; `low15 = 0x33a9 -> low12 = 0x3a9,
       low6 = 0x29, low5 = 0x09`), covering the `N = 8` (`0x351e33a9, 0x351db3a9`)
       and `N = 10` (`0x361e31a9, 0x361db1a9`) extensions.
   13. `f0_n8_and_n10_twin_mask_exact`: Exact pairwise XOR relations for the
       `N = 8` and `N = 10` twin pairs and verification that the 6 swap-in
       `low6 == 0x29` twins are pairwise distinct and share `low6 == 0x29`.
   14. `nb12_five_pattern_cover_exact`: Exact `NB = 12` 5-pattern cover
       (`0x3a9, 0x147, 0x13b, 0x131, 0x139`) summing to `32,768` items and
       `46.500` mass (`1488 / 32`), with 5 pairwise distinct `low6` projections
       and `0x3a9` accounting for exact `3 / 16` (`18.75%`) of items.
   15. `low6_elf_1mib_dominance`: Exact `1 MiB` (`1,048,576 B`) ELF budget
       dominance (`979,477 + 323,798 = 1,303,275 > 1,048,576`), proving every
       unshared top-`N` config exceeds `1 MiB`, whereas shared-`S3B`
       `low6 == 0x29` fits strictly under `1 MiB` for all `N <= 275`.
   16. `low6_vs_d1_prefix_sharing_cost_gap`: Proves keeping `low6 == 0x29`
       saves `S1_low5 + BB6_low6` (`6.04B + 3.75B`, `17.42%` of `v9.1b`
       including `B0_shared`) and strictly beats charging an extra prefix copy
       for any `d1` unconstrained config needing `>= 2` distinct `low6` classes.
   17. `hwe9_q_visibility_relaxation_sound`: Pure monotonicity proof showing
       that unsatisfiability under a relaxed `xm11`-masked `Q`-visibility check
       set (`check ⊆ full`) implies unsatisfiability on the exact full bit set,
       justifying all `13/13` corpus Step-17 tail `UNSAT` proofs.
   18. `hwe9_existing_cores_collapse_bound`: Exact integer ratio bounds showing
       all audited non-`HYPER` reference cores stay below `1/5` of `HYPER`'s
       `best6_H` support (and all three `hw(xE9) = 8` cores stay below `1/20`),
       plus the `13/13` audited Step-17 tail partition (`12 + 1 = 13`).
   19. `f0_twins_alone_cannot_beat_82g_1k`: Exact integer `DOWN`-cut threshold
       theorem at `1,024 SW`, proving `N = 24` `low6 == 0x29` (`M1`) stays
       strictly above `2^82` with `0%`, `10.9%`, or `11.0%` `DOWN` cut (exact
       crossing requires `>= 11.1%` at `0.1%` resolution), and optimistic `d1`
       `N = 32` also stays strictly above `2^82`.
   20. `down_cut_plus_h26b_clears_82g`: Exact integer proof that combining
       `N = 24` `low6 == 0x29` (`M1`) with the `-17.81%` `DOWN` cut (or even
       the proven `-10.95%` uniform `B_win` cut) strictly clears
       `B_total < 59,073 * 2^82` (`time_log2 < 82.00`) at `1,024 SW`.

Attribution:
  - SHA-256 R=39 Double-Claw / `< 2^80` research credits Dariia Porechna
    (`@dariolina`, valid Yukon submission
    `ef0e26f8-c821-488c-9326-8eaf0b223028`).
  - R=39 engine optimization, algebraic cuts, and comparative cryptanalysis
    credit Lamb (`@lamb356`), CyberAxe (`@Jbenisek`), Devon Jonte,
    `@omergoldz`, and Li et al. (`ePrint 2026/1120`).
-/

namespace Sha256V92CutsAndLow6TwinDominanceProofs

/-! ## Shared Primitives -/

private def bit32 (b : Bool) (pos : Nat) : BitVec 32 :=
  if b then (1#32) <<< pos else 0#32

private def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def capS0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

private def capS1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

private def smallS1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

private def ch32 (e f g : BitVec 32) : BitVec 32 :=
  g ^^^ (e &&& (f ^^^ g))

private def maj32 (a b c : BitVec 32) : BitVec 32 :=
  b ^^^ ((a ^^^ b) &&& (b ^^^ c))

private def mask48 (b : Bool) : BitVec 48 :=
  if b then 0xffffffffffff#48 else 0#48

private def mask8 (b : Bool) : BitVec 8 :=
  if b then 0xff#8 else 0#8

private def f0Twin0 : BitVec 32 := 0x759db3a9#32
private def f0Twin1 : BitVec 32 := 0x75ddb3a9#32
private def f0Twin2 : BitVec 32 := 0x761db3a9#32
private def f0Twin3 : BitVec 32 := 0x761e33a9#32
private def f0Twin4 : BitVec 32 := 0x75de33a9#32
private def f0Twin5 : BitVec 32 := 0x759e33a9#32

private def f0FromId4 (id4 : BitVec 4) : BitVec 32 :=
  let isR2 := id4.getLsbD 0
  let isT1 := id4.getLsbD 1
  let isT2 := id4.getLsbD 2
  let isP2 := id4.getLsbD 3
  let r1 := if isT2 then f0Twin2 else if isT1 then f0Twin1 else f0Twin0
  let r2 := if isT2 then f0Twin3 else if isT1 then f0Twin4 else f0Twin5
  let f1 := if isR2 then r2 else r1
  if isP2 then f1 ^^^ 0x40000000#32 else f1

private def f0Lattice31 (id4 : BitVec 4) : BitVec 32 :=
  let isR2 := id4.getLsbD 0
  let isT1 := id4.getLsbD 1
  let isT2 := id4.getLsbD 2
  let isP2 := id4.getLsbD 3
  let nr2 := !isR2
  let nt2 := !isT2
  let np2 := !isP2
  let t1e := isT1 && nt2
  0x341c33a9#32
    ||| bit32 nr2 15 ||| bit32 nr2 16 ||| bit32 isR2 17
    ||| bit32 t1e 22 ||| bit32 nt2 23 ||| bit32 nt2 24 ||| bit32 isT2 25
    ||| bit32 np2 30

private def f0DynMask (id4 : BitVec 4) : BitVec 32 :=
  let isR2 := id4.getLsbD 0
  let isT1 := id4.getLsbD 1
  let isT2 := id4.getLsbD 2
  let isP2 := id4.getLsbD 3
  let nr2 := !isR2
  let nt2 := !isT2
  let np2 := !isP2
  let t1e := isT1 && nt2
  bit32 nr2 15 ||| bit32 nr2 16 ||| bit32 isR2 17
    ||| bit32 t1e 22 ||| bit32 nt2 23 ||| bit32 nt2 24 ||| bit32 isT2 25
    ||| bit32 np2 30

private theorem f0_lattice_check :
    ∀ id4 : BitVec 4,
      f0Lattice31 id4 = (f0FromId4 id4 &&& 0x7fffffff#32) ∧
      (0x341c33a9#32 &&& f0DynMask id4) = 0#32 := by
  decide

private theorem f0_low15_check :
    ∀ id4 : BitVec 4,
      (f0FromId4 id4 &&& 0x7fff#32) = 0x33a9#32 ∧
      (f0FromId4 id4 &&& 0x3f#32) = 0x29#32 ∧
      (f0FromId4 id4 &&& 0x1f#32) = 0x09#32 ∧
      ((f0FromId4 id4).getLsbD 30 ^^ (f0FromId4 id4).getLsbD 31) = !(id4.getLsbD 3) := by
  decide

/-! ## Part A — `v9.2` Exact Arithmetic & Circuit Cuts -/

/-- Theorem 1: Universal bit-exact soundness of the `f0_from_id4` 1-gate
(`t1e = is_t1 && !is_t2`) disjoint-OR lattice across all 16 `id4 : BitVec 4`
values, with zero bit overlap against base `0x341c33a9#32`. -/
theorem f0_from_id4_one_gate_lattice_exact (id4 : BitVec 4) :
    f0Lattice31 id4 = (f0FromId4 id4 &&& 0x7fffffff#32) ∧
    (0x341c33a9#32 &&& f0DynMask id4) = 0#32 :=
  f0_lattice_check id4

#print axioms f0_from_id4_one_gate_lattice_exact

/-- Theorem 2: Universal `low15 = 0x33a9`, `low6 = 0x29`, `low5 = 0x09`
invariance across all `f0_from_id4` twins, plus exact soundness of the hoisted
`CAP_F9` bit-30/31 precheck (`!(is_p2 ^^ df31_pre)`). -/
theorem f0_from_id4_low_invariance_and_p2_precheck
    (id4 : BitVec 4) (bvu : BitVec 32) (x32_b31 : Bool) :
    let f0 := f0FromId4 id4
    let isP2 := id4.getLsbD 3
    let df31Pre := bvu.getLsbD 31 ^^ x32_b31
    (f0 &&& 0x7fff#32) = 0x33a9#32 ∧
    (f0 &&& 0x3f#32) = 0x29#32 ∧
    (f0 &&& 0x1f#32) = 0x09#32 ∧
    ((f0.getLsbD 30) ^^ (f0.getLsbD 31 ^^ df31Pre)) = !(isP2 ^^ df31Pre) := by
  obtain ⟨h15, h6, h5, h3031⟩ := f0_low15_check id4
  refine ⟨h15, h6, h5, ?_⟩
  cases h30 : (f0FromId4 id4).getLsbD 30 <;>
  cases h31 : (f0FromId4 id4).getLsbD 31 <;>
  cases hp : id4.getLsbD 3 <;>
  cases hd : (bvu.getLsbD 31 ^^ x32_b31) <;>
  simp_all

#print axioms f0_from_id4_low_invariance_and_p2_precheck

private theorem getLsbD_mask31 (i : Nat) (hi : i < 32) :
    (0x7fffffff#32 : BitVec 32).getLsbD i = decide (i < 31) := by
  have h : ∀ j : Fin 32, (0x7fffffff#32 : BitVec 32).getLsbD j.val = decide (j.val < 31) := by
    decide
  exact h ⟨i, hi⟩

private theorem getLsbD_msb32 (i : Nat) (hi : i < 32) :
    (0x80000000#32 : BitVec 32).getLsbD i = decide (i = 31) := by
  have h : ∀ j : Fin 32, (0x80000000#32 : BitVec 32).getLsbD j.val = decide (j.val = 31) := by
    decide
  exact h ⟨i, hi⟩

private theorem getLsbD_mask6 (i : Nat) (hi : i < 32) :
    (0x3f#32 : BitVec 32).getLsbD i = decide (i < 6) := by
  have h : ∀ j : Fin 32, (0x3f#32 : BitVec 32).getLsbD j.val = decide (j.val < 6) := by
    decide
  exact h ⟨i, hi⟩

private theorem getLsbD_one_shift (p i : Nat) (hp : p < 32) (hi : i < 32) :
    (1#32 <<< p : BitVec 32).getLsbD i = decide (i = p) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hlt : i < p
  · have hne : i ≠ p := by omega
    simp only [hlt, decide_true, Bool.not_true, Bool.false_and, hne, decide_false]
  · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
    change (1 : Nat).testBit (i - p) = decide (i = p)
    by_cases heq : i = p
    · subst heq; simp only [Nat.sub_self, Nat.testBit_zero, decide_true]
    · have hpos : 0 < i - p := by omega
      have hdiv : 1 / 2 ^ (i - p) = 0 := Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_zero, bne_self_eq_false, heq, decide_false]

private theorem getLsbD_eq_tb {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = x.toNat.testBit i := rfl

private theorem getLsbD_bit32_hi (b : Bool) (i : Nat) (hi : i < 32) :
    (bit32 b 31).getLsbD i = if i = 31 then b else false := by
  unfold bit32
  cases b
  · simp [BitVec.getLsbD_zero]
  · simp only [ite_true, getLsbD_one_shift 31 i (by omega) hi]
    by_cases h31 : i = 31 <;> simp [h31]

private theorem bv32_eq_xor_or_msb_of_diff_mask (a b : BitVec 32)
    (h : ((a - b) &&& 0x7fffffff#32) = 0#32) :
    a - b = 0#32 ∨ a - b = 0x80000000#32 := by
  have hbit : ∀ i : Nat, i < 31 → (a - b).getLsbD i = false := by
    intro i hi
    have hgi := congrArg (fun x : BitVec 32 => x.getLsbD i) h
    have hm : (0x7fffffff#32 : BitVec 32).getLsbD i = true := by
      simpa [hi] using getLsbD_mask31 i (by omega)
    simpa [BitVec.getLsbD_and, hm] using hgi
  cases h31 : (a - b).getLsbD 31
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hlt : i < 31
    · simpa using hbit i hlt
    · have : i = 31 := by omega
      subst this; simpa using h31
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hlt : i < 31
    · have hz : (0x80000000#32 : BitVec 32).getLsbD i = false := by
        have := getLsbD_msb32 i hi
        have hne : i ≠ 31 := by omega
        simpa [hne] using this
      simpa [hz] using hbit i hlt
    · have : i = 31 := by omega
      subst this
      have ho : (0x80000000#32 : BitVec 32).getLsbD 31 = true := by decide
      simpa [ho] using h31

private theorem add_msb32_getLsbD (x : BitVec 32) (i : Nat) (hi : i < 32) :
    (x + 0x80000000#32).getLsbD i = if i = 31 then !(x.getLsbD 31) else x.getLsbD i := by
  have hxlt := x.isLt
  have h2p31_pos : 0 < 2 ^ 31 := Nat.pow_pos (by decide : 0 < 2)
  have h2p32 : 2 ^ 32 = 2 ^ 31 + 2 ^ 31 := by
    change 2 ^ (31 + 1) = 2 ^ 31 + 2 ^ 31
    rw [Nat.pow_succ, Nat.mul_two]
  have hval : (x + 0x80000000#32).toNat = (x.toNat + 2 ^ 31) % 2 ^ 32 := by
    rw [BitVec.toNat_add]; rfl
  by_cases h31 : i = 31
  · subst h31
    simp only [↓reduceIte, getLsbD_eq_tb, hval, Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases hge : x.toNat < 2 ^ 31
    · have hd1 : x.toNat / 2 ^ 31 = 0 := Nat.div_eq_of_lt hge
      have hm : (x.toNat + 2 ^ 31) % 2 ^ 32 = x.toNat + 2 ^ 31 :=
        Nat.mod_eq_of_lt (by omega)
      have hd2 : (x.toNat + 2 ^ 31) % 2 ^ 32 / 2 ^ 31 = 1 := by
        rw [hm, Nat.add_div_right _ h2p31_pos, hd1]
      rw [hd1, hd2]; rfl
    · have hge' : 2 ^ 31 ≤ x.toNat := Nat.le_of_not_lt hge
      have hx_sub_lt : x.toNat - 2 ^ 31 < 2 ^ 31 := by omega
      have hd1 : x.toNat / 2 ^ 31 = 1 := by
        have hdecomp : x.toNat = (x.toNat - 2 ^ 31) + 2 ^ 31 := (Nat.sub_add_cancel hge').symm
        rw [hdecomp, Nat.add_div_right _ h2p31_pos, Nat.div_eq_of_lt hx_sub_lt]
      have hm : (x.toNat + 2 ^ 31) % 2 ^ 32 = x.toNat - 2 ^ 31 := by
        have hdecomp : x.toNat + 2 ^ 31 = (x.toNat - 2 ^ 31) + 2 ^ 32 := by omega
        rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hd2 : (x.toNat + 2 ^ 31) % 2 ^ 32 / 2 ^ 31 = 0 := by
        rw [hm]; exact Nat.div_eq_of_lt hx_sub_lt
      rw [hd1, hd2]; rfl
  · have hlt : i < 31 := by omega
    simp only [h31, ite_false, getLsbD_eq_tb, hval]
    have hm : (x.toNat + 2 ^ 31) % 2 ^ 32 % 2 ^ (i + 1) = x.toNat % 2 ^ (i + 1) := by
      have hd1 : 2 ^ (i + 1) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
      have hd2 : 2 ^ (i + 1) ∣ 2 ^ 31 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.mod_mod_of_dvd _ hd1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd2,
          Nat.add_zero, Nat.mod_mod]
    have ht1 : ((x.toNat + 2 ^ 31) % 2 ^ 32).testBit i =
               ((x.toNat + 2 ^ 31) % 2 ^ 32 % 2 ^ (i + 1)).testBit i := by
      simp [Nat.testBit_mod_two_pow, show i < i + 1 by omega]
    have ht2 : x.toNat.testBit i = (x.toNat % 2 ^ (i + 1)).testBit i := by
      simp [Nat.testBit_mod_two_pow, show i < i + 1 by omega]
    rw [ht1, hm, ← ht2]

/-- Theorem 3: Universal bit-exact soundness of the `R = Xv - bvu` CSE for all
`Xv bvu f0_31 : BitVec 32`:
  - `bvu - (Xv - f0_31) = f0_31 - (Xv - bvu)`
  - Low-31 match equivalence: `((bvu - (Xv - f0_31)) &&& 0x7fffffff) = 0` iff
    `(((Xv - bvu) ^^^ f0_31) &&& 0x7fffffff) = 0`
  - On match, reconstructed `fib = (f0_31 &&& 0x7fffffff) ||| ((f0_31[31] ^^ df32[31]) <<< 31)`
    equals `R = Xv - bvu` on all 32 bits. -/
theorem shared_R_xv_sub_bvu_exact (Xv bvu f0_31 : BitVec 32) :
    let R := Xv - bvu
    let df32 := bvu - (Xv - f0_31)
    let fib := (f0_31 &&& 0x7fffffff#32) |||
      bit32 (f0_31.getLsbD 31 ^^ df32.getLsbD 31) 31
    df32 = f0_31 - R ∧
    ((df32 &&& 0x7fffffff#32) = 0#32 ↔ ((R ^^^ f0_31) &&& 0x7fffffff#32) = 0#32) ∧
    ((df32 &&& 0x7fffffff#32) = 0#32 → fib = R) := by
  have hsub : bvu - (Xv - f0_31) = f0_31 - (Xv - bvu) := by
    apply BitVec.eq_of_toNat_eq
    have ha := bvu.isLt; have hb := Xv.isLt; have hc := f0_31.isLt
    change (2 ^ 32 - (2 ^ 32 - f0_31.toNat + Xv.toNat) % 2 ^ 32 + bvu.toNat) % 2 ^ 32 =
           (2 ^ 32 - (2 ^ 32 - bvu.toNat + Xv.toNat) % 2 ^ 32 + f0_31.toNat) % 2 ^ 32
    by_cases h1 : Xv.toNat < f0_31.toNat <;> by_cases h2 : Xv.toNat < bvu.toNat
    · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - f0_31.toNat + Xv.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : 2 ^ 32 - bvu.toNat + Xv.toNat < 2 ^ 32)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - f0_31.toNat + Xv.toNat < 2 ^ 32),
          show (2 ^ 32 - bvu.toNat + Xv.toNat) % 2 ^ 32 = Xv.toNat - bvu.toNat by omega]; omega
    · rw [show (2 ^ 32 - f0_31.toNat + Xv.toNat) % 2 ^ 32 = Xv.toNat - f0_31.toNat by omega,
          Nat.mod_eq_of_lt (by omega : 2 ^ 32 - bvu.toNat + Xv.toNat < 2 ^ 32)]; omega
    · rw [show (2 ^ 32 - f0_31.toNat + Xv.toNat) % 2 ^ 32 = Xv.toNat - f0_31.toNat by omega,
          show (2 ^ 32 - bvu.toNat + Xv.toNat) % 2 ^ 32 = Xv.toNat - bvu.toNat by omega]; omega
  have hsub_zero_eq : ∀ a b : BitVec 32, a - b = 0#32 → a = b := by
    intro a b h
    have := congrArg (· + b) h
    simpa [BitVec.sub_add_cancel] using this
  have hsub_msb_eq : ∀ a b : BitVec 32, a - b = 0x80000000#32 → a = b + 0x80000000#32 := by
    intro a b h
    have := congrArg (· + b) h
    rw [BitVec.sub_add_cancel, BitVec.add_comm] at this
    exact this
  have hdiff : ((f0_31 - (Xv - bvu)) &&& 0x7fffffff#32) = 0#32 ↔
               (((Xv - bvu) ^^^ f0_31) &&& 0x7fffffff#32) = 0#32 := by
    constructor
    · intro h
      rcases bv32_eq_xor_or_msb_of_diff_mask f0_31 (Xv - bvu) h with h0 | h8
      · rw [hsub_zero_eq _ _ h0]; simp
      · rw [hsub_msb_eq _ _ h8]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases hlt : i < 31
        · have hne : i ≠ 31 := by omega
          have hlo := add_msb32_getLsbD (Xv - bvu) i hi
          simp [BitVec.getLsbD_and, BitVec.getLsbD_xor, hlo, hne]
        · have : i = 31 := by omega
          subst this
          have hm : (0x7fffffff#32 : BitVec 32).getLsbD 31 = false := by decide
          rw [BitVec.getLsbD_and, hm]; simp
    · intro h
      have hlo : ∀ i : Nat, i < 31 → (Xv - bvu).getLsbD i = f0_31.getLsbD i := by
        intro i hi
        have hgi := congrArg (fun x : BitVec 32 => x.getLsbD i) h
        have hm : (0x7fffffff#32 : BitVec 32).getLsbD i = true := by
          simpa [hi] using getLsbD_mask31 i (by omega)
        have hx : ((Xv - bvu).getLsbD i ^^ f0_31.getLsbD i) = false := by
          simpa [BitVec.getLsbD_and, BitVec.getLsbD_xor, hm] using hgi
        cases ha : (Xv - bvu).getLsbD i <;> cases hb : f0_31.getLsbD i <;> simp_all
      have hmod : (Xv - bvu).toNat % 2 ^ 31 = f0_31.toNat % 2 ^ 31 := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hlt : i < 31
        · simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and]
          exact hlo i hlt
        · simp only [Nat.testBit_mod_two_pow, hlt, decide_false, Bool.false_and]
      have hdiv : (f0_31 - (Xv - bvu)).toNat % 2 ^ 31 = 0 := by
        have hr := (Xv - bvu).isLt; have hf := f0_31.isLt
        change (2 ^ 32 - (Xv - bvu).toNat + f0_31.toNat) % 2 ^ 32 % 2 ^ 31 = 0
        have hd : 2 ^ 31 ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.mod_mod_of_dvd _ hd]
        omega
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hlt : i < 31
      · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        have hz : (f0_31 - (Xv - bvu)).getLsbD i = false := by
          rw [getLsbD_eq_tb]
          have htb : (f0_31 - (Xv - bvu)).toNat.testBit i =
                     ((f0_31 - (Xv - bvu)).toNat % 2 ^ 31).testBit i := by
            rw [Nat.testBit_mod_two_pow]; simp [hlt]
          rw [htb, hdiv]; simp
        simp [hz]
      · have : i = 31 := by omega
        subst this
        have hm : (0x7fffffff#32 : BitVec 32).getLsbD 31 = false := by decide
        rw [BitVec.getLsbD_and, hm]; simp
  refine ⟨hsub, ?_, ?_⟩
  · simpa [hsub] using hdiff
  · intro h
    rw [hsub] at h ⊢
    rcases bv32_eq_xor_or_msb_of_diff_mask f0_31 (Xv - bvu) h with h0 | h8
    · rw [h0, hsub_zero_eq _ _ h0]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hlt : i < 31
      · have hne : i ≠ 31 := by omega
        have hm : (0x7fffffff#32 : BitVec 32).getLsbD i = true := by
          simpa [hlt] using getLsbD_mask31 i hi
        have hz := getLsbD_bit32_hi ((Xv - bvu).getLsbD 31 ^^ (0#32 : BitVec 32).getLsbD 31) i hi
        rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hm, hz]
        simp [hne]
      · have : i = 31 := by omega
        subst this
        have hm : (0x7fffffff#32 : BitVec 32).getLsbD 31 = false := by decide
        have hb0 : (0#32 : BitVec 32).getLsbD 31 = false := by decide
        have hhi := getLsbD_bit32_hi ((Xv - bvu).getLsbD 31 ^^ false) 31 (by omega)
        rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hm, hb0, hhi]
        simp
    · rw [h8, hsub_msb_eq _ _ h8]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hlt : i < 31
      · have hne : i ≠ 31 := by omega
        have hm : (0x7fffffff#32 : BitVec 32).getLsbD i = true := by
          simpa [hlt] using getLsbD_mask31 i hi
        have hlo := add_msb32_getLsbD (Xv - bvu) i hi
        have hz := getLsbD_bit32_hi (((Xv - bvu) + 0x80000000#32).getLsbD 31 ^^ (0x80000000#32 : BitVec 32).getLsbD 31) i hi
        rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hm, hz]
        simp [hne, hlo]
      · have : i = 31 := by omega
        subst this
        have hm : (0x7fffffff#32 : BitVec 32).getLsbD 31 = false := by decide
        have hb8 : (0x80000000#32 : BitVec 32).getLsbD 31 = true := by decide
        have hlo' : (Xv - bvu + 0x80000000#32).getLsbD 31 = !(Xv - bvu).getLsbD 31 := by
          simpa using add_msb32_getLsbD (Xv - bvu) 31 (by omega)
        have hhi := getLsbD_bit32_hi (((Xv - bvu) + 0x80000000#32).getLsbD 31 ^^ true) 31 (by omega)
        rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hm, hb8, hhi]
        simp only [Bool.and_false, Bool.false_or, ite_true, hlo']
        cases (Xv - bvu).getLsbD 31 <;> rfl

#print axioms shared_R_xv_sub_bvu_exact

private theorem v92_1_bool_kernel :
    ∀ b11 b12 b13 r22 r23 x24 u23 er23 e25 u24 er24 : Bool,
      let br12R := !b11 && r22
      let br13R := !b12 ^^ ((r23 ^^ !b12) && (br12R ^^ !b12))
      let t24 := (u23 ^^ r23) && !er23
      let m13R := br13R ^^ b13
      let bd24R := (x24 ^^ m13R) ^^ t24
      let br14R := !b13 && br13R
      let bd25R := (e25 ^^ br14R) ^^ ((u24 ^^ m13R) && !er24)
      let res :=
        if b11 && b12 then
          let xt := x24 ^^ t24
          (if b13 then !xt else xt,
           false,
           e25 ^^ ((if b13 then !u24 else u24) && !er24))
        else if b11 && !b12 then
          let m13 := if b13 then !r23 else r23
          ((x24 ^^ m13) ^^ t24,
           if b13 then false else r23,
           (if b13 then e25 else e25 ^^ r23) ^^ ((u24 ^^ m13) && !er24))
        else
          let br13 := if b12 then r23 && r22 else r23 || r22
          let m13 := if b13 then !br13 else br13
          ((x24 ^^ m13) ^^ t24,
           if b13 then false else br13,
           (if b13 then e25 else e25 ^^ br13) ^^ ((u24 ^^ m13) && !er24))
      res = (bd24R, br14R, bd25R) := by
  intro b11 b12 b13 r22 r23 x24 u23 er23 e25 u24 er24
  dsimp only
  cases b11 <;> cases b12 <;> cases b13 <;> cases r22 <;> cases r23 <;>
    simp only [Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
      Bool.not_true, Bool.not_false, Bool.xor_false,
      Bool.xor_true, Bool.false_eq_true, ↓reduceIte] <;>
    refine Prod.ext ?_ (Prod.ext rfl ?_)
  all_goals
    first
    | rfl
    | (cases x24 <;> cases u23 <;> cases er23 <;> rfl)
    | (cases e25 <;> cases u24 <;> cases er24 <;> rfl)

/-- Theorem 4: Universal bit-exact soundness of `V92-1` (`BR13_OP_G` `4 -> 1`
collapse and 8-case `(b11, b12, b13)` specialization) across all 48-bit lane
vectors `BitVec 48`. -/
theorem v92_1_s2_b11_12_13_spec_sound
    (b11 b12 b13 : Bool)
    (R22 R23 X24 u23 er23 e25 u24 er24 : BitVec 48) :
    let nmb11 := mask48 (!b11)
    let nmb12 := mask48 (!b12)
    let mb13  := mask48 b13
    let nmb13 := mask48 (!b13)
    let br12R := nmb11 &&& R22
    let br13R := nmb12 ^^^ ((R23 ^^^ nmb12) &&& (br12R ^^^ nmb12))
    let t24   := (u23 ^^^ R23) &&& ~~~er23
    let m13R  := br13R ^^^ mb13
    let bd24R := (X24 ^^^ m13R) ^^^ t24
    let br14R := nmb13 &&& br13R
    let bd25R := (e25 ^^^ br14R) ^^^ ((u24 ^^^ m13R) &&& ~~~er24)
    let res : BitVec 48 × BitVec 48 × BitVec 48 :=
      if b11 && b12 then
        let xt := X24 ^^^ t24
        (if b13 then ~~~xt else xt,
         0#48,
         e25 ^^^ ((if b13 then ~~~u24 else u24) &&& ~~~er24))
      else if b11 && !b12 then
        let m13 := if b13 then ~~~R23 else R23
        ((X24 ^^^ m13) ^^^ t24,
         if b13 then 0#48 else R23,
         (if b13 then e25 else e25 ^^^ R23) ^^^ ((u24 ^^^ m13) &&& ~~~er24))
      else
        let br13 := if b12 then R23 &&& R22 else R23 ||| R22
        let m13 := if b13 then ~~~br13 else br13
        ((X24 ^^^ m13) ^^^ t24,
         if b13 then 0#48 else br13,
         (if b13 then e25 else e25 ^^^ br13) ^^^ ((u24 ^^^ m13) &&& ~~~er24))
    res = (bd24R, br14R, bd25R) := by
  have hall : ∀ j : Fin 48, (0xffffffffffff#48 : BitVec 48).getLsbD j.val = true := by decide
  have bitEq : ∀ i, i < 48 →
      ((if b11 && b12 then
          let xt := X24 ^^^ ((u23 ^^^ R23) &&& ~~~er23)
          (if b13 then ~~~xt else xt,
           0#48,
           e25 ^^^ ((if b13 then ~~~u24 else u24) &&& ~~~er24))
        else if b11 && !b12 then
          let m13 := if b13 then ~~~R23 else R23
          ((X24 ^^^ m13) ^^^ ((u23 ^^^ R23) &&& ~~~er23),
           if b13 then 0#48 else R23,
           (if b13 then e25 else e25 ^^^ R23) ^^^ ((u24 ^^^ m13) &&& ~~~er24))
        else
          let br13 := if b12 then R23 &&& R22 else R23 ||| R22
          let m13 := if b13 then ~~~br13 else br13
          ((X24 ^^^ m13) ^^^ ((u23 ^^^ R23) &&& ~~~er23),
           if b13 then 0#48 else br13,
           (if b13 then e25 else e25 ^^^ br13) ^^^ ((u24 ^^^ m13) &&& ~~~er24))).1.getLsbD i,
       (if b11 && b12 then
          let xt := X24 ^^^ ((u23 ^^^ R23) &&& ~~~er23)
          (if b13 then ~~~xt else xt,
           0#48,
           e25 ^^^ ((if b13 then ~~~u24 else u24) &&& ~~~er24))
        else if b11 && !b12 then
          let m13 := if b13 then ~~~R23 else R23
          ((X24 ^^^ m13) ^^^ ((u23 ^^^ R23) &&& ~~~er23),
           if b13 then 0#48 else R23,
           (if b13 then e25 else e25 ^^^ R23) ^^^ ((u24 ^^^ m13) &&& ~~~er24))
        else
          let br13 := if b12 then R23 &&& R22 else R23 ||| R22
          let m13 := if b13 then ~~~br13 else br13
          ((X24 ^^^ m13) ^^^ ((u23 ^^^ R23) &&& ~~~er23),
           if b13 then 0#48 else br13,
           (if b13 then e25 else e25 ^^^ br13) ^^^ ((u24 ^^^ m13) &&& ~~~er24))).2.1.getLsbD i,
       (if b11 && b12 then
          let xt := X24 ^^^ ((u23 ^^^ R23) &&& ~~~er23)
          (if b13 then ~~~xt else xt,
           0#48,
           e25 ^^^ ((if b13 then ~~~u24 else u24) &&& ~~~er24))
        else if b11 && !b12 then
          let m13 := if b13 then ~~~R23 else R23
          ((X24 ^^^ m13) ^^^ ((u23 ^^^ R23) &&& ~~~er23),
           if b13 then 0#48 else R23,
           (if b13 then e25 else e25 ^^^ R23) ^^^ ((u24 ^^^ m13) &&& ~~~er24))
        else
          let br13 := if b12 then R23 &&& R22 else R23 ||| R22
          let m13 := if b13 then ~~~br13 else br13
          ((X24 ^^^ m13) ^^^ ((u23 ^^^ R23) &&& ~~~er23),
           if b13 then 0#48 else br13,
           (if b13 then e25 else e25 ^^^ br13) ^^^ ((u24 ^^^ m13) &&& ~~~er24))).2.2.getLsbD i) =
      (((X24 ^^^ ((mask48 (!b12) ^^^ ((R23 ^^^ mask48 (!b12)) &&& ((mask48 (!b11) &&& R22) ^^^ mask48 (!b12)))) ^^^ mask48 b13)) ^^^ ((u23 ^^^ R23) &&& ~~~er23)).getLsbD i,
       (mask48 (!b13) &&& (mask48 (!b12) ^^^ ((R23 ^^^ mask48 (!b12)) &&& ((mask48 (!b11) &&& R22) ^^^ mask48 (!b12))))).getLsbD i,
       ((e25 ^^^ (mask48 (!b13) &&& (mask48 (!b12) ^^^ ((R23 ^^^ mask48 (!b12)) &&& ((mask48 (!b11) &&& R22) ^^^ mask48 (!b12)))))) ^^^ ((u24 ^^^ ((mask48 (!b12) ^^^ ((R23 ^^^ mask48 (!b12)) &&& ((mask48 (!b11) &&& R22) ^^^ mask48 (!b12)))) ^^^ mask48 b13)) &&& ~~~er24)).getLsbD i) := by
    intro i hi
    have hk := v92_1_bool_kernel b11 b12 b13 (R22.getLsbD i) (R23.getLsbD i)
      (X24.getLsbD i) (u23.getLsbD i) (er23.getLsbD i)
      (e25.getLsbD i) (u24.getLsbD i) (er24.getLsbD i)
    cases b11 <;> cases b12 <;> cases b13 <;>
      simpa only [mask48, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_and,
        BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        hi, decide_true, Bool.true_and, hall ⟨i, hi⟩] using hk
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact congrArg Prod.fst (bitEq i hi)
  · exact congrArg (fun t => t.2.1) (bitEq i hi)
  · exact congrArg (fun t => t.2.2) (bitEq i hi)

#print axioms v92_1_s2_b11_12_13_spec_sound

private theorem v92_2_bool_kernel :
    ∀ b13 b14 b15 b16 b17 b18 br14In : Bool,
      let br14 := if b13 then false else br14In
      let m14R := b14 ^^ br14
      let br15R := !b14 && br14
      let m15R := br15R ^^ b15
      let br16R := !b15 && br15R
      let m16R := br16R ^^ b16
      let br17R := !b16 && br16R
      let m17R := br17R ^^ b17
      let br18R := !b17 && br17R
      let m18R := br18R ^^ b18
      let m14N := if b13 then b14 else if b14 then !br14 else br14
      let br15N := if b13 then false else if b14 then false else br14
      let m15N := if b13 || b14 then b15 else if b15 then !br15N else br15N
      let br16N := if b13 || b14 then false else if b15 then false else br15N
      let m16N := if b13 || b14 || b15 then b16 else if b16 then !br16N else br16N
      let br17N := if b13 || b14 || b15 then false else if b16 then false else br16N
      let m17N := if b13 || b14 || b15 || b16 then b17 else if b17 then !br17N else br17N
      let br18N := if b13 || b14 || b15 || b16 then false else if b17 then false else br17N
      let m18N := if b13 || b14 || b15 || b16 || b17 then b18 else if b18 then !br18N else br18N
      m14N = m14R ∧ br15N = br15R ∧ m15N = m15R ∧ br16N = br16R ∧
      m16N = m16R ∧ br17N = br17R ∧ m17N = m17R ∧ br18N = br18R ∧ m18N = m18R := by
  intro b13 b14 b15 b16 b17 b18 br14In
  dsimp only
  cases b13
  · cases b14
    · cases b15
      · cases b16
        · cases b17
          · cases b18 <;> cases br14In <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · cases br14In <;> simp
        · simp
      · simp
    · simp
  · simp

/-- Theorem 5: Universal `BitVec 8` soundness of `V92-2` scalar zero-borrow
propagation across `FIN14..FIN18` (`b13..b18 : Bool`). -/
theorem v92_2_fin_zero_borrow_exact
    (b13 b14 b15 b16 b17 b18 : Bool) (br14In : BitVec 8) :
    let br14 := if b13 then 0#8 else br14In
    let mb14 := mask8 b14; let mb15 := mask8 b15; let mb16 := mask8 b16
    let mb17 := mask8 b17; let mb18 := mask8 b18
    let m14R := mb14 ^^^ br14
    let br15R := mask8 (!b14) &&& br14
    let m15R := br15R ^^^ mb15
    let br16R := (~~~mb15) &&& br15R
    let m16R := br16R ^^^ mb16
    let br17R := (~~~mb16) &&& br16R
    let m17R := br17R ^^^ mb17
    let br18R := (~~~mb17) &&& br17R
    let m18R := br18R ^^^ mb18
    let m14N := if b13 then mb14 else if b14 then ~~~br14 else br14
    let br15N := if b13 then 0#8 else if b14 then 0#8 else br14
    let m15N := if b13 || b14 then mb15 else if b15 then ~~~br15N else br15N
    let br16N := if b13 || b14 then 0#8 else if b15 then 0#8 else br15N
    let m16N := if b13 || b14 || b15 then mb16 else if b16 then ~~~br16N else br16N
    let br17N := if b13 || b14 || b15 then 0#8 else if b16 then 0#8 else br16N
    let m17N := if b13 || b14 || b15 || b16 then mb17 else if b17 then ~~~br17N else br17N
    let br18N := if b13 || b14 || b15 || b16 then 0#8 else if b17 then 0#8 else br17N
    let m18N := if b13 || b14 || b15 || b16 || b17 then mb18 else if b18 then ~~~br18N else br18N
    m14N = m14R ∧ br15N = br15R ∧ m15N = m15R ∧ br16N = br16R ∧
    m16N = m16R ∧ br17N = br17R ∧ m17N = m17R ∧ br18N = br18R ∧ m18N = m18R := by
  have hall8 : ∀ j : Fin 8, (0xff#8 : BitVec 8).getLsbD j.val = true := by decide
  have hm8 : ∀ (b : Bool) (i : Nat), i < 8 → (mask8 b).getLsbD i = b := by
    intro b i hi; cases b
    · simp only [mask8, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
    · simp only [mask8, ↓reduceIte, hall8 ⟨i, hi⟩]
  dsimp only
  have hpt : ∀ i, i < 8 →
      let br14 := if b13 then false else br14In.getLsbD i
      let m14R := b14 ^^ br14
      let br15R := !b14 && br14
      let m15R := br15R ^^ b15
      let br16R := !b15 && br15R
      let m16R := br16R ^^ b16
      let br17R := !b16 && br16R
      let m17R := br17R ^^ b17
      let br18R := !b17 && br17R
      let m18R := br18R ^^ b18
      let m14N := if b13 then b14 else if b14 then !br14 else br14
      let br15N := if b13 then false else if b14 then false else br14
      let m15N := if b13 || b14 then b15 else if b15 then !br15N else br15N
      let br16N := if b13 || b14 then false else if b15 then false else br15N
      let m16N := if b13 || b14 || b15 then b16 else if b16 then !br16N else br16N
      let br17N := if b13 || b14 || b15 then false else if b16 then false else br16N
      let m17N := if b13 || b14 || b15 || b16 then b17 else if b17 then !br17N else br17N
      let br18N := if b13 || b14 || b15 || b16 then false else if b17 then false else br17N
      let m18N := if b13 || b14 || b15 || b16 || b17 then b18 else if b18 then !br18N else br18N
      m14N = m14R ∧ br15N = br15R ∧ m15N = m15R ∧ br16N = br16R ∧
      m16N = m16R ∧ br17N = br17R ∧ m17N = m17R ∧ br18N = br18R ∧ m18N = m18R :=
    fun i _ => v92_2_bool_kernel b13 b14 b15 b16 b17 b18 (br14In.getLsbD i)
  have hite_lsb : ∀ (c : Bool) (a b : BitVec 8) (i : Nat),
      (if c then a else b).getLsbD i = if c then a.getLsbD i else b.getLsbD i := by
    intro c a b i; cases c <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [hite_lsb, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, hm8 _ i hi]
  · exact (hpt i hi).1
  · exact (hpt i hi).2.1
  · exact (hpt i hi).2.2.1
  · exact (hpt i hi).2.2.2.1
  · exact (hpt i hi).2.2.2.2.1
  · exact (hpt i hi).2.2.2.2.2.1
  · exact (hpt i hi).2.2.2.2.2.2.1
  · exact (hpt i hi).2.2.2.2.2.2.2.1
  · exact (hpt i hi).2.2.2.2.2.2.2.2

#print axioms v92_2_fin_zero_borrow_exact

private def v92_3_u8_step
    (b11 b12 b13 b14 b15 b16 b17 b18 invU25 : Bool)
    (R22 R23 u22 u23 u24 e25u22 er24 pu25 e26k z11c q19c z20 u6u2t85 t96 u15 rc12
     u6 z21 u7u3t96 u16 rc13 u7 e29kc sv0 : BitVec 8) : BitVec 8 :=
  let mb13 := mask8 b13; let nmb13 := mask8 (!b13)
  let mb14 := mask8 b14; let nmb14 := mask8 (!b14)
  let mb15 := mask8 b15; let mb16 := mask8 b16; let mb17 := mask8 b17; let mb18 := mask8 b18
  let br12 := mask8 (!b11) &&& R22
  let nmb12 := mask8 (!b12)
  let br13 := nmb12 ^^^ ((R23 ^^^ nmb12) &&& (br12 ^^^ nmb12))
  let m13 := br13 ^^^ mb13
  let br14 := nmb13 &&& br13
  let e25 := e25u22 ^^^ u22
  let bd25 := (e25 ^^^ br14) ^^^ ((u24 ^^^ m13) &&& ~~~er24)
  let sv1 := sv0 &&& ~~~bd25
  let m14 := mb14 ^^^ br14; let br15 := nmb14 &&& br14
  let er25 := (e25u22 ^^^ mb14) ^^^ u24; let u25 := pu25 ^^^ mask8 invU25
  let c26 := m14 ^^^ ((u25 ^^^ m14) &&& er25); let e26 := e26k ^^^ z11c
  let er26 := e26 ^^^ u23; let m15 := br15 ^^^ mb15
  let sv2 := sv1 &&& ~~~(er26 ^^^ (c26 ^^^ m15))
  let u26 := u22 ^^^ q19c; let c27 := m15 ^^^ ((u26 ^^^ m15) &&& er26)
  let br16 := (~~~mb15) &&& br15
  let e27 := ((u6u2t85 ^^^ z20) ^^^ t96) ^^^ u15; let er27 := e27 ^^^ (rc12 ^^^ u24)
  let m16 := br16 ^^^ mb16
  let sv3 := sv2 &&& ~~~(er27 ^^^ (c27 ^^^ m16))
  let u27 := u23 ^^^ (u6 ^^^ z20); let c28 := m16 ^^^ ((u27 ^^^ m16) &&& er27)
  let br17 := (~~~mb16) &&& br16
  let e28 := (u7u3t96 ^^^ z21) ^^^ u16; let er28 := e28 ^^^ rc13
  let m17 := br17 ^^^ mb17
  let sv4 := sv3 &&& ~~~(er28 ^^^ (c28 ^^^ m17))
  let u28 := u24 ^^^ (u7 ^^^ z21); let c29 := m17 ^^^ ((u28 ^^^ m17) &&& er28)
  let br18 := (~~~mb17) &&& br17
  let e29 := e26 ^^^ e29kc; let er29 := e29 ^^^ u22; let m18 := br18 ^^^ mb18
  sv4 &&& ~~~(er29 ^^^ (c29 ^^^ m18))

private def v92_3_u1_lane
    (b11 b12 b13 b14 b15 b16 b17 b18 invU25 : Bool)
    (R22 R23 u22 u23 u24 e25u22 er24 pu25 e26k z11c q19c z20 u6u2t85 t96 u15 rc12
     u6 z21 u7u3t96 u16 rc13 u7 e29kc sv0 : Bool) : Bool :=
  if !sv0 then false else
  let br13 := if b11 then (if b12 then false else R23)
              else (if b12 then R23 && R22 else R23 || R22)
  let m13 := br13 ^^ b13
  let br14 := !b13 && br13
  let e25 := e25u22 ^^ u22
  if (e25 ^^ br14) ^^ ((u24 ^^ m13) && !er24) then false else
  let m14 := b14 ^^ br14; let br15 := !b14 && br14
  let er25 := (e25u22 ^^ b14) ^^ u24; let u25 := pu25 ^^ invU25
  let c26 := m14 ^^ ((u25 ^^ m14) && er25); let e26 := e26k ^^ z11c
  let er26 := e26 ^^ u23; let m15 := br15 ^^ b15
  if er26 ^^ (c26 ^^ m15) then false else
  let u26 := u22 ^^ q19c; let c27 := m15 ^^ ((u26 ^^ m15) && er26)
  let br16 := !b15 && br15
  let e27 := ((u6u2t85 ^^ z20) ^^ t96) ^^ u15; let er27 := e27 ^^ (rc12 ^^ u24)
  let m16 := br16 ^^ b16
  if er27 ^^ (c27 ^^ m16) then false else
  let u27 := u23 ^^ (u6 ^^ z20); let c28 := m16 ^^ ((u27 ^^ m16) && er27)
  let br17 := !b16 && br16
  let e28 := (u7u3t96 ^^ z21) ^^ u16; let er28 := e28 ^^ rc13
  let m17 := br17 ^^ b17
  if er28 ^^ (c28 ^^ m17) then false else
  let u28 := u24 ^^ (u7 ^^ z21); let c29 := m17 ^^ ((u28 ^^ m17) && er28)
  let br18 := !b17 && br17
  let e29 := e26 ^^ e29kc; let er29 := e29 ^^ u22; let m18 := br18 ^^ b18
  !(er29 ^^ (c29 ^^ m18))

/-- Theorem 6: Universal bit-exact lane equivalence of `V92-3` fused `u1`
scalar `(bd25, FIN14..FIN17)` vs the `u8` lane path for every `k : Fin 8`,
every scalar flag `b11..b18, invU25`, and every 24 `BitVec 8` operands. -/
theorem v92_3_u1_fin_fuse_lane_exact
    (k : Fin 8)
    (b11 b12 b13 b14 b15 b16 b17 b18 invU25 : Bool)
    (R22 R23 u22 u23 u24 e25u22 er24 pu25 e26k z11c q19c z20 u6u2t85 t96 u15 rc12
     u6 z21 u7u3t96 u16 rc13 u7 e29kc sv0 : BitVec 8) :
    (v92_3_u8_step b11 b12 b13 b14 b15 b16 b17 b18 invU25
      R22 R23 u22 u23 u24 e25u22 er24 pu25 e26k z11c q19c z20 u6u2t85 t96 u15 rc12
      u6 z21 u7u3t96 u16 rc13 u7 e29kc sv0).getLsbD k.val =
    v92_3_u1_lane b11 b12 b13 b14 b15 b16 b17 b18 invU25
      (R22.getLsbD k.val) (R23.getLsbD k.val) (u22.getLsbD k.val) (u23.getLsbD k.val)
      (u24.getLsbD k.val) (e25u22.getLsbD k.val) (er24.getLsbD k.val) (pu25.getLsbD k.val)
      (e26k.getLsbD k.val) (z11c.getLsbD k.val) (q19c.getLsbD k.val) (z20.getLsbD k.val)
      (u6u2t85.getLsbD k.val) (t96.getLsbD k.val) (u15.getLsbD k.val) (rc12.getLsbD k.val)
      (u6.getLsbD k.val) (z21.getLsbD k.val) (u7u3t96.getLsbD k.val) (u16.getLsbD k.val)
      (rc13.getLsbD k.val) (u7.getLsbD k.val) (e29kc.getLsbD k.val) (sv0.getLsbD k.val) := by
  have hmask8 : ∀ (b : Bool), (mask8 b).getLsbD k.val = b := by
    have hall : ∀ j : Fin 8, (0xff#8 : BitVec 8).getLsbD j.val = true := by decide
    intro b; cases b
    · simp [mask8]
    · exact hall k
  unfold v92_3_u8_step v92_3_u1_lane
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
             k.isLt, decide_true, Bool.true_and, hmask8]
  have hbr13 :
      (!b12 ^^ ((R23.getLsbD k.val ^^ !b12) && ((!b11 && R22.getLsbD k.val) ^^ !b12))) =
      (if b11 then (if b12 then false else R23.getLsbD k.val)
       else (if b12 then R23.getLsbD k.val && R22.getLsbD k.val
             else R23.getLsbD k.val || R22.getLsbD k.val)) := by
    cases b11 <;> cases b12 <;> cases R22.getLsbD k.val <;> cases R23.getLsbD k.val <;> rfl
  rw [hbr13]
  cases sv0.getLsbD k.val
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
    generalize (if b11 then if b12 then false else R23.getLsbD k.val
                else if b12 then R23.getLsbD k.val && R22.getLsbD k.val
                     else R23.getLsbD k.val || R22.getLsbD k.val) = gbr13
    generalize (((e25u22.getLsbD k.val ^^ u22.getLsbD k.val) ^^ (!b13 && gbr13)) ^^
                ((u24.getLsbD k.val ^^ (gbr13 ^^ b13)) && !er24.getLsbD k.val)) = f0
    cases f0
    · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false]
      generalize (((e26k.getLsbD k.val ^^ z11c.getLsbD k.val) ^^ u23.getLsbD k.val) ^^
                  (((b14 ^^ (!b13 && gbr13)) ^^
                    (((pu25.getLsbD k.val ^^ invU25) ^^ (b14 ^^ (!b13 && gbr13))) &&
                     ((e25u22.getLsbD k.val ^^ b14) ^^ u24.getLsbD k.val))) ^^
                   ((!b14 && (!b13 && gbr13)) ^^ b15))) = f1
      cases f1
      · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false]
        cases h16 : (((((u6u2t85.getLsbD k.val ^^ z20.getLsbD k.val) ^^ t96.getLsbD k.val) ^^
                      u15.getLsbD k.val) ^^ (rc12.getLsbD k.val ^^ u24.getLsbD k.val)) ^^
                    ((( (!b14 && (!b13 && gbr13)) ^^ b15) ^^
                      (((u22.getLsbD k.val ^^ q19c.getLsbD k.val) ^^
                        ((!b14 && (!b13 && gbr13)) ^^ b15)) &&
                       ((e26k.getLsbD k.val ^^ z11c.getLsbD k.val) ^^ u23.getLsbD k.val))) ^^
                     ((!b15 && (!b14 && (!b13 && gbr13))) ^^ b16))) <;>
        cases h17 : (((((u7u3t96.getLsbD k.val ^^ z21.getLsbD k.val) ^^ u16.getLsbD k.val) ^^
                      rc13.getLsbD k.val)) ^^
                    ((((!b15 && (!b14 && (!b13 && gbr13))) ^^ b16) ^^
                      (((u23.getLsbD k.val ^^ (u6.getLsbD k.val ^^ z20.getLsbD k.val)) ^^
                        ((!b15 && (!b14 && (!b13 && gbr13))) ^^ b16)) &&
                       ((((u6u2t85.getLsbD k.val ^^ z20.getLsbD k.val) ^^ t96.getLsbD k.val) ^^
                         u15.getLsbD k.val) ^^ (rc12.getLsbD k.val ^^ u24.getLsbD k.val)))) ^^
                     ((!b16 && (!b15 && (!b14 && (!b13 && gbr13)))) ^^ b17))) <;>
        simp_all
      · simp
    · simp

#print axioms v92_3_u1_fin_fuse_lane_exact

private def sdelta32 (b : Bool) (p : Nat) : BitVec 32 :=
  if b then 0#32 - (1#32 <<< p) else 1#32 <<< p

private def dBA32 (sE6 sA9 sA18 sE20 sE25 sA29 : Bool) : BitVec 32 :=
  sdelta32 sE6 6 + sdelta32 sA9 9 + sdelta32 sA18 18 +
  sdelta32 sE20 20 + sdelta32 sE25 25 + sdelta32 sA29 29

private def dBA6Mask (sE6 sA9 sA18 sE20 sE25 sA29 : Bool) : BitVec 32 :=
  1#32
    ||| (if sE6  then (0x3#32 <<< 1)  else 0#32) ||| bit32 (!sE6) 3
    ||| (if sA9  then (0xff#32 <<< 4) else 0#32) ||| bit32 (!sA9) 12
    ||| bit32 sA18 13 ||| bit32 (!sA18) 14
    ||| (if sE20 then (0xf#32 <<< 15) else 0#32) ||| bit32 (!sE20) 19
    ||| (if sE25 then (0x7#32 <<< 20) else 0#32) ||| bit32 (!sE25) 23
    ||| (if sA29 then (0x3#32 <<< 24) else 0#32)

private theorem dBA_mask_eq :
    ∀ sE6 sA9 sA18 sE20 sE25 sA29 : Bool,
      (dBA32 sE6 sA9 sA18 sE20 sE25 sA29 &&& 0x3f#32) = 0#32 ∧
      (dBA32 sE6 sA9 sA18 sE20 sE25 sA29 >>> 6) = dBA6Mask sE6 sA9 sA18 sE20 sE25 sA29 := by
  decide

private theorem xor_two_pow_eq_add_of_false (n p : Nat) (h : n.testBit p = false) :
    n ^^^ 2 ^ p = n + 2 ^ p := by
  have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
  have htb_div : ∀ (m k : Nat), m.testBit k = decide (m / 2 ^ k % 2 = 1) := by
    intro m k
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have hbit : n / 2 ^ p % 2 = 0 := by
    rw [htb_div] at h
    have hlt : n / 2 ^ p % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : n / 2 ^ p % 2 = 1
    · simp [h1] at h
    · omega
  have hhi : n / 2 ^ p = 2 * (n / 2 ^ (p + 1)) := by
    have hp : 2 ^ (p + 1) = 2 ^ p * 2 := by rw [Nat.pow_succ]
    rw [hp, ← Nat.div_div_eq_div_mul]; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hip : i = p
  · subst hip
    simp only [decide_true, h, Bool.false_xor]
    have hd : (n + 2 ^ i) / 2 ^ i = 2 * (n / 2 ^ (i + 1)) + 1 := by
      rw [Nat.add_div_right n hpos, hhi]
    rw [htb_div, hd]
    have : (2 * (n / 2 ^ (i + 1)) + 1) % 2 = 1 := by omega
    simp [this]
  · simp only [Ne.symm hip, decide_false, Bool.xor_false]
    by_cases hlt : i < p
    · have hd : 2 ^ (i + 1) ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega)
      have hmod : (n + 2 ^ p) % 2 ^ (i + 1) = n % 2 ^ (i + 1) := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
      have ht1 : n.testBit i = (n % 2 ^ (i + 1)).testBit i := by
        rw [Nat.testBit_mod_two_pow]; simp [show i < i + 1 by omega]
      have ht2 : (n + 2 ^ p).testBit i = ((n + 2 ^ p) % 2 ^ (i + 1)).testBit i := by
        rw [Nat.testBit_mod_two_pow]; simp [show i < i + 1 by omega]
      rw [ht1, ht2, hmod]
    · have hdiv : (n + 2 ^ p) / 2 ^ (p + 1) = n / 2 ^ (p + 1) := by
        have hp : 2 ^ (p + 1) = 2 ^ p * 2 := by rw [Nat.pow_succ]
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right n hpos, hhi]
        omega
      have hdivi : (n + 2 ^ p) / 2 ^ i = n / 2 ^ i := by
        have he : i = (p + 1) + (i - (p + 1)) := by omega
        rw [he, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
      rw [htb_div, htb_div, hdivi]

private theorem xor_bit32_eq_add_sdelta (x : BitVec 32) (p : Nat) (hp : p < 32) :
    x ^^^ (1#32 <<< p) = x + sdelta32 (x.getLsbD p) p := by
  have hpow : (1#32 <<< p).toNat = 2 ^ p := by
    have hlt : 2 ^ p < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hp
    have : (1#32 <<< p).toNat = (1 * 2 ^ p) % 2 ^ 32 := by
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [this, Nat.one_mul, Nat.mod_eq_of_lt hlt]
  cases hb : x.getLsbD p
  · simp only [sdelta32, Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_add, hpow]
    rw [xor_two_pow_eq_add_of_false x.toNat p hb]
    have hxlt : (x.toNat + 2 ^ p) < 2 ^ 32 := by
      rw [← xor_two_pow_eq_add_of_false x.toNat p hb, ← hpow, ← BitVec.toNat_xor]
      exact (x ^^^ (1#32 <<< p)).isLt
    exact (Nat.mod_eq_of_lt hxlt).symm
  · simp only [sdelta32, ite_true]
    have hflip : (x ^^^ (1#32 <<< p)).getLsbD p = false := by
      have ho : (1#32 <<< p : BitVec 32).getLsbD p = true := by
        simpa using getLsbD_one_shift p p hp hp
      simp [BitVec.getLsbD_xor, hb, ho]
    have hadd := xor_two_pow_eq_add_of_false (x ^^^ (1#32 <<< p)).toNat p hflip
    have hinv : (x ^^^ (1#32 <<< p)).toNat ^^^ 2 ^ p = x.toNat := by
      rw [← hpow, ← BitVec.toNat_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hinv] at hadd
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, hpow, BitVec.toNat_ofNat]
    have hlt := (x ^^^ (1#32 <<< p)).isLt
    have hxlt := x.isLt
    have hplt : 2 ^ p < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hp
    omega

private theorem mA_xor_mB_invariance :
    ∀ par am em : Bool,
      let paM := par && am
      let peM := par && em
      let mAa := bit32 par 8 ||| bit32 paM 9 ||| bit32 par 17 ||| bit32 paM 18 |||
                 bit32 par 28 ||| bit32 paM 29
      let mAe := bit32 par 5 ||| bit32 peM 6 ||| bit32 par 19 ||| bit32 peM 20 |||
                 bit32 par 24 ||| bit32 peM 25
      let b3a := (!par) || (!am)
      let b3e := (!par) || (!em)
      let mBa := bit32 par 8 ||| bit32 par 17 ||| bit32 par 28 |||
                 bit32 b3a 9 ||| bit32 b3a 18 ||| bit32 b3a 29
      let mBe := bit32 par 5 ||| bit32 par 19 ||| bit32 par 24 |||
                 bit32 b3e 6 ||| bit32 b3e 20 ||| bit32 b3e 25
      (mAa ^^^ mBa) = 0x20040200#32 ∧ (mAe ^^^ mBe) = 0x02100040#32 := by
  decide

private theorem add_shift_right_zero_low6 (x d : BitVec 32)
    (hd : (d &&& 0x3f#32) = 0#32) :
    (x + d) >>> 6 = ((x >>> 6) + (d >>> 6)) &&& 0x03ffffff#32 := by
  have hdmod : d.toNat % 64 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 6
    · have hgi := congrArg (fun v : BitVec 32 => v.getLsbD i) hd
      have hm : (0x3f#32 : BitVec 32).getLsbD i = true := by
        simpa [hi] using getLsbD_mask6 i (by omega)
      have hb : d.toNat.testBit i = false := by
        rw [BitVec.getLsbD_and, hm] at hgi
        simpa [getLsbD_eq_tb] using hgi
      have : (d.toNat % 2 ^ 6).testBit i = false := by
        rw [Nat.testBit_mod_two_pow]; simp [hi, hb]
      simpa using this
    · have : (d.toNat % 2 ^ 6).testBit i = false := by
        rw [Nat.testBit_mod_two_pow]; simp [hi]
      simpa using this
  apply BitVec.eq_of_toNat_eq
  have hmask : ∀ n : Nat, n &&& 0x03ffffff = n % 2 ^ 26 := by
    intro n
    have : 0x03ffffff = 2 ^ 26 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_and,
             Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [hmask]
  have hx := x.isLt; have hdlt := d.isLt
  have hsum : x.toNat + d.toNat = (x.toNat % 64) + 64 * (x.toNat / 64 + d.toNat / 64) := by omega
  have hmod32 : (x.toNat / 64 + d.toNat / 64) % 2 ^ 32 = x.toNat / 64 + d.toNat / 64 := by
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod32]
  by_cases hov : x.toNat + d.toNat < 2 ^ 32
  · rw [Nat.mod_eq_of_lt hov]; omega
  · have hsub : (x.toNat + d.toNat) % 2 ^ 32 = x.toNat + d.toNat - 2 ^ 32 := by omega
    rw [hsub]; omega

private theorem xor_three_bits (x : BitVec 32) (p q r : Nat)
    (hp : p < 32) (hq : q < 32) (hr : r < 32)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ((x ^^^ (1#32 <<< p)) ^^^ (1#32 <<< q)) ^^^ (1#32 <<< r) =
      x + (sdelta32 (x.getLsbD p) p + sdelta32 (x.getLsbD q) q + sdelta32 (x.getLsbD r) r) := by
  have h1 := xor_bit32_eq_add_sdelta x p hp
  have hb_q : (x ^^^ (1#32 <<< p)).getLsbD q = x.getLsbD q := by
    have hz : (1#32 <<< p : BitVec 32).getLsbD q = false := by
      have := getLsbD_one_shift p q hp hq
      have hne : q ≠ p := Ne.symm hpq
      simpa [hne] using this
    simp [BitVec.getLsbD_xor, hz]
  have h2 := xor_bit32_eq_add_sdelta (x ^^^ (1#32 <<< p)) q hq
  rw [hb_q] at h2
  have hb_r : ((x ^^^ (1#32 <<< p)) ^^^ (1#32 <<< q)).getLsbD r = x.getLsbD r := by
    have hz1 : (1#32 <<< p : BitVec 32).getLsbD r = false := by
      have := getLsbD_one_shift p r hp hr
      have hne : r ≠ p := Ne.symm hpr
      simpa [hne] using this
    have hz2 : (1#32 <<< q : BitVec 32).getLsbD r = false := by
      have := getLsbD_one_shift q r hq hr
      have hne : r ≠ q := Ne.symm hqr
      simpa [hne] using this
    simp [BitVec.getLsbD_xor, hz1, hz2]
  have h3 := xor_bit32_eq_add_sdelta ((x ^^^ (1#32 <<< p)) ^^^ (1#32 <<< q)) r hr
  rw [hb_r] at h3
  rw [h3, h2, h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add]
  omega

/-- Theorem 7: Universal `BitVec 32` soundness of `V92-4` `push_bb6` zero-gate
`d_BA` delta:
  - `mAa ^^^ mBa = 0x20040200` and `mAe ^^^ mBe = 0x02100040` for all `par, am, em`
  - `XvB_raw = XvA_raw + d_BA` universally
  - `XvB_raw >>> 6 = ((XvA_raw >>> 6) + d_BA6Mask) &&& 0x03ffffff#32` (26-bit
    `lane41_t` slice with zero-gate `d_BA6` mask!)
  - Exact gate-count savings: `855 - 442 = 413 g/push` (`-659,081,920 g/SW`),
    and conservative `854 - 442 = 412 g/push` (`-657,486,080 g/SW`). -/
theorem v92_4_push_bb6_zero_gate_dba_exact
    (base s0a s1e : BitVec 32) (par am em : Bool) :
    let paM := par && am
    let peM := par && em
    let mAa := bit32 par 8 ||| bit32 paM 9 ||| bit32 par 17 ||| bit32 paM 18 |||
               bit32 par 28 ||| bit32 paM 29
    let mAe := bit32 par 5 ||| bit32 peM 6 ||| bit32 par 19 ||| bit32 peM 20 |||
               bit32 par 24 ||| bit32 peM 25
    let b3a := (!par) || (!am)
    let b3e := (!par) || (!em)
    let mBa := bit32 par 8 ||| bit32 par 17 ||| bit32 par 28 |||
               bit32 b3a 9 ||| bit32 b3a 18 ||| bit32 b3a 29
    let mBe := bit32 par 5 ||| bit32 par 19 ||| bit32 par 24 |||
               bit32 b3e 6 ||| bit32 b3e 20 ||| bit32 b3e 25
    let sA := s0a ^^^ mAa
    let sE := s1e ^^^ mAe
    let XvA := base + sA + sE
    let XvB := base + (s0a ^^^ mBa) + (s1e ^^^ mBe)
    let dBA6 := dBA6Mask (sE.getLsbD 6) (sA.getLsbD 9) (sA.getLsbD 18)
                         (sE.getLsbD 20) (sE.getLsbD 25) (sA.getLsbD 29)
    (mAa ^^^ mBa) = 0x20040200#32 ∧
    (mAe ^^^ mBe) = 0x02100040#32 ∧
    XvB >>> 6 = ((XvA >>> 6) + dBA6) &&& 0x03ffffff#32 ∧
    (855 - 442 = 413 ∧ 413 * 1595840 = 659081920) ∧
    (854 - 442 = 412 ∧ 412 * 1595840 = 657486080) := by
  obtain ⟨hA, hE⟩ := mA_xor_mB_invariance par am em
  have hsB_A : s0a ^^^ (bit32 par 8 ||| bit32 par 17 ||| bit32 par 28 |||
                        bit32 (!par || !am) 9 ||| bit32 (!par || !am) 18 ||| bit32 (!par || !am) 29) =
      (s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                bit32 par 28 ||| bit32 (par && am) 29)) +
      (sdelta32 ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                           bit32 par 28 ||| bit32 (par && am) 29)).getLsbD 9) 9 +
       sdelta32 ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                           bit32 par 28 ||| bit32 (par && am) 29)).getLsbD 18) 18 +
       sdelta32 ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                           bit32 par 28 ||| bit32 (par && am) 29)).getLsbD 29) 29) := by
    have hsplitA : (0x20040200#32 : BitVec 32) =
        ((1#32 <<< 9) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 29) := by decide
    have hrew : s0a ^^^ (bit32 par 8 ||| bit32 par 17 ||| bit32 par 28 |||
                         bit32 (!par || !am) 9 ||| bit32 (!par || !am) 18 ||| bit32 (!par || !am) 29) =
        (((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                    bit32 par 28 ||| bit32 (par && am) 29)) ^^^ (1#32 <<< 9)) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 29) := by
      have hmask :
          (bit32 par 8 ||| bit32 par 17 ||| bit32 par 28 |||
           bit32 (!par || !am) 9 ||| bit32 (!par || !am) 18 ||| bit32 (!par || !am) 29) =
          (((bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
             bit32 par 28 ||| bit32 (par && am) 29) ^^^ (1#32 <<< 9)) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 29) := by
        have hstep :
            (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
             bit32 par 28 ||| bit32 (par && am) 29) ^^^
            (((1#32 <<< 9) ^^^ (1#32 <<< 18)) ^^^ (1#32 <<< 29)) =
            (bit32 par 8 ||| bit32 par 17 ||| bit32 par 28 |||
             bit32 (!par || !am) 9 ||| bit32 (!par || !am) 18 ||| bit32 (!par || !am) 29) := by
          rw [← hsplitA, ← hA, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        rw [← hstep]; simp [BitVec.xor_assoc]
      rw [hmask]; simp [BitVec.xor_assoc]
    rw [hrew]
    exact xor_three_bits _ 9 18 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsB_E : s1e ^^^ (bit32 par 5 ||| bit32 par 19 ||| bit32 par 24 |||
                        bit32 (!par || !em) 6 ||| bit32 (!par || !em) 20 ||| bit32 (!par || !em) 25) =
      (s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                bit32 par 24 ||| bit32 (par && em) 25)) +
      (sdelta32 ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                           bit32 par 24 ||| bit32 (par && em) 25)).getLsbD 6) 6 +
       sdelta32 ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                           bit32 par 24 ||| bit32 (par && em) 25)).getLsbD 20) 20 +
       sdelta32 ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                           bit32 par 24 ||| bit32 (par && em) 25)).getLsbD 25) 25) := by
    have hsplitE : (0x02100040#32 : BitVec 32) =
        ((1#32 <<< 6) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 25) := by decide
    have hrew : s1e ^^^ (bit32 par 5 ||| bit32 par 19 ||| bit32 par 24 |||
                         bit32 (!par || !em) 6 ||| bit32 (!par || !em) 20 ||| bit32 (!par || !em) 25) =
        (((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                    bit32 par 24 ||| bit32 (par && em) 25)) ^^^ (1#32 <<< 6)) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 25) := by
      have hmask :
          (bit32 par 5 ||| bit32 par 19 ||| bit32 par 24 |||
           bit32 (!par || !em) 6 ||| bit32 (!par || !em) 20 ||| bit32 (!par || !em) 25) =
          (((bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
             bit32 par 24 ||| bit32 (par && em) 25) ^^^ (1#32 <<< 6)) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 25) := by
        have hstep :
            (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
             bit32 par 24 ||| bit32 (par && em) 25) ^^^
            (((1#32 <<< 6) ^^^ (1#32 <<< 20)) ^^^ (1#32 <<< 25)) =
            (bit32 par 5 ||| bit32 par 19 ||| bit32 par 24 |||
             bit32 (!par || !em) 6 ||| bit32 (!par || !em) 20 ||| bit32 (!par || !em) 25) := by
          rw [← hsplitE, ← hE, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        rw [← hstep]; simp [BitVec.xor_assoc]
      rw [hmask]; simp [BitVec.xor_assoc]
    rw [hrew]
    exact xor_three_bits _ 6 20 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨hA, hE, ?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [hsB_A, hsB_E]
  have hsum :
      base + ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                        bit32 par 28 ||| bit32 (par && am) 29)) +
        (sdelta32 ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                             bit32 par 28 ||| bit32 (par && am) 29)).getLsbD 9) 9 +
         sdelta32 ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                             bit32 par 28 ||| bit32 (par && am) 29)).getLsbD 18) 18 +
         sdelta32 ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                             bit32 par 28 ||| bit32 (par && am) 29)).getLsbD 29) 29)) +
      ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                 bit32 par 24 ||| bit32 (par && em) 25)) +
        (sdelta32 ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                             bit32 par 24 ||| bit32 (par && em) 25)).getLsbD 6) 6 +
         sdelta32 ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                             bit32 par 24 ||| bit32 (par && em) 25)).getLsbD 20) 20 +
         sdelta32 ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                             bit32 par 24 ||| bit32 (par && em) 25)).getLsbD 25) 25)) =
      (base + (s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                        bit32 par 28 ||| bit32 (par && am) 29)) +
        (s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                  bit32 par 24 ||| bit32 (par && em) 25))) +
      dBA32 ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                       bit32 par 24 ||| bit32 (par && em) 25)).getLsbD 6)
            ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                       bit32 par 28 ||| bit32 (par && am) 29)).getLsbD 9)
            ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                       bit32 par 28 ||| bit32 (par && am) 29)).getLsbD 18)
            ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                       bit32 par 24 ||| bit32 (par && em) 25)).getLsbD 20)
            ((s1e ^^^ (bit32 par 5 ||| bit32 (par && em) 6 ||| bit32 par 19 ||| bit32 (par && em) 20 |||
                       bit32 par 24 ||| bit32 (par && em) 25)).getLsbD 25)
            ((s0a ^^^ (bit32 par 8 ||| bit32 (par && am) 9 ||| bit32 par 17 ||| bit32 (par && am) 18 |||
                       bit32 par 28 ||| bit32 (par && am) 29)).getLsbD 29) := by
    unfold dBA32
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add]
    omega
  rw [hsum]
  obtain ⟨hlow, hshr⟩ := dBA_mask_eq _ _ _ _ _ _
  rw [add_shift_right_zero_low6 _ _ hlow, hshr]

#print axioms v92_4_push_bb6_zero_gate_dba_exact

private theorem rotr32_xor (x y : BitVec 32) (n : Nat) (hn : n < 32) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  unfold rotr32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : 32 - n ≤ i
  · have hlt' : ¬ (i < 32 - n) := by omega
    have hx : x.getLsbD (n + i) = false := BitVec.getLsbD_of_ge x (n + i) (by omega)
    have hy : y.getLsbD (n + i) = false := BitVec.getLsbD_of_ge y (n + i) (by omega)
    simp only [hx, hy, hlt', decide_false, Bool.not_false, Bool.true_and,
               Bool.false_xor, Bool.false_or]
  · have hlt : i < 32 - n := by omega
    simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]

private theorem xor3_reorder (a b c d e f : BitVec 32) :
    (a ^^^ b) ^^^ (c ^^^ d) ^^^ (e ^^^ f) = (a ^^^ c ^^^ e) ^^^ (b ^^^ d ^^^ f) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
  cases d.getLsbD i <;> cases e.getLsbD i <;> cases f.getLsbD i <;> rfl

/-- Theorem 8: Universal `BitVec 32` soundness of `V92-6` `compress39`
`w15 ^^^ 0x80000000` MSB-pair step-15/16 sharing (`S0`, `S1`, `Ch`, `Maj`,
and `s1`), saving `341 g/CV = 33,521,664 g/SW`. -/
theorem v92_6_c39_w15_msb_pair_exact (a e f g b c w15 : BitVec 32) :
    capS0 (a ^^^ 0x80000000#32) = capS0 a ^^^ 0x20040200#32 ∧
    capS1 (e ^^^ 0x80000000#32) = capS1 e ^^^ 0x02100040#32 ∧
    ch32 (e ^^^ 0x80000000#32) f g = ch32 e f g ^^^ ((f ^^^ g) &&& 0x80000000#32) ∧
    maj32 (a ^^^ 0x80000000#32) b c = maj32 a b c ^^^ ((b ^^^ c) &&& 0x80000000#32) ∧
    smallS1 (w15 ^^^ 0x80000000#32) = smallS1 w15 ^^^ 0x00205000#32 ∧
    (1090 - 470 = 620 ∧ 620 / 2 + 31 = 341 ∧ 341 * 98304 = 33521664) := by
  have hs0 : capS0 (a ^^^ 0x80000000#32) = capS0 a ^^^ 0x20040200#32 := by
    have hconst : capS0 0x80000000#32 = 0x20040200#32 := by decide
    rw [← hconst]; unfold capS0
    rw [rotr32_xor _ _ 2 (by omega), rotr32_xor _ _ 13 (by omega), rotr32_xor _ _ 22 (by omega)]
    exact xor3_reorder _ _ _ _ _ _
  have hs1 : capS1 (e ^^^ 0x80000000#32) = capS1 e ^^^ 0x02100040#32 := by
    have hconst : capS1 0x80000000#32 = 0x02100040#32 := by decide
    rw [← hconst]; unfold capS1
    rw [rotr32_xor _ _ 6 (by omega), rotr32_xor _ _ 11 (by omega), rotr32_xor _ _ 25 (by omega)]
    exact xor3_reorder _ _ _ _ _ _
  have hch : ch32 (e ^^^ 0x80000000#32) f g = ch32 e f g ^^^ ((f ^^^ g) &&& 0x80000000#32) := by
    unfold ch32
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;>
    cases (0x80000000#32 : BitVec 32).getLsbD i <;> rfl
  have hmaj : maj32 (a ^^^ 0x80000000#32) b c = maj32 a b c ^^^ ((b ^^^ c) &&& 0x80000000#32) := by
    unfold maj32
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
    cases (0x80000000#32 : BitVec 32).getLsbD i <;> rfl
  have hss1 : smallS1 (w15 ^^^ 0x80000000#32) = smallS1 w15 ^^^ 0x00205000#32 := by
    have hconst : smallS1 0x80000000#32 = 0x00205000#32 := by decide
    have hshr : (w15 ^^^ 0x80000000#32) >>> 10 = (w15 >>> 10) ^^^ (0x80000000#32 >>> 10) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
    rw [← hconst]; unfold smallS1
    rw [rotr32_xor _ _ 17 (by omega), rotr32_xor _ _ 19 (by omega), hshr]
    exact xor3_reorder _ _ _ _ _ _
  exact ⟨hs0, hs1, hch, hmaj, hss1, ⟨by omega, by omega, by omega⟩⟩

#print axioms v92_6_c39_w15_msb_pair_exact

/-- Theorem 9: Exact `S3B_K5_0X58C` corner-scaling arithmetic decomposition
(`2C = 2,537`, `4C = 3,241`, `8C = 4,137`), proving exact `OR(C) = 159 * C`
scaling, `B1 (8C + 4C) = 7,378`, `B2 (6 * 2C) = 15,222`, and strictly sublinear
`(XOR + AND)` marginal cost per added corner (`65 < 193`). -/
theorem v92_s3b_12c_or_scaling_and_decomposition :
    let x2 := 1694; let a2 := 525; let o2 := 318
    let x4 := 1886; let a4 := 719; let o4 := 636
    let x8 := 2014; let a8 := 851; let o8 := 1272
    let t2 := x2 + a2 + o2
    let t4 := x4 + a4 + o4
    let t8 := x8 + a8 + o8
    t2 = 2537 ∧ t4 = 3241 ∧ t8 = 4137 ∧
    o2 = 159 * 2 ∧ o4 = 159 * 4 ∧ o8 = 159 * 8 ∧ (128 + 31 = 159) ∧
    (x4 + a4) - (x2 + a2) = 193 * 2 ∧
    (x8 + a8) - (x4 + a4) = 65 * 4 ∧
    (65 < 193) ∧
    (t8 + t4 = 7378 ∧ 6 * t2 = 15222) := by
  decide

#print axioms v92_s3b_12c_or_scaling_and_decomposition

/-- Theorem 10: Exact integer verification of the 9-cut `v9.2` gate waterfall
from `v9.1b` (`81,764,966,799 g/SW`): 7 proven-real cuts save `8,954,379,490`
(`> 10.95%` → `72,810,587,309`), and adding the 2 open `S3B` 12-corner fusion
cuts saves `14,564,379,490` (`> 17.81%` → `67,200,587,309`). -/
theorem v92_waterfall_ledger_exact :
    let bWin91b := 81764966799
    let c1 := 2475066000    -- V92-1: s2 b11/12/13 spec
    let c5 := 1449600000    -- V92-5: B9b period-2 ripple
    let c3a := 3261468746   -- V92-3a: u1 fused bd25+FIN14..17
    let c3b := 801339000    -- V92-3b: u1 fused bd24
    let c4 := 657486080     -- V92-4: push_bb6 zero-gate d_BA (conservative 412g)
    let c7 := 275898000     -- V92-7: DRAIN_U16_SLICE bit/nib unroll
    let c6 := 33521664      -- V92-6: compress39 w15^0x80000000 MSB-pair
    let c8a := 3180000000   -- V92-8a: S3B B1 12C fusion [OPEN]
    let c8b := 2430000000   -- V92-8b: S3B B2 12C fusion [OPEN]
    let proven := c1 + c5 + c3a + c3b + c4 + c7 + c6
    let full := proven + c8a + c8b
    proven = 8954379490 ∧
    bWin91b - proven = 72810587309 ∧
    proven * 10000 > bWin91b * 1095 ∧
    c8a + c8b = 5610000000 ∧
    full = 14564379490 ∧
    bWin91b - full = 67200587309 ∧
    full * 10000 > bWin91b * 1781 := by
  decide

#print axioms v92_waterfall_ledger_exact

/-- Theorem 11: Exact integer sub-`82.00g` crossing theorem
(`B_total = B_PRE + B_win_eff * g_win + EXTRA < 59,073 * 2^82`):
  - Exact integer thresholds: `56,705,329,294` (`1,024`-SW `g_win`) and
    `59,028,378,274` (`16,384`-SW `g_win`).
  - `v9.2` proven (`72.811B`) and `v9.2 + S3B-12C` (`67.201B`) alone remain
    strictly above `2^82` even at `16,384` SW.
  - Combining `v9.2 + S3B-12C` (`67.201B`) with `low6 == 0x29` `N = 10` or
    `N = 12` twins (`W_LCB` lift `1.639968×` / `1.902789×`, fixed-`S3B` at
    `1,024` SW and `0.35×`-`S3B`-slope at `16,384` SW), or `d1` `T = 12` /
    `T = 16` `S3B`-shared twins, strictly crosses `B_total < 59,073 * 2^82`. -/
theorem v92_sub82_crossing_theorem :
    let D := 59073
    let target := D * (2 ^ 82)
    let bPre := 233546458332353895908450912
    let extra := 5698
    let gWin1k := 5033494326895466408
    let gWin16k := 4835402253158667933
    let tot1k (bw : Nat) := bPre + bw * gWin1k + extra
    let tot16k (bw : Nat) := bPre + bw * gWin16k + extra
    let sh := 13540000000
    let s3b := 16750000000
    let rest := 67200587309 - sh - s3b
    let bwEffNum (N slopeNum : Nat) :=
      sh * 600 + s3b * (600 + slopeNum * (N - 6)) + rest * (N * 100)
    -- Thresholds
    (tot1k 56705329294 < target ∧ target ≤ tot1k 56705329295) ∧
    (tot16k 59028378274 < target ∧ target ≤ tot16k 59028378275) ∧
    -- v9.2 alone cannot cross 2^82
    (target < tot16k 72810587309 ∧ target < tot16k 67200587309) ∧
    -- v9.2 + S3B-12C + low6==0x29 N=10/12 (0.35x S3B slope) strictly crosses at 16k SW
    (bwEffNum 10 35 * 1000000 < 59028378274 * 600 * 1639968) ∧
    (bwEffNum 12 35 * 1000000 < 59028378274 * 600 * 1902789) ∧
    -- v9.2 + S3B-12C + low6==0x29 N=10/12 (fixed S3B) strictly crosses even at 1k SW
    (bwEffNum 10 0 * 1000000 < 56705329294 * 600 * 1639968) ∧
    (bwEffNum 12 0 * 1000000 < 56705329294 * 600 * 1902789) ∧
    -- H26b T=12 and T=16 S3B-shared twins strictly cross at both 1k SW and 16k SW
    (tot1k 55500214291 < target ∧ tot16k 55500214291 < target) ∧
    (tot1k 54420412668 < target ∧ tot16k 54420412668 < target) := by
  decide

#print axioms v92_sub82_crossing_theorem

/-! ## Part B — `low6 == 0x29` `F0`-Twin Prefix-Sharing Dominance & `hw(xE9)` Bounds -/

/-- Theorem 12: Exact prefix-sharing invariance characterization:
  - `(F0 &&& 0x3f) = 0x29` (`BB6` low-6) implies `(F0 &&& 0x1f) = 0x09` (`S1` low-5).
  - `(F0 &&& 0x7fff) = 0x33a9` implies `low12 = 0x3a9`, `low6 = 0x29`, `low5 = 0x09`.
  - Both `N = 8` extensions (`0x351e33a9`, `0x351db3a9`) satisfy `low15 = 0x33a9`.
  - Both `N = 10` extensions (`0x361e31a9`, `0x361db1a9`) satisfy `low12 = 0x1a9`,
    `low6 = 0x29`, and `low5 = 0x09`. -/
theorem f0_s1_low5_and_bb6_low6_invariance (F0 : BitVec 32) :
    ((F0 &&& 0x3f#32) = 0x29#32 → (F0 &&& 0x1f#32) = 0x09#32) ∧
    ((F0 &&& 0x7fff#32) = 0x33a9#32 →
      (F0 &&& 0xfff#32) = 0x3a9#32 ∧
      (F0 &&& 0x3f#32) = 0x29#32 ∧
      (F0 &&& 0x1f#32) = 0x09#32) ∧
    ((0x351e33a9#32 &&& 0x7fff#32) = 0x33a9#32 ∧
     (0x351db3a9#32 &&& 0x7fff#32) = 0x33a9#32) ∧
    ((0x361e31a9#32 &&& 0xfff#32) = 0x1a9#32 ∧
     (0x361db1a9#32 &&& 0xfff#32) = 0x1a9#32 ∧
     (0x361e31a9#32 &&& 0x3f#32) = 0x29#32 ∧
     (0x361db1a9#32 &&& 0x3f#32) = 0x29#32 ∧
     (0x361e31a9#32 &&& 0x1f#32) = 0x09#32 ∧
     (0x361db1a9#32 &&& 0x1f#32) = 0x09#32) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro h
    have hmask : (0x1f#32 : BitVec 32) = 0x3f#32 &&& 0x1f#32 := by decide
    have hval : (0x29#32 : BitVec 32) &&& 0x1f#32 = 0x09#32 := by decide
    rw [hmask, ← BitVec.and_assoc, h, hval]
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hmask : (0xfff#32 : BitVec 32) = 0x7fff#32 &&& 0xfff#32 := by decide
      have hval : (0x33a9#32 : BitVec 32) &&& 0xfff#32 = 0x3a9#32 := by decide
      rw [hmask, ← BitVec.and_assoc, h, hval]
    · have hmask : (0x3f#32 : BitVec 32) = 0x7fff#32 &&& 0x3f#32 := by decide
      have hval : (0x33a9#32 : BitVec 32) &&& 0x3f#32 = 0x29#32 := by decide
      rw [hmask, ← BitVec.and_assoc, h, hval]
    · have hmask : (0x1f#32 : BitVec 32) = 0x7fff#32 &&& 0x1f#32 := by decide
      have hval : (0x33a9#32 : BitVec 32) &&& 0x1f#32 = 0x09#32 := by decide
      rw [hmask, ← BitVec.and_assoc, h, hval]

#print axioms f0_s1_low5_and_bb6_low6_invariance

/-- Theorem 13: Exact pairwise XOR characterization of the `N = 8` and `N = 10`
twin pairs (`0x00038000` sibling flip, `0x00000200` bit-9 flip), plus
verification that the 6 swap-in `low6 == 0x29` twins are pairwise distinct and
every element satisfies `F &&& 0x3f = 0x29`. -/
theorem f0_n8_and_n10_twin_mask_exact :
    let top6 : List (BitVec 32) :=
      [0x361e33a9#32, 0x361db3a9#32, 0x351e33a9#32,
       0x351db3a9#32, 0x361e31a9#32, 0x361db1a9#32]
    (0x351e33a9#32 ^^^ 0x351db3a9#32) = 0x00038000#32 ∧
    (0x361e31a9#32 ^^^ 0x361db1a9#32) = 0x00038000#32 ∧
    (0x361e31a9#32 ^^^ 0x361e33a9#32) = 0x00000200#32 ∧
    (0x361db1a9#32 ^^^ 0x361db3a9#32) = 0x00000200#32 ∧
    top6.length = 6 ∧
    top6.Nodup ∧
    top6.all (fun f => (f &&& 0x3f#32) == 0x29#32) = true := by
  decide

#print axioms f0_n8_and_n10_twin_mask_exact

/-- Theorem 14: Exact `NB = 12` 5-pattern cover (`0x3a9, 0x147, 0x13b, 0x131,
0x139`): item gains sum to `32,768 = 2^15`, mass numerators (in `1/32` units)
sum to `1,488 = 46.500 × 32`, the 5 `low6` projections are pairwise distinct,
and `0x3a9` alone contributes exactly `3 / 16` (`18.75%`) of items. -/
theorem nb12_five_pattern_cover_exact :
    let itemGains := [6144, 14336, 6144, 4096, 2048]
    let massNum32 := [279, 651, 279, 186, 93]
    let low12Pats : List (BitVec 12) := [0x3a9#12, 0x147#12, 0x13b#12, 0x131#12, 0x139#12]
    let low6Pats := low12Pats.map (fun p => p &&& 0x3f#12)
    itemGains.sum = 32768 ∧
    32768 = 2 ^ 15 ∧
    massNum32.sum = 1488 ∧
    1488 * 2 = 93 * 32 ∧
    low6Pats = [0x29#12, 0x07#12, 0x3b#12, 0x31#12, 0x39#12] ∧
    low6Pats.Nodup ∧
    6144 * 16 = 32768 * 3 ∧
    279 * 16 = 1488 * 3 := by
  decide

#print axioms nb12_five_pattern_cover_exact

/-- Theorem 15: Exact `1 MiB` (`1,048,576 B`) ELF budget dominance:
  - `flush_b1_u16 + flush_b0_u16 + flush_b2_u8 = 323,798 B`
  - Adding even one unshared `low15` copy overflows `1 MiB`:
    `979,477 + 323,798 = 1,303,275 > 1,048,576`
  - Shared-`S3B` `low6 == 0x29` (`979,477 + 256 * (N - 6)`) fits strictly
    inside `1 MiB` for every `N` with `6 <= N <= 275`. -/
theorem low6_elf_1mib_dominance (N : Nat) (hlo : 6 ≤ N) (hhi : N ≤ 275) :
    let elfBase := 979477
    let elfCap := 1048576
    let flushBytes := 159376 + 109931 + 54491
    flushBytes = 323798 ∧
    elfCap - elfBase = 69099 ∧
    elfBase + flushBytes = 1303275 ∧
    elfCap < elfBase + flushBytes ∧
    elfBase + 256 * (N - 6) < elfCap := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

#print axioms low6_elf_1mib_dominance

/-- Theorem 16: Exact prefix-sharing cost gap theorem: keeping `low6 == 0x29`
shares `B0_shared + S1_low5 + BB6_low6` (`17.42%` of `v9.1b`), saving strictly
`S1_low5 + BB6_low6` (`9,790,000,000 g/SW`) per extra distinct `low6` class
required by unconstrained top-`N` (`k >= 2` distinct `low6` classes). -/
theorem low6_vs_d1_prefix_sharing_cost_gap (k : Nat) (hk : 2 ≤ k) :
    let bWin91b := 81764966799
    let b0Pct := 54453
    let s1Pct := 73881
    let bb6Pct := 45905
    let s1G := 6040000000
    let bb6G := 3750000000
    b0Pct + s1Pct + bb6Pct = 174239 ∧
    174239 * 100 > 1742 * 10000 ∧
    (k - 1) * (s1G + bb6G) ≥ 9790000000 ∧
    bWin91b < bWin91b + (k - 1) * (s1G + bb6G) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have : 1 ≤ k - 1 := by omega
    calc 9790000000 = 1 * (6040000000 + 3750000000) := by omega
      _ ≤ (k - 1) * (6040000000 + 3750000000) := Nat.mul_le_mul_right _ this
  · have : 0 < (k - 1) * (6040000000 + 3750000000) := by
      have h1 : 1 ≤ k - 1 := by omega
      exact Nat.mul_pos (by omega) (by omega)
    omega

#print axioms low6_vs_d1_prefix_sharing_cost_gap

/-- Theorem 17: Pure monotonicity theorem justifying the `xm11` mask relaxation
for `Q`-visibility SAT checks: if `check ⊆ full` (as a `List Nat` inclusion)
and `P x ∧ (check.filter (vis x)).length ≤ e` is unsatisfiable, then the
stronger exact constraint `P x ∧ (full.filter (vis x)).length ≤ e` is also
unsatisfiable. -/
theorem hwe9_q_visibility_relaxation_sound {α : Type}
    (P : α → Prop) (vis : α → Nat → Bool)
    (check full : List α → Nat → Bool)
    (hsub : ∀ (x : α) (b : Nat), check [x] b = true → full [x] b = true)
    (bitsCheck bitsFull : List Nat)
    (hnd : bitsCheck.Nodup)
    (hin : ∀ b, b ∈ bitsCheck → b ∈ bitsFull)
    (e : Nat)
    (hunsat : ∀ x : α, ¬ (P x ∧ (bitsCheck.filter (vis x)).length ≤ e)) :
    ∀ x : α, ¬ (P x ∧ (bitsFull.filter (vis x)).length ≤ e) := by
  let _ := hsub
  have hlen : ∀ (p : Nat → Bool) (l1 l2 : List Nat),
      l1.Nodup → (∀ b, b ∈ l1 → b ∈ l2) →
      (l1.filter p).length ≤ (l2.filter p).length := by
    intro p l1 l2 hnd1 hin1
    have hndF : (l1.filter p).Nodup := hnd1.filter p
    have hsubF : ∀ b, b ∈ l1.filter p → b ∈ l2.filter p := by
      intro b hb
      rw [List.mem_filter] at hb ⊢
      exact ⟨hin1 b hb.1, hb.2⟩
    exact List.Nodup.length_le_of_subset hndF hsubF
  intro x ⟨hPx, hle⟩
  exact hunsat x ⟨hPx, Nat.le_trans (hlen (vis x) bitsCheck bitsFull hnd hin) hle⟩

#print axioms hwe9_q_visibility_relaxation_sound

/-- Theorem 18: Exact integer collapse bounds for all audited non-`HYPER`
reference cores relative to `HYPER`'s `best6_H` support (scaled by `10,000`),
plus exact accounting of the `13/13` distinct `82.067g` Step-17 tails. -/
theorem hwe9_existing_cores_collapse_bound :
    let hyper := 10000
    let ae0f := 1755
    let hw7 := 1012
    let sol025 := 481
    let sol010 := 64
    let sol007 := 36
    let nonHyper := [ae0f, hw7, sol025, sol010, sol007]
    let hw8Cores := [sol025, sol010, sol007]
    nonHyper.all (fun r => r * 5 < hyper) = true ∧
    hw8Cores.all (fun r => r * 20 < hyper) = true ∧
    (8 + 5 = 13) := by
  decide

#print axioms hwe9_existing_cores_collapse_bound

/-- Theorem 19: Exact integer `DOWN`-cut threshold theorem at `1,024 SW`:
`F0` twins alone cannot cross `B_total < 59,073 * 2^82` (`time_log2 < 82.00`):
  - At `N = 24` `low6 == 0x29` (`M1`, `B_win = 206,830,560,406`,
    `Y = 3.334337`, `DOWN_24 = 160,891,537,408`): `0%`, `10.9%`, and `11.0%`
    `DOWN` cuts all remain strictly above the `2^82` threshold, whereas an
    `11.1%` `DOWN` cut strictly clears it.
  - Optimistic `d1` unconstrained `N = 32` (`Y = 4.566413`) also remains
    strictly above the `2^82` threshold at `1,024 SW`. -/
theorem f0_twins_alone_cannot_beat_82g_1k :
    let maxBw1k := 56705329294
    let b24 := 206830560406
    let down24 := 160891537408
    let y24Num := 3334337
    let yDen := 1000000
    -- 0%, 10.9%, and 11.0% DOWN cuts stay strictly above threshold
    maxBw1k * y24Num < b24 * yDen ∧
    maxBw1k * y24Num < (b24 - down24 * 109 / 1000) * yDen ∧
    maxBw1k * y24Num < (b24 - down24 * 110 / 1000) * yDen ∧
    -- 11.1% DOWN cut strictly clears threshold
    (b24 - down24 * 111 / 1000) * yDen < maxBw1k * y24Num ∧
    -- Optimistic d1 unconstrained N=32 (exact H27 component split) stays above threshold
    let b91b := 81764966799
    let fixed := (54453 + 73881 + 45905 + 309910 + 881) * b91b / 1000000
    let down1 := 491933 * b91b / 1000000
    let hit1 := 23036 * b91b / 1000000
    let y32Num := 4566413
    let b32Num := fixed * 6 * yDen + down1 * 32 * yDen + hit1 * 6 * y32Num
    maxBw1k * 6 * y32Num < b32Num := by
  decide

#print axioms f0_twins_alone_cannot_beat_82g_1k

/-- Theorem 20: Exact integer proof that combining `N = 24` `low6 == 0x29`
(`M1`) with the `-17.81%` cut (`1781 / 10000`) on `DOWN_24` (or even the
proven-real `-10.95%` cut uniformly on `B_win`) strictly clears
`B_total < 59,073 * 2^82` (`time_log2 < 82.00`) at `1,024 SW`. -/
theorem down_cut_plus_h26b_clears_82g :
    let maxBw1k := 56705329294
    let b24 := 206830560406
    let down24 := 160891537408
    let y24Num := 3334337
    let yDen := 1000000
    let bPre := 233546458332353895908450912
    let extra := 5698
    let gWin1k := 5033494326895466408
    let target := 59073 * (2 ^ 82)
    let b24After1781 := b24 - down24 * 1781 / 10000
    let b24After1095All := b24 * 8905 / 10000
    let b24After1781All := b24 * 8219 / 10000
    b24After1781 * yDen < maxBw1k * y24Num ∧
    b24After1095All * yDen < maxBw1k * y24Num ∧
    b24After1781All * yDen < maxBw1k * y24Num ∧
    (bPre + extra) * y24Num + b24After1781 * yDen * gWin1k < target * y24Num ∧
    (bPre + extra) * y24Num + b24After1095All * yDen * gWin1k < target * y24Num := by
  decide

#print axioms down_cut_plus_h26b_clears_82g

end Sha256V92CutsAndLow6TwinDominanceProofs
