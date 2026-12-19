/-!
# Sha256MultisensoryLaws

Pure-kernel Lean 4 (core only: no module imports, no `Mathlib`) for the exact, provable statements in
Neon's "Multi-Sensory SHA-256 Discovery Lab" (lenses 3-5; CH18-V5 neutral-bit lemma builds on Dariia Porechna `@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`).
Only core `BitVec` lemmas, `omega`, `grind`, `simp`, `rcases`, and kernel evaluation (`decide +kernel`, `rfl`) are used.
No placeholder proofs, no SAT-solver or compiled-evaluator reflection, no added assumptions: every theorem's
`#print axioms` answer is a subset of `{propext, Classical.choice, Quot.sound}` (checked by `verify_lean.py` and `leanchecker`).

**Prelude** (copied from the v8.1 module `Sha256R39B31V81E8Super2Proofs`): the exact FIPS-180-4 round function
`step`, the message schedule `schedAt` and the compression function on `BitVec 32`, with the positive control
`sha256_abc_anchor` (the formal compression function reproduces the SHA-256 digest of `"abc"`).  Every later
statement is about *these* operators, so none of it is a statement about a toy model.

**Part 1 -- monochromatic `sigma1` self-focusing for all nine low bits `b in {0..8}`, and the dark fringe.**
* `add_unit_false`, `add_unit_true`, `carry_chain1`, `carry_chain3`, `carry_blk`, `blk_flip`: the carry-focusing
  identity `y + 2^k = y xor (2^(k+L+1) - 2^k)` when the `L` bits above `k` are 1 and the next one is 0
  (L = 1 on the input, L = 3 on the output of `sigma1`).
* `sigma1_unit_single`, `sigma1_unit_pair`: for `b <= 8` the XOR image of the carry pair `{b, b+1}` under `sigma1`
  is the four-bit block `{b+13, .., b+16}` (the shift `>> 10` cannot see bits `b, b+1 <= 9`); the single bit `b`
  goes to the two beams `{b+13, b+15}` (`xor_linear_two_beam` for `b = 5`).
* `sigma1_focus_pos` / `sigma1_focus_neg` (and the wrappers `sigma1_focus_pos_of` / `sigma1_focus_neg_of` on the
  predicates `FocusPos` / `FocusNeg`): if `W[b] = 1`, `W[b+1] = 0` and the four output bits `sigma1(W)[b+13 .. b+16]`
  are `1,1,1,0` (resp. `0,0,0,1`) then `sigma1(W + 2^b) = sigma1(W) +- 2^(b+13)`: a *single* power of two.  The
  statements are universal in `W : BitVec 32`; `sigma1_focus_xor_block` is the underlying XOR statement.
* eighteen explicit witnesses (both signs, all nine `b`: `witnesses_in_class`, `witness_pos_all`, `witness_neg_all`).
* Dark fringe in the real schedule: `sched18_eq`, `dark_fringe_general` (universal: `W16 += 2^b`, `W11 -= 2^(b+13)`
  leave `W18` untouched when `W16` is in the focus class), the concrete pair `dark_fringe_pair`
  (`W16 = 0xcf8b11b6`, `W11 = 0x12345678`, `b = 5`) and its sixteen-word-block form `dark_fringe_block`
  (`darkBlock`, `darkBlockR`); `xor_linear_leak` records that the XOR-linearised model of the same pair does NOT
  cancel.  `neon_witness_W16` states that Neon's `W16` lies in the focus class for `b = 5`.
* The exact probability (`1/32` in total, `1/64` per sign) is *not* a kernel statement (it is a count over `2^32`
  words); it is computed by GF(2) rank enumeration (GF(2) rank + structural proof that no other carry length
  can give a single power of two, and none at all for `b >= 9`), cross-checked by exhaustive enumeration of all
  `2^32` words for `b = 3` and `b = 5` and by Monte Carlo for all 32 bits.

**Part 2 -- one-round self-annihilation and the four-round `Delta W = 0` carry soliton.**
* `dT1E_annihilation` (`E = 0xc1f1bffe -> E + 2`, `F = 0x200`, `G = 0x1050`) and `dT2_annihilation`
  (`A = 0x01b7ffff -> A + 1`, `B = 0x3ff80`, `C = 0`), via `dT1E_core`, `dT2_core`.
* `soliton_replay`: the replay of four real rounds from the free-start state pair `A_L = 0x01b7ffff`,
  `A_R = 0x01b80000` with zero message difference: after rounds 1, 2, 3, 4 the pair differs in **exactly one
  register** (`B`, `C`, `D`, then `E`), each time by `+1`.  `soliton_maj_locks` + `maj32_lock_ac` /
  `maj32_lock_ab` give the mechanism (`Maj` cannot see the pulse while it sits in `B` and `C`), and
  `soliton_dissolves` shows the pulse spreading again in rounds 5 and 6 (so the soliton is a four-round object).

**Part 3 -- `CH18-V5`: the neutral bits of the Step-18 predicate.**
* `R18v5` is the ten-equation form of the Step-18 predicate of `K_31-CH18-V5` (`x & 0x06121240 = 0` and
  `Sigma0(x) & 0x20040200 = 0`); its equivalence with the full FIPS predicate is Theorem 2 of
  `Sha256R39Ch18V5Breakthrough.lean` (not re-proved here; see `REPORT.md` for the exact FIPS audit, which shows
  that bit 6 of the premise is not needed by Step 18 itself but is required by Step 19).
* `R18v5_xor_of_solution`, `neutral_unit_iff`, `neutral_bits_preserve`, `neutral_mask_exact`: the single-bit toggles
  that keep the predicate for every solution are *exactly* the 19 bits of `neutralMask = 0x79a5e0bf`
  (`neutralMask_popcount`); `free_bits_not_single`, `compensated_19`, `compensated_22`, `compensated_31`: the three
  remaining free bits `{19, 22, 31}` are not single-bit neutral but are neutral together with the pivot bits
  `{10}`, `{11}`, `{8, 10, 11}`; `pivot_bits_not_neutral`: the ten pivot bits are not neutral.

**Not formalised.**  Probabilities (counts over `2^32` words), the link between these predicates and the online
cost of the Double-Claw front end, the XOR-linearised weights of the soliton states, anything about solver
behaviour, and the numerical audits in `REPORT.md`.
-/

namespace Sha256MultisensoryLaws

/-! ## Primitives -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := x.rotateRight n

def sigma0 (x : BitVec 32) : BitVec 32 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
def sigma1 (x : BitVec 32) : BitVec 32 := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)
def bigSigma0 (x : BitVec 32) : BitVec 32 := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
def bigSigma1 (x : BitVec 32) : BitVec 32 := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
def ch32 (e f g : BitVec 32) : BitVec 32 := (e &&& f) ^^^ (~~~e &&& g)
def maj32 (a b c : BitVec 32) : BitVec 32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-! ## XOR-linearity toolkit -/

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

/-- The `i`-th unit vector of `BitVec 32`. -/
def unit (i : Nat) : BitVec 32 := BitVec.twoPow 32 i

structure State8 where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
  deriving DecidableEq

theorem State8.ext_fields {s t : State8} (ha : s.a = t.a) (hb : s.b = t.b) (hc : s.c = t.c)
    (hd : s.d = t.d) (he : s.e = t.e) (hf : s.f = t.f) (hg : s.g = t.g) (hh : s.h = t.h) :
    s = t := by
  cases s; cases t
  simp_all

/-- `T1 = h + Σ1(e) + Ch(e,f,g) + K + W`. -/
def T1 (k w : BitVec 32) (s : State8) : BitVec 32 :=
  s.h + bigSigma1 s.e + ch32 s.e s.f s.g + k + w

/-- `T2 = Σ0(a) + Maj(a,b,c)`. -/
def T2 (s : State8) : BitVec 32 := bigSigma0 s.a + maj32 s.a s.b s.c

/-- One exact modular SHA-256 round. -/
def step (k w : BitVec 32) (s : State8) : State8 :=
  { a := T1 k w s + T2 s, b := s.a, c := s.b, d := s.c,
    e := s.d + T1 k w s, f := s.e, g := s.f, h := s.g }

/-- `n` rounds from state `s` with constants `K` and schedule words `W`. -/
def run (K W : Nat → BitVec 32) (s : State8) : Nat → State8
  | 0 => s
  | n+1 => step (K n) (W n) (run K W s n)

/-! ## The message schedule, and an anchor to the real SHA-256 -/

/-- The SHA-256 message-schedule recurrence (modular addition). -/
def IsSched (W : Nat → BitVec 32) : Prop :=
  ∀ t, 16 ≤ t → W t = sigma1 (W (t-2)) + W (t-7) + sigma0 (W (t-15)) + W (t-16)

/-- Sixteen message words. -/
abbrev Win16 := Fin 16 → BitVec 32

/-- The expanded message schedule `W_0, W_1, …` of sixteen words. -/
def schedAt (w : Win16) (t : Nat) : BitVec 32 :=
  if h : t < 16 then w ⟨t, h⟩ else
    sigma1 (schedAt w (t-2)) + schedAt w (t-7) + sigma0 (schedAt w (t-15)) + schedAt w (t-16)
termination_by t
decreasing_by all_goals omega

theorem schedAt_lt (w : Win16) (t : Nat) (h : t < 16) : schedAt w t = w ⟨t, h⟩ := by
  rw [schedAt, dite_eq_left h]

theorem schedAt_ge (w : Win16) (t : Nat) (h : 16 ≤ t) :
    schedAt w t = sigma1 (schedAt w (t-2)) + schedAt w (t-7) + sigma0 (schedAt w (t-15)) +
      schedAt w (t-16) := by
  rw [schedAt, dite_eq_right (by omega)]

/-- Every expansion of sixteen words is a schedule (so the hypotheses of the obstruction theorems
below are satisfiable). -/
theorem schedAt_isSched (w : Win16) : IsSched (schedAt w) := fun t ht => schedAt_ge w t ht

/-- `n` rounds only depend on the first `n` schedule words. -/
theorem run_congr (K W W' : Nat → BitVec 32) (s : State8) :
    ∀ n, (∀ i, i < n → W i = W' i) → run K W s n = run K W' s n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show step (K n) (W n) (run K W s n) = step (K n) (W' n) (run K W' s n)
    rw [h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-! ### Anchor: the one-block digest of `"abc"`

The definitions above (`sigma0`, `sigma1`, `bigSigma0`, `bigSigma1`, `ch32`, `maj32`, `step`, `run`,
`schedAt`) are the operators of the real SHA-256: the compression of the padded block `"abc"` with
the standard constants gives the standard digest `ba7816bf 8f01cfea 414140de 5dae2223 b00361a3
96177a9c b410ff61 f20015ad`. -/

/-- The 64 SHA-256 round constants. -/
def Ktab : List (BitVec 32) :=
  [
   0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32,
     0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
     0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32,
     0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
     0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32,
     0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
     0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32,
     0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
     0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32,
     0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
     0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32,
     0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
     0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32,
     0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
     0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32,
     0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32
  ]

def Kc (t : Nat) : BitVec 32 := Ktab.getD t 0#32

/-- The SHA-256 initial hash value. -/
def ivSha : State8 :=
  ⟨0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32, 0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32⟩

/-- The feed-forward addition of the chaining value. -/
def addState (s t : State8) : State8 :=
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

/-- The padded one-block message `"abc"`. -/
def abcBlock : Win16 := fun i =>
  if i.val = 0 then 0x61626380#32 else if i.val = 15 then 0x00000018#32 else 0#32

/-- The SHA-256 digest of `"abc"`. -/
def digestAbc : State8 :=
  ⟨0xba7816bf#32, 0x8f01cfea#32, 0x414140de#32, 0x5dae2223#32, 0xb00361a3#32, 0x96177a9c#32, 0xb410ff61#32, 0xf20015ad#32⟩

/-- The 64 schedule words of `"abc"` as an explicit table. -/
def Wtab : List (BitVec 32) :=
  [
   0x61626380#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
     0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
     0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
     0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000018#32,
     0x61626380#32, 0x000f0000#32, 0x7da86405#32, 0x600003c6#32,
     0x3e9d7b78#32, 0x0183fc00#32, 0x12dcbfdb#32, 0xe2e2c38e#32,
     0xc8215c1a#32, 0xb73679a2#32, 0xe5bc3909#32, 0x32663c5b#32,
     0x9d209d67#32, 0xec8726cb#32, 0x702138a4#32, 0xd3b7973b#32,
     0x93f5997f#32, 0x3b68ba73#32, 0xaff4ffc1#32, 0xf10a5c62#32,
     0x0a8b3996#32, 0x72af830a#32, 0x9409e33e#32, 0x24641522#32,
     0x9f47bf94#32, 0xf0a64f5a#32, 0x3e246a79#32, 0x27333ba3#32,
     0x0c4763f2#32, 0x840abf27#32, 0x7a290d5d#32, 0x065c43da#32,
     0xfb3e89cb#32, 0xcc7617db#32, 0xb9e66c34#32, 0xa9993667#32,
     0x84badedd#32, 0xc21462bc#32, 0x1487472c#32, 0xb20f7a99#32,
     0xef57b9cd#32, 0xebe6b238#32, 0x9fe3095e#32, 0x78bc8d4b#32,
     0xa43fcf15#32, 0x668b2ff8#32, 0xeeaba2cc#32, 0x12b1edeb#32
  ]

def Wc (t : Nat) : BitVec 32 := Wtab.getD t 0#32

theorem Wc_block : ∀ i : Fin 16, Wc i.val = abcBlock i := by decide +kernel

theorem Wc_sched : ∀ t, t < 64 → 16 ≤ t →
    Wc t = sigma1 (Wc (t-2)) + Wc (t-7) + sigma0 (Wc (t-15)) + Wc (t-16) := by
  decide +kernel

/-- The table `Wc` is the expansion of the padded block `"abc"`. -/
theorem schedAt_abc : ∀ t, t < 64 → schedAt abcBlock t = Wc t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ht
    by_cases h16 : t < 16
    · rw [schedAt_lt _ t h16]
      exact (Wc_block ⟨t, h16⟩).symm
    · rw [schedAt_ge _ t (by omega), ih (t-2) (by omega) (by omega), ih (t-7) (by omega) (by omega),
        ih (t-15) (by omega) (by omega), ih (t-16) (by omega) (by omega)]
      exact (Wc_sched t ht (by omega)).symm

/-- Positive control: the formal compression function reproduces the SHA-256 digest of `"abc"`. -/
theorem sha256_abc_anchor :
    addState ivSha (run Kc (schedAt abcBlock) ivSha 64) = digestAbc := by
  have h : run Kc (schedAt abcBlock) ivSha 64 = run Kc Wc ivSha 64 :=
    run_congr Kc _ _ ivSha 64 (fun i hi => schedAt_abc i (by omega))
  rw [h]
  decide +kernel

theorem bv_ext {x y : BitVec 32} (h : ∀ i, i < 32 → x.getLsbD i = y.getLsbD i) : x = y :=
  BitVec.eq_of_getLsbD_eq h

syntax "bvb2 " ident ident : tactic
macro_rules
  | `(tactic| bvb2 $a $b) => `(tactic| (
      apply bv_ext; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
        BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases ($a).getLsbD i <;> cases ($b).getLsbD i <;> simp))

syntax "bvb3 " ident ident ident : tactic
macro_rules
  | `(tactic| bvb3 $a $b $c) => `(tactic| (
      apply bv_ext; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
        BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases ($a).getLsbD i <;> cases ($b).getLsbD i <;> cases ($c).getLsbD i <;> simp))

theorem bigSigma1_xor (x y : BitVec 32) : bigSigma1 (x ^^^ y) = bigSigma1 x ^^^ bigSigma1 y := by
  simp only [bigSigma1, rotr_xor]
  ac_rfl

theorem bigSigma0_xor (x y : BitVec 32) : bigSigma0 (x ^^^ y) = bigSigma0 x ^^^ bigSigma0 y := by
  simp only [bigSigma0, rotr_xor]
  ac_rfl

/-- `a + b = (a ^^^ b) + 2 (a &&& b)`: the carry-save identity. -/
theorem xor_add_and (a b : BitVec 32) : (a ^^^ b) + 2#32 * (a &&& b) = a + b := by
  have h1 : (a &&& b) &&& (a &&& ~~~b) = 0#32 := by bvb2 a b
  have h2 : (a &&& b) &&& (b &&& ~~~a) = 0#32 := by bvb2 a b
  have h3 : (a &&& ~~~b) &&& (b &&& ~~~a) = 0#32 := by bvb2 a b
  have ea : a = (a &&& b) + (a &&& ~~~b) := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ h1]; bvb2 a b
  have eb : b = (a &&& b) + (b &&& ~~~a) := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ h2]; bvb2 a b
  have ex : a ^^^ b = (a &&& ~~~b) + (b &&& ~~~a) := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ h3]; bvb2 a b
  have e2 : a + b = ((a &&& b) + (a &&& ~~~b)) + ((a &&& b) + (b &&& ~~~a)) := by
    rw [← ea, ← eb]
  rw [ex, e2]
  grind

/-! ## Carry-chain focusing lemmas

`y + 2^k` flips the bits `k, .., k+L` when `y[k..k+L-1] = 1`, `y[k+L] = 0` (the carry chain of length `L`). -/

theorem unit_getLsbD_eq (n i : Nat) : (unit n).getLsbD i = (decide (n < 32) && decide (n = i)) := by
  simp [unit, BitVec.getLsbD_twoPow]

theorem and_unit_of_bit (y : BitVec 32) (i : Nat) (h : y.getLsbD i = true) : y &&& unit i = unit i := by
  apply bv_ext; intro j hj
  simp only [BitVec.getLsbD_and, unit_getLsbD_eq]
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij]

theorem two_mul_unit (i : Nat) (hi : i + 1 < 32) : 2#32 * unit i = unit (i+1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (unit i).toNat = 2^i := by
    simp only [unit, BitVec.toNat_twoPow]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : (unit (i+1)).toNat = 2^(i+1) := by
    simp only [unit, BitVec.toNat_twoPow]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [BitVec.toNat_mul, h1, h2]
  have h3 : 2^(i+1) = 2 * 2^i := by rw [Nat.pow_succ]; omega
  have h4 : 2^(i+1) < 2^32 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [BitVec.toNat_ofNat]
  omega

theorem add_unit_false (y : BitVec 32) (i : Nat) (h : y.getLsbD i = false) :
    y + unit i = y ^^^ unit i := by
  have hand : y &&& unit i = 0#32 := by
    apply bv_ext; intro j hj
    simp only [BitVec.getLsbD_and, unit_getLsbD_eq, BitVec.getLsbD_zero]
    by_cases hij : i = j
    · subst hij; simp [h]
    · simp [hij]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply bv_ext; intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, unit_getLsbD_eq]
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij]

theorem add_unit_true (y : BitVec 32) (i : Nat) (hi : i + 1 < 32) (h : y.getLsbD i = true) :
    y + unit i = (y ^^^ unit i) + unit (i+1) := by
  have e := xor_add_and y (unit i)
  rw [and_unit_of_bit y i h, two_mul_unit i hi] at e
  exact e.symm

theorem carry_chain1 (y : BitVec 32) (k : Nat) (hk : k + 1 < 32)
    (h0 : y.getLsbD k = true) (h1 : y.getLsbD (k+1) = false) :
    y + unit k = y ^^^ (unit k ^^^ unit (k+1)) := by
  have h1' : (y ^^^ unit k).getLsbD (k+1) = false := by
    simp [BitVec.getLsbD_xor, unit_getLsbD_eq, h1]
  rw [add_unit_true y k hk h0, add_unit_false _ _ h1']
  ac_rfl

theorem carry_chain3 (y : BitVec 32) (k : Nat) (hk : k + 3 < 32)
    (h0 : y.getLsbD k = true) (h1 : y.getLsbD (k+1) = true) (h2 : y.getLsbD (k+2) = true)
    (h3 : y.getLsbD (k+3) = false) :
    y + unit k = y ^^^ (unit k ^^^ unit (k+1) ^^^ unit (k+2) ^^^ unit (k+3)) := by
  have g1 : (y ^^^ unit k).getLsbD (k+1) = true := by
    simp [BitVec.getLsbD_xor, unit_getLsbD_eq, h1]
  have g2 : ((y ^^^ unit k) ^^^ unit (k+1)).getLsbD (k+2) = true := by
    simp [BitVec.getLsbD_xor, unit_getLsbD_eq, h2]
  have g3 : (((y ^^^ unit k) ^^^ unit (k+1)) ^^^ unit (k+2)).getLsbD (k+3) = false := by
    simp [BitVec.getLsbD_xor, unit_getLsbD_eq, h3]
  rw [add_unit_true y k (by omega) h0, add_unit_true _ (k+1) (by omega) g1,
      add_unit_true _ (k+2) (by omega) g2, add_unit_false _ (k+3) g3]
  ac_rfl

/-- The four-bit block `{k, k+1, k+2, k+3}`: the XOR-pattern of a carry chain of length three starting at `k`. -/
def blk (k : Nat) : BitVec 32 := unit k ^^^ unit (k+1) ^^^ unit (k+2) ^^^ unit (k+3)

/-- Carry-focusing identity (length three): if `y[k..k+2] = 1` and `y[k+3] = 0` then adding `2^k` flips exactly the
four bits `k..k+3`. -/
theorem carry_blk (y : BitVec 32) (k : Nat) (hk : k + 3 < 32)
    (h0 : y.getLsbD k = true) (h1 : y.getLsbD (k+1) = true) (h2 : y.getLsbD (k+2) = true)
    (h3 : y.getLsbD (k+3) = false) : y + unit k = y ^^^ blk k :=
  carry_chain3 y k hk h0 h1 h2 h3

/-- XOR with the block complements exactly the four bits `k, .., k+3`. -/
theorem blk_flip (x : BitVec 32) (k i : Nat) (hk : k + 3 < 32) (hi : i < 4) :
    (x ^^^ blk k).getLsbD (k + i) = !(x.getLsbD (k + i)) := by
  have hk0 : k < 32 := by omega
  have hk1 : k + 1 < 32 := by omega
  have hk2 : k + 2 < 32 := by omega
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (simp only [blk, BitVec.getLsbD_xor, unit_getLsbD_eq]; simp [hk0, hk1, hk2, hk])

/-! ## Part 1 -- monochromatic `sigma1` self-focusing, all nine low bits `b ∈ {0..8}`

`sigma1 x = ROTR17 x ⊕ ROTR19 x ⊕ SHR10 x`.  For `b ≤ 8` the bits `b`, `b+1 ≤ 9` do not reach `SHR10`, so
`sigma1 (2^b) = 2^(b+13) ⊕ 2^(b+15)` (two beams, with a hole at `b+14`), whereas the carry pair
`2^b ⊕ 2^(b+1)` (a length-one carry chain) goes to the *contiguous* block `{b+13, .., b+16}`, which is exactly the XOR
pattern of a length-three carry chain starting at `b+13`.  So when the output bits are right, the modular
difference of `sigma1` collapses from a two-beam pattern to one power of two. -/

theorem sigma1_unit_single (b : Nat) (hb : b ≤ 8) :
    sigma1 (unit b) = unit (b+13) ^^^ unit (b+15) := by
  have key : ∀ c : Fin 9, sigma1 (unit c.val) = unit (c.val+13) ^^^ unit (c.val+15) := by decide +kernel
  exact key ⟨b, by omega⟩

theorem sigma1_unit_pair (b : Nat) (hb : b ≤ 8) :
    sigma1 (unit b ^^^ unit (b+1)) = blk (b+13) := by
  have key : ∀ c : Fin 9, sigma1 (unit c.val ^^^ unit (c.val+1)) = blk (c.val+13) := by decide +kernel
  exact key ⟨b, by omega⟩

/-- Input side: if `W[b] = 1`, `W[b+1] = 0`, the sum `W + 2^b` flips the bits `b, b+1`; the XOR-difference of
`sigma1` is the four-bit block. -/
theorem sigma1_add_unit_xor (W : BitVec 32) (b : Nat) (hb : b ≤ 8)
    (h0 : W.getLsbD b = true) (h1 : W.getLsbD (b+1) = false) :
    sigma1 (W + unit b) = sigma1 W ^^^ blk (b+13) := by
  rw [carry_chain1 W b (by omega) h0 h1, sigma1_xor, sigma1_unit_pair b hb]

/-- **Self-focusing, positive sign.**  If additionally `sigma1(W)[b+13..b+15] = 1` and `sigma1(W)[b+16] = 0`, the
output carry chain absorbs the block: `sigma1 (W + 2^b) = sigma1 W + 2^(b+13)`, a single power of two. -/
theorem sigma1_focus_pos (W : BitVec 32) (b : Nat) (hb : b ≤ 8)
    (h0 : W.getLsbD b = true) (h1 : W.getLsbD (b+1) = false)
    (g0 : (sigma1 W).getLsbD (b+13) = true) (g1 : (sigma1 W).getLsbD (b+14) = true)
    (g2 : (sigma1 W).getLsbD (b+15) = true) (g3 : (sigma1 W).getLsbD (b+16) = false) :
    sigma1 (W + unit b) = sigma1 W + unit (b+13) := by
  rw [sigma1_add_unit_xor W b hb h0 h1]
  exact (carry_blk (sigma1 W) (b+13) (by omega) g0 g1 g2 g3).symm

/-- **Self-focusing, negative sign.**  If `sigma1(W)[b+13..b+15] = 0` and `sigma1(W)[b+16] = 1` then
`sigma1 (W + 2^b) = sigma1 W - 2^(b+13)`. -/
theorem sigma1_focus_neg (W : BitVec 32) (b : Nat) (hb : b ≤ 8)
    (h0 : W.getLsbD b = true) (h1 : W.getLsbD (b+1) = false)
    (g0 : (sigma1 W).getLsbD (b+13) = false) (g1 : (sigma1 W).getLsbD (b+14) = false)
    (g2 : (sigma1 W).getLsbD (b+15) = false) (g3 : (sigma1 W).getLsbD (b+16) = true) :
    sigma1 (W + unit b) = sigma1 W - unit (b+13) := by
  have hx := sigma1_add_unit_xor W b hb h0 h1
  have z0 : (sigma1 (W + unit b)).getLsbD (b+13) = true := by
    rw [hx]; have := blk_flip (sigma1 W) (b+13) 0 (by omega) (by omega); simpa [g0] using this
  have z1 : (sigma1 (W + unit b)).getLsbD (b+13+1) = true := by
    rw [hx]; have := blk_flip (sigma1 W) (b+13) 1 (by omega) (by omega); simpa [← Nat.add_assoc, g1] using this
  have z2 : (sigma1 (W + unit b)).getLsbD (b+13+2) = true := by
    rw [hx]; have := blk_flip (sigma1 W) (b+13) 2 (by omega) (by omega); simpa [← Nat.add_assoc, g2] using this
  have z3 : (sigma1 (W + unit b)).getLsbD (b+13+3) = false := by
    rw [hx]; have := blk_flip (sigma1 W) (b+13) 3 (by omega) (by omega); simpa [← Nat.add_assoc, g3] using this
  have hc := carry_blk (sigma1 (W + unit b)) (b+13) (by omega) z0 z1 z2 z3
  have hsum : sigma1 (W + unit b) + unit (b+13) = sigma1 W := by
    rw [hc, hx, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  exact BitVec.eq_sub_iff_add_eq.mpr hsum

/-- The six affine conditions of the positive focus class on a word `W` and a bit `b`:
`W[b] = 1`, `W[b+1] = 0`, and `sigma1(W)[b+13..b+16] = 1,1,1,0`. -/
def FocusPos (W : BitVec 32) (b : Nat) : Prop :=
  W.getLsbD b = true ∧ W.getLsbD (b+1) = false ∧ (sigma1 W).getLsbD (b+13) = true ∧
  (sigma1 W).getLsbD (b+14) = true ∧ (sigma1 W).getLsbD (b+15) = true ∧ (sigma1 W).getLsbD (b+16) = false

/-- The negative focus class: `W[b] = 1`, `W[b+1] = 0`, and `sigma1(W)[b+13..b+16] = 0,0,0,1`. -/
def FocusNeg (W : BitVec 32) (b : Nat) : Prop :=
  W.getLsbD b = true ∧ W.getLsbD (b+1) = false ∧ (sigma1 W).getLsbD (b+13) = false ∧
  (sigma1 W).getLsbD (b+14) = false ∧ (sigma1 W).getLsbD (b+15) = false ∧ (sigma1 W).getLsbD (b+16) = true

instance (W : BitVec 32) (b : Nat) : Decidable (FocusPos W b) := by unfold FocusPos; infer_instance
instance (W : BitVec 32) (b : Nat) : Decidable (FocusNeg W b) := by unfold FocusNeg; infer_instance

theorem sigma1_focus_pos_of (W : BitVec 32) (b : Nat) (hb : b ≤ 8) (h : FocusPos W b) :
    sigma1 (W + unit b) = sigma1 W + unit (b+13) := by
  obtain ⟨h0, h1, g0, g1, g2, g3⟩ := h
  exact sigma1_focus_pos W b hb h0 h1 g0 g1 g2 g3

theorem sigma1_focus_neg_of (W : BitVec 32) (b : Nat) (hb : b ≤ 8) (h : FocusNeg W b) :
    sigma1 (W + unit b) = sigma1 W - unit (b+13) := by
  obtain ⟨h0, h1, g0, g1, g2, g3⟩ := h
  exact sigma1_focus_neg W b hb h0 h1 g0 g1 g2 g3

/-- Contrast with the XOR model: in the focus class the XOR-difference of the two `sigma1` outputs has four bits
(the whole block), the modular difference has exactly one. -/
theorem sigma1_focus_xor_block (W : BitVec 32) (b : Nat) (hb : b ≤ 8)
    (h0 : W.getLsbD b = true) (h1 : W.getLsbD (b+1) = false) :
    sigma1 (W + unit b) ^^^ sigma1 W = blk (b+13) := by
  rw [sigma1_add_unit_xor W b hb h0 h1, BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-! ### Explicit witnesses, both signs, all nine bits

`witPos[b]` (resp. `witNeg[b]`) satisfies the positive (resp. negative) focus class for the bit `b`
(found by random search, `code/sigma1_focus_exact.py`; the class has density `2^-6` per sign). -/

def witPos : List (BitVec 32) :=
  [0xb24213b5#32, 0x30dcbcc3#32, 0x1c2b8df4#32, 0xe50858cf#32, 0xd93f4f94#32,
   0x8eb6ed30#32, 0xaa22297c#32, 0xe1b2b0b8#32, 0xfa5871e9#32]

def witNeg : List (BitVec 32) :=
  [0xfb7e9639#32, 0x84f70412#32, 0x557b6fd7#32, 0xacfc61ad#32, 0xe1564216#32,
   0xd30a0826#32, 0x7f9f4766#32, 0xbaa086e1#32, 0xfc691d0b#32]

/-- Non-vacuity: every witness is in its focus class. -/
theorem witnesses_in_class :
    ∀ b : Fin 9, FocusPos (witPos.getD b.val 0#32) b.val ∧ FocusNeg (witNeg.getD b.val 0#32) b.val := by
  decide +kernel

/-- The nine positive witnesses: `sigma1 (W + 2^b) = sigma1 W + 2^(b+13)` (checked by direct evaluation). -/
theorem witness_pos_all : ∀ b : Fin 9,
    sigma1 (witPos.getD b.val 0#32 + unit b.val) = sigma1 (witPos.getD b.val 0#32) + unit (b.val + 13) := by
  decide +kernel

/-- The nine negative witnesses: `sigma1 (W + 2^b) = sigma1 W - 2^(b+13)` (checked by direct evaluation). -/
theorem witness_neg_all : ∀ b : Fin 9,
    sigma1 (witNeg.getD b.val 0#32 + unit b.val) = sigma1 (witNeg.getD b.val 0#32) - unit (b.val + 13) := by
  decide +kernel

/-- Neon's dark-fringe witness word, `b = 5`: `sigma1 (W16 + 2^5) = sigma1 W16 + 2^18`. -/
theorem neon_witness_W16 :
    FocusPos 0xcf8b11b6#32 5 ∧ sigma1 (0xcf8b11b6#32 + unit 5) = sigma1 0xcf8b11b6#32 + 0x00040000#32 := by
  decide +kernel

/-- An XOR-linear model reads `+2^5` as the XOR pulse `2^5` and predicts the two-beam image `2^18 ⊕ 2^20`. -/
theorem xor_linear_two_beam : sigma1 (unit 5) = unit 18 ^^^ unit 20 := by decide +kernel

/-! ### The dark fringe in the real message schedule

`W18 = sigma1 W16 + W11 + sigma0 W3 + W2`.  Moving `W16` by `+2^b` and `W11` by `-2^(b+13)` leaves `W18`
untouched exactly when `W16` is in the focus class (so the pair costs `6` bits of conditions on `W16`, not the
two-beam cost). -/

theorem sched18_eq (W : Nat → BitVec 32) (h : IsSched W) :
    W 18 = sigma1 (W 16) + W 11 + sigma0 (W 3) + W 2 := by
  have h18 := h 18 (by omega)
  simpa using h18

theorem dark_fringe_general (W W' : Nat → BitVec 32) (h : IsSched W) (h' : IsSched W')
    (b : Nat) (hb : b ≤ 8) (hc : FocusPos (W 16) b)
    (e16 : W' 16 = W 16 + unit b) (e11 : W' 11 = W 11 - unit (b+13))
    (e3 : W' 3 = W 3) (e2 : W' 2 = W 2) : W' 18 = W 18 := by
  rw [sched18_eq W' h', sched18_eq W h, e16, e11, e3, e2, sigma1_focus_pos_of (W 16) b hb hc]
  grind

/-- Concrete two-word instance: the pair `(W16, W11)` of Neon's lab gives `dW18 = 0`. -/
theorem dark_fringe_pair :
    sigma1 (0xcf8b11b6#32 + unit 5) + (0x12345678#32 - unit 18) = sigma1 0xcf8b11b6#32 + 0x12345678#32 := by
  decide +kernel

/-! ### The dark fringe on a full sixteen-word block (real schedule recursion) -/

/-- A block carrying the witness: `W0 = 0xcf8b11b6` (so `W16 = W0` when `W1 = W9 = W14 = 0`), `W11 = 0x12345678`. -/
def darkBlock : Win16 := fun i =>
  if i.val = 0 then 0xcf8b11b6#32 else if i.val = 11 then 0x12345678#32 else 0#32

/-- The same block after `W0 += 2^5` and `W11 -= 2^18`. -/
def darkBlockR : Win16 := fun i =>
  if i.val = 0 then 0xcf8b11b6#32 + unit 5 else if i.val = 11 then 0x12345678#32 - unit 18 else 0#32

theorem schedAt16 (w : Win16) : schedAt w 16 =
    sigma1 (w ⟨14, by omega⟩) + w ⟨9, by omega⟩ + sigma0 (w ⟨1, by omega⟩) + w ⟨0, by omega⟩ := by
  rw [schedAt_ge w 16 (by omega), show 16 - 2 = 14 from rfl, show 16 - 7 = 9 from rfl,
    show 16 - 15 = 1 from rfl, show 16 - 16 = 0 from rfl, schedAt_lt w 14 (by omega),
    schedAt_lt w 9 (by omega), schedAt_lt w 1 (by omega), schedAt_lt w 0 (by omega)]

theorem darkBlock_W16 : schedAt darkBlock 16 = 0xcf8b11b6#32 := by
  rw [schedAt16]; decide +kernel

theorem darkBlockR_W16 : schedAt darkBlockR 16 = 0xcf8b11b6#32 + unit 5 := by
  rw [schedAt16]; decide +kernel

/-- **Dark fringe in the real schedule.**  Changing `W0` by `+2^5` (so `W16` moves by `+2^5`, the pair is in the
focus class) and `W11` by `-2^18` leaves `W18` exactly unchanged. -/
theorem dark_fringe_block : schedAt darkBlockR 18 = schedAt darkBlock 18 := by
  refine dark_fringe_general (schedAt darkBlock) (schedAt darkBlockR) (schedAt_isSched _)
    (schedAt_isSched _) 5 (by omega) ?_ ?_ ?_ ?_ ?_
  · rw [darkBlock_W16]; decide +kernel
  · rw [darkBlock_W16, darkBlockR_W16]
  · rw [schedAt_lt _ 11 (by decide), schedAt_lt _ 11 (by decide)]; rfl
  · rw [schedAt_lt _ 3 (by decide), schedAt_lt _ 3 (by decide)]; rfl
  · rw [schedAt_lt _ 2 (by decide), schedAt_lt _ 2 (by decide)]; rfl

/-- The XOR-linear reading of the same single-bit pair leaks `2^20 = 0x00100000` into `W18`. -/
theorem xor_linear_leak : sigma1 (unit 5) ^^^ unit 18 = 0x00100000#32 := by decide +kernel

/-! ## Part 2 -- one-round self-annihilation and the four-round `Delta W = 0` carry soliton

All statements are about the real round function `step` of the prelude (modular `+`, `Sigma`, `Ch`, `Maj`). -/

/-- If `a = c` the register `b` is invisible to `Maj`. -/
theorem maj32_lock_ac (a b b' : BitVec 32) : maj32 a b a = maj32 a b' a := by
  have h : ∀ y : BitVec 32, maj32 a y a = a := by
    intro y; unfold maj32; bvb2 a y
  rw [h b, h b']

/-- If `a = b` the register `c` is invisible to `Maj`. -/
theorem maj32_lock_ab (a c c' : BitVec 32) : maj32 a a c = maj32 a a c' := by
  have h : ∀ y : BitVec 32, maj32 a a y = a := by
    intro y; unfold maj32; bvb2 a y
  rw [h c, h c']

/-- 1-bit intra-round self-annihilation in `T1`: a `+2` on the `e` register is invisible to
`Sigma1 e + Ch(e,f,g)` for `e = 0xc1f1bffe`, `f = 0x200`, `g = 0x1050` (for every other register and every `k`, `w`). -/
theorem dT1E_core :
    bigSigma1 (0xc1f1bffe#32 + 2#32) + ch32 (0xc1f1bffe#32 + 2#32) 0x200#32 0x1050#32 =
      bigSigma1 0xc1f1bffe#32 + ch32 0xc1f1bffe#32 0x200#32 0x1050#32 := by
  decide +kernel

theorem dT1E_annihilation (a b c d h k w : BitVec 32) :
    T1 k w ⟨a, b, c, d, 0xc1f1bffe#32 + 2#32, 0x200#32, 0x1050#32, h⟩ =
      T1 k w ⟨a, b, c, d, 0xc1f1bffe#32, 0x200#32, 0x1050#32, h⟩ := by
  have core := dT1E_core
  unfold T1
  simp only
  grind

/-- 1-bit intra-round self-annihilation in `T2`: a `+1` on the `a` register is invisible to
`Sigma0 a + Maj(a,b,c)` for `a = 0x01b7ffff`, `b = 0x3ff80`, `c = 0`. -/
theorem dT2_core :
    bigSigma0 (0x01b7ffff#32 + 1#32) + maj32 (0x01b7ffff#32 + 1#32) 0x3ff80#32 0#32 =
      bigSigma0 0x01b7ffff#32 + maj32 0x01b7ffff#32 0x3ff80#32 0#32 := by
  decide +kernel

theorem dT2_annihilation (d e f g h : BitVec 32) :
    T2 ⟨0x01b7ffff#32 + 1#32, 0x3ff80#32, 0#32, d, e, f, g, h⟩ = T2 ⟨0x01b7ffff#32, 0x3ff80#32, 0#32, d, e, f, g, h⟩ := by
  exact dT2_core

/-- The free-start state pair of the soliton: they differ only in `A` (`+1`). -/
def solL : State8 :=
  ⟨0x01b7ffff#32, 0x0003ff80#32, 0#32, 0x12345678#32, 0x9abcdef0#32, 0x0fedcba9#32, 0x87654321#32, 0x55aa55aa#32⟩

def solR : State8 := { solL with a := 0x01b80000#32 }

/-- Message words `W0 .. W5`; the same for both members of the pair (`Delta W = 0`).  `W0`, `W1` were solved so
that `a_1 = c_1` and `a_2 = b_2` (the two `Maj`-locks). -/
def solWtab : List (BitVec 32) :=
  [0x355cc42a#32, 0xc911a325#32, 0x13579bdf#32, 0x2468ace0#32, 0x11223344#32, 0x55667788#32]

def solW (t : Nat) : BitVec 32 := solWtab.getD t 0#32

/-- Register-wise modular difference `t - s`. -/
def modDiff (s t : State8) : State8 :=
  ⟨t.a - s.a, t.b - s.b, t.c - s.c, t.d - s.d, t.e - s.e, t.f - s.f, t.g - s.g, t.h - s.h⟩

/-- The modular difference of the pair after `r` rounds. -/
def solDiff (r : Nat) : State8 := modDiff (run Kc solW solL r) (run Kc solW solR r)

theorem solDiff_0 : solDiff 0 = ⟨1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ := by decide +kernel

/-- **The four-round carry soliton (real FIPS-180-4 rounds, `Delta W = 0`).**  Round after round the *only*
register in which the two states differ is `B`, then `C`, then `D`, then `E`, each time by exactly `+1`. -/
theorem soliton_replay :
    solDiff 1 = ⟨0#32, 1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ ∧
    solDiff 2 = ⟨0#32, 0#32, 1#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ ∧
    solDiff 3 = ⟨0#32, 0#32, 0#32, 1#32, 0#32, 0#32, 0#32, 0#32⟩ ∧
    solDiff 4 = ⟨0#32, 0#32, 0#32, 0#32, 1#32, 0#32, 0#32, 0#32⟩ := by
  decide +kernel

/-- The mechanism: `W0`, `W1` force `a_1 = c_1` and `a_2 = b_2`, so `Maj` cannot see the soliton while it sits in
`B` and `C` (`maj32_lock_ac`, `maj32_lock_ab`). -/
theorem soliton_maj_locks :
    (run Kc solW solL 1).a = (run Kc solW solL 1).c ∧ (run Kc solW solR 1).a = (run Kc solW solR 1).c ∧
    (run Kc solW solL 2).a = (run Kc solW solL 2).b ∧ (run Kc solW solR 2).a = (run Kc solW solR 2).b := by
  decide +kernel

/-- The soliton is not a long-range object: with the free message words `W4`, `W5` the difference leaves the `+1`
pulse in `E` and spreads over `A, E, F` in round 5 and over `A, B, E, F, G` in round 6. -/
theorem soliton_dissolves :
    solDiff 5 = ⟨0x03e00080#32, 0#32, 0#32, 0#32, 0x03e00080#32, 1#32, 0#32, 0#32⟩ ∧
    solDiff 6 = ⟨0xa6dd22ec#32, 0x03e00080#32, 0#32, 0#32, 0x1fcf43fc#32, 0x03e00080#32, 1#32, 0#32⟩ := by
  decide +kernel

/-! ## Part 3 -- `CH18-V5`: the neutral bits of the Step-18 predicate

With `K_shift = 0` one word `x` serves as both `E18` and `A18`; the Step-18 predicate of the CH18-V5 trail is the
conjunction of ten GF(2)-equations (`Sha256R39Ch18V5Breakthrough.lean`, Theorem 2, `sha256_k31_ch18_v5_r18_exact_10bit_iff`):
`x & 0x06121240 = 0` and `Sigma0(x) & 0x20040200 = 0`.  Both equations are XOR-linear in `x`, so the solution set is a
linear subspace `V` and **a bit `b` is neutral exactly when the unit vector `2^b` lies in `V`**.  An additive step
`W18 += +-2^b` realises the XOR toggle of bit `b` of `E18` (and, because `A18 = E18`, of `A18`), without any carry
in the toggled word. -/

/-- The ten-equation Step-18 predicate of CH18-V5. -/
def R18v5 (x : BitVec 32) : Prop :=
  x &&& 0x06121240#32 = 0#32 ∧ bigSigma0 x &&& 0x20040200#32 = 0#32

instance (x : BitVec 32) : Decidable (R18v5 x) := by unfold R18v5; infer_instance

/-- The 19 single-bit-neutral positions claimed by Neon (`popcount = 19`). -/
def neutralMask : BitVec 32 := 0x79a5e0bf#32

theorem and_xor_distrib_mask (x u m : BitVec 32) : (x ^^^ u) &&& m = (x &&& m) ^^^ (u &&& m) := by
  bvb3 x u m

/-- Linearity: adding a solution `u` of the predicate does not change whether `x` satisfies it. -/
theorem R18v5_xor_of_solution (x u : BitVec 32) (hu : R18v5 u) : R18v5 (x ^^^ u) ↔ R18v5 x := by
  obtain ⟨h1, h2⟩ := hu
  unfold R18v5
  rw [and_xor_distrib_mask, h1, bigSigma0_xor, and_xor_distrib_mask, h2]
  simp

/-- The unit vector `2^b` satisfies the predicate exactly for the 19 bits of `neutralMask`. -/
theorem neutral_unit_iff : ∀ b : Fin 32, R18v5 (unit b.val) ↔ neutralMask.getLsbD b.val = true := by
  decide +kernel

theorem neutralMask_popcount : (List.range 32).countP (fun i => neutralMask.getLsbD i) = 19 := by
  decide +kernel

/-- **Neutrality.**  For every `x` and every bit `b` of the mask, toggling bit `b` keeps the predicate. -/
theorem neutral_bits_preserve (b : Nat) (hb : b < 32) (hm : neutralMask.getLsbD b = true) (x : BitVec 32) :
    R18v5 (x ^^^ unit b) ↔ R18v5 x :=
  R18v5_xor_of_solution x (unit b) ((neutral_unit_iff ⟨b, hb⟩).mpr hm)

/-- **Exactness.**  Bit `b` is neutral for all solutions iff it is one of the 19 mask bits: every other bit breaks
the predicate for the solution `x = 0`. -/
theorem neutral_mask_exact (b : Nat) (hb : b < 32) :
    (∀ x : BitVec 32, R18v5 x → R18v5 (x ^^^ unit b)) ↔ neutralMask.getLsbD b = true := by
  constructor
  · intro h
    have h0 : R18v5 0#32 := by decide +kernel
    have := h 0#32 h0
    rw [BitVec.zero_xor] at this
    exact (neutral_unit_iff ⟨b, hb⟩).mp this
  · intro hm x hx
    exact (neutral_bits_preserve b hb hm x).mpr hx

/-- The three remaining free bits `{19, 22, 31}` of the 22-dimensional solution space are not single-bit neutral
(their `Sigma0` images hit the mask `0x20040200`), but each is neutral once compensated by pivot bits. -/
theorem free_bits_not_single : ¬ R18v5 (unit 19) ∧ ¬ R18v5 (unit 22) ∧ ¬ R18v5 (unit 31) := by
  decide +kernel

theorem compensated_19 : R18v5 (unit 19 ^^^ unit 10) := by decide +kernel

theorem compensated_22 : R18v5 (unit 22 ^^^ unit 11) := by decide +kernel

theorem compensated_31 : R18v5 (unit 31 ^^^ unit 8 ^^^ unit 10 ^^^ unit 11) := by decide +kernel

/-- The pivot bits (the ten bits eliminated by the ten equations) are not neutral either. -/
theorem pivot_bits_not_neutral :
    ∀ b : Fin 32, b.val ∈ [6, 9, 12, 17, 20, 25, 26, 8, 10, 11] → ¬ R18v5 (unit b.val) := by
  decide +kernel

/-! ## Axiom audit: one `#print axioms` line for EVERY theorem of this file

Each answer must be `does not depend on any axioms` or a subset of `propext`, `Classical.choice`, `Quot.sound` (checked by `code/check_lean.py`). -/

#print axioms rotr_xor
#print axioms sigma0_xor
#print axioms sigma1_xor
#print axioms State8.ext_fields
#print axioms schedAt_lt
#print axioms schedAt_ge
#print axioms schedAt_isSched
#print axioms run_congr
#print axioms Wc_block
#print axioms Wc_sched
#print axioms schedAt_abc
#print axioms sha256_abc_anchor
#print axioms bv_ext
#print axioms bigSigma1_xor
#print axioms bigSigma0_xor
#print axioms xor_add_and
#print axioms unit_getLsbD_eq
#print axioms and_unit_of_bit
#print axioms two_mul_unit
#print axioms add_unit_false
#print axioms add_unit_true
#print axioms carry_chain1
#print axioms carry_chain3
#print axioms carry_blk
#print axioms blk_flip
#print axioms sigma1_unit_single
#print axioms sigma1_unit_pair
#print axioms sigma1_add_unit_xor
#print axioms sigma1_focus_pos
#print axioms sigma1_focus_neg
#print axioms sigma1_focus_pos_of
#print axioms sigma1_focus_neg_of
#print axioms sigma1_focus_xor_block
#print axioms witnesses_in_class
#print axioms witness_pos_all
#print axioms witness_neg_all
#print axioms neon_witness_W16
#print axioms xor_linear_two_beam
#print axioms sched18_eq
#print axioms dark_fringe_general
#print axioms dark_fringe_pair
#print axioms schedAt16
#print axioms darkBlock_W16
#print axioms darkBlockR_W16
#print axioms dark_fringe_block
#print axioms xor_linear_leak
#print axioms maj32_lock_ac
#print axioms maj32_lock_ab
#print axioms dT1E_core
#print axioms dT1E_annihilation
#print axioms dT2_core
#print axioms dT2_annihilation
#print axioms solDiff_0
#print axioms soliton_replay
#print axioms soliton_maj_locks
#print axioms soliton_dissolves
#print axioms and_xor_distrib_mask
#print axioms R18v5_xor_of_solution
#print axioms neutral_unit_iff
#print axioms neutralMask_popcount
#print axioms neutral_bits_preserve
#print axioms neutral_mask_exact
#print axioms free_bits_not_single
#print axioms compensated_19
#print axioms compensated_22
#print axioms compensated_31
#print axioms pivot_bits_not_neutral

end Sha256MultisensoryLaws
