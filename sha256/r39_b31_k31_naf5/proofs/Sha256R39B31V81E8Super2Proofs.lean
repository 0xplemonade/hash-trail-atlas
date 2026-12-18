/-!
# Sha256R39B31V81E8Super2Proofs

Pure-kernel Lean 4 (core only: no module imports, no `Mathlib`) for the mathematical mechanisms behind
Double-Claw v8.1, `E8-SUPER #2` on the baseline `190324_W12_E18Z`.  Sources read: the witness
`VERIFIED_190324_E8SUPER2.json`, the baseline `VERIFIED_190324_W12_E18Z.json`, `make_e8super2_witness.py`,
`post_sat_gpu_tail_cert_v81.cu`, `r39_b31_v81_e8super2_freestanding.c` and the C prototype
`verify_v81_e8super2_scalar_k11.c`.

**Prelude** (copied from the v8.0 module): the exact FIPS-180-4 round, message schedule and chaining
value on `BitVec 32`, with the positive control `sha256_abc_anchor` (the formal compression function
reproduces the SHA-256 digest of `"abc"`).

**Part 1 -- the `E8` neutral gauge and the concrete witnesses.**
* Generic: shifting an `e` register that is consumed in the next four rounds is neutral *when* the
  four message words are compensated (`eShift4`, `eShift4_comp`, `E_gauge_state`, `E_gauge_tail`);
  two runs keep their message differences iff the two compensations coincide (`pair_dW_preserved`);
  the `A4`/`E8` form for rounds 9..12 is `A4_E8_gauge`.  Its hypotheses are not vacuous: for every base
  run and every shift `delta`, `A4_E8_gauge_realizable` builds the primed message and the primed initial
  state (by running the round function backwards: `unstep`, `back`, `run_back`) and obtains runs that
  differ at round 9 (for `delta != 0`) and coincide from round 13 on; `E12_gauge_instance_L/R` is an
  instance of `E_gauge_tail` on the two real witnesses.
* Concrete: both witnesses (baseline and `E8-SUPER #2`, left and right message) are replayed in the
  kernel from their message tables: the Step-17 state pair is identical, so the tail is identical for
  every later word (`tail_invariance`); `E8_old -> E8_new = 0xd2b083b0`, `A4 = 0xd614219a`,
  `W12 = 0xf2a6d7e0` (`E8_old_new`, `new_core_front_values`, `new_backsolve_A4_W12`).  Among the
  sequences `A_9..A_23` and `E_9..E_23` of the two witnesses only `E12` differs, by exactly `0x4000`,
  and the `E12` gauge explains it (`registers_9_to_23_vs_base`, `E12_differs_by_0x4000`,
  `E12_gauge_instance_L/R`); the `R - L` differences of rounds 9..18 coincide
  (`json_steps_9_18_differences_equal`).  The tables hold `W_0 .. W_27`, so later rounds are not
  replayed.
* The pair-neutral `E8` shifts (with `E7`, `E6` fixed): all 32 shifts on the bits `{3, 9, 19, 29, 30}`
  are neutral and these are exactly the neutral single-bit shifts (`e8_neutral_subspace`,
  `e8_neutral_single_bits`); bits `6, 14, 24` fail at round 10.

**Part 2 -- Rounds 18/19/20 and `S18_E_MASK = 0x01153a43 / S18_E_VAL = 0x00140040`.**
* Round 19 forces exactly `E18 & 0x01053a03 == 0x00040000` (`dCh19_solution`, `R18_forces_old_mask`)
  and leaves bits 6 and 20 of `E18` free (`step19_bits_6_20_free`).
* Round 20 forces bits 6 and 20 of `E18` to `1` when `E19_L` has bit 6 clear and bit 20 set
  (`step20_clean_forces`, `R19_mask_dichotomy`); without that carry condition the mask can fail
  (kernel-checked example below).
* The claim "every hit satisfies the new mask" is FALSE: `S18_E_MASK_has_false_negatives` is a
  kernel-checked hit with `E18 = 0x44740180` (bit 6 clear); `S18_masks_nonvacuous` and
  `step20_clean_forces_nonvacuous` show that the hypotheses of the positive statements are satisfiable.

**Part 3 -- Stage 2.**  The `top2 in {1, 2}` one-gate filter (`top2_gate_iff`); the four buckets of the
4-HI19 cluster (`hi19_cluster`); the `k11` pair `0x7e1 = 0x6e1 + 0x100` and its consequences
`R_b = R_a - 0x100`, `r_b = r_a - [R_a < 0x100]` and the scalar-borrow decomposition of `R`
(`R_pair`, `r_pair`, `Rk_decomp_A/B`, `Rlo11_pair`); the specialised `u`-adder (`a5 = 1`,
`a8 = a9 = 0`), the scalar-`R_a` `z`-adder and the three-op derivation of the second `k11`, each equal
to the direct modular formula in every one of the 256 lanes (`uNet_correct`, `zNet_correct`,
`twin_lane`, `s2_prefix_correct`; the lane hypotheses are met by `s2_prefix_lanes_nonvacuous`).

**Not formalised.**  The enumeration of the 6,144 `W11` items and their bucket sizes; the K4 lane
counts 384 / 192 / 576; the `eval_4hi19_e8s2_shared` network and the `u8` finisher after the prefix;
exhaustive hit counts of Part 2 (they are computed evidence, see the report); the GPU kernels themselves
(only the predicates quoted in Section 2.C are modelled); gate counts and any cost accounting.

Proof methods: kernel evaluation (`decide +kernel`, `decide`, `rfl`), `omega`, core `grind` for
`BitVec 32` ring identities, and exhaustive kernel enumeration of the submasks of a mask (`subAll`).
There are no placeholder proofs and no added assumptions; the `#print axioms` audit at the end of the
file lists, for every theorem, a subset of `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Sha256R39B31V81E8Super2Proofs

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

/-- Prefix XOR of the first `n` set bits of `x`, written as a sum of unit vectors. -/
def lowBits (x : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | n+1 => lowBits x n ^^^ (if x.getLsbD n then unit n else 0#32)

theorem unit_getLsbD (n i : Nat) : (unit n).getLsbD i = (decide (n < 32) && decide (n = i)) := by
  simp [unit, BitVec.getLsbD_twoPow]

theorem lowBits_getLsbD (x : BitVec 32) (n i : Nat) :
    (lowBits x n).getLsbD i = (decide (i < n) && decide (i < 32) && x.getLsbD i) := by
  induction n with
  | zero => simp [lowBits]
  | succ n ih =>
    simp only [lowBits, BitVec.getLsbD_xor, ih]
    by_cases hx : x.getLsbD n = true
    · by_cases h1 : i < n
      · have h2 : n ≠ i := by omega
        simp [hx, unit_getLsbD, h1, h2, show i < n + 1 by omega]
      · by_cases h2 : i = n
        · subst h2
          simp [hx, unit_getLsbD]
        · have h3 : ¬ i < n + 1 := by omega
          have h4 : n ≠ i := fun h => h2 h.symm
          simp [hx, unit_getLsbD, h1, h3, h4]
    · have hx' : x.getLsbD n = false := by simpa using hx
      by_cases h1 : i < n
      · simp [hx', h1, show i < n + 1 by omega]
      · by_cases h2 : i = n
        · subst h2; simp [hx']
        · have h3 : ¬ i < n + 1 := by omega
          simp [hx', h1, h3]

theorem lowBits_32 (x : BitVec 32) : lowBits x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lowBits_getLsbD]
  simp [hi]

/-- `f` is XOR-linear. -/
def IsXorLin (f : BitVec 32 → BitVec 32) : Prop := ∀ x y, f (x ^^^ y) = f x ^^^ f y

theorem IsXorLin.map_zero {f : BitVec 32 → BitVec 32} (hf : IsXorLin f) : f 0#32 = 0#32 := by
  have h := hf 0#32 0#32
  rw [BitVec.xor_self, BitVec.xor_self] at h
  exact h

theorem IsXorLin.comp {f g : BitVec 32 → BitVec 32} (hf : IsXorLin f) (hg : IsXorLin g) :
    IsXorLin (fun x => f (g x)) := by
  intro x y
  show f (g (x ^^^ y)) = f (g x) ^^^ f (g y)
  rw [hg, hf]

/-- Two XOR-linear maps that agree on the 32 unit vectors agree everywhere. -/
theorem linear_ext {f g : BitVec 32 → BitVec 32} (hf : IsXorLin f) (hg : IsXorLin g)
    (h : ∀ i, i < 32 → f (unit i) = g (unit i)) : ∀ x, f x = g x := by
  intro x
  have go : ∀ n, n ≤ 32 → f (lowBits x n) = g (lowBits x n) := by
    intro n
    induction n with
    | zero => intro _; simp only [lowBits]; rw [hf.map_zero, hg.map_zero]
    | succ n ih =>
      intro hn
      simp only [lowBits]
      rw [hf, hg, ih (by omega)]
      cases hx : x.getLsbD n
      · simp [hf.map_zero, hg.map_zero]
      · simp [h n (by omega)]
  have := go 32 (Nat.le_refl _)
  rwa [lowBits_32] at this

theorem zero_xorlin : IsXorLin (fun _ => 0#32) := by
  intro x y
  simp

/-- Divide-and-conquer exhaustive check of a Boolean predicate on `[lo, lo + 2^n)`. -/
def rangeAll (P : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => P lo
  | n+1, lo => rangeAll P n lo && rangeAll P n (lo + 2^n)

theorem rangeAll_sound (P : Nat → Bool) :
    ∀ n lo, rangeAll P n lo = true → ∀ x, lo ≤ x → x < lo + 2^n → P x = true := by
  intro n
  induction n with
  | zero =>
    intro lo h x h1 h2
    have hx : x = lo := by
      have : 2^0 = 1 := rfl
      omega
    subst hx
    simpa [rangeAll] using h
  | succ n ih =>
    intro lo h x h1 h2
    simp only [rangeAll, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    have hp : 2^(n+1) = 2^n + 2^n := by rw [Nat.pow_succ]; omega
    by_cases hx : x < lo + 2^n
    · exact ih lo hl x h1 hx
    · exact ih (lo + 2^n) hr x (by omega) (by omega)

/-- The eight working registers of SHA-256. -/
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


/-! ## Bitwise toolkit

Everything below is proved from core `BitVec` lemmas only.  `bvb2`/`bvb3` reduce a bitwise identity
between `BitVec 32` terms in two (three) variables to a Boolean identity in the bit at position `i`,
which is then settled by case analysis. -/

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

/-- `(a ^^^ b) - a = b - 2 (a &&& b)`. -/
theorem xor_sub_self (a b : BitVec 32) : (a ^^^ b) - a = b - 2#32 * (a &&& b) := by
  have := xor_add_and a b
  grind

/-- `a - (a ^^^ b) = 2 (a &&& b) - b`. -/
theorem self_sub_xor (a b : BitVec 32) : a - (a ^^^ b) = 2#32 * (a &&& b) - b := by
  have := xor_add_and a b
  grind

/-- XOR-gap invariance: if `t` and `δ` have disjoint support, XOR-ing both arguments of a
subtraction with `δ` does not change the difference `u - (u ^^^ t)`. -/
theorem xor_gap_invariant (u t δ : BitVec 32) (h : t &&& δ = 0#32) :
    (u ^^^ δ) - ((u ^^^ t) ^^^ δ) = u - (u ^^^ t) := by
  have e3 : (u ^^^ t) &&& δ = (u &&& δ) ^^^ (t &&& δ) := by bvb3 u t δ
  rw [h] at e3
  have e4 : (u &&& δ) ^^^ 0#32 = u &&& δ := by bvb2 u δ
  rw [e4] at e3
  have e1 : u ^^^ δ = u + δ - 2#32 * (u &&& δ) := by
    have := xor_add_and u δ
    grind
  have e2 : (u ^^^ t) ^^^ δ = (u ^^^ t) + δ - 2#32 * (u &&& δ) := by
    have := xor_add_and (u ^^^ t) δ
    rw [e3] at this
    grind
  rw [e1, e2]
  grind

/-- `ch32 x e f = (x &&& e) + (~~~x &&& f)`: the two summands have disjoint support. -/
theorem ch32_add (x e f : BitVec 32) : ch32 x e f = (x &&& e) + (~~~x &&& f) := by
  have h : (x &&& e) &&& (~~~x &&& f) = 0#32 := by bvb3 x e f
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  unfold ch32
  bvb3 x e f

/-! ### Enumeration of all submasks of a mask by kernel evaluation -/

/-- Check `P` on every submask `s ⊆ M`, deciding the bits `n-1, …, 0` in turn (`acc` carries the
decisions already taken for the bits `≥ n`). -/
def subAll (M : BitVec 32) (P : BitVec 32 → Bool) : Nat → BitVec 32 → Bool
  | 0, acc => P acc
  | n+1, acc =>
      if M.getLsbD n then subAll M P n acc && subAll M P n (acc ||| unit n)
      else subAll M P n acc

theorem subAll_sound (M : BitVec 32) (P : BitVec 32 → Bool) :
    ∀ n acc, subAll M P n acc = true → (∀ i, i < n → acc.getLsbD i = false) →
    ∀ s : BitVec 32, (∀ i, s.getLsbD i = true → M.getLsbD i = true) →
      (∀ i, n ≤ i → s.getLsbD i = acc.getLsbD i) → P s = true := by
  intro n
  induction n with
  | zero =>
    intro acc h _ s _ hs
    have hse : s = acc := bv_ext (fun i _ => hs i (Nat.zero_le _))
    subst hse
    simpa [subAll] using h
  | succ n ih =>
    intro acc h hacc s hsM hs
    have hn : acc.getLsbD n = false := hacc n (Nat.lt_succ_self n)
    have hacc' : ∀ i, i < n → acc.getLsbD i = false := fun i hi => hacc i (by omega)
    by_cases hM : M.getLsbD n = true
    · simp only [subAll, hM, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      by_cases hsn : s.getLsbD n = true
      · have hn32 : n < 32 := by
          rcases Nat.lt_or_ge n 32 with h32 | h32
          · exact h32
          · have hz := BitVec.getLsbD_of_ge s n h32
            rw [hz] at hsn
            exact absurd hsn (by simp)
        refine ih (acc ||| unit n) h1 ?_ s hsM ?_
        · intro i hi
          have hin : n ≠ i := by omega
          rw [BitVec.getLsbD_or, unit_getLsbD, hacc' i hi]
          simp [hin]
        · intro i hi
          by_cases hin : i = n
          · subst hin
            rw [BitVec.getLsbD_or, unit_getLsbD, hsn, hn]
            simp [hn32]
          · have hi' : n + 1 ≤ i := by omega
            have hne : n ≠ i := fun h => hin h.symm
            rw [hs i hi', BitVec.getLsbD_or, unit_getLsbD]
            simp [hne]
      · have hsn' : s.getLsbD n = false := by simpa using hsn
        refine ih acc h0 hacc' s hsM ?_
        intro i hi
        by_cases hin : i = n
        · subst hin; rw [hsn', hn]
        · exact hs i (by omega)
    · have hM' : M.getLsbD n = false := by simpa using hM
      simp only [subAll, hM', Bool.false_eq_true, ↓reduceIte] at h
      have hsn : s.getLsbD n = false := by
        by_cases hsn : s.getLsbD n = true
        · exact absurd (hsM n hsn) hM
        · simpa using hsn
      refine ih acc h hacc' s hsM ?_
      intro i hi
      by_cases hin : i = n
      · subst hin; rw [hsn, hn]
      · exact hs i (by omega)

/-- Soundness of the full enumeration: if `subAll M P 32 0` holds then `P` holds for every
submask of `M`. -/
theorem subAll_all (M : BitVec 32) (P : BitVec 32 → Bool) (h : subAll M P 32 0#32 = true)
    (s : BitVec 32) (hs : s &&& ~~~M = 0#32) : P s = true := by
  refine subAll_sound M P 32 0#32 h (fun i _ => by simp) s ?_ ?_
  · intro i hi
    by_cases hi32 : i < 32
    · have h2 := congrArg (fun v => v.getLsbD i) hs
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi32, decide_true,
        Bool.true_and, hi] at h2
      cases hm : M.getLsbD i
      · rw [hm] at h2; simp at h2
      · rfl
    · have hz := BitVec.getLsbD_of_ge s i (by omega)
      rw [hz] at hi
      exact absurd hi (by simp)
  · intro i hi
    simp [BitVec.getLsbD_of_ge s i hi, BitVec.getLsbD_of_ge (0#32) i hi]

/-! ### Adding `2^31` is XOR with `2^31` (verbatim from the v8.0 module) -/

theorem add_top_eq_xor_nat (x : Nat) (hx : x < 2^32) : (x + 2^31) % 2^32 = x ^^^ 2^31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hL : ((x + 2^31) % 2^32).testBit i = (decide (i < 32) && (x + 2^31).testBit i) :=
    Nat.testBit_mod_two_pow (x + 2^31) 32 i
  have hR : (x ^^^ 2^31).testBit i = (x.testBit i ^^ decide (31 = i)) := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rw [hL, hR]
  by_cases h1 : i < 31
  · have h2 : (x + 2^31).testBit i = x.testBit i := by
      rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h1]
    have h3 : decide (31 = i) = false := decide_eq_false (by omega)
    have h4 : decide (i < 32) = true := decide_eq_true (by omega)
    rw [h2, h3, h4]
    simp
  · by_cases h5 : i = 31
    · subst h5
      have h2 : (x + 2^31).testBit 31 = !x.testBit 31 := by
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq]
      have h4 : decide (31 < 32) = true := decide_eq_true (by omega)
      rw [h2, h4]
      simp
    · have h6 : decide (i < 32) = false := decide_eq_false (by omega)
      have h7 : x.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        have : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h8 : decide (31 = i) = false := decide_eq_false (by omega)
      rw [h6, h7, h8]
      simp

theorem add_top_eq_xor (b : BitVec 32) : b + 0x80000000#32 = b ^^^ 0x80000000#32 := by
  apply BitVec.eq_of_toNat_eq
  have h := add_top_eq_xor_nat b.toNat b.isLt
  have e : (0x80000000#32).toNat = 2^31 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_xor, e]
  exact h

/-! ### Small mask lemmas used by the later parts -/

theorem and_split (e c : BitVec 32) : (e &&& c) + (~~~e &&& c) = c := by
  have h : (e &&& c) &&& (~~~e &&& c) = 0#32 := by bvb2 e c
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  bvb2 e c

theorem and_mask_absorb (e M x : BitVec 32) (h : x &&& ~~~M = 0#32) :
    (e &&& M) &&& x = e &&& x := by
  apply bv_ext; intro i hi
  have h2 : (x &&& ~~~M).getLsbD i = false := by rw [h, BitVec.getLsbD_zero]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not] at h2
  simp only [BitVec.getLsbD_and, hi, decide_true, Bool.true_and] at h2 ⊢
  cases hx : x.getLsbD i <;> cases hm : M.getLsbD i <;> cases he : e.getLsbD i <;> simp_all

theorem and_not_self (e x : BitVec 32) : (e &&& x) &&& ~~~x = 0#32 := by bvb2 e x

theorem and_or_distrib (e x z : BitVec 32) : e &&& (x ||| z) = (e &&& x) ||| (e &&& z) := by
  bvb3 e x z


/-! # Part 1: the exact neutral-gauge mechanism behind `E8-SUPER #2`

Rounds are numbered as in the project notes: `step` number `t` consumes `W_t`, and `A_t, E_t` denote
the `a` and `e` registers after round `t` (so `E8 = (run K W s 9).e`).  A register value `E_n` is
consumed by exactly four later rounds:

* round `n+1`: as the `e` argument, in `Σ1(E_n) + Ch(E_n, E_{n-1}, E_{n-2})`,
* round `n+2`: as the `f` argument of `Ch(E_{n+1}, E_n, E_{n-1})`,
* round `n+3`: as the `g` argument of `Ch(E_{n+2}, E_{n+1}, E_n)`,
* round `n+4`: as the `h` register, added in `T1` (`E_n + W_{n+4}`),

and after round `n+4` it has left the state.  Replacing `E_n` by `E_n'` and the four words
`W_{n+1..n+4}` by the compensated words therefore leaves the state after round `n+4` unchanged.
For `n = 8` this is the `E8` gauge (rounds 9..12, together with `A4`, which feeds `E8 = A4 + T1_8`);
for `n = 12` it is the `E12` gauge (rounds 13..16). -/

/-- Four consecutive rounds. -/
def step4 (k0 k1 k2 k3 w0 w1 w2 w3 : BitVec 32) (s : State8) : State8 :=
  step k3 w3 (step k2 w2 (step k1 w1 (step k0 w0 s)))

theorem run_step4 (K W : Nat → BitVec 32) (s : State8) (n : Nat) :
    run K W s (n + 4) =
      step4 (K n) (K (n+1)) (K (n+2)) (K (n+3)) (W n) (W (n+1)) (W (n+2)) (W (n+3)) (run K W s n) :=
  rfl

/-- Transport lemma for the `e` register: round `n+1`. -/
theorem step_e_pert (k w w' e' : BitVec 32) (s : State8)
    (hw : w' + bigSigma1 e' + ch32 e' s.f s.g = w + bigSigma1 s.e + ch32 s.e s.f s.g) :
    step k w' { s with e := e' } = { step k w s with f := e' } := by
  have hT : T1 k w' { s with e := e' } = T1 k w s := by
    unfold T1
    grind
  have h2 : T2 { s with e := e' } = T2 s := rfl
  unfold step
  rw [hT, h2]

/-- Transport lemma for the `f` register: round `n+2`. -/
theorem step_f_pert (k w w' f' : BitVec 32) (s : State8)
    (hw : w' + ch32 s.e f' s.g = w + ch32 s.e s.f s.g) :
    step k w' { s with f := f' } = { step k w s with g := f' } := by
  have hT : T1 k w' { s with f := f' } = T1 k w s := by
    unfold T1
    grind
  have h2 : T2 { s with f := f' } = T2 s := rfl
  unfold step
  rw [hT, h2]

/-- Transport lemma for the `g` register: round `n+3`. -/
theorem step_g_pert (k w w' g' : BitVec 32) (s : State8)
    (hw : w' + ch32 s.e s.f g' = w + ch32 s.e s.f s.g) :
    step k w' { s with g := g' } = { step k w s with h := g' } := by
  have hT : T1 k w' { s with g := g' } = T1 k w s := by
    unfold T1
    grind
  have h2 : T2 { s with g := g' } = T2 s := rfl
  unfold step
  rw [hT, h2]

/-- Transport lemma for the `h` register: round `n+4`; the perturbation is absorbed. -/
theorem step_h_pert (k w w' h' : BitVec 32) (s : State8) (hw : w' + h' = w + s.h) :
    step k w' { s with h := h' } = step k w s := by
  have hT : T1 k w' { s with h := h' } = T1 k w s := by
    unfold T1
    grind
  have h2 : T2 { s with h := h' } = T2 s := rfl
  unfold step
  rw [hT, h2]

/-- Shifting the `d` register by `δ` shifts the new `e` register by `δ` and nothing else
(`E_n = A_{n-4} + T1_n`; `A_n` does not read `d`). -/
theorem step_d_pert (k w d' : BitVec 32) (s : State8) :
    step k w { s with d := d' } = { step k w s with e := (step k w s).e + (d' - s.d) } := by
  have hT : T1 k w { s with d := d' } = T1 k w s := rfl
  have h2 : T2 { s with d := d' } = T2 s := rfl
  unfold step
  rw [hT, h2]
  simp only []
  congr 1
  grind

/-- **The four-round neutral `e`-shift (rounds `n+1 … n+4`).**  The four hypotheses are the neutral
conditions of the four rounds in which the register `e` of `s` is consumed, in terms of the
intermediate states of the *original* run: `Σ1(e)+Ch(e,f,g)` in round `n+1`, the `f`-slot of `Ch` in
round `n+2`, the `g`-slot of `Ch` in round `n+3` and the plain `h`-slot in round `n+4`. -/
theorem eShift4 (k0 k1 k2 k3 w0 w1 w2 w3 w0' w1' w2' w3' e' : BitVec 32) (s : State8)
    (h0 : w0' + bigSigma1 e' + ch32 e' s.f s.g = w0 + bigSigma1 s.e + ch32 s.e s.f s.g)
    (h1 : w1' + ch32 (step k0 w0 s).e e' (step k0 w0 s).g =
          w1 + ch32 (step k0 w0 s).e (step k0 w0 s).f (step k0 w0 s).g)
    (h2 : w2' + ch32 (step k1 w1 (step k0 w0 s)).e (step k1 w1 (step k0 w0 s)).f e' =
          w2 + ch32 (step k1 w1 (step k0 w0 s)).e (step k1 w1 (step k0 w0 s)).f
            (step k1 w1 (step k0 w0 s)).g)
    (h3 : w3' + e' = w3 + (step k2 w2 (step k1 w1 (step k0 w0 s))).h) :
    step4 k0 k1 k2 k3 w0' w1' w2' w3' { s with e := e' } = step4 k0 k1 k2 k3 w0 w1 w2 w3 s := by
  unfold step4
  rw [step_e_pert k0 w0 w0' e' s h0, step_f_pert k1 w1 w1' e' (step k0 w0 s) h1,
    step_g_pert k2 w2 w2' e' (step k1 w1 (step k0 w0 s)) h2,
    step_h_pert k3 w3 w3' e' (step k2 w2 (step k1 w1 (step k0 w0 s))) h3]

/-! ### The compensations, and when they are common to two runs -/

/-- Compensation of the word of round `n+1` for the shift `e ↦ e'`. -/
def comp1 (s : State8) (e' : BitVec 32) : BitVec 32 :=
  (bigSigma1 s.e + ch32 s.e s.f s.g) - (bigSigma1 e' + ch32 e' s.f s.g)

/-- Compensation of the word of round `n+2`. -/
def comp2 (k0 w0 : BitVec 32) (s : State8) (e' : BitVec 32) : BitVec 32 :=
  ch32 (step k0 w0 s).e (step k0 w0 s).f (step k0 w0 s).g - ch32 (step k0 w0 s).e e' (step k0 w0 s).g

/-- Compensation of the word of round `n+3`. -/
def comp3 (k0 w0 k1 w1 : BitVec 32) (s : State8) (e' : BitVec 32) : BitVec 32 :=
  ch32 (step k1 w1 (step k0 w0 s)).e (step k1 w1 (step k0 w0 s)).f (step k1 w1 (step k0 w0 s)).g -
    ch32 (step k1 w1 (step k0 w0 s)).e (step k1 w1 (step k0 w0 s)).f e'

/-- Compensation of the word of round `n+4`. -/
def comp4 (k0 w0 k1 w1 k2 w2 : BitVec 32) (s : State8) (e' : BitVec 32) : BitVec 32 :=
  (step k2 w2 (step k1 w1 (step k0 w0 s))).h - e'

/-- **E-gauge theorem.**  With the compensated words the state after four rounds is unchanged. -/
theorem eShift4_comp (k0 k1 k2 k3 w0 w1 w2 w3 e' : BitVec 32) (s : State8) :
    step4 k0 k1 k2 k3 (w0 + comp1 s e') (w1 + comp2 k0 w0 s e') (w2 + comp3 k0 w0 k1 w1 s e')
      (w3 + comp4 k0 w0 k1 w1 k2 w2 s e') { s with e := e' } = step4 k0 k1 k2 k3 w0 w1 w2 w3 s := by
  apply eShift4
  · unfold comp1; grind
  · unfold comp2; grind
  · unfold comp3; grind
  · unfold comp4; grind

/-- **Pair neutrality is equality of compensations**: the message differences `W_R - W_L` of the
four rounds are preserved by an `e`-shift of both runs iff the four compensations of the left and
the right run coincide. -/
theorem pair_dW_preserved (wL wR cL cR : BitVec 32) :
    (wR + cR) - (wL + cL) = wR - wL ↔ cR = cL := by
  constructor
  · intro h; grind
  · intro h; rw [h]; grind

/-! ### The gauge inside a full run -/

/-- Rounds `n, …, n+m-1` applied to the state `s`. -/
def runFrom (K W : Nat → BitVec 32) (s : State8) (n : Nat) : Nat → State8
  | 0 => s
  | m+1 => step (K (n+m)) (W (n+m)) (runFrom K W s n m)

theorem run_split (K W : Nat → BitVec 32) (s0 : State8) (n : Nat) :
    ∀ m, run K W s0 (n + m) = runFrom K W (run K W s0 n) n m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    show step (K (n+m)) (W (n+m)) (run K W s0 (n+m)) =
      step (K (n+m)) (W (n+m)) (runFrom K W (run K W s0 n) n m)
    rw [ih]

/-- The `e`-gauge on rounds `n … n+3` of a run, stated for a state `s` reached after `n` rounds. -/
theorem E_gauge_state (K W W' : Nat → BitVec 32) (s : State8) (n : Nat) (e' : BitVec 32)
    (h1 : W' n = W n + comp1 s e')
    (h2 : W' (n+1) = W (n+1) + comp2 (K n) (W n) s e')
    (h3 : W' (n+2) = W (n+2) + comp3 (K n) (W n) (K (n+1)) (W (n+1)) s e')
    (h4 : W' (n+3) = W (n+3) +
      comp4 (K n) (W n) (K (n+1)) (W (n+1)) (K (n+2)) (W (n+2)) s e') :
    runFrom K W' { s with e := e' } n 4 = runFrom K W s n 4 := by
  have h := eShift4_comp (K n) (K (n+1)) (K (n+2)) (K (n+3)) (W n) (W (n+1)) (W (n+2)) (W (n+3))
    e' s
  rw [← h1, ← h2, ← h3, ← h4] at h
  exact h

/-- **The gauge persists.**  If two runs agree after `n` rounds up to the register `e` (which has
been replaced by `e'`), the words of rounds `n … n+3` are compensated, and the words of the next `M`
rounds coincide, then the two runs coincide after `n+4+m` rounds for every `m ≤ M`. -/
theorem E_gauge_tail (K W W' : Nat → BitVec 32) (s0 s0' : State8) (n : Nat) (e' : BitVec 32)
    (hs : run K W' s0' n = { run K W s0 n with e := e' })
    (h1 : W' n = W n + comp1 (run K W s0 n) e')
    (h2 : W' (n+1) = W (n+1) + comp2 (K n) (W n) (run K W s0 n) e')
    (h3 : W' (n+2) = W (n+2) + comp3 (K n) (W n) (K (n+1)) (W (n+1)) (run K W s0 n) e')
    (h4 : W' (n+3) = W (n+3) +
      comp4 (K n) (W n) (K (n+1)) (W (n+1)) (K (n+2)) (W (n+2)) (run K W s0 n) e')
    (M : Nat) (htail : ∀ i, i < n + 4 + M → n + 4 ≤ i → W' i = W i) :
    ∀ m, m ≤ M → run K W' s0' (n + 4 + m) = run K W s0 (n + 4 + m) := by
  intro m
  induction m with
  | zero =>
    intro _
    show run K W' s0' (n + 4) = run K W s0 (n + 4)
    rw [run_split K W' s0' n 4, run_split K W s0 n 4, hs]
    exact E_gauge_state K W W' (run K W s0 n) n e' h1 h2 h3 h4
  | succ m ih =>
    intro hm
    show step (K (n+4+m)) (W' (n+4+m)) (run K W' s0' (n+4+m)) =
      step (K (n+4+m)) (W (n+4+m)) (run K W s0 (n+4+m))
    rw [ih (by omega), htail (n+4+m) (by omega) (by omega)]

/-- First step of the `A4`/`E8` gauge: if the state after round 8 is the base state with the `d`
register shifted by `δ` (and round 8 uses the same word), then after round 9 the primed state is the
base state with the `e` register shifted by `δ`. -/
theorem A4_E8_state9 (K W W' : Nat → BitVec 32) (s0 s0' : State8) (δ : BitVec 32)
    (hs : run K W' s0' 8 = { run K W s0 8 with d := (run K W s0 8).d + δ })
    (hW8 : W' 8 = W 8) :
    run K W' s0' 9 = { run K W s0 9 with e := (run K W s0 9).e + δ } := by
  show step (K 8) (W' 8) (run K W' s0' 8) = _
  rw [hs, hW8, step_d_pert]
  show _ = { step (K 8) (W 8) (run K W s0 8) with e := (step (K 8) (W 8) (run K W s0 8)).e + δ }
  congr 2
  grind

/-- **The `A4`/`E8` gauge.**  `E8 = A4 + T1_8` and `A8` does not read `A4`, so shifting the `d`
register of the state after round 7 (that is `A4`) by `δ` shifts exactly `E8` by `δ`; rounds 9..12
absorb the shift with the compensated words `W9' … W12'`, and every state from round 13 on is
unchanged. -/
theorem A4_E8_gauge (K W W' : Nat → BitVec 32) (s0 s0' : State8) (δ : BitVec 32)
    (hs : run K W' s0' 8 = { run K W s0 8 with d := (run K W s0 8).d + δ })
    (hW8 : W' 8 = W 8)
    (h9 : W' 9 = W 9 + comp1 (run K W s0 9) ((run K W s0 9).e + δ))
    (h10 : W' 10 = W 10 + comp2 (K 9) (W 9) (run K W s0 9) ((run K W s0 9).e + δ))
    (h11 : W' 11 = W 11 + comp3 (K 9) (W 9) (K 10) (W 10) (run K W s0 9) ((run K W s0 9).e + δ))
    (h12 : W' 12 = W 12 +
      comp4 (K 9) (W 9) (K 10) (W 10) (K 11) (W 11) (run K W s0 9) ((run K W s0 9).e + δ))
    (M : Nat) (htail : ∀ i, i < 13 + M → 13 ≤ i → W' i = W i) :
    ∀ m, m ≤ M → run K W' s0' (13 + m) = run K W s0 (13 + m) := by
  have hs9 := A4_E8_state9 K W W' s0 s0' δ hs hW8
  exact E_gauge_tail K W W' s0 s0' 9 ((run K W s0 9).e + δ) hs9 h9 h10 h11 h12 M htail

/-! ### The gauge hypotheses are realisable for every base run and every shift

`E_gauge_tail` and `A4_E8_gauge` have equational hypotheses.  That they are not vacuous is shown
twice: `E12_gauge_instance_L/R` instantiates `E_gauge_tail` on the two real witnesses, and here the
hypotheses of `A4_E8_gauge` are built for an *arbitrary* base run `(K, W, s0)` and an arbitrary shift
`δ`.  The primed initial state is obtained by running the (invertible) round function backwards. -/

/-- The inverse of one round: the state before the round, recovered from the state after it. -/
def unstep (k w : BitVec 32) (r : State8) : State8 :=
  { a := r.b, b := r.c, c := r.d,
    d := r.e - (r.a - (bigSigma0 r.b + maj32 r.b r.c r.d)),
    e := r.f, f := r.g, g := r.h,
    h := (r.a - (bigSigma0 r.b + maj32 r.b r.c r.d)) - bigSigma1 r.f - ch32 r.f r.g r.h - k - w }

/-- A round is undone by `unstep`. -/
theorem step_unstep (k w : BitVec 32) (r : State8) : step k w (unstep k w r) = r := by
  have hT1 : T1 k w (unstep k w r) = r.a - (bigSigma0 r.b + maj32 r.b r.c r.d) := by
    unfold T1 unstep
    grind
  have hT2 : T2 (unstep k w r) = bigSigma0 r.b + maj32 r.b r.c r.d := rfl
  apply State8.ext_fields
  · show T1 k w (unstep k w r) + T2 (unstep k w r) = r.a
    rw [hT1, hT2]
    grind
  · rfl
  · rfl
  · rfl
  · show (unstep k w r).d + T1 k w (unstep k w r) = r.e
    rw [hT1]
    show r.e - (r.a - (bigSigma0 r.b + maj32 r.b r.c r.d)) + (r.a - (bigSigma0 r.b + maj32 r.b r.c r.d)) = r.e
    grind
  · rfl
  · rfl
  · rfl

/-- The state `n` rounds before `r`, for the words `W`. -/
def back (K W : Nat → BitVec 32) : Nat → State8 → State8
  | 0, r => r
  | n+1, r => back K W n (unstep (K n) (W n) r)

/-- Running `n` rounds from `back K W n r` reaches `r`. -/
theorem run_back (K W : Nat → BitVec 32) : ∀ n r, run K W (back K W n r) n = r := by
  intro n
  induction n with
  | zero => intro r; rfl
  | succ n ih =>
    intro r
    show step (K n) (W n) (run K W (back K W n (unstep (K n) (W n) r)) n) = r
    rw [ih, step_unstep]

/-- The primed message of the realisation: `W` with the four words of rounds 9..12 compensated for the
shift `e ↦ e + δ` of `E8`. -/
def primedW (K W : Nat → BitVec 32) (s0 : State8) (δ : BitVec 32) (i : Nat) : BitVec 32 :=
  if i = 9 then W 9 + comp1 (run K W s0 9) ((run K W s0 9).e + δ)
  else if i = 10 then W 10 + comp2 (K 9) (W 9) (run K W s0 9) ((run K W s0 9).e + δ)
  else if i = 11 then
    W 11 + comp3 (K 9) (W 9) (K 10) (W 10) (run K W s0 9) ((run K W s0 9).e + δ)
  else if i = 12 then
    W 12 + comp4 (K 9) (W 9) (K 10) (W 10) (K 11) (W 11) (run K W s0 9) ((run K W s0 9).e + δ)
  else W i

theorem primedW_tail (K W : Nat → BitVec 32) (s0 : State8) (δ : BitVec 32) (i : Nat)
    (hi : i < 9 ∨ 13 ≤ i) : primedW K W s0 δ i = W i := by
  have h1 : i ≠ 9 := by omega
  have h2 : i ≠ 10 := by omega
  have h3 : i ≠ 11 := by omega
  have h4 : i ≠ 12 := by omega
  simp only [primedW, h1, h2, h3, h4, ↓reduceIte]

/-- **The `A4`/`E8` gauge is realisable for every base run and every shift.**  For every base run
`(K, W, s0)`, every shift `δ` and every horizon `M` there are a primed message `W'` and a primed initial
state `s0'` such that: after round 8 the primed state is the base state with its `d` register (that is
`A4`) shifted by `δ`; round 8 uses the same word; the words of rounds 9..12 are the compensated words;
from round 13 to the horizon the words agree; after round 9 the primed state is the base state with `e`
(that is `E8`) shifted by `δ`; and the two runs coincide after every round `13 + m`, `m ≤ M`.
For `δ ≠ 0` the two runs differ at round 9, so the hypotheses of `A4_E8_gauge` are met by genuine,
non-degenerate instances. -/
theorem A4_E8_gauge_realizable (K W : Nat → BitVec 32) (s0 : State8) (δ : BitVec 32) (M : Nat) :
    ∃ (W' : Nat → BitVec 32) (s0' : State8),
      run K W' s0' 8 = { run K W s0 8 with d := (run K W s0 8).d + δ } ∧
      W' 8 = W 8 ∧
      W' 9 = W 9 + comp1 (run K W s0 9) ((run K W s0 9).e + δ) ∧
      W' 10 = W 10 + comp2 (K 9) (W 9) (run K W s0 9) ((run K W s0 9).e + δ) ∧
      W' 11 = W 11 + comp3 (K 9) (W 9) (K 10) (W 10) (run K W s0 9) ((run K W s0 9).e + δ) ∧
      W' 12 = W 12 +
        comp4 (K 9) (W 9) (K 10) (W 10) (K 11) (W 11) (run K W s0 9) ((run K W s0 9).e + δ) ∧
      (∀ i, i < 13 + M → 13 ≤ i → W' i = W i) ∧
      run K W' s0' 9 = { run K W s0 9 with e := (run K W s0 9).e + δ } ∧
      (∀ m, m ≤ M → run K W' s0' (13 + m) = run K W s0 (13 + m)) := by
  have hs : run K (primedW K W s0 δ)
      (back K (primedW K W s0 δ) 8 { run K W s0 8 with d := (run K W s0 8).d + δ }) 8 =
      { run K W s0 8 with d := (run K W s0 8).d + δ } := run_back K (primedW K W s0 δ) 8 _
  have hW8 : primedW K W s0 δ 8 = W 8 := primedW_tail K W s0 δ 8 (Or.inl (by omega))
  have h9 : primedW K W s0 δ 9 = W 9 + comp1 (run K W s0 9) ((run K W s0 9).e + δ) := by
    rfl
  have h10 : primedW K W s0 δ 10 =
      W 10 + comp2 (K 9) (W 9) (run K W s0 9) ((run K W s0 9).e + δ) := by
    rfl
  have h11 : primedW K W s0 δ 11 =
      W 11 + comp3 (K 9) (W 9) (K 10) (W 10) (run K W s0 9) ((run K W s0 9).e + δ) := by
    rfl
  have h12 : primedW K W s0 δ 12 = W 12 +
      comp4 (K 9) (W 9) (K 10) (W 10) (K 11) (W 11) (run K W s0 9) ((run K W s0 9).e + δ) := by
    rfl
  have htail : ∀ i, i < 13 + M → 13 ≤ i → primedW K W s0 δ i = W i :=
    fun i _ hi => primedW_tail K W s0 δ i (Or.inr hi)
  exact ⟨primedW K W s0 δ, _, hs, hW8, h9, h10, h11, h12, htail,
    A4_E8_state9 K W (primedW K W s0 δ) s0 _ δ hs hW8,
    A4_E8_gauge K W (primedW K W s0 δ) s0 _ δ hs hW8 h9 h10 h11 h12 M htail⟩


/-! # Part 1b: the two concrete witnesses

`VERIFIED_190324_W12_E18Z.json` (the baseline, "base"; chaining value `cvB`, messages `WbL`/`WbR`)
and `VERIFIED_190324_E8SUPER2.json` (`E8-SUPER #2`, "new"; chaining value `cvN`, messages `WnL`/`WnR`)
are replayed with the exact modular definitions of the prelude.  A witness is given by the sixteen
message words of each of the two messages (`L` and `R`) and a chaining value.  Each word table lists
the first 28 expanded schedule words `W_0 … W_27`; `ExpandsTo` certifies, by kernel evaluation, that
the entries beyond the sixteenth really are the message-schedule expansion of the first sixteen, so
no schedule word is taken on trust.  The numeric constants below were produced from the two JSON
files by a script; the replay theorems then re-derive every claimed register value inside the
kernel. -/

/-- Table lookup. -/
def tw (tab : List (BitVec 32)) (t : Nat) : BitVec 32 := tab.getD t 0#32

/-- The sixteen message words of a table. -/
def msg16 (tab : List (BitVec 32)) : Win16 := fun i => tab.getD i.val 0#32

/-- The table is the message-schedule expansion of its first sixteen words, up to length `N`. -/
abbrev ExpandsTo (tab : List (BitVec 32)) (N : Nat) : Prop :=
  ∀ t, t < N → 16 ≤ t → tw tab t =
    sigma1 (tw tab (t-2)) + tw tab (t-7) + sigma0 (tw tab (t-15)) + tw tab (t-16)

theorem schedAt_tab (tab : List (BitVec 32)) (N : Nat) (h : ExpandsTo tab N) :
    ∀ t, t < N → schedAt (msg16 tab) t = tw tab t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ht
    by_cases h16 : t < 16
    · rw [schedAt_lt _ t h16]
      rfl
    · rw [schedAt_ge _ t (by omega), ih (t-2) (by omega) (by omega), ih (t-7) (by omega) (by omega),
        ih (t-15) (by omega) (by omega), ih (t-16) (by omega) (by omega)]
      exact (h t ht (by omega)).symm

theorem run_tab (tab : List (BitVec 32)) (N : Nat) (h : ExpandsTo tab N) (cv : State8) (n : Nat)
    (hn : n ≤ N) : run Kc (schedAt (msg16 tab)) cv n = run Kc (tw tab) cv n :=
  run_congr Kc _ _ cv n (fun i hi => schedAt_tab tab N h i (by omega))

/-- Chaining value of the baseline witness `190324_W12_E18Z`. -/
def cvB : State8 :=
  ⟨0xd7676048#32, 0x023a5374#32, 0x1649b6af#32, 0x3ae22b95#32, 0x3646926a#32, 0xb7613125#32, 0x273ba9c7#32, 0xdf3dcd00#32⟩

/-- Chaining value of `E8-SUPER #2`. -/
def cvN : State8 :=
  ⟨0x0d85f4fc#32, 0x926c3b76#32, 0x4dc372ed#32, 0x4ce5e579#32, 0x085f4a40#32, 0x1a1f6761#32, 0x35505054#32, 0x723f4dc3#32⟩

/-- Baseline, left message: `W_0 … W_27`. -/
def WbL : List (BitVec 32) :=
  [
    0xb4eefe1c#32, 0xfb917431#32, 0x29b10c0e#32, 0x00000000#32,
    0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
    0x4bc9afd3#32, 0x71359d55#32, 0x80000408#32, 0x54cc4406#32,
    0x31a6d998#32, 0xe4051674#32, 0xc9a01073#32, 0xa720efdc#32,
    0x51b403db#32, 0x4034517d#32, 0x00000000#32, 0xd427dea0#32,
    0xe4051674#32, 0xde5189d3#32, 0xd0eedfa3#32, 0x0bb278b2#32,
    0x03a1300a#32, 0xe485660f#32, 0x295e11cb#32, 0xd90224ee#32
  ]

/-- Baseline, right message. -/
def WbR : List (BitVec 32) :=
  [
    0xb4eefe1c#32, 0xfb917431#32, 0x29b10c0e#32, 0x00000000#32,
    0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
    0xcbc9afd3#32, 0x6035bd55#32, 0x00000408#32, 0x40c80eae#32,
    0x31868998#32, 0xe4051674#32, 0xc9a01073#32, 0xa720efdc#32,
    0x40b423db#32, 0xc034517d#32, 0x00000000#32, 0xd427dea0#32,
    0xe4051674#32, 0xde5189d3#32, 0xd0eedfa3#32, 0x0bb278b2#32,
    0x09a3300a#32, 0xe485660f#32, 0x296111cb#32, 0xd90224ee#32
  ]

/-- `E8-SUPER #2`, left message. -/
def WnL : List (BitVec 32) :=
  [
    0x71ed905e#32, 0xe3a0745b#32, 0x4e23df4a#32, 0x2d5478f4#32,
    0x33646687#32, 0x1c62c73f#32, 0x81db7297#32, 0xffed4098#32,
    0xec48c9f5#32, 0x1f1b0712#32, 0x3fcd1e04#32, 0x148c4400#32,
    0xf2a6d7e0#32, 0xe425557c#32, 0xc9a01073#32, 0xa7212fdc#32,
    0x51b443db#32, 0x4034517d#32, 0x00000000#32, 0xd427dea0#32,
    0xe4051674#32, 0xde5189d3#32, 0xd0eedfa3#32, 0x0bb278b2#32,
    0xc6a89679#32, 0xda6fe552#32, 0x81700373#32, 0x7110b3f1#32
  ]

/-- `E8-SUPER #2`, right message. -/
def WnR : List (BitVec 32) :=
  [
    0x71ed905e#32, 0xe3a0745b#32, 0x4e23df4a#32, 0x2d5478f4#32,
    0x33646687#32, 0x1c62c73f#32, 0x81db7297#32, 0xffed4098#32,
    0x6c48c9f5#32, 0x0e1b2712#32, 0xbfcd1e04#32, 0x00880ea8#32,
    0xf28687e0#32, 0xe425557c#32, 0xc9a01073#32, 0xa7212fdc#32,
    0x40b463db#32, 0xc034517d#32, 0x00000000#32, 0xd427dea0#32,
    0xe4051674#32, 0xde5189d3#32, 0xd0eedfa3#32, 0x0bb278b2#32,
    0xccaa9679#32, 0xda6fe552#32, 0x017003f3#32, 0x7110b3f1#32
  ]

/-- Step-17 state of the left message (state after rounds `0..17`): `(A17,A16,A15,A14,E17,E16,E15,E14)`. -/
def s17L : State8 :=
  ⟨0xc23b42b3#32, 0xcd420365#32, 0x16dfa319#32, 0x305a4209#32, 0xa43dfa5c#32, 0x64ada895#32, 0x2d879805#32, 0xab3e0ba8#32⟩

/-- Step-17 state of the right message. -/
def s17R : State8 :=
  ⟨0xc23b42b3#32, 0xc7400365#32, 0x36d3a159#32, 0xb0524249#32, 0xa538c25f#32, 0x64adaa95#32, 0x0d879805#32, 0xab3e0ba9#32⟩


/-! ### Replay of both witnesses -/

/-- Schedule check: the 28-word table `WbL` (baseline, left message) is the message-schedule expansion of its first sixteen words (`W_t = σ1(W_{t-2}) + W_{t-7} + σ0(W_{t-15}) + W_{t-16}` for `16 ≤ t < 28`). -/
theorem WbL_expands : ExpandsTo WbL 28 := by decide +kernel
/-- Schedule check for the baseline right message. -/
theorem WbR_expands : ExpandsTo WbR 28 := by decide +kernel
/-- Schedule check for the new (`E8-SUPER #2`) left message. -/
theorem WnL_expands : ExpandsTo WnL 28 := by decide +kernel
/-- Schedule check for the new right message. -/
theorem WnR_expands : ExpandsTo WnR 28 := by decide +kernel

/-- State of the baseline left run after `n` rounds (so `A_t = (sBL (t+1)).a`, `E_t = (sBL (t+1)).e`). -/
def sBL (n : Nat) : State8 := run Kc (tw WbL) cvB n
def sBR (n : Nat) : State8 := run Kc (tw WbR) cvB n
def sNL (n : Nat) : State8 := run Kc (tw WnL) cvN n
def sNR (n : Nat) : State8 := run Kc (tw WnR) cvN n

/-- The kernel replay of the Step-17 state of the new left message. -/
theorem new_step17_L : sNL 18 = s17L := by decide +kernel
/-- The state after rounds 0..17 of the new right message is `s17R`. -/
theorem new_step17_R : sNR 18 = s17R := by decide +kernel
/-- The state after rounds 0..17 of the baseline left message is `s17L`. -/
theorem base_step17_L : sBL 18 = s17L := by decide +kernel
/-- The state after rounds 0..17 of the baseline right message is `s17R`. -/
theorem base_step17_R : sBR 18 = s17R := by decide +kernel

/-- The same replays through the genuine message schedule `schedAt` of the sixteen message words. -/
theorem new_step17_L_sched : run Kc (schedAt (msg16 WnL)) cvN 18 = s17L := by
  rw [run_tab WnL 28 WnL_expands cvN 18 (by omega)]; exact new_step17_L
/-- Schedule form, new right message. -/
theorem new_step17_R_sched : run Kc (schedAt (msg16 WnR)) cvN 18 = s17R := by
  rw [run_tab WnR 28 WnR_expands cvN 18 (by omega)]; exact new_step17_R
/-- Schedule form, baseline left message. -/
theorem base_step17_L_sched : run Kc (schedAt (msg16 WbL)) cvB 18 = s17L := by
  rw [run_tab WbL 28 WbL_expands cvB 18 (by omega)]; exact base_step17_L
/-- Schedule form, baseline right message. -/
theorem base_step17_R_sched : run Kc (schedAt (msg16 WbR)) cvB 18 = s17R := by
  rw [run_tab WbR 28 WbR_expands cvB 18 (by omega)]; exact base_step17_R

/-- The continuation of a run depends only on the state and on the words still to be consumed. -/
theorem runFrom_congr_words (K W W' : Nat → BitVec 32) (s s' : State8) (n : Nat) (hs : s = s') :
    ∀ M, (∀ i, n ≤ i → i < n + M → W i = W' i) → runFrom K W s n M = runFrom K W' s' n M := by
  intro M
  induction M with
  | zero => intro _; exact hs
  | succ M ih =>
    intro h
    show step (K (n+M)) (W (n+M)) (runFrom K W s n M) =
      step (K (n+M)) (W' (n+M)) (runFrom K W' s' n M)
    rw [ih (fun i hi1 hi2 => h i hi1 (by omega)), h (n+M) (by omega) (by omega)]

/-- **Tail invariance.**  The state pair entering round 18 is the same for the baseline and for
`E8-SUPER #2`, hence for *every* choice of the words `W18, W19, …` the two tails coincide round by
round (this is a statement about the state, not about the later schedule words of the two
messages, which differ from `W24` on). -/
theorem tail_invariance (W : Nat → BitVec 32) (M : Nat) :
    runFrom Kc W (sNL 18) 18 M = runFrom Kc W (sBL 18) 18 M ∧
    runFrom Kc W (sNR 18) 18 M = runFrom Kc W (sBR 18) 18 M := by
  rw [new_step17_L, base_step17_L, new_step17_R, base_step17_R]
  exact ⟨rfl, rfl⟩

/-- From round 16 through round 23 the complete eight-register states of the two witnesses coincide
(both messages). -/
theorem states_17_to_24_equal :
    ∀ n, n < 25 → 17 ≤ n → sNL n = sBL n ∧ sNR n = sBR n := by decide +kernel

/-- The words `W17 … W23` of the two witnesses coincide (left and right messages). -/
theorem words_17_to_23_equal :
    ∀ t, t < 24 → 17 ≤ t → tw WnL t = tw WbL t ∧ tw WnR t = tw WbR t := by decide +kernel

/-- Register-level comparison, rounds 9 … 23: every `A_t` agrees, and every `E_t` agrees except `E12`. -/
theorem registers_9_to_23_vs_base :
    ∀ t, t < 24 → 9 ≤ t →
      (sNL (t+1)).a = (sBL (t+1)).a ∧ (sNR (t+1)).a = (sBR (t+1)).a ∧
      (t ≠ 12 → (sNL (t+1)).e = (sBL (t+1)).e ∧ (sNR (t+1)).e = (sBR (t+1)).e) := by
  decide +kernel

/-- `E12` is the single register that differs: by exactly `0x4000`, for both messages. -/
theorem E12_differs_by_0x4000 :
    (sBL 13).e - (sNL 13).e = 0x4000#32 ∧ (sBR 13).e - (sNR 13).e = 0x4000#32 ∧
    (sNL 13).e = 0x08c72183#32 ∧ (sBL 13).e = 0x08c76183#32 := by decide +kernel

/-- The whole state after round 12 differs only in the `e` field. -/
theorem state13_is_e_shift :
    sNL 13 = { sBL 13 with e := (sNL 13).e } ∧ sNR 13 = { sBR 13 with e := (sNR 13).e } := by
  decide +kernel

/-- The `E12` gauge explains the difference of the two witnesses at rounds 13 … 16: the words
`W13, W14, W15, W16` of the new messages are the baseline words plus the compensations
`comp1 … comp4` of the shift `E12 ↦ E12'`. -/
theorem E12_gauge_words_L :
    tw WnL 13 = tw WbL 13 + comp1 (sBL 13) (sNL 13).e ∧
    tw WnL 14 = tw WbL 14 + comp2 (Kc 13) (tw WbL 13) (sBL 13) (sNL 13).e ∧
    tw WnL 15 = tw WbL 15 + comp3 (Kc 13) (tw WbL 13) (Kc 14) (tw WbL 14) (sBL 13) (sNL 13).e ∧
    tw WnL 16 = tw WbL 16 + comp4 (Kc 13) (tw WbL 13) (Kc 14) (tw WbL 14) (Kc 15) (tw WbL 15)
      (sBL 13) (sNL 13).e := by decide +kernel

/-- Right-message version of `E12_gauge_words_L`. -/
theorem E12_gauge_words_R :
    tw WnR 13 = tw WbR 13 + comp1 (sBR 13) (sNR 13).e ∧
    tw WnR 14 = tw WbR 14 + comp2 (Kc 13) (tw WbR 13) (sBR 13) (sNR 13).e ∧
    tw WnR 15 = tw WbR 15 + comp3 (Kc 13) (tw WbR 13) (Kc 14) (tw WbR 14) (sBR 13) (sNR 13).e ∧
    tw WnR 16 = tw WbR 16 + comp4 (Kc 13) (tw WbR 13) (Kc 14) (tw WbR 14) (Kc 15) (tw WbR 15)
      (sBR 13) (sNR 13).e := by decide +kernel

/-- The `E12` gauge theorem, applied to the baseline and `E8-SUPER #2` (left message): the runs agree
after `17 + m` rounds for all `m ≤ 7`. -/
theorem E12_gauge_instance_L :
    ∀ m, m ≤ 7 → run Kc (tw WnL) cvN (13 + 4 + m) = run Kc (tw WbL) cvB (13 + 4 + m) :=
  E_gauge_tail Kc (tw WbL) (tw WnL) cvB cvN 13 (sNL 13).e state13_is_e_shift.1
    E12_gauge_words_L.1 E12_gauge_words_L.2.1 E12_gauge_words_L.2.2.1 E12_gauge_words_L.2.2.2 7
    (by decide +kernel)

/-- Right-message version of `E12_gauge_instance_L`. -/
theorem E12_gauge_instance_R :
    ∀ m, m ≤ 7 → run Kc (tw WnR) cvN (13 + 4 + m) = run Kc (tw WbR) cvB (13 + 4 + m) :=
  E_gauge_tail Kc (tw WbR) (tw WnR) cvB cvN 13 (sNR 13).e state13_is_e_shift.2
    E12_gauge_words_R.1 E12_gauge_words_R.2.1 E12_gauge_words_R.2.2.1 E12_gauge_words_R.2.2.2 7
    (by decide +kernel)

/-! ### The `E8-SUPER #2` core, replayed -/

/-- The sixteen values of `core_front` of the JSON file, re-derived from the replay. -/
theorem new_core_front_values :
    (sNL 5).a = 0xd614219a#32 ∧ (sNL 6).a = 0x1fea9e05#32 ∧ (sNL 7).a = 0xd736b916#32 ∧
    (sNL 8).a = 0xf0b4f3e8#32 ∧ (sNL 9).e = 0xd2b083b0#32 ∧ (sNL 10).e = 0xb2d3f140#32 ∧
    (sNL 11).e = 0x78c59f89#32 ∧ (sNL 12).e = 0xd1bddb6a#32 ∧ (sNL 13).e = 0x08c72183#32 ∧
    (sNL 14).e = 0x5bf933d9#32 ∧ tw WnL 12 = 0xf2a6d7e0#32 ∧ tw WnL 13 = 0xe425557c#32 ∧
    tw WnL 14 = 0xc9a01073#32 ∧ tw WnL 15 = 0xa7212fdc#32 ∧ tw WnL 16 = 0x51b443db#32 ∧
    tw WnL 17 = 0x4034517d#32 := by decide +kernel

/-- `E8_old → E8_new`: the two witnesses use `E8 = 0x93b081f8` and `E8 = 0xd2b083b0` (left message;
the right message has the same XOR difference `0x41000248`, and `E8_R = E8_L ^ 2^31`). -/
theorem E8_old_new :
    (sBL 9).e = 0x93b081f8#32 ∧ (sNL 9).e = 0xd2b083b0#32 ∧
    (sBL 9).e ^^^ (sNL 9).e = 0x41000248#32 ∧ (sBR 9).e ^^^ (sNR 9).e = 0x41000248#32 ∧
    (sNR 9).e = (sNL 9).e ^^^ 0x80000000#32 := by decide +kernel

/-- The backward-solve identities of the construction: `A4 = E8 - (A8 - T2_8)` (because
`E8 = A4 + T1_8` and `A8 = T1_8 + T2_8`) and `W12 = E12 - A8 - E8 - Σ1(E11) - Ch(E11,E10,E9) - K12`
(the `h`-slot compensation of round 12). -/
theorem new_backsolve_A4_W12 :
    (sNL 5).a = (sNL 9).e - ((sNL 9).a - T2 (sNL 8)) ∧
    tw WnL 12 = (sNL 13).e - (sNL 9).a - (sNL 9).e - bigSigma1 (sNL 12).e -
      ch32 (sNL 12).e (sNL 11).e (sNL 10).e - Kc 12 ∧
    (sNR 5).a = (sNR 9).e - ((sNR 9).a - T2 (sNR 8)) ∧
    tw WnR 12 = (sNR 13).e - (sNR 9).a - (sNR 9).e - bigSigma1 (sNR 12).e -
      ch32 (sNR 12).e (sNR 11).e (sNR 10).e - Kc 12 := by decide +kernel

/-! ### The sixteen replay checks stored in `VERIFIED_190324_E8SUPER2.json` -/

/-- JSON check: `W16 = 0x51b443db` and `W17 = 0x4034517d` of the new left message; the right words differ by `dW16 = 0xef002000` and `dW17 = 0x80000000`. -/
theorem json_w16_w17_match :
    tw WnL 16 = 0x51b443db#32 ∧ tw WnR 16 = tw WnL 16 + 0xef002000#32 ∧
    tw WnL 17 = 0x4034517d#32 ∧ tw WnR 17 = tw WnL 17 + 0x80000000#32 := by decide +kernel

/-- JSON check: `dW18 … dW23 = 0`. -/
theorem json_dw18_23_zero : ∀ t, t < 24 → 18 ≤ t → tw WnL t = tw WnR t := by decide +kernel

/-- JSON check: `dW24 = 0x06020000`, `dW25 = 0`, `dW27 = 0`. -/
theorem json_dw24_25_27 :
    tw WnR 24 - tw WnL 24 = 0x06020000#32 ∧ tw WnL 25 = tw WnR 25 ∧ tw WnL 27 = tw WnR 27 := by
  decide +kernel

/-- JSON check: `σ0(W16_R) - σ0(W16_L) = -0x06020000` and `σ0(W17_R) - σ0(W17_L) = -0xef002000`. -/
theorem json_ds0_w16_w17 :
    sigma0 (tw WnR 16) - sigma0 (tw WnL 16) = 0#32 - 0x06020000#32 ∧
    sigma0 (tw WnR 17) - sigma0 (tw WnL 17) = 0#32 - 0xef002000#32 := by decide +kernel

/-- JSON check (front): the `A16` difference, modular and XOR, equals the baseline's; the sign bit of `A17 ^ A16` equals the baseline's; both messages share the state after round 7; `dA17 = 0`, `dA18 = 0x80000000`, `dE18 = 0`. -/
theorem json_front_checks :
    ((sNR 17).a - (sNL 17).a = (sBR 17).a - (sBL 17).a) ∧
    ((sNL 17).a ^^^ (sNR 17).a = (sBL 17).a ^^^ (sBR 17).a) ∧
    (((sNL 18).a ^^^ (sNL 17).a) >>> 31 = ((sBL 18).a ^^^ (sBL 17).a) >>> 31) ∧
    sNL 8 = sNR 8 ∧
    (sNR 19).a - (sNL 19).a = 0x80000000#32 ∧ (sNR 19).e - (sNL 19).e = 0#32 ∧
    (sNR 18).a - (sNL 18).a = 0#32 := by decide +kernel

/-- JSON check: `A_t` and `E_t` of the new witness equal those of the baseline bit for bit for `t = 14 … 18`, both messages. -/
theorem json_steps_14_18_bit_exact :
    ∀ t, t < 19 → 14 ≤ t →
      (sNL (t+1)).a = (sBL (t+1)).a ∧ (sNR (t+1)).a = (sBR (t+1)).a ∧
      (sNL (t+1)).e = (sBL (t+1)).e ∧ (sNR (t+1)).e = (sBR (t+1)).e := by decide +kernel

/-- JSON check: for `t = 9 … 18` the right-minus-left differences of `A_t` and `E_t` of the new witness equal those of the baseline. -/
theorem json_steps_9_18_differences_equal :
    ∀ t, t < 19 → 9 ≤ t →
      (sNR (t+1)).a - (sNL (t+1)).a = (sBR (t+1)).a - (sBL (t+1)).a ∧
      (sNR (t+1)).e - (sNL (t+1)).e = (sBR (t+1)).e - (sBL (t+1)).e := by decide +kernel

/-! ### The `E8` neutral gauge of the new witness: which shifts are pair-neutral? -/

/-- The four compensations of an `e`-shift `e ↦ e'` at the rounds `n … n+3` of the run `(K, W)`
from the state `s` (reached after `n` rounds). -/
def compsAt (K W : Nat → BitVec 32) (s : State8) (n : Nat) (e' : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  (comp1 s e', comp2 (K n) (W n) s e', comp3 (K n) (W n) (K (n+1)) (W (n+1)) s e',
    comp4 (K n) (W n) (K (n+1)) (W (n+1)) (K (n+2)) (W (n+2)) s e')

/-- `m` is a **pair-neutral `E8` shift** of `E8-SUPER #2`: shifting `E8 ↦ E8 ^ m` in both runs
(`E7`, `E6` and everything else fixed) needs the same compensation of `W9, W10, W11, W12` in the
left and in the right run, i.e. the message differences `dW9 … dW12` are kept. -/
def e8Neutral (m : BitVec 32) : Bool :=
  decide (compsAt Kc (tw WnL) (sNL 9) 9 ((sNL 9).e ^^^ m) =
    compsAt Kc (tw WnR) (sNR 9) 9 ((sNR 9).e ^^^ m))

/-- All 32 shifts supported on the bits `{3, 9, 19, 29, 30}` are pair-neutral. -/
theorem e8_neutral_subspace : subAll 0x60080208#32 e8Neutral 32 0#32 = true := by decide +kernel

/-- Mask form of `e8_neutral_subspace`: every shift supported on the bits `{3, 9, 19, 29, 30}` is pair-neutral. -/
theorem e8_neutral_of_mask (m : BitVec 32) (hm : m &&& ~~~0x60080208#32 = 0#32) :
    e8Neutral m = true := subAll_all _ _ e8_neutral_subspace m hm

/-- Exactly the single-bit shifts of bits `3, 9, 19, 29, 30` are pair-neutral (the bits `6, 14, 24`
that pass the `S1` and `Ch11` tests alone are not: they fail at round 10, where `E9_L ≠ E9_R`). -/
theorem e8_neutral_single_bits :
    (List.range 32).filter (fun i => e8Neutral (unit i)) = [3, 9, 19, 29, 30] := by decide +kernel

/-- The `W12`-side differential condition `dW27 = 0`, i.e. `σ0(W12_R) - σ0(W12_L) = -(W11_R - W11_L)`,
after the shift `E8 ↦ E8 ^ m` (the `W12` word moves by `E8 - E8'`, both messages alike). -/
def dW27ok (m : BitVec 32) : Bool :=
  decide (sigma0 (tw WnR 12 + (compsAt Kc (tw WnL) (sNL 9) 9 ((sNL 9).e ^^^ m)).2.2.2) -
      sigma0 (tw WnL 12 + (compsAt Kc (tw WnL) (sNL 9) 9 ((sNL 9).e ^^^ m)).2.2.2) =
    0#32 - (tw WnR 11 - tw WnL 11))

/-- At the witness itself (shift `0`) the `dW27 = 0` condition holds. -/
theorem dW27_holds_at_witness : dW27ok 0#32 = true := by decide +kernel

/-- Inside the 5-bit neutral subspace the witness is isolated: every nonzero pair-neutral shift
destroys `dW27 = 0`. -/
theorem dW27_isolated :
    subAll 0x60080208#32 (fun m => decide (m = 0#32) || !dW27ok m) 32 0#32 = true := by
  decide +kernel

/-- Compensated words of the rounds `n … n+3` for the shift `e ↦ e'`. -/
def shiftW (K W : Nat → BitVec 32) (s : State8) (n : Nat) (e' : BitVec 32) : Nat → BitVec 32 :=
  fun i =>
    if i = n then W n + (compsAt K W s n e').1
    else if i = n + 1 then W (n+1) + (compsAt K W s n e').2.1
    else if i = n + 2 then W (n+2) + (compsAt K W s n e').2.2.1
    else if i = n + 3 then W (n+3) + (compsAt K W s n e').2.2.2
    else W i

/-- `A4`/`E8` gauge, replayed in the kernel for both messages and for every shift of the neutral
subspace: with `A4` moved by `δ = E8' - E8` and `W9 … W12` compensated, the state after round 12 is
exactly the original one (rounds 8 … 12 are replayed from the state after round 7), the shifts `δ`
of the two messages coincide, and the compensated differences `dW9 … dW12` equal the original
ones. -/
def a4E8GaugeOK (m : BitVec 32) : Bool :=
  let eL := (sNL 9).e ^^^ m
  let eR := (sNR 9).e ^^^ m
  let WL' := shiftW Kc (tw WnL) (sNL 9) 9 eL
  let WR' := shiftW Kc (tw WnR) (sNR 9) 9 eR
  decide (runFrom Kc WL' { sNL 8 with d := (sNL 8).d + (eL - (sNL 9).e) } 8 5 = sNL 13) &&
  decide (runFrom Kc WR' { sNR 8 with d := (sNR 8).d + (eR - (sNR 9).e) } 8 5 = sNR 13) &&
  decide (eL - (sNL 9).e = eR - (sNR 9).e) &&
  decide (WR' 9 - WL' 9 = tw WnR 9 - tw WnL 9) &&
  decide (WR' 10 - WL' 10 = tw WnR 10 - tw WnL 10) &&
  decide (WR' 11 - WL' 11 = tw WnR 11 - tw WnL 11) &&
  decide (WR' 12 - WL' 12 = tw WnR 12 - tw WnL 12)

/-- The `A4`/`E8` gauge replays in the kernel, for both messages, for all 32 shifts of the neutral subspace. -/
theorem a4_e8_gauge_subspace : subAll 0x60080208#32 a4E8GaugeOK 32 0#32 = true := by
  decide +kernel


/-! # Part 2: the Round-18/19/20 tail model and the `S18_E_MASK` question

Concrete Step-17 state pair of `E8-SUPER #2` (state after rounds `0..17`, i.e. `(A17,A16,A15,A14,
E17,E16,E15,E14)`).  Part 1 proves that these two constants are exactly the states reached by the
two messages of `VERIFIED_190324_E8SUPER2.json`. -/

/-! ## 2.A `Ch` differences as explicit affine expressions in the masked inputs -/

/-- A perturbation `x` of the `f`-argument and `z` of the `g`-argument of `Ch`: the resulting change
of `Ch(e, f, g)` is an explicit affine expression in `e &&& x` and `e &&& z`. -/
theorem ch_diff_form (e fL gL x z : BitVec 32) :
    ch32 e (fL ^^^ x) (gL ^^^ z) - ch32 e fL gL =
      (e &&& x) - 2#32 * ((e &&& x) &&& fL) + z - (e &&& z) - 2#32 * (z &&& gL)
        + 2#32 * ((e &&& z) &&& gL) := by
  have A1 : e &&& (fL ^^^ x) = (e &&& fL) + (e &&& x) - 2#32 * ((e &&& x) &&& fL) := by
    have h := xor_add_and (e &&& fL) (e &&& x)
    have b1 : (e &&& fL) ^^^ (e &&& x) = e &&& (fL ^^^ x) := by bvb3 e fL x
    have b2 : (e &&& fL) &&& (e &&& x) = (e &&& x) &&& fL := by bvb3 e fL x
    rw [b1, b2] at h
    grind
  have A2 : ~~~e &&& (gL ^^^ z) = (~~~e &&& gL) + (~~~e &&& z) - 2#32 * ((~~~e &&& z) &&& gL) := by
    have h := xor_add_and (~~~e &&& gL) (~~~e &&& z)
    have b1 : (~~~e &&& gL) ^^^ (~~~e &&& z) = ~~~e &&& (gL ^^^ z) := by bvb3 e gL z
    have b2 : (~~~e &&& gL) &&& (~~~e &&& z) = (~~~e &&& z) &&& gL := by bvb3 e gL z
    rw [b1, b2] at h
    grind
  have A3 : ~~~e &&& z = z - (e &&& z) := by
    have h := and_split e z
    grind
  have A4 : (~~~e &&& z) &&& gL = (z &&& gL) - ((e &&& z) &&& gL) := by
    have h := and_split e (z &&& gL)
    have b1 : e &&& (z &&& gL) = (e &&& z) &&& gL := by bvb3 e z gL
    have b2 : ~~~e &&& (z &&& gL) = (~~~e &&& z) &&& gL := by bvb3 e z gL
    rw [b1, b2] at h
    grind
  rw [ch32_add, ch32_add, A1, A2, A4, A3]
  grind

/-! ## 2.B Step 19: the exact solution set of `dCh19 = 0xfffc0200` -/

/-- `dCh19(e)`: the change of `Ch(e18, E17, E16)` between the right and the left run, for the common
register value `e = E18` (`dE18 = 0`). -/
def dCh19 (e : BitVec 32) : BitVec 32 :=
  ch32 e s17R.e s17R.f - ch32 e s17L.e s17L.f

/-- `dCh19` as an explicit expression in the two masked inputs `e & 0x01053803` and `e & 0x200` (the bit positions where the two Step-17 states differ in `e` and in `f`). -/
theorem dCh19_form (e : BitVec 32) :
    dCh19 e = (e &&& 0x01053803#32) - 2#32 * ((e &&& 0x01053803#32) &&& 0xa43dfa5c#32)
      + 0x200#32 - (e &&& 0x200#32) - 2#32 * (0x200#32 &&& 0x64ada895#32)
      + 2#32 * ((e &&& 0x200#32) &&& 0x64ada895#32) := by
  have h1 : s17R.e = 0xa43dfa5c#32 ^^^ 0x01053803#32 := by decide
  have h2 : s17R.f = 0x64ada895#32 ^^^ 0x200#32 := by decide
  have h3 : s17L.e = 0xa43dfa5c#32 := rfl
  have h4 : s17L.f = 0x64ada895#32 := rfl
  unfold dCh19
  rw [h1, h2, h3, h4]
  exact ch_diff_form e _ _ _ _

def n1Chk (p q : BitVec 32) : Bool :=
  !(decide ((p - 2#32 * (p &&& 0xa43dfa5c#32) + 0x200#32 - q - 2#32 * (0x200#32 &&& 0x64ada895#32)
      + 2#32 * (q &&& 0x64ada895#32)) = 0xfffc0200#32)) ||
    (decide (p = 0x00040000#32) && decide (q = 0#32))

/-- Kernel enumeration over all pairs of submasks `(p, q)` of `0x01053803` and `0x200`: the masked Step-19 equation holds only for `p = 0x00040000`, `q = 0`. -/
theorem n1_enum :
    subAll 0x01053803#32 (fun p => subAll 0x200#32 (fun q => n1Chk p q) 32 0#32) 32 0#32 = true := by
  decide +kernel

/-- **Step 19, exact.** `dCh19(e) = 0xfffc0200` holds iff `e18 &&& 0x01053a03 = 0x00040000`. -/
theorem dCh19_solution (e : BitVec 32) :
    dCh19 e = 0xfffc0200#32 ↔ (e &&& 0x01053a03#32) = 0x00040000#32 := by
  have hx : (0x01053803#32 : BitVec 32) &&& ~~~(0x01053803#32) = 0#32 := by decide
  have hz : (0x200#32 : BitVec 32) &&& ~~~(0x200#32) = 0#32 := by decide
  have hxm : (0x01053803#32 : BitVec 32) &&& ~~~(0x01053a03#32) = 0#32 := by decide
  have hzm : (0x200#32 : BitVec 32) &&& ~~~(0x01053a03#32) = 0#32 := by decide
  have hM : (0x01053a03#32 : BitVec 32) = 0x01053803#32 ||| 0x200#32 := by decide
  rw [dCh19_form]
  constructor
  · intro h
    have h1 := subAll_all _ _ n1_enum (e &&& 0x01053803#32) (and_not_self e _)
    have h2 := subAll_all _ _ h1 (e &&& 0x200#32) (and_not_self e _)
    simp only [n1Chk, decide_eq_true h, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at h2
    obtain ⟨hp, hq⟩ := h2
    rw [hM, and_or_distrib, hp, hq]; decide
  · intro h
    have hp : e &&& 0x01053803#32 = 0x00040000#32 := by
      rw [← and_mask_absorb e 0x01053a03#32 0x01053803#32 hxm, h]; decide
    have hq : e &&& 0x200#32 = 0#32 := by
      rw [← and_mask_absorb e 0x01053a03#32 0x200#32 hzm, h]; decide
    rw [hp, hq]; decide


/-! ## 2.C The Round-18/19/20 predicates

These are, literally, the predicates of `post_sat_gpu_tail_cert_v81.cu`
(`kernel_mode1a_exhaustive_r18`, `kernel_mode1b_cluster_r19_20`): `st1 = s17L`, `st2 = s17R`,
`a1 = sha_step(st1, K18, w18)`, `a2 = sha_step(st2, K18, w18)`; the **R18 pass** is
`a2.a - a1.a == dA18 && a1.e == a2.e` followed by (with `w19 = 0`)
`b1_0.a == b2_0.a && b2_0.e - b1_0.e == D19`; the **R19 hit** is
`c1_0.a == c2_0.a && c2_0.e - c1_0.e == Z` (with `w20 = 0`); the `S18_E_MASK` test is
`(e18 & 0x01153a43) == 0x00140040` on `e18 = E18` of the left run.  The differences do not depend on
`w20` (resp. `w19`), which is why `0` is used there. -/

def sL18 (w18 : BitVec 32) : State8 := step (Kc 18) w18 s17L
def sR18 (w18 : BitVec 32) : State8 := step (Kc 18) w18 s17R
def sL19 (w18 w19 : BitVec 32) : State8 := step (Kc 19) w19 (sL18 w18)
def sR19 (w18 w19 : BitVec 32) : State8 := step (Kc 19) w19 (sR18 w18)
def sL20 (w18 w19 w20 : BitVec 32) : State8 := step (Kc 20) w20 (sL19 w18 w19)
def sR20 (w18 w19 w20 : BitVec 32) : State8 := step (Kc 20) w20 (sR19 w18 w19)

/-- `R18` pass: `dA18 = 0x80000000`, `dE18 = 0`, `dA19 = 0`, `dE19 = D19 = 0xfff00040`. -/
abbrev R18 (w18 : BitVec 32) : Prop :=
  (sR18 w18).a - (sL18 w18).a = 0x80000000#32 ∧ (sL18 w18).e = (sR18 w18).e ∧
  (sL19 w18 0#32).a = (sR19 w18 0#32).a ∧ (sR19 w18 0#32).e - (sL19 w18 0#32).e = 0xfff00040#32

/-- `R19` hit: `dA20 = 0`, `dE20 = Z = 0xf9fe0000`. -/
abbrev R19 (w18 w19 : BitVec 32) : Prop :=
  (sL20 w18 w19 0#32).a = (sR20 w18 w19 0#32).a ∧
  (sR20 w18 w19 0#32).e - (sL20 w18 w19 0#32).e = 0xf9fe0000#32

/-- The proposed `S18_E_MASK` / `S18_E_VAL` test on `E18`. -/
abbrev EMask (w18 : BitVec 32) : Prop := ((sL18 w18).e &&& 0x01153a43#32) = 0x00140040#32

/-- The `S18_A_MASK` / `S18_A_VAL` test on `A18`. -/
abbrev AMask (w18 : BitVec 32) : Prop := ((sL18 w18).a &&& 0x0a020000#32) = 0x02020000#32

/-- The pre-v8.1 mask that Step 19 alone forces. -/
abbrev EMaskOld (w18 : BitVec 32) : Prop := ((sL18 w18).e &&& 0x01053a03#32) = 0x00040000#32

/-! ### One-round difference formulas -/

/-- The `e` register of the next state: the difference of two runs is the sum of the differences of `d`, `h`, `Σ1(e)` and `Ch(e,f,g)` (the word and the constant cancel). -/
theorem step_e_diff (sa sb : State8) (k w : BitVec 32) :
    (step k w sb).e - (step k w sa).e =
      (sb.d - sa.d) + (sb.h - sa.h) + (bigSigma1 sb.e - bigSigma1 sa.e) +
        (ch32 sb.e sb.f sb.g - ch32 sa.e sa.f sa.g) := by
  unfold step T1
  grind

/-- The new `e` register is affine in the message word: `e'(w) = e'(0) + w`. -/
theorem step_e_add_w (k w : BitVec 32) (s : State8) : (step k w s).e = (step k 0#32 s).e + w := by
  unfold step T1
  grind

/-- Round 19: with equal `E18`, `dE19 = dA15 + dE15 + dCh19`. -/
theorem dE19_formula (w18 w19 : BitVec 32) (h : (sL18 w18).e = (sR18 w18).e) :
    (sR19 w18 w19).e - (sL19 w18 w19).e = 0x1ff3fe40#32 + 0xe0000000#32 + dCh19 (sL18 w18).e := by
  unfold sR19 sL19
  rw [step_e_diff]
  have hs : bigSigma1 (sR18 w18).e - bigSigma1 (sL18 w18).e = 0#32 := by rw [← h]; grind
  have e1 : (sR18 w18).d - (sL18 w18).d = 0x1ff3fe40#32 := by
    show s17R.c - s17L.c = _; decide
  have e2 : (sR18 w18).h - (sL18 w18).h = 0xe0000000#32 := by
    show s17R.g - s17L.g = _; decide
  have e3 : ch32 (sR18 w18).e (sR18 w18).f (sR18 w18).g - ch32 (sL18 w18).e (sL18 w18).f (sL18 w18).g
      = dCh19 (sL18 w18).e := by
    unfold dCh19
    rw [← h]
    rfl
  rw [e1, e2, hs, e3]
  grind

/-- Round 20: `dE20 = dA16 + dE16 + (Σ1(E19_R) - Σ1(E19_L)) + dCh20`. -/
theorem dE20_formula (w18 w19 : BitVec 32) (h : (sL18 w18).e = (sR18 w18).e) :
    (sR20 w18 w19 0#32).e - (sL20 w18 w19 0#32).e =
      0xf9fe0000#32 + 0x200#32 + (bigSigma1 (sR19 w18 w19).e - bigSigma1 (sL19 w18 w19).e) +
        (ch32 (sR19 w18 w19).e (sL18 w18).e s17R.e - ch32 (sL19 w18 w19).e (sL18 w18).e s17L.e) := by
  unfold sR20 sL20
  rw [step_e_diff]
  have e1 : (sR19 w18 w19).d - (sL19 w18 w19).d = 0xf9fe0000#32 := by
    show s17R.b - s17L.b = _; decide
  have e2 : (sR19 w18 w19).h - (sL19 w18 w19).h = 0x200#32 := by
    show s17R.f - s17L.f = _; decide
  have f1 : (sR19 w18 w19).f = (sL18 w18).e := by rw [h]; rfl
  have f2 : (sL19 w18 w19).f = (sL18 w18).e := rfl
  have g1 : (sR19 w18 w19).g = s17R.e := rfl
  have g2 : (sL19 w18 w19).g = s17L.e := rfl
  rw [e1, e2, f1, f2, g1, g2]

/-- **Step 19 forces the old mask (exactly).**  Every `R18` pass has
`E18 &&& 0x01053a03 = 0x00040000`. -/
theorem R18_forces_old_mask (w18 : BitVec 32) (h : R18 w18) : EMaskOld w18 := by
  obtain ⟨_, he, _, hd⟩ := h
  have h19 := dE19_formula w18 0#32 he
  rw [hd] at h19
  have hT : dCh19 (sL18 w18).e = 0xfffc0200#32 := by
    have : dCh19 (sL18 w18).e = 0xfff00040#32 - (0x1ff3fe40#32 + 0xe0000000#32) := by
      rw [h19]; grind
    rw [this]; decide
  exact (dCh19_solution _).1 hT

/-- `&&&` distributes over `^^^`. -/
theorem xor_and_distrib (a b c : BitVec 32) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  bvb3 a b c

/-- Step 19 leaves bits 6 and 20 of `E18` completely free: flipping them neither creates nor destroys
the Step-19 solution. -/
theorem step19_bits_6_20_free (e : BitVec 32) :
    dCh19 e = 0xfffc0200#32 ↔ dCh19 (e ^^^ 0x00100040#32) = 0xfffc0200#32 := by
  rw [dCh19_solution, dCh19_solution]
  have h : (e ^^^ 0x00100040#32) &&& 0x01053a03#32 = e &&& 0x01053a03#32 := by
    rw [xor_and_distrib]
    have h2 : (0x00100040#32 &&& 0x01053a03#32) = 0#32 := by decide
    rw [h2, BitVec.xor_zero]
  rw [h]

/-- The Step-19 solution set is non-empty (the `step19_dch19_sat` check): e.g. `e = 0x00040000`. -/
theorem step19_solution_exists : ∃ e, dCh19 e = 0xfffc0200#32 := ⟨0x00040000#32, by decide⟩


/-! ## 2.D Step 20 forces `E18[6] = E18[20] = 1` in the clean-carry case -/

/-- `(~y & f) ^ (d & f) = ~(y ^ d) & f`. -/
theorem aux_nxor_and (y d f : BitVec 32) :
    (~~~y &&& f) ^^^ (d &&& f) = ~~~(y ^^^ d) &&& f := by bvb3 y d f

/-- `(~y & f) & (d & f) = (~y & d) & f`. -/
theorem aux_nxor_and2 (y d f : BitVec 32) :
    (~~~y &&& f) &&& (d &&& f) = (~~~y &&& d) &&& f := by bvb3 y d f

/-- `y & (d & f) = (y & d) & f`. -/
theorem aux_and_assoc (y d f : BitVec 32) : y &&& (d &&& f) = (y &&& d) &&& f := by bvb3 y d f

/-- `~y & (d & f) = (~y & d) & f`. -/
theorem aux_nand_assoc (y d f : BitVec 32) : ~~~y &&& (d &&& f) = (~~~y &&& d) &&& f := by
  bvb3 y d f

/-- `(y & d) & e = (y & d) & (e & d)`. -/
theorem aux_and_mask_dup (y e d : BitVec 32) : (y &&& d) &&& e = (y &&& d) &&& (e &&& d) := by
  bvb3 y e d

/-- Perturbing the first argument of `Ch` by `d` and the third by `x`: explicit affine expression in
the masked inputs `y &&& d`, `y &&& x`, `e &&& d`. -/
theorem ch_diff_form2 (y e fL x d : BitVec 32) :
    ch32 (y ^^^ d) e (fL ^^^ x) - ch32 y e fL =
      (d &&& e) - 2#32 * ((y &&& d) &&& e) - (d &&& (fL ^^^ x)) +
        2#32 * ((y &&& d) &&& (fL ^^^ x)) + x - (y &&& x) - 2#32 * (x &&& fL) +
        2#32 * ((y &&& x) &&& fL) := by
  have B1 : (y ^^^ d) &&& e = (y &&& e) + (d &&& e) - 2#32 * ((y &&& d) &&& e) := by
    have h := xor_add_and (y &&& e) (d &&& e)
    have b1 : (y &&& e) ^^^ (d &&& e) = (y ^^^ d) &&& e := by bvb3 y d e
    have b2 : (y &&& e) &&& (d &&& e) = (y &&& d) &&& e := by bvb3 y d e
    rw [b1, b2] at h
    grind
  have B2 : ~~~(y ^^^ d) &&& (fL ^^^ x) =
      (~~~y &&& (fL ^^^ x)) + (d &&& (fL ^^^ x)) - 2#32 * ((~~~y &&& d) &&& (fL ^^^ x)) := by
    have h := xor_add_and (~~~y &&& (fL ^^^ x)) (d &&& (fL ^^^ x))
    rw [aux_nxor_and y d (fL ^^^ x), aux_nxor_and2 y d (fL ^^^ x)] at h
    grind
  have B4 : (~~~y &&& d) &&& (fL ^^^ x) = (d &&& (fL ^^^ x)) - ((y &&& d) &&& (fL ^^^ x)) := by
    have h := and_split y (d &&& (fL ^^^ x))
    rw [aux_and_assoc y d (fL ^^^ x), aux_nand_assoc y d (fL ^^^ x)] at h
    grind
  have B5 : ~~~y &&& (fL ^^^ x) = (~~~y &&& fL) + (~~~y &&& x) - 2#32 * ((~~~y &&& x) &&& fL) := by
    have h := xor_add_and (~~~y &&& fL) (~~~y &&& x)
    have b1 : (~~~y &&& fL) ^^^ (~~~y &&& x) = ~~~y &&& (fL ^^^ x) := by bvb3 y fL x
    have b2 : (~~~y &&& fL) &&& (~~~y &&& x) = (~~~y &&& x) &&& fL := by bvb3 y fL x
    rw [b1, b2] at h
    grind
  have B6 : ~~~y &&& x = x - (y &&& x) := by
    have h := and_split y x
    grind
  have B7 : (~~~y &&& x) &&& fL = (x &&& fL) - ((y &&& x) &&& fL) := by
    have h := and_split y (x &&& fL)
    rw [aux_and_assoc y x fL, aux_nand_assoc y x fL] at h
    grind
  rw [ch32_add, ch32_add, B1, B2, B4, B5, B7, B6]
  grind

/-- The explicit Step-20 `Ch` change in the clean case, in the three masked quantities
`a = y &&& 0x00100040`, `a2 = y &&& 0x01053803`, `c = e &&& 0x00100040`. -/
def Gch (a a2 c : BitVec 32) : BitVec 32 :=
  c - 2#32 * (a &&& c) - (0x00100040#32 &&& 0xa538c25f#32) + 2#32 * (a &&& 0xa538c25f#32) +
    0x01053803#32 - a2 - 2#32 * (0x01053803#32 &&& 0xa43dfa5c#32) +
    2#32 * (a2 &&& 0xa43dfa5c#32)

/-- The Step-20 `Ch` change in the clean case, `Ch(y ^ 0x00100040, e, E17_R) - Ch(y, e, E17_L)`, as `Gch` of the three masked quantities. -/
theorem dCh20_form (y e : BitVec 32) :
    ch32 (y ^^^ 0x00100040#32) e s17R.e - ch32 y e s17L.e =
      Gch (y &&& 0x00100040#32) (y &&& 0x01053803#32) (e &&& 0x00100040#32) := by
  have h1 : s17R.e = 0xa43dfa5c#32 ^^^ 0x01053803#32 := by decide
  have h2 : s17L.e = 0xa43dfa5c#32 := rfl
  rw [h1, h2, ch_diff_form2]
  unfold Gch
  have c1 : (0x00100040#32 &&& e) = (e &&& 0x00100040#32) := BitVec.and_comm _ _
  have c2 := aux_and_mask_dup y e 0x00100040#32
  have c3 : (0xa43dfa5c#32 ^^^ 0x01053803#32) = 0xa538c25f#32 := by decide
  rw [c1, c2, c3]

/-- In the clean case `y_6 = 0, y_20 = 1` adding `D19 = 0xfff00040` is the XOR with the two bits
`0x00100040`. -/
theorem clean_add_is_xor (y : BitVec 32) (hy : y &&& 0x00100040#32 = 0x00100000#32) :
    y + 0xfff00040#32 = y ^^^ 0x00100040#32 := by
  have h := xor_add_and y 0x00100040#32
  rw [hy] at h
  grind

def n3Chk (sb a2 c : BitVec 32) : Bool :=
  !(decide (0x200#32 + (0x6201#32 - 2#32 * sb) + Gch 0x00100000#32 a2 c = 0#32)) ||
    decide (c = 0x00100040#32)

/-- Kernel enumeration over all submasks `(sb, a2, c)` of `0x6201`, `0x01053803`, `0x00100040`: the masked Step-20 equation holds only for `c = 0x00100040`. -/
theorem n3_enum :
    subAll 0x6201#32 (fun sb => subAll 0x01053803#32
      (fun a2 => subAll 0x00100040#32 (fun c => n3Chk sb a2 c) 32 0#32) 32 0#32) 32 0#32 = true := by
  decide +kernel

/-- **Step 20, clean case.**  If `y = E19_L` has `y_6 = 0` and `y_20 = 1` (so that
`E19_R = y + D19 = y ^^^ 0x00100040`) and the Step-20 `E`-equation `dE20 = Z` holds, then bits 6 and
20 of `E18` are both `1`.  No hypothesis on any other bit of `y`, `e = E18` or `Σ1(y)` is used. -/
theorem step20_clean_forces (y e : BitVec 32) (hy : y &&& 0x00100040#32 = 0x00100000#32)
    (h : 0x200#32 + (bigSigma1 (y + 0xfff00040#32) - bigSigma1 y) +
      (ch32 (y + 0xfff00040#32) e s17R.e - ch32 y e s17L.e) = 0#32) :
    e &&& 0x00100040#32 = 0x00100040#32 := by
  rw [clean_add_is_xor y hy, bigSigma1_xor, xor_sub_self, dCh20_form, hy] at h
  have hs : bigSigma1 0x00100040#32 = 0x6201#32 := by decide
  rw [hs] at h
  have h1 := subAll_all _ _ n3_enum (bigSigma1 y &&& 0x6201#32) (and_not_self _ _)
  have h2 := subAll_all _ _ h1 (y &&& 0x01053803#32) (and_not_self _ _)
  have h3 := subAll_all _ _ h2 (e &&& 0x00100040#32) (and_not_self _ _)
  simp only [n3Chk, decide_eq_true h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
  exact h3

/-- Link: an `R18` pass followed by an `R19` hit satisfies the Step-20 `E`-equation for
`y = E19_L`, `e = E18_L`. -/
theorem R19_equation (w18 w19 : BitVec 32) (h18 : R18 w18) (h19 : R19 w18 w19) :
    0x200#32 + (bigSigma1 ((sL19 w18 w19).e + 0xfff00040#32) - bigSigma1 (sL19 w18 w19).e) +
      (ch32 ((sL19 w18 w19).e + 0xfff00040#32) (sL18 w18).e s17R.e -
        ch32 (sL19 w18 w19).e (sL18 w18).e s17L.e) = 0#32 := by
  obtain ⟨_, he, _, hd⟩ := h18
  have hdE := dE20_formula w18 w19 he
  rw [h19.2] at hdE
  have hR : (sR19 w18 w19).e = (sL19 w18 w19).e + 0xfff00040#32 := by
    have a1 : (sR19 w18 w19).e = (sR19 w18 0#32).e + w19 := step_e_add_w _ _ _
    have a2 : (sL19 w18 w19).e = (sL19 w18 0#32).e + w19 := step_e_add_w _ _ _
    rw [a1, a2]
    grind
  rw [hR] at hdE
  grind

/-- **Dichotomy.**  Every `R18` pass with an `R19` hit satisfies the proposed `S18_E_MASK`, unless
`y = E19_L` is *not* in the clean case `y_6 = 0, y_20 = 1`. -/
theorem R19_mask_dichotomy (w18 w19 : BitVec 32) (h18 : R18 w18) (h19 : R19 w18 w19) :
    EMask w18 ∨ ((sL19 w18 w19).e &&& 0x00100040#32) ≠ 0x00100000#32 := by
  by_cases hc : (sL19 w18 w19).e &&& 0x00100040#32 = 0x00100000#32
  · left
    have hold := R18_forces_old_mask w18 h18
    have hforce := step20_clean_forces _ _ hc (R19_equation w18 w19 h18 h19)
    show (sL18 w18).e &&& 0x01153a43#32 = 0x00140040#32
    have e1 : (0x01153a43#32 : BitVec 32) = 0x01053a03#32 ||| 0x00100040#32 := by decide
    rw [e1, and_or_distrib]
    have hold' : (sL18 w18).e &&& 0x01053a03#32 = 0x00040000#32 := hold
    rw [hold', hforce]
    decide
  · right; exact hc

/-! ## 2.E The claim "zero false negatives" is false -/

/-- A concrete `R18` parent with an `R19` hit that violates `S18_E_MASK` (kernel-checked from the
Step-17 states of `E8-SUPER #2`): `E18 = 0x44740180` has bit 6 clear. -/
theorem S18_E_MASK_has_false_negatives :
    R18 0x03710ff0#32 ∧ R19 0x03710ff0#32 0x37bc9c3b#32 ∧ ¬ EMask 0x03710ff0#32 := by
  decide +kernel

/-- The same hit satisfies the old mask and `S18_A_MASK`: only bits 6 and 20 of the new mask fail. -/
theorem S18_E_MASK_counterexample_details :
    (sL18 0x03710ff0#32).e = 0x44740180#32 ∧ EMaskOld 0x03710ff0#32 ∧ AMask 0x03710ff0#32 ∧
    (sL19 0x03710ff0#32 0x37bc9c3b#32).e = 0xd007bfde#32 ∧
    ((sL19 0x03710ff0#32 0x37bc9c3b#32).e &&& 0x00100040#32) = 0x00000040#32 := by
  decide +kernel

/-- A second, independent false negative. -/
theorem S18_E_MASK_has_false_negatives_2 :
    R18 0x03710ff4#32 ∧ R19 0x03710ff4#32 0x273c9e3b#32 ∧ ¬ EMask 0x03710ff4#32 := by
  decide +kernel

/-- Non-vacuity of the hypotheses of the dichotomy: an `R18` pass with an `R19` hit that *does*
satisfy both masks, and which is in the clean case. -/
theorem S18_masks_nonvacuous :
    R18 0x03110fcc#32 ∧ R19 0x03110fcc#32 0x6b4b1614#32 ∧ EMask 0x03110fcc#32 ∧
    AMask 0x03110fcc#32 ∧
    ((sL19 0x03110fcc#32 0x6b4b1614#32).e &&& 0x00100040#32) = 0x00100000#32 := by
  decide +kernel

/-- Non-vacuity of `step20_clean_forces`: both of its hypotheses (`y` clean, and the Step-20 `E`
equation) are met by the `R19` hit of `S18_masks_nonvacuous` (`y = E19_L`, `e = E18_L`), and its
conclusion then holds for that hit. -/
theorem step20_clean_forces_nonvacuous :
    ∃ y e : BitVec 32, y &&& 0x00100040#32 = 0x00100000#32 ∧
      0x200#32 + (bigSigma1 (y + 0xfff00040#32) - bigSigma1 y) +
        (ch32 (y + 0xfff00040#32) e s17R.e - ch32 y e s17L.e) = 0#32 ∧
      e &&& 0x00100040#32 = 0x00100040#32 := by
  have hy := S18_masks_nonvacuous.2.2.2.2
  have h := R19_equation 0x03110fcc#32 0x6b4b1614#32 S18_masks_nonvacuous.1 S18_masks_nonvacuous.2.1
  exact ⟨_, _, hy, h, step20_clean_forces _ _ hy h⟩

/-! # Part 3: Stage 2 of `E8-SUPER #2` (the `top2` gate, the 4-HI19 cluster, the `k11` pair)

Sources: `handle_true_claw`, `phase_P1_P2_build_k4` of `r39_b31_v81_e8super2_freestanding.c`, and the
bit-exact prototype `verify_v81_e8super2_scalar_k11.c`.  Only algebraic mechanisms are proved here;
the enumeration of the 6,144 `W11` items and the full `eval_4hi19_e8s2_shared` + finisher network are
validated by C harnesses (0 / 2,048,000 and 0 / 11,520,000 mismatches) but are NOT formalised. -/

/-! ## 3.A The `top2 in {1, 2}` one-gate filter -/

/-- `top2 = (fib >> 30) & 3`, as in `handle_true_claw`. -/
def top2 (fib : BitVec 32) : BitVec 32 := (fib >>> 30) &&& 3#32

/-- The engine's gate `x1((fib >> 30) & 1, (fib >> 31) & 1)`: one XOR of the two top bits. -/
def top2Gate (fib : BitVec 32) : BitVec 32 := ((fib >>> 30) &&& 1#32) ^^^ ((fib >>> 31) &&& 1#32)

/-- `>>>` is division by a power of two on the natural-number value. -/
theorem shr_toNat (x : BitVec 32) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- **The `top2` gate.**  For every 32-bit `fib`, the one-XOR gate of bits 30 and 31 equals `1`
exactly when `top2 ∈ {1, 2}` (and equals `0` exactly when `top2 ∈ {0, 3}`). -/
theorem top2_gate_iff (fib : BitVec 32) :
    (top2Gate fib = 1#32 ↔ (top2 fib = 1#32 ∨ top2 fib = 2#32)) ∧
    (top2Gate fib = 0#32 ↔ (top2 fib = 0#32 ∨ top2 fib = 3#32)) := by
  have hn := fib.isLt
  have hq : fib.toNat / 2 ^ 30 < 4 := by omega
  have e30 : fib >>> 30 = BitVec.ofNat 32 (fib.toNat / 2 ^ 30) := by
    apply BitVec.eq_of_toNat_eq
    rw [shr_toNat, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have e31 : fib >>> 31 = BitVec.ofNat 32 (fib.toNat / 2 ^ 30 / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [shr_toNat, BitVec.toNat_ofNat]
    have : fib.toNat / 2 ^ 31 = fib.toNat / 2 ^ 30 / 2 := by omega
    rw [this]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  unfold top2Gate top2
  rw [e30, e31]
  generalize fib.toNat / 2 ^ 30 = q at hq ⊢
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;> decide

/-- Non-vacuity: the four `top2` classes all occur. -/
theorem top2_classes :
    top2Gate 0x00000000#32 = 0#32 ∧ top2Gate 0x40000000#32 = 1#32 ∧
    top2Gate 0x80000000#32 = 1#32 ∧ top2Gate 0xc0000000#32 = 0#32 := by decide

/-! ## 3.B The 4-HI19 cluster: four buckets at offsets `0x800 * j` -/

/-- A word is the disjoint union of its parts outside and inside a mask. -/
theorem or_split_mask (h M : BitVec 32) : (h &&& ~~~M) ||| (h &&& M) = h := by bvb2 h M

def clusterOK (s : BitVec 32) : Bool :=
  decide (s = 0#32 ∨ s = 0x800#32 ∨ s = 0x1000#32 ∨ s = 0x1800#32)

/-- The submasks of `0x1800` are exactly `0, 0x800, 0x1000, 0x1800` (kernel enumeration). -/
theorem cluster_free_enum : subAll 0x1800#32 clusterOK 32 0#32 = true := by decide +kernel

/-- `hi19 & ~0x01800 == 0x001a9` holds for exactly four values of `hi19`: `0x1a9 + 0x800 * j`,
`j = 0, 1, 2, 3`. -/
theorem hi19_cluster (h : BitVec 32) :
    (h &&& ~~~0x1800#32) = 0x1a9#32 ↔
      (h = 0x1a9#32 ∨ h = 0x9a9#32 ∨ h = 0x11a9#32 ∨ h = 0x19a9#32) := by
  constructor
  · intro hh
    have hs := subAll_all _ _ cluster_free_enum (h &&& 0x1800#32) (and_not_self _ _)
    have hsplit := or_split_mask h 0x1800#32
    rw [hh] at hsplit
    simp only [clusterOK, decide_eq_true_eq] at hs
    rcases hs with hs | hs | hs | hs <;> rw [hs] at hsplit <;> rw [← hsplit] <;> decide
  · intro hh
    rcases hh with rfl | rfl | rfl | rfl <;> decide

/-- The four bucket values are `0x1a9 + 0x800 * j`, pairwise distinct, and the bucket index
`(hi19 >> 11) & 3` separates them: a `hi19` value lies in exactly one bucket. -/
theorem hi19_buckets_separated :
    0x9a9#32 = 0x1a9#32 + 0x800#32 ∧ 0x11a9#32 = 0x1a9#32 + 0x1000#32 ∧
    0x19a9#32 = 0x1a9#32 + 0x1800#32 ∧
    ((0x1a9#32 >>> 11) &&& 3#32 = 0#32) ∧ ((0x9a9#32 >>> 11) &&& 3#32 = 1#32) ∧
    ((0x11a9#32 >>> 11) &&& 3#32 = 2#32) ∧ ((0x19a9#32 >>> 11) &&& 3#32 = 3#32) := by decide

/-! ## 3.C The `k11` pair: `k11_b = k11_a + 0x100`, and the shared `R` word -/

/-- Target low word of `kp` for a given `k11`: `(0x001a9 << 11) | k11`. -/
def Ttarget (k11 : BitVec 32) : BitVec 32 := (0x001a9#32 <<< 11) ||| k11

/-- `R = (cn2 - ((0x001a9 << 11) | k11)) & 0x3fffff` of `scalar_reconstruct_y_ref`. -/
def Rk (k11 cn2 : BitVec 32) : BitVec 32 := (cn2 - Ttarget k11) &&& 0x3fffff#32

def K11A : BitVec 32 := 0x6e1#32
def K11B : BitVec 32 := 0x7e1#32

/-- The two `k11` values of the paired K4 lanes: `0x7e1 = 0x6e1 + 0x100`. -/
theorem K11_pair : K11B = K11A + 0x100#32 := by decide
/-- The target low words differ by the same `0x100`. -/
theorem Ttarget_pair : Ttarget K11B = Ttarget K11A + 0x100#32 := by decide

/-- Masking with `2^k - 1` is reduction modulo `2^k` on the natural-number value. -/
theorem and_pow_sub_one_toNat (x : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (x &&& BitVec.ofNat 32 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hlt : 2 ^ k - 1 < 2 ^ 32 := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have h2 := Nat.two_pow_pos k
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]

/-- Masking with `0x7ff` is reduction modulo `2^11`. -/
theorem and_7ff_toNat (x : BitVec 32) : (x &&& 0x7ff#32).toNat = x.toNat % 2 ^ 11 :=
  and_pow_sub_one_toNat x 11 (by omega)

/-- Masking with `0x7ffff` is reduction modulo `2^19`. -/
theorem and_7ffff_toNat (x : BitVec 32) : (x &&& 0x7ffff#32).toNat = x.toNat % 2 ^ 19 :=
  and_pow_sub_one_toNat x 19 (by omega)

/-- Masking with `0x3fffff` is reduction modulo `2^22`. -/
theorem and_3fffff_toNat (x : BitVec 32) : (x &&& 0x3fffff#32).toNat = x.toNat % 2 ^ 22 :=
  and_pow_sub_one_toNat x 22 (by omega)

/-- **`R` of the second `k11` is `R` of the first minus `0x100`** (22-bit arithmetic). -/
theorem R_pair (cn2 : BitVec 32) : Rk K11B cn2 = (Rk K11A cn2 - 0x100#32) &&& 0x3fffff#32 := by
  apply BitVec.eq_of_toNat_eq
  have h := cn2.isLt
  have hA : (Ttarget K11A).toNat = 872161 := by decide
  have hB : (Ttarget K11B).toNat = 872417 := by decide
  have h256 : (0x100#32).toNat = 256 := by decide
  simp only [Rk, and_3fffff_toNat, BitVec.toNat_sub, hA, hB, h256]
  omega

/-- The engine's `r = (((cn2 - k11) >> 11) - HI19_BASE) & 0x7ffff`. -/
def rOf (k cn2 : BitVec 32) : BitVec 32 := (((cn2 - k) >>> 11) - 0x001a9#32) &&& 0x7ffff#32

/-- `R_a = (cn2 - 0x6e1) & 0x7ff`. -/
def RaLo (cn2 : BitVec 32) : BitVec 32 := (cn2 - K11A) &&& 0x7ff#32

/-- **`r_b = r_a` minus the borrow `[R_a < 0x100]`** (19-bit arithmetic): the two `k11` values can
disagree on the 19-bit `r` word only through this single borrow. -/
theorem r_pair (cn2 : BitVec 32) :
    rOf K11B cn2 = (rOf K11A cn2 - (if RaLo cn2 < 0x100#32 then 1#32 else 0#32)) &&& 0x7ffff#32 := by
  apply BitVec.eq_of_toNat_eq
  have h := cn2.isLt
  have hKA : K11A.toNat = 1761 := by decide
  have hKB : K11B.toNat = 2017 := by decide
  have h1a9 : (0x001a9#32).toNat = 425 := by decide
  have h256 : (0x100#32).toNat = 256 := by decide
  by_cases hlt : RaLo cn2 < 0x100#32
  · simp only [hlt, ↓reduceIte]
    rw [BitVec.lt_def] at hlt
    simp only [RaLo, and_7ff_toNat, BitVec.toNat_sub, hKA, h256] at hlt
    have h1 : (1#32).toNat = 1 := by decide
    simp only [rOf, and_7ffff_toNat, shr_toNat, BitVec.toNat_sub, hKA, hKB, h1a9, h1]
    omega
  · simp only [hlt, ↓reduceIte]
    rw [BitVec.lt_def] at hlt
    simp only [RaLo, and_7ff_toNat, BitVec.toNat_sub, hKA, h256] at hlt
    have h0 : (0#32).toNat = 0 := by decide
    simp only [rOf, and_7ffff_toNat, shr_toNat, BitVec.toNat_sub, hKA, hKB, h1a9, h0]
    omega

/-! ## 3.D The 12-bit sum `u + R_a` and its twin `u + R_b`, `R_b = R_a - 0x100` -/

/-- Case `R_a ≥ 0x100`: the twin sum is `s - 0x100`.  Bit-level shape of the three-op derivation
(`br9 = ~z8`, `br10 = br9 & ~z9`, `br_z = br10 & ~z10`). -/
def twinHi (s : Nat) : Bool :=
  (List.range 8).all (fun i => (s - 256).testBit i == s.testBit i) &&
  ((s - 256).testBit 8 == !s.testBit 8) &&
  ((s - 256).testBit 9 == (s.testBit 9 ^^ !s.testBit 8)) &&
  ((s - 256).testBit 10 == (s.testBit 10 ^^ (!s.testBit 8 && !s.testBit 9))) &&
  ((s - 256).testBit 11 == (s.testBit 11 ^^ (!s.testBit 8 && !s.testBit 9 && !s.testBit 10)))

/-- Case `R_a < 0x100`: the twin sum is `s + 0x700` (the low 11 bits wrap), bit 11 is complemented. -/
def twinLo (s : Nat) : Bool :=
  (List.range 8).all (fun i => (s + 1792).testBit i == s.testBit i) &&
  ((s + 1792).testBit 8 == !s.testBit 8) &&
  ((s + 1792).testBit 9 == (s.testBit 9 ^^ !s.testBit 8)) &&
  ((s + 1792).testBit 10 == (s.testBit 10 ^^ (!s.testBit 8 && !s.testBit 9))) &&
  ((s + 1792).testBit 11 == !(s.testBit 11 ^^ (!s.testBit 8 && !s.testBit 9 && !s.testBit 10)))

def twinHiAll (s : Nat) : Bool := decide (s < 256) || twinHi s
def twinLoAll (s : Nat) : Bool := decide (2304 ≤ s) || twinLo s
def bit11All (s : Nat) : Bool := s.testBit 11 == decide (2048 ≤ s)

/-- Kernel enumeration over all 4096 twelve-bit sums: the case `s ≥ 256` satisfies the bit pattern of `twinHi`. -/
theorem twinHi_all : rangeAll twinHiAll 12 0 = true := by decide +kernel
/-- Kernel enumeration over all 4096 twelve-bit sums: the case `s < 2304` satisfies the bit pattern of `twinLo`. -/
theorem twinLo_all : rangeAll twinLoAll 12 0 = true := by decide +kernel
/-- Kernel enumeration over all 4096 twelve-bit sums: bit 11 is set exactly when `s ≥ 2048`. -/
theorem bit11_all : rangeAll bit11All 12 0 = true := by decide +kernel

/-- Pointwise form of `twinHi_all`. -/
theorem twinHi_of (s : Nat) (h1 : 256 ≤ s) (h2 : s < 4096) : twinHi s = true := by
  have h := rangeAll_sound twinHiAll 12 0 twinHi_all s (Nat.zero_le _) (by omega)
  simp only [twinHiAll, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact h

/-- Pointwise form of `twinLo_all`. -/
theorem twinLo_of (s : Nat) (h2 : s < 2304) : twinLo s = true := by
  have h := rangeAll_sound twinLoAll 12 0 twinLo_all s (Nat.zero_le _) (by omega)
  simp only [twinLoAll, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact h

/-- Pointwise form of `bit11_all`. -/
theorem testBit11_of (s : Nat) (h : s < 4096) : s.testBit 11 = decide (2048 ≤ s) := by
  have h1 := rangeAll_sound bit11All 12 0 bit11_all s (Nat.zero_le _) (by omega)
  simpa [bit11All] using h1

/-- Bits of a sum of two 11-bit words: bit `i < 11` of `u + R` is bit `i` of the integer sum. -/
theorem getLsbD_add11 (u R : BitVec 11) (i : Nat) (hi : i < 11) :
    (u + R).getLsbD i = (u.toNat + R.toNat).testBit i := by
  show (u + R).toNat.testBit i = _
  rw [BitVec.toNat_add, Nat.testBit_mod_two_pow]
  simp [hi]

/-- The carry out of an 11-bit addition is bit 11 of the integer sum. -/
theorem carry11_eq (u R : BitVec 11) :
    BitVec.carry 11 u R false = (u.toNat + R.toNat).testBit 11 := by
  have hu := u.isLt
  have hR := R.isLt
  rw [testBit11_of _ (by omega)]
  simp only [BitVec.carry, Bool.toNat_false]
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hR]
  simp

/-- **The twin (`R_b = R_a - 0x100` mod `2^11`) of the 11-bit sum**, in the three-op form of the
engine: bits `0..7` are shared; `z8_b = ~z8`, `z9_b = z9 ^ br9`, `z10_b = z10 ^ br10`, and
`c11_b = (R_a >= 0x100) ? c11_a ^ br_z : ~(c11_a ^ br_z)`. -/
theorem twin_sum (u Ra : BitVec 11) :
    let zA := u + Ra
    let zB := u + (Ra - 0x100#11)
    let cA := BitVec.carry 11 u Ra false
    let cB := BitVec.carry 11 u (Ra - 0x100#11) false
    let br9 := !zA.getLsbD 8
    let br10 := br9 && !zA.getLsbD 9
    let brz := br10 && !zA.getLsbD 10
    (∀ i, i < 8 → zB.getLsbD i = zA.getLsbD i) ∧
    zB.getLsbD 8 = !zA.getLsbD 8 ∧
    zB.getLsbD 9 = (zA.getLsbD 9 ^^ br9) ∧
    zB.getLsbD 10 = (zA.getLsbD 10 ^^ br10) ∧
    cB = (if 0x100 ≤ Ra.toNat then (cA ^^ brz) else !(cA ^^ brz)) := by
  intro zA zB cA cB br9 br10 brz
  have hu := u.isLt
  have hR := Ra.isLt
  have h256 : (0x100#11).toNat = 256 := by decide
  by_cases hge : 0x100 ≤ Ra.toNat
  · have hRb : (Ra - 0x100#11).toNat = Ra.toNat - 256 := by
      rw [BitVec.toNat_sub, h256]; omega
    have hth := twinHi_of (u.toNat + Ra.toNat) (by omega) (by omega)
    simp only [twinHi, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hth
    obtain ⟨⟨⟨⟨h07, h8⟩, h9⟩, h10⟩, h11⟩ := hth
    have e : u.toNat + (Ra.toNat - 256) = u.toNat + Ra.toNat - 256 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [zA, zB, getLsbD_add11 _ _ i (by omega), hRb, e]
      exact h07 i hi
    · simp only [zA, zB, getLsbD_add11 _ _ 8 (by omega), hRb, e]; exact h8
    · simp only [zA, zB, br9, getLsbD_add11 _ _ 9 (by omega), getLsbD_add11 _ _ 8 (by omega), hRb, e]
      exact h9
    · simp only [zA, zB, br10, br9, getLsbD_add11 _ _ 10 (by omega), getLsbD_add11 _ _ 9 (by omega),
        getLsbD_add11 _ _ 8 (by omega), hRb, e]
      exact h10
    · simp only [cA, cB, brz, br10, br9, zA, carry11_eq, getLsbD_add11 _ _ 10 (by omega),
        getLsbD_add11 _ _ 9 (by omega), getLsbD_add11 _ _ 8 (by omega), hRb, e, hge, ↓reduceIte]
      simpa using h11
  · have hlt : Ra.toNat < 256 := by omega
    have hRb : (Ra - 0x100#11).toNat = Ra.toNat + 1792 := by
      rw [BitVec.toNat_sub, h256]; omega
    have hth := twinLo_of (u.toNat + Ra.toNat) (by omega)
    simp only [twinLo, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hth
    obtain ⟨⟨⟨⟨h07, h8⟩, h9⟩, h10⟩, h11⟩ := hth
    have e : u.toNat + (Ra.toNat + 1792) = u.toNat + Ra.toNat + 1792 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [zA, zB, getLsbD_add11 _ _ i (by omega), hRb, e]
      exact h07 i hi
    · simp only [zA, zB, getLsbD_add11 _ _ 8 (by omega), hRb, e]; exact h8
    · simp only [zA, zB, br9, getLsbD_add11 _ _ 9 (by omega), getLsbD_add11 _ _ 8 (by omega), hRb, e]
      exact h9
    · simp only [zA, zB, br10, br9, getLsbD_add11 _ _ 10 (by omega), getLsbD_add11 _ _ 9 (by omega),
        getLsbD_add11 _ _ 8 (by omega), hRb, e]
      exact h10
    · simp only [cA, cB, brz, br10, br9, zA, carry11_eq, getLsbD_add11 _ _ 10 (by omega),
        getLsbD_add11 _ _ 9 (by omega), getLsbD_add11 _ _ 8 (by omega), hRb, e, hge]
      simpa using h11

/-! ## 3.E The 256-lane bit-sliced prefix of `s2_prefix_e8s2_shared_u`

A `u256_t` is modelled as a function from lane numbers to bits (`V`); the C operators `^ & | ~` act
lane by lane.  `plane w b` is the bit-plane `b` of the lane words `w`. -/

abbrev V := Nat → Bool

def lzero : V := fun _ => false
def lone : V := fun _ => true
def lxor (a b : V) : V := fun l => a l ^^ b l
def land (a b : V) : V := fun l => a l && b l
def lor (a b : V) : V := fun l => a l || b l
def lnot (a : V) : V := fun l => !a l
def lxnor (a b : V) : V := fun l => !(a l ^^ b l)
def landn (a b : V) : V := fun l => a l && !b l

def plane (w : Nat → BitVec 11) (b : Nat) : V := fun l => (w l).getLsbD b

/-- One bit of the adder `u = a + cw2` (scalar `cw2` bit `ub`), specialised for the constant lane
bits `a5 = 1`, `a8 = a9 = 0` exactly as in the C prototype; returns `(u_b, carry_out)`. -/
def uCell (b : Nat) (a : V) (ub : Bool) (c : V) : V × V :=
  if b = 5 then (if ub then (c, lone) else (lnot c, c))
  else if b = 8 ∨ b = 9 then (if ub then (lnot c, c) else (c, lzero))
  else if ub then (lxnor a c, lor a c) else (lxor a c, land a c)

def uNet (a : Nat → V) (ub : Nat → Bool) : Nat → V × V
  | 0 => uCell 0 (a 0) (ub 0) lzero
  | b + 1 => uCell (b + 1) (a (b + 1)) (ub (b + 1)) (uNet a ub b).2

/-- One bit of the scalar-`R_a` adder `z = u + R_a` ("2 ops per bit"); returns `(z_b, carry_out)`. -/
def zCell (u : V) (rb : Bool) (c : V) : V × V :=
  if rb then (lxnor u c, lor u c) else (lxor u c, land u c)

def zNet (u : Nat → V) (r : Nat → Bool) : Nat → V × V
  | 0 => zCell (u 0) (r 0) lzero
  | b + 1 => zCell (u (b + 1)) (r (b + 1)) (zNet u r b).2

/-- Lane semantics of one cell of the specialised `u`-adder: the sum bit is the XOR of the three inputs and the carry is their majority; the constants `a5 = 1`, `a8 = a9 = 0` hold in lane `l`. -/
theorem uCell_lane (b : Nat) (a : V) (ub : Bool) (c : V) (l : Nat)
    (h5 : b = 5 → a l = true) (h89 : (b = 8 ∨ b = 9) → a l = false) :
    ((uCell b a ub c).1 l = (a l ^^ (ub ^^ c l))) ∧
    ((uCell b a ub c).2 l = Bool.atLeastTwo (a l) ub (c l)) := by
  unfold uCell
  by_cases hb5 : b = 5
  · have ha := h5 hb5
    simp only [hb5, ↓reduceIte]
    cases ub <;> cases hc : c l <;> simp [lnot, lone, ha, Bool.atLeastTwo, hc]
  · by_cases hb89 : b = 8 ∨ b = 9
    · have ha := h89 hb89
      simp only [hb5, hb89, ↓reduceIte]
      cases ub <;> cases hc : c l <;> simp [lnot, lzero, ha, Bool.atLeastTwo, hc]
    · simp only [hb5, hb89, ↓reduceIte]
      cases ub <;> cases ha : a l <;> cases hc : c l <;>
        simp [lxnor, lxor, lor, land, ha, hc, Bool.atLeastTwo]

/-- Lane semantics of one cell of the scalar-`R_a` `z`-adder: sum bit and majority carry. -/
theorem zCell_lane (u : V) (rb : Bool) (c : V) (l : Nat) :
    ((zCell u rb c).1 l = (u l ^^ (rb ^^ c l))) ∧
    ((zCell u rb c).2 l = Bool.atLeastTwo (u l) rb (c l)) := by
  unfold zCell
  cases rb <;> cases ha : u l <;> cases hc : c l <;>
    simp [lxnor, lxor, lor, land, ha, hc, Bool.atLeastTwo]

/-- **The `u`-adder.**  For lanes whose words have `a5 = 1`, `a8 = a9 = 0`, the specialised
bit-sliced adder computes `u = a + cw2 (mod 2^11)` bit by bit, and its carries are the true carries
of the 11-bit addition. -/
theorem uNet_correct (aw : Nat → BitVec 11) (cw : BitVec 11)
    (h5 : ∀ l, (aw l).getLsbD 5 = true) (h8 : ∀ l, (aw l).getLsbD 8 = false)
    (h9 : ∀ l, (aw l).getLsbD 9 = false) :
    ∀ b, b < 11 → ∀ l,
      (uNet (plane aw) (fun i => cw.getLsbD i) b).1 l = (aw l + cw).getLsbD b ∧
      (uNet (plane aw) (fun i => cw.getLsbD i) b).2 l = BitVec.carry (b + 1) (aw l) cw false := by
  intro b
  induction b with
  | zero =>
    intro hb l
    have h := uCell_lane 0 (plane aw 0) (cw.getLsbD 0) lzero l
      (by intro h; exact absurd h (by decide)) (by intro h; exact absurd h (by decide))
    refine ⟨?_, ?_⟩
    · show (uCell 0 (plane aw 0) (cw.getLsbD 0) lzero).1 l = _
      rw [h.1, BitVec.getLsbD_add (by omega), BitVec.carry_zero]
      rfl
    · show (uCell 0 (plane aw 0) (cw.getLsbD 0) lzero).2 l = _
      rw [h.2, BitVec.carry_succ, BitVec.carry_zero]
      rfl
  | succ b ih =>
    intro hb l
    have ihl := (ih (by omega) l).2
    have h := uCell_lane (b + 1) (plane aw (b + 1)) (cw.getLsbD (b + 1))
      (uNet (plane aw) (fun i => cw.getLsbD i) b).2 l
      (by intro hb5; rw [hb5]; exact h5 l)
      (by intro hb89; rcases hb89 with hb8 | hb9
          · rw [hb8]; exact h8 l
          · rw [hb9]; exact h9 l)
    refine ⟨?_, ?_⟩
    · show (uCell (b + 1) (plane aw (b + 1)) (cw.getLsbD (b + 1))
        (uNet (plane aw) (fun i => cw.getLsbD i) b).2).1 l = _
      rw [h.1, BitVec.getLsbD_add hb, ihl]
      rfl
    · show (uCell (b + 1) (plane aw (b + 1)) (cw.getLsbD (b + 1))
        (uNet (plane aw) (fun i => cw.getLsbD i) b).2).2 l = _
      rw [h.2, BitVec.carry_succ (b + 1), ihl]
      rfl

/-- **The scalar-`R_a` `z`-adder** (`z = u + R_a`, two gates per bit): bit `b` of the planes equals
bit `b` of `u + R_a` in every lane, and the final carry is the true carry-out. -/
theorem zNet_correct (uw : Nat → BitVec 11) (R : BitVec 11) :
    ∀ b, b < 11 → ∀ l,
      (zNet (plane uw) (fun i => R.getLsbD i) b).1 l = (uw l + R).getLsbD b ∧
      (zNet (plane uw) (fun i => R.getLsbD i) b).2 l = BitVec.carry (b + 1) (uw l) R false := by
  intro b
  induction b with
  | zero =>
    intro hb l
    have h := zCell_lane (plane uw 0) (R.getLsbD 0) lzero l
    refine ⟨?_, ?_⟩
    · show (zCell (plane uw 0) (R.getLsbD 0) lzero).1 l = _
      rw [h.1, BitVec.getLsbD_add (by omega), BitVec.carry_zero]
      rfl
    · show (zCell (plane uw 0) (R.getLsbD 0) lzero).2 l = _
      rw [h.2, BitVec.carry_succ, BitVec.carry_zero]
      rfl
  | succ b ih =>
    intro hb l
    have ihl := (ih (by omega) l).2
    have h := zCell_lane (plane uw (b + 1)) (R.getLsbD (b + 1))
      (zNet (plane uw) (fun i => R.getLsbD i) b).2 l
    refine ⟨?_, ?_⟩
    · show (zCell (plane uw (b + 1)) (R.getLsbD (b + 1))
        (zNet (plane uw) (fun i => R.getLsbD i) b).2).1 l = _
      rw [h.1, BitVec.getLsbD_add hb, ihl]
      rfl
    · show (zCell (plane uw (b + 1)) (R.getLsbD (b + 1))
        (zNet (plane uw) (fun i => R.getLsbD i) b).2).2 l = _
      rw [h.2, BitVec.carry_succ (b + 1), ihl]
      rfl

/-- The `z` network up to bit `b` depends only on the `u` planes up to bit `b`. -/
theorem zNet_congr (u u' : Nat → V) (r : Nat → Bool) :
    ∀ b, (∀ i, i ≤ b → u i = u' i) → zNet u r b = zNet u' r b := by
  intro b
  induction b with
  | zero => intro h; simp only [zNet, h 0 (Nat.le_refl 0)]
  | succ b ih =>
    intro h
    have h1 : zNet u r b = zNet u' r b := ih (fun i hi => h i (by omega))
    simp only [zNet, h (b + 1) (Nat.le_refl _), h1]

/-- The three-op derivation of the second `k11` from the first (`k11_b = k11_a + 0x100`):
`br9 = ~z8`, `br10 = br9 & ~z9`, `br_z = br10 & ~z10`. -/
def twinBr9 (z : Nat → V) : V := lnot (z 8)
def twinBr10 (z : Nat → V) : V := landn (twinBr9 z) (z 9)
def twinBrZ (z : Nat → V) : V := landn (twinBr10 z) (z 10)

/-- Planes `z_b[0..10]`: bits `0..7` are shared with `z_a`; `z8_b = ~z8`, `z9_b = z9 ^ br9`,
`z10_b = z10 ^ br10`. -/
def twinZ (z : Nat → V) (b : Nat) : V :=
  if b = 8 then lnot (z 8)
  else if b = 9 then lxor (z 9) (twinBr9 z)
  else if b = 10 then lxor (z 10) (twinBr10 z)
  else z b

/-- `c11_b = (R_a >= 0x100) ? (c11_a ^ br_z) : ~(c11_a ^ br_z)` (`rge` is the scalar `R_a >= 0x100`). -/
def twinC (c11a : V) (z : Nat → V) (rge : Bool) : V :=
  if rge then lxor c11a (twinBrZ z) else lxnor c11a (twinBrZ z)

/-- **The shared-`u` pair, lane level.**  If the planes `z` (and the carry `c`) of lane `l` hold the
bits (and the carry-out) of `u + R_a`, then the three-op derivation produces the bits and the
carry-out of `u + R_b` with `R_b = R_a - 0x100` (mod `2^11`). -/
theorem twin_lane (uw Ra : BitVec 11) (l : Nat) (z : Nat → V) (c : V)
    (hz : ∀ b, b < 11 → z b l = (uw + Ra).getLsbD b) (hc : c l = BitVec.carry 11 uw Ra false) :
    (∀ b, b < 11 → twinZ z b l = (uw + (Ra - 0x100#11)).getLsbD b) ∧
    twinC c z (decide (0x100 ≤ Ra.toNat)) l = BitVec.carry 11 uw (Ra - 0x100#11) false := by
  obtain ⟨t07, t8, t9, t10, tc⟩ := twin_sum uw Ra
  have z8 := hz 8 (by omega)
  have z9 := hz 9 (by omega)
  have z10 := hz 10 (by omega)
  refine ⟨?_, ?_⟩
  · intro b hb
    by_cases b8 : b = 8
    · subst b8
      simp only [twinZ, ↓reduceIte, lnot, z8]
      exact t8.symm
    · by_cases b9 : b = 9
      · subst b9
        simp only [twinZ, ↓reduceIte, lxor, twinBr9, lnot, z8, z9, show (9 : Nat) ≠ 8 by omega]
        exact t9.symm
      · by_cases b10 : b = 10
        · subst b10
          simp only [twinZ, ↓reduceIte, lxor, twinBr10, twinBr9, landn, lnot, z8, z9, z10,
            show (10 : Nat) ≠ 8 by omega, show (10 : Nat) ≠ 9 by omega]
          exact t10.symm
        · simp only [twinZ, b8, b9, b10, ↓reduceIte]
          rw [hz b hb]
          exact (t07 b (by omega)).symm
  · by_cases hge : 0x100 ≤ Ra.toNat
    · have hd : decide (0x100 ≤ Ra.toNat) = true := decide_eq_true hge
      simp only [twinC, hd, ↓reduceIte, twinBrZ, twinBr10, twinBr9, lxor, landn, lnot, hc, z8, z9,
        z10]
      rw [tc]
      simp [hge]
    · have hd : decide (0x100 ≤ Ra.toNat) = false := decide_eq_false hge
      simp only [twinC, hd, Bool.false_eq_true, ↓reduceIte, twinBrZ, twinBr10, twinBr9, lxnor,
        landn, lnot, hc, z8, z9, z10]
      rw [tc]
      simp [hge]

/-- The `u` planes `u[0..10]` of `s2_prefix_e8s2_shared_u`. -/
def Upl (aw : Nat → BitVec 11) (cw : BitVec 11) : Nat → V :=
  fun b => (uNet (plane aw) (fun i => cw.getLsbD i) b).1

/-- The `z_a` planes `z[0..10]` (`z = u + R_a`). -/
def Zpl (aw : Nat → BitVec 11) (cw Ra : BitVec 11) : Nat → V :=
  fun b => (zNet (Upl aw cw) (fun i => Ra.getLsbD i) b).1

/-- The carry plane `c11_a`. -/
def Cpl (aw : Nat → BitVec 11) (cw Ra : BitVec 11) : V :=
  (zNet (Upl aw cw) (fun i => Ra.getLsbD i) 10).2

/-- **The whole bit-sliced scalar-`k11` prefix equals the direct modular formula.**  For lanes with
`a5 = 1`, `a8 = a9 = 0` (the `E8-SUPER #2` K4 lanes with `a2[8] = 0`): the specialised `u`-adder, the
scalar-`R_a` `z`-adder, and the three-op twin derivation give, in every lane `l`,
`u = a + cw2`, `z_a = u + R_a`, `c11_a`, `z_b = u + R_b`, `c11_b` with `R_b = R_a - 0x100`. -/
theorem s2_prefix_correct (aw : Nat → BitVec 11) (cw Ra : BitVec 11)
    (h5 : ∀ l, (aw l).getLsbD 5 = true) (h8 : ∀ l, (aw l).getLsbD 8 = false)
    (h9 : ∀ l, (aw l).getLsbD 9 = false) (l : Nat) :
    (∀ b, b < 11 → Upl aw cw b l = (aw l + cw).getLsbD b) ∧
    (∀ b, b < 11 → Zpl aw cw Ra b l = (aw l + cw + Ra).getLsbD b) ∧
    Cpl aw cw Ra l = BitVec.carry 11 (aw l + cw) Ra false ∧
    (∀ b, b < 11 → twinZ (Zpl aw cw Ra) b l = (aw l + cw + (Ra - 0x100#11)).getLsbD b) ∧
    twinC (Cpl aw cw Ra) (Zpl aw cw Ra) (decide (0x100 ≤ Ra.toNat)) l =
      BitVec.carry 11 (aw l + cw) (Ra - 0x100#11) false := by
  have hU : ∀ i, i < 11 → Upl aw cw i = plane (fun l => aw l + cw) i := by
    intro i hi
    funext l'
    exact (uNet_correct aw cw h5 h8 h9 i hi l').1
  have hcong : ∀ b, b ≤ 10 → zNet (Upl aw cw) (fun i => Ra.getLsbD i) b =
      zNet (plane (fun l => aw l + cw)) (fun i => Ra.getLsbD i) b :=
    fun b hb => zNet_congr _ _ _ b (fun i hi => hU i (by omega))
  have hz : ∀ b, b < 11 → Zpl aw cw Ra b l = (aw l + cw + Ra).getLsbD b := by
    intro b hb
    show (zNet (Upl aw cw) (fun i => Ra.getLsbD i) b).1 l = _
    rw [hcong b (by omega)]
    exact (zNet_correct (fun l => aw l + cw) Ra b hb l).1
  have hc : Cpl aw cw Ra l = BitVec.carry 11 (aw l + cw) Ra false := by
    show (zNet (Upl aw cw) (fun i => Ra.getLsbD i) 10).2 l = _
    rw [hcong 10 (by omega)]
    exact (zNet_correct (fun l => aw l + cw) Ra 10 (by omega) l).2
  have ht := twin_lane (aw l + cw) Ra l (Zpl aw cw Ra) (Cpl aw cw Ra) hz hc
  exact ⟨fun b hb => (uNet_correct aw cw h5 h8 h9 b hb l).1, hz, hc, ht.1, ht.2⟩

/-- Oracle form of the same statement (`zf = u_lo + (R & 0x7ff)`, `z_lo = zf & 0x7ff`,
`c11 = (zf >> 11) & 1` of `scalar_reconstruct_y_ref`): bit `b` of the planes is bit `b` of the
integer `zf`, and the carry plane is bit 11 of `zf`. -/
theorem s2_prefix_oracle_form (aw : Nat → BitVec 11) (cw Ra : BitVec 11)
    (h5 : ∀ l, (aw l).getLsbD 5 = true) (h8 : ∀ l, (aw l).getLsbD 8 = false)
    (h9 : ∀ l, (aw l).getLsbD 9 = false) (l : Nat) :
    (∀ b, b < 11 → Zpl aw cw Ra b l = (((aw l).toNat + cw.toNat) % 2048 + Ra.toNat).testBit b) ∧
    Cpl aw cw Ra l = (((aw l).toNat + cw.toNat) % 2048 + Ra.toNat).testBit 11 := by
  obtain ⟨_, hz, hc, _, _⟩ := s2_prefix_correct aw cw Ra h5 h8 h9 l
  have hsum : (aw l + cw).toNat = ((aw l).toNat + cw.toNat) % 2048 := by
    rw [BitVec.toNat_add]
  refine ⟨?_, ?_⟩
  · intro b hb
    rw [hz b hb, getLsbD_add11 _ _ b hb, hsum]
  · rw [hc, carry11_eq, hsum]

/-- Non-vacuity of the lane hypotheses `a5 = 1`, `a8 = a9 = 0` of the bit-sliced prefix theorems:
there are lane families that meet them in every lane and whose lanes are not all equal. -/
theorem s2_prefix_lanes_nonvacuous :
    ∃ aw : Nat → BitVec 11, (∀ l, (aw l).getLsbD 5 = true) ∧ (∀ l, (aw l).getLsbD 8 = false) ∧
      (∀ l, (aw l).getLsbD 9 = false) ∧ aw 0 ≠ aw 1 := by
  refine ⟨fun l => if l % 2 = 0 then 0x020#11 else 0x021#11, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases h : l % 2 = 0 <;> simp only [h, ↓reduceIte] <;> decide
  · intro l
    by_cases h : l % 2 = 0 <;> simp only [h, ↓reduceIte] <;> decide
  · intro l
    by_cases h : l % 2 = 0 <;> simp only [h, ↓reduceIte] <;> decide
  · decide

/-! ## 3.F The scalar borrows `b_a`, `b_b` and the 11-bit words `R_a`, `R_b` -/

/-- `R & 0x7ff` as an 11-bit word (the `R_a` of the prototype for `k11 = 0x6e1`). -/
def Rlo11 (k cn2 : BitVec 32) : BitVec 11 := BitVec.ofNat 11 (Rk k cn2).toNat

/-- **Low words of the pair:** `R_b = R_a - 0x100` (mod `2^11`) -- the hypothesis of the twin
derivation of Sections 3.D/3.E, here discharged from the 32-bit definition of `R`. -/
theorem Rlo11_pair (cn2 : BitVec 32) : Rlo11 K11B cn2 = Rlo11 K11A cn2 - 0x100#11 := by
  apply BitVec.eq_of_toNat_eq
  have h := cn2.isLt
  have hA : (Ttarget K11A).toNat = 872161 := by decide
  have hB : (Ttarget K11B).toNat = 872417 := by decide
  have h256 : (0x100#11).toNat = 256 := by decide
  simp only [Rlo11, Rk, BitVec.toNat_ofNat, BitVec.toNat_sub, and_3fffff_toNat, hA, hB, h256]
  omega

/-- `Rlo11 K11A` is the prototype's `R_a = (cn2 - 0x6e1) & 0x7ff`. -/
theorem Rlo11_eq_RaLo (cn2 : BitVec 32) : (Rlo11 K11A cn2).toNat = (RaLo cn2).toNat := by
  have h := cn2.isLt
  have hA : (Ttarget K11A).toNat = 872161 := by decide
  have hKA : K11A.toNat = 1761 := by decide
  simp only [Rlo11, RaLo, Rk, BitVec.toNat_ofNat, BitVec.toNat_sub, and_3fffff_toNat, and_7ff_toNat,
    hA, hKA]
  omega

/-- The engine's `r_base = ((cn2 >> 11) & 0x7ffff) - 0x001a9) & 0x7ffff`. -/
def rbase (cn2 : BitVec 32) : BitVec 32 :=
  ((((cn2 >>> 11) &&& 0x7ffff#32)) - 0x001a9#32) &&& 0x7ffff#32

/-- The prototype's scalar borrow `b = (cn2 & 0x7ff) < k11`. -/
def bScalar (k cn2 : BitVec 32) : Bool := decide (cn2.toNat % 2048 < k.toNat)

/-- **`R` is determined by `r_base` and one scalar borrow.**  For `k11 < 2^11`:
the low 11 bits of `R` are `(cn2 - k11) mod 2^11`, and the next 11 bits are `r_base - b` where
`b = [(cn2 & 0x7ff) < k11]`; this is why `b_a`, `b_b` are pure scalars in the prototype. -/
theorem Rk_decomp (k cn2 : BitVec 32) (hk : k.toNat < 2048)
    (hT : (Ttarget k).toNat = 0x1a9 * 2048 + k.toNat) :
    (Rk k cn2).toNat % 2048 = (cn2.toNat % 2048 + 2048 - k.toNat) % 2048 ∧
    (Rk k cn2).toNat / 2048 =
      ((rbase cn2).toNat + 2048 - (if bScalar k cn2 then 1 else 0)) % 2048 := by
  have h := cn2.isLt
  have h1a9 : (0x001a9#32).toNat = 425 := by decide
  simp only [Rk, rbase, bScalar, and_3fffff_toNat, and_7ffff_toNat, shr_toNat, BitVec.toNat_sub,
    hT, h1a9, decide_eq_true_eq]
  by_cases hb : cn2.toNat % 2048 < k.toNat
  · simp only [hb, ↓reduceIte]
    constructor <;> omega
  · simp only [hb, ↓reduceIte]
    constructor <;> omega

/-- `R` for `k11 = 0x6e1` (`1761`): the scalar borrow is `[cn2 mod 2^11 < 1761]`. -/
theorem Rk_decomp_A (cn2 : BitVec 32) :
    (Rk K11A cn2).toNat % 2048 = (cn2.toNat % 2048 + 2048 - 1761) % 2048 ∧
    (Rk K11A cn2).toNat / 2048 =
      ((rbase cn2).toNat + 2048 - (if cn2.toNat % 2048 < 1761 then 1 else 0)) % 2048 := by
  have hk : K11A.toNat = 1761 := by decide
  have := Rk_decomp K11A cn2 (by omega) (by decide)
  simpa [bScalar, hk] using this

/-- `R` for `k11 = 0x7e1` (`2017`): the scalar borrow is `[cn2 mod 2^11 < 2017]`. -/
theorem Rk_decomp_B (cn2 : BitVec 32) :
    (Rk K11B cn2).toNat % 2048 = (cn2.toNat % 2048 + 2048 - 2017) % 2048 ∧
    (Rk K11B cn2).toNat / 2048 =
      ((rbase cn2).toNat + 2048 - (if cn2.toNat % 2048 < 2017 then 1 else 0)) % 2048 := by
  have hk : K11B.toNat = 2017 := by decide
  have := Rk_decomp K11B cn2 (by omega) (by decide)
  simpa [bScalar, hk] using this

/-! ## 3.G Scope of Part 3

Proved above: the one-gate `top2` filter (for every 32-bit `fib`); the four-bucket structure of the
4-HI19 cluster `hi19 & ~0x1800 = 0x1a9`; `k11_b = k11_a + 0x100` and the induced word relations
`R_b = R_a - 0x100` (22-bit), `r_b = r_a - [R_a < 0x100]` (19-bit), `R` = (`r_base - b`, `(cn2 - k11)`)
with the scalar borrow `b`; the `u`-adder (constants `a5 = 1`, `a8 = a9 = 0`), the scalar-`R_a`
`z`-adder and the three-op `k11_b` derivation (`br9, br10, br_z`), each equal to the direct modular
formula in every lane; and `u` does not depend on `k11` (the `Upl` planes do not mention `Ra`).

NOT proved here (checked only by the C harnesses named in the report): the enumeration of the 6,144
`W11` items and their `{0x9a9, 0x11a9, 0x19a9}` bucket sizes; the K4 lane counts `384 / 192 / 576`
and the exact-subset relation; the remaining `eval_4hi19_e8s2_shared` network (COMMON_PRE, the
carry/borrow collapses, the `u8` finisher) and its agreement with `scalar_4hi19_hit`. -/

/-! ## Axiom audit: one `#print axioms` line for EVERY theorem of this file

Each line must report none of the three standard foundations or a subset of `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms rotr_xor
#print axioms sigma0_xor
#print axioms sigma1_xor
#print axioms unit_getLsbD
#print axioms lowBits_getLsbD
#print axioms lowBits_32
#print axioms IsXorLin.map_zero
#print axioms IsXorLin.comp
#print axioms linear_ext
#print axioms zero_xorlin
#print axioms rangeAll_sound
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
#print axioms xor_sub_self
#print axioms self_sub_xor
#print axioms xor_gap_invariant
#print axioms ch32_add
#print axioms subAll_sound
#print axioms subAll_all
#print axioms add_top_eq_xor_nat
#print axioms add_top_eq_xor
#print axioms and_split
#print axioms and_mask_absorb
#print axioms and_not_self
#print axioms and_or_distrib
#print axioms run_step4
#print axioms step_e_pert
#print axioms step_f_pert
#print axioms step_g_pert
#print axioms step_h_pert
#print axioms step_d_pert
#print axioms eShift4
#print axioms eShift4_comp
#print axioms pair_dW_preserved
#print axioms run_split
#print axioms E_gauge_state
#print axioms E_gauge_tail
#print axioms A4_E8_state9
#print axioms A4_E8_gauge
#print axioms step_unstep
#print axioms run_back
#print axioms primedW_tail
#print axioms A4_E8_gauge_realizable
#print axioms schedAt_tab
#print axioms run_tab
#print axioms WbL_expands
#print axioms WbR_expands
#print axioms WnL_expands
#print axioms WnR_expands
#print axioms new_step17_L
#print axioms new_step17_R
#print axioms base_step17_L
#print axioms base_step17_R
#print axioms new_step17_L_sched
#print axioms new_step17_R_sched
#print axioms base_step17_L_sched
#print axioms base_step17_R_sched
#print axioms runFrom_congr_words
#print axioms tail_invariance
#print axioms states_17_to_24_equal
#print axioms words_17_to_23_equal
#print axioms registers_9_to_23_vs_base
#print axioms E12_differs_by_0x4000
#print axioms state13_is_e_shift
#print axioms E12_gauge_words_L
#print axioms E12_gauge_words_R
#print axioms E12_gauge_instance_L
#print axioms E12_gauge_instance_R
#print axioms new_core_front_values
#print axioms E8_old_new
#print axioms new_backsolve_A4_W12
#print axioms json_w16_w17_match
#print axioms json_dw18_23_zero
#print axioms json_dw24_25_27
#print axioms json_ds0_w16_w17
#print axioms json_front_checks
#print axioms json_steps_14_18_bit_exact
#print axioms json_steps_9_18_differences_equal
#print axioms e8_neutral_subspace
#print axioms e8_neutral_of_mask
#print axioms e8_neutral_single_bits
#print axioms dW27_holds_at_witness
#print axioms dW27_isolated
#print axioms a4_e8_gauge_subspace
#print axioms ch_diff_form
#print axioms dCh19_form
#print axioms n1_enum
#print axioms dCh19_solution
#print axioms step_e_diff
#print axioms step_e_add_w
#print axioms dE19_formula
#print axioms dE20_formula
#print axioms R18_forces_old_mask
#print axioms xor_and_distrib
#print axioms step19_bits_6_20_free
#print axioms step19_solution_exists
#print axioms aux_nxor_and
#print axioms aux_nxor_and2
#print axioms aux_and_assoc
#print axioms aux_nand_assoc
#print axioms aux_and_mask_dup
#print axioms ch_diff_form2
#print axioms dCh20_form
#print axioms clean_add_is_xor
#print axioms n3_enum
#print axioms step20_clean_forces
#print axioms R19_equation
#print axioms R19_mask_dichotomy
#print axioms S18_E_MASK_has_false_negatives
#print axioms S18_E_MASK_counterexample_details
#print axioms S18_E_MASK_has_false_negatives_2
#print axioms S18_masks_nonvacuous
#print axioms step20_clean_forces_nonvacuous
#print axioms shr_toNat
#print axioms top2_gate_iff
#print axioms top2_classes
#print axioms or_split_mask
#print axioms cluster_free_enum
#print axioms hi19_cluster
#print axioms hi19_buckets_separated
#print axioms K11_pair
#print axioms Ttarget_pair
#print axioms and_pow_sub_one_toNat
#print axioms and_7ff_toNat
#print axioms and_7ffff_toNat
#print axioms and_3fffff_toNat
#print axioms R_pair
#print axioms r_pair
#print axioms twinHi_all
#print axioms twinLo_all
#print axioms bit11_all
#print axioms twinHi_of
#print axioms twinLo_of
#print axioms testBit11_of
#print axioms getLsbD_add11
#print axioms carry11_eq
#print axioms twin_sum
#print axioms uCell_lane
#print axioms zCell_lane
#print axioms uNet_correct
#print axioms zNet_correct
#print axioms zNet_congr
#print axioms twin_lane
#print axioms s2_prefix_correct
#print axioms s2_prefix_oracle_form
#print axioms s2_prefix_lanes_nonvacuous
#print axioms Rlo11_pair
#print axioms Rlo11_eq_RaLo
#print axioms Rk_decomp
#print axioms Rk_decomp_A
#print axioms Rk_decomp_B

end Sha256R39B31V81E8Super2Proofs
