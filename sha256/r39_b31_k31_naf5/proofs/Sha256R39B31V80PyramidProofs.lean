/-!
# Sha256R39B31V80PyramidProofs

Pure-kernel Lean 4 formalization (core only, no imports, no `Mathlib`) of the facts behind the
Double-Claw v8.0 Pyramid-Hypercube K4 search and the shifted-schedule obstructions.

* K4 `a2[8]` toggle: with `D = a2 + ((~k11) & 0x7ff) + 1` (12 bits, never overflowing), flipping
  `a2[8]` while switching `k11` between `0x331`/`0x431` (Group A) or `0x321`/`0x421` (Group B)
  leaves `D` exactly unchanged, for all 2048 values of `a2`; lane counts 1024/512+512 (A) and
  256/128+128 (B).
* `pc18`: the `u10` terms of `c18` cancel identically; with the adder-prefix property this makes
  `c18` depend only on `a2 mod 2^8` and `k11 mod 2^8` (eight-fold prefix compression).
* Cross-4-round double-eliminated bridges `9 ↔ 13`, `10 ↔ 14`, `11 ↔ 15` for the exact modular
  round, derived from the two four-round register identities.
* Shifted-schedule obstructions: the `+1` shift (support `[9,10,11,12,13,17,18,25,27]`) is
  impossible for `ΔW9 ≠ 0`, the `-1` shift preserves schedules, and the modular `qt = 13` candidate
  `[8,9,11,16,24,25]` is UNSAT over `Z/2^32` (via `σ0⁻¹(2^31) = 0x94857ee6` and the
  `2^14 | ΔW8` obstruction).

Proof methods: kernel evaluation (`decide +kernel`, `decide`, `rfl`), `omega`, and the core `grind`
commutative-ring solver for the `BitVec 32` `+`/`-` identities.  Nothing is evaluated by compiled
(native) code, no bit-blasting oracle or external solver is used, and there are neither placeholder
proofs nor added assumptions: the axiom audit (`#print axioms` for every theorem) is at the end of
the file and lists only the three standard Lean foundations (or none).
-/

namespace Sha256R39B31V80PyramidProofs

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

/-! ## K4 pyramid: exact `D`-invariance under the `a2[8]` toggle -/

/-- Stage-2 carry word `D = a2 + ((~k11) & 0x7ff) + 1`, computed in 12 bits
(`a2` and `k11` are 11-bit words). -/
def Dword (a2 k11 : BitVec 11) : BitVec 12 :=
  BitVec.ofNat 12 a2.toNat + BitVec.ofNat 12 (~~~k11).toNat + 1#12

/-- `D` never overflows its 12 bits: it equals the true integer `a2 + (2047 - k11) + 1`. -/
theorem Dword_toNat (a2 k11 : BitVec 11) :
    (Dword a2 k11).toNat = a2.toNat + (2047 - k11.toNat) + 1 := by
  have h1 := a2.isLt
  have h2 := k11.isLt
  have h3 : (~~~k11).toNat = 2047 - k11.toNat := by
    rw [BitVec.toNat_not] <;> omega
  simp only [Dword, BitVec.toNat_add, BitVec.toNat_ofNat, h3]
  omega

theorem Dword_lt (a2 k11 : BitVec 11) : (Dword a2 k11).toNat < 4096 := by
  have h1 := a2.isLt
  have h2 := k11.isLt
  rw [Dword_toNat]
  omega

/-- Adding `0x100` to both `a2` and `k11` (no wrap-around) leaves `D` unchanged. -/
theorem Dword_toggle (a2 k : BitVec 11) (ha : a2.toNat + 256 < 2048) (hk : k.toNat + 256 < 2048) :
    Dword (a2 + 0x100#11) (k + 0x100#11) = Dword a2 k := by
  apply BitVec.eq_of_toNat_eq
  have h256 : (0x100#11).toNat = 256 := by decide
  have e1 : (a2 + 0x100#11).toNat = a2.toNat + 256 := by
    rw [BitVec.toNat_add, h256]
    omega
  have e2 : (k + 0x100#11).toNat = k.toNat + 256 := by
    rw [BitVec.toNat_add, h256]
    omega
  rw [Dword_toNat, Dword_toNat, e1, e2]
  omega

/-- Group A: `k11 = 0x331` when `a2[8] = 0` and `0x431` when `a2[8] = 1`. -/
def k11GA (a2 : BitVec 11) : BitVec 11 := if a2.getLsbD 8 then 0x431#11 else 0x331#11

/-- Group B: `k11 = 0x321` when `a2[8] = 0` and `0x421` when `a2[8] = 1`. -/
def k11GB (a2 : BitVec 11) : BitVec 11 := if a2.getLsbD 8 then 0x421#11 else 0x321#11

theorem ofNat_toNat11 (a : BitVec 11) : BitVec.ofNat 11 a.toNat = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt a.isLt

def toggleOKA (i : Nat) : Bool :=
  decide (Dword (BitVec.ofNat 11 i ^^^ 0x100#11) (k11GA (BitVec.ofNat 11 i ^^^ 0x100#11)) =
    Dword (BitVec.ofNat 11 i) (k11GA (BitVec.ofNat 11 i)))

def toggleOKB (i : Nat) : Bool :=
  decide (Dword (BitVec.ofNat 11 i ^^^ 0x100#11) (k11GB (BitVec.ofNat 11 i ^^^ 0x100#11)) =
    Dword (BitVec.ofNat 11 i) (k11GB (BitVec.ofNat 11 i)))

theorem toggleOKA_all : rangeAll toggleOKA 11 0 = true := by decide +kernel
theorem toggleOKB_all : rangeAll toggleOKB 11 0 = true := by decide +kernel

/-- Group A (`k11 ∈ {0x331, 0x431}`): flipping `a2[8]` (which swaps `k11`) preserves `D` exactly,
for every one of the 2048 values of `a2`. -/
theorem groupA_toggle (a2 : BitVec 11) :
    Dword (a2 ^^^ 0x100#11) (k11GA (a2 ^^^ 0x100#11)) = Dword a2 (k11GA a2) := by
  have h := rangeAll_sound toggleOKA 11 0 toggleOKA_all a2.toNat (Nat.zero_le _)
    (by have := a2.isLt; omega)
  simp only [toggleOKA, decide_eq_true_eq, ofNat_toNat11] at h
  exact h

/-- Group B (`k11 ∈ {0x321, 0x421}`): the same exact invariance. -/
theorem groupB_toggle (a2 : BitVec 11) :
    Dword (a2 ^^^ 0x100#11) (k11GB (a2 ^^^ 0x100#11)) = Dword a2 (k11GB a2) := by
  have h := rangeAll_sound toggleOKB 11 0 toggleOKB_all a2.toNat (Nat.zero_le _)
    (by have := a2.isLt; omega)
  simp only [toggleOKB, decide_eq_true_eq, ofNat_toNat11] at h
  exact h

theorem getLsbD_eight (a : BitVec 11) : a.getLsbD 8 = decide (a.toNat / 2^8 % 2 = 1) := by
  show a.toNat.testBit 8 = _
  rw [Nat.testBit_eq_decide_div_mod_eq]

/-- Lane-level statement for Group A, for lanes with `a2[8] = 0`: the paired lane is `a2 + 0x100`
with `k11 = 0x431`, and both lanes have the same `D`. -/
theorem groupA_pair (a2 : BitVec 11) (h8 : a2.getLsbD 8 = false) :
    Dword (a2 + 0x100#11) 0x431#11 = Dword a2 0x331#11 := by
  have hk : (0x331#11).toNat + 256 < 2048 := by decide
  have h8' : ¬ (a2.toNat / 2^8 % 2 = 1) := by
    rw [getLsbD_eight] at h8
    exact of_decide_eq_false h8
  have ha : a2.toNat + 256 < 2048 := by
    have := a2.isLt
    omega
  have e : (0x331#11) + 0x100#11 = 0x431#11 := by decide
  have := Dword_toggle a2 0x331#11 ha hk
  rw [e] at this
  exact this

/-- Lane-level statement for Group B. -/
theorem groupB_pair (a2 : BitVec 11) (h8 : a2.getLsbD 8 = false) :
    Dword (a2 + 0x100#11) 0x421#11 = Dword a2 0x321#11 := by
  have hk : (0x321#11).toNat + 256 < 2048 := by decide
  have h8' : ¬ (a2.toNat / 2^8 % 2 = 1) := by
    rw [getLsbD_eight] at h8
    exact of_decide_eq_false h8
  have ha : a2.toNat + 256 < 2048 := by
    have := a2.isLt
    omega
  have e : (0x321#11) + 0x100#11 = 0x421#11 := by decide
  have := Dword_toggle a2 0x321#11 ha hk
  rw [e] at this
  exact this

/-! ### Lane counts: 512 + 512 pairs in Group A, 128 + 128 in Group B -/

/-- Number of `x ∈ [lo, lo + 2^n)` with `P x`. -/
def countRange (P : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => if P lo then 1 else 0
  | n+1, lo => countRange P n lo + countRange P n (lo + 2^n)

/-- Group A lanes: `a2[6] = 1`, all other ten bits free. -/
def inGroupA (a2 : Nat) : Bool := a2.testBit 6

/-- Group B lanes: `a2[6:4] = 0b101`, all other eight bits free. -/
def inGroupB (a2 : Nat) : Bool := a2.testBit 4 && !a2.testBit 5 && a2.testBit 6

def pairA0 (a2 : Nat) : Bool := inGroupA a2 && !a2.testBit 8
def pairA1 (a2 : Nat) : Bool := inGroupA a2 && a2.testBit 8
def pairB0 (a2 : Nat) : Bool := inGroupB a2 && !a2.testBit 8
def pairB1 (a2 : Nat) : Bool := inGroupB a2 && a2.testBit 8

theorem groupA_lanes : countRange inGroupA 11 0 = 1024 := by decide +kernel
theorem groupB_lanes : countRange inGroupB 11 0 = 256 := by decide +kernel
/-- 512 pairs at `k11 = 0x331` ... -/
theorem groupA_pairs_k331 : countRange pairA0 11 0 = 512 := by decide +kernel
/-- ... and 512 pairs at `k11 = 0x431`. -/
theorem groupA_pairs_k431 : countRange pairA1 11 0 = 512 := by decide +kernel
theorem groupB_pairs_k321 : countRange pairB0 11 0 = 128 := by decide +kernel
theorem groupB_pairs_k421 : countRange pairB1 11 0 = 128 := by decide +kernel

/-- The `a2[8]` toggle is an involution on each group: it maps lanes of the group to lanes of the
same group (bits 4, 5, 6 are untouched). -/
def toggleStaysA (a2 : Nat) : Bool := inGroupA (a2 ^^^ 256) == inGroupA a2
def toggleStaysB (a2 : Nat) : Bool := inGroupB (a2 ^^^ 256) == inGroupB a2

theorem groupA_toggle_closed : rangeAll toggleStaysA 11 0 = true := by decide +kernel
theorem groupB_toggle_closed : rangeAll toggleStaysB 11 0 = true := by decide +kernel

/-! ## `u10` cancellation in `pc18` -/

/-- Scalar reference `c18` of `scalar_reconstruct_y_v5`:
`u18 = u3^u7^z0`, `u21 = u10^u6^z3`, `u25 = u10^z7^u14`, `c18 = (u18^u21)^(u4^u25)^r18`. -/
def c18 (u3 u4 u6 u7 u10 u14 z0 z3 z7 r18 : Bool) : Bool :=
  (((u3 ^^ u7 ^^ z0) ^^ (u10 ^^ u6 ^^ z3)) ^^ (u4 ^^ (u10 ^^ z7 ^^ u14))) ^^ r18

/-- After cancellation: `c18 = u3^u7^z0^u6^z3^u4^z7^u14^r18`, with no `u10`. -/
def pc18 (u3 u4 u6 u7 u14 z0 z3 z7 r18 : Bool) : Bool :=
  u3 ^^ u7 ^^ z0 ^^ u6 ^^ z3 ^^ u4 ^^ z7 ^^ u14 ^^ r18

theorem c18_eq_pc18 : ∀ u3 u4 u6 u7 u10 u14 z0 z3 z7 r18 : Bool,
    c18 u3 u4 u6 u7 u10 u14 z0 z3 z7 r18 = pc18 u3 u4 u6 u7 u14 z0 z3 z7 r18 := by
  decide +kernel

/-- `u10` cancels identically: `c18` does not depend on it. -/
theorem c18_indep_u10 (u3 u4 u6 u7 u10 u10' u14 z0 z3 z7 r18 : Bool) :
    c18 u3 u4 u6 u7 u10 u14 z0 z3 z7 r18 = c18 u3 u4 u6 u7 u10' u14 z0 z3 z7 r18 :=
  (c18_eq_pc18 u3 u4 u6 u7 u10 u14 z0 z3 z7 r18).trans
    (c18_eq_pc18 u3 u4 u6 u7 u10' u14 z0 z3 z7 r18).symm

/-- Bit-sliced version: the same identity for words of any width (e.g. 256-lane blocks). -/
def c18v {n : Nat} (u3 u4 u6 u7 u10 u14 z0 z3 z7 r18 : BitVec n) : BitVec n :=
  (((u3 ^^^ u7 ^^^ z0) ^^^ (u10 ^^^ u6 ^^^ z3)) ^^^ (u4 ^^^ (u10 ^^^ z7 ^^^ u14))) ^^^ r18

def pc18v {n : Nat} (u3 u4 u6 u7 u14 z0 z3 z7 r18 : BitVec n) : BitVec n :=
  u3 ^^^ u7 ^^^ z0 ^^^ u6 ^^^ z3 ^^^ u4 ^^^ z7 ^^^ u14 ^^^ r18

theorem c18v_eq_pc18v {n : Nat} (u3 u4 u6 u7 u10 u14 z0 z3 z7 r18 : BitVec n) :
    c18v u3 u4 u6 u7 u10 u14 z0 z3 z7 r18 = pc18v u3 u4 u6 u7 u14 z0 z3 z7 r18 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := c18_eq_pc18 (u3.getLsbD i) (u4.getLsbD i) (u6.getLsbD i) (u7.getLsbD i)
    (u10.getLsbD i) (u14.getLsbD i) (z0.getLsbD i) (z3.getLsbD i) (z7.getLsbD i) (r18.getLsbD i)
  simp only [c18, pc18] at h
  simp only [c18v, pc18v, BitVec.getLsbD_xor]
  exact h

/-! ## 8x prefix compression -/

/-- Bits below `m` of a natural number depend only on the number modulo `2^m`. -/
theorem testBit_congr_low (A A' i m : Nat) (h : A % 2^m = A' % 2^m) (hi : i < m) :
    A.testBit i = A'.testBit i := by
  have h1 : (A % 2^m).testBit i = A.testBit i := by
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  have h2 : (A' % 2^m).testBit i = A'.testBit i := by
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  exact h1.symm.trans ((congrArg (fun z => Nat.testBit z i) h).trans h2)

/-- Reducing the modulus: congruence modulo `2^m` implies congruence modulo `2^k` for `k ≤ m`. -/
theorem mod_pow_prefix (a a' k m : Nat) (hkm : k ≤ m) (h : a % 2^m = a' % 2^m) :
    a % 2^k = a' % 2^k := by
  have e1 : a % 2^m % 2^k = a % 2^k := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 hkm)
  have e2 : a' % 2^m % 2^k = a' % 2^k := Nat.mod_mod_of_dvd a' (Nat.pow_dvd_pow 2 hkm)
  rw [← e1, ← e2, h]

/-- The prefix property of the adder: bit `i` of `(a + c) mod 2^w` depends only on the input bits
`0..i` of `a`, i.e. on `a mod 2^(i+1)`. -/
theorem add_bit_prefix (a a' c i w : Nat) (hi : i < w) (h : a % 2^(i+1) = a' % 2^(i+1)) :
    ((a + c) % 2^w).testBit i = ((a' + c) % 2^w).testBit i := by
  have e : (a + c) % 2^(i+1) = (a' + c) % 2^(i+1) := by
    rw [Nat.add_mod a c, h, ← Nat.add_mod a' c]
  have m1 : ∀ A : Nat, (A % 2^w).testBit i = A.testBit i := by
    intro A
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  rw [m1, m1]
  exact testBit_congr_low _ _ i (i+1) e (Nat.lt_succ_self i)

/-- `u = (a2 + cw2) mod 2^11`. -/
def uWord (cw2 a2 : Nat) : Nat := (a2 + cw2) % 2^11

/-- Integer value of `D = a2 + ((~k11) & 0x7ff) + 1`. -/
def Dn (a2 k11 : Nat) : Nat := a2 + (2047 - k11 % 2048) + 1

/-- `z = (D + SC) mod 2^11`. -/
def zWord (sc a2 k11 : Nat) : Nat := (Dn a2 k11 + sc) % 2^11

theorem Dword_eq_Dn (a2 k11 : BitVec 11) : (Dword a2 k11).toNat = Dn a2.toNat k11.toNat := by
  have h2 := k11.isLt
  rw [Dword_toNat]
  unfold Dn
  omega

/-- The scalar `c18` of one lane `(a2, k11)`, with per-claw constants `cw2`, `sc`, `u14`, `r18`. -/
def c18Lane (cw2 sc : Nat) (u14 r18 : Bool) (a2 k11 : Nat) : Bool :=
  c18 ((uWord cw2 a2).testBit 3) ((uWord cw2 a2).testBit 4) ((uWord cw2 a2).testBit 6)
    ((uWord cw2 a2).testBit 7) ((uWord cw2 a2).testBit 10) u14
    ((zWord sc a2 k11).testBit 0) ((zWord sc a2 k11).testBit 3) ((zWord sc a2 k11).testBit 7) r18

/-- Bit `i < 8` of `u = a2 + cw2` depends only on `a2 mod 256`. -/
theorem uWord_bit (cw2 a2 a2' i : Nat) (hi : i < 8) (ha : a2 % 2^8 = a2' % 2^8) :
    (uWord cw2 a2).testBit i = (uWord cw2 a2').testBit i := by
  unfold uWord
  exact add_bit_prefix a2 a2' cw2 i 11 (by omega) (mod_pow_prefix a2 a2' (i+1) 8 (by omega) ha)

/-- Bit `i < 8` of `z = D + SC` depends only on `a2 mod 256` and `k11 mod 256`. -/
theorem zWord_bit (sc a2 a2' k k' i : Nat) (hi : i < 8) (ha : a2 % 2^8 = a2' % 2^8)
    (hk : k % 2^8 = k' % 2^8) :
    (zWord sc a2 k).testBit i = (zWord sc a2' k').testBit i := by
  unfold zWord Dn
  have e : ∀ A : Nat, (A % 2^11).testBit i = A.testBit i := by
    intro A
    rw [Nat.testBit_mod_two_pow]
    have h11 : i < 11 := by omega
    simp [h11]
  rw [e, e]
  exact testBit_congr_low _ _ i 8 (by omega) hi

/-- 8x compression: after the `u10` cancellation, `c18` of a lane depends only on `a2 mod 256` and
`k11 mod 256`; the eight lanes sharing these low bytes (differing in `a2[8..10]` and `k11[8..10]`)
have the same `c18`, although `u10` itself differs among them. -/
theorem c18Lane_prefix_compress (cw2 sc : Nat) (u14 r18 : Bool) (a2 a2' k k' : Nat)
    (ha : a2 % 2^8 = a2' % 2^8) (hk : k % 2^8 = k' % 2^8) :
    c18Lane cw2 sc u14 r18 a2 k = c18Lane cw2 sc u14 r18 a2' k' := by
  unfold c18Lane
  rw [c18_eq_pc18, c18_eq_pc18, uWord_bit cw2 a2 a2' 3 (by omega) ha,
    uWord_bit cw2 a2 a2' 4 (by omega) ha, uWord_bit cw2 a2 a2' 6 (by omega) ha,
    uWord_bit cw2 a2 a2' 7 (by omega) ha, zWord_bit sc a2 a2' k k' 0 (by omega) ha hk,
    zWord_bit sc a2 a2' k k' 3 (by omega) ha hk, zWord_bit sc a2 a2' k k' 7 (by omega) ha hk]

/-- Without the cancellation the compression would be unsound: `u10` really depends on the high
bits of `a2` (two lanes with equal low bytes can have different `u10`). -/
theorem u10_depends_on_high_bits :
    (uWord 0 0).testBit 10 ≠ (uWord 0 1024).testBit 10 ∧ (0 : Nat) % 2^8 = 1024 % 2^8 := by
  decide

/-- The compression ratio: `a2 ↦ (a2 mod 2^8, a2 / 2^8)` is a bijection from `[0, 2^11)` onto
`[0, 2^8) × [0, 8)`, so every residue class modulo `2^8` has exactly `8` members. -/
theorem compression_decomp (a : Nat) (h : a < 2^11) :
    a = a % 2^8 + 2^8 * (a / 2^8) ∧ a % 2^8 < 2^8 ∧ a / 2^8 < 8 := by
  omega

theorem compression_unique (r j r' j' : Nat) (hr : r < 2^8) (hr' : r' < 2^8)
    (h : r + 2^8 * j = r' + 2^8 * j') : r = r' ∧ j = j' := by
  omega
/-! ## Cross-4-round double-eliminated bridges (`9↔13`, `10↔14`, `11↔15`) -/

/-! ### Small modular-arithmetic lemmas (kept tiny so that `omega` stays fast) -/

/-- The round-constant term cancels in a difference. -/
theorem sub_blk (s c k w s' c' w' : BitVec 32) :
    (s + c + k + w) - (s' + c' + k + w') = (s - s') + (c - c') + (w - w') := by
  grind

theorem sub_pair (p q p' q' : BitVec 32) : (p + q) - (p' + q') = (p - p') + (q - q') := by
  grind

theorem sub_four (a b c d a' b' c' d' : BitVec 32) :
    (a + b + c + d) - (a' + b' + c' + d') = (a - a') + (b - b') + (c - c') + (d - d') := by
  grind

section bridges
variable (K W : Nat → BitVec 32) (s : State8)

/-- `Areg n`: the `a` register produced by round `n` (0-based: round `n` consumes `K n`, `W n`). -/
def Areg (n : Nat) : BitVec 32 := (run K W s (n+1)).a

/-- `Ereg n`: the `e` register produced by round `n`. -/
def Ereg (n : Nat) : BitVec 32 := (run K W s (n+1)).e

/-- `blk1 m = Σ1(E_{m+3}) + Ch(E_{m+3},E_{m+2},E_{m+1}) + K_{m+4} + W_{m+4}`. -/
def blk1 (m : Nat) : BitVec 32 :=
  bigSigma1 (Ereg K W s (m+3)) + ch32 (Ereg K W s (m+3)) (Ereg K W s (m+2)) (Ereg K W s (m+1)) +
    K (m+4) + W (m+4)

/-- `blk2 m = Σ1(E_{m+7}) + Ch(E_{m+7},E_{m+6},E_{m+5}) + K_{m+8} + W_{m+8}`. -/
def blk2 (m : Nat) : BitVec 32 :=
  bigSigma1 (Ereg K W s (m+7)) + ch32 (Ereg K W s (m+7)) (Ereg K W s (m+6)) (Ereg K W s (m+5)) +
    K (m+8) + W (m+8)

/-- `blk3 m = Σ0(A_{m+7}) + Maj(A_{m+7},A_{m+6},A_{m+5})`. -/
def blk3 (m : Nat) : BitVec 32 :=
  bigSigma0 (Areg K W s (m+7)) + maj32 (Areg K W s (m+7)) (Areg K W s (m+6)) (Areg K W s (m+5))

/-- Step equation for `E`: `E_{m+4} = A_m + E_m + [Σ1(E_{m+3}) + Ch(E_{m+3},E_{m+2},E_{m+1})
+ K_{m+4} + W_{m+4}]`. -/
theorem E_rec (m : Nat) : Ereg K W s (m+4) = Areg K W s m + Ereg K W s m + blk1 K W s m := by
  have h : Ereg K W s (m+4) = Areg K W s m + (Ereg K W s m + bigSigma1 (Ereg K W s (m+3)) +
      ch32 (Ereg K W s (m+3)) (Ereg K W s (m+2)) (Ereg K W s (m+1)) + K (m+4) + W (m+4)) := rfl
  unfold blk1
  grind

/-- Step equation for `A`: `A_{m+8} + A_{m+4} = E_{m+8} + Σ0(A_{m+7}) + Maj(A_{m+7},A_{m+6},A_{m+5})`. -/
theorem A_rec (m : Nat) : Areg K W s (m+8) + Areg K W s (m+4) = Ereg K W s (m+8) + blk3 K W s m := by
  have hA : Areg K W s (m+8) =
      T1 (K (m+8)) (W (m+8)) (run K W s (m+8)) + T2 (run K W s (m+8)) := rfl
  have hE : Ereg K W s (m+8) = Areg K W s (m+4) + T1 (K (m+8)) (W (m+8)) (run K W s (m+8)) := rfl
  have hT : T2 (run K W s (m+8)) = blk3 K W s m := rfl
  rw [hA, hE, hT]
  grind

/-- Eliminating both `A_{m+4}` and `E_{m+4}`, `E_{m+8}`: `A_{m+8}` in terms of `A_m`, `E_m` and the
three blocks (the `m+4` registers have disappeared). -/
theorem A_real (m : Nat) : Areg K W s (m+8) =
    Areg K W s m + Ereg K W s m + blk1 K W s m + (blk2 K W s m + blk3 K W s m) := by
  have h1 := A_rec K W s m
  have h2 : Ereg K W s (m+8) = Areg K W s (m+4) + Ereg K W s (m+4) + blk2 K W s m :=
    E_rec K W s (m+4)
  have h3 := E_rec K W s m
  grind

end bridges

/-- Differences of the first block: `K` cancels. -/
theorem blk1_diff (K : Nat → BitVec 32) (Wa Wb : Nat → BitVec 32) (sa sb : State8) (m : Nat) :
    blk1 K Wb sb m - blk1 K Wa sa m =
      (bigSigma1 (Ereg K Wb sb (m+3)) - bigSigma1 (Ereg K Wa sa (m+3))) +
      (ch32 (Ereg K Wb sb (m+3)) (Ereg K Wb sb (m+2)) (Ereg K Wb sb (m+1)) -
        ch32 (Ereg K Wa sa (m+3)) (Ereg K Wa sa (m+2)) (Ereg K Wa sa (m+1))) +
      (Wb (m+4) - Wa (m+4)) := by
  unfold blk1
  exact sub_blk _ _ _ _ _ _ _

/-- Differences of the second block: `K` cancels. -/
theorem blk2_diff (K : Nat → BitVec 32) (Wa Wb : Nat → BitVec 32) (sa sb : State8) (m : Nat) :
    blk2 K Wb sb m - blk2 K Wa sa m =
      (bigSigma1 (Ereg K Wb sb (m+7)) - bigSigma1 (Ereg K Wa sa (m+7))) +
      (ch32 (Ereg K Wb sb (m+7)) (Ereg K Wb sb (m+6)) (Ereg K Wb sb (m+5)) -
        ch32 (Ereg K Wa sa (m+7)) (Ereg K Wa sa (m+6)) (Ereg K Wa sa (m+5))) +
      (Wb (m+8) - Wa (m+8)) := by
  unfold blk2
  exact sub_blk _ _ _ _ _ _ _

/-- Differences of the third block. -/
theorem blk3_diff (K : Nat → BitVec 32) (Wa Wb : Nat → BitVec 32) (sa sb : State8) (m : Nat) :
    blk3 K Wb sb m - blk3 K Wa sa m =
      (bigSigma0 (Areg K Wb sb (m+7)) - bigSigma0 (Areg K Wa sa (m+7))) +
      (maj32 (Areg K Wb sb (m+7)) (Areg K Wb sb (m+6)) (Areg K Wb sb (m+5)) -
        maj32 (Areg K Wa sa (m+7)) (Areg K Wa sa (m+6)) (Areg K Wa sa (m+5))) := by
  unfold blk3
  exact sub_pair _ _ _ _

/-- Difference form of the bridge identity for two runs with the same constants `K`
(different messages `Wa`, `Wb` and arbitrary initial states `sa`, `sb`): all `K` terms cancel. -/
theorem bridge_diff (K : Nat → BitVec 32) (Wa Wb : Nat → BitVec 32) (sa sb : State8) (m : Nat) :
    Areg K Wb sb (m+8) - Areg K Wa sa (m+8) =
      (Areg K Wb sb m - Areg K Wa sa m) + (Ereg K Wb sb m - Ereg K Wa sa m) +
      (blk1 K Wb sb m - blk1 K Wa sa m) +
      ((blk2 K Wb sb m - blk2 K Wa sa m) + (blk3 K Wb sb m - blk3 K Wa sa m)) := by
  rw [A_real K Wa sa m, A_real K Wb sb m, sub_four, sub_pair]

/-- `Bridge(9 ↔ 13)`: if `ΔA_5 = ΔE_5 = 0` and `ΔW_13 = 0`, then
`ΔA_13 = ΔW_9 + ΔΣ1(E_8) + ΔCh(E_8,E_7,E_6) + ΔΣ1(E_12) + ΔCh(E_12,E_11,E_10)
         + ΔΣ0(A_12) + ΔMaj(A_12,A_11,A_10)`; `A_9`, `E_9` do not appear. -/
theorem bridge_9_13 (K : Nat → BitVec 32) (Wa Wb : Nat → BitVec 32) (sa sb : State8)
    (hA : Areg K Wb sb 5 = Areg K Wa sa 5) (hE : Ereg K Wb sb 5 = Ereg K Wa sa 5)
    (hW : Wb 13 = Wa 13) :
    Areg K Wb sb 13 - Areg K Wa sa 13 =
      (Wb 9 - Wa 9) +
      (bigSigma1 (Ereg K Wb sb 8) - bigSigma1 (Ereg K Wa sa 8)) +
      (ch32 (Ereg K Wb sb 8) (Ereg K Wb sb 7) (Ereg K Wb sb 6) -
        ch32 (Ereg K Wa sa 8) (Ereg K Wa sa 7) (Ereg K Wa sa 6)) +
      (bigSigma1 (Ereg K Wb sb 12) - bigSigma1 (Ereg K Wa sa 12)) +
      (ch32 (Ereg K Wb sb 12) (Ereg K Wb sb 11) (Ereg K Wb sb 10) -
        ch32 (Ereg K Wa sa 12) (Ereg K Wa sa 11) (Ereg K Wa sa 10)) +
      (bigSigma0 (Areg K Wb sb 12) - bigSigma0 (Areg K Wa sa 12)) +
      (maj32 (Areg K Wb sb 12) (Areg K Wb sb 11) (Areg K Wb sb 10) -
        maj32 (Areg K Wa sa 12) (Areg K Wa sa 11) (Areg K Wa sa 10)) := by
  have h := bridge_diff K Wa Wb sa sb 5
  rw [blk1_diff K Wa Wb sa sb 5, blk2_diff K Wa Wb sa sb 5, blk3_diff K Wa Wb sa sb 5] at h
  simp only [Nat.reduceAdd] at h
  rw [hA, hE, hW] at h
  simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at h
  exact h.trans (by ac_rfl)

/-- `Bridge(10 ↔ 14)`: if `ΔA_6 = ΔE_6 = 0` and `ΔW_14 = 0`, then
`ΔA_14 = ΔW_10 + ΔΣ1(E_9) + ΔCh(E_9,E_8,E_7) + ΔΣ1(E_13) + ΔCh(E_13,E_12,E_11)
         + ΔΣ0(A_13) + ΔMaj(A_13,A_12,A_11)`. -/
theorem bridge_10_14 (K : Nat → BitVec 32) (Wa Wb : Nat → BitVec 32) (sa sb : State8)
    (hA : Areg K Wb sb 6 = Areg K Wa sa 6) (hE : Ereg K Wb sb 6 = Ereg K Wa sa 6)
    (hW : Wb 14 = Wa 14) :
    Areg K Wb sb 14 - Areg K Wa sa 14 =
      (Wb 10 - Wa 10) +
      (bigSigma1 (Ereg K Wb sb 9) - bigSigma1 (Ereg K Wa sa 9)) +
      (ch32 (Ereg K Wb sb 9) (Ereg K Wb sb 8) (Ereg K Wb sb 7) -
        ch32 (Ereg K Wa sa 9) (Ereg K Wa sa 8) (Ereg K Wa sa 7)) +
      (bigSigma1 (Ereg K Wb sb 13) - bigSigma1 (Ereg K Wa sa 13)) +
      (ch32 (Ereg K Wb sb 13) (Ereg K Wb sb 12) (Ereg K Wb sb 11) -
        ch32 (Ereg K Wa sa 13) (Ereg K Wa sa 12) (Ereg K Wa sa 11)) +
      (bigSigma0 (Areg K Wb sb 13) - bigSigma0 (Areg K Wa sa 13)) +
      (maj32 (Areg K Wb sb 13) (Areg K Wb sb 12) (Areg K Wb sb 11) -
        maj32 (Areg K Wa sa 13) (Areg K Wa sa 12) (Areg K Wa sa 11)) := by
  have h := bridge_diff K Wa Wb sa sb 6
  rw [blk1_diff K Wa Wb sa sb 6, blk2_diff K Wa Wb sa sb 6, blk3_diff K Wa Wb sa sb 6] at h
  simp only [Nat.reduceAdd] at h
  rw [hA, hE, hW] at h
  simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at h
  exact h.trans (by ac_rfl)

/-- `Bridge(11 ↔ 15)`: if `ΔA_7 = ΔE_7 = 0` and `ΔW_15 = 0`, then
`ΔA_15 = ΔW_11 + ΔΣ1(E_10) + ΔCh(E_10,E_9,E_8) + ΔΣ1(E_14) + ΔCh(E_14,E_13,E_12)
         + ΔΣ0(A_14) + ΔMaj(A_14,A_13,A_12)`. -/
theorem bridge_11_15 (K : Nat → BitVec 32) (Wa Wb : Nat → BitVec 32) (sa sb : State8)
    (hA : Areg K Wb sb 7 = Areg K Wa sa 7) (hE : Ereg K Wb sb 7 = Ereg K Wa sa 7)
    (hW : Wb 15 = Wa 15) :
    Areg K Wb sb 15 - Areg K Wa sa 15 =
      (Wb 11 - Wa 11) +
      (bigSigma1 (Ereg K Wb sb 10) - bigSigma1 (Ereg K Wa sa 10)) +
      (ch32 (Ereg K Wb sb 10) (Ereg K Wb sb 9) (Ereg K Wb sb 8) -
        ch32 (Ereg K Wa sa 10) (Ereg K Wa sa 9) (Ereg K Wa sa 8)) +
      (bigSigma1 (Ereg K Wb sb 14) - bigSigma1 (Ereg K Wa sa 14)) +
      (ch32 (Ereg K Wb sb 14) (Ereg K Wb sb 13) (Ereg K Wb sb 12) -
        ch32 (Ereg K Wa sa 14) (Ereg K Wa sa 13) (Ereg K Wa sa 12)) +
      (bigSigma0 (Areg K Wb sb 14) - bigSigma0 (Areg K Wa sa 14)) +
      (maj32 (Areg K Wb sb 14) (Areg K Wb sb 13) (Areg K Wb sb 12) -
        maj32 (Areg K Wa sa 14) (Areg K Wa sa 13) (Areg K Wa sa 12)) := by
  have h := bridge_diff K Wa Wb sa sb 7
  rw [blk1_diff K Wa Wb sa sb 7, blk2_diff K Wa Wb sa sb 7, blk3_diff K Wa Wb sa sb 7] at h
  simp only [Nat.reduceAdd] at h
  rw [hA, hE, hW] at h
  simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at h
  exact h.trans (by ac_rfl)
/-! ## Shifted-schedule obstructions -/

/-- A valid schedule can always be shifted by `-1`: `t ↦ W (t+1)` is again a valid schedule. -/
theorem isSched_shift_down {W : Nat → BitVec 32} (h : IsSched W) :
    IsSched (fun t => W (t+1)) := by
  intro t ht
  have h1 := h (t+1) (by omega)
  have e2 : t + 1 - 2 = t - 2 + 1 := by omega
  have e7 : t + 1 - 7 = t - 7 + 1 := by omega
  have e15 : t + 1 - 15 = t - 15 + 1 := by omega
  have e16 : t + 1 - 16 = t - 16 + 1 := by omega
  rw [e2, e7, e15, e16] at h1
  exact h1

/-- At `t = 16` the schedule forces `ΔW_16 = Δσ1(W_14) + ΔW_9 + Δσ0(W_1) + ΔW_0`; hence if
`ΔW_0 = ΔW_1 = ΔW_14 = 0` then `ΔW_16 = ΔW_9`. -/
theorem shift_up_forced {Wa Wb : Nat → BitVec 32} (ha : IsSched Wa) (hb : IsSched Wb)
    (h0 : Wb 0 = Wa 0) (h1 : Wb 1 = Wa 1) (h14 : Wb 14 = Wa 14) :
    Wb 16 - Wa 16 = Wb 9 - Wa 9 := by
  have ea : Wa 16 = sigma1 (Wa 14) + Wa 9 + sigma0 (Wa 1) + Wa 0 := ha 16 (by omega)
  have eb : Wb 16 = sigma1 (Wb 14) + Wb 9 + sigma0 (Wb 1) + Wb 0 := hb 16 (by omega)
  rw [ea, eb, h0, h1, h14]
  grind

/-- The `+1` shifted support (`s = 9`). -/
def supp1 : List Nat := [9, 10, 11, 12, 13, 17, 18, 25, 27]

/-- The `+1` shift of the 9-word schedule is impossible: with `ΔW_9 ≠ 0` the word `W_16` must
be active, but `16 ∉ [9,10,11,12,13,17,18,25,27]`. -/
theorem shift_plus1_impossible {Wa Wb : Nat → BitVec 32} (ha : IsSched Wa) (hb : IsSched Wb)
    (hz : ∀ t, t < 39 → t ∉ supp1 → Wb t = Wa t) (h9 : Wb 9 ≠ Wa 9) : False := by
  have h0 : Wb 0 = Wa 0 := hz 0 (by omega) (by decide)
  have h1 : Wb 1 = Wa 1 := hz 1 (by omega) (by decide)
  have h14 : Wb 14 = Wa 14 := hz 14 (by omega) (by decide)
  have h16 : Wb 16 = Wa 16 := hz 16 (by omega) (by decide)
  have h := shift_up_forced ha hb h0 h1 h14
  rw [h16] at h
  apply h9
  grind

/-! ## The modular `qt = 13` candidate `[8,9,11,16,24,25]` is UNSAT over `Z/2^32` -/

/-! ### XOR/arithmetic helper facts -/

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

theorem xor_cancel_left (a b : BitVec 32) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- If `a - b = 2^31` then `a` and `b` differ exactly in the top bit. -/
theorem sub_top_xor (a b : BitVec 32) (h : a - b = 0x80000000#32) : a ^^^ b = 0x80000000#32 := by
  have h1 : a = b + 0x80000000#32 := by
    rw [← h]
    grind
  rw [h1, add_top_eq_xor, BitVec.xor_comm b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Flipping bits `28, 24, 13` changes the value by `±2^13` modulo `2^14` (`σ0(2^31) = 0x11002000`). -/
def flipCheck (r : Nat) : Bool := decide ((2^14 - r + (r ^^^ 2^13)) % 2^14 = 2^13)

theorem flip_check_all : rangeAll flipCheck 14 0 = true := by decide +kernel

theorem flip_low14 (x : BitVec 32) : ((x ^^^ 0x11002000#32) - x).toNat % 2^14 = 2^13 := by
  have hX := x.isLt
  have hr : x.toNat % 2^14 < 2^14 := Nat.mod_lt _ (by decide)
  have hf := rangeAll_sound flipCheck 14 0 flip_check_all (x.toNat % 2^14) (Nat.zero_le _)
    (by omega)
  simp only [flipCheck, decide_eq_true_eq] at hf
  have hM : (0x11002000#32).toNat % 2^14 = 2^13 := by decide
  have hY : (x ^^^ 0x11002000#32).toNat % 2^14 = (x.toNat % 2^14) ^^^ 2^13 := by
    rw [BitVec.toNat_xor, Nat.xor_mod_two_pow, hM]
  rw [BitVec.toNat_sub]
  omega

/-- If `b - a = 2^31` then `σ0 b - σ0 a ≡ 2^13 (mod 2^14)`. -/
theorem sigma0_flip_low14 (a b : BitVec 32) (h : b - a = 0x80000000#32) :
    (sigma0 b - sigma0 a).toNat % 2^14 = 2^13 := by
  have hx : b ^^^ a = 0x80000000#32 := sub_top_xor b a h
  have hb : b = a ^^^ 0x80000000#32 := by
    rw [← hx, BitVec.xor_comm b a, xor_cancel_left]
  have hs : sigma0 (0x80000000#32) = 0x11002000#32 := by decide
  have h2 : sigma0 b = sigma0 a ^^^ 0x11002000#32 := by
    rw [hb, sigma0_xor, hs]
  rw [h2]
  exact flip_low14 (sigma0 a)

/-! ### `σ0` is invertible: an explicit inverse -/

/-- Columns of `σ0⁻¹`: the `j`-th entry is `σ0⁻¹(2^j)`. -/
def inv0Cols : List (BitVec 32) :=
  [0x185744e9#32, 0x30ae89d2#32, 0x615d13a4#32, 0xdaed63a1#32,
   0x9cd03a8e#32, 0x08fdcc39#32, 0x11fb9872#32, 0x23f730e4#32,
   0x5fb92521#32, 0xbf724a42#32, 0x57ee6948#32, 0xafdcd290#32,
   0x76b358ec#32, 0xf531f531#32, 0xc36917ae#32, 0xb78f9679#32,
   0x4615d13e#32, 0x947ce695#32, 0x19a4740f#32, 0x2b1facf7#32,
   0x4e681d07#32, 0x84877ee7#32, 0x385344eb#32, 0x70a689d6#32,
   0xf91a5745#32, 0xc36917af#32, 0xb78f967b#32, 0x4615d13a#32,
   0x8c2ba274#32, 0x290afdcd#32, 0x4a42bf73#32, 0x94857ee6#32]

def invCol (j : Nat) : BitVec 32 := inv0Cols.getD j 0#32

def invAcc (x : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | n+1 => invAcc x n ^^^ (if x.getLsbD n then invCol n else 0#32)

/-- `σ0⁻¹` as the XOR of the columns selected by the bits of `x`. -/
def sigma0Inv (x : BitVec 32) : BitVec 32 := invAcc x 32

theorem cond_xor (b1 b2 : Bool) (c : BitVec 32) :
    (if (b1 ^^ b2) = true then c else 0#32) =
      (if b1 = true then c else 0#32) ^^^ (if b2 = true then c else 0#32) := by
  cases b1 <;> cases b2 <;> simp

theorem invAcc_xor (x y : BitVec 32) (n : Nat) :
    invAcc (x ^^^ y) n = invAcc x n ^^^ invAcc y n := by
  induction n with
  | zero => simp [invAcc]
  | succ n ih =>
    simp only [invAcc, ih, BitVec.getLsbD_xor, cond_xor]
    ac_rfl

theorem sigma0Inv_xor : IsXorLin sigma0Inv := by
  intro x y
  exact invAcc_xor x y 32

theorem sigma0_xorlin : IsXorLin sigma0 := sigma0_xor

theorem id_xorlin : IsXorLin (fun x => x) := by
  intro x y
  rfl

theorem sigma0Inv_sigma0_unit : ∀ i : Fin 32, sigma0Inv (sigma0 (unit i.val)) = unit i.val := by
  decide +kernel

theorem sigma0Inv_sigma0 (x : BitVec 32) : sigma0Inv (sigma0 x) = x :=
  linear_ext (f := fun x => sigma0Inv (sigma0 x)) (g := fun x => x)
    (sigma0Inv_xor.comp sigma0_xorlin) id_xorlin
    (fun i hi => sigma0Inv_sigma0_unit ⟨i, hi⟩) x

/-- The unique preimage of the top bit under `σ0` is `0x94857ee6`. -/
theorem sigma0_preimage_top (x : BitVec 32) (h : sigma0 x = 0x80000000#32) :
    x = 0x94857ee6#32 := by
  have h1 := sigma0Inv_sigma0 x
  rw [h] at h1
  rw [← h1]
  decide

/-- `low14_sum_zero`: three words summing to `0`, two of which are `≡ 2^13 (mod 2^14)`,
force the third to be `≡ 0 (mod 2^14)`. -/
theorem low14_sum_zero (x8 x9 x16 : BitVec 32) (h : x8 + x9 + x16 = 0#32)
    (h9 : x9.toNat % 2^14 = 2^13) (h16 : x16.toNat % 2^14 = 2^13) : x8.toNat % 2^14 = 0 := by
  bv_omega

/-! ### The theorem -/

/-- The 6-word support. -/
def supp13 : List Nat := [8, 9, 11, 16, 24, 25]

/-- A word `d` with `d + d = 0` and `d ≠ 0` is `2^31`. -/
theorem double_zero_top (d : BitVec 32) (h : d + d = 0#32) (hne : d ≠ 0#32) :
    d = 0x80000000#32 := by
  bv_omega

theorem eq_of_sub_eq_zero (x y : BitVec 32) (h : x - y = 0#32) : x = y := by
  grind

/-- If `x - y ≡ 0 (mod 2^14)` then `x ≡ y (mod 2^14)`. -/
theorem mod14_eq_of_sub (x y : BitVec 32) (h : (x - y).toNat % 2^14 = 0) :
    x.toNat % 2^14 = y.toNat % 2^14 := by
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.toNat_sub] at h
  omega

/-- `t = 25`: `ΔW_25 = ΔW_9` when `W_23, W_18, W_10` agree. -/
theorem qt13_d25 {Wa Wb : Nat → BitVec 32} (ha : IsSched Wa) (hb : IsSched Wb)
    (e23 : Wb 23 = Wa 23) (e18 : Wb 18 = Wa 18) (e10 : Wb 10 = Wa 10) :
    Wb 25 - Wa 25 = Wb 9 - Wa 9 := by
  have a25 : Wa 25 = sigma1 (Wa 23) + Wa 18 + sigma0 (Wa 10) + Wa 9 := ha 25 (by omega)
  have b25 : Wb 25 = sigma1 (Wb 23) + Wb 18 + sigma0 (Wb 10) + Wb 9 := hb 25 (by omega)
  rw [a25, b25, e23, e18, e10]
  grind

/-- `t = 32`: `ΔW_25 + ΔW_16 = 0` when `W_32, W_30, W_17` agree. -/
theorem qt13_sum32 {Wa Wb : Nat → BitVec 32} (ha : IsSched Wa) (hb : IsSched Wb)
    (e32 : Wb 32 = Wa 32) (e30 : Wb 30 = Wa 30) (e17 : Wb 17 = Wa 17) :
    (Wb 25 - Wa 25) + (Wb 16 - Wa 16) = 0#32 := by
  have a32 : Wa 32 = sigma1 (Wa 30) + Wa 25 + sigma0 (Wa 17) + Wa 16 := ha 32 (by omega)
  have b32 : Wb 32 = sigma1 (Wb 30) + Wb 25 + sigma0 (Wb 17) + Wb 16 := hb 32 (by omega)
  rw [e30, e17] at b32
  grind

/-- `t = 23`: with `ΔW_16 = 2^31` and `W_23, W_21, W_7` agreeing, `Δσ0(W_8) = 2^31`. -/
theorem qt13_s8 {Wa Wb : Nat → BitVec 32} (ha : IsSched Wa) (hb : IsSched Wb)
    (e23 : Wb 23 = Wa 23) (e21 : Wb 21 = Wa 21) (e7 : Wb 7 = Wa 7)
    (hd16 : Wb 16 - Wa 16 = 0x80000000#32) :
    sigma0 (Wb 8) - sigma0 (Wa 8) = 0x80000000#32 := by
  have a23 : Wa 23 = sigma1 (Wa 21) + Wa 16 + sigma0 (Wa 8) + Wa 7 := ha 23 (by omega)
  have b23 : Wb 23 = sigma1 (Wb 21) + Wb 16 + sigma0 (Wb 8) + Wb 7 := hb 23 (by omega)
  rw [e21, e7] at b23
  grind

/-- `t = 24, 31`: `ΔW_8 + Δσ0(W_9) + Δσ0(W_16) = 0`. -/
theorem qt13_sum8 {Wa Wb : Nat → BitVec 32} (ha : IsSched Wa) (hb : IsSched Wb)
    (e31 : Wb 31 = Wa 31) (e29 : Wb 29 = Wa 29) (e15 : Wb 15 = Wa 15)
    (e22 : Wb 22 = Wa 22) (e17 : Wb 17 = Wa 17) :
    (Wb 8 - Wa 8) + (sigma0 (Wb 9) - sigma0 (Wa 9)) +
      (sigma0 (Wb 16) - sigma0 (Wa 16)) = 0#32 := by
  have a24 : Wa 24 = sigma1 (Wa 22) + Wa 17 + sigma0 (Wa 9) + Wa 8 := ha 24 (by omega)
  have b24 : Wb 24 = sigma1 (Wb 22) + Wb 17 + sigma0 (Wb 9) + Wb 8 := hb 24 (by omega)
  have a31 : Wa 31 = sigma1 (Wa 29) + Wa 24 + sigma0 (Wa 16) + Wa 15 := ha 31 (by omega)
  have b31 : Wb 31 = sigma1 (Wb 29) + Wb 24 + sigma0 (Wb 16) + Wb 15 := hb 31 (by omega)
  rw [e29, e15] at b31
  rw [e22, e17] at b24
  grind

/-- The modular `qt = 13` candidate with support `[8, 9, 11, 16, 24, 25]` is UNSAT over `Z/2^32`:
there are no two valid schedules `Wa`, `Wb` that differ at `W_9` and agree at every word below `39`
outside the support. -/
theorem qt13_unsat {Wa Wb : Nat → BitVec 32} (ha : IsSched Wa) (hb : IsSched Wb)
    (hz : ∀ t, t < 39 → t ∉ supp13 → Wb t = Wa t) (h9 : Wb 9 ≠ Wa 9) : False := by
  -- the words outside the support that the argument needs
  have e0 : Wb 0 = Wa 0 := hz 0 (by omega) (by decide)
  have e1 : Wb 1 = Wa 1 := hz 1 (by omega) (by decide)
  have e7 : Wb 7 = Wa 7 := hz 7 (by omega) (by decide)
  have e10 : Wb 10 = Wa 10 := hz 10 (by omega) (by decide)
  have e14 : Wb 14 = Wa 14 := hz 14 (by omega) (by decide)
  have e15 : Wb 15 = Wa 15 := hz 15 (by omega) (by decide)
  have e17 : Wb 17 = Wa 17 := hz 17 (by omega) (by decide)
  have e18 : Wb 18 = Wa 18 := hz 18 (by omega) (by decide)
  have e21 : Wb 21 = Wa 21 := hz 21 (by omega) (by decide)
  have e22 : Wb 22 = Wa 22 := hz 22 (by omega) (by decide)
  have e23 : Wb 23 = Wa 23 := hz 23 (by omega) (by decide)
  have e29 : Wb 29 = Wa 29 := hz 29 (by omega) (by decide)
  have e30 : Wb 30 = Wa 30 := hz 30 (by omega) (by decide)
  have e31 : Wb 31 = Wa 31 := hz 31 (by omega) (by decide)
  have e32 : Wb 32 = Wa 32 := hz 32 (by omega) (by decide)
  -- t = 16, 25, 32:  ΔW_16 = ΔW_25 = ΔW_9  and  ΔW_25 + ΔW_16 = 0, hence ΔW_9 = 2^31
  have d16 : Wb 16 - Wa 16 = Wb 9 - Wa 9 := shift_up_forced ha hb e0 e1 e14
  have d25 : Wb 25 - Wa 25 = Wb 9 - Wa 9 := qt13_d25 ha hb e23 e18 e10
  have dsum := qt13_sum32 ha hb e32 e30 e17
  rw [d25, d16] at dsum
  have hne : Wb 9 - Wa 9 ≠ 0#32 := fun h => h9 (eq_of_sub_eq_zero _ _ h)
  have hd9 : Wb 9 - Wa 9 = 0x80000000#32 := double_zero_top _ dsum hne
  have hd16 : Wb 16 - Wa 16 = 0x80000000#32 := d16.trans hd9
  -- t = 23:  σ0(Wb 8) - σ0(Wa 8) = 2^31, hence Wb 8 ⊕ Wa 8 = σ0⁻¹(2^31) = 0x94857ee6
  have hs8 := qt13_s8 ha hb e23 e21 e7 hd16
  have hx8 : sigma0 (Wb 8) ^^^ sigma0 (Wa 8) = 0x80000000#32 := sub_top_xor _ _ hs8
  have hX8 : Wb 8 ^^^ Wa 8 = 0x94857ee6#32 := by
    apply sigma0_preimage_top
    rw [sigma0_xor]
    exact hx8
  -- t = 24, 31:  ΔW_8 + Δσ0(W_9) + Δσ0(W_16) = 0 with both Δσ0 ≡ 2^13 (mod 2^14)
  have h8sum := qt13_sum8 ha hb e31 e29 e15 e22 e17
  have f9 : (sigma0 (Wb 9) - sigma0 (Wa 9)).toNat % 2^14 = 2^13 :=
    sigma0_flip_low14 (Wa 9) (Wb 9) hd9
  have f16 : (sigma0 (Wb 16) - sigma0 (Wa 16)).toNat % 2^14 = 2^13 :=
    sigma0_flip_low14 (Wa 16) (Wb 16) hd16
  have hlow8 : (Wb 8 - Wa 8).toNat % 2^14 = 0 := low14_sum_zero _ _ _ h8sum f9 f16
  -- so Wb 8 ≡ Wa 8 (mod 2^14): the low 14 bits of Wb 8 ⊕ Wa 8 vanish ...
  have hres : (Wb 8).toNat % 2^14 = (Wa 8).toNat % 2^14 := mod14_eq_of_sub _ _ hlow8
  have hxor : (Wb 8 ^^^ Wa 8).toNat % 2^14 = 0 := by
    rw [BitVec.toNat_xor, Nat.xor_mod_two_pow, hres, Nat.xor_self]
  -- ... but the low 14 bits of 0x94857ee6 are 0x3ee6 ≠ 0.
  rw [hX8] at hxor
  revert hxor
  decide

/-! ## Axiom audit -/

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
#print axioms Dword_toNat
#print axioms Dword_lt
#print axioms Dword_toggle
#print axioms ofNat_toNat11
#print axioms toggleOKA_all
#print axioms toggleOKB_all
#print axioms groupA_toggle
#print axioms groupB_toggle
#print axioms getLsbD_eight
#print axioms groupA_pair
#print axioms groupB_pair
#print axioms groupA_lanes
#print axioms groupB_lanes
#print axioms groupA_pairs_k331
#print axioms groupA_pairs_k431
#print axioms groupB_pairs_k321
#print axioms groupB_pairs_k421
#print axioms groupA_toggle_closed
#print axioms groupB_toggle_closed
#print axioms c18_eq_pc18
#print axioms c18_indep_u10
#print axioms c18v_eq_pc18v
#print axioms testBit_congr_low
#print axioms mod_pow_prefix
#print axioms add_bit_prefix
#print axioms Dword_eq_Dn
#print axioms uWord_bit
#print axioms zWord_bit
#print axioms c18Lane_prefix_compress
#print axioms u10_depends_on_high_bits
#print axioms compression_decomp
#print axioms compression_unique
#print axioms sub_blk
#print axioms sub_pair
#print axioms sub_four
#print axioms E_rec
#print axioms A_rec
#print axioms A_real
#print axioms blk1_diff
#print axioms blk2_diff
#print axioms blk3_diff
#print axioms bridge_diff
#print axioms bridge_9_13
#print axioms bridge_10_14
#print axioms bridge_11_15
#print axioms isSched_shift_down
#print axioms shift_up_forced
#print axioms shift_plus1_impossible
#print axioms add_top_eq_xor_nat
#print axioms add_top_eq_xor
#print axioms xor_cancel_left
#print axioms sub_top_xor
#print axioms flip_check_all
#print axioms flip_low14
#print axioms sigma0_flip_low14
#print axioms cond_xor
#print axioms invAcc_xor
#print axioms sigma0Inv_xor
#print axioms sigma0_xorlin
#print axioms id_xorlin
#print axioms sigma0Inv_sigma0_unit
#print axioms sigma0Inv_sigma0
#print axioms sigma0_preimage_top
#print axioms low14_sum_zero
#print axioms double_zero_top
#print axioms eq_of_sub_eq_zero
#print axioms mod14_eq_of_sub
#print axioms qt13_d25
#print axioms qt13_sum32
#print axioms qt13_s8
#print axioms qt13_sum8
#print axioms qt13_unsat

end Sha256R39B31V80PyramidProofs
