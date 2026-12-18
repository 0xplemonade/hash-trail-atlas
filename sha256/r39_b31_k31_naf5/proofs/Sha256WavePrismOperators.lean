/-!
# Sha256WavePrismOperators

Pure-kernel Lean 4 formalization (core only, no imports, no `Mathlib`) of the "Wave / Prism /
Acoustic / Nonlinear-24-Word" operator theorems about the SHA-256 message schedule and the exact
modular round.

Everything is over `BitVec 32`.  Contents:

* `comm_nilpotent`, `comm_cube_ne_zero`: the additive commutator `C = σ0∘σ1 ⊕ σ1∘σ0` of the two
  message-schedule operators is nilpotent of index exactly four (`C⁴ = 0`, `C³ 1 = 0x801000 ≠ 0`).
* acoustic resonances: the constant wave `v = 0xfdbd997d` and the period-two wave
  `(x, y) = (0x747999ce, 0x89c400b3)` are exact `BinSchedule` solutions.
* echo zeros: the impulse response `G` of the schedule satisfies `G 9 = G 13 = 0`, `G 7 = id`,
  `G 2 = σ1`, and lifts to pulse schedules.
* Theorem 6: for arbitrary round constants `K` the map "(eight registers, sixteen schedule words)
  ↦ the first 24 `a`-register outputs of the exact modular compression" is a bijection of
  `State8 × (Fin 16 → BitVec 32)` onto `Fin 24 → BitVec 32`, with an explicit inverse `inv24`.
* `Σ0ᵀ` band theorems: the transpose `rotl 2 ⊕ rotl 13 ⊕ rotl 22` of `Σ0` never maps the band
  `[2^(m-1), 2^m)` into itself for `m ≤ 18`, has exactly sixteen such points for `m = 19`
  (an affine space `0x50281 ⊕ span{0x402, 0x804, 0x1008, 0x2010}`), and has witnesses for
  `m = 19 … 32`.  The statement "`s < 2^18 ⇒ Σ0ᵀ s ≥ 2^18`" is false (`sigma0T_tentative_false`),
  and `bigSigma0T_is_transpose` certifies that `Σ0ᵀ` is the GF(2) transpose of `Σ0`.

Proof methods: kernel evaluation (`decide +kernel`, `decide`, `rfl`), `omega`, the core `grind`
commutative-ring solver for the `BitVec 32` `+`/`-` identities, and explicit bit-level
certificates for the `Σ0ᵀ` band theorem (bands `k < 18`) with a chunked exhaustive search only for
the `m = 19` band.  Nothing is evaluated by compiled (native) code, no bit-blasting oracle or
external solver is used, and there are neither placeholder proofs nor added assumptions: the axiom
audit (`#print axioms` for every theorem) is at the end of the file and lists only the three
standard Lean foundations (or none).
-/

namespace Sha256WavePrismOperators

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

/-! ## Nilpotent commutator -/

/-- `C x = σ0(σ1 x) ⊕ σ1(σ0 x)`: the additive commutator of the two message-schedule operators. -/
def comm (x : BitVec 32) : BitVec 32 := sigma0 (sigma1 x) ^^^ sigma1 (sigma0 x)

theorem comm_xor : IsXorLin comm := by
  intro x y
  simp only [comm, sigma0_xor, sigma1_xor]
  ac_rfl

theorem comm4_xor : IsXorLin (fun x => comm (comm (comm (comm x)))) :=
  comm_xor.comp (comm_xor.comp (comm_xor.comp comm_xor))

theorem comm4_unit : ∀ i : Fin 32, comm (comm (comm (comm (unit i.val)))) = 0#32 := by
  decide +kernel

/-- `(σ0σ1 ⊕ σ1σ0)^4 = 0` on all of `BitVec 32`. -/
theorem comm_nilpotent (x : BitVec 32) : comm (comm (comm (comm x))) = 0#32 :=
  linear_ext (f := fun x => comm (comm (comm (comm x)))) (g := fun _ => 0#32)
    comm4_xor zero_xorlin (fun i hi => comm4_unit ⟨i, hi⟩) x

theorem comm_cube_witness : comm (comm (comm 1#32)) = 0x00801000#32 := by decide

/-- The nilpotency index is exactly 4: the cube of the commutator is not zero. -/
theorem comm_cube_ne_zero : comm (comm (comm 1#32)) ≠ 0#32 := by decide

/-! ## Acoustic resonances and binary schedule waves -/

def vRes : BitVec 32 := 0xfdbd997d#32
def xRes : BitVec 32 := 0x747999ce#32
def yRes : BitVec 32 := 0x89c400b3#32

/-- `v = σ0 v ⊕ σ1 v`: the constant vector is a fixed point of the XOR schedule. -/
theorem resonance_v : vRes ^^^ sigma0 vRes ^^^ sigma1 vRes = 0#32 := by decide
theorem resonance_x : sigma1 xRes = yRes ^^^ sigma0 yRes := by decide
theorem resonance_y : sigma1 yRes = xRes ^^^ sigma0 xRes := by decide
theorem resonance_sum : xRes ^^^ yRes = vRes := by decide
theorem resonance_ne : xRes ≠ yRes := by decide

/-- A sequence obeying the binary (XOR) SHA-256 message-schedule recurrence. -/
def BinSchedule (w : Nat → BitVec 32) : Prop :=
  ∀ t, 16 ≤ t → w t = sigma1 (w (t-2)) ^^^ w (t-7) ^^^ sigma0 (w (t-15)) ^^^ w (t-16)

/-- The constant sequence `v, v, v, …` solves the XOR schedule. -/
theorem const_wave_schedule : BinSchedule (fun _ => vRes) := by
  intro t _
  show vRes = sigma1 vRes ^^^ vRes ^^^ sigma0 vRes ^^^ vRes
  decide

/-- The period-two sequence `x, y, x, y, …`. -/
def waveXY (t : Nat) : BitVec 32 := if t % 2 = 0 then xRes else yRes

theorem wave_xy_schedule : BinSchedule waveXY := by
  intro t ht
  rcases Nat.mod_two_eq_zero_or_one t with hp | hp
  · have h2 : (t - 2) % 2 = 0 := by omega
    have h7 : (t - 7) % 2 = 1 := by omega
    have h15 : (t - 15) % 2 = 1 := by omega
    have h16 : (t - 16) % 2 = 0 := by omega
    have e0 : waveXY t = xRes := by unfold waveXY; rw [ite_eq_left hp]
    have e2 : waveXY (t - 2) = xRes := by unfold waveXY; rw [ite_eq_left h2]
    have e7 : waveXY (t - 7) = yRes := by unfold waveXY; rw [ite_eq_right (by omega)]
    have e15 : waveXY (t - 15) = yRes := by unfold waveXY; rw [ite_eq_right (by omega)]
    have e16 : waveXY (t - 16) = xRes := by unfold waveXY; rw [ite_eq_left h16]
    rw [e0, e2, e7, e15, e16]
    decide
  · have h2 : (t - 2) % 2 = 1 := by omega
    have h7 : (t - 7) % 2 = 0 := by omega
    have h15 : (t - 15) % 2 = 0 := by omega
    have h16 : (t - 16) % 2 = 1 := by omega
    have e0 : waveXY t = yRes := by unfold waveXY; rw [ite_eq_right (by omega)]
    have e2 : waveXY (t - 2) = yRes := by unfold waveXY; rw [ite_eq_right (by omega)]
    have e7 : waveXY (t - 7) = xRes := by unfold waveXY; rw [ite_eq_left h7]
    have e15 : waveXY (t - 15) = xRes := by unfold waveXY; rw [ite_eq_left h15]
    have e16 : waveXY (t - 16) = yRes := by unfold waveXY; rw [ite_eq_right (by omega)]
    rw [e0, e2, e7, e15, e16]
    decide

/-- The two phases of the period-two wave differ, and add up to the constant wave. -/
theorem wave_xy_phases : waveXY 0 ≠ waveXY 1 ∧ waveXY 0 ^^^ waveXY 1 = vRes := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## Echo zeros of the impulse response -/

theorem sigma1_zero : sigma1 0#32 = 0#32 := by decide
theorem sigma0_zero : sigma0 0#32 = 0#32 := by decide

/-- Impulse response of the XOR schedule: `G 0 = id`, `G t = σ1∘G(t-2) ⊕ G(t-7) ⊕ σ0∘G(t-15) ⊕ G(t-16)`
for `t ≥ 1`, with `G` of a negative index equal to `0`. -/
def G : Nat → BitVec 32 → BitVec 32
  | 0, w => w
  | t+1, w =>
      sigma1 (if 2 ≤ t+1 then G (t+1-2) w else 0#32) ^^^
      (if 7 ≤ t+1 then G (t+1-7) w else 0#32) ^^^
      sigma0 (if 15 ≤ t+1 then G (t+1-15) w else 0#32) ^^^
      (if 16 ≤ t+1 then G (t+1-16) w else 0#32)

theorem G_zero (w : BitVec 32) : G 0 w = w := by rw [G]

theorem G_succ (t : Nat) (w : BitVec 32) : G (t+1) w =
      sigma1 (if 2 ≤ t+1 then G (t+1-2) w else 0#32) ^^^
      (if 7 ≤ t+1 then G (t+1-7) w else 0#32) ^^^
      sigma0 (if 15 ≤ t+1 then G (t+1-15) w else 0#32) ^^^
      (if 16 ≤ t+1 then G (t+1-16) w else 0#32) := by rw [G]

theorem G_1 (w : BitVec 32) : G 1 w = 0#32 := by
  simpa [sigma0_zero, sigma1_zero] using G_succ 0 w
theorem G_2 (w : BitVec 32) : G 2 w = sigma1 w := by
  simpa [G_zero, sigma0_zero, sigma1_zero] using G_succ 1 w
theorem G_3 (w : BitVec 32) : G 3 w = 0#32 := by
  simpa [G_1, sigma1_zero, sigma0_zero] using G_succ 2 w
theorem G_4 (w : BitVec 32) : G 4 w = sigma1 (sigma1 w) := by
  simpa [G_2, sigma0_zero, sigma1_zero] using G_succ 3 w
theorem G_5 (w : BitVec 32) : G 5 w = 0#32 := by
  simpa [G_3, sigma1_zero, sigma0_zero] using G_succ 4 w
theorem G_6 (w : BitVec 32) : G 6 w = sigma1 (sigma1 (sigma1 w)) := by
  simpa [G_4, sigma0_zero, sigma1_zero] using G_succ 5 w
/-- Echo: the impulse returns unchanged after seven steps. -/
theorem G_7 (w : BitVec 32) : G 7 w = w := by
  simpa [G_5, G_zero, sigma1_zero, sigma0_zero] using G_succ 6 w
theorem G_8 (w : BitVec 32) : G 8 w = sigma1 (sigma1 (sigma1 (sigma1 w))) := by
  simpa [G_6, G_1, sigma0_zero, sigma1_zero] using G_succ 7 w
/-- First echo zero. -/
theorem G_9 (w : BitVec 32) : G 9 w = 0#32 := by
  simpa [G_7, G_2, sigma0_zero, sigma1_zero] using G_succ 8 w
theorem G_10 (w : BitVec 32) : G 10 w = sigma1 (sigma1 (sigma1 (sigma1 (sigma1 w)))) := by
  simpa [G_8, G_3, sigma0_zero, sigma1_zero] using G_succ 9 w
theorem G_11 (w : BitVec 32) : G 11 w = sigma1 (sigma1 w) := by
  simpa [G_9, G_4, sigma1_zero, sigma0_zero] using G_succ 10 w
theorem G_12 (w : BitVec 32) : G 12 w = sigma1 (sigma1 (sigma1 (sigma1 (sigma1 (sigma1 w))))) := by
  simpa [G_10, G_5, sigma0_zero, sigma1_zero] using G_succ 11 w
/-- Second echo zero. -/
theorem G_13 (w : BitVec 32) : G 13 w = 0#32 := by
  simpa [G_11, G_6, sigma0_zero, sigma1_zero] using G_succ 12 w

/-- A pulse schedule: zero before `p`, the value `d` at `p`, and the XOR recurrence afterwards. -/
def IsPulse (p : Nat) (d : BitVec 32) (W : Nat → BitVec 32) : Prop :=
  (∀ i, i < p → W i = 0#32) ∧ W p = d ∧
  ∀ t, p < t → W t = sigma1 (W (t-2)) ^^^ W (t-7) ^^^ sigma0 (W (t-15)) ^^^ W (t-16)

/-- A pulse injected at schedule position `p ≥ 16` evolves exactly by the impulse response `G`. -/
theorem pulse_response {p : Nat} (hp : 16 ≤ p) {d : BitVec 32} {W : Nat → BitVec 32}
    (h : IsPulse p d W) : ∀ t, W (p + t) = G t d := by
  obtain ⟨hz, hd, hr⟩ := h
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    cases t with
    | zero => simpa [G_zero] using hd
    | succ t =>
      have hk : ∀ k, 1 ≤ k → W (p + (t+1) - k) = if k ≤ t+1 then G (t+1-k) d else 0#32 := by
        intro k hk1
        by_cases hle : k ≤ t+1
        · have e : p + (t+1) - k = p + (t+1-k) := by omega
          rw [ite_eq_left hle, e]
          exact ih (t+1-k) (by omega)
        · rw [ite_eq_right hle]
          exact hz _ (by omega)
      have hrec := hr (p + (t+1)) (by omega)
      rw [hrec, G_succ, hk 2 (by omega), hk 7 (by omega), hk 15 (by omega), hk 16 (by omega)]

/-- A pulse is silent exactly 9 and 13 words after its injection. -/
theorem pulse_echo_zeros {p : Nat} (hp : 16 ≤ p) {d : BitVec 32} {W : Nat → BitVec 32}
    (h : IsPulse p d W) : W (p + 9) = 0#32 ∧ W (p + 13) = 0#32 := by
  constructor
  · rw [pulse_response hp h 9, G_9]
  · rw [pulse_response hp h 13, G_13]

/-- ... and it is repeated verbatim 7 words after its injection. -/
theorem pulse_echo_seven {p : Nat} (hp : 16 ≤ p) {d : BitVec 32} {W : Nat → BitVec 32}
    (h : IsPulse p d W) : W (p + 7) = d := by
  rw [pulse_response hp h 7, G_7]

/-! ## Σ0ᵀ band theorems -/

/-- The transposed big-sigma-0 operator `rotl(s,2) ^ rotl(s,13) ^ rotl(s,22)`. -/
def bigSigma0T (s : BitVec 32) : BitVec 32 :=
  s.rotateLeft 2 ^^^ s.rotateLeft 13 ^^^ s.rotateLeft 22

/-! ### `Σ0ᵀ` is the transpose of `Σ0` -/

theorem rotl_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y).rotateLeft n = x.rotateLeft n ^^^ y.rotateLeft n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor]
  by_cases h : i < n % 32 <;> simp [h, hi]

/-- `Σ0` is XOR-linear. -/
theorem bigSigma0_xorlin : IsXorLin bigSigma0 := by
  intro x y
  simp only [bigSigma0, rotr_xor]
  ac_rfl

/-- `Σ0ᵀ` is XOR-linear. -/
theorem bigSigma0T_xorlin : IsXorLin bigSigma0T := by
  intro x y
  simp only [bigSigma0T, rotl_xor]
  ac_rfl

/-- `Σ0ᵀ` is the matrix transpose of `Σ0` over GF(2): entry `(j, i)` of `Σ0` (bit `j` of the image
of the unit vector `e_i`) equals entry `(i, j)` of `Σ0ᵀ` (bit `i` of the image of `e_j`).  Together
with the two linearity theorems this characterises `Σ0ᵀ` completely. -/
theorem bigSigma0T_is_transpose :
    ∀ i j : Fin 32,
      (bigSigma0 (unit i.val)).getLsbD j.val = (bigSigma0T (unit j.val)).getLsbD i.val := by
  decide +kernel

/-! ### Bit formulas for rotations -/

/-- Bit `p ≥ r` of `rotl(s, r)` is bit `p - r` of `s`. -/
theorem rot_bit_ge (s : BitVec 32) (r p : Nat) (hr : r < 32) (h1 : r ≤ p) (h2 : p < 32) :
    (s.rotateLeft r).getLsbD p = s.getLsbD (p - r) := by
  have e : r % 32 = r := Nat.mod_eq_of_lt hr
  have h3 : ¬ p < r := by omega
  have h4 : decide (p < 32) = true := decide_eq_true h2
  rw [BitVec.getLsbD_rotateLeft, e, h4, ite_eq_right h3] <;> simp

/-- Bit `p < r` of `rotl(s, r)` is bit `32 - r + p` of `s` (the wrap-around part). -/
theorem rot_bit_lt (s : BitVec 32) (r p : Nat) (hr : r < 32) (h1 : p < r) :
    (s.rotateLeft r).getLsbD p = s.getLsbD (32 - r + p) := by
  have e : r % 32 = r := Nat.mod_eq_of_lt hr
  rw [BitVec.getLsbD_rotateLeft, e, ite_eq_left h1]

/-- All bits strictly above the leading bit `k` vanish. -/
theorem getLsbD_hi (k : Nat) (s : BitVec 32) (h2 : s.toNat < 2^(k+1)) (j : Nat) (hj : k < j) :
    s.getLsbD j = false := by
  have h3 : s.toNat < 2^j :=
    Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.testBit_lt_two_pow h3

/-- The leading bit of a number in `[2^k, 2^(k+1))` is set. -/
theorem getLsbD_lead (k : Nat) (s : BitVec 32) (h1 : 2^k ≤ s.toNat) (h2 : s.toNat < 2^(k+1)) :
    s.getLsbD k = true := by
  have hp : 2^(k+1) = 2^k + 2^k := by rw [Nat.pow_succ]; omega
  have hlt : s.toNat - 2^k < 2^k := by omega
  have e : s.toNat = 2^k + (s.toNat - 2^k) := by omega
  have h3 : (s.toNat - 2^k).testBit k = false := Nat.testBit_lt_two_pow hlt
  have h4 : s.toNat.testBit k = true := by
    rw [e, Nat.testBit_two_pow_add_eq, h3] <;> rfl
  exact h4

/-- A set bit at position `p` forces the value to be at least `2^p`. -/
theorem two_pow_le_of_getLsbD (x : BitVec 32) (p : Nat) (h : x.getLsbD p = true) :
    2^p ≤ x.toNat :=
  Nat.ge_two_pow_of_testBit h

/-- Bands `k ≤ 10`: bit `k+2` of `Σ0ᵀ s` is the (set) leading bit of `s`, shifted by `2`. -/
theorem band_low (k : Nat) (hk : k ≤ 10) (s : BitVec 32) (hlo : s.getLsbD k = true)
    (hhi : ∀ j, k < j → s.getLsbD j = false) : (bigSigma0T s).getLsbD (k+2) = true := by
  have h1 : (s.rotateLeft 2).getLsbD (k+2) = true := by
    rw [rot_bit_ge s 2 (k+2) (by omega) (by omega) (by omega)]
    have e : k + 2 - 2 = k := by omega
    rw [e]
    exact hlo
  have h2 : (s.rotateLeft 13).getLsbD (k+2) = false := by
    rw [rot_bit_lt s 13 (k+2) (by omega) (by omega)]
    exact hhi _ (by omega)
  have h3 : (s.rotateLeft 22).getLsbD (k+2) = false := by
    rw [rot_bit_lt s 22 (k+2) (by omega) (by omega)]
    exact hhi _ (by omega)
  unfold bigSigma0T
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h1, h2, h3] <;> rfl

/-- Bands `11 ≤ k ≤ 17`: bits `k+4` and `k+13` of `Σ0ᵀ s` are `s[k-9]` and its complement. -/
theorem band_high_bits (k : Nat) (hk1 : 11 ≤ k) (hk2 : k ≤ 17) (s : BitVec 32)
    (hlo : s.getLsbD k = true) (hhi : ∀ j, k < j → s.getLsbD j = false) :
    (bigSigma0T s).getLsbD (k+4) = s.getLsbD (k-9) ∧
    (bigSigma0T s).getLsbD (k+13) = !(s.getLsbD (k-9)) := by
  constructor
  · have h1 : (s.rotateLeft 2).getLsbD (k+4) = false := by
      rw [rot_bit_ge s 2 (k+4) (by omega) (by omega) (by omega)]
      exact hhi _ (by omega)
    have h2 : (s.rotateLeft 13).getLsbD (k+4) = s.getLsbD (k-9) := by
      rw [rot_bit_ge s 13 (k+4) (by omega) (by omega) (by omega)]
      have e : k + 4 - 13 = k - 9 := by omega
      rw [e]
    have h3 : (s.rotateLeft 22).getLsbD (k+4) = false := by
      rw [rot_bit_lt s 22 (k+4) (by omega) (by omega)]
      exact hhi _ (by omega)
    have key : ∀ b : Bool, ((false ^^ b) ^^ false) = b := by
      intro b
      cases b <;> rfl
    unfold bigSigma0T
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h1, h2, h3] <;> exact key _
  · have h1 : (s.rotateLeft 2).getLsbD (k+13) = false := by
      rw [rot_bit_ge s 2 (k+13) (by omega) (by omega) (by omega)]
      exact hhi _ (by omega)
    have h2 : (s.rotateLeft 13).getLsbD (k+13) = true := by
      rw [rot_bit_ge s 13 (k+13) (by omega) (by omega) (by omega)]
      have e : k + 13 - 13 = k := by omega
      rw [e]
      exact hlo
    have h3 : (s.rotateLeft 22).getLsbD (k+13) = s.getLsbD (k-9) := by
      rw [rot_bit_ge s 22 (k+13) (by omega) (by omega) (by omega)]
      have e : k + 13 - 22 = k - 9 := by omega
      rw [e]
    have key : ∀ b : Bool, ((false ^^ true) ^^ b) = !b := by
      intro b
      cases b <;> rfl
    unfold bigSigma0T
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h1, h2, h3] <;> exact key _

/-- **Band theorem.** For `k < 18`, every `s ∈ [2^k, 2^(k+1))` has `Σ0ᵀ s ≥ 2^(k+1)`. -/
theorem sigma0T_band_strict (k : Nat) (hk : k < 18) (s : BitVec 32)
    (h1 : 2^k ≤ s.toNat) (h2 : s.toNat < 2^(k+1)) : 2^(k+1) ≤ (bigSigma0T s).toNat := by
  have hlo : s.getLsbD k = true := getLsbD_lead k s h1 h2
  have hhi : ∀ j, k < j → s.getLsbD j = false := fun j hj => getLsbD_hi k s h2 j hj
  by_cases hk10 : k ≤ 10
  · have hb := band_low k hk10 s hlo hhi
    have h4 := two_pow_le_of_getLsbD _ _ hb
    have hp : 2^(k+1) ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hp h4
  · obtain ⟨hb1, hb2⟩ := band_high_bits k (by omega) (by omega) s hlo hhi
    by_cases hbit : s.getLsbD (k-9) = true
    · have h3 : (bigSigma0T s).getLsbD (k+4) = true := hb1.trans hbit
      have h4 := two_pow_le_of_getLsbD _ _ h3
      have hp : 2^(k+1) ≤ 2^(k+4) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans hp h4
    · have hf : s.getLsbD (k-9) = false := by
        cases h : s.getLsbD (k-9)
        · rfl
        · exact absurd h hbit
      have h3 : (bigSigma0T s).getLsbD (k+13) = true := by
        rw [hb2, hf] <;> rfl
      have h4 := two_pow_le_of_getLsbD _ _ h3
      have hp : 2^(k+1) ≤ 2^(k+13) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans hp h4

/-- For band indices `m ≤ 18`, `Σ0ᵀ` never maps the band `[2^(m-1), 2^m)` into itself. -/
theorem sigma0T_no_same_band (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 18) (s : BitVec 32)
    (h1 : 2^(m-1) ≤ s.toNat) (h2 : s.toNat < 2^m) :
    ¬ (2^(m-1) ≤ (bigSigma0T s).toNat ∧ (bigSigma0T s).toNat < 2^m) := by
  have hm : m - 1 + 1 = m := by omega
  have h := sigma0T_band_strict (m-1) (by omega) s h1 (by rw [hm]; exact h2)
  rw [hm] at h
  omega

/-! ### The first overlapping band, `m = 19`: exactly sixteen solutions -/

/-- Nat-level formula for the transposed Σ0 operator. -/
def s0TNat (n : Nat) : Nat :=
  ((n <<< 2) % 2^32 ||| n >>> 30) ^^^ ((n <<< 13) % 2^32 ||| n >>> 19) ^^^
    ((n <<< 22) % 2^32 ||| n >>> 10)

theorem bigSigma0T_toNat (s : BitVec 32) : (bigSigma0T s).toNat = s0TNat s.toNat := by
  unfold bigSigma0T s0TNat
  rw [BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_rotateLeft, BitVec.toNat_rotateLeft,
    BitVec.toNat_rotateLeft] <;> first | rfl | simp

def sol19 : List Nat :=
  [0x50281, 0x50683, 0x50a85, 0x50e87, 0x51289, 0x5168b, 0x51a8d, 0x51e8f,
   0x52291, 0x52693, 0x52a95, 0x52e97, 0x53299, 0x5369b, 0x53a9d, 0x53e9f]

def inBand19 (n : Nat) : Bool := decide (2^18 ≤ n) && decide (n < 2^19)

def check19 (s : Nat) : Bool := !(inBand19 (s0TNat s)) || sol19.contains s

/-- Gluing two halves of an exhaustive search. -/
theorem rangeAll_and (P : Nat → Bool) (n lo : Nat) (h1 : rangeAll P n lo = true)
    (h2 : rangeAll P n (lo + 2^n) = true) : rangeAll P (n+1) lo = true := by
  have h : rangeAll P (n+1) lo = (rangeAll P n lo && rangeAll P n (lo + 2^n)) := rfl
  rw [h, h1, h2] <;> rfl

/-! #### Exhaustive search over `[2^18, 2^19)`, split into 16 kernel-checked chunks -/
theorem c19_0 : rangeAll check19 14 262144 = true := by decide +kernel
theorem c19_1 : rangeAll check19 14 278528 = true := by decide +kernel
theorem c19_2 : rangeAll check19 14 294912 = true := by decide +kernel
theorem c19_3 : rangeAll check19 14 311296 = true := by decide +kernel
theorem c19_4 : rangeAll check19 14 327680 = true := by decide +kernel
theorem c19_5 : rangeAll check19 14 344064 = true := by decide +kernel
theorem c19_6 : rangeAll check19 14 360448 = true := by decide +kernel
theorem c19_7 : rangeAll check19 14 376832 = true := by decide +kernel
theorem c19_8 : rangeAll check19 14 393216 = true := by decide +kernel
theorem c19_9 : rangeAll check19 14 409600 = true := by decide +kernel
theorem c19_10 : rangeAll check19 14 425984 = true := by decide +kernel
theorem c19_11 : rangeAll check19 14 442368 = true := by decide +kernel
theorem c19_12 : rangeAll check19 14 458752 = true := by decide +kernel
theorem c19_13 : rangeAll check19 14 475136 = true := by decide +kernel
theorem c19_14 : rangeAll check19 14 491520 = true := by decide +kernel
theorem c19_15 : rangeAll check19 14 507904 = true := by decide +kernel

theorem check19_all : rangeAll check19 18 (2^18) = true := by
  have a15_0 := rangeAll_and check19 14 262144 c19_0 c19_1
  have a15_1 := rangeAll_and check19 14 294912 c19_2 c19_3
  have a15_2 := rangeAll_and check19 14 327680 c19_4 c19_5
  have a15_3 := rangeAll_and check19 14 360448 c19_6 c19_7
  have a15_4 := rangeAll_and check19 14 393216 c19_8 c19_9
  have a15_5 := rangeAll_and check19 14 425984 c19_10 c19_11
  have a15_6 := rangeAll_and check19 14 458752 c19_12 c19_13
  have a15_7 := rangeAll_and check19 14 491520 c19_14 c19_15
  have a16_0 := rangeAll_and check19 15 262144 a15_0 a15_1
  have a16_1 := rangeAll_and check19 15 327680 a15_2 a15_3
  have a16_2 := rangeAll_and check19 15 393216 a15_4 a15_5
  have a16_3 := rangeAll_and check19 15 458752 a15_6 a15_7
  have a17_0 := rangeAll_and check19 16 262144 a16_0 a16_1
  have a17_1 := rangeAll_and check19 16 393216 a16_2 a16_3
  have a18_0 := rangeAll_and check19 17 262144 a17_0 a17_1
  exact a18_0

theorem sol19_ok : sol19.all (fun s => decide (2^18 ≤ s) && decide (s < 2^19) &&
    inBand19 (s0TNat s)) = true := by
  decide +kernel

theorem sol19_length : sol19.length = 16 := by decide
theorem sol19_nodup : sol19.Nodup := by decide

/-- Completeness: every `s` in the band `[2^18, 2^19)` whose image also lies in that band is one
of the sixteen listed words. -/
theorem sigma0T_m19_solutions (s : BitVec 32) (h1 : 2^18 ≤ s.toNat) (h2 : s.toNat < 2^19)
    (h3 : 2^18 ≤ (bigSigma0T s).toNat ∧ (bigSigma0T s).toNat < 2^19) : s.toNat ∈ sol19 := by
  have h := rangeAll_sound check19 18 (2^18) check19_all s.toNat h1 (by omega)
  have h4 : inBand19 (s0TNat s.toNat) = true := by
    rw [← bigSigma0T_toNat]
    simp only [inBand19, Bool.and_eq_true, decide_eq_true_eq]
    exact h3
  simp only [check19, h4, Bool.not_true, Bool.false_or] at h
  first
    | exact List.mem_of_elem_eq_true h
    | simpa using h

/-- Soundness: each of the sixteen words lies in the band and is mapped into it. -/
theorem sigma0T_m19_sol_mem (s : Nat) (hs : s ∈ sol19) :
    2^18 ≤ s ∧ s < 2^19 ∧ 2^18 ≤ s0TNat s ∧ s0TNat s < 2^19 := by
  have h := List.all_eq_true.mp sol19_ok s hs
  simp only [inBand19, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- Witness table for `m = 19 .. 32`: `Σ0ᵀ` maps the band into itself. -/
theorem sigma0T_overlap_witness (m : Nat) (h1 : 19 ≤ m) (h2 : m ≤ 32) :
    ∃ s : BitVec 32, 2^(m-1) ≤ s.toNat ∧ s.toNat < 2^m ∧
      2^(m-1) ≤ (bigSigma0T s).toNat ∧ (bigSigma0T s).toNat < 2^m := by
  have hm : m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨
      m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0x50281#32, by decide⟩
  · exact ⟨0x000a0100#32, by decide⟩
  · exact ⟨0x00110081#32, by decide⟩
  · exact ⟨0x00220102#32, by decide⟩
  · exact ⟨0x00400005#32, by decide⟩
  · exact ⟨0x0080000a#32, by decide⟩
  · exact ⟨0x01000014#32, by decide⟩
  · exact ⟨0x02000028#32, by decide⟩
  · exact ⟨0x04000050#32, by decide⟩
  · exact ⟨0x080000a0#32, by decide⟩
  · exact ⟨0x10000140#32, by decide⟩
  · exact ⟨0x20000280#32, by decide⟩
  · exact ⟨0x40000100#32, by decide⟩
  · exact ⟨0x80000200#32, by decide⟩

/-- The band-overlap set of `Σ0ᵀ` is empty exactly for `m ≤ 18`. -/
theorem sigma0T_overlap_iff (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 32) :
    (∃ s : BitVec 32, 2^(m-1) ≤ s.toNat ∧ s.toNat < 2^m ∧
      2^(m-1) ≤ (bigSigma0T s).toNat ∧ (bigSigma0T s).toNat < 2^m) ↔ 19 ≤ m := by
  constructor
  · rintro ⟨s, h1, h2, h3, h4⟩
    by_cases hlt : 19 ≤ m
    · exact hlt
    · exact absurd ⟨h3, h4⟩ (sigma0T_no_same_band m hm1 (by omega) s h1 h2)
  · intro h
    exact sigma0T_overlap_witness m h hm2

/-- The tentative claim "`s < 2^18 ⇒ Σ0ᵀ s ≥ 2^18`" is FALSE (a formal refutation): `0x402` is a
nonzero counterexample.  (Exactly the sixteen words of `span{0x402, 0x804, 0x1008, 0x2010}`, zero
included, are counterexamples; the correct statement is the band-wise `sigma0T_band_strict`.) -/
theorem sigma0T_tentative_false :
    ∃ s : BitVec 32, 0 < s.toNat ∧ s.toNat < 2^18 ∧ (bigSigma0T s).toNat < 2^18 :=
  ⟨0x402#32, by decide⟩
/-! ## Theorem 6: the nonlinear 24-word A-output bijection -/

/-- The explicit inverse of one round (for fixed `K`, `W`). -/
def unstep (k w : BitVec 32) (s : State8) : State8 :=
  { a := s.b, b := s.c, c := s.d,
    d := s.e - (s.a - (bigSigma0 s.b + maj32 s.b s.c s.d)),
    e := s.f, f := s.g, g := s.h,
    h := (s.a - (bigSigma0 s.b + maj32 s.b s.c s.d)) - bigSigma1 s.f - ch32 s.f s.g s.h - k - w }

theorem unstep_step (k w : BitVec 32) (s : State8) : unstep k w (step k w s) = s := by
  apply State8.ext_fields <;> simp only [unstep, step, T1, T2] <;> try grind

theorem step_unstep (k w : BitVec 32) (s : State8) : step k w (unstep k w s) = s := by
  apply State8.ext_fields <;> simp only [unstep, step, T1, T2] <;> try grind

/-- `n` rounds run backwards from a state, with schedule words `Wd`. -/
def back (K Wd : Nat → BitVec 32) : Nat → State8 → State8
  | 0, s => s
  | n+1, s => back K Wd n (unstep (K n) (Wd n) s)

theorem back_run (K W Wd : Nat → BitVec 32) (s : State8) :
    ∀ n, (∀ i, i < n → W i = Wd i) → back K Wd n (run K W s n) = s := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have hn : Wd n = W n := (h n (Nat.lt_succ_self n)).symm
    show back K Wd n (unstep (K n) (Wd n) (step (K n) (W n) (run K W s n))) = s
    rw [hn, unstep_step]
    exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem run_back (K W Wd : Nat → BitVec 32) :
    ∀ n (S : State8), (∀ i, i < n → W i = Wd i) → run K W (back K Wd n S) n = S := by
  intro n
  induction n with
  | zero => intro S _; rfl
  | succ n ih =>
    intro S h
    have hn : W n = Wd n := h n (Nat.lt_succ_self n)
    show step (K n) (W n) (run K W (back K Wd n (unstep (K n) (Wd n) S)) n) = S
    rw [ih (unstep (K n) (Wd n) S) (fun i hi => h i (Nat.lt_succ_of_lt hi)), hn, step_unstep]

/-- The `a`-register history `y i = A_{i+1}` (the `a` register after round `i+1`). -/
def yv (K W : Nat → BitVec 32) (s : State8) (i : Nat) : BitVec 32 := (run K W s (i+1)).a

/-- `Σ0(a) + Maj(a,b,c)` as a function of the three most recent `a` words. -/
def tw2 (a b c : BitVec 32) : BitVec 32 := bigSigma0 a + maj32 a b c

/-- The `e`-register recovered from the `a` history alone. -/
def Eo (y : Nat → BitVec 32) (n : Nat) : BitVec 32 := y (n+4) + y n - tw2 (y (n+3)) (y (n+2)) (y (n+1))

/-- The schedule word `W_{n+8}` recovered from the `a` history alone. -/
def Wform (K : Nat → BitVec 32) (y : Nat → BitVec 32) (n : Nat) : BitVec 32 :=
  y (n+8) - tw2 (y (n+7)) (y (n+6)) (y (n+5)) - Eo y n - bigSigma1 (Eo y (n+3)) -
    ch32 (Eo y (n+3)) (Eo y (n+2)) (Eo y (n+1)) - K (n+8)

section canon
variable (K W : Nat → BitVec 32) (s : State8)

theorem b_eq (m : Nat) : (run K W s (m+2)).b = yv K W s m := rfl
theorem c_eq (m : Nat) : (run K W s (m+3)).c = yv K W s m := rfl
theorem d_eq (m : Nat) : (run K W s (m+4)).d = yv K W s m := rfl

theorem e_eq (m : Nat) : (run K W s (m+5)).e = Eo (yv K W s) m := by
  have h1 : (run K W s (m+5)).e =
      (run K W s (m+4)).d + T1 (K (m+4)) (W (m+4)) (run K W s (m+4)) := rfl
  have h2 : yv K W s (m+4) =
      T1 (K (m+4)) (W (m+4)) (run K W s (m+4)) + T2 (run K W s (m+4)) := rfl
  have h3 : (run K W s (m+4)).d = yv K W s m := rfl
  have h4 : T2 (run K W s (m+4)) = tw2 (yv K W s (m+3)) (yv K W s (m+2)) (yv K W s (m+1)) := rfl
  rw [h1, h3]
  unfold Eo
  rw [← h4, h2]
  grind

theorem f_eq (m : Nat) : (run K W s (m+6)).f = Eo (yv K W s) m := by
  have h : (run K W s (m+6)).f = (run K W s (m+5)).e := rfl
  rw [h, e_eq]

theorem g_eq (m : Nat) : (run K W s (m+7)).g = Eo (yv K W s) m := by
  have h : (run K W s (m+7)).g = (run K W s (m+6)).f := rfl
  rw [h, f_eq]

theorem h_eq (m : Nat) : (run K W s (m+8)).h = Eo (yv K W s) m := by
  have h : (run K W s (m+8)).h = (run K W s (m+7)).g := rfl
  rw [h, g_eq]

/-- Canonical form of the state after `n+8` rounds: it is a function of the `a` history only. -/
theorem canon (n : Nat) : run K W s (n+8) =
    ⟨yv K W s (n+7), yv K W s (n+6), yv K W s (n+5), yv K W s (n+4),
     Eo (yv K W s) (n+3), Eo (yv K W s) (n+2), Eo (yv K W s) (n+1), Eo (yv K W s) n⟩ := by
  apply State8.ext_fields
  · rfl
  · exact b_eq K W s (n+6)
  · exact c_eq K W s (n+5)
  · exact d_eq K W s (n+4)
  · exact e_eq K W s (n+3)
  · exact f_eq K W s (n+2)
  · exact g_eq K W s (n+1)
  · exact h_eq K W s n

/-- The schedule word `W_{n+8}` is a function of the `a` history. -/
theorem W_eq (n : Nat) : W (n+8) = Wform K (yv K W s) n := by
  have h1 : yv K W s (n+8) =
      T1 (K (n+8)) (W (n+8)) (run K W s (n+8)) + T2 (run K W s (n+8)) := rfl
  rw [canon] at h1
  simp only [T1, T2] at h1
  unfold Wform tw2
  grind

end canon

/-! ### The inverse map -/

/-- Twenty-four `a`-register outputs. -/
abbrev Vec24 := Fin 24 → BitVec 32

/-- Backward schedule recursion: words `< 8` from the words `≥ 8` given by `u`. -/
def wdown (u : Nat → BitVec 32) (t : Nat) : BitVec 32 :=
  if _h : 8 ≤ t then u t else
    wdown u (t+16) - sigma1 (wdown u (t+14)) - wdown u (t+9) - sigma0 (wdown u (t+1))
termination_by 8 - t
decreasing_by all_goals omega

theorem wdown_ge (u : Nat → BitVec 32) (t : Nat) (h : 8 ≤ t) : wdown u t = u t := by
  rw [wdown, dite_eq_left h]

theorem wdown_lt (u : Nat → BitVec 32) (t : Nat) (h : t < 8) :
    wdown u t = wdown u (t+16) - sigma1 (wdown u (t+14)) - wdown u (t+9) -
      sigma0 (wdown u (t+1)) := by
  rw [wdown, dite_eq_right (by omega)]

/-- Pad a 24-vector to a total function on `Nat`. -/
def pad24 (y : Vec24) (n : Nat) : BitVec 32 := if h : n < 24 then y ⟨n, h⟩ else 0#32

theorem pad24_lt (y : Vec24) (n : Nat) (h : n < 24) : pad24 y n = y ⟨n, h⟩ := by
  rw [pad24, dite_eq_left h]

/-- Forward map: eight initial registers and sixteen schedule words to 24 `a`-outputs. -/
def fwd24 (K : Nat → BitVec 32) (s : State8) (w : Win16) : Vec24 :=
  fun i => (run K (schedAt w) s (i.val + 1)).a

/-- The words `W_t` (`t ≥ 8`) recovered from the outputs. -/
def uOf (K : Nat → BitVec 32) (yy : Nat → BitVec 32) (t : Nat) : BitVec 32 := Wform K yy (t - 8)

/-- The state after round 8 recovered from the outputs. -/
def s8Of (yy : Nat → BitVec 32) : State8 :=
  ⟨yy 7, yy 6, yy 5, yy 4, Eo yy 3, Eo yy 2, Eo yy 1, Eo yy 0⟩

/-- Initial state recovered from the outputs: run the first eight rounds backwards. -/
def invS (K : Nat → BitVec 32) (yy : Nat → BitVec 32) : State8 :=
  back K (wdown (uOf K yy)) 8 (s8Of yy)

/-- Message window recovered from the outputs. -/
def invW (K : Nat → BitVec 32) (yy : Nat → BitVec 32) : Win16 :=
  fun i => wdown (uOf K yy) i.val

/-- Explicit inverse of the forward map. -/
def inv24 (K : Nat → BitVec 32) (y : Vec24) : State8 × Win16 :=
  (invS K (pad24 y), invW K (pad24 y))

theorem Eo_cong {N : Nat} {y y' : Nat → BitVec 32} (hy : ∀ i, i < N → y i = y' i) {n : Nat}
    (hn : n + 4 < N) : Eo y n = Eo y' n := by
  unfold Eo tw2
  rw [hy (n+4) (by omega), hy n (by omega), hy (n+3) (by omega), hy (n+2) (by omega),
    hy (n+1) (by omega)]

theorem Wform_cong (K : Nat → BitVec 32) {N : Nat} {y y' : Nat → BitVec 32}
    (hy : ∀ i, i < N → y i = y' i) {n : Nat} (hn : n + 8 < N) : Wform K y n = Wform K y' n := by
  unfold Wform tw2
  rw [Eo_cong hy (n := n) (by omega), Eo_cong hy (n := n+3) (by omega),
    Eo_cong hy (n := n+2) (by omega), Eo_cong hy (n := n+1) (by omega),
    hy (n+8) (by omega), hy (n+7) (by omega), hy (n+6) (by omega), hy (n+5) (by omega)]

/-- The schedule words of the recovered window, seen through `schedAt`, are `wdown u`. -/
theorem sched_invW (K : Nat → BitVec 32) (yy : Nat → BitVec 32) :
    ∀ t, t < 24 → schedAt (invW K yy) t = wdown (uOf K yy) t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ht
    by_cases h16 : t < 16
    · rw [schedAt_lt _ t h16]
      rfl
    · rw [schedAt_ge _ t (by omega), ih (t-2) (by omega) (by omega), ih (t-7) (by omega) (by omega),
        ih (t-15) (by omega) (by omega), ih (t-16) (by omega) (by omega)]
      have h := wdown_lt (uOf K yy) (t-16) (by omega)
      rw [show t - 16 + 16 = t by omega, show t - 16 + 14 = t - 2 by omega,
        show t - 16 + 9 = t - 7 by omega, show t - 16 + 1 = t - 15 by omega] at h
      grind

/-- Running the recovered initial state for eight rounds reproduces the recovered state. -/
theorem run8_invS (K : Nat → BitVec 32) (yy : Nat → BitVec 32) :
    run K (schedAt (invW K yy)) (invS K yy) 8 = s8Of yy := by
  unfold invS
  exact run_back K (schedAt (invW K yy)) (wdown (uOf K yy)) 8 (s8Of yy)
    (fun i hi => sched_invW K yy i (by omega))

/-- Cancel a common left summand and a common subtrahend. -/
theorem cancel_add_sub (a x y t : BitVec 32) (h : a + x - t = a + y - t) : x = y := by
  grind

/-- Cancel the five common subtrahends of the `Wform` equation. -/
theorem sub5_cancel (a b t e s c k : BitVec 32)
    (h : a - t - e - s - c - k = b - t - e - s - c - k) : a = b := by
  grind

/-- Core of the surjectivity direction: the `a`-history of the recovered run is the given one. -/
theorem core (K : Nat → BitVec 32) (yy : Nat → BitVec 32) (W0 : Nat → BitVec 32) (s0 : State8)
    (hS8 : run K W0 s0 8 = s8Of yy) (hW : ∀ t, t < 24 → W0 t = wdown (uOf K yy) t) :
    ∀ j, j < 24 → yv K W0 s0 j = yy j := by
  have hc : run K W0 s0 8 = ⟨yv K W0 s0 7, yv K W0 s0 6, yv K W0 s0 5, yv K W0 s0 4,
      Eo (yv K W0 s0) 3, Eo (yv K W0 s0) 2, Eo (yv K W0 s0) 1, Eo (yv K W0 s0) 0⟩ :=
    canon K W0 s0 0
  rw [hc] at hS8
  unfold s8Of at hS8
  have h7 : yv K W0 s0 7 = yy 7 := congrArg State8.a hS8
  have h6 : yv K W0 s0 6 = yy 6 := congrArg State8.b hS8
  have h5 : yv K W0 s0 5 = yy 5 := congrArg State8.c hS8
  have h4 : yv K W0 s0 4 = yy 4 := congrArg State8.d hS8
  have e3 : yv K W0 s0 7 + yv K W0 s0 3 -
      tw2 (yv K W0 s0 6) (yv K W0 s0 5) (yv K W0 s0 4) =
      yy 7 + yy 3 - tw2 (yy 6) (yy 5) (yy 4) := congrArg State8.e hS8
  have e2 : yv K W0 s0 6 + yv K W0 s0 2 -
      tw2 (yv K W0 s0 5) (yv K W0 s0 4) (yv K W0 s0 3) =
      yy 6 + yy 2 - tw2 (yy 5) (yy 4) (yy 3) := congrArg State8.f hS8
  have e1 : yv K W0 s0 5 + yv K W0 s0 1 -
      tw2 (yv K W0 s0 4) (yv K W0 s0 3) (yv K W0 s0 2) =
      yy 5 + yy 1 - tw2 (yy 4) (yy 3) (yy 2) := congrArg State8.g hS8
  have e0 : yv K W0 s0 4 + yv K W0 s0 0 -
      tw2 (yv K W0 s0 3) (yv K W0 s0 2) (yv K W0 s0 1) =
      yy 4 + yy 0 - tw2 (yy 3) (yy 2) (yy 1) := congrArg State8.h hS8
  have y3 : yv K W0 s0 3 = yy 3 := by
    rw [h7, h6, h5, h4] at e3
    exact cancel_add_sub _ _ _ _ e3
  have y2 : yv K W0 s0 2 = yy 2 := by
    rw [h6, h5, h4, y3] at e2
    exact cancel_add_sub _ _ _ _ e2
  have y1 : yv K W0 s0 1 = yy 1 := by
    rw [h5, h4, y3, y2] at e1
    exact cancel_add_sub _ _ _ _ e1
  have y0 : yv K W0 s0 0 = yy 0 := by
    rw [h4, y3, y2, y1] at e0
    exact cancel_add_sub _ _ _ _ e0
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    by_cases hj8 : j < 8
    · have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact y0
      · exact y1
      · exact y2
      · exact y3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 8 := ⟨j - 8, by omega⟩
      have hy : ∀ i, i < n + 8 → yv K W0 s0 i = yy i := fun i hi => ih i hi (by omega)
      have h1 := W_eq K W0 s0 n
      have h2 : W0 (n+8) = Wform K yy n := by
        rw [hW (n+8) hj, wdown_ge (uOf K yy) (n+8) (by omega)]
        unfold uOf
        rw [Nat.add_sub_cancel]
      have h3 : Wform K (yv K W0 s0) n = Wform K yy n := h1.symm.trans h2
      unfold Wform tw2 at h3
      rw [Eo_cong hy (n := n) (by omega), Eo_cong hy (n := n+3) (by omega),
        Eo_cong hy (n := n+2) (by omega), Eo_cong hy (n := n+1) (by omega),
        hy (n+7) (by omega), hy (n+6) (by omega), hy (n+5) (by omega)] at h3
      exact sub5_cancel _ _ _ _ _ _ _ h3

/-- Inverse after forward: the 24 outputs determine the eight registers and the sixteen words. -/
theorem inv24_fwd24 (K : Nat → BitVec 32) (s : State8) (w : Win16) :
    inv24 K (fwd24 K s w) = (s, w) := by
  have hpad : ∀ i, i < 24 → pad24 (fwd24 K s w) i = yv K (schedAt w) s i := by
    intro i hi
    rw [pad24_lt _ _ hi]
    rfl
  have hu : ∀ t, 8 ≤ t → t < 24 → uOf K (pad24 (fwd24 K s w)) t = schedAt w t := by
    intro t h8 h24
    unfold uOf
    rw [Wform_cong K hpad (n := t - 8) (by omega)]
    have h := W_eq K (schedAt w) s (t - 8)
    rw [show t - 8 + 8 = t by omega] at h
    exact h.symm
  have hwd : ∀ k, ∀ t, 24 - t = k → t < 24 →
      wdown (uOf K (pad24 (fwd24 K s w))) t = schedAt w t := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro t hk ht
      by_cases h8 : 8 ≤ t
      · rw [wdown_ge _ t h8]
        exact hu t h8 ht
      · rw [wdown_lt _ t (by omega)]
        rw [ih (24 - (t+16)) (by omega) (t+16) rfl (by omega),
          ih (24 - (t+14)) (by omega) (t+14) rfl (by omega),
          ih (24 - (t+9)) (by omega) (t+9) rfl (by omega),
          ih (24 - (t+1)) (by omega) (t+1) rfl (by omega)]
        have hr := schedAt_ge w (t+16) (by omega)
        rw [show t + 16 - 2 = t + 14 by omega, show t + 16 - 7 = t + 9 by omega,
          show t + 16 - 15 = t + 1 by omega, show t + 16 - 16 = t by omega] at hr
        grind
  have hS8 : s8Of (pad24 (fwd24 K s w)) = run K (schedAt w) s 8 := by
    have hc : run K (schedAt w) s 8 = ⟨yv K (schedAt w) s 7, yv K (schedAt w) s 6,
        yv K (schedAt w) s 5, yv K (schedAt w) s 4, Eo (yv K (schedAt w) s) 3,
        Eo (yv K (schedAt w) s) 2, Eo (yv K (schedAt w) s) 1, Eo (yv K (schedAt w) s) 0⟩ :=
      canon K (schedAt w) s 0
    rw [hc]
    unfold s8Of
    rw [hpad 7 (by omega), hpad 6 (by omega), hpad 5 (by omega), hpad 4 (by omega),
      Eo_cong hpad (n := 3) (by omega), Eo_cong hpad (n := 2) (by omega),
      Eo_cong hpad (n := 1) (by omega), Eo_cong hpad (n := 0) (by omega)]
  have hback : invS K (pad24 (fwd24 K s w)) = s := by
    unfold invS
    rw [hS8]
    exact back_run K (schedAt w) _ s 8 (fun i hi => (hwd (24 - i) i rfl (by omega)).symm)
  have hwin : invW K (pad24 (fwd24 K s w)) = w := by
    funext i
    have hi := i.isLt
    unfold invW
    rw [hwd (24 - i.val) i.val rfl (by omega), schedAt_lt w i.val i.isLt]
  exact Prod.ext hback hwin

/-- Forward after inverse: every 24-vector of outputs is attained. -/
theorem fwd24_inv24 (K : Nat → BitVec 32) (y : Vec24) :
    fwd24 K (inv24 K y).1 (inv24 K y).2 = y := by
  funext i
  have hc := core K (pad24 y) (schedAt (invW K (pad24 y))) (invS K (pad24 y))
    (run8_invS K (pad24 y)) (sched_invW K (pad24 y)) i.val i.isLt
  have h : (run K (schedAt (invW K (pad24 y))) (invS K (pad24 y)) (i.val + 1)).a = pad24 y i.val :=
    hc
  rw [pad24_lt y i.val i.isLt] at h
  exact h

/-- Theorem 6: for every `K`, the 24-word `a`-output map is a bijection
`State8 × Win16 → Vec24`, with explicit inverse `inv24`. -/
theorem fwd24_bijective (K : Nat → BitVec 32) :
    Function.Injective (fun p : State8 × Win16 => fwd24 K p.1 p.2) ∧
    Function.Surjective (fun p : State8 × Win16 => fwd24 K p.1 p.2) := by
  constructor
  · intro p q h
    have h1 := inv24_fwd24 K p.1 p.2
    have h2 := inv24_fwd24 K q.1 q.2
    have h' : fwd24 K p.1 p.2 = fwd24 K q.1 q.2 := h
    rw [h'] at h1
    exact h1.symm.trans h2
  · intro y
    exact ⟨inv24 K y, fwd24_inv24 K y⟩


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
#print axioms comm_xor
#print axioms comm4_xor
#print axioms comm4_unit
#print axioms comm_nilpotent
#print axioms comm_cube_witness
#print axioms comm_cube_ne_zero
#print axioms resonance_v
#print axioms resonance_x
#print axioms resonance_y
#print axioms resonance_sum
#print axioms resonance_ne
#print axioms const_wave_schedule
#print axioms wave_xy_schedule
#print axioms wave_xy_phases
#print axioms sigma1_zero
#print axioms sigma0_zero
#print axioms G_zero
#print axioms G_succ
#print axioms G_1
#print axioms G_2
#print axioms G_3
#print axioms G_4
#print axioms G_5
#print axioms G_6
#print axioms G_7
#print axioms G_8
#print axioms G_9
#print axioms G_10
#print axioms G_11
#print axioms G_12
#print axioms G_13
#print axioms pulse_response
#print axioms pulse_echo_zeros
#print axioms pulse_echo_seven
#print axioms rotl_xor
#print axioms bigSigma0_xorlin
#print axioms bigSigma0T_xorlin
#print axioms bigSigma0T_is_transpose
#print axioms rot_bit_ge
#print axioms rot_bit_lt
#print axioms getLsbD_hi
#print axioms getLsbD_lead
#print axioms two_pow_le_of_getLsbD
#print axioms band_low
#print axioms band_high_bits
#print axioms sigma0T_band_strict
#print axioms sigma0T_no_same_band
#print axioms bigSigma0T_toNat
#print axioms rangeAll_and
#print axioms c19_0
#print axioms c19_1
#print axioms c19_2
#print axioms c19_3
#print axioms c19_4
#print axioms c19_5
#print axioms c19_6
#print axioms c19_7
#print axioms c19_8
#print axioms c19_9
#print axioms c19_10
#print axioms c19_11
#print axioms c19_12
#print axioms c19_13
#print axioms c19_14
#print axioms c19_15
#print axioms check19_all
#print axioms sol19_ok
#print axioms sol19_length
#print axioms sol19_nodup
#print axioms sigma0T_m19_solutions
#print axioms sigma0T_m19_sol_mem
#print axioms sigma0T_overlap_witness
#print axioms sigma0T_overlap_iff
#print axioms sigma0T_tentative_false
#print axioms unstep_step
#print axioms step_unstep
#print axioms back_run
#print axioms run_back
#print axioms b_eq
#print axioms c_eq
#print axioms d_eq
#print axioms e_eq
#print axioms f_eq
#print axioms g_eq
#print axioms h_eq
#print axioms canon
#print axioms W_eq
#print axioms wdown_ge
#print axioms wdown_lt
#print axioms pad24_lt
#print axioms Eo_cong
#print axioms Wform_cong
#print axioms sched_invW
#print axioms run8_invS
#print axioms cancel_add_sub
#print axioms sub5_cancel
#print axioms core
#print axioms inv24_fwd24
#print axioms fwd24_inv24
#print axioms fwd24_bijective

end Sha256WavePrismOperators
