/-!
# Sha256Fuse43To46SfsResonanceAndDofProofs

Pure-kernel Lean 4 formalization (core library only — zero Mathlib, zero imports,
zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero compiler trust)
of the exact algebraic theorems underlying the `43R–46R` SHA-256 semi-free-start (SFS)
FUSE trail analysis:

1. **Group 1 — Exact `GF(2)` bijectivity of SHA-256 `σ₀` and `σ₁` (`rank = 32/32`) &
   exact `14`-round quiet-tail ceiling.**
   Explicit 32×32 `GF(2)` inverse matrices `sigma0_inv` and `sigma1_inv` proved to be
   two-sided inverses for ALL `x : BitVec 32` via a `GF(2)`-linearity basis lift, yielding
   injectivity, surjectivity, and bijectivity. From `sigma0_injective` we prove
   universally:
   - `single_kick_qt15_impossible` / `qt15_forces_km1_nonzero`: a single kick
     `ΔW[K] ≠ 0` with `ΔW[K-1] = 0` cannot have 15 quiet tail rounds `ΔW[K+1..K+15] = 0`.
   - `qt16_unconditionally_impossible`: 16 quiet tail rounds `ΔW[K+1..K+16] = 0` are
     impossible whenever `ΔW[K] ≠ 0`.
   - `qt15_destroys_quiet_middle`: 15 quiet tail rounds with `ΔW[K] ≠ 0` force ALL 8
     middle words `ΔW[K-8..K-1]` nonzero by reverse induction.
   - `double_kick_km1_qt15_impossible`: `ΔW[K-1] ≠ 0` with `ΔW[K-2] = 0` and
     `ΔW[K+7] = ΔW[K+12] = ΔW[K+14] = 0` is impossible (`Family B [-1, 0]` at `qt = 15`).

2. **Group 2 — Exact collision-complete DoF law (`NET_DoF(p, K) = 9 - p` words).**
   Accounting for `32 - p` free message-pair words, `15` schedule equations, and `8`
   state-collision equations gives `NET_DoF = 9 - p` words (`32 * (9 - p)` bits),
   independent of `K`. Formalizes the direct-shift cliff (`41R → +5`, `42R → +4`,
   `43R → +3`, `44R → +2`, `45R → +1`, `46R → 0`, `47R → -1`), constant `R - p = 37`,
   and the small-`p` bypass (`p = 5 ⇒ +4w = +128b` for all `K`).

3. **Group 3 — Exact `8`-image uniform theorem for `Δσ₁(x, 0x80000000)`.**
   Under exact FIPS 180-4 `sigma1 x = rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)`:
   - `sigma1 0x80000000#32 = 0x00205000#32` (bits `{12, 14, 21}`, `popcount = 3`).
     *(Note: corrects the `0x00202002` / `{1, 13, 21}` transcription typo appearing in
     earlier informal notes; the exact 8-image uniformity structure holds unchanged.)*
   - For ALL `x : BitVec 32`, `sigma1 (x + 0x80000000#32) - sigma1 x` belongs to the
     exact 8-element pairwise-distinct set `{±2^21 ± 2^14 ± 2^12}`.
   - Exhibits explicit `GF(2)` basis preimages `e21, e14, e12` hitting `2^21, 2^14, 2^12`.
   - Constructs an explicit pivot-bit bijection between each fiber
     `{x : BitVec 32 // deltaSigma1Msb x = d}` and `BitVec 29`, proving every one of the
     8 images occurs for EXACTLY `2^29` of the `2^32` inputs (`1/8 = 12.5%` each).

4. **Group 4 — Exact `m = (b + 14) mod 32` `σ₀²` resonance & all `8` `sum_NAF = 9` schedules.**
   Verifies all 8 discovered `sum_NAF = 9` (`1, 3, 2, 3`) schedules (including
   `canon b=17 s=+1 m=31`, `canon b=13 s=+1 m=27`, `canon b=14 s=-1 m=28`, and the
   other 5): resonance `m = (b + 14) % 32`, exact kick kernel `d_in`, single-bit
   `dw14 = ±2^m`, exact `σ₀` modular preimage witnesses `(x14, x15, x16)`, canonical
   minimum Reitwiesner NAF weights `[1, 3, 2, 3]`, explicit non-adjacent signed-digit
   decompositions, and `sum_NAF = 9 < 10`. Also proves the `b = 17, m = 31` schedule
   shares `dw14 = 0x80000000#32` with `41R` and plugs directly into Group 3.

5. **Group 5 — Exact last-5-round rigidity theorem (universal over all SHA-256 states).**
   For ANY two 8-word states `st, st'`, ANY round constants `k0..k4`, and ANY message
   words `w0..w4, w0'..w4'`, if the 5-round FIPS 180-4 SHA-256 outputs coincide
   (`s5 = s5'`), then `ΔA[R-7..R] = 0`, `ΔE[R-3..R] = 0`, and
   `ΔA[R-8] = ΔE[R-4] = -(W[R-1] - W'[R-1])`.

6. **Group 6 — Verified concrete `43R–44R` `--with-s1b` base-core & soliton witnesses.**
   Kernel-verifies concrete 12-word `shaman_h110 --with-s1b` base cores
   (`43R_b17pos_m31_snaf9`, `44R_b17pos_m31_snaf9`, `43R_fuse30_b5_top_s1b`) and the
   `43R_H121_ROT11-` `CaDiCaL` `--with-s1b` witness (`DK = 0x0fc0fff8`, `xE = 0x30430008`),
   including exact FIPS 180-4 `sha256Round` transitions at `tp+1` and `tp+2`, `C4`/`C5`
   differential round checks, `S1_A`, `S1_B`, the `H121` `ΔΣ₁(E) + ΔCh = 0` soliton
   witness, and the 8 pairwise-distinct zero-carry `ds0(2^4)` super-multiplicity `dW[13]`
   values.

Every public theorem is paired with `#print axioms` at the end of the file in exact
source order.

Attributions:
- **Jeremy Benisek (CyberAxe `@Jbenisek`, `Jbenisek/sha256-42r-sfs-collision`)** and
  the HashSmash / co-op team (41R `FUSE-28` and 42R `FUSE-29` SFS world records).
- **Dariia Porechna (`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)**.
- **Lamb (`@lamb356`)**.
- **AIMind** (40R `FUSE-27` SFS collision).
- **Li–Liu–Wang** (EUROCRYPT 2024, 39-step SFS).
- **Mendel–Nad–Schläffer** (EUROCRYPT 2013, 38-step SFS).
-/
namespace Sha256Fuse43To46SfsResonanceAndDofProofs

-- ============================================================================
-- Section 0: FIPS 180-4 Primitives & GF(2) Linearity Infrastructure
-- ============================================================================

/-- A 32-bit SHA-256 word. -/
abbrev W32 := BitVec 32

/-- Right circular rotation on 32-bit words. -/
def rotr (x : W32) (n : Nat) : W32 := x.rotateRight n
/-- SHA-256 message-schedule function `σ₀`. -/
def sigma0 (x : W32) : W32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
/-- SHA-256 message-schedule function `σ₁`. -/
def sigma1 (x : W32) : W32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
/-- SHA-256 compression function `Σ₀`. -/
def Sigma0 (x : W32) : W32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
/-- SHA-256 compression function `Σ₁`. -/
def Sigma1 (x : W32) : W32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
/-- SHA-256 choice function `Ch`. -/
def ch (e f g : W32) : W32 := (e &&& f) ^^^ (~~~e &&& g)
/-- SHA-256 majority function `Maj`. -/
def maj (a b c : W32) : W32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- One FIPS 180-4 message-schedule expansion step:
`W[t] = σ₁(W[t-2]) + W[t-7] + σ₀(W[t-15]) + W[t-16]`. -/
def wNext (w2 w7 w15 w16 : W32) : W32 := sigma1 w2 + w7 + sigma0 w15 + w16

/-- An 8-word SHA-256 compression state `(a, b, c, d, e, f, g, h)`. -/
structure State8 where
  a : W32
  b : W32
  c : W32
  d : W32
  e : W32
  f : W32
  g : W32
  h : W32
deriving DecidableEq

/-- One FIPS 180-4 SHA-256 compression round with round constant `kr` and message word `wk`. -/
def sha256Round (st : State8) (kr wk : W32) : State8 :=
  let t1 := st.h + Sigma1 st.e + ch st.e st.f st.g + kr + wk
  let t2 := Sigma0 st.a + maj st.a st.b st.c
  ⟨t1 + t2, st.a, st.b, st.c, st.d + t1, st.e, st.f, st.g⟩

/-- Hamming weight of a 32-bit word. -/
def hw (x : W32) : Nat := (List.range 32).countP (fun i => x.getLsbD i)

private theorem rotr_xor (x y : W32) (n : Nat) : rotr (x ^^^ y) n = rotr x n ^^^ rotr y n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rotr, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  by_cases h : i < 32 - n % 32 <;> simp [h, hi]

private theorem sigma0_xor (x y : W32) : sigma0 (x ^^^ y) = sigma0 x ^^^ sigma0 y := by
  simp only [sigma0, rotr_xor, BitVec.ushiftRight_xor_distrib]; ac_rfl

private theorem sigma1_xor (x y : W32) : sigma1 (x ^^^ y) = sigma1 x ^^^ sigma1 y := by
  simp only [sigma1, rotr_xor, BitVec.ushiftRight_xor_distrib]; ac_rfl

private theorem sigma0_zero : sigma0 0#32 = 0#32 := by decide
private theorem sigma1_zero : sigma1 0#32 = 0#32 := by decide

private def lowBits (x : W32) : Nat → W32
  | 0 => 0#32
  | n + 1 => lowBits x n ^^^ (if x.getLsbD n then BitVec.twoPow 32 n else 0#32)

private theorem lowBits_getLsbD (x : W32) (n i : Nat) :
    (lowBits x n).getLsbD i = (decide (i < n) && decide (i < 32) && x.getLsbD i) := by
  induction n with
  | zero => simp [lowBits]
  | succ n ih =>
    simp only [lowBits, BitVec.getLsbD_xor, ih]
    by_cases hx : x.getLsbD n = true
    · by_cases h1 : i < n
      · have hne : n ≠ i := by omega
        simp [hx, BitVec.getLsbD_twoPow, h1, hne, show i < n + 1 by omega]
      · by_cases h2 : i = n
        · subst h2; simp [hx, BitVec.getLsbD_twoPow]
        · have h3 : ¬ i < n + 1 := by omega
          have h4 : n ≠ i := fun h => h2 h.symm
          simp [hx, BitVec.getLsbD_twoPow, h1, h3, h4]
    · have hxf : x.getLsbD n = false := Bool.eq_false_iff.mpr hx
      by_cases h1 : i < n
      · simp [hxf, h1, show i < n + 1 by omega]
      · by_cases h2 : i = n
        · subst h2; simp [hxf]
        · have h3 : ¬ i < n + 1 := by omega
          simp [hxf, h1, h3]

private theorem lowBits_32 (x : W32) : lowBits x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [lowBits_getLsbD]
  simp [hi]

private theorem gf2_lin_eq_of_basis (f g : W32 → W32)
    (hf0 : f 0#32 = 0#32) (hg0 : g 0#32 = 0#32)
    (hfx : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hgx : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hbasis : ∀ i : Fin 32, f (BitVec.twoPow 32 i.val) = g (BitVec.twoPow 32 i.val)) :
    ∀ x : W32, f x = g x := by
  intro x
  rw [← lowBits_32 x]
  suffices ∀ n ≤ 32, f (lowBits x n) = g (lowBits x n) from this 32 (Nat.le_refl 32)
  intro n hn
  induction n with
  | zero => simp [lowBits, hf0, hg0]
  | succ k ih =>
    simp only [lowBits, hfx, hgx, ih (by omega)]
    by_cases hx : x.getLsbD k = true
    · simp only [hx, ↓reduceIte, hbasis ⟨k, by omega⟩]
    · simp only [Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte, hf0, hg0]

-- ============================================================================
-- Section 1 (Group 1): Exact GF(2) Bijectivity of σ₀, σ₁ & 14-Round Ceiling
-- ============================================================================

/-- Column `i` of the exact `32 × 32` `GF(2)` inverse matrix of `sigma0`. -/
def sigma0InvCol : Nat → W32
  | 0  => 0x185744e9#32 | 1  => 0x30ae89d2#32 | 2  => 0x615d13a4#32 | 3  => 0xdaed63a1#32
  | 4  => 0x9cd03a8e#32 | 5  => 0x08fdcc39#32 | 6  => 0x11fb9872#32 | 7  => 0x23f730e4#32
  | 8  => 0x5fb92521#32 | 9  => 0xbf724a42#32 | 10 => 0x57ee6948#32 | 11 => 0xafdcd290#32
  | 12 => 0x76b358ec#32 | 13 => 0xf531f531#32 | 14 => 0xc36917ae#32 | 15 => 0xb78f9679#32
  | 16 => 0x4615d13e#32 | 17 => 0x947ce695#32 | 18 => 0x19a4740f#32 | 19 => 0x2b1facf7#32
  | 20 => 0x4e681d07#32 | 21 => 0x84877ee7#32 | 22 => 0x385344eb#32 | 23 => 0x70a689d6#32
  | 24 => 0xf91a5745#32 | 25 => 0xc36917af#32 | 26 => 0xb78f967b#32 | 27 => 0x4615d13a#32
  | 28 => 0x8c2ba274#32 | 29 => 0x290afdcd#32 | 30 => 0x4a42bf73#32 | 31 => 0x94857ee6#32
  | _  => 0#32

/-- Column `i` of the exact `32 × 32` `GF(2)` inverse matrix of `sigma1`. -/
def sigma1InvCol : Nat → W32
  | 0  => 0x2ccfffed#32 | 1  => 0x75500037#32 | 2  => 0xeaa0006e#32 | 3  => 0x589d5570#32
  | 4  => 0xb13aaae0#32 | 5  => 0xc367ff81#32 | 6  => 0x27dd5543#32 | 7  => 0x4fbaaa86#32
  | 8  => 0xb3baaae1#32 | 9  => 0xc667ff83#32 | 10 => 0x2ddd5547#32 | 11 => 0x5bbaaa8e#32
  | 12 => 0x9bbaaaf1#32 | 13 => 0x9667ffa3#32 | 14 => 0x8ddd5507#32 | 15 => 0x9667ffa2#32
  | 16 => 0x8ddd5505#32 | 17 => 0x9667ffa6#32 | 18 => 0x8ddd550d#32 | 19 => 0x9667ffb6#32
  | 20 => 0x8ddd552d#32 | 21 => 0x9667fff6#32 | 22 => 0x8ddd55ad#32 | 23 => 0x9667fef6#32
  | 24 => 0x8ddd57ad#32 | 25 => 0xbaa8051b#32 | 26 => 0xf88d5f9a#32 | 27 => 0x50081575#32
  | 28 => 0xa0102aea#32 | 29 => 0xe132ff95#32 | 30 => 0x6377556b#32 | 31 => 0xc6eeaad6#32
  | _  => 0#32

private def gf2ColsAux (cols : Nat → W32) (x : W32) : Nat → W32
  | 0 => 0#32
  | n + 1 => gf2ColsAux cols x n ^^^ (if x.getLsbD n then cols n else 0#32)

/-- Apply a `32 × 32` `GF(2)` linear map given by its 32 column vectors. -/
def gf2Cols (cols : Nat → W32) (x : W32) : W32 := gf2ColsAux cols x 32

private theorem gf2ColsAux_zero (cols : Nat → W32) (n : Nat) :
    gf2ColsAux cols 0#32 n = 0#32 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [gf2ColsAux, ih]

private theorem gf2Cols_zero (cols : Nat → W32) : gf2Cols cols 0#32 = 0#32 :=
  gf2ColsAux_zero cols 32

private theorem gf2ColsAux_xor (cols : Nat → W32) (a b : W32) (n : Nat) :
    gf2ColsAux cols (a ^^^ b) n = gf2ColsAux cols a n ^^^ gf2ColsAux cols b n := by
  induction n with
  | zero => simp [gf2ColsAux]
  | succ k ih =>
    simp only [gf2ColsAux, ih, BitVec.getLsbD_xor]
    cases a.getLsbD k <;> cases b.getLsbD k <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    · ac_rfl
    · ac_rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases (gf2ColsAux cols a k).getLsbD i <;> cases (gf2ColsAux cols b k).getLsbD i <;>
        cases (cols k).getLsbD i <;> rfl

private theorem gf2Cols_xor (cols : Nat → W32) (a b : W32) :
    gf2Cols cols (a ^^^ b) = gf2Cols cols a ^^^ gf2Cols cols b :=
  gf2ColsAux_xor cols a b 32

/-- Explicit `GF(2)`-linear inverse of SHA-256 `σ₀`. -/
def sigma0_inv (x : W32) : W32 := gf2Cols sigma0InvCol x

/-- Explicit `GF(2)`-linear inverse of SHA-256 `σ₁`. -/
def sigma1_inv (x : W32) : W32 := gf2Cols sigma1InvCol x

private theorem sigma0_left_inv_basis :
    ∀ i : Fin 32, sigma0_inv (sigma0 (BitVec.twoPow 32 i.val)) = BitVec.twoPow 32 i.val := by
  decide

private theorem sigma0_right_inv_basis :
    ∀ i : Fin 32, sigma0 (sigma0_inv (BitVec.twoPow 32 i.val)) = BitVec.twoPow 32 i.val := by
  decide

private theorem sigma1_left_inv_basis :
    ∀ i : Fin 32, sigma1_inv (sigma1 (BitVec.twoPow 32 i.val)) = BitVec.twoPow 32 i.val := by
  decide

private theorem sigma1_right_inv_basis :
    ∀ i : Fin 32, sigma1 (sigma1_inv (BitVec.twoPow 32 i.val)) = BitVec.twoPow 32 i.val := by
  decide

/-- Universal left inverse: `σ₀⁻¹(σ₀(x)) = x` for all `2^32` words `x`. -/
theorem sigma0_left_inv (x : W32) : sigma0_inv (sigma0 x) = x :=
  gf2_lin_eq_of_basis (fun z => sigma0_inv (sigma0 z)) id
    (by rw [sigma0_zero, sigma0_inv, gf2Cols_zero]) rfl
    (fun a b => by simp only [sigma0_xor, sigma0_inv, gf2Cols_xor])
    (fun _ _ => rfl) sigma0_left_inv_basis x

/-- Universal right inverse: `σ₀(σ₀⁻¹(x)) = x` for all `2^32` words `x`. -/
theorem sigma0_right_inv (x : W32) : sigma0 (sigma0_inv x) = x :=
  gf2_lin_eq_of_basis (fun z => sigma0 (sigma0_inv z)) id
    (by rw [sigma0_inv, gf2Cols_zero, sigma0_zero]) rfl
    (fun a b => by simp only [sigma0_inv, gf2Cols_xor, sigma0_xor])
    (fun _ _ => rfl) sigma0_right_inv_basis x

/-- Universal left inverse: `σ₁⁻¹(σ₁(x)) = x` for all `2^32` words `x`. -/
theorem sigma1_left_inv (x : W32) : sigma1_inv (sigma1 x) = x :=
  gf2_lin_eq_of_basis (fun z => sigma1_inv (sigma1 z)) id
    (by rw [sigma1_zero, sigma1_inv, gf2Cols_zero]) rfl
    (fun a b => by simp only [sigma1_xor, sigma1_inv, gf2Cols_xor])
    (fun _ _ => rfl) sigma1_left_inv_basis x

/-- Universal right inverse: `σ₁(σ₁⁻¹(x)) = x` for all `2^32` words `x`. -/
theorem sigma1_right_inv (x : W32) : sigma1 (sigma1_inv x) = x :=
  gf2_lin_eq_of_basis (fun z => sigma1 (sigma1_inv z)) id
    (by rw [sigma1_inv, gf2Cols_zero, sigma1_zero]) rfl
    (fun a b => by simp only [sigma1_inv, gf2Cols_xor, sigma1_xor])
    (fun _ _ => rfl) sigma1_right_inv_basis x

/-- `σ₀` is injective over all `2^32` 32-bit words (`GF(2)` rank `32/32`). -/
theorem sigma0_injective {x y : W32} (h : sigma0 x = sigma0 y) : x = y := by
  have := congrArg sigma0_inv h
  simpa only [sigma0_left_inv] using this

/-- `σ₀` is surjective over all `2^32` 32-bit words. -/
theorem sigma0_surjective (y : W32) : ∃ x : W32, sigma0 x = y :=
  ⟨sigma0_inv y, sigma0_right_inv y⟩

/-- `σ₁` is injective over all `2^32` 32-bit words (`GF(2)` rank `32/32`). -/
theorem sigma1_injective {x y : W32} (h : sigma1 x = sigma1 y) : x = y := by
  have := congrArg sigma1_inv h
  simpa only [sigma1_left_inv] using this

/-- `σ₁` is surjective over all `2^32` 32-bit words. -/
theorem sigma1_surjective (y : W32) : ∃ x : W32, sigma1 x = y :=
  ⟨sigma1_inv y, sigma1_right_inv y⟩

/-- `σ₀` is a bijection on `BitVec 32`. -/
theorem sigma0_bijective : (∀ {x y : W32}, sigma0 x = sigma0 y → x = y) ∧
    (∀ y : W32, ∃ x : W32, sigma0 x = y) :=
  ⟨@sigma0_injective, sigma0_surjective⟩

/-- `σ₁` is a bijection on `BitVec 32`. -/
theorem sigma1_bijective : (∀ {x y : W32}, sigma1 x = sigma1 y → x = y) ∧
    (∀ y : W32, ∃ x : W32, sigma1 x = y) :=
  ⟨@sigma1_injective, sigma1_surjective⟩

/-- Core cancellation lemma: in one SHA-256 expansion step, agreeing on the output and
the three inputs `(w2, w7, w16)` forces `w15` to agree via `σ₀` injectivity. -/
theorem wNext_eq_w15 {w2 w7 w15 w16 w2' w7' w15' w16' : W32}
    (hnext : wNext w2' w7' w15' w16' = wNext w2 w7 w15 w16)
    (h2 : w2' = w2) (h7 : w7' = w7) (h16 : w16' = w16) : w15' = w15 := by
  rw [h2, h7, h16] at hnext
  unfold wNext at hnext
  have h1 : sigma1 w2 + w7 + sigma0 w15' = sigma1 w2 + w7 + sigma0 w15 := by
    have := congrArg (fun z => z - w16) hnext
    simpa only [BitVec.add_sub_cancel] using this
  have hs0 : sigma0 w15' = sigma0 w15 := by
    rw [BitVec.add_comm (sigma1 w2 + w7), BitVec.add_comm (sigma1 w2 + w7)] at h1
    have := congrArg (fun z => z - (sigma1 w2 + w7)) h1
    simpa only [BitVec.add_sub_cancel] using this
  exact sigma0_injective hs0

/-- Core cancellation lemma for `w16`: agreeing on the output and `(w2, w7, w15)` forces
`w16` to agree unconditionally. -/
theorem wNext_eq_w16 {w2 w7 w15 w16 w2' w7' w15' w16' : W32}
    (hnext : wNext w2' w7' w15' w16' = wNext w2 w7 w15 w16)
    (h2 : w2' = w2) (h7 : w7' = w7) (h15 : w15' = w15) : w16' = w16 := by
  rw [h2, h7, h15] at hnext
  unfold wNext at hnext
  rw [BitVec.add_comm _ w16', BitVec.add_comm _ w16] at hnext
  have := congrArg (fun z => z - (sigma1 w2 + w7 + sigma0 w15)) hnext
  simpa only [BitVec.add_sub_cancel] using this

/-- Single-kick `15`-round quiet-tail impossibility: if `W'[K+15] = W[K+15]`,
`W'[K+13] = W[K+13]`, `W'[K+8] = W[K+8]`, and `W'[K-1] = W[K-1]`, then `W'[K] = W[K]`. -/
theorem single_kick_qt15_impossible (W W' : Nat → W32) (K : Nat) (_hK : 1 ≤ K)
    (hExp  : W  (K + 15) = wNext (W  (K + 13)) (W  (K + 8)) (W  K) (W  (K - 1)))
    (hExp' : W' (K + 15) = wNext (W' (K + 13)) (W' (K + 8)) (W' K) (W' (K - 1)))
    (h15 : W' (K + 15) = W (K + 15))
    (h13 : W' (K + 13) = W (K + 13))
    (h8  : W' (K + 8)  = W (K + 8))
    (hm1 : W' (K - 1)  = W (K - 1)) :
    W' K = W K := by
  have hnext : wNext (W' (K + 13)) (W' (K + 8)) (W' K) (W' (K - 1)) =
      wNext (W (K + 13)) (W (K + 8)) (W K) (W (K - 1)) := by
    rw [← hExp', ← hExp, h15]
  exact wNext_eq_w15 hnext h13 h8 hm1

/-- Contrapositive form: a nonzero kick `W'[K] ≠ W[K]` with quiet `K+8, K+13, K+15`
forces `W'[K-1] ≠ W[K-1]`. -/
theorem qt15_forces_km1_nonzero (W W' : Nat → W32) (K : Nat) (_hK : 1 ≤ K)
    (hExp  : W  (K + 15) = wNext (W  (K + 13)) (W  (K + 8)) (W  K) (W  (K - 1)))
    (hExp' : W' (K + 15) = wNext (W' (K + 13)) (W' (K + 8)) (W' K) (W' (K - 1)))
    (hKick : W' K ≠ W K)
    (h15 : W' (K + 15) = W (K + 15))
    (h13 : W' (K + 13) = W (K + 13))
    (h8  : W' (K + 8)  = W (K + 8)) :
    W' (K - 1) ≠ W (K - 1) :=
  fun hm1 => hKick (single_kick_qt15_impossible W W' K _hK hExp hExp' h15 h13 h8 hm1)

/-- Exact `16`-round quiet-tail obstruction: if `ΔW[K+1..K+16] = 0` (in particular
at `K+1, K+9, K+14, K+16`), then `W'[K] = W[K]`, so no nonzero kick `W'[K] ≠ W[K]`
can have 16 quiet tail rounds. -/
theorem qt16_unconditionally_impossible (W W' : Nat → W32) (K : Nat)
    (hExp  : W  (K + 16) = wNext (W  (K + 14)) (W  (K + 9)) (W  (K + 1)) (W  K))
    (hExp' : W' (K + 16) = wNext (W' (K + 14)) (W' (K + 9)) (W' (K + 1)) (W' K))
    (hKick : W' K ≠ W K)
    (h16 : W' (K + 16) = W (K + 16))
    (h14 : W' (K + 14) = W (K + 14))
    (h9  : W' (K + 9)  = W (K + 9))
    (h1  : W' (K + 1)  = W (K + 1)) : False := by
  have hnext : wNext (W' (K + 14)) (W' (K + 9)) (W' (K + 1)) (W' K) =
      wNext (W (K + 14)) (W (K + 9)) (W (K + 1)) (W K) := by
    rw [← hExp', ← hExp, h16]
  exact hKick (wNext_eq_w16 hnext h14 h9 h1)

/-- General quiet-middle destruction lemma (`14`-round quiet-tail ceiling):
if `W' K ≠ W K` and all 15 tail words `W[K+1..K+15]` match `W'`, then every single
one of the 8 middle words `W[K-8..K-1]` must differ (`ΔW[K-j] ≠ 0` for `1 ≤ j ≤ 8`). -/
theorem qt15_destroys_quiet_middle (W W' : Nat → W32) (K : Nat) (hK : 8 ≤ K)
    (hExp  : ∀ j, 1 ≤ j → j ≤ 8 →
      W  (K - j + 16) = wNext (W  (K - j + 14)) (W  (K - j + 9)) (W  (K - j + 1)) (W  (K - j)))
    (hExp' : ∀ j, 1 ≤ j → j ≤ 8 →
      W' (K - j + 16) = wNext (W' (K - j + 14)) (W' (K - j + 9)) (W' (K - j + 1)) (W' (K - j)))
    (hKick : W' K ≠ W K)
    (hTail : ∀ i, 1 ≤ i → i ≤ 15 → W' (K + i) = W (K + i)) :
    ∀ j, 1 ≤ j → j ≤ 8 → W' (K - j) ≠ W (K - j) := by
  intro j hj1 hj8
  induction j with
  | zero => omega
  | succ m ih =>
    have hprev : W' (K - m) ≠ W (K - m) := by
      by_cases hm : m = 0
      · subst hm; simpa using hKick
      · exact ih (by omega) (by omega)
    intro hEq
    have h16eq : K - (m + 1) + 16 = K + (15 - m) := by omega
    have h14eq : K - (m + 1) + 14 = K + (13 - m) := by omega
    have h9eq  : K - (m + 1) + 9  = K + (8 - m)  := by omega
    have h1eq  : K - (m + 1) + 1  = K - m        := by omega
    have h16 : W' (K - (m + 1) + 16) = W (K - (m + 1) + 16) := by
      rw [h16eq]; exact hTail (15 - m) (by omega) (by omega)
    have h14 : W' (K - (m + 1) + 14) = W (K - (m + 1) + 14) := by
      rw [h14eq]; exact hTail (13 - m) (by omega) (by omega)
    have h9  : W' (K - (m + 1) + 9)  = W (K - (m + 1) + 9)  := by
      rw [h9eq]; exact hTail (8 - m) (by omega) (by omega)
    have hnext :
        wNext (W' (K - (m + 1) + 14)) (W' (K - (m + 1) + 9)) (W' (K - (m + 1) + 1)) (W' (K - (m + 1))) =
        wNext (W  (K - (m + 1) + 14)) (W  (K - (m + 1) + 9)) (W  (K - (m + 1) + 1)) (W  (K - (m + 1))) := by
      rw [← hExp' (m + 1) (by omega) (by omega), ← hExp (m + 1) (by omega) (by omega), h16]
    have h1 := wNext_eq_w15 hnext h14 h9 hEq
    rw [h1eq] at h1
    exact hprev h1

/-- Exact refutation of the `[-1, 0]` double-kick at `qt = 15`: if `ΔW[K-2] = 0` and
`ΔW[K+7] = ΔW[K+12] = ΔW[K+14] = 0`, then `ΔW[K-1] = 0`, contradicting `ΔW[K-1] ≠ 0`. -/
theorem double_kick_km1_qt15_impossible (W W' : Nat → W32) (K : Nat) (_hK : 2 ≤ K)
    (hExp  : W  (K + 14) = wNext (W  (K + 12)) (W  (K + 7)) (W  (K - 1)) (W  (K - 2)))
    (hExp' : W' (K + 14) = wNext (W' (K + 12)) (W' (K + 7)) (W' (K - 1)) (W' (K - 2)))
    (hKm1 : W' (K - 1) ≠ W (K - 1))
    (h14 : W' (K + 14) = W (K + 14))
    (h12 : W' (K + 12) = W (K + 12))
    (h7  : W' (K + 7)  = W (K + 7))
    (hm2 : W' (K - 2)  = W (K - 2)) : False := by
  have hnext : wNext (W' (K + 12)) (W' (K + 7)) (W' (K - 1)) (W' (K - 2)) =
      wNext (W (K + 12)) (W (K + 7)) (W (K - 1)) (W (K - 2)) := by
    rw [← hExp', ← hExp, h14]
  exact hKm1 (wNext_eq_w15 hnext h12 h7 hm2)

-- ============================================================================
-- Section 2 (Group 2): Exact Collision-Complete DoF Law (NET_DoF = 9 - p)
-- ============================================================================

/-- Free message-pair words for prefix length `p`: `16` words of `W` plus `16 - p`
differing words `ΔW[p..15]`. -/
def freePairWords (p : Int) : Int := 32 - p
/-- Non-trivial schedule equations in the canonical `qt = 14` FUSE skeleton. -/
def schedEqs : Int := 15
/-- State-collision equality equations `S₁[p] = S₂[p]` (`8` words = `256` bits). -/
def stateEqs : Int := 8
/-- Collision-complete net degrees of freedom in 32-bit words. -/
def netDofWords (p : Int) : Int := freePairWords p - schedEqs - stateEqs
/-- Collision-complete net degrees of freedom in bits (`32` bits per word). -/
def netDofBits (p : Int) : Int := 32 * netDofWords p
/-- Direct-shift FUSE family parameter `p(K) = K - 22`. -/
def directShiftP (K : Int) : Int := K - 22
/-- Total round count `R(K) = K + 15` for `qt = 14` quiet tail rounds. -/
def roundsOfK (K : Int) : Int := K + 15
/-- Window start `tn(K) = K - 14`. -/
def tnOfK (K : Int) : Int := K - 14

/-- Fundamental collision-complete DoF law: `NET_DoF(p) = 9 - p` words. -/
theorem net_dof_eq_nine_sub_p (p : Int) : netDofWords p = 9 - p := by
  unfold netDofWords freePairWords schedEqs stateEqs; omega

/-- Bit-level form: `NET_DoF(p) = 32 * (9 - p)` bits. -/
theorem net_dof_bits_eq (p : Int) : netDofBits p = 32 * (9 - p) := by
  unfold netDofBits; rw [net_dof_eq_nine_sub_p]

/-- Independence from kick position `K`: the word-count balance depends only on `p`. -/
theorem net_dof_independent_of_K (p _K1 _K2 : Int) :
    ((32 - p) - schedEqs - stateEqs) = 9 - p :=
  net_dof_eq_nine_sub_p p

/-- Exact direct-shift active-round count invariance: `R(K) - p(K) = 37` for all `K`. -/
theorem direct_shift_active_rounds_constant (K : Int) :
    roundsOfK K - directShiftP K = 37 := by
  unfold roundsOfK directShiftP; omega

/-- Exact direct-shift cliff table (`41R..47R`):
`41R (p=4) → +5`, `42R (p=5) → +4`, `43R (p=6) → +3`, `44R (p=7) → +2`,
`45R (p=8) → +1`, `46R (p=9) → 0` (cliff), `47R (p=10) → -1` (`-32b` overdetermined). -/
theorem direct_shift_cliff_values :
    (roundsOfK 26 = 41 ∧ directShiftP 26 = 4  ∧ netDofWords 4  =  5 ∧ netDofBits 4  = 160) ∧
    (roundsOfK 27 = 42 ∧ directShiftP 27 = 5  ∧ netDofWords 5  =  4 ∧ netDofBits 5  = 128) ∧
    (roundsOfK 28 = 43 ∧ directShiftP 28 = 6  ∧ netDofWords 6  =  3 ∧ netDofBits 6  =  96) ∧
    (roundsOfK 29 = 44 ∧ directShiftP 29 = 7  ∧ netDofWords 7  =  2 ∧ netDofBits 7  =  64) ∧
    (roundsOfK 30 = 45 ∧ directShiftP 30 = 8  ∧ netDofWords 8  =  1 ∧ netDofBits 8  =  32) ∧
    (roundsOfK 31 = 46 ∧ directShiftP 31 = 9  ∧ netDofWords 9  =  0 ∧ netDofBits 9  =   0) ∧
    (roundsOfK 32 = 47 ∧ directShiftP 32 = 10 ∧ netDofWords 10 = -1 ∧ netDofBits 10 = -32) := by
  decide

/-- Exact cliff characterization: `NET_DoF(p) = 0 ↔ p = 9` and `NET_DoF(p) < 0 ↔ 10 ≤ p`. -/
theorem net_dof_cliff_iff (p : Int) :
    (netDofWords p = 0 ↔ p = 9) ∧ (netDofWords p < 0 ↔ 10 ≤ p) := by
  rw [net_dof_eq_nine_sub_p]; omega

/-- Small-`p` bypass: holding `p = 5` keeps `NET_DoF = +4` words (`+128` bits) for ALL `K`,
trading `+1` extra active forward round `tn(K) - 5 = K - 19` per `+1` increase in `K`. -/
theorem small_p_bypass_keeps_128b (K : Int) :
    netDofWords 5 = 4 ∧ netDofBits 5 = 128 ∧ tnOfK K - 5 = K - 19 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold tnOfK; omega

-- ============================================================================
-- Section 3 (Group 3): Exact 8-Image Uniform Theorem for Δσ₁(x, 0x80000000)
-- ============================================================================

/-- Additive difference `Δσ₁(x, 0x80000000) = σ₁(x + 2^31) - σ₁(x)`. -/
def deltaSigma1Msb (x : W32) : W32 := sigma1 (x + 0x80000000#32) - sigma1 x

/-- The exact 3-bit projection `(y[21], y[14], y[12])` of `y = σ₁(x)`. -/
def sigma1MsbProj (x : W32) : Bool × Bool × Bool :=
  ((sigma1 x).getLsbD 21, (sigma1 x).getLsbD 14, (sigma1 x).getLsbD 12)

/-- Explicit formula for `(y ^^^ 0x00205000) - y` in terms of bits `(21, 14, 12)` of `y`. -/
def deltaOfBits (b21 b14 b12 : Bool) : W32 :=
  (if b21 then -(BitVec.twoPow 32 21) else BitVec.twoPow 32 21) +
  (if b14 then -(BitVec.twoPow 32 14) else BitVec.twoPow 32 14) +
  (if b12 then -(BitVec.twoPow 32 12) else BitVec.twoPow 32 12)

/-- The exact 8-element image set `{±2^21 ± 2^14 ± 2^12}` of `deltaSigma1Msb`. -/
def deltaSigma1MsbSet : List W32 :=
  [ 0x00205000#32, 0x00203000#32, 0x001fd000#32, 0x001fb000#32,
    0xffe05000#32, 0xffe03000#32, 0xffdfd000#32, 0xffdfb000#32 ]

private theorem xor_eq_add_of_and_zero_early (a b : W32) (h : a &&& b = 0#32) :
    a ^^^ b = a + b := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h' := congrArg (fun z => z.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

private theorem and_msb_eq_zero_of_msb_false (x : W32) (hx : x.getLsbD 31 = false) :
    x &&& 0x80000000#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h31 : i = 31
  · subst h31; simp only [hx, Bool.false_and]
  · have hc : ∀ k : Fin 32, k.val ≠ 31 → (0x80000000#32).getLsbD k.val = false := by decide
    simp only [hc ⟨i, hi⟩ h31, Bool.and_false]

/-- Adding `0x80000000` (`2^31`) modulo `2^32` equals XOR with `0x80000000` (zero carries). -/
theorem add_msb_eq_xor (x : W32) : x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  by_cases h : x.getLsbD 31 = true
  · let y : W32 := x ^^^ 0x80000000#32
    have hy : y.getLsbD 31 = false := by
      simp only [y, BitVec.getLsbD_xor, h, show (0x80000000#32).getLsbD 31 = true by decide,
        Bool.xor_self]
    have hand : y &&& 0x80000000#32 = 0#32 := and_msb_eq_zero_of_msb_false y hy
    have hxy : y + 0x80000000#32 = x := by
      rw [← xor_eq_add_of_and_zero_early y _ hand]
      simp only [y, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hadd : x + 0x80000000#32 = y := by
      rw [← hxy, BitVec.add_assoc,
          show (0x80000000#32 : W32) + 0x80000000#32 = 0#32 by decide,
          BitVec.add_zero]
    exact hadd
  · have hf : x.getLsbD 31 = false := Bool.eq_false_iff.mpr h
    exact (xor_eq_add_of_and_zero_early x _ (and_msb_eq_zero_of_msb_false x hf)).symm

/-- `GF(2)` linearity of `σ₁`: `σ₁(a ^^^ b) = σ₁(a) ^^^ σ₁(b)` for all `a, b`. -/
theorem sigma1_xor_linear (a b : W32) : sigma1 (a ^^^ b) = sigma1 a ^^^ sigma1 b :=
  sigma1_xor a b

/-- Exact FIPS 180-4 value of `σ₁(0x80000000) = 0x00205000` (bits `{12, 14, 21}`, weight `3`). -/
theorem sigma1_msb_const :
    sigma1 0x80000000#32 = 0x00205000#32 ∧ hw 0x00205000#32 = 3 ∧
    (0x00205000#32 = BitVec.twoPow 32 21 ^^^ BitVec.twoPow 32 14 ^^^ BitVec.twoPow 32 12) := by
  decide

/-- For all `x`, flipping the MSB shifts `σ₁(x)` by XOR with `0x00205000`. -/
theorem sigma1_add_msb_xor (x : W32) :
    sigma1 (x + 0x80000000#32) = sigma1 x ^^^ 0x00205000#32 := by
  rw [add_msb_eq_xor, sigma1_xor_linear, sigma1_msb_const.1]

private theorem xor_eq_add_of_and_zero (a b : W32) (h : a &&& b = 0#32) : a ^^^ b = a + b := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h' := congrArg (fun z => z.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

private theorem xor_const_sub_eq_bits (y : W32) :
    (y ^^^ 0x00205000#32) - y =
      deltaOfBits (y.getLsbD 21) (y.getLsbD 14) (y.getLsbD 12) := by
  let m : W32 := y &&& 0x00205000#32
  let r : W32 := y &&& ~~~(0x00205000#32)
  have hy_split : y = r + m := by
    have hand : r &&& m = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [r, m, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
      cases y.getLsbD i <;> cases (0x00205000#32).getLsbD i <;> simp [hi]
    rw [← xor_eq_add_of_and_zero r m hand]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [r, m, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases y.getLsbD i <;> cases (0x00205000#32).getLsbD i <;> simp [hi]
  have hyx_split : y ^^^ 0x00205000#32 = r + (m ^^^ 0x00205000#32) := by
    have hand : r &&& (m ^^^ 0x00205000#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [r, m, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero]
      cases y.getLsbD i <;> cases (0x00205000#32).getLsbD i <;> simp [hi]
    rw [← xor_eq_add_of_and_zero r (m ^^^ 0x00205000#32) hand]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [r, m, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases y.getLsbD i <;> cases (0x00205000#32).getLsbD i <;> simp [hi]
  have hcancel : (y ^^^ 0x00205000#32) - y = (m ^^^ 0x00205000#32) - m := by
    rw [hyx_split, hy_split]
    apply BitVec.eq_of_toNat_eq
    have hr := r.isLt; have hm1 := (m ^^^ 0x00205000#32).isLt; have hm2 := m.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add]
    omega
  have hm_eq : m =
      (if y.getLsbD 21 then BitVec.twoPow 32 21 else 0#32) |||
      (if y.getLsbD 14 then BitVec.twoPow 32 14 else 0#32) |||
      (if y.getLsbD 12 then BitVec.twoPow 32 12 else 0#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [m, BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases h21 : i = 21
    · subst h21
      rw [show (0x00205000#32).getLsbD 21 = true by decide, Bool.and_true]
      generalize y.getLsbD 21 = b21
      generalize y.getLsbD 14 = b14
      generalize y.getLsbD 12 = b12
      cases b21 <;> cases b14 <;> cases b12 <;> decide
    · by_cases h14 : i = 14
      · subst h14
        rw [show (0x00205000#32).getLsbD 14 = true by decide, Bool.and_true]
        generalize y.getLsbD 21 = b21
        generalize y.getLsbD 14 = b14
        generalize y.getLsbD 12 = b12
        cases b21 <;> cases b14 <;> cases b12 <;> decide
      · by_cases h12 : i = 12
        · subst h12
          rw [show (0x00205000#32).getLsbD 12 = true by decide, Bool.and_true]
          generalize y.getLsbD 21 = b21
          generalize y.getLsbD 14 = b14
          generalize y.getLsbD 12 = b12
          cases b21 <;> cases b14 <;> cases b12 <;> decide
        · have hc0 : (0x00205000#32).getLsbD i = false := by
            have : ∀ k : Fin 32, k.val ≠ 21 → k.val ≠ 14 → k.val ≠ 12 →
                (0x00205000#32).getLsbD k.val = false := by decide
            exact this ⟨i, hi⟩ h21 h14 h12
          rw [hc0, Bool.and_false]
          have ht21 : (if y.getLsbD 21 then BitVec.twoPow 32 21 else 0#32).getLsbD i = false := by
            cases y.getLsbD 21
            · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
            · simp only [↓reduceIte, BitVec.getLsbD_twoPow, show 21 ≠ i by omega,
                decide_false, Bool.and_false]
          have ht14 : (if y.getLsbD 14 then BitVec.twoPow 32 14 else 0#32).getLsbD i = false := by
            cases y.getLsbD 14
            · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
            · simp only [↓reduceIte, BitVec.getLsbD_twoPow, show 14 ≠ i by omega,
                decide_false, Bool.and_false]
          have ht12 : (if y.getLsbD 12 then BitVec.twoPow 32 12 else 0#32).getLsbD i = false := by
            cases y.getLsbD 12
            · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
            · simp only [↓reduceIte, BitVec.getLsbD_twoPow, show 12 ≠ i by omega,
                decide_false, Bool.and_false]
          rw [ht21, ht14, ht12]
          rfl
  rw [hcancel, hm_eq]
  cases y.getLsbD 21 <;> cases y.getLsbD 14 <;> cases y.getLsbD 12 <;> decide

/-- Exact parameterization of `Δσ₁(x, 0x80000000)` by the 3 bits `(y[21], y[14], y[12])`
of `y = σ₁(x)`, universally over all `2^32` inputs. -/
theorem delta_sigma1_msb_eq_deltaOfBits (x : W32) :
    let p := sigma1MsbProj x
    deltaSigma1Msb x = deltaOfBits p.1 p.2.1 p.2.2 := by
  unfold deltaSigma1Msb sigma1MsbProj
  rw [sigma1_add_msb_xor]
  exact xor_const_sub_eq_bits (sigma1 x)

/-- Exact 8-element image inclusion: for all `2^32` inputs `x`, `Δσ₁(x, 0x80000000)`
lies in `{0x00205000, 0x00203000, 0x001fd000, 0x001fb000, 0xffe05000, 0xffe03000, 0xffdfd000, 0xffdfb000}`. -/
theorem delta_sigma1_msb_exact_8_images (x : W32) :
    deltaSigma1Msb x ∈ deltaSigma1MsbSet := by
  have h := delta_sigma1_msb_eq_deltaOfBits x
  dsimp only at h
  rw [h]
  unfold deltaSigma1MsbSet
  cases (sigma1MsbProj x).1 <;> cases (sigma1MsbProj x).2.1 <;> cases (sigma1MsbProj x).2.2 <;>
    decide

/-- All 8 elements of `deltaSigma1MsbSet` are pairwise distinct (`length = 8`, `Nodup`). -/
theorem delta_sigma1_msb_set_nodup_len :
    deltaSigma1MsbSet.length = 8 ∧ deltaSigma1MsbSet.Nodup := by
  decide

/-- Explicit `GF(2)` basis preimages whose `σ₁` images are the 3 standard unit vectors
at bits `21`, `14`, and `12`. -/
theorem delta_sigma1_msb_basis_vectors :
    sigma1 0x9667fff6#32 = BitVec.twoPow 32 21 ∧
    sigma1 0x8ddd5507#32 = BitVec.twoPow 32 14 ∧
    sigma1 0x9bbaaaf1#32 = BitVec.twoPow 32 12 := by
  decide

/-- Exact closed-form formulas for the 3 target bits of `σ₁(x)`:
`p21 = x[6] ^^ x[8] ^^ x[31]`, `p14 = x[31] ^^ x[1] ^^ x[24]`, `p12 = x[29] ^^ x[31] ^^ x[22]`. -/
theorem sigma1_msb_proj_formula (x : W32) :
    sigma1MsbProj x =
      (x.getLsbD 6 ^^ x.getLsbD 8 ^^ x.getLsbD 31,
       x.getLsbD 31 ^^ x.getLsbD 1 ^^ x.getLsbD 24,
       x.getLsbD 29 ^^ x.getLsbD 31 ^^ x.getLsbD 22) := by
  simp only [sigma1MsbProj, sigma1, rotr, BitVec.getLsbD_xor,
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight]
  simp

/-- Surjectivity of `x ↦ (σ₁(x)[21], σ₁(x)[14], σ₁(x)[12])` onto `Bool × Bool × Bool`. -/
theorem delta_sigma1_msb_proj_surjective (b : Bool × Bool × Bool) :
    ∃ x : W32, sigma1MsbProj x = b := by
  rcases b with ⟨b1, b2, b3⟩
  let x := (if b1 then 0x9667fff6#32 else 0#32) ^^^
           (if b2 then 0x8ddd5507#32 else 0#32) ^^^
           (if b3 then 0x9bbaaaf1#32 else 0#32)
  refine ⟨x, ?_⟩
  have hsx : sigma1 x =
      (if b1 then BitVec.twoPow 32 21 else 0#32) ^^^
      (if b2 then BitVec.twoPow 32 14 else 0#32) ^^^
      (if b3 then BitVec.twoPow 32 12 else 0#32) := by
    simp only [x, sigma1_xor_linear]
    cases b1 <;> cases b2 <;> cases b3 <;> decide
  unfold sigma1MsbProj
  rw [hsx]
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Exact surjection onto all 8 values in `deltaSigma1MsbSet`. -/
theorem delta_sigma1_msb_surjective_on_8 :
    ∀ d ∈ deltaSigma1MsbSet, ∃ x : W32, deltaSigma1Msb x = d := by
  intro d hd
  have hbits : ∃ b : Bool × Bool × Bool, deltaOfBits b.1 b.2.1 b.2.2 = d := by
    unfold deltaSigma1MsbSet at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(false, false, false), by decide⟩
    · exact ⟨(false, false, true),  by decide⟩
    · exact ⟨(false, true,  false), by decide⟩
    · exact ⟨(false, true,  true),  by decide⟩
    · exact ⟨(true,  false, false), by decide⟩
    · exact ⟨(true,  false, true),  by decide⟩
    · exact ⟨(true,  true,  false), by decide⟩
    · exact ⟨(true,  true,  true),  by decide⟩
  obtain ⟨b, hb⟩ := hbits
  obtain ⟨x, hx⟩ := delta_sigma1_msb_proj_surjective b
  refine ⟨x, ?_⟩
  have heq := delta_sigma1_msb_eq_deltaOfBits x
  dsimp only at heq
  rw [heq, hx, hb]

/-- Compress the 29 non-pivot bits of `x` (dropping pivot bits `{1, 6, 22}`) into `BitVec 29`. -/
def compress29 (x : W32) : BitVec 29 :=
  (x.extractLsb' 23 9) ++ (x.extractLsb' 7 15) ++ (x.extractLsb' 2 4) ++ (x.extractLsb' 0 1)

/-- Expand a 29-bit non-pivot assignment into the UNIQUE `x : BitVec 32` whose
`sigma1MsbProj x` equals `(b21, b14, b12)`. -/
def expand29 (b21 b14 b12 : Bool) (r : BitVec 29) : W32 :=
  let p21 := b21 ^^ r.getLsbD 6  ^^ r.getLsbD 28
  let p14 := b14 ^^ r.getLsbD 28 ^^ r.getLsbD 21
  let p12 := b12 ^^ r.getLsbD 26 ^^ r.getLsbD 28
  (r.extractLsb' 20 9) ++ BitVec.ofBool p12 ++
  (r.extractLsb' 5 15) ++ BitVec.ofBool p21 ++
  (r.extractLsb' 1 4)  ++ BitVec.ofBool p14 ++
  (r.extractLsb' 0 1)

private theorem expand29_getLsbD (b21 b14 b12 : Bool) (r : BitVec 29) (i : Nat) (hi : i < 32) :
    (expand29 b21 b14 b12 r).getLsbD i =
      if i = 0 then r.getLsbD 0
      else if i = 1 then b14 ^^ r.getLsbD 28 ^^ r.getLsbD 21
      else if i < 6 then r.getLsbD (i - 1)
      else if i = 6 then b21 ^^ r.getLsbD 6 ^^ r.getLsbD 28
      else if i < 22 then r.getLsbD (i - 2)
      else if i = 22 then b12 ^^ r.getLsbD 26 ^^ r.getLsbD 28
      else r.getLsbD (i - 3) := by
  simp only [expand29, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofBool]
  by_cases h0 : i = 0
  · subst h0; simp only [↓reduceIte, show (0 : Nat) < 1 by omega, decide_true, Bool.true_and]
  · by_cases h1 : i = 1
    · subst h1
      simp only [show ¬((1 : Nat) = 0) by decide, show ¬((1 : Nat) < 1) by decide,
        show (1 : Nat) - 1 < 1 by decide, ↓reduceIte, decide_true, Bool.true_and]
    · by_cases h6 : i < 6
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h6,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [show i - 1 - 1 < 4 by omega, decide_true, Bool.true_and,
          show 1 + (i - 1 - 1) = i - 1 by omega]
      · by_cases h6e : i = 6
        · subst h6e; rfl
        · by_cases h22 : i < 22
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h6, ite_eq_right h6e,
                ite_eq_left h22,
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left (by omega)]
            simp only [show i - 1 - 1 - 4 - 1 < 15 by omega, decide_true, Bool.true_and,
              show 5 + (i - 1 - 1 - 4 - 1) = i - 2 by omega]
          · by_cases h22e : i = 22
            · subst h22e; rfl
            · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h6, ite_eq_right h6e,
                  ite_eq_right h22, ite_eq_right h22e,
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              simp only [show i - 1 - 1 - 4 - 1 - 15 - 1 < 9 by omega, decide_true, Bool.true_and,
                show 20 + (i - 1 - 1 - 4 - 1 - 15 - 1) = i - 3 by omega]

private theorem compress29_getLsbD (x : W32) (j : Nat) (hj : j < 29) :
    (compress29 x).getLsbD j =
      if j = 0 then x.getLsbD 0
      else if j < 5 then x.getLsbD (j + 1)
      else if j < 20 then x.getLsbD (j + 2)
      else x.getLsbD (j + 3) := by
  simp only [compress29, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : j = 0
  · subst h0; simp only [↓reduceIte, show (0 : Nat) < 1 by omega, decide_true, Bool.true_and]
  · by_cases h5 : j < 5
    · rw [ite_eq_right h0, ite_eq_left h5, ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [show j - 1 < 4 by omega, decide_true, Bool.true_and,
        show 2 + (j - 1) = j + 1 by omega]
    · by_cases h20 : j < 20
      · rw [ite_eq_right h0, ite_eq_right h5, ite_eq_left h20,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [show j - 1 - 4 < 15 by omega, decide_true, Bool.true_and,
          show 7 + (j - 1 - 4) = j + 2 by omega]
      · rw [ite_eq_right h0, ite_eq_right h5, ite_eq_right h20,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [show j - 1 - 4 - 15 < 9 by omega, decide_true, Bool.true_and,
          show 23 + (j - 1 - 4 - 15) = j + 3 by omega]

/-- `deltaOfBits` is injective on `Bool × Bool × Bool`. -/
theorem deltaOfBits_injective {a b : Bool × Bool × Bool}
    (h : deltaOfBits a.1 a.2.1 a.2.2 = deltaOfBits b.1 b.2.1 b.2.2) : a = b := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  cases a1 <;> cases a2 <;> cases a3 <;>
  cases b1 <;> cases b2 <;> cases b3
  all_goals first | rfl | exact absurd h (by decide)

/-- Exact uniformity (`2^29` inputs per image, `1/8 = 12.5%` each):
for EVERY `(b21, b14, b12) : Bool × Bool × Bool`, `(compress29, expand29 b21 b14 b12)`
is an explicit bijection between the fiber
`{x : BitVec 32 // deltaSigma1Msb x = deltaOfBits b21 b14 b12}` and `BitVec 29`. -/
theorem delta_sigma1_msb_exact_uniform_8 (b21 b14 b12 : Bool) :
    (∀ r : BitVec 29,
      deltaSigma1Msb (expand29 b21 b14 b12 r) = deltaOfBits b21 b14 b12) ∧
    (∀ r : BitVec 29, compress29 (expand29 b21 b14 b12 r) = r) ∧
    (∀ x : W32, deltaSigma1Msb x = deltaOfBits b21 b14 b12 →
      expand29 b21 b14 b12 (compress29 x) = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hproj : sigma1MsbProj (expand29 b21 b14 b12 r) = (b21, b14, b12) := by
      rw [sigma1_msb_proj_formula]
      have h1  := expand29_getLsbD b21 b14 b12 r 1  (by omega)
      have h6  := expand29_getLsbD b21 b14 b12 r 6  (by omega)
      have h8  := expand29_getLsbD b21 b14 b12 r 8  (by omega)
      have h22 := expand29_getLsbD b21 b14 b12 r 22 (by omega)
      have h24 := expand29_getLsbD b21 b14 b12 r 24 (by omega)
      have h29 := expand29_getLsbD b21 b14 b12 r 29 (by omega)
      have h31 := expand29_getLsbD b21 b14 b12 r 31 (by omega)
      simp only [show ¬(6 = 0) by omega, show ¬(6 = 1) by omega, show ¬(6 < 6) by omega,
        show ¬(8 = 0) by omega, show ¬(8 = 1) by omega, show ¬(8 < 6) by omega,
        show ¬(8 = 6) by omega, show 8 < 22 by omega,
        show ¬(22 = 0) by omega, show ¬(22 = 1) by omega, show ¬(22 < 6) by omega,
        show ¬(22 = 6) by omega, show ¬(22 < 22) by omega,
        show ¬(24 = 0) by omega, show ¬(24 = 1) by omega, show ¬(24 < 6) by omega,
        show ¬(24 = 6) by omega, show ¬(24 < 22) by omega, show ¬(24 = 22) by omega,
        show ¬(29 = 0) by omega, show ¬(29 = 1) by omega, show ¬(29 < 6) by omega,
        show ¬(29 = 6) by omega, show ¬(29 < 22) by omega, show ¬(29 = 22) by omega,
        show ¬(31 = 0) by omega, show ¬(31 = 1) by omega, show ¬(31 < 6) by omega,
        show ¬(31 = 6) by omega, show ¬(31 < 22) by omega, show ¬(31 = 22) by omega,
        ↓reduceIte] at h1 h6 h8 h22 h24 h29 h31
      rw [h1, h6, h8, h22, h24, h29, h31]
      apply Prod.ext
      · cases b21 <;> cases r.getLsbD 6 <;> cases r.getLsbD 28 <;> rfl
      · apply Prod.ext
        · cases b14 <;> cases r.getLsbD 28 <;> cases r.getLsbD 21 <;> rfl
        · cases b12 <;> cases r.getLsbD 26 <;> cases r.getLsbD 28 <;> rfl
    have h := delta_sigma1_msb_eq_deltaOfBits (expand29 b21 b14 b12 r)
    dsimp only at h
    rw [h, hproj]
  · intro r
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [compress29_getLsbD _ j hj]
    by_cases h0 : j = 0
    · subst h0
      rw [ite_eq_left rfl, expand29_getLsbD b21 b14 b12 r 0 (by omega), ite_eq_left rfl]
    · by_cases h5 : j < 5
      · rw [ite_eq_right h0, ite_eq_left h5, expand29_getLsbD b21 b14 b12 r (j + 1) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1
      · by_cases h20 : j < 20
        · rw [ite_eq_right h0, ite_eq_right h5, ite_eq_left h20,
              expand29_getLsbD b21 b14 b12 r (j + 2) (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
          congr 1
        · rw [ite_eq_right h0, ite_eq_right h5, ite_eq_right h20,
              expand29_getLsbD b21 b14 b12 r (j + 3) (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          congr 1
  · intro x hx
    have heq := delta_sigma1_msb_eq_deltaOfBits x
    dsimp only at heq
    rw [heq] at hx
    have hproj : sigma1MsbProj x = (b21, b14, b12) := deltaOfBits_injective hx
    rw [sigma1_msb_proj_formula] at hproj
    have hp21 : b21 = (x.getLsbD 6 ^^ x.getLsbD 8 ^^ x.getLsbD 31) := (congrArg Prod.fst hproj).symm
    have hp14 : b14 = (x.getLsbD 31 ^^ x.getLsbD 1 ^^ x.getLsbD 24) := (congrArg (fun p => p.2.1) hproj).symm
    have hp12 : b12 = (x.getLsbD 29 ^^ x.getLsbD 31 ^^ x.getLsbD 22) := (congrArg (fun p => p.2.2) hproj).symm
    have hc6  : (compress29 x).getLsbD 6  = x.getLsbD 8  := by rw [compress29_getLsbD x 6  (by omega)]; simp
    have hc21 : (compress29 x).getLsbD 21 = x.getLsbD 24 := by rw [compress29_getLsbD x 21 (by omega)]; simp
    have hc26 : (compress29 x).getLsbD 26 = x.getLsbD 29 := by rw [compress29_getLsbD x 26 (by omega)]; simp
    have hc28 : (compress29 x).getLsbD 28 = x.getLsbD 31 := by rw [compress29_getLsbD x 28 (by omega)]; simp
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [expand29_getLsbD b21 b14 b12 (compress29 x) i hi]
    by_cases h0 : i = 0
    · subst h0
      rw [ite_eq_left rfl, compress29_getLsbD x 0 (by omega), ite_eq_left rfl]
    · by_cases h1 : i = 1
      · subst h1
        rw [ite_eq_right (by omega), ite_eq_left rfl, hc28, hc21, hp14]
        cases x.getLsbD 1 <;> cases x.getLsbD 24 <;> cases x.getLsbD 31 <;> rfl
      · by_cases h6 : i < 6
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h6,
              compress29_getLsbD x (i - 1) (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
          congr 1; omega
        · by_cases h6e : i = 6
          · subst h6e
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left rfl, hc6, hc28, hp21]
            cases x.getLsbD 6 <;> cases x.getLsbD 8 <;> cases x.getLsbD 31 <;> rfl
          · by_cases h22 : i < 22
            · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h6, ite_eq_right h6e,
                  ite_eq_left h22, compress29_getLsbD x (i - 2) (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
              congr 1; omega
            · by_cases h22e : i = 22
              · subst h22e
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
                    hc26, hc28, hp12]
                cases x.getLsbD 22 <;> cases x.getLsbD 29 <;> cases x.getLsbD 31 <;> rfl
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h6, ite_eq_right h6e,
                    ite_eq_right h22, ite_eq_right h22e,
                    compress29_getLsbD x (i - 3) (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
                congr 1; omega

-- ============================================================================
-- Section 4 (Group 4): m = (b + 14) mod 32 Resonance & All 8 sum_NAF = 9 Schedules
-- ============================================================================

/-- Canonical `(w₁=7, w₂=6, gap=20)` two-block kick kernel rotated by `b`. -/
def canonKernel (b : Nat) : W32 := (0x03f0007f#32).rotateLeft b

/-- Opposite-sign two-block kick kernel rotated by `b`. -/
def oppKernel (b : Nat) : W32 :=
  (0x0000007f#32).rotateLeft b - (0x03f00000#32).rotateLeft b

/-- Signed kick input difference `d_in = ± kernel(b)`. -/
def kickInput (isCanon : Bool) (b : Nat) (sgnPos : Bool) : W32 :=
  let k := if isCanon then canonKernel b else oppKernel b
  if sgnPos then k else -k

/-- Exact Reitwiesner non-adjacent form (NAF) weight of a natural number (fuel-bounded). -/
def nafWtNat : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else if n % 2 = 0 then nafWtNat fuel (n / 2)
    else if n % 4 = 1 then 1 + nafWtNat fuel (n / 4)
    else 1 + nafWtNat fuel (n / 4 + 1)

/-- Minimum signed/unsigned 32-bit NAF weight (`min(NAF(x), NAF(2^32 - x))`). -/
def nafWeightMin (x : W32) : Nat :=
  min (nafWtNat 34 x.toNat) (nafWtNat 34 (2 ^ 32 - x.toNat))

/-- Record of a resonant `m = (b + 14) mod 32` `sum_NAF = 9` schedule and its exact
`σ₀` preimage witnesses `(x14, x15, x16)`. -/
structure Snaf9Sched where
  isCanon : Bool
  b       : Nat
  sgnPos  : Bool
  m       : Nat
  d_in    : W32
  dw14    : W32
  dw15    : W32
  dw16    : W32
  dw17    : W32
  x14     : W32
  x15     : W32
  x16     : W32

/-- Exact verification predicate for a `sum_NAF = 9` (`[1, 3, 2, 3]`) schedule:
resonance `m = (b + 14) % 32`, exact kick kernel `d_in`, single-bit `dw14 = ±2^m`,
all 3 exact `σ₀` modular difference equations, exact Reitwiesner NAF weights
`(1, 3, 2, 3)`, and `sum_NAF = 9 < 10`. -/
def validSnaf9Sched (s : Snaf9Sched) : Bool :=
  let w14 := nafWeightMin s.dw14
  let w15 := nafWeightMin s.dw15
  let w16 := nafWeightMin s.dw16
  let w17 := nafWeightMin s.dw17
  (s.b < 32) &&
  (s.m == (s.b + 14) % 32) &&
  (s.d_in == kickInput s.isCanon s.b s.sgnPos) &&
  ((s.dw14 == BitVec.twoPow 32 s.m) || (s.dw14 == -(BitVec.twoPow 32 s.m))) &&
  ((sigma0 (s.x14 - s.dw14) - sigma0 s.x14) == s.dw15) &&
  ((sigma0 (s.x15 - s.dw15) - sigma0 s.x15) == (s.dw16 + s.d_in)) &&
  ((sigma0 (s.x16 - s.dw16) - sigma0 s.x16) == s.dw17) &&
  (w14 == 1) && (w15 == 3) && (w16 == 2) && (w17 == 3) &&
  (w14 + w15 + w16 + w17 == 9)

/-- All 8 discovered `sum_NAF = 9` (`1, 3, 2, 3`) schedules. -/
def snaf9_0 : Snaf9Sched :=
  ⟨true,  12, false, 26, 0xfff80fc1#32, 0xfc000000#32, 0xff87ff00#32, 0xfffdffff#32, 0x7e000400#32, 0xe0c9c4e2#32, 0xedbe6833#32, 0xe9389bcc#32⟩
def snaf9_1 : Snaf9Sched :=
  ⟨true,  12, false, 26, 0xfff80fc1#32, 0xfc000000#32, 0xff880100#32, 0xfffdffff#32, 0x7dfffc00#32, 0xd3f29d2e#32, 0x51ac61f9#32, 0xd4fcd6f4#32⟩
def snaf9_2 : Snaf9Sched :=
  ⟨true,  13, true,  27, 0x000fe07e#32, 0xf8000000#32, 0x00f00200#32, 0x00040002#32, 0x04000801#32, 0x00088040#32, 0x040b0ed1#32, 0x8d9e7ab7#32⟩
def snaf9_3 : Snaf9Sched :=
  ⟨true,  14, false, 28, 0xffe03f04#32, 0x10000000#32, 0xfe200400#32, 0xfff7fffc#32, 0x07fff002#32, 0xdd61285b#32, 0x47f49757#32, 0x20179008#32⟩
def snaf9_4 : Snaf9Sched :=
  ⟨true,  14, true,  28, 0x001fc0fc#32, 0x10000000#32, 0x02200400#32, 0x00080004#32, 0xf7fff002#32, 0xff71e043#32, 0x29270cb5#32, 0xfa85ba56#32⟩
def snaf9_5_b17pos : Snaf9Sched :=
  ⟨true,  17, true,  31, 0x00fe07e0#32, 0x80000000#32, 0x10ffe000#32, 0x00400020#32, 0xbfff8004#32, 0xf3e0066f#32, 0x47e0d667#32, 0x181cf0cf#32⟩
def snaf9_6 : Snaf9Sched :=
  ⟨false, 12, false, 26, 0xfff8103f#32, 0xfc000000#32, 0x00880100#32, 0xfffe0001#32, 0x81fffc00#32, 0xf3a78a0e#32, 0xc23f4b89#32, 0x785947cf#32⟩
def snaf9_7 : Snaf9Sched :=
  ⟨false, 14, false, 28, 0xffe040fc#32, 0x10000000#32, 0xfe200400#32, 0xfff80004#32, 0xf8000ffe#32, 0xafdb5212#32, 0xc7f3df44#32, 0x7272e495#32⟩

/-- List of all 8 `sum_NAF = 9` schedules. -/
def allSnaf9Scheds : List Snaf9Sched :=
  [snaf9_0, snaf9_1, snaf9_2, snaf9_3, snaf9_4, snaf9_5_b17pos, snaf9_6, snaf9_7]

/-- All 8/8 `sum_NAF = 9` (`1, 3, 2, 3`) schedules satisfy exact `m = (b + 14) % 32`
resonance, exact `σ₀` modular preimages, exact minimum NAF weights `(1, 3, 2, 3)`, and
strictly beat `42R`'s `sum_NAF = 10` (`9 < 10`). -/
theorem all_8_snaf9_schedules_valid :
    allSnaf9Scheds.length = 8 ∧
    validSnaf9Sched snaf9_0 = true ∧
    validSnaf9Sched snaf9_1 = true ∧
    validSnaf9Sched snaf9_2 = true ∧
    validSnaf9Sched snaf9_3 = true ∧
    validSnaf9Sched snaf9_4 = true ∧
    validSnaf9Sched snaf9_5_b17pos = true ∧
    validSnaf9Sched snaf9_6 = true ∧
    validSnaf9Sched snaf9_7 = true := by
  decide

/-- The `b = 17, s = +1, m = 31` breakthrough schedule flips the sign of `41R`'s kernel,
keeps `dw14 = 0x80000000#32` (exact 8-image uniform `Δσ₁` from Group 3), and has
`sum_NAF = 9 < 10 < 16`. -/
theorem snaf9_b17pos_couples_group3 :
    snaf9_5_b17pos.d_in = -(kickInput true 17 false) ∧
    snaf9_5_b17pos.m = (17 + 14) % 32 ∧
    snaf9_5_b17pos.dw14 = 0x80000000#32 ∧
    (∀ x : W32, sigma1 (x + snaf9_5_b17pos.dw14) - sigma1 x ∈ deltaSigma1MsbSet) ∧
    9 < 10 ∧ 10 < 16 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro x
  exact delta_sigma1_msb_exact_8_images x

-- ============================================================================
-- Section 5 (Group 5): Exact Last-5-Round Rigidity Theorem (Universal)
-- ============================================================================

private theorem w32_add_right_cancel {a b c : W32} (h : a + c = b + c) : a = b := by
  have h' := congrArg (fun z => z - c) h
  simpa only [BitVec.add_sub_cancel] using h'

private theorem w32_add_left_cancel {a b c : W32} (h : c + a = c + b) : a = b := by
  rw [BitVec.add_comm c a, BitVec.add_comm c b] at h
  exact w32_add_right_cancel h

private theorem w32_rearr (u v w : W32) : u + v + w = (u + w) + v := by
  rw [BitVec.add_assoc, BitVec.add_comm v w, ← BitVec.add_assoc]

private theorem w32_sub_eq_neg_sub {x y a b : W32} (h : x + a = y + b) :
    x - y = -(a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt; have ha := a.isLt; have hb := b.isLt
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_neg] at h' ⊢
  omega

private theorem w32_sub_eq_add_sub {d1 d2 t1 t2 : W32} (h : t1 = t2) :
    d1 - d2 = (d1 + t1) - (d2 + t2) := by
  subst h
  apply BitVec.eq_of_toNat_eq
  have hd1 := d1.isLt; have hd2 := d2.isLt; have ht := t1.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

private theorem w32_eq_of_sub_eq_zero {x y : W32} (h : x - y = 0#32) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h'
  omega

private theorem w32_eq_of_sub_eq_neg_sub {x y a b : W32} (h : x - y = -(a - b)) (hxy : x = y) :
    a = b := by
  subst hxy
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have ha := a.isLt; have hb := b.isLt
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub, BitVec.toNat_neg] at h'
  omega

/-- Exact 1-round backward inversion lemma for FIPS 180-4 SHA-256:
if `sha256Round st kr wk = sha256Round st' kr wk'`, then `a, b, c, d, e, f, g` all agree
and `st.h - st'.h = -(wk - wk')`. -/
theorem sha256Round_back1 {st st' : State8} {kr wk wk' : W32}
    (h : sha256Round st kr wk = sha256Round st' kr wk') :
    st.a = st'.a ∧ st.b = st'.b ∧ st.c = st'.c ∧ st.d = st'.d ∧
    st.e = st'.e ∧ st.f = st'.f ∧ st.g = st'.g ∧
    st.h - st'.h = -(wk - wk') := by
  simp only [sha256Round, State8.mk.injEq] at h
  rcases h with ⟨hnewA, ha, hb, hc, hnewE, he, hf, hg⟩
  rw [ha, hb, hc] at hnewA
  have ht1 := w32_add_right_cancel hnewA
  have hd : st.d = st'.d := by
    rw [ht1] at hnewE
    exact w32_add_right_cancel hnewE
  rw [he, hf, hg] at ht1
  have hhw : st.h + wk = st'.h + wk' := by
    rw [w32_rearr _ kr wk, w32_rearr _ kr wk'] at ht1
    have ht1' := w32_add_right_cancel ht1
    rw [BitVec.add_assoc st.h, BitVec.add_assoc st'.h,
        w32_rearr st.h _ wk, w32_rearr st'.h _ wk'] at ht1'
    exact w32_add_right_cancel ht1'
  exact ⟨ha, hb, hc, hd, he, hf, hg, w32_sub_eq_neg_sub hhw⟩

/-- Helper: one backward round when `a, b, c, a_new` already match gives `d = d'` and
`t1 = t1'`. -/
private theorem round_d_eq_of_abce {s s' : State8} {k w w' : W32}
    (ha : s.a = s'.a) (hb : s.b = s'.b) (hc : s.c = s'.c)
    (hna : (sha256Round s k w).a = (sha256Round s' k w').a)
    (hne : (sha256Round s k w).e = (sha256Round s' k w').e) :
    s.d = s'.d := by
  unfold sha256Round at hna hne
  dsimp only at hna hne
  rw [ha, hb, hc] at hna
  have ht1 := w32_add_right_cancel hna
  rw [ht1] at hne
  exact w32_add_right_cancel hne

/-- Helper: one backward round when `a, b, c, a_new` match gives
`d - d' = e_new - e_new'`. -/
private theorem round_d_diff_eq_newe_diff {s s' : State8} {k w w' : W32}
    (ha : s.a = s'.a) (hb : s.b = s'.b) (hc : s.c = s'.c)
    (hna : (sha256Round s k w).a = (sha256Round s' k w').a) :
    s.d - s'.d = (sha256Round s k w).e - (sha256Round s' k w').e := by
  unfold sha256Round at hna ⊢
  dsimp only at hna ⊢
  rw [ha, hb, hc] at hna
  exact w32_sub_eq_add_sub (w32_add_right_cancel hna)

/-- Exact Last-5-Round Rigidity Theorem (universal over ALL pairs of SHA-256 states,
ALL round constants `k0..k4`, and ALL message words `w0..w4, w0'..w4'`):
if the 5-round outputs coincide (`s5 = s5'`), then:
- `ΔA[R-7..R] = 0` (`s5.a, s4.a, s3.a, s2.a, s1.a, st.a, st.b, st.c` all agree),
- `ΔE[R-3..R] = 0` (`s5.e, s4.e, s3.e, s2.e` all agree), and
- `ΔA[R-8] = ΔE[R-4] = -(W[R-1] - W'[R-1])` (`st.d - st'.d = s1.e - s1'.e = -(w4 - w4')`). -/
theorem h121_last_5_round_rigidity (st st' : State8)
    (k0 k1 k2 k3 k4 w0 w1 w2 w3 w4 w0' w1' w2' w3' w4' : W32)
    (hCol :
      let s1  := sha256Round st  k0 w0;  let s1' := sha256Round st' k0 w0'
      let s2  := sha256Round s1  k1 w1;  let s2' := sha256Round s1' k1 w1'
      let s3  := sha256Round s2  k2 w2;  let s3' := sha256Round s2' k2 w2'
      let s4  := sha256Round s3  k3 w3;  let s4' := sha256Round s3' k3 w3'
      let s5  := sha256Round s4  k4 w4;  let s5' := sha256Round s4' k4 w4'
      s5 = s5') :
    let s1  := sha256Round st  k0 w0;  let s1' := sha256Round st' k0 w0'
    let s2  := sha256Round s1  k1 w1;  let s2' := sha256Round s1' k1 w1'
    let s3  := sha256Round s2  k2 w2;  let s3' := sha256Round s2' k2 w2'
    let s4  := sha256Round s3  k3 w3;  let s4' := sha256Round s3' k3 w3'
    let s5  := sha256Round s4  k4 w4;  let s5' := sha256Round s4' k4 w4'
    (s5.a = s5'.a ∧ s4.a = s4'.a ∧ s3.a = s3'.a ∧ s2.a = s2'.a ∧
     s1.a = s1'.a ∧ st.a = st'.a ∧ st.b = st'.b ∧ st.c = st'.c) ∧
    (s5.e = s5'.e ∧ s4.e = s4'.e ∧ s3.e = s3'.e ∧ s2.e = s2'.e) ∧
    (st.d - st'.d = -(w4 - w4') ∧ s1.e - s1'.e = -(w4 - w4') ∧
     st.d - st'.d = s1.e - s1'.e) := by
  intro s1 s1' s2 s2' s3 s3' s4 s4' s5 s5'
  obtain ⟨hs4a, hs4b, hs4c, hs4d, hs4e, hs4f, hs4g, hs4h⟩ := sha256Round_back1 hCol
  have hs5a : s5.a = s5'.a := congrArg State8.a hCol
  have hs5e : s5.e = s5'.e := congrArg State8.e hCol
  have hs3a : s3.a = s3'.a := hs4b
  have hs2a : s2.a = s2'.a := hs4c
  have hs1a : s1.a = s1'.a := hs4d
  have hs3e : s3.e = s3'.e := hs4f
  have hs2e : s2.e = s2'.e := hs4g
  have hs1e_diff : s1.e - s1'.e = -(w4 - w4') := hs4h
  have hsta : st.a = st'.a := round_d_eq_of_abce hs3a hs2a hs1a hs4a hs4e
  have hstb : st.b = st'.b := round_d_eq_of_abce hs2a hs1a hsta hs3a hs3e
  have hstc : st.c = st'.c := round_d_eq_of_abce hs1a hsta hstb hs2a hs2e
  have hstd_eq : st.d - st'.d = s1.e - s1'.e := round_d_diff_eq_newe_diff hsta hstb hstc hs1a
  have hstd_diff : st.d - st'.d = -(w4 - w4') := hstd_eq.trans hs1e_diff
  exact ⟨⟨hs5a, hs4a, hs3a, hs2a, hs1a, hsta, hstb, hstc⟩,
         ⟨hs5e, hs4e, hs3e, hs2e⟩,
         ⟨hstd_diff, hs1e_diff, hstd_eq⟩⟩

/-- Corollary: a nonzero final-round message difference `w4 ≠ w4'` in a 5-round collision
forces BOTH `ΔA[R-8] ≠ 0` and `ΔE[R-4] ≠ 0`. -/
theorem h121_rigidity_final_word_nonzero (st st' : State8)
    (k0 k1 k2 k3 k4 w0 w1 w2 w3 w4 w0' w1' w2' w3' w4' : W32)
    (hCol :
      sha256Round (sha256Round (sha256Round (sha256Round (sha256Round st k0 w0) k1 w1) k2 w2) k3 w3) k4 w4 =
      sha256Round (sha256Round (sha256Round (sha256Round (sha256Round st' k0 w0') k1 w1') k2 w2') k3 w3') k4 w4')
    (hw4 : w4 ≠ w4') :
    st.d ≠ st'.d ∧ (sha256Round st k0 w0).e ≠ (sha256Round st' k0 w0').e := by
  have hr := h121_last_5_round_rigidity st st' k0 k1 k2 k3 k4 w0 w1 w2 w3 w4 w0' w1' w2' w3' w4' hCol
  exact ⟨fun hd => hw4 (w32_eq_of_sub_eq_neg_sub hr.2.2.1 hd),
         fun he => hw4 (w32_eq_of_sub_eq_neg_sub hr.2.2.2.1 he)⟩

private theorem round_state_eq_of_back1 {s s' : State8} {k w w' : W32}
    (h : sha256Round s k w = sha256Round s' k w') (hw : w = w') : s = s' := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := sha256Round_back1 h
  subst hw
  have hheq : s.h = s'.h := by
    rw [BitVec.sub_self, BitVec.neg_zero] at hh
    exact w32_eq_of_sub_eq_zero hh
  cases s; cases s'; dsimp only at ha hb hc hd he hf hg hheq
  subst ha; subst hb; subst hc; subst hd; subst he; subst hf; subst hg; subst hheq; rfl

private theorem round_word_eq_of_h_eq {s s' : State8} {k w w' : W32}
    (h : sha256Round s k w = sha256Round s' k w') (hh : s.h = s'.h) : w = w' :=
  w32_eq_of_sub_eq_neg_sub (sha256Round_back1 h).2.2.2.2.2.2.2 hh

/-- Corollary: if `st = st'` entering the last 5 rounds and the outputs collide, then
all 5 final message words must agree (`w4 = w4'`, ..., `w0 = w0'`). -/
theorem h121_no_last5_collision_from_equal_state (st : State8)
    (k0 k1 k2 k3 k4 w0 w1 w2 w3 w4 w0' w1' w2' w3' w4' : W32)
    (hCol :
      sha256Round (sha256Round (sha256Round (sha256Round (sha256Round st k0 w0) k1 w1) k2 w2) k3 w3) k4 w4 =
      sha256Round (sha256Round (sha256Round (sha256Round (sha256Round st k0 w0') k1 w1') k2 w2') k3 w3') k4 w4') :
    w4 = w4' ∧ w3 = w3' ∧ w2 = w2' ∧ w1 = w1' ∧ w0 = w0' := by
  have hr := h121_last_5_round_rigidity st st k0 k1 k2 k3 k4 w0 w1 w2 w3 w4 w0' w1' w2' w3' w4' hCol
  have hw4 : w4 = w4' := w32_eq_of_sub_eq_neg_sub hr.2.2.1 rfl
  have hs4 := round_state_eq_of_back1 hCol hw4
  have hw3 : w3 = w3' := round_word_eq_of_h_eq hs4 rfl
  have hs3 := round_state_eq_of_back1 hs4 hw3
  have hw2 : w2 = w2' := round_word_eq_of_h_eq hs3 rfl
  have hs2 := round_state_eq_of_back1 hs3 hw2
  have hw1 : w1 = w1' := round_word_eq_of_h_eq hs2 rfl
  have hs1 := round_state_eq_of_back1 hs2 hw1
  have hw0 : w0 = w0' := round_word_eq_of_h_eq hs1 rfl
  exact ⟨hw4, hw3, hw2, hw1, hw0⟩

-- ============================================================================
-- Section 6 (Group 6): Verified Concrete 43R-44R Base-Core & H121 Soliton Witnesses
-- ============================================================================

/-- A 12-word FUSE base core across rounds `tp..tp+4` with `--with-s1b` coupling. -/
structure FuseBaseCore where
  rounds : Nat
  p      : Nat
  kick   : Nat
  dk     : W32
  xe     : W32
  dw_tn1 : W32
  k_tp1  : W32
  k_tp2  : W32
  a_p3   : W32
  a_p2   : W32
  a_p1   : W32
  a_p0   : W32
  a_m1   : W32
  a_m2   : W32
  e_p2   : W32
  e_p1   : W32
  e_p0   : W32
  e_m1   : W32
  e_m2   : W32
  e_m3   : W32

/-- Pure FIPS 180-4 verification of a 12-word FUSE base core:
checks `xe`, `C5 (X ≠ 0)`, `C4 (ΔMaj = -dk, ΔCh = 0)`, `C3 (ΔMaj = 0, ΔCh = dk, a_m2 link)`,
`C2 (ΔT2 = 0)`, full `sha256Round` transitions at both `tp+1` and `tp+2` on BOTH message
trails `(M1, M2)`, exact `S1_A` (`Δσ₀(W[tp+2]) = -ΔW[tp+1]`), and exact `S1_B`
(`Δσ₁(W[tp+1]) = -ΔW[tn-1]`). -/
def verifyFuseBaseCore (c : FuseBaseCore) : Bool :=
  let a2_p3 := c.a_p3 + c.dk
  let X := (Sigma0 c.a_p3 + maj c.a_p3 c.a_p2 c.a_p1) -
           (Sigma0 a2_p3 + maj a2_p3 c.a_p2 c.a_p1)
  let a2_p0 := c.a_p0 - X
  let e2_p0 := c.e_p0 + X
  let t2_p2 := Sigma0 c.a_p1 + maj c.a_p1 c.a_p0 c.a_m1
  let t1_p2 := c.a_p2 - t2_p2
  let rhs_p2 := c.e_m2 + Sigma1 c.e_p1 + ch c.e_p1 c.e_p0 c.e_m1 + c.k_tp2
  let w1_p2 := t1_p2 - rhs_p2
  let w2_p2 := w1_p2 + c.dk
  let t2_1_c2 := Sigma0 c.a_p0 + maj c.a_p0 c.a_m1 c.a_m2
  let t2_2_c2 := Sigma0 a2_p0 + maj a2_p0 c.a_m1 c.a_m2
  let sc1 := Sigma1 c.e_p0 + ch c.e_p0 c.e_m1 c.e_m2
  let sc2 := Sigma1 e2_p0 + ch e2_p0 c.e_m1 c.e_m2
  let neg_dw_p1 := sc1 - sc2
  let t1_p1 := c.a_p1 - t2_1_c2
  let rhs_p1 := c.e_m3 + sc1 + c.k_tp1
  let w1_p1 := t1_p1 - rhs_p1
  let w2_p1 := w1_p1 + neg_dw_p1
  let a_m3 := c.e_p1 - t1_p1
  let st1_p1 : State8 := ⟨c.a_p0, c.a_m1, c.a_m2, a_m3, c.e_p0, c.e_m1, c.e_m2, c.e_m3⟩
  let st2_p1 : State8 := ⟨a2_p0,  c.a_m1, c.a_m2, a_m3, e2_p0,  c.e_m1, c.e_m2, c.e_m3⟩
  let o1_p1 := sha256Round st1_p1 c.k_tp1 w1_p1
  let o2_p1 := sha256Round st2_p1 c.k_tp1 w2_p1
  let st1_p2 : State8 := ⟨c.a_p1, c.a_p0, c.a_m1, c.a_m2, c.e_p1, c.e_p0, c.e_m1, c.e_m2⟩
  let st2_p2 : State8 := ⟨c.a_p1, a2_p0,  c.a_m1, c.a_m2, c.e_p1, e2_p0,  c.e_m1, c.e_m2⟩
  let o1_p2 := sha256Round st1_p2 c.k_tp2 w1_p2
  let o2_p2 := sha256Round st2_p2 c.k_tp2 w2_p2
  ((c.a_p3 ^^^ a2_p3) == c.xe) &&
  (X != 0#32) &&
  ((maj c.a_p2 c.a_p1 c.a_p0 - maj c.a_p2 c.a_p1 a2_p0) == -c.dk) &&
  (ch c.e_p2 c.e_p1 c.e_p0 == ch c.e_p2 c.e_p1 e2_p0) &&
  (maj c.a_p1 c.a_p0 c.a_m1 == maj c.a_p1 a2_p0 c.a_m1) &&
  ((ch c.e_p1 c.e_p0 c.e_m1 - ch c.e_p1 e2_p0 c.e_m1) == c.dk) &&
  (c.a_m2 == c.e_p2 - t1_p2) &&
  (t2_1_c2 == t2_2_c2) &&
  (o1_p1.a == c.a_p1) && (o2_p1.a == c.a_p1) &&
  (o1_p1.e == c.e_p1) && (o2_p1.e == c.e_p1) &&
  (o1_p2.a == c.a_p2) && (o2_p2.a == c.a_p2) &&
  (o1_p2.e == c.e_p2) && (o2_p2.e == c.e_p2) &&
  ((sigma0 w1_p2 - sigma0 w2_p2) == neg_dw_p1) &&
  ((sigma1 w1_p1 - sigma1 w2_p1) == -c.dw_tn1)

/-- `43R_b17pos_m31_snaf9` verified `--with-s1b` base core (`tp=17, K=28, p=6`). -/
def core_43r_b17pos_m31_snaf9 : FuseBaseCore :=
  ⟨43, 6, 28, 0xff01f820#32, 0x01060860#32, 0x10ffe000#32, 0x0fc19dc6#32, 0x240ca1cc#32,
   0x5b1b89bb#32, 0xa9dae84b#32, 0x38d5d1a8#32, 0xfbf718e7#32, 0xb8d591a8#32, 0xe3233a38#32,
   0xfff67eb4#32, 0x051ef9e9#32, 0xca1cbf75#32, 0xe8cc8bd7#32, 0xb7e1be0a#32, 0x40e04688#32⟩

/-- `44R_b17pos_m31_snaf9` verified `--with-s1b` base core (`tp=18, K=29, p=7`). -/
def core_44r_b17pos_m31_snaf9 : FuseBaseCore :=
  ⟨44, 7, 29, 0xff01f820#32, 0x01060860#32, 0x10ffe000#32, 0x240ca1cc#32, 0x2de92c6f#32,
   0x07fb69a4#32, 0xf9b3a4b1#32, 0xfa91ac92#32, 0x5e60bf09#32, 0xeab02c92#32, 0x472edc21#32,
   0xa9afdffd#32, 0x05126921#32, 0xc2b37139#32, 0x46fe707e#32, 0x0e52c974#32, 0x30b3f61f#32⟩

/-- `43r_fuse30_b5_top_s1b` verified `--with-s1b` base core (`tp=17, K=28, p=6`). -/
def core_43r_fuse30_b5_top_s1b : FuseBaseCore :=
  ⟨43, 6, 28, 0x7e000fe0#32, 0x86001060#32, 0x7fffc400#32, 0x0fc19dc6#32, 0x240ca1cc#32,
   0x9c20ea5c#32, 0xe03dd13f#32, 0x7e1da0c8#32, 0x99f83c36#32, 0x6e1da1da#32, 0x0d1e63a4#32,
   0xfff6dae2#32, 0x9a013077#32, 0x7838f0a0#32, 0x56bd2fe0#32, 0x13341f5e#32, 0xd5b2c125#32⟩

/-- `43R_H121_ROT11-` `zc0` verified `--with-s1b` base core (`tp=17, K=28, p=6`). -/
def core_43r_h121_rot11m_zc0 : FuseBaseCore :=
  ⟨43, 6, 28, 0x0fc0fff8#32, 0x30430008#32, 0x1ffc0002#32, 0x0fc19dc6#32, 0x240ca1cc#32,
   0x9c659859#32, 0x2f93825e#32, 0x585a8366#32, 0xdc023871#32, 0x505a9346#32, 0x03f0fb53#32,
   0xf3ffeedf#32, 0xf9c151b8#32, 0x00ffabee#32, 0x1706231e#32, 0x88e46c9a#32, 0x37d93420#32⟩

/-- Pure-kernel FIPS 180-4 verification of `43R_b17pos_m31_snaf9` (`C1..C5 + S1_A + S1_B`). -/
theorem core_43r_b17pos_m31_snaf9_valid : verifyFuseBaseCore core_43r_b17pos_m31_snaf9 = true := by
  decide

/-- Pure-kernel FIPS 180-4 verification of `44R_b17pos_m31_snaf9` (`C1..C5 + S1_A + S1_B`). -/
theorem core_44r_b17pos_m31_snaf9_valid : verifyFuseBaseCore core_44r_b17pos_m31_snaf9 = true := by
  decide

/-- Pure-kernel FIPS 180-4 verification of `43r_fuse30_b5_top_s1b` (`C1..C5 + S1_A + S1_B`). -/
theorem core_43r_fuse30_b5_top_s1b_valid : verifyFuseBaseCore core_43r_fuse30_b5_top_s1b = true := by
  decide

/-- Pure-kernel FIPS 180-4 verification of `43R_H121_ROT11-` `zc0` (`C1..C5 + S1_A + S1_B`). -/
theorem core_43r_h121_rot11m_zc0_valid : verifyFuseBaseCore core_43r_h121_rot11m_zc0 = true := by
  decide

/-- Pure-kernel verification of the `43R_H121_ROT11-` `ΔΣ₁(E) + ΔCh = 0` soliton
at `DK = 0x0fc0fff8#32`, `xE = 0x30430008#32`. -/
theorem h121_rot11m_soliton_valid :
    let dk : W32 := 0x0fc0fff8#32
    let xe : W32 := 0x30430008#32
    let e  : W32 := 0x5f51b62e#32
    let f  : W32 := 0x93baf4e1#32
    let g  : W32 := 0x17d5bc2d#32
    let e2 := e + dk
    (e ^^^ e2 = xe) ∧
    ((Sigma1 e - Sigma1 e2) + (ch e f g - ch e2 f g) = 0#32) := by
  decide

/-- The 8 super-multiplicity `dW[13]` branches of `43R_H121_ROT11-` (`b = 4`,
`dW[14] = 0x00000010#32`, `σ₀(2^4) = 0x20040002#32`). -/
def h121Rot11mDw13List : List W32 :=
  [ 0x1ffc0002#32, 0x1ffbfffe#32, 0xdffbfffe#32, 0xdffc0002#32,
    0xe003fffe#32, 0xe0040002#32, 0x20040002#32, 0x2003fffe#32 ]

/-- All 8 `43R_H121_ROT11-` `dW[13]` values are pairwise distinct and exact zero-carry
images `(y ^^^ σ₀(2^4)) - y` supported on bits `{29, 18, 1}`. -/
theorem h121_rot11m_eight_dw13_distinct :
    sigma0 0x00000010#32 = 0x20040002#32 ∧
    h121Rot11mDw13List.length = 8 ∧
    h121Rot11mDw13List.Nodup ∧
    h121Rot11mDw13List.all (fun d =>
      [false, true].any (fun b29 =>
      [false, true].any (fun b18 =>
      [false, true].any (fun b1 =>
        let y : W32 :=
          (if b29 then BitVec.twoPow 32 29 else 0#32) |||
          (if b18 then BitVec.twoPow 32 18 else 0#32) |||
          (if b1  then BitVec.twoPow 32 1  else 0#32)
        ((y ^^^ 0x20040002#32) - y) == d)))) = true := by
  decide

-- ============================================================================
-- Axiom report (one line per public theorem, exact source order)
-- ============================================================================

#print axioms sigma0_left_inv
#print axioms sigma0_right_inv
#print axioms sigma1_left_inv
#print axioms sigma1_right_inv
#print axioms sigma0_injective
#print axioms sigma0_surjective
#print axioms sigma1_injective
#print axioms sigma1_surjective
#print axioms sigma0_bijective
#print axioms sigma1_bijective
#print axioms wNext_eq_w15
#print axioms wNext_eq_w16
#print axioms single_kick_qt15_impossible
#print axioms qt15_forces_km1_nonzero
#print axioms qt16_unconditionally_impossible
#print axioms qt15_destroys_quiet_middle
#print axioms double_kick_km1_qt15_impossible
#print axioms net_dof_eq_nine_sub_p
#print axioms net_dof_bits_eq
#print axioms net_dof_independent_of_K
#print axioms direct_shift_active_rounds_constant
#print axioms direct_shift_cliff_values
#print axioms net_dof_cliff_iff
#print axioms small_p_bypass_keeps_128b
#print axioms add_msb_eq_xor
#print axioms sigma1_xor_linear
#print axioms sigma1_msb_const
#print axioms sigma1_add_msb_xor
#print axioms delta_sigma1_msb_eq_deltaOfBits
#print axioms delta_sigma1_msb_exact_8_images
#print axioms delta_sigma1_msb_set_nodup_len
#print axioms delta_sigma1_msb_basis_vectors
#print axioms sigma1_msb_proj_formula
#print axioms delta_sigma1_msb_proj_surjective
#print axioms delta_sigma1_msb_surjective_on_8
#print axioms deltaOfBits_injective
#print axioms delta_sigma1_msb_exact_uniform_8
#print axioms all_8_snaf9_schedules_valid
#print axioms snaf9_b17pos_couples_group3
#print axioms sha256Round_back1
#print axioms h121_last_5_round_rigidity
#print axioms h121_rigidity_final_word_nonzero
#print axioms h121_no_last5_collision_from_equal_state
#print axioms core_43r_b17pos_m31_snaf9_valid
#print axioms core_44r_b17pos_m31_snaf9_valid
#print axioms core_43r_fuse30_b5_top_s1b_valid
#print axioms core_43r_h121_rot11m_zc0_valid
#print axioms h121_rot11m_soliton_valid
#print axioms h121_rot11m_eight_dw13_distinct

end Sha256Fuse43To46SfsResonanceAndDofProofs
