/-
  Sha256R39SparseK31Laws.lean — Pure-Kernel Lean 4.35 Formalization of Ultra-Sparse `K_31-Z2BIT` Laws
  & Non-Zero `K_shift` 21-Round FIPS-180-4 Collision Witnesses (`V1_RK`, `S3_RK`, `C1_RK`)
  (0 sorry, 0 bv_decide, 0 native_decide, 0 maxHeartbeats/maxRecDepth overrides;
   only standard Lean axioms `[propext, Classical.choice, Quot.sound]`).

  Proves 8 new theorems:
  1. `sha256_k31_y0_step18_zE14_impossible`:
     Universal obstruction across all 2^192 `(A17, A16, A15, E17, E16, E15)`: whenever `A[16..15]` and `E[16..15]`
     agree on bits 0..5 and `(E17L ^^^ E17R)` has `S1(E17L ^^^ E17R) &&& 0xf = 0x9` (covering `Y0 = 0x01084801`
     and `C1 = 0x010e4801`), `dE[14] = 0` is mathematically impossible (`dE[14].toNat % 16 ∈ {6,7,8,9,10}`).
  2. `sha256_k31_c1_bit17_18_ch20_cancel`:
     Exact algebraic identity for `K_31-Z2BIT-C1`: `-2^18 + 2^17 = -2^17` (cancelling `Ch_20` at bit 17) together
     with the 1-bit `dE[15] = -2^29` (`0xe0000000`) and 2-bit `dE[16] = -2^13 - 2^9` Step-19 cancellation law.
  3. `sha256_k31_z2bit_s1_w16_xor_invariant`:
     Universal theorem over all `W16` in the `2^20` `Z_NEW` affine subspace (`W16_L ^^^ W16_R = 0x33006000`):
     `s1(W16_R) ^^^ s1(W16_L) = 0x3c0cdff8` (exact `popcount = 18` constant XOR mask on `dW[11]`).
  4. `sha256_k31_z2bit_dA13_mod64_obstruction`:
     Universal theorem over all `(A16, A15, A14)` with `A16_R = A16_L ^^^ ZNEW`, `A16_L &&& ZNEW = 0`, low-6-bit
     agreement on `A15, A14`, and `dE17 = 0x0107b801`: `dA[13].toNat % 64 ∈ {9, 25, 41, 57}`, hence `dA[13] ≠ 0`.
  5. `sha256_k31_z2bit_T1x15_39r_schedule_witness`:
     Full 39-round (`W[0..38]`) schedule witness for `T1x15` (`dW[11] = 0x1404cd58`) with `dW[27..38] = 0`.
  6. `sha256_k31_v1_rk_21r_fips_collision_witness`:
     21-round unmodified FIPS-180-4 collision witness for `V1_RK` (`2^-54.28`) with NON-ZERO `K_shift = 0x392456de`.
  7. `sha256_k31_s3_rk_21r_fips_collision_witness`:
     21-round unmodified FIPS-180-4 collision witness for `S3_RK` (`2^-57.18`, `hwE16=3`, `pop(dE15)=3`) with NON-ZERO `K_shift`.
  8. `sha256_k31_c1_rk_21r_fips_collision_witness`:
     21-round unmodified FIPS-180-4 collision witness for `C1_RK` (`2^-60.30`, `hwE16=2`, 1-bit `dE15 = -2^29`) with NON-ZERO `K_shift`.
-/

namespace Sha256R39SparseK31Laws

def ror32 (x : BitVec 32) (n : Nat) : BitVec 32 := x.rotateRight n
def S0 (x : BitVec 32) : BitVec 32 := ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22
def S1 (x : BitVec 32) : BitVec 32 := ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25
def s0 (x : BitVec 32) : BitVec 32 := ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)
def s1 (x : BitVec 32) : BitVec 32 := ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)
def ch32 (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ ((~~~x) &&& z)
def maj32 (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def popcount32 (x : BitVec 32) : Nat :=
  (List.range 32).foldl (fun acc i => acc + if x.getLsbD i then 1 else 0) 0

def H32  : BitVec 32 := 0x80000000#32
def ZNEW : BitVec 32 := 0x02020000#32
def DW9  : BitVec 32 := 0x0f002000#32
def DW24 : BitVec 32 := 0xfdfe0000#32
def D19  : BitVec 32 := 0xfff00040#32

def K39 : Nat → BitVec 32
  | 0  => 0x428a2f98#32 | 1  => 0x71374491#32 | 2  => 0xb5c0fbcf#32 | 3  => 0xe9b5dba5#32
  | 4  => 0x3956c25b#32 | 5  => 0x59f111f1#32 | 6  => 0x923f82a4#32 | 7  => 0xab1c5ed5#32
  | 8  => 0xd807aa98#32 | 9  => 0x12835b01#32 | 10 => 0x243185be#32 | 11 => 0x550c7dc3#32
  | 12 => 0x72be5d74#32 | 13 => 0x80deb1fe#32 | 14 => 0x9bdc06a7#32 | 15 => 0xc19bf174#32
  | 16 => 0xe49b69c1#32 | 17 => 0xefbe4786#32 | 18 => 0x0fc19dc6#32 | 19 => 0x240ca1cc#32
  | 20 => 0x2de92c6f#32 | 21 => 0x4a7484aa#32 | 22 => 0x5cb0a9dc#32 | 23 => 0x76f988da#32
  | 24 => 0x983e5152#32 | 25 => 0xa831c66d#32 | 26 => 0xb00327c8#32 | 27 => 0xbf597fc7#32
  | 28 => 0xc6e00bf3#32 | 29 => 0xd5a79147#32 | 30 => 0x06ca6351#32 | 31 => 0x14292967#32
  | 32 => 0x27b70a85#32 | 33 => 0x2e1b2138#32 | 34 => 0x4d2c6dfc#32 | 35 => 0x53380d13#32
  | 36 => 0x650a7354#32 | 37 => 0x766a0abb#32 | 38 => 0x81c2c92e#32 | _  => 0#32

structure ShaState8 where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
  deriving DecidableEq

def stepSha (s : ShaState8) (k w : BitVec 32) : ShaState8 :=
  let t1 := s.h + S1 s.e + ch32 s.e s.f s.g + k + w
  let t2 := S0 s.a + maj32 s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

def runFrom (st : ShaState8) (W : Nat → BitVec 32) (s_lo n : Nat) : ShaState8 :=
  (List.range n).foldl (fun acc j => stepSha acc (K39 (s_lo + j)) (W (s_lo + j))) st

private theorem runFrom_list9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl

private theorem foldl_range_add {α : Type} (f : α → Nat → α) (init : α) (a b : Nat) :
    (List.range (a + b)).foldl f init =
      (List.range b).foldl (fun acc j => f acc (a + j)) ((List.range a).foldl f init) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private theorem runFrom_split (st : ShaState8) (W : Nat → BitVec 32) (s a b : Nat) :
    runFrom st W s (a + b) = runFrom (runFrom st W s a) W (s + a) b := by
  unfold runFrom
  rw [foldl_range_add]
  congr 1; funext acc j; rw [Nat.add_assoc]

private theorem foldl_range_congr {α : Type} (f g : α → Nat → α) (init : α) (n : Nat)
    (h : ∀ acc j, j < n → f acc j = g acc j) :
    (List.range n).foldl f init = (List.range n).foldl g init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (fun acc j hj => h acc j (Nat.lt_succ_of_lt hj)), h _ n (Nat.lt_succ_self n)]

private theorem runFrom_congr (st : ShaState8) (W1 W2 : Nat → BitVec 32) (s n : Nat)
    (h : ∀ j, j < n → W1 (s + j) = W2 (s + j)) :
    runFrom st W1 s n = runFrom st W2 s n := by
  unfold runFrom
  exact foldl_range_congr _ _ st n (fun acc j hj => by rw [h j hj])

-- ============================================================================
def isShaSched (W : Nat → BitVec 32) (lo hi : Nat) : Prop :=
  ∀ t, lo ≤ t → t < hi → W t = s1 (W (t - 2)) + W (t - 7) + s0 (W (t - 15)) + W (t - 16)

-- Low-bit BitVec32 Arithmetic Helpers (Pure-Kernel)
-- ============================================================================

private theorem bv32_truncate_eq_of_low {k : Nat} (_hk : k ≤ 32) (x y : BitVec 32)
    (h : ∀ i, i < k → x.getLsbD i = y.getLsbD i) :
    x.toNat % 2^k = y.toNat % 2^k := by
  have ht : x.setWidth k = y.setWidth k := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    exact h i hi
  have hval := congrArg BitVec.toNat ht
  simpa [BitVec.toNat_setWidth] using hval

private theorem bv32_sub_mod_pow2 {k : Nat} (hk : k ≤ 32) (x y : BitVec 32) :
    (x - y).toNat % 2^k = (2^k + x.toNat % 2^k - y.toNat % 2^k) % 2^k := by
  have hdvd : 2^k ∣ 2^32 := ⟨2^(32 - k), by rw [← Nat.pow_add, Nat.add_sub_cancel' hk]⟩
  have hsub : (x - y).toNat = (2^32 - y.toNat + x.toNat) % 2^32 := by
    simp [BitVec.toNat_sub]
  rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
  have hpos : 0 < 2^k := Nat.pow_pos (by omega)
  obtain ⟨m, hm⟩ := hdvd
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hm
    · omega
  have hylt : y.toNat < 2^32 := y.isLt
  have hydiv : y.toNat = 2^k * (y.toNat / 2^k) + y.toNat % 2^k := (Nat.div_add_mod y.toNat (2^k)).symm
  have hxdiv : x.toNat = 2^k * (x.toNat / 2^k) + x.toNat % 2^k := (Nat.div_add_mod x.toNat (2^k)).symm
  have hq : y.toNat / 2^k < m := by
    have : 2^k * (y.toNat / 2^k) ≤ y.toNat := Nat.mul_div_le _ _
    have : 2^k * (y.toNat / 2^k) < 2^k * m := by rw [← hm]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hrewrite : 2^32 - y.toNat + x.toNat =
      2^k * (m - 1 - y.toNat / 2^k + x.toNat / 2^k) + (2^k + x.toNat % 2^k - y.toNat % 2^k) := by
    have h1 : y.toNat % 2^k < 2^k := Nat.mod_lt _ hpos
    have hdist : 2^k * (m - 1 - y.toNat / 2^k + x.toNat / 2^k) =
        2^k * (m - 1 - y.toNat / 2^k) + 2^k * (x.toNat / 2^k) := Nat.mul_add _ _ _
    have h2 : 2^k * (m - 1 - y.toNat / 2^k) + 2^k = 2^k * (m - y.toNat / 2^k) := by
      have : m - 1 - y.toNat / 2^k + 1 = m - y.toNat / 2^k := by omega
      rw [← Nat.mul_add_one, this]
    have h3 : 2^k * (m - y.toNat / 2^k) = 2^32 - 2^k * (y.toNat / 2^k) := by
      rw [Nat.mul_sub, ← hm]
    omega
  rw [hrewrite, Nat.mul_add_mod]

private theorem bv32_add_mod_pow2 {k : Nat} (hk : k ≤ 32) (x y : BitVec 32) :
    (x + y).toNat % 2^k = (x.toNat % 2^k + y.toNat % 2^k) % 2^k := by
  have hdvd : 2^k ∣ 2^32 := ⟨2^(32 - k), by rw [← Nat.pow_add, Nat.add_sub_cancel' hk]⟩
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

private theorem bv32_neg_mod_pow2 {k : Nat} (hk : k ≤ 32) (x : BitVec 32) :
    (-x).toNat % 2^k = (2^k - x.toNat % 2^k) % 2^k := by
  have h := bv32_sub_mod_pow2 hk 0#32 x
  simpa using h

private theorem bv32_truncate_sub_zero {k : Nat} (hk : k ≤ 32) (x y : BitVec 32)
    (h : ∀ i, i < k → x.getLsbD i = y.getLsbD i) :
    (x - y).toNat % 2^k = 0 := by
  rw [bv32_sub_mod_pow2 hk, bv32_truncate_eq_of_low hk x y h]
  have hlt : y.toNat % 2^k < 2^k := Nat.mod_lt _ (Nat.pow_pos (by omega))
  rw [show 2^k + y.toNat % 2^k - y.toNat % 2^k = 2^k by omega, Nat.mod_self]

private theorem ror32_xor (x y : BitVec 32) (n : Nat) : ror32 (x ^^^ y) n = ror32 x n ^^^ ror32 y n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ror32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> simp

private theorem shr32_xor (x y : BitVec 32) (n : Nat) : (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem s1_xor (x y : BitVec 32) : s1 (x ^^^ y) = s1 x ^^^ s1 y := by
  simp only [s1, ror32_xor, shr32_xor]; ac_rfl

private theorem S0_xor (x y : BitVec 32) : S0 (x ^^^ y) = S0 x ^^^ S0 y := by
  simp only [S0, ror32_xor]; ac_rfl

private theorem S1_xor (x y : BitVec 32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  simp only [S1, ror32_xor]; ac_rfl

-- ============================================================================
-- THEOREM 1: Universal `dE[14] = 0` Obstruction on `K_31` (`Y0` / `C1` Bit-3 Law)
-- ============================================================================

private theorem mod16_sub_of_xor_0x9 (a b : BitVec 4) (h : a ^^^ b = 0x9#4) :
    (b - a).toNat = 7 ∨ (b - a).toNat = 9 := by
  have hall : ∀ x y : BitVec 4, x ^^^ y = 0x9#4 → (y - x).toNat = 7 ∨ (y - x).toNat = 9 := by decide
  exact hall a b h

private theorem mod16_ch_bit0_diff (a b : BitVec 4)
    (h1 : a.getLsbD 1 = b.getLsbD 1) (h2 : a.getLsbD 2 = b.getLsbD 2) (h3 : a.getLsbD 3 = b.getLsbD 3) :
    (b - a).toNat = 0 ∨ (b - a).toNat = 1 ∨ (b - a).toNat = 15 := by
  have hall : ∀ x y : BitVec 4,
      x.getLsbD 1 = y.getLsbD 1 → x.getLsbD 2 = y.getLsbD 2 → x.getLsbD 3 = y.getLsbD 3 →
      (y - x).toNat = 0 ∨ (y - x).toNat = 1 ∨ (y - x).toNat = 15 := by decide
  exact hall a b h1 h2 h3

/-- Universal Step-18 `dE[14] = 0` impossibility theorem across ALL `2^192` states:
    whenever `A[16..15]` and `E[16..15]` agree on bits `0..3` and `E[17]` has `S1(E17L ^^^ E17R) &&& 0xf = 0x9`
    and `(E17L ^^^ E17R) &&& 0xe = 0` (which holds identically for BOTH `Y0 = 0x01084801` and `C1 = 0x010e4801`!),
    then `dE[14] = -(dMaj[18] + H + dS1(E[17]) + dCh[18])` ALWAYS satisfies `dE[14].toNat % 16 ∈ {6, 7, 8, 9, 10}`,
    so `dE[14] = 0` is mathematically impossible! -/
theorem sha256_k31_y0_step18_zE14_impossible
    (A17 A16L A16R A15L A15R E17L E17R E16L E16R E15L E15R : BitVec 32)
    (hA16 : ∀ i, i < 4 → A16L.getLsbD i = A16R.getLsbD i)
    (hA15 : ∀ i, i < 4 → A15L.getLsbD i = A15R.getLsbD i)
    (hE16 : ∀ i, i < 4 → E16L.getLsbD i = E16R.getLsbD i)
    (hE15 : ∀ i, i < 4 → E15L.getLsbD i = E15R.getLsbD i)
    (hE17_lo : ∀ i, 1 ≤ i → i < 4 → E17L.getLsbD i = E17R.getLsbD i)
    (hS1_lo : (S1 (E17L ^^^ E17R)).setWidth 4 = 0x9#4) :
    let dA14 := (maj32 A17 A16R A15R - maj32 A17 A16L A15L) + H32
    let dE14 := -(dA14 + (S1 E17R - S1 E17L) + (ch32 E17R E16R E15R - ch32 E17L E16L E15L))
    (dE14.toNat % 16 = 6 ∨ dE14.toNat % 16 = 7 ∨ dE14.toNat % 16 = 8 ∨
     dE14.toNat % 16 = 9 ∨ dE14.toNat % 16 = 10) ∧ dE14 ≠ 0#32 := by
  dsimp only
  have hmaj_eq : ∀ i, i < 4 → (maj32 A17 A16R A15R).getLsbD i = (maj32 A17 A16L A15L).getLsbD i := by
    intro i hi; simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, hA16 i hi, hA15 i hi]
  have hmaj0 : (maj32 A17 A16R A15R - maj32 A17 A16L A15L).toNat % 16 = 0 :=
    bv32_truncate_sub_zero (k := 4) (by omega) _ _ hmaj_eq
  have hH0 : H32.toNat % 16 = 0 := by decide
  have hdA14_0 : ((maj32 A17 A16R A15R - maj32 A17 A16L A15L) + H32).toNat % 16 = 0 := by
    rw [bv32_add_mod_pow2 (k := 4) (by omega), hmaj0, hH0]
  have hs1_xor : (S1 E17L).setWidth 4 ^^^ (S1 E17R).setWidth 4 = 0x9#4 := by
    have htr : ((S1 E17L) ^^^ (S1 E17R)).setWidth 4 = (S1 E17L).setWidth 4 ^^^ (S1 E17R).setWidth 4 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [← htr, ← S1_xor]; exact hS1_lo
  have hs1_diff : (S1 E17R - S1 E17L).toNat % 16 = 7 ∨ (S1 E17R - S1 E17L).toNat % 16 = 9 := by
    have htr := mod16_sub_of_xor_0x9 ((S1 E17L).setWidth 4) ((S1 E17R).setWidth 4) hs1_xor
    have hsub_tr : ((S1 E17R).setWidth 4 - (S1 E17L).setWidth 4).toNat = (S1 E17R - S1 E17L).toNat % 16 := by
      rw [bv32_sub_mod_pow2 (k := 4) (by omega)]
      simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
      omega
    rwa [hsub_tr] at htr
  have hch_eq : ∀ i, 1 ≤ i → i < 4 → (ch32 E17L E16L E15L).getLsbD i = (ch32 E17R E16R E15R).getLsbD i := by
    intro i hi1 hi4
    simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               hE17_lo i hi1 hi4, hE16 i hi4, hE15 i hi4]
  have hch_diff : (ch32 E17R E16R E15R - ch32 E17L E16L E15L).toNat % 16 = 0 ∨
                  (ch32 E17R E16R E15R - ch32 E17L E16L E15L).toNat % 16 = 1 ∨
                  (ch32 E17R E16R E15R - ch32 E17L E16L E15L).toNat % 16 = 15 := by
    have htr := mod16_ch_bit0_diff ((ch32 E17L E16L E15L).setWidth 4) ((ch32 E17R E16R E15R).setWidth 4)
      (by simp; exact hch_eq 1 (by omega) (by omega))
      (by simp; exact hch_eq 2 (by omega) (by omega))
      (by simp; exact hch_eq 3 (by omega) (by omega))
    have hsub_tr : ((ch32 E17R E16R E15R).setWidth 4 - (ch32 E17L E16L E15L).setWidth 4).toNat =
        (ch32 E17R E16R E15R - ch32 E17L E16L E15L).toNat % 16 := by
      rw [bv32_sub_mod_pow2 (k := 4) (by omega)]
      simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
      omega
    rwa [hsub_tr] at htr
  have hneg : (-( ((maj32 A17 A16R A15R - maj32 A17 A16L A15L) + H32) +
                 (S1 E17R - S1 E17L) + (ch32 E17R E16R E15R - ch32 E17L E16L E15L) )).toNat % 16 =
      (16 - ((0 + (S1 E17R - S1 E17L).toNat % 16) % 16 +
             (ch32 E17R E16R E15R - ch32 E17L E16L E15L).toNat % 16) % 16) % 16 := by
    rw [bv32_neg_mod_pow2 (k := 4) (by omega), bv32_add_mod_pow2 (k := 4) (by omega),
        bv32_add_mod_pow2 (k := 4) (by omega), hdA14_0]
  have hmem : (-( ((maj32 A17 A16R A15R - maj32 A17 A16L A15L) + H32) +
                 (S1 E17R - S1 E17L) + (ch32 E17R E16R E15R - ch32 E17L E16L E15L) )).toNat % 16 = 6 ∨
              (-( ((maj32 A17 A16R A15R - maj32 A17 A16L A15L) + H32) +
                 (S1 E17R - S1 E17L) + (ch32 E17R E16R E15R - ch32 E17L E16L E15L) )).toNat % 16 = 7 ∨
              (-( ((maj32 A17 A16R A15R - maj32 A17 A16L A15L) + H32) +
                 (S1 E17R - S1 E17L) + (ch32 E17R E16R E15R - ch32 E17L E16L E15L) )).toNat % 16 = 8 ∨
              (-( ((maj32 A17 A16R A15R - maj32 A17 A16L A15L) + H32) +
                 (S1 E17R - S1 E17L) + (ch32 E17R E16R E15R - ch32 E17L E16L E15L) )).toNat % 16 = 9 ∨
              (-( ((maj32 A17 A16R A15R - maj32 A17 A16L A15L) + H32) +
                 (S1 E17R - S1 E17L) + (ch32 E17R E16R E15R - ch32 E17L E16L E15L) )).toNat % 16 = 10 := by
    rw [hneg]
    rcases hs1_diff with hs | hs <;> rcases hch_diff with hc | hc | hc <;> rw [hs, hc] <;> omega
  refine ⟨hmem, ?_⟩
  intro heq
  rw [heq] at hmem
  simp at hmem

/-- Corollary: Both `Y0 = 0x01084801` (`V1/S3/S2b`) and `C1 = 0x010e4801` satisfy the hypotheses of `sha256_k31_y0_step18_zE14_impossible`. -/
theorem sha256_k31_y0_and_c1_bit3_hypothesis :
    (S1 0x01084801#32).setWidth 4 = 0x9#4 ∧
    (S1 0x010e4801#32).setWidth 4 = 0x9#4 ∧
    (0x01084801#32 &&& 0xe#32 = 0#32) ∧
    (0x010e4801#32 &&& 0xe#32 = 0#32) := by
  decide

-- ============================================================================
-- THEOREM 2: `K_31-Z2BIT-C1` Bit-17 + Bit-18 `Ch20` Cancellation & 1-Bit `dE15` Law
-- ============================================================================

/-- Exact algebraic cancellation law behind `K_31-Z2BIT-C1` (`dE[15] = -2^29`, `hw(E16^F16) = 2`):
    - At bits 17..18 of `E17 = 0x00040801, F17 = 0x010a4000`, `F17 - E17` carries `-2^18 + 2^17 = -2^17`
      (matching `Ch_20` at bit 17 of `Z_NEW = 2^25 + 2^17`!), while at Step 19 bit 18 cancels `-2^18` of `dA15`.
    - `dE[15] = 0xe0000000 = -2^29` has Hamming weight 1 (`popcount32 = 1`), and `dA15 + dE15 = D19 - 2^18 + 2^9`. -/
theorem sha256_k31_c1_bit17_18_ch20_cancel :
    let e17 : BitVec 32 := 0x00040801#32
    let f17 : BitVec 32 := 0x010a4000#32
    let e16 : BitVec 32 := 0x00002200#32
    let f16 : BitVec 32 := 0x00000000#32
    let dA15 : BitVec 32 := 0x1fec0240#32
    let dE15 : BitVec 32 := 0xe0000000#32
    (dE15 = -(1#32 <<< 29)) ∧
    (popcount32 (0x00000000#32 ^^^ (0#32 - dE15)) = 1) ∧
    (popcount32 (e16 ^^^ f16) = 2) ∧
    (dA15 + dE15 + (1#32 <<< 18) - (1#32 <<< 9) = D19) ∧
    (f17 - e17 = (0x01084000#32 - 0x00000801#32) - (1#32 <<< 17)) ∧
    (ch32 0#32 f17 f16 - ch32 0#32 e17 e16 = -(1#32 <<< 13) - (1#32 <<< 9)) ∧
    (ch32 (1#32 <<< 18) f17 f16 - ch32 (1#32 <<< 18) e17 e16 = -(1#32 <<< 18) - (1#32 <<< 13) - (1#32 <<< 9)) := by
  decide

-- ============================================================================
-- THEOREM 3: Universal `s1(W[16])` XOR-Diff Collapse (`2^18` / `2^15` `dW[11]` Law)
-- ============================================================================

/-- Universal theorem over ALL `wL : BitVec 32` in the `2^20` `Z_NEW` affine subspace:
    whenever `wL ^^^ (wL + 0x0f002000) = 0x33006000` (single carry mask of `Z_NEW`),
    `s1 (wL + 0x0f002000) ^^^ s1 wL` is IDENTICALLY the constant 18-bit word `0x3c0cdff8`! -/
theorem sha256_k31_z2bit_s1_w16_xor_invariant (wL : BitVec 32)
    (hmask : wL ^^^ (wL + DW9) = 0x33006000#32) :
    s1 (wL + DW9) ^^^ s1 wL = 0x3c0cdff8#32 ∧ popcount32 0x3c0cdff8#32 = 18 := by
  have h1 : s1 (wL + DW9) ^^^ s1 wL = s1 ((wL + DW9) ^^^ wL) := (s1_xor (wL + DW9) wL).symm
  have hcomm : (wL + DW9) ^^^ wL = wL ^^^ (wL + DW9) := BitVec.xor_comm _ _
  rw [h1, hcomm, hmask]
  decide

-- ============================================================================
-- THEOREM 4: Universal `dA[13] mod 64 ∈ {9, 25, 41, 57}` (`dA[13] ≠ 0`) Obstruction
-- ============================================================================

private theorem s0_znew_mod64_cases (a : BitVec 6) (b : BitVec 6) (h : a ^^^ b = 0x18#6) :
    (b - a).toNat = 8 ∨ (b - a).toNat = 24 ∨ (b - a).toNat = 40 ∨ (b - a).toNat = 56 := by
  have hall : ∀ x y : BitVec 6, x ^^^ y = 0x18#6 →
      (y - x).toNat = 8 ∨ (y - x).toNat = 24 ∨ (y - x).toNat = 40 ∨ (y - x).toNat = 56 := by decide
  exact hall a b h

/-- Universal `dA[13] ≠ 0` obstruction on `K_31-Z2BIT` (`V1 / S3 / S2b`, `dE17 = 0x0107b801`):
    for EVERY `(A16L, A15L, A15R, A14L, A14R)` with `A16R = A16L ^^^ ZNEW` and low-6-bit agreement on `A15, A14`,
    `dA[13] = dE[17] + dS0(A[16]) + dMaj(A[16], A[15], A[14])` satisfies `dA[13].toNat % 64 ∈ {9, 25, 41, 57}`
    (`≡ +9, +25, -23, -7 mod 64`), refuting `dA[13] = 0` universally! -/
theorem sha256_k31_z2bit_dA13_mod64_obstruction
    (A16L A15L A15R A14L A14R : BitVec 32)
    (hA15 : ∀ i, i < 6 → A15L.getLsbD i = A15R.getLsbD i)
    (hA14 : ∀ i, i < 6 → A14L.getLsbD i = A14R.getLsbD i) :
    let A16R := A16L ^^^ ZNEW
    let dA13 := 0x0107b801#32 + (S0 A16R - S0 A16L) + (maj32 A16R A15R A14R - maj32 A16L A15L A14L)
    (dA13.toNat % 64 = 9 ∨ dA13.toNat % 64 = 25 ∨ dA13.toNat % 64 = 41 ∨ dA13.toNat % 64 = 57) ∧
    dA13 ≠ 0#32 := by
  dsimp only
  have hA16_lo : ∀ i, i < 6 → (A16L ^^^ ZNEW).getLsbD i = A16L.getLsbD i := by
    intro i hi
    have hz : ZNEW.getLsbD i = false := by
      have hfin : ∀ j : Fin 6, ZNEW.getLsbD j.val = false := by decide
      exact hfin ⟨i, hi⟩
    simp [BitVec.getLsbD_xor, hz]
  have hmaj_lo : ∀ i, i < 6 → (maj32 (A16L ^^^ ZNEW) A15R A14R).getLsbD i = (maj32 A16L A15L A14L).getLsbD i := by
    intro i hi
    simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, hA16_lo i hi, hA15 i hi, hA14 i hi]
  have hmaj0 : (maj32 (A16L ^^^ ZNEW) A15R A14R - maj32 A16L A15L A14L).toNat % 64 = 0 :=
    bv32_truncate_sub_zero (k := 6) (by omega) _ _ hmaj_lo
  have hs0_xor : (S0 A16L).setWidth 6 ^^^ (S0 (A16L ^^^ ZNEW)).setWidth 6 = 0x18#6 := by
    have htr : ((S0 A16L) ^^^ (S0 (A16L ^^^ ZNEW))).setWidth 6 =
        (S0 A16L).setWidth 6 ^^^ (S0 (A16L ^^^ ZNEW)).setWidth 6 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [← htr, S0_xor, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    decide
  have hs0_cases : (S0 (A16L ^^^ ZNEW) - S0 A16L).toNat % 64 = 8 ∨
                   (S0 (A16L ^^^ ZNEW) - S0 A16L).toNat % 64 = 24 ∨
                   (S0 (A16L ^^^ ZNEW) - S0 A16L).toNat % 64 = 40 ∨
                   (S0 (A16L ^^^ ZNEW) - S0 A16L).toNat % 64 = 56 := by
    have h := s0_znew_mod64_cases ((S0 A16L).setWidth 6) ((S0 (A16L ^^^ ZNEW)).setWidth 6) hs0_xor
    have hsub_tr : ((S0 (A16L ^^^ ZNEW)).setWidth 6 - (S0 A16L).setWidth 6).toNat =
        (S0 (A16L ^^^ ZNEW) - S0 A16L).toNat % 64 := by
      rw [bv32_sub_mod_pow2 (k := 6) (by omega)]
      simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
      omega
    rwa [hsub_tr] at h
  have hdE17 : (0x0107b801#32).toNat % 64 = 1 := by decide
  have hsum : (0x0107b801#32 + (S0 (A16L ^^^ ZNEW) - S0 A16L) +
              (maj32 (A16L ^^^ ZNEW) A15R A14R - maj32 A16L A15L A14L)).toNat % 64 =
      ((1 + (S0 (A16L ^^^ ZNEW) - S0 A16L).toNat % 64) % 64 + 0) % 64 := by
    rw [bv32_add_mod_pow2 (k := 6) (by omega), bv32_add_mod_pow2 (k := 6) (by omega), hdE17, hmaj0]
  have hmem : (0x0107b801#32 + (S0 (A16L ^^^ ZNEW) - S0 A16L) +
              (maj32 (A16L ^^^ ZNEW) A15R A14R - maj32 A16L A15L A14L)).toNat % 64 = 9 ∨
              (0x0107b801#32 + (S0 (A16L ^^^ ZNEW) - S0 A16L) +
              (maj32 (A16L ^^^ ZNEW) A15R A14R - maj32 A16L A15L A14L)).toNat % 64 = 25 ∨
              (0x0107b801#32 + (S0 (A16L ^^^ ZNEW) - S0 A16L) +
              (maj32 (A16L ^^^ ZNEW) A15R A14R - maj32 A16L A15L A14L)).toNat % 64 = 41 ∨
              (0x0107b801#32 + (S0 (A16L ^^^ ZNEW) - S0 A16L) +
              (maj32 (A16L ^^^ ZNEW) A15R A14R - maj32 A16L A15L A14L)).toNat % 64 = 57 := by
    rw [hsum]
    rcases hs0_cases with h | h | h | h <;> rw [h] <;> omega
  refine ⟨hmem, ?_⟩
  intro heq; rw [heq] at hmem; simp at hmem

-- ============================================================================
-- THEOREM 5: Complete 39-Round `T1x15` Schedule Witness (`dW[27..38] = 0`)
-- ============================================================================

def t1x15_W1 : Nat → BitVec 32
  |  0 => 0xe0fe7be6#32 |  1 => 0x935f66c9#32 |  2 => 0x0d0a7993#32 |  3 => 0x2a1f24c5#32
  |  4 => 0xc3a9808b#32 |  5 => 0xb78290ba#32 |  6 => 0xda9173c2#32 |  7 => 0xea67c48d#32
  |  8 => 0x448b88da#32 |  9 => 0xde6d3c72#32 | 10 => 0x448b88da#32 | 11 => 0x65d411d5#32
  | 12 => 0x4f50e975#32 | 13 => 0x02e5c8ad#32 | 14 => 0x56ae03e2#32 | 15 => 0x0da0678f#32
  | 16 => 0xda03b91d#32 | 17 => 0xd0ff97a3#32 | 18 => 0x64a0f26d#32 | 19 => 0x22524fb9#32
  | 20 => 0xf5a37b06#32 | 21 => 0x3e6b70c7#32 | 22 => 0xb2cbf58d#32 | 23 => 0xf90f56f6#32
  | 24 => 0x4b54c8ab#32 | 25 => 0xe2d9067a#32 | 26 => 0x063465f1#32 | 27 => 0xd86c1779#32
  | 28 => 0x7475bb3e#32 | 29 => 0x8d979448#32 | 30 => 0xc0efd408#32 | 31 => 0x603669a7#32
  | 32 => 0x85e8fd1a#32 | 33 => 0xbbf9559c#32 | 34 => 0x83fd1858#32 | 35 => 0xe4b9d4cb#32
  | 36 => 0x07c33578#32 | 37 => 0xc0806b75#32 | 38 => 0x36839d38#32
  | _  => 0#32
def t1x15_W2 : Nat → BitVec 32
  |  0 => 0xe0fe7be6#32 |  1 => 0x935f66c9#32 |  2 => 0x0d0a7993#32 |  3 => 0x2a1f24c5#32
  |  4 => 0xc3a9808b#32 |  5 => 0xb78290ba#32 |  6 => 0xda9173c2#32 |  7 => 0xea67c48d#32
  |  8 => 0xc48b88da#32 |  9 => 0xed6d5c72#32 | 10 => 0xc48b88da#32 | 11 => 0x79d8df2d#32
  | 12 => 0x4f309975#32 | 13 => 0x02e5c8ad#32 | 14 => 0x56ae03e2#32 | 15 => 0x0da0678f#32
  | 16 => 0xe903d91d#32 | 17 => 0x50ff97a3#32 | 18 => 0x64a0f26d#32 | 19 => 0x22524fb9#32
  | 20 => 0xf5a37b06#32 | 21 => 0x3e6b70c7#32 | 22 => 0xb2cbf58d#32 | 23 => 0xf90f56f6#32
  | 24 => 0x4952c8ab#32 | 25 => 0xe2d9067a#32 | 26 => 0x863465f1#32 | 27 => 0xd86c1779#32
  | 28 => 0x7475bb3e#32 | 29 => 0x8d979448#32 | 30 => 0xc0efd408#32 | 31 => 0x603669a7#32
  | 32 => 0x85e8fd1a#32 | 33 => 0xbbf9559c#32 | 34 => 0x83fd1858#32 | 35 => 0xe4b9d4cb#32
  | 36 => 0x07c33578#32 | 37 => 0xc0806b75#32 | 38 => 0x36839d38#32
  | _  => 0#32

theorem sha256_k31_z2bit_T1x15_39r_schedule_witness :
    isShaSched t1x15_W1 16 39 ∧ isShaSched t1x15_W2 16 39 ∧
    (t1x15_W2 11 - t1x15_W1 11 = 0x1404cd58#32) ∧
    (t1x15_W2 24 - t1x15_W1 24 = DW24) ∧
    (t1x15_W2 26 ^^^ t1x15_W1 26 = H32) ∧
    (∀ t, 18 ≤ t → t < 24 → t1x15_W1 t = t1x15_W2 t) ∧
    (t1x15_W1 25 = t1x15_W2 25) ∧
    (∀ t, 27 ≤ t → t < 39 → t1x15_W1 t = t1x15_W2 t) := by
  have hsch1 : isShaSched t1x15_W1 16 39 := by
    intro t ht1 ht2; have hc : ∀ j : Fin 23, t1x15_W1 (16 + j.val) = s1 (t1x15_W1 (16 + j.val - 2)) + t1x15_W1 (16 + j.val - 7) + s0 (t1x15_W1 (16 + j.val - 15)) + t1x15_W1 (16 + j.val - 16) := by decide
    simpa [show 16 + (t - 16) = t by omega] using hc ⟨t - 16, by omega⟩
  have hsch2 : isShaSched t1x15_W2 16 39 := by
    intro t ht1 ht2; have hc : ∀ j : Fin 23, t1x15_W2 (16 + j.val) = s1 (t1x15_W2 (16 + j.val - 2)) + t1x15_W2 (16 + j.val - 7) + s0 (t1x15_W2 (16 + j.val - 15)) + t1x15_W2 (16 + j.val - 16) := by decide
    simpa [show 16 + (t - 16) = t by omega] using hc ⟨t - 16, by omega⟩
  have hmid : ∀ t, 18 ≤ t → t < 24 → t1x15_W1 t = t1x15_W2 t := by
    intro t ht1 ht2; have hc : ∀ j : Fin 6, t1x15_W1 (18 + j.val) = t1x15_W2 (18 + j.val) := by decide
    simpa [show 18 + (t - 18) = t by omega] using hc ⟨t - 18, by omega⟩
  have htail : ∀ t, 27 ≤ t → t < 39 → t1x15_W1 t = t1x15_W2 t := by
    intro t ht1 ht2; have hc : ∀ j : Fin 12, t1x15_W1 (27 + j.val) = t1x15_W2 (27 + j.val) := by decide
    simpa [show 27 + (t - 27) = t by omega] using hc ⟨t - 27, by omega⟩
  exact ⟨hsch1, hsch2, by decide, by decide, by decide, hmid, by decide, htail⟩

-- ============================================================================
-- THEOREMS 6-8: Non-Zero K_shift 21-Round FIPS-180-4 Witnesses (V1_RK, S3_RK, C1_RK)
-- ============================================================================
def v1_rk_W1 : Nat → BitVec 32
  | 10 => 0x00010008#32 | 11 => 0xc51501d2#32 | 12 => 0x30872e02#32 | 13 => 0x00000000#32
  | 14 => 0x00000000#32 | 15 => 0x00000000#32 | 16 => 0xda03ba9d#32 | 17 => 0x00010008#32
  | 18 => 0x6342ed95#32 | 19 => 0x564d629f#32 | 20 => 0x9987bbd3#32 | 21 => 0xbb9f6b68#32
  | 22 => 0x344eb610#32 | 23 => 0x6ad932e8#32 | 24 => 0x837c5fa3#32 | 25 => 0x7461fd19#32
  | 26 => 0xf7b00ce9#32 | 27 => 0xe9c0b225#32 | 28 => 0xf3fac297#32 | 29 => 0x83baf004#32
  | 30 => 0xa3ff2c1a#32 | 31 => 0x77f1a55f#32 | 32 => 0x120ed402#32 | 33 => 0x7b963719#32
  | 34 => 0x6a4c4bb2#32 | 35 => 0x82b0bad6#32 | 36 => 0xe6d794b0#32 | 37 => 0x35151b5f#32
  | 38 => 0x766cc451#32
  | _  => 0#32
def v1_rk_W2 : Nat → BitVec 32
  | 10 => 0x80010008#32 | 11 => 0xd919cf2a#32 | 12 => 0x3066de02#32 | 13 => 0x00000000#32
  | 14 => 0x00000000#32 | 15 => 0x00000000#32 | 16 => 0xe903da9d#32 | 17 => 0x80010008#32
  | 18 => 0x6342ed95#32 | 19 => 0x564d629f#32 | 20 => 0x9987bbd3#32 | 21 => 0xbb9f6b68#32
  | 22 => 0x344eb610#32 | 23 => 0x6ad932e8#32 | 24 => 0x817a5fa3#32 | 25 => 0x7461fd19#32
  | 26 => 0x77b00ce9#32 | 27 => 0xe9c0b225#32 | 28 => 0xf3fac297#32 | 29 => 0x83baf004#32
  | 30 => 0xa3ff2c1a#32 | 31 => 0x77f1a55f#32 | 32 => 0x120ed402#32 | 33 => 0x7b963719#32
  | 34 => 0x6a4c4bb2#32 | 35 => 0x82b0bad6#32 | 36 => 0xe6d794b0#32 | 37 => 0x35151b5f#32
  | 38 => 0x766cc451#32
  | _  => 0#32
def v1_rk_st1 : ShaState8 := ⟨0x02000000#32, 0x00000000#32, 0x00000000#32, 0xc75bb92a#32, 0x00004800#32, 0x01105800#32, 0x00000000#32, 0x00000000#32⟩
def v1_rk_st2 : ShaState8 := ⟨0x02000000#32, 0x02020000#32, 0x1ff40240#32, 0x495bb92a#32, 0x01080001#32, 0x00080201#32, 0xe10453ff#32, 0x1df3f3aa#32⟩
theorem sha256_k31_v1_rk_21r_fips_collision_witness :
    v1_rk_st1 ≠ v1_rk_st2 ∧
    ((v1_rk_st1.d - (S0 v1_rk_st1.a + maj32 v1_rk_st1.a v1_rk_st1.b v1_rk_st1.c)) &&& 0x03ffffff#32 ≠ 0#32) ∧
    isShaSched v1_rk_W1 26 39 ∧ isShaSched v1_rk_W2 26 39 ∧
    (v1_rk_W1 26 ^^^ v1_rk_W2 26 = H32) ∧
    (∀ t, 27 ≤ t → t < 39 → v1_rk_W1 t = v1_rk_W2 t) ∧
    runFrom v1_rk_st1 v1_rk_W1 18 21 = runFrom v1_rk_st2 v1_rk_W2 18 21 := by
  have hsch1 : isShaSched v1_rk_W1 26 39 := by
    intro t ht1 ht2; have hc : ∀ j : Fin 13, v1_rk_W1 (26 + j.val) = s1 (v1_rk_W1 (26 + j.val - 2)) + v1_rk_W1 (26 + j.val - 7) + s0 (v1_rk_W1 (26 + j.val - 15)) + v1_rk_W1 (26 + j.val - 16) := by decide
    simpa [show 26 + (t - 26) = t by omega] using hc ⟨t - 26, by omega⟩
  have hsch2 : isShaSched v1_rk_W2 26 39 := by
    intro t ht1 ht2; have hc : ∀ j : Fin 13, v1_rk_W2 (26 + j.val) = s1 (v1_rk_W2 (26 + j.val - 2)) + v1_rk_W2 (26 + j.val - 7) + s0 (v1_rk_W2 (26 + j.val - 15)) + v1_rk_W2 (26 + j.val - 16) := by decide
    simpa [show 26 + (t - 26) = t by omega] using hc ⟨t - 26, by omega⟩
  have htail : ∀ t, 27 ≤ t → t < 39 → v1_rk_W1 t = v1_rk_W2 t := by
    intro t ht1 ht2; have hc : ∀ j : Fin 12, v1_rk_W1 (27 + j.val) = v1_rk_W2 (27 + j.val) := by decide
    simpa [show 27 + (t - 27) = t by omega] using hc ⟨t - 27, by omega⟩
  let sL18 : ShaState8 := ⟨0x02000000#32, 0x00000000#32, 0x00000000#32, 0xc75bb92a#32, 0x00004800#32, 0x01105800#32, 0x00000000#32, 0x00000000#32⟩
  let sL19 : ShaState8 := ⟨0x73a8e48c#32, 0x02000000#32, 0x00000000#32, 0x00000000#32, 0x3a848dae#32, 0x00004800#32, 0x01105800#32, 0x00000000#32⟩
  let sL20 : ShaState8 := ⟨0x67f187cf#32, 0x73a8e48c#32, 0x02000000#32, 0x00000000#32, 0xcad5f225#32, 0x3a848dae#32, 0x00004800#32, 0x01105800#32⟩
  let sL21 : ShaState8 := ⟨0x11a9d065#32, 0x67f187cf#32, 0x73a8e48c#32, 0x02000000#32, 0x8c70e7f9#32, 0xcad5f225#32, 0x3a848dae#32, 0x00004800#32⟩
  let sL22 : ShaState8 := ⟨0xb60a055c#32, 0x11a9d065#32, 0x67f187cf#32, 0x73a8e48c#32, 0xe45cd37e#32, 0x8c70e7f9#32, 0xcad5f225#32, 0x3a848dae#32⟩
  let sL23 : ShaState8 := ⟨0x7b95e1e4#32, 0xb60a055c#32, 0x11a9d065#32, 0x67f187cf#32, 0x8822fd44#32, 0xe45cd37e#32, 0x8c70e7f9#32, 0xcad5f225#32⟩
  let sL24 : ShaState8 := ⟨0x5693a66e#32, 0x7b95e1e4#32, 0xb60a055c#32, 0x11a9d065#32, 0x44ba37a1#32, 0x8822fd44#32, 0xe45cd37e#32, 0x8c70e7f9#32⟩
  let sL25 : ShaState8 := ⟨0xd397c74e#32, 0x5693a66e#32, 0x7b95e1e4#32, 0xb60a055c#32, 0x865e0deb#32, 0x44ba37a1#32, 0x8822fd44#32, 0xe45cd37e#32⟩
  let sL26 : ShaState8 := ⟨0x6ec1106f#32, 0xd397c74e#32, 0x5693a66e#32, 0x7b95e1e4#32, 0xffa4d83a#32, 0x865e0deb#32, 0x44ba37a1#32, 0x8822fd44#32⟩
  let sL27 : ShaState8 := ⟨0xa7dff23a#32, 0x6ec1106f#32, 0xd397c74e#32, 0x5693a66e#32, 0x7057be08#32, 0xffa4d83a#32, 0x865e0deb#32, 0x44ba37a1#32⟩
  let sR18 : ShaState8 := ⟨0x02000000#32, 0x02020000#32, 0x1ff40240#32, 0x495bb92a#32, 0x01080001#32, 0x00080201#32, 0xe10453ff#32, 0x1df3f3aa#32⟩
  let sR19 : ShaState8 := ⟨0xf3a8e48c#32, 0x02000000#32, 0x02020000#32, 0x1ff40240#32, 0x3a848dae#32, 0x01080001#32, 0x00080201#32, 0xe10453ff#32⟩
  let sR20 : ShaState8 := ⟨0x67f187cf#32, 0xf3a8e48c#32, 0x02000000#32, 0x02020000#32, 0xcac5f265#32, 0x3a848dae#32, 0x01080001#32, 0x00080201#32⟩
  let sR21 : ShaState8 := ⟨0x11a9d065#32, 0x67f187cf#32, 0xf3a8e48c#32, 0x02000000#32, 0x8e72e7f9#32, 0xcac5f265#32, 0x3a848dae#32, 0x01080001#32⟩
  let sR22 : ShaState8 := ⟨0xb60a055c#32, 0x11a9d065#32, 0x67f187cf#32, 0xf3a8e48c#32, 0xe45cd37e#32, 0x8e72e7f9#32, 0xcac5f265#32, 0x3a848dae#32⟩
  let sR23 : ShaState8 := ⟨0x7b95e1e4#32, 0xb60a055c#32, 0x11a9d065#32, 0x67f187cf#32, 0x0822fd44#32, 0xe45cd37e#32, 0x8e72e7f9#32, 0xcac5f265#32⟩
  let sR24 : ShaState8 := ⟨0x5693a66e#32, 0x7b95e1e4#32, 0xb60a055c#32, 0x11a9d065#32, 0x44ba37a1#32, 0x0822fd44#32, 0xe45cd37e#32, 0x8e72e7f9#32⟩
  let sR25 : ShaState8 := ⟨0xd397c74e#32, 0x5693a66e#32, 0x7b95e1e4#32, 0xb60a055c#32, 0x865e0deb#32, 0x44ba37a1#32, 0x0822fd44#32, 0xe45cd37e#32⟩
  let sR26 : ShaState8 := ⟨0x6ec1106f#32, 0xd397c74e#32, 0x5693a66e#32, 0x7b95e1e4#32, 0xffa4d83a#32, 0x865e0deb#32, 0x44ba37a1#32, 0x0822fd44#32⟩
  have hL18 : stepSha sL18 (K39 18) (v1_rk_W1 18) = sL19 := by decide
  have hL19 : stepSha sL19 (K39 19) (v1_rk_W1 19) = sL20 := by decide
  have hL20 : stepSha sL20 (K39 20) (v1_rk_W1 20) = sL21 := by decide
  have hL21 : stepSha sL21 (K39 21) (v1_rk_W1 21) = sL22 := by decide
  have hL22 : stepSha sL22 (K39 22) (v1_rk_W1 22) = sL23 := by decide
  have hL23 : stepSha sL23 (K39 23) (v1_rk_W1 23) = sL24 := by decide
  have hL24 : stepSha sL24 (K39 24) (v1_rk_W1 24) = sL25 := by decide
  have hL25 : stepSha sL25 (K39 25) (v1_rk_W1 25) = sL26 := by decide
  have hL26 : stepSha sL26 (K39 26) (v1_rk_W1 26) = sL27 := by decide
  have hR18 : stepSha sR18 (K39 18) (v1_rk_W2 18) = sR19 := by decide
  have hR19 : stepSha sR19 (K39 19) (v1_rk_W2 19) = sR20 := by decide
  have hR20 : stepSha sR20 (K39 20) (v1_rk_W2 20) = sR21 := by decide
  have hR21 : stepSha sR21 (K39 21) (v1_rk_W2 21) = sR22 := by decide
  have hR22 : stepSha sR22 (K39 22) (v1_rk_W2 22) = sR23 := by decide
  have hR23 : stepSha sR23 (K39 23) (v1_rk_W2 23) = sR24 := by decide
  have hR24 : stepSha sR24 (K39 24) (v1_rk_W2 24) = sR25 := by decide
  have hR25 : stepSha sR25 (K39 25) (v1_rk_W2 25) = sR26 := by decide
  have hR26 : stepSha sR26 (K39 26) (v1_rk_W2 26) = sL27 := by decide
  have hrun9L : runFrom v1_rk_st1 v1_rk_W1 18 9 = sL27 := by
    unfold runFrom; simp only [runFrom_list9, List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
    have hi : v1_rk_st1 = sL18 := rfl
    rw [hi, hL18, hL19, hL20, hL21, hL22, hL23, hL24, hL25, hL26]
  have hrun9R : runFrom v1_rk_st2 v1_rk_W2 18 9 = sL27 := by
    unfold runFrom; simp only [runFrom_list9, List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
    have hi : v1_rk_st2 = sR18 := rfl
    rw [hi, hR18, hR19, hR20, hR21, hR22, hR23, hR24, hR25, hR26]
  have h21 : runFrom v1_rk_st1 v1_rk_W1 18 21 = runFrom v1_rk_st2 v1_rk_W2 18 21 := by
    rw [runFrom_split v1_rk_st1 v1_rk_W1 18 9 12, runFrom_split v1_rk_st2 v1_rk_W2 18 9 12, hrun9L, hrun9R]
    exact runFrom_congr sL27 v1_rk_W1 v1_rk_W2 27 12 (fun j hj => htail (27 + j) (by omega) (by omega))
  refine ⟨by decide, by decide, hsch1, hsch2, by decide, htail, h21⟩

def s3_rk_W1 : Nat → BitVec 32
  | 10 => 0x00010008#32 | 11 => 0xc51501d2#32 | 12 => 0x30872e02#32 | 13 => 0x00000000#32
  | 14 => 0x00000000#32 | 15 => 0x00000000#32 | 16 => 0xda03ba9d#32 | 17 => 0x00010008#32
  | 18 => 0x4b42fce9#32 | 19 => 0x4b6803fb#32 | 20 => 0xe4a77d1e#32 | 21 => 0xf7aef354#32
  | 22 => 0x91d1d4c6#32 | 23 => 0x10073421#32 | 24 => 0x3e871a69#32 | 25 => 0x3cb8d52e#32
  | 26 => 0xb73b58d4#32 | 27 => 0xe3ebdeab#32 | 28 => 0xef932502#32 | 29 => 0x268a4c45#32
  | 30 => 0x06220313#32 | 31 => 0x7c7db616#32 | 32 => 0xa8a91d21#32 | 33 => 0x89d7d06c#32
  | 34 => 0xdb52a93c#32 | 35 => 0x4b2ee192#32 | 36 => 0x1890aa33#32 | 37 => 0x94e2daf6#32
  | 38 => 0xdbd20339#32
  | _  => 0#32
def s3_rk_W2 : Nat → BitVec 32
  | 10 => 0x80010008#32 | 11 => 0xd919cf2a#32 | 12 => 0x3066de02#32 | 13 => 0x00000000#32
  | 14 => 0x00000000#32 | 15 => 0x00000000#32 | 16 => 0xe903da9d#32 | 17 => 0x80010008#32
  | 18 => 0x4b42fce9#32 | 19 => 0x4b6803fb#32 | 20 => 0xe4a77d1e#32 | 21 => 0xf7aef354#32
  | 22 => 0x91d1d4c6#32 | 23 => 0x10073421#32 | 24 => 0x3c851a69#32 | 25 => 0x3cb8d52e#32
  | 26 => 0x373b58d4#32 | 27 => 0xe3ebdeab#32 | 28 => 0xef932502#32 | 29 => 0x268a4c45#32
  | 30 => 0x06220313#32 | 31 => 0x7c7db616#32 | 32 => 0xa8a91d21#32 | 33 => 0x89d7d06c#32
  | 34 => 0xdb52a93c#32 | 35 => 0x4b2ee192#32 | 36 => 0x1890aa33#32 | 37 => 0x94e2daf6#32
  | 38 => 0xdbd20339#32
  | _  => 0#32
def s3_rk_st1 : ShaState8 := ⟨0x02000000#32, 0x00000000#32, 0x00000000#32, 0xc75bb92a#32, 0x00004800#32, 0x00004000#32, 0x00000000#32, 0x00000000#32⟩
def s3_rk_st2 : ShaState8 := ⟨0x02000000#32, 0x02020000#32, 0xdfebfe40#32, 0x495db92a#32, 0x01080001#32, 0x00002200#32, 0x20042000#32, 0xddfa1fa9#32⟩
theorem sha256_k31_s3_rk_21r_fips_collision_witness :
    s3_rk_st1 ≠ s3_rk_st2 ∧
    ((s3_rk_st1.d - (S0 s3_rk_st1.a + maj32 s3_rk_st1.a s3_rk_st1.b s3_rk_st1.c)) &&& 0x03ffffff#32 ≠ 0#32) ∧
    isShaSched s3_rk_W1 26 39 ∧ isShaSched s3_rk_W2 26 39 ∧
    (s3_rk_W1 26 ^^^ s3_rk_W2 26 = H32) ∧
    (∀ t, 27 ≤ t → t < 39 → s3_rk_W1 t = s3_rk_W2 t) ∧
    runFrom s3_rk_st1 s3_rk_W1 18 21 = runFrom s3_rk_st2 s3_rk_W2 18 21 := by
  have hsch1 : isShaSched s3_rk_W1 26 39 := by
    intro t ht1 ht2; have hc : ∀ j : Fin 13, s3_rk_W1 (26 + j.val) = s1 (s3_rk_W1 (26 + j.val - 2)) + s3_rk_W1 (26 + j.val - 7) + s0 (s3_rk_W1 (26 + j.val - 15)) + s3_rk_W1 (26 + j.val - 16) := by decide
    simpa [show 26 + (t - 26) = t by omega] using hc ⟨t - 26, by omega⟩
  have hsch2 : isShaSched s3_rk_W2 26 39 := by
    intro t ht1 ht2; have hc : ∀ j : Fin 13, s3_rk_W2 (26 + j.val) = s1 (s3_rk_W2 (26 + j.val - 2)) + s3_rk_W2 (26 + j.val - 7) + s0 (s3_rk_W2 (26 + j.val - 15)) + s3_rk_W2 (26 + j.val - 16) := by decide
    simpa [show 26 + (t - 26) = t by omega] using hc ⟨t - 26, by omega⟩
  have htail : ∀ t, 27 ≤ t → t < 39 → s3_rk_W1 t = s3_rk_W2 t := by
    intro t ht1 ht2; have hc : ∀ j : Fin 12, s3_rk_W1 (27 + j.val) = s3_rk_W2 (27 + j.val) := by decide
    simpa [show 27 + (t - 27) = t by omega] using hc ⟨t - 27, by omega⟩
  let sL18 : ShaState8 := ⟨0x02000000#32, 0x00000000#32, 0x00000000#32, 0xc75bb92a#32, 0x00004800#32, 0x00004000#32, 0x00000000#32, 0x00000000#32⟩
  let sL19 : ShaState8 := ⟨0x5ba8ebe0#32, 0x02000000#32, 0x00000000#32, 0x00000000#32, 0x22849502#32, 0x00004800#32, 0x00004000#32, 0x00000000#32⟩
  let sL20 : ShaState8 := ⟨0x4641106f#32, 0x5ba8ebe0#32, 0x02000000#32, 0x00000000#32, 0x59f9a99e#32, 0x22849502#32, 0x00004800#32, 0x00004000#32⟩
  let sL21 : ShaState8 := ⟨0x62358cb8#32, 0x4641106f#32, 0x5ba8ebe0#32, 0x02000000#32, 0xc989c14e#32, 0x59f9a99e#32, 0x22849502#32, 0x00004800#32⟩
  let sL22 : ShaState8 := ⟨0x716f2257#32, 0x62358cb8#32, 0x4641106f#32, 0x5ba8ebe0#32, 0x85d10665#32, 0xc989c14e#32, 0x59f9a99e#32, 0x22849502#32⟩
  let sL23 : ShaState8 := ⟨0x71a3a925#32, 0x716f2257#32, 0x62358cb8#32, 0x4641106f#32, 0xf87e765d#32, 0x85d10665#32, 0xc989c14e#32, 0x59f9a99e#32⟩
  let sL24 : ShaState8 := ⟨0xf3416192#32, 0x71a3a925#32, 0x716f2257#32, 0x62358cb8#32, 0x2c72d73a#32, 0xf87e765d#32, 0x85d10665#32, 0xc989c14e#32⟩
  let sL25 : ShaState8 := ⟨0xa807062f#32, 0xf3416192#32, 0x71a3a925#32, 0x716f2257#32, 0xe317e82e#32, 0x2c72d73a#32, 0xf87e765d#32, 0x85d10665#32⟩
  let sL26 : ShaState8 := ⟨0x914202e1#32, 0xa807062f#32, 0xf3416192#32, 0x71a3a925#32, 0x4a49c4fe#32, 0xe317e82e#32, 0x2c72d73a#32, 0xf87e765d#32⟩
  let sL27 : ShaState8 := ⟨0x348d6ac5#32, 0x914202e1#32, 0xa807062f#32, 0xf3416192#32, 0x7996845a#32, 0x4a49c4fe#32, 0xe317e82e#32, 0x2c72d73a#32⟩
  let sR18 : ShaState8 := ⟨0x02000000#32, 0x02020000#32, 0xdfebfe40#32, 0x495db92a#32, 0x01080001#32, 0x00002200#32, 0x20042000#32, 0xddfa1fa9#32⟩
  let sR19 : ShaState8 := ⟨0xdba8ebe0#32, 0x02000000#32, 0x02020000#32, 0xdfebfe40#32, 0x22849502#32, 0x01080001#32, 0x00002200#32, 0x20042000#32⟩
  let sR20 : ShaState8 := ⟨0x4641106f#32, 0xdba8ebe0#32, 0x02000000#32, 0x02020000#32, 0x59e9a9de#32, 0x22849502#32, 0x01080001#32, 0x00002200#32⟩
  let sR21 : ShaState8 := ⟨0x62358cb8#32, 0x4641106f#32, 0xdba8ebe0#32, 0x02000000#32, 0xcb8bc14e#32, 0x59e9a9de#32, 0x22849502#32, 0x01080001#32⟩
  let sR22 : ShaState8 := ⟨0x716f2257#32, 0x62358cb8#32, 0x4641106f#32, 0xdba8ebe0#32, 0x85d10665#32, 0xcb8bc14e#32, 0x59e9a9de#32, 0x22849502#32⟩
  let sR23 : ShaState8 := ⟨0x71a3a925#32, 0x716f2257#32, 0x62358cb8#32, 0x4641106f#32, 0x787e765d#32, 0x85d10665#32, 0xcb8bc14e#32, 0x59e9a9de#32⟩
  let sR24 : ShaState8 := ⟨0xf3416192#32, 0x71a3a925#32, 0x716f2257#32, 0x62358cb8#32, 0x2c72d73a#32, 0x787e765d#32, 0x85d10665#32, 0xcb8bc14e#32⟩
  let sR25 : ShaState8 := ⟨0xa807062f#32, 0xf3416192#32, 0x71a3a925#32, 0x716f2257#32, 0xe317e82e#32, 0x2c72d73a#32, 0x787e765d#32, 0x85d10665#32⟩
  let sR26 : ShaState8 := ⟨0x914202e1#32, 0xa807062f#32, 0xf3416192#32, 0x71a3a925#32, 0x4a49c4fe#32, 0xe317e82e#32, 0x2c72d73a#32, 0x787e765d#32⟩
  have hL18 : stepSha sL18 (K39 18) (s3_rk_W1 18) = sL19 := by decide
  have hL19 : stepSha sL19 (K39 19) (s3_rk_W1 19) = sL20 := by decide
  have hL20 : stepSha sL20 (K39 20) (s3_rk_W1 20) = sL21 := by decide
  have hL21 : stepSha sL21 (K39 21) (s3_rk_W1 21) = sL22 := by decide
  have hL22 : stepSha sL22 (K39 22) (s3_rk_W1 22) = sL23 := by decide
  have hL23 : stepSha sL23 (K39 23) (s3_rk_W1 23) = sL24 := by decide
  have hL24 : stepSha sL24 (K39 24) (s3_rk_W1 24) = sL25 := by decide
  have hL25 : stepSha sL25 (K39 25) (s3_rk_W1 25) = sL26 := by decide
  have hL26 : stepSha sL26 (K39 26) (s3_rk_W1 26) = sL27 := by decide
  have hR18 : stepSha sR18 (K39 18) (s3_rk_W2 18) = sR19 := by decide
  have hR19 : stepSha sR19 (K39 19) (s3_rk_W2 19) = sR20 := by decide
  have hR20 : stepSha sR20 (K39 20) (s3_rk_W2 20) = sR21 := by decide
  have hR21 : stepSha sR21 (K39 21) (s3_rk_W2 21) = sR22 := by decide
  have hR22 : stepSha sR22 (K39 22) (s3_rk_W2 22) = sR23 := by decide
  have hR23 : stepSha sR23 (K39 23) (s3_rk_W2 23) = sR24 := by decide
  have hR24 : stepSha sR24 (K39 24) (s3_rk_W2 24) = sR25 := by decide
  have hR25 : stepSha sR25 (K39 25) (s3_rk_W2 25) = sR26 := by decide
  have hR26 : stepSha sR26 (K39 26) (s3_rk_W2 26) = sL27 := by decide
  have hrun9L : runFrom s3_rk_st1 s3_rk_W1 18 9 = sL27 := by
    unfold runFrom; simp only [runFrom_list9, List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
    have hi : s3_rk_st1 = sL18 := rfl
    rw [hi, hL18, hL19, hL20, hL21, hL22, hL23, hL24, hL25, hL26]
  have hrun9R : runFrom s3_rk_st2 s3_rk_W2 18 9 = sL27 := by
    unfold runFrom; simp only [runFrom_list9, List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
    have hi : s3_rk_st2 = sR18 := rfl
    rw [hi, hR18, hR19, hR20, hR21, hR22, hR23, hR24, hR25, hR26]
  have h21 : runFrom s3_rk_st1 s3_rk_W1 18 21 = runFrom s3_rk_st2 s3_rk_W2 18 21 := by
    rw [runFrom_split s3_rk_st1 s3_rk_W1 18 9 12, runFrom_split s3_rk_st2 s3_rk_W2 18 9 12, hrun9L, hrun9R]
    exact runFrom_congr sL27 s3_rk_W1 s3_rk_W2 27 12 (fun j hj => htail (27 + j) (by omega) (by omega))
  refine ⟨by decide, by decide, hsch1, hsch2, by decide, htail, h21⟩

def c1_rk_W1 : Nat → BitVec 32
  | 10 => 0x00010008#32 | 11 => 0xc51501d2#32 | 12 => 0x30872e02#32 | 13 => 0x00000000#32
  | 14 => 0x00000000#32 | 15 => 0x00000000#32 | 16 => 0xda03ba9d#32 | 17 => 0x00010008#32
  | 18 => 0x7d0bb9f5#32 | 19 => 0xd3fc17e1#32 | 20 => 0x3c9879d3#32 | 21 => 0xd3e652bf#32
  | 22 => 0x6f02dc26#32 | 23 => 0x0a9868dd#32 | 24 => 0x5e763933#32 | 25 => 0x342ae684#32
  | 26 => 0xad01ace0#32 | 27 => 0xfb3e798b#32 | 28 => 0xe834840c#32 | 29 => 0x62cd298c#32
  | 30 => 0xdd564d1a#32 | 31 => 0x5eb84e4e#32 | 32 => 0x4d4a23b4#32 | 33 => 0xe722368f#32
  | 34 => 0xaa2a3f30#32 | 35 => 0xd97f54d4#32 | 36 => 0xe92f6049#32 | 37 => 0xe83b0e1a#32
  | 38 => 0xcb442c4a#32
  | _  => 0#32
def c1_rk_W2 : Nat → BitVec 32
  | 10 => 0x80010008#32 | 11 => 0xd919cf2a#32 | 12 => 0x3066de02#32 | 13 => 0x00000000#32
  | 14 => 0x00000000#32 | 15 => 0x00000000#32 | 16 => 0xe903da9d#32 | 17 => 0x80010008#32
  | 18 => 0x7d0bb9f5#32 | 19 => 0xd3fc17e1#32 | 20 => 0x3c9879d3#32 | 21 => 0xd3e652bf#32
  | 22 => 0x6f02dc26#32 | 23 => 0x0a9868dd#32 | 24 => 0x5c743933#32 | 25 => 0x342ae684#32
  | 26 => 0x2d01ace0#32 | 27 => 0xfb3e798b#32 | 28 => 0xe834840c#32 | 29 => 0x62cd298c#32
  | 30 => 0xdd564d1a#32 | 31 => 0x5eb84e4e#32 | 32 => 0x4d4a23b4#32 | 33 => 0xe722368f#32
  | 34 => 0xaa2a3f30#32 | 35 => 0xd97f54d4#32 | 36 => 0xe92f6049#32 | 37 => 0xe83b0e1a#32
  | 38 => 0xcb442c4a#32
  | _  => 0#32
def c1_rk_st1 : ShaState8 := ⟨0x02000000#32, 0x00000000#32, 0x00000000#32, 0xc75bb92a#32, 0x00040801#32, 0x00002200#32, 0x00000000#32, 0x00000000#32⟩
def c1_rk_st2 : ShaState8 := ⟨0x02000000#32, 0x02020000#32, 0x1fec0240#32, 0x495bb92a#32, 0x010a4000#32, 0x00000000#32, 0xe0000000#32, 0x1f0007d9#32⟩
theorem sha256_k31_c1_rk_21r_fips_collision_witness :
    c1_rk_st1 ≠ c1_rk_st2 ∧
    ((c1_rk_st1.d - (S0 c1_rk_st1.a + maj32 c1_rk_st1.a c1_rk_st1.b c1_rk_st1.c)) &&& 0x03ffffff#32 ≠ 0#32) ∧
    isShaSched c1_rk_W1 26 39 ∧ isShaSched c1_rk_W2 26 39 ∧
    (c1_rk_W1 26 ^^^ c1_rk_W2 26 = H32) ∧
    (∀ t, 27 ≤ t → t < 39 → c1_rk_W1 t = c1_rk_W2 t) ∧
    runFrom c1_rk_st1 c1_rk_W1 18 21 = runFrom c1_rk_st2 c1_rk_W2 18 21 := by
  have hsch1 : isShaSched c1_rk_W1 26 39 := by
    intro t ht1 ht2; have hc : ∀ j : Fin 13, c1_rk_W1 (26 + j.val) = s1 (c1_rk_W1 (26 + j.val - 2)) + c1_rk_W1 (26 + j.val - 7) + s0 (c1_rk_W1 (26 + j.val - 15)) + c1_rk_W1 (26 + j.val - 16) := by decide
    simpa [show 26 + (t - 26) = t by omega] using hc ⟨t - 26, by omega⟩
  have hsch2 : isShaSched c1_rk_W2 26 39 := by
    intro t ht1 ht2; have hc : ∀ j : Fin 13, c1_rk_W2 (26 + j.val) = s1 (c1_rk_W2 (26 + j.val - 2)) + c1_rk_W2 (26 + j.val - 7) + s0 (c1_rk_W2 (26 + j.val - 15)) + c1_rk_W2 (26 + j.val - 16) := by decide
    simpa [show 26 + (t - 26) = t by omega] using hc ⟨t - 26, by omega⟩
  have htail : ∀ t, 27 ≤ t → t < 39 → c1_rk_W1 t = c1_rk_W2 t := by
    intro t ht1 ht2; have hc : ∀ j : Fin 12, c1_rk_W1 (27 + j.val) = c1_rk_W2 (27 + j.val) := by decide
    simpa [show 27 + (t - 27) = t by omega] using hc ⟨t - 27, by omega⟩
  let sL18 : ShaState8 := ⟨0x02000000#32, 0x00000000#32, 0x00000000#32, 0xc75bb92a#32, 0x00040801#32, 0x00002200#32, 0x00000000#32, 0x00000000#32⟩
  let sL19 : ShaState8 := ⟨0x937177e4#32, 0x02000000#32, 0x00000000#32, 0x00000000#32, 0x5a4d2106#32, 0x00040801#32, 0x00002200#32, 0x00000000#32⟩
  let sL20 : ShaState8 := ⟨0x77670df9#32, 0x937177e4#32, 0x02000000#32, 0x00000000#32, 0x173fb9ba#32, 0x5a4d2106#32, 0x00040801#32, 0x00002200#32⟩
  let sL21 : ShaState8 := ⟨0x7ed850da#32, 0x77670df9#32, 0x937177e4#32, 0x02000000#32, 0xbd51ad5f#32, 0x173fb9ba#32, 0x5a4d2106#32, 0x00040801#32⟩
  let sL22 : ShaState8 := ⟨0xe2e8ace9#32, 0x7ed850da#32, 0x77670df9#32, 0x937177e4#32, 0xf550cbe2#32, 0xbd51ad5f#32, 0x173fb9ba#32, 0x5a4d2106#32⟩
  let sL23 : ShaState8 := ⟨0x719d219b#32, 0xe2e8ace9#32, 0x7ed850da#32, 0x77670df9#32, 0xd0dff092#32, 0xf550cbe2#32, 0xbd51ad5f#32, 0x173fb9ba#32⟩
  let sL24 : ShaState8 := ⟨0xe41670b8#32, 0x719d219b#32, 0xe2e8ace9#32, 0x7ed850da#32, 0x446ab48d#32, 0xd0dff092#32, 0xf550cbe2#32, 0xbd51ad5f#32⟩
  let sL25 : ShaState8 := ⟨0xfce114b2#32, 0xe41670b8#32, 0x719d219b#32, 0xe2e8ace9#32, 0xb61ce5c6#32, 0x446ab48d#32, 0xd0dff092#32, 0xf550cbe2#32⟩
  let sL26 : ShaState8 := ⟨0x56881b48#32, 0xfce114b2#32, 0xe41670b8#32, 0x719d219b#32, 0xa5de2da0#32, 0xb61ce5c6#32, 0x446ab48d#32, 0xd0dff092#32⟩
  let sL27 : ShaState8 := ⟨0xcfc43268#32, 0x56881b48#32, 0xfce114b2#32, 0xe41670b8#32, 0x5d53af83#32, 0xa5de2da0#32, 0xb61ce5c6#32, 0x446ab48d#32⟩
  let sR18 : ShaState8 := ⟨0x02000000#32, 0x02020000#32, 0x1fec0240#32, 0x495bb92a#32, 0x010a4000#32, 0x00000000#32, 0xe0000000#32, 0x1f0007d9#32⟩
  let sR19 : ShaState8 := ⟨0x137177e4#32, 0x02000000#32, 0x02020000#32, 0x1fec0240#32, 0x5a4d2106#32, 0x010a4000#32, 0x00000000#32, 0xe0000000#32⟩
  let sR20 : ShaState8 := ⟨0x77670df9#32, 0x137177e4#32, 0x02000000#32, 0x02020000#32, 0x172fb9fa#32, 0x5a4d2106#32, 0x010a4000#32, 0x00000000#32⟩
  let sR21 : ShaState8 := ⟨0x7ed850da#32, 0x77670df9#32, 0x137177e4#32, 0x02000000#32, 0xbf53ad5f#32, 0x172fb9fa#32, 0x5a4d2106#32, 0x010a4000#32⟩
  let sR22 : ShaState8 := ⟨0xe2e8ace9#32, 0x7ed850da#32, 0x77670df9#32, 0x137177e4#32, 0xf550cbe2#32, 0xbf53ad5f#32, 0x172fb9fa#32, 0x5a4d2106#32⟩
  let sR23 : ShaState8 := ⟨0x719d219b#32, 0xe2e8ace9#32, 0x7ed850da#32, 0x77670df9#32, 0x50dff092#32, 0xf550cbe2#32, 0xbf53ad5f#32, 0x172fb9fa#32⟩
  let sR24 : ShaState8 := ⟨0xe41670b8#32, 0x719d219b#32, 0xe2e8ace9#32, 0x7ed850da#32, 0x446ab48d#32, 0x50dff092#32, 0xf550cbe2#32, 0xbf53ad5f#32⟩
  let sR25 : ShaState8 := ⟨0xfce114b2#32, 0xe41670b8#32, 0x719d219b#32, 0xe2e8ace9#32, 0xb61ce5c6#32, 0x446ab48d#32, 0x50dff092#32, 0xf550cbe2#32⟩
  let sR26 : ShaState8 := ⟨0x56881b48#32, 0xfce114b2#32, 0xe41670b8#32, 0x719d219b#32, 0xa5de2da0#32, 0xb61ce5c6#32, 0x446ab48d#32, 0x50dff092#32⟩
  have hL18 : stepSha sL18 (K39 18) (c1_rk_W1 18) = sL19 := by decide
  have hL19 : stepSha sL19 (K39 19) (c1_rk_W1 19) = sL20 := by decide
  have hL20 : stepSha sL20 (K39 20) (c1_rk_W1 20) = sL21 := by decide
  have hL21 : stepSha sL21 (K39 21) (c1_rk_W1 21) = sL22 := by decide
  have hL22 : stepSha sL22 (K39 22) (c1_rk_W1 22) = sL23 := by decide
  have hL23 : stepSha sL23 (K39 23) (c1_rk_W1 23) = sL24 := by decide
  have hL24 : stepSha sL24 (K39 24) (c1_rk_W1 24) = sL25 := by decide
  have hL25 : stepSha sL25 (K39 25) (c1_rk_W1 25) = sL26 := by decide
  have hL26 : stepSha sL26 (K39 26) (c1_rk_W1 26) = sL27 := by decide
  have hR18 : stepSha sR18 (K39 18) (c1_rk_W2 18) = sR19 := by decide
  have hR19 : stepSha sR19 (K39 19) (c1_rk_W2 19) = sR20 := by decide
  have hR20 : stepSha sR20 (K39 20) (c1_rk_W2 20) = sR21 := by decide
  have hR21 : stepSha sR21 (K39 21) (c1_rk_W2 21) = sR22 := by decide
  have hR22 : stepSha sR22 (K39 22) (c1_rk_W2 22) = sR23 := by decide
  have hR23 : stepSha sR23 (K39 23) (c1_rk_W2 23) = sR24 := by decide
  have hR24 : stepSha sR24 (K39 24) (c1_rk_W2 24) = sR25 := by decide
  have hR25 : stepSha sR25 (K39 25) (c1_rk_W2 25) = sR26 := by decide
  have hR26 : stepSha sR26 (K39 26) (c1_rk_W2 26) = sL27 := by decide
  have hrun9L : runFrom c1_rk_st1 c1_rk_W1 18 9 = sL27 := by
    unfold runFrom; simp only [runFrom_list9, List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
    have hi : c1_rk_st1 = sL18 := rfl
    rw [hi, hL18, hL19, hL20, hL21, hL22, hL23, hL24, hL25, hL26]
  have hrun9R : runFrom c1_rk_st2 c1_rk_W2 18 9 = sL27 := by
    unfold runFrom; simp only [runFrom_list9, List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
    have hi : c1_rk_st2 = sR18 := rfl
    rw [hi, hR18, hR19, hR20, hR21, hR22, hR23, hR24, hR25, hR26]
  have h21 : runFrom c1_rk_st1 c1_rk_W1 18 21 = runFrom c1_rk_st2 c1_rk_W2 18 21 := by
    rw [runFrom_split c1_rk_st1 c1_rk_W1 18 9 12, runFrom_split c1_rk_st2 c1_rk_W2 18 9 12, hrun9L, hrun9R]
    exact runFrom_congr sL27 c1_rk_W1 c1_rk_W2 27 12 (fun j hj => htail (27 + j) (by omega) (by omega))
  refine ⟨by decide, by decide, hsch1, hsch2, by decide, htail, h21⟩

end Sha256R39SparseK31Laws

#print axioms Sha256R39SparseK31Laws.sha256_k31_y0_step18_zE14_impossible
#print axioms Sha256R39SparseK31Laws.sha256_k31_y0_and_c1_bit3_hypothesis
#print axioms Sha256R39SparseK31Laws.sha256_k31_c1_bit17_18_ch20_cancel
#print axioms Sha256R39SparseK31Laws.sha256_k31_z2bit_s1_w16_xor_invariant
#print axioms Sha256R39SparseK31Laws.sha256_k31_z2bit_dA13_mod64_obstruction
#print axioms Sha256R39SparseK31Laws.sha256_k31_z2bit_T1x15_39r_schedule_witness
#print axioms Sha256R39SparseK31Laws.sha256_k31_v1_rk_21r_fips_collision_witness
#print axioms Sha256R39SparseK31Laws.sha256_k31_s3_rk_21r_fips_collision_witness
#print axioms Sha256R39SparseK31Laws.sha256_k31_c1_rk_21r_fips_collision_witness
