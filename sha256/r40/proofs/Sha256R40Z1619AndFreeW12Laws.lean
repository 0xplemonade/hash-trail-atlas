/-
  Sha256R40Z1619AndFreeW12Laws.lean — Pure-Kernel Lean 4.35 Formalization of:
    (A) R=40 `r40-003(k=29)` `Z17_19` (`dA[17..19]=0`) & `Z16_19` (`dA[16..19]=0`) Exact Algebraic Laws
        + Constructive 40-Round Schedule & 23-Round (`Steps 17..39`) Unmodified FIPS-180-4 Collision Witness;
    (B) R=39 `K_31-Z2BIT` Exact 8-Branch `free_dw12` Theorem (`∀ W17 : BitVec 32`)
        + GPU-Discovered `HW=4` (`0x04042008`), `NAF=5` Top-16 (`0xfc0441f8`), `81x`-Dense (`0xfbfc3e28`),
        and `Z_TWIN` (`0x01fe0000`) Constructive Witnesses.

  Pure-kernel discipline: 0 sorry, 0 bv_decide, 0 native_decide, 0 maxHeartbeats/maxRecDepth overrides;
  all `#print axioms` strictly standard `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`.
-/

namespace Sha256R40Z1619AndFreeW12Laws

def ror32 (x : BitVec 32) (n : Nat) : BitVec 32 := x.rotateRight n
def S0 (x : BitVec 32) : BitVec 32 := ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22
def S1 (x : BitVec 32) : BitVec 32 := ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25
def s0 (x : BitVec 32) : BitVec 32 := ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)
def s1 (x : BitVec 32) : BitVec 32 := ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)
def ch32 (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ ((~~~x) &&& z)
def maj32 (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def popcount32 (x : BitVec 32) : Nat :=
  (List.range 32).foldl (fun acc i => acc + if x.getLsbD i then 1 else 0) 0

def K40 : Nat → BitVec 32
  | 0  => 0x428a2f98#32 | 1  => 0x71374491#32 | 2  => 0xb5c0fbcf#32 | 3  => 0xe9b5dba5#32
  | 4  => 0x3956c25b#32 | 5  => 0x59f111f1#32 | 6  => 0x923f82a4#32 | 7  => 0xab1c5ed5#32
  | 8  => 0xd807aa98#32 | 9  => 0x12835b01#32 | 10 => 0x243185be#32 | 11 => 0x550c7dc3#32
  | 12 => 0x72be5d74#32 | 13 => 0x80deb1fe#32 | 14 => 0x9bdc06a7#32 | 15 => 0xc19bf174#32
  | 16 => 0xe49b69c1#32 | 17 => 0xefbe4786#32 | 18 => 0x0fc19dc6#32 | 19 => 0x240ca1cc#32
  | 20 => 0x2de92c6f#32 | 21 => 0x4a7484aa#32 | 22 => 0x5cb0a9dc#32 | 23 => 0x76f988da#32
  | 24 => 0x983e5152#32 | 25 => 0xa831c66d#32 | 26 => 0xb00327c8#32 | 27 => 0xbf597fc7#32
  | 28 => 0xc6e00bf3#32 | 29 => 0xd5a79147#32 | 30 => 0x06ca6351#32 | 31 => 0x14292967#32
  | 32 => 0x27b70a85#32 | 33 => 0x2e1b2138#32 | 34 => 0x4d2c6dfc#32 | 35 => 0x53380d13#32
  | 36 => 0x650a7354#32 | 37 => 0x766a0abb#32 | 38 => 0x81c2c92e#32 | 39 => 0x92722c85#32
  | _  => 0#32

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
  (List.range n).foldl (fun acc j => stepSha acc (K40 (s_lo + j)) (W (s_lo + j))) st

def isShaSched (W : Nat → BitVec 32) (lo hi : Nat) : Prop :=
  ∀ t, lo ≤ t → t < hi → W t = s1 (W (t - 2)) + W (t - 7) + s0 (W (t - 15)) + W (t - 16)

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

private theorem bv32_add_neg_cancel (a : BitVec 32) : a + -a = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_zero]
  have := a.isLt; omega

private theorem bv32_sub_cancel_add (x y : BitVec 32) : (x + y) - y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv32_add_neg_cancel, BitVec.add_zero]

private theorem bv32_add_left_cancel {a b c : BitVec 32} (h : a + b = a + c) : b = c := by
  have := congrArg (fun x => x - a) h
  rw [BitVec.add_comm a b, BitVec.add_comm a c, bv32_sub_cancel_add, bv32_sub_cancel_add] at this
  exact this

private theorem bv32_add_right_cancel {a b c : BitVec 32} (h : a + c = b + c) : a = b := by
  have := congrArg (fun x => x - c) h
  rw [bv32_sub_cancel_add, bv32_sub_cancel_add] at this
  exact this

private theorem bv32_neg_add_eq (c d : BitVec 32) : -(c + d) = -c + -d := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_neg, BitVec.toNat_add]
  have := c.isLt; have := d.isLt; omega

private theorem bv32_sub_add_eq (a b c d : BitVec 32) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, bv32_neg_add_eq]
  ac_rfl

private theorem bv32_eq_sub_of_add_eq {a b c d : BitVec 32} (h : a + b = c + d) :
    a - c = d - b := by
  have h1 := congrArg (fun x => x + (-c) + (-b)) h
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  have hL : a + b + -c + -b = a + -c := by
    calc a + b + -c + -b = a + -c + (b + -b) := by ac_rfl
      _ = a + -c + 0#32 := by rw [bv32_add_neg_cancel]
      _ = a + -c := BitVec.add_zero _
  have hR : c + d + -c + -b = d + -b := by
    calc c + d + -c + -b = d + -b + (c + -c) := by ac_rfl
      _ = d + -b + 0#32 := by rw [bv32_add_neg_cancel]
      _ = d + -b := BitVec.add_zero _
  rw [hL, hR] at h1
  exact h1

private theorem bv32_sub_self_zero (a : BitVec 32) : a - a = 0#32 :=
  BitVec.sub_self a

private theorem bv32_sub_eq_zero_iff (a b : BitVec 32) : a - b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x + b) h
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using h1
  · intro h; subst h; exact BitVec.sub_self a

-- ============================================================================
-- PART A: R=40 `r40-003(k=29)` `Z17_19` & `Z16_19` Exact Theory + 23R Witness
-- ============================================================================

/-- Theorem 1 (Universal over all `BitVec 32` states):
    Exact `Z17_19` (`A_L[17..19] = A_R[17..19]`) Bridge Identity on `r40-003`.
    Under `S_29 == 0` (`A_L[21..28]=A_R[21..28]`, `E_L[25..28]=E_R[25..28]`), `E_L[22..23]=E_R[22..23]`,
    and common `W[21..24], W[26..27]`:
      1. `E_L[24] - E_R[24] = -(W_L[28] - W_R[28])`,
      2. `A_L[20] - A_R[20] = -(W_L[28] - W_R[28])`, and
      3. `A_L[17] = A_R[17]` iff
         `(S0 A20L - S0 A20R) + (maj32 A20L A19 A18 - maj32 A20R A19 A18)
            = (S1 E24L - S1 E24R) + (ch32 E24L E23 E22 - ch32 E24R E23 E22) + (W25L - W25R)`. -/
theorem r40_z1719_exact_bridge_law
    (A17L A17R A18 A19 A20L A20R A21 A22 A23 A24 : BitVec 32)
    (E21L E21R E22 E23 E24L E24R E25 E26 E27 E28 : BitVec 32)
    (W25L W25R W28L W28R : BitVec 32)
    (T1_21L T1_21R T1_24L T1_24R T1_25L T1_25R T1_28L T1_28R : BitVec 32)
    -- Step 28 (`A28, E28` equal, `A24..A27` equal, `E25..E27` equal):
    (hT1_28L : T1_28L = E24L + S1 E27 + ch32 E27 E26 E25 + K40 28 + W28L)
    (hT1_28R : T1_28R = E24R + S1 E27 + ch32 E27 E26 E25 + K40 28 + W28R)
    (hE28L : E28 = A24 + T1_28L)
    (hE28R : E28 = A24 + T1_28R)
    -- Step 25 (`A25, E25` equal, `A21..A24` equal, `E22, E23` equal):
    (hT1_25L : T1_25L = E21L + S1 E24L + ch32 E24L E23 E22 + K40 25 + W25L)
    (hT1_25R : T1_25R = E21R + S1 E24R + ch32 E24R E23 E22 + K40 25 + W25R)
    (hE25L : E25 = A21 + T1_25L)
    (hE25R : E25 = A21 + T1_25R)
    -- Step 24 (`A24` equal, `A21..A23` equal):
    (hA24L : A24 = T1_24L + (S0 A23 + maj32 A23 A22 A21))
    (hA24R : A24 = T1_24R + (S0 A23 + maj32 A23 A22 A21))
    (hE24L : E24L = A20L + T1_24L)
    (hE24R : E24R = A20R + T1_24R)
    -- Step 21 (`A21` equal, `A18, A19` equal):
    (hA21L : A21 = T1_21L + (S0 A20L + maj32 A20L A19 A18))
    (hA21R : A21 = T1_21R + (S0 A20R + maj32 A20R A19 A18))
    (hE21L : E21L = A17L + T1_21L)
    (hE21R : E21R = A17R + T1_21R) :
    E24L - E24R = W28R - W28L ∧
    A20L - A20R = W28R - W28L ∧
    (A17L = A17R ↔
      (S0 A20L - S0 A20R) + (maj32 A20L A19 A18 - maj32 A20R A19 A18) =
      (S1 E24L - S1 E24R) + (ch32 E24L E23 E22 - ch32 E24R E23 E22) + (W25L - W25R)) := by
  have hT1_28_eq : T1_28L = T1_28R := bv32_add_left_cancel (hE28L.symm.trans hE28R)
  have hE24_diff : E24L - E24R = W28R - W28L := by
    have hsum : (E24L + (S1 E27 + ch32 E27 E26 E25 + K40 28)) + W28L =
                (E24R + (S1 E27 + ch32 E27 E26 E25 + K40 28)) + W28R := by
      have h0 := hT1_28L.symm.trans (hT1_28_eq.trans hT1_28R)
      simpa only [BitVec.add_assoc] using h0
    have h1 := bv32_eq_sub_of_add_eq hsum
    rw [bv32_sub_add_eq, bv32_sub_self_zero, BitVec.add_zero] at h1
    exact h1
  have hT1_24_eq : T1_24L = T1_24R := bv32_add_right_cancel (hA24L.symm.trans hA24R)
  have hA20_diff : A20L - A20R = W28R - W28L := by
    have h1 : A20L - A20R = E24L - E24R := by
      rw [hE24L, hE24R, hT1_24_eq, bv32_sub_add_eq, bv32_sub_self_zero, BitVec.add_zero]
    exact h1.trans hE24_diff
  have hT1_25_eq : T1_25L = T1_25R := bv32_add_left_cancel (hE25L.symm.trans hE25R)
  refine ⟨hE24_diff, hA20_diff, ?_⟩
  -- Step 25 difference: E21R - E21L = dS1_24 + dCh_25 + dW25
  have h25_raw : (E21L + (S1 E24L + ch32 E24L E23 E22 + W25L)) + K40 25 =
                 (E21R + (S1 E24R + ch32 E24R E23 E22 + W25R)) + K40 25 := by
    have h0 := hT1_25L.symm.trans (hT1_25_eq.trans hT1_25R)
    have hrL : E21L + S1 E24L + ch32 E24L E23 E22 + K40 25 + W25L =
               (E21L + (S1 E24L + ch32 E24L E23 E22 + W25L)) + K40 25 := by
      simp only [BitVec.add_assoc]; rw [BitVec.add_comm (K40 25) W25L]
    have hrR : E21R + S1 E24R + ch32 E24R E23 E22 + K40 25 + W25R =
               (E21R + (S1 E24R + ch32 E24R E23 E22 + W25R)) + K40 25 := by
      simp only [BitVec.add_assoc]; rw [BitVec.add_comm (K40 25) W25R]
    rw [← hrL, ← hrR]; exact h0
  have h25_eq := bv32_add_right_cancel h25_raw
  have hE21_neg : E21R - E21L =
      (S1 E24L - S1 E24R) + (ch32 E24L E23 E22 - ch32 E24R E23 E22) + (W25L - W25R) := by
    have h1 := bv32_eq_sub_of_add_eq h25_eq.symm
    rw [bv32_sub_add_eq, bv32_sub_add_eq] at h1
    exact h1
  -- Step 21 difference: T1_21R - T1_21L = dS0_20 + dMaj_21
  have hT1_21_neg : T1_21R - T1_21L =
      (S0 A20L - S0 A20R) + (maj32 A20L A19 A18 - maj32 A20R A19 A18) := by
    have h1 := bv32_eq_sub_of_add_eq (hA21R.symm.trans hA21L)
    rw [bv32_sub_add_eq] at h1
    exact h1
  -- E21R - E21L = (A17R - A17L) + (T1_21R - T1_21L)
  have hlink : E21R - E21L = (A17R - A17L) + (T1_21R - T1_21L) := by
    rw [hE21L, hE21R, bv32_sub_add_eq]
  rw [← hT1_21_neg, ← hE21_neg, hlink]
  constructor
  · intro hA17
    subst hA17
    rw [bv32_sub_self_zero, BitVec.zero_add]
  · intro hEq
    have h0 : 0#32 + (T1_21R - T1_21L) = (A17R - A17L) + (T1_21R - T1_21L) := by
      rw [BitVec.zero_add]; exact hEq
    have hz : A17R - A17L = 0#32 := (bv32_add_right_cancel h0).symm
    exact ((bv32_sub_eq_zero_iff A17R A17L).mp hz).symm

/-- Theorem 2 (Universal over all `BitVec 32` states):
    Under `Z16_19` (`A_L[16..19] = A_R[16..19]`), Step 20 has zero `dT2[20]` and forces
    exact equality `E_L[20] - E_R[20] = A_L[20] - A_R[20]` (collapsing `dE[20]` to the
    single-bit carrier `-2^29`!). -/
theorem r40_z1619_step20_single_bit_e20_law
    (A16 A17 A18 A19 A20L A20R E20L E20R T1_20L T1_20R : BitVec 32)
    (hA20L : A20L = T1_20L + (S0 A19 + maj32 A19 A18 A17))
    (hA20R : A20R = T1_20R + (S0 A19 + maj32 A19 A18 A17))
    (hE20L : E20L = A16 + T1_20L)
    (hE20R : E20R = A16 + T1_20R) :
    E20L - E20R = A20L - A20R := by
  rw [hA20L, hA20R, hE20L, hE20R, bv32_sub_add_eq, bv32_sub_self_zero, BitVec.zero_add,
      bv32_sub_add_eq, bv32_sub_self_zero, BitVec.add_zero]

-- Concrete 40-round `r40-003(k=29)` `Z16_19` schedule pair from `z16_19_steps17_39_witness.json`:
def W_z1619_L : Nat → BitVec 32
  | 0  => 0x3f669def#32 | 1  => 0xd8cde98f#32 | 2  => 0x0256de4a#32 | 3  => 0xcac7c18a#32
  | 4  => 0xcae87e06#32 | 5  => 0x9f8b233f#32 | 6  => 0x966a4031#32 | 7  => 0x2cf667dc#32
  | 8  => 0x3515c273#32 | 9  => 0xc0f87dff#32 | 10 => 0x3674b203#32 | 11 => 0x837713e0#32
  | 12 => 0xf0cf38fc#32 | 13 => 0x6efc4bdf#32 | 14 => 0xb5fc0195#32 | 15 => 0x00000000#32
  | 16 => 0x00000000#32 | 17 => 0x331f9272#32 | 18 => 0x827db72d#32 | 19 => 0x025c0014#32
  | 20 => 0x4b3a4dc4#32 | 21 => 0xb77d3455#32 | 22 => 0x29e2cda3#32 | 23 => 0xf9d87887#32
  | 24 => 0xa085eddd#32 | 25 => 0xa3065dae#32 | 26 => 0x99de23c6#32 | 27 => 0xddc2eb75#32
  | 28 => 0x20000000#32 | 29 => 0xff7354b3#32 | 30 => 0xafdc8e1c#32 | 31 => 0x61764a5f#32
  | 32 => 0x8085d491#32 | 33 => 0xdff9e453#32 | 34 => 0xd985ac5e#32 | 35 => 0x03709a7b#32
  | 36 => 0x9ed4aa4d#32 | 37 => 0xb5d356b8#32 | 38 => 0x5a8b2333#32 | 39 => 0x102b63df#32
  | _  => 0#32

def W_z1619_R : Nat → BitVec 32
  | 0  => 0x3f669def#32 | 1  => 0xd8cde98f#32 | 2  => 0x0256de4a#32 | 3  => 0xcac7c18a#32
  | 4  => 0xcae87e06#32 | 5  => 0x9f8b233f#32 | 6  => 0x966a4031#32 | 7  => 0x2cf667dc#32
  | 8  => 0x3515c273#32 | 9  => 0xb977a479#32 | 10 => 0x22134be3#32 | 11 => 0x7fb71be0#32
  | 12 => 0x78a5ee01#32 | 13 => 0x73e37a15#32 | 14 => 0xb6041595#32 | 15 => 0x00000000#32
  | 16 => 0x00000000#32 | 17 => 0x1ebe2c52#32 | 18 => 0x7ebdbf2d#32 | 19 => 0x225c0014#32
  | 20 => 0x4b3a4dc4#32 | 21 => 0xb77d3455#32 | 22 => 0x29e2cda3#32 | 23 => 0xf9d87887#32
  | 24 => 0xa085eddd#32 | 25 => 0x7ca160de#32 | 26 => 0x99de23c6#32 | 27 => 0xddc2eb75#32
  | 28 => 0x00000000#32 | 29 => 0xff7354b3#32 | 30 => 0xafdc8e1c#32 | 31 => 0x61764a5f#32
  | 32 => 0x8085d491#32 | 33 => 0xdff9e453#32 | 34 => 0xd985ac5e#32 | 35 => 0x03709a7b#32
  | 36 => 0x9ed4aa4d#32 | 37 => 0xb5d356b8#32 | 38 => 0x5a8b2333#32 | 39 => 0x102b63df#32
  | _  => 0#32

private def isR40Support (t : Nat) : Bool :=
  t == 9 || t == 10 || t == 11 || t == 12 || t == 13 || t == 14 ||
  t == 17 || t == 18 || t == 19 || t == 25 || t == 28

/-- Theorem 3: Complete 40-round unmodified FIPS-180-4 `r40-003(k=29)` message schedule witness
    supporting `Z16_19` (`dW[19] = -2^29`, `dW[28] = +2^29`, exact 11-word support, `dW[29..39] = 0`). -/
theorem r40_z1619_40r_schedule_witness :
    isShaSched W_z1619_L 16 40 ∧
    isShaSched W_z1619_R 16 40 ∧
    W_z1619_L 19 - W_z1619_R 19 = 0xe0000000#32 ∧
    W_z1619_L 28 - W_z1619_R 28 = 0x20000000#32 ∧
    (∀ t, t < 40 → (W_z1619_L t != W_z1619_R t) = isR40Support t) := by
  have hL : ∀ j : Fin 24, W_z1619_L (16 + j.val) =
      s1 (W_z1619_L (16 + j.val - 2)) + W_z1619_L (16 + j.val - 7) +
      s0 (W_z1619_L (16 + j.val - 15)) + W_z1619_L (16 + j.val - 16) := by decide
  have hR : ∀ j : Fin 24, W_z1619_R (16 + j.val) =
      s1 (W_z1619_R (16 + j.val - 2)) + W_z1619_R (16 + j.val - 7) +
      s0 (W_z1619_R (16 + j.val - 15)) + W_z1619_R (16 + j.val - 16) := by decide
  have hsup : ∀ j : Fin 40, (W_z1619_L j.val != W_z1619_R j.val) = isR40Support j.val := by decide
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · intro t hlo hhi
    have := hL ⟨t - 16, by omega⟩
    have heq : 16 + (t - 16) = t := by omega
    rw [heq] at this; exact this
  · intro t hlo hhi
    have := hR ⟨t - 16, by omega⟩
    have heq : 16 + (t - 16) = t := by omega
    rw [heq] at this; exact this
  · intro t ht; exact hsup ⟨t, ht⟩

def S16_z1619_L : ShaState8 :=
  ⟨0x5f8c8067#32, 0x1de9fc64#32, 0x811f3a4e#32, 0x7533caf6#32,
   0x0a41035a#32, 0x9a547e47#32, 0x50184f39#32, 0xdc0efbcb#32⟩

def S16_z1619_R : ShaState8 :=
  ⟨0x5f8c8067#32, 0xfdf9e3e4#32, 0xbde288b7#32, 0xe73be7cb#32,
   0x275f7618#32, 0xdfb3e624#32, 0x6f95ff4e#32, 0x32a13f8a#32⟩

private theorem runFrom_list1 : List.range 1 = [0] := rfl
private theorem runFrom_list2 : List.range 2 = [0, 1] := rfl
private theorem runFrom_list3 : List.range 3 = [0, 1, 2] := rfl
private theorem runFrom_list4 : List.range 4 = [0, 1, 2, 3] := rfl
private theorem runFrom_list6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
private theorem runFrom_list7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
private theorem runFrom_list12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl

private def st17L : ShaState8 := ⟨0x8194feb7#32, 0x5f8c8067#32, 0x1de9fc64#32, 0x811f3a4e#32, 0xf262d044#32, 0x0a41035a#32, 0x9a547e47#32, 0x50184f39#32⟩
private def st18L : ShaState8 := ⟨0x7a9ca144#32, 0x8194feb7#32, 0x5f8c8067#32, 0x1de9fc64#32, 0x980af21f#32, 0xf262d044#32, 0x0a41035a#32, 0x9a547e47#32⟩
private def st19L : ShaState8 := ⟨0x4d89a48a#32, 0x7a9ca144#32, 0x8194feb7#32, 0x5f8c8067#32, 0xa9d51329#32, 0x980af21f#32, 0xf262d044#32, 0x0a41035a#32⟩
private def st20L : ShaState8 := ⟨0x61e21af3#32, 0x4d89a48a#32, 0x7a9ca144#32, 0x8194feb7#32, 0xe62fca7b#32, 0xa9d51329#32, 0x980af21f#32, 0xf262d044#32⟩
private def st21L : ShaState8 := ⟨0x546be780#32, 0x61e21af3#32, 0x4d89a48a#32, 0x7a9ca144#32, 0xe4f0014a#32, 0xe62fca7b#32, 0xa9d51329#32, 0x980af21f#32⟩
private def st22L : ShaState8 := ⟨0x530579f0#32, 0x546be780#32, 0x61e21af3#32, 0x4d89a48a#32, 0x013018c4#32, 0xe4f0014a#32, 0xe62fca7b#32, 0xa9d51329#32⟩
private def st23L : ShaState8 := ⟨0xb176de70#32, 0x530579f0#32, 0x546be780#32, 0x61e21af3#32, 0xdef8ffef#32, 0x013018c4#32, 0xe4f0014a#32, 0xe62fca7b#32⟩
private def st24L : ShaState8 := ⟨0xd42dec5c#32, 0xb176de70#32, 0x530579f0#32, 0x546be780#32, 0xe0060870#32, 0xdef8ffef#32, 0x013018c4#32, 0xe4f0014a#32⟩
private def st25L : ShaState8 := ⟨0x71730471#32, 0xd42dec5c#32, 0xb176de70#32, 0x530579f0#32, 0x145c4659#32, 0xe0060870#32, 0xdef8ffef#32, 0x013018c4#32⟩
private def st26L : ShaState8 := ⟨0x3c455014#32, 0x71730471#32, 0xd42dec5c#32, 0xb176de70#32, 0xea0c6e53#32, 0x145c4659#32, 0xe0060870#32, 0xdef8ffef#32⟩
private def st27L : ShaState8 := ⟨0x0f5c368f#32, 0x3c455014#32, 0x71730471#32, 0xd42dec5c#32, 0xb17ce9cd#32, 0xea0c6e53#32, 0x145c4659#32, 0xe0060870#32⟩
private def st28L : ShaState8 := ⟨0x60c41d2a#32, 0x0f5c368f#32, 0x3c455014#32, 0x71730471#32, 0xf027a9f2#32, 0xb17ce9cd#32, 0xea0c6e53#32, 0x145c4659#32⟩

private def st17R : ShaState8 := ⟨0x8194feb7#32, 0x5f8c8067#32, 0xfdf9e3e4#32, 0xbde288b7#32, 0x84102498#32, 0x275f7618#32, 0xdfb3e624#32, 0x6f95ff4e#32⟩
private def st18R : ShaState8 := ⟨0x7a9ca144#32, 0x8194feb7#32, 0x5f8c8067#32, 0xfdf9e3e4#32, 0x14be5a08#32, 0x84102498#32, 0x275f7618#32, 0xdfb3e624#32⟩
private def st19R : ShaState8 := ⟨0x4d89a48a#32, 0x7a9ca144#32, 0x8194feb7#32, 0x5f8c8067#32, 0x89e4faa9#32, 0x14be5a08#32, 0x84102498#32, 0x275f7618#32⟩
private def st20R : ShaState8 := ⟨0x81e21af3#32, 0x4d89a48a#32, 0x7a9ca144#32, 0x8194feb7#32, 0x062fca7b#32, 0x89e4faa9#32, 0x14be5a08#32, 0x84102498#32⟩
private def st21R : ShaState8 := ⟨0x546be780#32, 0x81e21af3#32, 0x4d89a48a#32, 0x7a9ca144#32, 0xcce8fdca#32, 0x062fca7b#32, 0x89e4faa9#32, 0x14be5a08#32⟩
private def st22R : ShaState8 := ⟨0x530579f0#32, 0x546be780#32, 0x81e21af3#32, 0x4d89a48a#32, 0x013018c4#32, 0xcce8fdca#32, 0x062fca7b#32, 0x89e4faa9#32⟩
private def st23R : ShaState8 := ⟨0xb176de70#32, 0x530579f0#32, 0x546be780#32, 0x81e21af3#32, 0xdef8ffef#32, 0x013018c4#32, 0xcce8fdca#32, 0x062fca7b#32⟩
private def st24R : ShaState8 := ⟨0xd42dec5c#32, 0xb176de70#32, 0x530579f0#32, 0x546be780#32, 0x00060870#32, 0xdef8ffef#32, 0x013018c4#32, 0xcce8fdca#32⟩
private def st25R : ShaState8 := ⟨0x71730471#32, 0xd42dec5c#32, 0xb176de70#32, 0x530579f0#32, 0x145c4659#32, 0x00060870#32, 0xdef8ffef#32, 0x013018c4#32⟩
private def st26R : ShaState8 := ⟨0x3c455014#32, 0x71730471#32, 0xd42dec5c#32, 0xb176de70#32, 0xea0c6e53#32, 0x145c4659#32, 0x00060870#32, 0xdef8ffef#32⟩
private def st27R : ShaState8 := ⟨0x0f5c368f#32, 0x3c455014#32, 0x71730471#32, 0xd42dec5c#32, 0xb17ce9cd#32, 0xea0c6e53#32, 0x145c4659#32, 0x00060870#32⟩
private def st28R : ShaState8 := ⟨0x60c41d2a#32, 0x0f5c368f#32, 0x3c455014#32, 0x71730471#32, 0xf027a9f2#32, 0xb17ce9cd#32, 0xea0c6e53#32, 0x145c4659#32⟩

/-- Theorem 4 (Constructive 23-Round Unmodified FIPS-180-4 `Z16_19` Collision Witness):
    Reverses the `r40_003_k29_f40` `dA[17] ≠ 0` obstruction by constructing a concrete 40-round
    `r40-003(k=29)` schedule pair and Steps `17..39` unmodified FIPS-180-4 trajectory with:
      - FOUR consecutive zero-`A` steps `A_L[16..19] = A_R[16..19]` (`Z16_19`),
      - Single-bit `dA[20] = dE[20] = -2^29`,
      - Zero `dE[22] = dE[23] = 0`, and
      - Exact 23-round collision `runFrom S16_L W_L 17 23 = runFrom S16_R W_R 17 23`. -/
theorem r40_z1619_23r_fips_collision_witness :
    S16_z1619_L ≠ S16_z1619_R ∧
    S16_z1619_L.a = S16_z1619_R.a ∧
    (runFrom S16_z1619_L W_z1619_L 17 1).a = (runFrom S16_z1619_R W_z1619_R 17 1).a ∧
    (runFrom S16_z1619_L W_z1619_L 17 2).a = (runFrom S16_z1619_R W_z1619_R 17 2).a ∧
    (runFrom S16_z1619_L W_z1619_L 17 3).a = (runFrom S16_z1619_R W_z1619_R 17 3).a ∧
    (runFrom S16_z1619_L W_z1619_L 17 4).a - (runFrom S16_z1619_R W_z1619_R 17 4).a = 0xe0000000#32 ∧
    (runFrom S16_z1619_L W_z1619_L 17 4).e - (runFrom S16_z1619_R W_z1619_R 17 4).e = 0xe0000000#32 ∧
    (runFrom S16_z1619_L W_z1619_L 17 6).e = (runFrom S16_z1619_R W_z1619_R 17 6).e ∧
    (runFrom S16_z1619_L W_z1619_L 17 7).e = (runFrom S16_z1619_R W_z1619_R 17 7).e ∧
    runFrom S16_z1619_L W_z1619_L 17 23 = runFrom S16_z1619_R W_z1619_R 17 23 := by
  have h17L : stepSha S16_z1619_L (K40 17) (W_z1619_L 17) = st17L := by decide
  have h18L : stepSha st17L (K40 18) (W_z1619_L 18) = st18L := by decide
  have h19L : stepSha st18L (K40 19) (W_z1619_L 19) = st19L := by decide
  have h20L : stepSha st19L (K40 20) (W_z1619_L 20) = st20L := by decide
  have h21L : stepSha st20L (K40 21) (W_z1619_L 21) = st21L := by decide
  have h22L : stepSha st21L (K40 22) (W_z1619_L 22) = st22L := by decide
  have h23L : stepSha st22L (K40 23) (W_z1619_L 23) = st23L := by decide
  have h24L : stepSha st23L (K40 24) (W_z1619_L 24) = st24L := by decide
  have h25L : stepSha st24L (K40 25) (W_z1619_L 25) = st25L := by decide
  have h26L : stepSha st25L (K40 26) (W_z1619_L 26) = st26L := by decide
  have h27L : stepSha st26L (K40 27) (W_z1619_L 27) = st27L := by decide
  have h28L : stepSha st27L (K40 28) (W_z1619_L 28) = st28L := by decide

  have h17R : stepSha S16_z1619_R (K40 17) (W_z1619_R 17) = st17R := by decide
  have h18R : stepSha st17R (K40 18) (W_z1619_R 18) = st18R := by decide
  have h19R : stepSha st18R (K40 19) (W_z1619_R 19) = st19R := by decide
  have h20R : stepSha st19R (K40 20) (W_z1619_R 20) = st20R := by decide
  have h21R : stepSha st20R (K40 21) (W_z1619_R 21) = st21R := by decide
  have h22R : stepSha st21R (K40 22) (W_z1619_R 22) = st22R := by decide
  have h23R : stepSha st22R (K40 23) (W_z1619_R 23) = st23R := by decide
  have h24R : stepSha st23R (K40 24) (W_z1619_R 24) = st24R := by decide
  have h25R : stepSha st24R (K40 25) (W_z1619_R 25) = st25R := by decide
  have h26R : stepSha st25R (K40 26) (W_z1619_R 26) = st26R := by decide
  have h27R : stepSha st26R (K40 27) (W_z1619_R 27) = st27R := by decide
  have h28R : stepSha st27R (K40 28) (W_z1619_R 28) = st28R := by decide

  have r1L : runFrom S16_z1619_L W_z1619_L 17 1 = st17L := by
    unfold runFrom; rw [runFrom_list1]; simp only [List.foldl_cons, List.foldl_nil]; exact h17L
  have r1R : runFrom S16_z1619_R W_z1619_R 17 1 = st17R := by
    unfold runFrom; rw [runFrom_list1]; simp only [List.foldl_cons, List.foldl_nil]; exact h17R
  have r2L : runFrom S16_z1619_L W_z1619_L 17 2 = st18L := by
    unfold runFrom; rw [runFrom_list2]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17L, h18L]
  have r2R : runFrom S16_z1619_R W_z1619_R 17 2 = st18R := by
    unfold runFrom; rw [runFrom_list2]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17R, h18R]
  have r3L : runFrom S16_z1619_L W_z1619_L 17 3 = st19L := by
    unfold runFrom; rw [runFrom_list3]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17L, h18L, h19L]
  have r3R : runFrom S16_z1619_R W_z1619_R 17 3 = st19R := by
    unfold runFrom; rw [runFrom_list3]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17R, h18R, h19R]
  have r4L : runFrom S16_z1619_L W_z1619_L 17 4 = st20L := by
    unfold runFrom; rw [runFrom_list4]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17L, h18L, h19L, h20L]
  have r4R : runFrom S16_z1619_R W_z1619_R 17 4 = st20R := by
    unfold runFrom; rw [runFrom_list4]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17R, h18R, h19R, h20R]
  have r6L : runFrom S16_z1619_L W_z1619_L 17 6 = st22L := by
    unfold runFrom; rw [runFrom_list6]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17L, h18L, h19L, h20L, h21L, h22L]
  have r6R : runFrom S16_z1619_R W_z1619_R 17 6 = st22R := by
    unfold runFrom; rw [runFrom_list6]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17R, h18R, h19R, h20R, h21R, h22R]
  have r7L : runFrom S16_z1619_L W_z1619_L 17 7 = st23L := by
    unfold runFrom; rw [runFrom_list7]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17L, h18L, h19L, h20L, h21L, h22L, h23L]
  have r7R : runFrom S16_z1619_R W_z1619_R 17 7 = st23R := by
    unfold runFrom; rw [runFrom_list7]; simp only [List.foldl_cons, List.foldl_nil]; rw [h17R, h18R, h19R, h20R, h21R, h22R, h23R]
  have r12L : runFrom S16_z1619_L W_z1619_L 17 12 = st28L := by
    unfold runFrom; rw [runFrom_list12]; simp only [List.foldl_cons, List.foldl_nil]
    rw [h17L, h18L, h19L, h20L, h21L, h22L, h23L, h24L, h25L, h26L, h27L, h28L]
  have r12R : runFrom S16_z1619_R W_z1619_R 17 12 = st28R := by
    unfold runFrom; rw [runFrom_list12]; simp only [List.foldl_cons, List.foldl_nil]
    rw [h17R, h18R, h19R, h20R, h21R, h22R, h23R, h24R, h25R, h26R, h27R, h28R]
  have h12 : runFrom S16_z1619_L W_z1619_L 17 12 = runFrom S16_z1619_R W_z1619_R 17 12 := by
    rw [r12L, r12R]; decide
  have htail : ∀ j, j < 11 → W_z1619_L (29 + j) = W_z1619_R (29 + j) := by
    intro j hj
    have hfin : ∀ i : Fin 11, W_z1619_L (29 + i.val) = W_z1619_R (29 + i.val) := by decide
    exact hfin ⟨j, hj⟩

  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r1L, r1R]; decide
  · rw [r2L, r2R]; decide
  · rw [r3L, r3R]; decide
  · rw [r4L, r4R]; decide
  · rw [r4L, r4R]; decide
  · rw [r6L, r6R]; decide
  · rw [r7L, r7R]; decide
  · rw [show (23 : Nat) = 12 + 11 by rfl, runFrom_split, runFrom_split, h12]
    exact runFrom_congr _ W_z1619_L W_z1619_R 29 11 htail

-- ============================================================================
-- PART B: R=39 `K_31-Z2BIT` Exact 8-Branch `free_dw12` Theorem & Witnesses
-- ============================================================================

private theorem ror32_xor (x y : BitVec 32) (n : Nat) :
    ror32 (x ^^^ y) n = ror32 x n ^^^ ror32 y n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ror32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem shr32_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_ushiftRight]

private theorem s1_xor (x y : BitVec 32) : s1 (x ^^^ y) = s1 x ^^^ s1 y := by
  unfold s1
  rw [ror32_xor, ror32_xor, shr32_xor]
  ac_rfl

/-- Theorem 5 (Universal over all `2^32` inputs `w`):
    Flipping the MSB of `w` flips exactly bits `{12, 14, 21}` (`0x00205000`) of `s1 w`. -/
theorem sha256_s1_msb_xor_exact (w : BitVec 32) :
    s1 (w ^^^ 0x80000000#32) ^^^ s1 w = 0x00205000#32 := by
  rw [s1_xor]
  have h1 : s1 0x80000000#32 = 0x00205000#32 := by decide
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_xor]
  cases (s1 w).getLsbD i <;> cases (0x00205000#32 : BitVec 32).getLsbD i <;> rfl

private theorem bv32_bit_mask_getLsbD (k i : Nat) (hk : k < 32) (hi : i < 32) :
    (1#32 <<< k : BitVec 32).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hik : i = k
  · subst hik; simp
  · by_cases hlt : i < k
    · simp [show ¬(k ≤ i) by omega, hik]
    · have hne : i - k ≠ 0 := by omega
      simp [BitVec.getLsbD_one, hne, hik]

private theorem bv32_sub_xor_single_bit (y : BitVec 32) (k : Nat) (hk : k < 32) :
    y - (y ^^^ (1#32 <<< k)) = if y.getLsbD k then (1#32 <<< k) else -(1#32 <<< k) := by
  cases hb : y.getLsbD k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hdisj : y &&& (1#32 <<< k) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, bv32_bit_mask_getLsbD k i hk hi]
      by_cases hik : i = k
      · subst hik; simp [hb]
      · simp [hik]
    have hEq : y ^^^ (1#32 <<< k) = y + (1#32 <<< k) := by
      rw [BitVec.add_eq_or_of_and_eq_zero y (1#32 <<< k) hdisj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, bv32_bit_mask_getLsbD k i hk hi]
      by_cases hik : i = k
      · subst hik; simp [hb]
      · simp [hik]
    rw [hEq, BitVec.sub_eq_add_neg, bv32_neg_add_eq]
    calc y + (-y + -(1#32 <<< k)) = (y + -y) + -(1#32 <<< k) := by ac_rfl
      _ = 0#32 + -(1#32 <<< k) := by rw [bv32_add_neg_cancel]
      _ = -(1#32 <<< k) := BitVec.zero_add _
  · simp only [↓reduceIte]
    have hdisj : (y ^^^ (1#32 <<< k)) &&& (1#32 <<< k) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
        bv32_bit_mask_getLsbD k i hk hi]
      by_cases hik : i = k
      · subst hik; simp [hb]
      · simp [hik]
    have hadd : (y ^^^ (1#32 <<< k)) + (1#32 <<< k) = y := by
      rw [BitVec.add_eq_or_of_and_eq_zero (y ^^^ (1#32 <<< k)) (1#32 <<< k) hdisj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, bv32_bit_mask_getLsbD k i hk hi]
      by_cases hik : i = k
      · subst hik; simp [hb]
      · simp [hik]
    calc y - (y ^^^ (1#32 <<< k)) = ((1#32 <<< k) + (y ^^^ (1#32 <<< k))) - (y ^^^ (1#32 <<< k)) := by
            rw [BitVec.add_comm, hadd]
      _ = 1#32 <<< k := bv32_sub_cancel_add _ _

/-- Theorem 6 (Universal over all `2^32` inputs `w17 : BitVec 32`):
    Exact 8-branch `free_dw12` identity for `t = 19` (`dW[12] = s1(W17_L) - s1(W17_L ^^^ H)`):
    proves `add_sparse_bits(WL[12], 0xffdfb000, {13: p12, 15: p14, 22: p21})` is an exact
    algebraic identity over ALL `2^32` values of `W[17]` (freeing `+3` bits on `W[17]` and
    unlocking all 8 `dW[12]` branches including `0xffe03000` and `0xffdfd000`). -/
theorem sha256_k31_free_dw12_8branch_exact (w17 : BitVec 32) :
    let p21 := w17.getLsbD 6 ^^ w17.getLsbD 8 ^^ w17.getLsbD 31
    let p14 := w17.getLsbD 31 ^^ w17.getLsbD 1 ^^ w17.getLsbD 24
    let p12 := w17.getLsbD 29 ^^ w17.getLsbD 31 ^^ w17.getLsbD 22
    s1 w17 - s1 (w17 ^^^ 0x80000000#32) =
      0xffdfb000#32 +
        (if p21 then 0x00400000#32 else 0#32) +
        (if p14 then 0x00008000#32 else 0#32) +
        (if p12 then 0x00002000#32 else 0#32) := by
  intro p21 p14 p12
  have hxor : s1 (w17 ^^^ 0x80000000#32) = s1 w17 ^^^ 0x00205000#32 := by
    have h := congrArg (fun v => v ^^^ s1 w17) (sha256_s1_msb_xor_exact w17)
    have hL : s1 (w17 ^^^ 0x80000000#32) ^^^ s1 w17 ^^^ s1 w17 = s1 (w17 ^^^ 0x80000000#32) := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hL, BitVec.xor_comm 0x00205000#32 (s1 w17)] at h
    exact h
  rw [hxor]
  let y := s1 w17
  let y1 := y ^^^ (1#32 <<< 21)
  let y2 := y1 ^^^ (1#32 <<< 14)
  let y3 := y2 ^^^ (1#32 <<< 12)
  have hsplit : y ^^^ 0x00205000#32 = y3 := by
    have hm : (0x00205000#32 : BitVec 32) = ((1#32 <<< 21) ^^^ (1#32 <<< 14)) ^^^ (1#32 <<< 12) := by decide
    change y ^^^ 0x00205000#32 = ((y ^^^ (1#32 <<< 21)) ^^^ (1#32 <<< 14)) ^^^ (1#32 <<< 12)
    rw [hm]; ac_rfl
  change y - (y ^^^ 0x00205000#32) = _
  rw [hsplit]
  have htelesc : y - y3 = (y - y1) + (y1 - y2) + (y2 - y3) := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
    calc y + -y3 = y + -y3 + (y1 + -y1) + (y2 + -y2) := by
            rw [bv32_add_neg_cancel, bv32_add_neg_cancel, BitVec.add_zero, BitVec.add_zero]
      _ = y + -y1 + (y1 + -y2) + (y2 + -y3) := by ac_rfl
  rw [htelesc]
  have hd21 : y - y1 = if y.getLsbD 21 then (1#32 <<< 21) else -(1#32 <<< 21) :=
    bv32_sub_xor_single_bit y 21 (by omega)
  have hd14 : y1 - y2 = if y1.getLsbD 14 then (1#32 <<< 14) else -(1#32 <<< 14) :=
    bv32_sub_xor_single_bit y1 14 (by omega)
  have hd12 : y2 - y3 = if y2.getLsbD 12 then (1#32 <<< 12) else -(1#32 <<< 12) :=
    bv32_sub_xor_single_bit y2 12 (by omega)
  have hy1_14 : y1.getLsbD 14 = y.getLsbD 14 := by
    change (y ^^^ (1#32 <<< 21)).getLsbD 14 = y.getLsbD 14
    simp
  have hy2_12 : y2.getLsbD 12 = y.getLsbD 12 := by
    change ((y ^^^ (1#32 <<< 21)) ^^^ (1#32 <<< 14)).getLsbD 12 = y.getLsbD 12
    simp
  have hp21 : y.getLsbD 21 = p21 := by
    change (ror32 w17 17 ^^^ ror32 w17 19 ^^^ (w17 >>> 10)).getLsbD 21 =
      (w17.getLsbD 6 ^^ w17.getLsbD 8 ^^ w17.getLsbD 31)
    simp [ror32]
  have hp14 : y.getLsbD 14 = p14 := by
    change (ror32 w17 17 ^^^ ror32 w17 19 ^^^ (w17 >>> 10)).getLsbD 14 =
      (w17.getLsbD 31 ^^ w17.getLsbD 1 ^^ w17.getLsbD 24)
    simp [ror32]
  have hp12 : y.getLsbD 12 = p12 := by
    change (ror32 w17 17 ^^^ ror32 w17 19 ^^^ (w17 >>> 10)).getLsbD 12 =
      (w17.getLsbD 29 ^^ w17.getLsbD 31 ^^ w17.getLsbD 22)
    simp [ror32]
  rw [hd21, hd14, hd12, hy1_14, hy2_12, hp21, hp14, hp12]
  cases p21 <;> cases p14 <;> cases p12 <;> decide

/-- Theorem 7: GPU-discovered global minimum-weight `HW = 4` (`NAF = 4`) `dW[11] = 0x04042008`
    (`+2^26 + 2^18 + 2^13 + 2^3`) witness on `dW[9] = 0x0f002000` hitting `+Z_NEW = 0x02020000`. -/
theorem sha256_k31_z2bit_hw4_dw11_witness :
    let w16 : BitVec 32 := 0xd24da81f#32
    let dW9 : BitVec 32 := 0x0f002000#32
    let dW11 := s1 w16 - s1 (w16 + dW9)
    s0 (w16 + dW9) - s0 w16 = 0x02020000#32 ∧
    dW11 = 0x04042008#32 ∧
    popcount32 dW11 = 4 := by
  decide

/-- Theorem 8: GPU `#1` `NAF = 5` Top-16 R26 Champion Quadruple Witness (`dW[11] = 0xfc0441f8`,
    `dW[12] = 0xffe03000`, `dW[9] = 0x0f002000`), simultaneously satisfying `t = 31` (`+Z_NEW`),
    `t = 18` (`-ds1(W16) = dW11`), `t = 27` (`-ds0(W12) = dW11`), and `t = 26` (`dW[26] = H`
    at the `2^-7.15` top-16 peak `-T26 = 0xbfff7f41`). -/
theorem sha256_k31_z2bit_naf5_top16_triple_witness :
    let dW9  : BitVec 32 := 0x0f002000#32
    let dW12 : BitVec 32 := 0xffe03000#32
    let dW11 : BitVec 32 := 0xfc0441f8#32
    let dW24 : BitVec 32 := 0xfdfe0000#32
    let w16  : BitVec 32 := 0x1e703460#32
    let w12  : BitVec 32 := 0x9bd5a61a#32
    let w11  : BitVec 32 := 0x51f44685#32
    let w24  : BitVec 32 := 0xb2ae3f93#32
    s0 (w16 + dW9) - s0 w16 = 0x02020000#32 ∧
    s1 w16 - s1 (w16 + dW9) = dW11 ∧
    s0 w12 - s0 (w12 + dW12) = dW11 ∧
    (s0 (w11 + dW11) - s0 w11) + (s1 (w24 + dW24) - s1 w24) = 0x80000000#32 ∧
    s0 (w11 + dW11) - s0 w11 = 0xbfff7f41#32 := by
  decide

/-- Theorem 9: GPU `81x`-Denser `W[12]` Champion Quadruple Witness (`dW[11] = 0xfbfc3e28`,
    `dW[12] = 0xffe03000`, `dW[9] = 0x0f002000`), hitting all four `t = 31, 18, 27, 26`
    equations at the `2^-7.15` top-16 R26 peak (`-T26 = 0x3fff80bf`). -/
theorem sha256_k31_z2bit_dense81x_top16_triple_witness :
    let dW9  : BitVec 32 := 0x0f002000#32
    let dW12 : BitVec 32 := 0xffe03000#32
    let dW11 : BitVec 32 := 0xfbfc3e28#32
    let dW24 : BitVec 32 := 0xfdfe0000#32
    let w16  : BitVec 32 := 0x12903050#32
    let w12  : BitVec 32 := 0x79e2093d#32
    let w11  : BitVec 32 := 0x112a596d#32
    let w24  : BitVec 32 := 0x568b9071#32
    s0 (w16 + dW9) - s0 w16 = 0x02020000#32 ∧
    s1 w16 - s1 (w16 + dW9) = dW11 ∧
    s0 w12 - s0 (w12 + dW12) = dW11 ∧
    (s0 (w11 + dW11) - s0 w11) + (s1 (w24 + dW24) - s1 w24) = 0x80000000#32 ∧
    s0 (w11 + dW11) - s0 w11 = 0x3fff80bf#32 := by
  decide

/-- Theorem 10: Constructive witness for the unique twin `NAF(Z) = 2` carrier
    `Z_TWIN = 0x01fe0000 = 2^25 - 2^17` on `dW[9] = 0x11002000`, simultaneously achieving
    `HW = 4` `dW[11] = 0x04042008`. -/
theorem sha256_k31_ztwin_hw4_witness :
    let w16 : BitVec 32 := 0x19bfa863#32
    let dW9 : BitVec 32 := 0x11002000#32
    let dW11 := s1 w16 - s1 (w16 + dW9)
    s0 (w16 + dW9) - s0 w16 = 0x01fe0000#32 ∧
    dW11 = 0x04042008#32 ∧
    popcount32 dW11 = 4 := by
  decide

#print axioms r40_z1719_exact_bridge_law
#print axioms r40_z1619_step20_single_bit_e20_law
#print axioms r40_z1619_40r_schedule_witness
#print axioms r40_z1619_23r_fips_collision_witness
#print axioms sha256_s1_msb_xor_exact
#print axioms sha256_k31_free_dw12_8branch_exact
#print axioms sha256_k31_z2bit_hw4_dw11_witness
#print axioms sha256_k31_z2bit_naf5_top16_triple_witness
#print axioms sha256_k31_z2bit_dense81x_top16_triple_witness
#print axioms sha256_k31_ztwin_hw4_witness

end Sha256R40Z1619AndFreeW12Laws
