/-
Pure-kernel Lean 4 formalization of Wild Research Mission #5 (`Class-Z` R=40 & `S7 = FAMILY_67914 + 1`):
  1. Exact GF(2) bijectivity of SHA-256 `s0_32` and `s1_32` via explicit 32-bit inverse tables
     `s0_32_inv` and `s1_32_inv` (pure-kernel linearity + 32 basis checks).
  2. Exact all-width Triangular Chart Bijections (`∃!`) for:
     - `S7` (`{7, 8, 10, 15, 23, 24, 38}`): `2^320` chart over free `W[0..6, 9, 11, 13]`
     - `Z02` (`{1, 9, 10, 12, 17, 25, 26}`): `2^288` chart over free `W[14..16, 19..24]`
     plus concrete `BitVec 32` SHA-256 specialization using `s0_32, s1_32`.
  3. Exact all-width `literal_common_xor` Zero-Curvature Invariance & Linear Subspace Closure:
     preserving both `W_R - W_L` and `f(W_R) - f(W_L)` for arbitrary GF(2)-linear `f`.
  4. Class-Z Automatic Common-Tail Closure (`dW39 = 0`) & Exact `Z05 + {1, 2, 7}` UNSAT Obstruction Theorems.
  5. Exact `S7` (`W[38]`-active, `dW[39] = 0`) R=40 Terminal SFS Collision Law & Pullback Theorem:
     `S40' = S40 ↔ S39' = S39 ↔ (dA[34..37] = 0 ∧ dE[35..37] = 0 ∧ E34' - E34 = -(W38' - W38))`,
     forcing `dA[31..38] = 0` and `A30' - A30 = -(W38' - W38) ≠ 0`, and strictly blocking `S38' = S38`.

Zero external dependencies, 0 `sorry`, 0 `bv_decide`, 0 `native_decide`.
-/
namespace Wild5ClassZS7R40

-- ============================================================================
-- Helper BitVec arithmetic & bit-level lemmas (pure kernel, all-width)
-- ============================================================================

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : -x + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_sub_eq_of_add {w : Nat} (a b c : BitVec w) (h : b - a = c) : b = a + c := by
  rw [← h, BitVec.sub_eq_add_neg]
  have hr : a + (b + -a) = b + (a + -a) := by ac_rfl
  rw [hr, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_add_cancel_right {w : Nat} (a b : BitVec w) : (a + b) - b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

private theorem bv_cancel_add_right {w : Nat} (a b c : BitVec w) : (a + c) - (b + c) = a - b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  have hr : a + c + (-b + -c) = a + -b + (c + -c) := by ac_rfl
  rw [hr, bv_add_neg_self, BitVec.add_zero]

private theorem bv_eq_of_sub_eq_zero {w : Nat} (a b : BitVec w) (h : a - b = 0#w) : a = b := by
  have := bv_sub_eq_of_add b a 0#w h
  simpa [BitVec.add_zero] using this

private theorem bv_neg_eq_of_add_eq_zero {w : Nat} (a b : BitVec w) (h : a + b = 0#w) : a = -b := by
  have h2 := congrArg (· + -b) h
  rw [BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero, BitVec.zero_add] at h2
  exact h2

private theorem nat_xor_eq_add_of_and_eq_zero : ∀ a b : Nat, a &&& b = 0 → a ^^^ b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hand
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
          have h := congrArg (· / 2) hand
          rw [Nat.and_div_two_pow (n := 1)] at h
          simpa using h
        have hmod_and : (a % 2) &&& (b % 2) = 0 := by
          have h := congrArg (· % 2) hand
          rw [Nat.and_mod_two_pow (n := 1)] at h
          simpa using h
        have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) (b / 2) hdiv_and
        have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          simpa using (Nat.xor_div_two_pow (a := a) (b := b) (n := 1))
        have hmod_xor : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
          simpa using (Nat.xor_mod_two_pow (a := a) (b := b) (n := 1))
        have hbits : (a % 2) ^^^ (b % 2) = a % 2 + b % 2 := by
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp_all
        have hsplit : a ^^^ b = 2 * ((a ^^^ b) / 2) + (a ^^^ b) % 2 := by omega
        rw [hsplit, hdiv_xor, hmod_xor, hrec, hbits]
        omega

private theorem bitvec_add_xor_disjoint {w : Nat} (u c : BitVec w) (h : u &&& c = 0#w) :
    u ^^^ c = u + c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add]
  have hnat : u.toNat &&& c.toNat = 0 := by
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and] using ht
  have hsum := nat_xor_eq_add_of_and_eq_zero u.toNat c.toNat hnat
  have hlt : (u.toNat ^^^ c.toNat) < 2 ^ w := by
    rw [← BitVec.toNat_xor]; exact (u ^^^ c).isLt
  rw [← hsum, Nat.mod_eq_of_lt hlt]

private theorem bitvec_split_mask {w : Nat} (a m : BitVec w) :
    a = (a &&& ~~~m) + (a &&& m) := by
  have hdisj : (a &&& ~~~m) &&& (a &&& m) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hxor : (a &&& ~~~m) ^^^ (a &&& m) = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases m.getLsbD i <;> rfl
  rw [← bitvec_add_xor_disjoint _ _ hdisj, hxor]

private theorem bv32_one_shl_getLsbD (k i : Nat) (hi : i < 32) :
    (1#32 <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

private theorem bv32_rot_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv32_shr_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

-- ============================================================================
-- SHA-256 BitVec 32 schedule operators & exact GF(2) inverses
-- ============================================================================

def s0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

theorem s0_32_zero : s0_32 0#32 = 0#32 := by decide
theorem s1_32_zero : s1_32 0#32 = 0#32 := by decide

theorem s0_32_xor (x y : BitVec 32) : s0_32 (x ^^^ y) = s0_32 x ^^^ s0_32 y := by
  simp only [s0_32, bv32_rot_xor, bv32_shr_xor]; ac_rfl

theorem s1_32_xor (x y : BitVec 32) : s1_32 (x ^^^ y) = s1_32 x ^^^ s1_32 y := by
  simp only [s1_32, bv32_rot_xor, bv32_shr_xor]; ac_rfl

private def xorSum32 (cols : Nat → BitVec 32) (x : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 => xorSum32 cols x k ^^^ (if x.getLsbD k then cols k else 0#32)

private theorem xorSum32_zero (cols : Nat → BitVec 32) (n : Nat) :
    xorSum32 cols 0#32 n = 0#32 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [xorSum32, ih]

private theorem bv32_xor_cancel_left (a b : BitVec 32) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem xorSum32_xor (cols : Nat → BitVec 32) (x y : BitVec 32) (n : Nat) :
    xorSum32 cols (x ^^^ y) n = xorSum32 cols x n ^^^ xorSum32 cols y n := by
  induction n with
  | zero => simp [xorSum32]
  | succ k ih =>
    simp only [xorSum32, ih, BitVec.getLsbD_xor]
    cases x.getLsbD k <;> cases y.getLsbD k
    · simp
    · simp only [Bool.false_xor, ↓reduceIte]; ac_rfl
    · simp only [Bool.xor_false, ↓reduceIte]; ac_rfl
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
      have h1 : (xorSum32 cols x k ^^^ cols k) ^^^ (xorSum32 cols y k ^^^ cols k) =
                cols k ^^^ (cols k ^^^ (xorSum32 cols x k ^^^ xorSum32 cols y k)) := by ac_rfl
      rw [h1, bv32_xor_cancel_left]

private theorem xorSum32_basis_getLsbD (x : BitVec 32) (n i : Nat) (hi : i < 32) :
    (xorSum32 (fun k => 1#32 <<< k) x n).getLsbD i = (if i < n then x.getLsbD i else false) := by
  induction n with
  | zero => simp [xorSum32]
  | succ k ih =>
    rw [xorSum32, BitVec.getLsbD_xor, ih]
    by_cases hik : i = k
    · subst hik
      have h1 : ¬ (i < i) := Nat.lt_irrefl i
      have h2 : i < i + 1 := Nat.lt_succ_self i
      cases hx : x.getLsbD i <;> simp [bv32_one_shl_getLsbD i i hi, h1, h2]
    · have hne : (1#32 <<< k).getLsbD i = false := by
        rw [bv32_one_shl_getLsbD k i hi]; exact decide_eq_false hik
      have hiff : (i < k + 1) ↔ (i < k) := by omega
      cases hx : x.getLsbD k <;> simp [hne, hiff]

private theorem xorSum32_basis_eq (x : BitVec 32) :
    xorSum32 (fun k => 1#32 <<< k) x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [xorSum32_basis_getLsbD x 32 i hi]
  simp [hi]

private theorem map_xorSum32 (f : BitVec 32 → BitVec 32)
    (hf0 : f 0#32 = 0#32) (hfx : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (cols : Nat → BitVec 32) (x : BitVec 32) (n : Nat) :
    f (xorSum32 cols x n) = xorSum32 (fun k => f (cols k)) x n := by
  induction n with
  | zero => simpa [xorSum32] using hf0
  | succ k ih =>
    simp only [xorSum32, hfx, ih]
    cases x.getLsbD k <;> simp [hf0]

private theorem xorSum32_congr (c1 c2 : Nat → BitVec 32) (x : BitVec 32) (n : Nat)
    (hc : ∀ k, k < n → c1 k = c2 k) :
    xorSum32 c1 x n = xorSum32 c2 x n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum32]
    rw [ih (fun j hj => hc j (Nat.lt_succ_of_lt hj)), hc k (Nat.lt_succ_self k)]

private def s0InvCol : Nat → BitVec 32
  | 0 => 0x185744e9#32 | 1 => 0x30ae89d2#32 | 2 => 0x615d13a4#32 | 3 => 0xdaed63a1#32
  | 4 => 0x9cd03a8e#32 | 5 => 0x08fdcc39#32 | 6 => 0x11fb9872#32 | 7 => 0x23f730e4#32
  | 8 => 0x5fb92521#32 | 9 => 0xbf724a42#32 | 10 => 0x57ee6948#32 | 11 => 0xafdcd290#32
  | 12 => 0x76b358ec#32 | 13 => 0xf531f531#32 | 14 => 0xc36917ae#32 | 15 => 0xb78f9679#32
  | 16 => 0x4615d13e#32 | 17 => 0x947ce695#32 | 18 => 0x19a4740f#32 | 19 => 0x2b1facf7#32
  | 20 => 0x4e681d07#32 | 21 => 0x84877ee7#32 | 22 => 0x385344eb#32 | 23 => 0x70a689d6#32
  | 24 => 0xf91a5745#32 | 25 => 0xc36917af#32 | 26 => 0xb78f967b#32 | 27 => 0x4615d13a#32
  | 28 => 0x8c2ba274#32 | 29 => 0x290afdcd#32 | 30 => 0x4a42bf73#32 | 31 => 0x94857ee6#32
  | _ => 0#32

private def s1InvCol : Nat → BitVec 32
  | 0 => 0x2ccfffed#32 | 1 => 0x75500037#32 | 2 => 0xeaa0006e#32 | 3 => 0x589d5570#32
  | 4 => 0xb13aaae0#32 | 5 => 0xc367ff81#32 | 6 => 0x27dd5543#32 | 7 => 0x4fbaaa86#32
  | 8 => 0xb3baaae1#32 | 9 => 0xc667ff83#32 | 10 => 0x2ddd5547#32 | 11 => 0x5bbaaa8e#32
  | 12 => 0x9bbaaaf1#32 | 13 => 0x9667ffa3#32 | 14 => 0x8ddd5507#32 | 15 => 0x9667ffa2#32
  | 16 => 0x8ddd5505#32 | 17 => 0x9667ffa6#32 | 18 => 0x8ddd550d#32 | 19 => 0x9667ffb6#32
  | 20 => 0x8ddd552d#32 | 21 => 0x9667fff6#32 | 22 => 0x8ddd55ad#32 | 23 => 0x9667fef6#32
  | 24 => 0x8ddd57ad#32 | 25 => 0xbaa8051b#32 | 26 => 0xf88d5f9a#32 | 27 => 0x50081575#32
  | 28 => 0xa0102aea#32 | 29 => 0xe132ff95#32 | 30 => 0x6377556b#32 | 31 => 0xc6eeaad6#32
  | _ => 0#32

def s0_32_inv (y : BitVec 32) : BitVec 32 := xorSum32 s0InvCol y 32
def s1_32_inv (y : BitVec 32) : BitVec 32 := xorSum32 s1InvCol y 32

private theorem s0_inv_basis_right : ∀ i : Fin 32, s0_32 (s0InvCol i.val) = 1#32 <<< i.val := by
  decide

private theorem s0_inv_basis_left : ∀ i : Fin 32, s0_32_inv (s0_32 (1#32 <<< i.val)) = 1#32 <<< i.val := by
  decide

private theorem s1_inv_basis_right : ∀ i : Fin 32, s1_32 (s1InvCol i.val) = 1#32 <<< i.val := by
  decide

private theorem s1_inv_basis_left : ∀ i : Fin 32, s1_32_inv (s1_32 (1#32 <<< i.val)) = 1#32 <<< i.val := by
  decide

theorem s0_32_right_inv (y : BitVec 32) : s0_32 (s0_32_inv y) = y := by
  unfold s0_32_inv
  rw [map_xorSum32 s0_32 s0_32_zero s0_32_xor s0InvCol y 32]
  rw [xorSum32_congr (fun k => s0_32 (s0InvCol k)) (fun k => 1#32 <<< k) y 32 (fun k hk => s0_inv_basis_right ⟨k, hk⟩)]
  exact xorSum32_basis_eq y

theorem s0_32_left_inv (x : BitVec 32) : s0_32_inv (s0_32 x) = x := by
  have hx := congrArg (fun u => s0_32_inv (s0_32 u)) (xorSum32_basis_eq x)
  rw [← hx]
  have hinv0 : s0_32_inv 0#32 = 0#32 := xorSum32_zero s0InvCol 32
  have hinvx : ∀ a b, s0_32_inv (a ^^^ b) = s0_32_inv a ^^^ s0_32_inv b :=
    fun a b => xorSum32_xor s0InvCol a b 32
  rw [map_xorSum32 s0_32 s0_32_zero s0_32_xor _ x 32]
  rw [map_xorSum32 s0_32_inv hinv0 hinvx _ x 32]
  rw [xorSum32_congr (fun k => s0_32_inv (s0_32 (1#32 <<< k))) (fun k => 1#32 <<< k) x 32 (fun k hk => s0_inv_basis_left ⟨k, hk⟩)]
  exact xorSum32_basis_eq x

theorem s1_32_right_inv (y : BitVec 32) : s1_32 (s1_32_inv y) = y := by
  unfold s1_32_inv
  rw [map_xorSum32 s1_32 s1_32_zero s1_32_xor s1InvCol y 32]
  rw [xorSum32_congr (fun k => s1_32 (s1InvCol k)) (fun k => 1#32 <<< k) y 32 (fun k hk => s1_inv_basis_right ⟨k, hk⟩)]
  exact xorSum32_basis_eq y

theorem s1_32_left_inv (x : BitVec 32) : s1_32_inv (s1_32 x) = x := by
  have hx := congrArg (fun u => s1_32_inv (s1_32 u)) (xorSum32_basis_eq x)
  rw [← hx]
  have hinv0 : s1_32_inv 0#32 = 0#32 := xorSum32_zero s1InvCol 32
  have hinvx : ∀ a b, s1_32_inv (a ^^^ b) = s1_32_inv a ^^^ s1_32_inv b :=
    fun a b => xorSum32_xor s1InvCol a b 32
  rw [map_xorSum32 s1_32 s1_32_zero s1_32_xor _ x 32]
  rw [map_xorSum32 s1_32_inv hinv0 hinvx _ x 32]
  rw [xorSum32_congr (fun k => s1_32_inv (s1_32 (1#32 <<< k))) (fun k => 1#32 <<< k) x 32 (fun k hk => s1_inv_basis_left ⟨k, hk⟩)]
  exact xorSum32_basis_eq x

theorem s0_32_inj (a b : BitVec 32) (h : s0_32 a = s0_32 b) : a = b := by
  have := congrArg s0_32_inv h
  simpa [s0_32_left_inv] using this

theorem s1_32_inj (a b : BitVec 32) (h : s1_32 a = s1_32 b) : a = b := by
  have := congrArg s1_32_inv h
  simpa [s1_32_left_inv] using this

-- ============================================================================
-- THEOREM 1: Exact All-Width S7 (2^320) & Z02/Z05 (2^288) Triangular Charts
-- ============================================================================

private theorem bv_solve_f1 {w : Nat} (f1 f1_inv : BitVec w → BitVec w)
    (hL : ∀ x, f1_inv (f1 x) = x) (hR : ∀ y, f1 (f1_inv y) = y)
    (W_t W_m2 W_m7 s0_m15 W_m16 : BitVec w) :
    (W_t = f1 W_m2 + W_m7 + s0_m15 + W_m16) ↔
      W_m2 = f1_inv (W_t - W_m7 - s0_m15 - W_m16) := by
  constructor
  · intro h
    have hs : W_t - W_m7 - s0_m15 - W_m16 = f1 W_m2 := by
      rw [h]
      simp only [BitVec.sub_eq_add_neg]
      have hr : f1 W_m2 + W_m7 + s0_m15 + W_m16 + -W_m7 + -s0_m15 + -W_m16 =
                f1 W_m2 + ((W_m7 + -W_m7) + (s0_m15 + -s0_m15) + (W_m16 + -W_m16)) := by ac_rfl
      rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
          BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
    rw [hs, hL]
  · intro h
    rw [h, hR]
    simp only [BitVec.sub_eq_add_neg]
    have hr : W_t + -W_m7 + -s0_m15 + -W_m16 + W_m7 + s0_m15 + W_m16 =
              W_t + ((W_m7 + -W_m7) + (s0_m15 + -s0_m15) + (W_m16 + -W_m16)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]

private theorem bv_solve_wm7 {w : Nat} (W_t s1_m2 W_m7 s0_m15 W_m16 : BitVec w) :
    (W_t = s1_m2 + W_m7 + s0_m15 + W_m16) ↔
      W_m7 = W_t - s1_m2 - s0_m15 - W_m16 := by
  constructor
  · intro h
    rw [h]
    simp only [BitVec.sub_eq_add_neg]
    have hr : s1_m2 + W_m7 + s0_m15 + W_m16 + -s1_m2 + -s0_m15 + -W_m16 =
              W_m7 + ((s1_m2 + -s1_m2) + (s0_m15 + -s0_m15) + (W_m16 + -W_m16)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  · intro h
    rw [h]
    simp only [BitVec.sub_eq_add_neg]
    have hr : s1_m2 + (W_t + -s1_m2 + -s0_m15 + -W_m16) + s0_m15 + W_m16 =
              W_t + ((s1_m2 + -s1_m2) + (s0_m15 + -s0_m15) + (W_m16 + -W_m16)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]

private theorem bv_solve_wm16 {w : Nat} (W_t s1_m2 W_m7 s0_m15 W_m16 : BitVec w) :
    (W_t = s1_m2 + W_m7 + s0_m15 + W_m16) ↔
      W_m16 = W_t - s1_m2 - W_m7 - s0_m15 := by
  constructor
  · intro h
    rw [h]
    simp only [BitVec.sub_eq_add_neg]
    have hr : s1_m2 + W_m7 + s0_m15 + W_m16 + -s1_m2 + -W_m7 + -s0_m15 =
              W_m16 + ((s1_m2 + -s1_m2) + (W_m7 + -W_m7) + (s0_m15 + -s0_m15)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  · intro h
    rw [h]
    simp only [BitVec.sub_eq_add_neg]
    have hr : s1_m2 + W_m7 + s0_m15 + (W_t + -s1_m2 + -W_m7 + -s0_m15) =
              W_t + ((s1_m2 + -s1_m2) + (W_m7 + -W_m7) + (s0_m15 + -s0_m15)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]

private theorem bv_solve_f0 {w : Nat} (f0 f0_inv : BitVec w → BitVec w)
    (hL : ∀ x, f0_inv (f0 x) = x) (hR : ∀ y, f0 (f0_inv y) = y)
    (W_t s1_m2 W_m7 W_m15 W_m16 : BitVec w) :
    (W_t = s1_m2 + W_m7 + f0 W_m15 + W_m16) ↔
      W_m15 = f0_inv (W_t - s1_m2 - W_m7 - W_m16) := by
  constructor
  · intro h
    have hs : W_t - s1_m2 - W_m7 - W_m16 = f0 W_m15 := by
      rw [h]
      simp only [BitVec.sub_eq_add_neg]
      have hr : s1_m2 + W_m7 + f0 W_m15 + W_m16 + -s1_m2 + -W_m7 + -W_m16 =
                f0 W_m15 + ((s1_m2 + -s1_m2) + (W_m7 + -W_m7) + (W_m16 + -W_m16)) := by ac_rfl
      rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
          BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
    rw [hs, hL]
  · intro h
    rw [h, hR]
    simp only [BitVec.sub_eq_add_neg]
    have hr : s1_m2 + W_m7 + (W_t + -s1_m2 + -W_m7 + -W_m16) + W_m16 =
              W_t + ((s1_m2 + -s1_m2) + (W_m7 + -W_m7) + (W_m16 + -W_m16)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]

/-- **Theorem 1A (All-Width S7 Triangular Chart Bijection, 2^320 over 10 free words):** -/
theorem s7_triangular_chart_bijection {w : Nat}
    (f0 f1 f1_inv : BitVec w → BitVec w)
    (hf1L : ∀ x, f1_inv (f1 x) = x) (hf1R : ∀ y, f1 (f1_inv y) = y)
    (W0 W1 W2 W3 W4 W5 W6 W7 W8 W9 W10 W11 W13 W15 W23 W24 : BitVec w) :
    let W17 := f1 W15 + W10 + f0 W2 + W1
    let W22 := f1_inv (W24 - W17 - f0 W9 - W8)
    let W20 := f1_inv (W22 - W15 - f0 W7 - W6)
    let W18 := f1_inv (W20 - W13 - f0 W5 - W4)
    let W16 := f1_inv (W18 - W11 - f0 W3 - W2)
    let W14 := f1_inv (W16 - W9 - f0 W1 - W0)
    let W21 := f1_inv (W23 - W16 - f0 W8 - W7)
    let W19 := f1_inv (W21 - W14 - f0 W6 - W5)
    let W12 := W19 - f1 W17 - f0 W4 - W3
    (W16 = f1 W14 + W9 + f0 W1 + W0 ∧
     W17 = f1 W15 + W10 + f0 W2 + W1 ∧
     W18 = f1 W16 + W11 + f0 W3 + W2 ∧
     W19 = f1 W17 + W12 + f0 W4 + W3 ∧
     W20 = f1 W18 + W13 + f0 W5 + W4 ∧
     W21 = f1 W19 + W14 + f0 W6 + W5 ∧
     W22 = f1 W20 + W15 + f0 W7 + W6 ∧
     W23 = f1 W21 + W16 + f0 W8 + W7 ∧
     W24 = f1 W22 + W17 + f0 W9 + W8) ∧
    (∀ W12' W14' W16' W17' W18' W19' W20' W21' W22' : BitVec w,
      (W16' = f1 W14' + W9 + f0 W1 + W0 ∧
       W17' = f1 W15 + W10 + f0 W2 + W1 ∧
       W18' = f1 W16' + W11 + f0 W3 + W2 ∧
       W19' = f1 W17' + W12' + f0 W4 + W3 ∧
       W20' = f1 W18' + W13 + f0 W5 + W4 ∧
       W21' = f1 W19' + W14' + f0 W6 + W5 ∧
       W22' = f1 W20' + W15 + f0 W7 + W6 ∧
       W23 = f1 W21' + W16' + f0 W8 + W7 ∧
       W24 = f1 W22' + W17' + f0 W9 + W8) →
      W12' = W12 ∧ W14' = W14 ∧ W16' = W16 ∧ W17' = W17 ∧ W18' = W18 ∧
      W19' = W19 ∧ W20' = W20 ∧ W21' = W21 ∧ W22' = W22) := by
  dsimp only
  have hinv : ∀ W12' W14' W16' W17' W18' W19' W20' W21' W22' : BitVec w,
      (W16' = f1 W14' + W9 + f0 W1 + W0 ∧
       W17' = f1 W15 + W10 + f0 W2 + W1 ∧
       W18' = f1 W16' + W11 + f0 W3 + W2 ∧
       W19' = f1 W17' + W12' + f0 W4 + W3 ∧
       W20' = f1 W18' + W13 + f0 W5 + W4 ∧
       W21' = f1 W19' + W14' + f0 W6 + W5 ∧
       W22' = f1 W20' + W15 + f0 W7 + W6 ∧
       W23 = f1 W21' + W16' + f0 W8 + W7 ∧
       W24 = f1 W22' + W17' + f0 W9 + W8) →
      W17' = f1 W15 + W10 + f0 W2 + W1 ∧
      W22' = f1_inv (W24 - W17' - f0 W9 - W8) ∧
      W20' = f1_inv (W22' - W15 - f0 W7 - W6) ∧
      W18' = f1_inv (W20' - W13 - f0 W5 - W4) ∧
      W16' = f1_inv (W18' - W11 - f0 W3 - W2) ∧
      W14' = f1_inv (W16' - W9 - f0 W1 - W0) ∧
      W21' = f1_inv (W23 - W16' - f0 W8 - W7) ∧
      W19' = f1_inv (W21' - W14' - f0 W6 - W5) ∧
      W12' = W19' - f1 W17' - f0 W4 - W3 := by
    rintro W12' W14' W16' W17' W18' W19' W20' W21' W22' ⟨h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
    exact ⟨h17,
      (bv_solve_f1 f1 f1_inv hf1L hf1R W24 W22' W17' (f0 W9) W8).mp h24,
      (bv_solve_f1 f1 f1_inv hf1L hf1R W22' W20' W15 (f0 W7) W6).mp h22,
      (bv_solve_f1 f1 f1_inv hf1L hf1R W20' W18' W13 (f0 W5) W4).mp h20,
      (bv_solve_f1 f1 f1_inv hf1L hf1R W18' W16' W11 (f0 W3) W2).mp h18,
      (bv_solve_f1 f1 f1_inv hf1L hf1R W16' W14' W9 (f0 W1) W0).mp h16,
      (bv_solve_f1 f1 f1_inv hf1L hf1R W23 W21' W16' (f0 W8) W7).mp h23,
      (bv_solve_f1 f1 f1_inv hf1L hf1R W21' W19' W14' (f0 W6) W5).mp h21,
      (bv_solve_wm7 W19' (f1 W17') W12' (f0 W4) W3).mp h19⟩
  constructor
  · exact ⟨
      (bv_solve_f1 f1 f1_inv hf1L hf1R _ _ _ _ _).mpr rfl,
      rfl,
      (bv_solve_f1 f1 f1_inv hf1L hf1R _ _ _ _ _).mpr rfl,
      (bv_solve_wm7 _ _ _ _ _).mpr rfl,
      (bv_solve_f1 f1 f1_inv hf1L hf1R _ _ _ _ _).mpr rfl,
      (bv_solve_f1 f1 f1_inv hf1L hf1R _ _ _ _ _).mpr rfl,
      (bv_solve_f1 f1 f1_inv hf1L hf1R _ _ _ _ _).mpr rfl,
      (bv_solve_f1 f1 f1_inv hf1L hf1R _ _ _ _ _).mpr rfl,
      (bv_solve_f1 f1 f1_inv hf1L hf1R _ _ _ _ _).mpr rfl⟩
  · intro W12' W14' W16' W17' W18' W19' W20' W21' W22' h
    rcases hinv W12' W14' W16' W17' W18' W19' W20' W21' W22' h
      with ⟨e17, e22, e20, e18, e16, e14, e21, e19, e12⟩
    subst e17; subst e22; subst e20; subst e18; subst e16; subst e14; subst e21; subst e19; subst e12
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete BitVec 32 SHA-256 instantiation of the S7 Triangular Chart Bijection. -/
theorem s7_sha256_32bit_chart_bijection
    (W0 W1 W2 W3 W4 W5 W6 W7 W8 W9 W10 W11 W13 W15 W23 W24 : BitVec 32) :
    let W17 := s1_32 W15 + W10 + s0_32 W2 + W1
    let W22 := s1_32_inv (W24 - W17 - s0_32 W9 - W8)
    let W20 := s1_32_inv (W22 - W15 - s0_32 W7 - W6)
    let W18 := s1_32_inv (W20 - W13 - s0_32 W5 - W4)
    let W16 := s1_32_inv (W18 - W11 - s0_32 W3 - W2)
    let W14 := s1_32_inv (W16 - W9 - s0_32 W1 - W0)
    let W21 := s1_32_inv (W23 - W16 - s0_32 W8 - W7)
    let W19 := s1_32_inv (W21 - W14 - s0_32 W6 - W5)
    let W12 := W19 - s1_32 W17 - s0_32 W4 - W3
    (W16 = s1_32 W14 + W9 + s0_32 W1 + W0 ∧
     W17 = s1_32 W15 + W10 + s0_32 W2 + W1 ∧
     W18 = s1_32 W16 + W11 + s0_32 W3 + W2 ∧
     W19 = s1_32 W17 + W12 + s0_32 W4 + W3 ∧
     W20 = s1_32 W18 + W13 + s0_32 W5 + W4 ∧
     W21 = s1_32 W19 + W14 + s0_32 W6 + W5 ∧
     W22 = s1_32 W20 + W15 + s0_32 W7 + W6 ∧
     W23 = s1_32 W21 + W16 + s0_32 W8 + W7 ∧
     W24 = s1_32 W22 + W17 + s0_32 W9 + W8) ∧
    (∀ W12' W14' W16' W17' W18' W19' W20' W21' W22' : BitVec 32,
      (W16' = s1_32 W14' + W9 + s0_32 W1 + W0 ∧
       W17' = s1_32 W15 + W10 + s0_32 W2 + W1 ∧
       W18' = s1_32 W16' + W11 + s0_32 W3 + W2 ∧
       W19' = s1_32 W17' + W12' + s0_32 W4 + W3 ∧
       W20' = s1_32 W18' + W13 + s0_32 W5 + W4 ∧
       W21' = s1_32 W19' + W14' + s0_32 W6 + W5 ∧
       W22' = s1_32 W20' + W15 + s0_32 W7 + W6 ∧
       W23 = s1_32 W21' + W16' + s0_32 W8 + W7 ∧
       W24 = s1_32 W22' + W17' + s0_32 W9 + W8) →
      W12' = W12 ∧ W14' = W14 ∧ W16' = W16 ∧ W17' = W17 ∧ W18' = W18 ∧
      W19' = W19 ∧ W20' = W20 ∧ W21' = W21 ∧ W22' = W22) :=
  s7_triangular_chart_bijection s0_32 s1_32 s1_32_inv s1_32_left_inv s1_32_right_inv
    W0 W1 W2 W3 W4 W5 W6 W7 W8 W9 W10 W11 W13 W15 W23 W24

/-- **Theorem 1B (All-Width Z02 Triangular Chart Bijection, 2^288 over 9 free words):** -/
theorem z02_triangular_chart_bijection {w : Nat}
    (f0 f0_inv f1 : BitVec w → BitVec w)
    (hf0L : ∀ x, f0_inv (f0 x) = x) (hf0R : ∀ y, f0 (f0_inv y) = y)
    (W1 W9 W10 W12 W14 W15 W16 W17 W19 W20 W21 W22 W23 W24 W25 W26 : BitVec w) :
    let W11 := f0_inv (W26 - f1 W24 - W19 - W10)
    let W18 := W25 - f1 W23 - f0 W10 - W9
    let W8  := W24 - f1 W22 - W17 - f0 W9
    let W7  := W23 - f1 W21 - W16 - f0 W8
    let W6  := W22 - f1 W20 - W15 - f0 W7
    let W5  := W21 - f1 W19 - W14 - f0 W6
    let W2  := f0_inv (W17 - f1 W15 - W10 - W1)
    let W3  := f0_inv (W18 - f1 W16 - W11 - W2)
    let W4  := f0_inv (W19 - f1 W17 - W12 - W3)
    let W13 := W20 - f1 W18 - f0 W5 - W4
    let W0  := W16 - f1 W14 - W9 - f0 W1
    (W16 = f1 W14 + W9 + f0 W1 + W0 ∧
     W17 = f1 W15 + W10 + f0 W2 + W1 ∧
     W18 = f1 W16 + W11 + f0 W3 + W2 ∧
     W19 = f1 W17 + W12 + f0 W4 + W3 ∧
     W20 = f1 W18 + W13 + f0 W5 + W4 ∧
     W21 = f1 W19 + W14 + f0 W6 + W5 ∧
     W22 = f1 W20 + W15 + f0 W7 + W6 ∧
     W23 = f1 W21 + W16 + f0 W8 + W7 ∧
     W24 = f1 W22 + W17 + f0 W9 + W8 ∧
     W25 = f1 W23 + W18 + f0 W10 + W9 ∧
     W26 = f1 W24 + W19 + f0 W11 + W10) ∧
    (∀ W0' W2' W3' W4' W5' W6' W7' W8' W11' W13' W18' : BitVec w,
      (W16  = f1 W14 + W9 + f0 W1 + W0' ∧
       W17  = f1 W15 + W10 + f0 W2' + W1 ∧
       W18' = f1 W16 + W11' + f0 W3' + W2' ∧
       W19  = f1 W17 + W12 + f0 W4' + W3' ∧
       W20  = f1 W18' + W13' + f0 W5' + W4' ∧
       W21  = f1 W19 + W14 + f0 W6' + W5' ∧
       W22  = f1 W20 + W15 + f0 W7' + W6' ∧
       W23  = f1 W21 + W16 + f0 W8' + W7' ∧
       W24  = f1 W22 + W17 + f0 W9 + W8' ∧
       W25  = f1 W23 + W18' + f0 W10 + W9 ∧
       W26  = f1 W24 + W19 + f0 W11' + W10) →
      W0' = W0 ∧ W2' = W2 ∧ W3' = W3 ∧ W4' = W4 ∧ W5' = W5 ∧
      W6' = W6 ∧ W7' = W7 ∧ W8' = W8 ∧ W11' = W11 ∧ W13' = W13 ∧ W18' = W18) := by
  dsimp only
  constructor
  · exact ⟨
      (bv_solve_wm16 _ _ _ _ _).mpr rfl,
      (bv_solve_f0 f0 f0_inv hf0L hf0R _ _ _ _ _).mpr rfl,
      (bv_solve_f0 f0 f0_inv hf0L hf0R _ _ _ _ _).mpr rfl,
      (bv_solve_f0 f0 f0_inv hf0L hf0R _ _ _ _ _).mpr rfl,
      (bv_solve_wm7 _ _ _ _ _).mpr rfl,
      (bv_solve_wm16 _ _ _ _ _).mpr rfl,
      (bv_solve_wm16 _ _ _ _ _).mpr rfl,
      (bv_solve_wm16 _ _ _ _ _).mpr rfl,
      (bv_solve_wm16 _ _ _ _ _).mpr rfl,
      (bv_solve_wm7 _ _ _ _ _).mpr rfl,
      (bv_solve_f0 f0 f0_inv hf0L hf0R _ _ _ _ _).mpr rfl⟩
  · rintro W0' W2' W3' W4' W5' W6' W7' W8' W11' W13' W18'
      ⟨h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
    have e11 : W11' = f0_inv (W26 - f1 W24 - W19 - W10) := (bv_solve_f0 f0 f0_inv hf0L hf0R _ _ _ _ _).mp h26
    have e18 : W18' = W25 - f1 W23 - f0 W10 - W9 := (bv_solve_wm7 _ _ _ _ _).mp h25
    have e8  : W8'  = W24 - f1 W22 - W17 - f0 W9 := (bv_solve_wm16 _ _ _ _ _).mp h24
    have e7  : W7'  = W23 - f1 W21 - W16 - f0 W8' := (bv_solve_wm16 _ _ _ _ _).mp h23
    have e6  : W6'  = W22 - f1 W20 - W15 - f0 W7' := (bv_solve_wm16 _ _ _ _ _).mp h22
    have e5  : W5'  = W21 - f1 W19 - W14 - f0 W6' := (bv_solve_wm16 _ _ _ _ _).mp h21
    have e2  : W2'  = f0_inv (W17 - f1 W15 - W10 - W1) := (bv_solve_f0 f0 f0_inv hf0L hf0R _ _ _ _ _).mp h17
    have e3  : W3'  = f0_inv (W18' - f1 W16 - W11' - W2') := (bv_solve_f0 f0 f0_inv hf0L hf0R _ _ _ _ _).mp h18
    have e4  : W4'  = f0_inv (W19 - f1 W17 - W12 - W3') := (bv_solve_f0 f0 f0_inv hf0L hf0R _ _ _ _ _).mp h19
    have e13 : W13' = W20 - f1 W18' - f0 W5' - W4' := (bv_solve_wm7 _ _ _ _ _).mp h20
    have e0  : W0'  = W16 - f1 W14 - W9 - f0 W1 := (bv_solve_wm16 _ _ _ _ _).mp h16
    subst e11; subst e18; subst e8; subst e7; subst e6; subst e5; subst e2; subst e3; subst e4; subst e13; subst e0
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- THEOREM 2: literal_common_xor Zero-Curvature Invariance & Subspace Closure
-- ============================================================================

private theorem bv_sub_xor_eq_of_common_bits {w : Nat} (a b m : BitVec w)
    (heq : (a ^^^ b) &&& m = 0#w) : (a ^^^ m) - (b ^^^ m) = a - b := by
  have ham_bm : a &&& m = b &&& m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hgi := congrArg (fun v => v.getLsbD i) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hgi ⊢
    cases hm : m.getLsbD i
    · simp
    · simp only [hm, Bool.and_true] at hgi ⊢
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  have h1 := bitvec_split_mask (a ^^^ m) m
  have h2 := bitvec_split_mask (b ^^^ m) m
  have ha := bitvec_split_mask a m
  have hb := bitvec_split_mask b m
  have hnot_a : (a ^^^ m) &&& ~~~m = a &&& ~~~m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hnot_b : (b ^^^ m) &&& ~~~m = b &&& ~~~m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases b.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hcm : (a ^^^ m) &&& m = (b ^^^ m) &&& m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hgi := congrArg (fun v => v.getLsbD i) ham_bm
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hgi ⊢
    cases hm : m.getLsbD i
    · simp
    · simp [hm] at hgi ⊢; exact hgi
  have hL : (a ^^^ m) - (b ^^^ m) = (a &&& ~~~m) - (b &&& ~~~m) := by
    rw [h1, h2, hnot_a, hnot_b, hcm, bv_cancel_add_right]
  have hR : a - b = (a &&& ~~~m) - (b &&& ~~~m) := by
    calc a - b = ((a &&& ~~~m) + (a &&& m)) - ((b &&& ~~~m) + (b &&& m)) := by rw [← ha, ← hb]
      _ = ((a &&& ~~~m) + (b &&& m)) - ((b &&& ~~~m) + (b &&& m)) := by rw [ham_bm]
      _ = (a &&& ~~~m) - (b &&& ~~~m) := bv_cancel_add_right _ _ _
  rw [hL, hR]

/-- **Theorem 2A (All-Width `literal_common_xor` Zero-Curvature Invariance):** -/
theorem literal_common_xor_zero_curvature {w : Nat}
    (f : BitVec w → BitVec w) (hfxor : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (WL WR m : BitVec w)
    (hmW : (WR ^^^ WL) &&& m = 0#w)
    (hmf : (f WR ^^^ f WL) &&& f m = 0#w) :
    ((WR ^^^ m) - (WL ^^^ m) = WR - WL) ∧
    (f (WR ^^^ m) - f (WL ^^^ m) = f WR - f WL) := by
  refine ⟨bv_sub_xor_eq_of_common_bits WR WL m hmW, ?_⟩
  rw [hfxor WR m, hfxor WL m]
  exact bv_sub_xor_eq_of_common_bits (f WR) (f WL) (f m) hmf

/-- **Theorem 2B (Linear Subspace Closure of Zero-Curvature Masks):** -/
theorem literal_common_xor_subspace_closed {w : Nat}
    (f : BitVec w → BitVec w) (hfxor : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (WL WR m1 m2 : BitVec w)
    (h1W : (WR ^^^ WL) &&& m1 = 0#w) (h1f : (f WR ^^^ f WL) &&& f m1 = 0#w)
    (h2W : (WR ^^^ WL) &&& m2 = 0#w) (h2f : (f WR ^^^ f WL) &&& f m2 = 0#w) :
    ((WR ^^^ WL) &&& (m1 ^^^ m2) = 0#w) ∧
    ((f WR ^^^ f WL) &&& f (m1 ^^^ m2) = 0#w) := by
  have helper : ∀ u x y : BitVec w, u &&& x = 0#w → u &&& y = 0#w → u &&& (x ^^^ y) = 0#w := by
    intro u x y hx hy
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hxi := congrArg (fun v => v.getLsbD i) hx
    have hyi := congrArg (fun v => v.getLsbD i) hy
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hxi hyi ⊢
    cases hu : u.getLsbD i
    · simp
    · simp only [hu, Bool.true_and] at hxi hyi ⊢
      rw [hxi, hyi]; simp
  refine ⟨helper (WR ^^^ WL) m1 m2 h1W h2W, ?_⟩
  rw [hfxor m1 m2]
  exact helper (f WR ^^^ f WL) (f m1) (f m2) h1f h2f

-- ============================================================================
-- THEOREM 3: Class-Z Automatic Tail Closure & Z05+{1,2,7} UNSAT Obstruction
-- ============================================================================

def Sha40Rec (WL WR : Nat → BitVec 32) : Prop :=
  ∀ t, 16 ≤ t → t ≤ 39 →
    WL t = s1_32 (WL (t - 2)) + WL (t - 7) + s0_32 (WL (t - 15)) + WL (t - 16) ∧
    WR t = s1_32 (WR (t - 2)) + WR (t - 7) + s0_32 (WR (t - 15)) + WR (t - 16)

/-- **Theorem 3A (Class-Z Automatic `dW39 = 0` Closure):** -/
theorem classZ_automatic_dW39_zero (WL WR : Nat → BitVec 32)
    (hrec : Sha40Rec WL WR)
    (h23 : WR 23 = WL 23) (h24 : WR 24 = WL 24)
    (h32 : WR 32 = WL 32) (h37 : WR 37 = WL 37) :
    WR 39 = WL 39 := by
  have ⟨hL, hR⟩ := hrec 39 (by omega) (by omega)
  simp only [show 39 - 2 = 37 by omega, show 39 - 7 = 32 by omega,
             show 39 - 15 = 24 by omega, show 39 - 16 = 23 by omega] at hL hR
  rw [hR, hL, h37, h32, h24, h23]

/-- **Theorem 3B (`Z05 + 1`, `Z05 + 2`, `Z05 + 7` Schedule-Shift UNSAT Obstructions):** -/
theorem z05_plus1_unsat (WL WR : Nat → BitVec 32) (hrec : Sha40Rec WL WR)
    (h0 : WR 0 = WL 0) (h1 : WR 1 = WL 1) (h9 : WR 9 = WL 9) (h16 : WR 16 = WL 16) :
    WR 14 = WL 14 := by
  have ⟨hL, hR⟩ := hrec 16 (by omega) (by omega)
  simp only [show 16 - 2 = 14 by omega, show 16 - 7 = 9 by omega,
             show 16 - 15 = 1 by omega, show 16 - 16 = 0 by omega] at hL hR
  rw [hR, hL, h9, h1, h0] at h16
  have hsub : (s1_32 (WR 14) + WL 9 + s0_32 (WL 1) + WL 0) -
              (s1_32 (WL 14) + WL 9 + s0_32 (WL 1) + WL 0) = 0#32 := by
    rw [h16, BitVec.sub_self]
  have hs : s1_32 (WR 14) - s1_32 (WL 14) = 0#32 := by
    rw [← hsub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    have hr : s1_32 (WR 14) + WL 9 + s0_32 (WL 1) + WL 0 +
              (-s1_32 (WL 14) + -WL 9 + -s0_32 (WL 1) + -WL 0) =
              s1_32 (WR 14) + -s1_32 (WL 14) +
              ((WL 9 + -WL 9) + (s0_32 (WL 1) + -s0_32 (WL 1)) + (WL 0 + -WL 0)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  exact s1_32_inj _ _ (bv_eq_of_sub_eq_zero _ _ hs)

theorem z05_plus2_unsat (WL WR : Nat → BitVec 32) (hrec : Sha40Rec WL WR)
    (h1 : WR 1 = WL 1) (h2 : WR 2 = WL 2) (h10 : WR 10 = WL 10) (h17 : WR 17 = WL 17) :
    WR 15 = WL 15 := by
  have ⟨hL, hR⟩ := hrec 17 (by omega) (by omega)
  simp only [show 17 - 2 = 15 by omega, show 17 - 7 = 10 by omega,
             show 17 - 15 = 2 by omega, show 17 - 16 = 1 by omega] at hL hR
  rw [hR, hL, h10, h2, h1] at h17
  have hsub : (s1_32 (WR 15) + WL 10 + s0_32 (WL 2) + WL 1) -
              (s1_32 (WL 15) + WL 10 + s0_32 (WL 2) + WL 1) = 0#32 := by
    rw [h17, BitVec.sub_self]
  have hs : s1_32 (WR 15) - s1_32 (WL 15) = 0#32 := by
    rw [← hsub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    have hr : s1_32 (WR 15) + WL 10 + s0_32 (WL 2) + WL 1 +
              (-s1_32 (WL 15) + -WL 10 + -s0_32 (WL 2) + -WL 1) =
              s1_32 (WR 15) + -s1_32 (WL 15) +
              ((WL 10 + -WL 10) + (s0_32 (WL 2) + -s0_32 (WL 2)) + (WL 1 + -WL 1)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  exact s1_32_inj _ _ (bv_eq_of_sub_eq_zero _ _ hs)

theorem z05_plus7_unsat (WL WR : Nat → BitVec 32) (hrec : Sha40Rec WL WR)
    (h0 : WR 0 = WL 0) (h1 : WR 1 = WL 1) (h14 : WR 14 = WL 14) (h16 : WR 16 = WL 16) :
    WR 9 = WL 9 := by
  have ⟨hL, hR⟩ := hrec 16 (by omega) (by omega)
  simp only [show 16 - 2 = 14 by omega, show 16 - 7 = 9 by omega,
             show 16 - 15 = 1 by omega, show 16 - 16 = 0 by omega] at hL hR
  rw [hR, hL, h14, h1, h0] at h16
  have hsub : (s1_32 (WL 14) + WR 9 + s0_32 (WL 1) + WL 0) -
              (s1_32 (WL 14) + WL 9 + s0_32 (WL 1) + WL 0) = 0#32 := by
    rw [h16, BitVec.sub_self]
  have hs : WR 9 - WL 9 = 0#32 := by
    rw [← hsub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    have hr : s1_32 (WL 14) + WR 9 + s0_32 (WL 1) + WL 0 +
              (-s1_32 (WL 14) + -WL 9 + -s0_32 (WL 1) + -WL 0) =
              WR 9 + -WL 9 +
              ((s1_32 (WL 14) + -s1_32 (WL 14)) + (s0_32 (WL 1) + -s0_32 (WL 1)) + (WL 0 + -WL 0)) := by ac_rfl
    rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
        BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  exact bv_eq_of_sub_eq_zero _ _ hs

-- ============================================================================
-- THEOREM 4: Exact S7 (W38-active, dW39=0) R=40 Terminal SFS Collision Law
-- ============================================================================

structure ShaState (w : Nat) where
  a : BitVec w
  b : BitVec w
  c : BitVec w
  d : BitVec w
  e : BitVec w
  f : BitVec w
  g : BitVec w
  h : BitVec w

def shaStep {w : Nat} (S0 S1 : BitVec w → BitVec w)
    (ch maj : BitVec w → BitVec w → BitVec w → BitVec w)
    (st : ShaState w) (k wk : BitVec w) : ShaState w :=
  let t1 := st.h + S1 st.e + ch st.e st.f st.g + k + wk
  let t2 := S0 st.a + maj st.a st.b st.c
  ⟨t1 + t2, st.a, st.b, st.c, st.d + t1, st.e, st.f, st.g⟩

theorem shaStep_common_word_iff {w : Nat} (S0 S1 : BitVec w → BitVec w)
    (ch maj : BitVec w → BitVec w → BitVec w → BitVec w)
    (sL sR : ShaState w) (k wk : BitVec w) :
    shaStep S0 S1 ch maj sR k wk = shaStep S0 S1 ch maj sL k wk ↔ sR = sL := by
  constructor
  · intro heq
    cases sL with | mk aL bL cL dL eL fL gL hL =>
    cases sR with | mk aR bR cR dR eR fR gR hR =>
    simp only [shaStep, ShaState.mk.injEq] at heq ⊢
    rcases heq with ⟨htop, ha, hb, hc, hd, he, hf, hg⟩
    rw [ha, hb, hc] at htop
    rw [he, hf, hg] at htop hd
    have ht1 : hR + S1 eL + ch eL fL gL + k + wk = hL + S1 eL + ch eL fL gL + k + wk := by
      have := congrArg (· - (S0 aL + maj aL bL cL)) htop
      simpa [bv_sub_add_cancel_right] using this
    have hd_eq : dR = dL := by
      rw [ht1] at hd
      have := congrArg (· - (hL + S1 eL + ch eL fL gL + k + wk)) hd
      simpa [bv_sub_add_cancel_right] using this
    have hh_eq : hR = hL := by
      have := congrArg (· - (S1 eL + ch eL fL gL + k + wk)) ht1
      simpa [BitVec.add_assoc, bv_sub_add_cancel_right] using this
    exact ⟨ha, hb, hc, hd_eq, he, hf, hg, hh_eq⟩
  · intro h; rw [h]

theorem shaStep_active_word_collision_iff {w : Nat} (S0 S1 : BitVec w → BitVec w)
    (ch maj : BitVec w → BitVec w → BitVec w → BitVec w)
    (sL sR : ShaState w) (k wL wR : BitVec w) :
    shaStep S0 S1 ch maj sR k wR = shaStep S0 S1 ch maj sL k wL ↔
      (sR.a = sL.a ∧ sR.b = sL.b ∧ sR.c = sL.c ∧ sR.d = sL.d ∧
       sR.e = sL.e ∧ sR.f = sL.f ∧ sR.g = sL.g ∧
       sR.h - sL.h = -(wR - wL)) := by
  cases sL with | mk aL bL cL dL eL fL gL hL =>
  cases sR with | mk aR bR cR dR eR fR gR hR =>
  simp only [shaStep, ShaState.mk.injEq]
  constructor
  · rintro ⟨htop, ha, hb, hc, hd, he, hf, hg⟩
    rw [ha, hb, hc] at htop
    rw [he, hf, hg] at htop hd
    have ht1 : hR + S1 eL + ch eL fL gL + k + wR = hL + S1 eL + ch eL fL gL + k + wL := by
      have := congrArg (· - (S0 aL + maj aL bL cL)) htop
      simpa [bv_sub_add_cancel_right] using this
    have hd_eq : dR = dL := by
      rw [ht1] at hd
      have := congrArg (· - (hL + S1 eL + ch eL fL gL + k + wL)) hd
      simpa [bv_sub_add_cancel_right] using this
    have hsum0 : (hR - hL) + (wR - wL) = 0#w := by
      have h0 : (hR + S1 eL + ch eL fL gL + k + wR) - (hL + S1 eL + ch eL fL gL + k + wL) = 0#w := by
        rw [ht1, BitVec.sub_self]
      rw [← h0]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      have hr : hR + S1 eL + ch eL fL gL + k + wR +
                (-hL + -S1 eL + -ch eL fL gL + -k + -wL) =
                (hR + -hL) + (wR + -wL) +
                ((S1 eL + -S1 eL) + (ch eL fL gL + -ch eL fL gL) + (k + -k)) := by ac_rfl
      rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self,
          BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
    exact ⟨ha, hb, hc, hd_eq, he, hf, hg, bv_neg_eq_of_add_eq_zero _ _ hsum0⟩
  · rintro ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
    have hhw : hR + wR = hL + wL := by
      have hsub := bv_sub_eq_of_add hL hR _ hh
      rw [hsub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      have hr : hL + (-wR + wL) + wR = hL + wL + (wR + -wR) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.add_zero]
    have ht1 : hR + S1 eR + ch eR fR gR + k + wR = hL + S1 eL + ch eL fL gL + k + wL := by
      rw [he, hf, hg]
      have hr1 : hR + S1 eL + ch eL fL gL + k + wR = (hR + wR) + (S1 eL + ch eL fL gL + k) := by ac_rfl
      have hr2 : hL + S1 eL + ch eL fL gL + k + wL = (hL + wL) + (S1 eL + ch eL fL gL + k) := by ac_rfl
      rw [hr1, hr2, hhw]
    have ht2 : S0 aR + maj aR bR cR = S0 aL + maj aL bL cL := by rw [ha, hb, hc]
    refine ⟨?_, ha, hb, hc, ?_, he, hf, hg⟩
    · rw [ht1, ht2]
    · rw [hd, ht1]

private theorem shaStep_pullback_d {w : Nat} (S0 S1 : BitVec w → BitVec w)
    (ch maj : BitVec w → BitVec w → BitVec w → BitVec w)
    (sL sR : ShaState w) (k wL wR : BitVec w)
    (ha_out : (shaStep S0 S1 ch maj sR k wR).a = (shaStep S0 S1 ch maj sL k wL).a)
    (he_out : (shaStep S0 S1 ch maj sR k wR).e = (shaStep S0 S1 ch maj sL k wL).e)
    (ha : sR.a = sL.a) (hb : sR.b = sL.b) (hc : sR.c = sL.c) :
    sR.d = sL.d := by
  simp only [shaStep] at ha_out he_out
  have ht2 : S0 sR.a + maj sR.a sR.b sR.c = S0 sL.a + maj sL.a sL.b sL.c := by rw [ha, hb, hc]
  have ha2 : (sR.h + S1 sR.e + ch sR.e sR.f sR.g + k + wR) + (S0 sL.a + maj sL.a sL.b sL.c) =
             (sL.h + S1 sL.e + ch sL.e sL.f sL.g + k + wL) + (S0 sL.a + maj sL.a sL.b sL.c) := by
    rw [ht2] at ha_out; exact ha_out
  have ht1 : sR.h + S1 sR.e + ch sR.e sR.f sR.g + k + wR =
             sL.h + S1 sL.e + ch sL.e sL.f sL.g + k + wL := by
    have := congrArg (· - (S0 sL.a + maj sL.a sL.b sL.c)) ha2
    simpa [bv_sub_add_cancel_right] using this
  rw [ht1] at he_out
  have := congrArg (· - (sL.h + S1 sL.e + ch sL.e sL.f sL.g + k + wL)) he_out
  simpa [bv_sub_add_cancel_right] using this

private theorem shaStep_pullback_d_diff {w : Nat} (S0 S1 : BitVec w → BitVec w)
    (ch maj : BitVec w → BitVec w → BitVec w → BitVec w)
    (sL sR : ShaState w) (k wL wR diff : BitVec w)
    (ha_out : (shaStep S0 S1 ch maj sR k wR).a = (shaStep S0 S1 ch maj sL k wL).a)
    (he_diff : (shaStep S0 S1 ch maj sR k wR).e - (shaStep S0 S1 ch maj sL k wL).e = diff)
    (ha : sR.a = sL.a) (hb : sR.b = sL.b) (hc : sR.c = sL.c) :
    sR.d - sL.d = diff := by
  simp only [shaStep] at ha_out he_diff
  have ht2 : S0 sR.a + maj sR.a sR.b sR.c = S0 sL.a + maj sL.a sL.b sL.c := by rw [ha, hb, hc]
  have ha2 : (sR.h + S1 sR.e + ch sR.e sR.f sR.g + k + wR) + (S0 sL.a + maj sL.a sL.b sL.c) =
             (sL.h + S1 sL.e + ch sL.e sL.f sL.g + k + wL) + (S0 sL.a + maj sL.a sL.b sL.c) := by
    rw [ht2] at ha_out; exact ha_out
  have ht1 : sR.h + S1 sR.e + ch sR.e sR.f sR.g + k + wR =
             sL.h + S1 sL.e + ch sL.e sL.f sL.g + k + wL := by
    have := congrArg (· - (S0 sL.a + maj sL.a sL.b sL.c)) ha2
    simpa [bv_sub_add_cancel_right] using this
  rw [ht1, bv_cancel_add_right] at he_diff
  exact he_diff

/-- **Theorem 4 (Exact `S7` / `W38`-active R=40 Terminal SFS Collision Law & Pullback):** -/
theorem s7_r40_terminal_collision_interface {w : Nat}
    (S0 S1 : BitVec w → BitVec w)
    (ch maj : BitVec w → BitVec w → BitVec w → BitVec w)
    (S34L S34R : ShaState w)
    (k34 k35 k36 k37 k38 k39 : BitVec w)
    (W34L W34R W35L W35R W36L W36R W37L W37R W38L W38R W39 : BitVec w) :
    let S35L := shaStep S0 S1 ch maj S34L k34 W34L
    let S35R := shaStep S0 S1 ch maj S34R k34 W34R
    let S36L := shaStep S0 S1 ch maj S35L k35 W35L
    let S36R := shaStep S0 S1 ch maj S35R k35 W35R
    let S37L := shaStep S0 S1 ch maj S36L k36 W36L
    let S37R := shaStep S0 S1 ch maj S36R k36 W36R
    let S38L := shaStep S0 S1 ch maj S37L k37 W37L
    let S38R := shaStep S0 S1 ch maj S37R k37 W37R
    let S39L := shaStep S0 S1 ch maj S38L k38 W38L
    let S39R := shaStep S0 S1 ch maj S38R k38 W38R
    let S40L := shaStep S0 S1 ch maj S39L k39 W39
    let S40R := shaStep S0 S1 ch maj S39R k39 W39
    (S40R = S40L ↔ S39R = S39L) ∧
    (S40R = S40L ↔
      (S38R.a = S38L.a ∧ S38R.b = S38L.b ∧ S38R.c = S38L.c ∧ S38R.d = S38L.d ∧
       S38R.e = S38L.e ∧ S38R.f = S38L.f ∧ S38R.g = S38L.g ∧
       S38R.h - S38L.h = -(W38R - W38L))) ∧
    (S40R = S40L →
      S37R.d = S37L.d ∧ S36R.d = S36L.d ∧ S35R.d = S35L.d ∧
      S34R.d - S34L.d = -(W38R - W38L)) ∧
    ((S38R = S38L ∧ W38R ≠ W38L) → S40R ≠ S40L) := by
  intro S35L S35R S36L S36R S37L S37R S38L S38R S39L S39R S40L S40R
  have h40_39 : S40R = S40L ↔ S39R = S39L :=
    shaStep_common_word_iff S0 S1 ch maj S39L S39R k39 W39
  have h39_38 := shaStep_active_word_collision_iff S0 S1 ch maj S38L S38R k38 W38L W38R
  have h40_iff := h40_39.trans h39_38
  refine ⟨h40_39, h40_iff, ?_, ?_⟩
  · intro h40
    rcases h40_iff.mp h40 with ⟨ha38, hb38, hc38, hd38, he38, hf38, hg38, hh38⟩
    have hb37 : S37R.a = S37L.a := hb38
    have hc37 : S37R.b = S37L.b := hc38
    have hd37 : S37R.c = S37L.c := hd38
    have hd37_eq : S37R.d = S37L.d :=
      shaStep_pullback_d S0 S1 ch maj S37L S37R k37 W37L W37R ha38 he38 hb37 hc37 hd37
    have hb36 : S36R.a = S36L.a := hc37
    have hc36 : S36R.b = S36L.b := hd37
    have hd36 : S36R.c = S36L.c := hd37_eq
    have hd36_eq : S36R.d = S36L.d :=
      shaStep_pullback_d S0 S1 ch maj S36L S36R k36 W36L W36R hb38 hf38 hb36 hc36 hd36
    have hb35 : S35R.a = S35L.a := hc36
    have hc35 : S35R.b = S35L.b := hd36
    have hd35 : S35R.c = S35L.c := hd36_eq
    have hd35_eq : S35R.d = S35L.d :=
      shaStep_pullback_d S0 S1 ch maj S35L S35R k35 W35L W35R hc38 hg38 hb35 hc35 hd35
    have hb34 : S34R.a = S34L.a := hc35
    have hc34 : S34R.b = S34L.b := hd35
    have hd34 : S34R.c = S34L.c := hd35_eq
    have hd34_diff : S34R.d - S34L.d = -(W38R - W38L) :=
      shaStep_pullback_d_diff S0 S1 ch maj S34L S34R k34 W34L W34R (-(W38R - W38L)) hd38 hh38 hb34 hc34 hd34
    exact ⟨hd37_eq, hd36_eq, hd35_eq, hd34_diff⟩
  · rintro ⟨hs38, hw38⟩ h40
    rcases h40_iff.mp h40 with ⟨_, _, _, _, _, _, _, hh⟩
    rw [hs38, BitVec.sub_self] at hh
    have hw0 : W38R - W38L = 0#w := by
      have := congrArg (-·) hh
      simpa [BitVec.neg_zero, BitVec.neg_neg] using this.symm
    exact hw38 (bv_eq_of_sub_eq_zero _ _ hw0)

#print axioms s0_32_right_inv
#print axioms s0_32_left_inv
#print axioms s1_32_right_inv
#print axioms s1_32_left_inv
#print axioms s7_triangular_chart_bijection
#print axioms s7_sha256_32bit_chart_bijection
#print axioms z02_triangular_chart_bijection
#print axioms literal_common_xor_zero_curvature
#print axioms literal_common_xor_subspace_closed
#print axioms classZ_automatic_dW39_zero
#print axioms z05_plus1_unsat
#print axioms z05_plus2_unsat
#print axioms z05_plus7_unsat
#print axioms s7_r40_terminal_collision_interface

end Wild5ClassZS7R40

-- Complete direct axiom audit for all helper lemmas/theorems:
#print axioms Wild5ClassZS7R40.s0_32_zero
#print axioms Wild5ClassZS7R40.s1_32_zero
#print axioms Wild5ClassZS7R40.s0_32_xor
#print axioms Wild5ClassZS7R40.s1_32_xor
#print axioms Wild5ClassZS7R40.s0_32_inj
#print axioms Wild5ClassZS7R40.s1_32_inj
#print axioms Wild5ClassZS7R40.shaStep_common_word_iff
#print axioms Wild5ClassZS7R40.shaStep_active_word_collision_iff
