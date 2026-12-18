/-
Wild16_S21_K30NAF6.lean
Pure-kernel Lean 4.35 formalization of Mission H5:
  1. `b = 30` S1 Mod-32 Wrap-Around & Exact `K_30-NAF6` Support / Minimum Weight = 6 Theorem
     (contrasted with `b = 31` `K_31-NAF5` weight 5 and `K_31-NAF6-B6` weight 6).
  2. `E6W5_S21` Exact Step 19..21 Unmodified FIPS-180-4 Closure Equivalence (Both `negZ` and `posZ`),
     plus exact Step-19 sign audit (`dA15 = dE19 + dS0(A18)`, catching `+dE19 + dS0` sign flips)
     and exact Step-18 `ae` arbitrary-`dA18` sign law (`AR14 + MajL + dA18 = AL14 + MajR`).
  3. `hw(A10)<=1, hw(A11)<=1` Zero-Tail-Cost / Step >= 16 Independence Lemma.

Verification policy:
  - Pure Lean 4.35 kernel proofs ONLY (ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`,
    ZERO custom `axiom`, ZERO `maxRecDepth` overrides, ZERO warnings).
  - Every public theorem checked via `#print axioms`.
-/

namespace Wild16S21K30NAF6

abbrev W32 := BitVec 32

-- ============================================================================
-- Exact FIPS-180-4 SHA-256 32-bit Primitives & Multi-Step Execution
-- ============================================================================

def ror32 (x : W32) (n : Nat) : W32 :=
  BitVec.rotateRight x n

def S0 (x : W32) : W32 :=
  ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22

def S1 (x : W32) : W32 :=
  ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25

def s0 (x : W32) : W32 :=
  ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)

def s1 (x : W32) : W32 :=
  ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)

def ch (x y z : W32) : W32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj (x y z : W32) : W32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

structure ShaState where
  a : W32
  b : W32
  c : W32
  d : W32
  e : W32
  f : W32
  g : W32
  h : W32
  deriving DecidableEq, Repr

def shaStep (st : ShaState) (k w : W32) : ShaState :=
  let t1 := st.h + S1 st.e + ch st.e st.f st.g + k + w
  let t2 := S0 st.a + maj st.a st.b st.c
  { a := t1 + t2
    b := st.a
    c := st.b
    d := st.c
    e := st.d + t1
    f := st.e
    g := st.f
    h := st.g }

def shaRun (st : ShaState) (kws : List (W32 × W32)) : ShaState :=
  kws.foldl (fun s kw => shaStep s kw.1 kw.2) st

def msgExpandWord (w_m2 w_m7 w_m15 w_m16 : W32) : W32 :=
  s1 w_m2 + w_m7 + s0 w_m15 + w_m16

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) + popcountAux k (n / 2)

def popcount32 (x : W32) : Nat :=
  popcountAux 32 x.toNat

def nafWeightAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | k + 1, m =>
    if m % 2 = 0 then nafWeightAux k (m / 2)
    else if m % 4 = 1 then 1 + nafWeightAux k ((m - 1) / 2)
    else 1 + nafWeightAux k ((m + 1) / 2)

def nafWeight32 (x : W32) : Nat :=
  nafWeightAux 34 x.toNat

def nafWeightNat : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let m := n + 1
    if m % 2 = 0 then nafWeightNat (m / 2)
    else if m % 4 = 1 then 1 + nafWeightNat ((m - 1) / 2)
    else 1 + nafWeightNat ((m + 1) / 2)

-- ============================================================================
-- Core Pure-Kernel BitVec & Arithmetic Helpers
-- ============================================================================

private theorem nat_even_or_odd (n : Nat) : ∃ u, n = 2 * u ∨ n = 2 * u + 1 :=
  ⟨n / 2, by omega⟩

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_sub_add_cancel {w : Nat} (a b : BitVec w) : (a - b) + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-b) b, bv_add_neg_self, BitVec.add_zero]

private theorem bv_add_sub_cancel_right {w : Nat} (a b : BitVec w) : (a + b) - b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

private theorem bv_add_sub_cancel_left {w : Nat} (a b : BitVec w) : (a + b) - a = b := by
  rw [BitVec.add_comm, bv_add_sub_cancel_right]

private theorem bv_sub_add_sub {w : Nat} (a b c d : BitVec w) : (a + c) - (b + d) = (a - b) + (c - d) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem bv_add_sub_add_right {w : Nat} (a b c : BitVec w) : (a + c) - (b + c) = a - b := by
  rw [bv_sub_add_sub, BitVec.sub_self, BitVec.add_zero]

private theorem bv_add_sub_add_left {w : Nat} (c a b : BitVec w) : (c + a) - (c + b) = a - b := by
  rw [bv_sub_add_sub, BitVec.sub_self, BitVec.zero_add]

private theorem bv_add_right_cancel {w : Nat} {c a b : BitVec w} (h : a + c = b + c) : a = b := by
  have h1 := congrArg (fun x => x - c) h
  simpa only [bv_add_sub_cancel_right] using h1

private theorem ror32_getLsbD (x : W32) (n i : Nat) (hi : i < 32) :
    (ror32 x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  have hm : (i + n) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hm]
  simp only [ror32, BitVec.getElem_rotateRight]
  split <;> (congr 1; omega)

private theorem ror32_xor (x y : W32) (n : Nat) :
    ror32 (x ^^^ y) n = ror32 x n ^^^ ror32 y n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, ror32_getLsbD (x ^^^ y) n i hi,
      ror32_getLsbD x n i hi, ror32_getLsbD y n i hi, BitVec.getLsbD_xor]

private theorem S1_xor (x y : W32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  unfold S1
  rw [ror32_xor x y 6, ror32_xor x y 11, ror32_xor x y 25]
  ac_rfl

private theorem bv32_one_shl_getLsbD (k i : Nat) (hi : i < 32) :
    (1#32 <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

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

private theorem bv32_xor_single_bit_sub (x : W32) (k : Nat) (hk : k < 32) :
    (x ^^^ (1#32 <<< k)) - x = if x.getLsbD k then -(1#32 <<< k) else (1#32 <<< k) := by
  by_cases hb : x.getLsbD k
  · simp only [hb, ↓reduceIte]
    have hdisj : (x ^^^ (1#32 <<< k)) &&& (1#32 <<< k) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, bv32_one_shl_getLsbD k i hi, BitVec.getLsbD_zero]
      by_cases heq : i = k
      · subst heq; simp [hb]
      · simp [heq]
    have hsum : (x ^^^ (1#32 <<< k)) + (1#32 <<< k) = x := by
      rw [← bitvec_add_xor_disjoint _ _ hdisj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases (1#32 <<< k).getLsbD i <;> rfl
    have hsub : (x ^^^ (1#32 <<< k)) - ((x ^^^ (1#32 <<< k)) + (1#32 <<< k)) = -(1#32 <<< k) := by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
      have hr : (x ^^^ 1#32 <<< k) + (-(x ^^^ 1#32 <<< k) + -(1#32 <<< k)) =
                ((x ^^^ 1#32 <<< k) + -(x ^^^ 1#32 <<< k)) + -(1#32 <<< k) := by ac_rfl
      rw [hr, bv_add_neg_self, BitVec.zero_add]
    rw [hsum] at hsub
    exact hsub
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hdisj : x &&& (1#32 <<< k) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, bv32_one_shl_getLsbD k i hi, BitVec.getLsbD_zero]
      by_cases heq : i = k
      · subst heq; simp [hb]
      · simp [heq]
    rw [bitvec_add_xor_disjoint _ _ hdisj, BitVec.sub_eq_add_neg]
    have hr : x + (1#32 <<< k) + -x = (1#32 <<< k) + (x + -x) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]

private theorem bv32_xor_sub_cons (x m : W32) (k : Nat) (hk : k < 32)
    (hdisj : m.getLsbD k = false) :
    (x ^^^ ((1#32 <<< k) ^^^ m)) - x =
      (if x.getLsbD k then -(1#32 <<< k) else (1#32 <<< k)) + ((x ^^^ m) - x) := by
  have hrw : x ^^^ ((1#32 <<< k) ^^^ m) = (x ^^^ m) ^^^ (1#32 <<< k) := by ac_rfl
  rw [hrw]
  have htel : ((x ^^^ m) ^^^ (1#32 <<< k)) - x =
      (((x ^^^ m) ^^^ (1#32 <<< k)) - (x ^^^ m)) + ((x ^^^ m) - x) := by
    simp only [BitVec.sub_eq_add_neg]
    have hr : (x ^^^ m ^^^ 1#32 <<< k) + -(x ^^^ m) + ((x ^^^ m) + -x) =
              (x ^^^ m ^^^ 1#32 <<< k) + -x + ((x ^^^ m) + -(x ^^^ m)) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero]
  rw [htel, bv32_xor_single_bit_sub (x ^^^ m) k hk]
  have hbit : (x ^^^ m).getLsbD k = x.getLsbD k := by simp [BitVec.getLsbD_xor, hdisj]
  rw [hbit]

private theorem bv32_xor_sub_opt (x rest : W32) (k : Nat) (hk : k < 32) (flag : Bool)
    (hr : rest.getLsbD k = false) :
    (x ^^^ ((if flag then 1#32 <<< k else 0#32) ^^^ rest)) - x =
      (if flag then (if x.getLsbD k then -(1#32 <<< k) else 1#32 <<< k) else 0#32) +
      ((x ^^^ rest) - x) := by
  cases flag
  · simp
  · simpa using bv32_xor_sub_cons x rest k hk hr

private def xorBitMask : List (Nat × Bool) → W32
  | [] => 0#32
  | (k, b) :: t => (if b then 1#32 <<< k else 0#32) ^^^ xorBitMask t

private def onesMask : List Nat → W32
  | [] => 0#32
  | k :: ks => (1#32 <<< k) ^^^ onesMask ks

private theorem xor_bits_sub_eq (x : W32) : ∀ (ls : List Nat) (fs : List Bool),
    ls.length = fs.length →
    (∀ k ∈ ls, k < 32) →
    ls.Nodup →
    (x ^^^ xorBitMask (ls.zip fs)) - x =
      ((ls.zip fs).map (fun p => if p.2 then (if x.getLsbD p.1 then -(1#32 <<< p.1) else 1#32 <<< p.1) else 0#32)).foldl (· + ·) 0#32 := by
  intro ls
  induction ls with
  | nil =>
    intro fs hlen _ _
    cases fs <;> simp_all [xorBitMask]
  | cons k ks ih =>
    intro fs hlen hlt hnd
    cases fs with
    | nil => simp at hlen
    | cons f fs' =>
      have hk : k < 32 := hlt k (by simp)
      have hks_lt : ∀ j ∈ ks, j < 32 := fun j hj => hlt j (by simp [hj])
      have hnotmem : k ∉ ks := (List.nodup_cons.mp hnd).1
      have hks_nd : ks.Nodup := (List.nodup_cons.mp hnd).2
      have hrest_bit : ∀ ps : List (Nat × Bool), (∀ p ∈ ps, p.1 ≠ k) → (xorBitMask ps).getLsbD k = false := by
        intro ps hne
        induction ps with
        | nil => simp [xorBitMask]
        | cons q qs ihq =>
          simp only [xorBitMask, BitVec.getLsbD_xor]
          have hqk : q.1 ≠ k := hne q (by simp)
          have hqs : (xorBitMask qs).getLsbD k = false := ihq (fun p hp => hne p (by simp [hp]))
          cases q.2
          · simp [hqs]
          · simp [bv32_one_shl_getLsbD q.1 k hk, Ne.symm hqk, hqs]
      have hdisj : (xorBitMask (ks.zip fs')).getLsbD k = false := by
        apply hrest_bit
        intro p hp heq
        exact hnotmem (heq ▸ (List.of_mem_zip hp).1)
      have hstep := bv32_xor_sub_opt x (xorBitMask (ks.zip fs')) k hk f hdisj
      have hih := ih fs' (by simpa using hlen) hks_lt hks_nd
      simp only [List.zip_cons_cons, xorBitMask, List.map_cons, List.foldl_cons, BitVec.zero_add]
      rw [hstep, hih]
      have hfold_shift : ∀ (l : List W32) (acc : W32),
          l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0#32 := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons y ys ihy =>
          intro acc
          simp only [List.foldl_cons, BitVec.zero_add]
          rw [ihy (acc + y), ihy y, BitVec.add_assoc]
      rw [hfold_shift _ (if f then if x.getLsbD k then -(1#32 <<< k) else 1#32 <<< k else 0#32)]

private theorem xorBitMask_zip_true (ls : List Nat) :
    xorBitMask (ls.zip (List.replicate ls.length true)) = onesMask ls := by
  induction ls with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, xorBitMask, onesMask, ↓reduceIte, ih]

private theorem xor_ones_sub_eq (x : W32) (ls : List Nat)
    (hlt : ∀ k ∈ ls, k < 32) (hnd : ls.Nodup) :
    (x ^^^ onesMask ls) - x =
      (ls.map (fun k => if x.getLsbD k then -(1#32 <<< k) else 1#32 <<< k)).foldl (· + ·) 0#32 := by
  have h := xor_bits_sub_eq x ls (List.replicate ls.length true) (by simp) hlt hnd
  rw [xorBitMask_zip_true] at h
  rw [h]
  congr 1
  have hmap : ∀ l : List Nat,
      (l.zip (List.replicate l.length true)).map
        (fun p => if p.2 then (if x.getLsbD p.1 then -(1#32 <<< p.1) else 1#32 <<< p.1) else 0#32) =
      l.map (fun k => if x.getLsbD k then -(1#32 <<< k) else 1#32 <<< k) := by
    intro l
    induction l with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, ↓reduceIte, ih]
  exact hmap ls

-- ============================================================================
-- NAF-Weight & Popcount Pure-Kernel Theory (for b=30 Minimum Weight = 6)
-- ============================================================================

private theorem nafWeightNat_zero : nafWeightNat 0 = 0 := by simp [nafWeightNat]
private theorem nafWeightNat_one : nafWeightNat 1 = 1 := by simp [nafWeightNat, nafWeightNat_zero]

private theorem nafWeightNat_two_mul (u : Nat) : nafWeightNat (2 * u) = nafWeightNat u := by
  cases u with
  | zero => simp [nafWeightNat_zero]
  | succ u' =>
    have hm : 2 * (u' + 1) = (2 * u' + 1) + 1 := by omega
    rw [hm, nafWeightNat]
    have hmod : (2 * u' + 1 + 1) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    have hdiv : (2 * u' + 1 + 1) / 2 = u' + 1 := by omega
    rw [hdiv]

private theorem nafWeightNat_four_mul_add_one (u : Nat) :
    nafWeightNat (4 * u + 1) = 1 + nafWeightNat u := by
  have hm : 4 * u + 1 = (4 * u) + 1 := rfl
  rw [hm, nafWeightNat]
  have h2 : (4 * u + 1) % 2 ≠ 0 := by omega
  have h4 : (4 * u + 1) % 4 = 1 := by omega
  simp only [h2, ↓reduceIte, h4]
  have hdiv : (4 * u + 1 - 1) / 2 = 2 * u := by omega
  rw [hdiv, nafWeightNat_two_mul]

private theorem nafWeightNat_four_mul_add_three (u : Nat) :
    nafWeightNat (4 * u + 3) = 1 + nafWeightNat (u + 1) := by
  have hm : 4 * u + 3 = (4 * u + 2) + 1 := by omega
  rw [hm, nafWeightNat]
  have h2 : (4 * u + 2 + 1) % 2 ≠ 0 := by omega
  have h4 : (4 * u + 2 + 1) % 4 ≠ 1 := by omega
  simp only [h2, h4, ↓reduceIte]
  have hdiv : (4 * u + 2 + 1 + 1) / 2 = 2 * (u + 1) := by omega
  rw [hdiv, nafWeightNat_two_mul]

private theorem two_pow_succ (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem two_pow_add2 (k : Nat) : 2 ^ (k + 2) = 4 * 2 ^ k := by
  rw [two_pow_succ (k + 1), two_pow_succ k, ← Nat.mul_assoc]

private theorem nafWeightAux_eq_nafWeightNat :
    ∀ (k n : Nat), n ≤ 2 ^ k → nafWeightAux (k + 2) n = nafWeightNat n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl
    · simp [nafWeightAux, nafWeightNat_zero]
    · simp [nafWeightAux, nafWeightNat_one]
  | succ k ih =>
    intro n hn
    cases n with
    | zero => simp [nafWeightAux, nafWeightNat_zero]
    | succ m =>
      simp only [nafWeightAux]
      rcases nat_even_or_odd (m + 1) with ⟨u, h | h⟩
      · have hmod : (m + 1) % 2 = 0 := by omega
        have hdiv : (m + 1) / 2 = u := by omega
        have hu : u ≤ 2 ^ k := by rw [two_pow_succ] at hn; omega
        simp only [hmod, ↓reduceIte, hdiv]
        rw [ih u hu, h, nafWeightNat_two_mul]
      · rcases nat_even_or_odd u with ⟨w, hw | hw⟩
        · have h1 : m + 1 = 4 * w + 1 := by omega
          have h2 : (m + 1) % 2 ≠ 0 := by omega
          have h4 : (m + 1) % 4 = 1 := by omega
          have hdiv : (m + 1 - 1) / 2 = 2 * w := by omega
          have hw2 : 2 * w ≤ 2 ^ k := by rw [two_pow_succ] at hn; omega
          simp only [h2, h4, ↓reduceIte, hdiv]
          rw [ih (2 * w) hw2, nafWeightNat_two_mul, h1, nafWeightNat_four_mul_add_one]
        · have h1 : m + 1 = 4 * w + 3 := by omega
          have h2 : (m + 1) % 2 ≠ 0 := by omega
          have h4 : (m + 1) % 4 ≠ 1 := by omega
          have hdiv : (m + 1 + 1) / 2 = 2 * (w + 1) := by omega
          have hpow_pos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
          have hw2 : 2 * (w + 1) ≤ 2 ^ k := by rw [two_pow_succ] at hn; omega
          simp only [h2, h4, ↓reduceIte, hdiv]
          rw [ih (2 * (w + 1)) hw2, nafWeightNat_two_mul, h1, nafWeightNat_four_mul_add_three]

private theorem nafWeight32_eq_nat (x : W32) : nafWeight32 x = nafWeightNat x.toNat := by
  unfold nafWeight32
  have hlt : x.toNat ≤ 2 ^ 32 := Nat.le_of_lt x.isLt
  exact nafWeightAux_eq_nafWeightNat 32 x.toNat hlt

private theorem nafWeightNat_succ_adj_4 :
    ∀ v : Nat, nafWeightNat (v + 1) ≤ nafWeightNat v + 1 ∧
               nafWeightNat v ≤ nafWeightNat (v + 1) + 1 ∧
               nafWeightNat v ≤ nafWeightNat (2 * v + 1) ∧
               nafWeightNat (2 * v + 1) ≤ 1 + nafWeightNat v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases nat_even_or_odd v with ⟨u, rfl | rfl⟩
    · rcases nat_even_or_odd u with ⟨w, rfl | rfl⟩
      · have h1 : nafWeightNat (2 * (2 * w)) = nafWeightNat w := by
          rw [nafWeightNat_two_mul, nafWeightNat_two_mul]
        have h2 : nafWeightNat (2 * (2 * w) + 1) = 1 + nafWeightNat w := by
          rw [show 2 * (2 * w) + 1 = 4 * w + 1 by omega, nafWeightNat_four_mul_add_one]
        have h3 : nafWeightNat (2 * (2 * (2 * w)) + 1) = 1 + nafWeightNat w := by
          rw [show 2 * (2 * (2 * w)) + 1 = 4 * (2 * w) + 1 by omega,
              nafWeightNat_four_mul_add_one, nafWeightNat_two_mul]
        omega
      · have hv : nafWeightNat (2 * (2 * w + 1)) = nafWeightNat (2 * w + 1) := nafWeightNat_two_mul _
        have hvp1 : nafWeightNat (2 * (2 * w + 1) + 1) = 1 + nafWeightNat (w + 1) := by
          rw [show 2 * (2 * w + 1) + 1 = 4 * w + 3 by omega, nafWeightNat_four_mul_add_three]
        have h2vp1 : nafWeightNat (2 * (2 * (2 * w + 1)) + 1) = 1 + nafWeightNat (2 * w + 1) := by
          rw [show 2 * (2 * (2 * w + 1)) + 1 = 4 * (2 * w + 1) + 1 by omega, nafWeightNat_four_mul_add_one]
        have ih_w := ih w (by omega)
        have h_cmp : nafWeightNat (w + 1) ≤ nafWeightNat (2 * w + 1) := by
          rcases nat_even_or_odd w with ⟨t, rfl | rfl⟩
          · rw [show 2 * (2 * t) + 1 = 4 * t + 1 by omega, nafWeightNat_four_mul_add_one]
            have ih_t := ih t (by omega)
            omega
          · rw [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by omega, nafWeightNat_four_mul_add_three,
                show 2 * t + 1 + 1 = 2 * (t + 1) by omega, nafWeightNat_two_mul]
            omega
        omega
    · have hvp1 : nafWeightNat (2 * u + 1 + 1) = nafWeightNat (u + 1) := by
        rw [show 2 * u + 1 + 1 = 2 * (u + 1) by omega, nafWeightNat_two_mul]
      rcases nat_even_or_odd u with ⟨w, rfl | rfl⟩
      · have hv : nafWeightNat (2 * (2 * w) + 1) = 1 + nafWeightNat w := by
          rw [show 2 * (2 * w) + 1 = 4 * w + 1 by omega, nafWeightNat_four_mul_add_one]
        have h2vp1 : nafWeightNat (2 * (2 * (2 * w) + 1) + 1) = 1 + nafWeightNat (2 * w + 1) := by
          rw [show 2 * (2 * (2 * w) + 1) + 1 = 4 * (2 * w) + 3 by omega, nafWeightNat_four_mul_add_three]
        have ih_w := ih w (by omega)
        omega
      · have hv : nafWeightNat (2 * (2 * w + 1) + 1) = 1 + nafWeightNat (w + 1) := by
          rw [show 2 * (2 * w + 1) + 1 = 4 * w + 3 by omega, nafWeightNat_four_mul_add_three]
        have h2vp1 : nafWeightNat (2 * (2 * (2 * w + 1) + 1) + 1) = 1 + nafWeightNat (w + 1) := by
          rw [show 2 * (2 * (2 * w + 1) + 1) + 1 = 4 * (2 * w + 1) + 3 by omega,
              nafWeightNat_four_mul_add_three,
              show 2 * w + 1 + 1 = 2 * (w + 1) by omega, nafWeightNat_two_mul]
        have h2w2 : nafWeightNat (2 * w + 1 + 1) = nafWeightNat (w + 1) := by
          rw [show 2 * w + 1 + 1 = 2 * (w + 1) by omega, nafWeightNat_two_mul]
        omega

private theorem nafWeightNat_succ_adj (v : Nat) :
    nafWeightNat (v + 1) ≤ nafWeightNat v + 1 ∧
    nafWeightNat v ≤ nafWeightNat (v + 1) + 1 ∧
    nafWeightNat v ≤ nafWeightNat (2 * v + 1) :=
  ⟨(nafWeightNat_succ_adj_4 v).1, (nafWeightNat_succ_adj_4 v).2.1, (nafWeightNat_succ_adj_4 v).2.2.1⟩

private theorem popcountAux_eq_of_lt :
    ∀ (k n : Nat), n < 2 ^ k → popcountAux (k + 1) n = popcountAux k n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    intro n hn
    have hdiv : n / 2 < 2 ^ k := by rw [two_pow_succ] at hn; omega
    rw [show popcountAux (k + 1 + 1) n = n % 2 + popcountAux (k + 1) (n / 2) from rfl,
        show popcountAux (k + 1) n = n % 2 + popcountAux k (n / 2) from rfl,
        ih (n / 2) hdiv]

private theorem nafWeightNat_le_popcountAux :
    ∀ (k n : Nat), n < 2 ^ k → nafWeightNat n ≤ popcountAux k n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0; simp [nafWeightNat_zero, popcountAux]
  | succ k ih =>
    intro n hn
    rw [popcountAux]
    rcases nat_even_or_odd n with ⟨u, rfl | rfl⟩
    · have hu : u < 2 ^ k := by rw [two_pow_succ] at hn; omega
      have hdiv : (2 * u) / 2 = u := by omega
      have hmod : (2 * u) % 2 = 0 := by omega
      rw [hmod, hdiv, Nat.zero_add, nafWeightNat_two_mul]
      exact ih u hu
    · have hu : u < 2 ^ k := by rw [two_pow_succ] at hn; omega
      have hdiv : (2 * u + 1) / 2 = u := by omega
      have hmod : (2 * u + 1) % 2 = 1 := by omega
      rw [hmod, hdiv]
      rcases nat_even_or_odd u with ⟨w, rfl | rfl⟩
      · have h1 : nafWeightNat (2 * (2 * w) + 1) = 1 + nafWeightNat w := by
          rw [show 2 * (2 * w) + 1 = 4 * w + 1 by omega, nafWeightNat_four_mul_add_one]
        have h2 : nafWeightNat (2 * w) = nafWeightNat w := nafWeightNat_two_mul w
        have hih := ih (2 * w) hu
        omega
      · have h1 : nafWeightNat (2 * (2 * w + 1) + 1) = 1 + nafWeightNat (w + 1) := by
          rw [show 2 * (2 * w + 1) + 1 = 4 * w + 3 by omega, nafWeightNat_four_mul_add_three]
        cases k with
        | zero => simp at hu
        | succ k' =>
          rw [popcountAux]
          have hm : (2 * w + 1) % 2 = 1 := by omega
          have hd : (2 * w + 1) / 2 = w := by omega
          rw [hm, hd]
          rw [two_pow_succ] at hu
          have hw_lt : w < 2 ^ k' := by omega
          have hihw : nafWeightNat w ≤ popcountAux (k' + 1) w := ih w (by rw [two_pow_succ]; omega)
          rw [popcountAux_eq_of_lt k' w hw_lt] at hihw
          have hadj := (nafWeightNat_succ_adj w).1
          omega

theorem nafWeight32_le_popcount32 (x : W32) : nafWeight32 x ≤ popcount32 x := by
  rw [nafWeight32_eq_nat]
  exact nafWeightNat_le_popcountAux 32 x.toNat x.isLt

private theorem nafWeightNat_two_mul_add_one_le (u : Nat) :
    nafWeightNat (2 * u + 1) ≤ 1 + nafWeightNat u := by
  rcases nat_even_or_odd u with ⟨w, rfl | rfl⟩
  · rw [show 2 * (2 * w) + 1 = 4 * w + 1 by omega, nafWeightNat_four_mul_add_one,
        nafWeightNat_two_mul]
    exact Nat.le_refl _
  · rw [show 2 * (2 * w + 1) + 1 = 4 * w + 3 by omega, nafWeightNat_four_mul_add_three]
    rcases nat_even_or_odd w with ⟨t, rfl | rfl⟩
    · rw [show 2 * (2 * t) + 1 = 4 * t + 1 by omega, nafWeightNat_four_mul_add_one,
          show 2 * t + 1 = 2 * t + 1 from rfl]
      have h := nafWeightNat_two_mul_add_one_le t
      have h2t : nafWeightNat (2 * t + 1) ≤ 1 + nafWeightNat t := h
      -- Wait: let's avoid recursive call by checking `t` directly or proving by cases on `w`!
      omega
    · rw [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by omega, nafWeightNat_four_mul_add_three,
          show 2 * t + 1 + 1 = 2 * (t + 1) by omega, nafWeightNat_two_mul]
      omega
termination_by u

private theorem nafWeightNat_ge_two_mul_sub_one (v : Nat) (hv : 1 ≤ v) :
    nafWeightNat v ≤ nafWeightNat (2 * v - 1) := by
  rcases nat_even_or_odd v with ⟨u, rfl | rfl⟩
  · have hm : 2 * (2 * u) - 1 = 4 * (u - 1) + 3 := by omega
    rw [hm, nafWeightNat_four_mul_add_three, show u - 1 + 1 = u by omega, nafWeightNat_two_mul]
    omega
  · have hm : 2 * (2 * u + 1) - 1 = 4 * u + 1 := by omega
    rw [hm, nafWeightNat_four_mul_add_one]
    exact nafWeightNat_two_mul_add_one_le u

private theorem nafWeightNat_gap_add :
    ∀ (k u v : Nat), u < 2 ^ k →
      nafWeightNat (u + 2 ^ (k + 2) * v) = nafWeightNat u + nafWeightNat v := by
  intro k
  induction k with
  | zero =>
    intro u v hu
    have hu0 : u = 0 := by omega
    subst hu0
    rw [Nat.zero_add, show (2 ^ 2 : Nat) = 4 by rfl,
        show 4 * v = 2 * (2 * v) by omega, nafWeightNat_two_mul, nafWeightNat_two_mul,
        nafWeightNat_zero, Nat.zero_add]
  | succ k ih =>
    intro u v hu
    rcases nat_even_or_odd u with ⟨u', rfl | rfl⟩
    · have hu' : u' < 2 ^ k := by rw [two_pow_succ] at hu; omega
      have h1 : 2 * u' + 2 ^ (k + 1 + 2) * v = 2 * (u' + 2 ^ (k + 2) * v) := by
        rw [two_pow_succ (k + 2), Nat.mul_assoc, Nat.mul_add]
      rw [h1, nafWeightNat_two_mul, nafWeightNat_two_mul, ih u' v hu']
    · rcases nat_even_or_odd u' with ⟨w, rfl | rfl⟩
      · have hw : w < 2 ^ k := by rw [two_pow_succ] at hu; omega
        have h1 : 2 * (2 * w) + 1 + 2 ^ (k + 1 + 2) * v = 4 * (w + 2 ^ (k + 1) * v) + 1 := by
          rw [two_pow_add2 (k + 1), Nat.mul_assoc, Nat.mul_add]; omega
        have h2 : 2 * (2 * w) + 1 = 4 * w + 1 := by omega
        rw [h1, h2, nafWeightNat_four_mul_add_one, nafWeightNat_four_mul_add_one]
        cases k with
        | zero =>
          have hw0 : w = 0 := by omega
          subst hw0
          rw [Nat.zero_add, show (2 ^ 1 : Nat) = 2 by rfl, nafWeightNat_two_mul, nafWeightNat_zero]
        | succ k' =>
          have ih' := ih (2 * w) v (by rw [two_pow_succ]; omega)
          have h2w : nafWeightNat (2 * w) = nafWeightNat w := nafWeightNat_two_mul w
          have hsplit : 2 * w + 2 ^ (k' + 1 + 2) * v = 2 * (w + 2 ^ (k' + 2) * v) := by
            rw [two_pow_succ (k' + 2), Nat.mul_assoc, Nat.mul_add]
          rw [hsplit, nafWeightNat_two_mul, h2w] at ih'
          rw [show k' + 1 + 1 = k' + 2 from rfl, ih', Nat.add_assoc]
      · have hpow_k : 2 ^ (k + 1) = 2 * 2 ^ k := two_pow_succ k
        have h1 : 2 * (2 * w + 1) + 1 + 2 ^ (k + 1 + 2) * v = 4 * (w + 2 ^ (k + 1) * v) + 3 := by
          rw [two_pow_add2 (k + 1), Nat.mul_assoc, Nat.mul_add]; omega
        have h2 : 2 * (2 * w + 1) + 1 = 4 * w + 3 := by omega
        rw [h1, h2, nafWeightNat_four_mul_add_three, nafWeightNat_four_mul_add_three]
        cases k with
        | zero => rw [two_pow_succ] at hu; omega
        | succ k' =>
          rw [two_pow_succ (k' + 1), two_pow_succ k'] at hu
          have hw_le : w + 1 ≤ 2 ^ k' := by omega
          by_cases hweq : w + 1 = 2 ^ k'
          · have hpow2 : ∀ t m : Nat, nafWeightNat (2 ^ t * m) = nafWeightNat m := by
              intro t m; induction t with
              | zero => simp
              | succ t iht => rw [two_pow_succ, Nat.mul_assoc, nafWeightNat_two_mul, iht]
            have hre1 : w + 2 ^ (k' + 1 + 1) * v + 1 = 2 ^ k' * (4 * v + 1) := by
              calc w + 2 ^ (k' + 1 + 1) * v + 1
                  = (w + 1) + 2 ^ (k' + 2) * v := by rw [Nat.add_right_comm]
                _ = 2 ^ k' + (4 * 2 ^ k') * v := by rw [hweq, two_pow_add2 k']
                _ = 2 ^ k' * 1 + 2 ^ k' * (4 * v) := by
                    rw [Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm 4 (2 ^ k') v]
                _ = 2 ^ k' * (4 * v + 1) := by rw [← Nat.mul_add, Nat.add_comm 1 (4 * v)]
            have hpow1 : nafWeightNat (2 ^ k') = 1 := by
              rw [← Nat.mul_one (2 ^ k'), hpow2, nafWeightNat_one]
            rw [hre1, hpow2, nafWeightNat_four_mul_add_one, hweq, hpow1]
            omega
          · have ih' := ih (2 * (w + 1)) v (by rw [two_pow_succ]; omega)
            have hsplit : 2 * (w + 1) + 2 ^ (k' + 1 + 2) * v = 2 * (w + 1 + 2 ^ (k' + 2) * v) := by
              rw [two_pow_succ (k' + 2), Nat.mul_assoc, ← Nat.mul_add]
            rw [hsplit, nafWeightNat_two_mul, nafWeightNat_two_mul] at ih'
            rw [show k' + 1 + 1 = k' + 2 from rfl,
                show w + 2 ^ (k' + 2) * v + 1 = w + 1 + 2 ^ (k' + 2) * v by omega,
                ih', Nat.add_assoc]

private theorem nafWeightNat_gap_sub (k u v : Nat) (hu0 : 0 < u) (hu : u < 2 ^ k) (hv : 1 ≤ v) :
    nafWeightNat (2 ^ (k + 2) * v - u) = nafWeightNat u + nafWeightNat v := by
  induction k generalizing u v with
  | zero => omega
  | succ k ih =>
    rcases nat_even_or_odd u with ⟨u', rfl | rfl⟩
    · have hu'0 : 0 < u' := by omega
      have hu' : u' < 2 ^ k := by rw [two_pow_succ] at hu; omega
      have h1 : 2 ^ (k + 1 + 2) * v - 2 * u' = 2 * (2 ^ (k + 2) * v - u') := by
        rw [two_pow_succ (k + 2), Nat.mul_assoc, Nat.mul_sub_left_distrib]
      rw [h1, nafWeightNat_two_mul, nafWeightNat_two_mul, ih u' v hu'0 hu' hv]
    · have hpow_k : 2 ^ (k + 1) = 2 * 2 ^ k := two_pow_succ k
      have hmul_le : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * v := Nat.le_mul_of_pos_right _ (by omega)
      rcases nat_even_or_odd u' with ⟨w, rfl | rfl⟩
      · have hw : w < 2 ^ k := by rw [two_pow_succ] at hu; omega
        have hpos : w + 1 ≤ 2 ^ (k + 1) * v := by omega
        have h1 : 2 ^ (k + 1 + 2) * v - (2 * (2 * w) + 1) = 4 * (2 ^ (k + 1) * v - w - 1) + 3 := by
          rw [two_pow_add2 (k + 1), Nat.mul_assoc]; omega
        have h2 : 2 * (2 * w) + 1 = 4 * w + 1 := by omega
        rw [h1, h2, nafWeightNat_four_mul_add_three, nafWeightNat_four_mul_add_one]
        rw [show 2 ^ (k + 1) * v - w - 1 + 1 = 2 ^ (k + 1) * v - w by omega]
        cases k with
        | zero =>
          have hw0 : w = 0 := by omega
          subst hw0
          simp only [nafWeightNat_zero, Nat.sub_zero, Nat.add_zero, show (2 ^ 1 : Nat) = 2 by rfl]
          rw [nafWeightNat_two_mul]
        | succ k' =>
          by_cases hw0 : w = 0
          · subst hw0
            rw [Nat.sub_zero, nafWeightNat_zero, Nat.add_zero]
            have hpow2 : ∀ t : Nat, nafWeightNat (2 ^ t * v) = nafWeightNat v := by
              intro t; induction t with
              | zero => simp
              | succ t iht =>
                rw [two_pow_succ, Nat.mul_assoc, nafWeightNat_two_mul, iht]
            rw [show k' + 1 + 1 = k' + 2 from rfl]
            exact congrArg (1 + ·) (hpow2 (k' + 2))
          · have ih' := ih (2 * w) v (by omega) (by rw [two_pow_succ]; omega) hv
            have hmul : 2 ^ (k' + 2 + 1) * v - 2 * w = 2 * (2 ^ (k' + 2) * v - w) := by
              rw [two_pow_succ (k' + 2), Nat.mul_assoc, Nat.mul_sub_left_distrib]
            rw [show k' + 1 + 2 = k' + 2 + 1 from rfl, hmul, nafWeightNat_two_mul, nafWeightNat_two_mul] at ih'
            rw [show k' + 1 + 1 = k' + 2 from rfl, ih', Nat.add_assoc]
      · have hpos : w + 1 ≤ 2 ^ (k + 1) * v := by
          rw [two_pow_succ] at hu; omega
        have h1 : 2 ^ (k + 1 + 2) * v - (2 * (2 * w + 1) + 1) = 4 * (2 ^ (k + 1) * v - (w + 1)) + 1 := by
          rw [two_pow_add2 (k + 1), Nat.mul_assoc]; omega
        have h2 : 2 * (2 * w + 1) + 1 = 4 * w + 3 := by omega
        rw [h1, h2, nafWeightNat_four_mul_add_one, nafWeightNat_four_mul_add_three]
        cases k with
        | zero => rw [two_pow_succ] at hu; omega
        | succ k' =>
          rw [two_pow_succ (k' + 1), two_pow_succ k'] at hu
          have hw_le : w + 1 ≤ 2 ^ k' := by omega
          by_cases hweq : w + 1 = 2 ^ k'
          · have hpow2 : ∀ t m : Nat, nafWeightNat (2 ^ t * m) = nafWeightNat m := by
              intro t m; induction t with
              | zero => simp
              | succ t iht => rw [two_pow_succ, Nat.mul_assoc, nafWeightNat_two_mul, iht]
            have hre2 : 2 ^ (k' + 1 + 1) * v - (w + 1) = 2 ^ k' * (4 * (v - 1) + 3) := by
              calc 2 ^ (k' + 1 + 1) * v - (w + 1)
                  = (4 * 2 ^ k') * v - 2 ^ k' := by rw [hweq, show k' + 1 + 1 = k' + 2 from rfl, two_pow_add2 k']
                _ = 2 ^ k' * (4 * v) - 2 ^ k' * 1 := by
                    rw [Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm 4 (2 ^ k') v]
                _ = 2 ^ k' * (4 * v - 1) := by rw [← Nat.mul_sub_left_distrib]
                _ = 2 ^ k' * (4 * (v - 1) + 3) := by rw [show 4 * v - 1 = 4 * (v - 1) + 3 by omega]
            have hpow1 : nafWeightNat (2 ^ k') = 1 := by
              rw [← Nat.mul_one (2 ^ k'), hpow2, nafWeightNat_one]
            rw [hre2, hpow2, nafWeightNat_four_mul_add_three, show v - 1 + 1 = v by omega, hweq, hpow1]
            omega
          · have ih' := ih (2 * (w + 1)) v (by omega) (by rw [two_pow_succ]; omega) hv
            have hmul : 2 ^ (k' + 2 + 1) * v - 2 * (w + 1) = 2 * (2 ^ (k' + 2) * v - (w + 1)) := by
              rw [two_pow_succ (k' + 2), Nat.mul_assoc, Nat.mul_sub_left_distrib]
            rw [show k' + 1 + 2 = k' + 2 + 1 from rfl, hmul, nafWeightNat_two_mul, nafWeightNat_two_mul] at ih'
            rw [show k' + 1 + 1 = k' + 2 from rfl, ih', Nat.add_assoc]

private theorem nafWeightNat_pos_of_ne_zero : ∀ n : Nat, 0 < n → 1 ≤ nafWeightNat n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases nat_even_or_odd n with ⟨u, rfl | rfl⟩
    · rw [nafWeightNat_two_mul]; exact ih u (by omega) (by omega)
    · rcases nat_even_or_odd u with ⟨w, rfl | rfl⟩
      · rw [show 2 * (2 * w) + 1 = 4 * w + 1 by omega, nafWeightNat_four_mul_add_one]; omega
      · rw [show 2 * (2 * w + 1) + 1 = 4 * w + 3 by omega, nafWeightNat_four_mul_add_three]; omega

private theorem nafWeightNat_peel_mod32_1 (m : Nat) (hm : m % 32 = 1) :
    nafWeightNat m = 1 + nafWeightNat (m / 32) := by
  have h := nafWeightNat_gap_add 3 1 (m / 32) (by decide)
  have heq : 1 + 2 ^ (3 + 2) * (m / 32) = m := by omega
  rw [heq, nafWeightNat_one] at h
  exact h

private theorem nafWeightNat_peel_mod32_31 (m : Nat) (hm : m % 32 = 31) :
    nafWeightNat m = 1 + nafWeightNat ((m + 1) / 32) := by
  have hv : 1 ≤ (m + 1) / 32 := by omega
  have h := nafWeightNat_gap_sub 3 1 ((m + 1) / 32) (by omega) (by decide) hv
  have heq : 2 ^ (3 + 2) * ((m + 1) / 32) - 1 = m := by omega
  rw [heq, nafWeightNat_one] at h
  exact h

private theorem nafWeightNat_band2_add (a v : Nat) (ha : a ∈ [1, 3, 5, 7, 9, 11]) :
    1 + nafWeightNat v ≤ nafWeightNat (a + 32 * v) := by
  rcases List.mem_cons.mp ha with rfl | ha2
  · rw [show 1 + 32 * v = 4 * (8 * v) + 1 by omega, nafWeightNat_four_mul_add_one,
        show 8 * v = 2 * (2 * (2 * v)) by omega, nafWeightNat_two_mul, nafWeightNat_two_mul, nafWeightNat_two_mul]
    exact Nat.le_refl _
  rcases List.mem_cons.mp ha2 with rfl | ha3
  · rw [show 3 + 32 * v = 4 * (8 * v) + 3 by omega, nafWeightNat_four_mul_add_three,
        show 8 * v + 1 = 2 * (4 * v) + 1 by omega]
    have h := (nafWeightNat_succ_adj (4 * v)).2.2
    have h4v : nafWeightNat (4 * v) = nafWeightNat v := by
      rw [show 4 * v = 2 * (2 * v) by omega, nafWeightNat_two_mul, nafWeightNat_two_mul]
    omega
  rcases List.mem_cons.mp ha3 with rfl | ha4
  · rw [show 5 + 32 * v = 4 * (8 * v + 1) + 1 by omega, nafWeightNat_four_mul_add_one,
        show 8 * v + 1 = 4 * (2 * v) + 1 by omega, nafWeightNat_four_mul_add_one, nafWeightNat_two_mul]
    omega
  rcases List.mem_cons.mp ha4 with rfl | ha5
  · rw [show 7 + 32 * v = 4 * (8 * v + 1) + 3 by omega, nafWeightNat_four_mul_add_three,
        show 8 * v + 1 + 1 = 2 * (4 * v + 1) by omega, nafWeightNat_two_mul,
        nafWeightNat_four_mul_add_one]
    omega
  rcases List.mem_cons.mp ha5 with rfl | ha6
  · rw [show 9 + 32 * v = 4 * (8 * v + 2) + 1 by omega, nafWeightNat_four_mul_add_one,
        show 8 * v + 2 = 2 * (4 * v + 1) by omega, nafWeightNat_two_mul,
        nafWeightNat_four_mul_add_one]
    omega
  · have rfl11 : a = 11 := List.mem_singleton.mp ha6
    subst rfl11
    rw [show 11 + 32 * v = 4 * (8 * v + 2) + 3 by omega, nafWeightNat_four_mul_add_three,
        show 8 * v + 2 + 1 = 4 * (2 * v) + 3 by omega, nafWeightNat_four_mul_add_three]
    have h := (nafWeightNat_succ_adj v).2.2
    omega

private theorem nafWeightNat_band2_sub (a v : Nat) (ha : a ∈ [1, 3, 5, 7, 9, 11]) (hv : 1 ≤ v) :
    1 + nafWeightNat v ≤ nafWeightNat (32 * v - a) := by
  rcases List.mem_cons.mp ha with rfl | ha2
  · rw [show 32 * v - 1 = 4 * (8 * v - 1) + 3 by omega, nafWeightNat_four_mul_add_three,
        show 8 * v - 1 + 1 = 8 * v by omega,
        show 8 * v = 2 * (2 * (2 * v)) by omega, nafWeightNat_two_mul, nafWeightNat_two_mul, nafWeightNat_two_mul]
    exact Nat.le_refl _
  rcases List.mem_cons.mp ha2 with rfl | ha3
  · rw [show 32 * v - 3 = 4 * (8 * v - 1) + 1 by omega, nafWeightNat_four_mul_add_one,
        show 8 * v - 1 = 2 * (4 * v) - 1 by omega]
    have h := nafWeightNat_ge_two_mul_sub_one (4 * v) (by omega)
    have h4v : nafWeightNat (4 * v) = nafWeightNat v := by
      rw [show 4 * v = 2 * (2 * v) by omega, nafWeightNat_two_mul, nafWeightNat_two_mul]
    omega
  rcases List.mem_cons.mp ha3 with rfl | ha4
  · rw [show 32 * v - 5 = 4 * (8 * v - 2) + 3 by omega, nafWeightNat_four_mul_add_three,
        show 8 * v - 2 + 1 = 4 * (2 * v - 1) + 3 by omega, nafWeightNat_four_mul_add_three,
        show 2 * v - 1 + 1 = 2 * v by omega, nafWeightNat_two_mul]
    omega
  rcases List.mem_cons.mp ha4 with rfl | ha5
  · rw [show 32 * v - 7 = 4 * (8 * v - 2) + 1 by omega, nafWeightNat_four_mul_add_one,
        show 8 * v - 2 = 2 * (4 * v - 1) by omega, nafWeightNat_two_mul,
        show 4 * v - 1 = 2 * (2 * v) - 1 by omega]
    have h := nafWeightNat_ge_two_mul_sub_one (2 * v) (by omega)
    have h2v : nafWeightNat (2 * v) = nafWeightNat v := nafWeightNat_two_mul v
    omega
  rcases List.mem_cons.mp ha5 with rfl | ha6
  · rw [show 32 * v - 9 = 4 * (8 * v - 3) + 3 by omega, nafWeightNat_four_mul_add_three,
        show 8 * v - 3 + 1 = 2 * (4 * v - 1) by omega, nafWeightNat_two_mul,
        show 4 * v - 1 = 2 * (2 * v) - 1 by omega]
    have h := nafWeightNat_ge_two_mul_sub_one (2 * v) (by omega)
    have h2v : nafWeightNat (2 * v) = nafWeightNat v := nafWeightNat_two_mul v
    omega
  · have rfl11 : a = 11 := List.mem_singleton.mp ha6
    subst rfl11
    rw [show 32 * v - 11 = 4 * (8 * v - 3) + 1 by omega, nafWeightNat_four_mul_add_one,
        show 8 * v - 3 = 4 * (2 * v - 1) + 1 by omega, nafWeightNat_four_mul_add_one]
    have h := nafWeightNat_ge_two_mul_sub_one v hv
    omega

-- ============================================================================
-- SECTION 1: b=30 S1 Mod-32 Wrap-Around & Exact K_30-NAF6 Support / Weight = 6
-- ============================================================================

def Z30_32 : W32 := 0xfcff0000#32       -- -0x03010000#32 = -2^25 - 2^24 - 2^16
def Z31_32 : W32 := 0xf9fe0000#32       -- -0x06020000#32 = -2^26 - 2^25 - 2^17
def K30_NAF6 : W32 := 0x80842401#32     -- {0, 10, 13, 18, 23, 31}, weight 6
def K31_NAF5 : W32 := 0x01084801#32     -- {0, 11, 14, 19, 24}, weight 5
def K31_NAF6_B6 : W32 := 0x01084841#32  -- {0, 6, 11, 14, 19, 24}, weight 6

/-- **Theorem 1a (`b30_s1_wrap_around_support_and_b31_contrast`)**:
    Exact bit-level support of `S1 eL ^^^ S1 eR` for all `b = 30` dual-zc pairs
    (`eL ^^^ eR ∈ {0x03010000#32, 0x05010000#32}`), proving that `(25, 24)` wraps across
    the 32-bit boundary under `ror 25` to `(0, 31)` so `2^31 ± 2^0` CANNOT collapse to a
    single signed power of 2 mod `2^32`, whereas on `b = 31` `(26, 25)` rotates to `(1, 0)`
    and collapses via `2^1 - 2^0 = 2^0`, yielding weight-5 `K_31-NAF5` (`0x01084801#32`)
    and weight-6 `K_31-NAF6-B6` (`0x01084841#32`). -/
theorem b30_s1_wrap_around_support_and_b31_contrast :
    (Z30_32 = -0x03010000#32) ∧
    (Z31_32 = -0x06020000#32) ∧
    (S1 0x03010000#32 = 0x808c6421#32 ∧ popcount32 (S1 0x03010000#32) = 9) ∧
    (S1 0x05010000#32 = 0x8094a422#32 ∧ popcount32 (S1 0x05010000#32) = 9) ∧
    (S1 0x06020000#32 = 0x0118c843#32 ∧ popcount32 (S1 0x06020000#32) = 9) ∧
    (S1 0x0a020000#32 = 0x01294845#32 ∧ popcount32 (S1 0x0a020000#32) = 9) ∧
    (∀ s0 s31 : Bool,
      let v : W32 := (if s31 then -(1#32 <<< 31) else 1#32 <<< 31) +
                     (if s0  then -(1#32 <<< 0)  else 1#32 <<< 0)
      nafWeight32 v = 2 ∧ nafWeight32 (-v) = 2 ∧
      (∀ k : Fin 32, v ≠ 1#32 <<< k.val ∧ v ≠ -(1#32 <<< k.val))) ∧
    ((1#32 <<< 1) - (1#32 <<< 0) = 1#32 <<< 0 ∧ -(1#32 <<< 1) + (1#32 <<< 0) = -(1#32 <<< 0)) ∧
    (popcount32 K30_NAF6 = 6 ∧ nafWeight32 K30_NAF6 = 6 ∧ nafWeight32 (-K30_NAF6) = 6) ∧
    (popcount32 K31_NAF5 = 5 ∧ nafWeight32 K31_NAF5 = 5) ∧
    (popcount32 K31_NAF6_B6 = 6 ∧ nafWeight32 K31_NAF6_B6 = 6) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide,
          by decide, by decide, by decide⟩
  intro s0 s31
  have hnot1 : ∀ (v : W32), v.getLsbD 0 = true → v ≠ 1#32 → v ≠ -1#32 →
      ∀ k : Fin 32, v ≠ 1#32 <<< k.val ∧ v ≠ -(1#32 <<< k.val) := by
    intro v hv0 h1 hn1 k
    by_cases hk0 : k.val = 0
    · rw [hk0]; exact ⟨by simpa using h1, by simpa using hn1⟩
    · have hkpos : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
      have hklt : k.val < 32 := k.isLt
      have hpow : (2 ^ 32 : Nat) = 4294967296 := by decide
      have hpow_lt : 2 ^ k.val < 4294967296 := by
        rw [← hpow]; exact Nat.pow_lt_pow_right (by omega) hklt
      have hsh_toNat : (1#32 <<< k.val).toNat = 2 ^ k.val := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hpow,
            show (1 : Nat) % 4294967296 = 1 by omega, Nat.one_shiftLeft, Nat.mod_eq_of_lt hpow_lt]
      have hpow_even : (2 ^ k.val) % 2 = 0 := by
        rw [show k.val = (k.val - 1) + 1 by omega, Nat.pow_succ]; omega
      have hb0 : (1#32 <<< k.val).getLsbD 0 = false := by
        change (1#32 <<< k.val).toNat.testBit 0 = false
        simp only [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two, hsh_toNat, hpow_even]
        rfl
      have hnb0 : (-(1#32 <<< k.val)).getLsbD 0 = false := by
        have hnt : (-(1#32 <<< k.val)).toNat % 2 = 0 := by
          rw [BitVec.toNat_neg, hpow, hsh_toNat]
          have hpos2 : 1 ≤ 2 ^ k.val := Nat.two_pow_pos k.val
          omega
        change (-(1#32 <<< k.val)).toNat.testBit 0 = false
        simp only [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two, hnt]
        rfl
      constructor
      · intro h; rw [h, hb0] at hv0; cases hv0
      · intro h; rw [h, hnb0] at hv0; cases hv0
  cases s0 <;> cases s31 <;> refine ⟨by decide, by decide, ?_⟩
  · exact hnot1 _ (by decide) (by decide) (by decide)
  · exact hnot1 _ (by decide) (by decide) (by decide)
  · exact hnot1 _ (by decide) (by decide) (by decide)
  · exact hnot1 _ (by decide) (by decide) (by decide)

theorem b30_dual_zc_s1_support_universal (eL eR : W32)
    (hxor : eL ^^^ eR = 0x03010000#32 ∨ eL ^^^ eR = 0x05010000#32) :
    (S1 eL ^^^ S1 eR).getLsbD 31 = true ∧
    (S1 eL ^^^ S1 eR).getLsbD 23 = true ∧
    (S1 eL ^^^ S1 eR).getLsbD 18 = true ∧
    (S1 eL ^^^ S1 eR).getLsbD 13 = true ∧
    (S1 eL ^^^ S1 eR).getLsbD 10 = true ∧
    (S1 eL ^^^ S1 eR).getLsbD 5 = true ∧
    (eL ^^^ eR = 0x03010000#32 →
      S1 eL ^^^ S1 eR = 0x808c6421#32 ∧
      (S1 eL ^^^ S1 eR).getLsbD 0 = true ∧
      (S1 eR - S1 eL).getLsbD 0 = true) ∧
    (eL ^^^ eR = 0x05010000#32 →
      S1 eL ^^^ S1 eR = 0x8094a422#32 ∧
      (S1 eL ^^^ S1 eR).getLsbD 0 = false ∧
      (S1 eL ^^^ S1 eR).getLsbD 1 = true ∧
      (S1 eR - S1 eL).getLsbD 0 = false ∧
      (S1 eR - S1 eL).getLsbD 1 = true) := by
  have heq : S1 eL ^^^ S1 eR = S1 (eL ^^^ eR) := (S1_xor eL eR).symm
  have hpow : (2 ^ 32 : Nat) = 4294967296 := by decide
  have hbit0_eq : ∀ z : W32, z.getLsbD 0 = decide (z.toNat % 2 = 1) := by
    intro z; change z.toNat.testBit 0 = _
    simp only [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    cases h : z.toNat % 2 with
    | zero => rfl
    | succ m =>
      have hm : m = 0 := by omega
      subst hm; rfl
  have hbit1_eq : ∀ z : W32, z.getLsbD 1 = decide ((z.toNat / 2) % 2 = 1) := by
    intro z; change z.toNat.testBit 1 = _
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.one_and_eq_mod_two]
    cases h : (z.toNat / 2) % 2 with
    | zero => rfl
    | succ m =>
      have hm : m = 0 := by omega
      subst hm; rfl
  have hsub0 : ∀ x y : W32, (x - y).getLsbD 0 = (x ^^^ y).getLsbD 0 := by
    intro x y
    rw [hbit0_eq (x - y), hbit0_eq (x ^^^ y), BitVec.toNat_sub, BitVec.toNat_xor, hpow]
    have hy : y.toNat < 4294967296 := hpow ▸ y.isLt
    have hmod_sub : ((4294967296 - y.toNat + x.toNat) % 4294967296) % 2 =
        (4294967296 - y.toNat + x.toNat) % 2 := Nat.mod_mod_of_dvd _ (by decide)
    have hmod_xor : (x.toNat ^^^ y.toNat) % 2 = (x.toNat % 2) ^^^ (y.toNat % 2) := by
      simpa using (Nat.xor_mod_two_pow (a := x.toNat) (b := y.toNat) (n := 1))
    rw [hmod_sub, hmod_xor]
    have hx2 : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1 := by omega
    have hy2 : y.toNat % 2 = 0 ∨ y.toNat % 2 = 1 := by omega
    rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> simp [h1, h2] <;> omega
  have hsub1_of_0 : ∀ x y : W32, (x ^^^ y).getLsbD 0 = false →
      (x - y).getLsbD 1 = (x ^^^ y).getLsbD 1 := by
    intro x y h0
    have hxm0 : (x.toNat ^^^ y.toNat) % 2 = 0 := by
      rw [hbit0_eq, BitVec.toNat_xor] at h0
      have : (x.toNat ^^^ y.toNat) % 2 ≠ 1 := by simpa using h0
      omega
    have hmod_xor1 : (x.toNat ^^^ y.toNat) % 2 = (x.toNat % 2) ^^^ (y.toNat % 2) := by
      simpa using (Nat.xor_mod_two_pow (a := x.toNat) (b := y.toNat) (n := 1))
    have hxy_m2 : x.toNat % 2 = y.toNat % 2 := by
      rw [hmod_xor1] at hxm0
      have hx2 : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1 := by omega
      have hy2 : y.toNat % 2 = 0 ∨ y.toNat % 2 = 1 := by omega
      rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1 <;> simp_all
    rw [hbit1_eq (x - y), hbit1_eq (x ^^^ y), BitVec.toNat_sub, BitVec.toNat_xor, hpow]
    have hy : y.toNat < 4294967296 := hpow ▸ y.isLt
    have hmod4_sub : ((4294967296 - y.toNat + x.toNat) % 4294967296) % 4 =
        (4294967296 - y.toNat + x.toNat) % 4 := Nat.mod_mod_of_dvd _ (by decide)
    have hdiv_xor : ((x.toNat ^^^ y.toNat) / 2) % 2 = ((x.toNat / 2) % 2) ^^^ ((y.toNat / 2) % 2) := by
      have hd : (x.toNat ^^^ y.toNat) / 2 = (x.toNat / 2) ^^^ (y.toNat / 2) := by
        simpa using (Nat.xor_div_two_pow (a := x.toNat) (b := y.toNat) (n := 1))
      have hm : ((x.toNat / 2) ^^^ (y.toNat / 2)) % 2 = ((x.toNat / 2) % 2) ^^^ ((y.toNat / 2) % 2) := by
        simpa using (Nat.xor_mod_two_pow (a := x.toNat / 2) (b := y.toNat / 2) (n := 1))
      rw [hd, hm]
    rw [hdiv_xor]
    have hdiv_sub : ((4294967296 - y.toNat + x.toNat) % 4294967296) / 2 % 2 =
        (((4294967296 - y.toNat + x.toNat) % 4294967296) % 4) / 2 := by omega
    rw [hdiv_sub, hmod4_sub]
    have hx4 : (x.toNat / 2) % 2 = 0 ∨ (x.toNat / 2) % 2 = 1 := by omega
    have hy4 : (y.toNat / 2) % 2 = 0 ∨ (y.toNat / 2) % 2 = 1 := by omega
    rcases hx4 with h1 | h1 <;> rcases hy4 with h2 | h2 <;> simp [h1, h2] <;> omega
  rcases hxor with h3 | h5
  · have hs1 : S1 eL ^^^ S1 eR = 0x808c6421#32 := by rw [heq, h3]; decide
    have hs1' : S1 eR ^^^ S1 eL = 0x808c6421#32 := by rw [BitVec.xor_comm, hs1]
    refine ⟨by rw [hs1]; rfl, by rw [hs1]; rfl, by rw [hs1]; rfl,
            by rw [hs1]; rfl, by rw [hs1]; rfl, by rw [hs1]; rfl, ?_, ?_⟩
    · intro _
      refine ⟨hs1, by rw [hs1]; rfl, ?_⟩
      rw [hsub0 (S1 eR) (S1 eL), hs1']; rfl
    · intro hbad; rw [h3] at hbad; cases hbad
  · have hs1 : S1 eL ^^^ S1 eR = 0x8094a422#32 := by rw [heq, h5]; decide
    have hs1' : S1 eR ^^^ S1 eL = 0x8094a422#32 := by rw [BitVec.xor_comm, hs1]
    refine ⟨by rw [hs1]; rfl, by rw [hs1]; rfl, by rw [hs1]; rfl,
            by rw [hs1]; rfl, by rw [hs1]; rfl, by rw [hs1]; rfl, ?_, ?_⟩
    · intro hbad; rw [h5] at hbad; cases hbad
    · intro _
      have h0 : (S1 eR ^^^ S1 eL).getLsbD 0 = false := by rw [hs1']; rfl
      refine ⟨hs1, by rw [hs1]; rfl, by rw [hs1]; rfl, ?_, ?_⟩
      · rw [hsub0 (S1 eR) (S1 eL), h0]
      · rw [hsub1_of_0 (S1 eR) (S1 eL) h0, hs1']; rfl

private theorem ch_xor_mask_of_supp (e20L e20R e19L e19R e18 : W32)
    (supp : List Nat) (hs_lt : ∀ k ∈ supp, k < 32) (hs_nd : supp.Nodup)
    (he20_out : ∀ i, i < 32 → i ∉ supp → e20R.getLsbD i = e20L.getLsbD i)
    (he19_out : ∀ i, i < 32 → i ∉ supp → e19R.getLsbD i = e19L.getLsbD i) :
    let c := ch e20L e19L e18
    let d := ch e20R e19R e18
    d = c ^^^ xorBitMask (supp.zip (supp.map (fun k => c.getLsbD k != d.getLsbD k))) := by
  intro c d
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hrest_bit : ∀ ps : List (Nat × Bool), (∀ p ∈ ps, p.1 ≠ i) → (xorBitMask ps).getLsbD i = false := by
    intro ps hne
    induction ps with
    | nil => simp [xorBitMask]
    | cons q qs ihq =>
      simp only [xorBitMask, BitVec.getLsbD_xor]
      have hqi : q.1 ≠ i := hne q (by simp)
      have hqs := ihq (fun p hp => hne p (by simp [hp]))
      cases q.2
      · simp [hqs]
      · simp [bv32_one_shl_getLsbD q.1 i hi, Ne.symm hqi, hqs]
  have hsingle : ∀ (l : List Nat), l.Nodup → (∀ k ∈ l, k < 32) →
      (xorBitMask (l.zip (l.map (fun k => c.getLsbD k != d.getLsbD k)))).getLsbD i =
      if i ∈ l then (c.getLsbD i != d.getLsbD i) else false := by
    intro l hnd hlt
    induction l with
    | nil => simp [xorBitMask]
    | cons k ks ih =>
      simp only [List.map_cons, List.zip_cons_cons, xorBitMask, BitVec.getLsbD_xor]
      have hk : k < 32 := hlt k (by simp)
      have hnotmem : k ∉ ks := (List.nodup_cons.mp hnd).1
      have ih' := ih (List.nodup_cons.mp hnd).2 (fun j hj => hlt j (by simp [hj]))
      by_cases hik : i = k
      · subst hik
        have hks : (xorBitMask (ks.zip (ks.map (fun k => c.getLsbD k != d.getLsbD k)))).getLsbD i = false := by
          apply hrest_bit
          intro p hp heq
          exact hnotmem (heq ▸ (List.of_mem_zip hp).1)
        rw [hks, Bool.xor_false]
        cases hc : c.getLsbD i != d.getLsbD i
        · simp
        · simp [bv32_one_shl_getLsbD i i hi]
      · have hhead : (if (c.getLsbD k != d.getLsbD k) then 1#32 <<< k else 0#32).getLsbD i = false := by
          cases c.getLsbD k != d.getLsbD k
          · simp
          · simp [bv32_one_shl_getLsbD k i hi, hik]
        rw [hhead, Bool.false_xor, ih']
        simp [hik]
  rw [BitVec.getLsbD_xor, hsingle supp hs_nd hs_lt]
  by_cases him : i ∈ supp
  · simp only [him, ↓reduceIte]
    cases c.getLsbD i <;> cases d.getLsbD i <;> decide
  · simp only [him, ↓reduceIte, Bool.xor_false]
    have h20 := he20_out i hi him
    have h19 := he19_out i hi him
    simp only [d, c, ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
               decide_true, Bool.true_and, h20, h19]

private theorem ite_scale (b : Bool) (c : Int) :
    (if b then -c else c) = c * (if b then (-1 : Int) else 1) := by
  cases b <;> simp [Int.mul_neg, Int.mul_one]

private theorem int_abs_le_11 (a : Int) (h : a.natAbs ∈ [1, 3, 5, 7, 9, 11]) : -11 ≤ a ∧ a ≤ 11 := by
  rcases List.mem_cons.mp h with h1 | h
  · omega
  rcases List.mem_cons.mp h with h1 | h
  · omega
  rcases List.mem_cons.mp h with h1 | h
  · omega
  rcases List.mem_cons.mp h with h1 | h
  · omega
  rcases List.mem_cons.mp h with h1 | h
  · omega
  · have := List.mem_singleton.mp h; omega

private theorem int_abs_le_13 (a : Int) (h : a.natAbs ∈ [3, 5, 11, 13]) : -13 ≤ a ∧ a ≤ 13 := by
  rcases List.mem_cons.mp h with h1 | h
  · omega
  rcases List.mem_cons.mp h with h1 | h
  · omega
  rcases List.mem_cons.mp h with h1 | h
  · omega
  · have := List.mem_singleton.mp h; omega

private theorem int_abs_le_7 (a : Int) (h : a.natAbs ∈ [1, 3, 5, 7]) : -7 ≤ a ∧ a ≤ 7 := by
  rcases List.mem_cons.mp h with h1 | h
  · omega
  rcases List.mem_cons.mp h with h1 | h
  · omega
  rcases List.mem_cons.mp h with h1 | h
  · omega
  · have := List.mem_singleton.mp h; omega

private theorem signed_sum_band_eval_b30_0301 :
    ∀ (s0 s5 s10 s13 s14 s18 s19 s23 s31 : Bool) (c5 c16 c19 c24 c25 : Int),
      c5 ∈ [(-1 : Int), 0, 1] → c16 ∈ [(-1 : Int), 0, 1] → c19 ∈ [(-1 : Int), 0, 1] →
      c24 ∈ [(-1 : Int), 0, 1] → c25 ∈ [(-1 : Int), 0, 1] →
      let sum : Int :=
        (if s0 then -1 else 1) +
        (if s5 then -32 else 32) +
        (if s10 then -1024 else 1024) +
        (if s13 then -8192 else 8192) +
        (if s14 then -16384 else 16384) +
        (if s18 then -262144 else 262144) +
        (if s19 then -524288 else 524288) +
        (if s23 then -8388608 else 8388608) +
        (if s31 then -2147483648 else 2147483648) +
        (c5 * 32 + c16 * 65536 + c19 * 524288 + c24 * 16777216 + c25 * 33554432)
      let x : W32 := BitVec.ofInt 32 sum
      nafWeightNat x.toNat ≥ 6 ∧ nafWeightNat (-x).toNat ≥ 6 := by
  intro s0 s5 s10 s13 s14 s18 s19 s23 s31 c5 c16 c19 c24 c25 hc5 hc16 hc19 hc24 hc25 sum x
  let b0 : Int := if s0 then -1 else 1
  let b1 : Int := (if s5 then -1 else 1) + c5 + (if s10 then -32 else 32)
  let b2 : Int := (if s13 then -1 else 1) + (if s14 then -2 else 2) + c16 * 8
  let b3 : Int := (if s18 then -1 else 1) + (if s19 then -2 else 2) + c19 * 2
  let b4 : Int := (if s23 then -1 else 1) + c24 * 2 + c25 * 4
  let b5 : Int := if s31 then -1 else 1
  have hsum_eq : sum = b0 + 32 * (b1 + 256 * (b2 + 32 * (b3 + 32 * (b4 + 256 * b5)))) := by
    dsimp only [sum, b0, b1, b2, b3, b4, b5]
    rw [ite_scale s5 32, ite_scale s10 1024, ite_scale s10 32,
        ite_scale s13 8192, ite_scale s14 16384, ite_scale s14 2,
        ite_scale s18 262144, ite_scale s19 524288, ite_scale s19 2,
        ite_scale s23 8388608, ite_scale s31 2147483648]
    omega
  have hb0 : b0 = -1 ∨ b0 = 1 := by cases s0 <;> simp [b0]
  have hb1_bounds : (30 ≤ b1 ∧ b1 ≤ 34) ∨ (-34 ≤ b1 ∧ b1 ≤ -30) := by
    rcases List.mem_cons.mp hc5 with rfl | h1
    · cases s5 <;> cases s10 <;> simp [b1] <;> omega
    rcases List.mem_cons.mp h1 with rfl | h2
    · cases s5 <;> cases s10 <;> simp [b1] <;> omega
    · have rfl1 := List.mem_singleton.mp h2; subst rfl1
      cases s5 <;> cases s10 <;> simp [b1] <;> omega
  have hb2_mem : b2.natAbs ∈ [1, 3, 5, 7, 9, 11] := by
    rcases List.mem_cons.mp hc16 with rfl | h1
    · cases s13 <;> cases s14 <;> simp [b2]
    rcases List.mem_cons.mp h1 with rfl | h2
    · cases s13 <;> cases s14 <;> simp [b2]
    · have rfl1 := List.mem_singleton.mp h2; subst rfl1
      cases s13 <;> cases s14 <;> simp [b2]
  have hb3_bounds : 1 ≤ b3.natAbs ∧ b3.natAbs ≤ 5 := by
    rcases List.mem_cons.mp hc19 with rfl | h1
    · cases s18 <;> cases s19 <;> simp [b3] <;> omega
    rcases List.mem_cons.mp h1 with rfl | h2
    · cases s18 <;> cases s19 <;> simp [b3] <;> omega
    · have rfl1 := List.mem_singleton.mp h2; subst rfl1
      cases s18 <;> cases s19 <;> simp [b3] <;> omega
  have hb4_bounds : 1 ≤ b4.natAbs ∧ b4.natAbs ≤ 7 := by
    rcases List.mem_cons.mp hc24 with rfl | h1 <;>
    rcases List.mem_cons.mp hc25 with rfl | h2
    all_goals try (rcases List.mem_cons.mp h1 with rfl | h1')
    all_goals try (rcases List.mem_cons.mp h2 with rfl | h2')
    all_goals try (have := List.mem_singleton.mp h1'; subst this)
    all_goals try (have := List.mem_singleton.mp h2'; subst this)
    all_goals (cases s23 <;> simp [b4] <;> omega)
  have h2_32 : (2 ^ 32 : Int) = 4294967296 := by decide
  have hnaf_band : ∀ (a0 a1 a2 a3 a4 a5 : Int),
      (a0 = -1 ∨ a0 = 1) →
      ((30 ≤ a1 ∧ a1 ≤ 34) ∨ (-34 ≤ a1 ∧ a1 ≤ -30)) →
      a2.natAbs ∈ [1, 3, 5, 7, 9, 11] →
      (1 ≤ a3.natAbs ∧ a3.natAbs ≤ 5) →
      (1 ≤ a4.natAbs ∧ a4.natAbs ≤ 7) →
      (a5 = -1 ∨ a5 = 1) →
      nafWeightNat (BitVec.ofInt 32 (a0 + 32 * (a1 + 256 * (a2 + 32 * (a3 + 32 * (a4 + 256 * a5)))))).toNat ≥ 6 := by
    intro a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5
    rw [BitVec.toNat_ofInt]
    simp only [show ((2 ^ 32 : Nat) : Int) = 4294967296 by decide]
    let L : Int := a0 + 32 * (a1 + 256 * (a2 + 32 * (a3 + 32 * a4)))
    have ha2_b := int_abs_le_11 a2 ha2
    have hL_bound : -1073741824 < L ∧ L < 1073741824 := by dsimp only [L]; omega
    have hmod_eq : ((a0 + 32 * (a1 + 256 * (a2 + 32 * (a3 + 32 * (a4 + 256 * a5))))) % 4294967296).toNat =
        (L + 2147483648).toNat := by
      have hlin : a0 + 32 * (a1 + 256 * (a2 + 32 * (a3 + 32 * (a4 + 256 * a5)))) =
          L + 2147483648 * a5 := by dsimp only [L]; omega
      rw [hlin]
      rcases ha5 with rfl | rfl
      · have he : L + 2147483648 * (-1) = (L + 2147483648) - 4294967296 := by omega
        rw [he, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      · rw [Int.mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod_eq]
    let L1 : Int := a1 + 256 * (a2 + 32 * (a3 + 32 * (a4 + 256)))
    have hL1_pos : 0 < L1 := by dsimp only [L1]; omega
    have hL_rew : L + 2147483648 = a0 + 32 * L1 := by dsimp only [L, L1]; omega
    rw [hL_rew]
    have hstep0 : nafWeightNat (a0 + 32 * L1).toNat = 1 + nafWeightNat L1.toNat := by
      rcases ha0 with rfl | rfl
      · have hm : (-1 + 32 * L1).toNat % 32 = 31 := by omega
        rw [nafWeightNat_peel_mod32_31 _ hm]
        congr 1; congr 1; omega
      · have hm : (1 + 32 * L1).toNat % 32 = 1 := by omega
        rw [nafWeightNat_peel_mod32_1 _ hm]
        congr 1; congr 1; omega
    rw [hstep0]
    let L2 : Int := a2 + 32 * (a3 + 32 * (a4 + 256))
    have hL2_pos : 1 ≤ L2.toNat := by dsimp only [L2]; omega
    have hL1_eq : L1 = a1 + 256 * L2 := rfl
    have hstep1 : 1 + nafWeightNat L2.toNat ≤ nafWeightNat L1.toNat := by
      rw [hL1_eq]
      rcases ha1 with ⟨_, _⟩ | ⟨_, _⟩
      · have hpos1 : (a1 + 256 * L2).toNat = a1.natAbs + 2 ^ (6 + 2) * L2.toNat := by
          rw [show (2 ^ (6 + 2) : Nat) = 256 by decide]; omega
        rw [hpos1, nafWeightNat_gap_add 6 a1.natAbs L2.toNat (by omega)]
        have hpos_a1 := nafWeightNat_pos_of_ne_zero a1.natAbs (by omega); omega
      · have hsub1 : (a1 + 256 * L2).toNat = 2 ^ (6 + 2) * L2.toNat - a1.natAbs := by
          rw [show (2 ^ (6 + 2) : Nat) = 256 by decide]; omega
        rw [hsub1, nafWeightNat_gap_sub 6 a1.natAbs L2.toNat (by omega) (by omega) hL2_pos]
        have hpos_a1 := nafWeightNat_pos_of_ne_zero a1.natAbs (by omega); omega
    let L3 : Int := a3 + 32 * (a4 + 256)
    have hL3_pos : 1 ≤ L3.toNat := by dsimp only [L3]; omega
    have hL2_eq : L2 = a2 + 32 * L3 := rfl
    have hstep2 : 1 + nafWeightNat L3.toNat ≤ nafWeightNat L2.toNat := by
      rw [hL2_eq]
      by_cases ha2_sign : 0 ≤ a2
      · rw [show (a2 + 32 * L3).toNat = a2.natAbs + 32 * L3.toNat by omega]
        exact nafWeightNat_band2_add a2.natAbs L3.toNat ha2
      · rw [show (a2 + 32 * L3).toNat = 32 * L3.toNat - a2.natAbs by omega]
        exact nafWeightNat_band2_sub a2.natAbs L3.toNat ha2 hL3_pos
    let L4 : Int := a4 + 256
    have hL4_pos : 1 ≤ L4.toNat := by dsimp only [L4]; omega
    have hL3_eq : L3 = a3 + 32 * L4 := rfl
    have hstep3 : 1 + nafWeightNat L4.toNat ≤ nafWeightNat L3.toNat := by
      rw [hL3_eq]
      by_cases ha3_sign : 0 ≤ a3
      · rw [show (a3 + 32 * L4).toNat = a3.natAbs + 2 ^ (3 + 2) * L4.toNat by
              rw [show (2 ^ (3 + 2) : Nat) = 32 by decide]; omega,
            nafWeightNat_gap_add 3 a3.natAbs L4.toNat (by omega)]
        have hpos_a3 := nafWeightNat_pos_of_ne_zero a3.natAbs (by omega); omega
      · rw [show (a3 + 32 * L4).toNat = 2 ^ (3 + 2) * L4.toNat - a3.natAbs by
              rw [show (2 ^ (3 + 2) : Nat) = 32 by decide]; omega,
            nafWeightNat_gap_sub 3 a3.natAbs L4.toNat (by omega) (by omega) hL4_pos]
        have hpos_a3 := nafWeightNat_pos_of_ne_zero a3.natAbs (by omega); omega
    have hstep4 : 2 ≤ nafWeightNat L4.toNat := by
      dsimp only [L4]
      by_cases ha4_sign : 0 ≤ a4
      · rw [show (a4 + 256).toNat = a4.natAbs + 2 ^ (6 + 2) * 1 by
              rw [show (2 ^ (6 + 2) : Nat) = 256 by decide]; omega,
            nafWeightNat_gap_add 6 a4.natAbs 1 (by omega)]
        have h1 := nafWeightNat_pos_of_ne_zero a4.natAbs (by omega)
        rw [nafWeightNat_one]
        omega
      · rw [show (a4 + 256).toNat = 2 ^ (6 + 2) * 1 - a4.natAbs by
              rw [show (2 ^ (6 + 2) : Nat) = 256 by decide]; omega,
            nafWeightNat_gap_sub 6 a4.natAbs 1 (by omega) (by omega) (by omega)]
        have h1 := nafWeightNat_pos_of_ne_zero a4.natAbs (by omega)
        rw [nafWeightNat_one]
        omega
    omega
  constructor
  · dsimp only [x]; rw [hsum_eq]
    exact hnaf_band b0 b1 b2 b3 b4 b5 hb0 hb1_bounds hb2_mem hb3_bounds hb4_bounds (by cases s31 <;> simp [b5])
  · have hneg : -x = BitVec.ofInt 32 (-sum) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_neg, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
      simp only [show (2 ^ 32 : Nat) = 4294967296 by decide,
                 show ((2 ^ 32 : Nat) : Int) = 4294967296 by decide]
      omega
    rw [hneg]
    have hneg_sum : -sum = (-b0) + 32 * ((-b1) + 256 * ((-b2) + 32 * ((-b3) + 32 * ((-b4) + 256 * (-b5))))) := by
      rw [hsum_eq]; omega
    rw [hneg_sum]
    have hnb0 : -b0 = -1 ∨ -b0 = 1 := by
      rcases hb0 with h | h
      · right; omega
      · left; omega
    have hnb1 : (30 ≤ -b1 ∧ -b1 ≤ 34) ∨ (-34 ≤ -b1 ∧ -b1 ≤ -30) := by omega
    have hnb2 : (-b2).natAbs ∈ [1, 3, 5, 7, 9, 11] := by simpa [Int.natAbs_neg] using hb2_mem
    have hnb3 : 1 ≤ (-b3).natAbs ∧ (-b3).natAbs ≤ 5 := by simpa [Int.natAbs_neg] using hb3_bounds
    have hnb4 : 1 ≤ (-b4).natAbs ∧ (-b4).natAbs ≤ 7 := by simpa [Int.natAbs_neg] using hb4_bounds
    have hnb5 : -b5 = -1 ∨ -b5 = 1 := by cases s31 <;> simp [b5]
    exact hnaf_band (-b0) (-b1) (-b2) (-b3) (-b4) (-b5) hnb0 hnb1 hnb2 hnb3 hnb4 hnb5

private theorem signed_sum_band_eval_b30_0501 :
    ∀ (s1 s5 s10 s13 s15 s18 s20 s23 s31 : Bool) (c5 c16 c19 c24 c26 : Int),
      c5 ∈ [(-1 : Int), 0, 1] → c16 ∈ [(-1 : Int), 0, 1] → c19 ∈ [(-1 : Int), 0, 1] →
      c24 ∈ [(-1 : Int), 0, 1] → c26 ∈ [(-1 : Int), 0, 1] →
      let sum : Int :=
        (if s1 then -2 else 2) +
        (if s5 then -32 else 32) +
        (if s10 then -1024 else 1024) +
        (if s13 then -8192 else 8192) +
        (if s15 then -32768 else 32768) +
        (if s18 then -262144 else 262144) +
        (if s20 then -1048576 else 1048576) +
        (if s23 then -8388608 else 8388608) +
        (if s31 then -2147483648 else 2147483648) +
        (c5 * 32 + c16 * 65536 + c19 * 524288 + c24 * 16777216 + c26 * 67108864)
      let x : W32 := BitVec.ofInt 32 sum
      nafWeightNat x.toNat ≥ 7 ∧ nafWeightNat (-x).toNat ≥ 7 := by
  intro s1 s5 s10 s13 s15 s18 s20 s23 s31 c5 c16 c19 c24 c26 hc5 hc16 hc19 hc24 hc26 sum x
  let b0 : Int := if s1 then -1 else 1
  let b1 : Int := (if s5 then -1 else 1) + c5 + (if s10 then -32 else 32)
  let b2 : Int := (if s13 then -1 else 1) + (if s15 then -4 else 4) + c16 * 8
  let b3 : Int := (if s18 then -1 else 1) + (if s20 then -4 else 4) + c19 * 2
  let b4 : Int := (if s23 then -1 else 1) + c24 * 2 + c26 * 8
  let b5 : Int := if s31 then -1 else 1
  have hsum_eq : sum = 2 * (b0 + 16 * (b1 + 256 * (b2 + 32 * (b3 + 32 * (b4 + 256 * b5))))) := by
    dsimp only [sum, b0, b1, b2, b3, b4, b5]
    rw [ite_scale s1 2, ite_scale s5 32, ite_scale s10 1024, ite_scale s10 32,
        ite_scale s13 8192, ite_scale s15 32768, ite_scale s15 4,
        ite_scale s18 262144, ite_scale s20 1048576, ite_scale s20 4,
        ite_scale s23 8388608, ite_scale s31 2147483648]
    omega
  have hb0 : b0 = -1 ∨ b0 = 1 := by cases s1 <;> simp [b0]
  have hb1_bounds : (30 ≤ b1 ∧ b1 ≤ 34) ∨ (-34 ≤ b1 ∧ b1 ≤ -30) := by
    rcases List.mem_cons.mp hc5 with rfl | h1
    · cases s5 <;> cases s10 <;> simp [b1] <;> omega
    rcases List.mem_cons.mp h1 with rfl | h2
    · cases s5 <;> cases s10 <;> simp [b1] <;> omega
    · have rfl1 := List.mem_singleton.mp h2; subst rfl1
      cases s5 <;> cases s10 <;> simp [b1] <;> omega
  have hb2_mem : b2.natAbs ∈ [3, 5, 11, 13] := by
    rcases List.mem_cons.mp hc16 with rfl | h1
    · cases s13 <;> cases s15 <;> simp [b2]
    rcases List.mem_cons.mp h1 with rfl | h2
    · cases s13 <;> cases s15 <;> simp [b2]
    · have rfl1 := List.mem_singleton.mp h2; subst rfl1
      cases s13 <;> cases s15 <;> simp [b2]
  have hb3_mem : b3.natAbs ∈ [1, 3, 5, 7] := by
    rcases List.mem_cons.mp hc19 with rfl | h1
    · cases s18 <;> cases s20 <;> simp [b3]
    rcases List.mem_cons.mp h1 with rfl | h2
    · cases s18 <;> cases s20 <;> simp [b3]
    · have rfl1 := List.mem_singleton.mp h2; subst rfl1
      cases s18 <;> cases s20 <;> simp [b3]
  have hb4_bounds : 1 ≤ b4.natAbs ∧ b4.natAbs ≤ 11 := by
    rcases List.mem_cons.mp hc24 with rfl | h1 <;> rcases List.mem_cons.mp hc26 with rfl | h2
    all_goals try (rcases List.mem_cons.mp h1 with rfl | h1')
    all_goals try (rcases List.mem_cons.mp h2 with rfl | h2')
    all_goals try (have := List.mem_singleton.mp h1'; subst this)
    all_goals try (have := List.mem_singleton.mp h2'; subst this)
    all_goals (cases s23 <;> simp [b4] <;> omega)
  have hband2_add_2 : ∀ a v : Nat, a ∈ [3, 5, 11, 13] → 2 + nafWeightNat v ≤ nafWeightNat (a + 32 * v) := by
    intro a v ha
    rcases List.mem_cons.mp ha with rfl | h1
    · rw [show 3 + 32 * v = 4 * (8 * v) + 3 by omega, nafWeightNat_four_mul_add_three,
          show 8 * v + 1 = 4 * (2 * v) + 1 by omega, nafWeightNat_four_mul_add_one, nafWeightNat_two_mul]
      omega
    rcases List.mem_cons.mp h1 with rfl | h2
    · rw [show 5 + 32 * v = 4 * (8 * v + 1) + 1 by omega, nafWeightNat_four_mul_add_one,
          show 8 * v + 1 = 4 * (2 * v) + 1 by omega, nafWeightNat_four_mul_add_one, nafWeightNat_two_mul]
      omega
    rcases List.mem_cons.mp h2 with rfl | h3
    · rw [show 11 + 32 * v = 4 * (8 * v + 2) + 3 by omega, nafWeightNat_four_mul_add_three,
          show 8 * v + 2 + 1 = 4 * (2 * v) + 3 by omega, nafWeightNat_four_mul_add_three]
      have h := (nafWeightNat_succ_adj v).2.2; omega
    · have rfl13 := List.mem_singleton.mp h3; subst rfl13
      rw [show 13 + 32 * v = 4 * (8 * v + 3) + 1 by omega, nafWeightNat_four_mul_add_one,
          show 8 * v + 3 = 4 * (2 * v) + 3 by omega, nafWeightNat_four_mul_add_three]
      have h := (nafWeightNat_succ_adj v).2.2; omega
  have hband2_sub_2 : ∀ a v : Nat, a ∈ [3, 5, 11, 13] → 1 ≤ v → 2 + nafWeightNat v ≤ nafWeightNat (32 * v - a) := by
    intro a v ha hv
    rcases List.mem_cons.mp ha with rfl | h1
    · rw [show 32 * v - 3 = 4 * (8 * v - 1) + 1 by omega, nafWeightNat_four_mul_add_one,
          show 8 * v - 1 = 4 * (2 * v - 1) + 3 by omega, nafWeightNat_four_mul_add_three,
          show 2 * v - 1 + 1 = 2 * v by omega, nafWeightNat_two_mul]
      omega
    rcases List.mem_cons.mp h1 with rfl | h2
    · rw [show 32 * v - 5 = 4 * (8 * v - 2) + 3 by omega, nafWeightNat_four_mul_add_three,
          show 8 * v - 2 + 1 = 4 * (2 * v - 1) + 3 by omega, nafWeightNat_four_mul_add_three,
          show 2 * v - 1 + 1 = 2 * v by omega, nafWeightNat_two_mul]
      omega
    rcases List.mem_cons.mp h2 with rfl | h3
    · rw [show 32 * v - 11 = 4 * (8 * v - 3) + 1 by omega, nafWeightNat_four_mul_add_one,
          show 8 * v - 3 = 4 * (2 * v - 1) + 1 by omega, nafWeightNat_four_mul_add_one]
      have h := nafWeightNat_ge_two_mul_sub_one v hv; omega
    · have rfl13 := List.mem_singleton.mp h3; subst rfl13
      rw [show 32 * v - 13 = 4 * (8 * v - 4) + 3 by omega, nafWeightNat_four_mul_add_three,
          show 8 * v - 4 + 1 = 4 * (2 * v - 1) + 1 by omega, nafWeightNat_four_mul_add_one]
      have h := nafWeightNat_ge_two_mul_sub_one v hv; omega
  have hnaf_band : ∀ (a0 a1 a2 a3 a4 a5 : Int),
      (a0 = -1 ∨ a0 = 1) →
      ((30 ≤ a1 ∧ a1 ≤ 34) ∨ (-34 ≤ a1 ∧ a1 ≤ -30)) →
      a2.natAbs ∈ [3, 5, 11, 13] →
      a3.natAbs ∈ [1, 3, 5, 7] →
      (1 ≤ a4.natAbs ∧ a4.natAbs ≤ 11) →
      (a5 = -1 ∨ a5 = 1) →
      nafWeightNat (BitVec.ofInt 32 (2 * (a0 + 16 * (a1 + 256 * (a2 + 32 * (a3 + 32 * (a4 + 256 * a5))))))).toNat ≥ 7 := by
    intro a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5
    rw [BitVec.toNat_ofInt]
    simp only [show ((2 ^ 32 : Nat) : Int) = 4294967296 by decide]
    let L : Int := a0 + 16 * (a1 + 256 * (a2 + 32 * (a3 + 32 * a4)))
    have ha2_b := int_abs_le_13 a2 ha2
    have ha3_b := int_abs_le_7 a3 ha3
    have hL_b : -536870912 < L ∧ L < 536870912 := by dsimp only [L]; omega
    have hmod_eq : ((2 * (a0 + 16 * (a1 + 256 * (a2 + 32 * (a3 + 32 * (a4 + 256 * a5)))))) % 4294967296).toNat =
        2 * (L + 1073741824).toNat := by
      have hlin : 2 * (a0 + 16 * (a1 + 256 * (a2 + 32 * (a3 + 32 * (a4 + 256 * a5))))) =
          2 * L + 2147483648 * a5 := by dsimp only [L]; omega
      rw [hlin]
      rcases ha5 with rfl | rfl
      · have he : 2 * L + 2147483648 * (-1) = (2 * L + 2147483648) - 4294967296 := by omega
        rw [he, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      · rw [Int.mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    rw [hmod_eq, nafWeightNat_two_mul]
    let L1 : Int := a1 + 256 * (a2 + 32 * (a3 + 32 * (a4 + 256)))
    have hL1_pos : 0 < L1 := by dsimp only [L1]; omega
    have hL_rew : L + 1073741824 = a0 + 16 * L1 := by dsimp only [L, L1]; omega
    rw [hL_rew]
    have hstep0 : nafWeightNat (a0 + 16 * L1).toNat = 1 + nafWeightNat L1.toNat := by
      rcases ha0 with rfl | rfl
      · have h := nafWeightNat_gap_sub 2 1 L1.toNat (by omega) (by decide) (by omega)
        have heq : 2 ^ (2 + 2) * L1.toNat - 1 = (-1 + 16 * L1).toNat := by
          rw [show (2 ^ (2 + 2) : Nat) = 16 by decide]; omega
        rw [heq, nafWeightNat_one] at h; exact h
      · have h := nafWeightNat_gap_add 2 1 L1.toNat (by decide)
        have heq : 1 + 2 ^ (2 + 2) * L1.toNat = (1 + 16 * L1).toNat := by
          rw [show (2 ^ (2 + 2) : Nat) = 16 by decide]; omega
        rw [heq, nafWeightNat_one] at h; exact h
    rw [hstep0]
    let L2 : Int := a2 + 32 * (a3 + 32 * (a4 + 256))
    have hL2_pos : 1 ≤ L2.toNat := by dsimp only [L2]; omega
    have hL1_eq : L1 = a1 + 256 * L2 := rfl
    have hstep1 : 1 + nafWeightNat L2.toNat ≤ nafWeightNat L1.toNat := by
      rw [hL1_eq]
      rcases ha1 with ⟨_, _⟩ | ⟨_, _⟩
      · have hpos1 : (a1 + 256 * L2).toNat = a1.natAbs + 2 ^ (6 + 2) * L2.toNat := by
          rw [show (2 ^ (6 + 2) : Nat) = 256 by decide]; omega
        rw [hpos1, nafWeightNat_gap_add 6 a1.natAbs L2.toNat (by omega)]
        have hpos_a1 := nafWeightNat_pos_of_ne_zero a1.natAbs (by omega); omega
      · have hsub1 : (a1 + 256 * L2).toNat = 2 ^ (6 + 2) * L2.toNat - a1.natAbs := by
          rw [show (2 ^ (6 + 2) : Nat) = 256 by decide]; omega
        rw [hsub1, nafWeightNat_gap_sub 6 a1.natAbs L2.toNat (by omega) (by omega) hL2_pos]
        have hpos_a1 := nafWeightNat_pos_of_ne_zero a1.natAbs (by omega); omega
    let L3 : Int := a3 + 32 * (a4 + 256)
    have hL3_pos : 1 ≤ L3.toNat := by dsimp only [L3]; omega
    have hL2_eq : L2 = a2 + 32 * L3 := rfl
    have hstep2 : 2 + nafWeightNat L3.toNat ≤ nafWeightNat L2.toNat := by
      rw [hL2_eq]
      by_cases ha2_sign : 0 ≤ a2
      · rw [show (a2 + 32 * L3).toNat = a2.natAbs + 32 * L3.toNat by omega]
        exact hband2_add_2 a2.natAbs L3.toNat ha2
      · rw [show (a2 + 32 * L3).toNat = 32 * L3.toNat - a2.natAbs by omega]
        exact hband2_sub_2 a2.natAbs L3.toNat ha2 hL3_pos
    let L4 : Int := a4 + 256
    have hL4_pos : 1 ≤ L4.toNat := by dsimp only [L4]; omega
    have hL3_eq : L3 = a3 + 32 * L4 := rfl
    have hstep3 : 1 + nafWeightNat L4.toNat ≤ nafWeightNat L3.toNat := by
      have ha3_pos : 1 ≤ a3.natAbs ∧ a3.natAbs ≤ 7 := by
        rcases List.mem_cons.mp ha3 with h | h
        · omega
        rcases List.mem_cons.mp h with h | h
        · omega
        rcases List.mem_cons.mp h with h | h
        · omega
        · have := List.mem_singleton.mp h; omega
      rw [hL3_eq]
      by_cases ha3_sign : 0 ≤ a3
      · rw [show (a3 + 32 * L4).toNat = a3.natAbs + 2 ^ (3 + 2) * L4.toNat by
              rw [show (2 ^ (3 + 2) : Nat) = 32 by decide]; omega,
            nafWeightNat_gap_add 3 a3.natAbs L4.toNat (by omega)]
        have hp := nafWeightNat_pos_of_ne_zero a3.natAbs (by omega); omega
      · rw [show (a3 + 32 * L4).toNat = 2 ^ (3 + 2) * L4.toNat - a3.natAbs by
              rw [show (2 ^ (3 + 2) : Nat) = 32 by decide]; omega,
            nafWeightNat_gap_sub 3 a3.natAbs L4.toNat (by omega) (by omega) hL4_pos]
        have hp := nafWeightNat_pos_of_ne_zero a3.natAbs (by omega); omega
    have hstep4 : 2 ≤ nafWeightNat L4.toNat := by
      dsimp only [L4]
      by_cases ha4_sign : 0 ≤ a4
      · rw [show (a4 + 256).toNat = a4.natAbs + 2 ^ (6 + 2) * 1 by
              rw [show (2 ^ (6 + 2) : Nat) = 256 by decide]; omega,
            nafWeightNat_gap_add 6 a4.natAbs 1 (by omega)]
        have h1 := nafWeightNat_pos_of_ne_zero a4.natAbs (by omega)
        rw [nafWeightNat_one]
        omega
      · rw [show (a4 + 256).toNat = 2 ^ (6 + 2) * 1 - a4.natAbs by
              rw [show (2 ^ (6 + 2) : Nat) = 256 by decide]; omega,
            nafWeightNat_gap_sub 6 a4.natAbs 1 (by omega) (by omega) (by omega)]
        have h1 := nafWeightNat_pos_of_ne_zero a4.natAbs (by omega)
        rw [nafWeightNat_one]
        omega
    omega
  constructor
  · dsimp only [x]; rw [hsum_eq]
    exact hnaf_band b0 b1 b2 b3 b4 b5 hb0 hb1_bounds hb2_mem hb3_mem hb4_bounds (by cases s31 <;> simp [b5])
  · have hneg : -x = BitVec.ofInt 32 (-sum) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_neg, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
      simp only [show (2 ^ 32 : Nat) = 4294967296 by decide,
                 show ((2 ^ 32 : Nat) : Int) = 4294967296 by decide]; omega
    rw [hneg]
    have hneg_sum : -sum = 2 * ((-b0) + 16 * ((-b1) + 256 * ((-b2) + 32 * ((-b3) + 32 * ((-b4) + 256 * (-b5)))))) := by
      rw [hsum_eq]; omega
    rw [hneg_sum]
    have hnb0 : -b0 = -1 ∨ -b0 = 1 := by
      rcases hb0 with h | h
      · right; omega
      · left; omega
    have hnb1 : (30 ≤ -b1 ∧ -b1 ≤ 34) ∨ (-34 ≤ -b1 ∧ -b1 ≤ -30) := by omega
    have hnb2 : (-b2).natAbs ∈ [3, 5, 11, 13] := by simpa [Int.natAbs_neg] using hb2_mem
    have hnb3 : (-b3).natAbs ∈ [1, 3, 5, 7] := by simpa [Int.natAbs_neg] using hb3_mem
    have hnb4 : 1 ≤ (-b4).natAbs ∧ (-b4).natAbs ≤ 11 := by simpa [Int.natAbs_neg] using hb4_bounds
    have hnb5 : -b5 = -1 ∨ -b5 = 1 := by cases s31 <;> simp [b5]
    exact hnaf_band (-b0) (-b1) (-b2) (-b3) (-b4) (-b5) hnb0 hnb1 hnb2 hnb3 hnb4 hnb5

private theorem bitvec_ofInt_neg_one_shl (k : Nat) (hk : k < 32) :
    (BitVec.ofInt 32 (-(2 ^ k : Int)) : W32) = -(1#32 <<< k) := by
  have h2_32 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have hpow_lt : 2 ^ k < 4294967296 := by
    rw [← h2_32]; exact Nat.pow_lt_pow_right (by omega) hk
  have hpow_pos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_neg, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  simp only [h2_32, show (1 : Nat) % 4294967296 = 1 by omega, Nat.one_shiftLeft,
             Nat.mod_eq_of_lt hpow_lt, show ((4294967296 : Nat) : Int) = 4294967296 by decide]
  have hcast : (2 ^ k : Int) = ((2 ^ k : Nat) : Int) := rfl
  rw [hcast]
  have he : -((2 ^ k : Nat) : Int) = (4294967296 - ((2 ^ k : Nat) : Int)) - 4294967296 := by omega
  have hmod_lt : (-((2 ^ k : Nat) : Int) % 4294967296) = 4294967296 - ((2 ^ k : Nat) : Int) := by
    rw [he, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod_lt]
  omega

private theorem bitvec_ofInt_pos_one_shl (k : Nat) (hk : k < 32) :
    (BitVec.ofInt 32 (2 ^ k : Int) : W32) = (1#32 <<< k) := by
  have h2_32 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have hpow_lt : 2 ^ k < 4294967296 := by
    rw [← h2_32]; exact Nat.pow_lt_pow_right (by omega) hk
  have hpow_pos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  simp only [h2_32, show (1 : Nat) % 4294967296 = 1 by omega, Nat.one_shiftLeft,
             Nat.mod_eq_of_lt hpow_lt, show ((4294967296 : Nat) : Int) = 4294967296 by decide]
  have hcast : (2 ^ k : Int) = ((2 ^ k : Nat) : Int) := rfl
  rw [hcast, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem bitvec_ofInt_add (a b : Int) :
    BitVec.ofInt 32 (a + b) = BitVec.ofInt 32 a + BitVec.ofInt 32 b := by
  have h2_32 : (2 ^ 32 : Nat) = 4294967296 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  simp only [h2_32, show ((4294967296 : Nat) : Int) = 4294967296 by decide]
  omega

private theorem ch_diff_fold_int (e20L e20R e19L e19R e18 : W32)
    (supp : List Nat) (hs_lt : ∀ k ∈ supp, k < 32) (hs_nd : supp.Nodup)
    (he20_out : ∀ i, i < 32 → i ∉ supp → e20R.getLsbD i = e20L.getLsbD i)
    (he19_out : ∀ i, i < 32 → i ∉ supp → e19R.getLsbD i = e19L.getLsbD i) :
    ∃ cs : List Int, cs.length = supp.length ∧ (∀ x ∈ cs, x ∈ [(-1 : Int), 0, 1]) ∧
      ch e20R e19R e18 - ch e20L e19L e18 =
        BitVec.ofInt 32 (((supp.zip cs).map (fun p => p.2 * (2 ^ p.1 : Int))).foldl (· + ·) 0) := by
  let c := ch e20L e19L e18
  let d := ch e20R e19R e18
  have hmask := ch_xor_mask_of_supp e20L e20R e19L e19R e18 supp hs_lt hs_nd he20_out he19_out
  let cs : List Int := supp.map (fun k =>
    if c.getLsbD k = d.getLsbD k then 0 else if c.getLsbD k then -1 else 1)
  refine ⟨cs, by simp [cs], ?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    by_cases heq : c.getLsbD k = d.getLsbD k
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      cases c.getLsbD k <;> simp
  · change d - c = _
    have hmask' : d = c ^^^ xorBitMask (supp.zip (supp.map (fun k => c.getLsbD k != d.getLsbD k))) := hmask
    rw [hmask', xor_bits_sub_eq c supp (supp.map (fun k => c.getLsbD k != d.getLsbD k))
          (by simp) hs_lt hs_nd]
    have hfold : ∀ (l : List Nat), (∀ k ∈ l, k < 32) →
        ((l.zip (l.map (fun k => c.getLsbD k != d.getLsbD k))).map
          (fun p => if p.2 then if c.getLsbD p.1 then -(1#32 <<< p.1) else 1#32 <<< p.1 else 0#32)).foldl (· + ·) 0#32 =
        BitVec.ofInt 32 (((l.zip (l.map (fun k =>
          if c.getLsbD k = d.getLsbD k then (0 : Int) else if c.getLsbD k then -1 else 1))).map
          (fun p => p.2 * (2 ^ p.1 : Int))).foldl (· + ·) 0) := by
      intro l hl
      have hshift : ∀ (l1 : List W32) (a1 : W32),
          l1.foldl (· + ·) a1 = a1 + l1.foldl (· + ·) 0#32 := by
        intro l1
        induction l1 with
        | nil => intro a1; simp
        | cons y ys ihy =>
          intro a1; simp only [List.foldl_cons, BitVec.zero_add]
          rw [ihy (a1 + y), ihy y, BitVec.add_assoc]
      have hshiftI : ∀ (l1 : List Int) (a1 : Int),
          l1.foldl (· + ·) a1 = a1 + l1.foldl (· + ·) 0 := by
        intro l1
        induction l1 with
        | nil => intro a1; simp
        | cons y ys ihy =>
          intro a1; simp only [List.foldl_cons, Int.zero_add]
          rw [ihy (a1 + y), ihy y, Int.add_assoc]
      induction l with
      | nil => simp
      | cons k ks ih =>
        have hk : k < 32 := hl k (by simp)
        have hks := ih (fun j hj => hl j (by simp [hj]))
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, BitVec.zero_add, Int.zero_add]
        rw [hshift _ _, hshiftI _ _, bitvec_ofInt_add, ← hks]
        congr 1
        by_cases heq : c.getLsbD k = d.getLsbD k
        · simp [heq]
        · have hne : (c.getLsbD k != d.getLsbD k) = true := by
            cases hc : c.getLsbD k <;> cases hd : d.getLsbD k <;>
              simp only [hc, hd] at heq ⊢ <;> first | exact False.elim (heq trivial) | rfl
          simp only [hne, ↓reduceIte, heq]
          cases hc : c.getLsbD k
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, bitvec_ofInt_pos_one_shl k hk]
          · simp only [↓reduceIte, Int.neg_mul, Int.one_mul, bitvec_ofInt_neg_one_shl k hk]
    exact hfold supp hs_lt

private theorem ite_pow2_rewrite (b : Bool) (k : Nat) (v : Int) (hv : (2 ^ k : Int) = v) :
    (if b then -(2 ^ k : Int) else (2 ^ k : Int)) = (if b then -v else v) := by
  rw [hv]

private theorem xor_ones_fold_int (x : W32) (ls : List Nat)
    (hlt : ∀ k ∈ ls, k < 32) (hnd : ls.Nodup) :
    (x ^^^ onesMask ls) - x =
      BitVec.ofInt 32 ((ls.map (fun k => if x.getLsbD k then -(2 ^ k : Int) else (2 ^ k : Int))).foldl (· + ·) 0) := by
  rw [xor_ones_sub_eq x ls hlt hnd]
  have hshift : ∀ (l1 : List W32) (a1 : W32), l1.foldl (· + ·) a1 = a1 + l1.foldl (· + ·) 0#32 := by
    intro l1; induction l1 with
    | nil => intro a1; simp
    | cons y ys ihy => intro a1; simp only [List.foldl_cons, BitVec.zero_add]; rw [ihy (a1 + y), ihy y, BitVec.add_assoc]
  have hshiftI : ∀ (l1 : List Int) (a1 : Int), l1.foldl (· + ·) a1 = a1 + l1.foldl (· + ·) 0 := by
    intro l1; induction l1 with
    | nil => intro a1; simp
    | cons y ys ihy => intro a1; simp only [List.foldl_cons, Int.zero_add]; rw [ihy (a1 + y), ihy y, Int.add_assoc]
  induction ls with
  | nil => simp
  | cons k ks ih =>
    have hk : k < 32 := hlt k (by simp)
    have ih' := ih (fun j hj => hlt j (by simp [hj])) (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, List.foldl_cons, BitVec.zero_add, Int.zero_add]
    rw [hshift _ _, hshiftI _ _, bitvec_ofInt_add, ← ih']
    congr 1
    cases x.getLsbD k
    · simp [bitvec_ofInt_pos_one_shl k hk]
    · simp [bitvec_ofInt_neg_one_shl k hk]

/-- **Theorem 1b (`b30_k30_naf6_minimum_weight_6_and_mandatory_bit0`)**:
    For ANY `e20L, e20R, e19L, e19R, e18 : W32` satisfying:
      - `e20L ^^^ e20R ∈ {0x03010000#32, 0x05010000#32}` (all `b=30` dual-zc pairs with `dE20 = Z30`),
      - `(e19L ^^^ e19R) &&& ~~~0x00080020#32 = 0#32` (`E19` flips only within `{5, 19}`),
    let `dE17 := -((S1 e20R - S1 e20L) + (ch e20R e19R e18 - ch e20L e19L e18))`
    be the exact Step-21 `dE[17]` required by `dE17 + dS1(E20) + dCh(E20, E19, E18) = 0`.
    Then:
      1. **Weight >= 6 ALWAYS:** `nafWeight32 dE17 ≥ 6`, `nafWeight32 (-dE17) ≥ 6`,
         `popcount32 dE17 ≥ 6`, and `popcount32 (-dE17) ≥ 6` (ZERO weight <= 5 trail exists!).
      2. **Carry `0x05010000` forces weight >= 7:** If `e20L ^^^ e20R = 0x05010000#32`,
         all four weights are `>= 7`.
      3. **Bit 0 is MANDATORY at weight 6:** If ANY of the four weights equals `6`, then
         `e20L ^^^ e20R = 0x03010000#32` AND `dE17.getLsbD 0 = true`. -/
theorem b30_k30_naf6_minimum_weight_6_and_mandatory_bit0
    (e20L e20R e19L e19R e18 : W32)
    (he20 : e20L ^^^ e20R = 0x03010000#32 ∨ e20L ^^^ e20R = 0x05010000#32)
    (he19 : (e19L ^^^ e19R) &&& ~~~0x00080020#32 = 0#32) :
    let dE17 := -((S1 e20R - S1 e20L) + (ch e20R e19R e18 - ch e20L e19L e18))
    (nafWeight32 dE17 ≥ 6 ∧ nafWeight32 (-dE17) ≥ 6 ∧
     popcount32 dE17 ≥ 6 ∧ popcount32 (-dE17) ≥ 6) ∧
    (e20L ^^^ e20R = 0x05010000#32 →
      nafWeight32 dE17 ≥ 7 ∧ nafWeight32 (-dE17) ≥ 7 ∧
      popcount32 dE17 ≥ 7 ∧ popcount32 (-dE17) ≥ 7) ∧
    ((nafWeight32 dE17 = 6 ∨ nafWeight32 (-dE17) = 6 ∨ popcount32 dE17 = 6 ∨ popcount32 (-dE17) = 6) →
      e20L ^^^ e20R = 0x03010000#32 ∧ dE17.getLsbD 0 = true) := by
  intro dE17
  have hm_e19_mask : ∀ j : Fin 32, j.val ≠ 5 → j.val ≠ 19 → (~~~0x00080020#32 : W32).getLsbD j.val = true := by
    decide
  have he19_out : ∀ i, i < 32 → i ≠ 5 → i ≠ 19 → e19R.getLsbD i = e19L.getLsbD i := by
    intro i hi h5 h19
    have hgi := congrArg (fun v => v.getLsbD i) he19
    have hm : (~~~0x00080020#32 : W32).getLsbD i = true := hm_e19_mask ⟨i, hi⟩ h5 h19
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hm, Bool.and_true] at hgi
    cases hL : e19L.getLsbD i <;> cases hR : e19R.getLsbD i <;> simp_all
  have hs1_int : ∀ (ls : List Nat), (∀ k ∈ ls, k < 32) → ls.Nodup →
      S1 e20L ^^^ S1 e20R = onesMask ls →
      (S1 e20R - S1 e20L) =
        BitVec.ofInt 32 ((ls.map (fun k => if (S1 e20L).getLsbD k then -(2 ^ k : Int) else (2 ^ k : Int))).foldl (· + ·) 0) := by
    intro ls hlt hnd hmask
    have hr : S1 e20R = S1 e20L ^^^ onesMask ls := by
      rw [← hmask]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_xor]
    rw [hr]
    exact xor_ones_fold_int (S1 e20L) ls hlt hnd
  have hm_0301 : ∀ j : Fin 32, j.val ∉ [5, 16, 19, 24, 25] → (0x03010000#32 : W32).getLsbD j.val = false := by
    decide
  have hm_0501 : ∀ j : Fin 32, j.val ∉ [5, 16, 19, 24, 26] → (0x05010000#32 : W32).getLsbD j.val = false := by
    decide
  have hcase0301 : e20L ^^^ e20R = 0x03010000#32 →
      (nafWeight32 dE17 ≥ 6 ∧ nafWeight32 (-dE17) ≥ 6 ∧
       popcount32 dE17 ≥ 6 ∧ popcount32 (-dE17) ≥ 6) ∧ dE17.getLsbD 0 = true := by
    intro h3
    have he20_out : ∀ i, i < 32 → i ∉ [5, 16, 19, 24, 25] → e20R.getLsbD i = e20L.getLsbD i := by
      intro i hi hnot
      have hgi := congrArg (fun v => v.getLsbD i) h3
      have h0 : (0x03010000#32 : W32).getLsbD i = false := hm_0301 ⟨i, hi⟩ hnot
      rw [BitVec.getLsbD_xor, h0] at hgi
      cases hL : e20L.getLsbD i <;> cases hR : e20R.getLsbD i <;> simp_all
    have he19_out' : ∀ i, i < 32 → i ∉ [5, 16, 19, 24, 25] → e19R.getLsbD i = e19L.getLsbD i :=
      fun i hi hnot => he19_out i hi (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h]))
    have hs1_mask : S1 e20L ^^^ S1 e20R = onesMask [0, 5, 10, 13, 14, 18, 19, 23, 31] := by
      rw [← S1_xor, h3]; decide
    have hs1_eval := hs1_int [0, 5, 10, 13, 14, 18, 19, 23, 31] (by decide) (by decide) hs1_mask
    obtain ⟨cs, hlen, hmem, hch_eval⟩ :=
      ch_diff_fold_int e20L e20R e19L e19R e18 [5, 16, 19, 24, 25] (by decide) (by decide) he20_out he19_out'
    rcases cs with _ | ⟨c5, _ | ⟨c16, _ | ⟨c19, _ | ⟨c24, _ | ⟨c25, _ | cs'⟩⟩⟩⟩⟩ <;> simp at hlen
    have hc5  := hmem c5  (by simp)
    have hc16 := hmem c16 (by simp)
    have hc19 := hmem c19 (by simp)
    have hc24 := hmem c24 (by simp)
    have hc25 := hmem c25 (by simp)
    have hband := signed_sum_band_eval_b30_0301
      ((S1 e20L).getLsbD 0) ((S1 e20L).getLsbD 5) ((S1 e20L).getLsbD 10)
      ((S1 e20L).getLsbD 13) ((S1 e20L).getLsbD 14) ((S1 e20L).getLsbD 18)
      ((S1 e20L).getLsbD 19) ((S1 e20L).getLsbD 23) ((S1 e20L).getLsbD 31)
      c5 c16 c19 c24 c25 hc5 hc16 hc19 hc24 hc25
    dsimp only at hband
    have hdE17_eq : -dE17 = BitVec.ofInt 32 (
        (if (S1 e20L).getLsbD 0 then -1 else 1) +
        (if (S1 e20L).getLsbD 5 then -32 else 32) +
        (if (S1 e20L).getLsbD 10 then -1024 else 1024) +
        (if (S1 e20L).getLsbD 13 then -8192 else 8192) +
        (if (S1 e20L).getLsbD 14 then -16384 else 16384) +
        (if (S1 e20L).getLsbD 18 then -262144 else 262144) +
        (if (S1 e20L).getLsbD 19 then -524288 else 524288) +
        (if (S1 e20L).getLsbD 23 then -8388608 else 8388608) +
        (if (S1 e20L).getLsbD 31 then -2147483648 else 2147483648) +
        (c5 * 32 + c16 * 65536 + c19 * 524288 + c24 * 16777216 + c25 * 33554432)) := by
      dsimp only [dE17]
      rw [BitVec.neg_neg, hs1_eval, hch_eval, ← bitvec_ofInt_add]
      congr 1
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
                 List.foldl_cons, List.foldl_nil, Int.zero_add]
      rw [ite_pow2_rewrite _ 0 1 (by decide), ite_pow2_rewrite _ 5 32 (by decide),
          ite_pow2_rewrite _ 10 1024 (by decide), ite_pow2_rewrite _ 13 8192 (by decide),
          ite_pow2_rewrite _ 14 16384 (by decide), ite_pow2_rewrite _ 18 262144 (by decide),
          ite_pow2_rewrite _ 19 524288 (by decide), ite_pow2_rewrite _ 23 8388608 (by decide),
          ite_pow2_rewrite _ 31 2147483648 (by decide),
          show (2 ^ 5 : Int) = 32 by decide, show (2 ^ 16 : Int) = 65536 by decide,
          show (2 ^ 19 : Int) = 524288 by decide, show (2 ^ 24 : Int) = 16777216 by decide,
          show (2 ^ 25 : Int) = 33554432 by decide]
    have hd_neg : -(-dE17) = dE17 := by rw [BitVec.neg_neg]
    rw [← hdE17_eq, hd_neg, ← nafWeight32_eq_nat, ← nafWeight32_eq_nat] at hband
    have hpop1 := nafWeight32_le_popcount32 dE17
    have hpop2 := nafWeight32_le_popcount32 (-dE17)
    have hbit0 : dE17.getLsbD 0 = true := by
      have h2_32 : (2 ^ 32 : Nat) = 4294967296 := by decide
      have heven_tail :
          ((if (S1 e20L).getLsbD 5 then (-32 : Int) else 32) +
           (if (S1 e20L).getLsbD 10 then -1024 else 1024) +
           (if (S1 e20L).getLsbD 13 then -8192 else 8192) +
           (if (S1 e20L).getLsbD 14 then -16384 else 16384) +
           (if (S1 e20L).getLsbD 18 then -262144 else 262144) +
           (if (S1 e20L).getLsbD 19 then -524288 else 524288) +
           (if (S1 e20L).getLsbD 23 then -8388608 else 8388608) +
           (if (S1 e20L).getLsbD 31 then -2147483648 else 2147483648) +
           (c5 * 32 + c16 * 65536 + c19 * 524288 + c24 * 16777216 + c25 * 33554432)) % 2 = 0 := by
        rw [ite_scale _ 32, ite_scale _ 1024, ite_scale _ 8192, ite_scale _ 16384,
            ite_scale _ 262144, ite_scale _ 524288, ite_scale _ 8388608, ite_scale _ 2147483648]
        generalize (if (S1 e20L).getLsbD 5 then (-1 : Int) else 1) = g5
        generalize (if (S1 e20L).getLsbD 10 then (-1 : Int) else 1) = g10
        generalize (if (S1 e20L).getLsbD 13 then (-1 : Int) else 1) = g13
        generalize (if (S1 e20L).getLsbD 14 then (-1 : Int) else 1) = g14
        generalize (if (S1 e20L).getLsbD 18 then (-1 : Int) else 1) = g18
        generalize (if (S1 e20L).getLsbD 19 then (-1 : Int) else 1) = g19
        generalize (if (S1 e20L).getLsbD 23 then (-1 : Int) else 1) = g23
        generalize (if (S1 e20L).getLsbD 31 then (-1 : Int) else 1) = g31
        omega
      have hodd : ((-dE17).toNat) % 2 = 1 := by
        rw [hdE17_eq, BitVec.toNat_ofInt]
        simp only [show ((2 ^ 32 : Nat) : Int) = 4294967296 by decide]
        generalize hT :
          ((if (S1 e20L).getLsbD 5 then (-32 : Int) else 32) +
           (if (S1 e20L).getLsbD 10 then -1024 else 1024) +
           (if (S1 e20L).getLsbD 13 then -8192 else 8192) +
           (if (S1 e20L).getLsbD 14 then -16384 else 16384) +
           (if (S1 e20L).getLsbD 18 then -262144 else 262144) +
           (if (S1 e20L).getLsbD 19 then -524288 else 524288) +
           (if (S1 e20L).getLsbD 23 then -8388608 else 8388608) +
           (if (S1 e20L).getLsbD 31 then -2147483648 else 2147483648) +
           (c5 * 32 + c16 * 65536 + c19 * 524288 + c24 * 16777216 + c25 * 33554432)) = T
        rw [hT] at heven_tail
        have hassoc :
            (((((((((if (S1 e20L).getLsbD 0 then (-1 : Int) else 1) +
               if (S1 e20L).getLsbD 5 then -32 else 32) +
              if (S1 e20L).getLsbD 10 then -1024 else 1024) +
             if (S1 e20L).getLsbD 13 then -8192 else 8192) +
            if (S1 e20L).getLsbD 14 then -16384 else 16384) +
           if (S1 e20L).getLsbD 18 then -262144 else 262144) +
          if (S1 e20L).getLsbD 19 then -524288 else 524288) +
         if (S1 e20L).getLsbD 23 then -8388608 else 8388608) +
        if (S1 e20L).getLsbD 31 then -2147483648 else 2147483648) +
        (c5 * 32 + c16 * 65536 + c19 * 524288 + c24 * 16777216 + c25 * 33554432) =
            (if (S1 e20L).getLsbD 0 then (-1 : Int) else 1) + T := by
          rw [← hT]; ac_rfl
        rw [hassoc]
        cases (S1 e20L).getLsbD 0 <;> omega
      have hodd' : dE17.toNat % 2 = 1 := by
        have ht := BitVec.toNat_neg dE17
        rw [h2_32] at ht
        omega
      change dE17.toNat.testBit 0 = true
      simp only [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two, hodd']
      rfl
    exact ⟨⟨hband.2, hband.1, by omega, by omega⟩, hbit0⟩
  have hcase0501 : e20L ^^^ e20R = 0x05010000#32 →
      nafWeight32 dE17 ≥ 7 ∧ nafWeight32 (-dE17) ≥ 7 ∧
      popcount32 dE17 ≥ 7 ∧ popcount32 (-dE17) ≥ 7 := by
    intro h5
    have he20_out : ∀ i, i < 32 → i ∉ [5, 16, 19, 24, 26] → e20R.getLsbD i = e20L.getLsbD i := by
      intro i hi hnot
      have hgi := congrArg (fun v => v.getLsbD i) h5
      have h0 : (0x05010000#32 : W32).getLsbD i = false := hm_0501 ⟨i, hi⟩ hnot
      rw [BitVec.getLsbD_xor, h0] at hgi
      cases hL : e20L.getLsbD i <;> cases hR : e20R.getLsbD i <;> simp_all
    have he19_out' : ∀ i, i < 32 → i ∉ [5, 16, 19, 24, 26] → e19R.getLsbD i = e19L.getLsbD i :=
      fun i hi hnot => he19_out i hi (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h]))
    have hs1_mask : S1 e20L ^^^ S1 e20R = onesMask [1, 5, 10, 13, 15, 18, 20, 23, 31] := by
      rw [← S1_xor, h5]; decide
    have hs1_eval := hs1_int [1, 5, 10, 13, 15, 18, 20, 23, 31] (by decide) (by decide) hs1_mask
    obtain ⟨cs, hlen, hmem, hch_eval⟩ :=
      ch_diff_fold_int e20L e20R e19L e19R e18 [5, 16, 19, 24, 26] (by decide) (by decide) he20_out he19_out'
    rcases cs with _ | ⟨c5, _ | ⟨c16, _ | ⟨c19, _ | ⟨c24, _ | ⟨c26, _ | cs'⟩⟩⟩⟩⟩ <;> simp at hlen
    have hc5  := hmem c5  (by simp)
    have hc16 := hmem c16 (by simp)
    have hc19 := hmem c19 (by simp)
    have hc24 := hmem c24 (by simp)
    have hc26 := hmem c26 (by simp)
    have hband := signed_sum_band_eval_b30_0501
      ((S1 e20L).getLsbD 1) ((S1 e20L).getLsbD 5) ((S1 e20L).getLsbD 10)
      ((S1 e20L).getLsbD 13) ((S1 e20L).getLsbD 15) ((S1 e20L).getLsbD 18)
      ((S1 e20L).getLsbD 20) ((S1 e20L).getLsbD 23) ((S1 e20L).getLsbD 31)
      c5 c16 c19 c24 c26 hc5 hc16 hc19 hc24 hc26
    dsimp only at hband
    have hdE17_eq : -dE17 = BitVec.ofInt 32 (
        (if (S1 e20L).getLsbD 1 then -2 else 2) +
        (if (S1 e20L).getLsbD 5 then -32 else 32) +
        (if (S1 e20L).getLsbD 10 then -1024 else 1024) +
        (if (S1 e20L).getLsbD 13 then -8192 else 8192) +
        (if (S1 e20L).getLsbD 15 then -32768 else 32768) +
        (if (S1 e20L).getLsbD 18 then -262144 else 262144) +
        (if (S1 e20L).getLsbD 20 then -1048576 else 1048576) +
        (if (S1 e20L).getLsbD 23 then -8388608 else 8388608) +
        (if (S1 e20L).getLsbD 31 then -2147483648 else 2147483648) +
        (c5 * 32 + c16 * 65536 + c19 * 524288 + c24 * 16777216 + c26 * 67108864)) := by
      dsimp only [dE17]
      rw [BitVec.neg_neg, hs1_eval, hch_eval, ← bitvec_ofInt_add]
      congr 1
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
                 List.foldl_cons, List.foldl_nil, Int.zero_add]
      rw [ite_pow2_rewrite _ 1 2 (by decide), ite_pow2_rewrite _ 5 32 (by decide),
          ite_pow2_rewrite _ 10 1024 (by decide), ite_pow2_rewrite _ 13 8192 (by decide),
          ite_pow2_rewrite _ 15 32768 (by decide), ite_pow2_rewrite _ 18 262144 (by decide),
          ite_pow2_rewrite _ 20 1048576 (by decide), ite_pow2_rewrite _ 23 8388608 (by decide),
          ite_pow2_rewrite _ 31 2147483648 (by decide),
          show (2 ^ 5 : Int) = 32 by decide, show (2 ^ 16 : Int) = 65536 by decide,
          show (2 ^ 19 : Int) = 524288 by decide, show (2 ^ 24 : Int) = 16777216 by decide,
          show (2 ^ 26 : Int) = 67108864 by decide]
    have hd_neg : -(-dE17) = dE17 := by rw [BitVec.neg_neg]
    rw [← hdE17_eq, hd_neg, ← nafWeight32_eq_nat, ← nafWeight32_eq_nat] at hband
    have hpop1 := nafWeight32_le_popcount32 dE17
    have hpop2 := nafWeight32_le_popcount32 (-dE17)
    exact ⟨hband.2, hband.1, by omega, by omega⟩
  refine ⟨?_, hcase0501, ?_⟩
  · rcases he20 with h3 | h5
    · exact (hcase0301 h3).1
    · have h7 := hcase0501 h5; omega
  · intro hw6
    rcases he20 with h3 | h5
    · exact ⟨h3, (hcase0301 h3).2⟩
    · have h7 := hcase0501 h5; omega

theorem b30_k30_naf6_and_b31_naf5_concrete_witnesses :
    (let e20L := 0x8f33cdfe#32
     let e20R := e20L + Z30_32
     let e19L := 0xee06e53d#32
     let e19R := e19L ^^^ 0x00080020#32
     let e18  := 0x1d16b25c#32
     e20L ^^^ e20R = 0x03010000#32 ∧
     K30_NAF6 + (S1 e20R - S1 e20L) + (ch e20R e19R e18 - ch e20L e19L e18) = 0#32) ∧
    (let e20L := 0x270fd0c2#32
     let e20R := e20L + Z31_32
     let e19L := 0xfda26bf7#32
     let e19R := e19L ^^^ 0x00100040#32
     let e18  := 0x351697df#32
     e20L ^^^ e20R = 0x06020000#32 ∧
     K31_NAF5 + (S1 e20R - S1 e20L) + (ch e20R e19R e18 - ch e20L e19L e18) = 0#32) ∧
    (let e20L := 0xb663fd9a#32
     let e20R := e20L + Z31_32
     let e19L := 0xbb0a3e3a#32
     let e19R := e19L ^^^ 0x00100040#32
     let e18  := 0x89be41b3#32
     e20L ^^^ e20R = 0x06020000#32 ∧
     K31_NAF6_B6 + (S1 e20R - S1 e20L) + (ch e20R e19R e18 - ch e20L e19L e18) = 0#32) := by
  decide

-- ============================================================================
-- SECTION 2: E6W5_S21 Exact Step 19..21 Closure Equivalence (negZ & posZ)
--            + Step-19 Sign Audit + Step-18 `ae` Arbitrary-`dA18` Sign Law
-- ============================================================================

private theorem maj_flip_first_msb (x y z : W32) :
    maj (x ^^^ 0x80000000#32) y z - maj x y z =
      if y.getLsbD 31 = z.getLsbD 31 then 0#32 else 0x80000000#32 := by
  have hxor : maj (x ^^^ 0x80000000#32) y z =
      maj x y z ^^^ (if y.getLsbD 31 = z.getLsbD 31 then 0#32 else 0x80000000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h31 : i = 31
    · subst h31
      have h80 : (0x80000000#32 : W32).getLsbD 31 = true := rfl
      rw [h80]
      cases x.getLsbD 31 <;> cases y.getLsbD 31 <;> cases z.getLsbD 31 <;> rfl
    · have h80 : (0x80000000#32 : W32).getLsbD i = false := by
        have hm : (0x80000000#32 : W32) = 1#32 <<< 31 := by decide
        rw [hm, bv32_one_shl_getLsbD 31 i hi]; simp [h31]
      rw [h80]
      by_cases heq : y.getLsbD 31 = z.getLsbD 31
      · simp only [heq, ↓reduceIte, BitVec.getLsbD_zero, Bool.xor_false]
      · simp only [heq, ↓reduceIte, h80, Bool.xor_false]
  rw [hxor]
  by_cases heq : y.getLsbD 31 = z.getLsbD 31
  · simp only [heq, ↓reduceIte, BitVec.xor_zero, BitVec.sub_self]
  · simp only [heq, ↓reduceIte]
    have hm : (0x80000000#32 : W32) = 1#32 <<< 31 := by decide
    rw [hm, bv32_xor_single_bit_sub _ 31 (by omega)]
    cases (maj x y z).getLsbD 31 <;> decide

private theorem maj_flip_second_msb (x y z : W32) :
    maj x (y ^^^ 0x80000000#32) z - maj x y z =
      if x.getLsbD 31 = z.getLsbD 31 then 0#32 else 0x80000000#32 := by
  have hc : ∀ a b c : W32, maj a b c = maj b a c := by
    intro a b c; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  rw [hc x (y ^^^ 0x80000000#32) z, hc x y z]
  exact maj_flip_first_msb y x z

private theorem maj_flip_third_msb (x y z : W32) :
    maj x y (z ^^^ 0x80000000#32) - maj x y z =
      if x.getLsbD 31 = y.getLsbD 31 then 0#32 else 0x80000000#32 := by
  have hc : ∀ a b c : W32, maj a b c = maj c a b := by
    intro a b c; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  rw [hc x y (z ^^^ 0x80000000#32), hc x y z]
  exact maj_flip_first_msb z x y

/-- **Theorem 2a (`e6w5_s21_step19_21_exact_closure_iff`)**:
    Exact unmodified FIPS-180-4 3-step (`shaStep` at Steps 19, 20, 21) closure equivalence for
    ANY `Z : W32` (covering BOTH `negZ = -0x06020000#32` and `posZ = +0x06020000#32`) and ANY
    target `dE19t : W32`.
    NOTE ON SIGN AUDIT (`build_pure12k_e6w_v5_s21.py` line 326):
      `Eq19a` from `shaStep` is `dA15 = dE19 + dS0(A18)` (i.e. `dA15 - dE19 - dS0(A18) = 0`,
      matching `build_pure12k_e6w_v5_s21.py` line 326 `AR15 + E19L + S0dL = AL15 + E19R + S0dR`),
      NOT `dA15 + dE19 + dS0(A18) = 0`. -/
theorem e6w5_s21_step19_21_exact_closure_iff
    (Z dE19t : W32)
    (a18L a17 a16L a15L a15R e18 e17L e17R e16L e16R e15L e15R : W32)
    (k19 w19 k20 w20 k21 w21 : W32) :
    let a18R := a18L ^^^ 0x80000000#32
    let a16R := a16L + Z
    let s18L : ShaState := { a := a18L, b := a17, c := a16L, d := a15L, e := e18, f := e17L, g := e16L, h := e15L }
    let s18R : ShaState := { a := a18R, b := a17, c := a16R, d := a15R, e := e18, f := e17R, g := e16R, h := e15R }
    let s19L := shaStep s18L k19 w19
    let s19R := shaStep s18R k19 w19
    let s20L := shaStep s19L k20 w20
    let s20R := shaStep s19R k20 w20
    let s21L := shaStep s20L k21 w21
    let s21R := shaStep s20R k21 w21
    let dS0_18 := S0 a18R - S0 a18L
    let dMaj19 := maj a18R a17 a16R - maj a18L a17 a16L
    let dCh19  := ch e18 e17R e16R - ch e18 e17L e16L
    let dS1_19 := S1 s19R.e - S1 s19L.e
    let dCh20  := ch s19R.e e18 e17R - ch s19L.e e18 e17L
    let dS1_20 := S1 s20R.e - S1 s20L.e
    let dCh21  := ch s20R.e s19R.e e18 - ch s20L.e s19L.e e18
    ((a15R - a15L) = dE19t + dS0_18 ∧
     (e15R - e15L) + dCh19 + dS0_18 = 0#32 ∧
     dMaj19 = 0#32 ∧
     (e16R - e16L) + dS1_19 + dCh20 = 0#32 ∧
     s19L.a.getLsbD 31 = a17.getLsbD 31 ∧
     (e17R - e17L) + dS1_20 + dCh21 = 0#32) ↔
    (dMaj19 = 0#32 ∧
     s19R.a - s19L.a = 0#32 ∧
     s19R.e - s19L.e = dE19t ∧
     s20R.a - s20L.a = 0#32 ∧
     s20R.e - s20L.e = Z ∧
     s21R.e - s21L.e = 0#32 ∧
     (s21R.a - s21L.a = 0#32 ∨ s21R.a - s21L.a = 0x80000000#32)) := by
  intro a18R a16R s18L s18R s19L s19R s20L s20R s21L s21R
        dS0_18 dMaj19 dCh19 dS1_19 dCh20 dS1_20 dCh21
  have hs19e : s19R.e - s19L.e = (a15R - a15L) + ((e15R - e15L) + dCh19) := by
    dsimp only [s19R, s19L, shaStep, s18R, s18L, dCh19]
    rw [bv_sub_add_sub, bv_add_sub_add_right, bv_add_sub_add_right, bv_sub_add_sub, bv_add_sub_add_right]
  have hs19a : s19R.a - s19L.a = (e15R - e15L) + dCh19 + dS0_18 + dMaj19 := by
    dsimp only [s19R, s19L, shaStep, s18R, s18L, dCh19, dS0_18, dMaj19]
    rw [bv_sub_add_sub, bv_add_sub_add_right, bv_add_sub_add_right, bv_sub_add_sub, bv_add_sub_add_right, bv_sub_add_sub]
    ac_rfl
  have hs20e : s20R.e - s20L.e = Z + ((e16R - e16L) + dS1_19 + dCh20) := by
    dsimp only [s20R, s20L, shaStep, s19R, s19L, s18R, s18L, dS1_19, dCh20, a16R]
    have ha16 : a16L + Z - a16L = Z := bv_add_sub_cancel_left a16L Z
    rw [bv_sub_add_sub, ha16, bv_add_sub_add_right, bv_add_sub_add_right, bv_sub_add_sub, bv_sub_add_sub]
  have hs20a_of : s19R.a = s19L.a →
      s20R.a - s20L.a = ((e16R - e16L) + dS1_19 + dCh20) +
        (if s19L.a.getLsbD 31 = a17.getLsbD 31 then 0#32 else 0x80000000#32) := by
    intro ha19
    have hs0 : S0 s19R.a = S0 s19L.a := congrArg S0 ha19
    have hm : maj s19R.a a18R a17 = maj s19L.a a18R a17 := by rw [ha19]
    have hb : s20R.a - s20L.a = ((e16R - e16L) + dS1_19 + dCh20) +
        (maj s19L.a a18R a17 - maj s19L.a a18L a17) := by
      dsimp only [s20R, s20L, shaStep, s19R, s19L, s18R, s18L, dS1_19, dCh20] at hs0 hm ⊢
      rw [bv_sub_add_sub, bv_add_sub_add_right, bv_add_sub_add_right, bv_sub_add_sub, bv_sub_add_sub,
          bv_sub_add_sub, hs0, BitVec.sub_self, BitVec.zero_add, hm]
    rw [hb, maj_flip_second_msb s19L.a a18L a17]
  have hs21e : s21R.e - s21L.e = (e17R - e17L) + dS1_20 + dCh21 := by
    dsimp only [s21R, s21L, shaStep, s20R, s20L, s19R, s19L, s18R, s18L, dS1_20, dCh21]
    rw [bv_add_sub_add_left, bv_add_sub_add_right, bv_add_sub_add_right, bv_sub_add_sub, bv_sub_add_sub]
  have hs21a_of : s20R.a = s20L.a → s19R.a = s19L.a →
      s21R.a - s21L.a = ((e17R - e17L) + dS1_20 + dCh21) +
        (if s20L.a.getLsbD 31 = s19L.a.getLsbD 31 then 0#32 else 0x80000000#32) := by
    intro ha20 ha19
    have hs0 : S0 s20R.a = S0 s20L.a := congrArg S0 ha20
    have hm : maj s20R.a s19R.a a18R = maj s20L.a s19L.a a18R := by rw [ha20, ha19]
    have hb : s21R.a - s21L.a = ((e17R - e17L) + dS1_20 + dCh21) +
        (maj s20L.a s19L.a a18R - maj s20L.a s19L.a a18L) := by
      dsimp only [s21R, s21L, shaStep, s20R, s20L, s19R, s19L, s18R, s18L, dS1_20, dCh21] at hs0 hm ⊢
      rw [bv_sub_add_sub, bv_add_sub_add_right, bv_add_sub_add_right, bv_sub_add_sub, bv_sub_add_sub,
          bv_sub_add_sub, hs0, BitVec.sub_self, BitVec.zero_add, hm]
    rw [hb, maj_flip_third_msb s20L.a s19L.a a18L]
  constructor
  · rintro ⟨hq19a, hq19b, hm19, hq20, hm20, hq21⟩
    have hdA19 : s19R.a - s19L.a = 0#32 := by
      rw [hs19a, hq19b, hm19, BitVec.add_zero]
    have ha19 : s19R.a = s19L.a := by
      have h := congrArg (· + s19L.a) hdA19
      simpa only [bv_sub_add_cancel, BitVec.zero_add] using h
    have hdE19 : s19R.e - s19L.e = dE19t := by
      rw [hs19e, hq19a]
      have hc : (e15R - e15L) + dCh19 = -dS0_18 := by
        have h := congrArg (· - dS0_18) hq19b
        simpa only [bv_add_sub_cancel_right, BitVec.zero_sub] using h
      rw [hc, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]
    have hdA20 : s20R.a - s20L.a = 0#32 := by
      rw [hs20a_of ha19, hq20]
      simp only [hm20, ↓reduceIte, BitVec.add_zero]
    have ha20 : s20R.a = s20L.a := by
      have h := congrArg (· + s20L.a) hdA20
      simpa only [bv_sub_add_cancel, BitVec.zero_add] using h
    have hdE20 : s20R.e - s20L.e = Z := by
      rw [hs20e, hq20, BitVec.add_zero]
    have hdE21 : s21R.e - s21L.e = 0#32 := by
      rw [hs21e, hq21]
    have hdA21 : s21R.a - s21L.a = 0#32 ∨ s21R.a - s21L.a = 0x80000000#32 := by
      rw [hs21a_of ha20 ha19, hq21, BitVec.zero_add]
      by_cases he : s20L.a.getLsbD 31 = s19L.a.getLsbD 31
      · left; simp only [he, ↓reduceIte]
      · right; simp only [he, ↓reduceIte]
    exact ⟨hm19, hdA19, hdE19, hdA20, hdE20, hdE21, hdA21⟩
  · rintro ⟨hm19, hdA19, hdE19, hdA20, hdE20, hdE21, _⟩
    have ha19 : s19R.a = s19L.a := by
      have h := congrArg (· + s19L.a) hdA19
      simpa only [bv_sub_add_cancel, BitVec.zero_add] using h
    have hq19b : (e15R - e15L) + dCh19 + dS0_18 = 0#32 := by
      rw [hs19a, hm19, BitVec.add_zero] at hdA19
      exact hdA19
    have hq19a : a15R - a15L = dE19t + dS0_18 := by
      rw [hs19e] at hdE19
      have hc : (e15R - e15L) + dCh19 = -dS0_18 := by
        have h := congrArg (· - dS0_18) hq19b
        simpa only [bv_add_sub_cancel_right, BitVec.zero_sub] using h
      rw [hc] at hdE19
      have h := congrArg (· + dS0_18) hdE19
      simpa only [BitVec.add_assoc, BitVec.add_comm (-dS0_18) dS0_18, bv_add_neg_self, BitVec.add_zero] using h
    have hq20 : (e16R - e16L) + dS1_19 + dCh20 = 0#32 := by
      rw [hs20e] at hdE20
      have h := congrArg (· - Z) hdE20
      simpa only [bv_add_sub_cancel_left, BitVec.sub_self] using h
    have hm20 : s19L.a.getLsbD 31 = a17.getLsbD 31 := by
      rw [hs20a_of ha19, hq20, BitVec.zero_add] at hdA20
      by_cases he : s19L.a.getLsbD 31 = a17.getLsbD 31
      · exact he
      · simp only [he, ↓reduceIte] at hdA20
        cases hdA20
    have hq21 : (e17R - e17L) + dS1_20 + dCh21 = 0#32 := by
      rw [hs21e] at hdE21; exact hdE21
    exact ⟨hq19a, hq19b, hm19, hq20, hm20, hq21⟩

/-- Exact Step-19 `dMaj19 = 0` bit-level decomposition for dual-zc `A16R ^^^ A16L ∈ {0x06020000, 0x0a020000}`:
    `A17[31] == A16L[31]` AND `A18L[b] == A17[b]` on the 3 flipped bits of `A16`. -/
theorem e6w5_s21_dmaj19_zero_iff_bits (a18L a17 a16L a16R : W32)
    (h31 : a16R.getLsbD 31 = a16L.getLsbD 31) :
    let a18R := a18L ^^^ 0x80000000#32
    (maj a18R a17 a16R - maj a18L a17 a16L = 0#32) ↔
    (a17.getLsbD 31 = a16L.getLsbD 31 ∧
     ∀ i : Nat, i < 31 → a16R.getLsbD i ≠ a16L.getLsbD i → a18L.getLsbD i = a17.getLsbD i) := by
  intro a18R
  have heq_iff : (maj a18R a17 a16R - maj a18L a17 a16L = 0#32) ↔ maj a18R a17 a16R = maj a18L a17 a16L := by
    constructor
    · intro h; have h1 := congrArg (· + maj a18L a17 a16L) h
      simpa only [bv_sub_add_cancel, BitVec.zero_add] using h1
    · intro h; rw [h, BitVec.sub_self]
  rw [heq_iff]
  constructor
  · intro hm
    refine ⟨?_, ?_⟩
    · have h := congrArg (fun v => v.getLsbD 31) hm
      have ha18 : a18R.getLsbD 31 = !a18L.getLsbD 31 := by
        rw [BitVec.getLsbD_xor, show (0x80000000#32 : W32).getLsbD 31 = true from rfl, Bool.xor_true]
      simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha18, h31] at h
      cases h1 : a18L.getLsbD 31 <;> cases h2 : a17.getLsbD 31 <;> cases h3 : a16L.getLsbD 31 <;> simp_all
    · intro i hi hdiff
      have h := congrArg (fun v => v.getLsbD i) hm
      have h80 : (0x80000000#32 : W32).getLsbD i = false := by
        have hm8 : (0x80000000#32 : W32) = 1#32 <<< 31 := by decide
        rw [hm8, bv32_one_shl_getLsbD 31 i (by omega)]
        have hne : i ≠ 31 := by omega
        simp [hne]
      have ha18 : a18R.getLsbD i = a18L.getLsbD i := by
        simp [a18R, BitVec.getLsbD_xor, h80]
      simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha18] at h
      cases h18 : a18L.getLsbD i <;> cases h17 : a17.getLsbD i <;>
      cases h16L : a16L.getLsbD i <;> cases h16R : a16R.getLsbD i <;> simp_all
  · rintro ⟨h17_16, hlow⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi31 : i = 31
    · subst hi31
      have ha18 : a18R.getLsbD 31 = !a18L.getLsbD 31 := by
        rw [BitVec.getLsbD_xor, show (0x80000000#32 : W32).getLsbD 31 = true from rfl, Bool.xor_true]
      simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha18, h31, h17_16]
      cases a18L.getLsbD 31 <;> cases a16L.getLsbD 31 <;> rfl
    · have hlt : i < 31 := by omega
      have h80 : (0x80000000#32 : W32).getLsbD i = false := by
        have hm8 : (0x80000000#32 : W32) = 1#32 <<< 31 := by decide
        rw [hm8, bv32_one_shl_getLsbD 31 i hi]; simp [hi31]
      have ha18 : a18R.getLsbD i = a18L.getLsbD i := by
        simp [a18R, BitVec.getLsbD_xor, h80]
      by_cases hdiff : a16R.getLsbD i = a16L.getLsbD i
      · simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha18, hdiff]
      · have h18_17 := hlow i hlt hdiff
        simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha18, h18_17]
        cases a17.getLsbD i <;> cases a16L.getLsbD i <;> cases a16R.getLsbD i <;> rfl

/-- **Theorem 2b (`e6w5_s21_negZ_and_posZ_dual_zc_soundness`)**:
    Verifies both `negZ` (`Z = -0x06020000#32 = 0xf9fe0000#32`) and `posZ` (`Z = +0x06020000#32`)
    dual-zc clause encodings in `build_pure12k_e6w_v5_s21.py` (`add_dual_zc_Z`):
    in BOTH basins, `(vL ^^^ (vL + Z)) ∈ {0x06020000#32, 0x0a020000#32}` and bit 31 is preserved! -/
theorem e6w5_s21_negZ_and_posZ_dual_zc_soundness (vL : W32) :
    ((vL.getLsbD 17 = true ∧
      (vL.getLsbD 25 = true → vL.getLsbD 26 = true) ∧
      (vL.getLsbD 25 = false → vL.getLsbD 27 = true)) →
      let vR := vL + 0xf9fe0000#32
      (vL ^^^ vR = 0x06020000#32 ∨ vL ^^^ vR = 0x0a020000#32) ∧
      vR.getLsbD 31 = vL.getLsbD 31) ∧
    ((vL.getLsbD 17 = false ∧
      (vL.getLsbD 25 = false → vL.getLsbD 26 = false) ∧
      (vL.getLsbD 25 = true → vL.getLsbD 27 = false)) →
      let vR := vL + 0x06020000#32
      (vL ^^^ vR = 0x06020000#32 ∨ vL ^^^ vR = 0x0a020000#32) ∧
      vR.getLsbD 31 = vL.getLsbD 31) := by
  have hm06 : (0x06020000#32 : W32) = onesMask [26, 25, 17] := by decide
  have hm0a : (0x0a020000#32 : W32) = onesMask [27, 25, 17] := by decide
  have hsub_06 : ∀ x : W32,
      (x ^^^ 0x06020000#32) - x =
        (if x.getLsbD 26 then -(1#32 <<< 26) else 1#32 <<< 26) +
        (if x.getLsbD 25 then -(1#32 <<< 25) else 1#32 <<< 25) +
        (if x.getLsbD 17 then -(1#32 <<< 17) else 1#32 <<< 17) := by
    intro x
    rw [hm06, xor_ones_sub_eq x [26, 25, 17] (by decide) (by decide)]
    simp [List.foldl_cons, BitVec.zero_add]
  have hsub_0a : ∀ x : W32,
      (x ^^^ 0x0a020000#32) - x =
        (if x.getLsbD 27 then -(1#32 <<< 27) else 1#32 <<< 27) +
        (if x.getLsbD 25 then -(1#32 <<< 25) else 1#32 <<< 25) +
        (if x.getLsbD 17 then -(1#32 <<< 17) else 1#32 <<< 17) := by
    intro x
    rw [hm0a, xor_ones_sub_eq x [27, 25, 17] (by decide) (by decide)]
    simp [List.foldl_cons, BitVec.zero_add]
  have hrecover : ∀ a b m : W32, (a ^^^ m) - a = b → a + b = a ^^^ m := by
    intro a b m h
    rw [← h, BitVec.add_comm, bv_sub_add_cancel]
  have hxor_cancel : ∀ a m : W32, a ^^^ (a ^^^ m) = m := by
    intro a m; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases m.getLsbD i <;> rfl
  constructor
  · rintro ⟨h17, h25_26, h25_27⟩
    cases h25 : vL.getLsbD 25
    · have h27 := h25_27 h25
      have hd : (vL ^^^ 0x0a020000#32) - vL = 0xf9fe0000#32 := by
        rw [hsub_0a, h27, h25, h17]; decide
      have hvR : vL + 0xf9fe0000#32 = vL ^^^ 0x0a020000#32 := hrecover vL 0xf9fe0000#32 0x0a020000#32 hd
      refine ⟨Or.inr (by rw [hvR, hxor_cancel]), ?_⟩
      rw [hvR, BitVec.getLsbD_xor, show (0x0a020000#32 : W32).getLsbD 31 = false from rfl, Bool.xor_false]
    · have h26 := h25_26 h25
      have hd : (vL ^^^ 0x06020000#32) - vL = 0xf9fe0000#32 := by
        rw [hsub_06, h26, h25, h17]; decide
      have hvR : vL + 0xf9fe0000#32 = vL ^^^ 0x06020000#32 := hrecover vL 0xf9fe0000#32 0x06020000#32 hd
      refine ⟨Or.inl (by rw [hvR, hxor_cancel]), ?_⟩
      rw [hvR, BitVec.getLsbD_xor, show (0x06020000#32 : W32).getLsbD 31 = false from rfl, Bool.xor_false]
  · rintro ⟨h17, h25_26, h25_27⟩
    cases h25 : vL.getLsbD 25
    · have h26 := h25_26 h25
      have hd : (vL ^^^ 0x06020000#32) - vL = 0x06020000#32 := by
        rw [hsub_06, h26, h25, h17]; decide
      have hvR : vL + 0x06020000#32 = vL ^^^ 0x06020000#32 := hrecover vL 0x06020000#32 0x06020000#32 hd
      refine ⟨Or.inl (by rw [hvR, hxor_cancel]), ?_⟩
      rw [hvR, BitVec.getLsbD_xor, show (0x06020000#32 : W32).getLsbD 31 = false from rfl, Bool.xor_false]
    · have h27 := h25_27 h25
      have hd : (vL ^^^ 0x0a020000#32) - vL = 0x06020000#32 := by
        rw [hsub_0a, h27, h25, h17]; decide
      have hvR : vL + 0x06020000#32 = vL ^^^ 0x0a020000#32 := hrecover vL 0x06020000#32 0x0a020000#32 hd
      refine ⟨Or.inr (by rw [hvR, hxor_cancel]), ?_⟩
      rw [hvR, BitVec.getLsbD_xor, show (0x0a020000#32 : W32).getLsbD 31 = false from rfl, Bool.xor_false]

/-- **Theorem 2c (`e6w5_s21_cnf_vars_exact_bridge`)**:
    Bridges the exact CNF auxiliary-variable equations in `build_pure12k_e6w_v5_s21.py` lines 311, 319, 326, 327
    (with free words `e19L, e19R, e20L, e20R, s0dL, s0dR, e18`) directly to unmodified 3-step `shaStep`
    closure for BOTH `negZ` (`Z = 0xf9fe0000#32`) and `posZ` (`Z = 0x06020000#32`). -/
theorem e6w5_s21_cnf_vars_exact_bridge
    (Z : W32)
    (a18L a17 a16L a15L a15R e18 e17L e17R e16L e16R e15L e15R : W32)
    (k19 w19 k20 w20 k21 w21 : W32)
    (e19L e19R e20L e20R s0dL s0dR : W32)
    (hs0d : s0dR - s0dL = S0 (a18L ^^^ 0x80000000#32) - S0 a18L)
    (he20_diff : e20R - e20L = Z)
    (he19L_match : e19L = (shaStep { a := a18L, b := a17, c := a16L, d := a15L, e := e18, f := e17L, g := e16L, h := e15L } k19 w19).e)
    (he20L_match : e20L = (shaStep (shaStep { a := a18L, b := a17, c := a16L, d := a15L, e := e18, f := e17L, g := e16L, h := e15L } k19 w19) k20 w20).e)
    (h_line326 : a15R + e19L + s0dL = a15L + e19R + s0dR)
    (h_line327 : e15R + ch e18 e17R e16R + s0dR = e15L + ch e18 e17L e16L + s0dL)
    (h_line319 : e16R + S1 e19R + ch e19R e18 e17R = e16L + S1 e19L + ch e19L e18 e17L)
    (h_line311 : e17R + S1 e20R + ch e20R e19R e18 = e17L + S1 e20L + ch e20L e19L e18)
    (hmaj19 : maj (a18L ^^^ 0x80000000#32) a17 (a16L + Z) - maj a18L a17 a16L = 0#32)
    (hmaj20 : (shaStep { a := a18L, b := a17, c := a16L, d := a15L, e := e18, f := e17L, g := e16L, h := e15L } k19 w19).a.getLsbD 31 = a17.getLsbD 31) :
    let a18R := a18L ^^^ 0x80000000#32
    let a16R := a16L + Z
    let s18L : ShaState := { a := a18L, b := a17, c := a16L, d := a15L, e := e18, f := e17L, g := e16L, h := e15L }
    let s18R : ShaState := { a := a18R, b := a17, c := a16R, d := a15R, e := e18, f := e17R, g := e16R, h := e15R }
    let s19L := shaStep s18L k19 w19
    let s19R := shaStep s18R k19 w19
    let s20L := shaStep s19L k20 w20
    let s20R := shaStep s19R k20 w20
    let s21L := shaStep s20L k21 w21
    let s21R := shaStep s20R k21 w21
    (s19R.e = e19R ∧ s20R.e = e20R) ∧
    (s19R.a - s19L.a = 0#32 ∧ s19R.e - s19L.e = e19R - e19L ∧
     s20R.a - s20L.a = 0#32 ∧ s20R.e - s20L.e = Z ∧
     s21R.e - s21L.e = 0#32 ∧
     (s21R.a - s21L.a = 0#32 ∨ s21R.a - s21L.a = 0x80000000#32)) := by
  intro a18R a16R s18L s18R s19L s19R s20L s20R s21L s21R
  have h19a : a15R - a15L = (e19R - e19L) + (S0 a18R - S0 a18L) := by
    rw [← hs0d]
    have h := congrArg (fun x => x - (a15L + e19L + s0dL)) h_line326
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add] at h ⊢
    have hl : a15R + e19L + s0dL + (-a15L + -e19L + -s0dL) =
        (a15R + -a15L) + ((e19L + -e19L) + (s0dL + -s0dL)) := by ac_rfl
    have hr : a15L + e19R + s0dR + (-a15L + -e19L + -s0dL) =
        (e19R + -e19L) + (s0dR + -s0dL) + (a15L + -a15L) := by ac_rfl
    rw [hl, hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self] at h
    simpa using h
  have h19b : (e15R - e15L) + (ch e18 e17R e16R - ch e18 e17L e16L) + (S0 a18R - S0 a18L) = 0#32 := by
    rw [← hs0d]
    have h := congrArg (fun x => x - (e15L + ch e18 e17L e16L + s0dL)) h_line327
    rw [BitVec.sub_self] at h
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add] at h ⊢
    have hl : e15R + ch e18 e17R e16R + s0dR + (-e15L + -ch e18 e17L e16L + -s0dL) =
        e15R + -e15L + (ch e18 e17R e16R + -ch e18 e17L e16L) + (s0dR + -s0dL) := by ac_rfl
    rw [← hl]; exact h
  have hs19e : s19R.e - s19L.e = e19R - e19L := by
    have hdiff : s19R.e - s19L.e = (a15R - a15L) + ((e15R - e15L) + (ch e18 e17R e16R - ch e18 e17L e16L)) := by
      dsimp only [s19R, s19L, shaStep, s18R, s18L]
      rw [bv_sub_add_sub, bv_add_sub_add_right, bv_add_sub_add_right, bv_sub_add_sub, bv_add_sub_add_right]
    have hc : (e15R - e15L) + (ch e18 e17R e16R - ch e18 e17L e16L) = -(S0 a18R - S0 a18L) := by
      have h := congrArg (· - (S0 a18R - S0 a18L)) h19b
      simpa only [bv_add_sub_cancel_right, BitVec.zero_sub] using h
    rw [hdiff, h19a, hc, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]
  have hs19L_eq : s19L.e = e19L := he19L_match.symm
  have hs19R_eq : s19R.e = e19R := by
    have h1 : s19R.e - s19L.e = e19R - e19L := hs19e
    rw [hs19L_eq] at h1
    have h2 := congrArg (· + e19L) h1
    simpa only [bv_sub_add_cancel] using h2
  have h20 : (e16R - e16L) + (S1 s19R.e - S1 s19L.e) + (ch s19R.e e18 e17R - ch s19L.e e18 e17L) = 0#32 := by
    rw [hs19R_eq, hs19L_eq]
    have h := congrArg (fun x => x - (e16L + S1 e19L + ch e19L e18 e17L)) h_line319
    rw [BitVec.sub_self] at h
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add] at h ⊢
    have hl : e16R + S1 e19R + ch e19R e18 e17R + (-e16L + -S1 e19L + -ch e19L e18 e17L) =
        e16R + -e16L + (S1 e19R + -S1 e19L) + (ch e19R e18 e17R + -ch e19L e18 e17L) := by ac_rfl
    rw [← hl]; exact h
  have hs20e : s20R.e - s20L.e = Z := by
    have hdiff : s20R.e - s20L.e = Z + ((e16R - e16L) + (S1 s19R.e - S1 s19L.e) + (ch s19R.e e18 e17R - ch s19L.e e18 e17L)) := by
      dsimp only [s20R, s20L, shaStep, s19R, s19L, s18R, s18L, a16R]
      have ha16 : a16L + Z - a16L = Z := bv_add_sub_cancel_left a16L Z
      rw [bv_sub_add_sub, ha16, bv_add_sub_add_right, bv_add_sub_add_right, bv_sub_add_sub, bv_sub_add_sub]
    rw [hdiff, h20, BitVec.add_zero]
  have hs20L_eq : s20L.e = e20L := he20L_match.symm
  have hs20R_eq : s20R.e = e20R := by
    have h1 : s20R.e - s20L.e = e20R - e20L := hs20e.trans he20_diff.symm
    rw [hs20L_eq] at h1
    have h2 := congrArg (· + e20L) h1
    simpa only [bv_sub_add_cancel] using h2
  have h21 : (e17R - e17L) + (S1 s20R.e - S1 s20L.e) + (ch s20R.e s19R.e e18 - ch s20L.e s19L.e e18) = 0#32 := by
    rw [hs20R_eq, hs20L_eq, hs19R_eq, hs19L_eq]
    have h := congrArg (fun x => x - (e17L + S1 e20L + ch e20L e19L e18)) h_line311
    rw [BitVec.sub_self] at h
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add] at h ⊢
    have hl : e17R + S1 e20R + ch e20R e19R e18 + (-e17L + -S1 e20L + -ch e20L e19L e18) =
        e17R + -e17L + (S1 e20R + -S1 e20L) + (ch e20R e19R e18 + -ch e20L e19L e18) := by ac_rfl
    rw [← hl]; exact h
  have hcl := (e6w5_s21_step19_21_exact_closure_iff Z (e19R - e19L)
    a18L a17 a16L a15L a15R e18 e17L e17R e16L e16R e15L e15R k19 w19 k20 w20 k21 w21).mp
    ⟨h19a, h19b, hmaj19, h20, hmaj20, h21⟩
  exact ⟨⟨hs19R_eq, hs20R_eq⟩, hcl.2⟩

/-- **Theorem 2d (`step18_ae_arbitrary_dA18_sign_law`)**:
    Exact Step-18 `ae` difference equation for ARBITRARY `dA18 : W32` (`s18R.a - s18L.a = dA18`):
      `a14R + maj a17 a16L a15L + dA18 = a14L + maj a17 a16R a15R`!
    Explains why `b = 31` (`dA18 = 0x80000000#32`, satisfying `dA18 = -dA18`) is sign-symmetric
    so `build_pure12k_e6w_v5_s21.py` line 191 (`a14R + majL = a14L + majR + dA18`) holds on `b = 31`,
    whereas on `b = 30` (`dA18 = ±0x40000000#32`), `-dA18 ≠ dA18`, so `dA18` MUST live on the LHS! -/
theorem step18_ae_arbitrary_dA18_sign_law
    (a17 a16L a16R a15L a15R a14L a14R : W32)
    (e17L e17R e16L e16R e15L e15R e14L e14R : W32)
    (k18 w18 dA18 : W32) :
    let s17L : ShaState := { a := a17, b := a16L, c := a15L, d := a14L, e := e17L, f := e16L, g := e15L, h := e14L }
    let s17R : ShaState := { a := a17, b := a16R, c := a15R, d := a14R, e := e17R, f := e16R, g := e15R, h := e14R }
    let s18L := shaStep s17L k18 w18
    let s18R := shaStep s17R k18 w18
    (s18R.e = s18L.e ∧ s18R.a - s18L.a = dA18) ↔
      ((a14R + e14R + S1 e17R + ch e17R e16R e15R =
        a14L + e14L + S1 e17L + ch e17L e16L e15L) ∧
       (a14R + maj a17 a16L a15L + dA18 = a14L + maj a17 a16R a15R)) := by
  dsimp only [shaStep]
  have hrearrange : ∀ d h s1 c k w : W32, d + (h + s1 + c + k + w) = (d + h + s1 + c) + (k + w) := by
    intro d h s1 c k w; ac_rfl
  have he_iff :
      a14R + (e14R + S1 e17R + ch e17R e16R e15R + k18 + w18) =
      a14L + (e14L + S1 e17L + ch e17L e16L e15L + k18 + w18) ↔
      a14R + e14R + S1 e17R + ch e17R e16R e15R =
      a14L + e14L + S1 e17L + ch e17L e16L e15L := by
    rw [hrearrange, hrearrange]
    exact ⟨bv_add_right_cancel, fun h => congrArg (· + (k18 + w18)) h⟩
  generalize ht1L : e14L + S1 e17L + ch e17L e16L e15L + k18 + w18 = t1L at he_iff ⊢
  generalize ht1R : e14R + S1 e17R + ch e17R e16R e15R + k18 + w18 = t1R at he_iff ⊢
  generalize hmL : maj a17 a16L a15L = mL
  generalize hmR : maj a17 a16R a15R = mR
  constructor
  · rintro ⟨he, ha⟩
    refine ⟨he_iff.mp he, ?_⟩
    have ht1 : t1R - t1L = a14L - a14R := by
      have h1 : (a14R + t1R) - (a14R + t1L) = (a14L + t1L) - (a14R + t1L) := by rw [he]
      rw [bv_add_sub_add_left, bv_add_sub_add_right] at h1
      exact h1
    rw [bv_sub_add_sub, ht1, bv_add_sub_add_left, ← bv_sub_add_sub] at ha
    have h1 := congrArg (· + (a14R + mL)) ha
    rw [bv_sub_add_cancel, BitVec.add_comm dA18 (a14R + mL)] at h1
    exact h1.symm
  · rintro ⟨hew, hae⟩
    have he : a14R + t1R = a14L + t1L := he_iff.mpr hew
    refine ⟨he, ?_⟩
    have ht1 : t1R - t1L = a14L - a14R := by
      have h1 : (a14R + t1R) - (a14R + t1L) = (a14L + t1L) - (a14R + t1L) := by rw [he]
      rw [bv_add_sub_add_left, bv_add_sub_add_right] at h1
      exact h1
    rw [bv_sub_add_sub, ht1, bv_add_sub_add_left, ← bv_sub_add_sub, ← hae]
    rw [BitVec.add_comm (a14R + mL) dA18, bv_add_sub_cancel_right]

theorem b31_vs_b30_dA18_sign_symmetry :
    ((0x80000000#32 : W32) = -(0x80000000#32)) ∧
    ((0x40000000#32 : W32) ≠ -(0x40000000#32)) ∧
    ((0xc0000000#32 : W32) ≠ -(0xc0000000#32)) := by
  decide

-- ============================================================================
-- SECTION 3: `hw(A10)<=1, hw(A11)<=1` Zero-Tail-Cost / Step >= 16 Independence
-- ============================================================================

/-- **Theorem 3a (`a10_a11_step14_step15_isolation`)**:
    In SHA-256 compression:
      - `A[10]` enters Step 14 ONLY additively via `E[14] = A[10] + T1_14` (leaving `A[14]` and
        all other Step-14 registers untouched), and vanishes from `s14` once `E[14]` is fixed.
      - `A[11]` enters Step 15 ONLY additively via `E[15] = A[11] + T1_15` (leaving `A[15]` and
        all other Step-15 registers untouched), and vanishes from `s15` once `E[15]` is fixed. -/
theorem a10_a11_step14_step15_isolation
    (a13 a12 a11 a11' a10 a10' e13 e12 e11 e10 k14 w14 k15 w15 : W32) :
    let s13  : ShaState := { a := a13, b := a12, c := a11,  d := a10,  e := e13, f := e12, g := e11, h := e10 }
    let s13' : ShaState := { a := a13, b := a12, c := a11,  d := a10', e := e13, f := e12, g := e11, h := e10 }
    let s14  := shaStep s13  k14 w14
    let s14' := shaStep s13' k14 w14
    (s14'.a = s14.a ∧ s14'.b = s14.b ∧ s14'.c = s14.c ∧ s14'.d = s14.d ∧
     s14'.f = s14.f ∧ s14'.g = s14.g ∧ s14'.h = s14.h ∧
     s14'.e - s14.e = a10' - a10) ∧
    (∀ a14 e14 : W32,
      let t14  : ShaState := { a := a14, b := a13, c := a12, d := a11,  e := e14, f := e13, g := e12, h := e11 }
      let t14' : ShaState := { a := a14, b := a13, c := a12, d := a11', e := e14, f := e13, g := e12, h := e11 }
      let s15  := shaStep t14  k15 w15
      let s15' := shaStep t14' k15 w15
      s15'.a = s15.a ∧ s15'.b = s15.b ∧ s15'.c = s15.c ∧ s15'.d = s15.d ∧
      s15'.f = s15.f ∧ s15'.g = s15.g ∧ s15'.h = s15.h ∧
      s15'.e - s15.e = a11' - a11) := by
  dsimp only [shaStep]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · generalize e10 + S1 e13 + ch e13 e12 e11 + k14 + w14 = t1
    rw [bv_add_sub_add_right]
  · intro a14 e14
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    generalize e11 + S1 e14 + ch e14 e13 e12 + k15 + w15 = t1
    rw [bv_add_sub_add_right]

/-- **Theorem 3b (`step14_a10_a11_w14_exact_cancellation`)**:
    Starting from REAL Step-13 SHA-256 states `s13` and `s13'` parameterized by `(a10, a11, a11')`
    (with `Δ = maj a13 a12 a11' - maj a13 a12 a11`, `a10' = a10 + Δ`, and compensating
    `w14' = w14 - Δ`), running `shaStep` at Step 14 produces identical `a, b, c, e, f, g, h`
    registers (`s14'.a = s14.a ∧ s14'.e = s14.e`) while isolating the remaining perturbation in
    `s14'.d = a11'`. Non-vacuity (genuine `a10' ≠ a10`, `a11' ≠ a11`, `w14' ≠ w14`) is established
    separately by `step14_a10_a11_w14_exact_cancellation_nontrivial_witness`. -/
theorem step14_a10_a11_w14_exact_cancellation
    (a13 a12 a11 a11' a10 e13 e12 e11 e10 k14 w14 : W32) :
    let Δ    : W32 := maj a13 a12 a11' - maj a13 a12 a11
    let s13  : ShaState := { a := a13, b := a12, c := a11,  d := a10,     e := e13, f := e12, g := e11, h := e10 }
    let s13' : ShaState := { a := a13, b := a12, c := a11', d := a10 + Δ, e := e13, f := e12, g := e11, h := e10 }
    let s14  := shaStep s13  k14 w14
    let s14' := shaStep s13' k14 (w14 - Δ)
    s14'.a = s14.a ∧ s14'.b = s14.b ∧ s14'.c = s14.c ∧ s14'.d = a11' ∧
    s14'.e = s14.e ∧ s14'.f = s14.f ∧ s14'.g = s14.g ∧ s14'.h = s14.h := by
  dsimp only [shaStep]
  have bv32_add_neg : ∀ x : W32, x + -x = 0#32 := fun x => by
    rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
  have bv32_neg_sub : ∀ a b : W32, -(a - b) = b + -a := fun a b => by
    have hl : -(a - b) + (a - b) = 0#32 := by rw [BitVec.add_comm]; exact bv32_add_neg _
    have hr : (b + -a) + (a - b) = 0#32 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc b (-a), ← BitVec.add_assoc (-a) a,
          BitVec.add_comm (-a) a, bv32_add_neg, BitVec.zero_add, bv32_add_neg]
    have heq : -(a - b) + (a - b) + -(a - b) = (b + -a) + (a - b) + -(a - b) := by rw [hl, hr]
    rw [BitVec.add_assoc, bv32_add_neg, BitVec.add_zero, BitVec.add_assoc, bv32_add_neg, BitVec.add_zero] at heq
    exact heq
  refine ⟨?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  · generalize e10 + S1 e13 + ch e13 e12 e11 + k14 = base
    generalize S0 a13 = s0a
    generalize maj a13 a12 a11 = m1
    generalize maj a13 a12 a11' = m2
    have hsub : w14 - (m2 - m1) + m2 = w14 + m1 := by
      rw [BitVec.sub_eq_add_neg, bv32_neg_sub, BitVec.add_assoc, BitVec.add_assoc,
          BitVec.add_comm (-m2) m2, bv32_add_neg, BitVec.add_zero]
    rw [BitVec.add_assoc base, BitVec.add_assoc base]
    congr 1
    rw [BitVec.add_comm s0a m2, BitVec.add_comm s0a m1,
        ← BitVec.add_assoc, ← BitVec.add_assoc, hsub]
  · generalize e10 + S1 e13 + ch e13 e12 e11 + k14 = base
    generalize maj a13 a12 a11' - maj a13 a12 a11 = d
    have hsub : d + (w14 - d) = w14 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_comm d, BitVec.add_assoc,
          BitVec.add_comm (-d) d, bv32_add_neg, BitVec.add_zero]
    rw [BitVec.add_assoc a10, ← BitVec.add_assoc d base, BitVec.add_comm d base,
        BitVec.add_assoc base d, hsub]

theorem step14_a10_a11_w14_exact_cancellation_nontrivial_witness :
    let a13 : W32 := 1#32; let a12 : W32 := 0#32
    let a11 : W32 := 0#32; let a11' : W32 := 1#32
    let a10 : W32 := 0#32; let Δ := maj a13 a12 a11' - maj a13 a12 a11
    let w14 : W32 := 0x12345678#32; let k14 : W32 := 0x9bdc06a7#32 -- K[14] (0-indexed FIPS-180-4)
    let s13  : ShaState := { a := a13, b := a12, c := a11,  d := a10,     e := 0#32, f := 0#32, g := 0#32, h := 0#32 }
    let s13' : ShaState := { a := a13, b := a12, c := a11', d := a10 + Δ, e := 0#32, f := 0#32, g := 0#32, h := 0#32 }
    let s14  := shaStep s13  k14 w14
    let s14' := shaStep s13' k14 (w14 - Δ)
    (a10 + Δ ≠ a10) ∧ (a11' ≠ a11) ∧ (w14 - Δ ≠ w14) ∧
    s14'.a = s14.a ∧ s14'.e = s14.e ∧ s14'.d ≠ s14.d := by
  decide

/-- **Theorem 3c (`steps_ge_16_markov_boundary_eviction`)**:
    (1) **Register eviction (`s13 -> s15`)**: After two real `shaStep` rounds (Steps 14 and 15),
    registers `c, d, g, h` of `s15` are identically `(a13, a12, e13, e12)`, structurally evicting
    `a10` and `a11` from the shift history.
    (2) **Markov boundary determinism (`t >= 16`)**: Whenever two pairs of real Step-13 -> Step-15
    executions arrive at identical Step-15 boundary states (`s15L' = s15L`, `s15R' = s15R`), ALL
    Step `>= 16` states and left/right modular and XOR differences under `shaRun` are identical.
    (Scope note: this is strictly a deterministic Markov-boundary theorem given equal full Step-15
    states — note that fixing `s15L' = s15L` with shared `(k14, k15)` algebraically pins `s13L'.c`
    and `s13L'.d` equal on its own via step invertibility; actual `A10/A11` freedom is witnessed
    by `step14_a10_a11_w14_exact_cancellation` where `W14`/`W15` absorbs the shift before Step 16.) -/
theorem steps_ge_16_markov_boundary_eviction
    (s13L s13L' s13R s13R' : ShaState)
    (k14 k15 w14L w14L' w15L w15L' w14R w14R' w15R w15R' : W32)
    (kw_tailL kw_tailR : List (W32 × W32)) :
    let s15L  := shaStep (shaStep s13L  k14 w14L)  k15 w15L
    let s15L' := shaStep (shaStep s13L' k14 w14L') k15 w15L'
    let s15R  := shaStep (shaStep s13R  k14 w14R)  k15 w15R
    let s15R' := shaStep (shaStep s13R' k14 w14R') k15 w15R'
    (s15L.c = s13L.a ∧ s15L.d = s13L.b ∧ s15L.g = s13L.e ∧ s15L.h = s13L.f) ∧
    (s15L' = s15L → s15R' = s15R →
      let outL  := shaRun s15L  kw_tailL
      let outL' := shaRun s15L' kw_tailL
      let outR  := shaRun s15R  kw_tailR
      let outR' := shaRun s15R' kw_tailR
      outL' = outL ∧ outR' = outR ∧
      (outR'.a - outL'.a = outR.a - outL.a) ∧
      (outR'.e - outL'.e = outR.e - outL.e) ∧
      (outR'.a ^^^ outL'.a = outR.a ^^^ outL.a) ∧
      (outR'.e ^^^ outL'.e = outR.e ^^^ outL.e)) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro hL hR
  dsimp only
  rw [hL, hR]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Axiom Verification (MUST show ONLY standard Lean axioms!)
-- ============================================================================

#print axioms nafWeight32_le_popcount32
#print axioms b30_s1_wrap_around_support_and_b31_contrast
#print axioms b30_dual_zc_s1_support_universal
#print axioms b30_k30_naf6_minimum_weight_6_and_mandatory_bit0
#print axioms b30_k30_naf6_and_b31_naf5_concrete_witnesses
#print axioms e6w5_s21_step19_21_exact_closure_iff
#print axioms e6w5_s21_dmaj19_zero_iff_bits
#print axioms e6w5_s21_negZ_and_posZ_dual_zc_soundness
#print axioms e6w5_s21_cnf_vars_exact_bridge
#print axioms step18_ae_arbitrary_dA18_sign_law
#print axioms b31_vs_b30_dA18_sign_symmetry
#print axioms a10_a11_step14_step15_isolation
#print axioms step14_a10_a11_w14_exact_cancellation
#print axioms step14_a10_a11_w14_exact_cancellation_nontrivial_witness
#print axioms steps_ge_16_markov_boundary_eviction

end Wild16S21K30NAF6
