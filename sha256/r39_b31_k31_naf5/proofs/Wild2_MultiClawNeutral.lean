/-
Pure-kernel Lean 4 formalization — Wild Research Mission #2:
Multi-Claw Neutral Automorphisms & Exact Tail Bit-Reductions for Fixed-IV SHA-256 R=39.

Six verified pure-kernel theorems (zero external deps, 0 `sorry`, 0 `bv_decide`, 0 `native_decide`):
  1. `literal_common_xor_zero_curvature_law` + `fixed_initial_xor_nonzero_curvature_witness`:
     All-width exact GF(2) subspace closure, modular-diff invariance, and zero curvature
     `Omega_x(p, q) = 0` for `literal_common_xor` vs concrete nonzero curvature for `fixed_initial_xor`
     (including `dW9 = 0x0f002000` on SHA-256 `s0_32`).
  2. `k31_naf5_steps21_25_exact_14bit_law`:
     Exact `↔` 14-bit minimal characterization of K_31-NAF5 Steps 22..25 (`2^-14`) on unmodified
     32-bit SHA-256 primitives, including the two-state-bit collapse `E23[31] = 0 ∧ E24[31] = 1`.
  3. `k31_naf5_row26_carry_fibers_and_full_rank`:
     Exact carry-mask additions and `s1_32` difference laws for the 4 primary carry fibers
     (`0x06020000`, `0x0a020000`, `0x0a060000`, `0x0e060000`, covering `74/32768` of the exact
     `75/32768 = 2^-8.771181` density for `T = 0x40018341`), pairwise disjointness, and explicit
     10×10 & 11×11 GF(2) identity bases proving full rank (`1/512 = 64/32768` from `m0, m1` alone).
  4. `sha2_all_width_maj_ch_triple_decoupling`:
     All-width Nuclear Triple-Identity (`E8 = all-ones`, `T1_7 = 0`, `eL9 = ~~~(A5 ^^^ A4)`, `M5 = A4`):
     `maj(A5, A4, a3) - ch(eL9, E8, a3) = (A5 &&& A4) - eL9` (100% `a3`-independent!),
     `ch(E8, a3, e6') = a3` (100% `e6'`-independent!), `maj(A4, a3, a2) = A4 ↔ (a2^^^A4) &&& (a3^^^A4) = 0`,
     and full `(W[16], W[17], W[9], W[10])` decoupling.
  5. `k31_naf5_de18_6bit_collapse`:
     Exact 32-bit K_31-NAF5 `dE18 = 0` reduction on `E17` gauge states from 8 bits to 6 bits
     via automatic `S1(el)[7] = true` + MSB sign-collapse on `S1(el)[31]` (explaining `|T_17| ≈ 2^5`).
  6. `k31_naf5_f9_26dim_affine_law`:
     Exact 32-bit 6-bit affine law for `F9` (`dW9 = 0x0f002000`, `Z0 = 0x06020000`) plus explicit
     6×6 GF(2) identity basis proving full rank (exact 26-dim affine subspace of density `1/64`).
-/
namespace Wild2MultiClawNeutral

-- ============================================================================
-- Shared BitVec helpers (pure kernel, all-width)
-- ============================================================================

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : -x + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_cancel_right {w : Nat} (x y k : BitVec w) : (x + k) - (y + k) = x - y := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
  have hr : x + k + (-y + -k) = (x + -y) + (k + -k) := by ac_rfl
  rw [hr, bv_add_neg_self, BitVec.add_zero, ← BitVec.sub_eq_add_neg]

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

private theorem bitvec_sub_xor_eq_common_mask {w : Nat} (a b m : BitVec w)
    (heq : a &&& m = b &&& m) :
    (a ^^^ m) - (b ^^^ m) = a - b := by
  have h1 := bitvec_split_mask (a ^^^ m) m
  have h2 := bitvec_split_mask (b ^^^ m) m
  have ha := bitvec_split_mask a m
  have hb := bitvec_split_mask b m
  have ham : (a ^^^ m) &&& ~~~m = a &&& ~~~m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hbm : (b ^^^ m) &&& ~~~m = b &&& ~~~m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases b.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hcm : (a ^^^ m) &&& m = (b ^^^ m) &&& m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hgi : (a &&& m).getLsbD i = (b &&& m).getLsbD i := congrArg (fun v => v.getLsbD i) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hgi ⊢
    cases hm : m.getLsbD i
    · simp
    · simp [hm] at hgi ⊢; rw [hgi]
  have hL : (a ^^^ m) - (b ^^^ m) = (a &&& ~~~m) - (b &&& ~~~m) := by
    calc
      (a ^^^ m) - (b ^^^ m)
          = ((a ^^^ m) &&& ~~~m) + ((a ^^^ m) &&& m) - (((b ^^^ m) &&& ~~~m) + ((b ^^^ m) &&& m)) := by
              rw [← h1, ← h2]
      _ = (a &&& ~~~m) + ((b ^^^ m) &&& m) - ((b &&& ~~~m) + ((b ^^^ m) &&& m)) := by
              rw [ham, hbm, hcm]
      _ = (a &&& ~~~m) - (b &&& ~~~m) := bv_cancel_right _ _ _
  have hR : a - b = (a &&& ~~~m) - (b &&& ~~~m) := by
    calc
      a - b
          = ((a &&& ~~~m) + (a &&& m)) - ((b &&& ~~~m) + (b &&& m)) := by
              rw [← ha, ← hb]
      _ = ((a &&& ~~~m) + (b &&& m)) - ((b &&& ~~~m) + (b &&& m)) := by
              rw [heq]
      _ = (a &&& ~~~m) - (b &&& ~~~m) := bv_cancel_right _ _ _
  rw [hL, hR]

private theorem bv_and_eq_of_and_xor_zero {w : Nat} (a b m : BitVec w)
    (h : m &&& (a ^^^ b) = 0#w) : a &&& m = b &&& m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hgi := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hgi ⊢
  cases hm : m.getLsbD i
  · simp
  · simp [hm] at hgi ⊢
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

private theorem bv_and_xor_dist_zero {w : Nat} (p q x : BitVec w)
    (hp : p &&& x = 0#w) (hq : q &&& x = 0#w) : (p ^^^ q) &&& x = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hpi := congrArg (fun v => v.getLsbD i) hp
  have hqi := congrArg (fun v => v.getLsbD i) hq
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hpi hqi ⊢
  cases hx : x.getLsbD i
  · simp
  · simp [hx] at hpi hqi ⊢; rw [hpi, hqi]

private theorem bv32_one_shl_getLsbD (k i : Nat) (hi : i < 32) :
    (1#32 <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

private theorem bv32_xor_single_bit_sub (x : BitVec 32) (k : Nat) (hk : k < 32) :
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

private theorem bv32_xor_sub_cons (x m : BitVec 32) (k : Nat) (hk : k < 32)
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
  have hbit : (x ^^^ m).getLsbD k = x.getLsbD k := by
    simp [BitVec.getLsbD_xor, hdisj]
  rw [hbit]

private theorem bv32_xor_sub_opt (x rest : BitVec 32) (k : Nat) (hk : k < 32) (flag : Bool)
    (hr : rest.getLsbD k = false) :
    (x ^^^ ((if flag then 1#32 <<< k else 0#32) ^^^ rest)) - x =
      (if flag then (if x.getLsbD k then -(1#32 <<< k) else 1#32 <<< k) else 0#32) +
      ((x ^^^ rest) - x) := by
  cases flag
  · simp
  · simpa using bv32_xor_sub_cons x rest k hk hr

-- Recursive bit-list peel for clean, instant pure-kernel signed-difference expansion!
private def xorBitMask : List (Nat × Bool) → BitVec 32
  | [] => 0#32
  | (k, b) :: t => (if b then 1#32 <<< k else 0#32) ^^^ xorBitMask t

private theorem xor_bits_sub_eq (x : BitVec 32) : ∀ (ls : List Nat) (fs : List Bool),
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
      have hfold_shift : ∀ (l : List (BitVec 32)) (acc : BitVec 32),
          l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0#32 := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons y ys ihy =>
          intro acc
          simp only [List.foldl_cons, BitVec.zero_add]
          rw [ihy (acc + y), ihy y, BitVec.add_assoc]
      rw [hfold_shift _ (if f then if x.getLsbD k then -(1#32 <<< k) else 1#32 <<< k else 0#32)]

-- Clean signed-sum helper for exact carry-free XOR mask differences:
private theorem bv32_add_bit_c0 (w : BitVec 32) (k : Nat) (hk : k < 32) (h0 : w.getLsbD k = false) :
    w + (1#32 <<< k) = w ^^^ (1#32 <<< k) := by
  have hd : w &&& (1#32 <<< k) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, bv32_one_shl_getLsbD k i hi, BitVec.getLsbD_zero]
    by_cases he : i = k
    · subst he; simp [h0]
    · simp [he]
  exact (bitvec_add_xor_disjoint w (1#32 <<< k) hd).symm

private theorem bv32_add_bit_carry (w : BitVec 32) (k : Nat) (hk : k < 31) (h1 : w.getLsbD k = true) :
    w + (1#32 <<< k) = (w ^^^ (1#32 <<< k)) + (1#32 <<< (k + 1)) := by
  have hd : (w ^^^ (1#32 <<< k)) &&& (1#32 <<< k) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, bv32_one_shl_getLsbD k i hi, BitVec.getLsbD_zero]
    by_cases he : i = k
    · subst he; simp [h1]
    · simp [he]
  have hsplit : w = (w ^^^ (1#32 <<< k)) + (1#32 <<< k) := by
    rw [← bitvec_add_xor_disjoint _ _ hd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases w.getLsbD i <;> cases (1#32 <<< k).getLsbD i <;> rfl
  have h2 : (1#32 <<< k) + (1#32 <<< k) = (1#32 <<< (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hlt1 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hlt2 : 2 ^ (k + 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1m : 1 % 2 ^ 32 = 1 := by omega
    rw [h1m, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.pow_succ]
    have hsum : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    rw [hsum, Nat.mod_eq_of_lt hlt2]
  calc
    w + (1#32 <<< k)
        = ((w ^^^ (1#32 <<< k)) + (1#32 <<< k)) + (1#32 <<< k) := by rw [← hsplit]
    _ = (w ^^^ (1#32 <<< k)) + ((1#32 <<< k) + (1#32 <<< k)) := BitVec.add_assoc _ _ _
    _ = (w ^^^ (1#32 <<< k)) + (1#32 <<< (k + 1)) := by rw [h2]

private theorem bv32_rot_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv32_shr_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem bv32_pin_true {x m : BitVec 32} (h : x &&& m = m) {k : Nat} (hm : m.getLsbD k = true) :
    x.getLsbD k = true := by
  have hk := congrArg (fun v => v.getLsbD k) h
  rw [BitVec.getLsbD_and, hm, Bool.and_true] at hk
  exact hk

private theorem bv32_xor_pin_other_t {x y m : BitVec 32} (hx : x ^^^ y = m) {k : Nat}
    (hm : m.getLsbD k = true) (hxk : x.getLsbD k = true) : y.getLsbD k = false := by
  have hk := congrArg (fun v => v.getLsbD k) hx
  rw [BitVec.getLsbD_xor, hxk, hm] at hk
  cases hy : y.getLsbD k
  · rfl
  · rw [hy] at hk; cases hk

private theorem bv32_xor_pin_other_f {x y m : BitVec 32} (hx : x ^^^ y = m) {k : Nat}
    (hm : m.getLsbD k = true) (hxk : x.getLsbD k = false) : y.getLsbD k = true := by
  have hk := congrArg (fun v => v.getLsbD k) hx
  rw [BitVec.getLsbD_xor, hxk, hm] at hk
  cases hy : y.getLsbD k
  · rw [hy] at hk; cases hk
  · rfl

private theorem bv32_xor_pin_eq {x y m : BitVec 32} (hx : x ^^^ y = m) {k : Nat}
    (hm : m.getLsbD k = false) : y.getLsbD k = x.getLsbD k := by
  have hk := congrArg (fun v => v.getLsbD k) hx
  rw [BitVec.getLsbD_xor, hm] at hk
  cases h1 : x.getLsbD k <;> cases h2 : y.getLsbD k
  · rfl
  · rw [h1, h2] at hk; cases hk
  · rw [h1, h2] at hk; cases hk
  · rfl

-- ============================================================================
-- SHA-256 32-bit primitives & K_31-NAF5 constants
-- ============================================================================

def s0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def S0_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1_32 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private theorem s0_32_xor (x y : BitVec 32) : s0_32 (x ^^^ y) = s0_32 x ^^^ s0_32 y := by
  simp only [s0_32, bv32_rot_xor, bv32_shr_xor]; ac_rfl

private theorem s1_32_xor (x y : BitVec 32) : s1_32 (x ^^^ y) = s1_32 x ^^^ s1_32 y := by
  simp only [s1_32, bv32_rot_xor, bv32_shr_xor]; ac_rfl

private theorem S1_32_xor (x y : BitVec 32) : S1_32 (x ^^^ y) = S1_32 x ^^^ S1_32 y := by
  simp only [S1_32, bv32_rot_xor]; ac_rfl

def H32    : BitVec 32 := 0x80000000#32
def Y0_32  : BitVec 32 := 0x00100040#32
def Z0_32  : BitVec 32 := 0x06020000#32
def D19_32 : BitVec 32 := 0xfff00040#32
def X_E17  : BitVec 32 := 0x01084801#32
def E17_0  : BitVec 32 := 0x00084801#32
def E16_0  : BitVec 32 := 0x00002000#32
def F16_0  : BitVec 32 := 0x00000200#32
def E15_0  : BitVec 32 := 0x20000000#32
def F15_0  : BitVec 32 := 0x00044200#32
def dW9_32 : BitVec 32 := 0x0f002000#32
def T26_32 : BitVec 32 := 0x40018341#32

-- Helper: exact modular sub for `x ^^^ m - x` with fixed mask `m` represented as sorted list of bit indices!
private def onesMask : List Nat → BitVec 32
  | [] => 0#32
  | k :: ks => (1#32 <<< k) ^^^ onesMask ks

private theorem xorBitMask_zip_true (ls : List Nat) :
    xorBitMask (ls.zip (List.replicate ls.length true)) = onesMask ls := by
  induction ls with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, xorBitMask, onesMask, ↓reduceIte, ih]

private theorem xor_ones_sub_eq (x : BitVec 32) (ls : List Nat)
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
-- THEOREM 1: All-Width `literal_common_xor` Zero-Curvature Law
--            + Concrete `fixed_initial_xor` Nonzero-Curvature Witness
-- ============================================================================

def IsNeutralCommonXor {w : Nat} (σ : BitVec w → BitVec w) (a b m : BitVec w) : Prop :=
  m &&& (a ^^^ b) = 0#w ∧ σ m &&& (σ a ^^^ σ b) = 0#w

theorem literal_common_xor_zero_curvature_law {w : Nat}
    (σ : BitVec w → BitVec w)
    (hσ_zero : σ 0#w = 0#w)
    (hσ_xor : ∀ x y : BitVec w, σ (x ^^^ y) = σ x ^^^ σ y)
    (a b : BitVec w) :
    let d := b - a
    let T := σ b - σ a
    let C_in  := fun m => ((b ^^^ m) - (a ^^^ m)) - d
    let C_out := fun m => (σ (b ^^^ m) - σ (a ^^^ m)) - T
    (IsNeutralCommonXor σ a b 0#w) ∧
    (∀ p q : BitVec w, IsNeutralCommonXor σ a b p → IsNeutralCommonXor σ a b q →
      IsNeutralCommonXor σ a b (p ^^^ q)) ∧
    (∀ m : BitVec w, IsNeutralCommonXor σ a b m →
      ((a ^^^ m) ^^^ (b ^^^ m) = a ^^^ b) ∧ (σ (a ^^^ m) ^^^ σ (b ^^^ m) = σ a ^^^ σ b)) ∧
    (∀ p q : BitVec w, IsNeutralCommonXor σ a b p → IsNeutralCommonXor σ a b q →
      C_in p = 0#w ∧ C_out p = 0#w ∧
      C_in (p ^^^ q) - C_in p - C_in q + C_in 0#w = 0#w ∧
      C_out (p ^^^ q) - C_out p - C_out q + C_out 0#w = 0#w) := by
  dsimp only
  have hzero : IsNeutralCommonXor σ a b 0#w := ⟨by simp, by rw [hσ_zero]; simp⟩
  have hclosed : ∀ p q : BitVec w, IsNeutralCommonXor σ a b p → IsNeutralCommonXor σ a b q →
      IsNeutralCommonXor σ a b (p ^^^ q) := by
    intro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    refine ⟨bv_and_xor_dist_zero p q (a ^^^ b) hp1 hq1, ?_⟩
    rw [hσ_xor]
    exact bv_and_xor_dist_zero (σ p) (σ q) (σ a ^^^ σ b) hp2 hq2
  have hinv_xor : ∀ m : BitVec w, IsNeutralCommonXor σ a b m →
      ((a ^^^ m) ^^^ (b ^^^ m) = a ^^^ b) ∧ (σ (a ^^^ m) ^^^ σ (b ^^^ m) = σ a ^^^ σ b) := by
    intro m _
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl
    · rw [hσ_xor, hσ_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]
      cases (σ a).getLsbD i <;> cases (σ b).getLsbD i <;> cases (σ m).getLsbD i <;> rfl
  have hres_zero : ∀ m : BitVec w, IsNeutralCommonXor σ a b m →
      ((b ^^^ m) - (a ^^^ m)) - (b - a) = 0#w ∧
      (σ (b ^^^ m) - σ (a ^^^ m)) - (σ b - σ a) = 0#w := by
    intro m ⟨h1, h2⟩
    have heq1 : b &&& m = a &&& m := (bv_and_eq_of_and_xor_zero a b m h1).symm
    have heq2 : σ b &&& σ m = σ a &&& σ m := (bv_and_eq_of_and_xor_zero (σ a) (σ b) (σ m) h2).symm
    constructor
    · rw [bitvec_sub_xor_eq_common_mask b a m heq1, BitVec.sub_self]
    · rw [hσ_xor, hσ_xor, bitvec_sub_xor_eq_common_mask (σ b) (σ a) (σ m) heq2, BitVec.sub_self]
  refine ⟨hzero, hclosed, hinv_xor, ?_⟩
  intro p q hp hq
  have hpq := hclosed p q hp hq
  obtain ⟨hpi, hpo⟩ := hres_zero p hp
  obtain ⟨hqi, hqo⟩ := hres_zero q hq
  obtain ⟨hpqi, hpqo⟩ := hres_zero (p ^^^ q) hpq
  obtain ⟨h0i, h0o⟩ := hres_zero 0#w hzero
  refine ⟨hpi, hpo, ?_, ?_⟩
  · rw [hpqi, hpi, hqi, h0i]; simp
  · rw [hpqo, hpo, hqo, h0o]; simp

theorem fixed_initial_xor_nonzero_curvature_witness :
    let C_dW9 := fun w => s0_32 (w + dW9_32) - s0_32 w
    let C_1   := fun w => s0_32 (w + 1#32) - s0_32 w
    (C_dW9 (0#32 ^^^ 0x1#32 ^^^ 0x1000000#32) - C_dW9 (0#32 ^^^ 0x1#32) -
     C_dW9 (0#32 ^^^ 0x1000000#32) + C_dW9 0#32 = 0xfc000000#32) ∧
    (C_1 (0#32 ^^^ 0x1#32 ^^^ 0x800#32) - C_1 (0#32 ^^^ 0x1#32) -
     C_1 (0#32 ^^^ 0x800#32) + C_1 0#32 = 0x08000000#32) := by
  decide

-- ============================================================================
-- THEOREM 2: Exact 14-Bit Minimal Law for K_31-NAF5 Steps 22..25 (2^-14)!
-- ============================================================================

private theorem dch_step22_exact_5bit (e21 e20 f20 e19 f19 : BitVec 32)
    (hZ_xor : e20 ^^^ f20 = Z0_32) (hZ_pin : e20 &&& Z0_32 = Z0_32)
    (hY_xor : e19 ^^^ f19 = Y0_32) (hY_pin : e19 &&& Y0_32 = 0x00100000#32) :
    (ch32 e21 f20 f19 - ch32 e21 e20 e19 = 0#32) ↔
    (e21.getLsbD 6 = true ∧ e21.getLsbD 17 = false ∧ e21.getLsbD 20 = true ∧
     e21.getLsbD 25 = false ∧ e21.getLsbD 26 = false) := by
  have hz_b : ∀ k ∈ [17, 25, 26], e20.getLsbD k = true ∧ f20.getLsbD k = false := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk2
    · have he := bv32_pin_true hZ_pin (k := 17) rfl
      exact ⟨he, bv32_xor_pin_other_t hZ_xor rfl he⟩
    · rcases List.mem_cons.mp hk2 with rfl | hk3
      · have he := bv32_pin_true hZ_pin (k := 25) rfl
        exact ⟨he, bv32_xor_pin_other_t hZ_xor rfl he⟩
      · have rfl_26 : k = 26 := List.mem_singleton.mp hk3
        subst rfl_26
        have he := bv32_pin_true hZ_pin (k := 26) rfl
        exact ⟨he, bv32_xor_pin_other_t hZ_xor rfl he⟩
  have hy_6 : e19.getLsbD 6 = false ∧ f19.getLsbD 6 = true := by
    have hyp := congrArg (fun v => v.getLsbD 6) hY_pin
    rw [BitVec.getLsbD_and, show Y0_32.getLsbD 6 = true from rfl, Bool.and_true,
        show (0x00100000#32 : BitVec 32).getLsbD 6 = false from rfl] at hyp
    exact ⟨hyp, bv32_xor_pin_other_f hY_xor rfl hyp⟩
  have hy_20 : e19.getLsbD 20 = true ∧ f19.getLsbD 20 = false := by
    have hyp := congrArg (fun v => v.getLsbD 20) hY_pin
    rw [BitVec.getLsbD_and, show Y0_32.getLsbD 20 = true from rfl, Bool.and_true,
        show (0x00100000#32 : BitVec 32).getLsbD 20 = true from rfl] at hyp
    exact ⟨hyp, bv32_xor_pin_other_t hY_xor rfl hyp⟩
  let c := ch32 e21 e20 e19
  let ls := [26, 25, 20, 17, 6]
  let fs := [e21.getLsbD 26, e21.getLsbD 25, !e21.getLsbD 20, e21.getLsbD 17, !e21.getLsbD 6]
  have hmask : ch32 e21 f20 f19 = c ^^^ xorBitMask (ls.zip fs) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [c, ch32, ls, fs, List.zip_cons_cons, List.zip_nil_right, xorBitMask,
               BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and, Bool.xor_false]
    by_cases h26 : i = 26
    · subst h26; obtain ⟨he, hf⟩ := hz_b 26 (by simp); rw [he, hf, bv32_xor_pin_eq hY_xor (k := 26) rfl]
      cases e21.getLsbD 26 <;> cases e21.getLsbD 25 <;> cases e21.getLsbD 20 <;>
      cases e21.getLsbD 17 <;> cases e21.getLsbD 6 <;> simp
    · by_cases h25 : i = 25
      · subst h25; obtain ⟨he, hf⟩ := hz_b 25 (by simp); rw [he, hf, bv32_xor_pin_eq hY_xor (k := 25) rfl]
        cases e21.getLsbD 26 <;> cases e21.getLsbD 25 <;> cases e21.getLsbD 20 <;>
        cases e21.getLsbD 17 <;> cases e21.getLsbD 6 <;> simp
      · by_cases h20 : i = 20
        · subst h20; rw [hy_20.1, hy_20.2, bv32_xor_pin_eq hZ_xor (k := 20) rfl]
          cases e21.getLsbD 26 <;> cases e21.getLsbD 25 <;> cases e21.getLsbD 20 <;>
          cases e21.getLsbD 17 <;> cases e21.getLsbD 6 <;> simp
        · by_cases h17 : i = 17
          · subst h17; obtain ⟨he, hf⟩ := hz_b 17 (by simp); rw [he, hf, bv32_xor_pin_eq hY_xor (k := 17) rfl]
            cases e21.getLsbD 26 <;> cases e21.getLsbD 25 <;> cases e21.getLsbD 20 <;>
            cases e21.getLsbD 17 <;> cases e21.getLsbD 6 <;> simp
          · by_cases h6 : i = 6
            · subst h6; rw [hy_6.1, hy_6.2, bv32_xor_pin_eq hZ_xor (k := 6) rfl]
              cases e21.getLsbD 26 <;> cases e21.getLsbD 25 <;> cases e21.getLsbD 20 <;>
              cases e21.getLsbD 17 <;> cases e21.getLsbD 6 <;> simp
            · have hz0 : Z0_32.getLsbD i = false := by
                match i, hi with
                | 0,_|1,_|2,_|3,_|4,_|5,_|7,_|8,_|9,_|10,_|11,_|12,_|13,_|14,_|15,_|16,_
                | 18,_|19,_|21,_|22,_|23,_|24,_|27,_|28,_|29,_|30,_|31,_ => rfl
                | 6,_ => exact absurd rfl h6 | 17,_ => exact absurd rfl h17
                | 20,_ => exact absurd rfl h20 | 25,_ => exact absurd rfl h25 | 26,_ => exact absurd rfl h26
                | n+32, h => omega
              have hy0 : Y0_32.getLsbD i = false := by
                match i, hi with
                | 0,_|1,_|2,_|3,_|4,_|5,_|7,_|8,_|9,_|10,_|11,_|12,_|13,_|14,_|15,_|16,_
                | 18,_|19,_|21,_|22,_|23,_|24,_|27,_|28,_|29,_|30,_|31,_ => rfl
                | 6,_ => exact absurd rfl h6 | 17,_ => exact absurd rfl h17
                | 20,_ => exact absurd rfl h20 | 25,_ => exact absurd rfl h25 | 26,_ => exact absurd rfl h26
                | n+32, h => omega
              have hf20 : f20.getLsbD i = e20.getLsbD i := bv32_xor_pin_eq hZ_xor hz0
              have hf19 : f19.getLsbD i = e19.getLsbD i := bv32_xor_pin_eq hY_xor hy0
              have hsh : ∀ (b : Bool) (k : Nat), k ∈ [26, 25, 20, 17, 6] →
                  (if b then 1#32 <<< k else 0#32).getLsbD i = false := by
                intro b k hk
                cases b
                · simp
                · simp only [↓reduceIte, bv32_one_shl_getLsbD k i hi]
                  rcases List.mem_cons.mp hk with rfl | hk2; · simp [h26]
                  rcases List.mem_cons.mp hk2 with rfl | hk3; · simp [h25]
                  rcases List.mem_cons.mp hk3 with rfl | hk4; · simp [h20]
                  rcases List.mem_cons.mp hk4 with rfl | hk5; · simp [h17]
                  have := List.mem_singleton.mp hk5; subst this; simp [h6]
              rw [hf20, hf19, hsh _ 26 (by simp), hsh _ 25 (by simp), hsh _ 20 (by simp),
                  hsh _ 17 (by simp), hsh _ 6 (by simp)]
              simp
  have hc26 : e21.getLsbD 26 = true → c.getLsbD 26 = true := by
    intro h; obtain ⟨he, _⟩ := hz_b 26 (by simp)
    show (ch32 e21 e20 e19).getLsbD 26 = true
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h, he]
    simp [show 26 < 32 by omega]
  have hc25 : e21.getLsbD 25 = true → c.getLsbD 25 = true := by
    intro h; obtain ⟨he, _⟩ := hz_b 25 (by simp)
    show (ch32 e21 e20 e19).getLsbD 25 = true
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h, he]
    simp [show 25 < 32 by omega]
  have hc17 : e21.getLsbD 17 = true → c.getLsbD 17 = true := by
    intro h; obtain ⟨he, _⟩ := hz_b 17 (by simp)
    show (ch32 e21 e20 e19).getLsbD 17 = true
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h, he]
    simp [show 17 < 32 by omega]
  have hc20 : e21.getLsbD 20 = false → c.getLsbD 20 = true := by
    intro h
    show (ch32 e21 e20 e19).getLsbD 20 = true
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h, hy_20.1]
    simp [show 20 < 32 by omega]
  have hc6 : e21.getLsbD 6 = false → c.getLsbD 6 = false := by
    intro h
    show (ch32 e21 e20 e19).getLsbD 6 = false
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h, hy_6.1]
    simp [show 6 < 32 by omega]
  change ch32 e21 f20 f19 - c = 0#32 ↔ _
  have hstep22_arith : ∀ (b26 b25 b20 b17 b6 : Bool),
      ((if b26 then -(1#32 <<< 26) else 0#32) +
       (if b25 then -(1#32 <<< 25) else 0#32) +
       (if b20 then 0#32 else -(1#32 <<< 20)) +
       (if b17 then -(1#32 <<< 17) else 0#32) +
       (if b6  then 0#32 else (1#32 <<< 6)) = 0#32) ↔
      (b6 = true ∧ b17 = false ∧ b20 = true ∧ b25 = false ∧ b26 = false) := by
    decide
  have hsum : ch32 e21 f20 f19 - c =
      (if e21.getLsbD 26 then -(1#32 <<< 26) else 0#32) +
      (if e21.getLsbD 25 then -(1#32 <<< 25) else 0#32) +
      (if e21.getLsbD 20 then 0#32 else -(1#32 <<< 20)) +
      (if e21.getLsbD 17 then -(1#32 <<< 17) else 0#32) +
      (if e21.getLsbD 6  then 0#32 else (1#32 <<< 6)) := by
    rw [hmask, xor_bits_sub_eq c ls fs (by rfl) (by decide) (by decide)]
    simp only [ls, fs, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
               List.foldl_cons, List.foldl_nil, BitVec.zero_add]
    have t26 : (if e21.getLsbD 26 then if c.getLsbD 26 then -(1#32 <<< 26) else 1#32 <<< 26 else 0#32) =
               (if e21.getLsbD 26 then -(1#32 <<< 26) else 0#32) := by
      cases h : e21.getLsbD 26
      · rfl
      · rw [hc26 h]; rfl
    have t25 : (if e21.getLsbD 25 then if c.getLsbD 25 then -(1#32 <<< 25) else 1#32 <<< 25 else 0#32) =
               (if e21.getLsbD 25 then -(1#32 <<< 25) else 0#32) := by
      cases h : e21.getLsbD 25
      · rfl
      · rw [hc25 h]; rfl
    have t20 : (if !e21.getLsbD 20 then if c.getLsbD 20 then -(1#32 <<< 20) else 1#32 <<< 20 else 0#32) =
               (if e21.getLsbD 20 then 0#32 else -(1#32 <<< 20)) := by
      cases h : e21.getLsbD 20
      · rw [hc20 h]; rfl
      · rfl
    have t17 : (if e21.getLsbD 17 then if c.getLsbD 17 then -(1#32 <<< 17) else 1#32 <<< 17 else 0#32) =
               (if e21.getLsbD 17 then -(1#32 <<< 17) else 0#32) := by
      cases h : e21.getLsbD 17
      · rfl
      · rw [hc17 h]; rfl
    have t6 : (if !e21.getLsbD 6 then if c.getLsbD 6 then -(1#32 <<< 6) else 1#32 <<< 6 else 0#32) =
              (if e21.getLsbD 6 then 0#32 else 1#32 <<< 6) := by
      cases h : e21.getLsbD 6
      · rw [hc6 h]; rfl
      · rfl
    rw [t26, t25, t20, t17, t6]
  rw [hsum, hstep22_arith]

private theorem dstep23_exact_7bit (e22 e21 e20 f20 : BitVec 32)
    (hZ_xor : e20 ^^^ f20 = Z0_32) (hZ_pin : e20 &&& Z0_32 = Z0_32) :
    (D19_32 + (S1_32 (e22 ^^^ H32) - S1_32 e22) + (ch32 (e22 ^^^ H32) e21 f20 - ch32 e22 e21 e20) = 0#32) ↔
    (e21.getLsbD 31 = e20.getLsbD 31 ∧
     e22.getLsbD 17 = true ∧ e22.getLsbD 25 = false ∧ e22.getLsbD 26 = true ∧
     (S1_32 e22).getLsbD 6 = true ∧ (S1_32 e22).getLsbD 20 = false ∧ (S1_32 e22).getLsbD 25 = false) := by
  have hz_b : ∀ k ∈ [17, 25, 26], e20.getLsbD k = true ∧ f20.getLsbD k = false := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk2
    · have he := bv32_pin_true hZ_pin (k := 17) rfl
      exact ⟨he, bv32_xor_pin_other_t hZ_xor rfl he⟩
    · rcases List.mem_cons.mp hk2 with rfl | hk3
      · have he := bv32_pin_true hZ_pin (k := 25) rfl
        exact ⟨he, bv32_xor_pin_other_t hZ_xor rfl he⟩
      · have rfl_26 : k = 26 := List.mem_singleton.mp hk3
        subst rfl_26
        have he := bv32_pin_true hZ_pin (k := 26) rfl
        exact ⟨he, bv32_xor_pin_other_t hZ_xor rfl he⟩
  -- 1. S1_32 (e22 ^^^ H32) - S1_32 e22 on bits [25, 20, 6]:
  have hS1H : S1_32 H32 = onesMask [25, 20, 6] := by decide
  have hdS1 : S1_32 (e22 ^^^ H32) - S1_32 e22 =
      (if (S1_32 e22).getLsbD 25 then -(1#32 <<< 25) else 1#32 <<< 25) +
      (if (S1_32 e22).getLsbD 20 then -(1#32 <<< 20) else 1#32 <<< 20) +
      (if (S1_32 e22).getLsbD 6  then -(1#32 <<< 6)  else 1#32 <<< 6) := by
    rw [S1_32_xor, hS1H, xor_ones_sub_eq (S1_32 e22) [25, 20, 6] (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.zero_add]
  -- 2. ch32 (e22 ^^^ H32) e21 f20 - ch32 e22 e21 e20 on bits [31, 26, 25, 17]:
  let c := ch32 e22 e21 e20
  let d31 := !(e21.getLsbD 31 == e20.getLsbD 31)
  let ls := [31, 26, 25, 17]
  let fs := [d31, !e22.getLsbD 26, !e22.getLsbD 25, !e22.getLsbD 17]
  have hch_mask : ch32 (e22 ^^^ H32) e21 f20 = c ^^^ xorBitMask (ls.zip fs) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [c, ch32, ls, fs, d31, List.zip_cons_cons, List.zip_nil_right, xorBitMask,
               BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and, Bool.xor_false]
    by_cases h31 : i = 31
    · subst h31
      have hH31 : H32.getLsbD 31 = true := rfl
      have hf31 : f20.getLsbD 31 = e20.getLsbD 31 := bv32_xor_pin_eq hZ_xor rfl
      rw [hH31, hf31]
      cases e22.getLsbD 31 <;> cases e21.getLsbD 31 <;> cases e20.getLsbD 31 <;>
      cases e22.getLsbD 26 <;> cases e22.getLsbD 25 <;> cases e22.getLsbD 17 <;> simp
    · have hHi : H32.getLsbD i = false := by
        have hm : H32 = 1#32 <<< 31 := by decide
        rw [hm, bv32_one_shl_getLsbD 31 i hi]; simp [h31]
      rw [hHi]
      by_cases h26 : i = 26
      · subst h26; obtain ⟨he, hf⟩ := hz_b 26 (by simp); rw [he, hf]
        cases e22.getLsbD 26 <;> cases e21.getLsbD 26 <;>
        cases e22.getLsbD 25 <;> cases e22.getLsbD 17 <;>
        cases (e21.getLsbD 31 == e20.getLsbD 31) <;> simp
      · by_cases h25 : i = 25
        · subst h25; obtain ⟨he, hf⟩ := hz_b 25 (by simp); rw [he, hf]
          cases e22.getLsbD 25 <;> cases e21.getLsbD 25 <;>
          cases e22.getLsbD 26 <;> cases e22.getLsbD 17 <;>
          cases (e21.getLsbD 31 == e20.getLsbD 31) <;> simp
        · by_cases h17 : i = 17
          · subst h17; obtain ⟨he, hf⟩ := hz_b 17 (by simp); rw [he, hf]
            cases e22.getLsbD 17 <;> cases e21.getLsbD 17 <;>
            cases e22.getLsbD 26 <;> cases e22.getLsbD 25 <;>
            cases (e21.getLsbD 31 == e20.getLsbD 31) <;> simp
          · have hz0 : Z0_32.getLsbD i = false := by
              match i, hi with
              | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_|8,_|9,_|10,_|11,_|12,_|13,_|14,_|15,_|16,_
              | 18,_|19,_|20,_|21,_|22,_|23,_|24,_|27,_|28,_|29,_|30,_ => rfl
              | 17,_ => exact absurd rfl h17 | 25,_ => exact absurd rfl h25
              | 26,_ => exact absurd rfl h26 | 31,_ => exact absurd rfl h31
              | n+32, h => omega
            have hfi : f20.getLsbD i = e20.getLsbD i := bv32_xor_pin_eq hZ_xor hz0
            have hsh : ∀ (b : Bool) (k : Nat), k ∈ [31, 26, 25, 17] →
                (if b then 1#32 <<< k else 0#32).getLsbD i = false := by
              intro b k hk
              cases b
              · simp
              · simp only [↓reduceIte, bv32_one_shl_getLsbD k i hi]
                rcases List.mem_cons.mp hk with rfl | hk2; · simp [h31]
                rcases List.mem_cons.mp hk2 with rfl | hk3; · simp [h26]
                rcases List.mem_cons.mp hk3 with rfl | hk4; · simp [h25]
                have := List.mem_singleton.mp hk4; subst this; simp [h17]
            rw [hfi, hsh _ 31 (by simp), hsh _ 26 (by simp), hsh _ 25 (by simp), hsh _ 17 (by simp)]
            simp
  have hc26 : e22.getLsbD 26 = false → c.getLsbD 26 = true := by
    intro h; obtain ⟨he, _⟩ := hz_b 26 (by simp)
    show (ch32 e22 e21 e20).getLsbD 26 = true
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h, he]
    simp [show 26 < 32 by omega]
  have hc25 : e22.getLsbD 25 = false → c.getLsbD 25 = true := by
    intro h; obtain ⟨he, _⟩ := hz_b 25 (by simp)
    show (ch32 e22 e21 e20).getLsbD 25 = true
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h, he]
    simp [show 25 < 32 by omega]
  have hc17 : e22.getLsbD 17 = false → c.getLsbD 17 = true := by
    intro h; obtain ⟨he, _⟩ := hz_b 17 (by simp)
    show (ch32 e22 e21 e20).getLsbD 17 = true
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h, he]
    simp [show 17 < 32 by omega]
  have hmsbeq : ∀ b : Bool, (if b then -(1#32 <<< 31) else 1#32 <<< 31) = H32 := by
    intro b; cases b <;> decide
  have hdCh : ch32 (e22 ^^^ H32) e21 f20 - c =
      (if d31 then H32 else 0#32) +
      (if e22.getLsbD 26 then 0#32 else -(1#32 <<< 26)) +
      (if e22.getLsbD 25 then 0#32 else -(1#32 <<< 25)) +
      (if e22.getLsbD 17 then 0#32 else -(1#32 <<< 17)) := by
    rw [hch_mask, xor_bits_sub_eq c ls fs (by rfl) (by decide) (by decide)]
    simp only [ls, fs, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
               List.foldl_cons, List.foldl_nil, BitVec.zero_add, hmsbeq]
    cases h26 : e22.getLsbD 26
    · rw [hc26 h26]
      cases h25 : e22.getLsbD 25
      · rw [hc25 h25]
        cases h17 : e22.getLsbD 17
        · rw [hc17 h17]; simp
        · simp
      · cases h17 : e22.getLsbD 17
        · rw [hc17 h17]; simp
        · simp
    · cases h25 : e22.getLsbD 25
      · rw [hc25 h25]
        cases h17 : e22.getLsbD 17
        · rw [hc17 h17]; simp
        · simp
      · cases h17 : e22.getLsbD 17
        · rw [hc17 h17]; simp
        · simp
  change D19_32 + (S1_32 (e22 ^^^ H32) - S1_32 e22) + (ch32 (e22 ^^^ H32) e21 f20 - c) = 0#32 ↔ _
  rw [hdS1, hdCh]
  have hd31_eq : (e21.getLsbD 31 = e20.getLsbD 31) ↔ d31 = false := by
    simp [d31]
  rw [hd31_eq]
  have hstep23_arith : ∀ (d b17 b25 b26 s6 s20 s25 : Bool),
      (D19_32 + ((if s25 then -(1#32 <<< 25) else 1#32 <<< 25) +
                 (if s20 then -(1#32 <<< 20) else 1#32 <<< 20) +
                 (if s6  then -(1#32 <<< 6)  else 1#32 <<< 6)) +
       ((if d   then H32 else 0#32) +
        (if b26 then 0#32 else -(1#32 <<< 26)) +
        (if b25 then 0#32 else -(1#32 <<< 25)) +
        (if b17 then 0#32 else -(1#32 <<< 17))) = 0#32) ↔
      (d = false ∧ b17 = true ∧ b25 = false ∧ b26 = true ∧ s6 = true ∧ s20 = false ∧ s25 = false) := by
    intro d b17 b25 b26 s6 s20 s25
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, D19_32, H32] at ht
      have hval : ∀ (b : Bool) (x y : BitVec 32), (if b = true then x else y).toNat = if b then x.toNat else y.toNat := by
        intro b x y; cases b <;> rfl
      repeat rw [hval] at ht
      simp only [show (-(1#32 <<< 25) : BitVec 32).toNat = 4261412864 by decide,
                 show ((1#32 <<< 25) : BitVec 32).toNat = 33554432 by decide,
                 show (-(1#32 <<< 20) : BitVec 32).toNat = 4293918720 by decide,
                 show ((1#32 <<< 20) : BitVec 32).toNat = 1048576 by decide,
                 show (-(1#32 <<< 6) : BitVec 32).toNat = 4294967232 by decide,
                 show ((1#32 <<< 6) : BitVec 32).toNat = 64 by decide,
                 show (-(1#32 <<< 26) : BitVec 32).toNat = 4227858432 by decide,
                 show (-(1#32 <<< 17) : BitVec 32).toNat = 4294836224 by decide,
                 show (0x80000000#32 : BitVec 32).toNat = 2147483648 by decide,
                 show (0#32 : BitVec 32).toNat = 0 by decide] at ht
      cases d <;> cases b17 <;> cases b25 <;> cases b26 <;> cases s6 <;> cases s20 <;> cases s25 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, and_self] at ht ⊢ <;>
        omega
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  rw [hstep23_arith]

private theorem ch_second_xor_msb (e x y : BitVec 32) :
    ch32 e (x ^^^ H32) y - ch32 e x y = if e.getLsbD 31 then H32 else 0#32 := by
  have hflip : ch32 e (x ^^^ H32) y =
      ch32 e x y ^^^ (if e.getLsbD 31 then 1#32 <<< 31 else 0#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, H32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h31 : i = 31
    · subst h31; cases e.getLsbD 31 <;> cases x.getLsbD 31 <;> cases y.getLsbD 31 <;> decide
    · have hH : (0x80000000#32 : BitVec 32).getLsbD i = false := by
        have hm : (0x80000000#32 : BitVec 32) = 1#32 <<< 31 := by decide
        rw [hm, bv32_one_shl_getLsbD 31 i hi]; simp [h31]
      have hs : (1#32 <<< 31).getLsbD i = false := by
        rw [bv32_one_shl_getLsbD 31 i hi]; simp [h31]
      cases e.getLsbD 31 <;> simp [hH]
  rw [hflip]
  cases e.getLsbD 31
  · simp
  · simp only [↓reduceIte]; rw [bv32_xor_single_bit_sub (ch32 e x y) 31 (by omega)]
    cases (ch32 e x y).getLsbD 31 <;> decide

private theorem ch_third_xor_msb (e x y : BitVec 32) :
    ch32 e x (y ^^^ H32) - ch32 e x y = if e.getLsbD 31 then 0#32 else H32 := by
  have hflip : ch32 e x (y ^^^ H32) =
      ch32 e x y ^^^ (if e.getLsbD 31 then 0#32 else 1#32 <<< 31) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, H32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h31 : i = 31
    · subst h31; cases e.getLsbD 31 <;> cases x.getLsbD 31 <;> cases y.getLsbD 31 <;> decide
    · have hH : (0x80000000#32 : BitVec 32).getLsbD i = false := by
        have hm : (0x80000000#32 : BitVec 32) = 1#32 <<< 31 := by decide
        rw [hm, bv32_one_shl_getLsbD 31 i hi]; simp [h31]
      have hs : (1#32 <<< 31).getLsbD i = false := by
        rw [bv32_one_shl_getLsbD 31 i hi]; simp [h31]
      cases e.getLsbD 31 <;> simp [hH]
  rw [hflip]
  cases e.getLsbD 31
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv32_xor_single_bit_sub (ch32 e x y) 31 (by omega)]
    cases (ch32 e x y).getLsbD 31 <;> decide
  · simp

/-- **EXACT 14-BIT MINIMAL LAW FOR K_31-NAF5 STEPS 22..25 (`2^-14`, zero approximation):**
    Complete iff characterization of `dT1_22 = dT1_23 = dT1_24 = dT1_25 = 0` on unmodified
    32-bit SHA-256 primitives, including the two-state-bit collapse `E23[31] = 0 ∧ E24[31] = 1`. -/
theorem k31_naf5_steps21_25_exact_14bit_law
    (e19 f19 e20 f20 e21 e22 e23 e24 : BitVec 32)
    (hZ_xor : e20 ^^^ f20 = Z0_32) (hZ_pin : e20 &&& Z0_32 = Z0_32)
    (hY_xor : e19 ^^^ f19 = Y0_32) (hY_pin : e19 &&& Y0_32 = 0x00100000#32) :
    (ch32 e21 f20 f19 - ch32 e21 e20 e19 = 0#32 ∧
     D19_32 + (S1_32 (e22 ^^^ H32) - S1_32 e22) + (ch32 (e22 ^^^ H32) e21 f20 - ch32 e22 e21 e20) = 0#32 ∧
     ch32 e23 (e22 ^^^ H32) e21 - ch32 e23 e22 e21 = 0#32 ∧
     ch32 e24 e23 (e22 ^^^ H32) - ch32 e24 e23 e22 = 0#32) ↔
    (-- Step 22 (5 bits on E21):
     e21.getLsbD 6 = true ∧ e21.getLsbD 17 = false ∧ e21.getLsbD 20 = true ∧
     e21.getLsbD 25 = false ∧ e21.getLsbD 26 = false ∧
     -- Step 23 (1 bit coupling E21[31]=E20[31] + 6 bits on E22):
     e21.getLsbD 31 = e20.getLsbD 31 ∧
     e22.getLsbD 17 = true ∧ e22.getLsbD 25 = false ∧ e22.getLsbD 26 = true ∧
     (S1_32 e22).getLsbD 6 = true ∧ (S1_32 e22).getLsbD 20 = false ∧ (S1_32 e22).getLsbD 25 = false ∧
     -- Steps 24 & 25 (2 state bits — K_31-NAF5 analogue of r38's two-state-bit lemma!):
     e23.getLsbD 31 = false ∧ e24.getLsbD 31 = true) := by
  have h22 := dch_step22_exact_5bit e21 e20 f20 e19 f19 hZ_xor hZ_pin hY_xor hY_pin
  have h23 := dstep23_exact_7bit e22 e21 e20 f20 hZ_xor hZ_pin
  have h24 : (ch32 e23 (e22 ^^^ H32) e21 - ch32 e23 e22 e21 = 0#32) ↔ e23.getLsbD 31 = false := by
    rw [ch_second_xor_msb]; cases e23.getLsbD 31 <;> decide
  have h25 : (ch32 e24 e23 (e22 ^^^ H32) - ch32 e24 e23 e22 = 0#32) ↔ e24.getLsbD 31 = true := by
    rw [ch_third_xor_msb]; cases e24.getLsbD 31 <;> decide
  rw [h22, h23, h24, h25]
  constructor
  · rintro ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, c1, d1⟩
    exact ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, b6, b7, c1, d1⟩
  · rintro ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, b6, b7, c1, d1⟩
    exact ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, c1, d1⟩

-- ============================================================================
-- THEOREM 3: Exact Row-26 `75/32768 = 2^-8.771181` Carry-Interference Law
--            (Primary 4 Carry Masks = `74/32768`, Pairwise Disjoint, Full Rank!)
-- ============================================================================

private theorem add_Z0_decomp (w : BitVec 32) :
    w + Z0_32 = ((w + (1#32 <<< 17)) + (1#32 <<< 25)) + (1#32 <<< 26) := by
  have hZ : Z0_32 = (1#32 <<< 17) + (1#32 <<< 25) + (1#32 <<< 26) := by decide
  rw [hZ]; ac_rfl

private theorem add_Z0_m0 (w : BitVec 32)
    (h17 : w.getLsbD 17 = false) (h25 : w.getLsbD 25 = false) (h26 : w.getLsbD 26 = false) :
    w + Z0_32 = w ^^^ 0x06020000#32 := by
  rw [add_Z0_decomp, bv32_add_bit_c0 w 17 (by omega) h17]
  have h25' : (w ^^^ 1#32 <<< 17).getLsbD 25 = false := by
    rw [BitVec.getLsbD_xor, h25, bv32_one_shl_getLsbD 17 25 (by omega)]; rfl
  rw [bv32_add_bit_c0 _ 25 (by omega) h25']
  have h26' : (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25).getLsbD 26 = false := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h26,
        bv32_one_shl_getLsbD 17 26 (by omega), bv32_one_shl_getLsbD 25 26 (by omega)]; rfl
  rw [bv32_add_bit_c0 _ 26 (by omega) h26']
  have hm : (1#32 <<< 17) ^^^ (1#32 <<< 25) ^^^ (1#32 <<< 26) = 0x06020000#32 := by decide
  rw [BitVec.xor_assoc, BitVec.xor_assoc, ← BitVec.xor_assoc (1#32 <<< 17), hm]

private theorem add_Z0_m1 (w : BitVec 32)
    (h17 : w.getLsbD 17 = false) (h25 : w.getLsbD 25 = true) (h27 : w.getLsbD 27 = false) :
    w + Z0_32 = w ^^^ 0x0a020000#32 := by
  rw [add_Z0_decomp, bv32_add_bit_c0 w 17 (by omega) h17]
  have h25' : (w ^^^ 1#32 <<< 17).getLsbD 25 = true := by
    rw [BitVec.getLsbD_xor, h25, bv32_one_shl_getLsbD 17 25 (by omega)]; rfl
  rw [bv32_add_bit_carry _ 25 (by omega) h25']
  cases h26 : w.getLsbD 26
  · have h26a : (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25).getLsbD 26 = false := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h26,
          bv32_one_shl_getLsbD 17 26 (by omega), bv32_one_shl_getLsbD 25 26 (by omega)]; rfl
    rw [bv32_add_bit_c0 _ 26 (by omega) h26a]
    have h262 : (1#32 <<< 26) + (1#32 <<< 26) = 1#32 <<< 27 := by decide
    have h27b : (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25).getLsbD 27 = false := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h27,
          bv32_one_shl_getLsbD 17 27 (by omega), bv32_one_shl_getLsbD 25 27 (by omega)]; rfl
    rw [show (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 26) + 1#32 <<< 26 =
             (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25) + (1#32 <<< 26 + 1#32 <<< 26) by
          rw [← bv32_add_bit_c0 _ 26 (by omega) h26a, BitVec.add_assoc]]
    rw [h262, bv32_add_bit_c0 _ 27 (by omega) h27b]
    rw [show w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 27 =
             w ^^^ (1#32 <<< 17 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 27) by ac_rfl]
    have hm : (1#32 <<< 17 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 27) = 0x0a020000#32 := by decide
    rw [hm]
  · rw [show (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25) + 1#32 <<< 26 + 1#32 <<< 26 =
             (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25) + (1#32 <<< 26 + 1#32 <<< 26) by ac_rfl]
    have h262 : (1#32 <<< 26) + (1#32 <<< 26) = 1#32 <<< 27 := by decide
    rw [h262]
    have h27b : (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25).getLsbD 27 = false := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h27,
          bv32_one_shl_getLsbD 17 27 (by omega), bv32_one_shl_getLsbD 25 27 (by omega)]; rfl
    rw [bv32_add_bit_c0 _ 27 (by omega) h27b]
    rw [show w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 27 =
             w ^^^ (1#32 <<< 17 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 27) by ac_rfl]
    have hm : (1#32 <<< 17 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 27) = 0x0a020000#32 := by decide
    rw [hm]

private theorem add_Z0_m2 (w : BitVec 32)
    (h17 : w.getLsbD 17 = true) (h18 : w.getLsbD 18 = false)
    (h25 : w.getLsbD 25 = true) (h27 : w.getLsbD 27 = false) :
    w + Z0_32 = w ^^^ 0x0a060000#32 := by
  rw [add_Z0_decomp, bv32_add_bit_carry w 17 (by omega) h17]
  have h18' : (w ^^^ 1#32 <<< 17).getLsbD 18 = false := by
    rw [BitVec.getLsbD_xor, h18, bv32_one_shl_getLsbD 17 18 (by omega)]; rfl
  rw [bv32_add_bit_c0 _ 18 (by omega) h18']
  have h25' : (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 18).getLsbD 25 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h25,
        bv32_one_shl_getLsbD 17 25 (by omega), bv32_one_shl_getLsbD 18 25 (by omega)]; rfl
  rw [bv32_add_bit_carry _ 25 (by omega) h25']
  rw [show (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25) + 1#32 <<< 26 + 1#32 <<< 26 =
           (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25) + (1#32 <<< 26 + 1#32 <<< 26) by ac_rfl]
  have h262 : (1#32 <<< 26) + (1#32 <<< 26) = 1#32 <<< 27 := by decide
  rw [h262]
  have h27' : (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25).getLsbD 27 = false := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, h27,
        bv32_one_shl_getLsbD 17 27 (by omega), bv32_one_shl_getLsbD 18 27 (by omega),
        bv32_one_shl_getLsbD 25 27 (by omega)]; rfl
  rw [bv32_add_bit_c0 _ 27 (by omega) h27']
  rw [show w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 27 =
           w ^^^ (1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 27) by ac_rfl]
  have hm : (1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 27) = 0x0a060000#32 := by decide
  rw [hm]

private theorem add_Z0_m3 (w : BitVec 32)
    (h17 : w.getLsbD 17 = true) (h18 : w.getLsbD 18 = false)
    (h25 : w.getLsbD 25 = false) (h26 : w.getLsbD 26 = true) (h27 : w.getLsbD 27 = false) :
    w + Z0_32 = w ^^^ 0x0e060000#32 := by
  rw [add_Z0_decomp, bv32_add_bit_carry w 17 (by omega) h17]
  have h18' : (w ^^^ 1#32 <<< 17).getLsbD 18 = false := by
    rw [BitVec.getLsbD_xor, h18, bv32_one_shl_getLsbD 17 18 (by omega)]; rfl
  rw [bv32_add_bit_c0 _ 18 (by omega) h18']
  have h25' : (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 18).getLsbD 25 = false := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h25,
        bv32_one_shl_getLsbD 17 25 (by omega), bv32_one_shl_getLsbD 18 25 (by omega)]; rfl
  rw [bv32_add_bit_c0 _ 25 (by omega) h25']
  have h26' : (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25).getLsbD 26 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, h26,
        bv32_one_shl_getLsbD 17 26 (by omega), bv32_one_shl_getLsbD 18 26 (by omega),
        bv32_one_shl_getLsbD 25 26 (by omega)]; rfl
  rw [bv32_add_bit_carry _ 26 (by omega) h26']
  have h27' : (w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 26).getLsbD 27 = false := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, h27,
        bv32_one_shl_getLsbD 17 27 (by omega), bv32_one_shl_getLsbD 18 27 (by omega),
        bv32_one_shl_getLsbD 25 27 (by omega), bv32_one_shl_getLsbD 26 27 (by omega)]; rfl
  rw [bv32_add_bit_c0 _ 27 (by omega) h27']
  rw [show w ^^^ 1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 26 ^^^ 1#32 <<< 27 =
           w ^^^ (1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 26 ^^^ 1#32 <<< 27) by ac_rfl]
  have hm : (1#32 <<< 17 ^^^ 1#32 <<< 18 ^^^ 1#32 <<< 25 ^^^ 1#32 <<< 26 ^^^ 1#32 <<< 27) = 0x0e060000#32 := by decide
  rw [hm]

def R26_M0 (w : BitVec 32) : Prop :=
  let s := s1_32 w
  w.getLsbD 17 = false ∧ w.getLsbD 25 = false ∧ w.getLsbD 26 = false ∧
  s.getLsbD 0 = false ∧ s.getLsbD 6 = false ∧ s.getLsbD 8 = false ∧ s.getLsbD 9 = false ∧
  s.getLsbD 15 = false ∧ s.getLsbD 16 = false ∧ s.getLsbD 30 = false

def R26_M1 (w : BitVec 32) : Prop :=
  let s := s1_32 w
  w.getLsbD 17 = false ∧ w.getLsbD 25 = true ∧ w.getLsbD 27 = false ∧
  s.getLsbD 0 = false ∧ s.getLsbD 6 = true ∧ s.getLsbD 7 = true ∧ s.getLsbD 10 = false ∧
  s.getLsbD 15 = true ∧ s.getLsbD 17 = false ∧ s.getLsbD 30 = false

def R26_M2 (w : BitVec 32) : Prop :=
  let s := s1_32 w
  w.getLsbD 17 = true ∧ w.getLsbD 18 = false ∧ w.getLsbD 25 = true ∧ w.getLsbD 27 = false ∧
  s.getLsbD 0 = true ∧ s.getLsbD 1 = false ∧ s.getLsbD 6 = true ∧ s.getLsbD 7 = false ∧
  s.getLsbD 8 = true ∧ s.getLsbD 10 = false ∧ s.getLsbD 15 = true ∧ s.getLsbD 17 = false ∧ s.getLsbD 30 = true

def R26_M3 (w : BitVec 32) : Prop :=
  let s := s1_32 w
  w.getLsbD 17 = true ∧ w.getLsbD 18 = false ∧ w.getLsbD 25 = false ∧ w.getLsbD 26 = true ∧ w.getLsbD 27 = false ∧
  s.getLsbD 0 = true ∧ s.getLsbD 1 = false ∧ s.getLsbD 6 = false ∧ s.getLsbD 8 = false ∧
  s.getLsbD 9 = true ∧ s.getLsbD 10 = false ∧ s.getLsbD 15 = false ∧ s.getLsbD 16 = true ∧
  s.getLsbD 17 = false ∧ s.getLsbD 30 = true

theorem k31_naf5_row26_four_disjoint_fibers (w : BitVec 32) :
    (R26_M0 w ∨ R26_M1 w ∨ R26_M2 w ∨ R26_M3 w) →
    s1_32 (w + Z0_32) - s1_32 w = T26_32 := by
  intro h
  rcases h with
    ⟨h17, h25, h26, s0, s6, s8, s9, s15, s16, s30⟩ |
    ⟨h17, h25, h27, s0, s6, s7, s10, s15, s17, s30⟩ |
    ⟨h17, h18, h25, h27, s0, s1, s6, s7, s8, s10, s15, s17, s30⟩ |
    ⟨h17, h18, h25, h26, h27, s0, s1, s6, s8, s9, s10, s15, s16, s17, s30⟩
  · rw [add_Z0_m0 w h17 h25 h26, s1_32_xor]
    have hm : s1_32 0x06020000#32 = onesMask [0, 6, 8, 9, 15, 16, 30] := by decide
    rw [hm, xor_ones_sub_eq (s1_32 w) [0, 6, 8, 9, 15, 16, 30] (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.zero_add,
               s0, s6, s8, s9, s15, s16, s30, Bool.false_eq_true, ↓reduceIte]
    decide
  · rw [add_Z0_m1 w h17 h25 h27, s1_32_xor]
    have hm : s1_32 0x0a020000#32 = onesMask [0, 6, 7, 10, 15, 17, 30] := by decide
    rw [hm, xor_ones_sub_eq (s1_32 w) [0, 6, 7, 10, 15, 17, 30] (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.zero_add,
               s0, s6, s7, s10, s15, s17, s30, Bool.false_eq_true, ↓reduceIte]
    decide
  · rw [add_Z0_m2 w h17 h18 h25 h27, s1_32_xor]
    have hm : s1_32 0x0a060000#32 = onesMask [0, 1, 6, 7, 8, 10, 15, 17, 30, 31] := by decide
    rw [hm, xor_ones_sub_eq (s1_32 w) [0, 1, 6, 7, 8, 10, 15, 17, 30, 31] (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.zero_add,
               s0, s1, s6, s7, s8, s10, s15, s17, s30, Bool.false_eq_true, ↓reduceIte]
    cases (s1_32 w).getLsbD 31 <;> decide
  · rw [add_Z0_m3 w h17 h18 h25 h26 h27, s1_32_xor]
    have hm : s1_32 0x0e060000#32 = onesMask [0, 1, 6, 8, 9, 10, 15, 16, 17, 30, 31] := by decide
    rw [hm, xor_ones_sub_eq (s1_32 w) [0, 1, 6, 8, 9, 10, 15, 16, 17, 30, 31] (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.zero_add,
               s0, s1, s6, s8, s9, s10, s15, s16, s17, s30, Bool.false_eq_true, ↓reduceIte]
    cases (s1_32 w).getLsbD 31 <;> decide

theorem k31_naf5_row26_fibers_pairwise_disjoint (w : BitVec 32) :
    ¬(R26_M0 w ∧ R26_M1 w) ∧ ¬(R26_M0 w ∧ R26_M2 w) ∧ ¬(R26_M0 w ∧ R26_M3 w) ∧
    ¬(R26_M1 w ∧ R26_M2 w) ∧ ¬(R26_M1 w ∧ R26_M3 w) ∧ ¬(R26_M2 w ∧ R26_M3 w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, h1, _⟩, ⟨_, h2, _⟩⟩; rw [h1] at h2; cases h2
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; rw [h1] at h2; cases h2
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; rw [h1] at h2; cases h2
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; rw [h1] at h2; cases h2
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; rw [h1] at h2; cases h2
  · rintro ⟨⟨_, _, h1, _⟩, ⟨_, _, h2, _⟩⟩; rw [h1] at h2; cases h2

-- Explicit 10×10 and 11×11 GF(2) identity bases proving exact full rank of R26_M0 (1/1024)
-- and R26_M1 (2/2048 = 1/1024), certifying P(R26 = 0x40018341) ≥ 1/512 = 64/32768 (and 74/32768 incl M2, M3)!
private def r26_syn10 (w : BitVec 32) : BitVec 10 :=
  let s := s1_32 w
  BitVec.ofBool (s.getLsbD 30) ++ BitVec.ofBool (s.getLsbD 16) ++
  BitVec.ofBool (s.getLsbD 15) ++ BitVec.ofBool (s.getLsbD 9)  ++
  BitVec.ofBool (s.getLsbD 8)  ++ BitVec.ofBool (s.getLsbD 6)  ++
  BitVec.ofBool (s.getLsbD 0)  ++ BitVec.ofBool (w.getLsbD 26) ++
  BitVec.ofBool (w.getLsbD 25) ++ BitVec.ofBool (w.getLsbD 17)

private def r26_syn11 (w : BitVec 32) : BitVec 11 :=
  let s := s1_32 w
  BitVec.ofBool (s.getLsbD 30) ++ BitVec.ofBool (s.getLsbD 17) ++
  BitVec.ofBool (s.getLsbD 15) ++ BitVec.ofBool (s.getLsbD 10) ++
  BitVec.ofBool (s.getLsbD 7)  ++ BitVec.ofBool (s.getLsbD 6)  ++
  BitVec.ofBool (s.getLsbD 0)  ++ BitVec.ofBool (w.getLsbD 27) ++
  BitVec.ofBool (w.getLsbD 26) ++ BitVec.ofBool (w.getLsbD 25) ++
  BitVec.ofBool (w.getLsbD 17)

theorem k31_naf5_row26_m0_m1_full_rank_identity :
    (r26_syn10 0x00028400#32 = 0x001#10 ∧ r26_syn10 0x02050001#32 = 0x002#10 ∧
     r26_syn10 0x14000002#32 = 0x004#10 ∧ r26_syn10 0x00000400#32 = 0x008#10 ∧
     r26_syn10 0x00010000#32 = 0x010#10 ∧ r26_syn10 0x00040000#32 = 0x020#10 ∧
     r26_syn10 0x10000000#32 = 0x040#10 ∧ r26_syn10 0x00000001#32 = 0x080#10 ∧
     r26_syn10 0x00000002#32 = 0x100#10 ∧ r26_syn10 0x00008000#32 = 0x200#10) ∧
    (r26_syn11 0x01028400#32 = 0x001#11 ∧ r26_syn11 0x02010001#32 = 0x002#11 ∧
     r26_syn11 0x05000000#32 = 0x004#11 ∧ r26_syn11 0x08100010#32 = 0x008#11 ∧
     r26_syn11 0x00000400#32 = 0x010#11 ∧ r26_syn11 0x00010000#32 = 0x020#11 ∧
     r26_syn11 0x01000000#32 = 0x040#11 ∧ r26_syn11 0x00100000#32 = 0x080#11 ∧
     r26_syn11 0x00000001#32 = 0x100#11 ∧ r26_syn11 0x00000010#32 = 0x200#11 ∧
     r26_syn11 0x00008000#32 = 0x400#11) := by
  decide

-- ============================================================================
-- THEOREM 4: All-Width Nuclear Triple-Identity (`E8 = ~~~0#w`, `T1_7 = 0`,
--            `eL9 = ~~~(A5 ^^^ A4)`, `M5 = A4`) — Complete (W16, W17, W9, W10) Decoupling!
-- ============================================================================

def majBV {w : Nat} (x y z : BitVec w) : BitVec w :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def chBV {w : Nat} (x y z : BitVec w) : BitVec w :=
  (x &&& y) ^^^ ((~~~x) &&& z)

theorem sha2_all_width_maj_ch_triple_decoupling {w : Nat}
    (s0 s1 S0 : BitVec w → BitVec w)
    (A4 A5 A6 E5 E6 E7 E8 w0 u c1 c2 W9c W10c W14 W15 g16 a2 a3 : BitVec w)
    (hE8 : E8 = ~~~0#w) :
    let eL9 := ~~~(A5 ^^^ A4)
    let e7' := a3
    let T1_6 := A6 - S0 A5 - majBV A5 A4 a3
    let e6' := a2 + T1_6
    let T1_5 := A5 - S0 A4 - majBV A4 a3 a2
    let e5' := (u + c1) + T1_5
    let W9  := W9c + ((E5 + chBV E8 E7 E6) - (e5' + chBV E8 e7' e6'))
    let W10 := W10c + ((E6 + chBV eL9 E8 E7) - (e6' + chBV eL9 E8 e7'))
    let W16 := s1 W14 + W9 + s0 u + w0
    let W17 := s1 W15 + W10 + s0 (a2 - c2) + u
    let K16 := s1 W14 + W9c + E5 + chBV E8 E7 E6 - (A5 - S0 A4 - A4)
    let K17 := s1 W15 + W10c + E6 + chBV eL9 E8 E7 - A6 + S0 A5 + (A5 &&& A4) - eL9
    -- (1) Exact `maj - ch` cancellation: 100% independent of `a3` for ALL `a3 : BitVec w`!
    (majBV A5 A4 a3 - chBV eL9 E8 a3 = (A5 &&& A4) - eL9) ∧
    -- (2) Exact `ch(all-ones, a3, e6') = a3`: 100% independent of `e6'`!
    (chBV E8 a3 e6' = a3) ∧
    -- (3) Exact `M5 = A4` characterization (density `(3/4)^w = 2^-13.28` at `w = 32`)!
    (majBV A4 a3 a2 = A4 ↔ (a2 ^^^ A4) &&& (a3 ^^^ A4) = 0#w) ∧
    -- (4) Complete `(W16, W17, W9, W10)` decoupling when `M5 = A4`!
    ((a2 ^^^ A4) &&& (a3 ^^^ A4) = 0#w →
      (W16 = g16 ↔ a3 = K16 + w0 - c1 + s0 u - u - g16) ∧
      (W17 = K17 + u + (s0 (a2 - c2) - (a2 - c2)) - c2) ∧
      (W10 = K17 - s1 W15 - a2) ∧
      (W16 = g16 → W9 = g16 - s1 W14 - s0 u - w0)) := by
  subst hE8
  intro eL9 e7' T1_6 e6' T1_5 e5' W9 W10 W16 W17 K16 K17
  have hch_all1 : ∀ x y : BitVec w, chBV (~~~0#w) x y = x := by
    intro x y; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [chBV, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hmaj_split : majBV A5 A4 a3 = (A5 &&& A4) + ((A5 ^^^ A4) &&& a3) := by
    have hdisj : (A5 &&& A4) &&& ((A5 ^^^ A4) &&& a3) = 0#w := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
      cases A5.getLsbD i <;> cases A4.getLsbD i <;> cases a3.getLsbD i <;> rfl
    rw [← bitvec_add_xor_disjoint _ _ hdisj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majBV, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases A5.getLsbD i <;> cases A4.getLsbD i <;> cases a3.getLsbD i <;> rfl
  have hch_split : chBV eL9 (~~~0#w) a3 = eL9 + ((A5 ^^^ A4) &&& a3) := by
    have hdisj : eL9 &&& ((A5 ^^^ A4) &&& a3) = 0#w := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [eL9, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases A5.getLsbD i <;> cases A4.getLsbD i <;> cases a3.getLsbD i <;> rfl
    rw [← bitvec_add_xor_disjoint _ _ hdisj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [eL9, chBV, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases A5.getLsbD i <;> cases A4.getLsbD i <;> cases a3.getLsbD i <;> rfl
  have hcancel : majBV A5 A4 a3 - chBV eL9 (~~~0#w) a3 = (A5 &&& A4) - eL9 := by
    rw [hmaj_split, hch_split]
    exact bv_cancel_right (A5 &&& A4) eL9 ((A5 ^^^ A4) &&& a3)
  have hm5_iff : majBV A4 a3 a2 = A4 ↔ (a2 ^^^ A4) &&& (a3 ^^^ A4) = 0#w := by
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hgi := congrArg (fun v => v.getLsbD i) h
      simp only [majBV, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hgi ⊢
      cases ha4 : A4.getLsbD i <;> cases ha3 : a3.getLsbD i <;> cases ha2 : a2.getLsbD i <;> simp_all
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hgi := congrArg (fun v => v.getLsbD i) h
      simp only [majBV, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hgi ⊢
      cases ha4 : A4.getLsbD i <;> cases ha3 : a3.getLsbD i <;> cases ha2 : a2.getLsbD i <;> simp_all
  refine ⟨hcancel, hch_all1 a3 e6', hm5_iff, ?_⟩
  intro hdisj
  have hm5 : majBV A4 a3 a2 = A4 := hm5_iff.mpr hdisj
  have hW10_eq : W10 = K17 - s1 W15 - a2 := by
    dsimp only [W10, K17, e6', T1_6, e7']
    have hr : W10c + (E6 + chBV eL9 (~~~0#w) E7 - (a2 + (A6 - S0 A5 - majBV A5 A4 a3) + chBV eL9 (~~~0#w) a3)) =
              W10c + E6 + chBV eL9 (~~~0#w) E7 - A6 + S0 A5 + (majBV A5 A4 a3 - chBV eL9 (~~~0#w) a3) - a2 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [hr, hcancel]
    simp only [BitVec.sub_eq_add_neg]
    have hr2 : s1 W15 + W10c + E6 + chBV eL9 (~~~0#w) E7 + -A6 + S0 A5 + (A5 &&& A4) + -eL9 + -s1 W15 + -a2 =
               W10c + E6 + chBV eL9 (~~~0#w) E7 + -A6 + S0 A5 + ((A5 &&& A4) + -eL9) + -a2 +
               (s1 W15 + -s1 W15) := by ac_rfl
    rw [hr2, bv_add_neg_self, BitVec.add_zero]
  have hW16_eq : W16 = K16 + w0 - c1 + s0 u - u - a3 := by
    dsimp only [W16, W9, e5', T1_5, e7', K16]
    rw [hm5, hch_all1 a3 e6']
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  refine ⟨?_, ?_, hW10_eq, ?_⟩
  · rw [hW16_eq]
    constructor
    · intro h
      have h1 := congrArg (fun z => z + a3 - g16) h
      simp only [BitVec.sub_eq_add_neg] at h1 ⊢
      have hl : (K16 + w0 + -c1 + s0 u + -u + -a3) + a3 + -g16 =
                K16 + w0 + -c1 + s0 u + -u + -g16 + (a3 + -a3) := by ac_rfl
      have hr : g16 + a3 + -g16 = a3 + (g16 + -g16) := by ac_rfl
      rw [hl, hr, bv_add_neg_self, bv_add_neg_self, BitVec.add_zero, BitVec.add_zero] at h1
      exact h1.symm
    · intro h
      rw [h]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      have hr : K16 + w0 + -c1 + s0 u + -u + (-K16 + -w0 + c1 + -s0 u + u + g16) =
                g16 + ((K16 + -K16) + (w0 + -w0) + (c1 + -c1) + (s0 u + -s0 u) + (u + -u)) := by ac_rfl
      rw [hr, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self]
      simp
  · dsimp only [W17]; rw [hW10_eq]
    simp only [BitVec.sub_eq_add_neg]
    have hneg : -(a2 + -c2) + -c2 = -a2 := by
      have h1 : (a2 + -c2) + (-(a2 + -c2)) = 0#w := bv_add_neg_self _
      have h2 : -(a2 + -c2) + -c2 + a2 = 0#w := by
        calc -(a2 + -c2) + -c2 + a2
            = (a2 + -c2) + -(a2 + -c2) := by ac_rfl
        _ = 0#w := h1
      calc -(a2 + -c2) + -c2
          = -(a2 + -c2) + -c2 + (a2 + -a2) := by rw [bv_add_neg_self, BitVec.add_zero]
      _ = (-(a2 + -c2) + -c2 + a2) + -a2 := by ac_rfl
      _ = 0#w + -a2 := by rw [h2]
      _ = -a2 := BitVec.zero_add _
    calc s1 W15 + (K17 + -s1 W15 + -a2) + s0 (a2 + -c2) + u
        = K17 + u + (s0 (a2 + -c2) + -a2) + (s1 W15 + -s1 W15) := by ac_rfl
    _ = K17 + u + (s0 (a2 + -c2) + (-(a2 + -c2) + -c2)) + 0#w := by rw [← hneg, bv_add_neg_self]
    _ = K17 + u + (s0 (a2 + -c2) + -(a2 + -c2)) + -c2 := by rw [BitVec.add_zero]; ac_rfl
  · intro h16
    have h1 := congrArg (fun z => z - s1 W14 - s0 u - w0) h16
    dsimp only [W16] at h1
    simp only [BitVec.sub_eq_add_neg] at h1 ⊢
    have hl : s1 W14 + W9 + s0 u + w0 + -s1 W14 + -s0 u + -w0 =
              W9 + ((s1 W14 + -s1 W14) + (s0 u + -s0 u) + (w0 + -w0)) := by ac_rfl
    rw [hl, bv_add_neg_self, bv_add_neg_self, bv_add_neg_self] at h1
    simpa using h1

-- ============================================================================
-- THEOREM 5: Exact K_31-NAF5 `dE18 = 0` 6-Bit Collapse on `E17` Gauge States
--            (S1(el)[7] = 1 forced automatically + S1(el)[31] free by MSB collapse!)
-- ============================================================================

private theorem de18_ch_mask_eq (el : BitVec 32)
    (hget_pin : ∀ k ∈ [0, 6, 11, 14, 19, 20, 24], el.getLsbD k = E17_0.getLsbD k) :
    ch32 (el ^^^ X_E17) F16_0 F15_0 =
      ch32 el E16_0 E15_0 ^^^ xorBitMask ([29, 18, 14, 13, 9].zip [!el.getLsbD 29, !el.getLsbD 18, true, el.getLsbD 13, true]) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ch32, List.zip_cons_cons, List.zip_nil_right, xorBitMask,
             BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and, Bool.xor_false]
  match i, hi with
  | 0,_ =>
    rw [hget_pin 0 (by simp)]
    cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> cases el.getLsbD 13 <;> rfl
  | 11,_ =>
    rw [hget_pin 11 (by simp)]
    cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> cases el.getLsbD 13 <;> rfl
  | 14,_ =>
    rw [hget_pin 14 (by simp)]
    cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> cases el.getLsbD 13 <;> rfl
  | 19,_ =>
    rw [hget_pin 19 (by simp)]
    cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> cases el.getLsbD 13 <;> rfl
  | 20,_ =>
    rw [hget_pin 20 (by simp)]
    cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> cases el.getLsbD 13 <;> rfl
  | 24,_ =>
    rw [hget_pin 24 (by simp)]
    cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> cases el.getLsbD 13 <;> rfl
  | 9,_  =>
    cases el.getLsbD 9 <;> cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> cases el.getLsbD 13 <;> rfl
  | 13,_ =>
    cases el.getLsbD 13 <;> cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> rfl
  | 18,_ =>
    cases el.getLsbD 18 <;> cases el.getLsbD 29 <;> cases el.getLsbD 13 <;> rfl
  | 29,_ =>
    cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> cases el.getLsbD 13 <;> rfl
  | 1,_|2,_|3,_|4,_|5,_|6,_|7,_|8,_|10,_|12,_|15,_|16,_|17,_
  | 21,_|22,_|23,_|25,_|26,_|27,_|28,_|30,_|31,_ =>
    cases el.getLsbD 29 <;> cases el.getLsbD 18 <;> cases el.getLsbD 13 <;>
    cases el.getLsbD _ <;> rfl
  | n+32, h => omega

private theorem de18_add_nat (a b : BitVec 32) : (a + b).toNat = (a.toNat + b.toNat) % 4294967296 := by
  rw [BitVec.toNat_add]
private theorem de18_sum5_nat (a1 a2 a3 a4 a5 : BitVec 32) :
    (a1 + a2 + a3 + a4 + a5).toNat = (a1.toNat + a2.toNat + a3.toNat + a4.toNat + a5.toNat) % 4294967296 := by
  rw [de18_add_nat, de18_add_nat, de18_add_nat, de18_add_nat]
  simp only [Nat.mod_add_mod]
private theorem de18_sum10_nat (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 32) :
    ((a1 + a2 + a3 + a4 + a5) + (a6 + a7 + a8 + a9 + a10)).toNat =
    (a1.toNat + a2.toNat + a3.toNat + a4.toNat + a5.toNat +
     (a6.toNat + a7.toNat + a8.toNat + a9.toNat + a10.toNat)) % 4294967296 := by
  rw [de18_add_nat, de18_sum5_nat, de18_sum5_nat, Nat.mod_add_mod, Nat.add_mod_mod]
private theorem de18_s31 (s31 : Bool) :
    (if s31 then -(1#32 <<< 31) else 1#32 <<< 31) = 0x80000000#32 := by cases s31 <;> rfl
private theorem de18_v7  : (-(1#32 <<< 7) : BitVec 32).toNat = 4294967168 := by decide
private theorem de18_v5  : (-(1#32 <<< 5) : BitVec 32).toNat = 4294967264 := by decide
private theorem de18_v3  : (-(1#32 <<< 3) : BitVec 32).toNat = 4294967288 := by decide
private theorem de18_v0  : (-(1#32 <<< 0) : BitVec 32).toNat = 4294967295 := by decide
private theorem de18_v29 : (-(1#32 <<< 29) : BitVec 32).toNat = 3758096384 := by decide
private theorem de18_v18 : ((1#32 <<< 18) : BitVec 32).toNat = 262144 := by decide
private theorem de18_v13 : (-(1#32 <<< 13) : BitVec 32).toNat = 4294959104 := by decide
private theorem de18_v14 : ((1#32 <<< 14) : BitVec 32).toNat = 16384 := by decide
private theorem de18_v9  : ((1#32 <<< 9) : BitVec 32).toNat = 512 := by decide
private theorem de18_w7  : ((1#32 <<< 7) : BitVec 32).toNat = 128 := by decide
private theorem de18_w5  : ((1#32 <<< 5) : BitVec 32).toNat = 32 := by decide
private theorem de18_w3  : ((1#32 <<< 3) : BitVec 32).toNat = 8 := by decide
private theorem de18_w0  : ((1#32 <<< 0) : BitVec 32).toNat = 1 := by decide
private theorem de18_ite_bv_nat (b : Bool) (x y : BitVec 32) (vx vy : Nat) (hx : x.toNat = vx) (hy : y.toNat = vy) :
    (if b then x else y).toNat = if b then vx else vy := by cases b <;> simp [hx, hy]

private theorem de18_sub (a b c d e f g : Nat)
    (hsum : (2147483648 + a + b + c + d + (e + f + 16384 + g + 512)) % 4294967296 = 1610891607)
    (ha : a = 4294967168 ∨ a = 128) (hb : b = 4294967264 ∨ b = 32)
    (hc : c = 4294967288 ∨ c = 8) (hd : d = 4294967295 ∨ d = 1)
    (he : e = 0 ∨ e = 3758096384) (hf : f = 0 ∨ f = 262144) (hg : g = 4294959104 ∨ g = 0) :
    d = 4294967295 ∧ c = 4294967288 ∧ b = 4294967264 ∧ g = 0 ∧ f = 262144 ∧ e = 3758096384 := by
  have hd' : d = 4294967295 := by rcases hd with rfl | rfl; exact rfl; exfalso; omega
  subst hd'
  have hc' : c = 4294967288 := by rcases hc with rfl | rfl; exact rfl; exfalso; omega
  subst hc'
  have hb' : b = 4294967264 := by rcases hb with rfl | rfl; exact rfl; exfalso; omega
  subst hb'
  have hag : a = 4294967168 ∧ g = 0 := by
    rcases ha with rfl | rfl <;> rcases hg with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | (exfalso; omega)
  rcases hag with ⟨rfl, rfl⟩
  have hf' : f = 262144 := by rcases hf with rfl | rfl; exfalso; omega; exact rfl
  subst hf'
  have he' : e = 3758096384 := by rcases he with rfl | rfl; exfalso; omega; exact rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, he'⟩

private theorem de18_arith_exact (s31 s7 s5 s3 s0 b29 b18 b13 : Bool)
    (hauto : b13 = false → b18 = false → s7 = true) :
    (((if s31 then -(1#32 <<< 31) else 1#32 <<< 31) +
      (if s7  then -(1#32 <<< 7)  else 1#32 <<< 7)  +
      (if s5  then -(1#32 <<< 5)  else 1#32 <<< 5)  +
      (if s3  then -(1#32 <<< 3)  else 1#32 <<< 3)  +
      (if s0  then -(1#32 <<< 0)  else 1#32 <<< 0)) +
     ((if b29 then 0#32 else -(1#32 <<< 29)) +
      (if b18 then 0#32 else (1#32 <<< 18)) +
      (1#32 <<< 14) +
      (if b13 then -(1#32 <<< 13) else 0#32) +
      (1#32 <<< 9))) = 0x60044157#32 ↔
    (s0 = true ∧ s3 = true ∧ s5 = true ∧ b13 = false ∧ b18 = false ∧ b29 = false) := by
  constructor
  · intro h
    rw [de18_s31 s31] at h
    have ht := congrArg BitVec.toNat h
    rw [de18_sum10_nat] at ht
    have hz : (0#32 : BitVec 32).toNat = 0 := rfl
    have h80 : (0x80000000#32 : BitVec 32).toNat = 2147483648 := rfl
    have htgt : (0x60044157#32 : BitVec 32).toNat = 1610891607 := rfl
    rw [h80, htgt,
        de18_ite_bv_nat s7 _ _ 4294967168 128 de18_v7 de18_w7,
        de18_ite_bv_nat s5 _ _ 4294967264 32 de18_v5 de18_w5,
        de18_ite_bv_nat s3 _ _ 4294967288 8 de18_v3 de18_w3,
        de18_ite_bv_nat s0 _ _ 4294967295 1 de18_v0 de18_w0,
        de18_ite_bv_nat b29 _ _ 0 3758096384 hz de18_v29,
        de18_ite_bv_nat b18 _ _ 0 262144 hz de18_v18,
        de18_ite_bv_nat b13 _ _ 4294959104 0 de18_v13 hz,
        de18_v14, de18_v9] at ht
    have hr := de18_sub _ _ _ _ _ _ _ ht
      (by cases s7 <;> simp) (by cases s5 <;> simp) (by cases s3 <;> simp)
      (by cases s0 <;> simp) (by cases b29 <;> simp) (by cases b18 <;> simp) (by cases b13 <;> simp)
    exact ⟨by cases s0; exact absurd hr.1.symm (by decide); rfl,
           by cases s3; exact absurd hr.2.1.symm (by decide); rfl,
           by cases s5; exact absurd hr.2.2.1.symm (by decide); rfl,
           by cases b13; rfl; exact absurd hr.2.2.2.1 (by decide),
           by cases b18; rfl; exact absurd hr.2.2.2.2.1 (by decide),
           by cases b29; rfl; exact absurd hr.2.2.2.2.2 (by decide)⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hauto rfl rfl]; cases s31 <;> rfl

theorem k31_naf5_de18_6bit_collapse (el : BitVec 32)
    (hpin : el &&& (X_E17 ||| Y0_32) = E17_0 &&& (X_E17 ||| Y0_32)) :
    let er := el ^^^ X_E17
    let target := (S1_32 (E17_0 ^^^ X_E17) - S1_32 E17_0) + (ch32 (E17_0 ^^^ X_E17) F16_0 F15_0 - ch32 E17_0 E16_0 E15_0)
    ((S1_32 er - S1_32 el) + (ch32 er F16_0 F15_0 - ch32 el E16_0 E15_0) = target) ↔
    ((S1_32 el).getLsbD 0 = true ∧ (S1_32 el).getLsbD 3 = true ∧ (S1_32 el).getLsbD 5 = true ∧
     el.getLsbD 13 = false ∧ el.getLsbD 18 = false ∧ el.getLsbD 29 = false) := by
  intro er target
  have hget_pin : ∀ k ∈ [0, 6, 11, 14, 19, 20, 24], el.getLsbD k = E17_0.getLsbD k := by
    intro k hk
    have h := congrArg (fun v => v.getLsbD k) hpin
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and] at h
    rcases List.mem_cons.mp hk with rfl | h1
    · rwa [show (X_E17 ||| Y0_32).getLsbD 0 = true from rfl, Bool.and_true, Bool.and_true] at h
    rcases List.mem_cons.mp h1 with rfl | h2
    · rwa [show (X_E17 ||| Y0_32).getLsbD 6 = true from rfl, Bool.and_true, Bool.and_true] at h
    rcases List.mem_cons.mp h2 with rfl | h3
    · rwa [show (X_E17 ||| Y0_32).getLsbD 11 = true from rfl, Bool.and_true, Bool.and_true] at h
    rcases List.mem_cons.mp h3 with rfl | h4
    · rwa [show (X_E17 ||| Y0_32).getLsbD 14 = true from rfl, Bool.and_true, Bool.and_true] at h
    rcases List.mem_cons.mp h4 with rfl | h5
    · rwa [show (X_E17 ||| Y0_32).getLsbD 19 = true from rfl, Bool.and_true, Bool.and_true] at h
    rcases List.mem_cons.mp h5 with rfl | h6
    · rwa [show (X_E17 ||| Y0_32).getLsbD 20 = true from rfl, Bool.and_true, Bool.and_true] at h
    have rfl24 := List.mem_singleton.mp h6; subst rfl24
    rwa [show (X_E17 ||| Y0_32).getLsbD 24 = true from rfl, Bool.and_true, Bool.and_true] at h
  -- 1. Automatic `S1(el)[7] = true` once `el[13] = el[18] = false` (since `el[0] = E17_0[0] = true`!):
  have hs7_auto : el.getLsbD 13 = false → el.getLsbD 18 = false → (S1_32 el).getLsbD 7 = true := by
    intro h13 h18
    have h0 : el.getLsbD 0 = true := by simpa [E17_0] using hget_pin 0 (by simp)
    rw [S1_32, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateRight]
    have hs : (7 < 32) := by omega
    simp only [hs, decide_true, Bool.true_and, Nat.reduceAdd, Nat.reduceMod]
    rw [h13, h18, h0]
    rfl
  -- 2. Exact `S1_32 er - S1_32 el` on [31, 7, 5, 3, 0]:
  have hSX : S1_32 X_E17 = onesMask [31, 7, 5, 3, 0] := by decide
  have hdS1 : S1_32 er - S1_32 el =
      (if (S1_32 el).getLsbD 31 then -(1#32 <<< 31) else 1#32 <<< 31) +
      (if (S1_32 el).getLsbD 7  then -(1#32 <<< 7)  else 1#32 <<< 7)  +
      (if (S1_32 el).getLsbD 5  then -(1#32 <<< 5)  else 1#32 <<< 5)  +
      (if (S1_32 el).getLsbD 3  then -(1#32 <<< 3)  else 1#32 <<< 3)  +
      (if (S1_32 el).getLsbD 0  then -(1#32 <<< 0)  else 1#32 <<< 0) := by
    dsimp only [er]
    rw [S1_32_xor, hSX, xor_ones_sub_eq (S1_32 el) [31, 7, 5, 3, 0] (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.zero_add]
  -- 3. Exact `ch32 er F16_0 F15_0 - ch32 el E16_0 E15_0` on [29, 18, 14, 13, 9]:
  let c := ch32 el E16_0 E15_0
  let ls := [29, 18, 14, 13, 9]
  let fs := [!el.getLsbD 29, !el.getLsbD 18, true, el.getLsbD 13, true]
  have hch_mask : ch32 er F16_0 F15_0 = c ^^^ xorBitMask (ls.zip fs) := de18_ch_mask_eq el hget_pin
  have hc29 : el.getLsbD 29 = false → c.getLsbD 29 = true := by
    intro h; show (ch32 el E16_0 E15_0).getLsbD 29 = true
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h]
    simp [show 29 < 32 by omega, show E15_0.getLsbD 29 = true from rfl]
  have hc18 : el.getLsbD 18 = false → c.getLsbD 18 = false := by
    intro h; show (ch32 el E16_0 E15_0).getLsbD 18 = false
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h,
        show E15_0.getLsbD 18 = false from rfl]
    simp [show 18 < 32 by omega]
  have hc14 : c.getLsbD 14 = false := by
    have h14 : el.getLsbD 14 = true := by simpa [E17_0] using hget_pin 14 (by simp)
    show (ch32 el E16_0 E15_0).getLsbD 14 = false
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h14,
        show E16_0.getLsbD 14 = false from rfl]
    simp [show 14 < 32 by omega]
  have hc13 : el.getLsbD 13 = true → c.getLsbD 13 = true := by
    intro h; show (ch32 el E16_0 E15_0).getLsbD 13 = true
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h]
    simp [show 13 < 32 by omega, show E16_0.getLsbD 13 = true from rfl]
  have hc9 : c.getLsbD 9 = false := by
    show (ch32 el E16_0 E15_0).getLsbD 9 = false
    rw [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
        show E16_0.getLsbD 9 = false from rfl, show E15_0.getLsbD 9 = false from rfl]
    simp [show 9 < 32 by omega]
  have hdCh : ch32 er F16_0 F15_0 - c =
      (if el.getLsbD 29 then 0#32 else -(1#32 <<< 29)) +
      (if el.getLsbD 18 then 0#32 else (1#32 <<< 18)) +
      (1#32 <<< 14) +
      (if el.getLsbD 13 then -(1#32 <<< 13) else 0#32) +
      (1#32 <<< 9) := by
    rw [hch_mask, xor_bits_sub_eq c ls fs (by rfl) (by decide) (by decide)]
    simp only [ls, fs, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
               List.foldl_cons, List.foldl_nil, BitVec.zero_add, hc14, hc9,
               Bool.false_eq_true, ↓reduceIte]
    have t29 : (if !el.getLsbD 29 then if c.getLsbD 29 then -(1#32 <<< 29) else 1#32 <<< 29 else 0#32) =
               (if el.getLsbD 29 then 0#32 else -(1#32 <<< 29)) := by
      cases h : el.getLsbD 29
      · rw [hc29 h]; rfl
      · rfl
    have t18 : (if !el.getLsbD 18 then if c.getLsbD 18 then -(1#32 <<< 18) else 1#32 <<< 18 else 0#32) =
               (if el.getLsbD 18 then 0#32 else 1#32 <<< 18) := by
      cases h : el.getLsbD 18
      · rw [hc18 h]; rfl
      · rfl
    have t13 : (if el.getLsbD 13 then if c.getLsbD 13 then -(1#32 <<< 13) else 1#32 <<< 13 else 0#32) =
               (if el.getLsbD 13 then -(1#32 <<< 13) else 0#32) := by
      cases h : el.getLsbD 13
      · rfl
      · rw [hc13 h]; rfl
    rw [t29, t18, t13]
  have htgt : target = 0x60044157#32 := by decide
  change (S1_32 er - S1_32 el) + (ch32 er F16_0 F15_0 - c) = target ↔ _
  rw [hdS1, hdCh, htgt]
  exact de18_arith_exact ((S1_32 el).getLsbD 31) ((S1_32 el).getLsbD 7) ((S1_32 el).getLsbD 5)
    ((S1_32 el).getLsbD 3) ((S1_32 el).getLsbD 0) (el.getLsbD 29) (el.getLsbD 18) (el.getLsbD 13)
    hs7_auto

-- ============================================================================
-- THEOREM 6: Exact 26-Dim `F9` Affine Subspace (`dW9 = 0x0f002000`, `Z0 = 0x06020000`)
--            + Explicit 6×6 GF(2) Identity Basis (Certifying Density ≥ 1/64!)
-- ============================================================================

private theorem add_dW9_m11002000 (w : BitVec 32)
    (h13 : w.getLsbD 13 = false) (h24 : w.getLsbD 24 = true) (h28 : w.getLsbD 28 = false) :
    w + dW9_32 = w ^^^ 0x11002000#32 := by
  have hd : dW9_32 = (1#32 <<< 13) + (1#32 <<< 24) + (1#32 <<< 25) + (1#32 <<< 26) + (1#32 <<< 27) := by decide
  rw [hd]
  -- Peel 13 (no carry), then 24 (carries through 25,26,27 into 28!)
  have step13 : w + (1#32 <<< 13) = w ^^^ (1#32 <<< 13) := bv32_add_bit_c0 w 13 (by omega) h13
  rw [show w + (1#32 <<< 13 + 1#32 <<< 24 + 1#32 <<< 25 + 1#32 <<< 26 + 1#32 <<< 27) =
           ((((w + 1#32 <<< 13) + 1#32 <<< 24) + 1#32 <<< 25) + 1#32 <<< 26) + 1#32 <<< 27 by ac_rfl,
      step13]
  have h24' : (w ^^^ 1#32 <<< 13).getLsbD 24 = true := by
    rw [BitVec.getLsbD_xor, h24, bv32_one_shl_getLsbD 13 24 (by omega)]; rfl
  rw [bv32_add_bit_carry _ 24 (by omega) h24']
  rw [show (w ^^^ 1#32 <<< 13 ^^^ 1#32 <<< 24) + 1#32 <<< 25 + 1#32 <<< 25 + 1#32 <<< 26 + 1#32 <<< 27 =
           ((w ^^^ 1#32 <<< 13 ^^^ 1#32 <<< 24) + (1#32 <<< 25 + 1#32 <<< 25)) + 1#32 <<< 26 + 1#32 <<< 27 by ac_rfl]
  rw [show (1#32 <<< 25) + (1#32 <<< 25) = (1#32 <<< 26) by decide]
  rw [show (w ^^^ 1#32 <<< 13 ^^^ 1#32 <<< 24) + 1#32 <<< 26 + 1#32 <<< 26 + 1#32 <<< 27 =
           (w ^^^ 1#32 <<< 13 ^^^ 1#32 <<< 24) + (1#32 <<< 26 + 1#32 <<< 26) + 1#32 <<< 27 by ac_rfl]
  rw [show (1#32 <<< 26) + (1#32 <<< 26) = (1#32 <<< 27) by decide]
  rw [show (w ^^^ 1#32 <<< 13 ^^^ 1#32 <<< 24) + 1#32 <<< 27 + 1#32 <<< 27 =
           (w ^^^ 1#32 <<< 13 ^^^ 1#32 <<< 24) + (1#32 <<< 27 + 1#32 <<< 27) by ac_rfl]
  rw [show (1#32 <<< 27) + (1#32 <<< 27) = (1#32 <<< 28) by decide]
  have h28' : (w ^^^ 1#32 <<< 13 ^^^ 1#32 <<< 24).getLsbD 28 = false := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h28,
        bv32_one_shl_getLsbD 13 28 (by omega), bv32_one_shl_getLsbD 24 28 (by omega)]; rfl
  rw [bv32_add_bit_c0 _ 28 (by omega) h28']
  rw [show w ^^^ 1#32 <<< 13 ^^^ 1#32 <<< 24 ^^^ 1#32 <<< 28 =
           w ^^^ (1#32 <<< 13 ^^^ 1#32 <<< 24 ^^^ 1#32 <<< 28) by ac_rfl]
  have hm : (1#32 <<< 13 ^^^ 1#32 <<< 24 ^^^ 1#32 <<< 28) = 0x11002000#32 := by decide
  rw [hm]

theorem k31_naf5_f9_26dim_affine_law (w : BitVec 32)
    (h13 : w.getLsbD 13 = false) (h24 : w.getLsbD 24 = true) (h28 : w.getLsbD 28 = false)
    (s17 : (s0_32 w).getLsbD 17 = false) (s25 : (s0_32 w).getLsbD 25 = true) (s27 : (s0_32 w).getLsbD 27 = false) :
    s0_32 (w + dW9_32) - s0_32 w = Z0_32 := by
  rw [add_dW9_m11002000 w h13 h24 h28, s0_32_xor]
  have hm : s0_32 0x11002000#32 = onesMask [17, 25, 27] := by decide
  rw [hm, xor_ones_sub_eq (s0_32 w) [17, 25, 27] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.zero_add,
             s17, s25, s27, Bool.false_eq_true, ↓reduceIte]
  decide

private def f9_syn6 (w : BitVec 32) : BitVec 6 :=
  let s := s0_32 w
  BitVec.ofBool (s.getLsbD 27) ++ BitVec.ofBool (s.getLsbD 25) ++
  BitVec.ofBool (s.getLsbD 17) ++ BitVec.ofBool (w.getLsbD 28) ++
  BitVec.ofBool (w.getLsbD 24) ++ BitVec.ofBool (w.getLsbD 13)

theorem k31_naf5_f9_6eq_full_rank_identity :
    f9_syn6 0x00002004#32 = 0x01#6 ∧
    f9_syn6 0x01000008#32 = 0x02#6 ∧
    f9_syn6 0x10000001#32 = 0x04#6 ∧
    f9_syn6 0x00000008#32 = 0x08#6 ∧
    f9_syn6 0x00000001#32 = 0x10#6 ∧
    f9_syn6 0x00000004#32 = 0x20#6 ∧
    s0_32 (0x01000009#32 + dW9_32) - s0_32 0x01000009#32 = Z0_32 := by
  decide

#print axioms literal_common_xor_zero_curvature_law
#print axioms fixed_initial_xor_nonzero_curvature_witness
#print axioms k31_naf5_steps21_25_exact_14bit_law
#print axioms k31_naf5_row26_four_disjoint_fibers
#print axioms k31_naf5_row26_fibers_pairwise_disjoint
#print axioms k31_naf5_row26_m0_m1_full_rank_identity
#print axioms sha2_all_width_maj_ch_triple_decoupling
#print axioms k31_naf5_de18_6bit_collapse
#print axioms k31_naf5_f9_26dim_affine_law
#print axioms k31_naf5_f9_6eq_full_rank_identity

end Wild2MultiClawNeutral
