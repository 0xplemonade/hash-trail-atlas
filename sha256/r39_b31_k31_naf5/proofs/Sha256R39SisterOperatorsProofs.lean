/-!
# Sha256R39SisterOperatorsProofs

Pure-kernel Lean 4 (core library only: no imports, no Mathlib) for operator-inversion, carry-bridge,
commutator-kernel and schedule-obstruction facts about the SHA-256 primitives, in the setting of the
39-round and 40-round `b = 31` characteristics.  Every statement is over `BitVec w` (mostly `BitVec 32`) with the
unmodified FIPS 180-4 `Sigma0, Sigma1, sigma0, sigma1, Ch, Maj`; every proof is closed by the kernel, and the
`#print axioms` block at the end of the namespace reports only the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

What is proved
1. Carry bridges (Part 1).  `bv_xor_sub_eq_mask_sub_two_and`: `(x ^^^ m) - x = m - 2 * (x &&& m)` over `BitVec w`.
   `modular_carry_bridge_compose`: if `x + d1 = x ^^^ m1`, `x + d2 = x ^^^ m2` and `m1 &&& m2 = 0`, then
   `x + (d1 + d2) = x ^^^ (m1 ^^^ m2)`.  `bv_xor_diff_invariance_mod31`, `maj_diff_invariant_of_mask`,
   `ch_diff_invariant_of_mask`, `carry_bridge_same_xE17`: invariance of the sigma0/sigma1 high-bit difference, of
   the `Maj` difference and of the `Ch` difference under a XOR mask satisfying the stated side conditions.
   `s17_asymmetric_carry_bridge_sound`: one shift `delta` that acts on `W17`, `A17`, `E17L` as three possibly
   different XOR masks `mW, mA, mE` keeps seven listed difference invariants (the conclusion conjuncts) unchanged.
   No hypothesis ties the three masks together.  `s17_carry_bridge_hypercube_compose`: two such shifts with
   pairwise bit-disjoint masks compose to one shift with the XOR of the masks, and all side conditions are
   preserved.
2. Tap bypass.  `s17_tap_bypass_pos/neg`: for `1 <= t <= 30`, adding (subtracting) `2^(t-1) + 2^t` to `W` with
   `(W[t-1], W[t+1]) = (1, 0)` (`(0, 1)`) equals XOR with `2^(t-1) ^^^ 2^(t+1)`; bit `t` is not used.
   `tap_bypass_all12_and_runs18_in_ker`: the 15 listed tap positions (the theorem name keeps its historical
   `12`) and the 18 listed contiguous runs give masks in `ker [s0, s1]`, checked by `decide`.
   `concrete_pairA_xm1_hw108_carry_bridge_4x`: a concrete 12-word state for which none of the 23 listed
   generators is active and for which the four shifts `0, 0xc, 0xfffff000, 0xfffff00c` pass the seven-invariant
   check.  This does not prove that the fibre has no further element.
3. `s0_inv_left`, `s0_inv_right`: `sigma0` is a bijection of `BitVec 32` with an explicit linear inverse.
4. `r40_s7_plus1_mod4_unsat`: the six modular difference equations listed in the hypotheses (the
   `S7(+1) = {8, 9, 11, 16, 24, 25, 39}` support, transcribed from a separate message-expansion analysis) force
   `dW9 = 0`.  Whether that support is the only 7-word support of its kind is not formalized.
5. `comm_ker_complete_classification`: the 12 listed vectors commute (`s0 (s1 v) = s1 (s0 v)`), the listed
   images are exact, and over the 4,096-element span of those 12 vectors exactly 0 / 6 / 8 nonzero members have
   `s0`-image with at most 1 run / exactly 2 runs / Hamming weight at most 3.  That the span is ALL of
   `ker [s0, s1]` is a rank statement that is not proved here.
6. `comm_s0_S0_nilpotent2`, `comm_s0_S1_nilpotent2`, `comm_s1_S1_nilpotent5`: for the commutators
   `[f, g] x = f (g x) ^^^ g (f x)`, `[s0, S0]` and `[s0, S1]` square to zero and `[s1, S1]` has fifth power zero.
   `S0_s0_shared_R11_factor` and `S0_comp_s0_seven_terms`: the `(x ^^^ rotr x 11)` factorization shared by
   `Sigma0` and `sigma0`, and the seven-term expansion of `Sigma0 (sigma0 x)`.
   `sigma1_naf2_carry_focus_family`: `s1 (0x33 <<< b) = 0x001fe000 <<< b` for `b = 0 .. 4`.

Credits: Dariia Porechna (`@dariolina`, Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`; the `b = 31`
Double-Claw line of work), Devon Jonte (`b = 30 -> b = 31` insight and BLAKE3 work), Li et al. (ePrint 2026/1120;
Table 23), Lamb (`@lamb356`), Cyberaxe (`@Jbenisek`), and `@omergoldz` (BLAKE3 work).
-/

namespace Sha256R39SisterOperatorsProofs

-- ============================================================================
-- SECTION 0: FIPS 180-4 SHA-256 primitives and helpers
-- ============================================================================

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := x.rotateRight n

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def H31 : BitVec 32 := 0x80000000#32

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_two_mul {w : Nat} (x : BitVec w) : 2#w * x = x + x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.two_mul]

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

/-- Universal XOR-to-subtraction identity over `BitVec w`:
    `(x ^^^ m) - x = m - 2 * (x &&& m)`. -/
theorem bv_xor_sub_eq_mask_sub_two_and {w : Nat} (x m : BitVec w) :
    (x ^^^ m) - x = m - 2#w * (x &&& m) := by
  let a := x &&& ~~~m
  let b := x &&& m
  let c := m &&& ~~~x
  have hab : a &&& b = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [a, b, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hac : a &&& c = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [a, c, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hbc : b &&& c = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [b, c, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hx : a ^^^ b = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [a, b, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hxm : a ^^^ c = x ^^^ m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [a, c, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hm : b ^^^ c = m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [b, c, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hx_add : x = a + b := by rw [← hx, bitvec_add_xor_disjoint a b hab]
  have hxm_add : x ^^^ m = a + c := by rw [← hxm, bitvec_add_xor_disjoint a c hac]
  have hm_add : m = b + c := by rw [← hm, bitvec_add_xor_disjoint b c hbc]
  change (x ^^^ m) - x = m - 2#w * b
  rw [bv_two_mul b, hxm_add, hx_add, hm_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  have hr1 : a + c + (-a + -b) = c + -b + (a + -a) := by ac_rfl
  have hr2 : b + c + (-b + -b) = c + -b + (b + -b) := by ac_rfl
  rw [hr1, hr2, bv_add_neg_self, bv_add_neg_self]

private theorem bv_rotr_xor (x y : BitVec 32) (n : Nat) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rotr32, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  by_cases h : i < 32 - n % 32 <;> simp [h, hi]

private theorem S0_xor (x y : BitVec 32) : S0 (x ^^^ y) = S0 x ^^^ S0 y := by
  simp only [S0, bv_rotr_xor]; ac_rfl

private theorem S1_xor (x y : BitVec 32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  simp only [S1, bv_rotr_xor]; ac_rfl

private theorem s0_xor (x y : BitVec 32) : s0 (x ^^^ y) = s0 x ^^^ s0 y := by
  simp only [s0, bv_rotr_xor, BitVec.ushiftRight_xor_distrib]; ac_rfl

private theorem s1_xor (x y : BitVec 32) : s1 (x ^^^ y) = s1 x ^^^ s1 y := by
  simp only [s1, bv_rotr_xor, BitVec.ushiftRight_xor_distrib]; ac_rfl

private theorem bv_eq_of_sub_eq {w : Nat} (a b c : BitVec w) (h : b - a = c) : b = a + c := by
  rw [← h, BitVec.sub_eq_add_neg]
  have hr : a + (b + -a) = b + (a + -a) := by ac_rfl
  rw [hr, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_add_cancel {w : Nat} (a b : BitVec w) : (a + b) - a = b := by
  rw [BitVec.sub_eq_add_neg]
  have hr : a + b + -a = b + (a + -a) := by ac_rfl
  rw [hr, bv_add_neg_self, BitVec.add_zero]

-- Helper for GF(2)-linear universal identity via 32 basis vectors:
private def lowBits (x : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 => lowBits x n ^^^ (if x.getLsbD n then BitVec.twoPow 32 n else 0#32)

private theorem lowBits_getLsbD (x : BitVec 32) (n i : Nat) :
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

private theorem lowBits_32 (x : BitVec 32) : lowBits x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [lowBits_getLsbD]
  simp [hi]

private theorem gf2_lin_eq_of_basis (f g : BitVec 32 → BitVec 32)
    (hf0 : f 0#32 = 0#32) (hg0 : g 0#32 = 0#32)
    (hfx : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hgx : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hbasis : ∀ i : Fin 32, f (BitVec.twoPow 32 i.val) = g (BitVec.twoPow 32 i.val)) :
    ∀ x : BitVec 32, f x = g x := by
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
-- PART 1: ASYMMETRIC MULTI-WORD CARRY-BRIDGE AND TAP-BYPASS LAWS
-- ============================================================================

/-- **Theorem 1.1 (disjoint-footprint carry-bridge composition, all widths):**
    Whenever two modular shifts `d1, d2` induce bit-disjoint XOR masks `m1, m2` on a word `x`
    (`x + d1 = x ^^^ m1`, `x + d2 = x ^^^ m2`, `m1 &&& m2 = 0`), their modular sum `d1 + d2`
    induces the XOR mask `m1 ^^^ m2` on `x`. -/
theorem modular_carry_bridge_compose {w : Nat} (x d1 d2 m1 m2 : BitVec w)
    (h1 : x + d1 = x ^^^ m1)
    (h2 : x + d2 = x ^^^ m2)
    (hdisj : m1 &&& m2 = 0#w) :
    x + (d1 + d2) = x ^^^ (m1 ^^^ m2) := by
  have hd1 : d1 = m1 - 2#w * (x &&& m1) := by
    have := bv_sub_add_cancel x d1
    rw [h1, bv_xor_sub_eq_mask_sub_two_and] at this
    exact this.symm
  have hd2 : d2 = m2 - 2#w * (x &&& m2) := by
    have := bv_sub_add_cancel x d2
    rw [h2, bv_xor_sub_eq_mask_sub_two_and] at this
    exact this.symm
  have hm_sum : m1 + m2 = m1 ^^^ m2 := (bitvec_add_xor_disjoint m1 m2 hdisj).symm
  have hxm_disj : (x &&& m1) &&& (x &&& m2) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hdi := congrArg (fun v => v.getLsbD i) hdisj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hdi ⊢
    cases hx : x.getLsbD i <;> cases h1i : m1.getLsbD i <;> cases h2i : m2.getLsbD i <;> simp_all
  have hxm_sum : (x &&& m1) + (x &&& m2) = x &&& (m1 ^^^ m2) := by
    rw [← bitvec_add_xor_disjoint _ _ hxm_disj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases x.getLsbD i <;> cases m1.getLsbD i <;> cases m2.getLsbD i <;> rfl
  have hd12 : d1 + d2 = (m1 ^^^ m2) - 2#w * (x &&& (m1 ^^^ m2)) := by
    rw [hd1, hd2, ← hxm_sum, ← hm_sum]
    simp only [bv_two_mul, BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [← bv_xor_sub_eq_mask_sub_two_and x (m1 ^^^ m2)] at hd12
  exact (bv_eq_of_sub_eq x (x ^^^ (m1 ^^^ m2)) (d1 + d2) hd12.symm).symm

/-- Exact 6-equation `ker(s0m) ∩ ker(s1m)` predicate for `H = 0x80000000` (`b = 31`). -/
def InKerS0S1 (m : BitVec 32) : Prop :=
  (s0 m &&& s0 H31) = 0#32 ∧ (s1 m &&& s1 H31) = 0#32

/-- Universal linear-diff invariance lemma (modulo bit 31 where `+2^31 = -2^31`). -/
theorem bv_xor_diff_invariance_mod31 (a b m : BitVec 32)
    (h : (m &&& b &&& 0x7fffffff#32) = 0#32) :
    ((a ^^^ m) ^^^ b) - (a ^^^ m) = (a ^^^ b) - a := by
  rw [bv_xor_sub_eq_mask_sub_two_and (a ^^^ m) b, bv_xor_sub_eq_mask_sub_two_and a b]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bv_two_mul, bv_two_mul]
  have hmul : ∀ (u : BitVec 32), (u + u).getLsbD i = if i = 0 then false else u.getLsbD (i - 1) := by
    intro u
    have hsh : u + u = u <<< 1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
      have : u.toNat + u.toNat = u.toNat * 2 := by omega
      rw [this]
    rw [hsh, BitVec.getLsbD_shiftLeft]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [hi, hi0]
  rw [hmul, hmul]
  by_cases hi0 : i = 0
  · simp [hi0]
  · simp only [hi0, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_xor]
    have hj : i - 1 < 31 := by omega
    have hdj := congrArg (fun v => v.getLsbD (i - 1)) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hdj
    have h7f : (0x7fffffff#32).getLsbD (i - 1) = true := by
      have : ∀ k : Fin 31, (0x7fffffff#32).getLsbD k.val = true := by decide
      exact this ⟨i - 1, hj⟩
    rw [h7f, Bool.and_true] at hdj
    cases ha : a.getLsbD (i - 1) <;> cases hm : m.getLsbD (i - 1) <;> cases hb : b.getLsbD (i - 1) <;> simp_all

/-- Exact bitwise `dMaj` invariance under flipping `A` by arbitrary carry mask `mA`. -/
theorem maj_diff_invariant_of_mask (A A16L A16R A15L A15R mA : BitVec 32)
    (hC3 : mA &&& ((A16L ^^^ A16R) ^^^ (A15L ^^^ A15R)) = 0#32) :
    maj32 (A ^^^ mA) A16R A15R - maj32 (A ^^^ mA) A16L A15L =
    maj32 A A16R A15R - maj32 A A16L A15L := by
  let flip := mA &&& (A16L ^^^ A15L)
  have hL : maj32 (A ^^^ mA) A16L A15L = maj32 A A16L A15L ^^^ flip := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maj32, flip, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases A.getLsbD i <;> cases mA.getLsbD i <;> cases A16L.getLsbD i <;> cases A15L.getLsbD i <;> rfl
  have hR : maj32 (A ^^^ mA) A16R A15R = maj32 A A16R A15R ^^^ flip := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc := congrArg (fun v => v.getLsbD i) hC3
    simp only [maj32, flip, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hc ⊢
    cases hA : A.getLsbD i <;> cases hm : mA.getLsbD i <;>
    cases h1 : A16L.getLsbD i <;> cases h2 : A16R.getLsbD i <;>
    cases h3 : A15L.getLsbD i <;> cases h4 : A15R.getLsbD i <;> simp_all
  have hdisj : flip &&& (maj32 A A16L A15L ^^^ maj32 A A16R A15R) &&& 0x7fffffff#32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc := congrArg (fun v => v.getLsbD i) hC3
    simp only [maj32, flip, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hc ⊢
    cases hA : A.getLsbD i <;> cases hm : mA.getLsbD i <;>
    cases h1 : A16L.getLsbD i <;> cases h2 : A16R.getLsbD i <;>
    cases h3 : A15L.getLsbD i <;> cases h4 : A15R.getLsbD i <;> simp_all
  rw [hL, hR]
  have hrew : maj32 A A16R A15R ^^^ flip = (maj32 A A16L A15L ^^^ flip) ^^^ (maj32 A A16L A15L ^^^ maj32 A A16R A15R) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases (maj32 A A16L A15L).getLsbD i <;> cases (maj32 A A16R A15R).getLsbD i <;> cases flip.getLsbD i <;> rfl
  have hrew2 : maj32 A A16R A15R = maj32 A A16L A15L ^^^ (maj32 A A16L A15L ^^^ maj32 A A16R A15R) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases (maj32 A A16L A15L).getLsbD i <;> cases (maj32 A A16R A15R).getLsbD i <;> rfl
  rw [hrew, bv_xor_diff_invariance_mod31 _ _ _ hdisj, ← hrew2]

/-- Bitwise `C4` mask (`a + d = b + c` on `(E16L, E16R, E15L, E15R)`). -/
def C4Mask (E16L E16R E15L E15R : BitVec 32) : BitVec 32 :=
  (~~~(E16L ^^^ E16R) &&& ~~~(E15L ^^^ E15R)) ||| (~~~(E16L ^^^ E15L) &&& ~~~(E16R ^^^ E15R))

theorem ch_diff_invariant_of_mask (E17L E17R E16L E16R E15L E15R mE : BitVec 32)
    (hC2 : mE &&& (E17L ^^^ E17R) = 0#32)
    (hC4 : mE &&& ~~~(C4Mask E16L E16R E15L E15R) = 0#32) :
    ch32 (E17R ^^^ mE) E16R E15R - ch32 (E17L ^^^ mE) E16L E15L =
    ch32 E17R E16R E15R - ch32 E17L E16L E15L := by
  let flip := mE &&& (E16L ^^^ E15L)
  have hL : ch32 (E17L ^^^ mE) E16L E15L = ch32 E17L E16L E15L ^^^ flip := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, flip, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases E17L.getLsbD i <;> cases mE.getLsbD i <;> cases E16L.getLsbD i <;> cases E15L.getLsbD i <;> rfl
  have hR : ch32 (E17R ^^^ mE) E16R E15R = ch32 E17R E16R E15R ^^^ flip := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc4 := congrArg (fun v => v.getLsbD i) hC4
    simp only [ch32, flip, C4Mask, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
               BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hc4 ⊢
    cases hER : E17R.getLsbD i <;> cases hm : mE.getLsbD i <;>
    cases h1 : E16L.getLsbD i <;> cases h2 : E16R.getLsbD i <;>
    cases h3 : E15L.getLsbD i <;> cases h4 : E15R.getLsbD i <;> simp_all
  have hdisj : flip &&& (ch32 E17L E16L E15L ^^^ ch32 E17R E16R E15R) &&& 0x7fffffff#32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc2 := congrArg (fun v => v.getLsbD i) hC2
    have hc4 := congrArg (fun v => v.getLsbD i) hC4
    simp only [ch32, flip, C4Mask, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
               BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hc2 hc4 ⊢
    cases hEL : E17L.getLsbD i <;> cases hER : E17R.getLsbD i <;> cases hm : mE.getLsbD i <;>
    cases h1 : E16L.getLsbD i <;> cases h2 : E16R.getLsbD i <;>
    cases h3 : E15L.getLsbD i <;> cases h4 : E15R.getLsbD i <;> simp_all
  rw [hL, hR]
  have hrew : ch32 E17R E16R E15R ^^^ flip = (ch32 E17L E16L E15L ^^^ flip) ^^^ (ch32 E17L E16L E15L ^^^ ch32 E17R E16R E15R) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases (ch32 E17L E16L E15L).getLsbD i <;> cases (ch32 E17R E16R E15R).getLsbD i <;> cases flip.getLsbD i <;> rfl
  have hrew2 : ch32 E17R E16R E15R = ch32 E17L E16L E15L ^^^ (ch32 E17L E16L E15L ^^^ ch32 E17R E16R E15R) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases (ch32 E17L E16L E15L).getLsbD i <;> cases (ch32 E17R E16R E15R).getLsbD i <;> rfl
  rw [hrew, bv_xor_diff_invariance_mod31 _ _ _ hdisj, ← hrew2]

/-- Auxiliary lemma: `E17L + delta = E17L ^^^ mE` and `mE &&& xE17 = 0` imply
    `E17R + delta = E17R ^^^ mE` and exact `xE17` preservation. -/
theorem carry_bridge_same_xE17 (E17L E17R delta mE : BitVec 32)
    (hE : E17L + delta = E17L ^^^ mE)
    (hC2 : mE &&& (E17L ^^^ E17R) = 0#32) :
    E17R + delta = E17R ^^^ mE ∧ (E17L + delta) ^^^ (E17R + delta) = E17L ^^^ E17R := by
  have hEL_eq_ER_on_mE : E17L &&& mE = E17R &&& mE := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc := congrArg (fun v => v.getLsbD i) hC2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hc ⊢
    cases h1 : E17L.getLsbD i <;> cases h2 : E17R.getLsbD i <;> cases hm : mE.getLsbD i <;> simp_all
  have hdelta : delta = mE - 2#32 * (E17L &&& mE) := by
    have := bv_sub_add_cancel E17L delta
    rw [hE, bv_xor_sub_eq_mask_sub_two_and] at this
    exact this.symm
  have hER : E17R + delta = E17R ^^^ mE := by
    rw [hdelta, hEL_eq_ER_on_mE, ← bv_xor_sub_eq_mask_sub_two_and E17R mE]
    exact (bv_eq_of_sub_eq E17R (E17R ^^^ mE) ((E17R ^^^ mE) - E17R) rfl).symm
  refine ⟨hER, ?_⟩
  rw [hE, hER]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases E17L.getLsbD i <;> cases E17R.getLsbD i <;> cases mE.getLsbD i <;> rfl

/-- **Theorem 1.2 (asymmetric multi-word carry-bridge soundness):**
    Over the unmodified FIPS 180-4 `BitVec 32` functions, any modular shift `delta` that induces possibly
    different XOR masks `mW, mA, mE` on `W17, A17, E17L` (the hypotheses do not assume the equal-bit lock
    `W17[b] = A17[b] = E17[b]`) preserves the seven listed difference invariants (the conclusion conjuncts)
    simultaneously, provided the side conditions `hKer, hA31, hC2 .. hC5` hold. -/
theorem s17_asymmetric_carry_bridge_sound
    (W17 A17 A16L A16R A15L A15R E17L E17R E16L E16R E15L E15R delta mW mA mE : BitVec 32)
    (hW : W17 + delta = W17 ^^^ mW)
    (hA : A17 + delta = A17 ^^^ mA)
    (hE : E17L + delta = E17L ^^^ mE)
    (hKer : InKerS0S1 mW)
    (hA31 : mA.getLsbD 31 = false)
    (hC3 : mA &&& ((A16L ^^^ A16R) ^^^ (A15L ^^^ A15R)) = 0#32)
    (hC2 : mE &&& (E17L ^^^ E17R) = 0#32)
    (hC4 : mE &&& ~~~(C4Mask E16L E16R E15L E15R) = 0#32)
    (hC5 : S1 mE &&& S1 (E17L ^^^ E17R) &&& 0x7fffffff#32 = 0#32) :
    (s0 ((W17 + delta) ^^^ H31) - s0 (W17 + delta) = s0 (W17 ^^^ H31) - s0 W17) ∧
    (s1 ((W17 + delta) ^^^ H31) - s1 (W17 + delta) = s1 (W17 ^^^ H31) - s1 W17) ∧
    ((A17 + delta).getLsbD 31 = A17.getLsbD 31) ∧
    (maj32 (A17 + delta) A16R A15R - maj32 (A17 + delta) A16L A15L =
     maj32 A17 A16R A15R - maj32 A17 A16L A15L) ∧
    ((E17L + delta) ^^^ (E17R + delta) = E17L ^^^ E17R) ∧
    (S1 (E17R + delta) - S1 (E17L + delta) = S1 E17R - S1 E17L) ∧
    (ch32 (E17R + delta) E16R E15R - ch32 (E17L + delta) E16L E15L =
     ch32 E17R E16R E15R - ch32 E17L E16L E15L) := by
  have hER := carry_bridge_same_xE17 E17L E17R delta mE hE hC2
  refine ⟨?_, ?_, ?_, ?_, hER.2, ?_, ?_⟩
  · rw [hW, s0_xor, s0_xor, s0_xor]
    have h0 : s0 mW &&& s0 H31 &&& 0x7fffffff#32 = 0#32 := by rw [hKer.1]; decide
    exact bv_xor_diff_invariance_mod31 (s0 W17) (s0 H31) (s0 mW) h0
  · rw [hW, s1_xor, s1_xor, s1_xor]
    have h1 : s1 mW &&& s1 H31 &&& 0x7fffffff#32 = 0#32 := by rw [hKer.2]; decide
    exact bv_xor_diff_invariance_mod31 (s1 W17) (s1 H31) (s1 mW) h1
  · rw [hA, BitVec.getLsbD_xor, hA31, Bool.xor_false]
  · rw [hA]
    exact maj_diff_invariant_of_mask A17 A16L A16R A15L A15R mA hC3
  · rw [hE, hER.1]
    have hER_rw : E17R ^^^ mE = (E17L ^^^ mE) ^^^ (E17L ^^^ E17R) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]
      cases E17L.getLsbD i <;> cases E17R.getLsbD i <;> cases mE.getLsbD i <;> rfl
    have hER_rw2 : E17R = E17L ^^^ (E17L ^^^ E17R) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor]
      cases E17L.getLsbD i <;> cases E17R.getLsbD i <;> rfl
    rw [hER_rw, S1_xor, S1_xor]
    have hs := bv_xor_diff_invariance_mod31 (S1 E17L) (S1 (E17L ^^^ E17R)) (S1 mE) hC5
    rw [← S1_xor E17L (E17L ^^^ E17R), ← hER_rw2] at hs
    exact hs
  · rw [hE, hER.1]
    exact ch_diff_invariant_of_mask E17L E17R E16L E16R E15L E15R mE hC2 hC4

/-- **Theorem 1.3 (carry-bridge hypercube composition):**
    Composing two word-wise mask-disjoint carry-bridge shifts `d1, d2` produces a carry-bridge
    shift `d1 + d2` with masks `(mW1 ^^^ mW2, mA1 ^^^ mA2, mE1 ^^^ mE2)`, and every side condition is
    preserved for the combined masks. -/
theorem s17_carry_bridge_hypercube_compose
    (W17 A17 A16L A16R A15L A15R E17L E17R E16L E16R E15L E15R : BitVec 32)
    (d1 d2 mW1 mW2 mA1 mA2 mE1 mE2 : BitVec 32)
    (hW1 : W17 + d1 = W17 ^^^ mW1) (hW2 : W17 + d2 = W17 ^^^ mW2) (hWd : mW1 &&& mW2 = 0#32)
    (hA1 : A17 + d1 = A17 ^^^ mA1) (hA2 : A17 + d2 = A17 ^^^ mA2) (hAd : mA1 &&& mA2 = 0#32)
    (hE1 : E17L + d1 = E17L ^^^ mE1) (hE2 : E17L + d2 = E17L ^^^ mE2) (hEd : mE1 &&& mE2 = 0#32)
    (hK1 : InKerS0S1 mW1) (hK2 : InKerS0S1 mW2)
    (hA31_1 : mA1.getLsbD 31 = false) (hA31_2 : mA2.getLsbD 31 = false)
    (hC3_1 : mA1 &&& ((A16L ^^^ A16R) ^^^ (A15L ^^^ A15R)) = 0#32)
    (hC3_2 : mA2 &&& ((A16L ^^^ A16R) ^^^ (A15L ^^^ A15R)) = 0#32)
    (hC2_1 : mE1 &&& (E17L ^^^ E17R) = 0#32) (hC2_2 : mE2 &&& (E17L ^^^ E17R) = 0#32)
    (hC4_1 : mE1 &&& ~~~(C4Mask E16L E16R E15L E15R) = 0#32)
    (hC4_2 : mE2 &&& ~~~(C4Mask E16L E16R E15L E15R) = 0#32)
    (hC5_1 : S1 mE1 &&& S1 (E17L ^^^ E17R) &&& 0x7fffffff#32 = 0#32)
    (hC5_2 : S1 mE2 &&& S1 (E17L ^^^ E17R) &&& 0x7fffffff#32 = 0#32) :
    (W17 + (d1 + d2) = W17 ^^^ (mW1 ^^^ mW2)) ∧
    (A17 + (d1 + d2) = A17 ^^^ (mA1 ^^^ mA2)) ∧
    (E17L + (d1 + d2) = E17L ^^^ (mE1 ^^^ mE2)) ∧
    InKerS0S1 (mW1 ^^^ mW2) ∧
    (mA1 ^^^ mA2).getLsbD 31 = false ∧
    ((mA1 ^^^ mA2) &&& ((A16L ^^^ A16R) ^^^ (A15L ^^^ A15R)) = 0#32) ∧
    ((mE1 ^^^ mE2) &&& (E17L ^^^ E17R) = 0#32) ∧
    ((mE1 ^^^ mE2) &&& ~~~(C4Mask E16L E16R E15L E15R) = 0#32) ∧
    (S1 (mE1 ^^^ mE2) &&& S1 (E17L ^^^ E17R) &&& 0x7fffffff#32 = 0#32) := by
  have hAndXorZero : ∀ (u v c : BitVec 32), u &&& c = 0#32 → v &&& c = 0#32 → (u ^^^ v) &&& c = 0#32 := by
    intro u v c hu hv
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun z => z.getLsbD i) hu
    have h2 := congrArg (fun z => z.getLsbD i) hv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 ⊢
    cases hu1 : u.getLsbD i <;> cases hv1 : v.getLsbD i <;> cases hc1 : c.getLsbD i <;> simp_all
  refine ⟨modular_carry_bridge_compose W17 d1 d2 mW1 mW2 hW1 hW2 hWd,
          modular_carry_bridge_compose A17 d1 d2 mA1 mA2 hA1 hA2 hAd,
          modular_carry_bridge_compose E17L d1 d2 mE1 mE2 hE1 hE2 hEd,
          ⟨by rw [s0_xor]; exact hAndXorZero _ _ _ hK1.1 hK2.1,
           by rw [s1_xor]; exact hAndXorZero _ _ _ hK1.2 hK2.2⟩,
          by rw [BitVec.getLsbD_xor, hA31_1, hA31_2]; rfl,
          hAndXorZero _ _ _ hC3_1 hC3_2,
          hAndXorZero _ _ _ hC2_1 hC2_2,
          hAndXorZero _ _ _ hC4_1 hC4_2,
          ?_⟩
  rw [S1_xor]
  have hC5_1' : S1 mE1 &&& (S1 (E17L ^^^ E17R) &&& 0x7fffffff#32) = 0#32 := by
    rw [← BitVec.and_assoc]; exact hC5_1
  have hC5_2' : S1 mE2 &&& (S1 (E17L ^^^ E17R) &&& 0x7fffffff#32) = 0#32 := by
    rw [← BitVec.and_assoc]; exact hC5_2
  rw [BitVec.and_assoc]
  exact hAndXorZero _ _ _ hC5_1' hC5_2'

private theorem tap_bypass_arith_pos : ∀ k : Fin 30,
    (BitVec.twoPow 32 k.val ^^^ BitVec.twoPow 32 (k.val + 2)) - 2#32 * BitVec.twoPow 32 k.val =
      BitVec.twoPow 32 k.val + BitVec.twoPow 32 (k.val + 1) := by
  decide

private theorem tap_bypass_arith_neg : ∀ k : Fin 30,
    (BitVec.twoPow 32 k.val ^^^ BitVec.twoPow 32 (k.val + 2)) - 2#32 * BitVec.twoPow 32 (k.val + 2) =
      -(BitVec.twoPow 32 k.val + BitVec.twoPow 32 (k.val + 1)) := by
  decide

/-- **Theorem 1.4 (tap-bypass laws, positive and negative):**
    For any `t` with `1 ≤ t ≤ 30`, adding `2^{t-1} + 2^t` when `(W[t-1], W[t+1]) = (true, false)` produces the
    XOR mask `{t-1, t+1}`; subtracting it when `(W[t-1], W[t+1]) = (false, true)` produces the same mask.
    The value of bit `t` of `W` is irrelevant (for `W[t] = 1` the middle bit carries `0b011 + 0b011 = 0b110`
    and stays set), so the statements have no hypothesis on `W[t]`. -/
theorem s17_tap_bypass_pos (W : BitVec 32) (t : Nat) (ht1 : 1 ≤ t) (ht2 : t ≤ 30)
    (hb0 : W.getLsbD (t - 1) = true)
    (hb2 : W.getLsbD (t + 1) = false) :
    W + (BitVec.twoPow 32 (t - 1) + BitVec.twoPow 32 t) =
      W ^^^ (BitVec.twoPow 32 (t - 1) ^^^ BitVec.twoPow 32 (t + 1)) := by
  let k : Fin 30 := ⟨t - 1, by omega⟩
  have hk1 : k.val + 1 = t := by dsimp [k]; omega
  have hk2 : k.val + 2 = t + 1 := by dsimp [k]; omega
  let m := BitVec.twoPow 32 k.val ^^^ BitVec.twoPow 32 (k.val + 2)
  have hWm : W &&& m = BitVec.twoPow 32 k.val := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [m, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
    by_cases h1 : k.val = i
    · subst h1
      have hne : ¬ (k.val + 2 = k.val) := by omega
      have hlt : k.val < 32 := by omega
      simp only [hlt, decide_true, hne, decide_false, Bool.and_false, Bool.xor_false, Bool.and_true]
      simpa [k] using hb0
    · by_cases h2 : k.val + 2 = i
      · subst h2
        have hlt : k.val + 2 < 32 := by omega
        simp only [hlt, decide_true, h1, decide_false, Bool.and_false, Bool.false_xor, Bool.and_true]
        simpa [k, hk2] using hb2
      · simp [h1, h2]
  have hsub := bv_xor_sub_eq_mask_sub_two_and W m
  rw [hWm, tap_bypass_arith_pos k] at hsub
  have hres := (bv_eq_of_sub_eq W (W ^^^ m) _ hsub).symm
  simpa [m, k, hk1, hk2] using hres

theorem s17_tap_bypass_neg (W : BitVec 32) (t : Nat) (ht1 : 1 ≤ t) (ht2 : t ≤ 30)
    (hb0 : W.getLsbD (t - 1) = false)
    (hb2 : W.getLsbD (t + 1) = true) :
    W - (BitVec.twoPow 32 (t - 1) + BitVec.twoPow 32 t) =
      W ^^^ (BitVec.twoPow 32 (t - 1) ^^^ BitVec.twoPow 32 (t + 1)) := by
  let k : Fin 30 := ⟨t - 1, by omega⟩
  have hk1 : k.val + 1 = t := by dsimp [k]; omega
  have hk2 : k.val + 2 = t + 1 := by dsimp [k]; omega
  let m := BitVec.twoPow 32 k.val ^^^ BitVec.twoPow 32 (k.val + 2)
  have hWm : W &&& m = BitVec.twoPow 32 (k.val + 2) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [m, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
    by_cases h1 : k.val = i
    · subst h1
      have hne : ¬ (k.val + 2 = k.val) := by omega
      have hlt : k.val < 32 := by omega
      simp only [hlt, decide_true, hne, decide_false, Bool.and_false, Bool.xor_false, Bool.and_true]
      simpa [k] using hb0
    · by_cases h2 : k.val + 2 = i
      · subst h2
        have hlt : k.val + 2 < 32 := by omega
        simp only [hlt, decide_true, h1, decide_false, Bool.and_false, Bool.false_xor, Bool.and_true]
        simpa [k, hk2] using hb2
      · simp [h1, h2]
  have hsub := bv_xor_sub_eq_mask_sub_two_and W m
  rw [hWm, tap_bypass_arith_neg k] at hsub
  have hres := (bv_eq_of_sub_eq W (W ^^^ m) _ hsub).symm
  rw [BitVec.sub_eq_add_neg]
  simpa [m, k, hk1, hk2] using hres

/-- **Theorem 1.5 (listed tap masks and contiguous runs lie in `ker(s0m) ∩ ker(s1m)`):** for each of the
    15 positions in `allBypassTaps` the mask `2^(t-1) ^^^ 2^(t+1)` and for each of the 18 pairs in
    `allMultiBitRuns` the contiguous run of `len + 1` ones starting at bit `start` lies in the kernel. -/
def inKerS0S1Bool (m : BitVec 32) : Bool :=
  ((s0 m &&& s0 H31) == 0#32) && ((s1 m &&& s1 H31) == 0#32)

def allBypassTaps : List Nat := [1, 3, 6, 7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 27, 29]

def allMultiBitRuns : List (Nat × Nat) :=
  [(4,1),(11,1),(12,1),(17,1),(18,1),(25,1),
   (6,2),(11,2),(17,2),
   (5,3),(6,3),
   (4,4),(5,4),(16,4),
   (4,5),(15,5),(16,5),
   (15,6)]

theorem tap_bypass_all12_and_runs18_in_ker :
    (allBypassTaps.all (fun t => inKerS0S1Bool (BitVec.twoPow 32 (t - 1) ^^^ BitVec.twoPow 32 (t + 1))) = true) ∧
    (allMultiBitRuns.all (fun p => inKerS0S1Bool (((1#32 <<< (p.2 + 1)) - 1#32) <<< p.1)) = true) := by
  decide

/-- **Theorem 1.6 (concrete 12-word witness):** for the listed state, none of the 23 generators is
    `lambV1Active`, the four shifts `d ∈ {0, 0xc, 0xfffff000, 0xfffff00c}` pass `checkS17Fiber`, and the
    stated XOR-mask identities hold for `d = 0xc` and `d = 0xfffff000`.  (The statement does not by itself
    prove that these four are the only elements of the fibre.) -/
def checkS17Fiber (W17 A17 A16L A16R A15L A15R E17L E17R E16L E16R E15L E15R d : BitVec 32) : Bool :=
  let Wp := W17 + d
  let Ap := A17 + d
  let ELp := E17L + d
  let ERp := E17R + d
  ((s0 (Wp ^^^ H31) - s0 Wp) == (s0 (W17 ^^^ H31) - s0 W17)) &&
  ((s1 (Wp ^^^ H31) - s1 Wp) == (s1 (W17 ^^^ H31) - s1 W17)) &&
  (Ap.getLsbD 31 == A17.getLsbD 31) &&
  ((maj32 Ap A16R A15R - maj32 Ap A16L A15L) == (maj32 A17 A16R A15R - maj32 A17 A16L A15L)) &&
  ((ELp ^^^ ERp) == (E17L ^^^ E17R)) &&
  ((S1 ERp - S1 ELp) == (S1 E17R - S1 E17L)) &&
  ((ch32 ERp E16R E15R - ch32 ELp E16L E15L) == (ch32 E17R E16R E15R - ch32 E17L E16L E15L))

def lambV1Generators : List (BitVec 32) := [
  1#32 <<< 0, 1#32 <<< 2, 1#32 <<< 4, 1#32 <<< 5, 1#32 <<< 7, 1#32 <<< 9,
  1#32 <<< 11, 1#32 <<< 12, 1#32 <<< 13, 1#32 <<< 15, 1#32 <<< 17, 1#32 <<< 18,
  1#32 <<< 19, 1#32 <<< 21, 1#32 <<< 23, 1#32 <<< 25, 1#32 <<< 26, 1#32 <<< 28,
  1#32 <<< 30,
  (1#32 <<< 10) ||| (1#32 <<< 27), (1#32 <<< 3) ||| (1#32 <<< 14),
  (1#32 <<< 22) ||| (1#32 <<< 29), (1#32 <<< 1) ||| (1#32 <<< 24)
]

def lambV1Active (W17 A17 A16L A16R A15L A15R E17L E17R E16L E16R E15L E15R m : BitVec 32) : Bool :=
  (((W17 ^^^ A17) &&& m) == 0#32) &&
  (((W17 ^^^ E17L) &&& m) == 0#32) &&
  (((E17L ^^^ E17R) &&& m) == 0#32) &&
  ((((A16L ^^^ A16R) ^^^ (A15L ^^^ A15R)) &&& m) == 0#32) &&
  ((m &&& ~~~(C4Mask E16L E16R E15L E15R)) == 0#32) &&
  ((S1 m &&& S1 (E17L ^^^ E17R) &&& 0x7fffffff#32) == 0#32)

theorem concrete_pairA_xm1_hw108_carry_bridge_4x :
    let W17  := 0x253b38ce#32
    let A17  := 0xdbcca7b0#32
    let A16L := 0x876fe1fa#32; let A16R := 0x816de1fa#32
    let A15L := 0x8eac73db#32; let A15R := 0xaea0721b#32
    let E17L := 0xf00fddc3#32; let E17R := 0xf10795c2#32
    let E16L := 0xdfc0f921#32; let E16R := 0xdfc0db21#32
    let E15L := 0x7560caea#32; let E15R := 0x5564caea#32
    (lambV1Generators.all (fun m => !lambV1Active W17 A17 A16L A16R A15L A15R E17L E17R E16L E16R E15L E15R m) = true) ∧
    ([0x00000000#32, 0x0000000c#32, 0xfffff000#32, 0xfffff00c#32].all
      (fun d => checkS17Fiber W17 A17 A16L A16R A15L A15R E17L E17R E16L E16R E15L E15R d) = true) ∧
    (((W17 + 0x0000000c#32) ^^^ W17 = 0x00000014#32) ∧
     ((A17 + 0x0000000c#32) ^^^ A17 = 0x0000000c#32) ∧
     ((E17L + 0x0000000c#32) ^^^ E17L = 0x0000000c#32) ∧
     ((W17 + 0xfffff000#32) ^^^ W17 = 0x00001000#32) ∧
     ((A17 + 0xfffff000#32) ^^^ A17 = 0x00003000#32) ∧
     ((E17L + 0xfffff000#32) ^^^ E17L = 0x00001000#32)) := by
  decide

-- ============================================================================
-- PART 2: s0 INVERSE, R=40 S7(+1) OBSTRUCTION, ker([s0, s1]) CLASSIFICATION
-- ============================================================================

/-- Exact pure-kernel GF(2) inverse of `s0 : BitVec 32 → BitVec 32` via its 32 column vectors. -/
private def s0InvCols : Array (BitVec 32) := #[
  0x185744e9#32, 0x30ae89d2#32, 0x615d13a4#32, 0xdaed63a1#32,
  0x9cd03a8e#32, 0x08fdcc39#32, 0x11fb9872#32, 0x23f730e4#32,
  0x5fb92521#32, 0xbf724a42#32, 0x57ee6948#32, 0xafdcd290#32,
  0x76b358ec#32, 0xf531f531#32, 0xc36917ae#32, 0xb78f9679#32,
  0x4615d13e#32, 0x947ce695#32, 0x19a4740f#32, 0x2b1facf7#32,
  0x4e681d07#32, 0x84877ee7#32, 0x385344eb#32, 0x70a689d6#32,
  0xf91a5745#32, 0xc36917af#32, 0xb78f967b#32, 0x4615d13a#32,
  0x8c2ba274#32, 0x290afdcd#32, 0x4a42bf73#32, 0x94857ee6#32
]

def s0Inv (y : BitVec 32) : BitVec 32 :=
  (List.range 32).foldl (fun acc i =>
    if y.getLsbD i then acc ^^^ (s0InvCols.getD i 0#32) else acc) 0#32

private theorem s0Inv_xor (x y : BitVec 32) : s0Inv (x ^^^ y) = s0Inv x ^^^ s0Inv y := by
  have hgen : ∀ (xs : List Nat) (a b : BitVec 32),
      xs.foldl (fun acc i => if (a ^^^ b).getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32 =
      xs.foldl (fun acc i => if a.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32 ^^^
      xs.foldl (fun acc i => if b.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32 := by
    intro xs
    induction xs with
    | nil => intro a b; simp
    | cons k tl ih =>
      intro a b
      have hstep : ∀ (u : BitVec 32),
          (k :: tl).foldl (fun acc i => if u.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32 =
          (if u.getLsbD k then s0InvCols.getD k 0#32 else 0#32) ^^^
          tl.foldl (fun acc i => if u.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32 := by
        intro u
        have hstep_gen : ∀ (l : List Nat) (init : BitVec 32),
            l.foldl (fun acc i => if u.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) init =
            init ^^^ l.foldl (fun acc i => if u.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32 := by
          intro l
          induction l with
          | nil => intro init; simp
          | cons m ms ihm =>
            intro init
            simp only [List.foldl_cons]
            by_cases hm : u.getLsbD m = true
            · simp only [hm, ↓reduceIte, BitVec.zero_xor]
              rw [ihm (init ^^^ s0InvCols.getD m 0#32), ihm (s0InvCols.getD m 0#32)]
              ac_rfl
            · simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte]
              exact ihm init
        simp only [List.foldl_cons]
        by_cases hk : u.getLsbD k = true
        · simp only [hk, ↓reduceIte, BitVec.zero_xor]
          exact hstep_gen tl (s0InvCols.getD k 0#32)
        · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, BitVec.zero_xor]
      rw [hstep (a ^^^ b), hstep a, hstep b, ih a b, BitVec.getLsbD_xor]
      cases a.getLsbD k <;> cases b.getLsbD k
      · simp
      · simp; ac_rfl
      · simp; ac_rfl
      · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, BitVec.zero_xor]
        have hr : (s0InvCols.getD k 0#32 ^^^
                    tl.foldl (fun acc i => if a.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32) ^^^
                  (s0InvCols.getD k 0#32 ^^^
                    tl.foldl (fun acc i => if b.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32) =
                  (s0InvCols.getD k 0#32 ^^^ s0InvCols.getD k 0#32) ^^^
                  (tl.foldl (fun acc i => if a.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32 ^^^
                   tl.foldl (fun acc i => if b.getLsbD i then acc ^^^ s0InvCols.getD i 0#32 else acc) 0#32) := by ac_rfl
        rw [hr, BitVec.xor_self, BitVec.zero_xor]
  exact hgen (List.range 32) x y

/-- **Theorem 2.1 (`s0` is a bijection):** `s0Inv (s0 x) = x` and `s0 (s0Inv y) = y` for all `x, y : BitVec 32`. -/
theorem s0_inv_left (x : BitVec 32) : s0Inv (s0 x) = x := by
  have hbasis : ∀ i : Fin 32, s0Inv (s0 (BitVec.twoPow 32 i.val)) = BitVec.twoPow 32 i.val := by decide
  exact gf2_lin_eq_of_basis (fun z => s0Inv (s0 z)) id
    (by decide) rfl
    (fun a b => by rw [s0_xor, s0Inv_xor]) (fun _ _ => rfl)
    hbasis x

theorem s0_inv_right (y : BitVec 32) : s0 (s0Inv y) = y := by
  have hbasis : ∀ i : Fin 32, s0 (s0Inv (BitVec.twoPow 32 i.val)) = BitVec.twoPow 32 i.val := by decide
  exact gf2_lin_eq_of_basis (fun z => s0 (s0Inv z)) id
    (by decide) rfl
    (fun a b => by rw [s0Inv_xor, s0_xor]) (fun _ _ => rfl)
    hbasis y

private theorem sub_eq_H31_iff_xor (x y : BitVec 32) :
    y - x = H31 ↔ y = x ^^^ H31 := by
  have hH : x + H31 = x ^^^ H31 := by
    apply BitVec.eq_of_toNat_eq
    have hxlt : x.toNat < 2 ^ 32 := x.isLt
    have hHval : H31.toNat = 2 ^ 31 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_xor, hHval]
    by_cases hhi : x.toNat < 2 ^ 31
    · have hand : x.toNat &&& 2 ^ 31 = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hk : 31 = k
        · subst hk; simp [Nat.testBit_lt_two_pow hhi]
        · simp [hk]
      rw [nat_xor_eq_add_of_and_eq_zero x.toNat (2 ^ 31) hand, Nat.mod_eq_of_lt (by omega)]
    · have hge : 2 ^ 31 ≤ x.toNat := by omega
      let lo := x.toNat - 2 ^ 31
      have hlo : lo < 2 ^ 31 := by omega
      have hxsplit : x.toNat = lo + 2 ^ 31 := by omega
      have hand : lo &&& 2 ^ 31 = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hk : 31 = k
        · subst hk; simp [Nat.testBit_lt_two_pow hlo]
        · simp [hk]
      have hxx : x.toNat = lo ^^^ 2 ^ 31 := by
        rw [hxsplit, nat_xor_eq_add_of_and_eq_zero lo (2 ^ 31) hand]
      have hxor_eq : (lo ^^^ 2 ^ 31) ^^^ 2 ^ 31 = lo := by
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [hxx, hxor_eq, ← hxx, hxsplit]
      omega
  constructor <;> intro h
  · rw [← hH]; exact bv_eq_of_sub_eq x y H31 h
  · rw [h, ← hH]; exact bv_sub_add_cancel x H31

private theorem add_self_eq_zero_iff (d : BitVec 32) (h : d + d = 0#32) :
    d = 0#32 ∨ d = H31 := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_zero] at ht
  have hdlt : d.toNat < 2 ^ 32 := d.isLt
  have hcases : d.toNat = 0 ∨ d.toNat = 2 ^ 31 := by omega
  rcases hcases with h0 | h1
  · left; apply BitVec.eq_of_toNat_eq; exact h0
  · right; apply BitVec.eq_of_toNat_eq; rw [h1]; decide

private theorem ds0_H31_toNat_mod4_zero (W : BitVec 32) :
    (s0 (W ^^^ H31) - s0 W).toNat % 4 = 0 := by
  rw [s0_xor, bv_xor_sub_eq_mask_sub_two_and]
  have hs0H : s0 H31 = 0x11002000#32 := by decide
  rw [hs0H]
  have hmul4 : (s0 W &&& 0x11002000#32).toNat % 4 = 0 := by
    have h0 : (s0 W &&& 0x11002000#32).toNat.testBit 0 = false := by
      change (s0 W &&& 0x11002000#32).getLsbD 0 = false
      rw [BitVec.getLsbD_and]; simp
    have h1 : (s0 W &&& 0x11002000#32).toNat.testBit 1 = false := by
      change (s0 W &&& 0x11002000#32).getLsbD 1 = false
      rw [BitVec.getLsbD_and]; simp
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h0 h1
    omega
  rw [BitVec.toNat_sub, bv_two_mul, BitVec.toNat_add]
  have hconst : (0x11002000#32).toNat = 0x11002000 := by decide
  rw [hconst]
  omega

/-- **Theorem 2.2 (`R=40` `S7(+1)` mod-4 obstruction):**
    For the 7-word `R = 40` support `S7(+1) = {8, 9, 11, 16, 24, 25, 39}` the six modular difference equations
    `h16, h23, h24, h25, h31, h32` below (as transcribed from the message-expansion relations) have no
    solution with `W9R - W9L ≠ 0`.  The proof uses only that `2^31` is the unique non-zero element of order 2
    in `BitVec 32` and that `s0 (W ^^^ 2^31) - s0 W` is divisible by `4`.  Uniqueness of the support among
    all 7-word `R = 40` supports is not part of this statement. -/
theorem r40_s7_plus1_mod4_unsat
    (W8L W8R W9L W9R W16L W16R W24L W24R W25L W25R : BitVec 32)
    (h16 : W16R - W16L = W9R - W9L)
    (h23 : (W16R - W16L) + (s0 W8R - s0 W8L) = 0#32)
    (h24 : W24R - W24L = (s0 W9R - s0 W9L) + (W8R - W8L))
    (h25 : W25R - W25L = W9R - W9L)
    (h31 : (W24R - W24L) + (s0 W16R - s0 W16L) = 0#32)
    (h32 : (W25R - W25L) + (W16R - W16L) = 0#32)
    (hne : W9R - W9L ≠ 0#32) : False := by
  rw [h16, h25] at h32
  have hd9 : W9R - W9L = H31 := by
    rcases add_self_eq_zero_iff (W9R - W9L) h32 with h0 | hH
    · exact False.elim (hne h0)
    · exact hH
  have hW9R : W9R = W9L ^^^ H31 := (sub_eq_H31_iff_xor W9L W9R).mp hd9
  have hd16 : W16R - W16L = H31 := by rw [h16, hd9]
  have hW16R : W16R = W16L ^^^ H31 := (sub_eq_H31_iff_xor W16L W16R).mp hd16
  rw [hd16] at h23
  have hds0_8 : s0 W8R - s0 W8L = H31 := by
    have hnegH : -H31 = H31 := by decide
    have h2 := congrArg (· + -H31) h23
    have hr : H31 + (s0 W8R - s0 W8L) + -H31 = (s0 W8R - s0 W8L) + (H31 + -H31) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero, BitVec.zero_add, hnegH] at h2
    exact h2
  have hs0_xor_8 : s0 (W8R ^^^ W8L) = H31 := by
    have hx := (sub_eq_H31_iff_xor (s0 W8L) (s0 W8R)).mp hds0_8
    rw [s0_xor, hx]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases (s0 W8L).getLsbD i <;> cases H31.getLsbD i <;> rfl
  have hx8 : W8R ^^^ W8L = s0Inv H31 := by
    rw [← s0_inv_left (W8R ^^^ W8L), hs0_xor_8]
  have hx8_bit1 : (W8R ^^^ W8L).getLsbD 1 = true := by
    rw [hx8]; decide
  rw [h24] at h31
  have hd8_eq : W8R - W8L = -((s0 W9R - s0 W9L) + (s0 W16R - s0 W16L)) := by
    have h2 := congrArg (· + -((s0 W9R - s0 W9L) + (s0 W16R - s0 W16L))) h31
    have hr : (s0 W9R - s0 W9L) + (W8R - W8L) + (s0 W16R - s0 W16L) +
              -((s0 W9R - s0 W9L) + (s0 W16R - s0 W16L)) =
              (W8R - W8L) + (((s0 W9R - s0 W9L) + (s0 W16R - s0 W16L)) +
              -((s0 W9R - s0 W9L) + (s0 W16R - s0 W16L))) := by ac_rfl
    rw [hr, bv_add_neg_self, BitVec.add_zero, BitVec.zero_add] at h2
    exact h2
  have hm9 : (s0 W9R - s0 W9L).toNat % 4 = 0 := by
    rw [hW9R]; exact ds0_H31_toNat_mod4_zero W9L
  have hm16 : (s0 W16R - s0 W16L).toNat % 4 = 0 := by
    rw [hW16R]; exact ds0_H31_toNat_mod4_zero W16L
  have hd8_mod4 : (W8R - W8L).toNat % 4 = 0 := by
    rw [hd8_eq, BitVec.toNat_neg, BitVec.toNat_add]
    omega
  have hmod_eq : W8R.toNat % 4 = W8L.toNat % 4 := by
    rw [BitVec.toNat_sub] at hd8_mod4
    have hR := W8R.isLt; have hL := W8L.isLt
    omega
  have hb1_eq : W8R.getLsbD 1 = W8L.getLsbD 1 := by
    change W8R.toNat.testBit 1 = W8L.toNat.testBit 1
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have : (W8R.toNat / 2) % 2 = (W8L.toNat / 2) % 2 := by omega
    rw [this]
  rw [BitVec.getLsbD_xor, hb1_eq, Bool.xor_self] at hx8_bit1
  cases hx8_bit1

/-- Exact 12-vector basis of `ker([s0, s1])` (verified directly in kernel). -/
def commKerBasis : Array (BitVec 32) := #[
  0x00024000#32, 0x00210400#32, 0x00400800#32, 0x00801000#32,
  0x01002000#32, 0x02004000#32, 0x04008000#32, 0x08010000#32,
  0x10000000#32, 0x20000000#32, 0x40000000#32, 0x80000000#32
]

/-- Exact `s0`-images of `commKerBasis` (verified identically equal to `s0 v` in `comm_ker_complete_classification`). -/
def s0CommKerBasis : Array (BitVec 32) := #[
  0x90004c80#32, 0x41046280#32, 0x02088100#32, 0x04110200#32,
  0x08220400#32, 0x10440800#32, 0x20881000#32, 0x41102000#32,
  0x02200400#32, 0x04400800#32, 0x08801000#32, 0x11002000#32
]

private def hwLe1 (x : BitVec 32) : Bool :=
  (x &&& (x - 1#32)) == 0#32

private def hwEq2 (x : BitVec 32) : Bool :=
  let t1 := x &&& (x - 1#32)
  (t1 != 0#32) && ((t1 &&& (t1 - 1#32)) == 0#32)

private def hwLe3 (x : BitVec 32) : Bool :=
  let t1 := x &&& (x - 1#32)
  let t2 := t1 &&& (t1 - 1#32)
  (t2 &&& (t2 - 1#32)) == 0#32

private def runStarts32 (x : BitVec 32) : BitVec 32 :=
  x &&& ~~~(x <<< 1)

/-- Depth-12 binary-tree traversal over all `2^12 = 4,096` vectors in the span of `commKerBasis`
    using incremental XOR `y0 = s0(m)` (justified by `s0_xor`) and Kernighan `x &&& (x - 1)` bit-clearing. -/
private def commKerTree : Nat → BitVec 32 → BitVec 32 → (Nat × Nat × Nat)
  | 0, m, y0 =>
    if m == 0#32 then (0, 0, 0)
    else
      let rs := runStarts32 y0
      (if hwLe1 rs then 1 else 0, if hwEq2 rs then 1 else 0, if hwLe3 y0 then 1 else 0)
  | d + 1, m, y0 =>
    let a := commKerTree d m y0
    let b := commKerTree d (m ^^^ commKerBasis.getD d 0#32) (y0 ^^^ s0CommKerBasis.getD d 0#32)
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- **Theorem 2.3 (classification over the span of the 12 listed commutator-kernel vectors):**
    1. Every vector of `commKerBasis` satisfies `s0 (s1 v) = s1 (s0 v)`, and `s0CommKerBasis` lists the exact
       `s0`-images.
    2. Over the `4,095` nonzero vectors `M` in the span of `commKerBasis`:
       - none has `s0 M` with at most one run of ones,
       - exactly 6 have `s0 M` with exactly two runs (the three members `{0x33006000, 0x6600c000, 0xcc018000}`
         and the three members `{0xf0000000, 0xe5a3f400, 0xc3c07800}` are checked to be among them),
       - exactly 8 have `hw (s0 M) ≤ 3`.
    3. `s0 0xf0000000 = 0x1fe03c00` and `s1 0xf0000000 = 0x003c6600` (the latter has three runs of ones).
    That `commKerBasis` spans all of `ker [s0, s1]` (dimension exactly 12) is not proved by this theorem. -/
theorem comm_ker_complete_classification :
    (commKerBasis.toList.all (fun v => s0 (s1 v) == s1 (s0 v)) = true) ∧
    ((List.range 12).all (fun d => s0CommKerBasis.getD d 0#32 == s0 (commKerBasis.getD d 0#32)) = true) ∧
    (commKerTree 12 0#32 0#32 = (0, 6, 8)) ∧
    ([0x33006000#32, 0x6600c000#32, 0xcc018000#32, 0xf0000000#32, 0xe5a3f400#32, 0xc3c07800#32].all
      (fun m => (s0 (s1 m) == s1 (s0 m)) && hwEq2 (runStarts32 (s0 m))) = true) ∧
    (s0 0xf0000000#32 = 0x1fe03c00#32 ∧ s1 0xf0000000#32 = 0x003c6600#32) := by
  decide

-- ============================================================================
-- PART 3: MIXED COMMUTATOR NILPOTENCY, SHARED (S0, s0) FACTOR, s1 PATTERN
-- ============================================================================

def comm_s0_S0 (x : BitVec 32) : BitVec 32 := s0 (S0 x) ^^^ S0 (s0 x)
def comm_s0_S1 (x : BitVec 32) : BitVec 32 := s0 (S1 x) ^^^ S1 (s0 x)
def comm_s1_S1 (x : BitVec 32) : BitVec 32 := s1 (S1 x) ^^^ S1 (s1 x)

private theorem comm_s0_S0_xor (a b : BitVec 32) :
    comm_s0_S0 (a ^^^ b) = comm_s0_S0 a ^^^ comm_s0_S0 b := by
  simp only [comm_s0_S0, s0_xor, S0_xor]; ac_rfl

private theorem comm_s0_S1_xor (a b : BitVec 32) :
    comm_s0_S1 (a ^^^ b) = comm_s0_S1 a ^^^ comm_s0_S1 b := by
  simp only [comm_s0_S1, s0_xor, S1_xor]; ac_rfl

private theorem comm_s1_S1_xor (a b : BitVec 32) :
    comm_s1_S1 (a ^^^ b) = comm_s1_S1 a ^^^ comm_s1_S1 b := by
  simp only [comm_s1_S1, s1_xor, S1_xor]; ac_rfl

/-- **Theorem 3.1 (nilpotent mixed commutators):** with `[f, g] x = f (g x) ^^^ g (f x)`, the maps `[σ0, Σ0]`
    and `[σ0, Σ1]` square to zero and `[σ1, Σ1]` has fifth power zero. -/
theorem comm_s0_S0_nilpotent2 (x : BitVec 32) : comm_s0_S0 (comm_s0_S0 x) = 0#32 := by
  have hb : ∀ i : Fin 32, comm_s0_S0 (comm_s0_S0 (BitVec.twoPow 32 i.val)) = 0#32 := by decide
  exact gf2_lin_eq_of_basis (fun z => comm_s0_S0 (comm_s0_S0 z)) (fun _ => 0#32)
    (by decide) rfl
    (fun a b => by rw [comm_s0_S0_xor, comm_s0_S0_xor])
    (fun _ _ => by simp) hb x

theorem comm_s0_S1_nilpotent2 (x : BitVec 32) : comm_s0_S1 (comm_s0_S1 x) = 0#32 := by
  have hb : ∀ i : Fin 32, comm_s0_S1 (comm_s0_S1 (BitVec.twoPow 32 i.val)) = 0#32 := by decide
  exact gf2_lin_eq_of_basis (fun z => comm_s0_S1 (comm_s0_S1 z)) (fun _ => 0#32)
    (by decide) rfl
    (fun a b => by rw [comm_s0_S1_xor, comm_s0_S1_xor])
    (fun _ _ => by simp) hb x

theorem comm_s1_S1_nilpotent5 (x : BitVec 32) :
    comm_s1_S1 (comm_s1_S1 (comm_s1_S1 (comm_s1_S1 (comm_s1_S1 x)))) = 0#32 := by
  have hb : ∀ i : Fin 32,
      comm_s1_S1 (comm_s1_S1 (comm_s1_S1 (comm_s1_S1 (comm_s1_S1 (BitVec.twoPow 32 i.val))))) = 0#32 := by
    decide
  exact gf2_lin_eq_of_basis
    (fun z => comm_s1_S1 (comm_s1_S1 (comm_s1_S1 (comm_s1_S1 (comm_s1_S1 z))))) (fun _ => 0#32)
    (by decide) rfl
    (fun a b => by simp only [comm_s1_S1_xor])
    (fun _ _ => by simp) hb x

/-- **Theorem 3.2 (shared `(I ⊕ R11)` factor of `Σ0` and `σ0`, and the seven-term expansion of `Σ0 ∘ σ0`):**
    `Σ0 x = R2 (x ⊕ R11 x) ⊕ R22 x`, `σ0 x = R7 (x ⊕ R11 x) ⊕ (x >> 3)`, and in `Σ0 (σ0 x)` the two terms
    `R20 x` cancel, leaving the seven terms listed. -/
theorem S0_s0_shared_R11_factor (x : BitVec 32) :
    let t := x ^^^ rotr32 x 11
    S0 x = rotr32 t 2 ^^^ rotr32 x 22 ∧
    s0 x = rotr32 t 7 ^^^ (x >>> 3) := by
  constructor
  · have hb : ∀ i : Fin 32,
        S0 (BitVec.twoPow 32 i.val) =
        rotr32 (BitVec.twoPow 32 i.val ^^^ rotr32 (BitVec.twoPow 32 i.val) 11) 2 ^^^
        rotr32 (BitVec.twoPow 32 i.val) 22 := by decide
    exact gf2_lin_eq_of_basis S0
      (fun z => rotr32 (z ^^^ rotr32 z 11) 2 ^^^ rotr32 z 22)
      (by decide) (by decide) S0_xor
      (fun a b => by simp only [bv_rotr_xor]; ac_rfl) hb x
  · have hb : ∀ i : Fin 32,
        s0 (BitVec.twoPow 32 i.val) =
        rotr32 (BitVec.twoPow 32 i.val ^^^ rotr32 (BitVec.twoPow 32 i.val) 11) 7 ^^^
        ((BitVec.twoPow 32 i.val) >>> 3) := by decide
    exact gf2_lin_eq_of_basis s0
      (fun z => rotr32 (z ^^^ rotr32 z 11) 7 ^^^ (z >>> 3))
      (by decide) (by decide) s0_xor
      (fun a b => by simp only [bv_rotr_xor, BitVec.ushiftRight_xor_distrib]; ac_rfl) hb x

theorem S0_comp_s0_seven_terms (x : BitVec 32) :
    S0 (s0 x) =
      rotr32 x 9 ^^^ rotr32 x 31 ^^^ rotr32 x 29 ^^^ rotr32 x 8 ^^^
      rotr32 (x >>> 3) 2 ^^^ rotr32 (x >>> 3) 13 ^^^ rotr32 (x >>> 3) 22 := by
  have hb : ∀ i : Fin 32,
      S0 (s0 (BitVec.twoPow 32 i.val)) =
      rotr32 (BitVec.twoPow 32 i.val) 9 ^^^ rotr32 (BitVec.twoPow 32 i.val) 31 ^^^
      rotr32 (BitVec.twoPow 32 i.val) 29 ^^^ rotr32 (BitVec.twoPow 32 i.val) 8 ^^^
      rotr32 ((BitVec.twoPow 32 i.val) >>> 3) 2 ^^^ rotr32 ((BitVec.twoPow 32 i.val) >>> 3) 13 ^^^
      rotr32 ((BitVec.twoPow 32 i.val) >>> 3) 22 := by decide
  exact gf2_lin_eq_of_basis
    (fun z => S0 (s0 z))
    (fun z => rotr32 z 9 ^^^ rotr32 z 31 ^^^ rotr32 z 29 ^^^ rotr32 z 8 ^^^
              rotr32 (z >>> 3) 2 ^^^ rotr32 (z >>> 3) 13 ^^^ rotr32 (z >>> 3) 22)
    (by decide) (by decide)
    (fun a b => by rw [s0_xor, S0_xor])
    (fun a b => by simp only [bv_rotr_xor, BitVec.ushiftRight_xor_distrib]; ac_rfl)
    hb x

/-- **Theorem 3.3 (`σ1` of the two-digit pattern `0x33`):** `σ1 (0x33 << b) = 0x001fe000 << b` for
    `b = 0 .. 4`.  The reading as a carry-focusing family is an interpretation that is not formalized. -/
theorem sigma1_naf2_carry_focus_family :
    ([0, 1, 2, 3, 4].all (fun b => s1 (0x33#32 <<< b) == (0x001fe000#32 <<< b)) = true) := by
  decide

-- ============================================================================
-- Axiom report (one line per public theorem; checked by the corpus verifier)
-- ============================================================================

#print axioms bv_xor_sub_eq_mask_sub_two_and
#print axioms modular_carry_bridge_compose
#print axioms bv_xor_diff_invariance_mod31
#print axioms maj_diff_invariant_of_mask
#print axioms ch_diff_invariant_of_mask
#print axioms carry_bridge_same_xE17
#print axioms s17_asymmetric_carry_bridge_sound
#print axioms s17_carry_bridge_hypercube_compose
#print axioms s17_tap_bypass_pos
#print axioms s17_tap_bypass_neg
#print axioms tap_bypass_all12_and_runs18_in_ker
#print axioms concrete_pairA_xm1_hw108_carry_bridge_4x
#print axioms s0_inv_left
#print axioms s0_inv_right
#print axioms r40_s7_plus1_mod4_unsat
#print axioms comm_ker_complete_classification
#print axioms comm_s0_S0_nilpotent2
#print axioms comm_s0_S1_nilpotent2
#print axioms comm_s1_S1_nilpotent5
#print axioms S0_s0_shared_R11_factor
#print axioms S0_comp_s0_seven_terms
#print axioms sigma1_naf2_carry_focus_family

end Sha256R39SisterOperatorsProofs
