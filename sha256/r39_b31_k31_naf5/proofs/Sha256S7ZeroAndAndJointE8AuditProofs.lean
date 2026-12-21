/-
  RedTeamVerificationProofs.lean
  H166 — Adversarial Red-Team Audit: Pure-Kernel Lean 4 Formal Proofs
  Toolchain: standalone pure-kernel Lean 4 (zero external imports)
  Invariants: 0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 custom axioms, 0 ofReduceBool.

  Attributions:
    - Dariia Porechna (@dariolina, Yukon ef0e26f8-c821-488c-9326-8eaf0b223028)
    - Jeremy Benisek (CyberAxe @Jbenisek)
    - Lamb (@lamb356)
    - @omergoldz (Omer Goldzweig)
    - Devon Jonte
-/

namespace Sha256S7ZeroAndAndJointE8Audit

/-! ## Common Pure-Kernel BitVec 32 & Bool Helpers -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S1_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0_32 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def chBit (e f g : Bool) : Bool :=
  if e then f else g

def majBit (a b c : Bool) : Bool :=
  Bool.xor (a && b) (Bool.xor (a && c) (b && c))

def b2i (b : Bool) : Int :=
  if b then 1 else 0

def subBorrow32 (w d : BitVec 32) : BitVec 32 :=
  w ^^^ d ^^^ (w - d)

private theorem bv32_toNat_sub (a b : BitVec 32) :
    (a - b).toNat = (2 ^ 32 + a.toNat - b.toNat) % 2 ^ 32 := by
  rw [BitVec.toNat_sub]
  have hb : b.toNat < 2 ^ 32 := b.isLt
  congr 1; omega

private theorem bv32_getElem_eq (x : BitVec 32) (i : Nat) (hi : i < 32) :
    x[i] = x.getLsbD i := by
  exact (BitVec.getLsbD_eq_getElem hi).symm

private theorem nat_div_two_pow_succ_mod_two (n i : Nat) :
    n % 2 ^ (i + 1) = n % 2 ^ i + 2 ^ i * ((n / 2 ^ i) % 2) := by
  rw [Nat.pow_succ, Nat.mod_mul]

private theorem testBit_one_shiftLeft (i m : Nat) :
    (1 <<< i).testBit m = decide (m = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : i ≤ m
  · simp only [hle, decide_true, Bool.true_and]
    by_cases heq : m = i
    · subst heq; simp
    · have hnz : m - i ≠ 0 := by omega
      have h0 : (1 : Nat).testBit (m - i) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_eq_of_lt (Nat.one_lt_pow hnz (by omega))]
        simp
      simp [h0, heq]
  · have hne : m ≠ i := by omega
    simp [hle, hne]

private theorem testBit_sub_eq_zero_of_mod_eq (a b k : Nat)
    (hb : b < 2 ^ 32) (hk : k ≤ 32)
    (hmod : a % 2 ^ k = b % 2 ^ k) :
    ∀ i, i < k → ((2 ^ 32 + a - b) % 2 ^ 32).testBit i = false := by
  intro i hi
  have hpow : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hsub_mod : ((2 ^ 32 + a - b) % 2 ^ 32) % 2 ^ k = 0 := by
    rw [Nat.mod_mod_of_dvd _ hpow]
    have hqa : a = 2 ^ k * (a / 2 ^ k) + a % 2 ^ k := (Nat.div_add_mod a (2 ^ k)).symm
    have hqb : b = 2 ^ k * (b / 2 ^ k) + b % 2 ^ k := (Nat.div_add_mod b (2 ^ k)).symm
    rcases hpow with ⟨m, hm⟩
    have hb_div : b / 2 ^ k < m := Nat.div_lt_of_lt_mul (hm ▸ hb)
    have hmul : 2 ^ k * (m + a / 2 ^ k - b / 2 ^ k) =
                2 ^ 32 + 2 ^ k * (a / 2 ^ k) - 2 ^ k * (b / 2 ^ k) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_add, ← hm]
    have hdecomp : 2 ^ 32 + a - b = 2 ^ k * (m + a / 2 ^ k - b / 2 ^ k) := by
      rw [hmul]; omega
    rw [hdecomp, Nat.mul_mod_right]
  have htb := Nat.testBit_mod_two_pow ((2 ^ 32 + a - b) % 2 ^ 32) k i
  rw [hsub_mod, Nat.zero_testBit, decide_eq_true hi, Bool.true_and] at htb
  exact htb.symm

private theorem bitvec_sub_getLsbD_false_of_eq_below (a b : BitVec 32) (k : Nat)
    (hk : k ≤ 32) (heq : ∀ i, i < k → a.getLsbD i = b.getLsbD i) :
    ∀ i, i < k → (a - b).getLsbD i = false := by
  have hmod : a.toNat % 2 ^ k = b.toNat % 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp only [decide_eq_true hi, Bool.true_and]
      simpa [BitVec.getLsbD] using heq i hi
    · simp [hi]
  intro i hi
  rw [BitVec.getLsbD, bv32_toNat_sub]
  exact testBit_sub_eq_zero_of_mod_eq a.toNat b.toNat k b.isLt hk hmod i hi

private theorem bitvec_eq_below_of_sub_getLsbD_false (a b : BitVec 32) (k : Nat)
    (hk : k ≤ 32) (hz : ∀ i, i < k → (a - b).getLsbD i = false) :
    ∀ i, i < k → a.getLsbD i = b.getLsbD i := by
  have hd_mod : (a - b).toNat % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < k
    · simp only [decide_eq_true hi, Bool.true_and]
      simpa [BitVec.getLsbD] using hz i hi
    · simp [hi]
  have hpow : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  rw [bv32_toNat_sub, Nat.mod_mod_of_dvd _ hpow] at hd_mod
  have hmod_eq : a.toNat % 2 ^ k = b.toNat % 2 ^ k := by
    rcases hpow with ⟨m, hm⟩
    have hqa := Nat.div_add_mod a.toNat (2 ^ k)
    have hqb := Nat.div_add_mod b.toNat (2 ^ k)
    have ham : a.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hbm : b.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hb_div : b.toNat / 2 ^ k < m := Nat.div_lt_of_lt_mul (hm ▸ b.isLt)
    let Q := m + a.toNat / 2 ^ k - b.toNat / 2 ^ k
    have hQpos : 0 < Q := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hb_div (Nat.le_add_right m (a.toNat / 2 ^ k)))
    have hmulQ : 2 ^ k * Q = 2 ^ 32 + 2 ^ k * (a.toNat / 2 ^ k) - 2 ^ k * (b.toNat / 2 ^ k) := by
      dsimp only [Q]; rw [Nat.mul_sub_left_distrib, Nat.mul_add, ← hm]
    by_cases hle : b.toNat % 2 ^ k ≤ a.toNat % 2 ^ k
    · have h1 : 2 ^ 32 + a.toNat - b.toNat =
          2 ^ k * Q + (a.toNat % 2 ^ k - b.toNat % 2 ^ k) := by
        rw [hmulQ]; omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hd_mod
      omega
    · have hmulQ1 : 2 ^ k * (Q - 1) + 2 ^ k = 2 ^ k * Q := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have : 2 ^ k ≤ 2 ^ k * Q := Nat.le_mul_of_pos_right _ hQpos
        omega
      have h1 : 2 ^ 32 + a.toNat - b.toNat =
          2 ^ k * (Q - 1) + (2 ^ k + a.toNat % 2 ^ k - b.toNat % 2 ^ k) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hd_mod
      omega
  intro i hi
  have := congrArg (fun n => n.testBit i) hmod_eq
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at this
  simp only [decide_eq_true hi, Bool.true_and] at this
  simpa [BitVec.getLsbD] using this

/-! ## Group 1 — H155 `closer_v7p1` `lo_ctz == 0` Filter (`closer_v7p1.c:1734-1743`) -/

theorem h155_lo_ctz_rhs_r10_zero (el9 er9 el8 e7 : BitVec 32) (k : Nat)
    (hk : k ≤ 31)
    (hd : ∀ i, i < k → (er9 - el9).getLsbD i = false) :
    ∀ i, i < k → (ch32 er9 (el8 ^^^ 0x80000000#32) e7 - ch32 el9 el8 e7).getLsbD i = false := by
  have h9 : ∀ i, i < k → er9.getLsbD i = el9.getLsbD i :=
    bitvec_eq_below_of_sub_getLsbD_false er9 el9 k (by omega) hd
  apply bitvec_sub_getLsbD_false_of_eq_below _ _ k (by omega)
  intro i hi
  have hi32 : i < 32 := by omega
  have h8 : (el8 ^^^ 0x80000000#32).getLsbD i = el8.getLsbD i := by
    rw [BitVec.getLsbD_xor]
    have hmsb : (0x80000000#32).getLsbD i = false := by
      have : (0x80000000#32).toNat = 2 ^ 31 := rfl
      rw [BitVec.getLsbD, this, Nat.testBit_two_pow]
      have hne : 31 ≠ i := by omega
      simp [hne]
    simp [hmsb]
  simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
             hi32, decide_true, Bool.true_and, h9 i hi, h8]

private theorem mask_lo_getLsbD (k i : Nat) (hk : k ≤ 31) :
    ((1#32 <<< k) - 1#32).getLsbD i = decide (i < k) := by
  have hsh : (1#32 <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft]
    change (1 <<< k) % 2 ^ 32 = 2 ^ k
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have hm : ((1#32 <<< k) - 1#32).toNat = 2 ^ k - 1 := by
    rw [bv32_toNat_sub, hsh]
    have hp : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hlt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 : (1#32).toNat = 1 := rfl
    rw [h1]
    have heq : 2 ^ 32 + 2 ^ k - 1 = 2 ^ 32 + (2 ^ k - 1) := by omega
    rw [heq, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.getLsbD, hm, Nat.testBit_two_pow_sub_one]

theorem h155_lo_ctz_mask_zero (el9 er9 el8 e7 : BitVec 32) (k : Nat)
    (hk : k ≤ 31)
    (hd : ((er9 - el9) &&& ((1#32 <<< k) - 1#32)) = 0#32) :
    ((ch32 er9 (el8 ^^^ 0x80000000#32) e7 - ch32 el9 el8 e7) &&& ((1#32 <<< k) - 1#32)) = 0#32 := by
  have hdb : ∀ i, i < k → (er9 - el9).getLsbD i = false := by
    intro i hi
    have := congrArg (fun x => x.getLsbD i) hd
    simp only [BitVec.getLsbD_and, mask_lo_getLsbD k i hk, hi, decide_true, Bool.and_true, BitVec.getLsbD_zero] at this
    exact this
  have hcb := h155_lo_ctz_rhs_r10_zero el9 er9 el8 e7 k hk hdb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, mask_lo_getLsbD k i hk, BitVec.getLsbD_zero]
  by_cases hik : i < k
  · simp only [hik, decide_true, Bool.and_true, hcb i hik]
  · simp only [hik, decide_false, Bool.and_false]

theorem h155_rhs_r10_def_sound (s1l s1r ch_l ch_r dE10 : BitVec 32)
    (h : dE10 = (s1r - s1l) + (ch_r - ch_l) + 0x80000000#32) :
    dE10 - (s1r - s1l) - 0x80000000#32 = ch_r - ch_l := by
  subst h
  rw [BitVec.add_assoc (s1r - s1l) (ch_r - ch_l) 0x80000000#32,
      BitVec.add_comm (s1r - s1l) ((ch_r - ch_l) + 0x80000000#32),
      BitVec.add_sub_cancel, BitVec.add_sub_cancel]

/-! ## Group 2 — H155 `closer_v7p1` `128 B LUT_R10_BLK` (`closer_v7p1.c:303-322, 1855-1856`) -/

theorem h155_lut_r10_blk_carry_closed (c s1l s1r t10b xe9b d : Int)
    (hc_lo : -2 ≤ c) (hc_hi : c ≤ 1)
    (hs1l : s1l = 0 ∨ s1l = 1)
    (hs1r : s1r = 0 ∨ s1r = 1)
    (ht10 : t10b = 0 ∨ t10b = 1)
    (hxe9 : xe9b = 0 ∨ xe9b = 1)
    (hd : if xe9b = 0 then d = 0 else -1 ≤ d ∧ d ≤ 1)
    (heven : (d + (s1r - s1l - t10b) + c) % 2 = 0) :
    -2 ≤ (d + (s1r - s1l - t10b) + c) / 2 ∧ (d + (s1r - s1l - t10b) + c) / 2 ≤ 1 := by
  split at hd <;> omega

theorem h155_lut_r10_blk_ch_sound (e9l e9r e8l e8r e7l e7r : Bool) :
    let d := b2i (chBit e9r e8r e7r) - b2i (chBit e9l e8l e7l)
    (-1 ≤ d ∧ d ≤ 1) ∧ (e9l = e9r → e8l = e8r → e7l = e7r → d = 0) := by
  cases e9l <;> cases e9r <;> cases e8l <;> cases e8r <;> cases e7l <;> cases e7r <;> decide

theorem h155_lut_r10_blk_step_iff (c s1l s1r t10b d nc : Int) :
    ((d + (s1r - s1l - t10b) + c) % 2 = 0 ∧ nc = (d + (s1r - s1l - t10b) + c) / 2 ∧
     -2 ≤ nc ∧ nc ≤ 1) ↔
    (d + (s1r - s1l - t10b) + c = 2 * nc ∧ -2 ≤ nc ∧ nc ≤ 1) := by
  constructor
  · rintro ⟨he, rfl, hlo, hhi⟩; exact ⟨by omega, hlo, hhi⟩
  · rintro ⟨heq, hlo, hhi⟩; exact ⟨by omega, by omega, hlo, hhi⟩

/-! ## Group 3 — H158 `JointE8DP` `(br18, B10)` & `b = 31` (`joint_e8_dp.c:360-405, 444-456`) -/

theorem h158_joint_e8_r11_iff (a10l a10r a9l a9r e8 br18 r11b nbr18 : Bool) :
    let d11 : Int := b2i (if a10r then a9r else e8) - b2i (if a10l then a9l else e8) - b2i br18
    (d11 % 2 = b2i r11b ∧ nbr18 = decide (d11 < 0)) ↔
    (b2i (if a10r then a9r else e8) = b2i (if a10l then a9l else e8) + b2i r11b + b2i br18 - 2 * b2i nbr18) := by
  cases a10l <;> cases a10r <;> cases a9l <;> cases a9r <;>
    cases e8 <;> cases br18 <;> cases r11b <;> cases nbr18 <;> decide

theorem h158_joint_e8_b10_step_iff (a9l a9r e8 b10 r10b nb10 : Bool) :
    (∃ e7 : Bool, b2i (chBit a9r e8 e7) - b2i (chBit a9l e8 e7) - b2i b10 + 2 * b2i nb10 = b2i r10b) ↔
    (if a9l == a9r then (b10 == r10b && nb10 == b10)
     else (nb10 == (if b10 == r10b then b10 else !(Bool.xor e8 a9l)))) = true := by
  cases a9l <;> cases a9r <;> cases e8 <;> cases b10 <;> cases r10b <;> cases nb10 <;> decide

theorem h158_joint_e8_b31_iff (a9l a9r u b10 r10b : Bool) :
    (∃ e7 nb10 : Bool, b2i (chBit a9r (!u) e7) - b2i (chBit a9l u e7) - b2i b10 + 2 * b2i nb10 = b2i r10b) ↔
    (!(a9l == false && a9r == false && b10 != r10b) &&
     !(a9l == true && a9r == true && b10 == r10b)) = true := by
  cases a9l <;> cases a9r <;> cases u <;> cases b10 <;> cases r10b <;> decide

/-! ## Group 4 — H123 `dE15` Borrow-Preservation Guard (`closer_v7p1.c:4364-4368, 4593-4596`) -/

private theorem nat_xor_add_two_and (n m : Nat) : (n ^^^ m) + 2 * (n &&& m) = n + m := by
  induction n using Nat.strongRecOn generalizing m with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      have hstep := ih (n / 2) hlt (m / 2)
      have hbx : (n % 2) ^^^ (m % 2) < 2 := by
        have h1 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        have h2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
      have hba : (n % 2) &&& (m % 2) < 2 := by
        have h1 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        have h2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
      have hx : (n ^^^ m) = 2 * ((n / 2) ^^^ (m / 2)) + ((n % 2) ^^^ (m % 2)) := by
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero => simp [Nat.testBit_zero]
        | succ k =>
          rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hd : (2 * ((n / 2) ^^^ (m / 2)) + ((n % 2) ^^^ (m % 2))) / 2 =
                    (n / 2) ^^^ (m / 2) := by omega
          rw [hd, Nat.testBit_xor]
      have ha : (n &&& m) = 2 * ((n / 2) &&& (m / 2)) + ((n % 2) &&& (m % 2)) := by
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero => simp [Nat.testBit_zero]
        | succ k =>
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hd : (2 * ((n / 2) &&& (m / 2)) + ((n % 2) &&& (m % 2))) / 2 =
                    (n / 2) &&& (m / 2) := by omega
          rw [hd, Nat.testBit_and]
      have hbit : ((n % 2) ^^^ (m % 2)) + 2 * ((n % 2) &&& (m % 2)) = (n % 2) + (m % 2) := by
        have h1 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        have h2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
      omega

private theorem bv_xor_add_two_and (u v : BitVec 32) :
    (u ^^^ v) + 2#32 * (u &&& v) = u + v := by
  apply BitVec.eq_of_toNat_eq
  have hnat := nat_xor_add_two_and u.toNat v.toNat
  change ((u.toNat ^^^ v.toNat) + (2 * (u.toNat &&& v.toNat)) % 2 ^ 32) % 2 ^ 32 =
         (u.toNat + v.toNat) % 2 ^ 32
  rw [Nat.add_mod_mod, hnat]

theorem h123_de15_guard_sound (el er fm : BitVec 32)
    (h : (fm &&& (el ^^^ er)) = 0#32) :
    (er ^^^ fm) - (el ^^^ fm) = er - el ∧ (er ^^^ fm) ^^^ (el ^^^ fm) = er ^^^ el := by
  have hxor : (er ^^^ fm) ^^^ (el ^^^ fm) = er ^^^ el := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases er.getLsbD i <;> cases el.getLsbD i <;> cases fm.getLsbD i <;> rfl
  refine ⟨?_, hxor⟩
  have heq_on_fm : (er &&& fm) = (el &&& fm) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hhi := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hhi
    simp only [BitVec.getLsbD_and]
    cases hfi : fm.getLsbD i <;> cases hli : el.getLsbD i <;> cases hri : er.getLsbD i <;> simp_all
  have hadd_eq : (er ^^^ fm) + el = (el ^^^ fm) + er := by
    have hr := bv_xor_add_two_and er fm
    have hl := bv_xor_add_two_and el fm
    rw [heq_on_fm] at hr
    have h4 : (er ^^^ fm) + el + 2#32 * (el &&& fm) = (el ^^^ fm) + er + 2#32 * (el &&& fm) := by
      calc (er ^^^ fm) + el + 2#32 * (el &&& fm)
          = (er ^^^ fm) + 2#32 * (el &&& fm) + el := by
            rw [BitVec.add_assoc, BitVec.add_comm el, ← BitVec.add_assoc]
        _ = er + fm + el := by rw [hr]
        _ = el + fm + er := by
            rw [BitVec.add_comm er fm, BitVec.add_assoc, BitVec.add_comm er el, ← BitVec.add_assoc, BitVec.add_comm fm el]
        _ = (el ^^^ fm) + 2#32 * (el &&& fm) + er := by rw [hl]
        _ = (el ^^^ fm) + er + 2#32 * (el &&& fm) := by
            rw [BitVec.add_assoc, BitVec.add_comm (2#32 * (el &&& fm)) er, ← BitVec.add_assoc]
    have := congrArg (fun x => x - 2#32 * (el &&& fm)) h4
    simpa [BitVec.add_sub_cancel] using this
  have h6 : (er ^^^ fm) - (el ^^^ fm) + ((el ^^^ fm) + el) = er - el + ((el ^^^ fm) + el) := by
    calc (er ^^^ fm) - (el ^^^ fm) + ((el ^^^ fm) + el)
        = (er ^^^ fm) - (el ^^^ fm) + (el ^^^ fm) + el := (BitVec.add_assoc _ _ _).symm
      _ = (er ^^^ fm) + el := by rw [BitVec.sub_add_cancel]
      _ = (el ^^^ fm) + er := hadd_eq
      _ = er + (el ^^^ fm) := BitVec.add_comm _ _
      _ = er - el + el + (el ^^^ fm) := by rw [BitVec.sub_add_cancel]
      _ = er - el + (el + (el ^^^ fm)) := BitVec.add_assoc _ _ _
      _ = er - el + ((el ^^^ fm) + el) := by rw [BitVec.add_comm el (el ^^^ fm)]
  have := congrArg (fun x => x - ((el ^^^ fm) + el)) h6
  simpa [BitVec.add_sub_cancel] using this

theorem h123_ch18_sub_invariant (e17l e17r e16l e16r e15l e15r fm : BitVec 32)
    (h : (fm &&& ((e17l ^^^ e17r) ||| (e15l ^^^ e15r))) = 0#32) :
    ch32 e17r e16r (e15r ^^^ fm) - ch32 e17l e16l (e15l ^^^ fm) =
    ch32 e17r e16r e15r - ch32 e17l e16l e15l := by
  let gfm := fm &&& ~~~e17l
  have hcl : ch32 e17l e16l (e15l ^^^ fm) = ch32 e17l e16l e15l ^^^ gfm := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch32, gfm, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases e17l.getLsbD i <;> cases e16l.getLsbD i <;> cases e15l.getLsbD i <;> cases fm.getLsbD i <;> rfl
  have hcr : ch32 e17r e16r (e15r ^^^ fm) = ch32 e17r e16r e15r ^^^ gfm := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hhi := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hhi
    simp only [ch32, gfm, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases hf : fm.getLsbD i <;> cases h17l : e17l.getLsbD i <;> cases h17r : e17r.getLsbD i <;>
      cases e16r.getLsbD i <;> cases e15r.getLsbD i <;> simp_all
  have hg : (gfm &&& (ch32 e17l e16l e15l ^^^ ch32 e17r e16r e15r)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hhi := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hhi
    simp only [ch32, gfm, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases hf : fm.getLsbD i <;> cases h17l : e17l.getLsbD i <;> cases h17r : e17r.getLsbD i <;>
      cases h15l : e15l.getLsbD i <;> cases h15r : e15r.getLsbD i <;>
      cases e16l.getLsbD i <;> cases e16r.getLsbD i <;> simp_all
  rw [hcl, hcr]
  exact (h123_de15_guard_sound _ _ gfm hg).1

private theorem rotr32_xor (a b : BitVec 32) (n : Nat) (hn : n < 32) :
    rotr32 (a ^^^ b) n = rotr32 a n ^^^ rotr32 b n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rotr32, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h2 : 32 - n ≤ i
  · have hge : 32 ≤ n + i := by omega
    have hlt_ni : ¬ (i < 32 - n) := by omega
    have ha0 : a.getLsbD (n + i) = false := BitVec.getLsbD_of_ge a (n + i) hge
    have hb0 : b.getLsbD (n + i) = false := BitVec.getLsbD_of_ge b (n + i) hge
    rw [ha0, hb0]
    simp only [hlt_ni, decide_false, Bool.not_false, Bool.true_and, Bool.xor_false, Bool.false_or]
  · have hlt_ni : i < 32 - n := by omega
    simp only [hlt_ni, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]

private theorem bool_xor3_zip (x1 y1 x2 y2 x3 y3 : Bool) :
    Bool.xor (Bool.xor (Bool.xor x1 y1) (Bool.xor x2 y2)) (Bool.xor x3 y3) =
    Bool.xor (Bool.xor (Bool.xor x1 x2) x3) (Bool.xor (Bool.xor y1 y2) y3) := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> cases x3 <;> cases y3 <;> rfl

private theorem bool_xor_cancel_pair (a b f : Bool) :
    Bool.xor (Bool.xor b f) (Bool.xor a f) = Bool.xor b a := by
  cases a <;> cases b <;> cases f <;> rfl

theorem h123_s1_xor_invariant (el er fm : BitVec 32) :
    S1_32 (er ^^^ fm) ^^^ S1_32 (el ^^^ fm) = S1_32 er ^^^ S1_32 el := by
  have hS1_lin : ∀ (a b : BitVec 32), S1_32 (a ^^^ b) = S1_32 a ^^^ S1_32 b := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [S1_32, rotr32_xor a b 6 (by omega), rotr32_xor a b 11 (by omega),
               rotr32_xor a b 25 (by omega), BitVec.getLsbD_xor]
    exact bool_xor3_zip _ _ _ _ _ _
  rw [hS1_lin, hS1_lin]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  exact bool_xor_cancel_pair _ _ _

theorem h123_de15_guard_counterexample :
    ∃ (el er fm : BitVec 32),
      (fm &&& (el ^^^ er)) ≠ 0#32 ∧ (er ^^^ fm) - (el ^^^ fm) ≠ er - el :=
  ⟨0#32, 1#32, 1#32, by decide, by decide⟩

theorem h123_s1_sub_counterexample :
    ∃ (el er fm : BitVec 32),
      (fm &&& (el ^^^ er)) = 0#32 ∧ S1_32 (er ^^^ fm) - S1_32 (el ^^^ fm) ≠ S1_32 er - S1_32 el :=
  ⟨0#32, 0x4000#32, 0x2#32, by decide, by decide⟩

/-! ## Group 5 — H161 `F_{tn-1}` 6-bit Mask, `F_{tn}` 1-bit Mask, `e1`-DP Closure, & Knob 5 `W[p+3]` -/

private theorem sub_borrow_rec (a b : BitVec 32) :
    let bx := subBorrow32 a b
    bx.getLsbD 0 = false ∧
    ∀ i, i < 31 → (b.getLsbD i = bx.getLsbD i → bx.getLsbD (i + 1) = bx.getLsbD i) ∧
                  (b.getLsbD i = true → bx.getLsbD i = false → bx.getLsbD (i + 1) = !a.getLsbD i) ∧
                  (b.getLsbD i = false → bx.getLsbD i = true → bx.getLsbD (i + 1) = !a.getLsbD i) := by
  intro bx
  have hmod : ∀ (k : Nat), k < 32 →
      bx.getLsbD k = decide (a.toNat % 2 ^ k < b.toNat % 2 ^ k) := by
    intro k hk
    have hsub_bit : (a - b).getLsbD k =
        Bool.xor (Bool.xor (a.getLsbD k) (b.getLsbD k)) (decide (a.toNat % 2 ^ k < b.toNat % 2 ^ k)) := by
      rw [BitVec.getLsbD, bv32_toNat_sub, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h32 : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
      have hq : ((2 ^ 32 + a.toNat - b.toNat) % 2 ^ 32) / 2 ^ k % 2 =
                ((2 ^ 32 + a.toNat - b.toNat) / 2 ^ k) % 2 := by
        have h32' : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
        have h1 := Nat.mod_mul_left_div_self (2 ^ 32 + a.toNat - b.toNat) (2 ^ k) (2 ^ (32 - k))
        rw [← h32'] at h1
        rw [h1]
        have h2 : 2 ^ (32 - k) = 2 * 2 ^ (32 - k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [h2, Nat.mod_mul_right_mod]
      have ha_d := Nat.div_add_mod a.toNat (2 ^ k)
      have hb_d := Nat.div_add_mod b.toNat (2 ^ k)
      have ham := Nat.mod_lt a.toNat (Nat.two_pow_pos k)
      have hbm := Nat.mod_lt b.toNat (Nat.two_pow_pos k)
      have hblt : b.toNat / 2 ^ k < 2 ^ (32 - k) :=
        Nat.div_lt_of_lt_mul (h32 ▸ b.isLt)
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hab : (2 ^ 32 + a.toNat - b.toNat) / 2 ^ k =
          2 ^ (32 - k) + a.toNat / 2 ^ k - b.toNat / 2 ^ k -
          if a.toNat % 2 ^ k < b.toNat % 2 ^ k then 1 else 0 := by
        have hmul0 : 2 ^ k * (2 ^ (32 - k) + a.toNat / 2 ^ k - b.toNat / 2 ^ k) =
                     2 ^ 32 + 2 ^ k * (a.toNat / 2 ^ k) - 2 ^ k * (b.toNat / 2 ^ k) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_add, ← h32]
        by_cases hlt : a.toNat % 2 ^ k < b.toNat % 2 ^ k
        · simp only [hlt, ↓reduceIte]
          have hposQ : 0 < 2 ^ (32 - k) + a.toNat / 2 ^ k - b.toNat / 2 ^ k :=
            Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hblt (Nat.le_add_right _ _))
          have hmul1 : 2 ^ k * (2 ^ (32 - k) + a.toNat / 2 ^ k - b.toNat / 2 ^ k - 1) + 2 ^ k =
                       2 ^ k * (2 ^ (32 - k) + a.toNat / 2 ^ k - b.toNat / 2 ^ k) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            have := Nat.le_mul_of_pos_right (2 ^ k) hposQ
            omega
          have htot : 2 ^ 32 + a.toNat - b.toNat =
              (2 ^ k + a.toNat % 2 ^ k - b.toNat % 2 ^ k) +
              2 ^ k * (2 ^ (32 - k) + a.toNat / 2 ^ k - b.toNat / 2 ^ k - 1) := by omega
          rw [htot, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        · simp only [hlt, ↓reduceIte, Nat.sub_zero]
          have htot : 2 ^ 32 + a.toNat - b.toNat =
              (a.toNat % 2 ^ k - b.toNat % 2 ^ k) +
              2 ^ k * (2 ^ (32 - k) + a.toNat / 2 ^ k - b.toNat / 2 ^ k) := by omega
          rw [htot, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hbit_a : a.getLsbD k = decide (a.toNat / 2 ^ k % 2 = 1) := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        cases hq2 : a.toNat / 2 ^ k % 2 with
        | zero => rfl
        | succ n =>
          have : n = 0 := by omega
          subst this; rfl
      have hbit_b : b.getLsbD k = decide (b.toNat / 2 ^ k % 2 = 1) := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        cases hq2 : b.toNat / 2 ^ k % 2 with
        | zero => rfl
        | succ n =>
          have : n = 0 := by omega
          subst this; rfl
      have h2pow_even : 2 ^ (32 - k) % 2 = 0 := by
        have h2 : 2 ^ (32 - k) = 2 * 2 ^ (32 - k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [h2]; simp
      have hlhs : (1 &&& ((2 ^ 32 + a.toNat - b.toNat) % 2 ^ 32) / 2 ^ k != 0) =
                  decide (((2 ^ 32 + a.toNat - b.toNat) % 2 ^ 32) / 2 ^ k % 2 = 1) := by
        rw [Nat.and_comm, Nat.and_one_is_mod]
        cases hq2 : ((2 ^ 32 + a.toNat - b.toNat) % 2 ^ 32) / 2 ^ k % 2 with
        | zero => simp
        | succ n =>
          have : n = 0 := by omega
          subst this; simp
      rw [hlhs, hq, hab, hbit_a, hbit_b]
      have ha2 : a.toNat / 2 ^ k % 2 = 0 ∨ a.toNat / 2 ^ k % 2 = 1 := by omega
      have hb2 : b.toNat / 2 ^ k % 2 = 0 ∨ b.toNat / 2 ^ k % 2 = 1 := by omega
      have hpos32 : 1 ≤ 2 ^ (32 - k) := Nat.two_pow_pos _
      have hmod_par : ∀ (P qa qb br : Nat), P % 2 = 0 → qb < P → (br = 0 ∨ br = 1) →
          (P + qa - qb - br) % 2 = (qa % 2 + 2 - qb % 2 + 2 - br) % 2 := by
        intro P qa qb br hP hqlt hbr
        rcases hbr with rfl | rfl <;> omega
      by_cases hlt : a.toNat % 2 ^ k < b.toNat % 2 ^ k
      · simp only [hlt, ↓reduceIte, hmod_par (2 ^ (32 - k)) (a.toNat / 2 ^ k) (b.toNat / 2 ^ k) 1 h2pow_even hblt (Or.inr rfl)]
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2]
      · simp only [hlt, ↓reduceIte, Nat.sub_zero]
        have := hmod_par (2 ^ (32 - k)) (a.toNat / 2 ^ k) (b.toNat / 2 ^ k) 0 h2pow_even hblt (Or.inl rfl)
        rw [Nat.sub_zero] at this
        rw [this]
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2]
    simp only [bx, subBorrow32, BitVec.getLsbD_xor, hsub_bit]
    cases a.getLsbD k <;> cases b.getLsbD k <;> cases decide (a.toNat % 2 ^ k < b.toNat % 2 ^ k) <;> rfl
  refine ⟨by rw [hmod 0 (by omega)]; simp [Nat.mod_one], ?_⟩
  intro i hi
  rw [hmod i (by omega), hmod (i + 1) (by omega)]
  have ha_step : a.toNat % 2 ^ (i + 1) = a.toNat % 2 ^ i + 2 ^ i * Bool.toNat (a.getLsbD i) := by
    have : (a.toNat / 2 ^ i) % 2 = Bool.toNat (a.getLsbD i) := by
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases h : (a.toNat / 2 ^ i) % 2 with
      | zero => simp
      | succ n =>
        have : n = 0 := by omega
        subst this; simp
    rw [nat_div_two_pow_succ_mod_two, this]
  have hb_step : b.toNat % 2 ^ (i + 1) = b.toNat % 2 ^ i + 2 ^ i * Bool.toNat (b.getLsbD i) := by
    have : (b.toNat / 2 ^ i) % 2 = Bool.toNat (b.getLsbD i) := by
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases h : (b.toNat / 2 ^ i) % 2 with
      | zero => simp
      | succ n =>
        have : n = 0 := by omega
        subst this; simp
    rw [nat_div_two_pow_succ_mod_two, this]
  have ham := Nat.mod_lt a.toNat (Nat.two_pow_pos i)
  have hbm := Nat.mod_lt b.toNat (Nat.two_pow_pos i)
  rw [ha_step, hb_step]
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;>
    by_cases hlt : a.toNat % 2 ^ i < b.toNat % 2 ^ i <;>
    simp [hlt] <;> omega

private def s0Taps (j : Nat) : List Nat :=
  let a := (j + 7) &&& 31
  let b := (j + 18) &&& 31
  if j + 3 < 32 then [a, b, j + 3] else [a, b]

private theorem s0_bit_eq_taps (x : BitVec 32) (j : Nat) (hj : j < 32) :
    (s0_32 x).getLsbD j = (s0Taps j).foldl (fun acc t => Bool.xor acc (x.toNat.testBit t)) false := by
  have hrot_bit : ∀ (n : Nat), n < 32 → (rotr32 x n).getLsbD j = x.toNat.testBit ((j + n) &&& 31) := by
    intro n hn
    simp only [rotr32, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
               hj, decide_true, Bool.true_and]
    by_cases h1 : 32 - n ≤ j
    · have hlt_nj : ¬ (j < 32 - n) := by omega
      have hf : x.getLsbD (n + j) = false := BitVec.getLsbD_of_ge x (n + j) (by omega)
      have hidx : (j + n) &&& 31 = j - (32 - n) := by
        have : j + n = 32 + (j - (32 - n)) := by omega
        rw [this, show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        rw [show (2 ^ 5 : Nat) = 32 by decide, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hf, hidx]
      simp only [hlt_nj, decide_false, Bool.not_false, Bool.true_and, Bool.false_or, BitVec.getLsbD]
    · have hlt_nj : j < 32 - n := by omega
      have hidx : (j + n) &&& 31 = n + j := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
            show (2 ^ 5 : Nat) = 32 by decide, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hidx]
      simp only [hlt_nj, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, BitVec.getLsbD]
  have hsh : (x >>> 3).getLsbD j = (if j + 3 < 32 then x.toNat.testBit (j + 3) else false) := by
    rw [BitVec.getLsbD_ushiftRight]
    by_cases h3 : j + 3 < 32
    · simp only [h3, ↓reduceIte, BitVec.getLsbD, Nat.add_comm]
    · simp only [h3, ↓reduceIte, BitVec.getLsbD_of_ge x (3 + j) (by omega)]
  simp only [s0_32, BitVec.getLsbD_xor, hrot_bit 7 (by omega), hrot_bit 18 (by omega), hsh, s0Taps]
  by_cases h3 : j + 3 < 32
  · simp only [h3, ↓reduceIte, List.foldl_cons, List.foldl_nil, Bool.false_xor]
  · simp only [h3, ↓reduceIte, List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_false]

-- Pure-kernel structural Nat bitmask decision tree checker (0 axioms, 0 let rec, 0 native_decide!)
inductive BTree where
  | D : BTree
  | S : Nat → BTree
  | B : Nat → BTree → BTree → BTree

def propBxStepList (din : Nat) : List Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | [], v, k, c => (v, k, c)
  | i :: is, v, k, c =>
    if k.testBit i && !k.testBit (i + 1) && (din.testBit i == v.testBit i) then
      propBxStepList din is
        (v ||| ((if v.testBit i then 1 else 0) <<< (i + 1)))
        (k ||| (1 <<< (i + 1)))
        true
    else
      propBxStepList din is v k c

def propBxLoop (din : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, bv, bk => (bv, bk)
  | fuel + 1, bv, bk =>
    let (bv', bk', ch) := propBxStepList din (List.range 31) bv bk false
    if ch then propBxLoop din fuel bv' bk' else (bv', bk')

def propBx (din bv bk : Nat) : Nat × Nat :=
  propBxLoop din 32 bv bk

def partialRefutedLoop (din tgt bv bk : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, bVal, bSet, dyVal, dySet =>
    if dySet.testBit 31 && bSet.testBit 31 then
      dyVal.testBit 31 != Bool.xor (tgt.testBit 31) (bVal.testBit 31)
    else false
  | r + 1, j, bVal, bSet, dyVal, dySet =>
    let taps := s0Taps j
    if taps.all (fun t => bk.testBit t) then
      let dx := bv ^^^ din
      let dyj := taps.foldl (fun acc t => Bool.xor acc (dx.testBit t)) false
      let dyV' := if dyj then dyVal ||| (1 <<< j) else dyVal
      let dyS' := dySet ||| (1 <<< j)
      let tj := tgt.testBit j
      let bj := Bool.xor dyj tj
      if bSet.testBit j && (bVal.testBit j != bj) then true
      else
        let bV1 := if bj then bVal ||| (1 <<< j) else bVal
        let bS1 := bSet ||| (1 <<< j)
        if j < 31 && !dyj then
          if bSet.testBit (j + 1) && (bVal.testBit (j + 1) != tj) then true
          else
            let bV2 := if tj then bV1 ||| (1 <<< (j + 1)) else bV1
            let bS2 := bS1 ||| (1 <<< (j + 1))
            partialRefutedLoop din tgt bv bk r (j + 1) bV2 bS2 dyV' dyS'
        else
          partialRefutedLoop din tgt bv bk r (j + 1) bV1 bS1 dyV' dyS'
    else
      partialRefutedLoop din tgt bv bk r (j + 1) bVal bSet dyVal dySet

def partialRefuted (din tgt bv bk : Nat) : Bool :=
  partialRefutedLoop din tgt bv bk 32 0 0 1 0 0

def checkBTree (din tgt : Nat) (allowed : List Nat) (t : BTree) (bv bk : Nat) : Bool :=
  let (bv, bk) := propBx din bv bk
  match t with
  | .D => partialRefuted din tgt bv bk
  | .S v => (bk == 0xffffffff) && (bv == v) && (v < 2 ^ 32) && allowed.contains v
  | .B i t0 t1 =>
    (i < 32) && !(bk.testBit i) && !(bv.testBit i) &&
    checkBTree din tgt allowed t0 bv (bk ||| (1 <<< i)) &&
    checkBTree din tgt allowed t1 (bv ||| (1 <<< i)) (bk ||| (1 <<< i))

private def validBxNat (din tgt bx : Nat) : Prop :=
  bx.testBit 0 = false ∧
  (∀ i, i < 31 → din.testBit i = bx.testBit i → bx.testBit (i + 1) = bx.testBit i) ∧
  let dx := bx ^^^ din
  let dy := fun j => (s0Taps j).foldl (fun acc t => Bool.xor acc (dx.testBit t)) false
  let b := fun j => Bool.xor (dy j) (tgt.testBit j)
  b 0 = false ∧
  (∀ j, j < 31 → dy j = false → b j = tgt.testBit j ∧ b (j + 1) = tgt.testBit j) ∧
  (∀ j, j < 31 → dy j = true → b j = !tgt.testBit j)

private def agrees (f : Nat → Bool) (val set : Nat) : Prop :=
  (∀ i, set.testBit i = true → f i = val.testBit i) ∧
  (∀ i, set.testBit i = false → val.testBit i = false)

private theorem agrees_set (f : Nat → Bool) (val set j : Nat) (b : Bool)
    (h : agrees f val set) (hnew : set.testBit j = false) (hfj : f j = b) :
    agrees f (if b then val ||| (1 <<< j) else val) (set ||| (1 <<< j)) := by
  have hvalj : val.testBit j = false := h.2 j hnew
  constructor
  · intro m hm
    rw [Nat.testBit_or, testBit_one_shiftLeft] at hm
    by_cases hmj : m = j
    · subst hmj
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hfj.trans hvalj.symm
      · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true]
        exact hfj
    · have hms : set.testBit m = true := by simpa [hmj] using hm
      have hfm := h.1 m hms
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hfm]
      · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, hmj, decide_false, Bool.or_false, hfm]
  · intro m hm
    rw [Nat.testBit_or, testBit_one_shiftLeft] at hm
    have hms : set.testBit m = false := by
      cases hs : set.testBit m <;> simp_all
    have hmj : m ≠ j := by intro heq; subst heq; simp at hm
    have hvm := h.2 m hms
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hvm]
    · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, hmj, decide_false, Bool.or_false, hvm]

private theorem propBxStepList_sound (din tgt bx : Nat) (hv : validBxNat din tgt bx)
    (l : List Nat) (hlt : ∀ i ∈ l, i < 31) :
    ∀ v k c, agrees bx.testBit v k →
    agrees bx.testBit (propBxStepList din l v k c).1 (propBxStepList din l v k c).2.1 := by
  induction l with
  | nil => intro v k c h; exact h
  | cons i is ih =>
    intro v k c h
    have hi31 : i < 31 := hlt i (by simp)
    have his : ∀ j ∈ is, j < 31 := fun j hj => hlt j (by simp [hj])
    unfold propBxStepList
    split
    · rename_i hcond
      apply ih his
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hki, hkn⟩, hdi⟩
      have hbx_i : bx.testBit i = v.testBit i := h.1 i hki
      have hbx_ip1 : bx.testBit (i + 1) = v.testBit i := by
        rw [hv.2.1 i hi31 (by rw [hdi, hbx_i]), hbx_i]
      have hset := agrees_set bx.testBit v k (i + 1) (v.testBit i) h hkn hbx_ip1
      cases hv_i : v.testBit i
      · simpa [hv_i] using hset
      · simpa [hv_i] using hset
    · exact ih his v k c h

private theorem propBx_sound (din tgt bx bv bk : Nat)
    (hv : validBxNat din tgt bx) (hag : agrees bx.testBit bv bk) :
    agrees bx.testBit (propBx din bv bk).1 (propBx din bv bk).2 := by
  have hloop : ∀ (fuel v k : Nat), agrees bx.testBit v k →
      agrees bx.testBit (propBxLoop din fuel v k).1 (propBxLoop din fuel v k).2 := by
    intro fuel
    induction fuel with
    | zero => intro v k h; exact h
    | succ f ih =>
      intro v k h
      unfold propBxLoop
      have hs := propBxStepList_sound din tgt bx hv (List.range 31)
        (fun i hi => by simpa using hi) v k false h
      dsimp only
      split
      · exact ih _ _ hs
      · exact hs
  exact hloop 32 bv bk hag

private theorem agrees_set_or_same (f : Nat → Bool) (val set j : Nat) (b : Bool)
    (h : agrees f val set) (hfj : f j = b) :
    agrees f (if b then val ||| (1 <<< j) else val) (set ||| (1 <<< j)) := by
  by_cases hs : set.testBit j = true
  · have hvj : val.testBit j = b := (h.1 j hs).symm.trans hfj
    have hset_eq : set ||| (1 <<< j) = set := by
      apply Nat.eq_of_testBit_eq; intro m
      rw [Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hmj : m = j
      · subst hmj; simp [hs]
      · simp [hmj]
    have hval_eq : (if b then val ||| (1 <<< j) else val) = val := by
      cases b
      · rfl
      · apply Nat.eq_of_testBit_eq; intro m
        simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft]
        by_cases hmj : m = j
        · subst hmj; simp [hvj]
        · simp [hmj]
    rw [hset_eq, hval_eq]; exact h
  · have hnew : set.testBit j = false := by cases h0 : set.testBit j <;> simp_all
    exact agrees_set f val set j b h hnew hfj

private theorem partialRefuted_sound (din tgt bx bv bk : Nat)
    (hv : validBxNat din tgt bx) (hag : agrees bx.testBit bv bk) :
    partialRefuted din tgt bv bk = false := by
  let dx := bx ^^^ din
  let dy : Nat → Bool := fun j => (s0Taps j).foldl (fun acc t => Bool.xor acc (dx.testBit t)) false
  let b : Nat → Bool := fun j => Bool.xor (dy j) (tgt.testBit j)
  have hloop : ∀ (rem j bVal bSet dyVal dySet : Nat),
      j + rem = 32 →
      agrees b bVal bSet →
      agrees dy dyVal dySet →
      partialRefutedLoop din tgt bv bk rem j bVal bSet dyVal dySet = false := by
    intro rem
    induction rem with
    | zero =>
      intro j bVal bSet dyVal dySet hj hba hdya
      have hj32 : j = 32 := by omega
      subst hj32
      unfold partialRefutedLoop
      by_cases hds : dySet.testBit 31 = true
      · by_cases hbs : bSet.testBit 31 = true
        · have h1 := hdya.1 31 hds
          have h2 := hba.1 31 hbs
          simp only [hds, hbs, Bool.and_self, ↓reduceIte, ← h1, ← h2, b]
          cases dy 31 <;> cases tgt.testBit 31 <;> rfl
        · simp only [hds, hbs, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [hds, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | succ r ih =>
      intro j bVal bSet dyVal dySet hj hba hdya
      unfold partialRefutedLoop
      by_cases htaps : (s0Taps j).all (fun t => bk.testBit t) = true
      · simp only [htaps, ↓reduceIte]
        have hdy_eq : (s0Taps j).foldl (fun acc t => Bool.xor acc ((bv ^^^ din).testBit t)) false = dy j := by
          have hall : ∀ t ∈ s0Taps j, (bv ^^^ din).testBit t = dx.testBit t := by
            intro t ht
            have hkt : bk.testBit t = true := (List.all_eq_true.mp htaps) t ht
            simp only [dx, Nat.testBit_xor, hag.1 t hkt]
          dsimp only [dy]
          generalize (false : Bool) = acc
          have hfold : ∀ (l : List Nat) (a : Bool),
              (∀ t ∈ l, (bv ^^^ din).testBit t = dx.testBit t) →
              l.foldl (fun acc t => Bool.xor acc ((bv ^^^ din).testBit t)) a =
              l.foldl (fun acc t => Bool.xor acc (dx.testBit t)) a := by
            intro l; induction l with
            | nil => intro a _; rfl
            | cons x xs ihx =>
              intro a hh; dsimp only [List.foldl]
              rw [hh x (by simp)]; exact ihx _ (fun t ht => hh t (by simp [ht]))
          exact hfold _ acc hall
        rw [hdy_eq]
        have hdya' := agrees_set_or_same dy dyVal dySet j (dy j) hdya rfl
        have hba1 := agrees_set_or_same b bVal bSet j (b j) hba rfl
        have hno_b_clash : (bSet.testBit j && (bVal.testBit j != b j)) = false := by
          cases hbs : bSet.testBit j
          · rfl
          · simp [hba.1 j hbs]
        rw [hno_b_clash]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hjdy : j < 31 ∧ dy j = false
        · rcases hjdy with ⟨hj31, hdyf⟩
          simp only [hj31, hdyf, Bool.not_false, decide_true, Bool.and_self, ↓reduceIte]
          have hbj_eq : b j = tgt.testBit j := by simp only [b, hdyf, Bool.false_xor]
          have hbp1 : b (j + 1) = tgt.testBit j := (hv.2.2.2.1 j hj31 hdyf).2
          have hno_p1 : (bSet.testBit (j + 1) && (bVal.testBit (j + 1) != tgt.testBit j)) = false := by
            cases hbs : bSet.testBit (j + 1)
            · rfl
            · have := hba.1 (j + 1) hbs; rw [← this, hbp1]; simp
          rw [hno_p1]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hba2 := agrees_set_or_same b (if b j then bVal ||| (1 <<< j) else bVal) (bSet ||| (1 <<< j)) (j + 1) (tgt.testBit j) hba1 hbp1
          rw [hbj_eq] at hba2
          simp only [hdyf, Bool.false_eq_true, ↓reduceIte] at hdya'
          simp only [Bool.false_xor]
          exact ih (j + 1) _ _ _ _ (by omega) hba2 hdya'
        · have hfalse : (decide (j < 31) && !dy j) = false := by
            by_cases h31 : j < 31
            · cases hd : dy j
              · exact absurd ⟨h31, hd⟩ hjdy
              · simp
            · simp [h31]
          rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (j + 1) _ _ _ _ (by omega) hba1 hdya'
      · simp only [htaps, Bool.false_eq_true, ↓reduceIte]
        exact ih (j + 1) bVal bSet dyVal dySet (by omega) hba hdya
  unfold partialRefuted
  apply hloop 32 0 0 1 0 0 rfl
  · constructor
    · intro i hi
      have hi0 : i = 0 := by
        have h1 : Nat.testBit 1 i = decide (i = 0) := testBit_one_shiftLeft 0 i
        rw [h1] at hi; exact decide_eq_true_eq.mp hi
      subst hi0; exact hv.2.2.1.trans (Nat.zero_testBit 0).symm
    · intro i _; exact Nat.zero_testBit i
  · constructor
    · intro i hi; exact absurd hi (by rw [Nat.zero_testBit]; decide)
    · intro i _; exact Nat.zero_testBit i

private theorem checkBTree_sound (din tgt : Nat) (allowed : List Nat)
    (t : BTree) (bx bv bk : Nat)
    (hchk : checkBTree din tgt allowed t bv bk = true)
    (hv : validBxNat din tgt bx) (hag : agrees bx.testBit bv bk) :
    bx % 2 ^ 32 ∈ allowed := by
  induction t generalizing bv bk with
  | D =>
    unfold checkBTree at hchk
    have hag' := propBx_sound din tgt bx bv bk hv hag
    have hpf := partialRefuted_sound din tgt bx (propBx din bv bk).1 (propBx din bv bk).2 hv hag'
    simp [hpf] at hchk
  | S v =>
    unfold checkBTree at hchk
    have hag' := propBx_sound din tgt bx bv bk hv hag
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hchk
    rcases hchk with ⟨⟨⟨hbk, hbv⟩, hvlt⟩, hmem⟩
    have hbmod : bx % 2 ^ 32 = v := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < 32
      · simp only [decide_eq_true hi, Bool.true_and]
        have hki : (propBx din bv bk).2.testBit i = true := by
          rw [hbk]
          exact (Nat.testBit_two_pow_sub_one 32 i).trans (decide_eq_true hi)
        rw [hag'.1 i hki, hbv]
      · simp only [decide_eq_false hi, Bool.false_and]
        symm
        rw [Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp
    exact hbmod ▸ hmem
  | B i t0 t1 ih0 ih1 =>
    unfold checkBTree at hchk
    have hag' := propBx_sound din tgt bx bv bk hv hag
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨⟨_, hki⟩, _⟩, h0⟩, h1⟩
    cases hxi : bx.testBit i
    · apply ih0 _ _ h0
      have := agrees_set bx.testBit (propBx din bv bk).1 (propBx din bv bk).2 i false hag' hki hxi
      simpa using this
    · apply ih1 _ _ h1
      have := agrees_set bx.testBit (propBx din bv bk).1 (propBx din bv bk).2 i true hag' hki hxi
      simpa using this

private theorem s0_32_xor_lin (a b : BitVec 32) :
    s0_32 a ^^^ s0_32 b = s0_32 (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [s0_32, rotr32_xor a b 7 (by omega), rotr32_xor a b 18 (by omega),
             BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  exact (bool_xor3_zip _ _ _ _ _ _).symm

private theorem subBorrow_xor_eq (w d : BitVec 32) :
    w ^^^ (w - d) = subBorrow32 w d ^^^ d := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [subBorrow32, BitVec.getLsbD_xor]
  cases w.getLsbD i <;> cases d.getLsbD i <;> cases (w - d).getLsbD i <;> rfl

private theorem bx_valid_of_s0_eq (w din tgt : BitVec 32)
    (h : s0_32 w - s0_32 (w - din) = tgt) :
    validBxNat din.toNat tgt.toNat (subBorrow32 w din).toNat := by
  let bx := subBorrow32 w din
  have hdy_bv : s0_32 w ^^^ s0_32 (w - din) = s0_32 (bx ^^^ din) := by
    rw [s0_32_xor_lin, subBorrow_xor_eq]
  have hrec := sub_borrow_rec w din
  have hrec_y := sub_borrow_rec (s0_32 w) (s0_32 (w - din))
  have hb_eq : subBorrow32 (s0_32 w) (s0_32 (w - din)) = s0_32 (bx ^^^ din) ^^^ tgt := by
    simp only [subBorrow32, h, hdy_bv]
  have hdy_tap : ∀ j, j < 32 →
      (s0Taps j).foldl (fun acc t => Bool.xor acc ((bx.toNat ^^^ din.toNat).testBit t)) false =
      (s0_32 (bx ^^^ din)).getLsbD j := by
    intro j hj
    have hxt : (bx ^^^ din).toNat = bx.toNat ^^^ din.toNat := rfl
    rw [← hxt]
    exact (s0_bit_eq_taps (bx ^^^ din) j hj).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [BitVec.getLsbD] using hrec.1
  · intro i hi hdi
    have hdi' : din.getLsbD i = bx.getLsbD i := by simpa [BitVec.getLsbD] using hdi
    simpa [BitVec.getLsbD] using (hrec.2 i hi).1 hdi'
  · have hy0 := hrec_y.1
    rw [hb_eq] at hy0
    dsimp only
    rw [hdy_tap 0 (by omega)]
    simpa [BitVec.getLsbD, BitVec.getLsbD_xor] using hy0
  · intro j hj hdyf
    dsimp only at hdyf ⊢
    rw [hdy_tap j (by omega)] at hdyf ⊢
    have hyeq : (s0_32 w).getLsbD j = (s0_32 (w - din)).getLsbD j := by
      have hx := congrArg (fun x => x.getLsbD j) hdy_bv
      simp only [BitVec.getLsbD_xor, hdyf] at hx
      cases ha : (s0_32 w).getLsbD j <;> cases hb : (s0_32 (w - din)).getLsbD j <;> simp_all
    have hbj : (subBorrow32 (s0_32 w) (s0_32 (w - din))).getLsbD j = tgt.getLsbD j := by
      have hx := congrArg (fun x => x.getLsbD j) hb_eq
      simp only [BitVec.getLsbD_xor, hdyf, Bool.false_xor] at hx
      exact hx
    have hbjp1 : (subBorrow32 (s0_32 w) (s0_32 (w - din))).getLsbD (j + 1) = tgt.getLsbD j := by
      cases hbxj : (subBorrow32 (s0_32 w) (s0_32 (w - din))).getLsbD j <;>
        cases hy' : (s0_32 (w - din)).getLsbD j <;>
        cases hy : (s0_32 w).getLsbD j
      · exact ((hrec_y.2 j hj).1 (by rw [hy', hbxj])).trans (by rw [← hbj])
      · rw [hyeq] at hy; exact absurd (hy.symm.trans hy') (by decide)
      · rw [hyeq] at hy; exact absurd (hy.symm.trans hy') (by decide)
      · exact ((hrec_y.2 j hj).2.1 hy' hbxj).trans (by rw [hy, ← hbj, hbxj]; rfl)
      · exact ((hrec_y.2 j hj).2.2 hy' hbxj).trans (by rw [hy, ← hbj, hbxj]; rfl)
      · rw [hyeq] at hy; exact absurd (hy.symm.trans hy') (by decide)
      · rw [hyeq] at hy; exact absurd (hy.symm.trans hy') (by decide)
      · exact ((hrec_y.2 j hj).1 (by rw [hy', hbxj])).trans (by rw [← hbj])
    constructor
    · rw [hdyf, Bool.false_xor]
    · rw [hdy_tap (j + 1) (by omega)]
      have hx := congrArg (fun x => x.getLsbD (j + 1)) hb_eq
      simpa [BitVec.getLsbD, BitVec.getLsbD_xor] using (hx.symm.trans hbjp1)
  · intro j hj hdyt
    dsimp only at hdyt ⊢
    rw [hdy_tap j (by omega)] at hdyt ⊢
    rw [hdyt, Bool.true_xor]

-- Compact kernel-verified refutation trees (generated from exact ds_dfs constraints)
def ptreeFtn1 : BTree := (.B 18 .D (.B 13 (.B 14 (.B 26 (.B 29 (.B 17 (.B 28 (.B 27 (.B 16 .D .D) .D) .D) (.B 28 (.B 27 (.B 16 (.B 31 .D .D) .D) .D) .D)) (.B 30 (.B 17 (.B 28 (.B 27 (.B 16 .D .D) .D) .D) (.B 28 .D (.B 27 (.B 16 .D .D) (.B 16 .D .D)))) .D)) (.B 16 .D (.B 17 .D .D))) (.B 29 (.B 15 (.B 26 (.B 17 (.B 28 (.B 27 (.B 16 .D .D) .D) .D) (.B 28 .D .D)) .D) (.B 26 .D .D)) (.B 17 (.B 28 (.B 26 (.B 15 (.B 30 (.B 27 (.B 16 .D .D) .D) .D) .D) .D) (.B 26 (.B 15 (.B 30 (.B 27 (.B 16 .D .D) (.B 16 .D (.B 31 .D .D))) .D) .D) (.B 15 .D (.B 30 .D .D)))) (.B 28 (.B 26 (.B 15 (.B 30 (.B 27 (.B 16 (.B 31 .D .D) .D) .D) .D) .D) .D) (.B 26 (.B 15 (.B 30 (.B 27 (.B 16 .D .D) (.B 16 .D .D)) .D) .D) (.B 15 .D .D)))))) (.B 29 (.B 15 (.B 26 (.B 17 (.B 28 .D .D) (.B 28 (.B 27 (.B 16 .D .D) .D) .D)) .D) (.B 26 .D .D)) (.B 17 (.B 28 (.B 26 (.B 15 (.B 30 .D .D) .D) .D) (.B 26 (.B 15 (.B 30 .D .D) .D) (.B 15 .D .D))) (.B 28 (.B 26 (.B 15 (.B 30 .D .D) .D) .D) (.B 26 (.B 15 (.B 30 .D .D) .D) (.B 15 .D (.B 30 .D (.S 0xffffe000)))))))))
def ptreeFtn  : BTree := (.B 15 (.B 16 (.B 7 .D (.B 22 (.B 12 (.B 24 (.B 25 (.B 26 (.B 27 (.B 28 (.B 29 (.B 30 (.B 31 .D .D) .D) .D) (.B 21 (.B 6 .D .D) .D)) (.B 21 (.B 6 .D .D) .D)) (.B 21 .D .D)) (.B 21 .D .D)) (.B 21 (.B 6 .D .D) .D)) (.B 26 (.B 27 (.B 30 (.B 31 .D .D) (.B 21 (.B 6 .D .D) .D)) (.B 13 (.B 24 .D .D) (.B 24 (.B 14 (.B 25 .D .D) (.B 25 .D .D)) .D))) .D)) (.B 26 (.B 30 (.B 31 .D (.B 21 (.B 6 (.B 23 (.B 12 .D (.B 27 .D (.B 13 .D (.B 24 .D .D)))) (.B 12 .D .D)) .D) (.B 6 .D (.B 23 (.B 12 .D (.B 27 .D (.B 13 .D (.B 24 (.B 14 .D .D) .D)))) .D)))) (.B 21 (.B 6 (.B 23 (.B 12 .D (.B 27 (.B 24 (.B 13 .D (.B 28 (.B 25 .D .D) .D)) (.B 13 .D .D)) (.B 13 (.B 24 .D .D) (.B 24 .D .D)))) (.B 12 .D .D)) .D) (.B 6 .D (.B 23 (.B 12 .D (.B 27 (.B 24 (.B 13 .D (.B 28 (.B 25 .D .D) .D)) .D) (.B 13 (.B 24 .D .D) (.B 24 (.B 14 (.B 25 .D .D) (.B 25 .D .D)) .D)))) .D)))) (.B 12 (.B 23 .D (.B 21 (.B 6 .D .D) (.B 6 .D (.S 0xffe00fc0)))) .D)))) (.B 7 (.B 18 .D (.B 22 (.B 11 (.B 8 (.B 19 .D (.B 26 (.B 27 (.B 29 (.B 30 (.B 6 .D (.B 25 (.B 10 (.B 21 .D (.B 17 .D (.B 28 (.B 24 .D .D) .D))) (.B 21 (.B 17 .D (.B 28 (.B 24 .D .D) .D)) .D)) (.B 10 (.B 21 .D (.B 17 .D (.B 28 (.B 24 .D (.B 9 .D .D)) .D))) (.B 21 (.B 17 .D (.B 28 (.B 24 .D (.B 9 .D (.B 20 .D .D))) .D)) .D)))) .D) (.B 20 .D (.B 9 (.B 24 (.B 17 (.B 28 .D .D) (.B 28 .D .D)) .D) .D))) .D) .D)) (.B 19 (.B 24 (.B 25 (.B 26 (.B 27 (.B 29 (.B 30 .D .D) (.B 21 (.B 6 .D .D) .D)) .D) .D) .D) .D) .D)) (.B 26 (.B 19 (.B 8 .D (.B 12 .D (.B 27 (.B 30 (.B 31 (.B 24 (.B 13 .D (.B 6 .D (.B 21 .D (.B 17 .D (.B 28 .D (.B 14 .D .D)))))) (.B 13 .D .D)) .D) (.B 24 (.B 13 .D (.B 6 .D (.B 21 .D (.B 17 .D (.B 28 .D (.B 14 .D (.B 25 .D .D))))))) (.B 13 .D .D))) (.B 14 (.B 25 (.B 24 .D (.B 13 .D .D)) .D) (.B 25 .D .D))))) (.B 8 (.B 12 (.B 27 (.B 29 (.B 30 (.B 6 .D (.B 25 (.B 10 .D (.B 21 (.B 17 .D (.B 28 (.B 24 .D .D) .D)) (.B 17 .D (.B 28 (.B 24 .D .D) .D)))) (.B 10 (.B 21 (.B 17 .D (.B 28 (.B 24 .D (.B 9 .D .D)) .D)) (.B 17 .D (.B 28 (.B 24 .D (.B 9 .D .D)) .D))) .D))) .D) (.B 20 .D (.B 9 (.B 24 (.B 17 (.B 28 .D .D) (.B 28 .D .D)) .D) .D))) (.B 17 .D (.B 20 .D (.B 9 (.B 24 (.B 25 (.B 10 .D .D) .D) .D) .D)))) .D) .D)) (.B 12 .D (.B 8 .D (.B 19 (.B 14 (.B 25 (.B 24 .D (.B 13 .D .D)) (.B 24 (.B 13 .D (.B 17 .D .D)) (.B 13 (.B 17 .D .D) .D))) (.B 25 (.B 24 .D (.B 13 .D .D)) (.B 24 (.B 13 .D .D) (.B 13 .D .D)))) .D))))) (.B 11 (.B 26 (.B 27 (.B 29 (.B 28 (.B 17 .D (.B 21 .D (.B 25 (.B 10 (.B 6 .D (.B 23 (.B 8 (.B 19 .D .D) .D) (.B 8 .D (.B 19 .D .D)))) (.B 6 .D (.B 23 (.B 8 (.B 19 .D .D) .D) (.B 8 .D .D)))) .D))) (.B 17 (.B 21 (.B 25 .D (.B 10 (.B 6 (.B 23 (.B 8 (.B 19 .D .D) .D) .D) .D) (.B 6 (.B 23 (.B 8 (.B 19 .D .D) .D) .D) .D))) .D) .D)) (.B 19 (.B 8 .D (.B 23 .D .D)) (.B 8 (.B 23 .D .D) .D))) .D) .D) (.B 26 (.B 28 (.B 24 (.B 20 (.B 9 (.B 13 (.B 17 (.B 29 (.B 31 (.B 21 (.B 25 .D .D) .D) (.B 21 (.B 25 .D .D) .D)) (.B 19 (.B 8 .D .D) .D)) (.B 29 (.B 31 (.B 21 .D (.B 25 .D .D)) (.B 21 .D (.B 25 .D .D))) .D)) (.B 17 (.B 31 (.B 21 (.B 25 .D .D) .D) (.B 21 (.B 25 .D .D) .D)) (.B 31 (.B 21 .D (.B 25 .D .D)) (.B 21 .D (.B 25 .D .D))))) (.B 13 (.B 25 (.B 17 (.B 29 (.B 31 (.B 21 .D .D) (.B 21 .D .D)) (.B 19 (.B 8 .D (.B 21 .D .D)) .D)) (.B 29 (.B 31 (.B 21 .D .D) (.B 21 .D .D)) .D)) .D) (.B 17 (.B 31 (.B 21 (.B 6 .D .D) .D) (.B 21 (.B 6 .D .D) .D)) (.B 31 (.B 21 .D (.B 6 .D .D)) (.B 21 .D (.B 6 .D .D)))))) (.B 9 (.B 13 (.B 17 .D (.B 29 (.B 31 (.B 25 (.B 10 .D .D) .D) (.B 25 (.B 10 .D .D) .D)) .D)) (.B 17 .D (.B 31 (.B 25 (.B 30 (.B 19 .D (.B 8 (.B 23 .D (.B 12 (.B 27 .D (.B 6 .D .D)) .D)) .D)) (.B 19 (.B 8 .D (.B 23 (.B 12 (.B 27 .D (.B 6 .D (.B 10 .D .D))) .D) .D)) .D)) .D) (.B 25 (.B 30 (.B 19 (.B 8 .D (.B 23 (.B 12 (.B 27 .D (.B 6 .D (.B 10 .D .D))) .D) .D)) (.B 8 (.B 23 .D (.B 12 (.B 27 .D (.B 6 .D .D)) .D)) .D)) (.B 19 (.B 8 .D (.B 23 (.B 12 (.B 27 .D (.B 6 .D (.B 10 .D .D))) .D) .D)) (.B 8 (.B 23 .D (.B 12 (.B 27 .D (.B 6 .D .D)) .D)) .D))) .D)))) (.B 6 (.B 13 (.B 25 (.B 17 .D .D) .D) (.B 17 .D .D)) .D))) (.B 20 (.B 9 (.B 13 (.B 10 (.B 17 (.B 29 (.B 31 (.B 21 (.B 6 (.B 8 (.B 19 .D .D) .D) .D) .D) (.B 21 (.B 6 (.B 8 (.B 19 .D .D) .D) .D) .D)) (.B 19 (.B 8 .D .D) .D)) (.B 29 (.B 31 (.B 21 .D .D) (.B 21 .D .D)) .D)) .D) (.B 17 (.B 31 (.B 21 (.B 30 (.B 19 (.B 8 .D .D) (.B 8 .D .D)) (.B 19 (.B 8 .D .D) (.B 8 .D .D))) .D) (.B 21 (.B 30 (.B 19 .D (.B 8 .D .D)) (.B 19 (.B 8 .D .D) .D)) .D)) (.B 31 (.B 21 .D .D) (.B 21 .D .D)))) (.B 13 .D (.B 14 .D (.B 17 (.B 29 .D (.B 19 (.B 8 .D .D) .D)) (.B 29 (.B 31 (.B 21 .D .D) (.B 21 .D .D)) (.B 19 (.B 8 .D .D) .D)))))) .D)) (.B 14 (.B 19 (.B 8 .D (.B 25 (.B 23 (.B 12 (.B 24 .D .D) (.B 27 (.B 24 .D (.B 13 .D .D)) (.B 24 .D (.B 13 .D .D)))) .D) .D)) (.B 8 (.B 20 .D (.B 9 (.B 17 .D (.B 13 (.B 24 (.B 23 .D (.B 12 (.B 27 .D (.B 25 (.B 10 .D .D) .D)) (.B 27 (.B 25 (.B 10 .D .D) .D) .D))) .D) .D)) .D)) .D)) (.B 19 (.B 8 .D (.B 25 .D .D)) .D))) (.B 12 .D (.B 14 (.B 19 (.B 8 .D (.B 23 (.B 25 (.B 24 .D (.B 13 .D .D)) (.B 24 (.B 13 .D (.B 17 .D .D)) (.B 13 (.B 17 .D .D) .D))) .D)) (.B 8 (.B 23 .D (.B 10 (.B 20 .D (.B 9 (.B 6 .D .D) .D)) (.B 20 .D (.B 9 (.B 6 .D .D) .D)))) .D)) (.B 19 (.B 8 .D (.B 23 (.B 25 (.B 24 .D (.B 13 .D .D)) (.B 24 (.B 13 .D .D) (.B 13 .D .D))) .D)) .D))))))) (.B 18 (.B 22 (.B 12 (.B 24 (.B 25 (.B 26 (.B 27 (.B 29 (.B 30 (.B 31 (.B 21 (.B 6 .D .D) .D) .D) .D) (.B 21 (.B 6 .D .D) .D)) (.B 17 (.B 21 (.B 6 .D .D) .D) (.B 21 .D .D))) .D) .D) .D) (.B 26 (.B 27 (.B 30 (.B 31 (.B 24 (.B 13 .D (.B 6 .D (.B 21 .D .D))) (.B 13 .D .D)) .D) (.B 24 (.B 13 .D (.B 6 .D (.B 21 .D .D))) (.B 13 .D .D))) (.B 14 (.B 25 (.B 24 (.B 13 .D .D) .D) .D) (.B 25 .D .D))) (.B 14 (.B 25 (.B 24 (.B 13 .D .D) .D) (.B 24 (.B 13 .D (.B 17 .D (.B 21 .D .D))) (.B 13 (.B 17 (.B 21 (.B 6 .D .D) .D) .D) .D))) (.B 25 (.B 24 (.B 13 .D (.B 17 .D .D)) .D) (.B 24 (.B 13 .D .D) (.B 13 .D .D)))))) (.B 26 (.B 30 (.B 31 (.B 23 (.B 12 .D (.B 27 (.B 24 (.B 13 .D (.B 6 (.B 21 (.B 17 (.B 28 .D (.B 14 .D (.B 25 .D .D))) .D) .D) (.B 21 .D (.B 17 .D (.B 28 .D .D))))) (.B 13 .D .D)) .D)) (.B 12 .D .D)) .D) (.B 23 (.B 12 .D (.B 27 (.B 24 (.B 13 .D (.B 6 (.B 21 (.B 17 (.B 28 (.B 25 .D .D) (.B 14 (.B 25 .D .D) (.B 25 .D .D))) .D) .D) (.B 21 .D (.B 17 .D (.B 28 (.B 25 .D .D) .D))))) (.B 13 .D .D)) (.B 14 (.B 25 (.B 24 (.B 13 .D .D) .D) .D) (.B 25 .D .D)))) (.B 12 .D .D))) (.B 12 .D (.B 23 (.B 14 (.B 25 (.B 24 (.B 13 .D .D) .D) (.B 24 (.B 13 .D (.B 17 .D (.B 21 .D (.B 6 .D .D)))) (.B 13 (.B 17 (.B 21 (.B 6 (.S 0xff411f80) .D) .D) .D) .D))) (.B 25 (.B 24 (.B 13 .D (.B 17 .D .D)) .D) (.B 24 (.B 13 .D .D) (.B 13 .D .D)))) .D)))) .D))) .D)

private theorem ptreeFtn1_ok :
    checkBTree 0x5dfeb000 0x3f03ffe0 [0xffffe000] ptreeFtn1 0 1 = true := by rfl

private theorem ptreeFtn_ok :
    checkBTree 0xffb087e0 0xa2015000 [0xffe00fc0, 0xff411f80] ptreeFtn 0 1 = true := by rfl

theorem h161_ftn1_fixed_mask (w : BitVec 32)
    (h : s0_32 w - s0_32 (w - 0x5dfeb000#32) = 0x3f03ffe0#32) :
    (w &&& 0x22015020#32) = 0x00000020#32 := by
  have hv := bx_valid_of_s0_eq w 0x5dfeb000#32 0x3f03ffe0#32 h
  have hag : agrees (subBorrow32 w 0x5dfeb000#32).toNat.testBit 0 1 := by
    constructor
    · intro i hi
      have hi0 : i = 0 := by
        have := testBit_one_shiftLeft 0 i; simp at this; rw [this] at hi; exact decide_eq_true_eq.mp hi
      subst hi0; simp [hv.1]
    · intro i _; simp
  have hmem := checkBTree_sound 0x5dfeb000 0x3f03ffe0 [0xffffe000] ptreeFtn1
    (subBorrow32 w 0x5dfeb000#32).toNat 0 1 ptreeFtn1_ok hv hag
  have hbx : subBorrow32 w 0x5dfeb000#32 = 0xffffe000#32 := by
    apply BitVec.eq_of_toNat_eq
    have hlt := (subBorrow32 w 0x5dfeb000#32).isLt
    rw [Nat.mod_eq_of_lt hlt] at hmem
    simp only [List.mem_singleton] at hmem
    exact hmem
  have hrec := sub_borrow_rec w 0x5dfeb000#32
  have wbit1 : ∀ i, i < 31 → (0x5dfeb000#32).getLsbD i = true →
      (subBorrow32 w 0x5dfeb000#32).getLsbD i = false →
      w.getLsbD i = !(subBorrow32 w 0x5dfeb000#32).getLsbD (i + 1) := by
    intro i hi hd hb; have := (hrec.2 i hi).2.1 hd hb; cases hw : w.getLsbD i <;> simp_all
  have wbit2 : ∀ i, i < 31 → (0x5dfeb000#32).getLsbD i = false →
      (subBorrow32 w 0x5dfeb000#32).getLsbD i = true →
      w.getLsbD i = !(subBorrow32 w 0x5dfeb000#32).getLsbD (i + 1) := by
    intro i hi hd hb; have := (hrec.2 i hi).2.2 hd hb; cases hw : w.getLsbD i <;> simp_all
  have hw12 : w.getLsbD 12 = false := by
    have := wbit1 12 (by omega) (by decide) (by rw [hbx]; decide)
    rw [hbx] at this; exact this.trans (by decide)
  have hw14 : w.getLsbD 14 = false := by
    have := wbit2 14 (by omega) (by decide) (by rw [hbx]; decide)
    rw [hbx] at this; exact this.trans (by decide)
  have hw16 : w.getLsbD 16 = false := by
    have := wbit2 16 (by omega) (by decide) (by rw [hbx]; decide)
    rw [hbx] at this; exact this.trans (by decide)
  have hw25 : w.getLsbD 25 = false := by
    have := wbit2 25 (by omega) (by decide) (by rw [hbx]; decide)
    rw [hbx] at this; exact this.trans (by decide)
  have hw29 : w.getLsbD 29 = false := by
    have := wbit2 29 (by omega) (by decide) (by rw [hbx]; decide)
    rw [hbx] at this; exact this.trans (by decide)
  have hrec_y := sub_borrow_rec (s0_32 w) (s0_32 (w - 0x5dfeb000#32))
  have hdy : s0_32 w ^^^ s0_32 (w - 0x5dfeb000#32) = 0x41040020#32 := by
    rw [s0_32_xor_lin, subBorrow_xor_eq, hbx]; decide
  have hb_y : subBorrow32 (s0_32 w) (s0_32 (w - 0x5dfeb000#32)) = 0x7e07ffc0#32 := by
    simp only [subBorrow32, h, hdy]; decide
  have hy30 : (s0_32 w).getLsbD 30 = true := by
    have hx := congrArg (fun x => x.getLsbD 30) hdy
    simp only [BitVec.getLsbD_xor] at hx
    have hdy30 : (0x41040020#32).getLsbD 30 = true := by decide
    rw [hdy30] at hx
    have hby30 : (subBorrow32 (s0_32 w) (s0_32 (w - 0x5dfeb000#32))).getLsbD 30 = true := by
      rw [hb_y]; decide
    have hby31 : (subBorrow32 (s0_32 w) (s0_32 (w - 0x5dfeb000#32))).getLsbD 31 = false := by
      rw [hb_y]; decide
    cases hy : (s0_32 w).getLsbD 30
    · have hy' : (s0_32 (w - 0x5dfeb000#32)).getLsbD 30 = true := by simp_all
      have := (hrec_y.2 30 (by omega)).1 (by rw [hy', hby30])
      rw [hby30, hby31] at this; exact absurd this (by decide)
    · rfl
  have hw5 : w.getLsbD 5 = true := by
    have hs := s0_bit_eq_taps w 30 (by omega)
    rw [hy30] at hs
    simp only [s0Taps] at hs
    have hsimp : true = Bool.xor (w.toNat.testBit 5) (w.toNat.testBit 16) := by
      simpa using hs
    have hw16n : w.toNat.testBit 16 = false := by simpa [BitVec.getLsbD] using hw16
    rw [hw16n, Bool.xor_false] at hsimp
    simpa [BitVec.getLsbD] using hsimp.symm
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  have hmask : i = 5 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 25 ∨ i = 29 ∨
      (0x22015020#32).getLsbD i = false := by
    have : ∀ j, j < 32 → (0x22015020#32).getLsbD j = true →
        j = 5 ∨ j = 12 ∨ j = 14 ∨ j = 16 ∨ j = 25 ∨ j = 29 := by decide
    cases hmi : (0x22015020#32).getLsbD i
    · right; right; right; right; right; right; rfl
    · rcases this i hi hmi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases hmask with rfl | rfl | rfl | rfl | rfl | rfl | hm0
  · simp only [hw5]; decide
  · simp only [hw12]; decide
  · simp only [hw14]; decide
  · simp only [hw16]; decide
  · simp only [hw25]; decide
  · simp only [hw29]; decide
  · rw [hm0, Bool.and_false]
    have : ∀ j, j < 32 → (0x22015020#32).getLsbD j = false → (0x00000020#32).getLsbD j = false := by decide
    exact (this i hi hm0).symm

theorem h161_ftn_fixed_mask (w : BitVec 32)
    (h : s0_32 w - s0_32 (w - 0xffb087e0#32) = 0xa2015000#32) :
    (w &&& 0x00000010#32) = 0x00000010#32 := by
  have hv := bx_valid_of_s0_eq w 0xffb087e0#32 0xa2015000#32 h
  have hag : agrees (subBorrow32 w 0xffb087e0#32).toNat.testBit 0 1 := by
    constructor
    · intro i hi
      have hi0 : i = 0 := by
        have := testBit_one_shiftLeft 0 i; simp at this; rw [this] at hi; exact decide_eq_true_eq.mp hi
      subst hi0; simp [hv.1]
    · intro i _; simp
  have hmem := checkBTree_sound 0xffb087e0 0xa2015000 [0xffe00fc0, 0xff411f80] ptreeFtn
    (subBorrow32 w 0xffb087e0#32).toNat 0 1 ptreeFtn_ok hv hag
  have hlt := (subBorrow32 w 0xffb087e0#32).isLt
  rw [Nat.mod_eq_of_lt hlt] at hmem
  have hcases : subBorrow32 w 0xffb087e0#32 = 0xffe00fc0#32 ∨
                subBorrow32 w 0xffb087e0#32 = 0xff411f80#32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2
    · left; exact BitVec.eq_of_toNat_eq h1
    · right; exact BitVec.eq_of_toNat_eq h2
  have hrec := sub_borrow_rec w 0xffb087e0#32
  have hrec_y := sub_borrow_rec (s0_32 w) (s0_32 (w - 0xffb087e0#32))
  have hw4 : w.getLsbD 4 = true := by
    rcases hcases with hbx | hbx
    · -- Mode [1]: bx = 0xffe00fc0 -> w[15]=true, y[29]=false (w[4] ^^^ w[15] = false) => w[4] = true!
      have hw15 : w.getLsbD 15 = true := by
        have hst := (hrec.2 15 (by omega)).2.1 (by decide) (by rw [hbx]; decide)
        rw [hbx] at hst; cases hw : w.getLsbD 15 <;> simp_all
      have hdy : s0_32 w ^^^ s0_32 (w - 0xffb087e0#32) = 0x6202b000#32 := by
        rw [s0_32_xor_lin, subBorrow_xor_eq, hbx]; decide
      have hb_y : subBorrow32 (s0_32 w) (s0_32 (w - 0xffb087e0#32)) = 0xc003e000#32 := by
        simp only [subBorrow32, h, hdy]; decide
      have hy29 : (s0_32 w).getLsbD 29 = false := by
        have hx := congrArg (fun x => x.getLsbD 29) hdy
        simp only [BitVec.getLsbD_xor] at hx
        have hdy29 : (0x6202b000#32).getLsbD 29 = true := by decide
        rw [hdy29] at hx
        have hby29 : (subBorrow32 (s0_32 w) (s0_32 (w - 0xffb087e0#32))).getLsbD 29 = false := by
          rw [hb_y]; decide
        have hby30 : (subBorrow32 (s0_32 w) (s0_32 (w - 0xffb087e0#32))).getLsbD 30 = true := by
          rw [hb_y]; decide
        cases hy : (s0_32 w).getLsbD 29
        · rfl
        · have hy' : (s0_32 (w - 0xffb087e0#32)).getLsbD 29 = false := by simp_all
          have hst := (hrec_y.2 29 (by omega)).1 (by rw [hy', hby29])
          rw [hby29, hby30] at hst; exact absurd hst (by decide)
      have hs := s0_bit_eq_taps w 29 (by omega)
      rw [hy29] at hs
      simp only [s0Taps] at hs
      have hsimp : false = Bool.xor (w.toNat.testBit 4) (w.toNat.testBit 15) := by simpa using hs
      have hw15n : w.toNat.testBit 15 = true := by simpa [BitVec.getLsbD] using hw15
      rw [hw15n, Bool.xor_true] at hsimp
      have : w.toNat.testBit 4 = true := by
        cases h4 : w.toNat.testBit 4
        · rw [h4] at hsimp; exact absurd hsimp (by decide)
        · rfl
      simpa [BitVec.getLsbD] using this
    · -- Mode [0]: bx = 0xff411f80 -> w[15]=false, y[29]=true (w[4] ^^^ w[15] = true) => w[4] = true!
      have hw15 : w.getLsbD 15 = false := by
        have hst := (hrec.2 15 (by omega)).2.1 (by decide) (by rw [hbx]; decide)
        rw [hbx] at hst; cases hw : w.getLsbD 15 <;> simp_all
      have hdy : s0_32 w ^^^ s0_32 (w - 0xffb087e0#32) = 0xa607d000#32 := by
        rw [s0_32_xor_lin, subBorrow_xor_eq, hbx]; decide
      have hb_y : subBorrow32 (s0_32 w) (s0_32 (w - 0xffb087e0#32)) = 0x04068000#32 := by
        simp only [subBorrow32, h, hdy]; decide
      have hy29 : (s0_32 w).getLsbD 29 = true := by
        have hx := congrArg (fun x => x.getLsbD 29) hdy
        simp only [BitVec.getLsbD_xor] at hx
        have hdy29 : (0xa607d000#32).getLsbD 29 = true := by decide
        rw [hdy29] at hx
        have hby29 : (subBorrow32 (s0_32 w) (s0_32 (w - 0xffb087e0#32))).getLsbD 29 = false := by
          rw [hb_y]; decide
        have hby30 : (subBorrow32 (s0_32 w) (s0_32 (w - 0xffb087e0#32))).getLsbD 30 = false := by
          rw [hb_y]; decide
        cases hy : (s0_32 w).getLsbD 29
        · have hy' : (s0_32 (w - 0xffb087e0#32)).getLsbD 29 = true := by simp_all
          have hst := (hrec_y.2 29 (by omega)).2.1 hy' hby29
          rw [hy, hby30] at hst; exact absurd hst (by decide)
        · rfl
      have hs := s0_bit_eq_taps w 29 (by omega)
      rw [hy29] at hs
      simp only [s0Taps] at hs
      have hsimp : true = Bool.xor (w.toNat.testBit 4) (w.toNat.testBit 15) := by simpa using hs
      have hw15n : w.toNat.testBit 15 = false := by simpa [BitVec.getLsbD] using hw15
      rw [hw15n, Bool.xor_false] at hsimp
      simpa [BitVec.getLsbD] using hsimp.symm
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases hi4 : i = 4
  · subst hi4; simp only [hw4]; decide
  · have hm0 : (0x00000010#32).getLsbD i = false := by
      have : (0x00000010#32).toNat = 2 ^ 4 := rfl
      rw [BitVec.getLsbD, this, Nat.testBit_two_pow]
      exact beq_false_of_ne (Ne.symm hi4)
    rw [hm0, Bool.and_false]

/-! ### Group 5c — H161 `e1`-DP Carry-Bounds Closure (`angle1_joint_carry_dfs.c:398-445`) -/

theorem h161_e1_dp_carry_closed
    (ka8_1 ch1 m1 ca8_1 ke4_1 be4_1 m2 c1 c2 req ceq : Int)
    (hka : ka8_1 = 0 ∨ ka8_1 = 1) (hch1 : ch1 = 0 ∨ ch1 = 1) (hm1 : m1 = 0 ∨ m1 = 1)
    (hca_lo : -1 ≤ ca8_1) (hca_hi : ca8_1 ≤ 1)
    (hke : ke4_1 = 0 ∨ ke4_1 = 1) (hbe : be4_1 = 0 ∨ be4_1 = 1)
    (hm2 : m2 = 0 ∨ m2 = 1) (hc1 : c1 = 0 ∨ c1 = 1) (hc2 : c2 = 0 ∨ c2 = 1)
    (hreq : req = 0 ∨ req = 1)
    (hceq_lo : -2 ≤ ceq) (hceq_hi : ceq ≤ 1)
    (heven : (m1 - m2 - c1 + c2 - req + ceq) % 2 = 0) :
    (-1 ≤ (ka8_1 - ch1 + m1 + ca8_1) / 2 ∧ (ka8_1 - ch1 + m1 + ca8_1) / 2 ≤ 1) ∧
    (-2 ≤ ke4_1 - ch1 - be4_1 ∧ ke4_1 - ch1 - be4_1 ≤ 1) ∧
    (-2 ≤ (m1 - m2 - c1 + c2 - req + ceq) / 2 ∧ (m1 - m2 - c1 + c2 - req + ceq) / 2 ≤ 1) := by
  exact ⟨by omega, by omega, by omega⟩

/-! ### Group 5d — H161 Knob 5 `W[p+3]` Preservation Identity (`angle2_bridge_lns.c:130-150`) -/

private theorem bv_sub_sub_add (a b c : BitVec 32) :
    a - (b - c) + b = a + c := by
  calc a - (b - c) + b
      = a - (b - c) + (b - c) + c := by rw [BitVec.add_assoc, BitVec.sub_add_cancel]
    _ = a + c := by rw [BitVec.sub_add_cancel]

theorem h161_knob5_wp3_preservation
    (E1p0 E1p1 E1p2 E1p3 E1p4 E1p5 _E2p0 E2p1 E2p2 E2p3 E2p4 E2p5 : BitVec 32)
    (W1p3 _W2p3 wp3new : BitVec 32)
    (h_e1 : E2p1 = E1p1) (h_e2 : E2p2 = E1p2) (_h_e3 : E2p3 = E1p3)
    (h_dc2 : ch32 E1p5 E1p4 (E1p3 - (wp3new - W1p3)) - ch32 E1p5 E1p4 E1p3 =
             ch32 E2p5 E2p4 (E1p3 - (wp3new - W1p3)) - ch32 E2p5 E2p4 E2p3)
    (h_dc1 : ch32 E1p4 (E1p3 - (wp3new - W1p3))
               (E1p2 - (ch32 E1p5 E1p4 (E1p3 - (wp3new - W1p3)) - ch32 E1p5 E1p4 E1p3)) -
             ch32 E1p4 E1p3 E1p2 =
             ch32 E2p4 (E1p3 - (wp3new - W1p3))
               (E1p2 - (ch32 E1p5 E1p4 (E1p3 - (wp3new - W1p3)) - ch32 E1p5 E1p4 E1p3)) -
             ch32 E2p4 E2p3 E2p2) :
    let d3 := wp3new - W1p3
    let nEm1 := E1p3 - d3
    let dc2 := ch32 E1p5 E1p4 nEm1 - ch32 E1p5 E1p4 E1p3
    let nEm2 := E1p2 - dc2
    let dc1 := ch32 E1p4 nEm1 nEm2 - ch32 E1p4 E1p3 E1p2
    let nEm3 := E1p1 - dc1
    let dt0 := (S1_32 nEm1 + ch32 nEm1 nEm2 nEm3) - (S1_32 E1p3 + ch32 E1p3 E1p2 E1p1)
    let nEm4 := E1p0 - dt0
    (nEm1 + wp3new = E1p3 + W1p3) ∧
    (nEm2 + ch32 E1p5 E1p4 nEm1 = E1p2 + ch32 E1p5 E1p4 E1p3) ∧
    (nEm2 + ch32 E2p5 E2p4 nEm1 = E2p2 + ch32 E2p5 E2p4 E2p3) ∧
    (nEm3 + ch32 E1p4 nEm1 nEm2 = E1p1 + ch32 E1p4 E1p3 E1p2) ∧
    (nEm3 + ch32 E2p4 nEm1 nEm2 = E2p1 + ch32 E2p4 E2p3 E2p2) ∧
    (nEm4 + S1_32 nEm1 + ch32 nEm1 nEm2 nEm3 = E1p0 + S1_32 E1p3 + ch32 E1p3 E1p2 E1p1) := by
  dsimp only
  refine ⟨bv_sub_sub_add _ _ _, bv_sub_sub_add _ _ _, ?_, bv_sub_sub_add _ _ _, ?_, ?_⟩
  · rw [h_dc2, h_e2]; exact bv_sub_sub_add _ _ _
  · rw [h_dc1, h_e1]; exact bv_sub_sub_add _ _ _
  · rw [BitVec.add_assoc _ (S1_32 _) (ch32 _ _ _),
        BitVec.add_assoc E1p0 (S1_32 _) (ch32 _ _ _)]
    exact bv_sub_sub_add _ _ _

/-! ## Group 6 — H131b `MAJ` XOR-Linearity & `0x31a9` `BitVec 25` Theorem -/

theorem h131b_maj_xor_linear_bool (a b c : Bool) :
    majBit a b (!c) = Bool.xor (majBit a b c) (Bool.xor a b) := by
  cases a <;> cases b <;> cases c <;> decide

theorem h131b_maj_xor_linear_bv32 (a b c : BitVec 32) :
    maj32 a b (~~~c) = maj32 a b c ^^^ (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem h131b_0x31a9_y3_zero (y : BitVec 25) (h : y.getLsbD 3 = false) :
    y + 8#25 = y ^^^ 8#25 := by
  have hand : y &&& 8#25 = 0#25 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi3 : i = 3
    · subst hi3; rw [h, Bool.false_and]
    · have h8f : (8#25).getLsbD i = false := by
        have : (8#25).toNat = 2 ^ 3 := rfl
        rw [BitVec.getLsbD, this, Nat.testBit_two_pow]
        have hne : 3 ≠ i := Ne.symm hi3
        simp [hne]
      rw [h8f, Bool.and_false]
  apply BitVec.eq_of_toNat_eq
  have hnat := nat_xor_add_two_and y.toNat 8
  have hand0 : y.toNat &&& 8 = 0 := by
    have := congrArg BitVec.toNat hand
    simpa using this
  rw [hand0, Nat.mul_zero, Nat.add_zero] at hnat
  change (y.toNat + 8) % 2 ^ 25 = y.toNat ^^^ 8
  rw [← hnat]
  have hlt : y.toNat ^^^ 8 < 2 ^ 25 := by
    change (y ^^^ 8#25).toNat < 2 ^ 25
    exact (y ^^^ 8#25).isLt
  exact Nat.mod_eq_of_lt hlt

theorem h131b_0x31a9_y3_one_counterexample :
    ∃ y : BitVec 25, y.getLsbD 3 = true ∧ y + 8#25 ≠ y ^^^ 8#25 :=
  ⟨8#25, by decide, by decide⟩

/-! ## Axiom Audit (MUST show ONLY standard Lean axioms; ZERO sorryAx / ofReduceBool / custom!) -/

#print axioms h155_lo_ctz_rhs_r10_zero
#print axioms h155_lo_ctz_mask_zero
#print axioms h155_rhs_r10_def_sound
#print axioms h155_lut_r10_blk_carry_closed
#print axioms h155_lut_r10_blk_ch_sound
#print axioms h155_lut_r10_blk_step_iff
#print axioms h158_joint_e8_r11_iff
#print axioms h158_joint_e8_b10_step_iff
#print axioms h158_joint_e8_b31_iff
#print axioms h123_de15_guard_sound
#print axioms h123_ch18_sub_invariant
#print axioms h123_s1_xor_invariant
#print axioms h123_de15_guard_counterexample
#print axioms h123_s1_sub_counterexample
#print axioms h161_ftn1_fixed_mask
#print axioms h161_ftn_fixed_mask
#print axioms h161_e1_dp_carry_closed
#print axioms h161_knob5_wp3_preservation
#print axioms h131b_maj_xor_linear_bool
#print axioms h131b_maj_xor_linear_bv32
#print axioms h131b_0x31a9_y3_zero
#print axioms h131b_0x31a9_y3_one_counterexample

end Sha256S7ZeroAndAndJointE8Audit
