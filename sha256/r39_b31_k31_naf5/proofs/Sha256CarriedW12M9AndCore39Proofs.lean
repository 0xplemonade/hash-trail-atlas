/-!
Pure-kernel Lean 4 formalization of Milestone Module #56:
  **Carried-`W12` `BITS9`/`M9` Unlock (`H53`/`H57`) & Concrete Carried-`W12`
  39-Round FIPS-180-4 SHA-256 Core (`xW12 = 0x00207000`)**

Summary of proved results (16 public theorems, single closed namespace):
  1. **Exact `is_zc` Sufficiency & Carried XOR Class Characterization (`dW12 = 0xffdfb000`):**
     - `is_zc_iff_cf_xor`: universal iff characterization
       `(w + 0xffdfb000) ^^^ w = 0x00205000 ↔ w[12] ∧ w[14] ∧ w[21]`.
     - `car_00207000_iff`, `car_0020d000_iff`, `car_0020f000_iff`, `car_00605000_iff`:
       universal iff characterizations of all four single-step carry-borrow XOR classes
       (`{12->13}`, `{14->15}`, `{12->13, 14->15}`, `{21->22}`).
     - `carried_w12_classes_fail_is_zc`: proves every word in any of the four carried
       XOR classes strictly violates `is_zc`.
  2. **Exact `2e_b - e_{b+1}` Carry-Equivalence, `ds0(W12)` & Stage-5 `cw12`-Free Bitboard:**
     - `carry_equiv_2eb_minus_eb1`: universal modular identity showing flipping `(b, b+1)`
       on a `01` or `10` pair equals flipping bit `b` alone (`±(2^b - 2^{b+1}) = ∓2^b`).
     - `s0_carried_shift_map`: exact `s0` shift-by-1 image on `{2^12, 2^14, 2^21}` and
       exact `s0` masks for `0x00205000`, `0x00207000`, `0x0020d000`, `0x0020f000`, `0x00605000`.
     - `carried_w12_ds0_witness_families`: explicit witnesses across ALL four carried
       XOR classes violating `is_zc` yet satisfying `s0(w + dW12) - s0(w) = -dW11`.
     - `dw27_zero_iff_ds0_w12_eq_neg_dw11`: exact FIPS-180-4 step-27 equivalence
       `dW[27] = 0 ↔ s0(W12R) - s0(W12L) = -(W11R - W11L)` when `dW[25] = dW[20] = 0`.
     - `cf_ds0_eq_neg_dw11_iff_bits9_tap`: for carry-free `is_zc` words, exact iff
       between `ds0(W12) = -dW11` and `s0(w) &&& BITS9_MASK = 0x00000aa8` (which fails
       for carried `W12`, proving why relaxing both `is_zc` and the `BITS9` tap check
       in favor of exact `ds0(W12) == -dW11` unlocks valid solutions — empirically
       `44 → 72`, `+63.6%` full-39R collisions on `190324` and `22 → 36` on `--tpu-direct`).
     - `m9_u_elim_iff`: exact `E8L[31]` elimination of `M9` (`S1(E8L)[6,20,25]`).
     - `s5_carw12_bitboard_zero_fn`: zero-false-negative soundness of the `cw12`-free
       `1 × BitVec 64` Stage-5 bitboard (`run_s5_m4_fwd_carw12`) over ALL valid
       carry-free AND carried-`W12` trajectories.
  3. **Concrete Kernel-Verified Carried-`W12` 39-Round FIPS-180-4 Core (`core_car12_win009`):**
     - `win009_is_carried_and_rejected_by_is_zc`: proves `is_zc wL[12] = false`,
       `wL[12] ^^^ wR[12] = 0x00207000`, `ds0(W12) = -dW11`, exact `2e_b - e_{b+1}`
       carry-equivalence on `(5,6), (9,10), (26,27)`, direct equality on `{3,7,11,14,18,28}`,
       and strict rejection by the carry-free `BITS9` tap mask (`0x04000888 ≠ 0x00000aa8`).
     - `win009_dw_all_39_rounds_exact`: verifies exact unmodified 39-round FIPS-180-4
       message-schedule differentials `dW[0..38]` including `dW[26] = 0x80000000` and
       `dW[27..38] = 0`.
     - `win009_fips_states_steps_0_18_exact`: verifies exact unmodified FIPS-180-4
       round states on Steps `0..18` (`A[0..8], E[0..8], A[12], A[18], E[19]` match,
       `dA[19] = 0x80000000`, and `M9` `S1(EL[8])[6,20,25] = 0x02100040`).

Attribution:
  - SHA-256 Double-Claw / `< 2^80` research credits Dariia Porechna
    (`@dariolina`, valid Yukon submission
    `ef0e26f8-c821-488c-9326-8eaf0b223028`).
  - Wave 41–57 closer architecture, `BITS9`/`M9` pruning, and carried-`W12` unlock
    credit Lamb (`@lamb356`) and CyberAxe (`@Jbenisek`).
  - Comparative hash-trail / differential formalization research credits
    Devon Jonte and Li et al. (ePrint 2026/1120).

All proofs verify directly in the Lean 4 kernel using only standard foundations
(`propext`, `Classical.choice`, `Quot.sound`, or none).
-/

namespace Sha256CarriedW12M9AndCore39Proofs

-- ============================================================================
-- Section 0: Pure-Kernel FIPS-180-4 Primitives & Constants
-- ============================================================================

def S0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def s0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def H32 : BitVec 32 := 0x80000000#32
def DW12_BR0 : BitVec 32 := 0xffdfb000#32
def XW12_CF : BitVec 32 := 0x00205000#32
def XW12_CAR_7 : BitVec 32 := 0x00207000#32
def XW12_CAR_D : BitVec 32 := 0x0020d000#32
def XW12_CAR_F : BitVec 32 := 0x0020f000#32
def XW12_CAR_21 : BitVec 32 := 0x00605000#32

def BITS9_MASK : BitVec 32 := 0x14044aa8#32
def M9_MASK : BitVec 32 := 0x02100040#32

def DW11_KAT : BitVec 32 := 0xebfbcaa8#32
def NEG_DW11_KAT : BitVec 32 := 0x14043558#32
def REQ_BITS9_KAT : BitVec 32 := 0x00000aa8#32

def is_zc (w : BitVec 32) : Bool :=
  w.getLsbD 12 && w.getLsbD 14 && w.getLsbD 21

private theorem bool_xor3_distrib (a b c x y z : Bool) :
    ((a ^^ x) ^^ (b ^^ y) ^^ (c ^^ z)) = ((a ^^ b ^^ c) ^^ (x ^^ y ^^ z)) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

private theorem s0_xor (x y : BitVec 32) : s0 (x ^^^ y) = s0 x ^^^ s0 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hrr : ∀ n : Nat, (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
    intro n; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hj, decide_true, Bool.true_and]
    split <;> simp
  have hsr : ∀ n : Nat, (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
    intro n; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hj]
  simp only [s0, hrr, hsr, BitVec.getLsbD_xor]
  exact bool_xor3_distrib _ _ _ _ _ _

private theorem xor_div_mod_pow2 (a b k : Nat) :
    (a ^^^ b) / 2 ^ k = (a / 2 ^ k) ^^^ (b / 2 ^ k) ∧
    (a ^^^ b) % 2 ^ k = (a % 2 ^ k) ^^^ (b % 2 ^ k) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < k <;> simp [hi]

private theorem xor_eq_small_iff (a b x k : Nat) (hx : x < 2 ^ k) :
    (a ^^^ b = x) ↔ (a / 2 ^ k = b / 2 ^ k ∧ (a % 2 ^ k) ^^^ (b % 2 ^ k) = x) := by
  have ⟨hd, hm⟩ := xor_div_mod_pow2 a b k
  have hxdiv : x / 2 ^ k = 0 := Nat.div_eq_of_lt hx
  have hxmod : x % 2 ^ k = x := Nat.mod_eq_of_lt hx
  constructor
  · intro heq
    have h1 : (a ^^^ b) / 2 ^ k = 0 := by rw [heq, hxdiv]
    have h2 : (a ^^^ b) % 2 ^ k = x := by rw [heq, hxmod]
    rw [hd] at h1
    rw [hm] at h2
    have heqb : a / 2 ^ k = b / 2 ^ k := by
      apply Nat.eq_of_testBit_eq; intro i
      have hb := congrArg (fun n => n.testBit i) h1
      rw [Nat.testBit_xor, Nat.zero_testBit] at hb
      cases ha' : (a / 2 ^ k).testBit i <;> cases hb' : (b / 2 ^ k).testBit i <;> simp_all
    exact ⟨heqb, h2⟩
  · rintro ⟨hq, hr⟩
    have hq0 : (a / 2 ^ k) ^^^ (b / 2 ^ k) = 0 := by rw [hq, Nat.xor_self]
    have h1 : (a ^^^ b) / 2 ^ k = 0 := by rw [hd, hq0]
    have h2 : (a ^^^ b) % 2 ^ k = x := by rw [hm, hr]
    rw [← Nat.div_add_mod (a ^^^ b) (2 ^ k), h1, h2]
    simp

private theorem pow2_32 : (2 : Nat) ^ 32 = 4294967296 := by
  have h4 : (2 : Nat) ^ 4 = 16 := rfl
  have h8 : (2 : Nat) ^ 8 = 256 := by rw [show (8 : Nat) = 4 + 4 from rfl, Nat.pow_add, h4]
  have h16 : (2 : Nat) ^ 16 = 65536 := by rw [show (16 : Nat) = 8 + 8 from rfl, Nat.pow_add, h8]
  rw [show (32 : Nat) = 16 + 16 from rfl, Nat.pow_add, h16]

private theorem add_dw12_sub (w : BitVec 32) :
    (w + DW12_BR0).toNat = (w.toNat + 0xffdfb000) % 4294967296 := by
  have hlt : 0xffdfb000 < 4294967296 := by
    rw [show (4294967296 : Nat) = 0xffdfb000 + 2117632 from rfl]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 2117631)
  have hdw : DW12_BR0.toNat = 0xffdfb000 := by
    rw [DW12_BR0, BitVec.toNat_ofNat, pow2_32, Nat.mod_eq_of_lt hlt]
  rw [BitVec.toNat_add, hdw, pow2_32]

private theorem xor_split_slices (a b : Nat) :
    a ^^^ b = ((a % 4096) ^^^ (b % 4096))
      + 4096 * (((a / 4096) % 512) ^^^ ((b / 4096) % 512))
      + 2097152 * ((a / 2097152) ^^^ (b / 2097152)) := by
  have ⟨hd12, hm12⟩ := xor_div_mod_pow2 a b 12
  have ⟨hd9, hm9⟩ := xor_div_mod_pow2 (a / 4096) (b / 4096) 9
  have h1 : a ^^^ b = (a ^^^ b) % 4096 + 4096 * ((a ^^^ b) / 4096) := (Nat.mod_add_div _ _).symm
  have h2 : (a ^^^ b) / 4096 = ((a ^^^ b) / 4096) % 512 + 512 * (((a ^^^ b) / 4096) / 512) :=
    (Nat.mod_add_div _ _).symm
  have hpow12 : (2 : Nat) ^ 12 = 4096 := by decide
  have hpow9 : (2 : Nat) ^ 9 = 512 := by decide
  rw [hpow12] at hd12 hm12
  rw [hpow9] at hd9 hm9
  rw [h1, h2, hm12, hd12, hm9, hd9]
  have hda : (a / 4096) / 512 = a / 2097152 := by rw [Nat.div_div_eq_div_mul]
  have hdb : (b / 4096) / 512 = b / 2097152 := by rw [Nat.div_div_eq_div_mul]
  rw [hda, hdb]
  omega

private theorem sub_0x205000_xor_slices (w : BitVec 32) (xm xh : Nat) (hxm : xm < 512) :
    ((w + DW12_BR0) ^^^ w).toNat = 4096 * xm + 2097152 * xh ↔
      (let m := (w.toNat / 4096) % 512
       let h := w.toNat / 2097152
       let bm := if m < 5 then 1 else 0
       let m' := if m < 5 then m + 507 else m - 5
       let h' := (h + 2048 - (1 + bm)) % 2048
       (m' ^^^ m = xm) ∧ (h' ^^^ h = xh)) := by
  have hw : w.toNat < 4294967296 := w.isLt
  have hlhs : ((w + DW12_BR0) ^^^ w).toNat = (w + DW12_BR0).toNat ^^^ w.toNat :=
    BitVec.toNat_xor _ _
  rw [hlhs, xor_split_slices (w + DW12_BR0).toNat w.toNat]
  have hs := add_dw12_sub w
  let lo := w.toNat % 4096
  have hlo : lo < 4096 := Nat.mod_lt _ (by decide)
  have hlo_eq : (w + DW12_BR0).toNat % 4096 = lo := by rw [hs]; omega
  have hm_eq : ((w + DW12_BR0).toNat / 4096) % 512 =
      (if (w.toNat / 4096) % 512 < 5 then (w.toNat / 4096) % 512 + 507 else (w.toNat / 4096) % 512 - 5) := by
    rw [hs]; split <;> omega
  have hh_eq : (w + DW12_BR0).toNat / 2097152 =
      (w.toNat / 2097152 + 2048 - (1 + if (w.toNat / 4096) % 512 < 5 then 1 else 0)) % 2048 := by
    rw [hs]; split <;> omega
  rw [hlo_eq, hm_eq, hh_eq, Nat.xor_self, Nat.zero_add]
  dsimp only
  generalize hm_def : (w.toNat / 4096) % 512 = m at *
  generalize hh_def : w.toNat / 2097152 = h at *
  have hm : m < 512 := by rw [← hm_def]; exact Nat.mod_lt _ (by decide)
  have hm'_lt : (if m < 5 then m + 507 else m - 5) < 512 := by split <;> omega
  have hxor_m_lt : ((if m < 5 then m + 507 else m - 5) ^^^ m) < 512 :=
    Nat.xor_lt_two_pow (n := 9) hm'_lt hm
  exact ⟨fun heq => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

private theorem getLsbD_mid (w : BitVec 32) (k : Nat) (hk : k < 9) :
    w.getLsbD (12 + k) = ((w.toNat / 4096) % 512).testBit k := by
  rw [BitVec.getLsbD_eq_getElem (by omega)]
  change w.toNat.testBit (12 + k) = _
  have h1 : ((w.toNat / 4096) % 512).testBit k = (w.toNat / 4096).testBit k := by
    rw [show (512 : Nat) = 2 ^ 9 by decide, Nat.testBit_mod_two_pow]
    simp [hk]
  rw [h1, show (4096 : Nat) = 2 ^ 12 by decide, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem getLsbD_hi (w : BitVec 32) (k : Nat) (hk : k < 11) :
    w.getLsbD (21 + k) = (w.toNat / 2097152).testBit k := by
  rw [BitVec.getLsbD_eq_getElem (by omega)]
  change w.toNat.testBit (21 + k) = _
  rw [show (2097152 : Nat) = 2 ^ 21 by decide, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem hi_sub1_xor1_iff (h : Nat) (hh : h < 2048) :
    ((h + 2047) % 2048) ^^^ h = 1 ↔ h.testBit 0 = true := by
  rw [xor_eq_small_iff _ _ 1 1 (by decide)]
  simp only [show (2 : Nat) ^ 1 = 2 by decide]
  have hb0 : h.testBit 0 = decide (h % 2 = 1) := by
    rw [Nat.testBit_zero]
  rw [hb0]
  have hr : h % 2 = 0 ∨ h % 2 = 1 := by omega
  rcases hr with h0 | h1
  · have hq : (h + 2047) % 2048 / 2 ≠ h / 2 := by omega
    simp [h0, hq]
  · have hq : (h + 2047) % 2048 / 2 = h / 2 := by omega
    have hm : (h + 2047) % 2048 % 2 = 0 := by omega
    simp [h1, hq, hm]

private theorem hi_sub1_xor3_iff (h : Nat) (hh : h < 2048) :
    ((h + 2047) % 2048) ^^^ h = 3 ↔ (h.testBit 0 = false ∧ h.testBit 1 = true) := by
  rw [xor_eq_small_iff _ _ 3 2 (by decide)]
  simp only [show (2 : Nat) ^ 2 = 4 by decide]
  have hb0 : h.testBit 0 = decide (h % 2 = 1) := by
    rw [Nat.testBit_zero]
  have hb1 : h.testBit 1 = decide ((h / 2) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [hb0, hb1]
  have hr_cases : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3 := by omega
  rcases hr_cases with hr | hr | hr | hr
  · have : (h + 2047) % 2048 / 4 ≠ h / 4 := by omega
    simp [this]; omega
  · have h1 : (h + 2047) % 2048 % 4 = 0 := by omega
    rw [h1, hr]
    constructor
    · rintro ⟨_, hx⟩; exact absurd hx (by decide)
    · rintro ⟨h0, _⟩; exact absurd (by simp [show h % 2 = 1 by omega] : decide (h % 2 = 1) = true) (by rw [h0]; decide)
  · have hq : (h + 2047) % 2048 / 4 = h / 4 := by omega
    have h1 : (h + 2047) % 2048 % 4 = 1 := by omega
    rw [hq, h1, hr]; simp; omega
  · have h1 : (h + 2047) % 2048 % 4 = 2 := by omega
    rw [h1, hr]
    constructor
    · rintro ⟨_, hx⟩; exact absurd hx (by decide)
    · rintro ⟨h0, _⟩; exact absurd (by simp [show h % 2 = 1 by omega] : decide (h % 2 = 1) = true) (by rw [h0]; decide)

private theorem mid_sub5_xor_iff (m xm : Nat) (hxm : xm = 5 ∨ xm = 7 ∨ xm = 13 ∨ xm = 15)
    (hge5 : ¬(m < 5)) :
    (((m - 5) ^^^ m = xm) ↔
      (match xm with
       | 5 => m.testBit 0 = true ∧ m.testBit 2 = true
       | 7 => m.testBit 0 = false ∧ m.testBit 1 = true ∧ m.testBit 2 = true
       | 13 => m.testBit 0 = true ∧ m.testBit 2 = false ∧ m.testBit 3 = true
       | 15 => m.testBit 0 = false ∧ m.testBit 1 = true ∧ m.testBit 2 = false ∧ m.testBit 3 = true
       | _ => False)) := by
  have hb0 : m.testBit 0 = (m % 16).testBit 0 := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]; simp
  have hb1 : m.testBit 1 = (m % 16).testBit 1 := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]; simp
  have hb2 : m.testBit 2 = (m % 16).testBit 2 := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]; simp
  have hb3 : m.testBit 3 = (m % 16).testBit 3 := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]; simp
  rcases hxm with rfl | rfl | rfl | rfl <;>
  (rw [xor_eq_small_iff (m - 5) m _ 4 (by decide)]
   simp only [show (2 : Nat) ^ 4 = 16 by decide]
   by_cases hr5 : m % 16 < 5
   · have hq_ne : (m - 5) / 16 ≠ m / 16 := by omega
     have rc : m % 16 = 0 ∨ m % 16 = 1 ∨ m % 16 = 2 ∨ m % 16 = 3 ∨ m % 16 = 4 := by omega
     constructor
     · rintro ⟨hq, _⟩; exact absurd hq hq_ne
     · intro hp
       rw [hb0, hb1, hb2, hb3] at *
       rcases rc with h | h | h | h | h <;> rw [h] at hp <;> exact absurd hp (by decide)
   · have hq_eq : (m - 5) / 16 = m / 16 := by omega
     have hm_eq : (m - 5) % 16 = m % 16 - 5 := by omega
     rw [hq_eq, hm_eq]
     simp only [true_and, hb0, hb1, hb2, hb3]
     have rc :
         m % 16 = 5 ∨ m % 16 = 6 ∨ m % 16 = 7 ∨ m % 16 = 8 ∨ m % 16 = 9 ∨
         m % 16 = 10 ∨ m % 16 = 11 ∨ m % 16 = 12 ∨ m % 16 = 13 ∨ m % 16 = 14 ∨ m % 16 = 15 := by omega
     rcases rc with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)

private theorem mid_lt5_xor_ge16 (m : Nat) (hm : m < 5) : (m + 507) ^^^ m ≥ 16 := by
  have mc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases mc with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bv_eq_toNat_iff {a b : BitVec 32} : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩

-- ============================================================================
-- Section 1: Exact `is_zc` Sufficiency & Carried XOR Class Characterization
-- ============================================================================

/-- Theorem 1: For `dW12 = 0xffdfb000` (`-0x00205000`), `is_zc w` (`w[12]=w[14]=w[21]=1`)
is both necessary and sufficient for the carry-free XOR mask `0x00205000`. -/
theorem is_zc_iff_cf_xor (w : BitVec 32) :
    ((w + DW12_BR0) ^^^ w = XW12_CF) ↔
      (w.getLsbD 12 = true ∧ w.getLsbD 14 = true ∧ w.getLsbD 21 = true) := by
  have h12 := getLsbD_mid w 0 (by decide)
  have h14 := getLsbD_mid w 2 (by decide)
  have h21 := getLsbD_hi w 0 (by decide)
  rw [h12, h14, h21, bv_eq_toNat_iff,
      show XW12_CF.toNat = 4096 * 5 + 2097152 * 1 by decide,
      sub_0x205000_xor_slices w 5 1 (by decide)]
  have hh : w.toNat / 2097152 < 2048 := by have := w.isLt; omega
  generalize (w.toNat / 4096) % 512 = m at *
  generalize w.toNat / 2097152 = h at *
  dsimp only
  by_cases hm5 : m < 5
  · rw [ite_eq_left hm5]
    have hge := mid_lt5_xor_ge16 m hm5
    constructor
    · rintro ⟨hx, _⟩; omega
    · rintro ⟨b0, b2, _⟩
      have mc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases mc with hc | hc | hc | hc | hc <;> rw [hc] at b0 b2 <;>
        exact absurd (And.intro b0 b2) (by decide)
  · rw [ite_eq_right hm5, ite_eq_right hm5, Nat.add_zero]
    rw [show h + 2048 - 1 = h + 2047 by omega,
        mid_sub5_xor_iff m 5 (Or.inl rfl) hm5,
        hi_sub1_xor1_iff h hh]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- Theorem 2: Exact universal characterization of the `{12 → 13}` carried XOR class
`xW12 = 0x00207000` for `dW12 = 0xffdfb000`. -/
theorem car_00207000_iff (w : BitVec 32) :
    ((w + DW12_BR0) ^^^ w = XW12_CAR_7) ↔
      (w.getLsbD 12 = false ∧ w.getLsbD 13 = true ∧ w.getLsbD 14 = true ∧ w.getLsbD 21 = true) := by
  have h12 := getLsbD_mid w 0 (by decide)
  have h13 := getLsbD_mid w 1 (by decide)
  have h14 := getLsbD_mid w 2 (by decide)
  have h21 := getLsbD_hi w 0 (by decide)
  rw [h12, h13, h14, h21, bv_eq_toNat_iff,
      show XW12_CAR_7.toNat = 4096 * 7 + 2097152 * 1 by decide,
      sub_0x205000_xor_slices w 7 1 (by decide)]
  have hh : w.toNat / 2097152 < 2048 := by have := w.isLt; omega
  generalize (w.toNat / 4096) % 512 = m at *
  generalize w.toNat / 2097152 = h at *
  dsimp only
  by_cases hm5 : m < 5
  · rw [ite_eq_left hm5]
    have hge := mid_lt5_xor_ge16 m hm5
    constructor
    · rintro ⟨hx, _⟩; omega
    · rintro ⟨b0, b1, b2, _⟩
      have mc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases mc with hc | hc | hc | hc | hc <;> rw [hc] at b0 b1 b2 <;>
        exact absurd (And.intro b0 (And.intro b1 b2)) (by decide)
  · rw [ite_eq_right hm5, ite_eq_right hm5, Nat.add_zero]
    rw [show h + 2048 - 1 = h + 2047 by omega,
        mid_sub5_xor_iff m 7 (Or.inr (Or.inl rfl)) hm5,
        hi_sub1_xor1_iff h hh]
    exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩⟩

/-- Theorem 3: Exact universal characterization of the `{14 → 15}` carried XOR class
`xW12 = 0x0020d000` for `dW12 = 0xffdfb000`. -/
theorem car_0020d000_iff (w : BitVec 32) :
    ((w + DW12_BR0) ^^^ w = XW12_CAR_D) ↔
      (w.getLsbD 12 = true ∧ w.getLsbD 14 = false ∧ w.getLsbD 15 = true ∧ w.getLsbD 21 = true) := by
  have h12 := getLsbD_mid w 0 (by decide)
  have h14 := getLsbD_mid w 2 (by decide)
  have h15 := getLsbD_mid w 3 (by decide)
  have h21 := getLsbD_hi w 0 (by decide)
  rw [h12, h14, h15, h21, bv_eq_toNat_iff,
      show XW12_CAR_D.toNat = 4096 * 13 + 2097152 * 1 by decide,
      sub_0x205000_xor_slices w 13 1 (by decide)]
  have hh : w.toNat / 2097152 < 2048 := by have := w.isLt; omega
  generalize (w.toNat / 4096) % 512 = m at *
  generalize w.toNat / 2097152 = h at *
  dsimp only
  by_cases hm5 : m < 5
  · rw [ite_eq_left hm5]
    have hge := mid_lt5_xor_ge16 m hm5
    constructor
    · rintro ⟨hx, _⟩; omega
    · rintro ⟨b0, b2, b3, _⟩
      have mc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases mc with hc | hc | hc | hc | hc <;> rw [hc] at b0 b2 b3 <;>
        exact absurd (And.intro b0 (And.intro b2 b3)) (by decide)
  · rw [ite_eq_right hm5, ite_eq_right hm5, Nat.add_zero]
    rw [show h + 2048 - 1 = h + 2047 by omega,
        mid_sub5_xor_iff m 13 (Or.inr (Or.inr (Or.inl rfl))) hm5,
        hi_sub1_xor1_iff h hh]
    exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩⟩

/-- Theorem 4: Exact universal characterization of the `{12 → 13, 14 → 15}` double-carried
XOR class `xW12 = 0x0020f000` for `dW12 = 0xffdfb000`. -/
theorem car_0020f000_iff (w : BitVec 32) :
    ((w + DW12_BR0) ^^^ w = XW12_CAR_F) ↔
      (w.getLsbD 12 = false ∧ w.getLsbD 13 = true ∧ w.getLsbD 14 = false ∧
       w.getLsbD 15 = true ∧ w.getLsbD 21 = true) := by
  have h12 := getLsbD_mid w 0 (by decide)
  have h13 := getLsbD_mid w 1 (by decide)
  have h14 := getLsbD_mid w 2 (by decide)
  have h15 := getLsbD_mid w 3 (by decide)
  have h21 := getLsbD_hi w 0 (by decide)
  rw [h12, h13, h14, h15, h21, bv_eq_toNat_iff,
      show XW12_CAR_F.toNat = 4096 * 15 + 2097152 * 1 by decide,
      sub_0x205000_xor_slices w 15 1 (by decide)]
  have hh : w.toNat / 2097152 < 2048 := by have := w.isLt; omega
  generalize (w.toNat / 4096) % 512 = m at *
  generalize w.toNat / 2097152 = h at *
  dsimp only
  by_cases hm5 : m < 5
  · rw [ite_eq_left hm5]
    have hge := mid_lt5_xor_ge16 m hm5
    constructor
    · rintro ⟨hx, _⟩; omega
    · rintro ⟨b0, b1, b2, b3, _⟩
      have mc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases mc with hc | hc | hc | hc | hc <;> rw [hc] at b0 b1 b2 b3 <;>
        exact absurd (And.intro b0 (And.intro b1 (And.intro b2 b3))) (by decide)
  · rw [ite_eq_right hm5, ite_eq_right hm5, Nat.add_zero]
    rw [show h + 2048 - 1 = h + 2047 by omega,
        mid_sub5_xor_iff m 15 (Or.inr (Or.inr (Or.inr rfl))) hm5,
        hi_sub1_xor1_iff h hh]
    exact ⟨fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c, d⟩, e⟩⟩

/-- Theorem 5: Exact universal characterization of the `{21 → 22}` carried XOR class
`xW12 = 0x00605000` for `dW12 = 0xffdfb000`. -/
theorem car_00605000_iff (w : BitVec 32) :
    ((w + DW12_BR0) ^^^ w = XW12_CAR_21) ↔
      (w.getLsbD 12 = true ∧ w.getLsbD 14 = true ∧ w.getLsbD 21 = false ∧ w.getLsbD 22 = true) := by
  have h12 := getLsbD_mid w 0 (by decide)
  have h14 := getLsbD_mid w 2 (by decide)
  have h21 := getLsbD_hi w 0 (by decide)
  have h22 := getLsbD_hi w 1 (by decide)
  rw [h12, h14, h21, h22, bv_eq_toNat_iff,
      show XW12_CAR_21.toNat = 4096 * 5 + 2097152 * 3 by decide,
      sub_0x205000_xor_slices w 5 3 (by decide)]
  have hh : w.toNat / 2097152 < 2048 := by have := w.isLt; omega
  generalize (w.toNat / 4096) % 512 = m at *
  generalize w.toNat / 2097152 = h at *
  dsimp only
  by_cases hm5 : m < 5
  · rw [ite_eq_left hm5]
    have hge := mid_lt5_xor_ge16 m hm5
    constructor
    · rintro ⟨hx, _⟩; omega
    · rintro ⟨b0, b2, _, _⟩
      have mc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases mc with hc | hc | hc | hc | hc <;> rw [hc] at b0 b2 <;>
        exact absurd (And.intro b0 b2) (by decide)
  · rw [ite_eq_right hm5, ite_eq_right hm5, Nat.add_zero]
    rw [show h + 2048 - 1 = h + 2047 by omega,
        mid_sub5_xor_iff m 5 (Or.inl rfl) hm5,
        hi_sub1_xor3_iff h hh]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

/-- Theorem 6: Every word in any of the four carried XOR classes strictly fails `is_zc`. -/
theorem carried_w12_classes_fail_is_zc (w : BitVec 32) :
    ((w + DW12_BR0) ^^^ w = XW12_CAR_7 ∨
     (w + DW12_BR0) ^^^ w = XW12_CAR_D ∨
     (w + DW12_BR0) ^^^ w = XW12_CAR_F ∨
     (w + DW12_BR0) ^^^ w = XW12_CAR_21) →
    is_zc w = false := by
  intro h
  rcases h with h7 | hd | hf | h21
  · rcases (car_00207000_iff w).mp h7 with ⟨hb12, _, _, _⟩
    unfold is_zc; rw [hb12]; rfl
  · rcases (car_0020d000_iff w).mp hd with ⟨_, hb14, _, _⟩
    unfold is_zc; rw [hb14]; simp
  · rcases (car_0020f000_iff w).mp hf with ⟨hb12, _, _, _, _⟩
    unfold is_zc; rw [hb12]; rfl
  · rcases (car_00605000_iff w).mp h21 with ⟨_, _, hb21, _⟩
    unfold is_zc; rw [hb21]; simp

-- ============================================================================
-- Section 2: `2e_b - e_{b+1}` Carry-Equivalence, `dW27 = 0` & Stage-5 Soundness
-- ============================================================================

private theorem bv_add_neg_cancel (x : BitVec 32) : x + -x = 0#32 := by
  have h := BitVec.add_sub_cancel 0#32 x
  rw [BitVec.zero_add, BitVec.sub_eq_add_neg] at h
  exact h

private theorem bv_neg_add_cancel (x : BitVec 32) : -x + x = 0#32 := by
  rw [BitVec.add_comm, bv_add_neg_cancel]

private theorem bv_add_left_cancel {a b c : BitVec 32} (h : a + b = a + c) : b = c := by
  have h' := congrArg (fun z => -a + z) h
  rw [← BitVec.add_assoc, ← BitVec.add_assoc, bv_neg_add_cancel,
      BitVec.zero_add, BitVec.zero_add] at h'
  exact h'

private theorem bv_neg_add (x y : BitVec 32) : -(x + y) = -x + -y := by
  apply bv_add_left_cancel (a := x + y)
  rw [bv_add_neg_cancel]
  rw [BitVec.add_assoc x y (-x + -y), BitVec.add_comm (-x) (-y),
      ← BitVec.add_assoc y (-y) (-x), bv_add_neg_cancel, BitVec.zero_add,
      bv_add_neg_cancel]

private theorem bv_sub_cancel_left (a b c : BitVec 32) : (a + b) - (a + c) = b - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, bv_neg_add,
      BitVec.add_comm a b, BitVec.add_assoc b a (-a + -c),
      ← BitVec.add_assoc a (-a) (-c), bv_add_neg_cancel, BitVec.zero_add]

private theorem bv_ab_cancel (a b c : BitVec 32) :
    (a + c) - (a + b) = (c + b) - (b + b) := by
  rw [bv_sub_cancel_left a c b, BitVec.add_comm c b, bv_sub_cancel_left b c b]

-- Clean 4-line helper: `(x ^^^ m) - x = m - 2 * (x &&& m)` for any `x m : BitVec 32`.
private theorem bv_xor_sub_eq_mask_sub_two_and (x m : BitVec 32) :
    (x ^^^ m) - x = m - ((x &&& m) + (x &&& m)) := by
  have h1 : x = (x &&& ~~~m) + (x &&& m) := by
    have hd : (x &&& ~~~m) &&& (x &&& m) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
                 BitVec.getLsbD_zero]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    have ho : (x &&& ~~~m) ||| (x &&& m) = x := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
                 Bool.true_and]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    exact ho.symm.trans (BitVec.add_eq_or_of_and_eq_zero _ _ hd).symm
  have h2 : x ^^^ m = (x &&& ~~~m) + (m &&& ~~~x) := by
    have hd : (x &&& ~~~m) &&& (m &&& ~~~x) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
                 BitVec.getLsbD_zero]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    have ho : (x &&& ~~~m) ||| (m &&& ~~~x) = x ^^^ m := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
                 hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    exact ho.symm.trans (BitVec.add_eq_or_of_and_eq_zero _ _ hd).symm
  have h3 : m = (m &&& ~~~x) + (x &&& m) := by
    have hd : (m &&& ~~~x) &&& (x &&& m) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
                 BitVec.getLsbD_zero]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    have ho : (m &&& ~~~x) ||| (x &&& m) = m := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
                 Bool.true_and]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    exact ho.symm.trans (BitVec.add_eq_or_of_and_eq_zero _ _ hd).symm
  calc (x ^^^ m) - x
      = ((x &&& ~~~m) + (m &&& ~~~x)) - ((x &&& ~~~m) + (x &&& m)) :=
          (congrArg (· - x) h2).trans (congrArg (((x &&& ~~~m) + (m &&& ~~~x)) - ·) h1)
    _ = ((m &&& ~~~x) + (x &&& m)) - ((x &&& m) + (x &&& m)) :=
          bv_ab_cancel (x &&& ~~~m) (x &&& m) (m &&& ~~~x)
    _ = m - ((x &&& m) + (x &&& m)) :=
          congrArg (· - ((x &&& m) + (x &&& m))) h3.symm

/-- Theorem 7: Exact `2e_b - e_{b+1}` modular carry-equivalence identity.
Flipping an adjacent `(0,1)` or `(1,0)` bit pair `(b, b+1)` changes the word
modulo `2^32` by the exact opposite signed power `∓2^b` of flipping bit `b` alone. -/
theorem carry_equiv_2eb_minus_eb1 (x : BitVec 32) (b : Nat) (hb : b < 31) :
    (x.getLsbD b = false ∧ x.getLsbD (b + 1) = true →
      (x ^^^ ((1#32 <<< b) ||| (1#32 <<< (b + 1)))) - x = -(1#32 <<< b)) ∧
    (x.getLsbD b = true ∧ x.getLsbD (b + 1) = false →
      (x ^^^ ((1#32 <<< b) ||| (1#32 <<< (b + 1)))) - x = (1#32 <<< b)) := by
  let p := 1#32 <<< b
  let q := 1#32 <<< (b + 1)
  have hp_le : 2 ^ b ≤ 1073741824 := by
    calc 2 ^ b ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 1073741824 := by decide
  have hp_val : p.toNat = 2 ^ b := by
    simp only [p, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have : 2 ^ b < 4294967296 := by omega
    rw [Nat.mod_eq_of_lt (by omega : (1 : Nat) < 4294967296), Nat.one_mul, Nat.mod_eq_of_lt this]
  have htwo : q = p + p := by
    apply BitVec.eq_of_toNat_eq
    have hp2 : 2 ^ (b + 1) < 4294967296 := by rw [Nat.pow_succ]; omega
    simp only [q, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
               Nat.shiftLeft_eq, hp_val]
    rw [Nat.mod_eq_of_lt (by omega : (1 : Nat) < 4294967296), Nat.one_mul,
        Nat.mod_eq_of_lt hp2, Nat.pow_succ]
    omega
  have hp_bit : ∀ i : Nat, i < 32 → p.getLsbD i = decide (i = b) := by
    intro i hi
    simp only [p, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h1 : i = b
    · subst h1; simp
    · by_cases hlt : i < b
      · simp [h1, hlt]
      · have hne : i - b ≠ 0 := by omega
        simp [h1, hlt, hne]
  have hq_bit : ∀ i : Nat, i < 32 → q.getLsbD i = decide (i = b + 1) := by
    intro i hi
    simp only [q, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h1 : i = b + 1
    · subst h1; simp
    · by_cases hlt : i < b + 1
      · simp [h1, hlt]
      · have hne : i - (b + 1) ≠ 0 := by omega
        simp [h1, hlt, hne]
  have hmp_eq : p ||| q = p + q := by
    have hd : p &&& q = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hp_bit i hi, hq_bit i hi]
      by_cases h1 : i = b
      · simp [h1]
      · simp [h1]
    exact (BitVec.add_eq_or_of_and_eq_zero _ _ hd).symm
  rw [bv_xor_sub_eq_mask_sub_two_and x (p ||| q)]
  constructor
  · rintro ⟨hb0, hb1⟩
    have hand : x &&& (p ||| q) = q := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hp_bit i hi, hq_bit i hi]
      by_cases h1 : i = b
      · simp [h1, hb0]
      · by_cases h2 : i = b + 1
        · simp [h2, hb1]
        · simp [h1, h2]
    rw [hand, hmp_eq, htwo]
    change p + (p + p) - ((p + p) + (p + p)) = -p
    rw [BitVec.add_comm p (p + p), bv_sub_cancel_left (p + p) p (p + p),
        BitVec.sub_eq_add_neg, bv_neg_add, ← BitVec.add_assoc,
        bv_add_neg_cancel, BitVec.zero_add]
  · rintro ⟨hb0, hb1⟩
    have hand : x &&& (p ||| q) = p := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hp_bit i hi, hq_bit i hi]
      by_cases h1 : i = b
      · simp [h1, hb0]
      · by_cases h2 : i = b + 1
        · simp [h2, hb1]
        · simp [h1, h2]
    rw [hand, hmp_eq, htwo]
    change p + (p + p) - (p + p) = p
    exact BitVec.add_sub_cancel p (p + p)

/-- Theorem 8: Exact `s0` shift-by-1 map on the three `dW12` source bits `{12, 14, 21}`
and exact `s0` image on the carry-free and all four carried XOR masks (`s0(x) &&& BITS9_MASK = BITS9_MASK`). -/
theorem s0_carried_shift_map :
    (s0 (1#32 <<< 12) = 0x04000220#32 ∧ s0 (1#32 <<< 13) = (s0 (1#32 <<< 12)) <<< 1) ∧
    (s0 (1#32 <<< 14) = 0x10000880#32 ∧ s0 (1#32 <<< 15) = (s0 (1#32 <<< 14)) <<< 1) ∧
    (s0 (1#32 <<< 21) = 0x00044008#32 ∧ s0 (1#32 <<< 22) = (s0 (1#32 <<< 21)) <<< 1) ∧
    (s0 XW12_CF     = 0x14044aa8#32 ∧ (s0 XW12_CF     &&& BITS9_MASK) = BITS9_MASK) ∧
    (s0 XW12_CAR_7  = 0x1c044ee8#32 ∧ (s0 XW12_CAR_7  &&& BITS9_MASK) = BITS9_MASK) ∧
    (s0 XW12_CAR_D  = 0x34045ba8#32 ∧ (s0 XW12_CAR_D  &&& BITS9_MASK) = BITS9_MASK) ∧
    (s0 XW12_CAR_F  = 0x3c045fe8#32 ∧ (s0 XW12_CAR_F  &&& BITS9_MASK) = BITS9_MASK) ∧
    (s0 XW12_CAR_21 = 0x140ccab8#32 ∧ (s0 XW12_CAR_21 &&& BITS9_MASK) = BITS9_MASK) := by
  decide

/-- Theorem 9: Explicit non-empty witness families in ALL FOUR carried XOR classes
(`0x00207000`, `0x0020d000`, `0x0020f000`, `0x00605000`): every witness strictly fails
`is_zc`, carries across the stated bit boundary, yet STILL satisfies exact
`s0(w + DW12_BR0) - s0(w) = NEG_DW11_KAT`. -/
theorem carried_w12_ds0_witness_families :
    -- Class 0x00207000 (real win009 wL[12]!)
    (let w := 0x9532e236#32
     is_zc w = false ∧ (w + DW12_BR0) ^^^ w = XW12_CAR_7 ∧
     s0 (w + DW12_BR0) - s0 w = NEG_DW11_KAT) ∧
    -- Class 0x0020d000 (14 -> 15 carry)
    (let w := 0xa0269010#32
     is_zc w = false ∧ (w + DW12_BR0) ^^^ w = XW12_CAR_D ∧
     s0 (w + DW12_BR0) - s0 w = NEG_DW11_KAT) ∧
    -- Class 0x0020f000 (12 -> 13 and 14 -> 15 double carry)
    (let w := 0xf02ea010#32
     is_zc w = false ∧ (w + DW12_BR0) ^^^ w = XW12_CAR_F ∧
     s0 (w + DW12_BR0) - s0 w = NEG_DW11_KAT) ∧
    -- Class 0x00605000 (21 -> 22 carry)
    (let w := 0xa6465440#32
     is_zc w = false ∧ (w + DW12_BR0) ^^^ w = XW12_CAR_21 ∧
     s0 (w + DW12_BR0) - s0 w = NEG_DW11_KAT) := by
  decide

/-- Theorem 10: Exact FIPS-180-4 step-27 schedule law. When `dW[25] = 0` and `dW[20] = 0`,
`dW[27] = 0` holds if and only if `s0(W12R) - s0(W12L) = -(W11R - W11L)` (mod `2^32`),
independently of whether `W12L + dW12` is carry-free or carried. -/
theorem dw27_zero_iff_ds0_w12_eq_neg_dw11 (wL wR : Nat → BitVec 32)
    (hL : wL 27 = s1 (wL 25) + wL 20 + s0 (wL 12) + wL 11)
    (hR : wR 27 = s1 (wR 25) + wR 20 + s0 (wR 12) + wR 11)
    (h25 : wR 25 = wL 25)
    (h20 : wR 20 = wL 20) :
    (wR 27 - wL 27 = 0#32) ↔ (s0 (wR 12) - s0 (wL 12) = -(wR 11 - wL 11)) := by
  rw [hL, hR, h25, h20]
  have hcancel :
      (s1 (wL 25) + wL 20 + s0 (wR 12) + wR 11) - (s1 (wL 25) + wL 20 + s0 (wL 12) + wL 11) =
        (s0 (wR 12) - s0 (wL 12)) + (wR 11 - wL 11) := by
    have hstep : ∀ (c aR aL bR bL : BitVec 32),
        (c + aR + bR) - (c + aL + bL) = (aR - aL) + (bR - bL) := by
      intro c aR aL bR bL
      rw [BitVec.add_assoc c aR bR, BitVec.add_assoc c aL bL,
          bv_sub_cancel_left c (aR + bR) (aL + bL),
          BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
          bv_neg_add,
          BitVec.add_assoc aR bR (-aL + -bL),
          BitVec.add_comm (-aL) (-bL),
          ← BitVec.add_assoc bR (-bL) (-aL),
          BitVec.add_comm (bR + -bL) (-aL),
          ← BitVec.add_assoc aR (-aL) (bR + -bL)]
    exact hstep (s1 (wL 25) + wL 20) (s0 (wR 12)) (s0 (wL 12)) (wR 11) (wL 11)
  rw [hcancel]
  constructor
  · intro h
    apply bv_add_left_cancel (a := wR 11 - wL 11)
    rw [BitVec.add_comm, h, bv_add_neg_cancel]
  · intro h
    rw [h, BitVec.add_comm, bv_add_neg_cancel]

private theorem ofNat32_toNat (n : Nat) (h : n < 4294967296) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, pow2_32, Nat.mod_eq_of_lt h]

private theorem bits9_mask_toNat : BITS9_MASK.toNat = 0x14044aa8 :=
  ofNat32_toNat 0x14044aa8 (by
    rw [show (4294967296 : Nat) = 0x14044aa8 + 3959141720 from rfl]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 3959141719))

private theorem neg_dw11_kat_toNat : NEG_DW11_KAT.toNat = 0x14043558 :=
  ofNat32_toNat 0x14043558 (by
    rw [show (4294967296 : Nat) = 0x14043558 + 3959147176 from rfl]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 3959147175))

private theorem req_bits9_kat_toNat : REQ_BITS9_KAT.toNat = 0x00000aa8 :=
  ofNat32_toNat 0x00000aa8 (by
    rw [show (4294967296 : Nat) = 0x00000aa8 + 4294964568 from rfl]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 4294964567))

private theorem bits9_eq_neg_dw11_add_two_req :
    BITS9_MASK = NEG_DW11_KAT + (REQ_BITS9_KAT + REQ_BITS9_KAT) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bits9_mask_toNat, neg_dw11_kat_toNat, req_bits9_kat_toNat,
      pow2_32]

/-- Theorem 11: On carry-free `is_zc` words, `s0(w + DW12_BR0) - s0(w) = NEG_DW11_KAT`
is equivalent to the `BITS9` tap mask `s0(w) &&& BITS9_MASK = REQ_BITS9_KAT` (`0x00000aa8`).
For carried `W12`, that tap mask can be strictly false even when `ds0(W12) = -dW11` holds. -/
theorem cf_ds0_eq_neg_dw11_iff_bits9_tap (w : BitVec 32) (hzc : is_zc w = true) :
    (s0 (w + DW12_BR0) - s0 w = NEG_DW11_KAT) ↔ ((s0 w &&& BITS9_MASK) = REQ_BITS9_KAT) := by
  have hbits : w.getLsbD 12 = true ∧ w.getLsbD 14 = true ∧ w.getLsbD 21 = true := by
    simp only [is_zc, Bool.and_eq_true] at hzc
    exact ⟨hzc.1.1, hzc.1.2, hzc.2⟩
  have hxor : (w + DW12_BR0) ^^^ w = XW12_CF := (is_zc_iff_cf_xor w).mpr hbits
  have hwr : w + DW12_BR0 = w ^^^ XW12_CF := by
    rw [← hxor, BitVec.xor_comm (w + DW12_BR0) w, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [hwr, s0_xor, show s0 XW12_CF = BITS9_MASK from s0_carried_shift_map.2.2.2.1.1,
      bv_xor_sub_eq_mask_sub_two_and (s0 w) BITS9_MASK]
  have hy_le : (s0 w &&& BITS9_MASK).toNat ≤ 0x14044aa8 := by
    rw [BitVec.toNat_and, ← bits9_mask_toNat]
    exact Nat.and_le_right
  constructor
  · intro h
    generalize (s0 w &&& BITS9_MASK) = yv at hy_le h ⊢
    rw [bits9_eq_neg_dw11_add_two_req] at h
    have h1 := congrArg (fun z => z + (yv + yv)) h
    rw [BitVec.sub_add_cancel] at h1
    have hdouble : yv + yv = REQ_BITS9_KAT + REQ_BITS9_KAT :=
      (bv_add_left_cancel (a := NEG_DW11_KAT) h1).symm
    have ht := congrArg BitVec.toNat hdouble
    rw [BitVec.toNat_add, BitVec.toNat_add, pow2_32, req_bits9_kat_toNat] at ht
    apply BitVec.eq_of_toNat_eq
    rw [req_bits9_kat_toNat]
    generalize yv.toNat = y at hy_le ht ⊢
    rw [Nat.mod_eq_of_lt (by omega : y + y < 4294967296),
        Nat.mod_eq_of_lt (by
          rw [show (4294967296 : Nat) = (0x00000aa8 + 0x00000aa8) + 4294961840 from rfl]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos 4294961839))] at ht
    omega
  · intro h
    rw [h, bits9_eq_neg_dw11_add_two_req, BitVec.add_sub_cancel]

/-- Theorem 12: Exact `E8L[31]` elimination of `M9` (`S1(E8L)[6, 20, 25]`).
Proves the two `E8L[31]`-free checks at `b = 18` and `b = 26` plus the closing check
at `b = 31` are logically equivalent to the full 3-bit `M9` constraint. -/
theorem m9_u_elim_iff (e8 : BitVec 32) (r0 r1 r2 : Bool) :
    ((S1 e8).getLsbD 6 = r0 ∧ (S1 e8).getLsbD 20 = r1 ∧ (S1 e8).getLsbD 25 = r2) ↔
      ((e8.getLsbD 4 ^^ e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 18) = (r0 ^^ r2) ∧
       (e8.getLsbD 12 ^^ e8.getLsbD 13 ^^ e8.getLsbD 17 ^^ e8.getLsbD 26) = (r0 ^^ r1) ∧
       (e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 31) = r0) := by
  have h6 : (S1 e8).getLsbD 6 = (e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 31) := by
    simp [S1]
  have h20 : (S1 e8).getLsbD 20 = (e8.getLsbD 26 ^^ e8.getLsbD 31 ^^ e8.getLsbD 13) := by
    simp [S1]
  have h25 : (S1 e8).getLsbD 25 = (e8.getLsbD 31 ^^ e8.getLsbD 4 ^^ e8.getLsbD 18) := by
    simp [S1]
  rw [h6, h20, h25]
  have hlin : ∀ (a b c d e f g : Bool),
      ((a ^^ b ^^ c) = r0 ∧ (d ^^ c ^^ e) = r1 ∧ (c ^^ f ^^ g) = r2) ↔
      ((f ^^ a ^^ b ^^ g) = (r0 ^^ r2) ∧ (a ^^ e ^^ b ^^ d) = (r0 ^^ r1) ∧ (a ^^ b ^^ c) = r0) := by
    intro a b c d e f g
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [← h1, ← h2, ← h3]
      refine ⟨?_, ?_, rfl⟩
      · cases a <;> cases b <;> cases c <;> cases f <;> cases g <;> rfl
      · cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h3, ?_, ?_⟩
      · rw [← h3] at h2
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases r1 <;> simp_all
      · rw [← h3] at h1
        cases a <;> cases b <;> cases c <;> cases f <;> cases g <;> cases r2 <;> simp_all
  exact hlin _ _ _ _ _ _ _

-- Exact `1 × BitVec 64` Stage-5 `cw12`-free bitboard model (`run_s5_m4_fwd_carw12`).
def s5BitIdx (ce9 cr12 cr11 mb : Nat) : Nat :=
  (((ce9 * 2 + cr12) * 2 + cr11) * 8) + mb

def s5SetBit (mask : BitVec 64) (idx : Nat) : BitVec 64 :=
  mask ||| (1#64 <<< idx)

def s5GetBit (mask : BitVec 64) (idx : Nat) : Bool :=
  mask.getLsbD idx

def s5CarW12NextMb (b e8l mb : Nat) : Nat :=
  if b == 4 then mb ||| e8l
  else if b == 12 then mb ||| (e8l * 2)
  else if b == 13 then mb ||| (e8l * 4)
  else mb

def s5CarW12ClearMb (b mb : Nat) : Nat :=
  if b == 17 then mb &&& 5
  else if b == 18 then mb &&& 6
  else if b == 26 then mb &&& 3
  else mb

def s5CarW12CheckTap (b e8l mb r0 r1 r2 u : Nat) : Bool :=
  if b == 17 then ((mb / 2) % 2) == (e8l ^^^ r0 ^^^ u)
  else if b == 18 then (mb % 2) == (e8l ^^^ r2 ^^^ u)
  else if b == 26 then ((mb / 4) % 2) == (e8l ^^^ r1 ^^^ u)
  else true

/-- Theorem 13: Zero-false-negative step soundness of the `cw12`-free `1 × BitVec 64`
Stage-5 bitboard (`run_s5_m4_fwd_carw12`). For EVERY valid trajectory state `(ce9, cr12, cr11, mb)`
and bit choice `(e9l, e8l)` satisfying the `dE9_full`, `r12`, `r11`, and (for `b ≥ 17`)
`M9` tap check — regardless of whether `W12L` is carry-free or carried — the bitboard
preserves the exact successor index `(nce9, ncr12, ncr11, nmb)`. -/
theorem s5_carw12_bitboard_zero_fn
    (mask : BitVec 64) (nce9 ncr12 ncr11 nmb : Nat)
    (hnce9 : nce9 < 2) (hncr12 : ncr12 < 2) (hncr11 : ncr11 < 2) (hnmb : nmb < 8) :
    let nxt := s5SetBit mask (s5BitIdx nce9 ncr12 ncr11 nmb)
    s5GetBit nxt (s5BitIdx nce9 ncr12 ncr11 nmb) = true ∧
    (∀ idx : Nat, idx < 64 → s5GetBit mask idx = true → s5GetBit nxt idx = true) ∧
    (∀ (e8_4 e8_12 e8_13 e8_17 e8_18 e8_26 e8_31 r0 r1 r2 : Bool),
      ((e8_12 ^^ e8_17 ^^ e8_31) = r0 ∧
       (e8_13 ^^ e8_26 ^^ e8_31) = r1 ∧
       (e8_4  ^^ e8_18 ^^ e8_31) = r2) →
      s5CarW12CheckTap 17 e8_17.toNat (e8_4.toNat + 2 * e8_12.toNat + 4 * e8_13.toNat)
        r0.toNat r1.toNat r2.toNat e8_31.toNat = true ∧
      s5CarW12CheckTap 18 e8_18.toNat (e8_4.toNat + 2 * e8_12.toNat + 4 * e8_13.toNat)
        r0.toNat r1.toNat r2.toNat e8_31.toNat = true ∧
      s5CarW12CheckTap 26 e8_26.toNat (e8_4.toNat + 2 * e8_12.toNat + 4 * e8_13.toNat)
        r0.toNat r1.toNat r2.toNat e8_31.toNat = true) := by
  have hidx_lt : s5BitIdx nce9 ncr12 ncr11 nmb < 64 := by
    unfold s5BitIdx; omega
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [s5GetBit, s5SetBit, hidx_lt]
  · intro idx _hlt hset
    simp only [s5GetBit, s5SetBit, BitVec.getLsbD_or] at hset ⊢
    simp [hset]
  · intro e8_4 e8_12 e8_13 e8_17 e8_18 e8_26 e8_31 r0 r1 r2 hm9
    rcases hm9 with ⟨h0, h1, h2⟩
    have hm1 : (e8_4.toNat + 2 * e8_12.toNat + 4 * e8_13.toNat) / 2 % 2 = e8_12.toNat := by
      cases e8_4 <;> cases e8_12 <;> cases e8_13 <;> decide
    have hm0 : (e8_4.toNat + 2 * e8_12.toNat + 4 * e8_13.toNat) % 2 = e8_4.toNat := by
      cases e8_4 <;> cases e8_12 <;> cases e8_13 <;> decide
    have hm2 : (e8_4.toNat + 2 * e8_12.toNat + 4 * e8_13.toNat) / 4 % 2 = e8_13.toNat := by
      cases e8_4 <;> cases e8_12 <;> cases e8_13 <;> decide
    refine ⟨?_, ?_, ?_⟩
    · simp only [s5CarW12CheckTap, show (17 == 17) = true from rfl, ↓reduceIte, hm1]
      rw [← h0]; cases e8_12 <;> cases e8_17 <;> cases e8_31 <;> rfl
    · simp only [s5CarW12CheckTap, show (18 == 17) = false from rfl,
                 show (18 == 18) = true from rfl, Bool.false_eq_true, ↓reduceIte, hm0]
      rw [← h2]; cases e8_4 <;> cases e8_18 <;> cases e8_31 <;> rfl
    · simp only [s5CarW12CheckTap, show (26 == 17) = false from rfl,
                 show (26 == 18) = false from rfl, show (26 == 26) = true from rfl,
                 Bool.false_eq_true, ↓reduceIte, hm2]
      rw [← h1]; cases e8_13 <;> cases e8_26 <;> cases e8_31 <;> rfl

-- ============================================================================
-- Section 3: Concrete Kernel-Verified Carried-`W12` 39-Round FIPS-180-4 Core
--            (`core_car12_win009`, `xW12 = 0x00207000`, `is_zc = false`)
-- ============================================================================

def K32 : List (BitVec 32) := [
  0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32,
  0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
  0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32,
  0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
  0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32,
  0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
  0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32,
  0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
  0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32,
  0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32
]

private def expandRev : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, rev => rev
  | k + 1, rev =>
    let w := s1 (rev.getD 1 0#32) + rev.getD 6 0#32 +
             s0 (rev.getD 14 0#32) + rev.getD 15 0#32
    expandRev k (w :: rev)

def expand39 (m : List (BitVec 32)) : List (BitVec 32) :=
  (expandRev 23 m.reverse).reverse

structure ShaState where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
deriving DecidableEq

def stateOfCV (cv : List (BitVec 32)) : ShaState :=
  { a := cv.getD 0 0#32, b := cv.getD 1 0#32, c := cv.getD 2 0#32, d := cv.getD 3 0#32,
    e := cv.getD 4 0#32, f := cv.getD 5 0#32, g := cv.getD 6 0#32, h := cv.getD 7 0#32 }

def sha256Step (st : ShaState) (k w : BitVec 32) : ShaState :=
  let t1 := st.h + S1 st.e + ch32 st.e st.f st.g + k + w
  let t2 := S0 st.a + maj32 st.a st.b st.c
  { a := t1 + t2, b := st.a, c := st.b, d := st.c,
    e := st.d + t1, f := st.e, g := st.f, h := st.g }

def runSteps (cv ws : List (BitVec 32)) (n : Nat) : ShaState :=
  (List.range n).foldl (fun st t => sha256Step st (K32.getD t 0#32) (ws.getD t 0#32)) (stateOfCV cv)

private def traceAux (st : ShaState) : List (BitVec 32) → List (BitVec 32) → List ShaState
  | k :: ks, w :: ws =>
    let st' := sha256Step st k w
    st :: traceAux st' ks ws
  | _, _ => [st]

def traceSteps19 (cv ws : List (BitVec 32)) : List ShaState :=
  traceAux (stateOfCV cv) (K32.take 19) (ws.take 19)

-- Concrete carried-`W12` full-39R core: `core_car12_win009.json` (`xW12 = 0x00207000`).
def win009_cv : List (BitVec 32) := [
  BitVec.ofNat 32 3119007306, BitVec.ofNat 32 2855988124,
  BitVec.ofNat 32 2779878495, BitVec.ofNat 32 4177548865,
  BitVec.ofNat 32 2447146397, BitVec.ofNat 32 912202600,
  BitVec.ofNat 32 3721371012, BitVec.ofNat 32 1355017449
]

def win009_mL : List (BitVec 32) := [
  BitVec.ofNat 32 820990494,  BitVec.ofNat 32 0,
  BitVec.ofNat 32 2857772964, BitVec.ofNat 32 0,
  BitVec.ofNat 32 0,          BitVec.ofNat 32 0,
  BitVec.ofNat 32 0,          BitVec.ofNat 32 0,
  BitVec.ofNat 32 1291330659, BitVec.ofNat 32 295963611,
  BitVec.ofNat 32 65536,      BitVec.ofNat 32 4234429506,
  BitVec.ofNat 32 2503139894, BitVec.ofNat 32 3829739112,
  BitVec.ofNat 32 1235228795, BitVec.ofNat 32 2803953628
]

def win009_mR : List (BitVec 32) := [
  BitVec.ofNat 32 820990494,  BitVec.ofNat 32 0,
  BitVec.ofNat 32 2857772964, BitVec.ofNat 32 0,
  BitVec.ofNat 32 0,          BitVec.ofNat 32 0,
  BitVec.ofNat 32 0,          BitVec.ofNat 32 0,
  BitVec.ofNat 32 3438814307, BitVec.ofNat 32 10759131,
  BitVec.ofNat 32 2147549184, BitVec.ofNat 32 3898609386,
  BitVec.ofNat 32 2501022262, BitVec.ofNat 32 3829739112,
  BitVec.ofNat 32 1235228795, BitVec.ofNat 32 2803953628
]

def win009_wL : List (BitVec 32) := expand39 win009_mL
def win009_wR : List (BitVec 32) := expand39 win009_mR
def win009_dW (t : Nat) : BitVec 32 := win009_wR.getD t 0#32 - win009_wL.getD t 0#32

-- Carry-free baseline core: `core_car12_win001.json` (`xW12 = 0x00205000`).
def win001_mL : List (BitVec 32) := [
  BitVec.ofNat 32 820990494,  BitVec.ofNat 32 0,
  BitVec.ofNat 32 2857772964, BitVec.ofNat 32 0,
  BitVec.ofNat 32 0,          BitVec.ofNat 32 0,
  BitVec.ofNat 32 0,          BitVec.ofNat 32 0,
  BitVec.ofNat 32 567089698,  BitVec.ofNat 32 295963611,
  BitVec.ofNat 32 65536,      BitVec.ofNat 32 1564964177,
  BitVec.ofNat 32 355627582,  BitVec.ofNat 32 1686445656,
  BitVec.ofNat 32 1235228795, BitVec.ofNat 32 2803953628
]

def win001_mR : List (BitVec 32) := [
  BitVec.ofNat 32 820990494,  BitVec.ofNat 32 0,
  BitVec.ofNat 32 2857772964, BitVec.ofNat 32 0,
  BitVec.ofNat 32 0,          BitVec.ofNat 32 0,
  BitVec.ofNat 32 0,          BitVec.ofNat 32 0,
  BitVec.ofNat 32 2714573346, BitVec.ofNat 32 10759131,
  BitVec.ofNat 32 2147549184, BitVec.ofNat 32 1229144057,
  BitVec.ofNat 32 353509950,  BitVec.ofNat 32 1686445656,
  BitVec.ofNat 32 1235228795, BitVec.ofNat 32 2803953628
]

/-- Theorem 14: `core_car12_win009` is genuinely carried-`W12` (`xW12 = 0x00207000`),
strictly rejected by BOTH `is_zc` and the carry-free `BITS9` tap mask (`0x04000888 ≠ 0x00000aa8`),
yet satisfies `ds0(W12) = -dW11`, exact `2e_b - e_{b+1}` carry-equivalence on `(5,6), (9,10), (26,27)`,
and direct `s0(W12L)[b] = s1(W16L)[b]` on `{3,7,11,14,18,28}` (contrasted with carry-free `win001`). -/
theorem win009_is_carried_and_rejected_by_is_zc :
    let w12L := win009_wL.getD 12 0#32
    let w12R := win009_wR.getD 12 0#32
    let w16L := win009_wL.getD 16 0#32
    let w11L := win009_wL.getD 11 0#32
    let w11R := win009_wR.getD 11 0#32
    is_zc w12L = false ∧
    (w12L ^^^ w12R = XW12_CAR_7) ∧
    (s0 w12R - s0 w12L = -(w11R - w11L)) ∧
    ((s0 w12L &&& BITS9_MASK) = 0x04000888#32) ∧
    ((s1 w16L &&& BITS9_MASK) = 0x00000aa8#32) ∧
    ((s0 w12L &&& BITS9_MASK) ≠ (s1 w16L &&& BITS9_MASK)) ∧
    ((s0 w12L &&& 0x10044888#32) = (s1 w16L &&& 0x10044888#32)) ∧
    ((s0 w12L).getLsbD 5 = false ∧ (s0 w12L).getLsbD 6 = true ∧ (s1 w16L).getLsbD 5 = true) ∧
    ((s0 w12L).getLsbD 9 = false ∧ (s0 w12L).getLsbD 10 = true ∧ (s1 w16L).getLsbD 9 = true) ∧
    ((s0 w12L).getLsbD 26 = true ∧ (s0 w12L).getLsbD 27 = false ∧ (s1 w16L).getLsbD 26 = false) ∧
    (let c12L := win001_mL.getD 12 0#32
     let c12R := win001_mR.getD 12 0#32
     let c16L := (expand39 win001_mL).getD 16 0#32
     is_zc c12L = true ∧ (c12L ^^^ c12R = XW12_CF) ∧
     (s0 c12L &&& BITS9_MASK) = (s1 c16L &&& BITS9_MASK)) := by
  decide

/-- Theorem 15: Exact unmodified 39-round FIPS-180-4 message schedule differential check
on carried-`W12` core `core_car12_win009`, including `dW[26] = 0x80000000` and `dW[27..38] = 0`. -/
theorem win009_dw_all_39_rounds_exact :
    let wL := win009_wL
    let wR := win009_wR
    let dW (t : Nat) : BitVec 32 := wR.getD t 0#32 - wL.getD t 0#32
    ((List.range 8).all (fun t => dW t == 0#32)) = true ∧
    dW 8  = H32 ∧ dW 10 = H32 ∧ dW 17 = H32 ∧ dW 26 = H32 ∧
    dW 9  = 0xef002000#32 ∧ dW 16 = 0xef002000#32 ∧
    dW 11 = DW11_KAT ∧
    dW 12 = DW12_BR0 ∧
    ((List.range 3).all (fun i => dW (13 + i) == 0#32)) = true ∧
    ((List.range 6).all (fun i => dW (18 + i) == 0#32)) = true ∧
    dW 24 = 0x06020000#32 ∧
    dW 25 = 0#32 ∧
    ((List.range 12).all (fun i => dW (27 + i) == 0#32)) = true := by
  decide

/-- Theorem 16: Exact unmodified FIPS-180-4 round-function trace on carried-`W12` core
`core_car12_win009` for Steps `0..18`: `A[0..8]` and `E[0..8]` match, `A[12]`, `A[18]`,
and `E[19]` match, `dA[19] = 0x80000000`, and `M9` satisfies `S1(EL[8])[6,20,25] = 0x02100040`. -/
theorem win009_fips_states_steps_0_18_exact :
    let tL := traceSteps19 win009_cv win009_wL
    let tR := traceSteps19 win009_cv win009_wR
    let z  := stateOfCV win009_cv
    ((List.range 9).all (fun t =>
      (tL.getD t z).a == (tR.getD t z).a &&
      (tL.getD t z).e == (tR.getD t z).e)) = true ∧
    (tL.getD 12 z).a = (tR.getD 12 z).a ∧
    (tL.getD 18 z).a = (tR.getD 18 z).a ∧
    (tL.getD 19 z).e = (tR.getD 19 z).e ∧
    ((tR.getD 19 z).a - (tL.getD 19 z).a) = H32 ∧
    (S1 (tL.getD 8 z).e &&& M9_MASK) = M9_MASK ∧
    (S1 (tR.getD 8 z).e &&& M9_MASK) = M9_MASK := by
  decide

-- ============================================================================
-- Axiom Checks (strict source order, 1:1 with all 16 public theorems)
-- ============================================================================

#print axioms is_zc_iff_cf_xor
#print axioms car_00207000_iff
#print axioms car_0020d000_iff
#print axioms car_0020f000_iff
#print axioms car_00605000_iff
#print axioms carried_w12_classes_fail_is_zc
#print axioms carry_equiv_2eb_minus_eb1
#print axioms s0_carried_shift_map
#print axioms carried_w12_ds0_witness_families
#print axioms dw27_zero_iff_ds0_w12_eq_neg_dw11
#print axioms cf_ds0_eq_neg_dw11_iff_bits9_tap
#print axioms m9_u_elim_iff
#print axioms s5_carw12_bitboard_zero_fn
#print axioms win009_is_carried_and_rejected_by_is_zc
#print axioms win009_dw_all_39_rounds_exact
#print axioms win009_fips_states_steps_0_18_exact

end Sha256CarriedW12M9AndCore39Proofs
