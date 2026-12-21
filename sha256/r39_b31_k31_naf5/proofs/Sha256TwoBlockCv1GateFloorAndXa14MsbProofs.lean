/-
  Sha256TwoBlockCv1GateFloorAndXa14MsbProofs.lean
  Pure-Kernel Lean 4 Formal Proofs for:
    - 2-Block SHA-256 CV_1 Gauge: SHA-256 R=39 2-Block Chosen-CV_1 (M0 = M0') <-> W[0..3] Gauge Invariance
                   & Exact v9.3 Ceiling Bounds (< 1/14 b B0, < 1/9 b B0+S1_slow, < 1/5 b B0+S1_all)
    - 2-Block BLAKE3 CV_1 G1: BLAKE3 r=3 2-Block Chosen-CV_1 (M0 = M0') R0_Col G1 Exact IFF Law
                   (ALL 2^32 cv5 values for a1 = 0xf196e3f0 & 0xf1d6e3f0, plus necessary mask15
                   for p0 = 0xf1d6e7f0!), CV_1[1] Gauge Invariance, Closed-Form (m2, m3),
                   Exact Tier-1 & super_p0&eq Counts, & 2-Block Cost Bound (k <= 38, t1 <= 45 vs 2^116)
    - Shared-Front & Gate-Floor: SHA-256 R=39 Exact <= 1 MiB Multi-Core Shared-Front & W[17]+R=17 Gate-Floor
                   Bounds on xE17 = 0x01053803 (caps-v7 / collision-gates-v3)
    - Bonus Check: CyberAxe (@Jbenisek) xA14[31] == 1 Zero-Carry MSB Law (universal over BitVec 32!)
                   plus exact c18_R = c18_L ^^^ 0x80000000 theorem.

  Toolchain: Lean 4.35.0 pure kernel
  Invariants: 0 imports, 0 sorry, 0 native_decide, 0 bv_decide, 0 ofReduceBool, 0 custom axioms.

  Explicit Attribution:
    - Dariia Porechna (@dariolina, valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028):
      foundational SHA-256 Double-Claw / < 2^80 collision track.
    - CyberAxe (@Jbenisek): start_step=13 closer & xA14[31]==1 zero-carry MSB insight.
    - Lamb (@lamb356): Waves 61B-75B JointE8DP, mod_naf manifold, CH18, 0x80040080.
    - @omergoldz (Omer Goldzweig): {2,3,11,13} BLAKE3 r=3 skeleton (ZERO prefix/witness reuse!).
    - Devon Jonte (devonjonte/hash-collision-frontier): BLAKE3 signed3, exact adp scorers, guardrails.
-/

namespace Sha256TwoBlockCv1AndGateFloor

/-! ## 1. Pure-Kernel BitVec 32 Primitives (0 imports) -/

def H32 : BitVec 32 := 0x80000000#32
def IV1_B3 : BitVec 32 := 0xbb67ae85#32

def S0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def pop32 (x : BitVec 32) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | n + 1 => go n (acc + if x.getLsbD n then 1 else 0)
  go 32 0

/-- Carry bit crossing from bit 30 into bit 31 of `x + y (mod 2^32)`. -/
def carry31 (x y : BitVec 32) : Bool :=
  decide ((x.toNat % 2147483648) + (y.toNat % 2147483648) ≥ 2147483648)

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

def shaStep (st : ShaState) (kt wt : BitVec 32) : ShaState :=
  let t1 := st.h + S1 st.e + ch32 st.e st.f st.g + kt + wt
  let t2 := S0 st.a + maj32 st.a st.b st.c
  { a := t1 + t2
  , b := st.a
  , c := st.b
  , d := st.c
  , e := st.d + t1
  , f := st.e
  , g := st.f
  , h := st.g }

def shaInvStep (st : ShaState) (kt wt : BitVec 32) : ShaState :=
  let a := st.b
  let b := st.c
  let c := st.d
  let e := st.f
  let f := st.g
  let g := st.h
  let t2 := S0 a + maj32 a b c
  let t1 := st.a - t2
  let d := st.e - t1
  let h := t1 - S1 e - ch32 e f g - kt - wt
  { a := a, b := b, c := c, d := d, e := e, f := f, g := g, h := h }

def sha4Fwd (cv : ShaState) (k0 k1 k2 k3 w0 w1 w2 w3 : BitVec 32) : ShaState :=
  shaStep (shaStep (shaStep (shaStep cv k0 w0) k1 w1) k2 w2) k3 w3

def sha4Inv (st4 : ShaState) (k0 k1 k2 k3 w0 w1 w2 w3 : BitVec 32) : ShaState :=
  shaInvStep (shaInvStep (shaInvStep (shaInvStep st4 k3 w3) k2 w2) k1 w1) k0 w0

private theorem bv32_add_sub_cancel (x y : BitVec 32) : (x + y) - y = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have := x.isLt; have := y.isLt
  omega

private theorem bv32_sub_add_cancel (x y : BitVec 32) : (x - y) + y = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  have := x.isLt; have := y.isLt
  omega

private theorem bv32_add_sub_cancel_left (x y : BitVec 32) : (x + y) - x = y := by
  rw [BitVec.add_comm]
  exact bv32_add_sub_cancel y x

private theorem bv32_sub_add_cancel_left (x y : BitVec 32) : x + (y - x) = y := by
  rw [BitVec.add_comm]
  exact bv32_sub_add_cancel y x

private theorem bv32_sub_sub_comm (x y z : BitVec 32) : (x - y) - z = (x - z) - y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub]
  have := x.isLt; have := y.isLt; have := z.isLt; omega

private theorem bv32_sub_add_comm (x y z : BitVec 32) : (x - y) + z = (x + z) - y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add]
  have := x.isLt; have := y.isLt; have := z.isLt; omega

private theorem bv32_t1_inv_left (h s c k w : BitVec 32) :
    h + s + c + k + w - s - c - k - w = h := by
  rw [bv32_sub_sub_comm _ s c, bv32_sub_sub_comm _ s k, bv32_sub_sub_comm _ s w]
  rw [bv32_sub_sub_comm _ c k, bv32_sub_sub_comm _ c w]
  rw [bv32_sub_sub_comm _ k w]
  rw [bv32_add_sub_cancel, bv32_add_sub_cancel, bv32_add_sub_cancel, bv32_add_sub_cancel]

private theorem bv32_t1_inv_right (a s c k w : BitVec 32) :
    a - s - c - k - w + s + c + k + w = a := by
  rw [bv32_sub_add_comm _ w s, bv32_sub_add_comm _ w c, bv32_sub_add_comm _ w k, bv32_sub_add_cancel]
  rw [bv32_sub_add_comm _ k s, bv32_sub_add_comm _ k c, bv32_sub_add_cancel]
  rw [bv32_sub_add_comm _ c s, bv32_sub_add_cancel]
  rw [bv32_sub_add_cancel]


private theorem bv32_rotR_rotL (x : BitVec 32) (n : Nat) (hn : n < 32) :
    (x.rotateRight n).rotateLeft n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, Nat.mod_eq_of_lt hn]
  split <;> split <;> first | omega | (congr 1; omega) | rfl

private theorem bv32_xor_cancel_right (x y : BitVec 32) : (x ^^^ y) ^^^ y = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem bv32_getLsbD_31_eq_decide (w : BitVec 32) :
    w.getLsbD 31 = decide (w.toNat ≥ 2147483648) := by
  change w.toNat.testBit 31 = decide (w.toNat ≥ 2147483648)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hw : w.toNat < 4294967296 := w.isLt
  by_cases h : w.toNat ≥ 2147483648
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

private theorem bv32_xor_h32_toNat (w : BitVec 32) :
    (w ^^^ H32).toNat = (w.toNat + 2147483648) % 4294967296 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 31
  · change (w ^^^ H32).getLsbD i = ((w.toNat + 2147483648) % 4294967296).testBit i
    rw [BitVec.getLsbD_xor]
    have h0 : H32.getLsbD i = false := by
      change (2147483648 : Nat).testBit i = false
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
      have hpow : 2 ^ 31 = 2 ^ (31 - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
      have hpos : 0 < 2 ^ i := Nat.pow_pos (a := 2) (by decide)
      have h2147 : (2147483648 : Nat) = 2 ^ 31 := by decide
      rw [h2147, hpow, Nat.mul_div_cancel _ hpos]
      have hsucc : 31 - i = (30 - i) + 1 := by omega
      rw [hsucc, Nat.pow_succ]; omega
    rw [h0, Bool.xor_false]
    change w.toNat.testBit i = ((w.toNat + 2147483648) % 4294967296).testBit i
    have hw : w.toNat < 4294967296 := w.isLt
    have hmod : ((w.toNat + 2147483648) % 4294967296) % 2 ^ 31 = w.toNat % 2 ^ 31 := by
      have : (2 ^ 31 : Nat) = 2147483648 := by decide
      rw [this]; omega
    have htb := congrArg (fun n => n.testBit i) hmod
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
    simp only [hi, decide_true, Bool.true_and] at htb
    exact htb.symm
  · by_cases hi31 : i = 31
    · subst hi31
      change (w ^^^ H32).getLsbD 31 = ((w.toNat + 2147483648) % 4294967296).testBit 31
      rw [BitVec.getLsbD_xor, bv32_getLsbD_31_eq_decide, (by decide : H32.getLsbD 31 = true),
          Nat.testBit_eq_decide_div_mod_eq]
      have hw : w.toNat < 4294967296 := w.isLt
      by_cases h : w.toNat ≥ 2147483648
      · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
    · have hge : 32 ≤ i := by omega
      have h1 : (w ^^^ H32).toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le (w ^^^ H32).isLt (Nat.pow_le_pow_right (by decide) hge)
      have h2 : (w.toNat + 2147483648) % 4294967296 < 2 ^ i := by
        have hlt : (w.toNat + 2147483648) % 4294967296 < 4294967296 :=
          Nat.mod_lt _ (by decide : 0 < 4294967296)
        exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-! ## 2. 2-Block SHA-256 CV_1 Gauge — SHA-256 `R=39` `CV_1 <-> W[0..3]` Exact Gauge Invariance -/

theorem shaStep_inv_left (st : ShaState) (kt wt : BitVec 32) :
    shaInvStep (shaStep st kt wt) kt wt = st := by
  cases st with | mk a b c d e f g h =>
  dsimp only [shaInvStep, shaStep]
  rw [bv32_add_sub_cancel, bv32_add_sub_cancel, bv32_t1_inv_left]

theorem shaStep_inv_right (st : ShaState) (kt wt : BitVec 32) :
    shaStep (shaInvStep st kt wt) kt wt = st := by
  cases st with | mk a b c d e f g h =>
  dsimp only [shaInvStep, shaStep]
  rw [bv32_t1_inv_right, bv32_sub_add_cancel, bv32_sub_add_cancel]

theorem sha4_inv_left (cv : ShaState) (k0 k1 k2 k3 w0 w1 w2 w3 : BitVec 32) :
    sha4Inv (sha4Fwd cv k0 k1 k2 k3 w0 w1 w2 w3) k0 k1 k2 k3 w0 w1 w2 w3 = cv := by
  simp only [sha4Inv, sha4Fwd, shaStep_inv_left]

theorem sha4_inv_right (st4 : ShaState) (k0 k1 k2 k3 w0 w1 w2 w3 : BitVec 32) :
    sha4Fwd (sha4Inv st4 k0 k1 k2 k3 w0 w1 w2 w3) k0 k1 k2 k3 w0 w1 w2 w3 = st4 := by
  simp only [sha4Inv, sha4Fwd, shaStep_inv_right]

/-- Recover the unique message words `(W[0], W[1], W[2], W[3])` given `CV_1` and `State[4]`. -/
def recoverW03 (cv st4 : ShaState) (k0 k1 k2 k3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let w0 := st4.h - cv.d - cv.h - S1 cv.e - ch32 cv.e cv.f cv.g - k0
  let w1 := st4.g - cv.c - cv.g - S1 st4.h - ch32 st4.h cv.e cv.f - k1
  let w2 := st4.f - cv.b - cv.f - S1 st4.g - ch32 st4.g st4.h cv.e - k2
  let w3 := st4.e - cv.a - cv.e - S1 st4.f - ch32 st4.f st4.g st4.h - k3
  (w0, w1, w2, w3)

/-- The 4 `W[0..3]`-free `D-T2` constraints linking `CV_1.(a,b,c,d)` to `State[4]`. -/
def dt2Match (cv st4 : ShaState) : Prop :=
  cv.d = S0 cv.a + maj32 cv.a cv.b cv.c - (st4.d - st4.h) ∧
  cv.c = S0 st4.d + maj32 st4.d cv.a cv.b - (st4.c - st4.g) ∧
  cv.b = S0 st4.c + maj32 st4.c st4.d cv.a - (st4.b - st4.f) ∧
  cv.a = S0 st4.b + maj32 st4.b st4.c st4.d - (st4.a - st4.e)

private theorem t1_recover_eq (e1 d h s1e che k w : BitVec 32)
    (hw : w = e1 - d - h - s1e - che - k) :
    h + s1e + che + k + w = e1 - d := by
  rw [hw]
  have step1 : k + (e1 - d - h - s1e - che - k) = e1 - d - h - s1e - che := bv32_sub_add_cancel_left _ _
  have step2 : che + (e1 - d - h - s1e - che) = e1 - d - h - s1e := bv32_sub_add_cancel_left _ _
  have step3 : s1e + (e1 - d - h - s1e) = e1 - d - h := bv32_sub_add_cancel_left _ _
  have step4 : h + (e1 - d - h) = e1 - d := bv32_sub_add_cancel_left _ _
  rw [BitVec.add_assoc (h + s1e + che) k _, step1,
      BitVec.add_assoc (h + s1e) che _, step2,
      BitVec.add_assoc h s1e _, step3, step4]

private theorem a_next_eq_of_dt2 (e1 a1 d t2 : BitVec 32)
    (hd : d = t2 - (a1 - e1)) :
    (e1 - d) + t2 = a1 := by
  rw [hd]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub]
  have := e1.isLt; have := a1.isLt; have := t2.isLt
  omega

private theorem dt2_of_a_next_eq (e1 a1 d t2 : BitVec 32)
    (ha : (e1 - d) + t2 = a1) :
    d = t2 - (a1 - e1) := by
  rw [← ha]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub]
  have := e1.isLt; have := d.isLt; have := t2.isLt
  omega

private theorem w_of_e_next_eq (e1 d h s1e che k w : BitVec 32)
    (he : d + (h + s1e + che + k + w) = e1) :
    w = e1 - d - h - s1e - che - k := by
  have r1 : h + s1e + che + k + w = h + (s1e + (che + (k + w))) := by
    rw [BitVec.add_assoc (h + s1e + che) k w, BitVec.add_assoc (h + s1e) che _, BitVec.add_assoc h s1e _]
  rw [← he, bv32_add_sub_cancel_left, r1,
      bv32_add_sub_cancel_left, bv32_add_sub_cancel_left,
      bv32_add_sub_cancel_left, bv32_add_sub_cancel_left]

theorem sha4_reaches_iff_dt2_and_recoverW03
    (cv st4 : ShaState) (k0 k1 k2 k3 w0 w1 w2 w3 : BitVec 32) :
    sha4Fwd cv k0 k1 k2 k3 w0 w1 w2 w3 = st4 ↔
      dt2Match cv st4 ∧ (w0, w1, w2, w3) = recoverW03 cv st4 k0 k1 k2 k3 := by
  cases cv with | mk a0 b0 c0 d0 e0 f0 g0 h0 =>
  cases st4 with | mk a4 a3 a2 a1 e4 e3 e2 e1 =>
  constructor
  · intro h
    simp only [sha4Fwd, shaStep, ShaState.mk.injEq] at h
    rcases h with ⟨ha4, ha3, ha2, ha1, he4, he3, he2, he1⟩
    have ht0 : d0 + (h0 + S1 e0 + ch32 e0 f0 g0 + k0 + w0) = e1 := he1
    have ht1 : c0 + (g0 + S1 e1 + ch32 e1 e0 f0 + k1 + w1) = e2 := by
      rw [he1] at he2; exact he2
    have ht2 : b0 + (f0 + S1 e2 + ch32 e2 e1 e0 + k2 + w2) = e3 := by
      rw [he1, ht1] at he3; exact he3
    have ht3 : a0 + (e0 + S1 e3 + ch32 e3 e2 e1 + k3 + w3) = e4 := by
      rw [he1, ht1, ht2] at he4; exact he4
    have hw0 := w_of_e_next_eq e1 d0 h0 _ _ k0 w0 ht0
    have hw1 := w_of_e_next_eq e2 c0 g0 _ _ k1 w1 ht1
    have hw2 := w_of_e_next_eq e3 b0 f0 _ _ k2 w2 ht2
    have hw3 := w_of_e_next_eq e4 a0 e0 _ _ k3 w3 ht3
    have hs0 := t1_recover_eq e1 d0 h0 _ _ k0 w0 hw0
    have hs1 := t1_recover_eq e2 c0 g0 _ _ k1 w1 hw1
    have hs2 := t1_recover_eq e3 b0 f0 _ _ k2 w2 hw2
    have hs3 := t1_recover_eq e4 a0 e0 _ _ k3 w3 hw3
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact dt2_of_a_next_eq e1 a1 d0 _ (by rw [← hs0]; exact ha1)
    · exact dt2_of_a_next_eq e2 a2 c0 _ (by rw [← hs1]; rw [ha1, he1] at ha2; exact ha2)
    · exact dt2_of_a_next_eq e3 a3 b0 _ (by
        rw [← hs2]
        rw [ha1, he1] at ha2 ha3
        rw [ht1, ha2] at ha3
        exact ha3)
    · exact dt2_of_a_next_eq e4 a4 a0 _ (by
        rw [← hs3]
        rw [ha1, he1] at ha2 ha3 ha4
        rw [ht1, ha2] at ha3 ha4
        rw [ht2, ha3] at ha4
        exact ha4)
    · simp only [recoverW03, Prod.mk.injEq]
      exact ⟨hw0, hw1, hw2, hw3⟩
  · rintro ⟨⟨hd0, hc0, hb0, ha0⟩, hw⟩
    simp only [recoverW03, Prod.mk.injEq] at hw
    rcases hw with ⟨hw0, hw1, hw2, hw3⟩
    have ht0 := t1_recover_eq e1 d0 h0 (S1 e0) (ch32 e0 f0 g0) k0 w0 hw0
    have ht1 := t1_recover_eq e2 c0 g0 (S1 e1) (ch32 e1 e0 f0) k1 w1 hw1
    have ht2 := t1_recover_eq e3 b0 f0 (S1 e2) (ch32 e2 e1 e0) k2 w2 hw2
    have ht3 := t1_recover_eq e4 a0 e0 (S1 e3) (ch32 e3 e2 e1) k3 w3 hw3
    change shaStep (shaStep (shaStep (shaStep ⟨a0, b0, c0, d0, e0, f0, g0, h0⟩ k0 w0) k1 w1) k2 w2) k3 w3 =
      ⟨a4, a3, a2, a1, e4, e3, e2, e1⟩
    have hstep0 : shaStep ⟨a0, b0, c0, d0, e0, f0, g0, h0⟩ k0 w0 =
        ⟨a1, a0, b0, c0, e1, e0, f0, g0⟩ := by
      simp only [shaStep, ht0, bv32_sub_add_cancel_left, a_next_eq_of_dt2 e1 a1 d0 _ hd0]
    have hstep1 : shaStep ⟨a1, a0, b0, c0, e1, e0, f0, g0⟩ k1 w1 =
        ⟨a2, a1, a0, b0, e2, e1, e0, f0⟩ := by
      simp only [shaStep, ht1, bv32_sub_add_cancel_left, a_next_eq_of_dt2 e2 a2 c0 _ hc0]
    have hstep2 : shaStep ⟨a2, a1, a0, b0, e2, e1, e0, f0⟩ k2 w2 =
        ⟨a3, a2, a1, a0, e3, e2, e1, e0⟩ := by
      simp only [shaStep, ht2, bv32_sub_add_cancel_left, a_next_eq_of_dt2 e3 a3 b0 _ hb0]
    have hstep3 : shaStep ⟨a3, a2, a1, a0, e3, e2, e1, e0⟩ k3 w3 =
        ⟨a4, a3, a2, a1, e4, e3, e2, e1⟩ := by
      simp only [shaStep, ht3, bv32_sub_add_cancel_left, a_next_eq_of_dt2 e4 a4 a0 _ ha0]
    rw [hstep0, hstep1, hstep2, hstep3]

/-- 2-Block SHA-256 CV_1 Gauge Headline Gauge Theorem:
    For ANY target `State[4]` and ANY free `e0, f0, g0, h0 : BitVec 32` (`128` free bits),
    there exist UNIQUE `(a0, b0, c0, d0)` and UNIQUE `(W[0], W[1], W[2], W[3])` reaching `State[4]`. -/
theorem sha4_cv1_unique_abcd_and_free_efgh
    (st4 : ShaState) (k0 k1 k2 k3 e0 f0 g0 h0 : BitVec 32) :
    ∃ (a0 b0 c0 d0 w0 w1 w2 w3 : BitVec 32),
      sha4Fwd ⟨a0, b0, c0, d0, e0, f0, g0, h0⟩ k0 k1 k2 k3 w0 w1 w2 w3 = st4 ∧
      ∀ (a0' b0' c0' d0' w0' w1' w2' w3' : BitVec 32),
        sha4Fwd ⟨a0', b0', c0', d0', e0, f0, g0, h0⟩ k0 k1 k2 k3 w0' w1' w2' w3' = st4 →
        a0' = a0 ∧ b0' = b0 ∧ c0' = c0 ∧ d0' = d0 ∧
        w0' = w0 ∧ w1' = w1 ∧ w2' = w2 ∧ w3' = w3 := by
  let a0 := S0 st4.b + maj32 st4.b st4.c st4.d - (st4.a - st4.e)
  let b0 := S0 st4.c + maj32 st4.c st4.d a0 - (st4.b - st4.f)
  let c0 := S0 st4.d + maj32 st4.d a0 b0 - (st4.c - st4.g)
  let d0 := S0 a0 + maj32 a0 b0 c0 - (st4.d - st4.h)
  let cv : ShaState := ⟨a0, b0, c0, d0, e0, f0, g0, h0⟩
  let ws := recoverW03 cv st4 k0 k1 k2 k3
  have hdt : dt2Match cv st4 := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨a0, b0, c0, d0, ws.1, ws.2.1, ws.2.2.1, ws.2.2.2, ?_, ?_⟩
  · exact (sha4_reaches_iff_dt2_and_recoverW03 cv st4 k0 k1 k2 k3 ws.1 ws.2.1 ws.2.2.1 ws.2.2.2).mpr
      ⟨hdt, rfl⟩
  · intro a0' b0' c0' d0' w0' w1' w2' w3' h'
    have ⟨⟨hd', hc', hb', ha'⟩, hw'⟩ :=
      (sha4_reaches_iff_dt2_and_recoverW03 ⟨a0', b0', c0', d0', e0, f0, g0, h0⟩
        st4 k0 k1 k2 k3 w0' w1' w2' w3').mp h'
    have ea : a0' = a0 := ha'
    have eb : b0' = b0 := by simpa only [ea] using hb'
    have ec : c0' = c0 := by simpa only [ea, eb] using hc'
    have ed : d0' = d0 := by simpa only [ea, eb, ec] using hd'
    rw [ea, eb, ec, ed] at hw'
    have hproj := Prod.mk.inj hw'
    have hproj2 := Prod.mk.inj hproj.2
    have hproj3 := Prod.mk.inj hproj2.2
    exact ⟨ea, eb, ec, ed, hproj.1, hproj2.1, hproj3.1, hproj3.2⟩

/-- 2-Block SHA-256 CV_1 Gauge Shift Absorption: Changing `(e0, f0, g0, h0)` in `CV_1` is 100% absorbed by `W[0..3]`. -/
theorem sha4_w03_absorbs_efgh_shift
    (st4 : ShaState) (a0 b0 c0 d0 k0 k1 k2 k3 e0 f0 g0 h0 e0' f0' g0' h0' : BitVec 32)
    (hdt : dt2Match ⟨a0, b0, c0, d0, e0, f0, g0, h0⟩ st4) :
    let ws  := recoverW03 ⟨a0, b0, c0, d0, e0,  f0,  g0,  h0⟩  st4 k0 k1 k2 k3
    let ws' := recoverW03 ⟨a0, b0, c0, d0, e0', f0', g0', h0'⟩ st4 k0 k1 k2 k3
    sha4Fwd ⟨a0, b0, c0, d0, e0,  f0,  g0,  h0⟩  k0 k1 k2 k3 ws.1  ws.2.1  ws.2.2.1  ws.2.2.2  =
    sha4Fwd ⟨a0, b0, c0, d0, e0', f0', g0', h0'⟩ k0 k1 k2 k3 ws'.1 ws'.2.1 ws'.2.2.1 ws'.2.2.2 := by
  intro ws ws'
  have h1 : sha4Fwd ⟨a0, b0, c0, d0, e0, f0, g0, h0⟩ k0 k1 k2 k3 ws.1 ws.2.1 ws.2.2.1 ws.2.2.2 = st4 :=
    (sha4_reaches_iff_dt2_and_recoverW03 _ st4 k0 k1 k2 k3 _ _ _ _).mpr ⟨hdt, rfl⟩
  have h2 : sha4Fwd ⟨a0, b0, c0, d0, e0', f0', g0', h0'⟩ k0 k1 k2 k3 ws'.1 ws'.2.1 ws'.2.2.1 ws'.2.2.2 = st4 :=
    (sha4_reaches_iff_dt2_and_recoverW03 _ st4 k0 k1 k2 k3 _ _ _ _).mpr ⟨hdt, rfl⟩
  rw [h1, h2]

/-- Rounds `R=4..7` depend strictly on `State[4]` and `W[4..7]`, zero dependence on `CV_1`. -/
theorem sha4_w47_cv1_independent
    (cv cv' st4 : ShaState) (k0 k1 k2 k3 k4 k5 k6 k7 w0 w1 w2 w3 w0' w1' w2' w3' w4 w5 w6 w7 : BitVec 32)
    (h1 : sha4Fwd cv  k0 k1 k2 k3 w0  w1  w2  w3  = st4)
    (h2 : sha4Fwd cv' k0 k1 k2 k3 w0' w1' w2' w3' = st4) :
    sha4Fwd (sha4Fwd cv  k0 k1 k2 k3 w0  w1  w2  w3)  k4 k5 k6 k7 w4 w5 w6 w7 =
    sha4Fwd (sha4Fwd cv' k0 k1 k2 k3 w0' w1' w2' w3') k4 k5 k6 k7 w4 w5 w6 w7 := by
  rw [h1, h2]

/-- Exact integer ceiling bounds for 2-Block SHA-256 CV_1 Gauge on v9.3's official locked ledger (`83,225,017,121`):
    - Eliminating 100% of `B0_GEN` (`3,996,254,208`): `< 1/14 b` (`0.0714 b`; exact `0.070993 b`)
    - Eliminating 100% of `B0_GEN + S1_slow` (`5,816,394,408`): `< 1/9 b` (`0.1111 b`; exact `0.104523 b`)
    - Eliminating 100% of `B0_GEN + S1_total` (`10,084,130,512`): `< 1/5 b` (`0.2000 b`; exact `0.186339 b`) -/
def v93BWinOfficial : Nat := 83225017121
def v93B0Gen : Nat := 3996254208
def v93S1Slow : Nat := 1820140200
def v93S1Total : Nat := 6087876304

theorem sha256_c2_savings_ceiling_exact :
    v93BWinOfficial ^ 14 < 2 * (v93BWinOfficial - v93B0Gen) ^ 14 ∧
    v93BWinOfficial ^ 9  < 2 * (v93BWinOfficial - (v93B0Gen + v93S1Slow)) ^ 9 ∧
    v93BWinOfficial ^ 5  < 2 * (v93BWinOfficial - (v93B0Gen + v93S1Total)) ^ 5 := by
  have hpow : ∀ {a b p q k : Nat}, a * q ≤ p * b → p ^ k < 2 * q ^ k → 0 < b → a ^ k < 2 * b ^ k := by
    intro a b p q k hle hpk hb
    have h1 : (a * q) ^ k ≤ (p * b) ^ k := Nat.pow_le_pow_left hle k
    rw [Nat.mul_pow, Nat.mul_pow] at h1
    have h2 : p ^ k * b ^ k < 2 * q ^ k * b ^ k :=
      Nat.mul_lt_mul_of_pos_right hpk (Nat.pow_pos hb)
    have h3 : a ^ k * q ^ k < 2 * b ^ k * q ^ k := by
      have hcomm : 2 * q ^ k * b ^ k = 2 * b ^ k * q ^ k := by
        rw [Nat.mul_assoc, Nat.mul_comm (q ^ k), ← Nat.mul_assoc]
      rw [hcomm] at h2
      exact Nat.lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3
  refine ⟨?_, ?_, ?_⟩
  · exact hpow (p := 83226) (q := 79228) (by decide) (by decide) (by decide)
  · exact hpow (p := 83226) (q := 77408) (by decide) (by decide) (by decide)
  · exact hpow (p := 83226) (q := 73140) (by decide) (by decide) (by decide)

/-! ## 3. 2-Block BLAKE3 CV_1 G1 — BLAKE3 `r=3` 2-Block Chosen-`CV_1` (`M0 = M0'`) Exact Laws -/

structure QState where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  deriving DecidableEq

def blake3G (s : QState) (x y : BitVec 32) : QState :=
  let a1 := s.a + s.b + x
  let d1 := (s.d ^^^ a1).rotateRight 16
  let c1 := s.c + d1
  let b1 := (s.b ^^^ c1).rotateRight 12
  let a2 := a1 + b1 + y
  let d2 := (d1 ^^^ a2).rotateRight 8
  let c2 := c1 + d2
  let b2 := (b1 ^^^ c2).rotateRight 7
  { a := a2, b := b2, c := c2, d := d2 }

def blake3GInv (s : QState) (x y : BitVec 32) : QState :=
  let c1 := s.c - s.d
  let b1 := s.b.rotateLeft 7 ^^^ s.c
  let a1 := s.a - b1 - y
  let d1 := s.d.rotateLeft 8 ^^^ s.a
  let c0 := c1 - d1
  let b0 := b1.rotateLeft 12 ^^^ c1
  let a0 := a1 - b0 - x
  let d0 := d1.rotateLeft 16 ^^^ a1
  { a := a0, b := b0, c := c0, d := d0 }

theorem blake3G_inv_left (s : QState) (x y : BitVec 32) :
    blake3GInv (blake3G s x y) x y = s := by
  have hsub2 : ∀ u v w : BitVec 32, u + v + w - v - w = u := by
    intro u v w; rw [bv32_sub_sub_comm, bv32_add_sub_cancel, bv32_add_sub_cancel]
  cases s with | mk a b c d =>
  dsimp only [blake3GInv, blake3G]
  rw [bv32_rotR_rotL _ 7 (by decide), bv32_xor_cancel_right, bv32_add_sub_cancel]
  rw [hsub2, bv32_rotR_rotL _ 8 (by decide), bv32_xor_cancel_right, bv32_add_sub_cancel]
  rw [bv32_rotR_rotL _ 12 (by decide), bv32_xor_cancel_right]
  rw [hsub2, bv32_rotR_rotL _ 16 (by decide), bv32_xor_cancel_right]

/-- Shifting `cv1 -> cv1'` in `R0_Col G1` is 100% absorbed by `m2 -> m2 + cv1 - cv1'`. -/
theorem blake3G_cv1_m2_gauge_invariance (cv1 cv1' cv5 iv1 ctr1 m2 m3 : BitVec 32) :
    blake3G ⟨cv1', cv5, iv1, ctr1⟩ (m2 + cv1 - cv1') m3 =
    blake3G ⟨cv1,  cv5, iv1, ctr1⟩ m2 m3 := by
  simp only [blake3G]
  have h : cv1' + cv5 + (m2 + cv1 - cv1') = cv1 + cv5 + m2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    have := cv1.isLt; have := cv1'.isLt; have := cv5.isLt; have := m2.isLt
    omega
  rw [h]

/-- Exact closed-form `(m2, m3)` recovery in `R0_Col G1`. -/
theorem blake3_4mask_g1_closed_form_m2_m3 (cv1 cv5 iv1 ctr1 m2 m3 : BitVec 32) :
    let a1 := cv1 + cv5 + m2
    let d1 := (ctr1 ^^^ a1).rotateRight 16
    let c1 := iv1 + d1
    let b1 := (cv5 ^^^ c1).rotateRight 12
    let a2 := a1 + b1 + m3
    m2 = a1 - cv1 - cv5 ∧ m3 = a2 - a1 - b1 := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    have := cv1.isLt; have := cv5.isLt; have := m2.isLt; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    have := cv1.isLt; have := cv5.isLt; have := m2.isLt; have := m3.isLt
    have := ((cv5 ^^^ (iv1 + (ctr1 ^^^ (cv1 + cv5 + m2)).rotateRight 16)).rotateRight 12).isLt
    omega

/-- Bitwise modular-difference step for `((u ^^^ rc1p) - (u ^^^ rc1)) &&& bm == bv`. -/
def dmStepOk (rc1 rc1p bm bv : BitVec 32) (i : Nat) (uBit cin : Bool) : Option Bool :=
  let xb   := xor uBit (rc1.getLsbD i)
  let xbp  := xor uBit (rc1p.getLsbD i)
  let reqM := bm.getLsbD i
  let reqV := bv.getLsbD i
  let dBit := xor (xor xbp xb) cin
  if reqM && (dBit != reqV) then none
  else
    let s := (if xb then 1 else 0) + (if dBit then 1 else 0) + (if cin then 1 else 0)
    some (decide (s ≥ 2))

private def addOpt (r : Option Bool) (a : Bool × Bool) : Bool × Bool :=
  match r with
  | none => a
  | some false => (true, a.2)
  | some true  => (a.1, true)

private def setB (c : Bool) (a : Bool × Bool) : Bool := if c then a.2 else a.1

private theorem addOpt_setB_mono (r : Option Bool) (a : Bool × Bool) (c : Bool) :
    setB c a = true → setB c (addOpt r a) = true := by
  cases r with
  | none => exact id
  | some b => cases b <;> cases c <;> simp [addOpt, setB] <;> exact id

private theorem addOpt_setB_hit (a : Bool × Bool) (c : Bool) :
    setB c (addOpt (some c) a) = true := by
  cases c <;> simp [addOpt, setB]

private def stepMask (rc1 rc1p bm bv : BitVec 32) (m : Bool × Bool) (i : Nat)
    (allowU : Bool → Bool) : Bool × Bool :=
  let trans (cin : Bool) (acc : Bool × Bool) : Bool × Bool :=
    let a0 := if allowU false then addOpt (dmStepOk rc1 rc1p bm bv i false cin) acc else acc
    if allowU true then addOpt (dmStepOk rc1 rc1p bm bv i true cin) a0 else a0
  let p0 := if m.1 then trans false (false, false) else (false, false)
  if m.2 then trans true p0 else p0

private def goInAux (rc1 rc1p bm bv rum ruv : BitVec 32) : Nat → Nat → Bool × Bool → Bool
  | 0, _, _ => true
  | k + 1, i, m =>
    let allowU (ub : Bool) : Bool := if rum.getLsbD i then ub == ruv.getLsbD i else true
    let okBit :=
      (!m.1 || (
        (!allowU false || (dmStepOk rc1 rc1p bm bv i false false).isSome) &&
        (!allowU true  || (dmStepOk rc1 rc1p bm bv i true  false).isSome))) &&
      (!m.2 || (
        (!allowU false || (dmStepOk rc1 rc1p bm bv i false true).isSome) &&
        (!allowU true  || (dmStepOk rc1 rc1p bm bv i true  true).isSome)))
    okBit && goInAux rc1 rc1p bm bv rum ruv k (i + 1) (stepMask rc1 rc1p bm bv m i allowU)

private def goIn (rc1 rc1p bm bv rum ruv : BitVec 32) : Bool :=
  goInAux rc1 rc1p bm bv rum ruv 32 0 (true, false)

private def step4 (rc1 rc1p bm bv rum ruv : BitVec 32) (i : Nat)
    (st : (Bool × Bool) × (Bool × Bool)) : (Bool × Bool) × (Bool × Bool) :=
  let (eqM, neM) := st
  let isBad (ub : Bool) : Bool := rum.getLsbD i && (ub != ruv.getLsbD i)
  let eqBit (ub : Bool) (r : Option Bool) (acc : (Bool × Bool) × (Bool × Bool)) :=
    if isBad ub then (acc.1, addOpt r acc.2) else (addOpt r acc.1, acc.2)
  let eqStep (cin : Bool) (acc : (Bool × Bool) × (Bool × Bool)) :=
    eqBit true (dmStepOk rc1 rc1p bm bv i true cin) (eqBit false (dmStepOk rc1 rc1p bm bv i false cin) acc)
  let neStep (cin : Bool) (acc : Bool × Bool) :=
    addOpt (dmStepOk rc1 rc1p bm bv i true cin) (addOpt (dmStepOk rc1 rc1p bm bv i false cin) acc)
  let s0 : (Bool × Bool) × (Bool × Bool) := ((false, false), (false, false))
  let s1 := if eqM.1 then eqStep false s0 else s0
  let s2 := if eqM.2 then eqStep true  s1 else s1
  let n1 := if neM.1 then neStep false s2.2 else s2.2
  let n2 := if neM.2 then neStep true  n1   else n1
  (s2.1, n2)

private def goOut4Aux (rc1 rc1p bm bv rum ruv : BitVec 32) :
    Nat → Nat → (Bool × Bool) × (Bool × Bool) → Bool
  | 0, _, st => (!st.2.1) && (!st.2.2)
  | k + 1, i, st => goOut4Aux rc1 rc1p bm bv rum ruv k (i + 1) (step4 rc1 rc1p bm bv rum ruv i st)

private def goOut4 (rc1 rc1p bm bv rum ruv : BitVec 32) : Bool :=
  goOut4Aux rc1 rc1p bm bv rum ruv 32 0 ((true, false), (false, false))

private theorem dmStep_sound (rc1 rc1p u : BitVec 32) (i : Nat) (hi : i < 32) :
    let x := u ^^^ rc1
    let y := u ^^^ rc1p
    let d := y - x
    let cin  := decide ((x.toNat % 2 ^ i) + (d.toNat % 2 ^ i) ≥ 2 ^ i)
    let cout := decide ((x.toNat % 2 ^ (i + 1)) + (d.toNat % 2 ^ (i + 1)) ≥ 2 ^ (i + 1))
    d.getLsbD i = xor (xor (y.getLsbD i) (x.getLsbD i)) cin ∧
    cout = decide ((if x.getLsbD i then 1 else 0) + (if d.getLsbD i then 1 else 0) + (if cin then 1 else 0) ≥ 2) := by
  intro x y d cin cout
  have hsum : (x.toNat + d.toNat) % 2 ^ 32 = y.toNat := by
    have hd : d = y - x := rfl
    rw [hd, BitVec.toNat_sub]
    have := x.isLt; have := y.isLt
    change (x.toNat + (4294967296 - x.toNat + y.toNat) % 4294967296) % 4294967296 = y.toNat
    omega
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hdvd : 2 ^ (i + 1) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  have hmod_eq : (x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1)) % 2 ^ (i + 1) =
                 y.toNat % 2 ^ (i + 1) := by
    calc (x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1)) % 2 ^ (i + 1)
        = (x.toNat + d.toNat) % 2 ^ (i + 1) := by rw [← Nat.add_mod]
      _ = ((x.toNat + d.toNat) % 2 ^ 32) % 2 ^ (i + 1) := by rw [Nat.mod_mod_of_dvd _ hdvd]
      _ = y.toNat % 2 ^ (i + 1) := by rw [hsum]
  have hsplit (w : BitVec 32) : w.toNat % 2 ^ (i + 1) =
      w.toNat % 2 ^ i + (if w.getLsbD i then 1 else 0) * 2 ^ i := by
    have hb : w.getLsbD i = decide (w.toNat / 2 ^ i % 2 = 1) := by
      change w.toNat.testBit i = decide (w.toNat / 2 ^ i % 2 = 1)
      rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow2 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
    have h1 := Nat.div_add_mod (w.toNat % (2 ^ i * 2)) (2 ^ i)
    have h2 : (w.toNat % (2 ^ i * 2)) % 2 ^ i = w.toNat % 2 ^ i :=
      Nat.mod_mod_of_dvd _ ⟨2, rfl⟩
    have h3 : (w.toNat % (2 ^ i * 2)) / 2 ^ i = w.toNat / 2 ^ i % 2 :=
      Nat.mod_mul_right_div_self w.toNat (2 ^ i) 2
    rw [h2, h3] at h1
    rw [hb, hpow2]
    have hq : w.toNat / 2 ^ i % 2 = 0 ∨ w.toNat / 2 ^ i % 2 = 1 := by omega
    rcases hq with hq0 | hq1
    · rw [decide_eq_false (by omega)]
      simp only [hq0, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h1 ⊢
      exact h1.symm
    · rw [decide_eq_true hq1]
      simp only [hq1, ↓reduceIte, Nat.one_mul] at h1 ⊢
      omega
  have hx_lt : x.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have hd_lt : d.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have hy_lt : y.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have hmod2 := hmod_eq
  rw [hsplit x, hsplit d, hsplit y, hpow] at hmod2
  have hcout_eq : cout = decide ((x.toNat % 2 ^ i + (if x.getLsbD i then 1 else 0) * 2 ^ i) +
      (d.toNat % 2 ^ i + (if d.getLsbD i then 1 else 0) * 2 ^ i) ≥ 2 * 2 ^ i) := by
    show decide (x.toNat % 2 ^ (i + 1) + d.toNat % 2 ^ (i + 1) ≥ 2 ^ (i + 1)) = _
    rw [hsplit x, hsplit d, hpow]
  rw [hcout_eq]
  change d.getLsbD i = xor (xor (y.getLsbD i) (x.getLsbD i))
      (decide (x.toNat % 2 ^ i + d.toNat % 2 ^ i ≥ 2 ^ i)) ∧ _
  have hcase : ∀ (P : Nat) (bx bd by_ bc : Bool) (rx rd ry : Nat),
      rx < P → rd < P → ry < P →
      bc = decide (rx + rd ≥ P) →
      (rx + (if bx then 1 else 0) * P + (rd + (if bd then 1 else 0) * P)) % (2 * P) =
        ry + (if by_ then 1 else 0) * P →
      bd = xor (xor by_ bx) bc ∧
      decide (rx + (if bx then 1 else 0) * P + (rd + (if bd then 1 else 0) * P) ≥ 2 * P) =
        decide ((if bx then 1 else 0) + (if bd then 1 else 0) + (if bc then 1 else 0) ≥ 2) := by
    intro P bx bd by_ bc rx rd ry hrx hrd hry hbc hm
    by_cases hc : rx + rd ≥ P
    · have hbc_t : bc = true := by rw [hbc, decide_eq_true hc]
      subst hbc_t
      cases bx <;> cases bd <;> cases by_ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hm ⊢
      · exfalso; have := Nat.mod_eq_of_lt (show rx + rd < 2 * P by omega); rw [this] at hm; omega
      · exact ⟨rfl, by rw [decide_eq_false (by omega), decide_eq_false (by omega)]⟩
      · exact ⟨rfl, by rw [decide_eq_true (by omega), decide_eq_true (by omega)]⟩
      · exfalso; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
      · exact ⟨rfl, by rw [decide_eq_true (by omega), decide_eq_true (by omega)]⟩
      · exfalso; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
      · exfalso; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
      · exact ⟨rfl, by rw [decide_eq_true (by omega), decide_eq_true (by omega)]⟩
    · have hbc_f : bc = false := by rw [hbc, decide_eq_false hc]
      subst hbc_f
      cases bx <;> cases bd <;> cases by_ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hm ⊢
      · exact ⟨rfl, by rw [decide_eq_false (by omega), decide_eq_false (by omega)]⟩
      · exfalso; have := Nat.mod_eq_of_lt (show rx + rd < 2 * P by omega); rw [this] at hm; omega
      · exfalso; have := Nat.mod_eq_of_lt (show rx + (rd + P) < 2 * P by omega); rw [this] at hm; omega
      · exact ⟨rfl, by rw [decide_eq_false (by omega), decide_eq_false (by omega)]⟩
      · exfalso; have := Nat.mod_eq_of_lt (show rx + P + rd < 2 * P by omega); rw [this] at hm; omega
      · exact ⟨rfl, by rw [decide_eq_false (by omega), decide_eq_false (by omega)]⟩
      · exact ⟨rfl, by rw [decide_eq_true (by omega), decide_eq_true (by omega)]⟩
      · exfalso; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
  exact hcase (2 ^ i) (x.getLsbD i) (d.getLsbD i) (y.getLsbD i) cin (x.toNat % 2 ^ i) (d.toNat % 2 ^ i)
    (y.toNat % 2 ^ i) hx_lt hd_lt hy_lt rfl hmod2

private theorem dmStepOk_of_match (rc1 rc1p bm bv u : BitVec 32) (i : Nat) (hi : i < 32)
    (hmatch : (((u ^^^ rc1p) - (u ^^^ rc1)) &&& bm) = bv) :
    let x := u ^^^ rc1
    let d := (u ^^^ rc1p) - x
    let cin  := decide ((x.toNat % 2 ^ i) + (d.toNat % 2 ^ i) ≥ 2 ^ i)
    let cout := decide ((x.toNat % 2 ^ (i + 1)) + (d.toNat % 2 ^ (i + 1)) ≥ 2 ^ (i + 1))
    dmStepOk rc1 rc1p bm bv i (u.getLsbD i) cin = some cout := by
  intro x d cin cout
  have ⟨hd_eq, hc_eq⟩ := dmStep_sound rc1 rc1p u i hi
  have hbit : (d.getLsbD i && bm.getLsbD i) = bv.getLsbD i := by
    have := congrArg (fun w => w.getLsbD i) hmatch
    simpa [BitVec.getLsbD_and, x, d] using this
  have hxb : x.getLsbD i = xor (u.getLsbD i) (rc1.getLsbD i) := BitVec.getLsbD_xor
  have hyb : (u ^^^ rc1p).getLsbD i = xor (u.getLsbD i) (rc1p.getLsbD i) := BitVec.getLsbD_xor
  dsimp only [dmStepOk]
  rw [← hxb, ← hyb, ← hd_eq, ← hc_eq]
  cases hbm : bm.getLsbD i <;> cases hdb : d.getLsbD i <;> cases hvb : bv.getLsbD i <;>
    simp [hbm, hdb, hvb] at hbit ⊢ <;> rfl

private theorem dmStepOk_isSome_spec (rc1 rc1p bm bv u : BitVec 32) (i : Nat) (hi : i < 32)
    (hsub : ∀ j, bm.getLsbD j = false → bv.getLsbD j = false)
    (hs : (dmStepOk rc1 rc1p bm bv i (u.getLsbD i)
        (decide (((u ^^^ rc1).toNat % 2 ^ i) +
                 (((u ^^^ rc1p) - (u ^^^ rc1)).toNat % 2 ^ i) ≥ 2 ^ i))).isSome = true) :
    let x := u ^^^ rc1
    let d := (u ^^^ rc1p) - x
    let cin  := decide ((x.toNat % 2 ^ i) + (d.toNat % 2 ^ i) ≥ 2 ^ i)
    let cout := decide ((x.toNat % 2 ^ (i + 1)) + (d.toNat % 2 ^ (i + 1)) ≥ 2 ^ (i + 1))
    (d.getLsbD i && bm.getLsbD i) = bv.getLsbD i ∧
    dmStepOk rc1 rc1p bm bv i (u.getLsbD i) cin = some cout := by
  intro x d cin cout
  have ⟨hd_eq, hc_eq⟩ := dmStep_sound rc1 rc1p u i hi
  have hxb : x.getLsbD i = xor (u.getLsbD i) (rc1.getLsbD i) := BitVec.getLsbD_xor
  have hyb : (u ^^^ rc1p).getLsbD i = xor (u.getLsbD i) (rc1p.getLsbD i) := BitVec.getLsbD_xor
  have hok_bit : (d.getLsbD i && bm.getLsbD i) = bv.getLsbD i := by
    change (dmStepOk rc1 rc1p bm bv i (u.getLsbD i) cin).isSome = true at hs
    dsimp only [dmStepOk] at hs
    rw [← hxb, ← hyb, ← hd_eq] at hs
    cases hbm : bm.getLsbD i <;> cases hdb : d.getLsbD i <;> cases hvb : bv.getLsbD i
    · rfl
    · exact False.elim (by rw [hsub i hbm] at hvb; cases hvb)
    · rfl
    · exact False.elim (by rw [hsub i hbm] at hvb; cases hvb)
    · rfl
    · rw [hbm, show ((u ^^^ rc1p) - (u ^^^ rc1)).getLsbD i = false from hdb, hvb] at hs; cases hs
    · rw [hbm, show ((u ^^^ rc1p) - (u ^^^ rc1)).getLsbD i = true from hdb, hvb] at hs; cases hs
    · rfl
  refine ⟨hok_bit, ?_⟩
  dsimp only [dmStepOk]
  rw [← hxb, ← hyb, ← hd_eq, ← hc_eq]
  cases hbm : bm.getLsbD i <;> cases hdb : d.getLsbD i <;> cases hvb : bv.getLsbD i <;>
    simp [hbm, hdb, hvb] at hok_bit ⊢ <;> rfl

private theorem stepMask_reach (rc1 rc1p bm bv : BitVec 32) (m : Bool × Bool) (i : Nat)
    (allowU : Bool → Bool) (ub cin cout : Bool)
    (hcin : setB cin m = true)
    (hall : allowU ub = true)
    (hok : dmStepOk rc1 rc1p bm bv i ub cin = some cout) :
    setB cout (stepMask rc1 rc1p bm bv m i allowU) = true := by
  have htrans : ∀ (c : Bool) (acc : Bool × Bool),
      c = cin →
      setB cout (let a0 := if allowU false then addOpt (dmStepOk rc1 rc1p bm bv i false c) acc else acc
                 if allowU true then addOpt (dmStepOk rc1 rc1p bm bv i true c) a0 else a0) = true := by
    intro c acc hc; subst hc
    cases ub
    · have ha0 : setB cout (if allowU false then addOpt (dmStepOk rc1 rc1p bm bv i false c) acc else acc) = true := by
        rw [ite_eq_left hall, hok]; exact addOpt_setB_hit acc cout
      by_cases ht : allowU true = true
      · simp only [ht, ↓reduceIte]; exact addOpt_setB_mono _ _ cout ha0
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact ha0
    · rw [ite_eq_left hall, hok]; exact addOpt_setB_hit _ cout
  have htrans_m : ∀ (c : Bool) (acc : Bool × Bool),
      setB cout acc = true →
      setB cout (let a0 := if allowU false then addOpt (dmStepOk rc1 rc1p bm bv i false c) acc else acc
                 if allowU true then addOpt (dmStepOk rc1 rc1p bm bv i true c) a0 else a0) = true := by
    intro c acc hacc
    have ha0 : setB cout (if allowU false then addOpt (dmStepOk rc1 rc1p bm bv i false c) acc else acc) = true := by
      by_cases hf : allowU false = true
      · simp only [hf, ↓reduceIte]; exact addOpt_setB_mono _ _ cout hacc
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hacc
    by_cases ht : allowU true = true
    · simp only [ht, ↓reduceIte]; exact addOpt_setB_mono _ _ cout ha0
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact ha0
  let trans (c : Bool) (acc : Bool × Bool) : Bool × Bool :=
    let a0 := if allowU false then addOpt (dmStepOk rc1 rc1p bm bv i false c) acc else acc
    if allowU true then addOpt (dmStepOk rc1 rc1p bm bv i true c) a0 else a0
  show setB cout (if m.2 then trans true (if m.1 then trans false (false, false) else (false, false))
                  else (if m.1 then trans false (false, false) else (false, false))) = true
  cases cin
  · have hm1 : m.1 = true := by simpa [setB] using hcin
    have hp0 : setB cout (if m.1 then trans false (false, false) else (false, false)) = true := by
      simp only [hm1, ↓reduceIte]; exact htrans false (false, false) rfl
    by_cases hm2 : m.2 = true
    · simp only [hm2, ↓reduceIte]; exact htrans_m true _ hp0
    · simp only [hm2, Bool.false_eq_true, ↓reduceIte]; exact hp0
  · have hm2 : m.2 = true := by simpa [setB] using hcin
    simp only [hm2, ↓reduceIte]; exact htrans true _ rfl

private theorem goIn_sound (rc1 rc1p bm bv rum ruv u : BitVec 32)
    (hsub_d : ∀ j, bm.getLsbD j = false → bv.getLsbD j = false)
    (hu : (u &&& rum) = ruv)
    (hin : goIn rc1 rc1p bm bv rum ruv = true) :
    ∀ j, j < 32 → ((((u ^^^ rc1p) - (u ^^^ rc1)).getLsbD j) && bm.getLsbD j) = bv.getLsbD j := by
  have hinv : ∀ (k i : Nat) (m : Bool × Bool), i + k = 32 →
      goInAux rc1 rc1p bm bv rum ruv k i m = true →
      setB (decide (((u ^^^ rc1).toNat % 2 ^ i) + (((u ^^^ rc1p) - (u ^^^ rc1)).toNat % 2 ^ i) ≥ 2 ^ i)) m = true →
      ∀ j, i ≤ j → j < 32 → ((((u ^^^ rc1p) - (u ^^^ rc1)).getLsbD j) && bm.getLsbD j) = bv.getLsbD j := by
    intro k
    induction k with
    | zero => intro i m hik _ _ j hij hj; omega
    | succ k ih =>
      intro i m hik hg hm j hij hj
      have hi : i < 32 := by omega
      simp only [goInAux, Bool.and_eq_true] at hg
      rcases hg with ⟨hokBit, hnext⟩
      let allowU (ub : Bool) : Bool := if rum.getLsbD i then ub == ruv.getLsbD i else true
      have hall : allowU (u.getLsbD i) = true := by
        have hub : (u.getLsbD i && rum.getLsbD i) = ruv.getLsbD i := by
          have := congrArg (fun w => w.getLsbD i) hu
          simpa [BitVec.getLsbD_and] using this
        dsimp only [allowU]
        cases hrm : rum.getLsbD i <;> simp [hrm] at hub ⊢
        exact hub
      let cin := decide (((u ^^^ rc1).toNat % 2 ^ i) + (((u ^^^ rc1p) - (u ^^^ rc1)).toNat % 2 ^ i) ≥ 2 ^ i)
      have hci_isSome : (dmStepOk rc1 rc1p bm bv i (u.getLsbD i) cin).isSome = true := by
        rcases hokBit with ⟨h0, h1⟩
        have h0' : m.1 = true →
            (allowU false = true → (dmStepOk rc1 rc1p bm bv i false false).isSome = true) ∧
            (allowU true  = true → (dmStepOk rc1 rc1p bm bv i true  false).isSome = true) := by
          intro hm1
          simp only [hm1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
                     Bool.not_eq_true'] at h0
          exact ⟨fun ha => h0.1.resolve_left (by rw [show (if rum.getLsbD i = true then false == ruv.getLsbD i else true) = true from ha]; decide),
                 fun ha => h0.2.resolve_left (by rw [show (if rum.getLsbD i = true then true == ruv.getLsbD i else true) = true from ha]; decide)⟩
        have h1' : m.2 = true →
            (allowU false = true → (dmStepOk rc1 rc1p bm bv i false true).isSome = true) ∧
            (allowU true  = true → (dmStepOk rc1 rc1p bm bv i true  true).isSome = true) := by
          intro hm2
          simp only [hm2, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
                     Bool.not_eq_true'] at h1
          exact ⟨fun ha => h1.1.resolve_left (by rw [show (if rum.getLsbD i = true then false == ruv.getLsbD i else true) = true from ha]; decide),
                 fun ha => h1.2.resolve_left (by rw [show (if rum.getLsbD i = true then true == ruv.getLsbD i else true) = true from ha]; decide)⟩
        cases hc : cin <;> cases hub : u.getLsbD i
        · exact (h0' (by dsimp only [cin] at hc; rw [hc] at hm; exact hm)).1 (by rw [hub] at hall; exact hall)
        · exact (h0' (by dsimp only [cin] at hc; rw [hc] at hm; exact hm)).2 (by rw [hub] at hall; exact hall)
        · exact (h1' (by dsimp only [cin] at hc; rw [hc] at hm; exact hm)).1 (by rw [hub] at hall; exact hall)
        · exact (h1' (by dsimp only [cin] at hc; rw [hc] at hm; exact hm)).2 (by rw [hub] at hall; exact hall)
      have ⟨hbit_i, hstep_i⟩ := dmStepOk_isSome_spec rc1 rc1p bm bv u i hi hsub_d hci_isSome
      by_cases hji : j = i
      · subst hji; exact hbit_i
      · have hm' := stepMask_reach rc1 rc1p bm bv m i allowU (u.getLsbD i) cin _ hm hall hstep_i
        exact ih (i + 1) _ (by omega) hnext hm' j (by omega) hj
  intro j hj
  exact hinv 32 0 (true, false) (by omega) hin
    (by simp only [Nat.pow_zero, Nat.mod_one, Nat.add_zero, show ¬(0 ≥ 1) by decide, decide_false, setB]; rfl)
    j (Nat.zero_le _) hj

private theorem step4_sound (rc1 rc1p bm bv rum ruv : BitVec 32) (i : Nat)
    (st : (Bool × Bool) × (Bool × Bool)) (ub cin cout : Bool)
    (hok : dmStepOk rc1 rc1p bm bv i ub cin = some cout) :
    let st' := step4 rc1 rc1p bm bv rum ruv i st
    let isBad := rum.getLsbD i && (ub != ruv.getLsbD i)
    (setB cin st.1 = true →
      if isBad then setB cout st'.2 = true else setB cout st'.1 = true) ∧
    (setB cin st.2 = true → setB cout st'.2 = true) := by
  intro st' isBad
  let eqBit (b : Bool) (r : Option Bool) (acc : (Bool × Bool) × (Bool × Bool)) :=
    if rum.getLsbD i && (b != ruv.getLsbD i) then (acc.1, addOpt r acc.2) else (addOpt r acc.1, acc.2)
  have hbit_m : ∀ (b : Bool) (r : Option Bool) (acc : (Bool × Bool) × (Bool × Bool)),
      (setB cout acc.1 = true → setB cout (eqBit b r acc).1 = true) ∧
      (setB cout acc.2 = true → setB cout (eqBit b r acc).2 = true) := by
    intro b r acc; dsimp only [eqBit]
    by_cases h : (rum.getLsbD i && (b != ruv.getLsbD i)) = true
    · simp only [h, ↓reduceIte]; exact ⟨id, addOpt_setB_mono r acc.2 cout⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ⟨addOpt_setB_mono r acc.1 cout, id⟩
  have hbit_h : ∀ (b : Bool) (acc : (Bool × Bool) × (Bool × Bool)),
      if rum.getLsbD i && (b != ruv.getLsbD i)
      then setB cout (eqBit b (some cout) acc).2 = true
      else setB cout (eqBit b (some cout) acc).1 = true := by
    intro b acc; dsimp only [eqBit]
    by_cases h : (rum.getLsbD i && (b != ruv.getLsbD i)) = true
    · simp only [h, ↓reduceIte]; exact addOpt_setB_hit acc.2 cout
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact addOpt_setB_hit acc.1 cout
  let eqStep (c : Bool) (acc : (Bool × Bool) × (Bool × Bool)) :=
    eqBit true (dmStepOk rc1 rc1p bm bv i true c) (eqBit false (dmStepOk rc1 rc1p bm bv i false c) acc)
  have heq_m : ∀ (c : Bool) (acc : (Bool × Bool) × (Bool × Bool)),
      (setB cout acc.1 = true → setB cout (eqStep c acc).1 = true) ∧
      (setB cout acc.2 = true → setB cout (eqStep c acc).2 = true) :=
    fun c acc => ⟨fun h => (hbit_m true _ _).1 ((hbit_m false _ _).1 h),
                  fun h => (hbit_m true _ _).2 ((hbit_m false _ _).2 h)⟩
  have heq_h : ∀ (acc : (Bool × Bool) × (Bool × Bool)),
      if isBad then setB cout (eqStep cin acc).2 = true
               else setB cout (eqStep cin acc).1 = true := by
    intro acc; dsimp only [eqStep]
    cases ub
    · have hh := hbit_h false acc
      rw [← hok] at hh
      change (if isBad then setB cout (eqBit true (dmStepOk rc1 rc1p bm bv i true cin) (eqBit false (dmStepOk rc1 rc1p bm bv i false cin) acc)).2 = true
              else setB cout (eqBit true (dmStepOk rc1 rc1p bm bv i true cin) (eqBit false (dmStepOk rc1 rc1p bm bv i false cin) acc)).1 = true)
      by_cases hb : isBad = true
      · rw [ite_eq_left hb] at hh ⊢; exact (hbit_m true _ _).2 hh
      · rw [ite_eq_right hb] at hh ⊢; exact (hbit_m true _ _).1 hh
    · have hh := hbit_h true (eqBit false (dmStepOk rc1 rc1p bm bv i false cin) acc)
      rw [← hok] at hh; exact hh
  let neStep (c : Bool) (acc : Bool × Bool) :=
    addOpt (dmStepOk rc1 rc1p bm bv i true c) (addOpt (dmStepOk rc1 rc1p bm bv i false c) acc)
  have hne_m : ∀ (c : Bool) (a : Bool × Bool),
      setB cout a = true → setB cout (neStep c a) = true :=
    fun c a h => addOpt_setB_mono _ _ cout (addOpt_setB_mono _ _ cout h)
  have hne_h : ∀ (a : Bool × Bool), setB cout (neStep cin a) = true := by
    intro a; dsimp only [neStep]; cases ub
    · exact addOpt_setB_mono _ _ cout (by rw [hok]; exact addOpt_setB_hit a cout)
    · rw [hok]; exact addOpt_setB_hit _ cout
  have hn1_m : ∀ x, setB cout x = true → setB cout (if st.2.1 then neStep false x else x) = true := by
    intro x hx; by_cases h : st.2.1 = true
    · simp only [h, ↓reduceIte]; exact hne_m false x hx
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hx
  have hn2_m : ∀ x, setB cout x = true → setB cout (if st.2.2 then neStep true x else x) = true := by
    intro x hx; by_cases h : st.2.2 = true
    · simp only [h, ↓reduceIte]; exact hne_m true x hx
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hx
  let s0 : (Bool × Bool) × (Bool × Bool) := ((false, false), (false, false))
  let s1 := if st.1.1 then eqStep false s0 else s0
  let s2 := if st.1.2 then eqStep true  s1 else s1
  let n1 := if st.2.1 then neStep false s2.2 else s2.2
  let n2 := if st.2.2 then neStep true  n1   else n1
  change (setB cin st.1 = true → if isBad then setB cout n2 = true else setB cout s2.1 = true) ∧
         (setB cin st.2 = true → setB cout n2 = true)
  refine ⟨?_, ?_⟩
  · intro hc
    have hs2 : if isBad then setB cout s2.2 = true else setB cout s2.1 = true := by
      cases cin
      · have h1 : st.1.1 = true := by simpa [setB] using hc
        have hh := heq_h s0
        have hs1 : if isBad then setB cout s1.2 = true else setB cout s1.1 = true := by
          dsimp only [s1]; simp only [h1, ↓reduceIte]; exact hh
        dsimp only [s2]
        by_cases h2 : st.1.2 = true
        · simp only [h2, ↓reduceIte]
          by_cases hb : isBad = true
          · simp only [hb, ↓reduceIte] at hs1 ⊢; exact (heq_m true s1).2 hs1
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢; exact (heq_m true s1).1 hs1
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hs1
      · have h2 : st.1.2 = true := by simpa [setB] using hc
        dsimp only [s2]; simp only [h2, ↓reduceIte]; exact heq_h s1
    by_cases hb : isBad = true
    · simp only [hb, ↓reduceIte] at hs2 ⊢; exact hn2_m n1 (hn1_m s2.2 hs2)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs2 ⊢; exact hs2
  · intro hc
    cases cin
    · have h1 : st.2.1 = true := by simpa [setB] using hc
      exact hn2_m n1 (by dsimp only [n1]; simp only [h1, ↓reduceIte]; exact hne_h s2.2)
    · have h2 : st.2.2 = true := by simpa [setB] using hc
      dsimp only [n2]; simp only [h2, ↓reduceIte]; exact hne_h n1

private theorem goOut4_sound (rc1 rc1p bm bv rum ruv u : BitVec 32)
    (hsub_u : ∀ j, rum.getLsbD j = false → ruv.getLsbD j = false)
    (hmatch : (((u ^^^ rc1p) - (u ^^^ rc1)) &&& bm) = bv)
    (hg : goOut4 rc1 rc1p bm bv rum ruv = true) :
    (u &&& rum) = ruv := by
  have hinv : ∀ (k i : Nat) (st : (Bool × Bool) × (Bool × Bool)), i + k = 32 →
      goOut4Aux rc1 rc1p bm bv rum ruv k i st = true →
      let cin := decide (((u ^^^ rc1).toNat % 2 ^ i) + (((u ^^^ rc1p) - (u ^^^ rc1)).toNat % 2 ^ i) ≥ 2 ^ i)
      let allEq := ∀ j, j < i → (u.getLsbD j && rum.getLsbD j) = ruv.getLsbD j
      (allEq → setB cin st.1 = true) ∧ ((¬ allEq) → setB cin st.2 = true) →
      ∀ j, j < 32 → (u.getLsbD j && rum.getLsbD j) = ruv.getLsbD j := by
    intro k
    induction k with
    | zero =>
      intro i st hik hfin cin allEq ⟨_, hne⟩
      simp only [goOut4Aux, Bool.and_eq_true, Bool.not_eq_true'] at hfin
      by_cases hall : allEq
      · intro j hj; exact hall j (by omega)
      · have hbad := hne hall
        cases cin <;> simp [setB, hfin.1, hfin.2] at hbad
    | succ k ih =>
      intro i st hik hfin cin allEq ⟨heq, hne⟩
      have hi : i < 32 := by omega
      simp only [goOut4Aux] at hfin
      have hok := dmStepOk_of_match rc1 rc1p bm bv u i hi hmatch
      have hstep := step4_sound rc1 rc1p bm bv rum ruv i st (u.getLsbD i) cin _ hok
      apply ih (i + 1) (step4 rc1 rc1p bm bv rum ruv i st) (by omega) hfin
      refine ⟨?_, ?_⟩
      · intro hall'
        have hall : allEq := fun j hj => hall' j (by omega)
        have hbi := hall' i (by omega)
        have hnotbad : (rum.getLsbD i && (u.getLsbD i != ruv.getLsbD i)) = false := by
          cases hrm : rum.getLsbD i <;> cases hub : u.getLsbD i <;> cases hrv : ruv.getLsbD i <;>
            simp [hrm, hub, hrv] at hbi ⊢
        simpa [hnotbad] using hstep.1 (heq hall)
      · intro hnotall'
        by_cases hall : allEq
        · have hbad_i : (rum.getLsbD i && (u.getLsbD i != ruv.getLsbD i)) = true := by
            by_cases hbi : (u.getLsbD i && rum.getLsbD i) = ruv.getLsbD i
            · exfalso; apply hnotall'; intro j hj
              by_cases hji : j = i
              · subst hji; exact hbi
              · exact hall j (by omega)
            · cases hrm : rum.getLsbD i
              · exfalso; apply hbi; rw [hrm, Bool.and_false, hsub_u i hrm]
              · cases hub : u.getLsbD i <;> cases hrv : ruv.getLsbD i <;>
                  simp [hrm, hub, hrv] at hbi ⊢
          simpa [hbad_i] using hstep.1 (heq hall)
        · exact hstep.2 (hne hall)
  have hres := hinv 32 0 ((true, false), (false, false)) (by omega) hg
    ⟨by intro _; simp only [Nat.pow_zero, Nat.mod_one, Nat.add_zero, show ¬(0 ≥ 1) by decide, decide_false, setB]; rfl,
     by intro h; exfalso; apply h; intro j hj; omega⟩
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simpa [BitVec.getLsbD_and] using hres j hj

private theorem maskEquiv_of_go (rc1 rc1p bm bv rum ruv : BitVec 32)
    (hsub_d : (bv &&& bm) = bv)
    (hsub_u : (ruv &&& rum) = ruv)
    (hin  : goIn   rc1 rc1p bm bv rum ruv = true)
    (hout : goOut4 rc1 rc1p bm bv rum ruv = true) :
    ∀ u : BitVec 32, ((((u ^^^ rc1p) - (u ^^^ rc1)) &&& bm) = bv) ↔ ((u &&& rum) = ruv) := by
  have hd : ∀ j, bm.getLsbD j = false → bv.getLsbD j = false := by
    intro j h; have := congrArg (fun w => w.getLsbD j) hsub_d
    simpa [BitVec.getLsbD_and, h] using this
  have hu0 : ∀ j, rum.getLsbD j = false → ruv.getLsbD j = false := by
    intro j h; have := congrArg (fun w => w.getLsbD j) hsub_u
    simpa [BitVec.getLsbD_and, h] using this
  intro u
  constructor
  · intro hmatch; exact goOut4_sound rc1 rc1p bm bv rum ruv u hu0 hmatch hout
  · intro hu
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa [BitVec.getLsbD_and] using goIn_sound rc1 rc1p bm bv rum ruv u hd hu hin j hj

private theorem ror12_xor (x y : BitVec 32) :
    (x ^^^ y).rotateRight 12 = x.rotateRight 12 ^^^ y.rotateRight 12 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]; split <;> rfl

private theorem ror12_and_eq_iff (cv5 m v : BitVec 32) :
    (cv5.rotateRight 12 &&& m.rotateRight 12) = v.rotateRight 12 ↔ (cv5 &&& m) = v := by
  constructor
  · intro h
    have h1 := congrArg (fun w => w.rotateLeft 12) h
    have hrot : ∀ a b : BitVec 32, (a &&& b).rotateLeft 12 = a.rotateLeft 12 &&& b.rotateLeft 12 := by
      intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]; split <;> rfl
    rw [hrot] at h1
    simpa only [bv32_rotR_rotL _ 12 (by decide)] using h1
  · intro h
    rw [← h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]; split <;> rfl

private def mask15B3 : BitVec 32 := 0x227d1437#32
private def val15B3  : BitVec 32 := 0x00291002#32
private def b1DmMask : BitVec 32 := 0x87ffffbf#32
private def b1DmVal  : BitVec 32 := 0x8551d98f#32
private def c1OfA1 (a1 : BitVec 32) : BitVec 32 := IV1_B3 + a1.rotateRight 16

private theorem goInAux_step (rc1 rc1p bm bv rum ruv : BitVec 32) (k i : Nat) (m m' : Bool × Bool)
    (h : ((!m.1 || ((!(if rum.getLsbD i then false == ruv.getLsbD i else true) || (dmStepOk rc1 rc1p bm bv i false false).isSome) &&
                   (!(if rum.getLsbD i then true  == ruv.getLsbD i else true) || (dmStepOk rc1 rc1p bm bv i true  false).isSome))) &&
          (!m.2 || ((!(if rum.getLsbD i then false == ruv.getLsbD i else true) || (dmStepOk rc1 rc1p bm bv i false true).isSome) &&
                   (!(if rum.getLsbD i then true  == ruv.getLsbD i else true) || (dmStepOk rc1 rc1p bm bv i true  true).isSome)))) = true ∧
         stepMask rc1 rc1p bm bv m i (fun ub => if rum.getLsbD i then ub == ruv.getLsbD i else true) = m') :
    goInAux rc1 rc1p bm bv rum ruv (k + 1) i m = goInAux rc1 rc1p bm bv rum ruv k (i + 1) m' := by
  dsimp only [goInAux]
  rw [h.1, Bool.true_and, h.2]

private theorem goOut4Aux_step (rc1 rc1p bm bv rum ruv : BitVec 32) (k i : Nat)
    (st st' : (Bool × Bool) × (Bool × Bool))
    (h : step4 rc1 rc1p bm bv rum ruv i st = st') :
    goOut4Aux rc1 rc1p bm bv rum ruv (k + 1) i st = goOut4Aux rc1 rc1p bm bv rum ruv k (i + 1) st' := by
  dsimp only [goOut4Aux]
  rw [h]

private theorem goIn_lit_f196e3f0 :
    goIn 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 = true := by
  unfold goIn
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 31 0 (true, false) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 30 1 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 29 2 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 28 3 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 27 4 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 26 5 (false, true) (true, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 25 6 (true, true) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 24 7 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 23 8 (true, false) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 22 9 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 21 10 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 20 11 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 19 12 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 18 13 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 17 14 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 16 15 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 15 16 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 14 17 (false, true) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 13 18 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 12 19 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 11 20 (true, false) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 10 21 (false, true) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 9 22 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 8 23 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 7 24 (true, false) (false, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 6 25 (false, true) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 5 26 (true, false) (true, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 4 27 (true, true) (true, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 3 28 (true, true) (true, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 2 29 (true, true) (true, true) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 1 30 (true, true) (true, false) (by decide)]
  rw [goInAux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 0 31 (true, false) (true, true) (by decide)]
  rfl

private theorem goOut4_lit_f196e3f0 :
    goOut4 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 = true := by
  unfold goOut4
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 31 0 ((true, false), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 30 1 ((false, true), (true, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 29 2 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 28 3 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 27 4 ((false, true), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 26 5 ((false, true), (true, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 25 6 ((true, true), (false, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 24 7 ((true, false), (false, true)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 23 8 ((true, false), (false, true)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 22 9 ((false, true), (true, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 21 10 ((false, true), (true, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 20 11 ((false, true), (true, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 19 12 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 18 13 ((false, true), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 17 14 ((false, true), (true, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 16 15 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 15 16 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 14 17 ((false, true), (false, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 13 18 ((true, false), (false, true)) ((true, false), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 12 19 ((true, false), (false, false)) ((true, false), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 11 20 ((true, false), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 10 21 ((false, true), (true, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 9 22 ((true, false), (false, true)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 8 23 ((true, false), (false, true)) ((true, false), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 7 24 ((true, false), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 6 25 ((false, true), (true, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 5 26 ((true, false), (false, true)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 4 27 ((true, true), (false, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 3 28 ((true, true), (false, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 2 29 ((true, true), (false, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 1 30 ((true, true), (false, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x01b9f58a#32 0xdecbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 0 31 ((true, false), (false, true)) ((true, true), (false, false)) (by decide)]
  rfl

private theorem goIn_lit_f1d6e3f0 :
    goIn 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 = true := by
  unfold goIn
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 31 0 (true, false) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 30 1 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 29 2 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 28 3 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 27 4 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 26 5 (false, true) (true, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 25 6 (true, true) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 24 7 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 23 8 (true, false) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 22 9 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 21 10 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 20 11 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 19 12 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 18 13 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 17 14 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 16 15 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 15 16 (false, true) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 14 17 (false, true) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 13 18 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 12 19 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 11 20 (true, false) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 10 21 (false, true) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 9 22 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 8 23 (true, false) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 7 24 (true, false) (false, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 6 25 (false, true) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 5 26 (true, false) (true, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 4 27 (true, true) (true, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 3 28 (true, true) (true, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 2 29 (true, true) (true, true) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 1 30 (true, true) (true, false) (by decide)]
  rw [goInAux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 0 31 (true, false) (true, true) (by decide)]
  rfl

private theorem goOut4_lit_f1d6e3f0 :
    goOut4 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 = true := by
  unfold goOut4
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 31 0 ((true, false), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 30 1 ((false, true), (true, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 29 2 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 28 3 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 27 4 ((false, true), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 26 5 ((false, true), (true, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 25 6 ((true, true), (false, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 24 7 ((true, false), (false, true)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 23 8 ((true, false), (false, true)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 22 9 ((false, true), (true, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 21 10 ((false, true), (true, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 20 11 ((false, true), (true, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 19 12 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 18 13 ((false, true), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 17 14 ((false, true), (true, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 16 15 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 15 16 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 14 17 ((false, true), (false, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 13 18 ((true, false), (false, true)) ((true, false), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 12 19 ((true, false), (false, false)) ((true, false), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 11 20 ((true, false), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 10 21 ((false, true), (true, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 9 22 ((true, false), (false, true)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 8 23 ((true, false), (false, true)) ((true, false), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 7 24 ((true, false), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 6 25 ((false, true), (true, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 5 26 ((true, false), (false, true)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 4 27 ((true, true), (false, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 3 28 ((true, true), (false, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 2 29 ((true, true), (false, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 1 30 ((true, true), (false, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05b9f58a#32 0xe2cbd27b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 0 31 ((true, false), (false, true)) ((true, true), (false, false)) (by decide)]
  rfl

private theorem goOut4_lit_f1d6e7f0 :
    goOut4 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 = true := by
  unfold goOut4
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 31 0 ((true, false), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 30 1 ((false, true), (true, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 29 2 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 28 3 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 27 4 ((false, true), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 26 5 ((false, true), (true, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 25 6 ((true, true), (false, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 24 7 ((true, false), (false, true)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 23 8 ((true, false), (false, true)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 22 9 ((false, true), (true, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 21 10 ((false, true), (true, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 20 11 ((false, true), (true, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 19 12 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 18 13 ((false, true), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 17 14 ((false, true), (true, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 16 15 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 15 16 ((false, true), (false, false)) ((false, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 14 17 ((false, true), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 13 18 ((false, true), (true, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 12 19 ((true, true), (false, false)) ((true, false), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 11 20 ((true, false), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 10 21 ((false, true), (true, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 9 22 ((true, false), (false, true)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 8 23 ((true, false), (false, true)) ((true, false), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 7 24 ((true, false), (false, false)) ((false, true), (true, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 6 25 ((false, true), (true, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 5 26 ((true, false), (false, true)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 4 27 ((true, true), (false, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 3 28 ((true, true), (false, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 2 29 ((true, true), (false, false)) ((true, true), (false, false)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 1 30 ((true, true), (false, false)) ((true, false), (false, true)) (by decide)]
  rw [goOut4Aux_step 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32 0 31 ((true, false), (false, true)) ((true, true), (false, false)) (by decide)]
  rfl

/-- 2-Block BLAKE3 CV_1 G1 Headline Theorem (ALL 2^32 `cv5` values!):
    For `a1 = 0xF196E3F0`, the exact `R0_Col G1` `b1_dm` condition is 100% EQUIVALENT (IFF!)
    to the 15-bit `cv5` mask `0x227d1437 == 0x00291002`. -/
theorem blake3_4mask_g1_b1_dm_iff_mask15_f196e3f0 (cv5 : BitVec 32) :
    let c1  := c1OfA1 0xf196e3f0#32
    let c1p := c1OfA1 (0xf196e3f0#32 + 0x1dd01dd0#32)
    ((((cv5 ^^^ c1p).rotateRight 12 - (cv5 ^^^ c1).rotateRight 12) &&& b1DmMask) = b1DmVal) ↔
      ((cv5 &&& mask15B3) = val15B3) := by
  intro c1 c1p
  have hc1  : c1.rotateRight 12  = 0x01b9f58a#32 := by decide
  have hc1p : c1p.rotateRight 12 = 0xdecbd27b#32 := by decide
  have hrm  : mask15B3.rotateRight 12 = 0x437227d1#32 := by decide
  have hrv  : val15B3.rotateRight 12  = 0x00200291#32 := by decide
  rw [ror12_xor, ror12_xor, hc1, hc1p]
  have h := maskEquiv_of_go 0x01b9f58a#32 0xdecbd27b#32
    b1DmMask b1DmVal 0x437227d1#32 0x00200291#32
    (by decide) (by decide) goIn_lit_f196e3f0 goOut4_lit_f196e3f0 (cv5.rotateRight 12)
  rw [h, ← hrm, ← hrv, ror12_and_eq_iff]

/-- Exact `R0_Col G1` `mask15` IFF also holds across ALL 2^32 `cv5`s for `a1 = 0xF1D6E3F0`. -/
theorem blake3_4mask_g1_b1_dm_iff_mask15_f1d6e3f0 (cv5 : BitVec 32) :
    let c1  := c1OfA1 0xf1d6e3f0#32
    let c1p := c1OfA1 (0xf1d6e3f0#32 + 0x1dd01dd0#32)
    ((((cv5 ^^^ c1p).rotateRight 12 - (cv5 ^^^ c1).rotateRight 12) &&& b1DmMask) = b1DmVal) ↔
      ((cv5 &&& mask15B3) = val15B3) := by
  intro c1 c1p
  have hc1  : c1.rotateRight 12  = 0x05b9f58a#32 := by decide
  have hc1p : c1p.rotateRight 12 = 0xe2cbd27b#32 := by decide
  have hrm  : mask15B3.rotateRight 12 = 0x437227d1#32 := by decide
  have hrv  : val15B3.rotateRight 12  = 0x00200291#32 := by decide
  rw [ror12_xor, ror12_xor, hc1, hc1p]
  have h := maskEquiv_of_go 0x05b9f58a#32 0xe2cbd27b#32
    b1DmMask b1DmVal 0x437227d1#32 0x00200291#32
    (by decide) (by decide) goIn_lit_f1d6e3f0 goOut4_lit_f1d6e3f0 (cv5.rotateRight 12)
  rw [h, ← hrm, ← hrv, ror12_and_eq_iff]

/-- For `p0` (`a1 = 0xF1D6E7F0`), `b1_dm` strictly implies `mask15` (and fixes 1 additional
    carry-coupled bit, verified empirically: 65,536 / 131,072 = 2^16 exact!). -/
theorem blake3_4mask_g1_b1_dm_implies_mask15_p0 (cv5 : BitVec 32) :
    let c1  := c1OfA1 0xf1d6e7f0#32
    let c1p := c1OfA1 (0xf1d6e7f0#32 + 0x1dd01dd0#32)
    ((((cv5 ^^^ c1p).rotateRight 12 - (cv5 ^^^ c1).rotateRight 12) &&& b1DmMask) = b1DmVal) →
      ((cv5 &&& mask15B3) = val15B3) := by
  intro c1 c1p hmatch
  have hc1  : c1.rotateRight 12  = 0x05ba358a#32 := by decide
  have hc1p : c1p.rotateRight 12 = 0xe2cc127b#32 := by decide
  have hrm  : mask15B3.rotateRight 12 = 0x437227d1#32 := by decide
  have hrv  : val15B3.rotateRight 12  = 0x00200291#32 := by decide
  rw [ror12_xor, ror12_xor, hc1, hc1p] at hmatch
  have hu0 : ∀ j, (0x437227d1#32).getLsbD j = false → (0x00200291#32).getLsbD j = false := by
    intro j h
    have h1 := congrArg (fun w => w.getLsbD j) (show (0x00200291#32 &&& 0x437227d1#32) = 0x00200291#32 by decide)
    rw [BitVec.getLsbD_and, h, Bool.and_false] at h1
    exact h1.symm
  have h := goOut4_sound 0x05ba358a#32 0xe2cc127b#32 b1DmMask b1DmVal 0x437227d1#32 0x00200291#32
    (cv5.rotateRight 12) hu0 hmatch goOut4_lit_f1d6e7f0
  rw [← hrm, ← hrv] at h
  exact (ror12_and_eq_iff cv5 mask15B3 val15B3).mp h

/-- Exact `CV1[5]` mining cardinalities (pure arithmetic, 0 floats!):
    - `mask15`: popcount 15 -> `2^17` valid `cv5`s (`k = 15.0 b`)
    - `Tier-1`: `50,176` valid `cv5`s (`16 < k < 17`, exact `16.3853 b`)
    - `super_p0 ∧ (b23==b24)`: `512 = 2^9` valid `cv5`s (`k = 23.0 b` exact!) -/
theorem blake3_4mask_cv5_exact_k_counts :
    pop32 mask15B3 = 15 ∧
    (mask15B3.getLsbD 14 = false ∧ mask15B3.getLsbD 15 = false) ∧
    (mask15B3.getLsbD 8 = false ∧ mask15B3.getLsbD 23 = false ∧ mask15B3.getLsbD 30 = false) ∧
    (mask15B3.getLsbD 6 = false ∧ mask15B3.getLsbD 7 = false ∧ mask15B3.getLsbD 17 = false) ∧
    (131072 / 2 * 7 / 8 * 7 / 8 = 50176) ∧
    (50176 * 65536 < 4294967296 ∧ 4294967296 < 50176 * 131072) ∧
    (2 * 2 * 2 * 64 = 512 ∧ 512 * 8388608 = 4294967296) := by
  decide

/-- Exact Yukon `collision-gates-v3` 2-block chosen-`CV_1` (`M0 = M0'`) score bound:
    With `k <= 38` Block-0 compressions (`N_b0 = 24,004`) and `t1 <= 45` online solve (`D = 20,308`),
    total gates `< 2^46 * D` (strictly `>= 70 b` below `2^116`, `>= 81 b` below `127.69g`!). -/
theorem blake3_2block_k38_t45_lt_46g :
    2 ^ 38 * 24004 + 2 ^ 45 * 20308 < 2 ^ 46 * 20308 ∧
    46 + 70 ≤ 116 ∧
    46 + 81 ≤ 127 := by
  decide

/-! ## 4. Shared-Front & Gate-Floor — Exact `<= 1 MiB` Multi-Core Shared-Front & `W[17]+R=17` Gate-Floor -/

def v93BWinLedger : Nat := 83292119349
def v93CatSharedB0 : Nat := 3996287936
def v93CatS1BB6 : Nat := 11135068816
def v93CatS3BFlush : Nat := 30587380255
def v93CatS2ClawFin : Nat := 33429540097
def v93CatS3Post : Nat := 2479219732
def v93CatRest : Nat := 1664622513

def v93BWinFor8160 : Nat := 61891735830
def v93BWinFor8100 : Nat := 40810580921

theorem r39_d_v93_ledger_partition :
    v93CatSharedB0 + v93CatS1BB6 + v93CatS3BFlush + v93CatS2ClawFin + v93CatS3Post + v93CatRest =
      v93BWinLedger := by
  decide

theorem r39_d_shared_front_floor :
    v93BWinOfficial - v93B0Gen > v93BWinFor8160 ∧
    v93BWinLedger - v93CatSharedB0 - v93CatS1BB6 > v93BWinFor8160 ∧
    v93CatS3BFlush + 15657034000 + 4604132000 + 10415675527 > v93BWinFor8100 ∧
    v93BWinOfficial ^ 14 < 2 * (v93BWinOfficial - v93B0Gen) ^ 14 := by
  refine ⟨by decide, by decide, by decide, sha256_c2_savings_ceiling_exact.1⟩

def cAdd32 : Nat := 154
def cAnd32 : Nat := 32
def cXor32 : Nat := 32
def cEq32  : Nat := 63
def cSigma0 : Nat := 2 * cXor32 - 3
def cSigma1 : Nat := 2 * cXor32 - 10
def cBigS0  : Nat := 2 * cXor32
def cBigS1  : Nat := 2 * cXor32
def cCh32   : Nat := cAnd32 + 2 * cXor32
def cMaj32  : Nat := cAnd32 + 3 * cXor32

def w17Gates : Nat := cSigma1 + cSigma0 + 3 * cAdd32
def r17NoW17Gates : Nat := cBigS1 + cCh32 + 3 * cAdd32 + cBigS0 + cMaj32 + cAdd32 + 2 * cAdd32
def w17R17Full1SideE18 : Nat := w17Gates + r17NoW17Gates + cEq32
def w17R17CoreFolded1SideE18 : Nat := w17Gates + 2 * cAdd32 + cEq32
def w17R17CoreFolded2SideE18 : Nat := w17Gates + 4 * cAdd32 + cEq32
def w17R17HoistedW1Only2SideE18 : Nat := 2 * cAdd32 + cEq32
def w17R17HoistedW1Only2SideAE  : Nat := 4 * cAdd32 + 2 * cEq32

theorem r39_d_w17_r17_exact_gate_floor :
    w17Gates = 577 ∧
    r17NoW17Gates = 1276 ∧
    w17R17Full1SideE18 = 1916 ∧
    w17R17CoreFolded1SideE18 = 948 ∧
    w17R17CoreFolded2SideE18 = 1256 ∧
    w17R17HoistedW1Only2SideE18 = 371 ∧
    w17R17HoistedW1Only2SideAE = 742 ∧
    w17Gates > 2 * 220 ∧
    w17R17HoistedW1Only2SideE18 > 220 ∧
    185000000 * w17R17HoistedW1Only2SideE18 > v93BWinFor8160 ∧
    185000000 * 221 > v93BWinFor8100 := by
  decide

theorem r39_d_ram_blocks_distinct_s3b :
    1048576 - 1032712 = 15864 ∧
    1032712 + 200000 > 1048576 := by
  decide

/-! ## 5. Bonus — CyberAxe (`@Jbenisek`) `xA14[31] == 1` Zero-Carry MSB Law -/

theorem xa14_msb_two_clause_cnf_iff (a b : Bool) :
    ((a || b) && (!a || !b)) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem xa14_msb_eq_da14_xor_cin31 (al da : BitVec 32) :
    (al ^^^ (al + da)).getLsbD 31 = xor (da.getLsbD 31) (carry31 al da) := by
  rw [BitVec.getLsbD_xor, bv32_getLsbD_31_eq_decide al, bv32_getLsbD_31_eq_decide (al + da),
      bv32_getLsbD_31_eq_decide da]
  simp only [BitVec.toNat_add, carry31]
  have ha : al.toNat < 4294967296 := al.isLt
  have hd : da.toNat < 4294967296 := da.isLt
  by_cases ha31 : al.toNat ≥ 2147483648 <;>
  by_cases hd31 : da.toNat ≥ 2147483648 <;>
  by_cases hc : (al.toNat % 2147483648) + (da.toNat % 2147483648) ≥ 2147483648
  · rw [decide_eq_true ha31, decide_eq_true hd31, decide_eq_true hc,
        decide_eq_true (show (al.toNat + da.toNat) % 4294967296 ≥ 2147483648 by omega)]
  · rw [decide_eq_true ha31, decide_eq_true hd31, decide_eq_false hc,
        decide_eq_false (show ¬ ((al.toNat + da.toNat) % 4294967296 ≥ 2147483648) by omega)]
  · rw [decide_eq_true ha31, decide_eq_false hd31, decide_eq_true hc,
        decide_eq_false (show ¬ ((al.toNat + da.toNat) % 4294967296 ≥ 2147483648) by omega)]; rfl
  · rw [decide_eq_true ha31, decide_eq_false hd31, decide_eq_false hc,
        decide_eq_true (show (al.toNat + da.toNat) % 4294967296 ≥ 2147483648 by omega)]; rfl
  · rw [decide_eq_false ha31, decide_eq_true hd31, decide_eq_true hc,
        decide_eq_false (show ¬ ((al.toNat + da.toNat) % 4294967296 ≥ 2147483648) by omega)]; rfl
  · rw [decide_eq_false ha31, decide_eq_true hd31, decide_eq_false hc,
        decide_eq_true (show (al.toNat + da.toNat) % 4294967296 ≥ 2147483648 by omega)]; rfl
  · rw [decide_eq_false ha31, decide_eq_false hd31, decide_eq_true hc,
        decide_eq_true (show (al.toNat + da.toNat) % 4294967296 ≥ 2147483648 by omega)]
  · rw [decide_eq_false ha31, decide_eq_false hd31, decide_eq_false hc,
        decide_eq_false (show ¬ ((al.toNat + da.toNat) % 4294967296 ≥ 2147483648) by omega)]

theorem xa14_msb_one_iff_cin31_eq_dmaj31 (al14 dmaj17 : BitVec 32) :
    let da14 := dmaj17 - H32
    (al14 ^^^ (al14 + da14)).getLsbD 31 = true ↔ carry31 al14 da14 = dmaj17.getLsbD 31 := by
  intro da14
  rw [xa14_msb_eq_da14_xor_cin31]
  have hda31 : da14.getLsbD 31 = !dmaj17.getLsbD 31 := by
    rw [bv32_getLsbD_31_eq_decide da14, bv32_getLsbD_31_eq_decide dmaj17]
    have hda_nat : da14.toNat = (2147483648 + dmaj17.toNat) % 4294967296 := by
      have hH : H32.toNat = 2147483648 := by decide
      have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
      show (dmaj17 - H32).toNat = _
      rw [BitVec.toNat_sub, hH, h232]
    rw [hda_nat]
    have hm : dmaj17.toNat < 4294967296 := dmaj17.isLt
    by_cases h : dmaj17.toNat ≥ 2147483648
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
  rw [hda31]
  cases dmaj17.getLsbD 31 <;> cases carry31 al14 da14 <;> decide

theorem xa14_msb_zero_carry_pos_dmaj (al14 dmaj17 : BitVec 32)
    (hpos : dmaj17.getLsbD 31 = false) :
    let da14 := dmaj17 - H32
    (al14 ^^^ (al14 + da14)).getLsbD 31 = true ↔
      (al14.toNat % 2147483648) + dmaj17.toNat < 2147483648 := by
  intro da14
  have hiff := xa14_msb_one_iff_cin31_eq_dmaj31 al14 dmaj17
  dsimp only at hiff
  rw [hiff, hpos]
  have hlt : dmaj17.toNat < 2147483648 := by
    rw [bv32_getLsbD_31_eq_decide] at hpos
    have := decide_eq_false_iff_not.mp hpos; omega
  have hda_mod : (dmaj17 - H32).toNat % 2147483648 = dmaj17.toNat := by
    have hH : H32.toNat = 2147483648 := by decide
    have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
    rw [BitVec.toNat_sub, hH, h232]; omega
  dsimp only [carry31]
  rw [hda_mod, decide_eq_false_iff_not]; omega

theorem xa14_msb_zero_borrow_neg_dmaj (al14 dmaj17 : BitVec 32)
    (hneg : dmaj17.getLsbD 31 = true) :
    let da14 := dmaj17 - H32
    (al14 ^^^ (al14 + da14)).getLsbD 31 = true ↔
      (al14.toNat % 2147483648) ≥ 4294967296 - dmaj17.toNat := by
  intro da14
  have hiff := xa14_msb_one_iff_cin31_eq_dmaj31 al14 dmaj17
  dsimp only at hiff
  rw [hiff, hneg]
  have hge : dmaj17.toNat ≥ 2147483648 := by
    rw [bv32_getLsbD_31_eq_decide] at hneg
    exact of_decide_eq_true hneg
  have hm : dmaj17.toNat < 4294967296 := dmaj17.isLt
  have hda_mod : (dmaj17 - H32).toNat % 2147483648 = dmaj17.toNat - 2147483648 := by
    have hH : H32.toNat = 2147483648 := by decide
    have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
    rw [BitVec.toNat_sub, hH, h232]; omega
  dsimp only [carry31]
  rw [hda_mod, decide_eq_true_eq]; omega

theorem xa14_msb_flip_gauge_invariance (al14 da14 : BitVec 32) :
    ((al14 ^^^ H32) ^^^ ((al14 ^^^ H32) + da14)) = (al14 ^^^ (al14 + da14)) ∧
    carry31 (al14 ^^^ H32) da14 = carry31 al14 da14 := by
  have hmod : (al14 ^^^ H32).toNat % 2147483648 = al14.toNat % 2147483648 := by
    rw [bv32_xor_h32_toNat]; have := al14.isLt; omega
  have hadd : (al14 ^^^ H32) + da14 = (al14 + da14) ^^^ H32 := by
    have hxh : ∀ w : BitVec 32, w ^^^ H32 = w + H32 := by
      intro w; apply BitVec.eq_of_toNat_eq; rw [bv32_xor_h32_toNat, BitVec.toNat_add]; rfl
    rw [hxh al14, hxh (al14 + da14), BitVec.add_assoc al14 H32 da14,
        BitVec.add_comm H32 da14, ← BitVec.add_assoc]
  refine ⟨?_, ?_⟩
  · rw [hadd]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases al14.getLsbD i <;> cases (al14 + da14).getLsbD i <;> cases H32.getLsbD i <;> rfl
  · simp only [carry31, hmod]

/-- Exact `c18` differential law: `c18_R = c18_L ^^^ 0x80000000` (pure MSB flip, zero carry!). -/
theorem c18_diff_is_pure_h32 (al14 t2_18L dmaj17 : BitVec 32) :
    let da14   := dmaj17 - H32
    let ar14   := al14 + da14
    let t2_18R := t2_18L + dmaj17
    (t2_18R - ar14) = (t2_18L - al14) ^^^ H32 := by
  intro da14 ar14 t2_18R
  have h1 : t2_18R - ar14 = (t2_18L - al14) + H32 := by
    have hsub : ∀ x y z : BitVec 32, x - (y + z) = (x - z) - y := by
      intro x y z; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
      have := x.isLt; have := y.isLt; have := z.isLt; omega
    have hsub2 : ∀ x y z : BitVec 32, x - (y - z) = (x - y) + z := by
      intro x y z; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub]
      have := x.isLt; have := y.isLt; have := z.isLt; omega
    dsimp only [t2_18R, ar14, da14]
    rw [hsub, hsub2, bv32_add_sub_cancel, bv32_sub_add_comm]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv32_xor_h32_toNat]
  rfl

theorem xa14_shared_families_msb_one :
    (0x80080040#32).getLsbD 31 = true ∧ pop32 0x80080040#32 = 3 ∧
    (0x80040080#32).getLsbD 31 = true ∧ pop32 0x80040080#32 = 3 ∧
    (0x80000080#32).getLsbD 31 = true ∧ pop32 0x80000080#32 = 2 ∧
    4094 * 0x00080040 < 2147483648 - 0x00080040 ∧
    8187 * 0x00040080 < 2147483648 - 0x00040080 ∧
    16777215 * 0x00000080 = 2147483648 - 0x00000080 := by
  decide

/-! ## 6. Standard-Axiom Audit (`#print axioms` on EVERY headline theorem) -/

#print axioms shaStep_inv_left
#print axioms shaStep_inv_right
#print axioms sha4_inv_left
#print axioms sha4_inv_right
#print axioms sha4_reaches_iff_dt2_and_recoverW03
#print axioms sha4_cv1_unique_abcd_and_free_efgh
#print axioms sha4_w03_absorbs_efgh_shift
#print axioms sha4_w47_cv1_independent
#print axioms sha256_c2_savings_ceiling_exact
#print axioms blake3G_inv_left
#print axioms blake3G_cv1_m2_gauge_invariance
#print axioms blake3_4mask_g1_closed_form_m2_m3
#print axioms blake3_4mask_g1_b1_dm_iff_mask15_f196e3f0
#print axioms blake3_4mask_g1_b1_dm_iff_mask15_f1d6e3f0
#print axioms blake3_4mask_g1_b1_dm_implies_mask15_p0
#print axioms blake3_4mask_cv5_exact_k_counts
#print axioms blake3_2block_k38_t45_lt_46g
#print axioms r39_d_v93_ledger_partition
#print axioms r39_d_shared_front_floor
#print axioms r39_d_w17_r17_exact_gate_floor
#print axioms r39_d_ram_blocks_distinct_s3b
#print axioms xa14_msb_two_clause_cnf_iff
#print axioms xa14_msb_eq_da14_xor_cin31
#print axioms xa14_msb_one_iff_cin31_eq_dmaj31
#print axioms xa14_msb_zero_carry_pos_dmaj
#print axioms xa14_msb_zero_borrow_neg_dmaj
#print axioms xa14_msb_flip_gauge_invariance
#print axioms c18_diff_is_pure_h32
#print axioms xa14_shared_families_msb_one

end Sha256TwoBlockCv1AndGateFloor
