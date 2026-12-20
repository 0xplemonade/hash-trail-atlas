/-
  Sha256Sub82ObstructionsAndRepairsProofs.lean

  Adversarial Obstructions and Verified Algebraic Repairs for the
  E8-SUPER #2 (v9.1b, 82.5276g) F0-Twin Expansion and hw(xE9) < 10 Claims.

  Pure-kernel Lean 4 module: single closed namespace, zero sorry/admit/
  bv_decide/native_decide/custom declarations. All theorems verified strictly
  within standard axioms {propext, Classical.choice, Quot.sound}.

  Attribution:
    - Dariia Porechna (@dariolina), valid Yukon submission
      ef0e26f8-c821-488c-9326-8eaf0b223028 (SHA-256 Double-Claw / < 2^80 line)
    - Lamb (@lamb356), CH18-V5 and |S17*| observations
    - CyberAxe (@Jbenisek), second Yukon pricer calibration (8d692357)
    - Devon Jonte, BLAKE3 / hash-trail research
    - Li et al. (ePrint 2026/1120)
-/

namespace Sha256Sub82ObstructionsAndRepairsProofs

-- ============================================================================
-- Section 1: Pure-Kernel 32-Bit Word and SHA-256 Round Helpers
-- ============================================================================

def M32 : Nat := 4294967296

def add32 (a b : Nat) : Nat := (a + b) % M32
def sub32 (a b : Nat) : Nat := (a % M32 + M32 - b % M32) % M32

def rotr32 (x n : Nat) : Nat :=
  (((x % M32) >>> n) ||| (((x % M32) <<< (32 - n)) % M32)) % M32

def S1_32 (x : Nat) : Nat :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (x y z : Nat) : Nat :=
  ((x % M32) &&& (y % M32)) ^^^ (((M32 - 1) - x % M32) &&& (z % M32))

def bitAt (x i : Nat) : Nat := (x >>> i) &&& 1

def popAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x &&& 1) + popAux k (x >>> 1)

def pop32 (x : Nat) : Nat := popAux 32 x

def carryAt (a b i : Nat) : Nat :=
  (a % 2 ^ i + b % 2 ^ i) / 2 ^ i

abbrev step10Eq (e9l e9r e8l e8r e7 dw10 de10 : Nat) : Prop :=
  add32 (add32 (sub32 (S1_32 e9r) (S1_32 e9l))
               (sub32 (ch32 e9r e8r e7) (ch32 e9l e8l e7))) dw10 = de10 % M32

abbrev step11Eq (e10l e10r e9l e9r e8l e8r dw11 de11 : Nat) : Prop :=
  add32 (add32 (sub32 (S1_32 e10r) (S1_32 e10l))
               (sub32 (ch32 e10r e9r e8r) (ch32 e10l e9l e8l))) dw11 = de11 % M32

-- Compatibility of additive difference d = (b - a) mod 2^32 with XOR mask x = a ^^^ b
def compatAux (d x : Nat) : Nat → Nat → Nat → Bool
  | 0, _, st => st != 0
  | n + 1, i, st =>
    let di := bitAt d i
    let xi := bitAt x i
    let n0 := if (st &&& 1) != 0 && (di ^^^ 0) == xi then (if xi == 0 then 1 <<< di else 3) else 0
    let n1 := if (st &&& 2) != 0 && (di ^^^ 1) == xi then (if xi == 0 then 1 <<< di else 3) else 0
    compatAux d x n (i + 1) (n0 ||| n1)

def compatAddXor (d x : Nat) : Bool := compatAux d x 32 0 1

-- ============================================================================
-- Section 2: Part A — F0-Twin Expansion Obstructions, Support & Repairs
-- ============================================================================

private def gB0    : Nat :=  4531228271
private def gS1    : Nat :=  9787482274
private def gFl01  : Nat := 21242785760
private def gTwin  : Nat := 44369009116
private def gHit   : Nat :=  1834461378
private def bWin91 : Nat := 81764966799

private def H_tw0 : Nat :=  87042945024
private def H_tw1 : Nat :=  87256596480
private def H_tw2 : Nat := 119148429312
private def H_tw3 : Nat := 121460314368
private def H_tw4 : Nat :=  88916736000
private def H_tw5 : Nat :=  88663795008
private def H_six : Nat := 592488816192

private def bShared (T Yn : Nat) : Nat :=
  gB0 + gS1 + gFl01 + (gTwin * T) / 6 + (gHit * Yn) / 1000000

private def bSepFl01 (T Yn : Nat) : Nat :=
  gB0 + gS1 + ((gFl01 + gTwin) * T) / 6 + (gHit * Yn) / 1000000

private def bSepS1 (T Yn k : Nat) : Nat :=
  gB0 + (gS1 + gFl01) * k + (gTwin * T) / 6 + (gHit * Yn) / 1000000

theorem v91b_bwin_exact_partition :
    gB0 + gS1 + gFl01 + gTwin + gHit = bWin91 ∧
    5 * (gB0 + gS1) < bWin91 ∧
    4 * (gFl01 + gTwin) > 3 * bWin91 := by
  unfold gB0 gS1 gFl01 gTwin gHit bWin91
  omega

theorem v91b_twin_expansion_cost_wall :
    (∀ p ∈ [(6, 1055536), (8, 1372547), (12, 1981499), (16, 2544827),
            (24, 3576647), (32, 4566414), (48, 6448442), (64, 8135829),
            (96, 11304068), (128, 14268309), (192, 19612848), (256, 24528802)],
      4 * (bShared p.1 p.2 * 1000000) > 3 * (bWin91 * p.2)) ∧
    (∀ p ∈ [(48, 6448442), (64, 8135829), (96, 11304068),
            (128, 14268309), (192, 19612848), (256, 24528802)],
      bSepFl01 p.1 p.2 * 1000000 > bWin91 * p.2) ∧
    25 * (bSepFl01 24 3576647 * 1000000) > 24 * (bWin91 * 3576647) ∧
    (∀ q ∈ [(8, 1372547, 2), (16, 2544827, 3), (24, 3576647, 4), (32, 4566414, 6),
            (48, 6448442, 8), (64, 8135829, 11), (96, 11304068, 16),
            (128, 14268309, 22), (192, 19612848, 32), (256, 24528802, 43)],
      bSepS1 q.1 q.2.1 q.2.2 * 1000000 > bWin91 * q.2.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      (dsimp only; unfold bShared gB0 gS1 gFl01 gTwin gHit bWin91; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      (dsimp only; unfold bSepFl01 gB0 gS1 gFl01 gTwin gHit bWin91; omega)
  · unfold bSepFl01 gB0 gS1 gFl01 gTwin gHit bWin91; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      (dsimp only; unfold bSepS1 gB0 gS1 gFl01 gTwin gHit bWin91; omega)

theorem v91b_elf_second_s1_circuit_exceeds_1mib :
    let elfLimit := 1048576
    let v91bBytes := 979477
    let engineText := 781093
    elfLimit - v91bBytes = 69099 ∧
    v91bBytes + 70000 > elfLimit ∧
    10 * (elfLimit - v91bBytes) < engineText := by
  omega

theorem d1_top6_swap_breaks_single_s1_mod64 :
    0x361e33a9 % 64 = 0x29 ∧
    0x361db3a9 % 64 = 0x29 ∧
    0x351e33a9 % 64 = 0x29 ∧
    0x351db3a9 % 64 = 0x29 ∧
    0x361e3399 % 64 = 0x19 ∧
    0x361db399 % 64 = 0x19 ∧
    0x361e3399 % 64 ≠ 0x361e33a9 % 64 ∧
    bSepS1 6 1055536 2 * 1000000 > bWin91 * 1055536 := by
  unfold bSepS1 gB0 gS1 gFl01 gTwin gHit bWin91
  omega

theorem f0_support_and_neff_exact_bounds :
    let supT1 := 1536; let supC1 := 1536; let supC2 := 768; let supC0 := 768
    let supTot := supT1 + supC1 + supC2 + supC0
    let massSup := supT1 * 75 + supC1 * 43 + supC2 * 34 + supC0 * 34
    let massFam := 8192 * (75 + 43 + 34 + 34)
    let sumS := 10548733248
    let sumS2 := 95147114972605440
    let sumWS := 592488816192
    let sumWS2 := 378038268746323082240
    let sumST1 := 4732219008
    let sumS2T1 := 54063230187950080
    supTot = 4608 ∧
    1152 + 1440 + 2016 = supTot ∧
    64 * supTot = 9 * 32768 ∧
    massSup = 233472 ∧
    massFam = 1523712 ∧
    124 * massSup = 19 * massFam ∧
    sumS * sumS < 1170 * sumS2 ∧
    sumS * sumS > 1169 * sumS2 ∧
    sumWS = H_six ∧
    sumWS * sumWS < 929 * sumWS2 ∧
    sumWS * sumWS > 928 * sumWS2 ∧
    sumST1 * sumST1 < 415 * sumS2T1 ∧
    sumST1 * sumST1 > 414 * sumS2T1 ∧
    16 * supT1 = 3 * 8192 := by
  unfold H_six
  omega

theorem inherited_f0_stencil_optimal_and_single_s1_repairs :
    let hSix := H_tw0 + H_tw1 + H_tw2 + H_tw3 + H_tw4 + H_tw5
    let hShift75d := 525575336064
    let hShift751 := 474925458048
    let hRep6_b23 := 94751772672 + 96596139456 + H_tw0 + H_tw5 + H_tw2 + H_tw3
    let hRep8 := hSix + 94751772672 + 96596139456
    hSix = H_six ∧
    hShift75d < hSix ∧
    hShift751 < hSix ∧
    hRep6_b23 = 607663395840 ∧
    hRep6_b23 > hSix ∧
    (0x351db3a9 % 4096 = 0x3a9 ∧ 0x351e33a9 % 4096 = 0x3a9 ∧
     0x359db3a9 % 4096 = 0x3a9 ∧ 0x359e33a9 % 4096 = 0x3a9 ∧
     0x361db3a9 % 4096 = 0x3a9 ∧ 0x361e33a9 % 4096 = 0x3a9) ∧
    (0x351db3a9 % 64 = 0x29 ∧ 0x351e33a9 % 64 = 0x29 ∧
     0x359db3a9 % 64 = 0x29 ∧ 0x359e33a9 % 64 = 0x29 ∧
     0x35ddb3a9 % 64 = 0x29 ∧ 0x35de33a9 % 64 = 0x29 ∧
     0x361db3a9 % 64 = 0x29 ∧ 0x361e33a9 % 64 = 0x29) ∧
    hRep8 = 783836728320 ∧
    100 * hRep8 > 132 * hSix ∧
    10 * (bShared 8 1322956 * 1000000) < 9 * (bWin91 * 1322956) ∧
    100 * (bSepFl01 8 1322956 * 1000000) < 97 * (bWin91 * 1322956) ∧
    100 * (bShared 8 1322956 * 1000000) > 89 * (bWin91 * 1322956) := by
  unfold H_tw0 H_tw1 H_tw2 H_tw3 H_tw4 H_tw5 H_six bShared bSepFl01 gB0 gS1 gFl01 gTwin gHit bWin91
  omega

-- ============================================================================
-- Section 3: Part B — Universal Carry-Chain Soundness Theorems
-- ============================================================================

private theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private theorem bitAt_eq_mod_div (x i : Nat) : bitAt x i = (x / 2 ^ i) % 2 := by
  unfold bitAt
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private theorem add_mod_sub_cancel (a b : Nat) (ha : a < M32) :
    (a + (b % M32 + M32 - a) % M32) % M32 = b % M32 := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : a + (b % M32 + M32 - a) = b % M32 + M32 := by omega
  rw [h, Nat.add_mod_right, Nat.mod_mod]

private theorem mod_add_sub_cancel (a b : Nat) :
    ((a + b) % M32 + M32 - b % M32) % M32 = a % M32 := by
  generalize ham : a % M32 = am
  generalize hbm : b % M32 = bm
  have ha : am < M32 := ham ▸ Nat.mod_lt _ (by decide)
  have hb : bm < M32 := hbm ▸ Nat.mod_lt _ (by decide)
  rw [Nat.add_mod a b M32, ham, hbm]
  by_cases hlt : am + bm < M32
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : am + bm + M32 - bm = am + M32 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hlt2 : am + bm - M32 < M32 := by omega
    have hm : (am + bm) % M32 = am + bm - M32 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
    rw [hm]
    have h2 : am + bm - M32 + M32 - bm = am := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private theorem mod_pow_succ (x i : Nat) :
    x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * bitAt x i := by
  rw [bitAt_eq_mod_div, Nat.pow_succ]
  generalize hp_eq : 2 ^ i = p
  generalize hq_eq : x / p = q
  generalize hr_eq : x % p = r
  have hp : 0 < p := hp_eq ▸ two_pow_pos i
  have h1 : x = p * q + r := by rw [← hq_eq, ← hr_eq]; exact (Nat.div_add_mod x p).symm
  have h2 : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  have hlt : r < p := hr_eq ▸ Nat.mod_lt x hp
  have hm : q % 2 < 2 := Nat.mod_lt q (by decide)
  have h4 : p * q = p * 2 * (q / 2) + p * (q % 2) := by
    rw [Nat.mul_assoc, ← Nat.mul_add]
    exact congrArg (p * ·) h2
  have h5 : r + p * (q % 2) < p * 2 := by
    rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with h0 | h0 <;> simp [h0] <;> omega
  have h6 : x = (r + p * (q % 2)) + (p * 2) * (q / 2) := by
    rw [h1, h4]; omega
  rw [h6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5]

private theorem bitAt_add_and_carry (a b i : Nat) :
    bitAt (a + b) i = (bitAt a i + bitAt b i + carryAt a b i) % 2 ∧
    carryAt a b (i + 1) = (bitAt a i + bitAt b i + carryAt a b i) / 2 := by
  generalize hp_eq : 2 ^ i = p
  have hp : 0 < p := hp_eq ▸ two_pow_pos i
  have hA : a % 2 ^ (i + 1) = a % p + p * bitAt a i := by rw [← hp_eq]; exact mod_pow_succ a i
  have hB : b % 2 ^ (i + 1) = b % p + p * bitAt b i := by rw [← hp_eq]; exact mod_pow_succ b i
  generalize hc_eq : carryAt a b i = c
  generalize hs_eq : (a % p + b % p) % p = s
  have hS : a % p + b % p = p * c + s := by
    have hc' : (a % p + b % p) / p = c := by rw [← hc_eq, ← hp_eq]; rfl
    rw [← hc', ← hs_eq]; exact (Nat.div_add_mod (a % p + b % p) p).symm
  have hs : s < p := hs_eq ▸ Nat.mod_lt _ hp
  generalize hq_eq : bitAt a i + bitAt b i + c = q
  have hSumEq : a % 2 ^ (i + 1) + b % 2 ^ (i + 1) = p * q + s := by
    rw [hA, hB]
    have hstep1 : a % p + p * bitAt a i + (b % p + p * bitAt b i) =
        (a % p + b % p) + p * (bitAt a i + bitAt b i) := by
      rw [Nat.mul_add]; omega
    rw [hstep1, hS]
    have hstep2 : p * c + s + p * (bitAt a i + bitAt b i) =
        p * (bitAt a i + bitAt b i + c) + s := by
      have hm1 : p * (bitAt a i + bitAt b i + c) = p * (bitAt a i + bitAt b i) + p * c :=
        Nat.mul_add p (bitAt a i + bitAt b i) c
      omega
    rw [hq_eq] at hstep2
    exact hstep2
  have hCarry : carryAt a b (i + 1) = q / 2 := by
    unfold carryAt
    rw [hSumEq, Nat.pow_succ, hp_eq]
    have hdiv : (p * q + s) / p = q := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hs, Nat.zero_add]
    rw [← Nat.div_div_eq_div_mul, hdiv]
  have hBit : bitAt (a + b) i = q % 2 := by
    rw [bitAt_eq_mod_div, hp_eq]
    have hm1 : (a + b) % 2 ^ (i + 1) = (a % 2 ^ (i + 1) + b % 2 ^ (i + 1)) % 2 ^ (i + 1) :=
      Nat.add_mod a b (2 ^ (i + 1))
    have hdiv1 : (a + b) / p % 2 = (a + b) % 2 ^ (i + 1) / p := by
      rw [Nat.pow_succ, hp_eq, Nat.mod_mul_right_div_self]
    rw [hdiv1, hm1, hSumEq, Nat.pow_succ, hp_eq]
    have hdecomp : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
    have hre : p * q + s = (p * (q % 2) + s) + (p * 2) * (q / 2) := by
      have hpq : p * q = p * 2 * (q / 2) + p * (q % 2) := by
        rw [Nat.mul_assoc, ← Nat.mul_add]; exact congrArg (p * ·) hdecomp
      rw [hpq]; omega
    have hlt2 : p * (q % 2) + s < p * 2 := by
      have hm2 : q % 2 < 2 := Nat.mod_lt q (by decide)
      rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with h0 | h0 <;> simp [h0] <;> omega
    rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2,
        Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hs, Nat.zero_add]
  exact ⟨hBit, hCarry⟩

private theorem carryAt_zero (a b : Nat) : carryAt a b 0 = 0 := by
  unfold carryAt; simp [Nat.mod_one]

private theorem carryAt_le_one (a b i : Nat) : carryAt a b i < 2 := by
  unfold carryAt
  have hp : 0 < 2 ^ i := two_pow_pos i
  have ha : a % 2 ^ i < 2 ^ i := Nat.mod_lt a hp
  have hb : b % 2 ^ i < 2 ^ i := Nat.mod_lt b hp
  exact Nat.div_lt_of_lt_mul (by omega)

private theorem bitAt_mod_lt (x n i : Nat) (hi : i < n) :
    bitAt (x % 2 ^ n) i = bitAt x i := by
  rw [bitAt_eq_mod_div, bitAt_eq_mod_div]
  have hdvd : 2 ^ (i + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 hi
  have h1 : (x % 2 ^ n) % 2 ^ (i + 1) = x % 2 ^ (i + 1) := Nat.mod_mod_of_dvd x hdvd
  rw [Nat.pow_succ] at h1
  rw [← Nat.mod_mul_right_div_self (x % 2 ^ n) (2 ^ i) 2,
      ← Nat.mod_mul_right_div_self x (2 ^ i) 2, h1]

private theorem bitAt_xor (a b i : Nat) : bitAt (a ^^^ b) i = bitAt a i ^^^ bitAt b i := by
  unfold bitAt
  rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]

private theorem bitAt_or (a b i : Nat) : bitAt (a ||| b) i = bitAt a i ||| bitAt b i := by
  unfold bitAt
  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

private theorem bitAt_and (a b i : Nat) : bitAt (a &&& b) i = bitAt a i &&& bitAt b i := by
  unfold bitAt
  rw [Nat.shiftRight_and_distrib, Nat.and_assoc (a >>> i) 1 (b >>> i &&& 1),
      ← Nat.and_assoc 1 (b >>> i) 1, Nat.and_comm 1 (b >>> i), Nat.and_assoc (b >>> i) 1 1,
      Nat.and_self, ← Nat.and_assoc]

private theorem bitAt_lt_two (x i : Nat) : bitAt x i < 2 := by
  rw [bitAt_eq_mod_div]; exact Nat.mod_lt _ (by decide)

private theorem bitAt_zero_eq_of_eq (x y n : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ i, i < n → bitAt x i = bitAt y i) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    have hx' : x % 2 ^ n < 2 ^ n := Nat.mod_lt _ (two_pow_pos n)
    have hy' : y % 2 ^ n < 2 ^ n := Nat.mod_lt _ (two_pow_pos n)
    have hlow : x % 2 ^ n = y % 2 ^ n := ih (x % 2 ^ n) (y % 2 ^ n) hx' hy' (fun i hi => by
      rw [bitAt_mod_lt x n i hi, bitAt_mod_lt y n i hi]; exact h i (by omega))
    have htop := h n (by omega)
    have hxm := mod_pow_succ x n
    have hym := mod_pow_succ y n
    rw [Nat.mod_eq_of_lt hx] at hxm
    rw [Nat.mod_eq_of_lt hy] at hym
    rw [hxm, hym, hlow, htop]

private theorem popAux_split (n i x : Nat) :
    popAux n (x >>> i) = match n with
      | 0 => 0
      | k + 1 => bitAt x i + popAux k (x >>> (i + 1)) := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [popAux, bitAt]
    have hshr : (x >>> i) >>> 1 = x >>> (i + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, Nat.pow_one, Nat.pow_succ]
    rw [hshr]

def genXe9Aux (d maxHw : Nat) : Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, x, _ => [x]
  | n + 1, i, c, x, hw =>
    let di := bitAt d i
    let xbi := di ^^^ c
    let nx := x ||| (xbi <<< i)
    let nhw := hw + xbi
    if nhw > maxHw then []
    else if xbi = 0 then
      genXe9Aux d maxHw n (i + 1) di nx nhw
    else
      genXe9Aux d maxHw n (i + 1) 0 nx nhw ++
      genXe9Aux d maxHw n (i + 1) 1 nx nhw

def genXe9 (d maxHw : Nat) : List Nat :=
  genXe9Aux d maxHw 32 0 0 0 0

private theorem bitAt_nx (x xbi i j : Nat) (hxbi : xbi < 2) (hlow : ∀ k, i ≤ k → bitAt x k = 0) :
    bitAt (x ||| (xbi <<< i)) j = if j = i then xbi else bitAt x j := by
  rw [bitAt_or]
  have hsh : bitAt (xbi <<< i) j = if j = i then xbi else 0 := by
    rw [bitAt_eq_mod_div, Nat.shiftLeft_eq]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      rw [Nat.mul_div_cancel _ (two_pow_pos j), Nat.mod_eq_of_lt hxbi]
    · simp only [hji, ↓reduceIte]
      by_cases hlt : j < i
      · have hd : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hd, ← Nat.mul_assoc, Nat.mul_comm xbi (2 ^ j), Nat.mul_assoc,
            Nat.mul_div_cancel_left _ (two_pow_pos j)]
        have h2 : 2 ∣ 2 ^ (i - j) := by
          have : i - j = (i - j - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2 (Nat.dvd_mul_left _ xbi))
      · have hlt2 : xbi * 2 ^ i < 2 ^ j := by
          have h1 : xbi * 2 ^ i < 2 * 2 ^ i :=
            Nat.mul_lt_mul_of_pos_right hxbi (two_pow_pos i)
          have h2 : 2 * 2 ^ i ≤ 2 ^ j := by
            rw [Nat.mul_comm, ← Nat.pow_succ]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.div_eq_of_lt hlt2]
  rw [hsh]
  by_cases hji : j = i
  · subst hji; rw [hlow j (Nat.le_refl j)]; simp
  · simp [hji]

private theorem exists_bit_one {v : Nat} (hv : v ≠ 0) : ∃ j, bitAt v j = 1 := by
  induction v using Nat.strongRecOn with
  | ind v ihv =>
    by_cases h0 : v % 2 = 1
    · exact ⟨0, by rw [bitAt_eq_mod_div]; simp [h0]⟩
    · have hv2 : v / 2 ≠ 0 := by omega
      obtain ⟨j, hj⟩ := ihv (v / 2) (by omega) hv2
      refine ⟨j + 1, ?_⟩
      rw [bitAt_eq_mod_div, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
      rw [bitAt_eq_mod_div] at hj
      exact hj

private theorem mem_genXe9Aux (a b d maxHw : Nat) (hsum : (a + d) % M32 = b) :
    ∀ n i x hw, i + n = 32 →
      (∀ k, k < i → bitAt x k = bitAt (a ^^^ b) k) →
      (∀ k, i ≤ k → bitAt x k = 0) →
      hw + popAux n ((a ^^^ b) >>> i) ≤ maxHw →
      (a ^^^ b) % 2 ^ 32 ∈ genXe9Aux d maxHw n i (carryAt a d i) x hw := by
  intro n
  induction n with
  | zero =>
    intro i x hw hin hlt hge _
    have hi32 : i = 32 := by omega
    subst hi32
    simp only [genXe9Aux, List.mem_singleton]
    have hxlt : x < 2 ^ 32 := by
      cases Nat.lt_or_ge x (2 ^ 32) with
      | inl h => exact h
      | inr hge32 =>
        exfalso
        have hdivne : x / 2 ^ 32 ≠ 0 := by
          have := Nat.div_pos hge32 (two_pow_pos 32); omega
        obtain ⟨j, hj⟩ := exists_bit_one hdivne
        have hzero : bitAt x (32 + j) = 0 := hge (32 + j) (by omega)
        rw [bitAt_eq_mod_div, Nat.pow_add, ← Nat.div_div_eq_div_mul] at hzero
        rw [bitAt_eq_mod_div] at hj
        omega
    exact bitAt_zero_eq_of_eq _ _ 32 (Nat.mod_lt _ (two_pow_pos 32)) hxlt (fun k hk => by
      rw [bitAt_mod_lt _ 32 k hk]; exact (hlt k hk).symm)
  | succ n ih =>
    intro i x hw hin hlt hge hpop
    have hi_lt : i < 32 := by omega
    have hM : M32 = 2 ^ 32 := by decide
    have hbi : bitAt (a + d) i = bitAt b i := by
      rw [← hsum, hM, bitAt_mod_lt (a + d) 32 i hi_lt]
    have ⟨hadd, hcar⟩ := bitAt_add_and_carry a d i
    rw [hbi] at hadd
    have hai := bitAt_lt_two a i
    have hbi2 := bitAt_lt_two b i
    have hdi := bitAt_lt_two d i
    have hci := carryAt_le_one a d i
    have hxbi_eq : bitAt (a ^^^ b) i = bitAt d i ^^^ carryAt a d i := by
      rw [bitAt_xor, hadd]
      rcases (show bitAt a i = 0 ∨ bitAt a i = 1 by omega) with ha' | ha' <;>
      rcases (show bitAt d i = 0 ∨ bitAt d i = 1 by omega) with hd' | hd' <;>
      rcases (show carryAt a d i = 0 ∨ carryAt a d i = 1 by omega) with hc' | hc' <;>
      simp [ha', hd', hc']
    have hxbi_lt : bitAt d i ^^^ carryAt a d i < 2 := by rw [← hxbi_eq]; exact bitAt_lt_two _ _
    have hpop_step : popAux (n + 1) ((a ^^^ b) >>> i) =
        bitAt (a ^^^ b) i + popAux n ((a ^^^ b) >>> (i + 1)) := popAux_split (n + 1) i (a ^^^ b)
    have hnhw_not_gt : ¬ (hw + (bitAt d i ^^^ carryAt a d i) > maxHw) := by omega
    have hlt' : ∀ k, k < i + 1 →
        bitAt (x ||| ((bitAt d i ^^^ carryAt a d i) <<< i)) k = bitAt (a ^^^ b) k := by
      intro k hk
      rw [bitAt_nx x _ i k hxbi_lt hge]
      by_cases hki : k = i
      · subst hki; simp [hxbi_eq]
      · simp [hki]; exact hlt k (by omega)
    have hge' : ∀ k, i + 1 ≤ k →
        bitAt (x ||| ((bitAt d i ^^^ carryAt a d i) <<< i)) k = 0 := by
      intro k hk
      rw [bitAt_nx x _ i k hxbi_lt hge]
      have hne : k ≠ i := by omega
      simp [hne]; exact hge k (by omega)
    have hpop' : hw + (bitAt d i ^^^ carryAt a d i) + popAux n ((a ^^^ b) >>> (i + 1)) ≤ maxHw := by
      omega
    unfold genXe9Aux
    simp only [hnhw_not_gt, ↓reduceIte]
    by_cases hz : (bitAt d i ^^^ carryAt a d i) = 0
    · simp only [hz, ↓reduceIte]
      have hcar_eq : carryAt a d (i + 1) = bitAt d i := by
        rw [hcar]
        rcases (show bitAt a i = 0 ∨ bitAt a i = 1 by omega) with ha' | ha' <;>
        rcases (show bitAt d i = 0 ∨ bitAt d i = 1 by omega) with hd' | hd' <;>
        rcases (show carryAt a d i = 0 ∨ carryAt a d i = 1 by omega) with hc' | hc' <;>
        simp [ha', hd', hc'] at hz ⊢
      rw [← hz]
      have hstep := ih (i + 1) (x ||| ((bitAt d i ^^^ carryAt a d i) <<< i))
        (hw + (bitAt d i ^^^ carryAt a d i)) (by omega) hlt' hge' hpop'
      have heq_mem := congrArg
        (fun c => (a ^^^ b) % 2 ^ 32 ∈ genXe9Aux d maxHw n (i + 1) c
          (x ||| ((bitAt d i ^^^ carryAt a d i) <<< i)) (hw + (bitAt d i ^^^ carryAt a d i)))
        hcar_eq
      exact heq_mem.mp hstep
    · simp only [hz, ↓reduceIte, List.mem_append]
      have hcar_lt : carryAt a d (i + 1) < 2 := carryAt_le_one a d (i + 1)
      have hstep := ih (i + 1) _ _ (by omega) hlt' hge' hpop'
      rcases (show carryAt a d (i + 1) = 0 ∨ carryAt a d (i + 1) = 1 by omega) with hc0 | hc1
      · left
        have heq_mem := congrArg
          (fun c => (a ^^^ b) % 2 ^ 32 ∈ genXe9Aux d maxHw n (i + 1) c
            (x ||| ((bitAt d i ^^^ carryAt a d i) <<< i)) (hw + (bitAt d i ^^^ carryAt a d i)))
          hc0
        exact heq_mem.mp hstep
      · right
        have heq_mem := congrArg
          (fun c => (a ^^^ b) % 2 ^ 32 ∈ genXe9Aux d maxHw n (i + 1) c
            (x ||| ((bitAt d i ^^^ carryAt a d i) <<< i)) (hw + (bitAt d i ^^^ carryAt a d i)))
          hc1
        exact heq_mem.mp hstep

private theorem mem_genXe9 (e9l e9r d maxHw : Nat) (hl : e9l < M32) (hr : e9r < M32)
    (hdiff : sub32 e9r e9l = d % M32) (hpop : pop32 (e9l ^^^ e9r) ≤ maxHw) :
    e9l ^^^ e9r ∈ genXe9 d maxHw := by
  have hsum : (e9l + d) % M32 = e9r := by
    unfold sub32 at hdiff
    have hl' : e9l % M32 = e9l := Nat.mod_eq_of_lt hl
    have hr' : e9r % M32 = e9r := Nat.mod_eq_of_lt hr
    rw [hl', hr'] at hdiff
    have h1 := add_mod_sub_cancel e9l e9r hl
    rw [hr'] at h1
    have h2 : (e9l + d % M32) % M32 = (e9l + d) % M32 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← h2, ← hdiff, h1]
  have hxor_lt : e9l ^^^ e9r < 2 ^ 32 := Nat.xor_lt_two_pow hl hr
  have h := mem_genXe9Aux e9l e9r d maxHw hsum 32 0 0 0 (by omega)
    (fun k hk => by omega) (fun k _ => by rw [bitAt_eq_mod_div]; simp)
    (by simp [pop32] at hpop ⊢; exact hpop)
  unfold genXe9
  rw [carryAt_zero] at h
  rw [Nat.mod_eq_of_lt hxor_lt] at h
  exact h

-- Step-10 sound 6-bit carry-automaton DP: state bit (ct * 2 + cc), ct in {0,1,2} (signed carry ct-1), cc in {0,1}
private def step10One (ti xi cc ct dOff : Nat) : Nat :=
  let u := ti + dOff + ct
  let di := u % 2
  let nct := u / 2
  if (di ^^^ cc) = xi then
    if xi = 0 then 1 <<< (nct * 2 + di)
    else (1 <<< (nct * 2)) ||| (1 <<< (nct * 2 + 1))
  else 0

private def step10CtCc (ti xi optAll st ct cc : Nat) : Nat :=
  if (st &&& (1 <<< (ct * 2 + cc))) = 0 then 0
  else if optAll = 1 then
    step10One ti xi cc ct 0 ||| step10One ti xi cc ct 1 ||| step10One ti xi cc ct 2
  else
    step10One ti xi cc ct 1

private def step10DpStep (ti xi optAll st : Nat) : Nat :=
  step10CtCc ti xi optAll st 0 0 ||| step10CtCc ti xi optAll st 0 1 |||
  step10CtCc ti xi optAll st 1 0 ||| step10CtCc ti xi optAll st 1 1 |||
  step10CtCc ti xi optAll st 2 0 ||| step10CtCc ti xi optAll st 2 1

private def step10DpAux (x T X : Nat) : Nat → Nat → Nat → Bool
  | 0, _, st => st != 0
  | n + 1, i, st =>
    if st = 0 then false
    else
      let optAll := if bitAt x i = 1 || i = 31 then 1 else 0
      step10DpAux x T X n (i + 1) (step10DpStep (bitAt T i) (bitAt X i) optAll st)

def step10DpOk (x T : Nat) : Bool :=
  step10DpAux x T (S1_32 x) 32 0 (1 <<< 2)

private theorem bitAt_rotr32 (x r i : Nat) (hr : r < 32) (hi : i < 32) :
    bitAt (rotr32 x r) i = bitAt x ((i + r) % 32) := by
  have hM : M32 = 2 ^ 32 := by decide
  unfold rotr32
  rw [hM]
  have hvlt : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt x (two_pow_pos 32)
  rw [bitAt_mod_lt _ 32 i hi, bitAt_or]
  have h1 : bitAt ((x % 2 ^ 32) >>> r) i = if i + r < 32 then bitAt x (i + r) else 0 := by
    rw [bitAt_eq_mod_div, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    by_cases hlt : i + r < 32
    · simp only [hlt, ↓reduceIte]
      rw [← bitAt_eq_mod_div, bitAt_mod_lt x 32 (r + i) (by omega)]; congr 1; omega
    · simp only [hlt, ↓reduceIte]
      have hge : 2 ^ 32 ≤ 2 ^ (r + i) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hvlt hge)]
  have h2 : bitAt (((x % 2 ^ 32) <<< (32 - r)) % 2 ^ 32) i =
      if i + r < 32 then 0 else bitAt x (i + r - 32) := by
    rw [bitAt_mod_lt _ 32 i hi, bitAt_eq_mod_div, Nat.shiftLeft_eq]
    by_cases hlt : i + r < 32
    · simp only [hlt, ↓reduceIte]
      have hd : 2 ^ (32 - r) = 2 ^ i * 2 ^ (32 - r - i) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hd, ← Nat.mul_assoc, Nat.mul_comm (x % 2 ^ 32) (2 ^ i), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (two_pow_pos i)]
      have h2d : 2 ∣ 2 ^ (32 - r - i) := by
        have : 32 - r - i = (32 - r - i - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2d (Nat.dvd_mul_left _ _))
    · simp only [hlt, ↓reduceIte]
      have hd : 2 ^ i = 2 ^ (32 - r) * 2 ^ (i + r - 32) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hd, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (two_pow_pos (32 - r))]
      rw [← bitAt_eq_mod_div, bitAt_mod_lt x 32 (i + r - 32) (by omega)]
  rw [h1, h2]
  by_cases hlt : i + r < 32
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · simp only [hlt, ↓reduceIte, Nat.zero_or]
    have hm : (i + r) % 32 = i + r - 32 := by omega
    rw [hm]

private theorem S1_32_lt (x : Nat) : S1_32 x < M32 := by
  unfold S1_32 rotr32 M32
  exact Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow (Nat.mod_lt _ (two_pow_pos 32)) (Nat.mod_lt _ (two_pow_pos 32)))
    (Nat.mod_lt _ (two_pow_pos 32))

private theorem S1_32_xor (a b : Nat) : S1_32 (a ^^^ b) = S1_32 a ^^^ S1_32 b := by
  refine bitAt_zero_eq_of_eq _ _ 32 (S1_32_lt _)
    (Nat.xor_lt_two_pow (S1_32_lt _) (S1_32_lt _)) (fun i hi => ?_)
  unfold S1_32
  simp only [bitAt_xor]
  rw [bitAt_rotr32 (a ^^^ b) 6 i (by decide) hi, bitAt_rotr32 a 6 i (by decide) hi,
      bitAt_rotr32 b 6 i (by decide) hi,
      bitAt_rotr32 (a ^^^ b) 11 i (by decide) hi, bitAt_rotr32 a 11 i (by decide) hi,
      bitAt_rotr32 b 11 i (by decide) hi,
      bitAt_rotr32 (a ^^^ b) 25 i (by decide) hi, bitAt_rotr32 a 25 i (by decide) hi,
      bitAt_rotr32 b 25 i (by decide) hi]
  simp only [bitAt_xor]
  have swap4 : ∀ x y z w : Nat, (x ^^^ y) ^^^ (z ^^^ w) = (x ^^^ z) ^^^ (y ^^^ w) := by
    intro x y z w
    rw [Nat.xor_assoc x y (z ^^^ w), ← Nat.xor_assoc y z w, Nat.xor_comm y z,
        Nat.xor_assoc z y w, ← Nat.xor_assoc x z (y ^^^ w)]
  rw [swap4 (bitAt a _) (bitAt b _) (bitAt a _) (bitAt b _),
      swap4 (bitAt a _ ^^^ bitAt a _) (bitAt b _ ^^^ bitAt b _)]

private theorem ch32_lt (x y z : Nat) : ch32 x y z < M32 := by
  unfold ch32 M32
  have h1 : (x % 2 ^ 32) &&& (y % 2 ^ 32) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (two_pow_pos 32))
  have h2 : (2 ^ 32 - 1 - x % 2 ^ 32) &&& (z % 2 ^ 32) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (Nat.mod_lt _ (two_pow_pos 32))
  exact Nat.xor_lt_two_pow h1 h2

private theorem bitAt_all_ones (n k : Nat) (hk : k < n) : bitAt (2 ^ n - 1) k = 1 := by
  rw [bitAt_eq_mod_div]
  have hp : 2 ^ n = 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : 1 ≤ 2 ^ (n - (k + 1)) := two_pow_pos _
  have h2 : 1 ≤ 2 ^ (k + 1) := two_pow_pos _
  have hdecomp : 2 ^ n - 1 = (2 ^ (k + 1) - 1) + 2 ^ (k + 1) * (2 ^ (n - (k + 1)) - 1) := by
    rw [hp, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hge : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := Nat.le_mul_of_pos_right _ h1
    omega
  have hm : (2 ^ n - 1) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
    rw [hdecomp, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hd : (2 ^ n - 1) / 2 ^ k % 2 = (2 ^ n - 1) % 2 ^ (k + 1) / 2 ^ k := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  rw [hd, hm]
  have hpk : 1 ≤ 2 ^ k := two_pow_pos k
  have hsub : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k * 1 := by rw [Nat.pow_succ]; omega
  rw [hsub, Nat.add_mul_div_left _ _ (two_pow_pos k), Nat.div_eq_of_lt (by omega)]

private theorem bitAt_ch32 (x y z i : Nat) (hi : i < 32) :
    bitAt (ch32 x y z) i = if bitAt x i = 1 then bitAt y i else bitAt z i := by
  have hnot : bitAt ((2 ^ 32 - 1) - x % 2 ^ 32) i = 1 - bitAt x i := by
    have hxlt : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt x (two_pow_pos 32)
    have hsum : x % 2 ^ 32 + (2 ^ 32 - 1 - x % 2 ^ 32) = 2 ^ 32 - 1 := by omega
    have haux : ∀ k, k ≤ 32 → carryAt (x % 2 ^ 32) (2 ^ 32 - 1 - x % 2 ^ 32) k = 0 ∧
        (∀ j, j < k → bitAt (2 ^ 32 - 1 - x % 2 ^ 32) j = 1 - bitAt x j) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨carryAt_zero _ _, fun _ hj => by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨hc, hprev⟩ := ih (by omega)
        have ⟨hb, hc'⟩ := bitAt_add_and_carry (x % 2 ^ 32) (2 ^ 32 - 1 - x % 2 ^ 32) k
        rw [hsum, bitAt_all_ones 32 k (by omega), hc, bitAt_mod_lt x 32 k (by omega)] at hb
        rw [hc, bitAt_mod_lt x 32 k (by omega)] at hc'
        have hxk := bitAt_lt_two x k
        have hyk := bitAt_lt_two (2 ^ 32 - 1 - x % 2 ^ 32) k
        have hkeq : bitAt (2 ^ 32 - 1 - x % 2 ^ 32) k = 1 - bitAt x k := by omega
        refine ⟨by rw [hc', hkeq]; omega, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact hkeq
        · exact hprev j (by omega)
    exact (haux 32 (Nat.le_refl 32)).2 i hi
  change bitAt (((x % 2 ^ 32) &&& (y % 2 ^ 32)) ^^^ ((2 ^ 32 - 1 - x % 2 ^ 32) &&& (z % 2 ^ 32))) i =
    if bitAt x i = 1 then bitAt y i else bitAt z i
  rw [bitAt_xor, bitAt_and, bitAt_and, hnot, bitAt_mod_lt x 32 i hi,
      bitAt_mod_lt y 32 i hi, bitAt_mod_lt z 32 i hi]
  have h1 := bitAt_lt_two x i; have h2 := bitAt_lt_two y i; have h3 := bitAt_lt_two z i
  rcases (show bitAt x i = 0 ∨ bitAt x i = 1 by omega) with hx' | hx' <;>
  rcases (show bitAt y i = 0 ∨ bitAt y i = 1 by omega) with hy' | hy' <;>
  rcases (show bitAt z i = 0 ∨ bitAt z i = 1 by omega) with hz' | hz' <;>
  simp [hx', hy', hz']

private theorem mask_bit_or_l {a b idx : Nat} (h : (a &&& (1 <<< idx)) ≠ 0) :
    ((a ||| b) &&& (1 <<< idx)) ≠ 0 := by
  rw [Nat.and_or_distrib_right]
  intro hz
  exact h (Nat.or_eq_zero_iff.mp hz).1

private theorem mask_bit_or_r {a b idx : Nat} (h : (b &&& (1 <<< idx)) ≠ 0) :
    ((a ||| b) &&& (1 <<< idx)) ≠ 0 := by
  rw [Nat.or_comm]; exact mask_bit_or_l h

private theorem mask_bit_self (idx : Nat) :
    ((1 <<< idx) &&& (1 <<< idx)) ≠ 0 := by
  rw [Nat.and_self, Nat.shiftLeft_eq, Nat.one_mul]
  have hp := two_pow_pos idx; omega

private theorem step10One_mem (ti xi cc ct dOff nct di : Nat)
    (hdi : (ti + dOff + ct) % 2 = di) (hnct : (ti + dOff + ct) / 2 = nct)
    (hxor : (di ^^^ cc) = xi) (hdi_lt : di < 2) :
    (step10One ti xi cc ct dOff &&& (1 <<< (nct * 2 + di))) ≠ 0 := by
  unfold step10One
  simp only [hdi, hnct, hxor, ↓reduceIte]
  by_cases hz : xi = 0
  · simp only [hz, ↓reduceIte]; exact mask_bit_self _
  · simp only [hz, ↓reduceIte]
    rcases (show di = 0 ∨ di = 1 by omega) with rfl | rfl
    · exact mask_bit_or_l (mask_bit_self _)
    · exact mask_bit_or_r (mask_bit_self _)

private theorem step10_bit_xor_add (s d c : Nat) (hs : s < 2) (hd : d < 2) (hc : c < 2) :
    s ^^^ (s + d + c) % 2 = d ^^^ c := by
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;>
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;>
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl

private theorem step10_bit_eq_of_xor_zero (a b : Nat) (ha : a < 2) (hb : b < 2)
    (h : a ^^^ b = 0) : a = b := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp at h ⊢

private theorem step10_carry_eq_of_xor_zero (s d c : Nat) (hs : s < 2) (hd : d < 2) (hc : c < 2)
    (h : d ^^^ c = 0) : (s + d + c) / 2 = d := by
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;>
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;>
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp at h ⊢

private theorem step10_msb_bitAt_zero (i : Nat) (hi : i < 31) : bitAt 0x80000000 i = 0 := by
  rw [bitAt_eq_mod_div]
  change (2 ^ 31 / 2 ^ i) % 2 = 0
  have hpw : 2 ^ 31 = 2 ^ i * 2 ^ (31 - i) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hpw, Nat.mul_div_cancel_left _ (two_pow_pos i)]
  have h2d : 2 ∣ 2 ^ (31 - i) := by
    have : 31 - i = (31 - i - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  exact Nat.mod_eq_zero_of_dvd h2d

private theorem step10_arith (di ti cl cr ca1 ca2 ca1' ca2' : Nat)
    (hdi : di < 2) (hti : ti < 2) (hcl : cl < 2) (hcr : cr < 2)
    (hca1 : ca1 < 2) (hca2 : ca2 < 2)
    (hb : (di + cr + ca1) % 2 = (ti + cl + ca2) % 2)
    (hc1 : ca1' = (di + cr + ca1) / 2)
    (hc2 : ca2' = (ti + cl + ca2) / 2) :
    let ct := 1 + ca2 - ca1
    let dOff := 1 + cl - cr
    ct < 3 ∧ dOff < 3 ∧
    (ti + dOff + ct) % 2 = di ∧
    (ti + dOff + ct) / 2 = 1 + ca2' - ca1' := by
  dsimp only
  omega

private theorem step10One_mem_any (ti xi cc ct dOff nct di ncc : Nat)
    (hdi : (ti + dOff + ct) % 2 = di) (hnct : (ti + dOff + ct) / 2 = nct)
    (hxor : (di ^^^ cc) = xi) (hdi_lt : di < 2) (hncc_lt : ncc < 2)
    (hzero : xi = 0 → ncc = di) :
    (step10One ti xi cc ct dOff &&& (1 <<< (nct * 2 + ncc))) ≠ 0 := by
  by_cases hx0 : xi = 0
  · rw [hzero hx0]
    exact step10One_mem ti xi cc ct dOff nct di hdi hnct hxor hdi_lt
  · unfold step10One
    simp only [hdi, hnct, hxor, hx0, ↓reduceIte]
    rcases (show ncc = 0 ∨ ncc = 1 by omega) with rfl | rfl
    · exact mask_bit_or_l (mask_bit_self _)
    · exact mask_bit_or_r (mask_bit_self _)

private theorem step10DpStep_sound (ti xi optAll st ct cc dOff nct ncc : Nat)
    (hct : ct < 3) (hcc : cc < 2) (hdOff : dOff < 3)
    (hst : (st &&& (1 <<< (ct * 2 + cc))) ≠ 0)
    (hone : (step10One ti xi cc ct dOff &&& (1 <<< (nct * 2 + ncc))) ≠ 0)
    (hopt : optAll = 1 ∨ dOff = 1) :
    (step10DpStep ti xi optAll st &&& (1 <<< (nct * 2 + ncc))) ≠ 0 := by
  have hctcc : (step10CtCc ti xi optAll st ct cc &&& (1 <<< (nct * 2 + ncc))) ≠ 0 := by
    unfold step10CtCc
    simp only [hst, ↓reduceIte]
    rcases hopt with ho | hd1
    · simp only [ho, ↓reduceIte]
      rcases (show dOff = 0 ∨ dOff = 1 ∨ dOff = 2 by omega) with rfl | rfl | rfl
      · exact mask_bit_or_l (mask_bit_or_l hone)
      · exact mask_bit_or_l (mask_bit_or_r hone)
      · exact mask_bit_or_r hone
    · rw [hd1] at hone
      by_cases ho : optAll = 1
      · simp only [ho, ↓reduceIte]; exact mask_bit_or_l (mask_bit_or_r hone)
      · simp only [ho, ↓reduceIte]; exact hone
  unfold step10DpStep
  rcases (show ct = 0 ∨ ct = 1 ∨ ct = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show cc = 0 ∨ cc = 1 by omega) with rfl | rfl
  · exact mask_bit_or_l (mask_bit_or_l (mask_bit_or_l (mask_bit_or_l (mask_bit_or_l hctcc))))
  · exact mask_bit_or_l (mask_bit_or_l (mask_bit_or_l (mask_bit_or_l (mask_bit_or_r hctcc))))
  · exact mask_bit_or_l (mask_bit_or_l (mask_bit_or_l (mask_bit_or_r hctcc)))
  · exact mask_bit_or_l (mask_bit_or_l (mask_bit_or_r hctcc))
  · exact mask_bit_or_l (mask_bit_or_r hctcc)
  · exact mask_bit_or_r hctcc

private theorem step10DpAux_sound (e9l e9r e8l e7 dw10 de10 : Nat)
    (h10 : step10Eq e9l e9r e8l (e8l ^^^ 0x80000000) e7 dw10 de10) :
    ∀ n i st, i + n = 32 →
      let T := sub32 de10 dw10
      let dS1 := sub32 (S1_32 e9r) (S1_32 e9l)
      let chl := ch32 e9l e8l e7
      let chr := ch32 e9r (e8l ^^^ 0x80000000) e7
      let ct := 1 + carryAt T chl i - carryAt dS1 chr i
      let cc := carryAt (S1_32 e9l) dS1 i
      (st &&& (1 <<< (ct * 2 + cc))) ≠ 0 →
      step10DpAux (e9l ^^^ e9r) T (S1_32 (e9l ^^^ e9r)) n i st = true := by
  have hM : M32 = 2 ^ 32 := rfl
  have hmod1 : (sub32 (S1_32 e9r) (S1_32 e9l) + ch32 e9r (e8l ^^^ 0x80000000) e7) % M32 =
      (sub32 de10 dw10 + ch32 e9l e8l e7) % M32 := by
    have hch1 := Nat.mod_eq_of_lt (ch32_lt e9r (e8l ^^^ 0x80000000) e7)
    have hch2 := Nat.mod_eq_of_lt (ch32_lt e9l e8l e7)
    have hchl_lt := ch32_lt e9l e8l e7
    have heq : (sub32 (S1_32 e9r) (S1_32 e9l) +
        (ch32 e9r (e8l ^^^ 0x80000000) e7 + M32 - ch32 e9l e8l e7) % M32 + dw10) % M32 = de10 % M32 := by
      unfold step10Eq add32 sub32 at h10
      rw [hch1, hch2] at h10
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h10
      exact h10
    have hsub_eq : (sub32 (S1_32 e9r) (S1_32 e9l) +
        (ch32 e9r (e8l ^^^ 0x80000000) e7 + M32 - ch32 e9l e8l e7) % M32) % M32 = sub32 de10 dw10 := by
      have h2 := congrArg (fun v => (v + M32 - dw10 % M32) % M32) heq
      rw [mod_add_sub_cancel] at h2
      exact h2
    have h3 := congrArg (fun v => (v + ch32 e9l e8l e7) % M32) hsub_eq
    have hstep : ((ch32 e9r (e8l ^^^ 0x80000000) e7 + M32 - ch32 e9l e8l e7) % M32 +
        ch32 e9l e8l e7) % M32 = ch32 e9r (e8l ^^^ 0x80000000) e7 % M32 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h4 : ch32 e9r (e8l ^^^ 0x80000000) e7 + M32 - ch32 e9l e8l e7 + ch32 e9l e8l e7 =
          ch32 e9r (e8l ^^^ 0x80000000) e7 + M32 := by omega
      rw [h4, Nat.add_mod_right]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
        Nat.add_mod (sub32 (S1_32 e9r) (S1_32 e9l)) _ M32, hstep, ← Nat.add_mod] at h3
    exact h3
  have hmod2 : (S1_32 e9l + sub32 (S1_32 e9r) (S1_32 e9l)) % M32 = S1_32 e9r := by
    have h1 := add_mod_sub_cancel (S1_32 e9l) (S1_32 e9r) (S1_32_lt e9l)
    have hr1 := Nat.mod_eq_of_lt (S1_32_lt e9r)
    have hl1 := Nat.mod_eq_of_lt (S1_32_lt e9l)
    rw [hr1] at h1
    change (S1_32 e9l + (S1_32 e9r % M32 + M32 - S1_32 e9l % M32) % M32) % M32 = S1_32 e9r
    rw [hr1, hl1]; exact h1
  intro n
  induction n with
  | zero =>
    intro i st _ _ _ _ _ _ _ hst
    unfold step10DpAux
    have : st ≠ 0 := fun h => by rw [h] at hst; simp at hst
    simp [this]
  | succ n ih =>
    intro i st hin T dS1 chl chr ct cc hst
    have hi_lt : i < 32 := by omega
    have hst_ne : st ≠ 0 := fun h => by rw [h] at hst; simp at hst
    unfold step10DpAux
    simp only [hst_ne, ↓reduceIte]
    have ⟨hb1, hc1⟩ := bitAt_add_and_carry dS1 chr i
    have ⟨hb2, hc2⟩ := bitAt_add_and_carry T chl i
    have hbeq : (bitAt dS1 i + bitAt chr i + carryAt dS1 chr i) % 2 =
        (bitAt T i + bitAt chl i + carryAt T chl i) % 2 := by
      rw [← hb1, ← hb2, ← bitAt_mod_lt (dS1 + chr) 32 i hi_lt, ← hM, hmod1, hM,
          bitAt_mod_lt (T + chl) 32 i hi_lt]
    have ⟨hct_lt, hdOff_lt, hdi_step, hnct_step⟩ :=
      step10_arith (bitAt dS1 i) (bitAt T i) (bitAt chl i) (bitAt chr i)
        (carryAt dS1 chr i) (carryAt T chl i) (carryAt dS1 chr (i + 1)) (carryAt T chl (i + 1))
        (bitAt_lt_two _ _) (bitAt_lt_two _ _) (bitAt_lt_two _ _) (bitAt_lt_two _ _)
        (carryAt_le_one _ _ _) (carryAt_le_one _ _ _) hbeq hc1 hc2
    have ⟨hS1b, hS1c⟩ := bitAt_add_and_carry (S1_32 e9l) dS1 i
    have hS1eq : bitAt (S1_32 e9l + dS1) i = bitAt (S1_32 e9r) i := by
      rw [← bitAt_mod_lt _ 32 i hi_lt, ← hM, hmod2]
    rw [hS1eq] at hS1b
    have hXbit : bitAt (S1_32 (e9l ^^^ e9r)) i = bitAt dS1 i ^^^ cc := by
      rw [S1_32_xor e9l e9r, bitAt_xor, hS1b]
      exact step10_bit_xor_add _ _ _ (bitAt_lt_two _ _) (bitAt_lt_two _ _) (carryAt_le_one _ _ _)
    have hopt : (if bitAt (e9l ^^^ e9r) i = 1 || i = 31 then 1 else 0) = 1 ∨
        (1 + bitAt chl i - bitAt chr i) = 1 := by
      by_cases hx1 : bitAt (e9l ^^^ e9r) i = 1
      · left; simp [hx1]
      · by_cases hi31 : i = 31
        · left; simp [hi31]
        · right
          have hxe0 : bitAt e9l i ^^^ bitAt e9r i = 0 := by
            rw [← bitAt_xor]; have := bitAt_lt_two (e9l ^^^ e9r) i; omega
          have he9eq := step10_bit_eq_of_xor_zero _ _ (bitAt_lt_two _ _) (bitAt_lt_two _ _) hxe0
          have he8eq : bitAt e8l i = bitAt (e8l ^^^ 0x80000000) i := by
            rw [bitAt_xor, step10_msb_bitAt_zero i (by omega)]; simp
          have hch_eq : bitAt chr i = bitAt chl i := by
            unfold chr chl
            rw [bitAt_ch32 _ _ _ i hi_lt, bitAt_ch32 _ _ _ i hi_lt, he9eq, he8eq]
          omega
    have hone := step10One_mem_any (bitAt T i) (bitAt (S1_32 (e9l ^^^ e9r)) i) cc ct
      (1 + bitAt chl i - bitAt chr i) (1 + carryAt T chl (i + 1) - carryAt dS1 chr (i + 1))
      (bitAt dS1 i) (carryAt (S1_32 e9l) dS1 (i + 1))
      hdi_step hnct_step hXbit.symm (bitAt_lt_two _ _) (carryAt_le_one _ _ _)
      (fun hx0 => by
        rw [hS1c]
        exact step10_carry_eq_of_xor_zero _ _ _ (bitAt_lt_two _ _) (bitAt_lt_two _ _)
          (carryAt_le_one _ _ _) (by rw [← hXbit, hx0]))
    have hnext := step10DpStep_sound (bitAt T i) (bitAt (S1_32 (e9l ^^^ e9r)) i)
      (if bitAt (e9l ^^^ e9r) i = 1 || i = 31 then 1 else 0) st ct cc
      (1 + bitAt chl i - bitAt chr i) (1 + carryAt T chl (i + 1) - carryAt dS1 chr (i + 1))
      (carryAt (S1_32 e9l) dS1 (i + 1))
      hct_lt (carryAt_le_one _ _ _) hdOff_lt hst hone hopt
    exact ih (i + 1) _ (by omega) hnext

private theorem step10DpOk_sound (e9l e9r e8l e7 dw10 de10 : Nat)
    (h10 : step10Eq e9l e9r e8l (e8l ^^^ 0x80000000) e7 dw10 de10) :
    step10DpOk (e9l ^^^ e9r) (sub32 de10 dw10) = true := by
  unfold step10DpOk
  exact step10DpAux_sound e9l e9r e8l e7 dw10 de10 h10 32 0 (1 <<< 2) (by omega)
    (by simp [carryAt_zero])

-- Step-11 sound 2-bit carry-automaton DP (exact E10L, E10R, E8L, E8R fixed!)
private def step11One (ti e10li e10ri e8li e8ri e9li xbi c : Nat) : Nat :=
  let e9ri := e9li ^^^ xbi
  let cl := if e10li = 1 then e9li else e8li
  let cr := if e10ri = 1 then e9ri else e8ri
  let s := ti + cl + c
  if s % 2 = cr then 1 <<< (s / 2) else 0

private def step11DpStep (ti e10li e10ri e8li e8ri xbi fixi freeBit st : Nat) : Nat :=
  let tryC (c : Nat) : Nat :=
    if (st &&& (1 <<< c)) = 0 then 0
    else if freeBit = 0 then step11One ti e10li e10ri e8li e8ri fixi xbi c
    else step11One ti e10li e10ri e8li e8ri 0 xbi c ||| step11One ti e10li e10ri e8li e8ri 1 xbi c
  tryC 0 ||| tryC 1

private def step11DpAux (d e10l e10r e8l e8r t11 x : Nat) : Nat → Nat → Nat → Bool
  | 0, _, st => st != 0
  | n + 1, i, st =>
    if st = 0 then false
    else
      let xbi := bitAt x i
      let nc := if i < 31 then bitAt d (i + 1) ^^^ bitAt x (i + 1) else 0
      let freeBit := if xbi = 1 && i < 31 then 0 else 1
      step11DpAux d e10l e10r e8l e8r t11 x n (i + 1)
        (step11DpStep (bitAt t11 i) (bitAt e10l i) (bitAt e10r i)
          (bitAt e8l i) (bitAt e8r i) xbi nc freeBit st)

def step11DpOk (d e10l e10r e8l e8r dw11 de11 x : Nat) : Bool :=
  let t11 := sub32 (sub32 de11 dw11) (sub32 (S1_32 e10r) (S1_32 e10l))
  step11DpAux d e10l e10r e8l e8r t11 x 32 0 1

private theorem step11DpAux_sound (d e10l e10r e9l e9r e8l e8r dw11 de11 : Nat)
    (hl : e9l < M32) (hr : e9r < M32)
    (hdiff : sub32 e9r e9l = d % M32)
    (h11 : step11Eq e10l e10r e9l e9r e8l e8r dw11 de11) :
    ∀ n i st, i + n = 32 →
      let t11 := sub32 (sub32 de11 dw11) (sub32 (S1_32 e10r) (S1_32 e10l))
      let chl := ch32 e10l e9l e8l
      let c := carryAt t11 chl i
      (st &&& (1 <<< c)) ≠ 0 →
      step11DpAux d e10l e10r e8l e8r t11 (e9l ^^^ e9r) n i st = true := by
  intro n
  induction n with
  | zero =>
    intro i st _ _ _ _ hst
    unfold step11DpAux
    have : st ≠ 0 := fun h => by rw [h] at hst; simp at hst
    simp [this]
  | succ n ih =>
    intro i st hin t11 chl c hst
    have hi_lt : i < 32 := by omega
    have hst_ne : st ≠ 0 := fun h => by rw [h] at hst; simp at hst
    unfold step11DpAux
    simp only [hst_ne, ↓reduceIte]
    generalize hchr_eq : ch32 e10r e9r e8r = chr
    generalize hdS1_eq : sub32 (S1_32 e10r) (S1_32 e10l) = dS1
    have hM : M32 = 2 ^ 32 := by decide
    have hmod : (t11 + chl) % M32 = chr := by
      have hchr_lt : chr < M32 := hchr_eq ▸ ch32_lt _ _ _
      have hchl_lt : chl < M32 := ch32_lt _ _ _
      have h1 : (dS1 + (chr + M32 - chl) % M32) % M32 = sub32 de11 dw11 := by
        unfold step11Eq add32 at h11
        rw [hdS1_eq, hchr_eq] at h11
        have h11' : ((dS1 + (chr + M32 - chl) % M32) % M32 + dw11) % M32 = de11 % M32 := by
          unfold sub32 at h11
          rwa [Nat.mod_eq_of_lt hchr_lt, Nat.mod_eq_of_lt hchl_lt] at h11
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h11'
        have h2 := congrArg (fun v => (v + M32 - dw11 % M32) % M32) h11'
        rw [mod_add_sub_cancel] at h2
        exact h2
      have h2 := congrArg (fun v => (v + M32 - dS1 % M32) % M32) h1
      rw [Nat.add_comm dS1 _] at h2
      rw [mod_add_sub_cancel] at h2
      have ht11_eq : (chr + M32 - chl) % M32 = t11 := by
        rw [Nat.mod_mod] at h2
        have hsub_def : (sub32 de11 dw11 + M32 - dS1 % M32) % M32 = sub32 (sub32 de11 dw11) dS1 := by
          unfold sub32
          rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
        rw [hsub_def] at h2
        dsimp only [t11]
        rw [hdS1_eq]
        exact h2
      rw [← ht11_eq, Nat.add_comm]
      have h3 := add_mod_sub_cancel chl chr hchl_lt
      rw [Nat.mod_eq_of_lt hchr_lt] at h3
      exact h3
    have ⟨hb, hc'⟩ := bitAt_add_and_carry t11 chl i
    have hbeq : bitAt (t11 + chl) i = bitAt chr i := by
      rw [← bitAt_mod_lt (t11 + chl) 32 i hi_lt, ← hM, hmod]
    rw [hb] at hbeq
    have hcl_eq : bitAt chl i = if bitAt e10l i = 1 then bitAt e9l i else bitAt e8l i :=
      bitAt_ch32 _ _ _ i hi_lt
    have hcr_eq : bitAt chr i = if bitAt e10r i = 1 then bitAt e9r i else bitAt e8r i :=
      hchr_eq ▸ bitAt_ch32 _ _ _ i hi_lt
    have he9r_xor : bitAt e9l i ^^^ bitAt (e9l ^^^ e9r) i = bitAt e9r i := by
      rw [bitAt_xor]
      have ha := bitAt_lt_two e9l i; have hb' := bitAt_lt_two e9r i
      rcases (show bitAt e9l i = 0 ∨ bitAt e9l i = 1 by omega) with h0 | h0 <;>
      rcases (show bitAt e9r i = 0 ∨ bitAt e9r i = 1 by omega) with h1 | h1 <;>
      simp [h0, h1]
    have hone : (step11One (bitAt t11 i) (bitAt e10l i) (bitAt e10r i)
        (bitAt e8l i) (bitAt e8r i) (bitAt e9l i) (bitAt (e9l ^^^ e9r) i) c &&&
        (1 <<< carryAt t11 chl (i + 1))) ≠ 0 := by
      unfold step11One
      simp only [he9r_xor, ← hcl_eq, ← hcr_eq, hc']
      change ((if (bitAt t11 i + bitAt chl i + c) % 2 = bitAt chr i
               then 1 <<< ((bitAt t11 i + bitAt chl i + c) / 2) else 0) &&&
              (1 <<< ((bitAt t11 i + bitAt chl i + c) / 2))) ≠ 0
      have hbeq' : (bitAt t11 i + bitAt chl i + c) % 2 = bitAt chr i := hbeq
      rw [hbeq']; simp only [↓reduceIte]
      exact mask_bit_self _
    have hsum : (e9l + d) % M32 = e9r := by
      unfold sub32 at hdiff
      rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at hdiff
      have h1 := add_mod_sub_cancel e9l e9r hl
      rw [Nat.mod_eq_of_lt hr] at h1
      have h2 : (e9l + d % M32) % M32 = (e9l + d) % M32 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← h2, ← hdiff, h1]
    have hnext : (step11DpStep (bitAt t11 i) (bitAt e10l i) (bitAt e10r i)
        (bitAt e8l i) (bitAt e8r i) (bitAt (e9l ^^^ e9r) i)
        (if i < 31 then bitAt d (i + 1) ^^^ bitAt (e9l ^^^ e9r) (i + 1) else 0)
        (if bitAt (e9l ^^^ e9r) i = 1 && i < 31 then 0 else 1) st &&&
        (1 <<< carryAt t11 chl (i + 1))) ≠ 0 := by
      unfold step11DpStep
      have hc_lt : c < 2 := carryAt_le_one t11 chl i
      have htry : ((if (st &&& (1 <<< c)) = 0 then 0
          else if (if bitAt (e9l ^^^ e9r) i = 1 && i < 31 then 0 else 1) = 0 then
            step11One (bitAt t11 i) (bitAt e10l i) (bitAt e10r i) (bitAt e8l i) (bitAt e8r i)
              (if i < 31 then bitAt d (i + 1) ^^^ bitAt (e9l ^^^ e9r) (i + 1) else 0)
              (bitAt (e9l ^^^ e9r) i) c
          else
            step11One (bitAt t11 i) (bitAt e10l i) (bitAt e10r i) (bitAt e8l i) (bitAt e8r i) 0
              (bitAt (e9l ^^^ e9r) i) c |||
            step11One (bitAt t11 i) (bitAt e10l i) (bitAt e10r i) (bitAt e8l i) (bitAt e8r i) 1
              (bitAt (e9l ^^^ e9r) i) c) &&&
          (1 <<< carryAt t11 chl (i + 1))) ≠ 0 := by
        simp only [hst, ↓reduceIte]
        by_cases hf : bitAt (e9l ^^^ e9r) i = 1 ∧ i < 31
        · obtain ⟨hxi1, hi31⟩ := hf
          simp only [hxi1, hi31, decide_true, Bool.and_self, ↓reduceIte]
          -- Prove bitAt e9l i = bitAt d (i+1) ^^^ bitAt (e9l^^^e9r) (i+1)!
          have hnc_eq : bitAt d (i + 1) ^^^ bitAt (e9l ^^^ e9r) (i + 1) = bitAt e9l i := by
            have ⟨ha1, hc1⟩ := bitAt_add_and_carry e9l d i
            have ⟨ha2, _⟩ := bitAt_add_and_carry e9l d (i + 1)
            have hb1 : bitAt (e9l + d) i = bitAt e9r i := by
              rw [← hsum, hM, bitAt_mod_lt (e9l + d) 32 i hi_lt]
            have hb2 : bitAt (e9l + d) (i + 1) = bitAt e9r (i + 1) := by
              rw [← hsum, hM, bitAt_mod_lt (e9l + d) 32 (i + 1) (by omega)]
            rw [hb1] at ha1; rw [hb2] at ha2
            have hl1 := bitAt_lt_two e9l i; have hr1 := bitAt_lt_two e9r i
            have hd1 := bitAt_lt_two d i; have hci1 := carryAt_le_one e9l d i
            have hl2 := bitAt_lt_two e9l (i + 1); have hr2 := bitAt_lt_two e9r (i + 1)
            have hd2 := bitAt_lt_two d (i + 1); have hci2 := carryAt_le_one e9l d (i + 1)
            rw [bitAt_xor] at hxi1 ⊢
            have hcar_eq : carryAt e9l d (i + 1) = bitAt e9l i := by
              rw [hc1]
              rcases (show bitAt e9l i = 0 ∨ bitAt e9l i = 1 by omega) with x1 | x1 <;>
              rcases (show bitAt e9r i = 0 ∨ bitAt e9r i = 1 by omega) with x2 | x2 <;>
              rcases (show bitAt d i = 0 ∨ bitAt d i = 1 by omega) with x3 | x3 <;>
              rcases (show carryAt e9l d i = 0 ∨ carryAt e9l d i = 1 by omega) with x4 | x4 <;>
              simp [x1, x2, x3, x4] at hxi1 ha1 ⊢
            rw [← hcar_eq]
            rcases (show bitAt e9l (i + 1) = 0 ∨ bitAt e9l (i + 1) = 1 by omega) with x1 | x1 <;>
            rcases (show bitAt e9r (i + 1) = 0 ∨ bitAt e9r (i + 1) = 1 by omega) with x2 | x2 <;>
            rcases (show bitAt d (i + 1) = 0 ∨ bitAt d (i + 1) = 1 by omega) with x3 | x3 <;>
            rcases (show carryAt e9l d (i + 1) = 0 ∨ carryAt e9l d (i + 1) = 1 by omega) with x4 | x4 <;>
            simp [x1, x2, x3, x4] at ha2 ⊢
          rw [hnc_eq]; rwa [hxi1] at hone
        · simp [hf]
          have hli := bitAt_lt_two e9l i
          rcases (show bitAt e9l i = 0 ∨ bitAt e9l i = 1 by omega) with h0 | h1
          · rw [h0] at hone; exact mask_bit_or_l hone
          · rw [h1] at hone; exact mask_bit_or_r hone
      rcases (show c = 0 ∨ c = 1 by omega) with hc0 | hc1
      · rw [hc0] at htry; exact mask_bit_or_l htry
      · rw [hc1] at htry; exact mask_bit_or_r htry
    exact ih (i + 1) _ (by omega) hnext

private theorem step11DpOk_sound (d e10l e10r e9l e9r e8l e8r dw11 de11 : Nat)
    (hl : e9l < M32) (hr : e9r < M32)
    (hdiff : sub32 e9r e9l = d % M32)
    (h11 : step11Eq e10l e10r e9l e9r e8l e8r dw11 de11) :
    step11DpOk d e10l e10r e8l e8r dw11 de11 (e9l ^^^ e9r) = true := by
  unfold step11DpOk
  exact step11DpAux_sound d e10l e10r e9l e9r e8l e8r dw11 de11 hl hr hdiff h11 32 0 1
    (by omega) (by simp [carryAt_zero])

-- Constants for HYPER (86c0 / v9.1b)
private def hA4   : Nat := 0xd614219a
private def hA5   : Nat := 0x1fea9e05
private def hE8L  : Nat := 0xd2b083b0
private def hE8R  : Nat := 0x52b083b0
private def hE9L  : Nat := 0xb2d3f140
private def hE9R  : Nat := 0xa3c41100
private def hdE9  : Nat := 0xf0f01fc0
private def hxE9  : Nat := 0x1117e040
private def hE10L : Nat := 0x78c59f89
private def hE10R : Nat := 0xe636123e
private def hdW10 : Nat := 0x80000000
private def hdE10 : Nat := 0x6d7072b5
private def hdW11 : Nat := 0xebfbcaa8
private def hdE11 : Nat := 0xdcd80280
private def hxm11 : Nat := 0x14044aa8
private def hF    : Nat := 0xeae8071f
private def hQ    : Nat := 0x7b2d4edf
private def hIgn  : Nat := 0xc0c00000

-- ============================================================================
-- Section 4: Part B — Obstruction Theorems (Claim B Disproofs)
-- ============================================================================

-- Pure-Bool / GMP-only fast-kernel evaluators (zero Nat.bitwise / shiftLeft / shiftRight)
private def bitB (x i : Nat) : Bool := ((x / 2 ^ i) % 2) == 1

private theorem bitAt_eq_toNat_bitB (x i : Nat) :
    bitAt x i = (bitB x i).toNat := by
  rw [bitAt_eq_mod_div]
  unfold bitB
  have h : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show (x / 2 ^ i) % 2 = 0 ∨ (x / 2 ^ i) % 2 = 1 by omega) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem bitAt_xor_toNat (a b i : Nat) :
    bitAt (a ^^^ b) i = (xor (bitB a i) (bitB b i)).toNat := by
  rw [bitAt_xor, bitAt_eq_toNat_bitB a i, bitAt_eq_toNat_bitB b i]
  cases bitB a i <;> cases bitB b i <;> rfl

private theorem bitAt_and_toNat (a b i : Nat) :
    bitAt (a &&& b) i = (bitB a i && bitB b i).toNat := by
  rw [bitAt_and, bitAt_eq_toNat_bitB a i, bitAt_eq_toNat_bitB b i]
  cases bitB a i <;> cases bitB b i <;> rfl

private theorem bitAt_or_toNat (a b i : Nat) :
    bitAt (a ||| b) i = (bitB a i || bitB b i).toNat := by
  rw [bitAt_or, bitAt_eq_toNat_bitB a i, bitAt_eq_toNat_bitB b i]
  cases bitB a i <;> cases bitB b i <;> rfl

private def toBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: toBitsAux n (x / 2)

private def toBits32 (x : Nat) : List Bool := toBitsAux 32 x

private def ofBitsAux : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsAux bs

private theorem length_toBitsAux : ∀ n x, (toBitsAux n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [toBitsAux, length_toBitsAux n (x / 2)]

private theorem getD_toBitsAux : ∀ n x j, j < n →
    (toBitsAux n x).getD j false = bitB x j
  | 0, _, _, hj => by omega
  | n + 1, x, 0, _ => by simp [toBitsAux, bitB]
  | n + 1, x, j + 1, hj => by
    simp only [toBitsAux, List.getD_cons_succ]
    rw [getD_toBitsAux n (x / 2) j (by omega)]
    unfold bitB
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]

private theorem ofBitsAux_lt : ∀ bs, ofBitsAux bs < 2 ^ bs.length
  | [] => by simp [ofBitsAux]
  | b :: bs => by
    have ih := ofBitsAux_lt bs
    simp only [ofBitsAux, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem bitAt_ofBitsAux : ∀ bs j, j < bs.length →
    bitAt (ofBitsAux bs) j = (bs.getD j false).toNat
  | [], _, hj => by simp at hj
  | b :: bs, 0, _ => by
    rw [bitAt_eq_mod_div]
    simp only [ofBitsAux, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
    cases b <;> simp <;> omega
  | b :: bs, j + 1, hj => by
    rw [bitAt_eq_mod_div, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
    simp only [ofBitsAux, List.getD_cons_succ]
    have hdiv : (b.toNat + 2 * ofBitsAux bs) / 2 = ofBitsAux bs := by
      cases b <;> simp <;> omega
    rw [hdiv, ← bitAt_eq_mod_div]
    exact bitAt_ofBitsAux bs j (by simp at hj; omega)

private theorem ofBitsAux_eq_of_bits (bs : List Bool) (v : Nat)
    (hlen : bs.length = 32) (hv : v < M32)
    (hbits : ∀ j, j < 32 → bitAt v j = (bs.getD j false).toNat) :
    v = ofBitsAux bs := by
  have hM : M32 = 2 ^ 32 := by decide
  refine bitAt_zero_eq_of_eq v (ofBitsAux bs) 32 (hM ▸ hv) (hlen ▸ ofBitsAux_lt bs) (fun j hj => ?_)
  rw [hbits j hj, bitAt_ofBitsAux bs j (hlen ▸ hj)]

private def popList : List Bool → Nat
  | [] => 0
  | true :: bs => 1 + popList bs
  | false :: bs => popList bs

private theorem popAux_eq_popList : ∀ n x, popAux n x = popList (toBitsAux n x)
  | 0, _ => rfl
  | n + 1, x => by
    simp only [popAux, toBitsAux, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.and_one_is_mod]
    have ih := popAux_eq_popList n (x / 2)
    rw [ih]
    have h : x % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h0 | h1
    · simp [h0, popList]
    · simp [h1, popList]

private theorem pop32_eq_popList (x : Nat) : pop32 x = popList (toBits32 x) :=
  popAux_eq_popList 32 x

private def rotlList (r : Nat) (bs : List Bool) : List Bool :=
  bs.drop r ++ bs.take r

private def xorLists : List Bool → List Bool → List Bool
  | a :: as, b :: bs => xor a b :: xorLists as bs
  | _, _ => []

private def andLists : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a && b) :: andLists as bs
  | _, _ => []

private def orLists : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a || b) :: orLists as bs
  | _, _ => []

private def chLists : List Bool → List Bool → List Bool → List Bool
  | x :: xs, y :: ys, z :: zs => (if x then y else z) :: chLists xs ys zs
  | _, _, _ => []

private def notList : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: notList bs

private def s1Bits (bs : List Bool) : List Bool :=
  xorLists (xorLists (rotlList 6 bs) (rotlList 11 bs)) (rotlList 25 bs)

private theorem length_xorLists : ∀ as bs, (xorLists as bs).length = min as.length bs.length
  | [], _ => by simp [xorLists]
  | _ :: _, [] => by simp [xorLists]
  | _ :: as, _ :: bs => by simp [xorLists, length_xorLists as bs]

private theorem length_andLists : ∀ as bs, (andLists as bs).length = min as.length bs.length
  | [], _ => by simp [andLists]
  | _ :: _, [] => by simp [andLists]
  | _ :: as, _ :: bs => by simp [andLists, length_andLists as bs]

private theorem length_orLists : ∀ as bs, (orLists as bs).length = min as.length bs.length
  | [], _ => by simp [orLists]
  | _ :: _, [] => by simp [orLists]
  | _ :: as, _ :: bs => by simp [orLists, length_orLists as bs]

private theorem length_chLists : ∀ xs ys zs,
    (chLists xs ys zs).length = min xs.length (min ys.length zs.length)
  | [], _, _ => by simp [chLists]
  | _ :: _, [], _ => by simp [chLists]
  | _ :: _, _ :: _, [] => by simp [chLists]
  | _ :: xs, _ :: ys, _ :: zs => by simp [chLists, length_chLists xs ys zs]

private theorem length_notList : ∀ bs, (notList bs).length = bs.length
  | [] => rfl
  | _ :: bs => by simp [notList, length_notList bs]

private theorem getD_xorLists : ∀ as bs j, j < min as.length bs.length →
    (xorLists as bs).getD j false = xor (as.getD j false) (bs.getD j false)
  | [], _, _, hj => by simp at hj
  | _ :: _, [], _, hj => by simp at hj
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, j + 1, hj =>
    getD_xorLists as bs j (by simp at hj; omega)

private theorem getD_andLists : ∀ as bs j, j < min as.length bs.length →
    (andLists as bs).getD j false = (as.getD j false && bs.getD j false)
  | [], _, _, hj => by simp at hj
  | _ :: _, [], _, hj => by simp at hj
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, j + 1, hj =>
    getD_andLists as bs j (by simp at hj; omega)

private theorem getD_orLists : ∀ as bs j, j < min as.length bs.length →
    (orLists as bs).getD j false = (as.getD j false || bs.getD j false)
  | [], _, _, hj => by simp at hj
  | _ :: _, [], _, hj => by simp at hj
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, j + 1, hj =>
    getD_orLists as bs j (by simp at hj; omega)

private theorem getD_chLists : ∀ xs ys zs j, j < min xs.length (min ys.length zs.length) →
    (chLists xs ys zs).getD j false =
      if xs.getD j false then ys.getD j false else zs.getD j false
  | [], _, _, _, hj => by simp at hj
  | _ :: _, [], _, _, hj => by simp at hj
  | _ :: _, _ :: _, [], _, hj => by simp at hj
  | _ :: _, _ :: _, _ :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, _ :: zs, j + 1, hj =>
    getD_chLists xs ys zs j (by simp at hj; omega)

private theorem getD_notList : ∀ bs j, j < bs.length →
    (notList bs).getD j false = !(bs.getD j false)
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => rfl
  | _ :: bs, j + 1, hj => getD_notList bs j (by simp at hj; omega)

private theorem length_rotlList (r : Nat) (bs : List Bool) (hr : r ≤ bs.length) :
    (rotlList r bs).length = bs.length := by
  unfold rotlList
  simp [List.length_append, List.length_drop, List.length_take]
  omega

private theorem getD_rotlList (r : Nat) (bs : List Bool) (i : Nat)
    (hlen : bs.length = 32) (hr : r < 32) (hi : i < 32) :
    (rotlList r bs).getD i false = bs.getD ((i + r) % 32) false := by
  unfold rotlList
  have hdl : (bs.drop r).length = 32 - r := by simp [List.length_drop, hlen]
  have htl : (bs.take r).length = r := by simp [List.length_take, hlen]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases hlt : i < 32 - r
  · rw [ite_eq_left (by omega), List.getElem?_drop]
    have hm : (i + r) % 32 = i + r := Nat.mod_eq_of_lt (by omega)
    rw [hm, Nat.add_comm r i]
  · rw [ite_eq_right (by omega), hdl, List.getElem?_take_of_lt (by omega)]
    have hm : (i + r) % 32 = i - (32 - r) := by omega
    rw [hm]

private theorem length_s1Bits (bs : List Bool) (hlen : bs.length = 32) :
    (s1Bits bs).length = 32 := by
  unfold s1Bits
  rw [length_xorLists, length_xorLists,
      length_rotlList 6 bs (by omega), length_rotlList 11 bs (by omega),
      length_rotlList 25 bs (by omega), hlen]
  decide

private theorem getD_s1Bits (bs : List Bool) (i : Nat)
    (hlen : bs.length = 32) (hi : i < 32) :
    (s1Bits bs).getD i false =
      xor (xor (bs.getD ((i + 6) % 32) false) (bs.getD ((i + 11) % 32) false))
          (bs.getD ((i + 25) % 32) false) := by
  unfold s1Bits
  have h6 : (rotlList 6 bs).length = 32 := by rw [length_rotlList 6 bs (by omega), hlen]
  have h11 : (rotlList 11 bs).length = 32 := by rw [length_rotlList 11 bs (by omega), hlen]
  have h25 : (rotlList 25 bs).length = 32 := by rw [length_rotlList 25 bs (by omega), hlen]
  rw [getD_xorLists _ _ i (by rw [length_xorLists, h6, h11, h25]; omega),
      getD_xorLists _ _ i (by rw [h6, h11]; omega),
      getD_rotlList 6 bs i hlen (by decide) hi,
      getD_rotlList 11 bs i hlen (by decide) hi,
      getD_rotlList 25 bs i hlen (by decide) hi]

private theorem getD_toBits32 (x j : Nat) (hj : j < 32) :
    (toBits32 x).getD j false = bitB x j :=
  getD_toBitsAux 32 x j hj

private theorem length_toBits32 (x : Nat) : (toBits32 x).length = 32 :=
  length_toBitsAux 32 x

private theorem drop_toBits32 (v i : Nat) (hi : i < 32) :
    (toBits32 v).drop i = bitB v i :: (toBits32 v).drop (i + 1) := by
  have hlen : i < (toBits32 v).length := by rw [length_toBits32]; exact hi
  rw [List.drop_eq_getElem_cons hlen]
  congr 1
  have hg := getD_toBits32 v i hi
  simpa [List.getD_eq_getElem?_getD, hlen] using hg

private theorem getD_s1Bits_toBits32 (x i : Nat) (hi : i < 32) :
    ((s1Bits (toBits32 x)).getD i false).toNat = bitAt (S1_32 x) i := by
  rw [getD_s1Bits _ i (length_toBits32 x) hi,
      getD_toBits32 x _ (Nat.mod_lt _ (by decide)),
      getD_toBits32 x _ (Nat.mod_lt _ (by decide)),
      getD_toBits32 x _ (Nat.mod_lt _ (by decide))]
  unfold S1_32
  rw [bitAt_xor, bitAt_xor,
      bitAt_rotr32 x 6 i (by decide) hi,
      bitAt_rotr32 x 11 i (by decide) hi,
      bitAt_rotr32 x 25 i (by decide) hi,
      bitAt_eq_toNat_bitB x ((i + 6) % 32),
      bitAt_eq_toNat_bitB x ((i + 11) % 32),
      bitAt_eq_toNat_bitB x ((i + 25) % 32)]
  cases bitB x ((i + 6) % 32) <;>
  cases bitB x ((i + 11) % 32) <;>
  cases bitB x ((i + 25) % 32) <;> rfl

private theorem S1_32_eq_ofBits (x : Nat) :
    S1_32 x = ofBitsAux (s1Bits (toBits32 x)) :=
  ofBitsAux_eq_of_bits _ _ (length_s1Bits _ (length_toBits32 x)) (S1_32_lt x)
    (fun j hj => (getD_s1Bits_toBits32 x j hj).symm)

private theorem ch32_eq_ofBits (x y z : Nat) :
    ch32 x y z = ofBitsAux (chLists (toBits32 x) (toBits32 y) (toBits32 z)) := by
  have hx := length_toBits32 x
  have hy := length_toBits32 y
  have hz := length_toBits32 z
  refine ofBitsAux_eq_of_bits _ _ (by rw [length_chLists, hx, hy, hz]; rfl)
    (ch32_lt x y z) (fun j hj => ?_)
  rw [bitAt_ch32 x y z j hj,
      getD_chLists _ _ _ j (by rw [hx, hy, hz]; exact hj),
      getD_toBits32 x j hj, getD_toBits32 y j hj, getD_toBits32 z j hj,
      bitAt_eq_toNat_bitB x j, bitAt_eq_toNat_bitB y j, bitAt_eq_toNat_bitB z j]
  cases bitB x j <;> cases bitB y j <;> cases bitB z j <;> rfl

private theorem xor32_eq_ofBits (a b : Nat) (ha : a < M32) (hb : b < M32) :
    a ^^^ b = ofBitsAux (xorLists (toBits32 a) (toBits32 b)) := by
  have hla := length_toBits32 a
  have hlb := length_toBits32 b
  have hM : M32 = 2 ^ 32 := by decide
  refine ofBitsAux_eq_of_bits _ _ (by rw [length_xorLists, hla, hlb]; rfl)
    (hM ▸ Nat.xor_lt_two_pow (hM ▸ ha) (hM ▸ hb)) (fun j hj => ?_)
  rw [bitAt_xor_toNat a b j,
      getD_xorLists _ _ j (by rw [hla, hlb]; exact hj),
      getD_toBits32 a j hj, getD_toBits32 b j hj]

private theorem and32_eq_ofBits (a b : Nat) (ha : a < M32) :
    a &&& b = ofBitsAux (andLists (toBits32 a) (toBits32 b)) := by
  have hla := length_toBits32 a
  have hlb := length_toBits32 b
  refine ofBitsAux_eq_of_bits _ _ (by rw [length_andLists, hla, hlb]; rfl)
    (Nat.lt_of_le_of_lt Nat.and_le_left ha) (fun j hj => ?_)
  rw [bitAt_and_toNat a b j,
      getD_andLists _ _ j (by rw [hla, hlb]; exact hj),
      getD_toBits32 a j hj, getD_toBits32 b j hj]

private theorem or32_eq_ofBits (a b : Nat) (ha : a < M32) (hb : b < M32) :
    a ||| b = ofBitsAux (orLists (toBits32 a) (toBits32 b)) := by
  have hla := length_toBits32 a
  have hlb := length_toBits32 b
  have hM : M32 = 2 ^ 32 := by decide
  refine ofBitsAux_eq_of_bits _ _ (by rw [length_orLists, hla, hlb]; rfl)
    (hM ▸ Nat.or_lt_two_pow (hM ▸ ha) (hM ▸ hb)) (fun j hj => ?_)
  rw [bitAt_or_toNat a b j,
      getD_orLists _ _ j (by rw [hla, hlb]; exact hj),
      getD_toBits32 a j hj, getD_toBits32 b j hj]

private theorem not32_eq_ofBits (a : Nat) (ha : a < M32) :
    (M32 - 1) - a = ofBitsAux (notList (toBits32 a)) := by
  have hla := length_toBits32 a
  have hM : M32 = 2 ^ 32 := by decide
  have hnot : ∀ k, k < 32 → bitAt ((2 ^ 32 - 1) - a) k = 1 - bitAt a k := by
    have hsum : a + ((2 ^ 32 - 1) - a) = 2 ^ 32 - 1 := by omega
    have haux : ∀ m, m ≤ 32 → carryAt a ((2 ^ 32 - 1) - a) m = 0 ∧
        (∀ j, j < m → bitAt ((2 ^ 32 - 1) - a) j = 1 - bitAt a j) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨carryAt_zero _ _, fun _ hj => by omega⟩
      | succ m ih =>
        intro hm
        obtain ⟨hc, hprev⟩ := ih (by omega)
        have ⟨hb, hc'⟩ := bitAt_add_and_carry a ((2 ^ 32 - 1) - a) m
        rw [hsum, bitAt_all_ones 32 m (by omega), hc] at hb
        rw [hc] at hc'
        have ham := bitAt_lt_two a m
        have hym := bitAt_lt_two ((2 ^ 32 - 1) - a) m
        have hmeq : bitAt ((2 ^ 32 - 1) - a) m = 1 - bitAt a m := by omega
        refine ⟨by rw [hc', hmeq]; omega, fun j hj => ?_⟩
        by_cases hjm : j = m
        · subst hjm; exact hmeq
        · exact hprev j (by omega)
    exact (haux 32 (Nat.le_refl 32)).2
  refine ofBitsAux_eq_of_bits _ _ (by rw [length_notList]; exact hla)
    (by omega) (fun j hj => ?_)
  rw [hM, hnot j hj, getD_notList _ j (by rw [hla]; exact hj),
      getD_toBits32 a j hj, bitAt_eq_toNat_bitB a j]
  cases bitB a j <;> rfl

-- Pure-Bool 6-state automaton for Step 10 (zero Nat.bitwise / shifts)
private structure St10 where
  s00 : Bool
  s01 : Bool
  s10 : Bool
  s11 : Bool
  s20 : Bool
  s21 : Bool

private def St10.empty : St10 := ⟨false, false, false, false, false, false⟩
private def St10.init : St10 := ⟨false, false, true, false, false, false⟩
private def St10.any (s : St10) : Bool := s.s00 || s.s01 || s.s10 || s.s11 || s.s20 || s.s21

private def St10.or (a b : St10) : St10 :=
  ⟨a.s00 || b.s00, a.s01 || b.s01, a.s10 || b.s10,
   a.s11 || b.s11, a.s20 || b.s20, a.s21 || b.s21⟩

private def St10.has (s : St10) : Nat → Bool
  | 0 => s.s00
  | 1 => s.s01
  | 2 => s.s10
  | 3 => s.s11
  | 4 => s.s20
  | 5 => s.s21
  | _ => false

private def st10Single (nct : Nat) (di xi : Bool) : St10 :=
  if !xi then
    match nct, di with
    | 0, false => ⟨true, false, false, false, false, false⟩
    | 0, true  => ⟨false, true, false, false, false, false⟩
    | 1, false => ⟨false, false, true, false, false, false⟩
    | 1, true  => ⟨false, false, false, true, false, false⟩
    | 2, false => ⟨false, false, false, false, true, false⟩
    | 2, true  => ⟨false, false, false, false, false, true⟩
    | _, _     => St10.empty
  else
    match nct with
    | 0 => ⟨true, true, false, false, false, false⟩
    | 1 => ⟨false, false, true, true, false, false⟩
    | 2 => ⟨false, false, false, false, true, true⟩
    | _ => St10.empty

private def step10OneB (ti xi cc : Bool) (ct dOff : Nat) : St10 :=
  let u := ti.toNat + dOff + ct
  let di := (u % 2 == 1)
  if xor di cc == xi then st10Single (u / 2) di xi else St10.empty

private def step10CtCcB (ti xi optAll : Bool) (active : Bool) (ct : Nat) (cc : Bool) : St10 :=
  if !active then St10.empty
  else if optAll then
    (step10OneB ti xi cc ct 0).or ((step10OneB ti xi cc ct 1).or (step10OneB ti xi cc ct 2))
  else
    step10OneB ti xi cc ct 1

private def step10StepB (ti xi optAll : Bool) (st : St10) : St10 :=
  let r0 := (step10CtCcB ti xi optAll st.s00 0 false).or (step10CtCcB ti xi optAll st.s01 0 true)
  let r1 := (step10CtCcB ti xi optAll st.s10 1 false).or (step10CtCcB ti xi optAll st.s11 1 true)
  let r2 := (step10CtCcB ti xi optAll st.s20 2 false).or (step10CtCcB ti xi optAll st.s21 2 true)
  r0.or (r1.or r2)

private def step10BoolAux : List Bool → List Bool → List Bool → Nat → St10 → Bool
  | [], _, _, _, st => st.any
  | x :: xs, t :: ts, X :: Xs, i, st =>
    if !st.any then false
    else step10BoolAux xs ts Xs (i + 1) (step10StepB t X (x || i == 31) st)
  | _, _, _, _, st => st.any

-- Zero-Nat pure-Bool transition table equivalent to step10StepB
private def step10StepF (ti xi opt : Bool) (s : St10) : St10 :=
  if !opt then
    match ti, xi with
    | false, false => ⟨false, s.s01, s.s10, s.s21, false, false⟩
    | false, true  => let m1 := s.s11 || s.s20; ⟨s.s00, s.s00, m1, m1, false, false⟩
    | true,  false => ⟨false, false, s.s00, s.s11, s.s20, false⟩
    | true,  true  => let m1 := s.s01 || s.s10; ⟨false, false, m1, m1, s.s21, s.s21⟩
  else
    match ti, xi with
    | false, false => ⟨s.s00, s.s01 || s.s11, s.s00 || s.s10 || s.s20, s.s11 || s.s21, s.s20, false⟩
    | false, true  =>
      let m0 := s.s00 || s.s01 || s.s10
      let m1 := s.s01 || s.s10 || s.s11 || s.s20 || s.s21
      ⟨m0, m0, m1, m1, s.s21, s.s21⟩
    | true,  false => ⟨false, s.s01, s.s00 || s.s10, s.s01 || s.s11 || s.s21, s.s10 || s.s20, s.s21⟩
    | true,  true  =>
      let m1 := s.s00 || s.s01 || s.s10 || s.s11 || s.s20
      let m2 := s.s11 || s.s20 || s.s21
      ⟨s.s00, s.s00, m1, m1, m2, m2⟩

private theorem step10StepF_eq_B (ti xi opt : Bool) (s : St10) :
    step10StepF ti xi opt s = step10StepB ti xi opt s := by
  cases s with | mk s00 s01 s10 s11 s20 s21 =>
  have hnb : ∀ (c : Bool), (if (!c) = true then false else true) = c := by intro c; cases c <;> rfl
  have hite : ∀ (p : Prop) [Decidable p] (x y : St10),
      (if p then x else y) =
        ⟨if p then x.s00 else y.s00, if p then x.s01 else y.s01,
         if p then x.s10 else y.s10, if p then x.s11 else y.s11,
         if p then x.s20 else y.s20, if p then x.s21 else y.s21⟩ := by
    intro p _ x y; by_cases hp : p <;> simp [hp]
  cases ti <;> cases xi <;> cases opt <;>
  simp only [step10StepF, step10StepB, step10CtCcB, step10OneB, st10Single, St10.or,
             St10.empty, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
             Bool.toNat_false, Bool.toNat_true, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod,
             Nat.reduceDiv, Bool.xor_false, Bool.xor_true,
             show ((0 : Nat) == 1) = false from rfl, show ((1 : Nat) == 1) = true from rfl,
             show (false == false) = true from rfl, show (false == true) = false from rfl,
             show (true == false) = false from rfl, show (true == true) = true from rfl,
             hite, hnb, ite_self, Bool.false_or, Bool.or_false, Bool.or_self, Bool.or_assoc]

private def step10BoolAuxF : List Bool → List Bool → List Bool → Nat → St10 → Bool
  | [], _, _, _, st => st.any
  | x :: xs, t :: ts, X :: Xs, i, st =>
    if !st.any then false
    else step10BoolAuxF xs ts Xs (i + 1) (step10StepF t X (x || i == 31) st)
  | _, _, _, _, st => st.any

private theorem step10BoolAux_eq_F : ∀ xs ts Xs i st,
    step10BoolAux xs ts Xs i st = step10BoolAuxF xs ts Xs i st
  | [], _, _, _, _ => rfl
  | x :: xs, t :: ts, X :: Xs, i, st => by
    simp only [step10BoolAux, step10BoolAuxF]
    split
    · rfl
    · rw [← step10StepF_eq_B, step10BoolAux_eq_F]
  | _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _ => rfl

private theorem st10_has_or (a b : St10) (k : Nat) :
    (a.or b).has k = (a.has k || b.has k) := by
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ k => rfl

private theorem mask_bit_or_bool (a b k : Nat) :
    (((a ||| b) &&& (1 <<< k)) != 0) =
      (((a &&& (1 <<< k)) != 0) || ((b &&& (1 <<< k)) != 0)) := by
  rw [Nat.and_or_distrib_right]
  cases a &&& (1 <<< k) <;> cases b &&& (1 <<< k) <;> simp [Nat.or_eq_zero_iff]

private theorem mask_bit_eq_bool (j k : Nat) :
    (((1 <<< j) &&& (1 <<< k)) != 0) = (j == k) := by
  by_cases h : j = k
  · subst h
    have hne := mask_bit_self j
    have ht : (((1 <<< j) &&& (1 <<< j)) != 0) = true := bne_iff_ne.mpr hne
    rw [ht]
    exact Eq.symm (beq_iff_eq.mpr rfl)
  · have hbf : (j == k) = false := beq_false_of_ne h
    rw [hbf]
    have hz : (1 <<< j) &&& (1 <<< k) = 0 := by
      have hk : ∀ i, bitAt ((1 <<< j) &&& (1 <<< k)) i = 0 := fun i => by
        rw [bitAt_and, bitAt_eq_mod_div, bitAt_eq_mod_div, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
            Nat.one_mul, Nat.one_mul]
        by_cases h1 : i = j
        · subst h1
          have hne : i ≠ k := h
          by_cases hlt : i < k
          · have : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
            rw [this, Nat.mul_div_cancel_left _ (two_pow_pos i)]
            have h2d : 2 ∣ 2 ^ (k - i) := by
              have : k - i = (k - i - 1) + 1 := by omega
              rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
            rw [Nat.mod_eq_zero_of_dvd h2d]; simp
          · have : 2 ^ k < 2 ^ i := Nat.pow_lt_pow_right (by decide) (by omega)
            rw [Nat.div_eq_of_lt this]; simp
        · by_cases hlt : i < j
          · have : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← Nat.pow_add]; congr 1; omega
            rw [this, Nat.mul_div_cancel_left _ (two_pow_pos i)]
            have h2d : 2 ∣ 2 ^ (j - i) := by
              have : j - i = (j - i - 1) + 1 := by omega
              rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
            rw [Nat.mod_eq_zero_of_dvd h2d]; simp
          · have : 2 ^ j < 2 ^ i := Nat.pow_lt_pow_right (by decide) (by omega)
            rw [Nat.div_eq_of_lt this]; simp
      have hlt : (1 <<< j) &&& (1 <<< k) < 2 ^ (max j k + 1) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
        have hj' : 2 ^ j < 2 ^ (max j k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        exact Nat.lt_of_le_of_lt Nat.and_le_left hj'
      exact bitAt_zero_eq_of_eq _ 0 (max j k + 1) hlt (two_pow_pos _) (fun i _ => by
        rw [hk i, bitAt_eq_mod_div]; simp)
    simp [hz]

private theorem st10Single_has (nct : Nat) (di xi : Bool) (k : Nat)
    (hn : nct ≤ 2) (hk : k < 6) :
    (st10Single nct di xi).has k =
      if !xi then k == nct * 2 + di.toNat
      else (k == nct * 2) || (k == nct * 2 + 1) := by
  rcases (show nct = 0 ∨ nct = 1 ∨ nct = 2 by omega) with rfl | rfl | rfl <;>
  cases xi <;> cases di <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

private theorem step10One_eq_B (ti xi cc : Bool) (ct dOff : Nat) (k : Nat)
    (hct : ct ≤ 2) (hd : dOff ≤ 2) (hk : k < 6) :
    ((step10One ti.toNat xi.toNat cc.toNat ct dOff &&& (1 <<< k)) != 0) =
      (step10OneB ti xi cc ct dOff).has k := by
  unfold step10One step10OneB
  have h1 : (ti.toNat + dOff + ct) / 2 ≤ 2 := by cases ti <;> simp <;> omega
  have h2 : (ti.toNat + dOff + ct) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdi : ((ti.toNat + dOff + ct) % 2) = (((ti.toNat + dOff + ct) % 2 == 1) : Bool).toNat := by
    rcases (show (ti.toNat + dOff + ct) % 2 = 0 ∨ (ti.toNat + dOff + ct) % 2 = 1 by omega) with he | he <;>
      simp [he]
  have hxor : (((ti.toNat + dOff + ct) % 2 ^^^ cc.toNat) = xi.toNat) ↔
      ((xor ((ti.toNat + dOff + ct) % 2 == 1) cc == xi) = true) := by
    rw [hdi]
    cases ((ti.toNat + dOff + ct) % 2 == 1) <;> cases cc <;> cases xi <;> simp
  by_cases hcond : ((ti.toNat + dOff + ct) % 2 ^^^ cc.toNat) = xi.toNat
  · have hcondB : (xor ((ti.toNat + dOff + ct) % 2 == 1) cc == xi) = true := hxor.mp hcond
    simp only [hcond, hcondB, ↓reduceIte]
    rw [st10Single_has _ _ _ k h1 hk]
    have hbc : ∀ a b : Nat, (a == b) = (b == a) := fun a b => by
      by_cases hab : a = b
      · subst hab; rfl
      · have h1 : (a == b) = false := beq_false_of_ne hab
        have h2 : (b == a) = false := beq_false_of_ne (Ne.symm hab)
        rw [h1, h2]
    cases xi
    · simp only [Bool.toNat_false, Bool.not_false, ↓reduceIte]
      rw [hdi, mask_bit_eq_bool]
      simp only [show ∀ b : Bool, (b.toNat == 1) = b from fun b => by cases b <;> rfl]
      exact hbc _ _
    · simp only [Bool.toNat_true, show (1 : Nat) ≠ 0 by decide, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      rw [mask_bit_or_bool, mask_bit_eq_bool, mask_bit_eq_bool]
      rw [hbc ((ti.toNat + dOff + ct) / 2 * 2) k, hbc ((ti.toNat + dOff + ct) / 2 * 2 + 1) k]
  · have hcondB : (xor ((ti.toNat + dOff + ct) % 2 == 1) cc == xi) = false := by
      cases hh : (xor ((ti.toNat + dOff + ct) % 2 == 1) cc == xi)
      · rfl
      · exact False.elim (hcond (hxor.mpr hh))
    simp only [hcond, hcondB, ↓reduceIte, Bool.false_eq_true]
    have hempty : St10.empty.has k = false := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [hempty]

private theorem step10CtCc_eq_B (ti xi optAll : Bool) (st : Nat) (sb : St10)
    (ct : Nat) (cc : Bool) (k : Nat) (hct : ct ≤ 2) (hk : k < 6)
    (hinv : ∀ j, j < 6 → ((st &&& (1 <<< j)) != 0) = sb.has j) :
    ((step10CtCc ti.toNat xi.toNat optAll.toNat st ct cc.toNat &&& (1 <<< k)) != 0) =
      (step10CtCcB ti xi optAll (sb.has (ct * 2 + cc.toNat)) ct cc).has k := by
  have hidx : ct * 2 + cc.toNat < 6 := by cases cc <;> simp <;> omega
  unfold step10CtCc step10CtCcB
  have hact : ((st &&& (1 <<< (ct * 2 + cc.toNat))) = 0) = !(sb.has (ct * 2 + cc.toNat)) := by
    have := hinv (ct * 2 + cc.toNat) hidx
    cases hh : sb.has (ct * 2 + cc.toNat)
    · rw [hh] at this
      have hz : (st &&& (1 <<< (ct * 2 + cc.toNat))) = 0 := by simpa using this
      simp [hz]
    · rw [hh] at this
      have hnz : (st &&& (1 <<< (ct * 2 + cc.toNat))) ≠ 0 := by simpa using this
      simp [hnz]
  by_cases ha : sb.has (ct * 2 + cc.toNat) = false
  · have hzero : (st &&& (1 <<< (ct * 2 + cc.toNat))) = 0 := by simpa [ha] using hact
    simp only [hzero, ha, Bool.not_false, ↓reduceIte, Nat.zero_and, bne_self_eq_false]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hat : sb.has (ct * 2 + cc.toNat) = true := by
      cases hh : sb.has (ct * 2 + cc.toNat)
      · exact False.elim (ha hh)
      · rfl
    have hnz : (st &&& (1 <<< (ct * 2 + cc.toNat))) ≠ 0 := by
      have := hinv (ct * 2 + cc.toNat) hidx
      rw [hat] at this
      simpa using this
    simp only [hnz, hat, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    cases optAll
    · simp only [Bool.toNat_false, Nat.zero_ne_one, ↓reduceIte, Bool.false_eq_true]
      exact step10One_eq_B ti xi cc ct 1 k hct (by decide) hk
    · simp only [Bool.toNat_true, ↓reduceIte]
      rw [mask_bit_or_bool, mask_bit_or_bool, st10_has_or, st10_has_or,
          step10One_eq_B ti xi cc ct 0 k hct (by decide) hk,
          step10One_eq_B ti xi cc ct 1 k hct (by decide) hk,
          step10One_eq_B ti xi cc ct 2 k hct (by decide) hk,
          Bool.or_assoc]

private theorem step10Step_eq_B (ti xi optAll : Bool) (st : Nat) (sb : St10) (k : Nat) (hk : k < 6)
    (hinv : ∀ j, j < 6 → ((st &&& (1 <<< j)) != 0) = sb.has j) :
    ((step10DpStep ti.toNat xi.toNat optAll.toNat st &&& (1 <<< k)) != 0) =
      (step10StepB ti xi optAll sb).has k := by
  unfold step10DpStep step10StepB
  simp only [mask_bit_or_bool, st10_has_or]
  have h00 := step10CtCc_eq_B ti xi optAll st sb 0 false k (by decide) hk hinv
  have h01 := step10CtCc_eq_B ti xi optAll st sb 0 true  k (by decide) hk hinv
  have h10 := step10CtCc_eq_B ti xi optAll st sb 1 false k (by decide) hk hinv
  have h11 := step10CtCc_eq_B ti xi optAll st sb 1 true  k (by decide) hk hinv
  have h20 := step10CtCc_eq_B ti xi optAll st sb 2 false k (by decide) hk hinv
  have h21 := step10CtCc_eq_B ti xi optAll st sb 2 true  k (by decide) hk hinv
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h00 h01 h10 h11 h20 h21
  change ((step10CtCc ti.toNat xi.toNat optAll.toNat st 0 0 &&& 1 <<< k) != 0 ||
          (step10CtCc ti.toNat xi.toNat optAll.toNat st 0 1 &&& 1 <<< k) != 0 ||
          (step10CtCc ti.toNat xi.toNat optAll.toNat st 1 0 &&& 1 <<< k) != 0 ||
          (step10CtCc ti.toNat xi.toNat optAll.toNat st 1 1 &&& 1 <<< k) != 0 ||
          (step10CtCc ti.toNat xi.toNat optAll.toNat st 2 0 &&& 1 <<< k) != 0 ||
          (step10CtCc ti.toNat xi.toNat optAll.toNat st 2 1 &&& 1 <<< k) != 0) = _
  rw [h00, h01, h10, h11, h20, h21]
  simp only [St10.has, Bool.or_assoc]

private theorem step10_mask_lt64 (st : Nat) (hlt : st < 64) :
    (st != 0) = true ↔ ∃ j, j < 6 ∧ ((st &&& (1 <<< j)) != 0) = true := by
  constructor
  · intro hne
    have hnz : st ≠ 0 := by simpa using hne
    obtain ⟨j, hj⟩ := exists_bit_one hnz
    have hj6 : j < 6 := by
      cases Nat.lt_or_ge j 6 with
      | inl h => exact h
      | inr hge =>
        have hdiv : st / 2 ^ j = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (n := 2) (by decide) hge))
        rw [bitAt_eq_mod_div, hdiv] at hj
        simp at hj
    refine ⟨j, hj6, ?_⟩
    have hand : bitAt (st &&& (1 <<< j)) j = 1 := by
      rw [bitAt_and, hj, bitAt_eq_mod_div, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.div_self (two_pow_pos j)]; rfl
    have hne' : st &&& (1 <<< j) ≠ 0 := fun hz => by
      rw [hz, bitAt_eq_mod_div] at hand; simp at hand
    simpa using hne'
  · intro ⟨j, _, hj⟩
    have hne : st &&& (1 <<< j) ≠ 0 := by simpa using hj
    have hst : st ≠ 0 := fun hz => by rw [hz] at hne; simp at hne
    simpa using hst

private theorem step10One_lt64 (ti xi cc ct dOff : Nat) (hct : ct ≤ 2) (hd : dOff ≤ 2) (hti : ti < 2) :
    step10One ti xi cc ct dOff < 64 := by
  unfold step10One
  dsimp only
  have h1 : (ti + dOff + ct) / 2 ≤ 2 := by omega
  have h2 : (ti + dOff + ct) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hA : (ti + dOff + ct) % 2 ^^^ cc = xi
  · simp only [hA, ↓reduceIte]
    by_cases hB : xi = 0
    · simp only [hB, ↓reduceIte]
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) (show (ti + dOff + ct) / 2 * 2 + (ti + dOff + ct) % 2 < 6 by omega)
    · simp only [hB, ↓reduceIte]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
      have ha : 2 ^ ((ti + dOff + ct) / 2 * 2) < 2 ^ 6 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hb : 2 ^ ((ti + dOff + ct) / 2 * 2 + 1) < 2 ^ 6 := Nat.pow_lt_pow_right (by decide) (by omega)
      exact Nat.or_lt_two_pow ha hb
  · simp only [hA, ↓reduceIte]; show 0 < 64; decide

private theorem step10CtCc_lt64 (ti xi optAll st ct cc : Nat) (hct : ct ≤ 2) (hti : ti < 2) :
    step10CtCc ti xi optAll st ct cc < 64 := by
  unfold step10CtCc
  by_cases h1 : (st &&& (1 <<< (ct * 2 + cc))) = 0
  · simp only [h1, ↓reduceIte]; decide
  · simp only [h1, ↓reduceIte]
    by_cases h2 : optAll = 1
    · simp only [h2, ↓reduceIte]
      have ha : step10One ti xi cc ct 0 < 2 ^ 6 := step10One_lt64 ti xi cc ct 0 hct (by decide) hti
      have hb : step10One ti xi cc ct 1 < 2 ^ 6 := step10One_lt64 ti xi cc ct 1 hct (by decide) hti
      have hc : step10One ti xi cc ct 2 < 2 ^ 6 := step10One_lt64 ti xi cc ct 2 hct (by decide) hti
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow ha hb) hc
    · simp only [h2, ↓reduceIte]
      exact step10One_lt64 ti xi cc ct 1 hct (by decide) hti

private theorem step10DpStep_lt64 (ti xi optAll st : Nat) (hti : ti < 2) :
    step10DpStep ti xi optAll st < 64 := by
  unfold step10DpStep
  have h00 : step10CtCc ti xi optAll st 0 0 < 2 ^ 6 := step10CtCc_lt64 ti xi optAll st 0 0 (by decide) hti
  have h01 : step10CtCc ti xi optAll st 0 1 < 2 ^ 6 := step10CtCc_lt64 ti xi optAll st 0 1 (by decide) hti
  have h10 : step10CtCc ti xi optAll st 1 0 < 2 ^ 6 := step10CtCc_lt64 ti xi optAll st 1 0 (by decide) hti
  have h11 : step10CtCc ti xi optAll st 1 1 < 2 ^ 6 := step10CtCc_lt64 ti xi optAll st 1 1 (by decide) hti
  have h20 : step10CtCc ti xi optAll st 2 0 < 2 ^ 6 := step10CtCc_lt64 ti xi optAll st 2 0 (by decide) hti
  have h21 : step10CtCc ti xi optAll st 2 1 < 2 ^ 6 := step10CtCc_lt64 ti xi optAll st 2 1 (by decide) hti
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h00 h01) h10) h11) h20) h21

private theorem st10_any_iff (sb : St10) :
    sb.any = true ↔ ∃ j, j < 6 ∧ sb.has j = true := by
  cases sb with | mk a b c d e f =>
  unfold St10.any St10.has
  constructor
  · intro h
    cases a; cases b; cases c; cases d; cases e; cases f
    all_goals first
      | (exact ⟨0, by decide, rfl⟩)
      | (exact ⟨1, by decide, rfl⟩)
      | (exact ⟨2, by decide, rfl⟩)
      | (exact ⟨3, by decide, rfl⟩)
      | (exact ⟨4, by decide, rfl⟩)
      | (exact ⟨5, by decide, rfl⟩)
      | (exact Bool.noConfusion h)
  · rintro ⟨j, hj, htrue⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all

private theorem st10_ne_zero_eq_any (st : Nat) (sb : St10) (hlt : st < 64)
    (hinv : ∀ j, j < 6 → ((st &&& (1 <<< j)) != 0) = sb.has j) :
    (st != 0) = sb.any := by
  apply Bool.eq_iff_iff.mpr
  rw [step10_mask_lt64 st hlt, st10_any_iff]
  constructor
  · rintro ⟨j, hj, ht⟩; exact ⟨j, hj, by rwa [← hinv j hj]⟩
  · rintro ⟨j, hj, ht⟩; exact ⟨j, hj, by rwa [hinv j hj]⟩

private theorem step10DpAux_eq_bool (x T X : Nat) :
    ∀ n i st sb, i + n = 32 → st < 64 →
      (∀ j, j < 6 → ((st &&& (1 <<< j)) != 0) = sb.has j) →
      step10DpAux x T X n i st =
        step10BoolAux ((toBits32 x).drop i) ((toBits32 T).drop i)
          ((toBits32 X).drop i) i sb
  | 0, i, st, sb, hin, hlt, hinv => by
    have hi32 : i = 32 := by omega
    subst hi32
    have hdx : (toBits32 x).drop 32 = [] := by
      simp [List.drop_eq_nil_iff, length_toBits32]
    simp only [step10DpAux, hdx, step10BoolAux]
    exact st10_ne_zero_eq_any st sb hlt hinv
  | n + 1, i, st, sb, hin, hlt, hinv => by
    have hi_lt : i < 32 := by omega
    have hnz_eq := st10_ne_zero_eq_any st sb hlt hinv
    simp only [step10DpAux, drop_toBits32 x i hi_lt, drop_toBits32 T i hi_lt,
               drop_toBits32 X i hi_lt, step10BoolAux]
    by_cases hst0 : st = 0
    · have ha : sb.any = false := by rw [← hnz_eq, hst0]; rfl
      simp [hst0, ha]
    · have ha : sb.any = true := by rw [← hnz_eq]; simpa using hst0
      simp only [hst0, ha, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      have hopt : (if bitAt x i = 1 || i = 31 then 1 else 0) = (bitB x i || i == 31).toNat := by
        rw [bitAt_eq_toNat_bitB x i]
        cases bitB x i <;> by_cases h31 : i = 31
        · simp [h31]
        · have hb31 : (i == 31) = false := beq_false_of_ne h31
          simp [h31, hb31]
        · simp [h31]
        · simp [h31]
      rw [hopt, bitAt_eq_toNat_bitB T i, bitAt_eq_toNat_bitB X i]
      exact step10DpAux_eq_bool x T X n (i + 1) _ _ (by omega)
        (step10DpStep_lt64 _ _ _ _ (by cases bitB T i <;> decide))
        (fun j hj => step10Step_eq_B (bitB T i) (bitB X i) (bitB x i || i == 31) st sb j hj hinv)

private theorem step10DpOk_eq_bool (x T : Nat) (tb : List Bool) (htb : tb = toBits32 T) :
    step10DpOk x T =
      let xb := toBits32 x
      step10BoolAux xb tb (s1Bits xb) 0 St10.init := by
  unfold step10DpOk
  have hS1bits : toBits32 (S1_32 x) = s1Bits (toBits32 x) := by
    refine List.ext_getElem (by rw [length_toBits32, length_s1Bits _ (length_toBits32 x)])
      (fun i h1 h2 => ?_)
    have hi : i < 32 := by rw [length_toBits32] at h1; exact h1
    have hl := getD_toBits32 (S1_32 x) i hi
    have hr := getD_s1Bits_toBits32 x i hi
    have heq : (toBits32 (S1_32 x)).getD i false = (s1Bits (toBits32 x)).getD i false := by
      have hnt : ((toBits32 (S1_32 x)).getD i false).toNat = ((s1Bits (toBits32 x)).getD i false).toNat := by
        rw [hl, ← bitAt_eq_toNat_bitB, hr]
      cases hA : (toBits32 (S1_32 x)).getD i false <;>
      cases hB : (s1Bits (toBits32 x)).getD i false
      · rfl
      · rw [hA, hB] at hnt; exact absurd hnt (by decide)
      · rw [hA, hB] at hnt; exact absurd hnt (by decide)
      · rfl
    simpa [List.getD_eq_getElem?_getD, h1, h2] using heq
  rw [step10DpAux_eq_bool x T (S1_32 x) 32 0 (1 <<< 2) St10.init (by omega) (by decide)
      (fun j hj => by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rfl)]
  rw [hS1bits, htb]
  simp only [List.drop_zero]

-- Fast 32-step DP for exact reachable-mask counts (O(32 * maxHw), zero Nat.bitwise)
private def countXe9Aux (d maxHw : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | n + 1, i, c, hw =>
    let di := bitAt d i
    let xbi := di ^^^ c
    let nhw := hw + xbi
    if nhw > maxHw then 0
    else if xbi = 0 then
      countXe9Aux d maxHw n (i + 1) di nhw
    else
      countXe9Aux d maxHw n (i + 1) 0 nhw +
      countXe9Aux d maxHw n (i + 1) 1 nhw

private theorem length_genXe9Aux (d maxHw : Nat) :
    ∀ n i c x hw, (genXe9Aux d maxHw n i c x hw).length = countXe9Aux d maxHw n i c hw
  | 0, _, _, _, _ => rfl
  | n + 1, i, c, x, hw => by
    simp only [genXe9Aux, countXe9Aux]
    split
    · rfl
    · split
      · exact length_genXe9Aux d maxHw n (i + 1) _ _ _
      · rw [List.length_append, length_genXe9Aux, length_genXe9Aux]

private def countDpStep (di : Bool) (maxHw : Nat) (next0 next1 : List Nat) :
    Nat → List Nat × List Nat
  | 0 => ([], [])
  | m + 1 =>
    let hw := maxHw + 1 - (m + 1)
    let v0 :=
      let xbi := di
      let nhw := if xbi then hw + 1 else hw
      if nhw > maxHw then 0
      else if !xbi then (if di then next1 else next0).getD nhw 0
      else next0.getD nhw 0 + next1.getD nhw 0
    let v1 :=
      let xbi := !di
      let nhw := if xbi then hw + 1 else hw
      if nhw > maxHw then 0
      else if !xbi then (if di then next1 else next0).getD nhw 0
      else next0.getD nhw 0 + next1.getD nhw 0
    let (r0, r1) := countDpStep di maxHw next0 next1 m
    (v0 :: r0, v1 :: r1)

private def countDpAux (maxHw : Nat) : List Bool → List Nat × List Nat
  | [] => (List.replicate (maxHw + 1) 1, List.replicate (maxHw + 1) 1)
  | di :: drest =>
    let (n0, n1) := countDpAux maxHw drest
    countDpStep di maxHw n0 n1 (maxHw + 1)

private theorem getD_countDpStep (di : Bool) (maxHw : Nat) (n0 n1 : List Nat) :
    ∀ k hw, k ≤ maxHw + 1 → hw < k →
      (countDpStep di maxHw n0 n1 k).1.getD hw 0 =
        (let nhw := if di then (maxHw + 1 - k + hw) + 1 else (maxHw + 1 - k + hw)
         if nhw > maxHw then 0
         else if !di then (if di then n1 else n0).getD nhw 0
         else n0.getD nhw 0 + n1.getD nhw 0) ∧
      (countDpStep di maxHw n0 n1 k).2.getD hw 0 =
        (let nhw := if !di then (maxHw + 1 - k + hw) + 1 else (maxHw + 1 - k + hw)
         if nhw > maxHw then 0
         else if di then (if di then n1 else n0).getD nhw 0
         else n0.getD nhw 0 + n1.getD nhw 0)
  | 0, _, _, hlt => by omega
  | k + 1, 0, _, _ => by
    simp [countDpStep]
  | k + 1, hw + 1, hk, hlt => by
    simp only [countDpStep, List.getD_cons_succ]
    have ih := getD_countDpStep di maxHw n0 n1 k hw (by omega) (by omega)
    have hidx : maxHw + 1 - k + hw = maxHw + 1 - (k + 1) + (hw + 1) := by omega
    rw [hidx] at ih
    exact ih

private theorem countDp_eq (d maxHw : Nat) :
    ∀ n i c hw, i + n = 32 → c < 2 → hw ≤ maxHw →
      countXe9Aux d maxHw n i c hw =
        (if c = 0 then (countDpAux maxHw ((toBits32 d).drop i)).1
         else (countDpAux maxHw ((toBits32 d).drop i)).2).getD hw 0
  | 0, i, c, hw, hin, _, hhw => by
    have hi32 : i = 32 := by omega
    subst hi32
    have hdrop : (toBits32 d).drop 32 = [] := by
      simp [List.drop_eq_nil_iff, toBits32, length_toBitsAux]
    simp [countXe9Aux, hdrop, countDpAux, List.getD_eq_getElem?_getD,
          Nat.lt_succ_of_le hhw]
  | n + 1, i, c, hw, hin, hc, hhw => by
    have hi_lt : i < 32 := by omega
    simp only [countXe9Aux, drop_toBits32 d i hi_lt, countDpAux]
    have hstep := getD_countDpStep (bitB d i) maxHw
      (countDpAux maxHw ((toBits32 d).drop (i + 1))).1
      (countDpAux maxHw ((toBits32 d).drop (i + 1))).2
      (maxHw + 1) hw (Nat.le_refl _) (Nat.lt_succ_of_le hhw)
    have hsub : maxHw + 1 - (maxHw + 1) + hw = hw := by omega
    rw [hsub] at hstep
    rw [bitAt_eq_toNat_bitB d i]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · simp only [↓reduceIte, hstep.1]
      cases hd : bitB d i
      · simp only [Bool.toNat_false, Bool.not_false, ↓reduceIte]
        have hxor : (0 ^^^ 0 : Nat) = 0 := rfl
        have hnhw : hw + 0 = hw := Nat.add_zero hw
        have hnotgt : ¬ (hw > maxHw) := by omega
        simp only [hxor, hnhw, hnotgt, ↓reduceIte]
        have hrec := countDp_eq d maxHw n (i + 1) 0 hw (by omega) (by decide) hhw
        simp only [↓reduceIte] at hrec
        rw [hrec]
        simp [show ¬ (maxHw < hw) by omega]
      · simp only [Bool.toNat_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
        have hxor : (1 ^^^ 0 : Nat) = 1 := rfl
        have hne : (1 : Nat) ≠ 0 := by decide
        simp only [hxor, hne, ↓reduceIte]
        by_cases hgt : hw + 1 > maxHw
        · simp [hgt]
        · simp only [hgt, ↓reduceIte]
          rw [countDp_eq d maxHw n (i + 1) 0 (hw + 1) (by omega) (by decide) (by omega),
              countDp_eq d maxHw n (i + 1) 1 (hw + 1) (by omega) (by decide) (by omega)]
          simp
    · simp only [Nat.one_ne_zero, ↓reduceIte, hstep.2]
      cases hd : bitB d i
      · simp only [Bool.toNat_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        have hxor : (0 ^^^ 1 : Nat) = 1 := rfl
        have hne : (1 : Nat) ≠ 0 := by decide
        simp only [hxor, hne, ↓reduceIte]
        by_cases hgt : hw + 1 > maxHw
        · simp [hgt]
        · simp only [hgt, ↓reduceIte]
          rw [countDp_eq d maxHw n (i + 1) 0 (hw + 1) (by omega) (by decide) (by omega),
              countDp_eq d maxHw n (i + 1) 1 (hw + 1) (by omega) (by decide) (by omega)]
          simp
      · simp only [Bool.toNat_true, Bool.not_true, ↓reduceIte]
        have hxor : (1 ^^^ 1 : Nat) = 0 := rfl
        have hnhw : hw + 0 = hw := Nat.add_zero hw
        have hnotgt : ¬ (hw > maxHw) := by omega
        simp only [hxor, hnhw, hnotgt, ↓reduceIte]
        have hrec := countDp_eq d maxHw n (i + 1) 1 hw (by omega) (by decide) hhw
        simp only [Nat.one_ne_zero, ↓reduceIte] at hrec
        rw [hrec]
        simp [show ¬ (maxHw < hw) by omega]

private def countXe9Fast (d maxHw : Nat) : Nat :=
  (countDpAux maxHw (toBits32 d)).1.getD 0 0

private theorem length_genXe9_eq_fast (d maxHw : Nat) :
    (genXe9 d maxHw).length = countXe9Fast d maxHw := by
  unfold genXe9 countXe9Fast
  rw [length_genXe9Aux, countDp_eq d maxHw 32 0 0 0 (by omega) (by decide) (Nat.zero_le _)]
  simp

-- Zero-bitwise genXe9B for small exact list equality
private def genXe9B (maxHw : Nat) : List Bool → Bool → Nat → Nat → Nat → List Nat
  | [], _, _, x, _ => [x]
  | di :: drest, c, p, x, hw =>
    let xbi := xor di c
    let nx := if xbi then x + p else x
    let nhw := if xbi then hw + 1 else hw
    if nhw > maxHw then []
    else if !xbi then
      genXe9B maxHw drest di (p * 2) nx nhw
    else
      genXe9B maxHw drest false (p * 2) nx nhw ++
      genXe9B maxHw drest true (p * 2) nx nhw

private theorem nx_eq_add_pow (x i : Nat) (xbi : Bool) (hhi : x < 2 ^ i) :
    (x ||| (xbi.toNat <<< i)) = if xbi then x + 2 ^ i else x := by
  cases xbi
  · simp [Nat.zero_shiftLeft]
  · simp only [Bool.toNat_true, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
    refine bitAt_zero_eq_of_eq _ _ (i + 1)
      (Nat.or_lt_two_pow (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; have := two_pow_pos i; omega))
      (by rw [Nat.pow_succ]; omega) (fun j hj => ?_)
    rw [bitAt_or, bitAt_eq_mod_div (2 ^ i) j, bitAt_eq_mod_div (x + 2 ^ i) j, bitAt_eq_mod_div x j]
    by_cases hji : j = i
    · subst hji
      rw [Nat.div_eq_of_lt hhi, Nat.div_self (two_pow_pos j),
          Nat.add_div_right _ (two_pow_pos j), Nat.div_eq_of_lt hhi]; rfl
    · have hlt : j < i := by omega
      have hsub : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← Nat.pow_add]; congr 1; omega
      have h2d : 2 ∣ 2 ^ (i - j) := by
        have : i - j = (i - j - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hm1 : (2 ^ i / 2 ^ j) % 2 = 0 := by
        rw [hsub, Nat.mul_div_cancel_left _ (two_pow_pos j)]
        exact Nat.mod_eq_zero_of_dvd h2d
      have hm2 : (x + 2 ^ i) / 2 ^ j = x / 2 ^ j + 2 ^ (i - j) := by
        rw [hsub, Nat.add_mul_div_left _ _ (two_pow_pos j)]
      rw [hm1, Nat.or_zero, hm2, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2d, Nat.add_zero, Nat.mod_mod]

private theorem genXe9Aux_eq_B (d maxHw : Nat) :
    ∀ n i c x hw, i + n = 32 → c < 2 → x < 2 ^ i →
      genXe9Aux d maxHw n i c x hw =
        genXe9B maxHw ((toBits32 d).drop i) (c == 1) (2 ^ i) x hw
  | 0, i, _, x, _, hin, _, _ => by
    have hi32 : i = 32 := by omega
    subst hi32
    have hdrop : (toBits32 d).drop 32 = [] := by
      simp [List.drop_eq_nil_iff, toBits32, length_toBitsAux]
    simp [genXe9Aux, hdrop, genXe9B]
  | n + 1, i, c, x, hw, hin, hc, hx => by
    have hi_lt : i < 32 := by omega
    simp only [genXe9Aux, drop_toBits32 d i hi_lt, genXe9B, ← Nat.pow_succ]
    have hxbi_eq : bitAt d i ^^^ c = (xor (bitB d i) (c == 1)).toNat := by
      rw [bitAt_eq_toNat_bitB d i]
      cases bitB d i <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl
    rw [hxbi_eq, nx_eq_add_pow x i (xor (bitB d i) (c == 1)) hx]
    have hnx_lt : (if xor (bitB d i) (c == 1) then x + 2 ^ i else x) < 2 ^ (i + 1) := by
      rw [Nat.pow_succ]
      split <;> omega
    cases hxbi : xor (bitB d i) (c == 1)
    · simp only [Bool.toNat_false, Nat.add_zero, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      by_cases hgt : hw > maxHw
      · simp [hgt]
      · simp only [hgt, ↓reduceIte]
        rw [genXe9Aux_eq_B d maxHw n (i + 1) (bitAt d i) x hw (by omega) (bitAt_lt_two d i)
            (by rw [Nat.pow_succ]; omega)]
        have hbeq : (bitAt d i == 1) = bitB d i := by
          rw [bitAt_eq_toNat_bitB d i]; cases bitB d i <;> rfl
        rw [hbeq]
    · simp only [Bool.toNat_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      by_cases hgt : hw + 1 > maxHw
      · simp [hgt]
      · simp only [hgt, ↓reduceIte]
        rw [genXe9Aux_eq_B d maxHw n (i + 1) 0 (x + 2 ^ i) (hw + 1) (by omega) (by decide) (by rw [Nat.pow_succ]; omega),
            genXe9Aux_eq_B d maxHw n (i + 1) 1 (x + 2 ^ i) (hw + 1) (by omega) (by decide) (by rw [Nat.pow_succ]; omega)]
        rfl

-- Zero-bitwise DFS passing accumulated LSB-first bits `revX` directly to `p`
private def allXe9B (maxHw : Nat) (p : List Bool → Bool) :
    List Bool → Bool → List Bool → Nat → Bool
  | [], _, revX, _ => p revX.reverse
  | di :: drest, c, revX, hw =>
    let xbi := xor di c
    let nhw := if xbi then hw + 1 else hw
    if nhw > maxHw then true
    else if !xbi then
      allXe9B maxHw p drest di (xbi :: revX) nhw
    else
      allXe9B maxHw p drest false (xbi :: revX) nhw &&
      allXe9B maxHw p drest true (xbi :: revX) nhw

private theorem all_genXe9Aux_eq_B (d maxHw : Nat) (p : Nat → Bool) (pb : List Bool → Bool)
    (hp : ∀ x, x < M32 → p x = pb (toBits32 x)) :
    ∀ n i c x hw revX, i + n = 32 → c < 2 → x < 2 ^ i →
      revX.length = i →
      (∀ j, j < i → revX.reverse.getD j false = bitB x j) →
      (genXe9Aux d maxHw n i c x hw).all p =
        allXe9B maxHw pb ((toBits32 d).drop i) (c == 1) revX hw
  | 0, i, _, x, _, revX, hin, _, hx, hlen, hrev => by
    have hi32 : i = 32 := by omega
    subst hi32
    have hdrop : (toBits32 d).drop 32 = [] := by
      simp [List.drop_eq_nil_iff, toBits32, length_toBitsAux]
    simp only [genXe9Aux, List.all_cons, List.all_nil, Bool.and_true, hdrop, allXe9B]
    have hM : M32 = 2 ^ 32 := by decide
    rw [hp x (hM ▸ hx)]
    congr 1
    refine List.ext_getElem (by rw [length_toBits32, List.length_reverse, hlen]) (fun j h1 h2 => ?_)
    have hj : j < 32 := by rw [length_toBits32] at h1; exact h1
    have hl := getD_toBits32 x j hj
    have hr := hrev j hj
    have hcomb : (toBits32 x).getD j false = revX.reverse.getD j false := hl.trans hr.symm
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hcomb
    exact hcomb
  | n + 1, i, c, x, hw, revX, hin, hc, hx, hlen, hrev => by
    have hi_lt : i < 32 := by omega
    simp only [genXe9Aux, drop_toBits32 d i hi_lt, allXe9B]
    have hxbi_eq : bitAt d i ^^^ c = (xor (bitB d i) (c == 1)).toNat := by
      rw [bitAt_eq_toNat_bitB d i]
      cases bitB d i <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl
    rw [hxbi_eq, nx_eq_add_pow x i (xor (bitB d i) (c == 1)) hx]
    have hrev_step : ∀ (xbi : Bool) j, j < i + 1 →
        (xbi :: revX).reverse.getD j false = bitB (if xbi then x + 2 ^ i else x) j := by
      intro xbi j hj
      rw [List.reverse_cons]
      have hrl : revX.reverse.length = i := by rw [List.length_reverse, hlen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
      by_cases hlt : j < i
      · rw [ite_eq_left (by omega)]
        have h1 : revX.reverse.getD j false = bitB x j := hrev j hlt
        have h2 : bitB (if xbi then x + 2 ^ i else x) j = bitB x j := by
          cases xbi
          · rfl
          · simp only [↓reduceIte, bitB]
            have hsub : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← Nat.pow_add]; congr 1; omega
            have h2d : 2 ∣ 2 ^ (i - j) := by
              have : i - j = (i - j - 1) + 1 := by omega
              rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
            rw [hsub, Nat.add_mul_div_left _ _ (two_pow_pos j), Nat.add_mod,
                Nat.mod_eq_zero_of_dvd h2d, Nat.add_zero, Nat.mod_mod]
        rw [h2]; simpa [List.getD_eq_getElem?_getD] using h1
      · have hji : j = i := by omega
        subst hji
        rw [ite_eq_right (by omega), hrl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases xbi
        · simp [bitB, Nat.div_eq_of_lt hx]
        · simp [bitB, Nat.add_div_right _ (two_pow_pos j), Nat.div_eq_of_lt hx]
    cases hxbi : xor (bitB d i) (c == 1)
    · simp only [Bool.toNat_false, Nat.add_zero, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      by_cases hgt : hw > maxHw
      · simp [hgt]
      · simp only [hgt, ↓reduceIte]
        rw [all_genXe9Aux_eq_B d maxHw p pb hp n (i + 1) (bitAt d i) x hw (false :: revX)
            (by omega) (bitAt_lt_two d i) (by rw [Nat.pow_succ]; omega) (by simp [hlen])
            (fun j hj => by simpa [hxbi] using hrev_step false j hj)]
        have hbeq : (bitAt d i == 1) = bitB d i := by
          rw [bitAt_eq_toNat_bitB d i]; cases bitB d i <;> rfl
        rw [hbeq]
    · simp only [Bool.toNat_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      by_cases hgt : hw + 1 > maxHw
      · simp [hgt]
      · simp only [hgt, Nat.one_ne_zero, ↓reduceIte, List.all_append]
        rw [all_genXe9Aux_eq_B d maxHw p pb hp n (i + 1) 0 (x + 2 ^ i) (hw + 1) (true :: revX)
            (by omega) (by decide) (by rw [Nat.pow_succ]; omega) (by simp [hlen])
            (fun j hj => by simpa [hxbi] using hrev_step true j hj),
            all_genXe9Aux_eq_B d maxHw p pb hp n (i + 1) 1 (x + 2 ^ i) (hw + 1) (true :: revX)
            (by omega) (by decide) (by rw [Nat.pow_succ]; omega) (by simp [hlen])
            (fun j hj => by simpa [hxbi] using hrev_step true j hj)]
        simp only [show ((0 : Nat) == 1) = false from rfl,
                   show ((1 : Nat) == 1) = true from rfl]

private theorem genXe9_all_eq_B (d maxHw : Nat) (p : Nat → Bool) (pb : List Bool → Bool)
    (hp : ∀ x, x < M32 → p x = pb (toBits32 x)) :
    (genXe9 d maxHw).all p = allXe9B maxHw pb (toBits32 d) false [] 0 := by
  unfold genXe9
  exact all_genXe9Aux_eq_B d maxHw p pb hp 32 0 0 0 0 [] (by omega) (by decide) (by decide) rfl
    (fun _ hj => by omega)

private theorem toBits32_eq_iff (x y : Nat) (hx : x < M32) (hy : y < M32) :
    (x == y) = (toBits32 x == toBits32 y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; rw [h]
  · intro h
    have hM : M32 = 2 ^ 32 := by decide
    refine bitAt_zero_eq_of_eq x y 32 (hM ▸ hx) (hM ▸ hy) (fun j hj => ?_)
    rw [bitAt_eq_toNat_bitB x j, bitAt_eq_toNat_bitB y j,
        ← getD_toBitsAux 32 x j hj, ← getD_toBitsAux 32 y j hj]
    change ((toBits32 x).getD j false).toNat = ((toBits32 y).getD j false).toNat
    rw [h]

-- Fused pure-Bool bit-by-bit checker for Step 11 (2-state carry automaton + early pruning!)
private def step11OneB (ti e10li e10ri e8li e8ri e9li xbi c : Bool) : Bool × Bool :=
  let e9ri := xor e9li xbi
  let cl := if e10li then e9li else e8li
  let cr := if e10ri then e9ri else e8ri
  let s := ti.toNat + cl.toNat + c.toNat
  if (s % 2 == 1) == cr then
    if s / 2 == 0 then (true, false) else (false, true)
  else (false, false)

private def step11TryC (ti e10li e10ri e8li e8ri xbi fixi : Bool) (freeBit : Bool)
    (active : Bool) (c : Bool) : Bool × Bool :=
  if !active then (false, false)
  else if !freeBit then step11OneB ti e10li e10ri e8li e8ri fixi xbi c
  else
    let r0 := step11OneB ti e10li e10ri e8li e8ri false xbi c
    let r1 := step11OneB ti e10li e10ri e8li e8ri true  xbi c
    (r0.1 || r1.1, r0.2 || r1.2)

private def step11StepB (ti e10li e10ri e8li e8ri xbi fixi freeBit s0 s1 : Bool) : Bool × Bool :=
  let r0 := step11TryC ti e10li e10ri e8li e8ri xbi fixi freeBit s0 false
  let r1 := step11TryC ti e10li e10ri e8li e8ri xbi fixi freeBit s1 true
  (r0.1 || r1.1, r0.2 || r1.2)

private def checkStep11B (maxHw : Nat) :
    List Bool → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
    Nat → Bool → Nat → Bool → Bool → Bool → Bool
  | [], _, _, _, _, _, _, _, _, _, s0, s1, eq => (!s0 && !s1) || eq
  | di :: drest, t :: ts, e10l :: e10ls, e10r :: e10rs, e8l :: e8ls, e8r :: e8rs, tgt :: tgts,
    i, c, hw, s0, s1, eq =>
    if !s0 && !s1 then true
    else
      let xbi := xor di c
      let nhw := if xbi then hw + 1 else hw
      if nhw > maxHw then true
      else
        let neq := eq && (xbi == tgt)
        if !xbi then
          let (ns0, ns1) := step11StepB t e10l e10r e8l e8r false false true s0 s1
          checkStep11B maxHw drest ts e10ls e10rs e8ls e8rs tgts (i + 1) di nhw ns0 ns1 neq
        else
          let free := !(i < 31)
          let (ns0_0, ns1_0) := step11StepB t e10l e10r e8l e8r true false free s0 s1
          let (ns0_1, ns1_1) := step11StepB t e10l e10r e8l e8r true true  free s0 s1
          checkStep11B maxHw drest ts e10ls e10rs e8ls e8rs tgts (i + 1) false nhw ns0_0 ns1_0 neq &&
          checkStep11B maxHw drest ts e10ls e10rs e8ls e8rs tgts (i + 1) true  nhw ns0_1 ns1_1 neq
  | _, _, _, _, _, _, _, _, _, _, _, _, _ => true

private def checkStep11NoTargetB (maxHw : Nat) :
    List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
    Nat → Bool → Nat → Bool → Bool → Bool
  | [], _, _, _, _, _, _, _, _, s0, s1 => !s0 && !s1
  | di :: drest, t :: ts, e10l :: e10ls, e10r :: e10rs, e8l :: e8ls, e8r :: e8rs,
    i, c, hw, s0, s1 =>
    if !s0 && !s1 then true
    else
      let xbi := xor di c
      let nhw := if xbi then hw + 1 else hw
      if nhw > maxHw then true
      else if !xbi then
        let (ns0, ns1) := step11StepB t e10l e10r e8l e8r false false true s0 s1
        checkStep11NoTargetB maxHw drest ts e10ls e10rs e8ls e8rs (i + 1) di nhw ns0 ns1
      else
        let free := !(i < 31)
        let (ns0_0, ns1_0) := step11StepB t e10l e10r e8l e8r true false free s0 s1
        let (ns0_1, ns1_1) := step11StepB t e10l e10r e8l e8r true true  free s0 s1
        checkStep11NoTargetB maxHw drest ts e10ls e10rs e8ls e8rs (i + 1) false nhw ns0_0 ns1_0 &&
        checkStep11NoTargetB maxHw drest ts e10ls e10rs e8ls e8rs (i + 1) true  nhw ns0_1 ns1_1
  | _, _, _, _, _, _, _, _, _, _, _ => true

private theorem step11One_eq_B (ti e10li e10ri e8li e8ri e9li xbi c : Bool) :
    (((step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat e9li.toNat xbi.toNat c.toNat) &&& 1) != 0) =
      (step11OneB ti e10li e10ri e8li e8ri e9li xbi c).1 ∧
    (((step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat e9li.toNat xbi.toNat c.toNat) &&& 2) != 0) =
      (step11OneB ti e10li e10ri e8li e8ri e9li xbi c).2 := by
  unfold step11One step11OneB
  have hcl : (if e10li.toNat = 1 then e9li.toNat else e8li.toNat) = (if e10li then e9li else e8li).toNat := by
    cases e10li <;> simp
  have hcr : (if e10ri.toNat = 1 then e9li.toNat ^^^ xbi.toNat else e8ri.toNat) =
      (if e10ri then xor e9li xbi else e8ri).toNat := by
    cases e10ri <;> cases e9li <;> cases xbi <;> simp
  simp only [hcl, hcr]
  generalize (if e10li then e9li else e8li) = cl
  generalize (if e10ri then xor e9li xbi else e8ri) = cr
  cases ti <;> cases cl <;> cases c <;> cases cr <;> exact ⟨rfl, rfl⟩

private theorem step11Step_eq_B (ti e10li e10ri e8li e8ri xbi fixi freeBit s0 s1 : Bool) (st : Nat)
    (h0 : ((st &&& 1) != 0) = s0) (h1 : ((st &&& 2) != 0) = s1) :
    (((step11DpStep ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat
        xbi.toNat fixi.toNat freeBit.toNat st) &&& 1) != 0) =
      (step11StepB ti e10li e10ri e8li e8ri xbi fixi freeBit s0 s1).1 ∧
    (((step11DpStep ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat
        xbi.toNat fixi.toNat freeBit.toNat st) &&& 2) != 0) =
      (step11StepB ti e10li e10ri e8li e8ri xbi fixi freeBit s0 s1).2 := by
  unfold step11DpStep step11StepB step11TryC
  have h1s : (1 <<< 0 : Nat) = 1 := rfl
  have h2s : (1 <<< 1 : Nat) = 2 := rfl
  have ha0 : ((st &&& 1) = 0) = !s0 := by cases s0 <;> simp_all
  have ha1 : ((st &&& 2) = 0) = !s1 := by cases s1 <;> simp_all
  have htry : ∀ (c : Bool) (act : Bool),
      ((st &&& (1 <<< c.toNat)) = 0) = !act →
      ((((if (st &&& (1 <<< c.toNat)) = 0 then 0
          else if freeBit.toNat = 0 then
            step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat fixi.toNat xbi.toNat c.toNat
          else
            step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat 0 xbi.toNat c.toNat |||
            step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat 1 xbi.toNat c.toNat) &&& 1) != 0) =
        (step11TryC ti e10li e10ri e8li e8ri xbi fixi freeBit act c).1) ∧
      ((((if (st &&& (1 <<< c.toNat)) = 0 then 0
          else if freeBit.toNat = 0 then
            step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat fixi.toNat xbi.toNat c.toNat
          else
            step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat 0 xbi.toNat c.toNat |||
            step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat 1 xbi.toNat c.toNat) &&& 2) != 0) =
        (step11TryC ti e10li e10ri e8li e8ri xbi fixi freeBit act c).2) := by
    intro c act hact
    have h0' := step11One_eq_B ti e10li e10ri e8li e8ri fixi xbi c
    have hf' := step11One_eq_B ti e10li e10ri e8li e8ri false xbi c
    have ht' := step11One_eq_B ti e10li e10ri e8li e8ri true xbi c
    have ho1 : ∀ a b, (((a ||| b) &&& 1) != 0) = (((a &&& 1) != 0) || ((b &&& 1) != 0)) := fun a b =>
      mask_bit_or_bool a b 0
    have ho2 : ∀ a b, (((a ||| b) &&& 2) != 0) = (((a &&& 2) != 0) || ((b &&& 2) != 0)) := fun a b =>
      mask_bit_or_bool a b 1
    cases act
    · have hz : (st &&& (1 <<< c.toNat)) = 0 := by simpa using hact
      simp only [hz, ↓reduceIte, Nat.zero_and, bne_self_eq_false, step11TryC, Bool.not_false, and_self]
    · have hnz : (st &&& (1 <<< c.toNat)) ≠ 0 := by simpa using hact
      cases freeBit
      · simp only [hnz, ↓reduceIte, Bool.toNat_false, step11TryC, Bool.not_true, Bool.not_false,
                   Bool.false_eq_true, h0'.1, h0'.2, and_self]
      · simp only [Bool.toNat_false, Bool.toNat_true] at hf' ht'
        simp only [hnz, ↓reduceIte, Bool.toNat_true, Nat.one_ne_zero, step11TryC,
                   Bool.not_true, Bool.false_eq_true, ho1, ho2, hf'.1, hf'.2, ht'.1, ht'.2, and_self]
  have r0 := htry false s0 (by simpa [h1s] using ha0)
  have r1 := htry true  s1 (by simpa [h2s] using ha1)
  have h1s' : (1 <<< 0 : Nat) = 1 := rfl
  have h2s' : (1 <<< 1 : Nat) = 2 := rfl
  simp only [Bool.toNat_false, Bool.toNat_true, h1s', h2s'] at r0 r1
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [show (1 : Nat) = 1 <<< 0 from rfl, mask_bit_or_bool]
    simp only [h1s', h2s']
    rw [r0.1, r1.1]; rfl
  · dsimp only
    rw [show (2 : Nat) = 1 <<< 1 from rfl, mask_bit_or_bool]
    simp only [h1s', h2s']
    rw [r0.2, r1.2]; rfl

private theorem step11_one_lt4 (ti e10li e10ri e8li e8ri e9li xbi c : Bool) :
    step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat e9li.toNat xbi.toNat c.toNat < 4 := by
  unfold step11One
  dsimp only
  have hcl : (if e10li.toNat = 1 then e9li.toNat else e8li.toNat) < 2 := by
    cases e10li <;> cases e9li <;> cases e8li <;> decide
  have hdiv : (ti.toNat + (if e10li.toNat = 1 then e9li.toNat else e8li.toNat) + c.toNat) / 2 < 2 := by
    have : ti.toNat ≤ 1 := by cases ti <;> decide
    have : c.toNat ≤ 1 := by cases c <;> decide
    omega
  by_cases hcond :
      (ti.toNat + (if e10li.toNat = 1 then e9li.toNat else e8li.toNat) + c.toNat) % 2 =
      if e10ri.toNat = 1 then e9li.toNat ^^^ xbi.toNat else e8ri.toNat
  · simp only [hcond, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hdiv
  · simp only [hcond, ↓reduceIte]; show 0 < 4; decide

private theorem step11_step_lt4 (ti e10li e10ri e8li e8ri xbi fixi freeBit : Bool) (st : Nat) :
    step11DpStep ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat
      xbi.toNat fixi.toNat freeBit.toNat st < 4 := by
  unfold step11DpStep
  have htry : ∀ c : Bool,
      (if (st &&& (1 <<< c.toNat)) = 0 then 0
       else if freeBit.toNat = 0 then
         step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat fixi.toNat xbi.toNat c.toNat
       else
         step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat 0 xbi.toNat c.toNat |||
         step11One ti.toNat e10li.toNat e10ri.toNat e8li.toNat e8ri.toNat 1 xbi.toNat c.toNat) < 2 ^ 2 := by
    intro c
    split
    · decide
    · split
      · exact step11_one_lt4 ti e10li e10ri e8li e8ri fixi xbi c
      · exact Nat.or_lt_two_pow
          (step11_one_lt4 ti e10li e10ri e8li e8ri false xbi c)
          (step11_one_lt4 ti e10li e10ri e8li e8ri true  xbi c)
  exact Nat.or_lt_two_pow (htry false) (htry true)

private theorem step11_st_eq_bool (st : Nat) (s0 s1 : Bool) (hlt : st < 4)
    (h0 : ((st &&& 1) != 0) = s0) (h1 : ((st &&& 2) != 0) = s1) :
    (st != 0) = (s0 || s1) := by
  rcases (show st = 0 ∨ st = 1 ∨ st = 2 ∨ st = 3 by omega) with rfl | rfl | rfl | rfl <;>
    cases s0 <;> cases s1 <;> simp_all

private theorem genXe9Aux_bit_lt (d maxHw : Nat) :
    ∀ n i c x hw y, i + n = 32 → c < 2 → x < 2 ^ i →
      y ∈ genXe9Aux d maxHw n i c x hw →
      y < 2 ^ 32 ∧ (∀ j, j < i → bitB y j = bitB x j)
  | 0, i, _, x, _, y, hin, _, hx, hy => by
    have hi32 : i = 32 := by omega
    subst hi32
    simp only [genXe9Aux, List.mem_singleton] at hy; subst hy
    exact ⟨hx, fun _ _ => rfl⟩
  | n + 1, i, c, x, hw, y, hin, hc, hx, hy => by
    have hxbi_eq : bitAt d i ^^^ c = (xor (bitB d i) (c == 1)).toNat := by
      rw [bitAt_eq_toNat_bitB d i]
      cases bitB d i <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl
    unfold genXe9Aux at hy
    dsimp only at hy
    rw [hxbi_eq, nx_eq_add_pow x i (xor (bitB d i) (c == 1)) hx] at hy
    have hlow_eq : ∀ j, j < i → bitB (if xor (bitB d i) (c == 1) then x + 2 ^ i else x) j = bitB x j := by
      intro j hj
      cases xor (bitB d i) (c == 1)
      · rfl
      · simp only [↓reduceIte, bitB]
        have hsub : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← Nat.pow_add]; congr 1; omega
        have h2d : 2 ∣ 2 ^ (i - j) := by
          have : i - j = (i - j - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        rw [hsub, Nat.add_mul_div_left _ _ (two_pow_pos j), Nat.add_mod,
            Nat.mod_eq_zero_of_dvd h2d, Nat.add_zero, Nat.mod_mod]
    split at hy
    · simp at hy
    · split at hy
      · have hxlt' : (if xor (bitB d i) (c == 1) then x + 2 ^ i else x) < 2 ^ (i + 1) := by
          rw [Nat.pow_succ]; cases xor (bitB d i) (c == 1) <;> simp <;> omega
        obtain ⟨hylt, hylow⟩ := genXe9Aux_bit_lt d maxHw n (i + 1) (bitAt d i) _ _ y
          (by omega) (bitAt_lt_two d i) hxlt' hy
        exact ⟨hylt, fun j hj => (hylow j (by omega)).trans (hlow_eq j hj)⟩
      · rw [List.mem_append] at hy
        rcases hy with hy0 | hy1
        · obtain ⟨hylt, hylow⟩ := genXe9Aux_bit_lt d maxHw n (i + 1) 0 _ _ y
            (by omega) (by decide) (by rw [Nat.pow_succ]; split <;> omega) hy0
          exact ⟨hylt, fun j hj => (hylow j (by omega)).trans (hlow_eq j hj)⟩
        · obtain ⟨hylt, hylow⟩ := genXe9Aux_bit_lt d maxHw n (i + 1) 1 _ _ y
            (by omega) (by decide) (by rw [Nat.pow_succ]; split <;> omega) hy1
          exact ⟨hylt, fun j hj => (hylow j (by omega)).trans (hlow_eq j hj)⟩

private theorem genXe9Aux_bit_i (d maxHw : Nat) :
    ∀ n i c x hw y, i + (n + 1) = 32 → c < 2 → x < 2 ^ i →
      y ∈ genXe9Aux d maxHw (n + 1) i c x hw →
      bitB y i = xor (bitB d i) (c == 1)
  | n, i, c, x, hw, y, hin, hc, hx, hy => by
    have hxbi_eq : bitAt d i ^^^ c = (xor (bitB d i) (c == 1)).toNat := by
      rw [bitAt_eq_toNat_bitB d i]
      cases bitB d i <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl
    unfold genXe9Aux at hy
    dsimp only at hy
    rw [hxbi_eq, nx_eq_add_pow x i (xor (bitB d i) (c == 1)) hx] at hy
    have hi_val : bitB (if xor (bitB d i) (c == 1) then x + 2 ^ i else x) i = xor (bitB d i) (c == 1) := by
      cases xor (bitB d i) (c == 1)
      · simp [bitB, Nat.div_eq_of_lt hx]
      · simp [bitB, Nat.add_div_right _ (two_pow_pos i), Nat.div_eq_of_lt hx]
    split at hy
    · simp at hy
    · split at hy
      · have hin' : (i + 1) + n = 32 := by omega
        have ⟨_, hlow⟩ := genXe9Aux_bit_lt d maxHw n (i + 1) (bitAt d i) _ _ y hin'
          (bitAt_lt_two d i) (by rw [Nat.pow_succ]; split <;> omega) hy
        rw [hlow i (by omega), hi_val]
      · rw [List.mem_append] at hy
        rcases hy with hy0 | hy1
        · have ⟨_, hlow⟩ := genXe9Aux_bit_lt d maxHw n (i + 1) 0 _ _ y (by omega)
            (by decide) (by rw [Nat.pow_succ]; split <;> omega) hy0
          rw [hlow i (by omega), hi_val]
        · have ⟨_, hlow⟩ := genXe9Aux_bit_lt d maxHw n (i + 1) 1 _ _ y (by omega)
            (by decide) (by rw [Nat.pow_succ]; split <;> omega) hy1
          rw [hlow i (by omega), hi_val]

private theorem checkStep11B_sound (d e10l e10r e8l e8r t11 tgt maxHw : Nat) :
    ∀ n i c x hw st s0 s1 eq, i + n = 32 → c < 2 → x < 2 ^ i → st < 4 →
      ((st &&& 1) != 0) = s0 → ((st &&& 2) != 0) = s1 →
      (eq = true → ∀ j, j < i → bitB x j = bitB tgt j) →
      checkStep11B maxHw ((toBits32 d).drop i) ((toBits32 t11).drop i)
        ((toBits32 e10l).drop i) ((toBits32 e10r).drop i)
        ((toBits32 e8l).drop i) ((toBits32 e8r).drop i)
        ((toBits32 tgt).drop i) i (c == 1) hw s0 s1 eq = true →
      ∀ y ∈ genXe9Aux d maxHw n i c x hw,
        step11DpAux d e10l e10r e8l e8r t11 y n i st = true →
        (∀ j, j < 32 → bitB y j = bitB tgt j)
  | 0, i, _, x, _, st, s0, s1, eq, hin, _, hx, hlt, h0, h1, heq, hchk, y, hy, hdp => by
    have hi32 : i = 32 := by omega
    subst hi32
    simp only [genXe9Aux, List.mem_singleton] at hy; subst hy
    have hdrop : ∀ v, (toBits32 v).drop 32 = [] := fun v => by
      simp [List.drop_eq_nil_iff, length_toBits32]
    simp only [hdrop, checkStep11B] at hchk
    simp only [step11DpAux] at hdp
    rw [step11_st_eq_bool st s0 s1 hlt h0 h1] at hdp
    cases s0 <;> cases s1 <;> simp_all
  | n + 1, i, c, x, hw, st, s0, s1, eq, hin, hc, hx, hlt, h0, h1, heq, hchk, y, hy, hdp => by
    have hi_lt : i < 32 := by omega
    simp only [drop_toBits32 _ i hi_lt, checkStep11B] at hchk
    by_cases hdead : s0 = false ∧ s1 = false
    · rcases hdead with ⟨rfl, rfl⟩
      have hst0 : st = 0 := by
        have := step11_st_eq_bool st false false hlt h0 h1
        simpa using this
      rw [hst0] at hdp; simp [step11DpAux] at hdp
    · have halive : (!s0 && !s1) = false := by cases s0 <;> cases s1 <;> simp_all
      simp only [halive, Bool.false_eq_true, ↓reduceIte] at hchk
      have hxbi_eq : bitAt d i ^^^ c = (xor (bitB d i) (c == 1)).toNat := by
        rw [bitAt_eq_toNat_bitB d i]
        cases bitB d i <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl
      have hy_bit_i : bitB y i = xor (bitB d i) (c == 1) :=
        genXe9Aux_bit_i d maxHw n i c x hw y hin hc hx hy
      have hst_ne : st ≠ 0 := fun hz => by
        rw [hz] at hdp; simp [step11DpAux] at hdp
      simp only [step11DpAux, hst_ne, ↓reduceIte] at hdp
      have hy_at_i : bitAt y i = (xor (bitB d i) (c == 1)).toNat := by
        rw [bitAt_eq_toNat_bitB y i, hy_bit_i]
      have hfree_eq : (if bitAt y i = 1 && i < 31 then 0 else 1) =
          (if xor (bitB d i) (c == 1) then !(decide (i < 31)) else true).toNat := by
        rw [hy_at_i]
        cases xor (bitB d i) (c == 1) <;> by_cases h31 : i < 31 <;> simp [h31]
      unfold genXe9Aux at hy
      dsimp only at hy
      rw [hxbi_eq, nx_eq_add_pow x i (xor (bitB d i) (c == 1)) hx] at hy
      have hne_step : ∀ (xbi : Bool) (c' : Nat) (hc' : c' < 2) (nhw : Nat),
          y ∈ genXe9Aux d maxHw n (i + 1) c' (if xbi then x + 2 ^ i else x) nhw →
          (xbi = true → i < 31 → bitAt d (i + 1) ^^^ bitAt y (i + 1) = c') := by
        intro xbi c' hc' nhw hym hxbi1 hi31
        cases n with
        | zero => omega
        | succ n' =>
          have hy_next := genXe9Aux_bit_i d maxHw n' (i + 1) c' _ nhw y (by omega) hc'
            (by rw [Nat.pow_succ]; split <;> omega) hym
          rw [bitAt_eq_toNat_bitB d (i + 1), bitAt_eq_toNat_bitB y (i + 1), hy_next]
          cases bitB d (i + 1) <;> rcases (show c' = 0 ∨ c' = 1 by omega) with rfl | rfl <;> rfl
      cases hxbi : xor (bitB d i) (c == 1)
      · rw [hxbi] at hy hchk hy_at_i hfree_eq
        simp only [Bool.toNat_false, Nat.add_zero, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hy hchk hy_at_i hfree_eq
        by_cases hgt : hw > maxHw
        · simp [hgt] at hy
        · simp only [hgt, ↓reduceIte] at hy hchk
          have hstep := step11Step_eq_B (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i)
            false false true s0 s1 st h0 h1
          have hdp' : step11DpAux d e10l e10r e8l e8r t11 y n (i + 1)
              (step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                (bitB e8l i).toNat (bitB e8r i).toNat (false : Bool).toNat (false : Bool).toNat
                (true : Bool).toNat st) = true := by
            rw [hfree_eq, hy_at_i] at hdp
            simp only [Bool.toNat_false, Bool.toNat_true] at hdp ⊢
            rw [bitAt_eq_toNat_bitB t11 i, bitAt_eq_toNat_bitB e10l i, bitAt_eq_toNat_bitB e10r i,
                bitAt_eq_toNat_bitB e8l i, bitAt_eq_toNat_bitB e8r i] at hdp
            have hign : ∀ (nc : Nat),
                step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                  (bitB e8l i).toNat (bitB e8r i).toNat 0 nc 1 st =
                step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                  (bitB e8l i).toNat (bitB e8r i).toNat 0 0 1 st := fun _ => rfl
            rw [hign] at hdp
            exact hdp
          have hneq : (eq && (false == bitB tgt i)) = true →
              ∀ j, j < i + 1 → bitB x j = bitB tgt j := by
            intro h j hj
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            by_cases hji : j = i
            · subst hji
              have hxi0 : bitB x j = false := by simp [bitB, Nat.div_eq_of_lt hx]
              rw [hxi0, h.2]
            · exact heq h.1 j (by omega)
          have hbeq : (bitAt d i == 1) = bitB d i := by
            rw [bitAt_eq_toNat_bitB d i]; cases bitB d i <;> rfl
          exact checkStep11B_sound d e10l e10r e8l e8r t11 tgt maxHw n (i + 1) (bitAt d i) x hw _
            (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) false false true s0 s1).1
            (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) false false true s0 s1).2
            (eq && (false == bitB tgt i)) (by omega) (bitAt_lt_two d i) (by rw [Nat.pow_succ]; omega)
            (step11_step_lt4 _ _ _ _ _ _ _ _ st) hstep.1 hstep.2 hneq (by simpa [hbeq] using hchk) y hy hdp'
      · rw [hxbi] at hy hchk hy_at_i hfree_eq
        simp only [Bool.toNat_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hy hchk hy_at_i hfree_eq
        by_cases hgt : hw + 1 > maxHw
        · simp [hgt] at hy
        · simp only [hgt, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, List.mem_append] at hy hchk
          have hneq : (eq && (true == bitB tgt i)) = true →
              ∀ j, j < i + 1 → bitB (x + 2 ^ i) j = bitB tgt j := by
            intro h j hj
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            by_cases hji : j = i
            · subst hji
              have hxi1 : bitB (x + 2 ^ j) j = true := by
                simp [bitB, Nat.add_div_right _ (two_pow_pos j), Nat.div_eq_of_lt hx]
              rw [hxi1, h.2]
            · have hlo : bitB (x + 2 ^ i) j = bitB x j := by
                simp only [bitB]
                have hsub : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← Nat.pow_add]; congr 1; omega
                have h2d : 2 ∣ 2 ^ (i - j) := by
                  have : i - j = (i - j - 1) + 1 := by omega
                  rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
                rw [hsub, Nat.add_mul_div_left _ _ (two_pow_pos j), Nat.add_mod,
                    Nat.mod_eq_zero_of_dvd h2d, Nat.add_zero, Nat.mod_mod]
              rw [hlo]; exact heq h.1 j (by omega)
          rcases hy with hy0 | hy1
          · have hstep := step11Step_eq_B (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i)
              true false (!(decide (i < 31))) s0 s1 st h0 h1
            have hnc : (if i < 31 then bitAt d (i + 1) ^^^ bitAt y (i + 1) else 0) = (false : Bool).toNat := by
              split
              · exact hne_step true 0 (by decide) (hw + 1) hy0 rfl ‹_›
              · rfl
            have hdp' : step11DpAux d e10l e10r e8l e8r t11 y n (i + 1)
                (step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                  (bitB e8l i).toNat (bitB e8r i).toNat (true : Bool).toNat (false : Bool).toNat
                  (!(decide (i < 31))).toNat st) = true := by
              rw [hfree_eq, hy_at_i, hnc] at hdp
              rw [bitAt_eq_toNat_bitB t11 i, bitAt_eq_toNat_bitB e10l i, bitAt_eq_toNat_bitB e10r i,
                  bitAt_eq_toNat_bitB e8l i, bitAt_eq_toNat_bitB e8r i] at hdp
              exact hdp
            exact checkStep11B_sound d e10l e10r e8l e8r t11 tgt maxHw n (i + 1) 0 (x + 2 ^ i) (hw + 1) _
              (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) true false (!(decide (i < 31))) s0 s1).1
              (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) true false (!(decide (i < 31))) s0 s1).2
              (eq && (true == bitB tgt i)) (by omega) (by decide) (by rw [Nat.pow_succ]; omega)
              (step11_step_lt4 _ _ _ _ _ _ _ _ st) hstep.1 hstep.2 hneq hchk.1 y hy0 hdp'
          · have hstep := step11Step_eq_B (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i)
              true true (!(decide (i < 31))) s0 s1 st h0 h1
            have hdp' : step11DpAux d e10l e10r e8l e8r t11 y n (i + 1)
                (step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                  (bitB e8l i).toNat (bitB e8r i).toNat (true : Bool).toNat (true : Bool).toNat
                  (!(decide (i < 31))).toNat st) = true := by
              rw [hfree_eq, hy_at_i] at hdp
              rw [bitAt_eq_toNat_bitB t11 i, bitAt_eq_toNat_bitB e10l i, bitAt_eq_toNat_bitB e10r i,
                  bitAt_eq_toNat_bitB e8l i, bitAt_eq_toNat_bitB e8r i] at hdp
              by_cases h31 : i < 31
              · have hnc1 : (if i < 31 then bitAt d (i + 1) ^^^ bitAt y (i + 1) else 0) = 1 := by
                  simp only [h31, ↓reduceIte]
                  exact hne_step true 1 (by decide) (hw + 1) hy1 rfl h31
                rw [hnc1] at hdp; exact hdp
              · simp only [h31, decide_false, Bool.not_false, Bool.toNat_true] at hdp ⊢
                have hign : ∀ (nc : Nat),
                    step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                      (bitB e8l i).toNat (bitB e8r i).toNat 1 nc 1 st =
                    step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                      (bitB e8l i).toNat (bitB e8r i).toNat 1 1 1 st := fun _ => rfl
                rw [hign] at hdp; exact hdp
            exact checkStep11B_sound d e10l e10r e8l e8r t11 tgt maxHw n (i + 1) 1 (x + 2 ^ i) (hw + 1) _
              (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) true true (!(decide (i < 31))) s0 s1).1
              (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) true true (!(decide (i < 31))) s0 s1).2
              (eq && (true == bitB tgt i)) (by omega) (by decide) (by rw [Nat.pow_succ]; omega)
              (step11_step_lt4 _ _ _ _ _ _ _ _ st) hstep.1 hstep.2 hneq hchk.2 y hy1 hdp'

private theorem checkStep11NoTargetB_sound (d e10l e10r e8l e8r t11 maxHw : Nat) :
    ∀ n i c x hw st s0 s1, i + n = 32 → c < 2 → x < 2 ^ i → st < 4 →
      ((st &&& 1) != 0) = s0 → ((st &&& 2) != 0) = s1 →
      checkStep11NoTargetB maxHw ((toBits32 d).drop i) ((toBits32 t11).drop i)
        ((toBits32 e10l).drop i) ((toBits32 e10r).drop i)
        ((toBits32 e8l).drop i) ((toBits32 e8r).drop i)
        i (c == 1) hw s0 s1 = true →
      ∀ y ∈ genXe9Aux d maxHw n i c x hw,
        step11DpAux d e10l e10r e8l e8r t11 y n i st = false
  | 0, i, _, x, _, st, s0, s1, hin, _, _, hlt, h0, h1, hchk, y, hy => by
    have hi32 : i = 32 := by omega
    subst hi32
    simp only [genXe9Aux, List.mem_singleton] at hy; subst hy
    have hdrop : ∀ v, (toBits32 v).drop 32 = [] := fun v => by
      simp [List.drop_eq_nil_iff, length_toBits32]
    simp only [hdrop, checkStep11NoTargetB] at hchk
    simp only [step11DpAux]
    rw [step11_st_eq_bool st s0 s1 hlt h0 h1]
    cases s0 <;> cases s1 <;> simp_all
  | n + 1, i, c, x, hw, st, s0, s1, hin, hc, hx, hlt, h0, h1, hchk, y, hy => by
    have hi_lt : i < 32 := by omega
    simp only [drop_toBits32 _ i hi_lt, checkStep11NoTargetB] at hchk
    by_cases hdead : s0 = false ∧ s1 = false
    · rcases hdead with ⟨rfl, rfl⟩
      have hst0 : st = 0 := by
        have := step11_st_eq_bool st false false hlt h0 h1
        simpa using this
      rw [hst0]; simp [step11DpAux]
    · have halive : (!s0 && !s1) = false := by cases s0 <;> cases s1 <;> simp_all
      simp only [halive, Bool.false_eq_true, ↓reduceIte] at hchk
      have hxbi_eq : bitAt d i ^^^ c = (xor (bitB d i) (c == 1)).toNat := by
        rw [bitAt_eq_toNat_bitB d i]
        cases bitB d i <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl
      have hy_bit_i : bitB y i = xor (bitB d i) (c == 1) :=
        genXe9Aux_bit_i d maxHw n i c x hw y hin hc hx hy
      have hy_at_i : bitAt y i = (xor (bitB d i) (c == 1)).toNat := by
        rw [bitAt_eq_toNat_bitB y i, hy_bit_i]
      have hfree_eq : (if bitAt y i = 1 && i < 31 then 0 else 1) =
          (if xor (bitB d i) (c == 1) then !(decide (i < 31)) else true).toNat := by
        rw [hy_at_i]
        cases xor (bitB d i) (c == 1) <;> by_cases h31 : i < 31 <;> simp [h31]
      unfold genXe9Aux at hy
      dsimp only at hy
      rw [hxbi_eq, nx_eq_add_pow x i (xor (bitB d i) (c == 1)) hx] at hy
      have hne_step : ∀ (xbi : Bool) (c' : Nat) (hc' : c' < 2) (nhw : Nat),
          y ∈ genXe9Aux d maxHw n (i + 1) c' (if xbi then x + 2 ^ i else x) nhw →
          (xbi = true → i < 31 → bitAt d (i + 1) ^^^ bitAt y (i + 1) = c') := by
        intro xbi c' hc' nhw hym _ hi31
        cases n with
        | zero => omega
        | succ n' =>
          have hy_next := genXe9Aux_bit_i d maxHw n' (i + 1) c' _ nhw y (by omega) hc'
            (by rw [Nat.pow_succ]; split <;> omega) hym
          rw [bitAt_eq_toNat_bitB d (i + 1), bitAt_eq_toNat_bitB y (i + 1), hy_next]
          cases bitB d (i + 1) <;> rcases (show c' = 0 ∨ c' = 1 by omega) with rfl | rfl <;> rfl
      by_cases hst0 : st = 0
      · rw [hst0]; simp [step11DpAux]
      simp only [step11DpAux, hst0, ↓reduceIte]
      cases hxbi : xor (bitB d i) (c == 1)
      · rw [hxbi] at hy hchk hy_at_i hfree_eq
        simp only [Bool.toNat_false, Nat.add_zero, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hy hchk hy_at_i hfree_eq
        by_cases hgt : hw > maxHw
        · simp [hgt] at hy
        · simp only [hgt, ↓reduceIte] at hy hchk
          have hstep := step11Step_eq_B (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i)
            false false true s0 s1 st h0 h1
          have hbeq : (bitAt d i == 1) = bitB d i := by
            rw [bitAt_eq_toNat_bitB d i]; cases bitB d i <;> rfl
          have hres := checkStep11NoTargetB_sound d e10l e10r e8l e8r t11 maxHw n (i + 1) (bitAt d i) x hw _
            (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) false false true s0 s1).1
            (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) false false true s0 s1).2
            (by omega) (bitAt_lt_two d i) (by rw [Nat.pow_succ]; omega)
            (step11_step_lt4 _ _ _ _ _ _ _ _ st) hstep.1 hstep.2 (by simpa [hbeq] using hchk) y hy
          rw [hfree_eq, hy_at_i]
          simp only [Bool.toNat_false, Bool.toNat_true] at hres ⊢
          rw [bitAt_eq_toNat_bitB t11 i, bitAt_eq_toNat_bitB e10l i, bitAt_eq_toNat_bitB e10r i,
              bitAt_eq_toNat_bitB e8l i, bitAt_eq_toNat_bitB e8r i]
          have hign : ∀ (nc : Nat),
              step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                (bitB e8l i).toNat (bitB e8r i).toNat 0 nc 1 st =
              step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                (bitB e8l i).toNat (bitB e8r i).toNat 0 0 1 st := fun _ => rfl
          rw [hign]; exact hres
      · rw [hxbi] at hy hchk hy_at_i hfree_eq
        simp only [Bool.toNat_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hy hchk hy_at_i hfree_eq
        by_cases hgt : hw + 1 > maxHw
        · simp [hgt] at hy
        · simp only [hgt, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, List.mem_append] at hy hchk
          rcases hy with hy0 | hy1
          · have hstep := step11Step_eq_B (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i)
              true false (!(decide (i < 31))) s0 s1 st h0 h1
            have hnc : (if i < 31 then bitAt d (i + 1) ^^^ bitAt y (i + 1) else 0) = (false : Bool).toNat := by
              split
              · exact hne_step true 0 (by decide) (hw + 1) hy0 rfl ‹_›
              · rfl
            have hres := checkStep11NoTargetB_sound d e10l e10r e8l e8r t11 maxHw n (i + 1) 0 (x + 2 ^ i) (hw + 1) _
              (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) true false (!(decide (i < 31))) s0 s1).1
              (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) true false (!(decide (i < 31))) s0 s1).2
              (by omega) (by decide) (by rw [Nat.pow_succ]; omega)
              (step11_step_lt4 _ _ _ _ _ _ _ _ st) hstep.1 hstep.2 hchk.1 y hy0
            rw [hfree_eq, hy_at_i, hnc]
            rw [bitAt_eq_toNat_bitB t11 i, bitAt_eq_toNat_bitB e10l i, bitAt_eq_toNat_bitB e10r i,
                bitAt_eq_toNat_bitB e8l i, bitAt_eq_toNat_bitB e8r i]
            exact hres
          · have hstep := step11Step_eq_B (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i)
              true true (!(decide (i < 31))) s0 s1 st h0 h1
            have hres := checkStep11NoTargetB_sound d e10l e10r e8l e8r t11 maxHw n (i + 1) 1 (x + 2 ^ i) (hw + 1) _
              (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) true true (!(decide (i < 31))) s0 s1).1
              (step11StepB (bitB t11 i) (bitB e10l i) (bitB e10r i) (bitB e8l i) (bitB e8r i) true true (!(decide (i < 31))) s0 s1).2
              (by omega) (by decide) (by rw [Nat.pow_succ]; omega)
              (step11_step_lt4 _ _ _ _ _ _ _ _ st) hstep.1 hstep.2 hchk.2 y hy1
            rw [hfree_eq, hy_at_i]
            rw [bitAt_eq_toNat_bitB t11 i, bitAt_eq_toNat_bitB e10l i, bitAt_eq_toNat_bitB e10r i,
                bitAt_eq_toNat_bitB e8l i, bitAt_eq_toNat_bitB e8r i]
            by_cases h31 : i < 31
            · have hnc1 : (if i < 31 then bitAt d (i + 1) ^^^ bitAt y (i + 1) else 0) = 1 := by
                simp only [h31, ↓reduceIte]
                exact hne_step true 1 (by decide) (hw + 1) hy1 rfl h31
              rw [hnc1]; exact hres
            · simp only [h31, decide_false, Bool.not_false, Bool.toNat_true] at hres ⊢
              have hign : ∀ (nc : Nat),
                  step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                    (bitB e8l i).toNat (bitB e8r i).toNat 1 nc 1 st =
                  step11DpStep (bitB t11 i).toNat (bitB e10l i).toNat (bitB e10r i).toNat
                    (bitB e8l i).toNat (bitB e8r i).toNat 1 1 1 st := fun _ => rfl
              rw [hign]; exact hres

theorem dE9_f0f01fc0_reachable_mask_counts :
    genXe9 hdE9 5 = [0x11102040] ∧
    (genXe9 hdE9 6).length = 6 ∧
    (genXe9 hdE9 7).length = 23 ∧
    (genXe9 hdE9 8).length = 65 ∧
    (genXe9 hdE9 9).length = 148 ∧
    (genXe9 hdE9 10).length = 292 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold genXe9
    rw [genXe9Aux_eq_B hdE9 5 32 0 0 0 0 (by omega) (by decide) (by decide)]
    rfl
  · rw [length_genXe9_eq_fast]; rfl
  · rw [length_genXe9_eq_fast]; rfl
  · rw [length_genXe9_eq_fast]; rfl
  · rw [length_genXe9_eq_fast]; rfl
  · rw [length_genXe9_eq_fast]; rfl

private def tb10Def : List Bool :=
  [true,false,true,false,true,true,false,true,false,true,false,false,true,true,true,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,true,true]
private def tx31f0Bits : List Bool :=
  [false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,false,true,true,false,false]
private def tx1113Bits : List Bool :=
  [false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false,false,false,true,false,false,false,true,false,false,false]
private def hdE9Bits : List Bool :=
  [false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true]

private theorem tb10Def_eq : tb10Def = toBits32 (sub32 hdE10 hdW10) := rfl
private theorem tx31f0Bits_eq : tx31f0Bits = toBits32 0x31f02040 := rfl
private theorem tx1113Bits_eq : tx1113Bits = toBits32 0x1113e040 := rfl
private theorem hdE9Bits_eq : hdE9Bits = toBits32 hdE9 := rfl

theorem hyper_step10_obstruction_hw_le_8 (e9l e9r e8l e7 : Nat)
    (hl : e9l < M32) (hr : e9r < M32)
    (hdiff : sub32 e9r e9l = hdE9)
    (hhw : pop32 (e9l ^^^ e9r) ≤ 8)
    (h10 : step10Eq e9l e9r e8l (e8l ^^^ 0x80000000) e7 hdW10 hdE10) : False := by
  have hmem : e9l ^^^ e9r ∈ genXe9 hdE9 8 := mem_genXe9 e9l e9r hdE9 8 hl hr hdiff hhw
  have hok : step10DpOk (e9l ^^^ e9r) (sub32 hdE10 hdW10) = true :=
    step10DpOk_sound e9l e9r e8l e7 hdW10 hdE10 h10
  have hall : (genXe9 hdE9 8).all (fun x => !step10DpOk x (sub32 hdE10 hdW10)) = true := by
    rw [genXe9_all_eq_B hdE9 8 _
      (fun xb => !step10BoolAuxF xb tb10Def (s1Bits xb) 0 St10.init)
      (fun x _ => by rw [step10DpOk_eq_bool x _ tb10Def tb10Def_eq, step10BoolAux_eq_F]),
      ← hdE9Bits_eq]
    rfl
  rw [List.all_eq_true] at hall
  have hfalse := hall _ hmem
  rw [hok] at hfalse
  exact Bool.noConfusion hfalse

theorem hyper_step11_obstruction_hw_le_9_and_uniqueness (e9l e9r : Nat)
    (hl : e9l < M32) (hr : e9r < M32)
    (hdiff : sub32 e9r e9l = hdE9)
    (hhw : pop32 (e9l ^^^ e9r) ≤ 10)
    (h11 : step11Eq hE10L hE10R e9l e9r hE8L hE8R hdW11 hdE11) :
    (e9l ^^^ e9r) = hxE9 := by
  have hmem : e9l ^^^ e9r ∈ genXe9 hdE9 10 := mem_genXe9 e9l e9r hdE9 10 hl hr hdiff hhw
  have hok : step11DpOk hdE9 hE10L hE10R hE8L hE8R hdW11 hdE11 (e9l ^^^ e9r) = true :=
    step11DpOk_sound hdE9 hE10L hE10R e9l e9r hE8L hE8R hdW11 hdE11 hl hr hdiff h11
  have hchk : checkStep11B 10 (toBits32 hdE9)
      (toBits32 (sub32 (sub32 hdE11 hdW11) (sub32 (S1_32 hE10R) (S1_32 hE10L))))
      (toBits32 hE10L) (toBits32 hE10R) (toBits32 hE8L) (toBits32 hE8R)
      (toBits32 hxE9) 0 false 0 true false true = true := by
    rw [S1_32_eq_ofBits hE10R, S1_32_eq_ofBits hE10L]
    rfl
  have hbits := checkStep11B_sound hdE9 hE10L hE10R hE8L hE8R
    (sub32 (sub32 hdE11 hdW11) (sub32 (S1_32 hE10R) (S1_32 hE10L))) hxE9 10
    32 0 0 0 0 1 true false true (by omega) (by decide) (by decide) (by decide) rfl rfl
    (fun _ _ hj => by omega) hchk (e9l ^^^ e9r) hmem hok
  have hM : M32 = 2 ^ 32 := by decide
  have hxlt : e9l ^^^ e9r < M32 := hM ▸ Nat.xor_lt_two_pow (hM ▸ hl) (hM ▸ hr)
  refine bitAt_zero_eq_of_eq _ _ 32 (hM ▸ hxlt) (by decide) (fun j hj => ?_)
  rw [bitAt_eq_toNat_bitB _ j, bitAt_eq_toNat_bitB _ j, hbits j hj]

theorem hyper_step10_hw9_survivors_fail_step11 :
    (∀ x ∈ genXe9 hdE9 9,
      step10DpOk x (sub32 hdE10 hdW10) = true ↔ x = 0x31f02040 ∨ x = 0x1113e040) ∧
    step10DpOk 0x31f02040 (sub32 hdE10 hdW10) = true ∧
    step10DpOk 0x1113e040 (sub32 hdE10 hdW10) = true ∧
    (genXe9 hdE9 9).all (fun x => !step11DpOk hdE9 hE10L hE10R hE8L hE8R hdW11 hdE11 x) = true := by
  have hsub : ∀ x ∈ genXe9 hdE9 9,
      step10DpOk x (sub32 hdE10 hdW10) = true → x = 0x31f02040 ∨ x = 0x1113e040 := by
    intro x hmem hok
    have hall : (genXe9 hdE9 9).all
        (fun y => !step10DpOk y (sub32 hdE10 hdW10) || (y == 0x31f02040) || (y == 0x1113e040)) = true := by
      rw [genXe9_all_eq_B hdE9 9 _
        (fun xb => !step10BoolAuxF xb tb10Def (s1Bits xb) 0 St10.init ||
                   (xb == tx31f0Bits) || (xb == tx1113Bits))
        (fun y hy => by
          rw [step10DpOk_eq_bool y _ tb10Def tb10Def_eq, step10BoolAux_eq_F,
              toBits32_eq_iff y 0x31f02040 hy (by decide),
              toBits32_eq_iff y 0x1113e040 hy (by decide),
              ← tx31f0Bits_eq, ← tx1113Bits_eq]),
        ← hdE9Bits_eq]
      rfl
    rw [List.all_eq_true] at hall
    have hres := hall _ hmem
    rw [hok] at hres
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hres
    exact hres
  have h1 : step10DpOk 0x31f02040 (sub32 hdE10 hdW10) = true := by
    rw [step10DpOk_eq_bool _ _ tb10Def tb10Def_eq, step10BoolAux_eq_F, ← tx31f0Bits_eq]; rfl
  have h2 : step10DpOk 0x1113e040 (sub32 hdE10 hdW10) = true := by
    rw [step10DpOk_eq_bool _ _ tb10Def tb10Def_eq, step10BoolAux_eq_F, ← tx1113Bits_eq]; rfl
  have hf : (genXe9 hdE9 9).all (fun x => !step11DpOk hdE9 hE10L hE10R hE8L hE8R hdW11 hdE11 x) = true := by
    have hchk : checkStep11NoTargetB 9 (toBits32 hdE9)
        (toBits32 (sub32 (sub32 hdE11 hdW11) (sub32 (S1_32 hE10R) (S1_32 hE10L))))
        (toBits32 hE10L) (toBits32 hE10R) (toBits32 hE8L) (toBits32 hE8R)
        0 false 0 true false = true := by
      rw [S1_32_eq_ofBits hE10R, S1_32_eq_ofBits hE10L]
      rfl
    rw [List.all_eq_true]
    intro x hmem
    have hres := checkStep11NoTargetB_sound hdE9 hE10L hE10R hE8L hE8R
      (sub32 (sub32 hdE11 hdW11) (sub32 (S1_32 hE10R) (S1_32 hE10L))) 9
      32 0 0 0 0 1 true false (by omega) (by decide) (by decide) (by decide) rfl rfl hchk x hmem
    unfold step11DpOk
    rw [hres]; rfl
  refine ⟨fun x hmem => ⟨hsub x hmem, ?_⟩, h1, h2, hf⟩
  rintro (rfl | rfl)
  · exact h1
  · exact h2

private def corpusDE10 : List Nat := [
  0x012c74b5, 0x0e5364cd, 0x0e9c82b5, 0x1d1c6335, 0x3d3162ac, 0x424c6faa,
  0x4ccc66b4, 0x61e872b5, 0x6d7072b5, 0x7da48434, 0x9d757c35, 0x9df48135,
  0xa1458335, 0xa1cc7ead, 0xad356335, 0xb12581ad, 0xb1e87c2d, 0xb31c31aa,
  0xbe4d6335, 0xbe895cad, 0xc16584ad, 0xcd258535, 0xce0c8455, 0xce2c552c,
  0xce5462b5, 0xcead62d4, 0xed3961ac, 0xfdb45dad, 0xfe156d4c
]

private def corpusTb10 : List (List Bool) :=
  corpusDE10.map (fun de10 => toBits32 (sub32 de10 hdW10))

theorem dE9_f0f01fc0_hw5_hw6_obstructed_all_corpus_dE10 :
    corpusDE10.length = 29 ∧
    (genXe9 hdE9 6).all (fun x =>
      corpusDE10.all (fun de10 => !step10DpOk x (sub32 de10 hdW10))) = true := by
  refine ⟨by rfl, ?_⟩
  rw [genXe9_all_eq_B hdE9 6 _
    (fun xb =>
      let s1b := s1Bits xb
      corpusTb10.all (fun tb => !step10BoolAuxF xb tb s1b 0 St10.init))
    (fun x _ => by
      unfold corpusTb10
      simp only [List.all_map]
      simp only [Function.comp_def, step10DpOk_eq_bool x _ _ rfl, step10BoolAux_eq_F]),
    ← hdE9Bits_eq]
  rfl

theorem hyper_fixed_Q_visibility_collapse :
    let fNew5 := hF ||| (hxE9 ^^^ 0x11102040)
    hQ = (hA5 ^^^ hA4 ^^^ hE9L) ∧
    (hF &&& (((M32 - 1) - hQ) &&& ((M32 - 1) - hIgn))) = 0x00000100 ∧
    pop32 (hF &&& (((M32 - 1) - hQ) &&& ((M32 - 1) - hIgn))) = 1 ∧
    (fNew5 &&& (((M32 - 1) - hQ) &&& ((M32 - 1) - hIgn))) = 0x00028100 ∧
    pop32 (fNew5 &&& (((M32 - 1) - hQ) &&& ((M32 - 1) - hIgn))) = 3 := by
  have hQeq : hQ = (hA5 ^^^ hA4 ^^^ hE9L) := by
    rw [xor32_eq_ofBits hA5 hA4 (by decide) (by decide),
        xor32_eq_ofBits _ hE9L (by decide) (by decide)]
    rfl
  have hv1 : (hF &&& (((M32 - 1) - hQ) &&& ((M32 - 1) - hIgn))) = 0x00000100 := by
    rw [not32_eq_ofBits hQ (by decide), not32_eq_ofBits hIgn (by decide),
        and32_eq_ofBits _ _ (by decide), and32_eq_ofBits _ _ (by decide)]
    rfl
  have hv2 : ((hF ||| (hxE9 ^^^ 0x11102040)) &&& (((M32 - 1) - hQ) &&& ((M32 - 1) - hIgn))) = 0x00028100 := by
    rw [xor32_eq_ofBits hxE9 0x11102040 (by decide) (by decide),
        or32_eq_ofBits hF _ (by decide) (by decide),
        not32_eq_ofBits hQ (by decide), not32_eq_ofBits hIgn (by decide),
        and32_eq_ofBits _ _ (by decide), and32_eq_ofBits _ _ (by decide)]
    rfl
  refine ⟨hQeq, hv1, ?_, hv2, ?_⟩
  · rw [hv1, pop32_eq_popList]; rfl
  · rw [hv2, pop32_eq_popList]; rfl

private theorem popAux_or_add_and : ∀ k a b,
    popAux k (a ||| b) + popAux k (a &&& b) = popAux k a + popAux k b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    simp only [popAux, Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
    have ih := popAux_or_add_and k (a >>> 1) (b >>> 1)
    have h0 : ((a ||| b) &&& 1) + ((a &&& b) &&& 1) = (a &&& 1) + (b &&& 1) := by
      have ha1 := bitAt_or a b 0
      have ha2 := bitAt_and a b 0
      simp only [bitAt, Nat.shiftRight_zero] at ha1 ha2
      rw [ha1, ha2]
      have ha : a &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
      have hb : b &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
      rcases (show a &&& 1 = 0 ∨ a &&& 1 = 1 by omega) with ha' | ha' <;>
      rcases (show b &&& 1 = 0 ∨ b &&& 1 = 1 by omega) with hb' | hb' <;> simp [ha', hb']
    omega

theorem union_weight_law_and_instances :
    (∀ a b, pop32 (a ||| b) + pop32 (a &&& b) = pop32 a + pop32 b) ∧
    (pop32 hxE9 = 10 ∧ pop32 hxm11 = 9 ∧ pop32 (hxE9 &&& hxm11) = 3 ∧ pop32 (hxE9 ||| hxm11) = 16) ∧
    (pop32 0x91302040 = 7 ∧ pop32 0x14044aa8 = 9 ∧ pop32 (0x91302040 &&& 0x14044aa8) = 1 ∧ pop32 (0x91302040 ||| 0x14044aa8) = 15) ∧
    (pop32 0x1113e040 = 9 ∧ pop32 0x140252a8 = 9 ∧ pop32 (0x1113e040 &&& 0x140252a8) = 3 ∧ pop32 (0x1113e040 ||| 0x140252a8) = 15) := by
  refine ⟨fun a b => popAux_or_add_and 32 a b,
         ⟨by rw [pop32_eq_popList]; rfl,
          by rw [pop32_eq_popList]; rfl,
          by rw [and32_eq_ofBits hxE9 hxm11 (by decide), pop32_eq_popList]; rfl,
          by rw [or32_eq_ofBits hxE9 hxm11 (by decide) (by decide), pop32_eq_popList]; rfl⟩,
         ⟨by rw [pop32_eq_popList]; rfl,
          by rw [pop32_eq_popList]; rfl,
          by rw [and32_eq_ofBits _ _ (by decide), pop32_eq_popList]; rfl,
          by rw [or32_eq_ofBits _ _ (by decide) (by decide), pop32_eq_popList]; rfl⟩,
         ⟨by rw [pop32_eq_popList]; rfl,
          by rw [pop32_eq_popList]; rfl,
          by rw [and32_eq_ofBits _ _ (by decide), pop32_eq_popList]; rfl,
          by rw [or32_eq_ofBits _ _ (by decide) (by decide), pop32_eq_popList]; rfl⟩⟩

-- ============================================================================
-- Section 5: Part B — Verified Concrete Algebraic Repairs
-- ============================================================================

private theorem step10Eq_of_parts {e9l e9r e8l e8r e7 dw10 de10 s1r s1l chr chl : Nat}
    (hs1r : S1_32 e9r = s1r) (hs1l : S1_32 e9l = s1l)
    (hchr : ch32 e9r e8r e7 = chr) (hchl : ch32 e9l e8l e7 = chl)
    (h : add32 (add32 (sub32 s1r s1l) (sub32 chr chl)) dw10 = de10 % M32) :
    step10Eq e9l e9r e8l e8r e7 dw10 de10 := by
  unfold step10Eq
  rw [hs1r, hs1l, hchr, hchl]
  exact h

private theorem step11Eq_of_parts {e10l e10r e9l e9r e8l e8r dw11 de11 s1r s1l chr chl : Nat}
    (hs1r : S1_32 e10r = s1r) (hs1l : S1_32 e10l = s1l)
    (hchr : ch32 e10r e9r e8r = chr) (hchl : ch32 e10l e9l e8l = chl)
    (h : add32 (add32 (sub32 s1r s1l) (sub32 chr chl)) dw11 = de11 % M32) :
    step11Eq e10l e10r e9l e9r e8l e8r dw11 de11 := by
  unfold step11Eq
  rw [hs1r, hs1l, hchr, hchl]
  exact h

private def compatStepB (di xi s0 s1 : Bool) : Bool × Bool :=
  let n0 := if s0 && (xor di false == xi) then (if !xi then (if !di then (true, false) else (false, true)) else (true, true)) else (false, false)
  let n1 := if s1 && (xor di true  == xi) then (if !xi then (if !di then (true, false) else (false, true)) else (true, true)) else (false, false)
  (n0.1 || n1.1, n0.2 || n1.2)

private def compatGoB : List Bool → List Bool → Bool → Bool → Bool × Bool
  | d :: ds, x :: xs, s0, s1 =>
    let (ns0, ns1) := compatStepB d x s0 s1
    compatGoB ds xs ns0 ns1
  | _, _, s0, s1 => (s0, s1)

private theorem compatAux_eq_B (d x : Nat) :
    ∀ n i st s0 s1, i + n = 32 → st < 4 →
      ((st &&& 1) != 0) = s0 → ((st &&& 2) != 0) = s1 →
      compatAux d x n i st =
        let r := compatGoB ((toBits32 d).drop i) ((toBits32 x).drop i) s0 s1
        r.1 || r.2
  | 0, i, st, s0, s1, hin, hlt, h0, h1 => by
    have hi32 : i = 32 := by omega
    subst hi32
    have hdrop : ∀ v, (toBits32 v).drop 32 = [] := fun v => by
      simp [List.drop_eq_nil_iff, length_toBits32]
    simp only [compatAux, hdrop, compatGoB]
    exact step11_st_eq_bool st s0 s1 hlt h0 h1
  | n + 1, i, st, s0, s1, hin, hlt, h0, h1 => by
    have hi_lt : i < 32 := by omega
    simp only [compatAux, drop_toBits32 d i hi_lt, drop_toBits32 x i hi_lt, compatGoB]
    have hstep_bits : ∀ di xi : Bool,
        let n0 := if (st &&& 1) != 0 && (di.toNat ^^^ 0) == xi.toNat then (if xi.toNat == 0 then 1 <<< di.toNat else 3) else 0
        let n1 := if (st &&& 2) != 0 && (di.toNat ^^^ 1) == xi.toNat then (if xi.toNat == 0 then 1 <<< di.toNat else 3) else 0
        (n0 ||| n1) < 4 ∧
        (((n0 ||| n1) &&& 1) != 0) = (compatStepB di xi s0 s1).1 ∧
        (((n0 ||| n1) &&& 2) != 0) = (compatStepB di xi s0 s1).2 := by
      intro di xi
      rcases (show st = 0 ∨ st = 1 ∨ st = 2 ∨ st = 3 by omega) with rfl | rfl | rfl | rfl <;>
        cases h0 <;> cases h1 <;> cases di <;> cases xi <;>
        exact ⟨by decide, rfl, rfl⟩
    have hs := hstep_bits (bitB d i) (bitB x i)
    simp only [bitAt_eq_toNat_bitB]
    exact compatAux_eq_B d x n (i + 1) _ _ _ (by omega) hs.1 hs.2.1 hs.2.2

private theorem compatAddXor_eq_B (d x : Nat) :
    compatAddXor d x =
      let r := compatGoB (toBits32 d) (toBits32 x) true false
      r.1 || r.2 := by
  unfold compatAddXor
  exact compatAux_eq_B d x 32 0 1 true false (by omega) (by decide) rfl rfl

theorem repair_hw9_step10_step11_dW11_soliton_and_Q_corotation :
    let e9l' := 0xd2d1e540
    let e9r' := 0xc3c20500
    let xe9' := 0x1113e040
    let e7w  := 0x0112c040
    let dw11' := 0xebfdcea8
    let xm11' := 0x140252a8
    let a5'  := 0x7fea9a05
    let f'   := hF ||| (1 <<< 18)
    let q'   := a5' ^^^ hA4 ^^^ e9l'
    sub32 e9r' e9l' = hdE9 ∧
    (e9l' ^^^ e9r') = xe9' ∧
    pop32 xe9' = 9 ∧
    step10Eq e9l' e9r' hE8L hE8R e7w hdW10 hdE10 ∧
    step11Eq hE10L hE10R e9l' e9r' hE8L hE8R dw11' hdE11 ∧
    compatAddXor dw11' xm11' = true ∧
    pop32 xm11' = 9 ∧
    pop32 (xe9' ||| xm11') = 15 ∧
    (f' &&& xe9') = 0 ∧
    (f' &&& ((M32 - 1) - q')) = 0x80c00100 ∧
    (f' &&& (((M32 - 1) - q') &&& ((M32 - 1) - hIgn))) = 0x00000100 ∧
    pop32 (f' &&& (((M32 - 1) - q') &&& ((M32 - 1) - hIgn))) = 1 := by
  have h1s : (1 <<< 18 : Nat) = 0x40000 := rfl
  have hf' : hF ||| (1 <<< 18) = 0xeaec071f := by
    rw [h1s, or32_eq_ofBits hF 0x40000 (by decide) (by decide)]; rfl
  have hq' : (0x7fea9a05 ^^^ hA4 ^^^ 0xd2d1e540 : Nat) = 0x7b2f5edf := by
    rw [xor32_eq_ofBits 0x7fea9a05 hA4 (by decide) (by decide),
        xor32_eq_ofBits _ 0xd2d1e540 (by decide) (by decide)]; rfl
  have hm1 : ((hF ||| (1 <<< 18)) &&& ((M32 - 1) - (0x7fea9a05 ^^^ hA4 ^^^ 0xd2d1e540))) = 0x80c00100 := by
    rw [hf', hq', not32_eq_ofBits _ (by decide), and32_eq_ofBits _ _ (by decide)]; rfl
  have hm2 : ((hF ||| (1 <<< 18)) &&& (((M32 - 1) - (0x7fea9a05 ^^^ hA4 ^^^ 0xd2d1e540)) &&& ((M32 - 1) - hIgn))) = 0x00000100 := by
    rw [hf', hq', not32_eq_ofBits _ (by decide), not32_eq_ofBits hIgn (by decide),
        and32_eq_ofBits _ _ (by decide), and32_eq_ofBits _ _ (by decide)]; rfl
  refine ⟨by rfl,
          by rw [xor32_eq_ofBits _ _ (by decide) (by decide)]; rfl,
          by rw [pop32_eq_popList]; rfl,
          ?_, ?_, ?_,
          by rw [pop32_eq_popList]; rfl,
          by rw [or32_eq_ofBits _ _ (by decide) (by decide), pop32_eq_popList]; rfl,
          by rw [hf', and32_eq_ofBits _ _ (by decide)]; rfl,
          hm1, hm2,
          by rw [hm2, pop32_eq_popList]; rfl⟩
  · exact step10Eq_of_parts (s1r := 0x4215f035) (s1l := 0xc3a3bdc0)
      (chr := 0x4290c140) (chl := 0xd3928100)
      (by rw [S1_32_eq_ofBits]; rfl) (by rw [S1_32_eq_ofBits]; rfl)
      (by rw [ch32_eq_ofBits]; rfl) (by rw [ch32_eq_ofBits]; rfl) (by rfl)
  · exact step11Eq_of_parts (s1r := 0xa74d01f9) (s1l := 0xb603ca71)
      (chr := 0xd2828180) (chl := 0xd2f18530)
      (by rw [S1_32_eq_ofBits]; rfl) (by rw [S1_32_eq_ofBits]; rfl)
      (by rw [ch32_eq_ofBits]; rfl) (by rw [ch32_eq_ofBits]; rfl) (by rfl)
  · rw [compatAddXor_eq_B]; rfl

theorem repair_msb_soliton_dE9_70f01fc0_hw7_core_43319654 :
    let dE9'  := 0x70f01fc0
    let e9l   := 0xf6ed4340
    let e9r   := 0x67dd6300
    let xe9   := 0x91302040
    let e8l   := 0x2931fc2f
    let e8r   := 0xa931fc2f
    let e7    := 0x1940c21e
    let e10l  := 0xaf6f4c20
    let e10r  := 0xb11cb155
    let de10  := 0x01ad6535
    let dw11  := 0xebfbc668
    let xm11  := 0x14044aa8
    let de11  := 0xafd7fe80
    add32 hdE9 0x80000000 = dE9' ∧
    sub32 e9r e9l = dE9' ∧
    (e9l ^^^ e9r) = xe9 ∧
    pop32 xe9 = 7 ∧
    step10Eq e9l e9r e8l e8r e7 hdW10 de10 ∧
    add32 e10l de10 = e10r ∧
    step11Eq e10l e10r e9l e9r e8l e8r dw11 de11 ∧
    compatAddXor dw11 xm11 = true ∧
    pop32 xm11 = 9 ∧
    pop32 (xe9 ||| xm11) = 15 := by
  refine ⟨by rfl, by rfl,
          by rw [xor32_eq_ofBits _ _ (by decide) (by decide)]; rfl,
          by rw [pop32_eq_popList]; rfl,
          ?_, by rfl, ?_, ?_,
          by rw [pop32_eq_popList]; rfl,
          by rw [or32_eq_ofBits _ _ (by decide) (by decide), pop32_eq_popList]; rfl⟩
  · exact step10Eq_of_parts (s1r := 0x8f220e13) (s1l := 0x1d64c8de)
      (chr := 0x3911e01e) (chl := 0x2921c01e)
      (by rw [S1_32_eq_ofBits]; rfl) (by rw [S1_32_eq_ofBits]; rfl)
      (by rw [ch32_eq_ofBits]; rfl) (by rw [ch32_eq_ofBits]; rfl) (by rfl)
  · exact step11Eq_of_parts (s1r := 0xf22afb8b) (s1l := 0xb10e408e)
      (chr := 0x293d6d2a) (chl := 0xa67df00f)
      (by rw [S1_32_eq_ofBits]; rfl) (by rw [S1_32_eq_ofBits]; rfl)
      (by rw [ch32_eq_ofBits]; rfl) (by rw [ch32_eq_ofBits]; rfl) (by rfl)
  · rw [compatAddXor_eq_B]; rfl

-- ============================================================================
-- Section 6: Axiom Checks (exact 1-to-1 match for every public theorem)
-- ============================================================================

#print axioms v91b_bwin_exact_partition
#print axioms v91b_twin_expansion_cost_wall
#print axioms v91b_elf_second_s1_circuit_exceeds_1mib
#print axioms d1_top6_swap_breaks_single_s1_mod64
#print axioms f0_support_and_neff_exact_bounds
#print axioms inherited_f0_stencil_optimal_and_single_s1_repairs
#print axioms dE9_f0f01fc0_reachable_mask_counts
#print axioms hyper_step10_obstruction_hw_le_8
#print axioms hyper_step11_obstruction_hw_le_9_and_uniqueness
#print axioms hyper_step10_hw9_survivors_fail_step11
#print axioms dE9_f0f01fc0_hw5_hw6_obstructed_all_corpus_dE10
#print axioms hyper_fixed_Q_visibility_collapse
#print axioms union_weight_law_and_instances
#print axioms repair_hw9_step10_step11_dW11_soliton_and_Q_corotation
#print axioms repair_msb_soliton_dE9_70f01fc0_hw7_core_43319654

end Sha256Sub82ObstructionsAndRepairsProofs
