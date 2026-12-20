/-!
# Sha256Sub82F0TwinsExactHProofs.lean

Standalone, zero-import, pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`,
zero `bv_decide`, zero `native_decide`, zero `axiom`, standard core axioms only,
single closed namespace).

Exact `H(S)` multiplicity and `v9.1b` break-even companion split from
`Sha256Sub82F0TwinsAndHwE9ConstructiveProofs.lean`:

- Exact associative 3-chunk `4x4` matrix DP proving exact weighted `a2`-solution
  multiplicity `H(TW6)`, `H(TOP6)`, `H(TOP12)`, `H(TW6 + 6 best-H)`, and `H(SET12)`.
- Exact `v9.1b` `B_win = 81,764,966,799` ledger decomposition, rational break-even
  equivalence, `TOP6`/`TOP12` wins vs `SET12` shortfall, and exact `k = 1, 2, 3`
  `< 2^82, < 2^81, < 2^80` fixed-`B_win` bounds.

Credits:
- Dariia Porechna (`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)
- Lamb (`@lamb356`)
- CyberAxe (`@Jbenisek`, `8d692357`)
- Devon Jonte
- Li et al. (`ePrint 2026/1120`)
-/

namespace Sha256Sub82F0TwinsExactHProofs

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def andNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, m, x => (if m % 2 == 1 then x % 2 else 0) + 2 * andNat d (m / 2) (x / 2)

def xorNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => (if a % 2 == b % 2 then 0 else 1) + 2 * xorNat d (a / 2) (b / 2)

def bitOf (x i : Nat) : Nat :=
  (x / 2^i) % 2

def allBelowPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allBelowPow2 d lo p && allBelowPow2 d (lo + 2 ^ d) p

private theorem testBit_eq_mod2 (z k : Nat) : z.testBit k = decide ((z / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have h : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h0 : (z / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

abbrev Vec4 := Nat × Nat × Nat × Nat

def v4Zero : Vec4 := (0, 0, 0, 0)

def v4Init0 : Vec4 := (1, 0, 0, 0)

def v4Get (v : Vec4) (s : Nat) : Nat :=
  match s with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2
  | _ => 0

def v4Add (a b : Vec4) : Vec4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def v4AddAt (v : Vec4) (s val : Nat) : Vec4 :=
  match s with
  | 0 => (v.1 + val, v.2.1, v.2.2.1, v.2.2.2)
  | 1 => (v.1, v.2.1 + val, v.2.2.1, v.2.2.2)
  | 2 => (v.1, v.2.1, v.2.2.1 + val, v.2.2.2)
  | 3 => (v.1, v.2.1, v.2.2.1, v.2.2.2 + val)
  | _ => v

def v4Sum (v : Vec4) : Nat := v.1 + v.2.1 + v.2.2.1 + v.2.2.2

def v4Dot (a b : Vec4) : Nat :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

def tw6Lo30 : List Nat :=
  [0x359db3a9, 0x35ddb3a9, 0x361db3a9, 0x361e33a9, 0x35de33a9, 0x359e33a9]

def nfaStepBit (a4i a3i c6i e8i e7i fi s a2i : Nat) : Nat :=
  let cy := s / 2
  let bw := s % 2
  let e6i := (a2i + c6i + cy) % 2
  let cyo := (a2i + c6i + cy) / 2
  let mj := (a4i + a3i + a2i) / 2
  let chi := if e8i == 1 then e7i else e6i
  let diff := (mj + 2 - chi - bw) % 2
  let bwo := if mj < chi + bw then 1 else 0
  if diff == fi then cyo * 2 + bwo else 4

def nfaCountStep (a4i a3i c6i e8i e7i fi : Nat) (v : Vec4) : Vec4 :=
  let stepS (s : Nat) (acc : Vec4) : Vec4 :=
    let cs := v4Get v s
    if cs == 0 then acc
    else
      let n0 := nfaStepBit a4i a3i c6i e8i e7i fi s 0
      let n1 := nfaStepBit a4i a3i c6i e8i e7i fi s 1
      v4AddAt (v4AddAt acc n0 cs) n1 cs
  stepS 3 (stepS 2 (stepS 1 (stepS 0 v4Zero)))

def nfaCountBits (nb i0 a4 a3 c6 e8 e7 fib : Nat) (v : Vec4) : Vec4 :=
  match nb with
  | 0 => v
  | k + 1 =>
    let v' := nfaCountStep (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0)
                (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) v
    nfaCountBits k (i0 + 1) a4 a3 c6 e8 e7 fib v'

def packW0 (u : Nat) : Nat :=
  (u % 8) + (((u / 8) % 2) + (((u / 16) % 2) + (((u / 32) % 2) + ((u / 64) % 2) * 4) * 4) * 4) * 16

def packW1 (u : Nat) : Nat :=
  (u % 4) + (1 + (((u / 4) % 8) + (1 + ((u / 32) % 8) * 2) * 8) * 2) * 4

def packW2 (u : Nat) : Nat :=
  (u % 16) + (1 + (((u / 16) % 2) + (1 + ((u / 32) % 8) * 2) * 2) * 2) * 16

def valid0Nat (w0 : Nat) : Bool :=
  (andNat 12 0xaa8 w0 == 0) && (andNat 12 0x040 ((0xe1e + 4096 - w0) % 4096) == 0)

def valid1Nat (w1 : Nat) : Bool :=
  (andNat 10 0x044 w1 == 0x044) && (andNat 10 0x17e ((0x070 + 1024 - w1) % 1024) == 0x12c)

def valid2Nat (w2 : Nat) : Bool :=
  (andNat 10 0x050 w2 == 0x050) && (andNat 10 0x044 ((0x08c + 1024 - w2 - 1) % 1024) == 0)

def w0List : List Nat := (List.range 128).map packW0 |>.filter valid0Nat

def w1List : List Nat := (List.range 256).map packW1 |>.filter valid1Nat

def w2List : List Nat := (List.range 256).map packW2 |>.filter valid2Nat

def maj12 (a b c : Nat) : Nat := xorNat 12 (andNat 12 a b) (xorNat 12 (andNat 12 a c) (andNat 12 b c))

def maj10 (a b c : Nat) : Nat := xorNat 10 (andNat 10 a b) (xorNat 10 (andNat 10 a c) (andNat 10 b c))

def chunk0Triple (w0 : Nat) : Nat × Nat × Nat × Nat :=
  let a3_0 := 0xff8 - w0
  let e7_0 := (a3_0 + 0xe26) % 4096
  let m0 := maj12 0xe05 0x19a a3_0
  let c6_0 := (0xc6c + 4096 - m0) % 4096
  let br_c6 := if 0xc6c < m0 then 1 else 0
  (a3_0, e7_0, c6_0, br_c6)

def chunk1Triple (w1 br_c6_12 : Nat) : Nat × Nat × Nat × Nat :=
  let a3_1 := (0x281 + 1024 - w1) % 1024
  let ba22 := if 0x281 < w1 then 1 else 0
  let e7_1 := (a3_1 + 0x1ee + 1) % 1024
  let m1 := maj10 0x2a9 0x142 a3_1
  let c6_1 := (0x0c6 + 1024 - m1 - br_c6_12) % 1024
  (a3_1, e7_1, c6_1, ba22)

def chunk2Triple (w2 ba22 : Nat) : Nat × Nat × Nat :=
  let a3_2 := (0x2c4 + 1024 - w2 - ba22) % 1024
  let e7_2 := (a3_2 + 0x1c7 + ba22) % 1024
  let m2 := maj10 0x07f 0x358 a3_2
  let c6_2 := (0x2e6 + 1024 - m2 - 1) % 1024
  (a3_2, e7_2, c6_2)

private def bNat (b : Bool) : Nat := if b then 1 else 0

private theorem bitOf_eq_bNat (x i : Nat) : bitOf x i = bNat (x.testBit i) := by
  rw [testBit_eq_mod2]
  unfold bitOf bNat
  have hm : (x / 2^i) % 2 = 0 ∨ (x / 2^i) % 2 = 1 := by omega
  rcases hm with hm | hm <;> simp [hm]

private theorem testBit_eq_bitOf_one (x i : Nat) : x.testBit i = (bitOf x i == 1) := by
  rw [bitOf_eq_bNat]; cases x.testBit i <;> rfl

private theorem bool_trans_eq :
    ∀ (a4 a3 c6 e8 e7 fi cy bw a2 : Bool),
      let cyN := bNat cy; let bwN := bNat bw; let a2N := bNat a2
      let e6 := if (cyN + a2N) % 2 == 0 then c6 else !c6
      let cyo := match cyN, a2N with | 0, 0 => false | 1, 1 => true | _, _ => c6
      let mj := if a2N == 0 then a4 && a3 else a4 || a3
      let chi := (e8 && e7) || ((!e8) && e6)
      let diff := (mj ^^ chi) ^^ bw
      let ok := !(diff ^^ fi)
      let bwo := if bwN == 0 then (!mj) && chi else (!mj) || chi
      let t := nfaStepBit (bNat a4) (bNat a3) (bNat c6) (bNat e8) (bNat e7) (bNat fi) (cyN * 2 + bwN) a2N
      ((ok && !cyo && !bwo) = (t == 0)) ∧
      ((ok && !cyo && bwo) = (t == 1)) ∧
      ((ok && cyo && !bwo) = (t == 2)) ∧
      ((ok && cyo && bwo) = (t == 3)) := by
  decide

private def spreadMask : Nat → Nat → Nat → Nat
  | 0, bw, m => if m % 2 == 1 then (1 <<< bw) - 1 else 0
  | d + 1, bw, m =>
    let k := 2^d
    spreadMask d bw m ||| ((spreadMask d bw (m >>> k)) <<< (k * bw))

private theorem spreadMask_lt (d bw m : Nat) : spreadMask d bw m < 2^(2^d * bw) := by
  induction d generalizing m with
  | zero =>
    simp only [spreadMask, Nat.pow_zero, Nat.one_mul, Nat.shiftLeft_eq]
    split <;> have := Nat.two_pow_pos bw <;> omega
  | succ d ih =>
    simp only [spreadMask]
    have hsplit : 2^(d + 1) * bw = 2^d * bw + 2^d * bw := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    have hpow : 2^(2^(d + 1) * bw) = 2^(2^d * bw) * 2^(2^d * bw) := by rw [← Nat.pow_add, hsplit]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le (ih m) (Nat.pow_le_pow_right (by omega) (by rw [hsplit]; omega))
    · rw [Nat.shiftLeft_eq, hpow]
      exact Nat.mul_lt_mul_of_pos_right (ih (m >>> 2^d)) (Nat.two_pow_pos _)

private theorem spreadMask_testBit (d bw m i : Nat) (hbw : 0 < bw) (hi : i < 2^d * bw) :
    (spreadMask d bw m).testBit i = m.testBit (i / bw) := by
  induction d generalizing m i with
  | zero =>
    simp only [spreadMask, Nat.pow_zero, Nat.one_mul, Nat.shiftLeft_eq] at hi ⊢
    rw [Nat.div_eq_of_lt hi]
    have h1 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases h1 with h | h
    · simp [h, Nat.testBit_zero]
    · simp only [h, beq_self_eq_true, ↓reduceIte, Nat.testBit_two_pow_sub_one, Nat.testBit_zero]
      simp [hi]
  | succ d ih =>
    simp only [spreadMask, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hsplit : 2^(d + 1) * bw = 2^d * bw + 2^d * bw := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    by_cases hlt : i < 2^d * bw
    · have hge : ¬(i ≥ 2^d * bw) := by omega
      simp only [hge, decide_false, Bool.false_and, Bool.or_false]
      exact ih m i hlt
    · have hge : i ≥ 2^d * bw := by omega
      have hlo_f : (spreadMask d bw m).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (spreadMask_lt d bw m) (Nat.pow_le_pow_right (by omega) hge))
      simp only [hlo_f, Bool.false_or, hge, decide_true, Bool.true_and]
      rw [ih (m >>> 2^d) (i - 2^d * bw) (by omega), Nat.testBit_shiftRight]
      congr 1
      have heq : (i - 2^d * bw) + 2^d * bw = i := by omega
      have hdiv := Nat.add_mul_div_right (i - 2^d * bw) (2^d) hbw
      rw [heq] at hdiv
      rw [hdiv, Nat.add_comm]

private def spreadOne : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, bw => spreadOne d bw ||| (spreadOne d bw <<< (2^d * bw))

private def laneVal (bw x j : Nat) : Nat := (x >>> (j * bw)) % 2^bw

private theorem spreadOne_lt (d bw : Nat) (hbw : 0 < bw) : spreadOne d bw < 2^(2^d * bw) := by
  induction d with
  | zero =>
    simp only [spreadOne, Nat.pow_zero, Nat.one_mul]
    have : 2 ≤ 2^bw := by calc 2 = 2^1 := by omega
      _ ≤ 2^bw := Nat.pow_le_pow_right (by omega) hbw
    omega
  | succ d ih =>
    simp only [spreadOne]
    have hsplit : 2^(d + 1) * bw = 2^d * bw + 2^d * bw := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    have hpow : 2^(2^(d + 1) * bw) = 2^(2^d * bw) * 2^(2^d * bw) := by rw [← Nat.pow_add, hsplit]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by rw [hsplit]; omega))
    · rw [Nat.shiftLeft_eq, hpow]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private theorem spreadOne_laneVal (d bw j : Nat) (hbw : 0 < bw) (hj : j < 2^d) :
    laneVal bw (spreadOne d bw) j = 1 := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < bw
  · have hbit : ∀ d' i, i < 2^d' * bw → (spreadOne d' bw).testBit i = decide (i % bw = 0) := by
      intro d'; induction d' with
      | zero =>
        intro i hi; simp only [spreadOne, Nat.pow_zero, Nat.one_mul] at hi ⊢
        cases i with
        | zero => simp
        | succ i =>
          have hlt2 : 1 < 2^(i + 1) := by
            calc 1 < 2^1 := by omega
              _ ≤ 2^(i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow hlt2, Nat.mod_eq_of_lt (by omega)]; simp
      | succ d' ih' =>
        intro i hi; simp only [spreadOne, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hsplit : 2^(d' + 1) * bw = 2^d' * bw + 2^d' * bw := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
        by_cases hlt : i < 2^d' * bw
        · simp [show ¬(i ≥ 2^d' * bw) by omega, ih' i hlt]
        · have hge : i ≥ 2^d' * bw := by omega
          have hlo : (spreadOne d' bw).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (spreadOne_lt d' bw hbw) (Nat.pow_le_pow_right (by omega) hge))
          rw [hlo]; simp only [Bool.false_or, hge, decide_true, Bool.true_and, ih' (i - 2^d' * bw) (by omega)]
          have heq : (i - 2^d' * bw) + 2^d' * bw = i := by omega
          have hm := Nat.add_mul_mod_self_right (i - 2^d' * bw) (2^d') bw
          rw [heq] at hm; rw [hm]
    have hi : j * bw + k < 2^d * bw := by
      have : (j + 1) * bw ≤ 2^d * bw := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_shiftRight, hbit d _ hi]
    have hm : (j * bw + k) % bw = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    rw [hm]; cases k with
    | zero => simp
    | succ n =>
      have hlt2 : 1 < 2^(n + 1) :=
        Nat.lt_of_lt_of_le (by omega : 1 < 2^1) (Nat.pow_le_pow_right (by omega) (by omega))
      simp only [Nat.succ_ne_zero, decide_false]; exact (Nat.testBit_lt_two_pow hlt2).symm
  · have hlt2 : 1 < 2^bw := by
      calc 1 < 2^1 := by omega
        _ ≤ 2^bw := Nat.pow_le_pow_right (by omega) hbw
    simp [Nat.testBit_mod_two_pow, hk]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (show 0 < 2 by omega) (show bw ≤ k by omega)))

private theorem laneVal_gate (d bw v m j : Nat) (hbw : 0 < bw) (hj : j < 2^d) :
    laneVal bw (v &&& spreadMask d bw m) j = if m.testBit j then laneVal bw v j else 0 := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < bw
  · have hi : j * bw + k < 2^d * bw := by
      have : (j + 1) * bw ≤ 2^d * bw := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hdiv : (j * bw + k) / bw = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbw, Nat.div_eq_of_lt hk, Nat.zero_add]
    cases hm : m.testBit j <;>
      simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and,
            spreadMask_testBit d bw m (j * bw + k) hbw hi, hdiv, hm, hk]
  · cases m.testBit j <;> simp [Nat.testBit_mod_two_pow, hk]

private theorem add_div_no_carry (bw n a b : Nat)
    (h : ∀ j, j < n → laneVal bw a j + laneVal bw b j < 2^bw) :
    (a + b) / 2^(n * bw) = a / 2^(n * bw) + b / 2^(n * bw) ∧
    (a + b) % 2^(n * bw) = a % 2^(n * bw) + b % 2^(n * bw) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rcases ih (fun j hj => h j (by omega)) with ⟨hdiv, hmod⟩
    let P := 2^(n * bw); let B := 2^bw
    have hP : 0 < P := Nat.two_pow_pos _; have hB : 0 < B := Nat.two_pow_pos _
    have hPB : 2^((n + 1) * bw) = P * B := by dsimp [P, B]; rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul]
    have hstep : a / P % B + b / P % B < B := by
      have hs := h n (by omega); unfold laneVal at hs; simp only [Nat.shiftRight_eq_div_pow] at hs; exact hs
    have hsplit : ∀ x, x = x % P + P * (x / P % B) + (P * B) * (x / (P * B)) ∧
                       x % (P * B) = x % P + P * (x / P % B) := fun x => by
      have h1 := Nat.div_add_mod x P; have h2 := Nat.div_add_mod (x / P) B
      have h3 : x / P / B = x / (P * B) := Nat.div_div_eq_div_mul x P B
      have hlo : x % P + P * (x / P % B) < P * B := by
        have hm1 : x % P < P := Nat.mod_lt _ hP
        have hm2 : x / P % B < B := Nat.mod_lt _ hB
        calc x % P + P * (x / P % B) < P + P * (x / P % B) := Nat.add_lt_add_right hm1 _
          _ = P * (x / P % B + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ P * B := Nat.mul_le_mul_left P hm2
      have heq : x = x % P + P * (x / P % B) + (P * B) * (x / (P * B)) := by
        rw [← h3]
        calc x = P * (x / P) + x % P := h1.symm
          _ = P * (B * (x / P / B) + x / P % B) + x % P := by rw [h2]
          _ = x % P + P * (x / P % B) + (P * B) * (x / P / B) := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
      exact ⟨heq, by
        have hm := Nat.add_mul_mod_self_left (x % P + P * (x / P % B)) (P * B) (x / (P * B))
        rw [← heq] at hm; rw [hm, Nat.mod_eq_of_lt hlo]⟩
    have ha := hsplit a; have hb := hsplit b
    have hsum_mod : a % P + b % P < P := by rw [← hmod]; exact Nat.mod_lt (a + b) hP
    have hlo_sum : (a % P + b % P) + P * (a / P % B + b / P % B) < P * B := by
      calc (a % P + b % P) + P * (a / P % B + b / P % B) < P + P * (a / P % B + b / P % B) := Nat.add_lt_add_right hsum_mod _
        _ = P * (a / P % B + b / P % B + 1) := by rw [Nat.mul_add P _ 1, Nat.mul_one]; omega
        _ ≤ P * B := Nat.mul_le_mul_left P hstep
    have hab : a + b = ((a % P + b % P) + P * (a / P % B + b / P % B)) +
                       (P * B) * (a / (P * B) + b / (P * B)) := by
      calc a + b = (a % P + P * (a / P % B) + (P * B) * (a / (P * B))) +
                   (b % P + P * (b / P % B) + (P * B) * (b / (P * B))) := by rw [← ha.1, ← hb.1]
        _ = _ := by rw [Nat.mul_add P, Nat.mul_add (P * B)]; omega
    rw [hPB]
    exact ⟨by rw [hab, Nat.add_mul_div_left _ _ (Nat.mul_pos hP hB), Nat.div_eq_of_lt hlo_sum, Nat.zero_add],
           by rw [hab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_sum, ha.2, hb.2, Nat.mul_add]; omega⟩

private theorem laneVal_add (bw a b j : Nat)
    (h : ∀ k, k ≤ j → laneVal bw a k + laneVal bw b k < 2^bw) :
    laneVal bw (a + b) j = laneVal bw a j + laneVal bw b j := by
  have hd := (add_div_no_carry bw j a b (fun k hk => h k (by omega))).1
  unfold laneVal; simp only [Nat.shiftRight_eq_div_pow]
  rw [hd, Nat.add_mod, Nat.mod_eq_of_lt]
  have := h j (Nat.le_refl j); unfold laneVal at this; simp only [Nat.shiftRight_eq_div_pow] at this
  exact this

private theorem or_two_mul (a x : Nat) : a ||| (2 * x) = a % 2 + 2 * (a / 2 ||| x) := by
  apply Nat.eq_of_testBit_eq; intro i; cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases ha with ha | ha <;> simp [ha, Nat.mul_mod_right, Nat.add_mul_mod_self_left]
  | succ i =>
    have hdiv : (a % 2 + 2 * (a / 2 ||| x)) / 2 = a / 2 ||| x := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt (Nat.mod_lt a (by omega)), Nat.zero_add]
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv, Nat.testBit_or]
    simp

private theorem or_shift_eq_add (a b s : Nat) (ha : a < 2^s) : a ||| (b <<< s) = a + b * 2^s := by
  induction s generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    simp [ha0]
  | succ s ih =>
    have hpow : 2^(s + 1) = 2 * 2^s := by rw [Nat.pow_succ]; omega
    have hsh : b <<< (s + 1) = 2 * (b <<< s) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
    rw [hsh, or_two_mul, ih (a / 2) (by omega), Nat.mul_add]
    have hm : a % 2 + 2 * (a / 2) = a := Nat.mod_add_div a 2
    rw [← Nat.add_assoc, hm, hpow, ← Nat.mul_assoc, Nat.mul_comm 2 b, Nat.mul_assoc]

private theorem spreadMask_mod (d bw x : Nat) : spreadMask d bw x = spreadMask d bw (x % 2^(2^d)) := by
  induction d generalizing x with
  | zero => simp [spreadMask]
  | succ d ih =>
    simp only [spreadMask]
    rw [ih x, ih (x >>> 2^d)]
    have hp : 2^(2^(d + 1)) = 2^(2^d) * 2^(2^d) := by rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    rw [hp]
    have h1 : x % (2^(2^d) * 2^(2^d)) % 2^(2^d) = x % 2^(2^d) := Nat.mod_mod_of_dvd x (Nat.dvd_mul_right _ _)
    have h2' : (x % (2^(2^d) * 2^(2^d))) / 2^(2^d) = (x / 2^(2^d)) % 2^(2^d) := by
      let q := 2^(2^d)
      have hq : 0 < q := Nat.two_pow_pos _
      have heq : x = (x % q + q * (x / q % q)) + (q * q) * (x / q / q) := by
        have a1 := Nat.div_add_mod x q; have a2 := Nat.div_add_mod (x / q) q
        rw [← a2, Nat.mul_add, ← Nat.mul_assoc] at a1; omega
      have hlt : x % q + q * (x / q % q) < q * q := by
        calc x % q + q * (x / q % q) < q + q * (x / q % q) := Nat.add_lt_add_right (Nat.mod_lt _ hq) _
          _ = q * (x / q % q + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ q * q := Nat.mul_le_mul_left q (Nat.mod_lt _ hq)
      have hmod_eq : x % (q * q) = x % q + q * (x / q % q) := by
        have hm := Nat.add_mul_mod_self_left (x % q + q * (x / q % q)) (q * q) (x / q / q)
        rw [← heq] at hm; rw [hm, Nat.mod_eq_of_lt hlt]
      rw [hmod_eq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq), Nat.zero_add]
    rw [ih (x % (2^(2^d) * 2^(2^d))), ih ((x % (2^(2^d) * 2^(2^d))) >>> 2^d)]
    simp only [Nat.shiftRight_eq_div_pow, h1, h2', Nat.mod_mod]

private theorem shiftRight_add_eq (m a b : Nat) : (m >>> a) >>> b = m >>> (a + b) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]

private theorem range'_256 : List.range' 0 256 =
    ((List.range' 0 32 ++ List.range' 32 32) ++ (List.range' 64 32 ++ List.range' 96 32)) ++
    ((List.range' 128 32 ++ List.range' 160 32) ++ (List.range' 192 32 ++ List.range' 224 32)) := by
  have hs : ∀ s m n, List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := fun _ _ _ => by simp
  rw [show (256:Nat) = 128 + 128 from rfl, hs, show (128:Nat) = 64 + 64 from rfl, hs, hs,
      show (64:Nat) = 32 + 32 from rfl, hs, hs, hs, hs]

private theorem lt_pow_add_or (a b p q : Nat) (ha : a < 2^p) (hb : b < 2^q) :
    a ||| (b <<< p) < 2^(p + q) := by
  apply Nat.or_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2^p) (2^q)]
  exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)

private theorem block4_mul_eq (f : Nat → Nat) (M C K : Nat) (_hK : 0 < K)
    (hfM : ∀ x, f x ≤ M) (hMC : M * C < 2^K) (hM_lt : M < 2^K) (m : Nat) :
    let d := f m ||| (f (m >>> 8) <<< K) ||| (f (m >>> 16) <<< (2 * K)) ||| (f (m >>> 24) <<< (3 * K))
    d * C = ((f m * C) ||| ((f (m >>> 8) * C) <<< K)) |||
            (((f (m >>> 16) * C) ||| ((f (m >>> 24) * C) <<< K)) <<< (2 * K)) := by
  have hf_lt : ∀ x, f x < 2^K := fun x => Nat.lt_of_le_of_lt (hfM x) hM_lt
  have hfc_lt : ∀ x, f x * C < 2^K := fun x => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right C (hfM x)) hMC
  have h01 : f m ||| (f (m >>> 8) <<< K) < 2^(2 * K) := by
    rw [Nat.two_mul]; exact lt_pow_add_or _ _ K K (hf_lt _) (hf_lt _)
  have h012 : f m ||| (f (m >>> 8) <<< K) ||| (f (m >>> 16) <<< (2 * K)) < 2^(3 * K) := by
    rw [show 3 * K = 2 * K + K from by omega]; exact lt_pow_add_or _ _ (2 * K) K h01 (hf_lt _)
  have hc01 : (f m * C) ||| ((f (m >>> 8) * C) <<< K) < 2^(2 * K) := by
    rw [Nat.two_mul]; exact lt_pow_add_or _ _ K K (hfc_lt _) (hfc_lt _)
  dsimp only
  rw [or_shift_eq_add _ _ (3 * K) h012, or_shift_eq_add _ _ (2 * K) h01, or_shift_eq_add _ _ K (hf_lt _)]
  rw [or_shift_eq_add _ _ (2 * K) hc01, or_shift_eq_add _ _ K (hfc_lt _), or_shift_eq_add _ _ K (hfc_lt _)]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [Nat.mul_right_comm _ (2^(3*K)) _, Nat.mul_right_comm _ (2^(2*K)) _, Nat.mul_right_comm _ (2^K) _]
  rw [show 2^(3*K) = 2^K * 2^(2*K) from by rw [← Nat.pow_add]; congr 1; omega]
  rw [Nat.add_mul, Nat.mul_right_comm _ (2^K) _]
  ac_rfl

private def dil8_13 (b : Nat) : Nat := ((b &&& 0xff) * 0x1001001001001001001001) &&& 0x80040020010008004002001

private def sf6_13 (m : Nat) : Nat :=
  if m == 0 then 0
  else
    ((dil8_13 m ||| (dil8_13 (m >>> 8) <<< 104) ||| (dil8_13 (m >>> 16) <<< 208) ||| (dil8_13 (m >>> 24) <<< 312))
    ||| ((dil8_13 (m >>> 32) ||| (dil8_13 (m >>> 40) <<< 104) ||| (dil8_13 (m >>> 48) <<< 208) ||| (dil8_13 (m >>> 56) <<< 312)) <<< 416)) * 0x1fff

private theorem dil8_13_mul_eq (b : Nat) : dil8_13 b * 0x1fff = spreadMask 3 13 b := by
  have hmod : dil8_13 b = dil8_13 (b % 256) := by
    unfold dil8_13; rw [Nat.and_two_pow_sub_one_eq_mod b 8, Nat.and_two_pow_sub_one_eq_mod (b % 256) 8, Nat.mod_mod]
  rw [hmod, spreadMask_mod 3 13 b]
  have hlt : b % 256 < 256 := Nat.mod_lt b (by omega)
  have hchk : (List.range' 0 256).all (fun x => dil8_13 x * 0x1fff == spreadMask 3 13 x) = true := by
    rw [range'_256]; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) (b % 256) (by simp [List.mem_range']; omega))

private theorem spreadMask_6_13_eq (m : Nat) : spreadMask 6 13 m = sf6_13 m := by
  unfold sf6_13
  by_cases hm0 : m = 0
  · subst hm0; simp [spreadMask]
  · simp only [show (m == 0) = false from decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    have hg_mul : ∀ x, (dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208) ||| (dil8_13 (x >>> 24) <<< 312)) * 0x1fff = spreadMask 5 13 x := fun x => by
      have h := block4_mul_eq dil8_13 0x80040020010008004002001 0x1fff 104 (by omega) (fun _ => Nat.and_le_right) (by decide) (by decide) x
      rw [h]; simp only [dil8_13_mul_eq]
      simp only [spreadMask, shiftRight_add_eq]
    have hlt_g : ∀ x, dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208) ||| (dil8_13 (x >>> 24) <<< 312) < 2^(2^5 * 13) := fun x => by
      have hd : ∀ y, dil8_13 y < 2^104 := fun y => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have h01 : dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) < 2^(104 + 104) := lt_pow_add_or _ _ 104 104 (hd _) (hd _)
      have h012 : dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208) < 2^(208 + 104) := lt_pow_add_or _ _ 208 104 h01 (hd _)
      have hsh : (208 + 104) + 104 = 2^5 * 13 := rfl
      have h0123 := lt_pow_add_or (dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208)) (dil8_13 (x >>> 24)) (208 + 104) 104 h012 (hd _)
      exact hsh ▸ h0123
    have hlt_g' : ∀ x, (dil8_13 x ||| (dil8_13 (x >>> 8) <<< 104) ||| (dil8_13 (x >>> 16) <<< 208) ||| (dil8_13 (x >>> 24) <<< 312)) * 0x1fff < 2^(2^5 * 13) := fun x => by
      rw [hg_mul]; exact spreadMask_lt 5 13 x
    have h32 : ∀ x, (x >>> 32) >>> 8 = x >>> 40 ∧ (x >>> 32) >>> 16 = x >>> 48 ∧ (x >>> 32) >>> 24 = x >>> 56 :=
      fun x => ⟨shiftRight_add_eq x 32 8, shiftRight_add_eq x 32 16, shiftRight_add_eq x 32 24⟩
    rw [← (h32 m).1, ← (h32 m).2.1, ← (h32 m).2.2]
    rw [or_shift_eq_add _ _ (2^5 * 13) (hlt_g m), Nat.add_mul, Nat.mul_right_comm, ← or_shift_eq_add _ _ (2^5 * 13) (hlt_g' m), hg_mul, hg_mul]
    simp only [spreadMask]

private def dil8_9 (b : Nat) : Nat := ((b &&& 0xff) * 0x101010101010101) &&& 0x8040201008040201

private def sf5_9 (m : Nat) : Nat :=
  if m == 0 then 0
  else
    (dil8_9 m ||| (dil8_9 (m >>> 8) <<< 72) ||| (dil8_9 (m >>> 16) <<< 144) ||| (dil8_9 (m >>> 24) <<< 216)) * 0x1ff

private theorem dil8_9_mul_eq (b : Nat) : dil8_9 b * 0x1ff = spreadMask 3 9 b := by
  have hmod : dil8_9 b = dil8_9 (b % 256) := by
    unfold dil8_9; rw [Nat.and_two_pow_sub_one_eq_mod b 8, Nat.and_two_pow_sub_one_eq_mod (b % 256) 8, Nat.mod_mod]
  rw [hmod, spreadMask_mod 3 9 b]
  have hlt : b % 256 < 256 := Nat.mod_lt b (by omega)
  have hchk : (List.range' 0 256).all (fun x => dil8_9 x * 0x1ff == spreadMask 3 9 x) = true := by
    rw [range'_256]; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) (b % 256) (by simp [List.mem_range']; omega))

private theorem spreadMask_5_9_eq (m : Nat) : spreadMask 5 9 m = sf5_9 m := by
  unfold sf5_9
  by_cases hm0 : m = 0
  · subst hm0; simp [spreadMask]
  · simp only [show (m == 0) = false from decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    have h := block4_mul_eq dil8_9 0x8040201008040201 0x1ff 72 (by omega) (fun _ => Nat.and_le_right) (by decide) (by decide) m
    dsimp only at h; rw [h]; simp only [dil8_9_mul_eq]
    simp only [spreadMask, shiftRight_add_eq]

private def spreadMaskFast (d bw m : Nat) : Nat :=
  if d == 6 && bw == 13 then sf6_13 m
  else if d == 5 && bw == 9 then sf5_9 m
  else spreadMask d bw m

private theorem spreadMaskFast_eq (d bw m : Nat) : spreadMaskFast d bw m = spreadMask d bw m := by
  unfold spreadMaskFast
  by_cases h1 : d == 6 && bw == 13
  · rw [h1]; simp only [↓reduceIte]
    have hd : d = 6 := by simp [Bool.and_eq_true] at h1; exact h1.1
    have hb : bw = 13 := by simp [Bool.and_eq_true] at h1; exact h1.2
    subst hd; subst hb; exact (spreadMask_6_13_eq m).symm
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : d == 5 && bw == 9
    · rw [h2]; simp only [↓reduceIte]
      have hd : d = 5 := by simp [Bool.and_eq_true] at h2; exact h2.1
      have hb : bw = 9 := by simp [Bool.and_eq_true] at h2; exact h2.2
      subst hd; subst hb; exact (spreadMask_5_9_eq m).symm
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]

private def bsCntStepOne (M bw d a4 a3 c6 e8 e7 fi vs : Nat) (cy bw0 a2 : Nat) (acc : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  let nc6 := M ^^^ c6; let ne8 := M ^^^ e8
  let e6 := if (cy + a2) % 2 == 0 then c6 else nc6
  let cyo := match cy, a2 with | 0, 0 => 0 | 1, 1 => M | _, _ => c6
  let mj := if a2 == 0 then a4 &&& a3 else a4 ||| a3
  let chi := (e8 &&& e7) ||| (ne8 &&& e6)
  let diff := (mj ^^^ chi) ^^^ (if bw0 == 1 then M else 0)
  let ok := M ^^^ (diff ^^^ fi)
  let bwo := if bw0 == 0 then (M ^^^ mj) &&& chi else (M ^^^ mj) ||| chi
  let ncyo := M ^^^ cyo; let nbwo := M ^^^ bwo
  (acc.1 + (vs &&& spreadMaskFast d bw ((ok &&& ncyo) &&& nbwo)),
   acc.2.1 + (vs &&& spreadMaskFast d bw ((ok &&& ncyo) &&& bwo)),
   acc.2.2.1 + (vs &&& spreadMaskFast d bw ((ok &&& cyo) &&& nbwo)),
   acc.2.2.2 + (vs &&& spreadMaskFast d bw ((ok &&& cyo) &&& bwo)))

private def bsCntStep (M bw d a4 a3 c6 e8 e7 fi : Nat) (v : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let r0 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.1 0 0 0 (0, 0, 0, 0)
  let r1 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.1 0 0 1 r0
  let r2 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.1 0 1 0 r1
  let r3 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.1 0 1 1 r2
  let r4 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.1 1 0 0 r3
  let r5 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.1 1 0 1 r4
  let r6 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 0 r5
  bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 1 r6

private def bsCntRun (M bw d i0 : Nat) (a4s a3s c6s e8s e7s : List Nat) (f : Nat) (v : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  match a4s, a3s, c6s, e8s, e7s with
  | a4 :: r4, a3 :: r3, c6 :: rc, e8 :: r8, e7 :: r7 =>
    let fi := if (f >>> i0) % 2 == 1 then M else 0
    bsCntRun M bw d (i0 + 1) r4 r3 rc r8 r7 f (bsCntStep M bw d a4 a3 c6 e8 e7 fi v)
  | _, _, _, _, _ => v

private def v4OfNat4 (bw : Nat) (v : Nat × Nat × Nat × Nat) (j : Nat) : Vec4 :=
  (laneVal bw v.1 j, laneVal bw v.2.1 j, laneVal bw v.2.2.1 j, laneVal bw v.2.2.2 j)

private theorem bsCntStepOne_laneVal (M bw d a4 a3 c6 e8 e7 fi vs : Nat) (cy bw0 a2 : Bool)
    (acc : Nat × Nat × Nat × Nat) (j : Nat) (hbw : 0 < bw) (hj : j < 2^d)
    (hM : ∀ k, k ≤ j → M.testBit k = true)
    (hcap : ∀ k, k ≤ j →
      laneVal bw acc.1 k + laneVal bw acc.2.1 k + laneVal bw acc.2.2.1 k + laneVal bw acc.2.2.2 k +
      laneVal bw vs k < 2^bw) :
    let r := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi vs (bNat cy) (bNat bw0) (bNat a2) acc
    v4OfNat4 bw r j =
      v4AddAt (v4OfNat4 bw acc j)
        (nfaStepBit (bNat (a4.testBit j)) (bNat (a3.testBit j)) (bNat (c6.testBit j))
          (bNat (e8.testBit j)) (bNat (e7.testBit j)) (bNat (fi.testBit j)) (bNat cy * 2 + bNat bw0) (bNat a2))
        (laneVal bw vs j) := by
  have hg : ∀ (msk : Nat) (k : Nat), k ≤ j →
      laneVal bw (vs &&& spreadMask d bw msk) k ≤ laneVal bw vs k := fun msk k hk => by
    rw [laneVal_gate d bw vs msk k hbw (by omega)]; split <;> omega
  have htr := bool_trans_eq (a4.testBit j) (a3.testBit j) (c6.testBit j) (e8.testBit j) (e7.testBit j) (fi.testBit j) cy bw0 a2
  rcases htr with ⟨e0, e1, e2, e3⟩
  unfold bsCntStepOne v4OfNat4; simp only [spreadMaskFast_eq]
  have hl0 : ∀ msk, laneVal bw (acc.1 + (vs &&& spreadMask d bw msk)) j = laneVal bw acc.1 j + laneVal bw (vs &&& spreadMask d bw msk) j :=
    fun msk => laneVal_add bw acc.1 _ j (fun k hk => by have := hcap k hk; have := hg msk k hk; omega)
  have hl1 : ∀ msk, laneVal bw (acc.2.1 + (vs &&& spreadMask d bw msk)) j = laneVal bw acc.2.1 j + laneVal bw (vs &&& spreadMask d bw msk) j :=
    fun msk => laneVal_add bw acc.2.1 _ j (fun k hk => by have := hcap k hk; have := hg msk k hk; omega)
  have hl2 : ∀ msk, laneVal bw (acc.2.2.1 + (vs &&& spreadMask d bw msk)) j = laneVal bw acc.2.2.1 j + laneVal bw (vs &&& spreadMask d bw msk) j :=
    fun msk => laneVal_add bw acc.2.2.1 _ j (fun k hk => by have := hcap k hk; have := hg msk k hk; omega)
  have hl3 : ∀ msk, laneVal bw (acc.2.2.2 + (vs &&& spreadMask d bw msk)) j = laneVal bw acc.2.2.2 j + laneVal bw (vs &&& spreadMask d bw msk) j :=
    fun msk => laneVal_add bw acc.2.2.2 _ j (fun k hk => by have := hcap k hk; have := hg msk k hk; omega)
  rw [hl0, hl1, hl2, hl3]
  simp only [laneVal_gate d bw vs _ j hbw hj]
  have hMj := hM j (Nat.le_refl j)
  cases cy <;> cases bw0 <;> cases a2 <;>
    simp only [bNat, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hMj,
               Bool.true_xor, Nat.zero_testBit,
               Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
               Nat.add_zero, Nat.zero_add,
               show (0 == 1) = false from rfl, show (1 == 0) = false from rfl,
               Bool.not_false, Bool.not_true] at e0 e1 e2 e3 ⊢
  all_goals
    rw [e0, e1, e2, e3]
    generalize nfaStepBit _ _ _ _ _ _ _ _ = t
    match t with
    | 0 => simp [v4AddAt] | 1 => simp [v4AddAt] | 2 => simp [v4AddAt] | 3 => simp [v4AddAt] | _ + 4 => simp [v4AddAt]

private theorem bsCntStepOne_sum_le (M bw d a4 a3 c6 e8 e7 fi vs : Nat) (cy bw0 a2 : Bool)
    (acc : Nat × Nat × Nat × Nat) (k : Nat) (hbw : 0 < bw) (hk : k < 2^d)
    (hM : ∀ k', k' ≤ k → M.testBit k' = true)
    (hcap : ∀ k', k' ≤ k →
      laneVal bw acc.1 k' + laneVal bw acc.2.1 k' + laneVal bw acc.2.2.1 k' + laneVal bw acc.2.2.2 k' +
      laneVal bw vs k' < 2^bw) :
    let r := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi vs (bNat cy) (bNat bw0) (bNat a2) acc
    laneVal bw r.1 k + laneVal bw r.2.1 k + laneVal bw r.2.2.1 k + laneVal bw r.2.2.2 k ≤
    laneVal bw acc.1 k + laneVal bw acc.2.1 k + laneVal bw acc.2.2.1 k + laneVal bw acc.2.2.2 k + laneVal bw vs k := by
  have h := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi vs cy bw0 a2 acc k hbw hk hM hcap
  have h1 := congrArg (fun w : Vec4 => w.1 + w.2.1 + w.2.2.1 + w.2.2.2) h
  dsimp only [v4OfNat4] at h1 ⊢
  rw [h1]
  match nfaStepBit (bNat (a4.testBit k)) (bNat (a3.testBit k)) (bNat (c6.testBit k)) (bNat (e8.testBit k)) (bNat (e7.testBit k)) (bNat (fi.testBit k)) (bNat cy * 2 + bNat bw0) (bNat a2) with
  | 0 => simp [v4AddAt]; omega | 1 => simp [v4AddAt]; omega | 2 => simp [v4AddAt]; omega | 3 => simp [v4AddAt]; omega | _ + 4 => simp [v4AddAt]

private theorem bsCntStep_laneVal (M bw d a4 a3 c6 e8 e7 fi : Nat)
    (v : Nat × Nat × Nat × Nat) (j : Nat) (hbw : 0 < bw) (hj : j < 2^d)
    (hM : ∀ k, k ≤ j → M.testBit k = true)
    (hcap : ∀ k, k ≤ j →
      2 * (laneVal bw v.1 k + laneVal bw v.2.1 k + laneVal bw v.2.2.1 k + laneVal bw v.2.2.2 k) < 2^bw) :
    let r := bsCntStep M bw d a4 a3 c6 e8 e7 fi v
    v4OfNat4 bw r j =
    nfaCountStep (bNat (a4.testBit j)) (bNat (a3.testBit j)) (bNat (c6.testBit j))
      (bNat (e8.testBit j)) (bNat (e7.testBit j)) (bNat (fi.testBit j)) (v4OfNat4 bw v j) ∧
    (laneVal bw r.1 j + laneVal bw r.2.1 j + laneVal bw r.2.2.1 j + laneVal bw r.2.2.2 j ≤
     2 * (laneVal bw v.1 j + laneVal bw v.2.1 j + laneVal bw v.2.2.1 j + laneVal bw v.2.2.2 j)) := by
  have hz : ∀ k, laneVal bw 0 k = 0 := fun k => by simp [laneVal]
  let fsum (x : Nat × Nat × Nat × Nat) (k : Nat) := laneVal bw x.1 k + laneVal bw x.2.1 k + laneVal bw x.2.2.1 k + laneVal bw x.2.2.2 k
  let r0 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.1 0 0 0 (0, 0, 0, 0)
  let r1 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.1 0 0 1 r0
  let r2 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.1 0 1 0 r1
  let r3 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.1 0 1 1 r2
  let r4 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.1 1 0 0 r3
  let r5 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.1 1 0 1 r4
  let r6 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 0 r5
  let r7 := bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 1 r6
  have s0 : ∀ k, k ≤ j → fsum r0 k ≤ laneVal bw v.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.1 false false false (0,0,0,0) k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := hcap k' (by omega); simp only [hz]; omega)
    exact (by simpa [fsum, r0, bNat, hz] using this)
  have s1 : ∀ k, k ≤ j → fsum r1 k ≤ 2 * laneVal bw v.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.1 false false true r0 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s0 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h0 := s0 k hk; change fsum r1 k ≤ fsum r0 k + laneVal bw v.1 k at this; omega
  have s2 : ∀ k, k ≤ j → fsum r2 k ≤ 2 * laneVal bw v.1 k + laneVal bw v.2.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.1 false true false r1 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s1 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h1 := s1 k hk; change fsum r2 k ≤ fsum r1 k + laneVal bw v.2.1 k at this; omega
  have s3 : ∀ k, k ≤ j → fsum r3 k ≤ 2 * laneVal bw v.1 k + 2 * laneVal bw v.2.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.1 false true true r2 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s2 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h2 := s2 k hk; change fsum r3 k ≤ fsum r2 k + laneVal bw v.2.1 k at this; omega
  have s4 : ∀ k, k ≤ j → fsum r4 k ≤ 2 * laneVal bw v.1 k + 2 * laneVal bw v.2.1 k + laneVal bw v.2.2.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.2.1 true false false r3 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s3 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h3 := s3 k hk; change fsum r4 k ≤ fsum r3 k + laneVal bw v.2.2.1 k at this; omega
  have s5 : ∀ k, k ≤ j → fsum r5 k ≤ 2 * laneVal bw v.1 k + 2 * laneVal bw v.2.1 k + 2 * laneVal bw v.2.2.1 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.2.1 true false true r4 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s4 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h4 := s4 k hk; change fsum r5 k ≤ fsum r4 k + laneVal bw v.2.2.1 k at this; omega
  have s6 : ∀ k, k ≤ j → fsum r6 k ≤ 2 * laneVal bw v.1 k + 2 * laneVal bw v.2.1 k + 2 * laneVal bw v.2.2.1 k + laneVal bw v.2.2.2 k := fun k hk => by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.2.2 true true false r5 k hbw (by omega) (fun k' hk' => hM k' (by omega)) (fun k' hk' => by have := s5 k' (by omega); have := hcap k' (by omega); dsimp only [fsum] at *; omega)
    have h5 := s5 k hk; change fsum r6 k ≤ fsum r5 k + laneVal bw v.2.2.2 k at this; omega
  have s7 : fsum r7 j ≤ 2 * fsum v j := by
    have := bsCntStepOne_sum_le M bw d a4 a3 c6 e8 e7 fi v.2.2.2 true true true r6 j hbw hj hM (fun k' hk' => by have := s6 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
    have h6 := s6 j (Nat.le_refl j); change fsum r7 j ≤ fsum r6 j + laneVal bw v.2.2.2 j at this; dsimp only [fsum] at *; omega
  refine ⟨?_, s7⟩
  have eq7 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.2.2 true true true r6 j hbw hj hM (fun k' hk' => by have := s6 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq6 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.2.2 true true false r5 j hbw hj hM (fun k' hk' => by have := s5 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq5 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.2.1 true false true r4 j hbw hj hM (fun k' hk' => by have := s4 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq4 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.2.1 true false false r3 j hbw hj hM (fun k' hk' => by have := s3 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq3 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.1 false true true r2 j hbw hj hM (fun k' hk' => by have := s2 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq2 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.2.1 false true false r1 j hbw hj hM (fun k' hk' => by have := s1 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq1 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.1 false false true r0 j hbw hj hM (fun k' hk' => by have := s0 k' hk'; have := hcap k' hk'; dsimp only [fsum] at *; omega)
  have eq0 := bsCntStepOne_laneVal M bw d a4 a3 c6 e8 e7 fi v.1 false false false (0,0,0,0) j hbw hj hM (fun k' hk' => by have := hcap k' hk'; simp only [hz]; omega)
  change v4OfNat4 bw r7 j = _
  simp only [bNat, ↓reduceIte, Bool.false_eq_true] at eq0 eq1 eq2 eq3 eq4 eq5 eq6 eq7
  change v4OfNat4 bw (bsCntStepOne M bw d a4 a3 c6 e8 e7 fi v.2.2.2 1 1 1 r6) j = _
  rw [eq7, eq6, eq5, eq4, eq3, eq2, eq1, eq0]
  have hz4 : v4OfNat4 bw (0, 0, 0, 0) j = v4Zero := by simp [v4OfNat4, v4Zero, hz]
  rw [hz4]
  unfold nfaCountStep; dsimp only [v4OfNat4, v4Get]
  have hadd0 : ∀ (acc : Vec4) (t : Nat), v4AddAt acc t 0 = acc := fun acc t => by
    match t with | 0 => simp [v4AddAt] | 1 => simp [v4AddAt] | 2 => simp [v4AddAt] | 3 => simp [v4AddAt] | _ + 4 => rfl
  by_cases h0 : laneVal bw v.1 j = 0 <;> by_cases h1 : laneVal bw v.2.1 j = 0 <;>
  by_cases h2 : laneVal bw v.2.2.1 j = 0 <;> by_cases h3 : laneVal bw v.2.2.2 j = 0 <;>
  simp [h0, h1, h2, h3, hadd0, Nat.add_zero, Nat.zero_add] <;>
  rfl

private theorem bsCntRun_laneVal (M bw d nb i0 a4 a3 c6 e8 e7 f : Nat)
    (a4s a3s c6s e8s e7s : List Nat) (v : Nat × Nat × Nat × Nat) (j : Nat) (B : Nat)
    (hbw : 0 < bw) (hj : j < 2^d)
    (hM : ∀ k, k ≤ j → M.testBit k = true)
    (hB : B * 2^nb < 2^bw)
    (hv : ∀ k, k ≤ j → laneVal bw v.1 k + laneVal bw v.2.1 k + laneVal bw v.2.2.1 k + laneVal bw v.2.2.2 k ≤ B)
    (hlen : a4s.length = nb ∧ a3s.length = nb ∧ c6s.length = nb ∧ e8s.length = nb ∧ e7s.length = nb)
    (hpl : ∀ idx, idx < nb →
      bNat ((a4s.getD idx 0).testBit j) = bitOf a4 (i0 + idx) ∧
      bNat ((a3s.getD idx 0).testBit j) = bitOf a3 (i0 + idx) ∧
      bNat ((c6s.getD idx 0).testBit j) = bitOf c6 (i0 + idx) ∧
      bNat ((e8s.getD idx 0).testBit j) = bitOf e8 (i0 + idx) ∧
      bNat ((e7s.getD idx 0).testBit j) = bitOf e7 (i0 + idx)) :
    v4OfNat4 bw (bsCntRun M bw d i0 a4s a3s c6s e8s e7s f v) j =
    nfaCountBits nb i0 a4 a3 c6 e8 e7 f (v4OfNat4 bw v j) := by
  induction nb generalizing i0 a4s a3s c6s e8s e7s v B with
  | zero =>
    rcases hlen with ⟨h1, h2, h3, h4, h5⟩
    cases a4s <;> cases a3s <;> cases c6s <;> cases e8s <;> cases e7s <;> simp_all [bsCntRun, nfaCountBits]
  | succ k ih =>
    rcases hlen with ⟨h1, h2, h3, h4, h5⟩
    cases a4s with | nil => simp at h1 | cons x4 r4 =>
    cases a3s with | nil => simp at h2 | cons x3 r3 =>
    cases c6s with | nil => simp at h3 | cons xc rc =>
    cases e8s with | nil => simp at h4 | cons x8 r8 =>
    cases e7s with | nil => simp at h5 | cons x7 r7 =>
    have hp0 := hpl 0 (by omega); simp only [List.getD_cons_zero, Nat.add_zero] at hp0
    have hfi : bNat ((if (f >>> i0) % 2 == 1 then M else 0).testBit j) = bitOf f i0 := by
      have hf : (f >>> i0) % 2 = bitOf f i0 := by rw [Nat.shiftRight_eq_div_pow]; rfl
      rw [hf]
      have hlt : bitOf f i0 = 0 ∨ bitOf f i0 = 1 := by unfold bitOf; omega
      rcases hlt with h | h <;> simp [h, bNat, hM j (Nat.le_refl j)]
    have h2B : (2 * B) * 2^k < 2^bw := by rw [Nat.pow_succ] at hB; rw [show 2 * B * 2^k = B * (2^k * 2) by ac_rfl]; exact hB
    have hstep_all : ∀ k', k' ≤ j →
        let r := bsCntStep M bw d x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) v
        laneVal bw r.1 k' + laneVal bw r.2.1 k' + laneVal bw r.2.2.1 k' + laneVal bw r.2.2.2 k' ≤ 2 * B := fun k' hk' => by
      have hcap' : ∀ k'', k'' ≤ k' →
          2 * (laneVal bw v.1 k'' + laneVal bw v.2.1 k'' + laneVal bw v.2.2.1 k'' + laneVal bw v.2.2.2 k'') < 2^bw :=
        fun k'' hk'' => by
          have := hv k'' (by omega)
          have hpow1 : 1 ≤ 2^k := Nat.two_pow_pos k
          calc 2 * (laneVal bw v.1 k'' + laneVal bw v.2.1 k'' + laneVal bw v.2.2.1 k'' + laneVal bw v.2.2.2 k'')
              ≤ 2 * B := Nat.mul_le_mul_left 2 this
            _ ≤ (2 * B) * 2^k := Nat.le_mul_of_pos_right _ hpow1
            _ < 2^bw := h2B
      have hs := (bsCntStep_laneVal M bw d x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) v k' hbw (by omega)
        (fun k'' hk'' => hM k'' (by omega)) hcap').2
      have := hv k' hk'; omega
    have hstep_j := (bsCntStep_laneVal M bw d x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) v j hbw hj hM
      (fun k'' hk'' => by
        have := hv k'' hk''; have hpow1 : 1 ≤ 2^k := Nat.two_pow_pos k
        calc 2 * (laneVal bw v.1 k'' + laneVal bw v.2.1 k'' + laneVal bw v.2.2.1 k'' + laneVal bw v.2.2.2 k'')
            ≤ 2 * B := Nat.mul_le_mul_left 2 this
          _ ≤ (2 * B) * 2^k := Nat.le_mul_of_pos_right _ hpow1
          _ < 2^bw := h2B)).1
    simp only [bsCntRun, nfaCountBits]
    rw [ih (i0 + 1) r4 r3 rc r8 r7 _ (2 * B) h2B hstep_all
          ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5⟩
          (fun idx hidx => by have hp := hpl (idx + 1) (by omega); simp only [List.getD_cons_succ] at hp; rw [show i0 + 1 + idx = i0 + (idx + 1) from by omega]; exact hp)]
    congr 1
    rw [hstep_j, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2, hfi]

private theorem range'_split (s m n : Nat) : List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := by
  simp

private theorem range_128_chunks : List.range 128 =
    List.range' 0 16 ++ List.range' 16 16 ++ List.range' 32 16 ++ List.range' 48 16 ++
    List.range' 64 16 ++ List.range' 80 16 ++ List.range' 96 16 ++ List.range' 112 16 := by
  rw [List.range_eq_range', show (128:Nat) = 64 + 64 from rfl, range'_split,
      show (64:Nat) = 32 + 32 from rfl, range'_split, range'_split,
      show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split, range'_split, range'_split]; simp [List.append_assoc]

private theorem range_256_chunks : List.range 256 =
    (List.range' 0 16 ++ List.range' 16 16 ++ List.range' 32 16 ++ List.range' 48 16) ++
    (List.range' 64 16 ++ List.range' 80 16 ++ List.range' 96 16 ++ List.range' 112 16) ++
    (List.range' 128 16 ++ List.range' 144 16 ++ List.range' 160 16 ++ List.range' 176 16) ++
    (List.range' 192 16 ++ List.range' 208 16 ++ List.range' 224 16 ++ List.range' 240 16) := by
  rw [List.range_eq_range', show (256:Nat) = 128 + 128 from rfl, range'_split,
      show (128:Nat) = 64 + 64 from rfl, range'_split, range'_split,
      show (64:Nat) = 32 + 32 from rfl, range'_split, range'_split, range'_split, range'_split,
      show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split, range'_split, range'_split,
      range'_split, range'_split, range'_split, range'_split]; simp [List.append_assoc]

private def w0Lit : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117, 0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417, 0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]

private theorem w0List_eq : w0List = w0Lit := by
  unfold w0List w0Lit; rw [range_128_chunks]; simp only [List.map_append, List.filter_append]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 0 16)) = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 16 16)) = [] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 32 16)) = [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 48 16)) = [] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 64 16)) = [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 80 16)) = [] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 96 16)) = [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]
  rw [show List.filter valid0Nat (List.map packW0 (List.range' 112 16)) = [] from rfl]
  rfl

private theorem w1List_eq : w1List = [0xc4, 0x144, 0x2c4, 0x344] := by
  unfold w1List; rw [range_256_chunks]; simp only [List.map_append, List.filter_append]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 0 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 16 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 32 16)) = [0xc4] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 48 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 64 16)) = [0x144] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 80 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 96 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 112 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 128 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 144 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 160 16)) = [0x2c4] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 176 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 192 16)) = [0x344] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 208 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 224 16)) = [] from rfl]
  rw [show List.filter valid1Nat (List.map packW1 (List.range' 240 16)) = [] from rfl]
  rfl

private def w2Lit : List Nat := [0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b, 0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb, 0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b, 0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb, 0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b, 0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb, 0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b, 0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]

private theorem w2List_eq : w2List = w2Lit := by
  unfold w2List w2Lit; rw [range_256_chunks]; simp only [List.map_append, List.filter_append]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 0 16)) = [0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 16 16)) = [0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 32 16)) = [0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 48 16)) = [0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 64 16)) = [0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 80 16)) = [0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 96 16)) = [0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 112 16)) = [0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 128 16)) = [0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 144 16)) = [0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 160 16)) = [0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 176 16)) = [0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 192 16)) = [0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 208 16)) = [0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 224 16)) = [0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db] from rfl]
  rw [show List.filter valid2Nat (List.map packW2 (List.range' 240 16)) = [0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb] from rfl]
  rfl

private theorem w2Lit_split : w2Lit = [0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b] ++ [0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb] ++ [0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b] ++ [0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb] ++ [0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b] ++ [0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb] ++ [0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b] ++ [0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb] := rfl

private def M64 : Nat := 0xffffffffffffffff

private def M32 : Nat := 0xffffffff

private def w0a4P : List Nat := [0x0, 0xffffffffffffffff, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0]

private def w0a3P : List Nat := [0xaaaaaaaaaaaaaaaa, 0x6666666666666666, 0x1e1e1e1e1e1e1e1e, 0x101010101010101, 0xff00ff00ff00ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff0000ffff, 0xffffffffffffffff, 0xffffffff, 0xffffffffffffffff]

private def w0c6P : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff, 0xff00ff00ff00ff00, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff0000ffff0000, 0x0, 0xffffffff, 0xffffffff]

private def w0e8P : List Nat := [0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0]

private def w0e7P : List Nat := [0xaaaaaaaaaaaaaaaa, 0x9999999999999999, 0x8787878787878787, 0x7f7f7f7f7f7f7f7f, 0xff00ff00ff00ff, 0x0, 0x0, 0x0, 0xffff0000ffff0000, 0xffff0000ffff, 0xffffffff, 0xffffffffffffffff]

private def w2p_0_00_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]

private def w2p_0_00_a3 : List Nat := [0x0, 0xaaaaaaaa, 0x55555555, 0x0, 0xffffffff, 0x33333333, 0xffffffff, 0xf0f0f0f0]

private def w2p_0_00_c6 : List Nat := [0xffffffff, 0xaaaaaaaa, 0x0, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]

private def w2p_0_00_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]

private def w2p_0_00_e7 : List Nat := [0xffffffff, 0x55555555, 0x0, 0xffffffff, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]

private def w2p_0_01_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]

private def w2p_0_01_a3 : List Nat := [0x0, 0xaaaaaaaa, 0x55555555, 0xffffffff, 0x0, 0x33333333, 0xffffffff, 0xf0f0f0f0]

private def w2p_0_01_c6 : List Nat := [0xffffffff, 0xaaaaaaaa, 0x0, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]

private def w2p_0_01_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]

private def w2p_0_01_e7 : List Nat := [0xffffffff, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]

private def w2p_0_10_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]

private def w2p_0_10_a3 : List Nat := [0xffffffff, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0xffffffff, 0xf0f0f0f0]

private def w2p_0_10_c6 : List Nat := [0x0, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]

private def w2p_0_10_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]

private def w2p_0_10_e7 : List Nat := [0x0, 0x55555555, 0x0, 0xffffffff, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]

private def w2p_0_11_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]

private def w2p_0_11_a3 : List Nat := [0xffffffff, 0x55555555, 0x0, 0xffffffff, 0x0, 0x33333333, 0xffffffff, 0xf0f0f0f0]

private def w2p_0_11_c6 : List Nat := [0x0, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]

private def w2p_0_11_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]

private def w2p_0_11_e7 : List Nat := [0x0, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]

private def w2p_1_00_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]

private def w2p_1_00_a3 : List Nat := [0xffffffff, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0xffffffff, 0xf0f0f0f0]

private def w2p_1_00_c6 : List Nat := [0x0, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]

private def w2p_1_00_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]

private def w2p_1_00_e7 : List Nat := [0xffffffff, 0x55555555, 0x0, 0xffffffff, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]

private def w2p_1_01_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]

private def w2p_1_01_a3 : List Nat := [0xffffffff, 0x55555555, 0x0, 0xffffffff, 0x0, 0x33333333, 0xffffffff, 0xf0f0f0f0]

private def w2p_1_01_c6 : List Nat := [0x0, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]

private def w2p_1_01_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]

private def w2p_1_01_e7 : List Nat := [0xffffffff, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]

private def w2p_1_10_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]

private def w2p_1_10_a3 : List Nat := [0x0, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0xffffffff, 0xf0f0f0f0]

private def w2p_1_10_c6 : List Nat := [0xffffffff, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]

private def w2p_1_10_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]

private def w2p_1_10_e7 : List Nat := [0x0, 0x55555555, 0x0, 0xffffffff, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]

private def w2p_1_11_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffff, 0xffffffff, 0x0, 0xffffffff, 0x0]

private def w2p_1_11_a3 : List Nat := [0x0, 0x55555555, 0x0, 0xffffffff, 0x0, 0x33333333, 0xffffffff, 0xf0f0f0f0]

private def w2p_1_11_c6 : List Nat := [0xffffffff, 0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0, 0x33333333, 0x33333333, 0xcccccccc]

private def w2p_1_11_e8 : List Nat := [0x0, 0xffffffff, 0x0, 0xffffffff, 0x0, 0x0, 0xffffffff, 0x0]

private def w2p_1_11_e7 : List Nat := [0x0, 0x55555555, 0x0, 0x0, 0xffffffff, 0x33333333, 0x0, 0xf0f0f0f0]

private theorem andNat_eq_and (d a b : Nat) : andNat d a b = (a &&& b) % 2^d := by
  induction d generalizing a b with | zero => simp [andNat, Nat.mod_one] | succ d ih =>
    simp only [andNat, ih]; apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero =>
      simp only [Nat.testBit_mod_two_pow, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.testBit_and]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [ha, hb, Nat.testBit_zero]
    | succ i =>
      have hdiv : ((if a % 2 == 1 then b % 2 else 0) + 2 * ((a / 2 &&& b / 2) % 2^d)) / 2 = (a / 2 &&& b / 2) % 2^d := by
        have hlt : (if a % 2 == 1 then b % 2 else 0) < 2 := by split <;> omega
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [Nat.testBit_succ, hdiv, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      have hlt : (i + 1 < d + 1) ↔ (i < d) := by omega
      rw [show decide (i + 1 < d + 1) = decide (i < d) from by simp [hlt]]
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]

private theorem xorNat_eq_xor (d a b : Nat) : xorNat d a b = (a ^^^ b) % 2^d := by
  induction d generalizing a b with | zero => simp [xorNat, Nat.mod_one] | succ d ih =>
    simp only [xorNat, ih]; apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero =>
      simp only [Nat.testBit_mod_two_pow, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.testBit_xor]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [ha, hb, Nat.testBit_zero]
    | succ i =>
      have hdiv : ((if a % 2 == b % 2 then 0 else 1) + 2 * ((a / 2 ^^^ b / 2) % 2^d)) / 2 = (a / 2 ^^^ b / 2) % 2^d := by
        have hlt : (if a % 2 == b % 2 then 0 else 1) < 2 := by split <;> omega
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [Nat.testBit_succ, hdiv, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      have hlt : (i + 1 < d + 1) ↔ (i < d) := by omega
      rw [show decide (i + 1 < d + 1) = decide (i < d) from by simp [hlt]]
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]

private theorem maj12_eq_fast (a b c : Nat) : maj12 a b c = ((a &&& b) ^^^ ((a &&& c) ^^^ (b &&& c))) % 4096 := by
  unfold maj12; simp only [andNat_eq_and, xorNat_eq_xor]; apply Nat.eq_of_testBit_eq; intro i
  rw [show (4096:Nat) = 2^12 from rfl]
  by_cases hi : i < 12 <;> simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_and, hi, decide_true, decide_false, Bool.true_and, Bool.false_and]

private theorem maj10_eq_fast (a b c : Nat) : maj10 a b c = ((a &&& b) ^^^ ((a &&& c) ^^^ (b &&& c))) % 1024 := by
  unfold maj10; simp only [andNat_eq_and, xorNat_eq_xor]; apply Nat.eq_of_testBit_eq; intro i
  rw [show (1024:Nat) = 2^10 from rfl]
  by_cases hi : i < 10 <;> simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_and, hi, decide_true, decide_false, Bool.true_and, Bool.false_and]

private theorem w0_planes_ok : ∀ j, j < 64 → ∀ k, k < 12 →
    let (a3, e7, c6, _) := chunk0Triple (w0Lit.getD j 0)
    bNat ((w0a4P.getD k 0).testBit j) = bitOf 0x19a k ∧
    bNat ((w0a3P.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w0c6P.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w0e8P.getD k 0).testBit j) = bitOf 0x3b0 k ∧
    bNat ((w0e7P.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hok : allBelowPow2 6 0 (fun j => allBelowPow2 3 0 (fun k => true)) = true := rfl
  have hchk : (List.range' 0 64).all (fun j => (List.range' 0 12).all (fun k =>
    let (a3, e7, c6, _) := chunk0Triple (w0Lit.getD j 0)
    (bNat ((w0a4P.getD k 0).testBit j) == bitOf 0x19a k) &&
    (bNat ((w0a3P.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w0c6P.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w0e8P.getD k 0).testBit j) == bitOf 0x3b0 k) &&
    (bNat ((w0e7P.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [chunk0Triple, maj12_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

private theorem M64_bit (j : Nat) (hj : j < 64) : M64.testBit j = true := by
  rw [show M64 = 2^64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hj]

private theorem M32_bit (j : Nat) (hj : j < 32) : M32.testBit j = true := by
  rw [show M32 = 2^32 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hj]

private def sumLanes (bw : Nat) (x : Nat) (idxs : List Nat) : Nat :=
  idxs.foldl (fun acc j => acc + laneVal bw x j) 0

private def sumV4Lanes (bw : Nat) (v : Nat × Nat × Nat × Nat) (idxs : List Nat) : Vec4 :=
  (sumLanes bw v.1 idxs, sumLanes bw v.2.1 idxs, sumLanes bw v.2.2.1 idxs, sumLanes bw v.2.2.2 idxs)

private theorem w0_bucket_eq (b10 b1 br0 : Nat) (idxs : List Nat)
    (heq : w0Lit.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0) = idxs.map (fun j => w0Lit.getD j 0))
    (f12 : Nat) (r : Nat × Nat × Nat × Nat) (hr : bsCntRun M64 13 6 (0) w0a4P w0a3P w0c6P w0e8P w0e7P f12 (spreadOne 6 13, 0, 0, 0) = r)
    (hidx : ∀ j ∈ idxs, j < 64) :
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 f12 v4Init0)) v4Zero =
    sumV4Lanes 13 r idxs := by
  rw [w0List_eq, heq, List.foldl_map]
  have hlane : ∀ j, j < 64 → let (a3_0, e7_0, c6_0, _) := chunk0Triple (w0Lit.getD j 0);
      nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 f12 v4Init0 = v4OfNat4 13 r j := fun j hj => by
    have h := bsCntRun_laneVal M64 13 6 12 0 0x19a (chunk0Triple (w0Lit.getD j 0)).1 (chunk0Triple (w0Lit.getD j 0)).2.2.1 0x3b0 (chunk0Triple (w0Lit.getD j 0)).2.1 f12
      w0a4P w0a3P w0c6P w0e8P w0e7P (spreadOne 6 13, 0, 0, 0) j 1 (by omega) (by omega)
      (fun k hk => M64_bit k (by omega)) (by omega)
      (fun k hk => by rw [spreadOne_laneVal 6 13 k (by omega) (by omega)]; simp [laneVal])
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun idx hidx => by have := w0_planes_ok j hj idx hidx; simpa using this)
    rw [hr] at h
    have hinit : v4OfNat4 13 (spreadOne 6 13, 0, 0, 0) j = v4Init0 := by
      simp only [v4OfNat4, v4Init0, spreadOne_laneVal 6 13 j (by omega) (by omega)]; simp [laneVal]
    rw [hinit] at h; exact h.symm
  have hgen : ∀ (l : List Nat) (acc : Vec4), (∀ j ∈ l, j < 64) →
      l.foldl (fun a j => v4Add a (let (a3_0, e7_0, c6_0, _) := chunk0Triple (w0Lit.getD j 0); nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 f12 v4Init0)) acc =
      (l.foldl (fun a j => a + laneVal 13 r.1 j) acc.1, l.foldl (fun a j => a + laneVal 13 r.2.1 j) acc.2.1,
       l.foldl (fun a j => a + laneVal 13 r.2.2.1 j) acc.2.2.1, l.foldl (fun a j => a + laneVal 13 r.2.2.2 j) acc.2.2.2) := by
    intro l; induction l with
    | nil => intro acc _; rfl
    | cons j js ih =>
      intro acc hls; simp only [List.foldl_cons]
      have hlj := hlane j (hls j (by simp)); dsimp only at hlj
      rw [hlj]; exact ih _ (fun x hx => hls x (by simp [hx]))
  exact hgen idxs v4Zero hidx

def w2Bucket (b22 b25 : Nat) : List Nat :=
  w2List.filter (fun w2 => bitOf w2 0 == b22 && bitOf w2 3 == b25)

def w2B00 : List Nat := w2Bucket 0 0

def w2B01 : List Nat := w2Bucket 0 1

def w2B10 : List Nat := w2Bucket 1 0

def w2B11 : List Nat := w2Bucket 1 1

private def w2B00Lit : List Nat := [0x50, 0x52, 0x70, 0x72, 0xd0, 0xd2, 0xf0, 0xf2, 0x150, 0x152, 0x170, 0x172, 0x1d0, 0x1d2, 0x1f0, 0x1f2, 0x250, 0x252, 0x270, 0x272, 0x2d0, 0x2d2, 0x2f0, 0x2f2, 0x350, 0x352, 0x370, 0x372, 0x3d0, 0x3d2, 0x3f0, 0x3f2]

private theorem w2B00_eq : w2B00 = w2B00Lit := by
  unfold w2B00 w2Bucket w2B00Lit; rw [w2List_eq, w2Lit_split]; simp only [List.filter_append]
  rw [show ([0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x50, 0x52, 0x70, 0x72] from rfl]
  rw [show ([0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0xd0, 0xd2, 0xf0, 0xf2] from rfl]
  rw [show ([0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x150, 0x152, 0x170, 0x172] from rfl]
  rw [show ([0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x1d0, 0x1d2, 0x1f0, 0x1f2] from rfl]
  rw [show ([0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x250, 0x252, 0x270, 0x272] from rfl]
  rw [show ([0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x2d0, 0x2d2, 0x2f0, 0x2f2] from rfl]
  rw [show ([0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x350, 0x352, 0x370, 0x372] from rfl]
  rw [show ([0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 0) = [0x3d0, 0x3d2, 0x3f0, 0x3f2] from rfl]
  rfl

private def w2B01Lit : List Nat := [0x58, 0x5a, 0x78, 0x7a, 0xd8, 0xda, 0xf8, 0xfa, 0x158, 0x15a, 0x178, 0x17a, 0x1d8, 0x1da, 0x1f8, 0x1fa, 0x258, 0x25a, 0x278, 0x27a, 0x2d8, 0x2da, 0x2f8, 0x2fa, 0x358, 0x35a, 0x378, 0x37a, 0x3d8, 0x3da, 0x3f8, 0x3fa]

private theorem w2B01_eq : w2B01 = w2B01Lit := by
  unfold w2B01 w2Bucket w2B01Lit; rw [w2List_eq, w2Lit_split]; simp only [List.filter_append]
  rw [show ([0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x58, 0x5a, 0x78, 0x7a] from rfl]
  rw [show ([0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0xd8, 0xda, 0xf8, 0xfa] from rfl]
  rw [show ([0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x158, 0x15a, 0x178, 0x17a] from rfl]
  rw [show ([0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x1d8, 0x1da, 0x1f8, 0x1fa] from rfl]
  rw [show ([0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x258, 0x25a, 0x278, 0x27a] from rfl]
  rw [show ([0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x2d8, 0x2da, 0x2f8, 0x2fa] from rfl]
  rw [show ([0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x358, 0x35a, 0x378, 0x37a] from rfl]
  rw [show ([0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]).filter (fun w2 => bitOf w2 0 == 0 && bitOf w2 3 == 1) = [0x3d8, 0x3da, 0x3f8, 0x3fa] from rfl]
  rfl

private def w2B10Lit : List Nat := [0x51, 0x53, 0x71, 0x73, 0xd1, 0xd3, 0xf1, 0xf3, 0x151, 0x153, 0x171, 0x173, 0x1d1, 0x1d3, 0x1f1, 0x1f3, 0x251, 0x253, 0x271, 0x273, 0x2d1, 0x2d3, 0x2f1, 0x2f3, 0x351, 0x353, 0x371, 0x373, 0x3d1, 0x3d3, 0x3f1, 0x3f3]

private theorem w2B10_eq : w2B10 = w2B10Lit := by
  unfold w2B10 w2Bucket w2B10Lit; rw [w2List_eq, w2Lit_split]; simp only [List.filter_append]
  rw [show ([0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x51, 0x53, 0x71, 0x73] from rfl]
  rw [show ([0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0xd1, 0xd3, 0xf1, 0xf3] from rfl]
  rw [show ([0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x151, 0x153, 0x171, 0x173] from rfl]
  rw [show ([0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x1d1, 0x1d3, 0x1f1, 0x1f3] from rfl]
  rw [show ([0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x251, 0x253, 0x271, 0x273] from rfl]
  rw [show ([0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x2d1, 0x2d3, 0x2f1, 0x2f3] from rfl]
  rw [show ([0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x351, 0x353, 0x371, 0x373] from rfl]
  rw [show ([0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 0) = [0x3d1, 0x3d3, 0x3f1, 0x3f3] from rfl]
  rfl

private def w2B11Lit : List Nat := [0x59, 0x5b, 0x79, 0x7b, 0xd9, 0xdb, 0xf9, 0xfb, 0x159, 0x15b, 0x179, 0x17b, 0x1d9, 0x1db, 0x1f9, 0x1fb, 0x259, 0x25b, 0x279, 0x27b, 0x2d9, 0x2db, 0x2f9, 0x2fb, 0x359, 0x35b, 0x379, 0x37b, 0x3d9, 0x3db, 0x3f9, 0x3fb]

private theorem w2B11_eq : w2B11 = w2B11Lit := by
  unfold w2B11 w2Bucket w2B11Lit; rw [w2List_eq, w2Lit_split]; simp only [List.filter_append]
  rw [show ([0x50, 0x51, 0x52, 0x53, 0x58, 0x59, 0x5a, 0x5b, 0x70, 0x71, 0x72, 0x73, 0x78, 0x79, 0x7a, 0x7b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x59, 0x5b, 0x79, 0x7b] from rfl]
  rw [show ([0xd0, 0xd1, 0xd2, 0xd3, 0xd8, 0xd9, 0xda, 0xdb, 0xf0, 0xf1, 0xf2, 0xf3, 0xf8, 0xf9, 0xfa, 0xfb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0xd9, 0xdb, 0xf9, 0xfb] from rfl]
  rw [show ([0x150, 0x151, 0x152, 0x153, 0x158, 0x159, 0x15a, 0x15b, 0x170, 0x171, 0x172, 0x173, 0x178, 0x179, 0x17a, 0x17b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x159, 0x15b, 0x179, 0x17b] from rfl]
  rw [show ([0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d8, 0x1d9, 0x1da, 0x1db, 0x1f0, 0x1f1, 0x1f2, 0x1f3, 0x1f8, 0x1f9, 0x1fa, 0x1fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x1d9, 0x1db, 0x1f9, 0x1fb] from rfl]
  rw [show ([0x250, 0x251, 0x252, 0x253, 0x258, 0x259, 0x25a, 0x25b, 0x270, 0x271, 0x272, 0x273, 0x278, 0x279, 0x27a, 0x27b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x259, 0x25b, 0x279, 0x27b] from rfl]
  rw [show ([0x2d0, 0x2d1, 0x2d2, 0x2d3, 0x2d8, 0x2d9, 0x2da, 0x2db, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f8, 0x2f9, 0x2fa, 0x2fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x2d9, 0x2db, 0x2f9, 0x2fb] from rfl]
  rw [show ([0x350, 0x351, 0x352, 0x353, 0x358, 0x359, 0x35a, 0x35b, 0x370, 0x371, 0x372, 0x373, 0x378, 0x379, 0x37a, 0x37b]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x359, 0x35b, 0x379, 0x37b] from rfl]
  rw [show ([0x3d0, 0x3d1, 0x3d2, 0x3d3, 0x3d8, 0x3d9, 0x3da, 0x3db, 0x3f0, 0x3f1, 0x3f2, 0x3f3, 0x3f8, 0x3f9, 0x3fa, 0x3fb]).filter (fun w2 => bitOf w2 0 == 1 && bitOf w2 3 == 1) = [0x3d9, 0x3db, 0x3f9, 0x3fb] from rfl]
  rfl

private theorem w2p_0_00_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B00Lit.getD j 0) 0
    bNat ((w2p_0_00_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_0_00_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_0_00_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_0_00_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_0_00_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B00Lit.getD j 0) 0
    (bNat ((w2p_0_00_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_0_00_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_0_00_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_0_00_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_0_00_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

private theorem w2p_0_01_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B01Lit.getD j 0) 0
    bNat ((w2p_0_01_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_0_01_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_0_01_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_0_01_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_0_01_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B01Lit.getD j 0) 0
    (bNat ((w2p_0_01_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_0_01_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_0_01_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_0_01_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_0_01_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

private theorem w2p_0_10_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B10Lit.getD j 0) 0
    bNat ((w2p_0_10_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_0_10_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_0_10_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_0_10_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_0_10_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B10Lit.getD j 0) 0
    (bNat ((w2p_0_10_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_0_10_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_0_10_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_0_10_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_0_10_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

private theorem w2p_0_11_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B11Lit.getD j 0) 0
    bNat ((w2p_0_11_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_0_11_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_0_11_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_0_11_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_0_11_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B11Lit.getD j 0) 0
    (bNat ((w2p_0_11_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_0_11_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_0_11_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_0_11_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_0_11_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

private theorem w2p_1_00_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B00Lit.getD j 0) 1
    bNat ((w2p_1_00_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_1_00_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_1_00_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_1_00_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_1_00_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B00Lit.getD j 0) 1
    (bNat ((w2p_1_00_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_1_00_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_1_00_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_1_00_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_1_00_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

private theorem w2p_1_01_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B01Lit.getD j 0) 1
    bNat ((w2p_1_01_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_1_01_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_1_01_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_1_01_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_1_01_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B01Lit.getD j 0) 1
    (bNat ((w2p_1_01_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_1_01_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_1_01_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_1_01_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_1_01_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

private theorem w2p_1_10_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B10Lit.getD j 0) 1
    bNat ((w2p_1_10_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_1_10_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_1_10_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_1_10_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_1_10_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B10Lit.getD j 0) 1
    (bNat ((w2p_1_10_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_1_10_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_1_10_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_1_10_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_1_10_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

private theorem w2p_1_11_ok : ∀ j, j < 32 → ∀ k, k < 8 →
    let (a3, e7, c6) := chunk2Triple (w2B11Lit.getD j 0) 1
    bNat ((w2p_1_11_a4.getD k 0).testBit j) = bitOf 0x358 k ∧
    bNat ((w2p_1_11_a3.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((w2p_1_11_c6.getD k 0).testBit j) = bitOf c6 k ∧
    bNat ((w2p_1_11_e8.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((w2p_1_11_e7.getD k 0).testBit j) = bitOf e7 k := by
  intro j hj k hk
  have hchk : (List.range' 0 32).all (fun j => (List.range' 0 8).all (fun k =>
    let (a3, e7, c6) := chunk2Triple (w2B11Lit.getD j 0) 1
    (bNat ((w2p_1_11_a4.getD k 0).testBit j) == bitOf 0x358 k) &&
    (bNat ((w2p_1_11_a3.getD k 0).testBit j) == bitOf a3 k) &&
    (bNat ((w2p_1_11_c6.getD k 0).testBit j) == bitOf c6 k) &&
    (bNat ((w2p_1_11_e8.getD k 0).testBit j) == bitOf 0x34a k) &&
    (bNat ((w2p_1_11_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 32 = List.range' 0 16 ++ List.range' 16 16 from by rw [show (32:Nat) = 16 + 16 from rfl, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩
  have hj' := (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)
  have hk' := (List.all_eq_true.1 hj') k (by simp [List.mem_range']; omega)
  simpa [Bool.and_eq_true, and_assoc] using hk'

def nfaCountChunk2_8 (F w2 ba22 : Nat) : Vec4 :=
  let (a3_2, e7_2, c6_2) := chunk2Triple w2 ba22
  let run s := v4Sum (nfaCountBits 8 0 0x358 a3_2 c6_2 0x34a e7_2 (F / 2^22) (v4AddAt v4Zero s 1))
  (run 0, run 1, run 2, run 3)

def exactH_br (F : Nat) : Nat :=
  let pushW0 (b10 b1 br0 : Nat) : Vec4 :=
    (w0List.filter (fun w0 =>
      bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl
      (fun acc w0 =>
        let (a3_0, e7_0, c6_0, _) := chunk0Triple w0
        v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F v4Init0)) v4Zero
  let sumW2 (ba22 b25 b22 : Nat) : Vec4 :=
    (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 F w2 ba22)) v4Zero
  let u0_00 := sumW2 0 0 0; let u0_01 := sumW2 0 0 1
  let u0_10 := sumW2 0 1 0; let u0_11 := sumW2 0 1 1
  let u1_00 := sumW2 1 0 0; let u1_01 := sumW2 1 0 1
  let u1_10 := sumW2 1 1 0; let u1_11 := sumW2 1 1 1
  let wtOf (b10 b1 b19 b25 b22 : Nat) : Nat :=
    if b10 == b25 then 34
    else if (b1 + b19 + b22) % 2 == 1 then 75 else 43
  let v000 := pushW0 0 0 0; let v001 := pushW0 0 0 1
  let v010 := pushW0 0 1 0; let v011 := pushW0 0 1 1
  let v100 := pushW0 1 0 0; let v101 := pushW0 1 0 1
  let v110 := pushW0 1 1 0; let v111 := pushW0 1 1 1
  let getV b10 b1 br0 :=
    match b10, b1, br0 with
    | 0, 0, 0 => v000 | 0, 0, _ => v001
    | 0, _, 0 => v010 | 0, _, _ => v011
    | _, 0, 0 => v100 | _, 0, _ => v101
    | _, _, 0 => v110 | _, _, _ => v111
  w1List.foldl (fun tot w1 =>
    let ba22 := if 0x281 < w1 then 1 else 0
    let b19 := bitOf w1 7
    let (u00, u01, u10, u11) :=
      if ba22 == 0 then (u0_00, u0_01, u0_10, u0_11)
      else (u1_00, u1_01, u1_10, u1_11)
    let evalB (b10 b1 br0 : Nat) : Nat :=
      let v := getV b10 b1 br0
      if v4Sum v == 0 then 0
      else
        let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 br0
        let m := nfaCountBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) v
        wtOf b10 b1 b19 0 0 * v4Dot m u00 +
        wtOf b10 b1 b19 0 1 * v4Dot m u01 +
        wtOf b10 b1 b19 1 0 * v4Dot m u10 +
        wtOf b10 b1 b19 1 1 * v4Dot m u11
    tot +
      evalB 0 0 0 + evalB 0 0 1 + evalB 0 1 0 + evalB 0 1 1 +
      evalB 1 0 0 + evalB 1 0 1 + evalB 1 1 0 + evalB 1 1 1) 0

def sumExactH (Fs : List Nat) : Nat :=
  Fs.foldl (fun acc F => acc + exactH_br F) 0

def twinExtra22 : List Nat :=
  [0x361e3147, 0x361e313b, 0x361e3131, 0x251dabb9, 0x33de31a7, 0x341e29a7,
   0x345e31ab, 0x271db1a5, 0x34ddb1a5, 0x131e31ab, 0x265dada5, 0x24ddad9b,
   0x26ddb1a9, 0x34ddb1a8, 0x24ddada9, 0x341e31a7, 0x24ddada8, 0x2a1dacc1,
   0x311e3339, 0x341e2aab, 0x35f5b3bd, 0x345e31a1]

def top6Twins : List Nat :=
  [0x361e33a9, 0x361db3a9, 0x361e3399, 0x351e33a9, 0x361db399, 0x351db3a9]

def top12Twins : List Nat :=
  [0x361e33a9, 0x361db3a9, 0x361e3399, 0x351e33a9, 0x361db399, 0x351db3a9,
   0x361e31a9, 0x361db1a9, 0x361e33a7, 0x361db3a7, 0x35de33a9, 0x359e33a9]

def tw6Plus6HTwins : List Nat :=
  tw6Lo30 ++ [0x361e3399, 0x361db399, 0x361e31a9, 0x361db1a9, 0x361e33a7, 0x361db3a7]

def set12AllTwins : List Nat := tw6Lo30 ++ twinExtra22.take 6

private theorem sumV4_w2_init_ok (s : Nat) (init : Nat × Nat × Nat × Nat)
    (hs : s < 4)
    (hinit : init = match s with
      | 0 => (spreadOne 5 9, 0, 0, 0)
      | 1 => (0, spreadOne 5 9, 0, 0)
      | 2 => (0, 0, spreadOne 5 9, 0)
      | _ => (0, 0, 0, spreadOne 5 9))
    (k : Nat) (hk : k < 32) :
    v4OfNat4 9 init k = v4AddAt v4Zero s 1 ∧
    laneVal 9 init.1 k + laneVal 9 init.2.1 k + laneVal 9 init.2.2.1 k + laneVal 9 init.2.2.2 k ≤ 1 := by
  have hs1 : laneVal 9 (spreadOne 5 9) k = 1 := spreadOne_laneVal 5 9 k (by omega) hk
  have hz1 : laneVal 9 0 k = 0 := by simp only [laneVal, Nat.zero_shiftRight, Nat.zero_mod]
  subst hinit
  match s, hs with
  | 0, _ => simp only [v4OfNat4, v4AddAt, v4Zero, hs1, hz1]; exact ⟨trivial, by omega⟩
  | 1, _ => simp only [v4OfNat4, v4AddAt, v4Zero, hs1, hz1]; exact ⟨trivial, by omega⟩
  | 2, _ => simp only [v4OfNat4, v4AddAt, v4Zero, hs1, hz1]; exact ⟨trivial, by omega⟩
  | 3, _ => simp only [v4OfNat4, v4AddAt, v4Zero, hs1, hz1]; exact ⟨trivial, by omega⟩
  | n + 4, h => omega

private theorem sumV4_w2_run_slot (ba22 f22 : Nat) (lst : List Nat)
    (a4s a3s c6s e8s e7s : List Nat) (init r : Nat × Nat × Nat × Nat) (s : Nat) (hs : s < 4)
    (hinit : init = match s with
      | 0 => (spreadOne 5 9, 0, 0, 0)
      | 1 => (0, spreadOne 5 9, 0, 0)
      | 2 => (0, 0, spreadOne 5 9, 0)
      | _ => (0, 0, 0, spreadOne 5 9))
    (hpl : ∀ j, j < 32 → ∀ k, k < 8 → let (a3, e7, c6) := chunk2Triple (lst.getD j 0) ba22;
      bNat ((a4s.getD k 0).testBit j) = bitOf 0x358 k ∧ bNat ((a3s.getD k 0).testBit j) = bitOf a3 k ∧
      bNat ((c6s.getD k 0).testBit j) = bitOf c6 k ∧ bNat ((e8s.getD k 0).testBit j) = bitOf 0x34a k ∧
      bNat ((e7s.getD k 0).testBit j) = bitOf e7 k)
    (hlen_p : a4s.length = 8 ∧ a3s.length = 8 ∧ c6s.length = 8 ∧ e8s.length = 8 ∧ e7s.length = 8)
    (hr : bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 init = r) :
    ∀ j, j < 32 →
      v4Sum (nfaCountBits 8 0 0x358 (chunk2Triple (lst.getD j 0) ba22).1
        (chunk2Triple (lst.getD j 0) ba22).2.2 0x34a (chunk2Triple (lst.getD j 0) ba22).2.1 f22 (v4AddAt v4Zero s 1)) =
      laneVal 9 r.1 j + laneVal 9 r.2.1 j + laneVal 9 r.2.2.1 j + laneVal 9 r.2.2.2 j := by
  intro j hj
  have h := bsCntRun_laneVal M32 9 5 8 0 0x358
    (chunk2Triple (lst.getD j 0) ba22).1 (chunk2Triple (lst.getD j 0) ba22).2.2
    0x34a (chunk2Triple (lst.getD j 0) ba22).2.1 f22
    a4s a3s c6s e8s e7s init j 1
    (by decide) hj
    (fun k hk => M32_bit k (Nat.lt_of_le_of_lt hk hj))
    (by decide)
    (fun k hk => (sumV4_w2_init_ok s init hs hinit k (Nat.lt_of_le_of_lt hk hj)).2)
    hlen_p
    (fun idx hidx => by
      have hp := hpl j hj idx hidx
      rw [Nat.zero_add]
      exact hp)
  rw [hr, (sumV4_w2_init_ok s init hs hinit j hj).1] at h
  rw [← h]
  rfl

private theorem sumV4_w2_eq (ba22 _b25 _b22 f22 : Nat) (lst : List Nat)
    (a4s a3s c6s e8s e7s : List Nat) (r0 r1 r2 r3 : Nat × Nat × Nat × Nat)
    (hpl : ∀ j, j < 32 → ∀ k, k < 8 → let (a3, e7, c6) := chunk2Triple (lst.getD j 0) ba22;
      bNat ((a4s.getD k 0).testBit j) = bitOf 0x358 k ∧ bNat ((a3s.getD k 0).testBit j) = bitOf a3 k ∧
      bNat ((c6s.getD k 0).testBit j) = bitOf c6 k ∧ bNat ((e8s.getD k 0).testBit j) = bitOf 0x34a k ∧
      bNat ((e7s.getD k 0).testBit j) = bitOf e7 k)
    (hlen_p : a4s.length = 8 ∧ a3s.length = 8 ∧ c6s.length = 8 ∧ e8s.length = 8 ∧ e7s.length = 8)
    (hlst : lst.length = 32)
    (hr0 : bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 (spreadOne 5 9, 0, 0, 0) = r0)
    (hr1 : bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 (0, spreadOne 5 9, 0, 0) = r1)
    (hr2 : bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 (0, 0, spreadOne 5 9, 0) = r2)
    (hr3 : bsCntRun M32 9 5 0 a4s a3s c6s e8s e7s f22 (0, 0, 0, spreadOne 5 9) = r3) :
    lst.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 (f22 * 2^22) w2 ba22)) v4Zero =
    (sumLanes 9 (r0.1 + r0.2.1 + r0.2.2.1 + r0.2.2.2) (List.range' 0 32) |> fun _ =>
      (List.range' 0 32).foldl (fun a j => a + (laneVal 9 r0.1 j + laneVal 9 r0.2.1 j + laneVal 9 r0.2.2.1 j + laneVal 9 r0.2.2.2 j)) 0,
     (List.range' 0 32).foldl (fun a j => a + (laneVal 9 r1.1 j + laneVal 9 r1.2.1 j + laneVal 9 r1.2.2.1 j + laneVal 9 r1.2.2.2 j)) 0,
     (List.range' 0 32).foldl (fun a j => a + (laneVal 9 r2.1 j + laneVal 9 r2.2.1 j + laneVal 9 r2.2.2.1 j + laneVal 9 r2.2.2.2 j)) 0,
     (List.range' 0 32).foldl (fun a j => a + (laneVal 9 r3.1 j + laneVal 9 r3.2.1 j + laneVal 9 r3.2.2.1 j + laneVal 9 r3.2.2.2 j)) 0) := by
  have hlst_map : lst = (List.range' 0 32).map (fun j => lst.getD j 0) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range', hlst]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
                 List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
  have h0 := sumV4_w2_run_slot ba22 f22 lst a4s a3s c6s e8s e7s _ r0 0 (by decide) rfl hpl hlen_p hr0
  have h1 := sumV4_w2_run_slot ba22 f22 lst a4s a3s c6s e8s e7s _ r1 1 (by decide) rfl hpl hlen_p hr1
  have h2 := sumV4_w2_run_slot ba22 f22 lst a4s a3s c6s e8s e7s _ r2 2 (by decide) rfl hpl hlen_p hr2
  have h3 := sumV4_w2_run_slot ba22 f22 lst a4s a3s c6s e8s e7s _ r3 3 (by decide) rfl hpl hlen_p hr3
  have hdiv : (f22 * 2^22) / 2^22 = f22 := Nat.mul_div_cancel f22 (by decide : 0 < 2^22)
  have hc : ∀ j, j < 32 → nfaCountChunk2_8 (f22 * 2^22) (lst.getD j 0) ba22 =
      (laneVal 9 r0.1 j + laneVal 9 r0.2.1 j + laneVal 9 r0.2.2.1 j + laneVal 9 r0.2.2.2 j,
       laneVal 9 r1.1 j + laneVal 9 r1.2.1 j + laneVal 9 r1.2.2.1 j + laneVal 9 r1.2.2.2 j,
       laneVal 9 r2.1 j + laneVal 9 r2.2.1 j + laneVal 9 r2.2.2.1 j + laneVal 9 r2.2.2.2 j,
       laneVal 9 r3.1 j + laneVal 9 r3.2.1 j + laneVal 9 r3.2.2.1 j + laneVal 9 r3.2.2.2 j) := by
    intro j hj
    unfold nfaCountChunk2_8
    rcases hct : chunk2Triple (lst.getD j 0) ba22 with ⟨a3_2, e7_2, c6_2⟩
    dsimp only
    rw [hdiv]
    have h0' := h0 j hj; rw [hct] at h0'; dsimp only at h0'
    have h1' := h1 j hj; rw [hct] at h1'; dsimp only at h1'
    have h2' := h2 j hj; rw [hct] at h2'; dsimp only at h2'
    have h3' := h3 j hj; rw [hct] at h3'; dsimp only at h3'
    exact Prod.ext h0' (Prod.ext h1' (Prod.ext h2' h3'))
  rw [hlst_map, List.foldl_map]
  have hgen : ∀ (l : List Nat) (acc : Vec4), (∀ j ∈ l, j < 32) →
      l.foldl (fun a j => v4Add a (nfaCountChunk2_8 (f22 * 2^22) (lst.getD j 0) ba22)) acc =
      (l.foldl (fun a j => a + (laneVal 9 r0.1 j + laneVal 9 r0.2.1 j + laneVal 9 r0.2.2.1 j + laneVal 9 r0.2.2.2 j)) acc.1,
       l.foldl (fun a j => a + (laneVal 9 r1.1 j + laneVal 9 r1.2.1 j + laneVal 9 r1.2.2.1 j + laneVal 9 r1.2.2.2 j)) acc.2.1,
       l.foldl (fun a j => a + (laneVal 9 r2.1 j + laneVal 9 r2.2.1 j + laneVal 9 r2.2.2.1 j + laneVal 9 r2.2.2.2 j)) acc.2.2.1,
       l.foldl (fun a j => a + (laneVal 9 r3.1 j + laneVal 9 r3.2.1 j + laneVal 9 r3.2.2.1 j + laneVal 9 r3.2.2.2 j)) acc.2.2.2) := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons j js ih =>
      intro acc hl
      simp only [List.foldl_cons, hc j (hl j List.mem_cons_self)]
      exact ih _ (fun x hx => hl x (List.mem_cons_of_mem j hx))
  exact hgen (List.range' 0 32) v4Zero (fun x hx => by
    simp only [List.mem_range', Nat.one_mul, Nat.zero_add] at hx
    omega)

private def w0Idx_000 : List Nat := []

private def w0Idx_001 : List Nat := [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29]

private def w0Idx_010 : List Nat := []

private def w0Idx_011 : List Nat := [2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]

private def w0Idx_100 : List Nat := [32, 33, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61]

private def w0Idx_101 : List Nat := []

private def w0Idx_110 : List Nat := [34, 35, 38, 39, 42, 43, 46, 47, 50, 51, 54, 55, 58, 59, 62, 63]

private def w0Idx_111 : List Nat := []

private theorem w0Idx_000_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = w0Idx_000.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rfl

private theorem w0Idx_001_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = w0Idx_001.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [0x0, 0x1, 0x4, 0x5, 0x10, 0x11, 0x14, 0x15] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [0x100, 0x101, 0x104, 0x105, 0x110, 0x111, 0x114, 0x115] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rfl

private theorem w0Idx_010_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = w0Idx_010.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rfl

private theorem w0Idx_011_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = w0Idx_011.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [0x2, 0x3, 0x6, 0x7, 0x12, 0x13, 0x16, 0x17] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [0x102, 0x103, 0x106, 0x107, 0x112, 0x113, 0x116, 0x117] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rfl

private theorem w0Idx_100_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = w0Idx_100.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [0x400, 0x401, 0x404, 0x405, 0x410, 0x411, 0x414, 0x415] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0) = [0x500, 0x501, 0x504, 0x505, 0x510, 0x511, 0x514, 0x515] from rfl]
  rfl

private theorem w0Idx_101_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = w0Idx_101.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rfl

private theorem w0Idx_110_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = w0Idx_110.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [0x402, 0x403, 0x406, 0x407, 0x412, 0x413, 0x416, 0x417] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0) = [0x502, 0x503, 0x506, 0x507, 0x512, 0x513, 0x516, 0x517] from rfl]
  rfl

private theorem w0Idx_111_ok : w0Lit.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = w0Idx_111.map (fun j => w0Lit.getD j 0) := by
  rw [show w0Lit = [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17] ++ [0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117] ++ [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417] ++ [0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517] from rfl]; simp only [List.filter_append]
  rw [show ([0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x410, 0x411, 0x412, 0x413, 0x414, 0x415, 0x416, 0x417]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rw [show ([0x500, 0x501, 0x502, 0x503, 0x504, 0x505, 0x506, 0x507, 0x510, 0x511, 0x512, 0x513, 0x514, 0x515, 0x516, 0x517]).filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1) = [] from rfl]
  rfl

private def hW0Raw_131 : Nat × Nat × Nat × Nat := (0x10000000000000000000000000200000000000000000000000003000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x200000000000000000000000004000000000000000000000000020000000000000000000000000400000000000000000000000, 0x0)

private theorem hW0Raw_131_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x131 (spreadOne 6 13, 0, 0, 0) = hW0Raw_131 := by decide

private def hW0Raw_13b : Nat × Nat × Nat × Nat := (0x18014004000000000000000000300280080000000000000000004803c00c0000000000000000009007801800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x30028008000000000000000000600500100000000000000000003002800800000000000000000060050010, 0x0)

private theorem hW0Raw_13b_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x13b (spreadOne 6 13, 0, 0, 0) = hW0Raw_13b := by decide

private def hW0Raw_147 : Nat × Nat × Nat × Nat := (0x100100100000000000004000001001001000000000000080000030030030000000000000c0000030030030000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x200200200000000000008000002002002000000000000100000020020020000000000000800000200200200000000000010, 0x0)

private theorem hW0Raw_147_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x147 (spreadOne 6 13, 0, 0, 0) = hW0Raw_147 := by decide

private def hW0Raw_1a7 : Nat × Nat × Nat × Nat := (0x4004004000000000000100000040040040000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x800800800000000000020000008008008000000000000400000080080080000000000002000000800800800000000000040, 0x0)

private theorem hW0Raw_1a7_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x1a7 (spreadOne 6 13, 0, 0, 0) = hW0Raw_1a7 := by decide

private def hW0Raw_1a9 : Nat × Nat × Nat × Nat := (0x4000004000800000000000000040000038008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x800000800100000000000000008000007001000000000000000080000080010000000000000000800000700100000000, 0x0)

private theorem hW0Raw_1a9_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x1a9 (spreadOne 6 13, 0, 0, 0) = hW0Raw_1a9 := by decide

private def hW0Raw_399 : Nat × Nat × Nat × Nat := (0x0, 0x200000200040000000000000001000001200200000000000000040000040008000000000000000200000240040000000, 0x6000006000c00000000000000030000036006000000000000000c00000c00180000000000000006000006c00c0000000, 0x0)

private theorem hW0Raw_399_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x399 (spreadOne 6 13, 0, 0, 0) = hW0Raw_399 := by decide

private def hW0Raw_3a7 : Nat × Nat × Nat × Nat := (0x0, 0x200200200000000000008000002002002000000000000100000040040040000000000001000000400400400000000000020, 0x6006006000000000000180000060060060000000000003000000c00c00c0000000000003000000c00c00c00000000000060, 0x0)

private theorem hW0Raw_3a7_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x3a7 (spreadOne 6 13, 0, 0, 0) = hW0Raw_3a7 := by decide

private def hW0Raw_3a9 : Nat × Nat × Nat × Nat := (0x0, 0x200000200040000000000000002000001c00400000000000000040000040008000000000000000400000380080000000, 0x6000006000c0000000000000006000005400c000000000000000c00000c0018000000000000000c00000a80180000000, 0x0)

private theorem hW0Raw_3a9_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x3a9 (spreadOne 6 13, 0, 0, 0) = hW0Raw_3a9 := by decide

private def hW0Raw_9a7 : Nat × Nat × Nat × Nat := (0x0, 0x20020020000000000000800000200200200000000000010000002002002000000000000080000020020020000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20020020000000000000800000200200200000000000010000002002002000000000000080000020020020000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0)

private theorem hW0Raw_9a7_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0x9a7 (spreadOne 6 13, 0, 0, 0) = hW0Raw_9a7 := by decide

private def hW0Raw_bb9 : Nat × Nat × Nat × Nat := (0x0, 0x3000002e006000000000000000200000240040000000000000006000005c00c00000000000000040000048008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x0)

private theorem hW0Raw_bb9_eq : bsCntRun M64 13 6 0 w0a4P w0a3P w0c6P w0e8P w0e7P 0xbb9 (spreadOne 6 13, 0, 0, 0) = hW0Raw_bb9 := by decide

private theorem sW2_94_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 0)) v4Zero = (40, 200, 40, 120) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0x94 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x10000200010000400010000200010000400010000200010000400010000200010000400, 0x10000200000000000010000200000000000010000200000000000010000200000000000, 0x0) (0x0, 0x10200204010200408010200204010200408010200204010200408010200204010200408, 0x10200204000000000010200204000000000010200204000000000010200204000000000, 0x0) (0x0, 0x10000200010000400010000200010000400010000200010000400010000200010000400, 0x10000200000000000010000200000000000010000200000000000010000200000000000, 0x0) (0x0, 0x10100202010100404010100202010100404010100202010100404010100202010100404, 0x10100202000000000010100202000000000010100202000000000010100202000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_94_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 0)) v4Zero = (40, 200, 40, 120) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0x94 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x10000200010000400010000200010000400010000200010000400010000200010000400, 0x10000200000000000010000200000000000010000200000000000010000200000000000, 0x0) (0x0, 0x10200204010200408010200204010200408010200204010200408010200204010200408, 0x10200204000000000010200204000000000010200204000000000010200204000000000, 0x0) (0x0, 0x10000200010000400010000200010000400010000200010000400010000200010000400, 0x10000200000000000010000200000000000010000200000000000010000200000000000, 0x0) (0x0, 0x10100202010100404010100202010100404010100202010100404010100202010100404, 0x10100202000000000010100202000000000010100202000000000010100202000000000, 0x0)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_94_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 0)) v4Zero = (240, 0, 0, 160) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0x94 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x40100802040101004040100802040101004040100802040101004040100802040101004, 0x40100802000000000040100802000000000040100802000000000040100802000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x20100402020100804020100402020100804020100402020100804020100402020100804, 0x20100402000000000020100402000000000020100402000000000020100402000000000, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_94_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 0)) v4Zero = (240, 0, 0, 200) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0x94 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x40100802040101004040100802040101004040100802040101004040100802040101004, 0x40100802000000000040100802000000000040100802000000000040100802000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x30100602030100c04030100602030100c04030100602030100c04030100602030100c04, 0x30100602000000000030100602000000000030100602000000000030100602000000000, 0x0)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_94_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 1)) v4Zero = (240, 0, 0, 160) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0x94 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x40100802040101004040100802040101004040100802040101004040100802040101004, 0x40100802000000000040100802000000000040100802000000000040100802000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x20100402020100804020100402020100804020100402020100804020100402020100804, 0x20100402000000000020100402000000000020100402000000000020100402000000000, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_94_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 1)) v4Zero = (240, 0, 0, 200) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0x94 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x40100802040101004040100802040101004040100802040101004040100802040101004, 0x40100802000000000040100802000000000040100802000000000040100802000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x30100602030100c04030100602030100c04030100602030100c04030100602030100c04, 0x30100602000000000030100602000000000030100602000000000030100602000000000, 0x0)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_94_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 1)) v4Zero = (120, 40, 120, 40) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0x94 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x20080401020080802020080401020080802020080401020080802020080401020080802, 0x20080401000000000020080401000000000020080401000000000020080401000000000, 0x0) (0x0, 0x80001000080002000080001000080002000080001000080002000080001000080002, 0x80001000000000000080001000000000000080001000000000000080001000000000, 0x0) (0x0, 0x20080401020080802020080401020080802020080401020080802020080401020080802, 0x20080401000000000020080401000000000020080401000000000020080401000000000, 0x0) (0x0, 0x80001000080002000080001000080002000080001000080002000080001000080002, 0x80001000000000000080001000000000000080001000000000000080001000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_94_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 1)) v4Zero = (160, 40, 160, 80) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0x94 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x30080601030080c02030080601030080c02030080601030080c02030080601030080c02, 0x30080601000000000030080601000000000030080601000000000030080601000000000, 0x0) (0x0, 0x80001000080002000080001000080002000080001000080002000080001000080002, 0x80001000000000000080001000000000000080001000000000000080001000000000, 0x0) (0x0, 0x30080601030080c02030080601030080c02030080601030080c02030080601030080c02, 0x30080601000000000030080601000000000030080601000000000030080601000000000, 0x0) (0x0, 0x100002000100004000100002000100004000100002000100004000100002000100004, 0x100002000000000000100002000000000000100002000000000000100002000000000, 0x0)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_cf_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 0)) v4Zero = (64, 64, 64, 64) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xcf w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_cf_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 0)) v4Zero = (0, 0, 0, 0) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xcf w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_cf_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 0)) v4Zero = (0, 384, 256, 0) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xcf w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x20082008020082008020082008020082008020082008020082008020082008020082008, 0x20082008000000000020082008000000000020082008000000000020082008000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x10081008010081008010081008010081008010081008010081008010081008010081008, 0x10081008000000000010081008000000000010081008000000000010081008000000000, 0x10080000000000000010080000000000000010080000000000000010080000) (0x0, 0x0, 0x0, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_cf_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 0)) v4Zero = (0, 0, 0, 0) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xcf w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_cf_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 1)) v4Zero = (0, 384, 256, 0) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xcf w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x20082008020082008020082008020082008020082008020082008020082008020082008, 0x20082008000000000020082008000000000020082008000000000020082008000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x10081008010081008010081008010081008010081008010081008010081008010081008, 0x10081008000000000010081008000000000010081008000000000010081008000000000, 0x10080000000000000010080000000000000010080000000000000010080000) (0x0, 0x0, 0x0, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_cf_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 1)) v4Zero = (0, 0, 0, 0) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xcf w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_cf_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 1)) v4Zero = (192, 192, 192, 192) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xcf w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_cf_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 1)) v4Zero = (0, 0, 0, 0) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xcf w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d0_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 0)) v4Zero = (64, 64, 64, 152) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8000800008000800008000800008000800008000800008000800008000800008000800, 0x8000800000000000008000800000000000008000800000000000008000800000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8040806008040806008040806008040806008040806008040806008040806008040806, 0x8040806000000000008040806000000000008040806000000000008040806000000000, 0x8040000000000000008040000000000000008040000000000000008040000)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d0_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 0)) v4Zero = (0, 0, 0, 88) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d0_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 0)) v4Zero = (384, 0, 0, 216) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x20082008020082008020082008020082008020082008020082008020082008020082008, 0x20082008000000000020082008000000000020082008000000000020082008000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x10041006010041006010041006010041006010041006010041006010041006010041006, 0x10041006000000000010041006000000000010041006000000000010041006000000000, 0x10040000000000000010040000000000000010040000000000000010040000)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d0_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 0)) v4Zero = (0, 0, 0, 88) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d0_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 1)) v4Zero = (384, 0, 0, 216) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x20082008020082008020082008020082008020082008020082008020082008020082008, 0x20082008000000000020082008000000000020082008000000000020082008000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x10041006010041006010041006010041006010041006010041006010041006010041006, 0x10041006000000000010041006000000000010041006000000000010041006000000000, 0x10040000000000000010040000000000000010040000000000000010040000)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d0_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 1)) v4Zero = (0, 0, 0, 88) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d0_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 1)) v4Zero = (192, 24, 192, 24) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x10041004010041004010041004010041004010041004010041004010041004010041004, 0x10041004000000000010041004000000000010041004000000000010041004000000000, 0x10040000000000000010040000000000000010040000000000000010040000) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d0_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 1)) v4Zero = (0, 88, 0, 88) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d4_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 0)) v4Zero = (24, 120, 24, 72) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd4 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x408000000408000000408000000408000000408000000408000000408000000408, 0x408000000000000000408000000000000000408000000000000000408000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x404000000404000000404000000404000000404000000404000000404000000404, 0x404000000000000000404000000000000000404000000000000000404000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d4_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 0)) v4Zero = (88, 440, 88, 264) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd4 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c00, 0x8000c00000000000008000c00000000000008000c00000000000008000c00000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8100c18008100c18008100c18008100c18008100c18008100c18008100c18008100c18, 0x8100c18000000000008100c18000000000008100c18000000000008100c18000000000, 0x8100000000000000008100000000000000008100000000000000008100000) (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c00, 0x8000c00000000000008000c00000000000008000c00000000000008000c00000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c, 0x8080c0c000000000008080c0c000000000008080c0c000000000008080c0c000000000, 0x8080000000000000008080000000000000008080000000000000008080000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d4_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 0)) v4Zero = (144, 0, 0, 96) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd4 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d4_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 0)) v4Zero = (528, 0, 0, 440) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd4 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x1808240c01808240c01808240c01808240c01808240c01808240c01808240c01808240c, 0x1808240c00000000001808240c00000000001808240c00000000001808240c000000000, 0x18080000000000000018080000000000000018080000000000000018080000)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d4_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 1)) v4Zero = (144, 0, 0, 96) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd4 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d4_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 1)) v4Zero = (528, 0, 0, 440) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd4 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x1808240c01808240c01808240c01808240c01808240c01808240c01808240c01808240c, 0x1808240c00000000001808240c00000000001808240c00000000001808240c000000000, 0x18080000000000000018080000000000000018080000000000000018080000)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d4_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 1)) v4Zero = (72, 24, 72, 24) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd4 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d4_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 1)) v4Zero = (352, 88, 352, 176) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd4 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x18042406018042406018042406018042406018042406018042406018042406018042406, 0x18042406000000000018042406000000000018042406000000000018042406000000000, 0x18040000000000000018040000000000000018040000000000000018040000) (0x0, 0x40006000040006000040006000040006000040006000040006000040006000040006, 0x40006000000000000040006000000000000040006000000000000040006000000000, 0x40000000000000000040000000000000000040000000000000000040000) (0x0, 0x18042406018042406018042406018042406018042406018042406018042406018042406, 0x18042406000000000018042406000000000018042406000000000018042406000000000, 0x18040000000000000018040000000000000018040000000000000018040000) (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d6_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 0)) v4Zero = (72, 24, 72, 24) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd6 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x404000000404000000404000000404000000404000000404000000404000000404, 0x404000000000000000404000000000000000404000000000000000404000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x404000000404000000404000000404000000404000000404000000404000000404, 0x404000000000000000404000000000000000404000000000000000404000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d6_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 0)) v4Zero = (264, 88, 264, 176) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd6 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x8080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c, 0x8080c0c000000000008080c0c000000000008080c0c000000000008080c0c000000000, 0x8080000000000000008080000000000000008080000000000000008080000) (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c00, 0x8000c00000000000008000c00000000000008000c00000000000008000c00000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x8080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c008080c0c, 0x8080c0c000000000008080c0c000000000008080c0c000000000008080c0c000000000, 0x8080000000000000008080000000000000008080000000000000008080000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d6_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 0)) v4Zero = (48, 0, 0, 96) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd6 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x4000000004000000004000000004000000004000000004000000004000000004, 0x4000000000000000004000000000000000004000000000000000004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d6_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 0)) v4Zero = (176, 0, 0, 704) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd6 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x20103018020103018020103018020103018020103018020103018020103018020103018, 0x20103018000000000020103018000000000020103018000000000020103018000000000, 0x20100000000000000020100000000000000020100000000000000020100000)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d6_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 1)) v4Zero = (48, 0, 0, 96) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd6 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x4000000004000000004000000004000000004000000004000000004000000004, 0x4000000000000000004000000000000000004000000000000000004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d6_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 1)) v4Zero = (176, 0, 0, 704) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd6 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x20103018020103018020103018020103018020103018020103018020103018020103018, 0x20103018000000000020103018000000000020103018000000000020103018000000000, 0x20100000000000000020100000000000000020100000000000000020100000)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d6_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 1)) v4Zero = (24, 72, 24, 72) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd6 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d6_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 1)) v4Zero = (176, 528, 176, 528) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd6 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c, 0x8000c00000000000008000c00000000000008000c00000000000008000c000000000, 0x80000000000000000080000000000000000080000000000000000080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d7_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 0)) v4Zero = (24, 24, 24, 24) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd7 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d7_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 0)) v4Zero = (88, 176, 176, 176) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd7 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x8000c00008000c00008000c00008000c00008000c00008000c00008000c00008000c00, 0x8000c00000000000008000c00000000000008000c00000000000008000c00000000000, 0x8000000000000000008000000000000000008000000000000000008000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d7_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 0)) v4Zero = (0, 144, 96, 0) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd7 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d7_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 0)) v4Zero = (0, 1056, 704, 0) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd7 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x40106018040106018040106018040106018040106018040106018040106018040106018, 0x40106018000000000040106018000000000040106018000000000040106018000000000, 0x40100000000000000040100000000000000040100000000000000040100000) (0x0, 0x20103018020103018020103018020103018020103018020103018020103018020103018, 0x20103018000000000020103018000000000020103018000000000020103018000000000, 0x20100000000000000020100000000000000020100000000000000020100000) (0x0, 0x0, 0x0, 0x0)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d7_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 1)) v4Zero = (0, 144, 96, 0) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd7 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0) (0x0, 0x0, 0x0, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d7_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 1)) v4Zero = (0, 1056, 704, 0) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd7 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x0, 0x0, 0x0) (0x0, 0x40106018040106018040106018040106018040106018040106018040106018040106018, 0x40106018000000000040106018000000000040106018000000000040106018000000000, 0x40100000000000000040100000000000000040100000000000000040100000) (0x0, 0x20103018020103018020103018020103018020103018020103018020103018020103018, 0x20103018000000000020103018000000000020103018000000000020103018000000000, 0x20100000000000000020100000000000000020100000000000000020100000) (0x0, 0x0, 0x0, 0x0)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d7_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 1)) v4Zero = (72, 72, 72, 72) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd7 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d7_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 1)) v4Zero = (528, 528, 528, 528) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd7 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d8_000 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 0)) v4Zero = (24, 24, 24, 72) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 0 0 0 0xd8 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7
    (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x400000000400000000400000000400000000400000000400000000400000000400, 0x400000000000000000400000000000000000400000000000000000400000000000, 0x0) (0x0, 0x404000000404000000404000000404000000404000000404000000404000000404, 0x404000000000000000404000000000000000404000000000000000404000000000, 0x0)
    w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d8_010 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 0)) v4Zero = (176, 176, 176, 352) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 0 1 0 0xd8 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7
    (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x10001800010001800010001800010001800010001800010001800010001800010001800, 0x10001800000000000010001800000000000010001800000000000010001800000000000, 0x10000000000000000010000000000000000010000000000000000010000000) (0x0, 0x1008180c01008180c01008180c01008180c01008180c01008180c01008180c01008180c, 0x1008180c00000000001008180c00000000001008180c00000000001008180c000000000, 0x10080000000000000010080000000000000010080000000000000010080000)
    w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d8_001 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 0)) v4Zero = (144, 0, 0, 96) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 0 0 1 0xd8 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7
    (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d8_011 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 0)) v4Zero = (1056, 0, 0, 528) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 0 1 1 0xd8 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7
    (0x0, 0x40106018040106018040106018040106018040106018040106018040106018040106018, 0x40106018000000000040106018000000000040106018000000000040106018000000000, 0x40100000000000000040100000000000000040100000000000000040100000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000)
    w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d8_100 :
    w2B00.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 1)) v4Zero = (144, 0, 0, 96) := by
  rw [w2B00_eq]; exact (sumV4_w2_eq 1 0 0 0xd8 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7
    (0x0, 0x1004000001004000001004000001004000001004000001004000001004000001004, 0x1004000000000000001004000000000000001004000000000000001004000000000, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x804000000804000000804000000804000000804000000804000000804000000804, 0x804000000000000000804000000000000000804000000000000000804000000000, 0x0)
    w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d8_110 :
    w2B01.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 1)) v4Zero = (1056, 0, 0, 528) := by
  rw [w2B01_eq]; exact (sumV4_w2_eq 1 1 0 0xd8 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7
    (0x0, 0x40106018040106018040106018040106018040106018040106018040106018040106018, 0x40106018000000000040106018000000000040106018000000000040106018000000000, 0x40100000000000000040100000000000000040100000000000000040100000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x0, 0x0, 0x0) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000)
    w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d8_101 :
    w2B10.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 1)) v4Zero = (72, 24, 72, 24) := by
  rw [w2B10_eq]; exact (sumV4_w2_eq 1 0 1 0xd8 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7
    (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0) (0x0, 0x802000000802000000802000000802000000802000000802000000802000000802, 0x802000000000000000802000000000000000802000000000000000802000000000, 0x0) (0x0, 0x2000000002000000002000000002000000002000000002000000002000000002, 0x2000000000000000002000000000000000002000000000000000002000000000, 0x0)
    w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem sW2_d8_111 :
    w2B11.foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 1)) v4Zero = (528, 0, 528, 0) := by
  rw [w2B11_eq]; exact (sumV4_w2_eq 1 1 1 0xd8 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7
    (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0) (0x0, 0x2008300c02008300c02008300c02008300c02008300c02008300c02008300c02008300c, 0x2008300c00000000002008300c00000000002008300c00000000002008300c000000000, 0x20080000000000000020080000000000000020080000000000000020080000) (0x0, 0x0, 0x0, 0x0)
    w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).trans rfl

private theorem nfaCountBits_congr_fib (nb i0 a4 a3 c6 e8 e7 f1 f2 : Nat) (v : Vec4)
    (h : ∀ j, i0 ≤ j → j < i0 + nb → bitOf f1 j = bitOf f2 j) :
    nfaCountBits nb i0 a4 a3 c6 e8 e7 f1 v = nfaCountBits nb i0 a4 a3 c6 e8 e7 f2 v := by
  induction nb generalizing i0 v with | zero => rfl | succ k ih =>
    simp only [nfaCountBits]; rw [h i0 (by omega) (by omega)]
    exact ih (i0 + 1) _ (fun j h1 h2 => h j (by omega) (by omega))

private theorem bitOf_mod_pow (f nb j : Nat) (hj : j < nb) : bitOf (f % 2^nb) j = bitOf f j := by
  have htb : (f % 2^nb).testBit j = f.testBit j := by simp [Nat.testBit_mod_two_pow, hj]
  rw [testBit_eq_bitOf_one, testBit_eq_bitOf_one] at htb
  have h1 : bitOf f j = 0 ∨ bitOf f j = 1 := by unfold bitOf; omega
  have h2 : bitOf (f % 2^nb) j = 0 ∨ bitOf (f % 2^nb) j = 1 := by unfold bitOf; omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

private theorem nfaCountBits_mod_fib (nb a4 a3 c6 e8 e7 f : Nat) (v : Vec4) :
    nfaCountBits nb 0 a4 a3 c6 e8 e7 f v = nfaCountBits nb 0 a4 a3 c6 e8 e7 (f % 2^nb) v :=
  nfaCountBits_congr_fib nb 0 a4 a3 c6 e8 e7 f (f % 2^nb) v (fun j _ hj => (bitOf_mod_pow f nb j (by omega)).symm)

private theorem pW0_131_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl

private theorem pW0_131_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl

private theorem pW0_131_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl

private theorem pW0_131_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 24, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl

private theorem pW0_131_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl

private theorem pW0_131_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl

private theorem pW0_131_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (24, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl

private theorem pW0_131_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x131 hW0Raw_131 hW0Raw_131_eq (by decide)).trans rfl

private theorem pW0_13b_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl

private theorem pW0_13b_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 168, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl

private theorem pW0_13b_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl

private theorem pW0_13b_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 72, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl

private theorem pW0_13b_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (168, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl

private theorem pW0_13b_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl

private theorem pW0_13b_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (72, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl

private theorem pW0_13b_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x13b hW0Raw_13b hW0Raw_13b_eq (by decide)).trans rfl

private theorem pW0_147_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl

private theorem pW0_147_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 240, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl

private theorem pW0_147_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl

private theorem pW0_147_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 32, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl

private theorem pW0_147_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (240, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl

private theorem pW0_147_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl

private theorem pW0_147_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (32, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl

private theorem pW0_147_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x147 hW0Raw_147 hW0Raw_147_eq (by decide)).trans rfl

private theorem pW0_1a7_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl

private theorem pW0_1a7_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 960, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl

private theorem pW0_1a7_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl

private theorem pW0_1a7_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 128, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl

private theorem pW0_1a7_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (240, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl

private theorem pW0_1a7_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl

private theorem pW0_1a7_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (32, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl

private theorem pW0_1a7_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x1a7 hW0Raw_1a7 hW0Raw_1a7_eq (by decide)).trans rfl

private theorem pW0_1a9_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl

private theorem pW0_1a9_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 256, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl

private theorem pW0_1a9_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl

private theorem pW0_1a9_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 1216, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl

private theorem pW0_1a9_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (64, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl

private theorem pW0_1a9_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl

private theorem pW0_1a9_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (304, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl

private theorem pW0_1a9_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x1a9 hW0Raw_1a9 hW0Raw_1a9_eq (by decide)).trans rfl

private theorem pW0_399_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl

private theorem pW0_399_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 72, 216, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl

private theorem pW0_399_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl

private theorem pW0_399_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 372, 1116, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl

private theorem pW0_399_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl

private theorem pW0_399_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl

private theorem pW0_399_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl

private theorem pW0_399_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x399 hW0Raw_399 hW0Raw_399_eq (by decide)).trans rfl

private theorem pW0_3a7_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl

private theorem pW0_3a7_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 360, 1080, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl

private theorem pW0_3a7_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl

private theorem pW0_3a7_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 48, 144, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl

private theorem pW0_3a7_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl

private theorem pW0_3a7_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl

private theorem pW0_3a7_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl

private theorem pW0_3a7_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x3a7 hW0Raw_3a7 hW0Raw_3a7_eq (by decide)).trans rfl

private theorem pW0_3a9_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl

private theorem pW0_3a9_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 96, 288, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl

private theorem pW0_3a9_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl

private theorem pW0_3a9_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 456, 1368, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl

private theorem pW0_3a9_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl

private theorem pW0_3a9_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl

private theorem pW0_3a9_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl

private theorem pW0_3a9_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x3a9 hW0Raw_3a9 hW0Raw_3a9_eq (by decide)).trans rfl

private theorem pW0_9a7_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl

private theorem pW0_9a7_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl

private theorem pW0_9a7_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl

private theorem pW0_9a7_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl

private theorem pW0_9a7_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 240, 240, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl

private theorem pW0_9a7_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl

private theorem pW0_9a7_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 32, 32, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl

private theorem pW0_9a7_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0x9a7 hW0Raw_9a7 hW0Raw_9a7_eq (by decide)).trans rfl

private theorem pW0_bb9_000 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 0 w0Idx_000 w0Idx_000_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl

private theorem pW0_bb9_001 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 0 1 w0Idx_001 w0Idx_001_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl

private theorem pW0_bb9_010 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 0 w0Idx_010 w0Idx_010_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl

private theorem pW0_bb9_011 :
    (w0List.filter (fun w0 => bitOf w0 10 == 0 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 0 1 1 w0Idx_011 w0Idx_011_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl

private theorem pW0_bb9_100 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 120, 0, 0) := by
  exact (w0_bucket_eq 1 0 0 w0Idx_100 w0Idx_100_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl

private theorem pW0_bb9_101 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 0 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 0 1 w0Idx_101 w0Idx_101_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl

private theorem pW0_bb9_110 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 0)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 612, 0, 0) := by
  exact (w0_bucket_eq 1 1 0 w0Idx_110 w0Idx_110_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl

private theorem pW0_bb9_111 :
    (w0List.filter (fun w0 => bitOf w0 10 == 1 && bitOf w0 1 == 1 && (chunk0Triple w0).2.2.2 == 1)).foldl
      (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero = (0, 0, 0, 0) := by
  exact (w0_bucket_eq 1 1 1 w0Idx_111 w0Idx_111_ok 0xbb9 hW0Raw_bb9 hW0Raw_bb9_eq (by decide)).trans rfl

private theorem exactH_eq_251dabb9 : exactH_br 0x251dabb9 = 18182307840 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x251dabb9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0xbb9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x251dabb9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0xbb9, show 0x251dabb9 % 2^12 = 0xbb9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x251dabb9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x25000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x251dabb9 / 2^22 = 0x25000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_bb9_000, pW0_bb9_001, pW0_bb9_010, pW0_bb9_011, pW0_bb9_100, pW0_bb9_101, pW0_bb9_110, pW0_bb9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_94_000, sW2_94_001, sW2_94_010, sW2_94_011, sW2_94_100, sW2_94_101, sW2_94_110, sW2_94_111]
  rfl

private theorem exactH_eq_33de31a7 : exactH_br 0x33de31a7 = 11538255872 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x33de31a7 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a7 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x33de31a7, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x1a7, show 0x33de31a7 % 2^12 = 0x1a7 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33de31a7 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x33c00000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x33de31a7 / 2^22 = 0x33c00000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_1a7_000, pW0_1a7_001, pW0_1a7_010, pW0_1a7_011, pW0_1a7_100, pW0_1a7_101, pW0_1a7_110, pW0_1a7_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_cf_000, sW2_cf_001, sW2_cf_010, sW2_cf_011, sW2_cf_100, sW2_cf_101, sW2_cf_110, sW2_cf_111]
  rfl

private theorem exactH_eq_341e29a7 : exactH_br 0x341e29a7 = 13053905152 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x341e29a7 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x9a7 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x341e29a7, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x9a7, show 0x341e29a7 % 2^12 = 0x9a7 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x341e29a7 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x34000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x341e29a7 / 2^22 = 0x34000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_9a7_000, pW0_9a7_001, pW0_9a7_010, pW0_9a7_011, pW0_9a7_100, pW0_9a7_101, pW0_9a7_110, pW0_9a7_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d0_000, sW2_d0_001, sW2_d0_010, sW2_d0_011, sW2_d0_100, sW2_d0_101, sW2_d0_110, sW2_d0_111]
  rfl

private theorem exactH_eq_351db3a9 : exactH_br 0x351db3a9 = 94751772672 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x351db3a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x351db3a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x351db3a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x351db3a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x351db3a9 / 2^22 = 0x35000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d4_000, sW2_d4_001, sW2_d4_010, sW2_d4_011, sW2_d4_100, sW2_d4_101, sW2_d4_110, sW2_d4_111]
  rfl

private theorem exactH_eq_351e33a9 : exactH_br 0x351e33a9 = 96596139456 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x351e33a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x351e33a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x351e33a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x351e33a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x351e33a9 / 2^22 = 0x35000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d4_000, sW2_d4_001, sW2_d4_010, sW2_d4_011, sW2_d4_100, sW2_d4_101, sW2_d4_110, sW2_d4_111]
  rfl

private theorem exactH_eq_359db3a9 : exactH_br 0x359db3a9 = 87042945024 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x359db3a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x359db3a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x359db3a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x359db3a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x359db3a9 / 2^22 = 0x35800000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d6_000, sW2_d6_001, sW2_d6_010, sW2_d6_011, sW2_d6_100, sW2_d6_101, sW2_d6_110, sW2_d6_111]
  rfl

private theorem exactH_eq_359e33a9 : exactH_br 0x359e33a9 = 88663795008 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x359e33a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x359e33a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x359e33a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x359e33a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35800000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x359e33a9 / 2^22 = 0x35800000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d6_000, sW2_d6_001, sW2_d6_010, sW2_d6_011, sW2_d6_100, sW2_d6_101, sW2_d6_110, sW2_d6_111]
  rfl

private theorem exactH_eq_35ddb3a9 : exactH_br 0x35ddb3a9 = 87256596480 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x35ddb3a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x35ddb3a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x35ddb3a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35ddb3a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x35ddb3a9 / 2^22 = 0x35c00000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d7_000, sW2_d7_001, sW2_d7_010, sW2_d7_011, sW2_d7_100, sW2_d7_101, sW2_d7_110, sW2_d7_111]
  rfl

private theorem exactH_eq_35de33a9 : exactH_br 0x35de33a9 = 88916736000 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x35de33a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x35de33a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x35de33a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35de33a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x35c00000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x35de33a9 / 2^22 = 0x35c00000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d7_000, sW2_d7_001, sW2_d7_010, sW2_d7_011, sW2_d7_100, sW2_d7_101, sW2_d7_110, sW2_d7_111]
  rfl

private theorem exactH_eq_361db1a9 : exactH_br 0x361db1a9 = 93082275840 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361db1a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361db1a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x1a9, show 0x361db1a9 % 2^12 = 0x1a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361db1a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361db1a9 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_1a9_000, pW0_1a9_001, pW0_1a9_010, pW0_1a9_011, pW0_1a9_100, pW0_1a9_101, pW0_1a9_110, pW0_1a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361db399 : exactH_br 0x361db399 = 95787884544 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361db399 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361db399, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x399, show 0x361db399 % 2^12 = 0x399 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361db399 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361db399 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_399_000, pW0_399_001, pW0_399_010, pW0_399_011, pW0_399_100, pW0_399_101, pW0_399_110, pW0_399_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361db3a7 : exactH_br 0x361db3a7 = 90775044096 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361db3a7 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361db3a7, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a7, show 0x361db3a7 % 2^12 = 0x3a7 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361db3a7 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361db3a7 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a7_000, pW0_3a7_001, pW0_3a7_010, pW0_3a7_011, pW0_3a7_100, pW0_3a7_101, pW0_3a7_110, pW0_3a7_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361db3a9 : exactH_br 0x361db3a9 = 119148429312 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361db3a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361db3a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x361db3a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361db3a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361db3a9 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361e3131 : exactH_br 0x361e3131 = 2213118336 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e3131 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x131 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e3131, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x131, show 0x361e3131 % 2^12 = 0x131 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e3131 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e3131 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_131_000, pW0_131_001, pW0_131_010, pW0_131_011, pW0_131_100, pW0_131_101, pW0_131_110, pW0_131_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361e313b : exactH_br 0x361e313b = 22572015360 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e313b v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x13b v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e313b, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x13b, show 0x361e313b % 2^12 = 0x13b % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e313b w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e313b / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_13b_000, pW0_13b_001, pW0_13b_010, pW0_13b_011, pW0_13b_100, pW0_13b_101, pW0_13b_110, pW0_13b_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361e3147 : exactH_br 0x361e3147 = 25711767808 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e3147 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x147 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e3147, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x147, show 0x361e3147 % 2^12 = 0x147 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e3147 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e3147 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_147_000, pW0_147_001, pW0_147_010, pW0_147_011, pW0_147_100, pW0_147_101, pW0_147_110, pW0_147_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361e31a9 : exactH_br 0x361e31a9 = 94743655680 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e31a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x1a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e31a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x1a9, show 0x361e31a9 % 2^12 = 0x1a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e31a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e31a9 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_1a9_000, pW0_1a9_001, pW0_1a9_010, pW0_1a9_011, pW0_1a9_100, pW0_1a9_101, pW0_1a9_110, pW0_1a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361e3399 : exactH_br 0x361e3399 = 97648208256 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e3399 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x399 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e3399, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x399, show 0x361e3399 % 2^12 = 0x399 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e3399 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e3399 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_399_000, pW0_399_001, pW0_399_010, pW0_399_011, pW0_399_100, pW0_399_101, pW0_399_110, pW0_399_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361e33a7 : exactH_br 0x361e33a7 = 92441503488 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e33a7 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a7 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e33a7, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a7, show 0x361e33a7 % 2^12 = 0x3a7 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e33a7 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e33a7 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a7_000, pW0_3a7_001, pW0_3a7_010, pW0_3a7_011, pW0_3a7_100, pW0_3a7_101, pW0_3a7_110, pW0_3a7_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

private theorem exactH_eq_361e33a9 : exactH_br 0x361e33a9 = 121460314368 := by
  unfold exactH_br
  have hp : ∀ b10 b1 br0, (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x361e33a9 v4Init0)) v4Zero =
    (w0List.filter (fun w0 => bitOf w0 10 == b10 && bitOf w0 1 == b1 && (chunk0Triple w0).2.2.2 == br0)).foldl (fun acc w0 => let (a3_0, e7_0, c6_0, _) := chunk0Triple w0; v4Add acc (nfaCountBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 v4Init0)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w0; simp only [nfaCountBits_mod_fib 12 _ _ _ _ _ 0x361e33a9, nfaCountBits_mod_fib 12 _ _ _ _ _ 0x3a9, show 0x361e33a9 % 2^12 = 0x3a9 % 2^12 from rfl]
  have hu : ∀ ba22 b25 b22, (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x361e33a9 w2 ba22)) v4Zero = (w2Bucket b22 b25).foldl (fun acc w2 => v4Add acc (nfaCountChunk2_8 0x36000000 w2 ba22)) v4Zero := by
    intro _ _ _; apply congrArg (fun fn => List.foldl fn v4Zero _); funext acc w2; unfold nfaCountChunk2_8; simp only [show 0x361e33a9 / 2^22 = 0x36000000 / 2^22 from rfl]
  dsimp only
  simp only [hp, hu, w1List_eq, pW0_3a9_000, pW0_3a9_001, pW0_3a9_010, pW0_3a9_011, pW0_3a9_100, pW0_3a9_101, pW0_3a9_110, pW0_3a9_111]
  simp only [show w2Bucket 0 0 = w2B00 from rfl, show w2Bucket 0 1 = w2B01 from rfl, show w2Bucket 1 0 = w2B10 from rfl, show w2Bucket 1 1 = w2B11 from rfl, sW2_d8_000, sW2_d8_001, sW2_d8_010, sW2_d8_011, sW2_d8_100, sW2_d8_101, sW2_d8_110, sW2_d8_111]
  rfl

-- Fast bitsliced coverStatsOfTwins evaluator (zero maxRecDepth!)

private theorem nat_lt_of_add_pos {a b d : Nat} (hd : 0 < d) (h : a + d = b) : a < b :=
  h ▸ Nat.lt_add_of_pos_right hd

private theorem sumExactH_step (acc x : Nat) (xs : List Nat) (v : Nat) (hx : exactH_br x = v) :
    List.foldl (fun a F => a + exactH_br F) acc (x :: xs) =
    List.foldl (fun a F => a + exactH_br F) (acc + v) xs := by
  simp only [List.foldl_cons, hx]

private theorem tw6Lo30_sum_eq : sumExactH tw6Lo30 = 592488816192 := by
  unfold sumExactH tw6Lo30
  rw [sumExactH_step _ _ _ _ exactH_eq_359db3a9,
      sumExactH_step _ _ _ _ exactH_eq_35ddb3a9,
      sumExactH_step _ _ _ _ exactH_eq_361db3a9,
      sumExactH_step _ _ _ _ exactH_eq_361e33a9,
      sumExactH_step _ _ _ _ exactH_eq_35de33a9,
      sumExactH_step _ _ _ _ exactH_eq_359e33a9]
  rfl

private theorem top6Twins_sum_eq : sumExactH top6Twins = 625392748608 := by
  unfold sumExactH top6Twins
  rw [sumExactH_step _ _ _ _ exactH_eq_361e33a9,
      sumExactH_step _ _ _ _ exactH_eq_361db3a9,
      sumExactH_step _ _ _ _ exactH_eq_361e3399,
      sumExactH_step _ _ _ _ exactH_eq_351e33a9,
      sumExactH_step _ _ _ _ exactH_eq_361db399,
      sumExactH_step _ _ _ _ exactH_eq_351db3a9]
  rfl

theorem exact_H_tw6_and_top6 :
    sumExactH tw6Lo30 = 592488816192 ∧
    sumExactH top6Twins = 625392748608 ∧
    625392748608 * 10000 > 592488816192 * 10555 :=
  ⟨tw6Lo30_sum_eq, top6Twins_sum_eq, nat_lt_of_add_pos (d := 208031173440) (Nat.zero_lt_succ 208031173439) rfl⟩

#print axioms exact_H_tw6_and_top6

private theorem top12Twins_sum_eq : sumExactH top12Twins = 1174015758720 := by
  unfold sumExactH top12Twins
  rw [sumExactH_step _ _ _ _ exactH_eq_361e33a9,
      sumExactH_step _ _ _ _ exactH_eq_361db3a9,
      sumExactH_step _ _ _ _ exactH_eq_361e3399,
      sumExactH_step _ _ _ _ exactH_eq_351e33a9,
      sumExactH_step _ _ _ _ exactH_eq_361db399,
      sumExactH_step _ _ _ _ exactH_eq_351db3a9,
      sumExactH_step _ _ _ _ exactH_eq_361e31a9,
      sumExactH_step _ _ _ _ exactH_eq_361db1a9,
      sumExactH_step _ _ _ _ exactH_eq_361e33a7,
      sumExactH_step _ _ _ _ exactH_eq_361db3a7,
      sumExactH_step _ _ _ _ exactH_eq_35de33a9,
      sumExactH_step _ _ _ _ exactH_eq_359e33a9]
  rfl

private theorem tw6Plus6HTwins_sum_eq : sumExactH tw6Plus6HTwins = 1156967388096 := by
  have hl : tw6Plus6HTwins =
      [0x359db3a9, 0x35ddb3a9, 0x361db3a9, 0x361e33a9, 0x35de33a9, 0x359e33a9,
       0x361e3399, 0x361db399, 0x361e31a9, 0x361db1a9, 0x361e33a7, 0x361db3a7] := rfl
  unfold sumExactH
  rw [hl,
      sumExactH_step _ _ _ _ exactH_eq_359db3a9,
      sumExactH_step _ _ _ _ exactH_eq_35ddb3a9,
      sumExactH_step _ _ _ _ exactH_eq_361db3a9,
      sumExactH_step _ _ _ _ exactH_eq_361e33a9,
      sumExactH_step _ _ _ _ exactH_eq_35de33a9,
      sumExactH_step _ _ _ _ exactH_eq_359e33a9,
      sumExactH_step _ _ _ _ exactH_eq_361e3399,
      sumExactH_step _ _ _ _ exactH_eq_361db399,
      sumExactH_step _ _ _ _ exactH_eq_361e31a9,
      sumExactH_step _ _ _ _ exactH_eq_361db1a9,
      sumExactH_step _ _ _ _ exactH_eq_361e33a7,
      sumExactH_step _ _ _ _ exactH_eq_361db3a7]
  rfl

private theorem set12AllTwins_sum_eq : sumExactH set12AllTwins = 685760186560 := by
  have hl : set12AllTwins =
      [0x359db3a9, 0x35ddb3a9, 0x361db3a9, 0x361e33a9, 0x35de33a9, 0x359e33a9,
       0x361e3147, 0x361e313b, 0x361e3131, 0x251dabb9, 0x33de31a7, 0x341e29a7] := rfl
  unfold sumExactH
  rw [hl,
      sumExactH_step _ _ _ _ exactH_eq_359db3a9,
      sumExactH_step _ _ _ _ exactH_eq_35ddb3a9,
      sumExactH_step _ _ _ _ exactH_eq_361db3a9,
      sumExactH_step _ _ _ _ exactH_eq_361e33a9,
      sumExactH_step _ _ _ _ exactH_eq_35de33a9,
      sumExactH_step _ _ _ _ exactH_eq_359e33a9,
      sumExactH_step _ _ _ _ exactH_eq_361e3147,
      sumExactH_step _ _ _ _ exactH_eq_361e313b,
      sumExactH_step _ _ _ _ exactH_eq_361e3131,
      sumExactH_step _ _ _ _ exactH_eq_251dabb9,
      sumExactH_step _ _ _ _ exactH_eq_33de31a7,
      sumExactH_step _ _ _ _ exactH_eq_341e29a7]
  rfl

theorem exact_H_top12_vs_set12 :
    sumExactH top12Twins = 1174015758720 ∧
    1174015758720 * 10000 > 592488816192 * 19814 ∧
    sumExactH tw6Plus6HTwins = 1156967388096 ∧
    1156967388096 * 10000 > 592488816192 * 19527 ∧
    sumExactH set12AllTwins = 685760186560 ∧
    685760186560 * 10000 < 592488816192 * 11575 :=
  ⟨top12Twins_sum_eq,
   nat_lt_of_add_pos (d := 584183171712) (Nat.zero_lt_succ 584183171711) rfl,
   tw6Plus6HTwins_sum_eq,
   nat_lt_of_add_pos (d := 144767178816) (Nat.zero_lt_succ 144767178815) rfl,
   set12AllTwins_sum_eq,
   nat_lt_of_add_pos (d := 456181822400) (Nat.zero_lt_succ 456181822399) rfl⟩

#print axioms exact_H_top12_vs_set12

def v91b_prim_g  : Nat := 73963507155

def v91b_cfg_g   : Nat := 4091173520

def v91b_we_g    : Nat := 3638214795

def v91b_frame_g : Nat := 70997201

def v91b_tgt_g   : Nat := 1074128

def v91b_B_win   : Nat := 81764966799

def v91b_fixed_g : Nat := 40321670604

def v91b_twin_g  : Nat := 39489047656

def v91b_hit_g   : Nat := 1882177210

def v91b_over_g  : Nat := 72071329

def v91b_G_win   : Nat := 5033494326895466408

def v91b_once_g  : Nat := 5698

def v91b_B_pre   : Nat := 233546458332353895908450912

def v91b_B_total : Nat := 411797042979895017489648244602

def D_denom      : Nat := 59073

theorem v91b_ledger_exact :
    v91b_prim_g + v91b_cfg_g + v91b_we_g + v91b_frame_g + v91b_tgt_g = v91b_B_win ∧
    v91b_frame_g + v91b_tgt_g = v91b_over_g ∧
    v91b_fixed_g + v91b_twin_g + v91b_hit_g + v91b_over_g = v91b_B_win ∧
    v91b_G_win * v91b_B_win + v91b_once_g + v91b_B_pre = v91b_B_total ∧
    D_denom * 2^82 < v91b_B_total ∧ v91b_B_total < D_denom * 2^83 :=
  ⟨rfl, rfl, rfl, rfl,
   nat_lt_of_add_pos (d := 126137543211515060539976505210) (Nat.zero_lt_succ 126137543211515060539976505209) rfl,
   nat_lt_of_add_pos (d := 159521956556864896409695234182) (Nat.zero_lt_succ 159521956556864896409695234181) rfl⟩

#print axioms v91b_ledger_exact

theorem v91b_breakeven_iff (T numY denY : Nat) :
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * T) * denY + 6 * v91b_hit_g * numY <
      6 * v91b_B_win * numY ↔
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * T) * denY <
      6 * (v91b_B_win - v91b_hit_g) * numY := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
  omega

#print axioms v91b_breakeven_iff

theorem v91b_top6_top12_win_vs_set12_shortfall :
    let H6 := 592488816192
    let H_top6 := 625392748608
    let H_top12 := 1174015758720
    let H_set12 := 685760186560
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * 6) * H6 <
      6 * (v91b_B_win - v91b_hit_g) * H_top6 ∧
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * 12) * H6 + 6 * v91b_hit_g * H_top12 <
      6 * v91b_B_win * H_top12 ∧
    100 * ((6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * 12) * H6 + 6 * v91b_hit_g * H_top12) <
      76 * (6 * v91b_B_win * H_top12) ∧
    (6 * (v91b_fixed_g + v91b_over_g) + v91b_twin_g * 12) * H6 >
      6 * (v91b_B_win - v91b_hit_g) * H_set12 :=
  ⟨nat_lt_of_add_pos (d := 15770747459028026502144) (Nat.zero_lt_succ 15770747459028026502143) rfl,
   nat_lt_of_add_pos (d := 138343051752274843770240) (Nat.zero_lt_succ 138343051752274843770239) rfl,
   nat_lt_of_add_pos (d := 11261402440406734855680) (Nat.zero_lt_succ 11261402440406734855679) rfl,
   nat_lt_of_add_pos (d := 95676251066809673683200) (Nat.zero_lt_succ 95676251066809673683199) rfl⟩

#print axioms v91b_top6_top12_win_vs_set12_shortfall

theorem v91b_sub82_sub81_sub80_fixed_bwin_bounds :
    let g_1442 : Nat := 3490633505302803289
    let g_2x   : Nat := 2516746500968838974
    let g_4x   : Nat := 1258373084864761324
    let g_8x   : Nat := 629186501027474295
    (g_1442 * v91b_B_win + v91b_once_g + v91b_B_pre < D_denom * 2^82) ∧
    (g_2x   * v91b_B_win + v91b_once_g + v91b_B_pre < D_denom * 2^82) ∧
    (g_4x   * v91b_B_win + v91b_once_g + v91b_B_pre < D_denom * 2^81) ∧
    (g_8x   * v91b_B_win + v91b_once_g + v91b_B_pre < D_denom * 2^80) :=
  ⟨nat_lt_of_add_pos (d := 14420641486901687050280871) (Nat.zero_lt_succ 14420641486901687050280870) rfl,
   nat_lt_of_add_pos (d := 79644259216831063011076058556) (Nat.zero_lt_succ 79644259216831063011076058555) rfl,
   nat_lt_of_add_pos (d := 39705369921135205517008131210) (Nat.zero_lt_succ 39705369921135205517008131209) rfl,
   nat_lt_of_add_pos (d := 19735915116872220224008546533) (Nat.zero_lt_succ 19735915116872220224008546532) rfl⟩

#print axioms v91b_sub82_sub81_sub80_fixed_bwin_bounds

end Sha256Sub82F0TwinsExactHProofs
