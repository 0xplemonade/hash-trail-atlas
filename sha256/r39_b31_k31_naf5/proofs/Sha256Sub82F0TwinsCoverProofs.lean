/-!
# Sha256Sub82F0TwinsCoverProofs.lean

Standalone, zero-import, pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`,
zero `bv_decide`, zero `native_decide`, zero `axiom`, standard core axioms only,
single closed namespace).

Constructive `F0`-twin live support and greedy cover companion split from
`Sha256Sub82F0TwinsAndHwE9ConstructiveProofs.lean` (with ground bit-sliced step and
reduction certificates tightened from `by decide` to pure kernel `rfl` for lower RSS
and faster verification in stock Lean 4 CI):

- Exact live `v9.1b` inherited 6-twin support (`4,608 / 32,768 = 19 / 124 = 15.32258%`)
  and full `NB = 32` `e6[31] = e7[31]` / `(b25 = 0 -> b27 = 0)` skew theorem.
- Exact constructive optimal cover sequence `N = 7` (`14,016`), `N = 8` (`18,048`),
  `N = 12` (`26,752`), `N = 24` (`32,448`), `N = 28` (`32,768 = 100%`), plus
  `TOP12` item cover (`10,656 / 32,768`, weight `524,640`).

Credits:
- Dariia Porechna (`@dariolina`, valid Yukon `ef0e26f8-c821-488c-9326-8eaf0b223028`)
- Lamb (`@lamb356`)
- CyberAxe (`@Jbenisek`, `8d692357`)
- Devon Jonte
- Li et al. (`ePrint 2026/1120`)
-/

namespace Sha256Sub82F0TwinsCoverProofs

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def popcountNat : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, x => (x % 2) + popcountNat d (x / 2)

def andNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, m, x => (if m % 2 == 1 then x % 2 else 0) + 2 * andNat d (m / 2) (x / 2)

def orNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => (if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * orNat d (a / 2) (b / 2)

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

private theorem div_pow_succ_eq (z k : Nat) : (z / 2) / 2 ^ k = z / 2 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private theorem popcountNat_mod (d z : Nat) : popcountNat d (z % 2^d) = popcountNat d z := by
  induction d generalizing z with
  | zero => simp [popcountNat]
  | succ d ih =>
    change (z % 2^(d + 1)) % 2 + popcountNat d ((z % 2^(d + 1)) / 2) = z % 2 + popcountNat d (z / 2)
    have hpow : 2^(d + 1) = 2 * 2^d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2^d := Nat.two_pow_pos d
    have hmod2 : (z % 2^(d + 1)) % 2 = z % 2 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hdiv2 : (z % 2^(d + 1)) / 2 = (z / 2) % 2^d := by
      rw [hpow]
      have hdm := (Nat.div_add_mod z (2 * 2^d)).symm
      have hlt : z % (2 * 2^d) < 2 * 2^d := Nat.mod_lt z (Nat.mul_pos (by omega) hpos)
      have hlt2 : (z % (2 * 2^d)) / 2 < 2^d := Nat.div_lt_of_lt_mul hlt
      have hstep : z = z % (2 * 2^d) + 2 * (2^d * (z / (2 * 2^d))) := by
        rw [← Nat.mul_assoc]; omega
      have hd : z / 2 = (z % (2 * 2^d)) / 2 + 2^d * (z / (2 * 2^d)) := by
        calc z / 2 = (z % (2 * 2^d) + 2 * (2^d * (z / (2 * 2^d)))) / 2 := congrArg (· / 2) hstep
          _ = (z % (2 * 2^d)) / 2 + 2^d * (z / (2 * 2^d)) :=
                Nat.add_mul_div_left _ _ (by omega : 0 < 2)
      rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
    rw [hmod2, hdiv2, ih]

abbrev Mask4 := Bool × Bool × Bool × Bool

def m4Empty : Mask4 := (false, false, false, false)

def m4Init0 : Mask4 := (true, false, false, false)

def m4Get (m : Mask4) (s : Nat) : Bool :=
  match s with
  | 0 => m.1
  | 1 => m.2.1
  | 2 => m.2.2.1
  | 3 => m.2.2.2
  | _ => false

def m4Set (m : Mask4) (s : Nat) : Mask4 :=
  match s with
  | 0 => (true, m.2.1, m.2.2.1, m.2.2.2)
  | 1 => (m.1, true, m.2.2.1, m.2.2.2)
  | 2 => (m.1, m.2.1, true, m.2.2.2)
  | 3 => (m.1, m.2.1, m.2.2.1, true)
  | _ => m

def m4NonEmpty (m : Mask4) : Bool :=
  m.1 || m.2.1 || m.2.2.1 || m.2.2.2

def m4Single (s : Nat) : Mask4 := m4Set m4Empty s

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

def nfaStepMask4 (a4i a3i c6i e8i e7i fi : Nat) (m : Mask4) : Mask4 :=
  let stepS (s : Nat) (acc : Mask4) : Mask4 :=
    if m4Get m s then
      let n0 := nfaStepBit a4i a3i c6i e8i e7i fi s 0
      let n1 := nfaStepBit a4i a3i c6i e8i e7i fi s 1
      m4Set (m4Set acc n0) n1
    else acc
  stepS 3 (stepS 2 (stepS 1 (stepS 0 m4Empty)))

def nfaRunBits (nb i0 a4 a3 c6 e8 e7 fib : Nat) (m : Mask4) : Mask4 :=
  match nb with
  | 0 => m
  | k + 1 =>
    if !m4NonEmpty m then m4Empty
    else
      let m' := nfaStepMask4 (bitOf a4 i0) (bitOf a3 i0) (bitOf c6 i0)
                  (bitOf e8 i0) (bitOf e7 i0) (bitOf fib i0) m
      nfaRunBits k (i0 + 1) a4 a3 c6 e8 e7 fib m'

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

private def bsStepOne (M a4 a3 c6 e8 e7 fi ms : Nat) (cy bw a2 : Nat) (acc : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  let nc6 := M ^^^ c6; let ne8 := M ^^^ e8
  let e6 := if (cy + a2) % 2 == 0 then c6 else nc6
  let cyo := match cy, a2 with | 0, 0 => 0 | 1, 1 => M | _, _ => c6
  let mj := if a2 == 0 then a4 &&& a3 else a4 ||| a3
  let chi := (e8 &&& e7) ||| (ne8 &&& e6)
  let diff := (mj ^^^ chi) ^^^ (if bw == 1 then M else 0)
  let ok := ms &&& (M ^^^ (diff ^^^ fi))
  let bwo := if bw == 0 then (M ^^^ mj) &&& chi else (M ^^^ mj) ||| chi
  let ncyo := M ^^^ cyo; let nbwo := M ^^^ bwo
  (acc.1 ||| ((ok &&& ncyo) &&& nbwo),
   acc.2.1 ||| ((ok &&& ncyo) &&& bwo),
   acc.2.2.1 ||| ((ok &&& cyo) &&& nbwo),
   acc.2.2.2 ||| ((ok &&& cyo) &&& bwo))

private def bsStep (M a4 a3 c6 e8 e7 fi : Nat) (m : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let r0 := bsStepOne M a4 a3 c6 e8 e7 fi m.1 0 0 0 (0, 0, 0, 0)
  let r1 := bsStepOne M a4 a3 c6 e8 e7 fi m.1 0 0 1 r0
  let r2 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.1 0 1 0 r1
  let r3 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.1 0 1 1 r2
  let r4 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.2.1 1 0 0 r3
  let r5 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.2.1 1 0 1 r4
  let r6 := bsStepOne M a4 a3 c6 e8 e7 fi m.2.2.2 1 1 0 r5
  bsStepOne M a4 a3 c6 e8 e7 fi m.2.2.2 1 1 1 r6

private def bsRun (M i0 : Nat) (a4s a3s c6s e8s e7s : List Nat) (f : Nat) (m : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  match a4s, a3s, c6s, e8s, e7s with
  | a4 :: r4, a3 :: r3, c6 :: rc, e8 :: r8, e7 :: r7 =>
    let fi := if (f >>> i0) % 2 == 1 then M else 0
    bsRun M (i0 + 1) r4 r3 rc r8 r7 f (bsStep M a4 a3 c6 e8 e7 fi m)
  | _, _, _, _, _ => m

private theorem bsRun_step (M i0 a4 a3 c6 e8 e7 : Nat) (r4 r3 rc r8 r7 : List Nat) (f : Nat) (m m' : Nat × Nat × Nat × Nat)
    (h : bsStep M a4 a3 c6 e8 e7 (if (f >>> i0) % 2 == 1 then M else 0) m = m') :
    bsRun M i0 (a4 :: r4) (a3 :: r3) (c6 :: rc) (e8 :: r8) (e7 :: r7) f m =
    bsRun M (i0 + 1) r4 r3 rc r8 r7 f m' := by rw [bsRun, h]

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

private theorem bool_step_one_eq (a4 a3 c6 e8 e7 fi ms cy bw a2 : Bool) (acc : Mask4) :
    let cyN := bNat cy; let bwN := bNat bw; let a2N := bNat a2
    let e6 := if (cyN + a2N) % 2 == 0 then c6 else !c6
    let cyo := match cyN, a2N with | 0, 0 => false | 1, 1 => true | _, _ => c6
    let mj := if a2N == 0 then a4 && a3 else a4 || a3
    let chi := (e8 && e7) || ((!e8) && e6)
    let diff := (mj ^^ chi) ^^ bw
    let ok := ms && !(diff ^^ fi)
    let bwo := if bwN == 0 then (!mj) && chi else (!mj) || chi
    (acc.1 || (ok && !cyo && !bwo),
     acc.2.1 || (ok && !cyo && bwo),
     acc.2.2.1 || (ok && cyo && !bwo),
     acc.2.2.2 || (ok && cyo && bwo)) =
    if !ms then acc
    else
      let t := nfaStepBit (bNat a4) (bNat a3) (bNat c6) (bNat e8) (bNat e7) (bNat fi) (cyN * 2 + bwN) a2N
      if t < 4 then m4Set acc t else acc := by
  rcases bool_trans_eq a4 a3 c6 e8 e7 fi cy bw a2 with ⟨e0, e1, e2, e3⟩
  cases ms
  · simp
  · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [e0, e1, e2, e3]
    generalize nfaStepBit (bNat a4) (bNat a3) (bNat c6) (bNat e8) (bNat e7) (bNat fi) (bNat cy * 2 + bNat bw) (bNat a2) = t
    cases t with
    | zero => simp [m4Set]
    | succ t => cases t with
      | zero => simp [m4Set]
      | succ t => cases t with
        | zero => simp [m4Set]
        | succ t => cases t with
          | zero => simp [m4Set]
          | succ t => simp [show ¬(t + 1 + 1 + 1 + 1 < 4) by omega]

private theorem bsStepOne_testBit (M a4 a3 c6 e8 e7 fi ms : Nat) (cy bw a2 : Bool)
    (acc : Nat × Nat × Nat × Nat) (j : Nat) (hM : M.testBit j = true) :
    let r := bsStepOne M a4 a3 c6 e8 e7 fi ms (bNat cy) (bNat bw) (bNat a2) acc
    (r.1.testBit j, r.2.1.testBit j, r.2.2.1.testBit j, r.2.2.2.testBit j) =
    if !ms.testBit j then (acc.1.testBit j, acc.2.1.testBit j, acc.2.2.1.testBit j, acc.2.2.2.testBit j)
    else
      let t := nfaStepBit (bNat (a4.testBit j)) (bNat (a3.testBit j)) (bNat (c6.testBit j))
                 (bNat (e8.testBit j)) (bNat (e7.testBit j)) (bNat (fi.testBit j)) (bNat cy * 2 + bNat bw) (bNat a2)
      if t < 4 then m4Set (acc.1.testBit j, acc.2.1.testBit j, acc.2.2.1.testBit j, acc.2.2.2.testBit j) t
      else (acc.1.testBit j, acc.2.1.testBit j, acc.2.2.1.testBit j, acc.2.2.2.testBit j) := by
  have hb := bool_step_one_eq (a4.testBit j) (a3.testBit j) (c6.testBit j) (e8.testBit j) (e7.testBit j) (fi.testBit j) (ms.testBit j) cy bw a2 (acc.1.testBit j, acc.2.1.testBit j, acc.2.2.1.testBit j, acc.2.2.2.testBit j)
  cases cy <;> cases bw <;> cases a2 <;>
    simpa [bsStepOne, bNat, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hM] using hb

private def m4OfNat4 (m : Nat × Nat × Nat × Nat) (j : Nat) : Mask4 :=
  (m.1.testBit j, m.2.1.testBit j, m.2.2.1.testBit j, m.2.2.2.testBit j)

private theorem m4Set_eq_ite (m : Mask4) (t : Nat) : (if t < 4 then m4Set m t else m) = m4Set m t := by
  split
  · rfl
  · rename_i h; match t, h with | 0, h => omega | 1, h => omega | 2, h => omega | 3, h => omega | _ + 4, _ => rfl

private theorem bsStepOne_m4 (M a4 a3 c6 e8 e7 fi ms : Nat) (cy bw a2 : Bool)
    (acc : Nat × Nat × Nat × Nat) (j : Nat) (hM : M.testBit j = true) :
    m4OfNat4 (bsStepOne M a4 a3 c6 e8 e7 fi ms (bNat cy) (bNat bw) (bNat a2) acc) j =
    if ms.testBit j then
      m4Set (m4OfNat4 acc j)
        (nfaStepBit (bNat (a4.testBit j)) (bNat (a3.testBit j)) (bNat (c6.testBit j))
          (bNat (e8.testBit j)) (bNat (e7.testBit j)) (bNat (fi.testBit j))
          (bNat cy * 2 + bNat bw) (bNat a2))
    else m4OfNat4 acc j := by
  have h := bsStepOne_testBit M a4 a3 c6 e8 e7 fi ms cy bw a2 acc j hM
  dsimp only at h
  unfold m4OfNat4
  rw [h]
  cases ms.testBit j
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, m4Set_eq_ite]

private theorem bsStep_testBit (M a4 a3 c6 e8 e7 fi : Nat) (m : Nat × Nat × Nat × Nat) (j : Nat)
    (hM : M.testBit j = true) :
    m4OfNat4 (bsStep M a4 a3 c6 e8 e7 fi m) j =
    nfaStepMask4 (bNat (a4.testBit j)) (bNat (a3.testBit j)) (bNat (c6.testBit j))
      (bNat (e8.testBit j)) (bNat (e7.testBit j)) (bNat (fi.testBit j)) (m4OfNat4 m j) := by
  unfold bsStep nfaStepMask4
  rw [show (1:Nat) = bNat true from rfl, show (0:Nat) = bNat false from rfl]
  repeat rw [bsStepOne_m4 M a4 a3 c6 e8 e7 fi _ _ _ _ _ j hM]
  rw [show bNat true = 1 from rfl, show bNat false = 0 from rfl]
  have hzero : m4OfNat4 (0, 0, 0, 0) j = m4Empty := by
    simp only [m4OfNat4, m4Empty, Nat.zero_testBit]
  rw [hzero]
  cases h0 : m.1.testBit j <;> cases h1 : m.2.1.testBit j <;>
  cases h2 : m.2.2.1.testBit j <;> cases h3 : m.2.2.2.testBit j <;>
    simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, m4OfNat4, m4Get, m4Empty]

private theorem bsRun_testBit (M nb i0 a4 a3 c6 e8 e7 f : Nat)
    (a4s a3s c6s e8s e7s : List Nat) (m : Nat × Nat × Nat × Nat) (j : Nat)
    (hM : M.testBit j = true)
    (hlen : a4s.length = nb ∧ a3s.length = nb ∧ c6s.length = nb ∧ e8s.length = nb ∧ e7s.length = nb)
    (hpl : ∀ k, k < nb →
      bNat ((a4s.getD k 0).testBit j) = bitOf a4 (i0 + k) ∧
      bNat ((a3s.getD k 0).testBit j) = bitOf a3 (i0 + k) ∧
      bNat ((c6s.getD k 0).testBit j) = bitOf c6 (i0 + k) ∧
      bNat ((e8s.getD k 0).testBit j) = bitOf e8 (i0 + k) ∧
      bNat ((e7s.getD k 0).testBit j) = bitOf e7 (i0 + k)) :
    m4OfNat4 (bsRun M i0 a4s a3s c6s e8s e7s f m) j =
    nfaRunBits nb i0 a4 a3 c6 e8 e7 f (m4OfNat4 m j) := by
  induction nb generalizing i0 a4s a3s c6s e8s e7s m with
  | zero =>
    rcases hlen with ⟨h1, h2, h3, h4, h5⟩
    cases a4s <;> cases a3s <;> cases c6s <;> cases e8s <;> cases e7s <;> simp_all [bsRun, nfaRunBits]
  | succ k ih =>
    rcases hlen with ⟨h1, h2, h3, h4, h5⟩
    cases a4s with | nil => simp at h1 | cons x4 r4 =>
    cases a3s with | nil => simp at h2 | cons x3 r3 =>
    cases c6s with | nil => simp at h3 | cons xc rc =>
    cases e8s with | nil => simp at h4 | cons x8 r8 =>
    cases e7s with | nil => simp at h5 | cons x7 r7 =>
    have hp0 := hpl 0 (by omega)
    simp only [List.getD_cons_zero, Nat.add_zero] at hp0
    have hfi : bNat ((if (f >>> i0) % 2 == 1 then M else 0).testBit j) = bitOf f i0 := by
      have hf : (f >>> i0) % 2 = bitOf f i0 := by rw [Nat.shiftRight_eq_div_pow]; rfl
      rw [hf]
      have hlt : bitOf f i0 = 0 ∨ bitOf f i0 = 1 := by unfold bitOf; omega
      rcases hlt with h | h <;> simp [h, bNat, hM]
    simp only [bsRun, nfaRunBits]
    have hstep := bsStep_testBit M x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) m j hM
    have hih := ih (i0 + 1) r4 r3 rc r8 r7 (bsStep M x4 x3 xc x8 x7 (if (f >>> i0) % 2 == 1 then M else 0) m)
          ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5⟩
          (fun idx hidx => by have hp := hpl (idx + 1) (by omega); simp only [List.getD_cons_succ] at hp; rw [show i0 + 1 + idx = i0 + (idx + 1) from by omega]; exact hp)
    rw [hih]
    rw [hstep, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2, hfi]
    cases hne : m4NonEmpty (m4OfNat4 m j)
    · have hem : m4OfNat4 m j = m4Empty := by
        cases hm : m4OfNat4 m j with | mk a b => cases b with | mk b c => cases c with | mk c d => simp [hm, m4NonEmpty] at hne; simp [m4Empty, hne]
      rw [hem]
      have hzs : ∀ a4i a3i c6i e8i e7i fi, nfaStepMask4 a4i a3i c6i e8i e7i fi m4Empty = m4Empty := fun _ _ _ _ _ _ => by simp [nfaStepMask4, m4Get, m4Empty]
      have hzr : ∀ n i0' m', m' = m4Empty → nfaRunBits n i0' a4 a3 c6 e8 e7 f m' = m4Empty := fun n => by
        induction n with | zero => intro _ _ hm; exact hm | succ n ih' => intro i0' m' hm; simp [nfaRunBits, hm, m4NonEmpty, m4Empty]
      rw [hzs, hzr _ _ _ rfl]; rfl
    · rfl

-- Log-depth lane mask & lane-1 initializer for packed GMP-Nat counting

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

private def M128 : Nat := 0xffffffffffffffffffffffffffffffff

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

private def w2all_0_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff]

private def w2all_0_a3 : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x66666666666666666666666666666666, 0x11111111111111111111111111111111, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xffffffffffffffffffffffffffffffff, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff0000, 0xffffffffffff0000000000000000ffff]

private def w2all_0_c6 : List Nat := [0x55555555555555555555555555555555, 0x66666666666666666666666666666666, 0x88888888888888888888888888888888, 0xffffffffffffffffffffffffffffffff, 0x0, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffffffff00000000ffffffff0000, 0xffffffffffffffff000000000000]

private def w2all_0_e8 : List Nat := [0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff]

private def w2all_0_e7 : List Nat := [0x55555555555555555555555555555555, 0x33333333333333333333333333333333, 0x0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xffffffffffffffffffffffffffffffff, 0xff00ff00ff00ff00ff00ff00ff00ff, 0x0, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff0000, 0xffffffffffffffff0000]

private def w2all_1_a4 : List Nat := [0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff]

private def w2all_1_a3 : List Nat := [0x55555555555555555555555555555555, 0x33333333333333333333333333333333, 0x0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xffffffffffffffffffffffffffffffff, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff0000, 0xffffffffffff0000000000000000ffff]

private def w2all_1_c6 : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x33333333333333333333333333333333, 0xcccccccccccccccccccccccccccccccc, 0xffffffffffffffffffffffffffffffff, 0x0, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffffffff00000000ffffffff0000, 0xffffffffffffffff000000000000]

private def w2all_1_e8 : List Nat := [0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0x0, 0xffffffffffffffffffffffffffffffff, 0x0, 0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff]

private def w2all_1_e7 : List Nat := [0x55555555555555555555555555555555, 0x33333333333333333333333333333333, 0x0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xffffffffffffffffffffffffffffffff, 0xff00ff00ff00ff00ff00ff00ff00ff, 0x0, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff0000, 0xffffffffffffffff0000]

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

private theorem M128_bit (j : Nat) (hj : j < 128) : M128.testBit j = true := by
  rw [show M128 = 2^128 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hj]

def nfaChunk0 (F w0 : Nat) : Mask4 :=
  let (a3_0, e7_0, c6_0, _) := chunk0Triple w0
  nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0

def nfaChunk2_8 (F w2 ba22 : Nat) (m : Mask4) : Bool :=
  let (a3_2, e7_2, c6_2) := chunk2Triple w2 ba22
  m4NonEmpty (nfaRunBits 8 0 0x358 a3_2 c6_2 0x34a e7_2 (F / 2^22) m)

def nfaChunk2Full32Ok (F w2 ba22 : Nat) (m : Mask4) : Bool :=
  let (a3_2, e7_2, c6_2) := chunk2Triple w2 ba22
  let m30 := nfaRunBits 8 0 0x358 a3_2 c6_2 0x34a e7_2 (F / 2^22) m
  if !m4NonEmpty m30 then false
  else
    let a4_30 := bitOf 0x358 8; let a4_31 := bitOf 0x358 9
    let a3_30 := bitOf a3_2 8;  let a3_31 := bitOf a3_2 9
    let c6_30 := bitOf c6_2 8;  let c6_31 := bitOf c6_2 9
    let e8_30 := bitOf 0x34a 8; let e8_31 := bitOf 0x34a 9
    let e7_30 := bitOf e7_2 8;  let e7_31 := bitOf e7_2 9
    let check (b30 b31 : Nat) : Bool :=
      let step30 := nfaStepMask4 a4_30 a3_30 c6_30 e8_30 e7_30 b30 m30
      [0, 1, 2, 3].any fun s31 =>
        m4Get step30 s31 &&
        [0, 1].any fun a2_31 =>
          let cy := s31 / 2
          let e6_31 := (a2_31 + c6_31 + cy) % 2
          let s32 := nfaStepBit a4_31 a3_31 c6_31 e8_31 e7_31 b31 s31 a2_31
          (s32 < 4) && (e6_31 == e7_31)
    check 0 1 || check 1 0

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

def buildHiMask32 (F ba22 : Nat) (ws : List Nat) (s : Nat) : Nat :=
  let m0 := m4Single s
  ws.foldl (fun acc w2 => acc * 2 + (if nfaChunk2_8 F w2 ba22 m0 then 1 else 0)) 0

def hi4For (F ba22 : Nat) (ws : List Nat) : Nat × Nat × Nat × Nat :=
  (buildHiMask32 F ba22 ws 0,
   buildHiMask32 F ba22 ws 1,
   buildHiMask32 F ba22 ws 2,
   buildHiMask32 F ba22 ws 3)

def applyHi4 (m : Mask4) (h : Nat × Nat × Nat × Nat) : Nat :=
  let a0 := if m.1 then h.1 else 0
  let a1 := if m.2.1 then h.2.1 else 0
  let a2 := if m.2.2.1 then h.2.2.1 else 0
  let a3 := if m.2.2.2 then h.2.2.2 else 0
  orNat 32 (orNat 32 a0 a1) (orNat 32 a2 a3)

structure TwinData where
  f     : Nat
  c0    : List (Nat × Mask4 × Nat)
  hi000 : Nat × Nat × Nat × Nat
  hi001 : Nat × Nat × Nat × Nat
  hi010 : Nat × Nat × Nat × Nat
  hi011 : Nat × Nat × Nat × Nat
  hi100 : Nat × Nat × Nat × Nat
  hi101 : Nat × Nat × Nat × Nat
  hi110 : Nat × Nat × Nat × Nat
  hi111 : Nat × Nat × Nat × Nat

def mkC0 (F w0 : Nat) : Nat × Mask4 × Nat :=
  let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0
  (w0, nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0, br0)

def mkTwinData (F : Nat) : TwinData :=
  { f     := F
    c0    := w0List.map (mkC0 F)
    hi000 := hi4For F 0 w2B00
    hi001 := hi4For F 0 w2B01
    hi010 := hi4For F 0 w2B10
    hi011 := hi4For F 0 w2B11
    hi100 := hi4For F 1 w2B00
    hi101 := hi4For F 1 w2B01
    hi110 := hi4For F 1 w2B10
    hi111 := hi4For F 1 w2B11 }

def tdHi (td : TwinData) (ba22 b22 b25 : Nat) : Nat × Nat × Nat × Nat :=
  match ba22, b22, b25 with
  | 0, 0, 0 => td.hi000
  | 0, 0, _ => td.hi001
  | 0, _, 0 => td.hi010
  | 0, _, _ => td.hi011
  | _, 0, 0 => td.hi100
  | _, 0, _ => td.hi101
  | _, _, 0 => td.hi110
  | _, _, _ => td.hi111

def step1 (td : TwinData) (w1 br0 : Nat) (m12 : Mask4) : Mask4 :=
  if !m4NonEmpty m12 then m4Empty
  else
    let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 br0
    nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (td.f / 2^12) m12

private def coverLoop (tds : List TwinData) (w1 ba22 b19 : Nat) :
    Nat → List (List (Nat × Mask4 × Nat)) → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, _, acc => acc
  | n + 1, lists, acc =>
    let heads := lists.filterMap (fun l => l.head?)
    let tails := lists.map (fun l => l.tail)
    let w0 := match heads.head? with | some h => h.1 | none => 0
    let b1 := bitOf w0 1; let b10 := bitOf w0 10
    let pairs := List.zip tds heads
    let (k00, k01, k10, k11) := pairs.foldl (fun (a00, a01, a10, a11) (td, (_, m12, br0)) =>
      let m22 := step1 td w1 br0 m12
      if !m4NonEmpty m22 then (a00, a01, a10, a11)
      else
        (orNat 32 a00 (applyHi4 m22 (tdHi td ba22 0 0)),
         orNat 32 a01 (applyHi4 m22 (tdHi td ba22 0 1)),
         orNat 32 a10 (applyHi4 m22 (tdHi td ba22 1 0)),
         orNat 32 a11 (applyHi4 m22 (tdHi td ba22 1 1)))) (0, 0, 0, 0)
    let c00 := popcountNat 32 k00; let c01 := popcountNat 32 k01; let c10 := popcountNat 32 k10; let c11 := popcountNat 32 k11
    let p0 := (b1 + b19) % 2; let p1 := (b1 + b19 + 1) % 2
    let addCls (t c z : Nat) (cnt b25 p : Nat) : Nat × Nat × Nat :=
      if b10 == b25 then (t, c, z + cnt) else if p == 1 then (t + cnt, c, z) else (t, c + cnt, z)
    let (t1, c1, z1) := addCls acc.1 acc.2.1 acc.2.2 c00 0 p0
    let (t2, c2, z2) := addCls t1 c1 z1 c01 1 p0
    let (t3, c3, z3) := addCls t2 c2 z2 c10 0 p1
    let (t4, c4, z4) := addCls t3 c3 z3 c11 1 p1
    coverLoop tds w1 ba22 b19 n tails (t4, c4, z4)

def coverStatsOfTwins (tds : List TwinData) : Nat × Nat × Nat :=
  let evalW1 (w1 : Nat) : Nat × Nat × Nat :=
    coverLoop tds w1 (if 0x281 < w1 then 1 else 0) (bitOf w1 7) 64 (tds.map (·.c0)) (0, 0, 0)
  let s0 := evalW1 0xc4
  let s1 := evalW1 0x144
  let s2 := evalW1 0x2c4
  let s3 := evalW1 0x344
  (s0.1 + s1.1 + s2.1 + s3.1,
   s0.2.1 + s1.2.1 + s2.2.1 + s3.2.1,
   s0.2.2 + s1.2.2 + s2.2.2 + s3.2.2)

def tw3Distinct : List Nat := [0x359db3a9, 0x35ddb3a9, 0x361db3a9]

def twinExtra22 : List Nat :=
  [0x361e3147, 0x361e313b, 0x361e3131, 0x251dabb9, 0x33de31a7, 0x341e29a7,
   0x345e31ab, 0x271db1a5, 0x34ddb1a5, 0x131e31ab, 0x265dada5, 0x24ddad9b,
   0x26ddb1a9, 0x34ddb1a8, 0x24ddada9, 0x341e31a7, 0x24ddada8, 0x2a1dacc1,
   0x311e3339, 0x341e2aab, 0x35f5b3bd, 0x345e31a1]

def set7Twins  : List Nat := tw3Distinct ++ twinExtra22.take 1

def set8Twins  : List Nat := tw3Distinct ++ twinExtra22.take 2

def set12Twins : List Nat := tw3Distinct ++ twinExtra22.take 6

def set24Twins : List Nat := tw3Distinct ++ twinExtra22.take 18

def set28Twins : List Nat := tw3Distinct ++ twinExtra22

def top12Twins : List Nat :=
  [0x361e33a9, 0x361db3a9, 0x361e3399, 0x351e33a9, 0x361db399, 0x351db3a9,
   0x361e31a9, 0x361db1a9, 0x361e33a7, 0x361db3a7, 0x35de33a9, 0x359e33a9]

private theorem bitOf_mod_pow (f nb j : Nat) (hj : j < nb) : bitOf (f % 2^nb) j = bitOf f j := by
  have htb : (f % 2^nb).testBit j = f.testBit j := by simp [Nat.testBit_mod_two_pow, hj]
  rw [testBit_eq_bitOf_one, testBit_eq_bitOf_one] at htb
  have h1 : bitOf f j = 0 ∨ bitOf f j = 1 := by unfold bitOf; omega
  have h2 : bitOf (f % 2^nb) j = 0 ∨ bitOf (f % 2^nb) j = 1 := by unfold bitOf; omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

private theorem nfaRunBits_congr_fib (nb i0 a4 a3 c6 e8 e7 f1 f2 : Nat) (m : Mask4)
    (h : ∀ j, i0 ≤ j → j < i0 + nb → bitOf f1 j = bitOf f2 j) :
    nfaRunBits nb i0 a4 a3 c6 e8 e7 f1 m = nfaRunBits nb i0 a4 a3 c6 e8 e7 f2 m := by
  induction nb generalizing i0 m with | zero => rfl | succ k ih =>
    simp only [nfaRunBits]; rw [h i0 (by omega) (by omega)]
    cases m4NonEmpty m <;> simp [ih (i0 + 1) _ (fun j h1 h2 => h j (by omega) (by omega))]

private theorem nfaRunBits_mod_fib (nb a4 a3 c6 e8 e7 f : Nat) (m : Mask4) :
    nfaRunBits nb 0 a4 a3 c6 e8 e7 f m = nfaRunBits nb 0 a4 a3 c6 e8 e7 (f % 2^nb) m :=
  nfaRunBits_congr_fib nb 0 a4 a3 c6 e8 e7 f (f % 2^nb) m (fun j _ hj => (bitOf_mod_pow f nb j (by omega)).symm)

private def bsMkC0 (f12 : Nat) : Nat × Nat × Nat × Nat :=
  bsRun M64 0 w0a4P w0a3P w0c6P w0e8P w0e7P f12 (M64, 0, 0, 0)

private theorem bsMkC0_bit (f j : Nat) (hj : j < 64) :
    m4OfNat4 (bsMkC0 (f % 4096)) j = (nfaChunk0 f (w0Lit.getD j 0)) := by
  unfold bsMkC0 nfaChunk0
  rw [bsRun_testBit M64 12 0 0x19a (chunk0Triple (w0Lit.getD j 0)).1 (chunk0Triple (w0Lit.getD j 0)).2.2.1 0x3b0 (chunk0Triple (w0Lit.getD j 0)).2.1 (f % 4096) w0a4P w0a3P w0c6P w0e8P w0e7P (M64, 0, 0, 0) j (M64_bit j hj) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun k hk => by simpa using w0_planes_ok j hj k hk)]
  have hinit : m4OfNat4 (M64, 0, 0, 0) j = m4Init0 := by simp [m4OfNat4, m4Init0, M64_bit j hj]
  rw [hinit, ← show (2^12:Nat) = 4096 from rfl, ← nfaRunBits_mod_fib 12]

private def c0Raw_131 : Nat × Nat × Nat × Nat := (0x8080808000000000, 0x0, 0x80808080, 0x0)

private theorem c0Raw_131_eq : bsMkC0 0x131 = c0Raw_131 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc000c000c000c000, 0x80008000800080)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc000c000c000c000, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc080c080c080c080, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x8080808080808080, 0x0, 0x8080808080808080, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x808000008080, 0x8080000080800000, 0x808000008080, 0x8080000080800000)) (h := rfl)]
  rw [bsRun_step (m' := (0x8080808080808080, 0x0, 0x8080808080808080, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x8080808000000000, 0x0, 0x8080808080808080, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x8080808000000000, 0x0, 0x80808080, 0x0)) (h := rfl)]
  rfl

private def c0Raw_13b : Nat × Nat × Nat × Nat := (0x707070700000000, 0x0, 0x7070707, 0x0)

private theorem c0Raw_13b_eq : bsMkC0 0x13b = c0Raw_13b := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x6767676767676767, 0x2626262626262626, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x606060606060606, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x600060006000600, 0x7000700070007)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x600060006000600, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x707070707070707, 0x0, 0x707070707070707, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x70700000707, 0x707000007070000, 0x70700000707, 0x707000007070000)) (h := rfl)]
  rw [bsRun_step (m' := (0x707070707070707, 0x0, 0x707070707070707, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x707070700000000, 0x0, 0x707070707070707, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x707070700000000, 0x0, 0x7070707, 0x0)) (h := rfl)]
  rfl

private def c0Raw_147 : Nat × Nat × Nat × Nat := (0x7171717100000000, 0x0, 0x71717171, 0x0)

private theorem c0Raw_147_eq : bsMkC0 0x147 = c0Raw_147 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x0, 0x101010101010101)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x7100710071007100, 0x0, 0x71007100710071, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x7171717171717171, 0x0, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x7171717171717171, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x717100007171, 0x7171000071710000, 0x717100007171, 0x7171000071710000)) (h := rfl)]
  rw [bsRun_step (m' := (0x7171717171717171, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x7171717100000000, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x7171717100000000, 0x0, 0x71717171, 0x0)) (h := rfl)]
  rfl

private def c0Raw_1a1 : Nat × Nat × Nat × Nat := (0xc0c000000000, 0x0, 0xc0c0c0c0, 0x0)

private theorem c0Raw_1a1_eq : bsMkC0 0x1a1 = c0Raw_1a1 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xc000c000c000c000, 0x0, 0xc000c000c000c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xc0c00000c0c0, 0x0, 0xc0c00000c0c0, 0xc0c00000c0c00000)) (h := rfl)]
  rw [bsRun_step (m' := (0xc0c00000c0c0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xc0c000000000, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xc0c000000000, 0x0, 0xc0c0c0c0, 0x0)) (h := rfl)]
  rfl

private def c0Raw_1a5 : Nat × Nat × Nat × Nat := (0xe0e000000000, 0x0, 0xe0e0e0e0, 0x0)

private theorem c0Raw_1a5_eq : bsMkC0 0x1a5 = c0Raw_1a5 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xe2e2e2e2e2e2e2e2, 0x202020202020202, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0e0e0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xe000e000e000e000, 0x0, 0xe000e000e000e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xe0e00000e0e0, 0x0, 0xe0e00000e0e0, 0xe0e00000e0e00000)) (h := rfl)]
  rw [bsRun_step (m' := (0xe0e00000e0e0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xe0e000000000, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xe0e000000000, 0x0, 0xe0e0e0e0, 0x0)) (h := rfl)]
  rfl

private def c0Raw_1a7 : Nat × Nat × Nat × Nat := (0x717100000000, 0x0, 0x71717171, 0x0)

private theorem c0Raw_1a7_eq : bsMkC0 0x1a7 = c0Raw_1a7 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x0, 0x101010101010101)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x7100710071007100, 0x0, 0x71007100710071, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x717100007171, 0x7171000071710000)) (h := rfl)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x717100000000, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x717100000000, 0x0, 0x71717171, 0x0)) (h := rfl)]
  rfl

private def c0Raw_1a8 : Nat × Nat × Nat × Nat := (0x515100000000, 0x0, 0x51515151, 0x0)

private theorem c0Raw_1a8_eq : bsMkC0 0x1a8 = c0Raw_1a8 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x5555555555555555, 0x0, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x5555555555555555, 0x0, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x5050505050505050, 0x0, 0x101010101010101, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x5050505050505050, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x5100510051005100, 0x0, 0x51005100510051, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x515100005151, 0x0, 0x515100005151, 0x5151000051510000)) (h := rfl)]
  rw [bsRun_step (m' := (0x515100005151, 0x0, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x515100000000, 0x0, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x515100000000, 0x0, 0x51515151, 0x0)) (h := rfl)]
  rfl

private def c0Raw_1a9 : Nat × Nat × Nat × Nat := (0x2c2c00000000, 0x0, 0x2c2c2c2c, 0x0)

private theorem c0Raw_1a9_eq : bsMkC0 0x1a9 = c0Raw_1a9 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c002c002c002c00, 0x0, 0x2c002c002c002c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00000000, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00000000, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
  rfl

private def c0Raw_1ab : Nat × Nat × Nat × Nat := (0x70600000000, 0x0, 0x7060706, 0x0)

private theorem c0Raw_1ab_eq : bsMkC0 0x1ab = c0Raw_1ab := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x6767676767676767, 0x2626262626262626, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x606060606060606, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x700070007000700, 0x0, 0x6000600060006, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x70600000706, 0x0, 0x70600000706, 0x706000007060000)) (h := rfl)]
  rw [bsRun_step (m' := (0x70600000706, 0x0, 0x706070607060706, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x70600000000, 0x0, 0x706070607060706, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x70600000000, 0x0, 0x7060706, 0x0)) (h := rfl)]
  rfl

private def c0Raw_339 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)

private theorem c0Raw_339_eq : bsMkC0 0x339 = c0Raw_339 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x2c002c002c002c)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x2c2c00002c2c0000, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
  rfl

private def c0Raw_399 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)

private theorem c0Raw_399_eq : bsMkC0 0x399 = c0Raw_399 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x2c002c002c002c)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c002c002c002c, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
  rfl

private def c0Raw_3a7 : Nat × Nat × Nat × Nat := (0x0, 0x71717171, 0x71717171, 0x0)

private theorem c0Raw_3a7_eq : bsMkC0 0x3a7 = c0Raw_3a7 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x0, 0x101010101010101)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x7100710071007100, 0x0, 0x71007100710071, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x717100007171, 0x7171000071710000)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x71717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
  rfl

private def c0Raw_3a9 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)

private theorem c0Raw_3a9_eq : bsMkC0 0x3a9 = c0Raw_3a9 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c002c002c002c00, 0x0, 0x2c002c002c002c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
  rfl

private def c0Raw_3bd : Nat × Nat × Nat × Nat := (0x0, 0x2020202, 0x2020202, 0x0)

private theorem c0Raw_3bd_eq : bsMkC0 0x3bd = c0Raw_3bd := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xe2e2e2e2e2e2e2e2, 0x202020202020202, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x202020202020202, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x200020002000200, 0x2000200020002)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x200020002000200, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x202020202020202, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x202020202020202, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x20200000202, 0x0, 0x20200000202, 0x202000002020000)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x202020202020202, 0x2020202, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
  rfl

private def c0Raw_9a7 : Nat × Nat × Nat × Nat := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)

private theorem c0Raw_9a7_eq : bsMkC0 0x9a7 = c0Raw_9a7 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x0, 0x101010101010101)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7070707070707070, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x7100710071007100, 0x0, 0x71007100710071, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x717100007171, 0x7171000071710000)) (h := rfl)]
  rw [bsRun_step (m' := (0x717100007171, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x717100000000, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
  rfl

private def c0Raw_aab : Nat × Nat × Nat × Nat := (0x0, 0x706000000000000, 0x706000000000000, 0x0)

private theorem c0Raw_aab_eq : bsMkC0 0xaab = c0Raw_aab := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x6767676767676767, 0x2626262626262626, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x606060606060606, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x700070007000700, 0x0, 0x6000600060006, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706070607060706, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706000007060000, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706000007060000, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x706000007060000, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
  rfl

private def c0Raw_bb9 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c00000000, 0x0, 0x0)

private theorem c0Raw_bb9_eq : bsMkC0 0xbb9 = c0Raw_bb9 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x2c002c002c002c)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c002c002c002c00, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x0)) (h := rfl)]
  rfl

private def c0Raw_cc1 : Nat × Nat × Nat × Nat := (0x0, 0xc0c0000000000000, 0x0, 0x0)

private theorem c0Raw_cc1_eq : bsMkC0 0xcc1 = c0Raw_cc1 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xc000c000c000c000, 0x0, 0xc000c000c000c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xc0c0c0c0c0c0c0c0, 0x0, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0c0c0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0c0c0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xc0c00000c0c00000, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xc0c00000c0c00000, 0x0, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xc0c00000c0c00000, 0xc0c00000, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0x0, 0x0)) (h := rfl)]
  rfl

private def c0Raw_d9b : Nat × Nat × Nat × Nat := (0x0, 0x707070700000000, 0x0, 0x0)

private theorem c0Raw_d9b_eq : bsMkC0 0xd9b = c0Raw_d9b := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x7777777777777777, 0x2222222222222222, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x6767676767676767, 0x2626262626262626, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x606060606060606, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x600060006000600, 0x7000700070007)) (h := rfl)]
  rw [bsRun_step (m' := (0x7000700070007, 0x0, 0x707070707070707, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x707070707070707, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x707070707070707, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x70700000707, 0x0, 0x70700000707, 0x707000007070000)) (h := rfl)]
  rw [bsRun_step (m' := (0x70700000707, 0x0, 0x707070707070707, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070700000707, 0x707, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x0, 0x0)) (h := rfl)]
  rfl

private def c0Raw_da5 : Nat × Nat × Nat × Nat := (0x0, 0xe0e0e0e000000000, 0x0, 0x0)

private theorem c0Raw_da5_eq : bsMkC0 0xda5 = c0Raw_da5 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xe2e2e2e2e2e2e2e2, 0x202020202020202, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0e0e0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xe000e000e000e000, 0x0, 0xe000e000e000e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0xe0e00000e0e0, 0x0, 0xe0e00000e0e0, 0xe0e00000e0e00000)) (h := rfl)]
  rw [bsRun_step (m' := (0xe0e00000e0e0, 0x0, 0xe0e0e0e0e0e0e0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xe0e0e0e00000e0e0, 0xe0e0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0x0, 0x0)) (h := rfl)]
  rfl

private def c0Raw_da8 : Nat × Nat × Nat × Nat := (0x0, 0x5151515100000000, 0x0, 0x0)

private theorem c0Raw_da8_eq : bsMkC0 0xda8 = c0Raw_da8 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x5555555555555555, 0x0, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x5555555555555555, 0x0, 0x0, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x5050505050505050, 0x0, 0x101010101010101, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x5050505050505050, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x5100510051005100, 0x0, 0x51005100510051, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x515100005151, 0x0, 0x515100005151, 0x5151000051510000)) (h := rfl)]
  rw [bsRun_step (m' := (0x515100005151, 0x0, 0x5151515151515151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x5151515100005151, 0x5151, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x0, 0x0)) (h := rfl)]
  rfl

private def c0Raw_da9 : Nat × Nat × Nat × Nat := (0x0, 0x2c2c2c2c00000000, 0x0, 0x0)

private theorem c0Raw_da9_eq : bsMkC0 0xda9 = c0Raw_da9 := by
  unfold bsMkC0 w0a4P w0a3P w0c6P w0e8P w0e7P
  rw [bsRun_step (m' := (0x0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2222222222222222, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2020202020202020, 0x8888888888888888, 0xcccccccccccccccc, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c2c2c, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c002c002c002c00, 0x0, 0x2c002c002c002c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c00002c2c, 0x2c2c00002c2c0000)) (h := rfl)]
  rw [bsRun_step (m' := (0x2c2c00002c2c, 0x0, 0x2c2c2c2c2c2c2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00002c2c, 0x2c2c, 0x0)) (h := rfl)]
  rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x0)) (h := rfl)]
  rfl

private theorem bsHi_bit (ba22 f22 : Nat) (lst : List Nat) (a4s a3s c6s e8s e7s : List Nat)
    (s j : Nat) (hj : j < 32) (hs : s < 4)
    (hpl : ∀ k, k < 8 → let (a3, e7, c6) := chunk2Triple (lst.getD j 0) ba22;
      bNat ((a4s.getD k 0).testBit j) = bitOf 0x358 k ∧ bNat ((a3s.getD k 0).testBit j) = bitOf a3 k ∧
      bNat ((c6s.getD k 0).testBit j) = bitOf c6 k ∧ bNat ((e8s.getD k 0).testBit j) = bitOf 0x34a k ∧
      bNat ((e7s.getD k 0).testBit j) = bitOf e7 k)
    (hlen : a4s.length = 8 ∧ a3s.length = 8 ∧ c6s.length = 8 ∧ e8s.length = 8 ∧ e7s.length = 8) :
    let init := (if s == 0 then M32 else 0, if s == 1 then M32 else 0, if s == 2 then M32 else 0, if s == 3 then M32 else 0)
    let r := bsRun M32 0 a4s a3s c6s e8s e7s f22 init
    (r.1 ||| r.2.1 ||| r.2.2.1 ||| r.2.2.2).testBit j = nfaChunk2_8 (f22 * 2^22) (lst.getD j 0) ba22 (m4Single s) := by
  have h := bsRun_testBit M32 8 0 0x358 _ _ 0x34a _ f22 a4s a3s c6s e8s e7s (if s == 0 then M32 else 0, if s == 1 then M32 else 0, if s == 2 then M32 else 0, if s == 3 then M32 else 0) j (M32_bit j hj) hlen (fun k hk => by simpa using hpl k hk)
  have hinit : m4OfNat4 (if s == 0 then M32 else 0, if s == 1 then M32 else 0, if s == 2 then M32 else 0, if s == 3 then M32 else 0) j = m4Single s := by
    match s, hs with | 0, _ => simp [m4OfNat4, m4Single, m4Set, m4Empty, M32_bit j hj] | 1, _ => simp [m4OfNat4, m4Single, m4Set, m4Empty, M32_bit j hj] | 2, _ => simp [m4OfNat4, m4Single, m4Set, m4Empty, M32_bit j hj] | 3, _ => simp [m4OfNat4, m4Single, m4Set, m4Empty, M32_bit j hj]
  rw [hinit] at h
  unfold nfaChunk2_8 m4NonEmpty; simp only [Nat.mul_div_cancel _ (by omega : 0 < 2^22)]
  have hm : ∀ (m : Nat × Nat × Nat × Nat), (m.1 ||| m.2.1 ||| m.2.2.1 ||| m.2.2.2).testBit j = ((m4OfNat4 m j).1 || (m4OfNat4 m j).2.1 || (m4OfNat4 m j).2.2.1 || (m4OfNat4 m j).2.2.2) := by
    intro m; simp [m4OfNat4, Nat.testBit_or]
  rw [hm, h]; simp only [List.getD_eq_getElem?_getD]

private def rev32 (x : Nat) : Nat := (List.range' 0 32).foldl (fun acc j => acc * 2 + (if x.testBit j then 1 else 0)) 0

private theorem buildHi_eq_rev32 (ba22 f22 s : Nat) (lst : List Nat) (a4s a3s c6s e8s e7s : List Nat) (out : Nat)
    (hlst : lst.length = 32)
    (hpl : ∀ j, j < 32 → ∀ k, k < 8 → let (a3, e7, c6) := chunk2Triple (lst.getD j 0) ba22;
      bNat ((a4s.getD k 0).testBit j) = bitOf 0x358 k ∧ bNat ((a3s.getD k 0).testBit j) = bitOf a3 k ∧
      bNat ((c6s.getD k 0).testBit j) = bitOf c6 k ∧ bNat ((e8s.getD k 0).testBit j) = bitOf 0x34a k ∧
      bNat ((e7s.getD k 0).testBit j) = bitOf e7 k)
    (hlen : a4s.length = 8 ∧ a3s.length = 8 ∧ c6s.length = 8 ∧ e8s.length = 8 ∧ e7s.length = 8)
    (hs : s < 4) (mask : Nat)
    (hmask : let init := (if s == 0 then M32 else 0, if s == 1 then M32 else 0, if s == 2 then M32 else 0, if s == 3 then M32 else 0);
      let r := bsRun M32 0 a4s a3s c6s e8s e7s f22 init; (r.1 ||| r.2.1 ||| r.2.2.1 ||| r.2.2.2) = mask)
    (hout : rev32 mask = out) :
    buildHiMask32 (f22 * 2^22) ba22 lst s = out := by
  have hlst_map : lst = (List.range' 0 32).map (fun j => lst.getD j 0) := by
    apply List.ext_getElem; · simp [hlst]
    · intro i hi1 hi2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  unfold buildHiMask32; rw [hlst_map, List.foldl_map, ← hout]; unfold rev32
  have hgen : ∀ (l : List Nat) (acc : Nat), (∀ j ∈ l, j < 32) →
      l.foldl (fun a j => a * 2 + (if nfaChunk2_8 (f22 * 2^22) (lst.getD j 0) ba22 (m4Single s) then 1 else 0)) acc =
      l.foldl (fun a j => a * 2 + (if mask.testBit j then 1 else 0)) acc := by
    intro l; induction l with | nil => intro acc _; rfl | cons j js ih =>
      intro acc hl; simp only [List.foldl_cons]
      have hb := bsHi_bit ba22 f22 lst a4s a3s c6s e8s e7s s j (hl j (by simp)) hs (hpl j (hl j (by simp))) hlen
      dsimp only at hb hmask; rw [hmask] at hb; rw [hb]; exact ih _ (fun x hx => hl x (by simp [hx]))
  exact hgen (List.range' 0 32) 0 (fun x hx => by simp [List.mem_range'] at hx; omega)

private theorem hi_4c_0_00 : hi4For 0x13000000 0 w2B00 = (0x51515151, 0xf3f3f3f3, 0x51515151, 0xf3f3f3f3) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x4c 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x51515151 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x8a8a8a8a rfl rfl
  have h1 := buildHi_eq_rev32 0 0x4c 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xf3f3f3f3 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf rfl rfl
  have h2 := buildHi_eq_rev32 0 0x4c 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x51515151 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x8a8a8a8a rfl rfl
  have h3 := buildHi_eq_rev32 0 0x4c 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xf3f3f3f3 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_4c_0_01 : hi4For 0x13000000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x4c 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x4c 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x4c 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x4c 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_4c_0_10 : hi4For 0x13000000 0 w2B10 = (0xf3f3f3f3, 0x0, 0x0, 0xf3f3f3f3) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x4c 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xf3f3f3f3 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf rfl rfl
  have h1 := buildHi_eq_rev32 0 0x4c 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x4c 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x4c 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xf3f3f3f3 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_4c_0_11 : hi4For 0x13000000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x4c 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x4c 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x4c 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x4c 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_4c_1_00 : hi4For 0x13000000 1 w2B00 = (0xf3f3f3f3, 0x0, 0x0, 0xf3f3f3f3) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x4c 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xf3f3f3f3 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf rfl rfl
  have h1 := buildHi_eq_rev32 1 0x4c 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x4c 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x4c 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xf3f3f3f3 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_4c_1_01 : hi4For 0x13000000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x4c 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x4c 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x4c 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x4c 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_4c_1_10 : hi4For 0x13000000 1 w2B10 = (0xf3f3f3f3, 0xa2a2a2a2, 0xf3f3f3f3, 0xa2a2a2a2) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x4c 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xf3f3f3f3 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf rfl rfl
  have h1 := buildHi_eq_rev32 1 0x4c 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xa2a2a2a2 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x45454545 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x4c 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xf3f3f3f3 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcfcfcfcf rfl rfl
  have h3 := buildHi_eq_rev32 1 0x4c 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xa2a2a2a2 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x45454545 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_4c_1_11 : hi4For 0x13000000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x4c 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x4c 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x4c 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x4c 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_93_0_00 : hi4For 0x24c00000 0 w2B00 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x93 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0x93 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h2 := buildHi_eq_rev32 0 0x93 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0x93 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_93_0_01 : hi4For 0x24c00000 0 w2B01 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x93 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0x93 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h2 := buildHi_eq_rev32 0 0x93 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0x93 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_93_0_10 : hi4For 0x24c00000 0 w2B10 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x93 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x93 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0x93 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0x93 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_93_0_11 : hi4For 0x24c00000 0 w2B11 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x93 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x93 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0x93 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0x93 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_93_1_00 : hi4For 0x24c00000 1 w2B00 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x93 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x93 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0x93 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x93 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_93_1_01 : hi4For 0x24c00000 1 w2B01 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x93 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x93 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0x93 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x93 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_93_1_10 : hi4For 0x24c00000 1 w2B10 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x93 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0x93 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0x93 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x93 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_93_1_11 : hi4For 0x24c00000 1 w2B11 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x93 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0x93 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0x93 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x93 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_94_0_00 : hi4For 0x25000000 0 w2B00 = (0x55555555, 0xffffffff, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x94 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0x94 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0x94 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0x94 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_94_0_01 : hi4For 0x25000000 0 w2B01 = (0x55555555, 0xffffffff, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x94 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0x94 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0x94 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0x94 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_94_0_10 : hi4For 0x25000000 0 w2B10 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x94 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 0 0x94 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x94 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x94 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_94_0_11 : hi4For 0x25000000 0 w2B11 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x94 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 0 0x94 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x94 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x94 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_94_1_00 : hi4For 0x25000000 1 w2B00 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x94 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0x94 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x94 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x94 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_94_1_01 : hi4For 0x25000000 1 w2B01 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x94 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0x94 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x94 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x94 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_94_1_10 : hi4For 0x25000000 1 w2B10 = (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x94 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0x94 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x94 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x94 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_94_1_11 : hi4For 0x25000000 1 w2B11 = (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x94 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0x94 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x94 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x94 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_99_0_00 : hi4For 0x26400000 0 w2B00 = (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x99 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0x99 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0x99 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0x99 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_99_0_01 : hi4For 0x26400000 0 w2B01 = (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x99 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0x99 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0x99 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0x99 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_99_0_10 : hi4For 0x26400000 0 w2B10 = (0x0, 0xaaaaaaaa, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x99 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x99 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xaaaaaaaa rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x99 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0x99 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_99_0_11 : hi4For 0x26400000 0 w2B11 = (0x0, 0x0, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x99 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x99 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x99 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0x99 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_99_1_00 : hi4For 0x26400000 1 w2B00 = (0x0, 0xaaaaaaaa, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x99 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x99 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xaaaaaaaa rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x99 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x99 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_99_1_01 : hi4For 0x26400000 1 w2B01 = (0x0, 0x0, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x99 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x99 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x99 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x99 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_99_1_10 : hi4For 0x26400000 1 w2B10 = (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x99 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x99 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x99 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x99 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_99_1_11 : hi4For 0x26400000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x99 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x99 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x99 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x99 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9b_0_00 : hi4For 0x26c00000 0 w2B00 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x9b 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0x9b 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h2 := buildHi_eq_rev32 0 0x9b 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0x9b 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9b_0_01 : hi4For 0x26c00000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x9b 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x9b 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x9b 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x9b 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9b_0_10 : hi4For 0x26c00000 0 w2B10 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x9b 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x9b 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0x9b 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0x9b 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9b_0_11 : hi4For 0x26c00000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x9b 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x9b 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x9b 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x9b 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9b_1_00 : hi4For 0x26c00000 1 w2B00 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x9b 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x9b 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0x9b 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x9b 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9b_1_01 : hi4For 0x26c00000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x9b 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x9b 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x9b 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x9b 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9b_1_10 : hi4For 0x26c00000 1 w2B10 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x9b 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0x9b 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0x9b 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x9b 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9b_1_11 : hi4For 0x26c00000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x9b 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x9b 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x9b 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x9b 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9c_0_00 : hi4For 0x27000000 0 w2B00 = (0x55555555, 0xffffffff, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0x9c 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0x9c 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0x9c 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0x9c 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9c_0_01 : hi4For 0x27000000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0x9c 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x9c 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x9c 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x9c 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9c_0_10 : hi4For 0x27000000 0 w2B10 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0x9c 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 0 0x9c 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x9c 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x9c 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9c_0_11 : hi4For 0x27000000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0x9c 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0x9c 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0x9c 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0x9c 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9c_1_00 : hi4For 0x27000000 1 w2B00 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0x9c 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0x9c 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x9c 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x9c 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9c_1_01 : hi4For 0x27000000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0x9c 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x9c 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x9c 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x9c 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9c_1_10 : hi4For 0x27000000 1 w2B10 = (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0x9c 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0x9c 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x9c 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0x9c 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_9c_1_11 : hi4For 0x27000000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0x9c 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0x9c 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0x9c 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0x9c 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_a8_0_00 : hi4For 0x2a000000 0 w2B00 = (0x11111111, 0x11111111, 0x11111111, 0x33333333) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xa8 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xa8 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xa8 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xa8 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x33333333 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_a8_0_01 : hi4For 0x2a000000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xa8 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xa8 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xa8 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xa8 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_a8_0_10 : hi4For 0x2a000000 0 w2B10 = (0x33333333, 0x0, 0x0, 0x33333333) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xa8 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x33333333 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h1 := buildHi_eq_rev32 0 0xa8 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xa8 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xa8 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x33333333 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_a8_0_11 : hi4For 0x2a000000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xa8 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xa8 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xa8 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xa8 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_a8_1_00 : hi4For 0x2a000000 1 w2B00 = (0x33333333, 0x0, 0x0, 0x33333333) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xa8 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x33333333 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h1 := buildHi_eq_rev32 1 0xa8 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xa8 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xa8 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x33333333 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_a8_1_01 : hi4For 0x2a000000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xa8 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xa8 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xa8 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xa8 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_a8_1_10 : hi4For 0x2a000000 1 w2B10 = (0x33333333, 0x22222222, 0x33333333, 0x22222222) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xa8 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x33333333 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h1 := buildHi_eq_rev32 1 0xa8 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x22222222 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x44444444 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xa8 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x33333333 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h3 := buildHi_eq_rev32 1 0xa8 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x22222222 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x44444444 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_a8_1_11 : hi4For 0x2a000000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xa8 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xa8 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xa8 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xa8 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_c4_0_00 : hi4For 0x31000000 0 w2B00 = (0x11111111, 0x33333333, 0x11111111, 0x33333333) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xc4 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xc4 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x33333333 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h2 := buildHi_eq_rev32 0 0xc4 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x11111111 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xc4 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x33333333 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_c4_0_01 : hi4For 0x31000000 0 w2B01 = (0x11111111, 0x33333333, 0x11111111, 0x33333333) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xc4 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x11111111 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xc4 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x33333333 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h2 := buildHi_eq_rev32 0 0xc4 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x11111111 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x88888888 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xc4 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x33333333 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_c4_0_10 : hi4For 0x31000000 0 w2B10 = (0x33333333, 0x0, 0x0, 0x77777777) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xc4 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x33333333 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h1 := buildHi_eq_rev32 0 0xc4 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xc4 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xc4 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x77777777 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xeeeeeeee rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_c4_0_11 : hi4For 0x31000000 0 w2B11 = (0x33333333, 0x0, 0x0, 0x33333333) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xc4 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x33333333 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h1 := buildHi_eq_rev32 0 0xc4 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xc4 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xc4 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x33333333 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_c4_1_00 : hi4For 0x31000000 1 w2B00 = (0x33333333, 0x0, 0x0, 0x77777777) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xc4 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x33333333 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h1 := buildHi_eq_rev32 1 0xc4 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xc4 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xc4 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x77777777 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xeeeeeeee rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_c4_1_01 : hi4For 0x31000000 1 w2B01 = (0x33333333, 0x0, 0x0, 0x33333333) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xc4 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x33333333 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h1 := buildHi_eq_rev32 1 0xc4 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xc4 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xc4 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x33333333 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_c4_1_10 : hi4For 0x31000000 1 w2B10 = (0x77777777, 0x22222222, 0x77777777, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xc4 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x77777777 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xeeeeeeee rfl rfl
  have h1 := buildHi_eq_rev32 1 0xc4 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x22222222 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x44444444 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xc4 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x77777777 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xeeeeeeee rfl rfl
  have h3 := buildHi_eq_rev32 1 0xc4 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xaaaaaaaa rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_c4_1_11 : hi4For 0x31000000 1 w2B11 = (0x33333333, 0x22222222, 0x33333333, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xc4 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x33333333 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h1 := buildHi_eq_rev32 1 0xc4 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x22222222 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x44444444 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xc4 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x33333333 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xcccccccc rfl rfl
  have h3 := buildHi_eq_rev32 1 0xc4 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_cf_0_00 : hi4For 0x33c00000 0 w2B00 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xcf 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0xcf 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h2 := buildHi_eq_rev32 0 0xcf 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0xcf 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_cf_0_01 : hi4For 0x33c00000 0 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xcf 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xcf 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xcf 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xcf 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_cf_0_10 : hi4For 0x33c00000 0 w2B10 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xcf 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xcf 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0xcf 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0xcf 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_cf_0_11 : hi4For 0x33c00000 0 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xcf 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xcf 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xcf 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xcf 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_cf_1_00 : hi4For 0x33c00000 1 w2B00 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xcf 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xcf 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0xcf 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xcf 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_cf_1_01 : hi4For 0x33c00000 1 w2B01 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xcf 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xcf 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xcf 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xcf 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_cf_1_10 : hi4For 0x33c00000 1 w2B10 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xcf 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0xcf 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0xcf 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xcf 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_cf_1_11 : hi4For 0x33c00000 1 w2B11 = (0x0, 0x0, 0x0, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xcf 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xcf 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xcf 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xcf 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d0_0_00 : hi4For 0x34000000 0 w2B00 = (0x55555555, 0x55555555, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd0 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd0 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd0 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd0 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d0_0_01 : hi4For 0x34000000 0 w2B01 = (0x0, 0x0, 0x0, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd0 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd0 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd0 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd0 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xaaaaaaaa rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d0_0_10 : hi4For 0x34000000 0 w2B10 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd0 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd0 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd0 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd0 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d0_0_11 : hi4For 0x34000000 0 w2B11 = (0x0, 0x0, 0x0, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd0 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd0 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd0 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd0 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xaaaaaaaa rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d0_1_00 : hi4For 0x34000000 1 w2B00 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd0 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd0 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd0 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd0 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d0_1_01 : hi4For 0x34000000 1 w2B01 = (0x0, 0x0, 0x0, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd0 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd0 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd0 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd0 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xaaaaaaaa rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d0_1_10 : hi4For 0x34000000 1 w2B10 = (0xffffffff, 0x88888888, 0xffffffff, 0x88888888) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd0 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd0 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd0 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xffffffff rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd0 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d0_1_11 : hi4For 0x34000000 1 w2B11 = (0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd0 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd0 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd0 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd0 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d1_0_00 : hi4For 0x34400000 0 w2B00 = (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd1 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x55555555 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd1 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd1 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd1 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xffffffff rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d1_0_01 : hi4For 0x34400000 0 w2B01 = (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd1 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x0 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd1 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xaaaaaaaa rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd1 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xaaaaaaaa rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd1 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xaaaaaaaa rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d1_0_10 : hi4For 0x34400000 0 w2B10 = (0x0, 0x88888888, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd1 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd1 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x88888888 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd1 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xffffffff rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd1 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d1_0_11 : hi4For 0x34400000 0 w2B11 = (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd1 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd1 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xaaaaaaaa rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd1 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xaaaaaaaa rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd1 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d1_1_00 : hi4For 0x34400000 1 w2B00 = (0x0, 0x88888888, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd1 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd1 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x88888888 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd1 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xffffffff rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd1 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d1_1_01 : hi4For 0x34400000 1 w2B01 = (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd1 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd1 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xaaaaaaaa rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd1 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xaaaaaaaa rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd1 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d1_1_10 : hi4For 0x34400000 1 w2B10 = (0x88888888, 0x88888888, 0x88888888, 0x88888888) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd1 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd1 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd1 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd1 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d1_1_11 : hi4For 0x34400000 1 w2B11 = (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd1 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd1 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd1 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd1 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d3_0_00 : hi4For 0x34c00000 0 w2B00 = (0x44444444, 0x44444444, 0x44444444, 0x44444444) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd3 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd3 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd3 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd3 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d3_0_01 : hi4For 0x34c00000 0 w2B01 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd3 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd3 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd3 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd3 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d3_0_10 : hi4For 0x34c00000 0 w2B10 = (0x0, 0xcccccccc, 0xcccccccc, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd3 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd3 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd3 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd3 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d3_0_11 : hi4For 0x34c00000 0 w2B11 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd3 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd3 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd3 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd3 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d3_1_00 : hi4For 0x34c00000 1 w2B00 = (0x0, 0xcccccccc, 0xcccccccc, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd3 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd3 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd3 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd3 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d3_1_01 : hi4For 0x34c00000 1 w2B01 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd3 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd3 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd3 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd3 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d3_1_10 : hi4For 0x34c00000 1 w2B10 = (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd3 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd3 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd3 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd3 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d3_1_11 : hi4For 0x34c00000 1 w2B11 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd3 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd3 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd3 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd3 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d4_0_00 : hi4For 0x35000000 0 w2B00 = (0x44444444, 0xcccccccc, 0x44444444, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd4 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd4 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd4 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd4 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d4_0_01 : hi4For 0x35000000 0 w2B01 = (0x55555555, 0xffffffff, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd4 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd4 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd4 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd4 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d4_0_10 : hi4For 0x35000000 0 w2B10 = (0xcccccccc, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd4 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd4 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd4 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd4 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d4_0_11 : hi4For 0x35000000 0 w2B11 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd4 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd4 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd4 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd4 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d4_1_00 : hi4For 0x35000000 1 w2B00 = (0xcccccccc, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd4 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd4 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd4 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd4 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d4_1_01 : hi4For 0x35000000 1 w2B01 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd4 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd4 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd4 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd4 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d4_1_10 : hi4For 0x35000000 1 w2B10 = (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd4 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd4 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd4 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd4 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d4_1_11 : hi4For 0x35000000 1 w2B11 = (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd4 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd4 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd4 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd4 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d6_0_00 : hi4For 0x35800000 0 w2B00 = (0xcccccccc, 0x44444444, 0xcccccccc, 0x44444444) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd6 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd6 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd6 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd6 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d6_0_01 : hi4For 0x35800000 0 w2B01 = (0xffffffff, 0x55555555, 0xffffffff, 0x55555555) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd6 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd6 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd6 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd6 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d6_0_10 : hi4For 0x35800000 0 w2B10 = (0x88888888, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd6 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x88888888 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd6 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd6 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd6 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d6_0_11 : hi4For 0x35800000 0 w2B11 = (0xaaaaaaaa, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd6 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xaaaaaaaa rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd6 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd6 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd6 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d6_1_00 : hi4For 0x35800000 1 w2B00 = (0x88888888, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd6 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x88888888 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd6 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd6 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd6 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d6_1_01 : hi4For 0x35800000 1 w2B01 = (0xaaaaaaaa, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd6 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xaaaaaaaa rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd6 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd6 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd6 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d6_1_10 : hi4For 0x35800000 1 w2B10 = (0x88888888, 0xcccccccc, 0x88888888, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd6 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd6 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd6 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd6 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d6_1_11 : hi4For 0x35800000 1 w2B11 = (0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd6 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd6 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd6 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xaaaaaaaa rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x55555555 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd6 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d7_0_00 : hi4For 0x35c00000 0 w2B00 = (0x44444444, 0x44444444, 0x44444444, 0x44444444) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd7 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd7 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd7 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd7 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d7_0_01 : hi4For 0x35c00000 0 w2B01 = (0x55555555, 0x55555555, 0x55555555, 0x55555555) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd7 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd7 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd7 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd7 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d7_0_10 : hi4For 0x35c00000 0 w2B10 = (0x0, 0xcccccccc, 0xcccccccc, 0x0) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd7 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd7 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd7 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd7 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d7_0_11 : hi4For 0x35c00000 0 w2B11 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd7 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd7 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd7 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd7 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d7_1_00 : hi4For 0x35c00000 1 w2B00 = (0x0, 0xcccccccc, 0xcccccccc, 0x0) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd7 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd7 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd7 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd7 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d7_1_01 : hi4For 0x35c00000 1 w2B01 = (0x0, 0xffffffff, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd7 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd7 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd7 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd7 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d7_1_10 : hi4For 0x35c00000 1 w2B10 = (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd7 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd7 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd7 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd7 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d7_1_11 : hi4For 0x35c00000 1 w2B11 = (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd7 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd7 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd7 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd7 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d8_0_00 : hi4For 0x36000000 0 w2B00 = (0x44444444, 0x44444444, 0x44444444, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 0 0xd8 0 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd8 1 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd8 2 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0x44444444 rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x22222222 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd8 3 w2B00Lit w2p_0_00_a4 w2p_0_00_a3 w2p_0_00_c6 w2p_0_00_e8 w2p_0_00_e7 0xcccccccc rfl w2p_0_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d8_0_01 : hi4For 0x36000000 0 w2B01 = (0x55555555, 0x55555555, 0x55555555, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 0 0xd8 0 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd8 1 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd8 2 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0x55555555 rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xaaaaaaaa rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd8 3 w2B01Lit w2p_0_01_a4 w2p_0_01_a3 w2p_0_01_c6 w2p_0_01_e8 w2p_0_01_e7 0xffffffff rfl w2p_0_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d8_0_10 : hi4For 0x36000000 0 w2B10 = (0xcccccccc, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 0 0xd8 0 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd8 1 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd8 2 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0x0 rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd8 3 w2B10Lit w2p_0_10_a4 w2p_0_10_a3 w2p_0_10_c6 w2p_0_10_e8 w2p_0_10_e7 0xcccccccc rfl w2p_0_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d8_0_11 : hi4For 0x36000000 0 w2B11 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 0 0xd8 0 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 0 0xd8 1 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 0 0xd8 2 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0x0 rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 0 0xd8 3 w2B11Lit w2p_0_11_a4 w2p_0_11_a3 w2p_0_11_c6 w2p_0_11_e8 w2p_0_11_e7 0xffffffff rfl w2p_0_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d8_1_00 : hi4For 0x36000000 1 w2B00 = (0xcccccccc, 0x0, 0x0, 0xcccccccc) := by
  unfold hi4For; rw [w2B00_eq]
  have h0 := buildHi_eq_rev32 1 0xd8 0 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd8 1 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd8 2 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0x0 rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd8 3 w2B00Lit w2p_1_00_a4 w2p_1_00_a3 w2p_1_00_c6 w2p_1_00_e8 w2p_1_00_e7 0xcccccccc rfl w2p_1_00_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d8_1_01 : hi4For 0x36000000 1 w2B01 = (0xffffffff, 0x0, 0x0, 0xffffffff) := by
  unfold hi4For; rw [w2B01_eq]
  have h0 := buildHi_eq_rev32 1 0xd8 0 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd8 1 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd8 2 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0x0 rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd8 3 w2B01Lit w2p_1_01_a4 w2p_1_01_a3 w2p_1_01_c6 w2p_1_01_e8 w2p_1_01_e7 0xffffffff rfl w2p_1_01_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d8_1_10 : hi4For 0x36000000 1 w2B10 = (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888) := by
  unfold hi4For; rw [w2B10_eq]
  have h0 := buildHi_eq_rev32 1 0xd8 0 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd8 1 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd8 2 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0xcccccccc rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x33333333 rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd8 3 w2B10Lit w2p_1_10_a4 w2p_1_10_a3 w2p_1_10_c6 w2p_1_10_e8 w2p_1_10_e7 0x88888888 rfl w2p_1_10_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x11111111 rfl rfl
  rw [h0, h1, h2, h3]

private theorem hi_d8_1_11 : hi4For 0x36000000 1 w2B11 = (0xffffffff, 0x0, 0xffffffff, 0x0) := by
  unfold hi4For; rw [w2B11_eq]
  have h0 := buildHi_eq_rev32 1 0xd8 0 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h1 := buildHi_eq_rev32 1 0xd8 1 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  have h2 := buildHi_eq_rev32 1 0xd8 2 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0xffffffff rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0xffffffff rfl rfl
  have h3 := buildHi_eq_rev32 1 0xd8 3 w2B11Lit w2p_1_11_a4 w2p_1_11_a3 w2p_1_11_c6 w2p_1_11_e8 w2p_1_11_e7 0x0 rfl w2p_1_11_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ (by omega) 0x0 rfl rfl
  rw [h0, h1, h2, h3]

private def bsEvalTwinW1 (f w1 : Nat) (m12 : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let t0 := chunk1Triple w1 0; let t1 := chunk1Triple w1 1
  let br := 0xffffffff
  let pick (v0 v1 : Nat) : List Nat := (List.range' 0 10).map (fun i => (if (v1 >>> i) % 2 == 1 then br else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ br) else 0))
  let a4s := (List.range' 0 10).map (fun i => if (0x142 >>> i) % 2 == 1 then M64 else 0)
  let e8s := (List.range' 0 10).map (fun i => if (0x308 >>> i) % 2 == 1 then M64 else 0)
  bsRun M64 0 a4s (pick t0.1 t1.1) (pick t0.2.2.1 t1.2.2.1) e8s (pick t0.2.1 t1.2.1) (f / 2^12) m12

private theorem w0_br_ok : ∀ j, j < 64 → (0xffffffff : Nat).testBit j = ((chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1) := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => (0xffffffff : Nat).testBit j == ((chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1)) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [chunk0Triple, maj12_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  simpa using (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)

private theorem bsEvalTwinW1_bit (f w1 : Nat) (m12 : Nat × Nat × Nat × Nat) (j : Nat) (hj : j < 64) :
    m4OfNat4 (bsEvalTwinW1 f w1 m12) j =
    let (_, _, _, br0) := chunk0Triple (w0Lit.getD j 0)
    let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 br0
    nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f / 2^12) (m4OfNat4 m12 j) := by
  unfold bsEvalTwinW1
  have hbr := w0_br_ok j hj
  have hpick : ∀ v0 v1 i, i < 10 →
      bNat ((((List.range' 0 10).map (fun i => (if (v1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0))).getD i 0).testBit j) =
      bitOf (if (chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1 then v1 else v0) i := fun v0 v1 i hi => by
    have hget : ((List.range' 0 10).map (fun i => (if (v1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0))).getD i 0 =
        (if (v1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0) := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hget, Nat.testBit_or, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (v0 / 2^i) with hv0 | hv0 <;>
      rcases Nat.mod_two_eq_zero_or_one (v1 / 2^i) with hv1 | hv1 <;>
      cases hbb : ((chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1) <;>
      simp only [bitOf, bNat, hv0, hv1, Nat.testBit_xor, M64_bit j hj, hbr, hbb,
        show ((0:Nat) == 1) = false from rfl, show ((1:Nat) == 1) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
        Bool.true_xor, Bool.or_false, Bool.or_true,
        Bool.not_false, Bool.not_true]
  have hconst : ∀ c i, i < 10 →
      bNat ((((List.range' 0 10).map (fun i => if (c >>> i) % 2 == 1 then M64 else 0)).getD i 0).testBit j) = bitOf c i := fun c i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, show (List.range' 0 10)[i]? = some i from by simp [hi]]
    simp only [Option.map_some, Option.getD_some, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (c / 2^i) with h | h <;> simp [h, bNat, bitOf, M64_bit j hj]
  have hbr01 : (chunk0Triple (w0Lit.getD j 0)).2.2.2 = 0 ∨ (chunk0Triple (w0Lit.getD j 0)).2.2.2 = 1 := by
    unfold chunk0Triple; dsimp only; split <;> omega
  have hp_eq : ∀ v0 v1 k, k < 10 →
      bNat ((((List.range' 0 10).map (fun i => (if (v1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if (v0 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0))).getD k 0).testBit j) =
      bitOf (if (chunk0Triple (w0Lit.getD j 0)).2.2.2 == 1 then v1 else v0) k := hpick
  rcases hbr01 with hb0 | hb1
  · have h := bsRun_testBit M64 10 0 0x142 (chunk1Triple w1 0).1 (chunk1Triple w1 0).2.2.1 0x308 (chunk1Triple w1 0).2.1 (f / 2^12)
      ((List.range' 0 10).map (fun i => if (0x142 >>> i) % 2 == 1 then M64 else 0))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      ((List.range' 0 10).map (fun i => if (0x308 >>> i) % 2 == 1 then M64 else 0))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      m12 j (M64_bit j hj) (by simp) (fun k hk => by
        refine ⟨by rw [Nat.zero_add]; exact hconst 0x142 k hk, ?_, ?_, by rw [Nat.zero_add]; exact hconst 0x308 k hk, ?_⟩
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).1 (chunk1Triple w1 1).1 k hk; rw [hb0] at h; exact h
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).2.2.1 (chunk1Triple w1 1).2.2.1 k hk; rw [hb0] at h; exact h
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).2.1 (chunk1Triple w1 1).2.1 k hk; rw [hb0] at h; exact h)
    dsimp only; rw [hb0]; exact h
  · have h := bsRun_testBit M64 10 0 0x142 (chunk1Triple w1 1).1 (chunk1Triple w1 1).2.2.1 0x308 (chunk1Triple w1 1).2.1 (f / 2^12)
      ((List.range' 0 10).map (fun i => if (0x142 >>> i) % 2 == 1 then M64 else 0))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      ((List.range' 0 10).map (fun i => if (0x308 >>> i) % 2 == 1 then M64 else 0))
      ((List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)))
      m12 j (M64_bit j hj) (by simp) (fun k hk => by
        refine ⟨by rw [Nat.zero_add]; exact hconst 0x142 k hk, ?_, ?_, by rw [Nat.zero_add]; exact hconst 0x308 k hk, ?_⟩
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).1 (chunk1Triple w1 1).1 k hk; rw [hb1] at h; exact h
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).2.2.1 (chunk1Triple w1 1).2.2.1 k hk; rw [hb1] at h; exact h
        · rw [Nat.zero_add]; have h := hp_eq (chunk1Triple w1 0).2.1 (chunk1Triple w1 1).2.1 k hk; rw [hb1] at h; exact h)
    dsimp only; rw [hb1]; exact h

private theorem orNat_eq_lor (d a b : Nat) : orNat d a b = (a ||| b) % 2^d := by
  induction d generalizing a b with | zero => simp [orNat, Nat.mod_one] | succ d ih =>
    simp only [orNat, ih]; apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero =>
      simp only [Nat.testBit_mod_two_pow, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.testBit_or]
      rw [testBit_eq_bitOf_one, testBit_eq_bitOf_one, testBit_eq_bitOf_one]; unfold bitOf; simp only [Nat.pow_zero, Nat.div_one]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
    | succ i =>
      have hdiv : ((if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * ((a / 2 ||| b / 2) % 2^d)) / 2 = (a / 2 ||| b / 2) % 2^d := by
        have hlt : (if a % 2 == 1 || b % 2 == 1 then 1 else 0) < 2 := by split <;> omega
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [Nat.testBit_succ, hdiv, Nat.testBit_mod_two_pow, Nat.testBit_or, ← Nat.testBit_succ, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (i + 1 < d + 1) ↔ (i < d) from by omega]

private theorem popcountNat_split (d1 d2 x : Nat) : popcountNat (d1 + d2) x = popcountNat d1 x + popcountNat d2 (x / 2^d1) := by
  induction d1 generalizing x with | zero => simp [popcountNat] | succ d1 ih =>
    rw [show d1 + 1 + d2 = (d1 + d2) + 1 from by omega]; simp only [popcountNat, ih (x / 2), div_pow_succ_eq x d1, Nat.add_assoc]

private def pc4 : Nat → Nat | 0=>0 | 1=>1 | 2=>1 | 3=>2 | 4=>1 | 5=>2 | 6=>2 | 7=>3 | 8=>1 | 9=>2 | 10=>2 | 11=>3 | 12=>2 | 13=>3 | 14=>3 | _=>4

private theorem popcountNat_4_eq (x : Nat) : popcountNat 4 x = pc4 (x % 16) := by
  rw [← popcountNat_mod 4 x]; have hm : x % 16 < 16 := Nat.mod_lt x (by omega); generalize x % 16 = y at hm ⊢
  match y, hm with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl | _ + 16, h => omega

private def pc32 (x : Nat) : Nat := pc4 (x%16) + pc4 ((x/16)%16) + pc4 ((x/256)%16) + pc4 ((x/4096)%16) + pc4 ((x/65536)%16) + pc4 ((x/1048576)%16) + pc4 ((x/16777216)%16) + pc4 ((x/268435456)%16)

private theorem popcountNat_32_eq (x : Nat) : popcountNat 32 x = pc32 x := by
  have h8 : ∀ y, popcountNat 8 y = pc4 (y%16) + pc4 ((y/16)%16) := fun y => by change popcountNat (4+4) y = _; rw [popcountNat_split 4 4 y, popcountNat_4_eq, popcountNat_4_eq]
  have h16 : ∀ y, popcountNat 16 y = pc4 (y%16) + pc4 ((y/16)%16) + pc4 ((y/256)%16) + pc4 ((y/4096)%16) := fun y => by change popcountNat (8+8) y = _; rw [popcountNat_split 8 8 y, h8, h8, Nat.div_div_eq_div_mul]; simp only [Nat.add_assoc]
  change popcountNat (16+16) x = pc32 x; rw [popcountNat_split 16 16 x, h16, h16]; unfold pc32; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; simp only [Nat.add_assoc]

private def applyHi4Fast (m : Mask4) (h : Nat × Nat × Nat × Nat) : Nat := ((if m.1 then h.1 else 0) ||| (if m.2.1 then h.2.1 else 0) ||| ((if m.2.2.1 then h.2.2.1 else 0) ||| (if m.2.2.2 then h.2.2.2 else 0))) % 2^32

private theorem applyHi4_eq_fast (m : Mask4) (h : Nat × Nat × Nat × Nat) : applyHi4 m h = applyHi4Fast m h := by
  unfold applyHi4 applyHi4Fast; simp only [orNat_eq_lor]; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 32 <;> simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, hi, decide_true, decide_false, Bool.true_and, Bool.false_and]

private structure BsTwin where
  f : Nat
  m22_0 : Nat×Nat×Nat×Nat
  m22_1 : Nat×Nat×Nat×Nat
  m22_2 : Nat×Nat×Nat×Nat
  m22_3 : Nat×Nat×Nat×Nat
  h000 : Nat×Nat×Nat×Nat
  h001 : Nat×Nat×Nat×Nat
  h010 : Nat×Nat×Nat×Nat
  h011 : Nat×Nat×Nat×Nat
  h100 : Nat×Nat×Nat×Nat
  h101 : Nat×Nat×Nat×Nat
  h110 : Nat×Nat×Nat×Nat
  h111 : Nat×Nat×Nat×Nat

private def btM22 (bt : BsTwin) (w1 : Nat) : Nat×Nat×Nat×Nat :=
  if w1 == 0xc4 then bt.m22_0 else if w1 == 0x144 then bt.m22_1 else if w1 == 0x2c4 then bt.m22_2 else bt.m22_3

private def btHi (bt : BsTwin) (ba b22 b25 : Nat) : Nat×Nat×Nat×Nat :=
  match ba, b22, b25 with | 0,0,0=>bt.h000 | 0,0,_=>bt.h001 | 0,_,0=>bt.h010 | 0,_,_=>bt.h011 | _,0,0=>bt.h100 | _,0,_=>bt.h101 | _,_,0=>bt.h110 | _,_,_=>bt.h111

private def twinMatches (td : TwinData) (bt : BsTwin) : Prop :=
  td.c0.length = 64 ∧ (∀ j, j < 64 → (td.c0.getD j (0, m4Empty, 0)).1 = w0Lit.getD j 0) ∧
  (∀ w1 ∈ w1List, ∀ j, j < 64 → step1 td w1 (td.c0.getD j (0, m4Empty, 0)).2.2 (td.c0.getD j (0, m4Empty, 0)).2.1 = m4OfNat4 (btM22 bt w1) j) ∧
  (∀ ba b22 b25, tdHi td ba b22 b25 = btHi bt ba b22 b25)

private def bsEvalRow (bts : List BsTwin) (ba j : Nat) (w1 : Nat) : Nat × Nat × Nat × Nat :=
  bts.foldl (fun (a00, a01, a10, a11) bt =>
    let m := m4OfNat4 (btM22 bt w1) j
    if !m4NonEmpty m then (a00, a01, a10, a11)
    else ((a00 ||| applyHi4Fast m (btHi bt ba 0 0)) % 2^32, (a01 ||| applyHi4Fast m (btHi bt ba 0 1)) % 2^32,
          (a10 ||| applyHi4Fast m (btHi bt ba 1 0)) % 2^32, (a11 ||| applyHi4Fast m (btHi bt ba 1 1)) % 2^32)) (0, 0, 0, 0)

private def bsEvalW1 (bts : List BsTwin) (w1 : Nat) (lo k : Nat) (acc : Nat×Nat×Nat) : Nat×Nat×Nat :=
  let ba := if 0x281 < w1 then 1 else 0; let b19 := bitOf w1 7
  match k with
  | 0 => acc
  | n + 1 =>
    let w0 := w0Lit.getD lo 0; let b1 := bitOf w0 1; let b10 := bitOf w0 10
    let r := bsEvalRow bts ba lo w1
    let p0 := (b1 + b19) % 2; let p1 := (b1 + b19 + 1) % 2
    let addC (t c z cnt b25 p : Nat) := if b10 == b25 then (t, c, z + cnt) else if p == 1 then (t + cnt, c, z) else (t, c + cnt, z)
    let (t1, c1, z1) := addC acc.1 acc.2.1 acc.2.2 (pc32 r.1) 0 p0
    let (t2, c2, z2) := addC t1 c1 z1 (pc32 r.2.1) 1 p0
    let (t3, c3, z3) := addC t2 c2 z2 (pc32 r.2.2.1) 0 p1
    let (t4, c4, z4) := addC t3 c3 z3 (pc32 r.2.2.2) 1 p1
    bsEvalW1 bts w1 (lo + 1) n (t4, c4, z4)

private def bsCoverStats (bts : List BsTwin) : Nat × Nat × Nat :=
  let s0 := bsEvalW1 bts 0xc4 0 64 (0,0,0); let s1 := bsEvalW1 bts 0x144 0 64 (0,0,0)
  let s2 := bsEvalW1 bts 0x2c4 0 64 (0,0,0); let s3 := bsEvalW1 bts 0x344 0 64 (0,0,0)
  (s0.1+s1.1+s2.1+s3.1, s0.2.1+s1.2.1+s2.2.1+s3.2.1, s0.2.2+s1.2.2+s2.2.2+s3.2.2)

private theorem m4Empty_of_not_nonEmpty (m : Mask4) (h : m4NonEmpty m = false) : m = m4Empty := by
  rcases m with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [m4NonEmpty, m4Empty] at h ⊢

private theorem nfaRunBits_empty (nb i0 a4 a3 c6 e8 e7 fib : Nat) :
    nfaRunBits nb i0 a4 a3 c6 e8 e7 fib m4Empty = m4Empty := by
  induction nb generalizing i0 fib with
  | zero => rfl
  | succ k _ => simp [nfaRunBits, m4Empty, m4NonEmpty]

private theorem bsEvalTwinW1_eq_run (f w1 : Nat) (m12 : Nat × Nat × Nat × Nat)
    (a4s a3s c6s e8s e7s : List Nat) (f12 : Nat)
    (h4 : (List.range' 0 10).map (fun i => if (0x142 >>> i) % 2 == 1 then M64 else 0) = a4s)
    (h3 : (List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)) = a3s)
    (hc : (List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)) = c6s)
    (h8 : (List.range' 0 10).map (fun i => if (0x308 >>> i) % 2 == 1 then M64 else 0) = e8s)
    (h7 : (List.range' 0 10).map (fun i => (if ((chunk1Triple w1 1).2.1 >>> i) % 2 == 1 then 0xffffffff else 0) ||| (if ((chunk1Triple w1 0).2.1 >>> i) % 2 == 1 then (M64 ^^^ 0xffffffff) else 0)) = e7s)
    (hf : f / 2^12 = f12) :
    bsEvalTwinW1 f w1 m12 = bsRun M64 0 a4s a3s c6s e8s e7s f12 m12 := by
  unfold bsEvalTwinW1; dsimp only; rw [h4, h3, hc, h8, h7, hf]

private theorem bsEvalTwinW1_c4 (f : Nat) (m12 : Nat × Nat × Nat × Nat) :
    bsEvalTwinW1 f 0xc4 m12 = bsRun M64 0
      [0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0]
      [18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 0]
      [18446744069414584320, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615]
      (f / 4096) m12 :=
  bsEvalTwinW1_eq_run f 0xc4 m12 _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl

private theorem bsEvalTwinW1_144 (f : Nat) (m12 : Nat × Nat × Nat × Nat) :
    bsEvalTwinW1 f 0x144 m12 = bsRun M64 0
      [0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0]
      [18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 18446744073709551615, 0]
      [18446744069414584320, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615]
      [0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615]
      (f / 4096) m12 :=
  bsEvalTwinW1_eq_run f 0x144 m12 _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl

private theorem bsEvalTwinW1_2c4 (f : Nat) (m12 : Nat × Nat × Nat × Nat) :
    bsEvalTwinW1 f 0x2c4 m12 = bsRun M64 0
      [0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0]
      [18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615]
      [18446744069414584320, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 0, 18446744073709551615, 0]
      [0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 0]
      (f / 4096) m12 :=
  bsEvalTwinW1_eq_run f 0x2c4 m12 _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl

private theorem bsEvalTwinW1_344 (f : Nat) (m12 : Nat × Nat × Nat × Nat) :
    bsEvalTwinW1 f 0x344 m12 = bsRun M64 0
      [0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0]
      [18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615]
      [18446744069414584320, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615, 0]
      [0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615]
      [0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 0, 18446744073709551615, 0]
      (f / 4096) m12 :=
  bsEvalTwinW1_eq_run f 0x344 m12 _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl

private theorem mkBsTwin_theorem_helper (f : Nat) (bt : BsTwin)
    (hm0 : bsEvalTwinW1 f 0xc4 (bsMkC0 (f % 4096)) = bt.m22_0)
    (hm1 : bsEvalTwinW1 f 0x144 (bsMkC0 (f % 4096)) = bt.m22_1)
    (hm2 : bsEvalTwinW1 f 0x2c4 (bsMkC0 (f % 4096)) = bt.m22_2)
    (hm3 : bsEvalTwinW1 f 0x344 (bsMkC0 (f % 4096)) = bt.m22_3)
    (hh : hi4For ((f / 2^22) * 2^22) 0 w2B00 = bt.h000 ∧
          hi4For ((f / 2^22) * 2^22) 0 w2B01 = bt.h001 ∧
          hi4For ((f / 2^22) * 2^22) 0 w2B10 = bt.h010 ∧
          hi4For ((f / 2^22) * 2^22) 0 w2B11 = bt.h011 ∧
          hi4For ((f / 2^22) * 2^22) 1 w2B00 = bt.h100 ∧
          hi4For ((f / 2^22) * 2^22) 1 w2B01 = bt.h101 ∧
          hi4For ((f / 2^22) * 2^22) 1 w2B10 = bt.h110 ∧
          hi4For ((f / 2^22) * 2^22) 1 w2B11 = bt.h111) :
    twinMatches (mkTwinData f) bt := by
  refine ⟨by simp [mkTwinData, w0List_eq, w0Lit], ?_, ?_, ?_⟩
  · intro j hj; simp only [mkTwinData, w0List_eq, List.getD_eq_getElem?_getD, List.getElem?_map, show j < w0Lit.length from hj, List.getElem?_eq_getElem, Option.map_some, Option.getD_some, mkC0]
  · intro w1 hw1 j hj
    have hget : (mkTwinData f).c0.getD j (0, m4Empty, 0) = mkC0 f (w0Lit.getD j 0) := by
      simp only [mkTwinData, w0List_eq, List.getD_eq_getElem?_getD, List.getElem?_map, show j < w0Lit.length from hj, List.getElem?_eq_getElem, Option.map_some, Option.getD_some]
    rw [hget]
    have h12 : nfaRunBits 12 0 0x19a (chunk0Triple (w0Lit.getD j 0)).1 (chunk0Triple (w0Lit.getD j 0)).2.2.1 0x3b0 (chunk0Triple (w0Lit.getD j 0)).2.1 f m4Init0 = m4OfNat4 (bsMkC0 (f % 4096)) j := by
      have h := bsMkC0_bit f j hj; unfold nfaChunk0 at h; exact h.symm
    have hstep_gen : ∀ m12 : Nat × Nat × Nat × Nat,
        (if !m4NonEmpty (m4OfNat4 m12 j) then m4Empty else let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 (chunk0Triple (w0Lit.getD j 0)).2.2.2; nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f / 2^12) (m4OfNat4 m12 j)) = m4OfNat4 (bsEvalTwinW1 f w1 m12) j := by
      intro m12
      rw [bsEvalTwinW1_bit f w1 m12 j hj]
      cases hne : m4NonEmpty (m4OfNat4 m12 j)
      · have hem : m4OfNat4 m12 j = m4Empty := m4Empty_of_not_nonEmpty _ hne
        rw [hem]; simp only [Bool.not_false, ↓reduceIte]
        exact (nfaRunBits_empty _ _ _ _ _ _ _ _).symm
      · simp
    calc step1 (mkTwinData f) w1 (mkC0 f (w0Lit.getD j 0)).2.2 (mkC0 f (w0Lit.getD j 0)).2.1
        = (if !m4NonEmpty (m4OfNat4 (bsMkC0 (f % 4096)) j) then m4Empty else let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 (chunk0Triple (w0Lit.getD j 0)).2.2.2; nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f / 2^12) (m4OfNat4 (bsMkC0 (f % 4096)) j)) := by
            unfold step1 mkC0; dsimp only
            exact congrArg (fun m12 => if !m4NonEmpty m12 then m4Empty else let (a3_1, e7_1, c6_1, _) := chunk1Triple w1 (chunk0Triple (w0Lit.getD j 0)).2.2.2; nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (f / 2^12) m12) h12
      _ = m4OfNat4 (bsEvalTwinW1 f w1 (bsMkC0 (f % 4096))) j := hstep_gen (bsMkC0 (f % 4096))
      _ = m4OfNat4 (btM22 bt w1) j := by
            rw [w1List_eq] at hw1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
            rcases hw1 with rfl | rfl | rfl | rfl
            · exact congrArg (m4OfNat4 · j) hm0
            · exact congrArg (m4OfNat4 · j) hm1
            · exact congrArg (m4OfNat4 · j) hm2
            · exact congrArg (m4OfNat4 · j) hm3
  · intro ba b22 b25
    have hhi : ∀ ba' lst, hi4For f ba' lst = hi4For ((f / 2^22) * 2^22) ba' lst := fun ba' lst => by
      unfold hi4For buildHiMask32 nfaChunk2_8; simp only [Nat.mul_div_cancel _ (by omega : 0 < 2^22)]
    cases ba <;> cases b22 <;> cases b25 <;> simp only [tdHi, mkTwinData, btHi, hhi]
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2.1
    · exact hh.2.2.2.2.1
    · exact hh.2.2.2.2.2.1
    · exact hh.2.2.2.2.2.2.1
    · exact hh.2.2.2.2.2.2.2

private inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {l1 : List α} {l2 : List β} : R a b → All2 R l1 l2 → All2 R (a :: l1) (b :: l2)

private theorem All2.left_len {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : All2 R l1 l2) : ∀ {P : α → Prop}, (∀ a b, R a b → P a) → ∀ a ∈ l1, P a := by
  intro P hP a ha; induction h with
  | nil => simp at ha
  | cons hr _ ih => simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact hP _ _ hr; exact ih ha

private theorem drop_head_getD {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : (l.drop i).head? = some (l.getD i d) := by
  induction l generalizing i with | nil => simp at h | cons x xs ih => cases i with | zero => simp [List.getD] | succ i => exact ih i (by simpa using h)

private theorem coverLoop_eq_bsEvalW1 (tds : List TwinData) (bts : List BsTwin) (w1 lo k : Nat) (acc : Nat×Nat×Nat)
    (hzip : All2 twinMatches tds bts) (hne : tds ≠ []) (hw1 : w1 ∈ w1List) (hb : lo + k ≤ 64) :
    coverLoop tds w1 (if 0x281 < w1 then 1 else 0) (bitOf w1 7) k (tds.map (fun td => td.c0.drop lo)) acc =
    bsEvalW1 bts w1 lo k acc := by
  induction k generalizing lo acc with | zero => rfl | succ n ih =>
    have hlo : lo < 64 := by omega
    have hheads : (tds.map (fun td => td.c0.drop lo)).filterMap (fun l => l.head?) = tds.map (fun td => td.c0.getD lo (0, m4Empty, 0)) := by
      have hmem : ∀ td ∈ tds, td.c0.length = 64 :=
        All2.left_len hzip (fun _ _ hm => hm.1)
      have haux : ∀ (l : List TwinData), (∀ td ∈ l, td.c0.length = 64) → (l.map (fun td => td.c0.drop lo)).filterMap (fun r => r.head?) = l.map (fun td => td.c0.getD lo (0, m4Empty, 0)) := fun l => by
        induction l with | nil => intro _; rfl | cons td rest ihr =>
          intro hm; have hl : lo < td.c0.length := by rw [hm td (by simp)]; omega
          simp only [List.map_cons, List.filterMap_cons, drop_head_getD td.c0 lo (0, m4Empty, 0) hl, ihr (fun x hx => hm x (by simp [hx]))]
      exact haux tds hmem
    have htails : (tds.map (fun td => td.c0.drop lo)).map (fun l => l.tail) = tds.map (fun td => td.c0.drop (lo + 1)) := by simp [List.map_map, Function.comp]
    have hw0 : (match (tds.map (fun td => td.c0.getD lo (0, m4Empty, 0))).head? with | some h => h.1 | none => 0) = w0Lit.getD lo 0 := by
      cases hzip with | nil => exact absurd rfl hne | cons hm _ => simpa only [List.map_cons, List.head?_cons] using hm.2.1 lo hlo
    have hrow : ∀ (tL : List TwinData) (bL : List BsTwin) (a : Nat×Nat×Nat×Nat), All2 twinMatches tL bL →
        (a.1 < 2^32 ∧ a.2.1 < 2^32 ∧ a.2.2.1 < 2^32 ∧ a.2.2.2 < 2^32) →
        (List.zip tL (tL.map (fun td => td.c0.getD lo (0, m4Empty, 0)))).foldl (fun (a00, a01, a10, a11) (td, (_, m12, br0)) =>
          let m22 := step1 td w1 br0 m12; if !m4NonEmpty m22 then (a00, a01, a10, a11)
          else (orNat 32 a00 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 0 0)), orNat 32 a01 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 0 1)),
                orNat 32 a10 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 1 0)), orNat 32 a11 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 1 1)))) a =
        bL.foldl (fun (a00, a01, a10, a11) bt =>
          let m := m4OfNat4 (btM22 bt w1) lo; if !m4NonEmpty m then (a00, a01, a10, a11)
          else ((a00 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 0 0)) % 2^32, (a01 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 0 1)) % 2^32,
                (a10 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 1 0)) % 2^32, (a11 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 1 1)) % 2^32)) a := by
      intro tL bL a hz ha; induction hz generalizing a with | nil => rfl | cons hm hrest ihr =>
        rename_i td bt tR bR; rcases a with ⟨a00, a01, a10, a11⟩
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have hhead : (let m22 := step1 td w1 (td.c0.getD lo (0, m4Empty, 0)).2.2 (td.c0.getD lo (0, m4Empty, 0)).2.1
          if !m4NonEmpty m22 then (a00, a01, a10, a11)
          else (orNat 32 a00 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 0 0)), orNat 32 a01 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 0 1)),
                orNat 32 a10 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 1 0)), orNat 32 a11 (applyHi4 m22 (tdHi td (if 0x281 < w1 then 1 else 0) 1 1)))) =
          (let m := m4OfNat4 (btM22 bt w1) lo
           if !m4NonEmpty m then (a00, a01, a10, a11)
           else ((a00 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 0 0)) % 2^32, (a01 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 0 1)) % 2^32,
                 (a10 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 1 0)) % 2^32, (a11 ||| applyHi4Fast m (btHi bt (if 0x281 < w1 then 1 else 0) 1 1)) % 2^32)) := by
          dsimp only; rw [hm.2.2.1 w1 hw1 lo hlo, hm.2.2.2, hm.2.2.2, hm.2.2.2, hm.2.2.2]
          simp only [orNat_eq_lor, applyHi4_eq_fast]
        rw [hhead]
        by_cases hne' : (!m4NonEmpty (m4OfNat4 (btM22 bt w1) lo)) = true
        · simp only [hne', ↓reduceIte]; exact ihr (a00, a01, a10, a11) ha
        · simp only [hne', Bool.false_eq_true, ↓reduceIte]
          exact ihr _ ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    unfold coverLoop bsEvalW1; simp only [hheads, htails, hw0, popcountNat_32_eq]
    rw [hrow tds bts (0,0,0,0) hzip ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩]
    exact ih (lo + 1) _ (by omega)

private theorem coverStats_eq_bs (tds : List TwinData) (bts : List BsTwin) (hzip : All2 twinMatches tds bts) (hne : tds ≠ []) :
    coverStatsOfTwins tds = bsCoverStats bts := by
  have hev : ∀ w1 ∈ w1List, coverLoop tds w1 (if 0x281 < w1 then 1 else 0) (bitOf w1 7) 64 (tds.map (·.c0)) (0,0,0) = bsEvalW1 bts w1 0 64 (0,0,0) := fun w1 hw1 => by
    rw [show tds.map (·.c0) = tds.map (fun td => td.c0.drop 0) from by simp]
    exact coverLoop_eq_bsEvalW1 tds bts w1 0 64 (0,0,0) hzip hne hw1 (by omega)
  unfold coverStatsOfTwins bsCoverStats
  have h0 := hev 0xc4 (by rw [w1List_eq]; simp)
  have h1 := hev 0x144 (by rw [w1List_eq]; simp)
  have h2 := hev 0x2c4 (by rw [w1List_eq]; simp)
  have h3 := hev 0x344 (by rw [w1List_eq]; simp)
  dsimp only; rw [h0, h1, h2, h3]

private theorem bsEvalW1_add (bts : List BsTwin) (w1 lo k1 k2 : Nat) (acc : Nat×Nat×Nat) :
    bsEvalW1 bts w1 lo (k1 + k2) acc = bsEvalW1 bts w1 (lo + k1) k2 (bsEvalW1 bts w1 lo k1 acc) := by
  induction k1 generalizing lo acc with | zero => simp [bsEvalW1] | succ k1 ih =>
    rw [show k1+1+k2 = (k1+k2)+1 from by omega]; simp only [bsEvalW1]; rw [ih (lo+1), show lo + 1 + k1 = lo + (k1 + 1) from by omega]

private def bt_131e31ab : BsTwin := { f := 0x131e31ab, m22_0 := (0x0, 0x70607060706, 0x0, 0x70607060706), m22_1 := (0x0, 0x0, 0x0, 0x70607060706), m22_2 := (0x70607060706, 0x0, 0x70607060706, 0x0), m22_3 := (0x0, 0x0, 0x70607060706, 0x0), h000 := (0x51515151, 0xf3f3f3f3, 0x51515151, 0xf3f3f3f3), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0xf3f3f3f3, 0x0, 0x0, 0xf3f3f3f3), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0xf3f3f3f3, 0x0, 0x0, 0xf3f3f3f3), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0xf3f3f3f3, 0xa2a2a2a2, 0xf3f3f3f3, 0xa2a2a2a2), h111 := (0x0, 0x0, 0x0, 0x0) }

private theorem tm_131e31ab : twinMatches (mkTwinData 0x131e31ab) bt_131e31ab := mkBsTwin_theorem_helper 0x131e31ab bt_131e31ab
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x70607060706, 0x0, 0x70607060706, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x70607060706, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_4c_0_00, hi_4c_0_01, hi_4c_0_10, hi_4c_0_11, hi_4c_1_00, hi_4c_1_01, hi_4c_1_10, hi_4c_1_11⟩

private def bt_24ddad9b : BsTwin := { f := 0x24ddad9b, m22_0 := (0x0, 0x707070700000000, 0x0, 0x707070700000000), m22_1 := (0x0, 0x0, 0x0, 0x707070700000000), m22_2 := (0x707070700000000, 0x0, 0x707070700000000, 0x0), m22_3 := (0x0, 0x0, 0x707070700000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }

private theorem tm_24ddad9b : twinMatches (mkTwinData 0x24ddad9b) bt_24ddad9b := mkBsTwin_theorem_helper 0x24ddad9b bt_24ddad9b
  (by
    rw [c0Raw_d9b_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_d9b
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x0, 0x707070700000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_d9b_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_d9b
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_d9b_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_d9b
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x707070700000000, 0x0, 0x707070700000000, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_d9b_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_d9b
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070700000000, 0x707070700000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070700000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x707070700000000, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_93_0_00, hi_93_0_01, hi_93_0_10, hi_93_0_11, hi_93_1_00, hi_93_1_01, hi_93_1_10, hi_93_1_11⟩

private def bt_24ddada8 : BsTwin := { f := 0x24ddada8, m22_0 := (0x0, 0x5151515100000000, 0x0, 0x5151515100000000), m22_1 := (0x0, 0x0, 0x0, 0x5151515100000000), m22_2 := (0x5151515100000000, 0x0, 0x5151515100000000, 0x0), m22_3 := (0x0, 0x0, 0x5151515100000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }

private theorem tm_24ddada8 : twinMatches (mkTwinData 0x24ddada8) bt_24ddada8 := mkBsTwin_theorem_helper 0x24ddada8 bt_24ddada8
  (by
    rw [c0Raw_da8_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_da8
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x0, 0x5151515100000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_da8_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_da8
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_da8_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_da8
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x5151515100000000, 0x0, 0x5151515100000000, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_da8_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_da8
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x5151515100000000, 0x5151515100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x5151515100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x5151515100000000, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_93_0_00, hi_93_0_01, hi_93_0_10, hi_93_0_11, hi_93_1_00, hi_93_1_01, hi_93_1_10, hi_93_1_11⟩

private def bt_24ddada9 : BsTwin := { f := 0x24ddada9, m22_0 := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000), m22_2 := (0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c00000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }

private theorem tm_24ddada9 : twinMatches (mkTwinData 0x24ddada9) bt_24ddada9 := mkBsTwin_theorem_helper 0x24ddada9 bt_24ddada9
  (by
    rw [c0Raw_da9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_da9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_da9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_da9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_da9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_da9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_da9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_da9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_93_0_00, hi_93_0_01, hi_93_0_10, hi_93_0_11, hi_93_1_00, hi_93_1_01, hi_93_1_10, hi_93_1_11⟩

private def bt_251dabb9 : BsTwin := { f := 0x251dabb9, m22_0 := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000), m22_2 := (0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c00000000, 0x0), h000 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h001 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa), h111 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) }

private theorem tm_251dabb9 : twinMatches (mkTwinData 0x251dabb9) bt_251dabb9 := mkBsTwin_theorem_helper 0x251dabb9 bt_251dabb9
  (by
    rw [c0Raw_bb9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_bb9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_bb9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_bb9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_bb9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_bb9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c00000000, 0x0, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_bb9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_bb9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c00000000, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c00000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c00000000, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_94_0_00, hi_94_0_01, hi_94_0_10, hi_94_0_11, hi_94_1_00, hi_94_1_01, hi_94_1_10, hi_94_1_11⟩

private def bt_265dada5 : BsTwin := { f := 0x265dada5, m22_0 := (0x0, 0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000), m22_1 := (0x0, 0x0, 0x0, 0xe0e0e0e000000000), m22_2 := (0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000, 0x0), m22_3 := (0x0, 0x0, 0xe0e0e0e000000000, 0x0), h000 := (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff), h001 := (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff), h010 := (0x0, 0xaaaaaaaa, 0xffffffff, 0x0), h011 := (0x0, 0x0, 0xffffffff, 0x0), h100 := (0x0, 0xaaaaaaaa, 0xffffffff, 0x0), h101 := (0x0, 0x0, 0xffffffff, 0x0), h110 := (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa), h111 := (0x0, 0x0, 0x0, 0x0) }

private theorem tm_265dada5 : twinMatches (mkTwinData 0x265dada5) bt_265dada5 := mkBsTwin_theorem_helper 0x265dada5 bt_265dada5
  (by
    rw [c0Raw_da5_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_da5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_da5_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_da5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_da5_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_da5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0xe0e0e0e000000000, 0x0, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_da5_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_da5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e000000000, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e000000000, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_99_0_00, hi_99_0_01, hi_99_0_10, hi_99_0_11, hi_99_1_00, hi_99_1_01, hi_99_1_10, hi_99_1_11⟩

private def bt_26ddb1a9 : BsTwin := { f := 0x26ddb1a9, m22_0 := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c), m22_2 := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0x0, 0x0, 0x0, 0x0) }

private theorem tm_26ddb1a9 : twinMatches (mkTwinData 0x26ddb1a9) bt_26ddb1a9 := mkBsTwin_theorem_helper 0x26ddb1a9 bt_26ddb1a9
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_9b_0_00, hi_9b_0_01, hi_9b_0_10, hi_9b_0_11, hi_9b_1_00, hi_9b_1_01, hi_9b_1_10, hi_9b_1_11⟩

private def bt_271db1a5 : BsTwin := { f := 0x271db1a5, m22_0 := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0), m22_1 := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0), m22_2 := (0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0, 0x0), m22_3 := (0x0, 0x0, 0xe0e0e0e0e0e0, 0x0), h000 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa), h111 := (0x0, 0x0, 0x0, 0x0) }

private theorem tm_271db1a5 : twinMatches (mkTwinData 0x271db1a5) bt_271db1a5 := mkBsTwin_theorem_helper 0x271db1a5 bt_271db1a5
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_9c_0_00, hi_9c_0_01, hi_9c_0_10, hi_9c_0_11, hi_9c_1_00, hi_9c_1_01, hi_9c_1_10, hi_9c_1_11⟩

private def bt_2a1dacc1 : BsTwin := { f := 0x2a1dacc1, m22_0 := (0x0, 0xc0c0000000000000, 0x0, 0xc0c0000000000000), m22_1 := (0x0, 0x0, 0x0, 0xc0c0000000000000), m22_2 := (0xc0c0000000000000, 0x0, 0xc0c0000000000000, 0x0), m22_3 := (0x0, 0x0, 0xc0c0000000000000, 0x0), h000 := (0x11111111, 0x11111111, 0x11111111, 0x33333333), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0x33333333, 0x0, 0x0, 0x33333333), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0x33333333, 0x0, 0x0, 0x33333333), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0x33333333, 0x22222222, 0x33333333, 0x22222222), h111 := (0x0, 0x0, 0x0, 0x0) }

private theorem tm_2a1dacc1 : twinMatches (mkTwinData 0x2a1dacc1) bt_2a1dacc1 := mkBsTwin_theorem_helper 0x2a1dacc1 bt_2a1dacc1
  (by
    rw [c0Raw_cc1_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_cc1
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_cc1_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_cc1
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_cc1_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_cc1
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0xc0c0000000000000, 0x0, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_cc1_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_cc1
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0000000000000, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0000000000000, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_a8_0_00, hi_a8_0_01, hi_a8_0_10, hi_a8_0_11, hi_a8_1_00, hi_a8_1_01, hi_a8_1_10, hi_a8_1_11⟩

private def bt_311e3339 : BsTwin := { f := 0x311e3339, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x11111111, 0x33333333, 0x11111111, 0x33333333), h001 := (0x11111111, 0x33333333, 0x11111111, 0x33333333), h010 := (0x33333333, 0x0, 0x0, 0x77777777), h011 := (0x33333333, 0x0, 0x0, 0x33333333), h100 := (0x33333333, 0x0, 0x0, 0x77777777), h101 := (0x33333333, 0x0, 0x0, 0x33333333), h110 := (0x77777777, 0x22222222, 0x77777777, 0xaaaaaaaa), h111 := (0x33333333, 0x22222222, 0x33333333, 0x0) }

private theorem tm_311e3339 : twinMatches (mkTwinData 0x311e3339) bt_311e3339 := mkBsTwin_theorem_helper 0x311e3339 bt_311e3339
  (by
    rw [c0Raw_339_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_339
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_339_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_339
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_339_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_339
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_339_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_339
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_c4_0_00, hi_c4_0_01, hi_c4_0_10, hi_c4_0_11, hi_c4_1_00, hi_c4_1_01, hi_c4_1_10, hi_c4_1_11⟩

private def bt_33de31a7 : BsTwin := { f := 0x33de31a7, m22_0 := (0x0, 0x717171717171, 0x0, 0x717171717171), m22_1 := (0x0, 0x0, 0x0, 0x717171717171), m22_2 := (0x717171717171, 0x0, 0x717171717171, 0x0), m22_3 := (0x0, 0x0, 0x717171717171, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h001 := (0x0, 0x0, 0x0, 0x0), h010 := (0x0, 0xffffffff, 0xffffffff, 0x0), h011 := (0x0, 0x0, 0x0, 0x0), h100 := (0x0, 0xffffffff, 0xffffffff, 0x0), h101 := (0x0, 0x0, 0x0, 0x0), h110 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff), h111 := (0x0, 0x0, 0x0, 0x0) }

private theorem tm_33de31a7 : twinMatches (mkTwinData 0x33de31a7) bt_33de31a7 := mkBsTwin_theorem_helper 0x33de31a7 bt_33de31a7
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x717171717171, 0x0, 0x717171717171, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x717171717171, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_cf_0_00, hi_cf_0_01, hi_cf_0_10, hi_cf_0_11, hi_cf_1_00, hi_cf_1_01, hi_cf_1_10, hi_cf_1_11⟩

private def bt_341e29a7 : BsTwin := { f := 0x341e29a7, m22_0 := (0x0, 0x7171717100000000, 0x0, 0x7171717100000000), m22_1 := (0x0, 0x0, 0x0, 0x7171717100000000), m22_2 := (0x7171717100000000, 0x0, 0x7171717100000000, 0x0), m22_3 := (0x0, 0x0, 0x7171717100000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h001 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h110 := (0xffffffff, 0x88888888, 0xffffffff, 0x88888888), h111 := (0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa) }

private theorem tm_341e29a7 : twinMatches (mkTwinData 0x341e29a7) bt_341e29a7 := mkBsTwin_theorem_helper 0x341e29a7 bt_341e29a7
  (by
    rw [c0Raw_9a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_9a7
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x0, 0x7171717100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x0, 0x7171717100000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_9a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_9a7
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_9a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_9a7
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x0, 0x7171717100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x7171717100000000, 0x0, 0x7171717100000000, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_9a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_9a7
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717100000000, 0x7171717100000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717100000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x7171717100000000, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d0_0_00, hi_d0_0_01, hi_d0_0_10, hi_d0_0_11, hi_d0_1_00, hi_d0_1_01, hi_d0_1_10, hi_d0_1_11⟩

private def bt_341e2aab : BsTwin := { f := 0x341e2aab, m22_0 := (0x0, 0x706000000000000, 0x0, 0x706000000000000), m22_1 := (0x0, 0x0, 0x0, 0x706000000000000), m22_2 := (0x706000000000000, 0x0, 0x706000000000000, 0x0), m22_3 := (0x0, 0x0, 0x706000000000000, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h001 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h110 := (0xffffffff, 0x88888888, 0xffffffff, 0x88888888), h111 := (0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa) }

private theorem tm_341e2aab : twinMatches (mkTwinData 0x341e2aab) bt_341e2aab := mkBsTwin_theorem_helper 0x341e2aab bt_341e2aab
  (by
    rw [c0Raw_aab_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_aab
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x0, 0x706000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x0, 0x706000000000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_aab_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_aab
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_aab_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_aab
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x0, 0x706000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x706000000000000, 0x0, 0x706000000000000, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_aab_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_aab
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x706000000000000, 0x706000000000000, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x706000000000000)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x706000000000000, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d0_0_00, hi_d0_0_01, hi_d0_0_10, hi_d0_0_11, hi_d0_1_00, hi_d0_1_01, hi_d0_1_10, hi_d0_1_11⟩

private def bt_341e31a7 : BsTwin := { f := 0x341e31a7, m22_0 := (0x0, 0x717171717171, 0x0, 0x717171717171), m22_1 := (0x0, 0x0, 0x0, 0x717171717171), m22_2 := (0x717171717171, 0x0, 0x717171717171, 0x0), m22_3 := (0x0, 0x0, 0x717171717171, 0x0), h000 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h001 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h010 := (0xffffffff, 0x0, 0x0, 0xffffffff), h011 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h100 := (0xffffffff, 0x0, 0x0, 0xffffffff), h101 := (0x0, 0x0, 0x0, 0xaaaaaaaa), h110 := (0xffffffff, 0x88888888, 0xffffffff, 0x88888888), h111 := (0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa) }

private theorem tm_341e31a7 : twinMatches (mkTwinData 0x341e31a7) bt_341e31a7 := mkBsTwin_theorem_helper 0x341e31a7 bt_341e31a7
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x717171717171, 0x0, 0x717171717171, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a7
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x717171717171, 0x717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x717171717171, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d0_0_00, hi_d0_0_01, hi_d0_0_10, hi_d0_0_11, hi_d0_1_00, hi_d0_1_01, hi_d0_1_10, hi_d0_1_11⟩

private def bt_345e31a1 : BsTwin := { f := 0x345e31a1, m22_0 := (0x0, 0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0), m22_1 := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0), m22_2 := (0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0, 0x0), m22_3 := (0x0, 0x0, 0xc0c0c0c0c0c0, 0x0), h000 := (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff), h001 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa), h010 := (0x0, 0x88888888, 0xffffffff, 0x0), h011 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0), h100 := (0x0, 0x88888888, 0xffffffff, 0x0), h101 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0), h110 := (0x88888888, 0x88888888, 0x88888888, 0x88888888), h111 := (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) }

private theorem tm_345e31a1 : twinMatches (mkTwinData 0x345e31a1) bt_345e31a1 := mkBsTwin_theorem_helper 0x345e31a1 bt_345e31a1
  (by
    rw [c0Raw_1a1_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a1
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a1_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a1
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a1_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a1
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0)) (h := rfl)]
    rw [bsRun_step (m' := (0xc0c0c0c0c0c0, 0x0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a1_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a1
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xc0c0c0c0c0c0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xc0c0c0c0c0c0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xc0c0c0c0c0c0, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d1_0_00, hi_d1_0_01, hi_d1_0_10, hi_d1_0_11, hi_d1_1_00, hi_d1_1_01, hi_d1_1_10, hi_d1_1_11⟩

private def bt_345e31ab : BsTwin := { f := 0x345e31ab, m22_0 := (0x0, 0x70607060706, 0x0, 0x70607060706), m22_1 := (0x0, 0x0, 0x0, 0x70607060706), m22_2 := (0x70607060706, 0x0, 0x70607060706, 0x0), m22_3 := (0x0, 0x0, 0x70607060706, 0x0), h000 := (0x55555555, 0xffffffff, 0xffffffff, 0xffffffff), h001 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa), h010 := (0x0, 0x88888888, 0xffffffff, 0x0), h011 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0), h100 := (0x0, 0x88888888, 0xffffffff, 0x0), h101 := (0x0, 0xaaaaaaaa, 0xaaaaaaaa, 0x0), h110 := (0x88888888, 0x88888888, 0x88888888, 0x88888888), h111 := (0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa) }

private theorem tm_345e31ab : twinMatches (mkTwinData 0x345e31ab) bt_345e31ab := mkBsTwin_theorem_helper 0x345e31ab bt_345e31ab
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x70607060706, 0x0, 0x70607060706, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1ab_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1ab
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x70607060706, 0x70607060706, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x70607060706)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x70607060706, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d1_0_00, hi_d1_0_01, hi_d1_0_10, hi_d1_0_11, hi_d1_1_00, hi_d1_1_01, hi_d1_1_10, hi_d1_1_11⟩

private def bt_34ddb1a5 : BsTwin := { f := 0x34ddb1a5, m22_0 := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0), m22_1 := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0), m22_2 := (0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0, 0x0), m22_3 := (0x0, 0x0, 0xe0e0e0e0e0e0, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }

private theorem tm_34ddb1a5 : twinMatches (mkTwinData 0x34ddb1a5) bt_34ddb1a5 := mkBsTwin_theorem_helper 0x34ddb1a5 bt_34ddb1a5
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0xe0e0e0e0e0e0, 0x0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a5_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a5
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0xe0e0e0e0e0e0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0xe0e0e0e0e0e0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0xe0e0e0e0e0e0, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d3_0_00, hi_d3_0_01, hi_d3_0_10, hi_d3_0_11, hi_d3_1_00, hi_d3_1_01, hi_d3_1_10, hi_d3_1_11⟩

private def bt_34ddb1a8 : BsTwin := { f := 0x34ddb1a8, m22_0 := (0x0, 0x515151515151, 0x0, 0x515151515151), m22_1 := (0x0, 0x0, 0x0, 0x515151515151), m22_2 := (0x515151515151, 0x0, 0x515151515151, 0x0), m22_3 := (0x0, 0x0, 0x515151515151, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }

private theorem tm_34ddb1a8 : twinMatches (mkTwinData 0x34ddb1a8) bt_34ddb1a8 := mkBsTwin_theorem_helper 0x34ddb1a8 bt_34ddb1a8
  (by
    rw [c0Raw_1a8_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a8
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x0, 0x515151515151)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a8_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a8
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a8_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a8
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x515151515151, 0x0, 0x515151515151, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a8_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a8
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x515151515151, 0x515151515151, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x515151515151)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x515151515151, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d3_0_00, hi_d3_0_01, hi_d3_0_10, hi_d3_0_11, hi_d3_1_00, hi_d3_1_01, hi_d3_1_10, hi_d3_1_11⟩

private def bt_351db3a9 : BsTwin := { f := 0x351db3a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0xcccccccc, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) }

private theorem tm_351db3a9 : twinMatches (mkTwinData 0x351db3a9) bt_351db3a9 := mkBsTwin_theorem_helper 0x351db3a9 bt_351db3a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d4_0_00, hi_d4_0_01, hi_d4_0_10, hi_d4_0_11, hi_d4_1_00, hi_d4_1_01, hi_d4_1_10, hi_d4_1_11⟩

private def bt_351e33a9 : BsTwin := { f := 0x351e33a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0xcccccccc, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0xffffffff, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa) }

private theorem tm_351e33a9 : twinMatches (mkTwinData 0x351e33a9) bt_351e33a9 := mkBsTwin_theorem_helper 0x351e33a9 bt_351e33a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d4_0_00, hi_d4_0_01, hi_d4_0_10, hi_d4_0_11, hi_d4_1_00, hi_d4_1_01, hi_d4_1_10, hi_d4_1_11⟩

private def bt_359db3a9 : BsTwin := { f := 0x359db3a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0xcccccccc, 0x44444444, 0xcccccccc, 0x44444444), h001 := (0xffffffff, 0x55555555, 0xffffffff, 0x55555555), h010 := (0x88888888, 0x0, 0x0, 0xcccccccc), h011 := (0xaaaaaaaa, 0x0, 0x0, 0xffffffff), h100 := (0x88888888, 0x0, 0x0, 0xcccccccc), h101 := (0xaaaaaaaa, 0x0, 0x0, 0xffffffff), h110 := (0x88888888, 0xcccccccc, 0x88888888, 0xcccccccc), h111 := (0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa, 0xffffffff) }

private theorem tm_359db3a9 : twinMatches (mkTwinData 0x359db3a9) bt_359db3a9 := mkBsTwin_theorem_helper 0x359db3a9 bt_359db3a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d6_0_00, hi_d6_0_01, hi_d6_0_10, hi_d6_0_11, hi_d6_1_00, hi_d6_1_01, hi_d6_1_10, hi_d6_1_11⟩

private def bt_359e33a9 : BsTwin := { f := 0x359e33a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0xcccccccc, 0x44444444, 0xcccccccc, 0x44444444), h001 := (0xffffffff, 0x55555555, 0xffffffff, 0x55555555), h010 := (0x88888888, 0x0, 0x0, 0xcccccccc), h011 := (0xaaaaaaaa, 0x0, 0x0, 0xffffffff), h100 := (0x88888888, 0x0, 0x0, 0xcccccccc), h101 := (0xaaaaaaaa, 0x0, 0x0, 0xffffffff), h110 := (0x88888888, 0xcccccccc, 0x88888888, 0xcccccccc), h111 := (0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa, 0xffffffff) }

private theorem tm_359e33a9 : twinMatches (mkTwinData 0x359e33a9) bt_359e33a9 := mkBsTwin_theorem_helper 0x359e33a9 bt_359e33a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d6_0_00, hi_d6_0_01, hi_d6_0_10, hi_d6_0_11, hi_d6_1_00, hi_d6_1_01, hi_d6_1_10, hi_d6_1_11⟩

private def bt_35ddb3a9 : BsTwin := { f := 0x35ddb3a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }

private theorem tm_35ddb3a9 : twinMatches (mkTwinData 0x35ddb3a9) bt_35ddb3a9 := mkBsTwin_theorem_helper 0x35ddb3a9 bt_35ddb3a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d7_0_00, hi_d7_0_01, hi_d7_0_10, hi_d7_0_11, hi_d7_1_00, hi_d7_1_01, hi_d7_1_10, hi_d7_1_11⟩

private def bt_35de33a9 : BsTwin := { f := 0x35de33a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }

private theorem tm_35de33a9 : twinMatches (mkTwinData 0x35de33a9) bt_35de33a9 := mkBsTwin_theorem_helper 0x35de33a9 bt_35de33a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d7_0_00, hi_d7_0_01, hi_d7_0_10, hi_d7_0_11, hi_d7_1_00, hi_d7_1_01, hi_d7_1_10, hi_d7_1_11⟩

private def bt_35f5b3bd : BsTwin := { f := 0x35f5b3bd, m22_0 := (0x0, 0x0, 0x0, 0x0), m22_1 := (0x0, 0x0, 0x0, 0x0), m22_2 := (0x0, 0x0, 0x0, 0x0), m22_3 := (0x0, 0x2020202, 0x0, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0x44444444), h001 := (0x55555555, 0x55555555, 0x55555555, 0x55555555), h010 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h011 := (0x0, 0xffffffff, 0xffffffff, 0x0), h100 := (0x0, 0xcccccccc, 0xcccccccc, 0x0), h101 := (0x0, 0xffffffff, 0xffffffff, 0x0), h110 := (0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc), h111 := (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) }

private theorem tm_35f5b3bd : twinMatches (mkTwinData 0x35f5b3bd) bt_35f5b3bd := mkBsTwin_theorem_helper 0x35f5b3bd bt_35f5b3bd
  (by
    rw [c0Raw_3bd_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3bd
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3bd_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3bd
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3bd_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3bd
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3bd_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3bd
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x2020202, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x0, 0x2020202)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2020202, 0x0, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d7_0_00, hi_d7_0_01, hi_d7_0_10, hi_d7_0_11, hi_d7_1_00, hi_d7_1_01, hi_d7_1_10, hi_d7_1_11⟩

private def bt_361db1a9 : BsTwin := { f := 0x361db1a9, m22_0 := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c), m22_2 := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361db1a9 : twinMatches (mkTwinData 0x361db1a9) bt_361db1a9 := mkBsTwin_theorem_helper 0x361db1a9 bt_361db1a9
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361db399 : BsTwin := { f := 0x361db399, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361db399 : twinMatches (mkTwinData 0x361db399) bt_361db399 := mkBsTwin_theorem_helper 0x361db399 bt_361db399
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361db3a7 : BsTwin := { f := 0x361db3a7, m22_0 := (0x0, 0x71717171, 0x0, 0x71717171), m22_1 := (0x0, 0x0, 0x0, 0x71717171), m22_2 := (0x71717171, 0x0, 0x71717171, 0x0), m22_3 := (0x0, 0x0, 0x71717171, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361db3a7 : twinMatches (mkTwinData 0x361db3a7) bt_361db3a7 := mkBsTwin_theorem_helper 0x361db3a7 bt_361db3a7
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x71717171, 0x0, 0x71717171, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x71717171, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361db3a9 : BsTwin := { f := 0x361db3a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361db3a9 : twinMatches (mkTwinData 0x361db3a9) bt_361db3a9 := mkBsTwin_theorem_helper 0x361db3a9 bt_361db3a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361e3131 : BsTwin := { f := 0x361e3131, m22_0 := (0x0, 0x8080808080808080, 0x0, 0x8080808080808080), m22_1 := (0x0, 0x0, 0x0, 0x8080808080808080), m22_2 := (0x8080808080808080, 0x0, 0x8080808080808080, 0x0), m22_3 := (0x0, 0x0, 0x8080808080808080, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361e3131 : twinMatches (mkTwinData 0x361e3131) bt_361e3131 := mkBsTwin_theorem_helper 0x361e3131 bt_361e3131
  (by
    rw [c0Raw_131_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_131
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x0, 0x8080808080808080)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x0, 0x8080808080808080)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_131_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_131
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_131_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_131
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x0, 0x8080808080808080)) (h := rfl)]
    rw [bsRun_step (m' := (0x8080808080808080, 0x0, 0x8080808080808080, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_131_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_131
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x8080808080808080, 0x8080808080808080, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x8080808080808080)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x8080808080808080, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361e313b : BsTwin := { f := 0x361e313b, m22_0 := (0x0, 0x707070707070707, 0x0, 0x707070707070707), m22_1 := (0x0, 0x0, 0x0, 0x707070707070707), m22_2 := (0x707070707070707, 0x0, 0x707070707070707, 0x0), m22_3 := (0x0, 0x0, 0x707070707070707, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361e313b : twinMatches (mkTwinData 0x361e313b) bt_361e313b := mkBsTwin_theorem_helper 0x361e313b bt_361e313b
  (by
    rw [c0Raw_13b_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_13b
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x0, 0x707070707070707)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x0, 0x707070707070707)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_13b_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_13b
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_13b_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_13b
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x0, 0x707070707070707)) (h := rfl)]
    rw [bsRun_step (m' := (0x707070707070707, 0x0, 0x707070707070707, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_13b_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_13b
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x707070707070707, 0x707070707070707, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x707070707070707)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x707070707070707, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361e3147 : BsTwin := { f := 0x361e3147, m22_0 := (0x0, 0x7171717171717171, 0x0, 0x7171717171717171), m22_1 := (0x0, 0x0, 0x0, 0x7171717171717171), m22_2 := (0x7171717171717171, 0x0, 0x7171717171717171, 0x0), m22_3 := (0x0, 0x0, 0x7171717171717171, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361e3147 : twinMatches (mkTwinData 0x361e3147) bt_361e3147 := mkBsTwin_theorem_helper 0x361e3147 bt_361e3147
  (by
    rw [c0Raw_147_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_147
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x0, 0x7171717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x0, 0x7171717171717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_147_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_147
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_147_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_147
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x0, 0x7171717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x7171717171717171, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_147_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_147
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x7171717171717171, 0x7171717171717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x7171717171717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x7171717171717171, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361e31a9 : BsTwin := { f := 0x361e31a9, m22_0 := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c), m22_2 := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361e31a9 : twinMatches (mkTwinData 0x361e31a9) bt_361e31a9 := mkBsTwin_theorem_helper 0x361e31a9 bt_361e31a9
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c2c2c, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_1a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_1a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c2c2c, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361e3399 : BsTwin := { f := 0x361e3399, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361e3399 : twinMatches (mkTwinData 0x361e3399) bt_361e3399 := mkBsTwin_theorem_helper 0x361e3399 bt_361e3399
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_399_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_399
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361e33a7 : BsTwin := { f := 0x361e33a7, m22_0 := (0x0, 0x71717171, 0x0, 0x71717171), m22_1 := (0x0, 0x0, 0x0, 0x71717171), m22_2 := (0x71717171, 0x0, 0x71717171, 0x0), m22_3 := (0x0, 0x0, 0x71717171, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361e33a7 : twinMatches (mkTwinData 0x361e33a7) bt_361e33a7 := mkBsTwin_theorem_helper 0x361e33a7 bt_361e33a7
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x71717171, 0x0, 0x71717171, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a7_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a7
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x71717171, 0x71717171, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x71717171)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x71717171, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bt_361e33a9 : BsTwin := { f := 0x361e33a9, m22_0 := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c), m22_1 := (0x0, 0x0, 0x0, 0x2c2c2c2c), m22_2 := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0), m22_3 := (0x0, 0x0, 0x2c2c2c2c, 0x0), h000 := (0x44444444, 0x44444444, 0x44444444, 0xcccccccc), h001 := (0x55555555, 0x55555555, 0x55555555, 0xffffffff), h010 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h011 := (0xffffffff, 0x0, 0x0, 0xffffffff), h100 := (0xcccccccc, 0x0, 0x0, 0xcccccccc), h101 := (0xffffffff, 0x0, 0x0, 0xffffffff), h110 := (0xcccccccc, 0x88888888, 0xcccccccc, 0x88888888), h111 := (0xffffffff, 0x0, 0xffffffff, 0x0) }

private theorem tm_361e33a9 : twinMatches (mkTwinData 0x361e33a9) bt_361e33a9 := mkBsTwin_theorem_helper 0x361e33a9 bt_361e33a9
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_144]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_2c4]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x2c2c2c2c, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  (by
    rw [c0Raw_3a9_eq]
    rw [bsEvalTwinW1_344]; unfold c0Raw_3a9
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x2c2c2c2c, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x0, 0x2c2c2c2c)) (h := rfl)]
    rw [bsRun_step (m' := (0x0, 0x0, 0x2c2c2c2c, 0x0)) (h := rfl)]
    rfl)
  ⟨hi_d8_0_00, hi_d8_0_01, hi_d8_0_10, hi_d8_0_11, hi_d8_1_00, hi_d8_1_01, hi_d8_1_10, hi_d8_1_11⟩

private def bts_tw3Distinct : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9]

private theorem cover_tw3Distinct_eq : coverStatsOfTwins (tw3Distinct.map mkTwinData) = (1536, 1536, 1536) := by
  have hzip : All2 twinMatches (tw3Distinct.map mkTwinData) bts_tw3Distinct := by
    unfold tw3Distinct bts_tw3Distinct; simp only [List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.nil)))
  rw [coverStats_eq_bs _ bts_tw3Distinct hzip (by unfold tw3Distinct; simp)]
  unfold bsCoverStats
  have hw0 : bsEvalW1 bts_tw3Distinct 0xc4 0 64 (0,0,0) = (384, 384, 384) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_tw3Distinct 0xc4 0 16 (0,0,0) = (192, 192, 192) from rfl]
    rw [show bsEvalW1 bts_tw3Distinct 0xc4 (0+16) 16 (192, 192, 192) = (384, 384, 384) from rfl]
    rw [show bsEvalW1 bts_tw3Distinct 0xc4 (0+16+16) 16 (384, 384, 384) = (384, 384, 384) from rfl]
    exact (show bsEvalW1 bts_tw3Distinct 0xc4 (0+16+16+16) 16 (384, 384, 384) = (384, 384, 384) from rfl)
  have hw1 : bsEvalW1 bts_tw3Distinct 0x144 0 64 (0,0,0) = (384, 384, 384) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_tw3Distinct 0x144 0 16 (0,0,0) = (192, 192, 192) from rfl]
    rw [show bsEvalW1 bts_tw3Distinct 0x144 (0+16) 16 (192, 192, 192) = (384, 384, 384) from rfl]
    rw [show bsEvalW1 bts_tw3Distinct 0x144 (0+16+16) 16 (384, 384, 384) = (384, 384, 384) from rfl]
    exact (show bsEvalW1 bts_tw3Distinct 0x144 (0+16+16+16) 16 (384, 384, 384) = (384, 384, 384) from rfl)
  have hw2 : bsEvalW1 bts_tw3Distinct 0x2c4 0 64 (0,0,0) = (384, 384, 384) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_tw3Distinct 0x2c4 0 16 (0,0,0) = (192, 192, 192) from rfl]
    rw [show bsEvalW1 bts_tw3Distinct 0x2c4 (0+16) 16 (192, 192, 192) = (384, 384, 384) from rfl]
    rw [show bsEvalW1 bts_tw3Distinct 0x2c4 (0+16+16) 16 (384, 384, 384) = (384, 384, 384) from rfl]
    exact (show bsEvalW1 bts_tw3Distinct 0x2c4 (0+16+16+16) 16 (384, 384, 384) = (384, 384, 384) from rfl)
  have hw3 : bsEvalW1 bts_tw3Distinct 0x344 0 64 (0,0,0) = (384, 384, 384) := by
    rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, bsEvalW1_add, bsEvalW1_add, bsEvalW1_add]
    rw [show bsEvalW1 bts_tw3Distinct 0x344 0 16 (0,0,0) = (192, 192, 192) from rfl]
    rw [show bsEvalW1 bts_tw3Distinct 0x344 (0+16) 16 (192, 192, 192) = (384, 384, 384) from rfl]
    rw [show bsEvalW1 bts_tw3Distinct 0x344 (0+16+16) 16 (384, 384, 384) = (384, 384, 384) from rfl]
    exact (show bsEvalW1 bts_tw3Distinct 0x344 (0+16+16+16) 16 (384, 384, 384) = (384, 384, 384) from rfl)
  dsimp only; rw [hw0, hw1, hw2, hw3]; rfl

theorem tw6_exact_support_4608 :
    let tds := tw3Distinct.map mkTwinData
    let st := coverStatsOfTwins tds
    st = (1536, 1536, 1536) ∧
    st.1 + st.2.1 + st.2.2 = 4608 ∧
    32768 - (st.1 + st.2.1 + st.2.2) = 28160 ∧
    75 * st.1 + 43 * st.2.1 + 34 * st.2.2 = 233472 ∧
    1523712 - 233472 = 1290240 ∧
    233472 * 124 = 1523712 * 19 ∧
    1290240 * 124 = 1523712 * 105 ∧
    (15322 * 124 < 19 * 100000 ∧ 19 * 100000 < 15323 * 124) ∧
    (84677 * 124 < 105 * 100000 ∧ 105 * 100000 < 84678 * 124) := by
  dsimp only; rw [cover_tw3Distinct_eq]; decide

#print axioms tw6_exact_support_4608

private theorem w2all_planes_ok (ba : Nat) (hba : ba = 0 ∨ ba = 1) (j : Nat) (hj : j < 128) (k : Nat) (hk : k < 10) :
    let a4s := if ba == 0 then w2all_0_a4 else w2all_1_a4
    let a3s := if ba == 0 then w2all_0_a3 else w2all_1_a3
    let c6s := if ba == 0 then w2all_0_c6 else w2all_1_c6
    let e8s := if ba == 0 then w2all_0_e8 else w2all_1_e8
    let e7s := if ba == 0 then w2all_0_e7 else w2all_1_e7
    let (a3, e7, c6) := chunk2Triple (w2Lit.getD j 0) ba
    bNat ((a4s.getD k 0).testBit j) = bitOf 0x358 k ∧ bNat ((a3s.getD k 0).testBit j) = bitOf a3 k ∧
    bNat ((c6s.getD k 0).testBit j) = bitOf c6 k ∧ bNat ((e8s.getD k 0).testBit j) = bitOf 0x34a k ∧
    bNat ((e7s.getD k 0).testBit j) = bitOf e7 k := by
  have h0 : (List.range' 0 128).all (fun j => (List.range' 0 10).all (fun k => let (a3, e7, c6) := chunk2Triple (w2Lit.getD j 0) 0; (bNat ((w2all_0_a4.getD k 0).testBit j) == bitOf 0x358 k) && (bNat ((w2all_0_a3.getD k 0).testBit j) == bitOf a3 k) && (bNat ((w2all_0_c6.getD k 0).testBit j) == bitOf c6 k) && (bNat ((w2all_0_e8.getD k 0).testBit j) == bitOf 0x34a k) && (bNat ((w2all_0_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 128 = ((List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16)) ++ ((List.range' 64 16 ++ List.range' 80 16) ++ (List.range' 96 16 ++ List.range' 112 16)) from by rw [show (128:Nat) = 64+64 from rfl, range'_split, show (64:Nat) = 32+32 from rfl, range'_split, range'_split, show (32:Nat) = 16+16 from rfl, range'_split, range'_split, range'_split, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩,⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩⟩
  have h1 : (List.range' 0 128).all (fun j => (List.range' 0 10).all (fun k => let (a3, e7, c6) := chunk2Triple (w2Lit.getD j 0) 1; (bNat ((w2all_1_a4.getD k 0).testBit j) == bitOf 0x358 k) && (bNat ((w2all_1_a3.getD k 0).testBit j) == bitOf a3 k) && (bNat ((w2all_1_c6.getD k 0).testBit j) == bitOf c6 k) && (bNat ((w2all_1_e8.getD k 0).testBit j) == bitOf 0x34a k) && (bNat ((w2all_1_e7.getD k 0).testBit j) == bitOf e7 k))) = true := by
    rw [show List.range' 0 128 = ((List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16)) ++ ((List.range' 64 16 ++ List.range' 80 16) ++ (List.range' 96 16 ++ List.range' 112 16)) from by rw [show (128:Nat) = 64+64 from rfl, range'_split, show (64:Nat) = 32+32 from rfl, range'_split, range'_split, show (32:Nat) = 16+16 from rfl, range'_split, range'_split, range'_split, range'_split]]
    simp only [chunk2Triple, maj10_eq_fast, List.all_append, Bool.and_eq_true]; exact ⟨⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩,⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩⟩
  rcases hba with rfl | rfl
  · simpa [Bool.and_eq_true, and_assoc] using (List.all_eq_true.1 ((List.all_eq_true.1 h0) j (by simp [List.mem_range']; omega))) k (by simp [List.mem_range']; omega)
  · simpa [Bool.and_eq_true, and_assoc] using (List.all_eq_true.1 ((List.all_eq_true.1 h1) j (by simp [List.mem_range']; omega))) k (by simp [List.mem_range']; omega)

private def bsFull32Mask (F ba : Nat) (m : Mask4) : Nat :=
  let a4s := if ba == 0 then w2all_0_a4 else w2all_1_a4
  let a3s := if ba == 0 then w2all_0_a3 else w2all_1_a3
  let c6s := if ba == 0 then w2all_0_c6 else w2all_1_c6
  let e8s := if ba == 0 then w2all_0_e8 else w2all_1_e8
  let e7s := if ba == 0 then w2all_0_e7 else w2all_1_e7
  let init := (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0)
  let m30 := bsRun M128 0 (a4s.take 8) (a3s.take 8) (c6s.take 8) (e8s.take 8) (e7s.take 8) (F / 2^22) init
  let a4_30 := a4s.getD 8 0; let a3_30 := a3s.getD 8 0; let c6_30 := c6s.getD 8 0; let e8_30 := e8s.getD 8 0; let e7_30 := e7s.getD 8 0
  let a4_31 := a4s.getD 9 0; let a3_31 := a3s.getD 9 0; let c6_31 := c6s.getD 9 0; let e8_31 := e8s.getD 9 0; let e7_31 := e7s.getD 9 0
  let chk (b30 b31 : Nat) : Nat :=
    let f30 := if b30 == 1 then M128 else 0; let f31 := if b31 == 1 then M128 else 0
    let s31 := bsStep M128 a4_30 a3_30 c6_30 e8_30 e7_30 f30 m30
    let okOne (ms : Nat) (cy bw a2 : Nat) : Nat :=
      let e6 := if (cy + a2) % 2 == 0 then c6_31 else (M128 ^^^ c6_31)
      let eq67 := M128 ^^^ (e6 ^^^ e7_31)
      let mj := if a2 == 0 then a4_31 &&& a3_31 else a4_31 ||| a3_31
      let chi := (e8_31 &&& e7_31) ||| ((M128 ^^^ e8_31) &&& e6)
      let diff := (mj ^^^ chi) ^^^ (if bw == 1 then M128 else 0)
      ms &&& (eq67 &&& (M128 ^^^ (diff ^^^ f31)))
    okOne s31.1 0 0 0 ||| okOne s31.1 0 0 1 ||| okOne s31.2.1 0 1 0 ||| okOne s31.2.1 0 1 1 |||
    okOne s31.2.2.1 1 0 0 ||| okOne s31.2.2.1 1 0 1 ||| okOne s31.2.2.2 1 1 0 ||| okOne s31.2.2.2 1 1 1
  chk 0 1 ||| chk 1 0

private theorem bsFull32Mask_bit (F ba : Nat) (m : Mask4) (j : Nat) (hba : ba = 0 ∨ ba = 1) (hj : j < 128) :
    (bsFull32Mask F ba m).testBit j = nfaChunk2Full32Ok F (w2Lit.getD j 0) ba m := by
  unfold bsFull32Mask nfaChunk2Full32Ok
  have hpl := w2all_planes_ok ba hba j hj
  have hinit : m4OfNat4 (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0) j = m := by
    rcases m with ⟨b0, b1, b2, b3⟩; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [m4OfNat4, M128_bit j hj]
  have hm30 : m4OfNat4 (bsRun M128 0 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).take 8) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).take 8) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).take 8) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).take 8) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).take 8) (F / 2^22) (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0)) j =
      nfaRunBits 8 0 0x358 (chunk2Triple (w2Lit.getD j 0) ba).1 (chunk2Triple (w2Lit.getD j 0) ba).2.2 0x34a (chunk2Triple (w2Lit.getD j 0) ba).2.1 (F / 2^22) m := by
    have h := bsRun_testBit M128 8 0 0x358 (chunk2Triple (w2Lit.getD j 0) ba).1 (chunk2Triple (w2Lit.getD j 0) ba).2.2 0x34a (chunk2Triple (w2Lit.getD j 0) ba).2.1 (F / 2^22)
      ((if ba == 0 then w2all_0_a4 else w2all_1_a4).take 8)
      ((if ba == 0 then w2all_0_a3 else w2all_1_a3).take 8)
      ((if ba == 0 then w2all_0_c6 else w2all_1_c6).take 8)
      ((if ba == 0 then w2all_0_e8 else w2all_1_e8).take 8)
      ((if ba == 0 then w2all_0_e7 else w2all_1_e7).take 8)
      (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0) j (M128_bit j hj)
      (by rcases hba with rfl | rfl
          · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
          · exact ⟨by decide, by decide, by decide, by decide, by decide⟩)
      (fun k hk => by
        have htake : ∀ (l : List Nat), (l.take 8).getD k 0 = l.getD k 0 := fun l => by
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
        have hp := hpl k (by omega); simp only [Nat.zero_add, htake]; exact hp)
    rw [hinit] at h; exact h
  have hok_bool : ∀ (a4 a3 c6 e8 e7 f31 : Bool) (cy bw a2 : Bool),
      let cyN := bNat cy; let bwN := bNat bw; let a2N := bNat a2
      let e6 := if (cyN + a2N) % 2 == 0 then c6 else !c6
      let eq67 := !(e6 ^^ e7)
      let mj := if a2N == 0 then a4 && a3 else a4 || a3
      let chi := (e8 && e7) || ((!e8) && e6)
      let diff := (mj ^^ chi) ^^ bw
      (eq67 && !(diff ^^ f31)) = (decide (nfaStepBit (bNat a4) (bNat a3) (bNat c6) (bNat e8) (bNat e7) (bNat f31) (cyN * 2 + bwN) a2N < 4) && (((a2N + bNat c6 + cyN) % 2) == bNat e7)) := by
    decide
  have hchk_eq : ∀ b30 b31, (b30 = 0 ∨ b30 = 1) → (b31 = 0 ∨ b31 = 1) →
      let a4s := if ba == 0 then w2all_0_a4 else w2all_1_a4; let a3s := if ba == 0 then w2all_0_a3 else w2all_1_a3
      let c6s := if ba == 0 then w2all_0_c6 else w2all_1_c6; let e8s := if ba == 0 then w2all_0_e8 else w2all_1_e8; let e7s := if ba == 0 then w2all_0_e7 else w2all_1_e7
      let m30 := bsRun M128 0 (a4s.take 8) (a3s.take 8) (c6s.take 8) (e8s.take 8) (e7s.take 8) (F / 2^22) (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0)
      let s31 := bsStep M128 (a4s.getD 8 0) (a3s.getD 8 0) (c6s.getD 8 0) (e8s.getD 8 0) (e7s.getD 8 0) (if b30 == 1 then M128 else 0) m30
      let okOne (ms : Nat) (cy bw a2 : Nat) := let e6 := if (cy + a2) % 2 == 0 then c6s.getD 9 0 else (M128 ^^^ c6s.getD 9 0); let eq67 := M128 ^^^ (e6 ^^^ e7s.getD 9 0); let mj := if a2 == 0 then a4s.getD 9 0 &&& a3s.getD 9 0 else a4s.getD 9 0 ||| a3s.getD 9 0; let chi := (e8s.getD 9 0 &&& e7s.getD 9 0) ||| ((M128 ^^^ e8s.getD 9 0) &&& e6); let diff := (mj ^^^ chi) ^^^ (if bw == 1 then M128 else 0); ms &&& (eq67 &&& (M128 ^^^ (diff ^^^ (if b31 == 1 then M128 else 0))))
      (okOne s31.1 0 0 0 ||| okOne s31.1 0 0 1 ||| okOne s31.2.1 0 1 0 ||| okOne s31.2.1 0 1 1 ||| okOne s31.2.2.1 1 0 0 ||| okOne s31.2.2.1 1 0 1 ||| okOne s31.2.2.2 1 1 0 ||| okOne s31.2.2.2 1 1 1).testBit j =
      let (a3, e7, c6) := chunk2Triple (w2Lit.getD j 0) ba; let m30' := nfaRunBits 8 0 0x358 a3 c6 0x34a e7 (F / 2^22) m
      let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) b30 m30'
      [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) b31 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9) := by
    intro b30 b31 hb30 hb31; dsimp only
    have hp8 := hpl 8 (by omega); have hp9 := hpl 9 (by omega)
    have hs31 : m4OfNat4 (bsStep M128 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 8 0) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 8 0) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 8 0) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 8 0) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 8 0) (if b30 == 1 then M128 else 0) (bsRun M128 0 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).take 8) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).take 8) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).take 8) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).take 8) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).take 8) (F / 2^22) (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0))) j = nfaStepMask4 (bitOf 0x358 8) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).1 8) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 8) (bitOf 0x34a 8) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 8) b30 (nfaRunBits 8 0 0x358 (chunk2Triple (w2Lit.getD j 0) ba).1 (chunk2Triple (w2Lit.getD j 0) ba).2.2 0x34a (chunk2Triple (w2Lit.getD j 0) ba).2.1 (F / 2^22) m) := by
      rw [bsStep_testBit _ _ _ _ _ _ _ _ _ (M128_bit j hj), hp8.1, hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2, hm30]
      rcases hb30 with rfl | rfl <;>
        (simp only [bNat, M128_bit j hj, Nat.zero_testBit,
          show ((0:Nat) == 1) = false from rfl, show ((1:Nat) == 1) = true from rfl,
          Bool.false_eq_true, ↓reduceIte]; rfl)
    have hbit_one : ∀ (ms : Nat) (cy bw a2 : Bool),
        let a4_9 := (if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 9 0
        let a3_9 := (if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 9 0
        let c6_9 := (if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 9 0
        let e8_9 := (if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 9 0
        let e7_9 := (if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 9 0
        let e6 := if (bNat cy + bNat a2) % 2 == 0 then c6_9 else (M128 ^^^ c6_9)
        let eq67 := M128 ^^^ (e6 ^^^ e7_9)
        let mj := if bNat a2 == 0 then a4_9 &&& a3_9 else a4_9 ||| a3_9
        let chi := (e8_9 &&& e7_9) ||| ((M128 ^^^ e8_9) &&& e6)
        let diff := (mj ^^^ chi) ^^^ (if bNat bw == 1 then M128 else 0)
        (ms &&& (eq67 &&& (M128 ^^^ (diff ^^^ (if b31 == 1 then M128 else 0))))).testBit j =
        (ms.testBit j && (decide (nfaStepBit (bitOf 0x358 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).1 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 9) (bitOf 0x34a 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 9) b31 (bNat cy * 2 + bNat bw) (bNat a2) < 4) && (((bNat a2 + bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 9 + bNat cy) % 2) == bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 9))) := by
      intro ms cy bw a2; dsimp only
      have hq := hok_bool (((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 9 0).testBit j) (((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 9 0).testBit j) (((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 9 0).testBit j) (((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 9 0).testBit j) (((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 9 0).testBit j) (b31 == 1) cy bw a2
      have hfb' : bNat (b31 == 1) = b31 := by rcases hb31 with rfl | rfl <;> rfl
      rw [hfb'] at hq
      rw [hp9.1, hp9.2.1, hp9.2.2.1, hp9.2.2.2.1, hp9.2.2.2.2] at hq
      have hq' : (let cyN := bNat cy; let bwN := bNat bw; let a2N := bNat a2;
        let e6 := if (cyN + a2N) % 2 == 0 then ((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 9 0).testBit j else !(((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 9 0).testBit j);
        let eq67 := !(e6 ^^ ((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 9 0).testBit j);
        let mj := if a2N == 0 then (((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 9 0).testBit j && ((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 9 0).testBit j) else (((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 9 0).testBit j || ((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 9 0).testBit j);
        let chi := (((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 9 0).testBit j && ((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 9 0).testBit j) || ((!(((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 9 0).testBit j)) && e6);
        let diff := (mj ^^ chi) ^^ bw;
        (eq67 && !(diff ^^ (b31 == 1)))) =
        (decide (nfaStepBit (bitOf 0x358 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).1 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 9) (bitOf 0x34a 9) (bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 9) b31 (bNat cy * 2 + bNat bw) (bNat a2) < 4) && (((bNat a2 + bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.2 9 + bNat cy) % 2) == bitOf (chunk2Triple (w2Lit.getD j 0) ba).2.1 9)) := hq
      rw [← hq']
      cases cy <;> cases bw <;> cases a2 <;> rcases hb31 with rfl | rfl <;>
        simp only [bNat, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, M128_bit j hj,
                   Bool.true_xor, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                   Nat.add_zero, Nat.zero_add, show (0 == 1) = false from rfl, show (1 == 0) = false from rfl]
    let s31 := bsStep M128 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).getD 8 0) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).getD 8 0) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).getD 8 0) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).getD 8 0) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).getD 8 0) (if b30 == 1 then M128 else 0) (bsRun M128 0 ((if ba == 0 then w2all_0_a4 else w2all_1_a4).take 8) ((if ba == 0 then w2all_0_a3 else w2all_1_a3).take 8) ((if ba == 0 then w2all_0_c6 else w2all_1_c6).take 8) ((if ba == 0 then w2all_0_e8 else w2all_1_e8).take 8) ((if ba == 0 then w2all_0_e7 else w2all_1_e7).take 8) (F / 2^22) (if m.1 then M128 else 0, if m.2.1 then M128 else 0, if m.2.2.1 then M128 else 0, if m.2.2.2 then M128 else 0))
    have h000 := hbit_one s31.1 false false false; have h001 := hbit_one s31.1 false false true
    have h010 := hbit_one s31.2.1 false true false; have h011 := hbit_one s31.2.1 false true true
    have h100 := hbit_one s31.2.2.1 true false false; have h101 := hbit_one s31.2.2.1 true false true
    have h110 := hbit_one s31.2.2.2 true true false; have h111 := hbit_one s31.2.2.2 true true true
    simp only [bNat, ↓reduceIte, Bool.false_eq_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero,
      show (0 + 0) % 2 = 0 from rfl, show (0 + 1) % 2 = 1 from rfl,
      show ((0:Nat) == 0) = true from rfl, show ((0:Nat) == 1) = false from rfl,
      show ((1:Nat) == 0) = false from rfl, show ((1:Nat) == 1) = true from rfl] at h000 h001 h010 h011 h100 h101 h110 h111
    simp only [Nat.testBit_or, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero,
      show (0 + 0) % 2 = 0 from rfl, show (0 + 1) % 2 = 1 from rfl,
      show ((0:Nat) == 0) = true from rfl, show ((0:Nat) == 1) = false from rfl,
      show ((1:Nat) == 0) = false from rfl, show ((1:Nat) == 1) = true from rfl]
    dsimp only [s31] at h000 h001 h010 h011 h100 h101 h110 h111
    rw [h000, h001, h010, h011, h100, h101, h110, h111]
    simp only [List.any_cons, List.any_nil, Bool.or_false, m4Get]
    have hs0 := congrArg (·.1) hs31; have hs1 := congrArg (·.2.1) hs31; have hs2 := congrArg (·.2.2.1) hs31; have hs3 := congrArg (·.2.2.2) hs31
    dsimp only [m4OfNat4] at hs0 hs1 hs2 hs3
    rw [hs0, hs1, hs2, hs3]
    simp only [Bool.and_or_distrib_left, Bool.or_assoc,
      show (0 : Nat) / 2 = 0 from rfl, show (2 : Nat) / 2 = 1 from rfl,
      Nat.add_zero, Nat.zero_add]
  rw [Nat.testBit_or, hchk_eq 0 1 (Or.inl rfl) (Or.inr rfl), hchk_eq 1 0 (Or.inr rfl) (Or.inl rfl)]
  have hne_rw : ∀ (a3 e7 c6 : Nat) (m30 : Mask4),
      ((let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) 0 m30
        [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) 1 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9)) ||
       (let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) 1 m30
        [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) 0 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9))) =
      if !m4NonEmpty m30 then false else
      ((let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) 0 m30
        [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) 1 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9)) ||
       (let step30 := nfaStepMask4 (bitOf 0x358 8) (bitOf a3 8) (bitOf c6 8) (bitOf 0x34a 8) (bitOf e7 8) 1 m30
        [0,1,2,3].any fun s31 => m4Get step30 s31 && [0,1].any fun a2_31 => (nfaStepBit (bitOf 0x358 9) (bitOf a3 9) (bitOf c6 9) (bitOf 0x34a 9) (bitOf e7 9) 0 s31 a2_31 < 4) && (((a2_31 + bitOf c6 9 + s31 / 2) % 2) == bitOf e7 9))) := by
    intro a3 e7 c6 m30
    cases hne : m4NonEmpty m30
    · have hem := m4Empty_of_not_nonEmpty _ hne
      rw [hem]; simp [m4Get, m4Empty, nfaStepMask4]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hct : chunk2Triple (w2Lit.getD j 0) ba with ⟨a3, e7, c6⟩
  dsimp only
  exact hne_rw a3 e7 c6 _

private def f32KeyMask (ba : Nat) (m22a m22b m22c : Mask4) : Nat :=
  (if m4NonEmpty m22a then bsFull32Mask 0x359db3a9 ba m22a else 0) |||
  (if m4NonEmpty m22b then bsFull32Mask 0x35ddb3a9 ba m22b else 0) |||
  (if m4NonEmpty m22c then bsFull32Mask 0x361db3a9 ba m22c else 0)

private theorem fold_cnt_eq (mask : Nat) (bad : Nat) (hbad : ∀ j, j < 128 → (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) = bad.testBit j)
    (hdisj : mask &&& bad = 0) :
    (List.range' 0 128).foldl (fun c j => if mask.testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0 = 0 := by
  have hg : ∀ (l : List Nat), (∀ j ∈ l, j < 128) → l.foldl (fun c j => if mask.testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0 = 0 := fun l => by
    induction l with | nil => intro _; rfl | cons j js ih =>
      intro hl; simp only [List.foldl_cons, hbad j (hl j (by simp))]
      have hz : (mask.testBit j && bad.testBit j) = false := by rw [← Nat.testBit_and, hdisj, Nat.zero_testBit]
      rw [hz]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (fun x hx => hl x (by simp [hx]))
  exact hg (List.range' 0 128) (fun x hx => by simp [List.mem_range'] at hx; omega)

private theorem bad27_mask_ok : ∀ j, j < 128 → (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) = (0xf000f000f000f000f000f000f000f00 : Nat).testBit j := by
  intro j hj
  have hchk : (List.range' 0 128).all (fun j => (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) == (0xf000f000f000f000f000f000f000f00 : Nat).testBit j) = true := by
    rw [show List.range' 0 128 = ((List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16)) ++ ((List.range' 64 16 ++ List.range' 80 16) ++ (List.range' 96 16 ++ List.range' 112 16)) from by rw [show (128:Nat) = 64+64 from rfl, range'_split, show (64:Nat) = 32+32 from rfl, range'_split, range'_split, show (32:Nat) = 16+16 from rfl, range'_split, range'_split, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩,⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩⟩
  simpa using (List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega)

private theorem f32_k0_mask : f32KeyMask 0 (false, true, false, true) (false, true, false, true) (false, true, false, true) = 0xf0fff0fff0fff0fff0fff0fff0fff0ff := by decide

private theorem f32_k0_cnt : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j then c + 1 else c) 0 = 96 := by
  have hadd : ∀ (l : List Nat) (a : Nat), l.foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j then c + 1 else c) a = a + l.foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j then c + 1 else c) 0 := fun l => by
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons]
      by_cases hx : (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit x = true
      · simp only [hx, ↓reduceIte]; rw [ih (a + 1), ih 1]; omega
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]; exact ih a
  rw [show List.range' 0 128 = (List.range' 0 32 ++ List.range' 32 32) ++ (List.range' 64 32 ++ List.range' 96 32) from by rw [show (128:Nat) = 64+64 from rfl, range'_split, show (64:Nat) = 32+32 from rfl, range'_split, range'_split]]
  simp only [List.foldl_append]; rw [hadd, hadd, hadd]; decide

private theorem f32_k0_bad : (List.range' 0 128).foldl (fun c j => if (0xf0fff0fff0fff0fff0fff0fff0fff0ff : Nat).testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0 = 0 := fold_cnt_eq 0xf0fff0fff0fff0fff0fff0fff0fff0ff 0xf000f000f000f000f000f000f000f00 bad27_mask_ok (by decide)

private theorem f32_k1_mask : f32KeyMask 0 (false, false, false, true) (false, false, false, true) (false, false, false, true) = 0xf0fff0fff0fff0fff0fff0fff0fff0ff := by decide

private theorem f32_k2_mask : f32KeyMask 1 (true, false, true, false) (true, false, true, false) (true, false, true, false) = 0xf0fff0fff0fff0fff0fff0fff0fff0ff := by decide

private theorem f32_k3_mask : f32KeyMask 1 (false, false, true, false) (false, false, true, false) (false, false, true, false) = 0xf0fff0fff0fff0fff0fff0fff0fff0ff := by decide

private theorem foldl_cnt_add (p : Nat → Bool) (l : List Nat) (a : Nat) :
    l.foldl (fun c j => if p j then c + 1 else c) a =
    a + l.foldl (fun c j => if p j then c + 1 else c) 0 := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, Nat.add_zero]
  | cons j js ih =>
    simp only [List.foldl_cons]
    cases p j
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih a
    · simp only [↓reduceIte]; rw [ih (a + 1), ih 1]; omega

private theorem foldl_cnt_bad_eq (p : Nat → Bool) (mask : Nat) (l : List Nat) (a : Nat × Nat)
    (hchk : ∀ j ∈ l, p j = mask.testBit j) :
    l.foldl (fun (cnt, bad) j =>
      if p j then (cnt + 1, if bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1 then bad + 1 else bad)
      else (cnt, bad)) a =
    (a.1 + l.foldl (fun c j => if mask.testBit j then c + 1 else c) 0,
     a.2 + l.foldl (fun c j => if mask.testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0) := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, Nat.add_zero]
  | cons j js ih =>
    simp only [List.foldl_cons]
    have hj := hchk j (List.mem_cons_self)
    have hjs : ∀ x ∈ js, p x = mask.testBit x := fun x hx => hchk x (List.mem_cons_of_mem j hx)
    rw [hj]
    cases hm : mask.testBit j <;> cases hb : (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) <;>
      simp only [Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte]
    · exact ih a hjs
    · exact ih a hjs
    · rw [ih (a.1 + 1, a.2) hjs, foldl_cnt_add (fun x => mask.testBit x) js 1]
      exact Prod.ext (by omega) rfl
    · rw [ih (a.1 + 1, a.2 + 1) hjs,
          foldl_cnt_add (fun x => mask.testBit x) js 1,
          foldl_cnt_add (fun x => mask.testBit x && (bitOf (w2Lit.getD x 0) 3 == 0 && bitOf (w2Lit.getD x 0) 5 == 1)) js 1]
      exact Prod.ext (by omega) (by omega)

private theorem tw6_full32_hmask_eq (w0 w1 : Nat) (acc : Nat × Nat) :
    w2List.foldl (fun (cnt, bad27) w2 => if (tw3Distinct.any fun F => let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0; let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0; if !m4NonEmpty m12 then false else let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0; let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) m12; if !m4NonEmpty m22 then false else nfaChunk2Full32Ok F w2 ba22 m22) then (cnt + 1, if bitOf w2 3 == 0 && bitOf w2 5 == 1 then bad27 + 1 else bad27) else (cnt, bad27)) acc =
    let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0; let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 m4Init0; let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0
    let mask := f32KeyMask ba22 (nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (0x359db3a9 / 2^12) m12) (nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (0x35ddb3a9 / 2^12) m12) (nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (0x361db3a9 / 2^12) m12)
    (acc.1 + (List.range' 0 128).foldl (fun c j => if mask.testBit j then c + 1 else c) 0,
     acc.2 + (List.range' 0 128).foldl (fun c j => if mask.testBit j && (bitOf (w2Lit.getD j 0) 3 == 0 && bitOf (w2Lit.getD j 0) 5 == 1) then c + 1 else c) 0) := by
  have hmap : w2List = (List.range' 0 128).map (fun j => w2Lit.getD j 0) := by
    rw [w2List_eq]; decide
  rw [hmap, List.foldl_map]
  rcases hc0 : chunk0Triple w0 with ⟨a3_0, e7_0, c6_0, br0⟩
  have hba : (if 0x281 < w1 then 1 else 0) = 0 ∨ (if 0x281 < w1 then 1 else 0) = 1 := by
    split <;> omega
  have h12 : ∀ F, F % 4096 = 0x3a9 →
      nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0 =
      nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 m4Init0 := fun F hF => by
    rw [nfaRunBits_mod_fib 12, nfaRunBits_mod_fib 12 _ _ _ _ _ 0x3a9]; simp [show 2^12 = 4096 from rfl, hF]
  apply foldl_cnt_bad_eq
  intro j hj_mem
  have hj : j < 128 := by simp [List.mem_range'] at hj_mem; omega
  unfold tw3Distinct f32KeyMask chunk1Triple; dsimp only
  simp only [List.any_cons, List.any_nil, Bool.or_false, Nat.testBit_or,
    h12 0x359db3a9 rfl, h12 0x35ddb3a9 rfl, h12 0x361db3a9 rfl]
  have hb_f : ∀ F m22,
      (if m4NonEmpty m22 then bsFull32Mask F (if 0x281 < w1 then 1 else 0) m22 else 0).testBit j =
      (if !m4NonEmpty m22 then false else nfaChunk2Full32Ok F (w2Lit.getD j 0) (if 0x281 < w1 then 1 else 0) m22) := fun F m22 => by
    cases m4NonEmpty m22
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.zero_testBit]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, bsFull32Mask_bit F _ m22 j hba hj]
  rw [hb_f, hb_f, hb_f]
  cases hne : m4NonEmpty (nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 0x3a9 m4Init0)
  · have hem := m4Empty_of_not_nonEmpty _ hne
    rw [hem, nfaRunBits_empty, nfaRunBits_empty, nfaRunBits_empty]
    simp only [m4NonEmpty, m4Empty, Bool.not_false, ↓reduceIte, Bool.or_self]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_assoc]

private theorem tw6_hok0 :
    w0List.filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0)) =
    [2, 3, 5, 18, 19, 21, 258, 259, 261, 274, 275, 277] := by
  have hmap : w0List = (List.range' 0 64).map (fun j => w0Lit.getD j 0) := by
    rw [w0List_eq]; decide
  have hbit : ∀ j, j < 64 →
      m4NonEmpty (nfaChunk0 0x3a9 (w0Lit.getD j 0)) = (0x2c2c2c2c : Nat).testBit j := fun j hj => by
    have h := bsMkC0_bit 0x3a9 j hj
    rw [show (0x3a9 % 4096 : Nat) = 0x3a9 from rfl, c0Raw_3a9_eq] at h
    rw [← h]
    unfold c0Raw_3a9 m4OfNat4 m4NonEmpty
    simp only [Nat.zero_testBit, Bool.false_or, Bool.or_false, Bool.or_self]
  have hfilt : ∀ (l : List Nat), (∀ j ∈ l, j < 64) →
      (l.map (fun j => w0Lit.getD j 0)).filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0)) =
      (l.filter (fun j => (0x2c2c2c2c : Nat).testBit j)).map (fun j => w0Lit.getD j 0) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j js ih =>
      intro hl
      have hj := hbit j (hl j List.mem_cons_self)
      have hjs := ih (fun x hx => hl x (List.mem_cons_of_mem j hx))
      simp only [List.map_cons, List.filter_cons, hj]
      cases (0x2c2c2c2c : Nat).testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte, hjs]
      · simp only [↓reduceIte, List.map_cons, hjs]
  rw [hmap, hfilt (List.range' 0 64) (fun x hx => by simp [List.mem_range'] at hx; omega)]
  have hr : (List.range' 0 64).filter (fun j => (0x2c2c2c2c : Nat).testBit j) =
      [2, 3, 5, 10, 11, 13, 18, 19, 21, 26, 27, 29] := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.filter_append]
    rw [show (List.range' 0 16).filter (fun j => (0x2c2c2c2c : Nat).testBit j) = [2, 3, 5, 10, 11, 13] from rfl]
    rw [show (List.range' 16 16).filter (fun j => (0x2c2c2c2c : Nat).testBit j) = [18, 19, 21, 26, 27, 29] from rfl]
    rw [show (List.range' 32 16).filter (fun j => (0x2c2c2c2c : Nat).testBit j) = [] from rfl]
    rw [show (List.range' 48 16).filter (fun j => (0x2c2c2c2c : Nat).testBit j) = [] from rfl]
    rfl
  rw [hr]; rfl

private theorem tw6_hw0_j (w0 : Nat)
    (hw0 : w0 ∈ [2, 3, 5, 18, 19, 21, 258, 259, 261, 274, 275, 277]) :
    ∃ j, j < 64 ∧ w0Lit.getD j 0 = w0 ∧ (0x2c2c2c2c : Nat).testBit j = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0
  rcases hw0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by omega, rfl, rfl⟩
  · exact ⟨3, by omega, rfl, rfl⟩
  · exact ⟨5, by omega, rfl, rfl⟩
  · exact ⟨10, by omega, rfl, rfl⟩
  · exact ⟨11, by omega, rfl, rfl⟩
  · exact ⟨13, by omega, rfl, rfl⟩
  · exact ⟨18, by omega, rfl, rfl⟩
  · exact ⟨19, by omega, rfl, rfl⟩
  · exact ⟨21, by omega, rfl, rfl⟩
  · exact ⟨26, by omega, rfl, rfl⟩
  · exact ⟨27, by omega, rfl, rfl⟩
  · exact ⟨29, by omega, rfl, rfl⟩

private theorem tw6_k_c4 :
    nfaRunBits 10 0 0x142 (chunk1Triple 0xc4 1).1 (chunk1Triple 0xc4 1).2.2.1 0x308 (chunk1Triple 0xc4 1).2.1 0x1db (false, true, true, false) = (false, true, false, true) := rfl

private theorem tw6_k_144 :
    nfaRunBits 10 0 0x142 (chunk1Triple 0x144 1).1 (chunk1Triple 0x144 1).2.2.1 0x308 (chunk1Triple 0x144 1).2.1 0x1db (false, true, true, false) = (false, false, false, true) := rfl

private theorem tw6_k_2c4 :
    nfaRunBits 10 0 0x142 (chunk1Triple 0x2c4 1).1 (chunk1Triple 0x2c4 1).2.2.1 0x308 (chunk1Triple 0x2c4 1).2.1 0x1db (false, true, true, false) = (true, false, true, false) := rfl

private theorem tw6_k_344 :
    nfaRunBits 10 0 0x142 (chunk1Triple 0x344 1).1 (chunk1Triple 0x344 1).2.2.1 0x308 (chunk1Triple 0x344 1).2.1 0x1db (false, true, true, false) = (false, false, true, false) := rfl

private theorem tw6_full32_hw0_step (w0 : Nat) (acc : Nat × Nat)
    (hw0 : w0 ∈ [2, 3, 5, 18, 19, 21, 258, 259, 261, 274, 275, 277]) :
    w1List.foldl (fun acc1 w1 =>
      w2List.foldl (fun (cnt, bad27) w2 =>
        if (tw3Distinct.any fun F =>
          let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0
          let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0
          if !m4NonEmpty m12 then false
          else
            let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0
            let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) m12
            if !m4NonEmpty m22 then false
            else nfaChunk2Full32Ok F w2 ba22 m22) then
          (cnt + 1, if bitOf w2 3 == 0 && bitOf w2 5 == 1 then bad27 + 1 else bad27)
        else (cnt, bad27)) acc1) acc = (acc.1 + 384, acc.2) := by
  rcases tw6_hw0_j w0 hw0 with ⟨j, hj, hwj, htb⟩
  have hm12 : nfaRunBits 12 0 0x19a (chunk0Triple w0).1 (chunk0Triple w0).2.2.1 0x3b0 (chunk0Triple w0).2.1 0x3a9 m4Init0 = (false, true, true, false) := by
    have h := bsMkC0_bit 0x3a9 j hj
    unfold nfaChunk0 at h; dsimp only at h
    rw [show (0x3a9 % 4096 : Nat) = 0x3a9 from rfl, c0Raw_3a9_eq, hwj] at h
    rw [← h]; unfold c0Raw_3a9 m4OfNat4
    have ht0 : (0x0 : Nat).testBit j = false := Nat.zero_testBit j
    have ht1 : (0x2c2c2c2c : Nat).testBit j = true := htb
    simp only [ht0, ht1]
  have hbr1 : (chunk0Triple w0).2.2.2 = 1 := by
    have h := w0_br_ok j hj; rw [hwj] at h
    have h32 : (0xffffffff : Nat).testBit j = true := by
      have hlt : j < 32 := by
        have hpow : (0x2c2c2c2c : Nat) < 2^32 := by
          rw [show (2^32 : Nat) = 4294967296 from rfl]; omega
        by_cases hge : j < 32
        · exact hge
        · have hbig : (0x2c2c2c2c : Nat) < 2^j := Nat.lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by omega) (by omega))
          have hfalse := Nat.testBit_lt_two_pow hbig
          rw [hfalse] at htb; cases htb
      have hm := Nat.testBit_two_pow_sub_one 32 j
      simpa only [show (2^32 - 1 : Nat) = 0xffffffff from rfl, hlt, decide_true] using hm
    rw [h32] at h
    exact eq_of_beq (by simpa only [bNat, ↓reduceIte] using h.symm)
  have h10_mod : ∀ a3 c6 e7 F, F % 1024 = 0x1db →
      nfaRunBits 10 0 0x142 a3 c6 0x308 e7 F (false, true, true, false) =
      nfaRunBits 10 0 0x142 a3 c6 0x308 e7 0x1db (false, true, true, false) := by
    intro a3 c6 e7 F hF
    rw [nfaRunBits_mod_fib 10, nfaRunBits_mod_fib 10 _ _ _ _ _ 0x1db]
    rw [show (2^10 : Nat) = 1024 from rfl, hF]
  rw [w1List_eq]; simp only [List.foldl_cons, List.foldl_nil, tw6_full32_hmask_eq]
  rw [hm12, hbr1]
  simp only [
    h10_mod _ _ _ (0x359db3a9 / 2^12) rfl,
    h10_mod _ _ _ (0x35ddb3a9 / 2^12) rfl,
    h10_mod _ _ _ (0x361db3a9 / 2^12) rfl,
    tw6_k_c4, tw6_k_144, tw6_k_2c4, tw6_k_344,
    show (chunk1Triple 0xc4 1).2.2.2 = 0 from rfl,
    show (chunk1Triple 0x144 1).2.2.2 = 0 from rfl,
    show (chunk1Triple 0x2c4 1).2.2.2 = 1 from rfl,
    show (chunk1Triple 0x344 1).2.2.2 = 1 from rfl,
    f32_k0_mask, f32_k1_mask, f32_k2_mask, f32_k3_mask, f32_k0_cnt, f32_k0_bad]
  exact Prod.ext (by omega) (by omega)

private theorem tw6_foldl_eq (l : List Nat) (acc : Nat × Nat)
    (hl : ∀ w0 ∈ l, w0 ∈ [2, 3, 5, 18, 19, 21, 258, 259, 261, 274, 275, 277]) :
    l.foldl (fun acc w0 =>
      w1List.foldl (fun acc1 w1 =>
        w2List.foldl (fun (cnt, bad27) w2 =>
          if (tw3Distinct.any fun F =>
            let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0
            let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0
            if !m4NonEmpty m12 then false
            else
              let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0
              let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) m12
              if !m4NonEmpty m22 then false
              else nfaChunk2Full32Ok F w2 ba22 m22) then
            (cnt + 1, if bitOf w2 3 == 0 && bitOf w2 5 == 1 then bad27 + 1 else bad27)
          else (cnt, bad27)) acc1) acc) acc = (acc.1 + 384 * l.length, acc.2) := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
  | cons w0 ws ih =>
    rw [List.foldl_cons, tw6_full32_hw0_step w0 acc (hl w0 List.mem_cons_self),
        ih _ (fun x hx => hl x (List.mem_cons_of_mem w0 hx))]
    simp only [List.length_cons]
    exact Prod.ext (by omega) rfl

theorem tw6_full32_e6e7_and_b27_skew_4608 :
    let ok0 := w0List.filter (fun w0 => m4NonEmpty (nfaChunk0 0x3a9 w0))
    let check (w0 w1 w2 : Nat) : Bool :=
      tw3Distinct.any fun F =>
        let (a3_0, e7_0, c6_0, br0) := chunk0Triple w0
        let m12 := nfaRunBits 12 0 0x19a a3_0 c6_0 0x3b0 e7_0 F m4Init0
        if !m4NonEmpty m12 then false
        else
          let (a3_1, e7_1, c6_1, ba22) := chunk1Triple w1 br0
          let m22 := nfaRunBits 10 0 0x142 a3_1 c6_1 0x308 e7_1 (F / 2^12) m12
          if !m4NonEmpty m22 then false
          else nfaChunk2Full32Ok F w2 ba22 m22
    let allRes := ok0.foldl (fun acc w0 =>
      w1List.foldl (fun acc1 w1 =>
        w2List.foldl (fun (cnt, bad27) w2 =>
          if check w0 w1 w2 then
            (cnt + 1, if bitOf w2 3 == 0 && bitOf w2 5 == 1 then bad27 + 1 else bad27)
          else (cnt, bad27)) acc1) acc) (0, 0)
    allRes = (4608, 0) := by
  dsimp only
  rw [tw6_hok0, tw6_foldl_eq _ _ (fun _ h => h)]
  rfl

#print axioms tw6_full32_e6e7_and_b27_skew_4608

private def rowOr4 (a b : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  (a.1 ||| b.1, a.2.1 ||| b.2.1, a.2.2.1 ||| b.2.2.1, a.2.2.2 ||| b.2.2.2)

private def specEvalRow (specs : List (Nat × (Nat × Nat × Nat × Nat))) (j : Nat) : Nat × Nat × Nat × Nat :=
  specs.foldl (fun a (M, v) => if M.testBit j then rowOr4 a v else a) (0, 0, 0, 0)

private def btMatchSpec (bt : BsTwin) (ba w1 : Nat) (sp : Nat × (Nat × Nat × Nat × Nat)) : Bool :=
  let mt := btM22 bt w1
  let M := sp.1
  let v := sp.2
  let okSlot (x : Nat) := (x == 0) || (x == M)
  let mc := (mt.1 != 0, mt.2.1 != 0, mt.2.2.1 != 0, mt.2.2.2 != 0)
  okSlot mt.1 && okSlot mt.2.1 && okSlot mt.2.2.1 && okSlot mt.2.2.2 &&
  (applyHi4Fast mc (btHi bt ba 0 0) == v.1) &&
  (applyHi4Fast mc (btHi bt ba 0 1) == v.2.1) &&
  (applyHi4Fast mc (btHi bt ba 1 0) == v.2.2.1) &&
  (applyHi4Fast mc (btHi bt ba 1 1) == v.2.2.2) &&
  (v.1 < 4294967296) && (v.2.1 < 4294967296) && (v.2.2.1 < 4294967296) && (v.2.2.2 < 4294967296)

private def bsMatchesSpecs : List BsTwin → Nat → Nat → List (Nat × (Nat × Nat × Nat × Nat)) → Bool
  | [], _, _, [] => true
  | bt :: bts, ba, w1, sp :: sps => btMatchSpec bt ba w1 sp && bsMatchesSpecs bts ba w1 sps
  | _, _, _, _ => false

private theorem lor_lt_two_pow_32 {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : a ||| b < 4294967296 :=
  Nat.or_lt_two_pow (show a < 2^32 from ha) (show b < 2^32 from hb)

private theorem bsEvalRow_fold_eq_specs (bts : List BsTwin) (ba w1 j : Nat)
    (sps : List (Nat × (Nat × Nat × Nat × Nat)))
    (acc : Nat × Nat × Nat × Nat)
    (hacc : acc.1 < 4294967296 ∧ acc.2.1 < 4294967296 ∧ acc.2.2.1 < 4294967296 ∧ acc.2.2.2 < 4294967296)
    (hm : bsMatchesSpecs bts ba w1 sps = true) :
    bts.foldl (fun (a00, a01, a10, a11) bt =>
      let m := m4OfNat4 (btM22 bt w1) j
      if !m4NonEmpty m then (a00, a01, a10, a11)
      else ((a00 ||| applyHi4Fast m (btHi bt ba 0 0)) % 2^32,
            (a01 ||| applyHi4Fast m (btHi bt ba 0 1)) % 2^32,
            (a10 ||| applyHi4Fast m (btHi bt ba 1 0)) % 2^32,
            (a11 ||| applyHi4Fast m (btHi bt ba 1 1)) % 2^32)) acc =
    sps.foldl (fun a (M, v) => if M.testBit j then rowOr4 a v else a) acc := by
  induction bts generalizing sps acc with
  | nil =>
    cases sps with
    | nil => rfl
    | cons _ _ => simp [bsMatchesSpecs] at hm
  | cons bt bts ih =>
    cases sps with
    | nil => simp [bsMatchesSpecs] at hm
    | cons sp sps =>
      simp only [bsMatchesSpecs, Bool.and_eq_true] at hm
      rcases hm with ⟨hbt, hrest⟩
      rcases sp with ⟨M, ⟨v0, v1, v2, v3⟩⟩
      simp only [btMatchSpec, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hbt
      rcases hbt with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hv0⟩, hv1⟩, hv2⟩, hv3⟩, hl0⟩, hl1⟩, hl2⟩, hl3⟩
      rcases acc with ⟨a0, a1, a2, a3⟩
      simp only [List.foldl_cons]
      have hslot : ∀ x, (x = 0 ∨ x = M) → x.testBit j = (if M.testBit j then (x != 0) else false) := by
        intro x hx
        rcases hx with h0 | hM
        · rw [h0]; cases M.testBit j <;> simp [Nat.zero_testBit]
        · rw [hM]; cases hMj : M.testBit j
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
            by_cases hM0 : M = 0
            · rw [hM0, Nat.zero_testBit] at hMj; cases hMj
            · simp [hM0]
      have hm_eq : m4OfNat4 (btM22 bt w1) j =
          if M.testBit j then ((btM22 bt w1).1 != 0, (btM22 bt w1).2.1 != 0, (btM22 bt w1).2.2.1 != 0, (btM22 bt w1).2.2.2 != 0)
          else (false, false, false, false) := by
        unfold m4OfNat4
        rw [hslot _ hs1, hslot _ hs2, hslot _ hs3, hslot _ hs4]
        cases M.testBit j <;> rfl
      rw [hm_eq]
      cases hMj : M.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte, m4NonEmpty, Bool.or_self, Bool.not_false]
        exact ih sps (a0, a1, a2, a3) hacc hrest
      · simp only [↓reduceIte]
        by_cases hne : m4NonEmpty ((btM22 bt w1).1 != 0, (btM22 bt w1).2.1 != 0, (btM22 bt w1).2.2.1 != 0, (btM22 bt w1).2.2.2 != 0) = true
        · simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv0, hv1, hv2, hv3, rowOr4]
          have h0 : a0 ||| v0 < 4294967296 := lor_lt_two_pow_32 hacc.1 hl0
          have h1 : a1 ||| v1 < 4294967296 := lor_lt_two_pow_32 hacc.2.1 hl1
          have h2 : a2 ||| v2 < 4294967296 := lor_lt_two_pow_32 hacc.2.2.1 hl2
          have h3 : a3 ||| v3 < 4294967296 := lor_lt_two_pow_32 hacc.2.2.2 hl3
          rw [show (2^32 : Nat) = 4294967296 from rfl,
              Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
          exact ih sps (a0 ||| v0, a1 ||| v1, a2 ||| v2, a3 ||| v3) ⟨h0, h1, h2, h3⟩ hrest
        · have hem := m4Empty_of_not_nonEmpty _ (Bool.eq_false_iff.mpr hne)
          have h0s : v0 = 0 := by rw [← hv0, hem]; simp [applyHi4Fast, m4Empty]
          have h1s : v1 = 0 := by rw [← hv1, hem]; simp [applyHi4Fast, m4Empty]
          have h2s : v2 = 0 := by rw [← hv2, hem]; simp [applyHi4Fast, m4Empty]
          have h3s : v3 = 0 := by rw [← hv3, hem]; simp [applyHi4Fast, m4Empty]
          have hnf : m4NonEmpty ((btM22 bt w1).1 != 0, (btM22 bt w1).2.1 != 0, (btM22 bt w1).2.2.1 != 0, (btM22 bt w1).2.2.2 != 0) = false := Bool.eq_false_iff.mpr hne
          simp only [hnf, Bool.not_false, ↓reduceIte, h0s, h1s, h2s, h3s, rowOr4, Nat.or_zero]
          exact ih sps (a0, a1, a2, a3) hacc hrest

private def pcEvalW1 (rowFn : Nat → Nat × Nat × Nat × Nat) (w1 lo k : Nat) (acc : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let b19 := bitOf w1 7
  match k with
  | 0 => acc
  | n + 1 =>
    let w0 := w0Lit.getD lo 0; let b1 := bitOf w0 1; let b10 := bitOf w0 10
    let r := rowFn lo
    let p0 := (b1 + b19) % 2; let p1 := (b1 + b19 + 1) % 2
    let addC (t c z cnt b25 p : Nat) := if b10 == b25 then (t, c, z + cnt) else if p == 1 then (t + cnt, c, z) else (t, c + cnt, z)
    let (t1, c1, z1) := addC acc.1 acc.2.1 acc.2.2 (pc32 r.1) 0 p0
    let (t2, c2, z2) := addC t1 c1 z1 (pc32 r.2.1) 1 p0
    let (t3, c3, z3) := addC t2 c2 z2 (pc32 r.2.2.1) 0 p1
    let (t4, c4, z4) := addC t3 c3 z3 (pc32 r.2.2.2) 1 p1
    pcEvalW1 rowFn w1 (lo + 1) n (t4, c4, z4)

private theorem pcEvalW1_add (rowFn : Nat → Nat × Nat × Nat × Nat) (w1 lo k1 k2 : Nat) (acc : Nat × Nat × Nat) :
    pcEvalW1 rowFn w1 lo (k1 + k2) acc = pcEvalW1 rowFn w1 (lo + k1) k2 (pcEvalW1 rowFn w1 lo k1 acc) := by
  induction k1 generalizing lo acc with
  | zero => simp [pcEvalW1]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 from by omega]
    simp only [pcEvalW1]
    rw [ih (lo + 1), show lo + 1 + k1 = lo + (k1 + 1) from by omega]

private def fastEvalW1 (pcFn : Nat → Nat × Nat × Nat × Nat) (b19 lo k : Nat) (acc : Nat × Nat × Nat) : Nat × Nat × Nat :=
  match k with
  | 0 => acc
  | n + 1 =>
    let b1 := (lo / 2) % 2; let b10 := lo / 32
    let p := pcFn lo
    let p0 := (b1 + b19) % 2; let p1 := (b1 + b19 + 1) % 2
    let addC (t c z cnt b25 pr : Nat) := if b10 == b25 then (t, c, z + cnt) else if pr == 1 then (t + cnt, c, z) else (t, c + cnt, z)
    let (t1, c1, z1) := addC acc.1 acc.2.1 acc.2.2 p.1 0 p0
    let (t2, c2, z2) := addC t1 c1 z1 p.2.1 1 p0
    let (t3, c3, z3) := addC t2 c2 z2 p.2.2.1 0 p1
    let (t4, c4, z4) := addC t3 c3 z3 p.2.2.2 1 p1
    fastEvalW1 pcFn b19 (lo + 1) n (t4, c4, z4)

private theorem w0Lit_b1_b10 : ∀ lo, lo < 64 →
    bitOf (w0Lit.getD lo 0) 1 = (lo / 2) % 2 ∧ bitOf (w0Lit.getD lo 0) 10 = lo / 32 := by
  intro lo hlo
  have hc : (List.range' 0 64).all (fun i =>
      (bitOf (w0Lit.getD i 0) 1 == (i / 2) % 2) && (bitOf (w0Lit.getD i 0) 10 == i / 32)) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have h := Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.1 hc) lo (by simp [List.mem_range']; omega))
  exact ⟨eq_of_beq h.1, eq_of_beq h.2⟩

private theorem fastEvalW1_add (pcFn : Nat → Nat × Nat × Nat × Nat) (b19 lo k1 k2 : Nat) (acc : Nat × Nat × Nat) :
    fastEvalW1 pcFn b19 lo (k1 + k2) acc = fastEvalW1 pcFn b19 (lo + k1) k2 (fastEvalW1 pcFn b19 lo k1 acc) := by
  induction k1 generalizing lo acc with
  | zero => simp [fastEvalW1]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 from by omega]
    simp only [fastEvalW1]
    rw [ih (lo + 1), show lo + 1 + k1 = lo + (k1 + 1) from by omega]

private theorem pcEvalW1_eq_fast (rowFn : Nat → Nat × Nat × Nat × Nat) (pcFn : Nat → Nat × Nat × Nat × Nat) (w1 : Nat)
    (hpc : ∀ j, j < 64 → (pc32 (rowFn j).1, pc32 (rowFn j).2.1, pc32 (rowFn j).2.2.1, pc32 (rowFn j).2.2.2) = pcFn j) :
    pcEvalW1 rowFn w1 0 64 (0, 0, 0) = fastEvalW1 pcFn (bitOf w1 7) 0 64 (0, 0, 0) := by
  have haux : ∀ k lo acc, lo + k ≤ 64 → pcEvalW1 rowFn w1 lo k acc = fastEvalW1 pcFn (bitOf w1 7) lo k acc := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro lo acc hle
      unfold pcEvalW1 fastEvalW1
      have ⟨hb1, hb10⟩ := w0Lit_b1_b10 lo (by omega)
      have hp := hpc lo (by omega)
      have hp1 : pc32 (rowFn lo).1 = (pcFn lo).1 := congrArg (·.1) hp
      have hp2 : pc32 (rowFn lo).2.1 = (pcFn lo).2.1 := congrArg (·.2.1) hp
      have hp3 : pc32 (rowFn lo).2.2.1 = (pcFn lo).2.2.1 := congrArg (·.2.2.1) hp
      have hp4 : pc32 (rowFn lo).2.2.2 = (pcFn lo).2.2.2 := congrArg (·.2.2.2) hp
      dsimp only
      rw [hb1, hb10, hp1, hp2, hp3, hp4]
      exact ih (lo + 1) _ (by omega)
  exact haux 64 0 (0, 0, 0) (by omega)

private theorem bsEvalW1_eq_pcRow (bts : List BsTwin) (w1 : Nat)
    (sps : List (Nat × (Nat × Nat × Nat × Nat))) (rowFn : Nat → Nat × Nat × Nat × Nat)
    (hsp : bsMatchesSpecs bts (if 0x281 < w1 then 1 else 0) w1 sps = true)
    (hrow : ∀ j, j < 64 → specEvalRow sps j = rowFn j) :
    bsEvalW1 bts w1 0 64 (0, 0, 0) = pcEvalW1 rowFn w1 0 64 (0, 0, 0) := by
  have haux : ∀ k lo acc, lo + k ≤ 64 → bsEvalW1 bts w1 lo k acc = pcEvalW1 rowFn w1 lo k acc := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro lo acc hle
      unfold bsEvalW1 pcEvalW1
      have hre : bsEvalRow bts (if 0x281 < w1 then 1 else 0) lo w1 = rowFn lo := by
        have h1 := bsEvalRow_fold_eq_specs bts (if 0x281 < w1 then 1 else 0) w1 lo sps (0, 0, 0, 0)
          ⟨by decide, by decide, by decide, by decide⟩ hsp
        change bsEvalRow bts (if 0x281 < w1 then 1 else 0) lo w1 = specEvalRow sps lo at h1
        exact h1.trans (hrow lo (by omega))
      dsimp only
      rw [hre]
      exact ih (lo + 1) _ (by omega)
  exact haux 64 0 (0, 0, 0) (by omega)

private def bts_set7Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147]

private def cov_s7_w0_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))]

private def cov_s7_w0_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8e8e8e8e82828282 : Nat).testBit j then (0x0, 0x0, 0x0, 0x0) else ((0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))

private theorem cov_s7_w0_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s7_w0_specs j = cov_s7_w0_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s7_w0_specs j == cov_s7_w0_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s7_w0_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8e8e8e8e82828282 : Nat).testBit j then (0, 0, 0, 0) else ((16, 32, 16, 32))

private theorem cov_s7_w0 : bsEvalW1 bts_set7Twins 0xc4 0 64 (0, 0, 0) = (1024, 1024, 1792) := by
  have hsp : bsMatchesSpecs bts_set7Twins 0 0xc4 cov_s7_w0_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s7_w0_row j).1, pc32 (cov_s7_w0_row j).2.1, pc32 (cov_s7_w0_row j).2.2.1, pc32 (cov_s7_w0_row j).2.2.2) = cov_s7_w0_pc j := by
    intro j _
    unfold cov_s7_w0_row cov_s7_w0_pc
    by_cases h0 : (0x8e8e8e8e82828282 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_set7Twins 0xc4 cov_s7_w0_specs cov_s7_w0_row hsp cov_s7_w0_row_ok,
      pcEvalW1_eq_fast cov_s7_w0_row cov_s7_w0_pc 0xc4 hpc,
      show bitOf 0xc4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s7_w0_pc 1 0 16 (0, 0, 0) = (384, 384, 384) from rfl]
  rw [show fastEvalW1 cov_s7_w0_pc 1 16 16 (384, 384, 384) = (768, 768, 768) from rfl]
  rw [show fastEvalW1 cov_s7_w0_pc 1 32 16 (768, 768, 768) = (896, 896, 1280) from rfl]
  exact (show fastEvalW1 cov_s7_w0_pc 1 48 16 (896, 896, 1280) = (1024, 1024, 1792) from rfl)

private def cov_s7_w1_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))]

private def cov_s7_w1_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8e8e8e8e82828282 : Nat).testBit j then (0x0, 0x0, 0x0, 0x0) else ((0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))

private theorem cov_s7_w1_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s7_w1_specs j = cov_s7_w1_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s7_w1_specs j == cov_s7_w1_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s7_w1_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8e8e8e8e82828282 : Nat).testBit j then (0, 0, 0, 0) else ((16, 32, 16, 32))

private theorem cov_s7_w1 : bsEvalW1 bts_set7Twins 0x144 0 64 (0, 0, 0) = (1024, 1024, 1792) := by
  have hsp : bsMatchesSpecs bts_set7Twins 0 0x144 cov_s7_w1_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s7_w1_row j).1, pc32 (cov_s7_w1_row j).2.1, pc32 (cov_s7_w1_row j).2.2.1, pc32 (cov_s7_w1_row j).2.2.2) = cov_s7_w1_pc j := by
    intro j _
    unfold cov_s7_w1_row cov_s7_w1_pc
    by_cases h0 : (0x8e8e8e8e82828282 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_set7Twins 0x144 cov_s7_w1_specs cov_s7_w1_row hsp cov_s7_w1_row_ok,
      pcEvalW1_eq_fast cov_s7_w1_row cov_s7_w1_pc 0x144 hpc,
      show bitOf 0x144 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s7_w1_pc 0 0 16 (0, 0, 0) = (384, 384, 384) from rfl]
  rw [show fastEvalW1 cov_s7_w1_pc 0 16 16 (384, 384, 384) = (768, 768, 768) from rfl]
  rw [show fastEvalW1 cov_s7_w1_pc 0 32 16 (768, 768, 768) = (896, 896, 1280) from rfl]
  exact (show fastEvalW1 cov_s7_w1_pc 0 48 16 (896, 896, 1280) = (1024, 1024, 1792) from rfl)

private def cov_s7_w2_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x88888888, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))]

private def cov_s7_w2_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8e8e8e8e82828282 : Nat).testBit j then (0x0, 0x0, 0x0, 0x0) else ((0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))

private theorem cov_s7_w2_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s7_w2_specs j = cov_s7_w2_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s7_w2_specs j == cov_s7_w2_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s7_w2_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8e8e8e8e82828282 : Nat).testBit j then (0, 0, 0, 0) else ((16, 32, 16, 32))

private theorem cov_s7_w2 : bsEvalW1 bts_set7Twins 0x2c4 0 64 (0, 0, 0) = (1024, 1024, 1792) := by
  have hsp : bsMatchesSpecs bts_set7Twins 1 0x2c4 cov_s7_w2_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s7_w2_row j).1, pc32 (cov_s7_w2_row j).2.1, pc32 (cov_s7_w2_row j).2.2.1, pc32 (cov_s7_w2_row j).2.2.2) = cov_s7_w2_pc j := by
    intro j _
    unfold cov_s7_w2_row cov_s7_w2_pc
    by_cases h0 : (0x8e8e8e8e82828282 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_set7Twins 0x2c4 cov_s7_w2_specs cov_s7_w2_row hsp cov_s7_w2_row_ok,
      pcEvalW1_eq_fast cov_s7_w2_row cov_s7_w2_pc 0x2c4 hpc,
      show bitOf 0x2c4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s7_w2_pc 1 0 16 (0, 0, 0) = (384, 384, 384) from rfl]
  rw [show fastEvalW1 cov_s7_w2_pc 1 16 16 (384, 384, 384) = (768, 768, 768) from rfl]
  rw [show fastEvalW1 cov_s7_w2_pc 1 32 16 (768, 768, 768) = (896, 896, 1280) from rfl]
  exact (show fastEvalW1 cov_s7_w2_pc 1 48 16 (896, 896, 1280) = (1024, 1024, 1792) from rfl)

private def cov_s7_w3_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x0, 0x0, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0x0, 0x0, 0xcccccccc, 0xffffffff))]

private def cov_s7_w3_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8e8e8e8e82828282 : Nat).testBit j then (0x0, 0x0, 0x0, 0x0) else (if (0x2c2c2c2c : Nat).testBit j then (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff) else ((0x0, 0x0, 0xcccccccc, 0xffffffff)))

private theorem cov_s7_w3_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s7_w3_specs j = cov_s7_w3_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s7_w3_specs j == cov_s7_w3_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s7_w3_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8e8e8e8e82828282 : Nat).testBit j then (0, 0, 0, 0) else (if (0x2c2c2c2c : Nat).testBit j then (16, 32, 16, 32) else ((0, 0, 16, 32)))

private theorem cov_s7_w3 : bsEvalW1 bts_set7Twins 0x344 0 64 (0, 0, 0) = (832, 576, 1088) := by
  have hsp : bsMatchesSpecs bts_set7Twins 1 0x344 cov_s7_w3_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s7_w3_row j).1, pc32 (cov_s7_w3_row j).2.1, pc32 (cov_s7_w3_row j).2.2.1, pc32 (cov_s7_w3_row j).2.2.2) = cov_s7_w3_pc j := by
    intro j _
    unfold cov_s7_w3_row cov_s7_w3_pc
    by_cases h0 : (0x8e8e8e8e82828282 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (0x2c2c2c2c : Nat).testBit j = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        rfl
  rw [bsEvalW1_eq_pcRow bts_set7Twins 0x344 cov_s7_w3_specs cov_s7_w3_row hsp cov_s7_w3_row_ok,
      pcEvalW1_eq_fast cov_s7_w3_row cov_s7_w3_pc 0x344 hpc,
      show bitOf 0x344 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s7_w3_pc 0 0 16 (0, 0, 0) = (320, 256, 288) from rfl]
  rw [show fastEvalW1 cov_s7_w3_pc 0 16 16 (320, 256, 288) = (640, 512, 576) from rfl]
  rw [show fastEvalW1 cov_s7_w3_pc 0 32 16 (640, 512, 576) = (736, 544, 832) from rfl]
  exact (show fastEvalW1 cov_s7_w3_pc 0 48 16 (736, 544, 832) = (832, 576, 1088) from rfl)

private theorem cover_set7Twins_eq : coverStatsOfTwins (set7Twins.map mkTwinData) = (3904, 3648, 6464) := by
  have hzip : All2 twinMatches (set7Twins.map mkTwinData) bts_set7Twins := by
    unfold set7Twins tw3Distinct twinExtra22 bts_set7Twins; simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.nil))))
  rw [coverStats_eq_bs _ bts_set7Twins hzip (by unfold set7Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  dsimp only; rw [cov_s7_w0, cov_s7_w1, cov_s7_w2, cov_s7_w3]; rfl

private def bts_set8Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147, bt_361e313b]

private def cov_s8_w0_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))]

private def cov_s8_w0_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8888888880808080 : Nat).testBit j then (0x0, 0x0, 0x0, 0x0) else ((0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))

private theorem cov_s8_w0_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s8_w0_specs j = cov_s8_w0_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s8_w0_specs j == cov_s8_w0_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s8_w0_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8888888880808080 : Nat).testBit j then (0, 0, 0, 0) else ((16, 32, 16, 32))

private theorem cov_s8_w0 : bsEvalW1 bts_set8Twins 0xc4 0 64 (0, 0, 0) = (1280, 1280, 2432) := by
  have hsp : bsMatchesSpecs bts_set8Twins 0 0xc4 cov_s8_w0_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s8_w0_row j).1, pc32 (cov_s8_w0_row j).2.1, pc32 (cov_s8_w0_row j).2.2.1, pc32 (cov_s8_w0_row j).2.2.2) = cov_s8_w0_pc j := by
    intro j _
    unfold cov_s8_w0_row cov_s8_w0_pc
    by_cases h0 : (0x8888888880808080 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_set8Twins 0xc4 cov_s8_w0_specs cov_s8_w0_row hsp cov_s8_w0_row_ok,
      pcEvalW1_eq_fast cov_s8_w0_row cov_s8_w0_pc 0xc4 hpc,
      show bitOf 0xc4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s8_w0_pc 1 0 16 (0, 0, 0) = (448, 448, 448) from rfl]
  rw [show fastEvalW1 cov_s8_w0_pc 1 16 16 (448, 448, 448) = (896, 896, 896) from rfl]
  rw [show fastEvalW1 cov_s8_w0_pc 1 32 16 (896, 896, 896) = (1088, 1088, 1664) from rfl]
  exact (show fastEvalW1 cov_s8_w0_pc 1 48 16 (1088, 1088, 1664) = (1280, 1280, 2432) from rfl)

private def cov_s8_w1_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))]

private def cov_s8_w1_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8888888880808080 : Nat).testBit j then (0x0, 0x0, 0x0, 0x0) else ((0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))

private theorem cov_s8_w1_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s8_w1_specs j = cov_s8_w1_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s8_w1_specs j == cov_s8_w1_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s8_w1_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8888888880808080 : Nat).testBit j then (0, 0, 0, 0) else ((16, 32, 16, 32))

private theorem cov_s8_w1 : bsEvalW1 bts_set8Twins 0x144 0 64 (0, 0, 0) = (1280, 1280, 2432) := by
  have hsp : bsMatchesSpecs bts_set8Twins 0 0x144 cov_s8_w1_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s8_w1_row j).1, pc32 (cov_s8_w1_row j).2.1, pc32 (cov_s8_w1_row j).2.2.1, pc32 (cov_s8_w1_row j).2.2.2) = cov_s8_w1_pc j := by
    intro j _
    unfold cov_s8_w1_row cov_s8_w1_pc
    by_cases h0 : (0x8888888880808080 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_set8Twins 0x144 cov_s8_w1_specs cov_s8_w1_row hsp cov_s8_w1_row_ok,
      pcEvalW1_eq_fast cov_s8_w1_row cov_s8_w1_pc 0x144 hpc,
      show bitOf 0x144 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s8_w1_pc 0 0 16 (0, 0, 0) = (448, 448, 448) from rfl]
  rw [show fastEvalW1 cov_s8_w1_pc 0 16 16 (448, 448, 448) = (896, 896, 896) from rfl]
  rw [show fastEvalW1 cov_s8_w1_pc 0 32 16 (896, 896, 896) = (1088, 1088, 1664) from rfl]
  exact (show fastEvalW1 cov_s8_w1_pc 0 48 16 (1088, 1088, 1664) = (1280, 1280, 2432) from rfl)

private def cov_s8_w2_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x88888888, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))]

private def cov_s8_w2_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8888888880808080 : Nat).testBit j then (0x0, 0x0, 0x0, 0x0) else ((0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff))

private theorem cov_s8_w2_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s8_w2_specs j = cov_s8_w2_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s8_w2_specs j == cov_s8_w2_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s8_w2_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8888888880808080 : Nat).testBit j then (0, 0, 0, 0) else ((16, 32, 16, 32))

private theorem cov_s8_w2 : bsEvalW1 bts_set8Twins 0x2c4 0 64 (0, 0, 0) = (1280, 1280, 2432) := by
  have hsp : bsMatchesSpecs bts_set8Twins 1 0x2c4 cov_s8_w2_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s8_w2_row j).1, pc32 (cov_s8_w2_row j).2.1, pc32 (cov_s8_w2_row j).2.2.1, pc32 (cov_s8_w2_row j).2.2.2) = cov_s8_w2_pc j := by
    intro j _
    unfold cov_s8_w2_row cov_s8_w2_pc
    by_cases h0 : (0x8888888880808080 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_set8Twins 0x2c4 cov_s8_w2_specs cov_s8_w2_row hsp cov_s8_w2_row_ok,
      pcEvalW1_eq_fast cov_s8_w2_row cov_s8_w2_pc 0x2c4 hpc,
      show bitOf 0x2c4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s8_w2_pc 1 0 16 (0, 0, 0) = (448, 448, 448) from rfl]
  rw [show fastEvalW1 cov_s8_w2_pc 1 16 16 (448, 448, 448) = (896, 896, 896) from rfl]
  rw [show fastEvalW1 cov_s8_w2_pc 1 32 16 (896, 896, 896) = (1088, 1088, 1664) from rfl]
  exact (show fastEvalW1 cov_s8_w2_pc 1 48 16 (1088, 1088, 1664) = (1280, 1280, 2432) from rfl)

private def cov_s8_w3_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x0, 0x0, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0x0, 0x0, 0xcccccccc, 0xffffffff))]

private def cov_s8_w3_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c2c2c : Nat).testBit j then (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff) else (if (0x8888888880808080 : Nat).testBit j then (0x0, 0x0, 0x0, 0x0) else ((0x0, 0x0, 0xcccccccc, 0xffffffff)))

private theorem cov_s8_w3_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s8_w3_specs j = cov_s8_w3_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s8_w3_specs j == cov_s8_w3_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s8_w3_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c2c2c : Nat).testBit j then (16, 32, 16, 32) else (if (0x8888888880808080 : Nat).testBit j then (0, 0, 0, 0) else ((0, 0, 16, 32)))

private theorem cov_s8_w3 : bsEvalW1 bts_set8Twins 0x344 0 64 (0, 0, 0) = (1024, 640, 1408) := by
  have hsp : bsMatchesSpecs bts_set8Twins 1 0x344 cov_s8_w3_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s8_w3_row j).1, pc32 (cov_s8_w3_row j).2.1, pc32 (cov_s8_w3_row j).2.2.1, pc32 (cov_s8_w3_row j).2.2.2) = cov_s8_w3_pc j := by
    intro j _
    unfold cov_s8_w3_row cov_s8_w3_pc
    by_cases h0 : (0x2c2c2c2c : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (0x8888888880808080 : Nat).testBit j = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        rfl
  rw [bsEvalW1_eq_pcRow bts_set8Twins 0x344 cov_s8_w3_specs cov_s8_w3_row hsp cov_s8_w3_row_ok,
      pcEvalW1_eq_fast cov_s8_w3_row cov_s8_w3_pc 0x344 hpc,
      show bitOf 0x344 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s8_w3_pc 0 0 16 (0, 0, 0) = (384, 256, 320) from rfl]
  rw [show fastEvalW1 cov_s8_w3_pc 0 16 16 (384, 256, 320) = (768, 512, 640) from rfl]
  rw [show fastEvalW1 cov_s8_w3_pc 0 32 16 (768, 512, 640) = (896, 576, 1024) from rfl]
  exact (show fastEvalW1 cov_s8_w3_pc 0 48 16 (896, 576, 1024) = (1024, 640, 1408) from rfl)

private theorem cover_set8Twins_eq : coverStatsOfTwins (set8Twins.map mkTwinData) = (4864, 4480, 8704) := by
  have hzip : All2 twinMatches (set8Twins.map mkTwinData) bts_set8Twins := by
    unfold set8Twins tw3Distinct twinExtra22 bts_set8Twins; simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.cons tm_361e313b (All2.nil)))))
  rw [coverStats_eq_bs _ bts_set8Twins hzip (by unfold set8Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  dsimp only; rw [cov_s8_w0, cov_s8_w1, cov_s8_w2, cov_s8_w3]; rfl

private def bts_set12Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147, bt_361e313b, bt_361e3131, bt_251dabb9, bt_33de31a7, bt_341e29a7]

private def cov_s12_w0_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0x55555555, 0x0, 0xffffffff, 0x0)), (0x7171717100000000, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa))]

private def cov_s12_w0_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x7d7d7d7d00000000 : Nat).testBit j then (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) else (if (0x71717171 : Nat).testBit j then (0xdddddddd, 0xffffffff, 0xffffffff, 0xffffffff) else ((0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)))

private theorem cov_s12_w0_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s12_w0_specs j = cov_s12_w0_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s12_w0_specs j == cov_s12_w0_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s12_w0_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x7d7d7d7d00000000 : Nat).testBit j then (32, 32, 32, 32) else (if (0x71717171 : Nat).testBit j then (24, 32, 32, 32) else ((16, 32, 16, 32)))

private theorem cov_s12_w0 : bsEvalW1 bts_set12Twins 0xc4 0 64 (0, 0, 0) = (1920, 1920, 3456) := by
  have hsp : bsMatchesSpecs bts_set12Twins 0 0xc4 cov_s12_w0_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s12_w0_row j).1, pc32 (cov_s12_w0_row j).2.1, pc32 (cov_s12_w0_row j).2.2.1, pc32 (cov_s12_w0_row j).2.2.2) = cov_s12_w0_pc j := by
    intro j _
    unfold cov_s12_w0_row cov_s12_w0_pc
    by_cases h0 : (0x7d7d7d7d00000000 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (0x71717171 : Nat).testBit j = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        rfl
  rw [bsEvalW1_eq_pcRow bts_set12Twins 0xc4 cov_s12_w0_specs cov_s12_w0_row hsp cov_s12_w0_row_ok,
      pcEvalW1_eq_fast cov_s12_w0_row cov_s12_w0_pc 0xc4 hpc,
      show bitOf 0xc4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s12_w0_pc 1 0 16 (0, 0, 0) = (512, 512, 704) from rfl]
  rw [show fastEvalW1 cov_s12_w0_pc 1 16 16 (512, 512, 704) = (1024, 1024, 1408) from rfl]
  rw [show fastEvalW1 cov_s12_w0_pc 1 32 16 (1024, 1024, 1408) = (1472, 1472, 2432) from rfl]
  exact (show fastEvalW1 cov_s12_w0_pc 1 48 16 (1472, 1472, 2432) = (1920, 1920, 3456) from rfl)

private def cov_s12_w1_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0x55555555, 0x0, 0x0, 0x0)), (0x7171717100000000, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa))]

private def cov_s12_w1_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x7d7d7d7d00000000 : Nat).testBit j then (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) else (if (0x71717171 : Nat).testBit j then (0xdddddddd, 0xffffffff, 0xcccccccc, 0xffffffff) else ((0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)))

private theorem cov_s12_w1_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s12_w1_specs j = cov_s12_w1_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s12_w1_specs j == cov_s12_w1_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s12_w1_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x7d7d7d7d00000000 : Nat).testBit j then (32, 32, 32, 32) else (if (0x71717171 : Nat).testBit j then (24, 32, 16, 32) else ((16, 32, 16, 32)))

private theorem cov_s12_w1 : bsEvalW1 bts_set12Twins 0x144 0 64 (0, 0, 0) = (1920, 1920, 3200) := by
  have hsp : bsMatchesSpecs bts_set12Twins 0 0x144 cov_s12_w1_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s12_w1_row j).1, pc32 (cov_s12_w1_row j).2.1, pc32 (cov_s12_w1_row j).2.2.1, pc32 (cov_s12_w1_row j).2.2.2) = cov_s12_w1_pc j := by
    intro j _
    unfold cov_s12_w1_row cov_s12_w1_pc
    by_cases h0 : (0x7d7d7d7d00000000 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (0x71717171 : Nat).testBit j = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        rfl
  rw [bsEvalW1_eq_pcRow bts_set12Twins 0x144 cov_s12_w1_specs cov_s12_w1_row hsp cov_s12_w1_row_ok,
      pcEvalW1_eq_fast cov_s12_w1_row cov_s12_w1_pc 0x144 hpc,
      show bitOf 0x144 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s12_w1_pc 0 0 16 (0, 0, 0) = (512, 512, 576) from rfl]
  rw [show fastEvalW1 cov_s12_w1_pc 0 16 16 (512, 512, 576) = (1024, 1024, 1152) from rfl]
  rw [show fastEvalW1 cov_s12_w1_pc 0 32 16 (1024, 1024, 1152) = (1472, 1472, 2176) from rfl]
  exact (show fastEvalW1 cov_s12_w1_pc 0 48 16 (1472, 1472, 2176) = (1920, 1920, 3200) from rfl)

private def cov_s12_w2_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x88888888, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x7171717100000000, (0xffffffff, 0x0, 0xffffffff, 0x0))]

private def cov_s12_w2_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x828282828e8e8e8e : Nat).testBit j then (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff) else ((0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff))

private theorem cov_s12_w2_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s12_w2_specs j = cov_s12_w2_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s12_w2_specs j == cov_s12_w2_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s12_w2_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x828282828e8e8e8e : Nat).testBit j then (16, 32, 16, 32) else ((32, 32, 32, 32))

private theorem cov_s12_w2 : bsEvalW1 bts_set12Twins 0x2c4 0 64 (0, 0, 0) = (1920, 1920, 3584) := by
  have hsp : bsMatchesSpecs bts_set12Twins 1 0x2c4 cov_s12_w2_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s12_w2_row j).1, pc32 (cov_s12_w2_row j).2.1, pc32 (cov_s12_w2_row j).2.2.1, pc32 (cov_s12_w2_row j).2.2.2) = cov_s12_w2_pc j := by
    intro j _
    unfold cov_s12_w2_row cov_s12_w2_pc
    by_cases h0 : (0x828282828e8e8e8e : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_set12Twins 0x2c4 cov_s12_w2_specs cov_s12_w2_row hsp cov_s12_w2_row_ok,
      pcEvalW1_eq_fast cov_s12_w2_row cov_s12_w2_pc 0x2c4 hpc,
      show bitOf 0x2c4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s12_w2_pc 1 0 16 (0, 0, 0) = (512, 512, 768) from rfl]
  rw [show fastEvalW1 cov_s12_w2_pc 1 16 16 (512, 512, 768) = (1024, 1024, 1536) from rfl]
  rw [show fastEvalW1 cov_s12_w2_pc 1 32 16 (1024, 1024, 1536) = (1472, 1472, 2560) from rfl]
  exact (show fastEvalW1 cov_s12_w2_pc 1 48 16 (1472, 1472, 2560) = (1920, 1920, 3584) from rfl)

private def cov_s12_w3_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x0, 0x0, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0x0, 0x0, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x7171717100000000, (0x0, 0x0, 0xffffffff, 0x0))]

private def cov_s12_w3_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8282828282828282 : Nat).testBit j then (0x0, 0x0, 0xcccccccc, 0xffffffff) else (if (0x7d7d0c0c00000000 : Nat).testBit j then (0x0, 0x0, 0xffffffff, 0xffffffff) else (if (0xc0c0c0c : Nat).testBit j then (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff) else (if (0x20202020 : Nat).testBit j then (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) else ((0xffffffff, 0x0, 0xffffffff, 0xffffffff)))))

private theorem cov_s12_w3_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s12_w3_specs j = cov_s12_w3_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s12_w3_specs j == cov_s12_w3_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s12_w3_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x8282828282828282 : Nat).testBit j then (0, 0, 16, 32) else (if (0x7d7d0c0c00000000 : Nat).testBit j then (0, 0, 32, 32) else (if (0xc0c0c0c : Nat).testBit j then (16, 32, 16, 32) else (if (0x20202020 : Nat).testBit j then (32, 32, 32, 32) else ((32, 0, 32, 32)))))

private theorem cov_s12_w3 : bsEvalW1 bts_set12Twins 0x344 0 64 (0, 0, 0) = (1280, 1280, 2432) := by
  have hsp : bsMatchesSpecs bts_set12Twins 1 0x344 cov_s12_w3_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s12_w3_row j).1, pc32 (cov_s12_w3_row j).2.1, pc32 (cov_s12_w3_row j).2.2.1, pc32 (cov_s12_w3_row j).2.2.2) = cov_s12_w3_pc j := by
    intro j _
    unfold cov_s12_w3_row cov_s12_w3_pc
    by_cases h0 : (0x8282828282828282 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (0x7d7d0c0c00000000 : Nat).testBit j = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (0xc0c0c0c : Nat).testBit j = true
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (0x20202020 : Nat).testBit j = true
          · simp only [h3, ↓reduceIte]; rfl
          · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
            rfl
  rw [bsEvalW1_eq_pcRow bts_set12Twins 0x344 cov_s12_w3_specs cov_s12_w3_row hsp cov_s12_w3_row_ok,
      pcEvalW1_eq_fast cov_s12_w3_row cov_s12_w3_pc 0x344 hpc,
      show bitOf 0x344 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s12_w3_pc 0 0 16 (0, 0, 0) = (384, 320, 704) from rfl]
  rw [show fastEvalW1 cov_s12_w3_pc 0 16 16 (384, 320, 704) = (768, 640, 1408) from rfl]
  rw [show fastEvalW1 cov_s12_w3_pc 0 32 16 (768, 640, 1408) = (1056, 1056, 1920) from rfl]
  exact (show fastEvalW1 cov_s12_w3_pc 0 48 16 (1056, 1056, 1920) = (1280, 1280, 2432) from rfl)

private theorem cover_set12Twins_eq : coverStatsOfTwins (set12Twins.map mkTwinData) = (7040, 7040, 12672) := by
  have hzip : All2 twinMatches (set12Twins.map mkTwinData) bts_set12Twins := by
    unfold set12Twins tw3Distinct twinExtra22 bts_set12Twins; simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.cons tm_361e313b (All2.cons tm_361e3131 (All2.cons tm_251dabb9 (All2.cons tm_33de31a7 (All2.cons tm_341e29a7 (All2.nil)))))))))
  rw [coverStats_eq_bs _ bts_set12Twins hzip (by unfold set12Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  dsimp only; rw [cov_s12_w0, cov_s12_w1, cov_s12_w2, cov_s12_w3]; rfl

theorem constructive_cover_N7_N8_N12 :
    let s7 := coverStatsOfTwins (set7Twins.map mkTwinData)
    let s8 := coverStatsOfTwins (set8Twins.map mkTwinData)
    let s12 := coverStatsOfTwins (set12Twins.map mkTwinData)
    (s7.1 + s7.2.1 + s7.2.2 = 14016 ∧ 75 * s7.1 + 43 * s7.2.1 + 34 * s7.2.2 = 669440 ∧
     669440 > 2 * 233472) ∧
    (s8.1 + s8.2.1 + s8.2.2 = 18048 ∧ 75 * s8.1 + 43 * s8.2.1 + 34 * s8.2.2 = 853376 ∧
     853376 > 3 * 233472) ∧
    (s12.1 + s12.2.1 + s12.2.2 = 26752 ∧ 75 * s12.1 + 43 * s12.2.1 + 34 * s12.2.2 = 1261568 ∧
     1261568 * 2 = 32768 * 77 ∧ 1261568 > 5 * 233472) := by
  dsimp only; rw [cover_set7Twins_eq, cover_set8Twins_eq, cover_set12Twins_eq]; decide

#print axioms constructive_cover_N7_N8_N12

private def bts_set24Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147, bt_361e313b, bt_361e3131, bt_251dabb9, bt_33de31a7, bt_341e29a7, bt_345e31ab, bt_271db1a5, bt_34ddb1a5, bt_131e31ab, bt_265dada5, bt_24ddad9b, bt_26ddb1a9, bt_34ddb1a8, bt_24ddada9, bt_341e31a7, bt_24ddada8, bt_2a1dacc1]

private def cov_s24_w0_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0x55555555, 0x0, 0xffffffff, 0x0)), (0x7171717100000000, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x70607060706, (0xffffffff, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0xe0e0e0e0e0e0, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0xe0e0e0e0e0e0, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x70607060706, (0xf3f3f3f3, 0x0, 0xf3f3f3f3, 0x0)), (0xe0e0e0e000000000, (0xffffffff, 0xffffffff, 0xaaaaaaaa, 0x0)), (0x707070700000000, (0x55555555, 0x55555555, 0xffffffff, 0xffffffff)), (0x2c2c2c2c2c2c, (0x55555555, 0x0, 0xffffffff, 0x0)), (0x515151515151, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0x55555555, 0x55555555, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x5151515100000000, (0x55555555, 0x55555555, 0xffffffff, 0xffffffff)), (0xc0c0000000000000, (0x33333333, 0x0, 0x33333333, 0x0))]

private def cov_s24_w0_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x202000008080808 : Nat).testBit j then (0xdddddddd, 0xffffffff, 0xffffffff, 0xffffffff) else ((0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff))

private theorem cov_s24_w0_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s24_w0_specs j = cov_s24_w0_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s24_w0_specs j == cov_s24_w0_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s24_w0_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x202000008080808 : Nat).testBit j then (24, 32, 32, 32) else ((32, 32, 32, 32))

private theorem cov_s24_w0 : bsEvalW1 bts_set24Twins 0xc4 0 64 (0, 0, 0) = (2032, 2048, 4064) := by
  have hsp : bsMatchesSpecs bts_set24Twins 0 0xc4 cov_s24_w0_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s24_w0_row j).1, pc32 (cov_s24_w0_row j).2.1, pc32 (cov_s24_w0_row j).2.2.1, pc32 (cov_s24_w0_row j).2.2.2) = cov_s24_w0_pc j := by
    intro j _
    unfold cov_s24_w0_row cov_s24_w0_pc
    by_cases h0 : (0x202000008080808 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_set24Twins 0xc4 cov_s24_w0_specs cov_s24_w0_row hsp cov_s24_w0_row_ok,
      pcEvalW1_eq_fast cov_s24_w0_row cov_s24_w0_pc 0xc4 hpc,
      show bitOf 0xc4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s24_w0_pc 1 0 16 (0, 0, 0) = (512, 512, 1008) from rfl]
  rw [show fastEvalW1 cov_s24_w0_pc 1 16 16 (512, 512, 1008) = (1024, 1024, 2016) from rfl]
  rw [show fastEvalW1 cov_s24_w0_pc 1 32 16 (1024, 1024, 2016) = (1536, 1536, 3040) from rfl]
  exact (show fastEvalW1 cov_s24_w0_pc 1 48 16 (1536, 1536, 3040) = (2032, 2048, 4064) from rfl)

private def cov_s24_w1_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0x55555555, 0x0, 0x0, 0x0)), (0x7171717100000000, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x70607060706, (0xffffffff, 0xaaaaaaaa, 0x0, 0x0)), (0xe0e0e0e0e0e0, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0xe0e0e0e0e0e0, (0x44444444, 0x55555555, 0x0, 0x0)), (0x70607060706, (0xf3f3f3f3, 0x0, 0xf3f3f3f3, 0x0)), (0xe0e0e0e000000000, (0xffffffff, 0xffffffff, 0x0, 0x0)), (0x707070700000000, (0x55555555, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c2c2c, (0x55555555, 0x0, 0x0, 0x0)), (0x515151515151, (0x44444444, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c00000000, (0x55555555, 0x55555555, 0x0, 0x0)), (0x717171717171, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x5151515100000000, (0x55555555, 0x55555555, 0x0, 0x0)), (0xc0c0000000000000, (0x33333333, 0x0, 0x33333333, 0x0))]

private def cov_s24_w1_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x202000008080808 : Nat).testBit j then (0xdddddddd, 0xffffffff, 0xcccccccc, 0xffffffff) else ((0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff))

private theorem cov_s24_w1_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s24_w1_specs j = cov_s24_w1_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s24_w1_specs j == cov_s24_w1_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s24_w1_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x202000008080808 : Nat).testBit j then (24, 32, 16, 32) else ((32, 32, 32, 32))

private theorem cov_s24_w1 : bsEvalW1 bts_set24Twins 0x144 0 64 (0, 0, 0) = (2016, 2032, 4000) := by
  have hsp : bsMatchesSpecs bts_set24Twins 0 0x144 cov_s24_w1_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s24_w1_row j).1, pc32 (cov_s24_w1_row j).2.1, pc32 (cov_s24_w1_row j).2.2.1, pc32 (cov_s24_w1_row j).2.2.2) = cov_s24_w1_pc j := by
    intro j _
    unfold cov_s24_w1_row cov_s24_w1_pc
    by_cases h0 : (0x202000008080808 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_set24Twins 0x144 cov_s24_w1_specs cov_s24_w1_row hsp cov_s24_w1_row_ok,
      pcEvalW1_eq_fast cov_s24_w1_row cov_s24_w1_pc 0x144 hpc,
      show bitOf 0x144 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s24_w1_pc 0 0 16 (0, 0, 0) = (512, 512, 976) from rfl]
  rw [show fastEvalW1 cov_s24_w1_pc 0 16 16 (512, 512, 976) = (1024, 1024, 1952) from rfl]
  rw [show fastEvalW1 cov_s24_w1_pc 0 32 16 (1024, 1024, 1952) = (1536, 1536, 2976) from rfl]
  exact (show fastEvalW1 cov_s24_w1_pc 0 48 16 (1536, 1536, 2976) = (2016, 2032, 4000) from rfl)

private def cov_s24_w2_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x88888888, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x7171717100000000, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x70607060706, (0xffffffff, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0xe0e0e0e0e0e0, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0xe0e0e0e0e0e0, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x70607060706, (0xf3f3f3f3, 0x0, 0xf3f3f3f3, 0x0)), (0xe0e0e0e000000000, (0xffffffff, 0xffffffff, 0xaaaaaaaa, 0x0)), (0x707070700000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x2c2c2c2c2c2c, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x515151515151, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x5151515100000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0xc0c0000000000000, (0x33333333, 0x0, 0x33333333, 0x0))]

private def cov_s24_w2_row (_ : Nat) : Nat × Nat × Nat × Nat :=
  (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)

private theorem cov_s24_w2_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s24_w2_specs j = cov_s24_w2_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s24_w2_specs j == cov_s24_w2_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s24_w2_pc (_ : Nat) : Nat × Nat × Nat × Nat :=
  (32, 32, 32, 32)

private theorem cov_s24_w2 : bsEvalW1 bts_set24Twins 0x2c4 0 64 (0, 0, 0) = (2048, 2048, 4096) := by
  have hsp : bsMatchesSpecs bts_set24Twins 1 0x2c4 cov_s24_w2_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s24_w2_row j).1, pc32 (cov_s24_w2_row j).2.1, pc32 (cov_s24_w2_row j).2.2.1, pc32 (cov_s24_w2_row j).2.2.2) = cov_s24_w2_pc j := by
    intro j _
    unfold cov_s24_w2_row cov_s24_w2_pc
    rfl
  rw [bsEvalW1_eq_pcRow bts_set24Twins 0x2c4 cov_s24_w2_specs cov_s24_w2_row hsp cov_s24_w2_row_ok,
      pcEvalW1_eq_fast cov_s24_w2_row cov_s24_w2_pc 0x2c4 hpc,
      show bitOf 0x2c4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s24_w2_pc 1 0 16 (0, 0, 0) = (512, 512, 1024) from rfl]
  rw [show fastEvalW1 cov_s24_w2_pc 1 16 16 (512, 512, 1024) = (1024, 1024, 2048) from rfl]
  rw [show fastEvalW1 cov_s24_w2_pc 1 32 16 (1024, 1024, 2048) = (1536, 1536, 3072) from rfl]
  exact (show fastEvalW1 cov_s24_w2_pc 1 48 16 (1536, 1536, 3072) = (2048, 2048, 4096) from rfl)

private def cov_s24_w3_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x0, 0x0, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0x0, 0x0, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x7171717100000000, (0x0, 0x0, 0xffffffff, 0x0)), (0x70607060706, (0xffffffff, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0xe0e0e0e0e0e0, (0x0, 0x0, 0xffffffff, 0x0)), (0xe0e0e0e0e0e0, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x70607060706, (0x0, 0x0, 0xf3f3f3f3, 0x0)), (0xe0e0e0e000000000, (0xffffffff, 0xffffffff, 0xaaaaaaaa, 0x0)), (0x707070700000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x2c2c2c2c2c2c, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x515151515151, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0x0, 0x0, 0xffffffff, 0x0)), (0x5151515100000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0xc0c0000000000000, (0x0, 0x0, 0x33333333, 0x0))]

private def cov_s24_w3_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2020202 : Nat).testBit j then (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xffffffff) else (if (0x80808080 : Nat).testBit j then (0xcccccccc, 0xffffffff, 0xffffffff, 0xffffffff) else ((0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)))

private theorem cov_s24_w3_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s24_w3_specs j = cov_s24_w3_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s24_w3_specs j == cov_s24_w3_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s24_w3_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2020202 : Nat).testBit j then (32, 16, 32, 32) else (if (0x80808080 : Nat).testBit j then (16, 32, 32, 32) else ((32, 32, 32, 32)))

private theorem cov_s24_w3 : bsEvalW1 bts_set24Twins 0x344 0 64 (0, 0, 0) = (2048, 1984, 4032) := by
  have hsp : bsMatchesSpecs bts_set24Twins 1 0x344 cov_s24_w3_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s24_w3_row j).1, pc32 (cov_s24_w3_row j).2.1, pc32 (cov_s24_w3_row j).2.2.1, pc32 (cov_s24_w3_row j).2.2.2) = cov_s24_w3_pc j := by
    intro j _
    unfold cov_s24_w3_row cov_s24_w3_pc
    by_cases h0 : (0x2020202 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (0x80808080 : Nat).testBit j = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        rfl
  rw [bsEvalW1_eq_pcRow bts_set24Twins 0x344 cov_s24_w3_specs cov_s24_w3_row hsp cov_s24_w3_row_ok,
      pcEvalW1_eq_fast cov_s24_w3_row cov_s24_w3_pc 0x344 hpc,
      show bitOf 0x344 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s24_w3_pc 0 0 16 (0, 0, 0) = (512, 480, 992) from rfl]
  rw [show fastEvalW1 cov_s24_w3_pc 0 16 16 (512, 480, 992) = (1024, 960, 1984) from rfl]
  rw [show fastEvalW1 cov_s24_w3_pc 0 32 16 (1024, 960, 1984) = (1536, 1472, 3008) from rfl]
  exact (show fastEvalW1 cov_s24_w3_pc 0 48 16 (1536, 1472, 3008) = (2048, 1984, 4032) from rfl)

private theorem cover_set24Twins_eq : coverStatsOfTwins (set24Twins.map mkTwinData) = (8144, 8112, 16192) := by
  have hzip : All2 twinMatches (set24Twins.map mkTwinData) bts_set24Twins := by
    unfold set24Twins tw3Distinct twinExtra22 bts_set24Twins; simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.cons tm_361e313b (All2.cons tm_361e3131 (All2.cons tm_251dabb9 (All2.cons tm_33de31a7 (All2.cons tm_341e29a7 (All2.cons tm_345e31ab (All2.cons tm_271db1a5 (All2.cons tm_34ddb1a5 (All2.cons tm_131e31ab (All2.cons tm_265dada5 (All2.cons tm_24ddad9b (All2.cons tm_26ddb1a9 (All2.cons tm_34ddb1a8 (All2.cons tm_24ddada9 (All2.cons tm_341e31a7 (All2.cons tm_24ddada8 (All2.cons tm_2a1dacc1 (All2.nil)))))))))))))))))))))
  rw [coverStats_eq_bs _ bts_set24Twins hzip (by unfold set24Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  dsimp only; rw [cov_s24_w0, cov_s24_w1, cov_s24_w2, cov_s24_w3]; rfl

private def bts_set28Twins : List BsTwin := [bt_359db3a9, bt_35ddb3a9, bt_361db3a9, bt_361e3147, bt_361e313b, bt_361e3131, bt_251dabb9, bt_33de31a7, bt_341e29a7, bt_345e31ab, bt_271db1a5, bt_34ddb1a5, bt_131e31ab, bt_265dada5, bt_24ddad9b, bt_26ddb1a9, bt_34ddb1a8, bt_24ddada9, bt_341e31a7, bt_24ddada8, bt_2a1dacc1, bt_311e3339, bt_341e2aab, bt_35f5b3bd, bt_345e31a1]

private def cov_s28_w0_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0x55555555, 0x0, 0xffffffff, 0x0)), (0x7171717100000000, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x70607060706, (0xffffffff, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0xe0e0e0e0e0e0, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0xe0e0e0e0e0e0, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x70607060706, (0xf3f3f3f3, 0x0, 0xf3f3f3f3, 0x0)), (0xe0e0e0e000000000, (0xffffffff, 0xffffffff, 0xaaaaaaaa, 0x0)), (0x707070700000000, (0x55555555, 0x55555555, 0xffffffff, 0xffffffff)), (0x2c2c2c2c2c2c, (0x55555555, 0x0, 0xffffffff, 0x0)), (0x515151515151, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0x55555555, 0x55555555, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x5151515100000000, (0x55555555, 0x55555555, 0xffffffff, 0xffffffff)), (0xc0c0000000000000, (0x33333333, 0x0, 0x33333333, 0x0)), (0x2c2c2c2c, (0x33333333, 0x33333333, 0x77777777, 0x33333333)), (0x706000000000000, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x0, (0x0, 0x0, 0x0, 0x0)), (0xc0c0c0c0c0c0, (0xffffffff, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa))]

private def cov_s28_w0_row (_ : Nat) : Nat × Nat × Nat × Nat :=
  (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)

private theorem cov_s28_w0_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s28_w0_specs j = cov_s28_w0_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s28_w0_specs j == cov_s28_w0_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s28_w0_pc (_ : Nat) : Nat × Nat × Nat × Nat :=
  (32, 32, 32, 32)

private theorem cov_s28_w0 : bsEvalW1 bts_set28Twins 0xc4 0 64 (0, 0, 0) = (2048, 2048, 4096) := by
  have hsp : bsMatchesSpecs bts_set28Twins 0 0xc4 cov_s28_w0_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s28_w0_row j).1, pc32 (cov_s28_w0_row j).2.1, pc32 (cov_s28_w0_row j).2.2.1, pc32 (cov_s28_w0_row j).2.2.2) = cov_s28_w0_pc j := by
    intro j _
    unfold cov_s28_w0_row cov_s28_w0_pc
    rfl
  rw [bsEvalW1_eq_pcRow bts_set28Twins 0xc4 cov_s28_w0_specs cov_s28_w0_row hsp cov_s28_w0_row_ok,
      pcEvalW1_eq_fast cov_s28_w0_row cov_s28_w0_pc 0xc4 hpc,
      show bitOf 0xc4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s28_w0_pc 1 0 16 (0, 0, 0) = (512, 512, 1024) from rfl]
  rw [show fastEvalW1 cov_s28_w0_pc 1 16 16 (512, 512, 1024) = (1024, 1024, 2048) from rfl]
  rw [show fastEvalW1 cov_s28_w0_pc 1 32 16 (1024, 1024, 2048) = (1536, 1536, 3072) from rfl]
  exact (show fastEvalW1 cov_s28_w0_pc 1 48 16 (1536, 1536, 3072) = (2048, 2048, 4096) from rfl)

private def cov_s28_w1_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0x55555555, 0x0, 0x0, 0x0)), (0x7171717100000000, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x70607060706, (0xffffffff, 0xaaaaaaaa, 0x0, 0x0)), (0xe0e0e0e0e0e0, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0xe0e0e0e0e0e0, (0x44444444, 0x55555555, 0x0, 0x0)), (0x70607060706, (0xf3f3f3f3, 0x0, 0xf3f3f3f3, 0x0)), (0xe0e0e0e000000000, (0xffffffff, 0xffffffff, 0x0, 0x0)), (0x707070700000000, (0x55555555, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c2c2c, (0x55555555, 0x0, 0x0, 0x0)), (0x515151515151, (0x44444444, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c00000000, (0x55555555, 0x55555555, 0x0, 0x0)), (0x717171717171, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x5151515100000000, (0x55555555, 0x55555555, 0x0, 0x0)), (0xc0c0000000000000, (0x33333333, 0x0, 0x33333333, 0x0)), (0x2c2c2c2c, (0x33333333, 0x33333333, 0x77777777, 0x33333333)), (0x706000000000000, (0xffffffff, 0xaaaaaaaa, 0xffffffff, 0xaaaaaaaa)), (0x0, (0x0, 0x0, 0x0, 0x0)), (0xc0c0c0c0c0c0, (0xffffffff, 0xaaaaaaaa, 0x0, 0x0))]

private def cov_s28_w1_row (_ : Nat) : Nat × Nat × Nat × Nat :=
  (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)

private theorem cov_s28_w1_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s28_w1_specs j = cov_s28_w1_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s28_w1_specs j == cov_s28_w1_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s28_w1_pc (_ : Nat) : Nat × Nat × Nat × Nat :=
  (32, 32, 32, 32)

private theorem cov_s28_w1 : bsEvalW1 bts_set28Twins 0x144 0 64 (0, 0, 0) = (2048, 2048, 4096) := by
  have hsp : bsMatchesSpecs bts_set28Twins 0 0x144 cov_s28_w1_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s28_w1_row j).1, pc32 (cov_s28_w1_row j).2.1, pc32 (cov_s28_w1_row j).2.2.1, pc32 (cov_s28_w1_row j).2.2.2) = cov_s28_w1_pc j := by
    intro j _
    unfold cov_s28_w1_row cov_s28_w1_pc
    rfl
  rw [bsEvalW1_eq_pcRow bts_set28Twins 0x144 cov_s28_w1_specs cov_s28_w1_row hsp cov_s28_w1_row_ok,
      pcEvalW1_eq_fast cov_s28_w1_row cov_s28_w1_pc 0x144 hpc,
      show bitOf 0x144 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s28_w1_pc 0 0 16 (0, 0, 0) = (512, 512, 1024) from rfl]
  rw [show fastEvalW1 cov_s28_w1_pc 0 16 16 (512, 512, 1024) = (1024, 1024, 2048) from rfl]
  rw [show fastEvalW1 cov_s28_w1_pc 0 32 16 (1024, 1024, 2048) = (1536, 1536, 3072) from rfl]
  exact (show fastEvalW1 cov_s28_w1_pc 0 48 16 (1536, 1536, 3072) = (2048, 2048, 4096) from rfl)

private def cov_s28_w2_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x88888888, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x7171717100000000, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x70607060706, (0xffffffff, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0xe0e0e0e0e0e0, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0xe0e0e0e0e0e0, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x70607060706, (0xf3f3f3f3, 0x0, 0xf3f3f3f3, 0x0)), (0xe0e0e0e000000000, (0xffffffff, 0xffffffff, 0xaaaaaaaa, 0x0)), (0x707070700000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x2c2c2c2c2c2c, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x515151515151, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x5151515100000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0xc0c0000000000000, (0x33333333, 0x0, 0x33333333, 0x0)), (0x2c2c2c2c, (0x33333333, 0x33333333, 0x77777777, 0x33333333)), (0x706000000000000, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x0, (0x0, 0x0, 0x0, 0x0)), (0xc0c0c0c0c0c0, (0xffffffff, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa))]

private def cov_s28_w2_row (_ : Nat) : Nat × Nat × Nat × Nat :=
  (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)

private theorem cov_s28_w2_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s28_w2_specs j = cov_s28_w2_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s28_w2_specs j == cov_s28_w2_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s28_w2_pc (_ : Nat) : Nat × Nat × Nat × Nat :=
  (32, 32, 32, 32)

private theorem cov_s28_w2 : bsEvalW1 bts_set28Twins 0x2c4 0 64 (0, 0, 0) = (2048, 2048, 4096) := by
  have hsp : bsMatchesSpecs bts_set28Twins 1 0x2c4 cov_s28_w2_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s28_w2_row j).1, pc32 (cov_s28_w2_row j).2.1, pc32 (cov_s28_w2_row j).2.2.1, pc32 (cov_s28_w2_row j).2.2.2) = cov_s28_w2_pc j := by
    intro j _
    unfold cov_s28_w2_row cov_s28_w2_pc
    rfl
  rw [bsEvalW1_eq_pcRow bts_set28Twins 0x2c4 cov_s28_w2_specs cov_s28_w2_row hsp cov_s28_w2_row_ok,
      pcEvalW1_eq_fast cov_s28_w2_row cov_s28_w2_pc 0x2c4 hpc,
      show bitOf 0x2c4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s28_w2_pc 1 0 16 (0, 0, 0) = (512, 512, 1024) from rfl]
  rw [show fastEvalW1 cov_s28_w2_pc 1 16 16 (512, 512, 1024) = (1024, 1024, 2048) from rfl]
  rw [show fastEvalW1 cov_s28_w2_pc 1 32 16 (1024, 1024, 2048) = (1536, 1536, 3072) from rfl]
  exact (show fastEvalW1 cov_s28_w2_pc 1 48 16 (1536, 1536, 3072) = (2048, 2048, 4096) from rfl)

private def cov_s28_w3_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x0, 0x0, 0x88888888, 0xaaaaaaaa)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x7171717171717171, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x707070707070707, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x8080808080808080, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0x0, 0x0, 0xffffffff, 0xffffffff)), (0x717171717171, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x7171717100000000, (0x0, 0x0, 0xffffffff, 0x0)), (0x70607060706, (0xffffffff, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa)), (0xe0e0e0e0e0e0, (0x0, 0x0, 0xffffffff, 0x0)), (0xe0e0e0e0e0e0, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x70607060706, (0x0, 0x0, 0xf3f3f3f3, 0x0)), (0xe0e0e0e000000000, (0xffffffff, 0xffffffff, 0xaaaaaaaa, 0x0)), (0x707070700000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x2c2c2c2c2c2c, (0xffffffff, 0x0, 0xffffffff, 0x0)), (0x515151515151, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c00000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0x717171717171, (0x0, 0x0, 0xffffffff, 0x0)), (0x5151515100000000, (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)), (0xc0c0000000000000, (0x0, 0x0, 0x33333333, 0x0)), (0x2c2c2c2c, (0x0, 0x0, 0x77777777, 0x33333333)), (0x706000000000000, (0x0, 0x0, 0xffffffff, 0x0)), (0x2020202, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0xc0c0c0c0c0c0, (0xffffffff, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa))]

private def cov_s28_w3_row (_ : Nat) : Nat × Nat × Nat × Nat :=
  (0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff)

private theorem cov_s28_w3_row_ok : ∀ j, j < 64 →
    specEvalRow cov_s28_w3_specs j = cov_s28_w3_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_s28_w3_specs j == cov_s28_w3_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_s28_w3_pc (_ : Nat) : Nat × Nat × Nat × Nat :=
  (32, 32, 32, 32)

private theorem cov_s28_w3 : bsEvalW1 bts_set28Twins 0x344 0 64 (0, 0, 0) = (2048, 2048, 4096) := by
  have hsp : bsMatchesSpecs bts_set28Twins 1 0x344 cov_s28_w3_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_s28_w3_row j).1, pc32 (cov_s28_w3_row j).2.1, pc32 (cov_s28_w3_row j).2.2.1, pc32 (cov_s28_w3_row j).2.2.2) = cov_s28_w3_pc j := by
    intro j _
    unfold cov_s28_w3_row cov_s28_w3_pc
    rfl
  rw [bsEvalW1_eq_pcRow bts_set28Twins 0x344 cov_s28_w3_specs cov_s28_w3_row hsp cov_s28_w3_row_ok,
      pcEvalW1_eq_fast cov_s28_w3_row cov_s28_w3_pc 0x344 hpc,
      show bitOf 0x344 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_s28_w3_pc 0 0 16 (0, 0, 0) = (512, 512, 1024) from rfl]
  rw [show fastEvalW1 cov_s28_w3_pc 0 16 16 (512, 512, 1024) = (1024, 1024, 2048) from rfl]
  rw [show fastEvalW1 cov_s28_w3_pc 0 32 16 (1024, 1024, 2048) = (1536, 1536, 3072) from rfl]
  exact (show fastEvalW1 cov_s28_w3_pc 0 48 16 (1536, 1536, 3072) = (2048, 2048, 4096) from rfl)

private theorem cover_set28Twins_eq : coverStatsOfTwins (set28Twins.map mkTwinData) = (8192, 8192, 16384) := by
  have hzip : All2 twinMatches (set28Twins.map mkTwinData) bts_set28Twins := by
    unfold set28Twins tw3Distinct twinExtra22 bts_set28Twins; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    exact All2.cons tm_359db3a9 (All2.cons tm_35ddb3a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3147 (All2.cons tm_361e313b (All2.cons tm_361e3131 (All2.cons tm_251dabb9 (All2.cons tm_33de31a7 (All2.cons tm_341e29a7 (All2.cons tm_345e31ab (All2.cons tm_271db1a5 (All2.cons tm_34ddb1a5 (All2.cons tm_131e31ab (All2.cons tm_265dada5 (All2.cons tm_24ddad9b (All2.cons tm_26ddb1a9 (All2.cons tm_34ddb1a8 (All2.cons tm_24ddada9 (All2.cons tm_341e31a7 (All2.cons tm_24ddada8 (All2.cons tm_2a1dacc1 (All2.cons tm_311e3339 (All2.cons tm_341e2aab (All2.cons tm_35f5b3bd (All2.cons tm_345e31a1 (All2.nil)))))))))))))))))))))))))
  rw [coverStats_eq_bs _ bts_set28Twins hzip (by unfold set28Twins tw3Distinct twinExtra22; simp)]
  unfold bsCoverStats
  dsimp only; rw [cov_s28_w0, cov_s28_w1, cov_s28_w2, cov_s28_w3]; rfl

theorem constructive_cover_N24_and_full100pct_N28 :
    let s24 := coverStatsOfTwins (set24Twins.map mkTwinData)
    let s28 := coverStatsOfTwins (set28Twins.map mkTwinData)
    (s24.1 + s24.2.1 + s24.2.2 = 32448 ∧ 75 * s24.1 + 43 * s24.2.1 + 34 * s24.2.2 = 1510144) ∧
    (s28.1 + s28.2.1 + s28.2.2 = 32768 ∧ 75 * s28.1 + 43 * s28.2.1 + 34 * s28.2.2 = 1523712) := by
  dsimp only; rw [cover_set24Twins_eq, cover_set28Twins_eq]; decide

#print axioms constructive_cover_N24_and_full100pct_N28

private def bts_top12Twins : List BsTwin := [bt_361e33a9, bt_361db3a9, bt_361e3399, bt_351e33a9, bt_361db399, bt_351db3a9, bt_361e31a9, bt_361db1a9, bt_361e33a7, bt_361db3a7, bt_35de33a9, bt_359e33a9]

private def cov_t12_w0_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x71717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x71717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff))]

private def cov_t12_w0_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c7d7d7d7d : Nat).testBit j then (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff) else ((0x0, 0x0, 0x0, 0x0))

private theorem cov_t12_w0_row_ok : ∀ j, j < 64 →
    specEvalRow cov_t12_w0_specs j = cov_t12_w0_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_t12_w0_specs j == cov_t12_w0_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_t12_w0_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c7d7d7d7d : Nat).testBit j then (16, 32, 16, 32) else ((0, 0, 0, 0))

private theorem cov_t12_w0 : bsEvalW1 bts_top12Twins 0xc4 0 64 (0, 0, 0) = (864, 864, 1152) := by
  have hsp : bsMatchesSpecs bts_top12Twins 0 0xc4 cov_t12_w0_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_t12_w0_row j).1, pc32 (cov_t12_w0_row j).2.1, pc32 (cov_t12_w0_row j).2.2.1, pc32 (cov_t12_w0_row j).2.2.2) = cov_t12_w0_pc j := by
    intro j _
    unfold cov_t12_w0_row cov_t12_w0_pc
    by_cases h0 : (0x2c2c7d7d7d7d : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_top12Twins 0xc4 cov_t12_w0_specs cov_t12_w0_row hsp cov_t12_w0_row_ok,
      pcEvalW1_eq_fast cov_t12_w0_row cov_t12_w0_pc 0xc4 hpc,
      show bitOf 0xc4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_t12_w0_pc 1 0 16 (0, 0, 0) = (384, 384, 384) from rfl]
  rw [show fastEvalW1 cov_t12_w0_pc 1 16 16 (384, 384, 384) = (768, 768, 768) from rfl]
  rw [show fastEvalW1 cov_t12_w0_pc 1 32 16 (768, 768, 768) = (864, 864, 1152) from rfl]
  exact (show fastEvalW1 cov_t12_w0_pc 1 48 16 (864, 864, 1152) = (864, 864, 1152) from rfl)

private def cov_t12_w1_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x71717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x71717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0x0, 0x0)), (0x2c2c2c2c, (0x44444444, 0x55555555, 0xcccccccc, 0xffffffff))]

private def cov_t12_w1_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c7d7d7d7d : Nat).testBit j then (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff) else ((0x0, 0x0, 0x0, 0x0))

private theorem cov_t12_w1_row_ok : ∀ j, j < 64 →
    specEvalRow cov_t12_w1_specs j = cov_t12_w1_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_t12_w1_specs j == cov_t12_w1_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_t12_w1_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c7d7d7d7d : Nat).testBit j then (16, 32, 16, 32) else ((0, 0, 0, 0))

private theorem cov_t12_w1 : bsEvalW1 bts_top12Twins 0x144 0 64 (0, 0, 0) = (864, 864, 1152) := by
  have hsp : bsMatchesSpecs bts_top12Twins 0 0x144 cov_t12_w1_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_t12_w1_row j).1, pc32 (cov_t12_w1_row j).2.1, pc32 (cov_t12_w1_row j).2.2.1, pc32 (cov_t12_w1_row j).2.2.2) = cov_t12_w1_pc j := by
    intro j _
    unfold cov_t12_w1_row cov_t12_w1_pc
    by_cases h0 : (0x2c2c7d7d7d7d : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_top12Twins 0x144 cov_t12_w1_specs cov_t12_w1_row hsp cov_t12_w1_row_ok,
      pcEvalW1_eq_fast cov_t12_w1_row cov_t12_w1_pc 0x144 hpc,
      show bitOf 0x144 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_t12_w1_pc 0 0 16 (0, 0, 0) = (384, 384, 384) from rfl]
  rw [show fastEvalW1 cov_t12_w1_pc 0 16 16 (384, 384, 384) = (768, 768, 768) from rfl]
  rw [show fastEvalW1 cov_t12_w1_pc 0 32 16 (768, 768, 768) = (864, 864, 1152) from rfl]
  exact (show fastEvalW1 cov_t12_w1_pc 0 48 16 (864, 864, 1152) = (864, 864, 1152) from rfl)

private def cov_t12_w2_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x71717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x71717171, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x88888888, 0xaaaaaaaa, 0x88888888, 0xaaaaaaaa))]

private def cov_t12_w2_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c7d7d7d7d : Nat).testBit j then (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff) else ((0x0, 0x0, 0x0, 0x0))

private theorem cov_t12_w2_row_ok : ∀ j, j < 64 →
    specEvalRow cov_t12_w2_specs j = cov_t12_w2_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_t12_w2_specs j == cov_t12_w2_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_t12_w2_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c7d7d7d7d : Nat).testBit j then (16, 32, 16, 32) else ((0, 0, 0, 0))

private theorem cov_t12_w2 : bsEvalW1 bts_top12Twins 0x2c4 0 64 (0, 0, 0) = (864, 864, 1152) := by
  have hsp : bsMatchesSpecs bts_top12Twins 1 0x2c4 cov_t12_w2_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_t12_w2_row j).1, pc32 (cov_t12_w2_row j).2.1, pc32 (cov_t12_w2_row j).2.2.1, pc32 (cov_t12_w2_row j).2.2.2) = cov_t12_w2_pc j := by
    intro j _
    unfold cov_t12_w2_row cov_t12_w2_pc
    by_cases h0 : (0x2c2c7d7d7d7d : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [bsEvalW1_eq_pcRow bts_top12Twins 0x2c4 cov_t12_w2_specs cov_t12_w2_row hsp cov_t12_w2_row_ok,
      pcEvalW1_eq_fast cov_t12_w2_row cov_t12_w2_pc 0x2c4 hpc,
      show bitOf 0x2c4 7 = 1 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_t12_w2_pc 1 0 16 (0, 0, 0) = (384, 384, 384) from rfl]
  rw [show fastEvalW1 cov_t12_w2_pc 1 16 16 (384, 384, 384) = (768, 768, 768) from rfl]
  rw [show fastEvalW1 cov_t12_w2_pc 1 32 16 (768, 768, 768) = (864, 864, 1152) from rfl]
  exact (show fastEvalW1 cov_t12_w2_pc 1 48 16 (864, 864, 1152) = (864, 864, 1152) from rfl)

private def cov_t12_w3_specs : List (Nat × (Nat × Nat × Nat × Nat)) :=
  [(0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c2c2c, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x71717171, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x71717171, (0x0, 0x0, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff)), (0x2c2c2c2c, (0x0, 0x0, 0x88888888, 0xaaaaaaaa))]

private def cov_t12_w3_row (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c51515151 : Nat).testBit j then (0x0, 0x0, 0xcccccccc, 0xffffffff) else (if (0x2c2c2c2c : Nat).testBit j then (0xcccccccc, 0xffffffff, 0xcccccccc, 0xffffffff) else ((0x0, 0x0, 0x0, 0x0)))

private theorem cov_t12_w3_row_ok : ∀ j, j < 64 →
    specEvalRow cov_t12_w3_specs j = cov_t12_w3_row j := by
  intro j hj
  have hchk : (List.range' 0 64).all (fun j => specEvalRow cov_t12_w3_specs j == cov_t12_w3_row j) = true := by
    rw [show List.range' 0 64 = (List.range' 0 16 ++ List.range' 16 16) ++ (List.range' 32 16 ++ List.range' 48 16) from by
      rw [show (64:Nat) = 32 + 32 from rfl, range'_split, show (32:Nat) = 16 + 16 from rfl, range'_split, range'_split]]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  exact eq_of_beq ((List.all_eq_true.1 hchk) j (by simp [List.mem_range']; omega))

private def cov_t12_w3_pc (j : Nat) : Nat × Nat × Nat × Nat :=
  if (0x2c2c51515151 : Nat).testBit j then (0, 0, 16, 32) else (if (0x2c2c2c2c : Nat).testBit j then (16, 32, 16, 32) else ((0, 0, 0, 0)))

private theorem cov_t12_w3 : bsEvalW1 bts_top12Twins 0x344 0 64 (0, 0, 0) = (672, 576, 768) := by
  have hsp : bsMatchesSpecs bts_top12Twins 1 0x344 cov_t12_w3_specs = true := by decide
  have hpc : ∀ j, j < 64 → (pc32 (cov_t12_w3_row j).1, pc32 (cov_t12_w3_row j).2.1, pc32 (cov_t12_w3_row j).2.2.1, pc32 (cov_t12_w3_row j).2.2.2) = cov_t12_w3_pc j := by
    intro j _
    unfold cov_t12_w3_row cov_t12_w3_pc
    by_cases h0 : (0x2c2c51515151 : Nat).testBit j = true
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (0x2c2c2c2c : Nat).testBit j = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        rfl
  rw [bsEvalW1_eq_pcRow bts_top12Twins 0x344 cov_t12_w3_specs cov_t12_w3_row hsp cov_t12_w3_row_ok,
      pcEvalW1_eq_fast cov_t12_w3_row cov_t12_w3_pc 0x344 hpc,
      show bitOf 0x344 7 = 0 from rfl]
  rw [show (64:Nat) = 16 + (16 + (16 + 16)) from rfl, fastEvalW1_add, fastEvalW1_add, fastEvalW1_add]
  rw [show fastEvalW1 cov_t12_w3_pc 0 0 16 (0, 0, 0) = (320, 256, 288) from rfl]
  rw [show fastEvalW1 cov_t12_w3_pc 0 16 16 (320, 256, 288) = (640, 512, 576) from rfl]
  rw [show fastEvalW1 cov_t12_w3_pc 0 32 16 (640, 512, 576) = (672, 576, 768) from rfl]
  exact (show fastEvalW1 cov_t12_w3_pc 0 48 16 (672, 576, 768) = (672, 576, 768) from rfl)

private theorem cover_top12Twins_eq : coverStatsOfTwins (top12Twins.map mkTwinData) = (3264, 3168, 4224) := by
  have hzip : All2 twinMatches (top12Twins.map mkTwinData) bts_top12Twins := by
    unfold top12Twins bts_top12Twins; simp only [List.map_cons, List.map_nil]
    exact All2.cons tm_361e33a9 (All2.cons tm_361db3a9 (All2.cons tm_361e3399 (All2.cons tm_351e33a9 (All2.cons tm_361db399 (All2.cons tm_351db3a9 (All2.cons tm_361e31a9 (All2.cons tm_361db1a9 (All2.cons tm_361e33a7 (All2.cons tm_361db3a7 (All2.cons tm_35de33a9 (All2.cons tm_359e33a9 (All2.nil))))))))))))
  rw [coverStats_eq_bs _ bts_top12Twins hzip (by unfold top12Twins; simp)]
  unfold bsCoverStats
  dsimp only; rw [cov_t12_w0, cov_t12_w1, cov_t12_w2, cov_t12_w3]; rfl

theorem top12_item_cover_exact :
    let st := coverStatsOfTwins (top12Twins.map mkTwinData)
    st.1 + st.2.1 + st.2.2 = 10656 ∧
    75 * st.1 + 43 * st.2.1 + 34 * st.2.2 = 524640 := by
  dsimp only; rw [cover_top12Twins_eq]; decide

#print axioms top12_item_cover_exact

end Sha256Sub82F0TwinsCoverProofs
