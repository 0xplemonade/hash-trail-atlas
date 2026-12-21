/-!
# Null1AndZNewR39ClassificationProofs.lean

Pure-kernel Lean 4.36 formal classification of untapped `dW[27..38] == 0` 39-round SHA-256
schedules:
  - **Part 1:** The full `ker([s0, s1])` / double-commutator basis
    `{0, 0x51002000, 0x80000000, 0xd1002000}`, exact `GF(2)` `W[8..38]` propagation for
    `b=31` (`0x80000000`), `null[1]` (`0x51002000`), and `0xd1002000`, universal `minModNaf`
    soundness + exact lower bounds on ALL signed choices of `dW[24] = s0(s0(x))` (`>= 9` on
    `0x51002000`, `>= 8` on `0xd1002000`), constructive **modular `Z/2^32Z`** 9-word closure
    witnesses (`dW[27..38] == 0` mod `2^32`) achieving `dW[24] = 0x04008800` (`hw = 3, naf = 3`)
    for `null[1]` and `dW[24] = 0x80ffff01` (`naf = 4`) for `0xd1002000`, and exact carry-free
    `R=22..25` bit-cost gap (`12` vs `42` / `51` / `61`).
  - **Part 2:** Universal `∀`-over-all-`2^192`-states Step-18 obstruction theorems for
    `Z_NEW = 0x02020000` (`V1_RK`, `S2b_RK`, `S3_RK`) proving that `xE17 = 0x01084801` with
    `dA14 = 0x82000000` and `dE14 ∈ {-1, 0, 1}` **unconditionally forces**
    `popcnt32 ((e15L ^^^ e15R) ||| (e16L ^^^ e16R)) ≥ 4` (hence `hw(xE15) ≤ 1 → hw(xE16) ≥ 3`,
    making `E202`-style `hw(xE16) ≥ 3` mathematically mandatory!), and `dA14 = 0x82020000`
    (`S3_RK`) unconditionally forces `popcnt32 ((e15L ^^^ e15R) ||| (e16L ^^^ e16R)) ≥ 5`
    (hence `hw(xE15) ≤ 1 → hw(xE16) ≥ 4`), PLUS constructive pure-kernel witnesses for the
    `hw(xE16) ≥ 3` unlock (`G3` `dE14=0, hw(xE16)=4` and `G6` `dE14=1, hw(xE16)=6`) and for
    `C1_RK`'s `xE17 = 0x010e4801` escape (`G11` `dE14=1, hw(xE15)=1, hw(xE16)=1`).

Strict pure-kernel policy:
  - 0 imports, 0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 `ofReduceBool`,
    0 custom axioms, 0 `maxHeartbeats` / `maxRecDepth` overrides.
  - Only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`).

Attribution:
  - Dariia Porechna (`@dariolina`, valid Yukon submission `ef0e26f8-c821-488c-9326-8eaf0b223028`)
  - Lamb (`@lamb356`)
  - CyberAxe (`@Jbenisek`)

  Practical Use: Eliminates Null1 (0x51002000) and 0xd1002000 late-tail dead ends via exact mod-NAF lower bounds and proves hw(xE16)>=3/4 mandatory obstructions plus the C1_RK escape witness for Z_NEW=0x02020000 R=39 solvers.

  Additional Attribution:
    - Devon Jonte (devonjonte/hash-collision-frontier)
    - Omer Goldzweig (@omergoldz)
    - Zz-Crypt (SHA-3-256 r=6, PR #1963)
-/

namespace Null1AndZNewR39ClassificationProofs

abbrev W32 := BitVec 32

def ror32 (x : W32) (n : Nat) : W32 := x.rotateRight n
def S0 (x : W32) : W32 := ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22
def S1 (x : W32) : W32 := ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25
def s0 (x : W32) : W32 := ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)
def s1 (x : W32) : W32 := ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)
def comm (x : W32) : W32 := s0 (s1 x) ^^^ s1 (s0 x)
def ch32 (x y z : W32) : W32 := (x &&& y) ^^^ ((~~~x) &&& z)

def popRange (x : W32) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if x.getLsbD (lo + n) then 1 else 0) + popRange x lo n

def popcnt32 (x : W32) : Nat := popRange x 0 32

private theorem popRange_add (x : W32) (lo a b : Nat) :
    popRange x lo (a + b) = popRange x lo a + popRange x (lo + a) b := by
  induction b with
  | zero => simp [popRange]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [popRange, ih]
    rw [show lo + (a + b) = lo + a + b by omega]
    omega

private theorem popcnt32_split8 (x : W32) :
    popcnt32 x = popRange x 0 8 + popRange x 8 24 := by
  unfold popcnt32
  simpa using popRange_add x 0 8 24

private theorem popRange_mono (x y : W32) (lo n : Nat)
    (h : ∀ i, lo ≤ i → i < lo + n → x.getLsbD i = true → y.getLsbD i = true) :
    popRange x lo n ≤ popRange y lo n := by
  induction n with
  | zero => simp [popRange]
  | succ n ih =>
    simp only [popRange]
    have h1 := ih (fun i hlo hhi => h i hlo (by omega))
    have h2 : (if x.getLsbD (lo + n) = true then 1 else 0) ≤
              (if y.getLsbD (lo + n) = true then 1 else 0) := by
      cases hx : x.getLsbD (lo + n)
      · simp
      · have hy := h (lo + n) (by omega) (by omega) hx
        simp [hy]
    omega

private theorem popcnt32_mono (x y : W32)
    (h : ∀ i, i < 32 → x.getLsbD i = true → y.getLsbD i = true) :
    popcnt32 x ≤ popcnt32 y :=
  popRange_mono x y 0 32 (fun i _ hhi => h i hhi)

private theorem popRange_or_disj (x y : W32) (lo n : Nat) (h : x &&& y = 0#32) :
    popRange (x ||| y) lo n = popRange x lo n + popRange y lo n := by
  induction n with
  | zero => simp [popRange]
  | succ n ih =>
    simp only [popRange, ih, BitVec.getLsbD_or]
    have hand := congrArg (fun v : W32 => v.getLsbD (lo + n)) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hand
    cases hx : x.getLsbD (lo + n) <;> cases hy : y.getLsbD (lo + n) <;> simp_all <;> omega

private theorem popcnt32_or_le (x y : W32) : popcnt32 (x ||| y) ≤ popcnt32 x + popcnt32 y := by
  unfold popcnt32
  suffices ∀ n, popRange (x ||| y) 0 n ≤ popRange x 0 n + popRange y 0 n from this 32
  intro n
  induction n with
  | zero => simp [popRange]
  | succ n ih =>
    simp only [popRange, BitVec.getLsbD_or, Nat.zero_add]
    cases hx : x.getLsbD n <;> cases hy : y.getLsbD n <;> simp_all <;> omega

-- ============================================================================
-- Shared XOR-Linearity & BitVec32 Arithmetic Helpers
-- ============================================================================

private theorem bv_rot_xor {w : Nat} (x y : BitVec w) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv_shr_xor {w : Nat} (x y : BitVec w) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem s0_xor (x y : W32) : s0 (x ^^^ y) = s0 x ^^^ s0 y := by
  simp only [s0, ror32, bv_rot_xor, bv_shr_xor]; ac_rfl

private theorem s1_xor (x y : W32) : s1 (x ^^^ y) = s1 x ^^^ s1 y := by
  simp only [s1, ror32, bv_rot_xor, bv_shr_xor]; ac_rfl

private theorem S1_xor (x y : W32) : S1 (x ^^^ y) = S1 x ^^^ S1 y := by
  simp only [S1, ror32, bv_rot_xor]; ac_rfl

private theorem comm_xor (x y : W32) : comm (x ^^^ y) = comm x ^^^ comm y := by
  simp only [comm, s0_xor, s1_xor]; ac_rfl

private theorem bv_one_shl_getLsbD (k i : Nat) (hi : i < 32) :
    (1#32 <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

private def recon (x : W32) : Nat → W32
  | 0 => 0#32
  | n + 1 => recon x n ^^^ (if x.getLsbD n then (1#32 <<< n) else 0#32)

private theorem recon_getLsbD (x : W32) :
    ∀ n i : Nat, i < 32 → (recon x n).getLsbD i = (if i < n then x.getLsbD i else false) := by
  intro n
  induction n with
  | zero => intro i _; simp [recon]
  | succ n ih =>
    intro i hi
    simp only [recon, BitVec.getLsbD_xor, ih i hi]
    by_cases hlt : i < n
    · have hne : i ≠ n := by omega
      simp only [hlt, show i < n + 1 by omega, ↓reduceIte]
      cases x.getLsbD n <;> simp [bv_one_shl_getLsbD n i hi, hne]
    · by_cases heq : i = n
      · subst heq
        simp only [Nat.lt_irrefl, show i < i + 1 by omega, ↓reduceIte, Bool.false_xor]
        cases x.getLsbD i <;> simp [bv_one_shl_getLsbD i i hi]
      · simp only [hlt, show ¬(i < n + 1) by omega, ↓reduceIte, Bool.false_xor]
        cases x.getLsbD n <;> simp [bv_one_shl_getLsbD n i hi, heq]

private theorem recon_eq (x : W32) : recon x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [recon_getLsbD x 32 i hi]; simp [hi]

private theorem lin_ext (f g : W32 → W32)
    (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hbasis : ∀ i : Fin 32, f (1#32 <<< i.val) = g (1#32 <<< i.val)) :
    ∀ x, f x = g x := by
  have hf0 : f 0#32 = 0#32 := by simpa using hf 0#32 0#32
  have hg0 : g 0#32 = 0#32 := by simpa using hg 0#32 0#32
  intro x
  have hrec : ∀ n, n ≤ 32 → f (recon x n) = g (recon x n) := by
    intro n hn
    induction n with
    | zero => simp [recon, hf0, hg0]
    | succ n ih =>
      simp only [recon, hf, hg, ih (by omega)]
      cases x.getLsbD n
      · simp [hf0, hg0]
      · simp [hbasis ⟨n, by omega⟩]
  rw [← recon_eq x]; exact hrec 32 (Nat.le_refl 32)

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
          simpa using Nat.xor_div_two_pow (a := a) (b := b) (n := 1)
        have hmod_xor : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
          simpa using Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
        have hbits : (a % 2) ^^^ (b % 2) = a % 2 + b % 2 := by
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp_all
        have hsplit : a ^^^ b = 2 * ((a ^^^ b) / 2) + (a ^^^ b) % 2 := by omega
        rw [hsplit, hdiv_xor, hmod_xor, hrec, hbits]; omega

private theorem bv32_xor_eq_add (u c : W32) (h : u &&& c = 0#32) : u ^^^ c = u + c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add]
  have hnat : u.toNat &&& c.toNat = 0 := by simpa [BitVec.toNat_and] using congrArg BitVec.toNat h
  have hsum := nat_xor_eq_add_of_and_eq_zero u.toNat c.toNat hnat
  have hlt : (u.toNat ^^^ c.toNat) < 2 ^ 32 := by rw [← BitVec.toNat_xor]; exact (u ^^^ c).isLt
  rw [← hsum, Nat.mod_eq_of_lt hlt]

private theorem bv32_split_sub (a b : W32) :
    a - b = (a &&& ~~~b) - (b &&& ~~~a) := by
  let c := a &&& b
  let u := a &&& ~~~b
  let v := b &&& ~~~a
  have ha : a = u + c := by
    rw [← bv32_xor_eq_add u c (by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [u, c, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
      cases a.getLsbD i <;> cases b.getLsbD i <;> simp)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, c, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  have hb : b = v + c := by
    rw [← bv32_xor_eq_add v c (by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [v, c, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
      cases a.getLsbD i <;> cases b.getLsbD i <;> simp)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [v, c, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  calc a - b = (u + c) - (v + c) := by rw [← ha, ← hb]
    _ = u - v := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add]
        have := u.isLt; have := v.isLt; have := c.isLt; omega

private theorem bv32_xor_sub_eq_mask (x m : W32) :
    (x ^^^ m) - x = (m &&& ~~~x) - (m &&& x) := by
  rw [bv32_split_sub (x ^^^ m) x]
  have h1 : (x ^^^ m) &&& ~~~x = m &&& ~~~x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have h2 : x &&& ~~~(x ^^^ m) = m &&& x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  rw [h1, h2]

-- ============================================================================
-- PART 1: ker([s0, s1]) / Double-Commutator Basis, null[1] = 0x51002000 & 0xd1002000
-- ============================================================================

private def qsum : List ((W32 → Bool) × W32) → W32 → W32
  | [], _ => 0#32
  | p :: L, v => (if p.1 v then p.2 else 0#32) ^^^ qsum L v

private def lift : List (Nat × W32) → W32 → W32
  | [], _ => 0#32
  | (f, k) :: t, v => (if v.getLsbD f then k else 0#32) ^^^ lift t v

private theorem if_xor_xor (b1 b2 : Bool) (q : W32) :
    (if (b1 ^^ b2) = true then q else 0#32) =
      (if b1 = true then q else 0#32) ^^^ (if b2 = true then q else 0#32) := by
  cases b1 <;> cases b2 <;> simp

private theorem qsum_xor (L : List ((W32 → Bool) × W32))
    (hL : ∀ p ∈ L, ∀ a b, p.1 (a ^^^ b) = (p.1 a ^^ p.1 b)) (a b : W32) :
    qsum L (a ^^^ b) = qsum L a ^^^ qsum L b := by
  induction L with
  | nil => simp [qsum]
  | cons p L ih =>
    simp only [qsum]
    rw [ih (fun p' hp' => hL p' (by simp [hp'])), hL p (by simp) a b, if_xor_xor]
    ac_rfl

private theorem qsum_zero_of_all_false (L : List ((W32 → Bool) × W32)) (v : W32)
    (hv : ∀ p ∈ L, p.1 v = false) : qsum L v = 0#32 := by
  induction L with
  | nil => simp [qsum]
  | cons p L ih =>
    simp only [qsum]
    rw [ih (fun p' hp' => hv p' (by simp [hp'])), hv p (by simp)]
    simp

private theorem lift_xor (fk : List (Nat × W32)) (a b : W32) :
    lift fk (a ^^^ b) = lift fk a ^^^ lift fk b := by
  induction fk with
  | nil => simp [lift]
  | cons p t ih =>
    obtain ⟨f, k⟩ := p
    simp only [lift, ih, BitVec.getLsbD_xor, if_xor_xor]; ac_rfl

private theorem kernel_of_cert (L : List ((W32 → Bool) × W32)) (fk : List (Nat × W32))
    (hL : ∀ p ∈ L, ∀ a b, p.1 (a ^^^ b) = (p.1 a ^^ p.1 b))
    (hcheck : ∀ i : Fin 32, qsum L (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fk (1#32 <<< i.val))
    (v : W32) (hv : ∀ p ∈ L, p.1 v = false) : v = lift fk v := by
  have hall := lin_ext (qsum L) (fun x => x ^^^ lift fk x)
    (qsum_xor L hL) (fun a b => by simp only [lift_xor]; ac_rfl) hcheck v
  rw [qsum_zero_of_all_false L v hv] at hall
  have h2 : v ^^^ (v ^^^ lift fk v) = lift fk v := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [← hall, BitVec.xor_zero] at h2
  exact h2

private def qA1 : Nat → W32
  | 15 => 0x00000001#32 | 16 => 0x00000002#32 | 17 => 0x00000004#32
  | 25 => 0x26cd1c58#32 | 26 => 0x3f9a78b8#32 | 27 => 0x2bf9ad20#32
  | 28 => 0x2ae6be28#32 | 29 => 0x0ad8d830#32 | 30 => 0x117cec38#32
  | 31 => 0x2dec7c18#32 | _ => 0#32

private def qA2 : Nat → W32
  | 11 => 0x3aa05400#32 | 12 => 0x2540a800#32 | 13 => 0x39813000#32
  | 15 => 0x24408808#32 | 16 => 0x01212410#32 | 17 => 0x21402820#32
  | 18 => 0x08010040#32 | 19 => 0x1bdaf8b8#32 | 20 => 0x32788d20#32
  | 21 => 0x303c4618#32 | 22 => 0x22004000#32 | 23 => 0x14008000#32
  | 24 => 0x28010000#32 | 25 => 0x0bdaf830#32 | 26 => 0x3078cc30#32
  | 27 => 0x343cc438#32 | 28 => 0x146c4c18#32 | 29 => 0x01002000#32
  | 30 => 0x20000000#32 | 31 => 0x11002000#32 | _ => 0#32

private def certA : List ((W32 → Bool) × W32) :=
  (List.range 32).map (fun j => ((fun x => (comm x).getLsbD j), qA1 j)) ++
  (List.range 32).map (fun j => ((fun x => (comm (s0 x)).getLsbD j), qA2 j))

private def fkA : List (Nat × W32) := [(31, 0x80000000#32), (30, 0x51002000#32)]

private theorem certA_linear : ∀ p ∈ certA, ∀ a b, p.1 (a ^^^ b) = (p.1 a ^^ p.1 b) := by
  intro p hp
  simp only [certA, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> intro a b <;>
    simp [comm_xor, s0_xor, BitVec.getLsbD_xor]

private theorem certA_check :
    ∀ i : Fin 32, qsum certA (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fkA (1#32 <<< i.val) := by
  decide

/-- Theorem 1: Exact 4-element double-commutator kernel
    `ker([s0, s1]) ∩ ker([s0, s1] ∘ s0) = {0, 0x51002000, 0x80000000, 0xd1002000}`. -/
theorem double_comm_ker_iff_four (x : W32) :
    (comm x = 0#32 ∧ comm (s0 x) = 0#32) ↔
      (x = 0x00000000#32 ∨ x = 0x51002000#32 ∨ x = 0x80000000#32 ∨ x = 0xd1002000#32) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hv : ∀ p ∈ certA, p.1 x = false := by
      intro p hp
      simp only [certA, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> simp [h1, h2]
    have hx := kernel_of_cert certA fkA certA_linear certA_check x hv
    have hmem : lift fkA x = 0x00000000#32 ∨ lift fkA x = 0x51002000#32 ∨
                lift fkA x = 0x80000000#32 ∨ lift fkA x = 0xd1002000#32 := by
      simp only [fkA, lift]
      generalize x.getLsbD 31 = b1; generalize x.getLsbD 30 = b2
      revert b1 b2; decide
    rcases hmem with h | h | h | h
    · exact Or.inl (hx.trans h)
    · exact Or.inr (Or.inl (hx.trans h))
    · exact Or.inr (Or.inr (Or.inl (hx.trans h)))
    · exact Or.inr (Or.inr (Or.inr (hx.trans h)))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Theorem 2: All 12 basis vectors of `ker([s0, s1])` lie in `ker([s0, s1])`, while only
    `{0x51002000, 0x80000000}` (and their XOR `0xd1002000`) survive `comm (s0 x) = 0`. -/
theorem ker_comm_12_basis_and_sum_rel :
    let ker12 : List W32 := [
      0x00024000#32, 0x00210400#32, 0x00400800#32, 0x00801000#32,
      0x01002000#32, 0x02004000#32, 0x04008000#32, 0x08010000#32,
      0x10000000#32, 0x20000000#32, 0x40000000#32, 0x80000000#32]
    ker12.all (fun v => comm v == 0#32) = true ∧
    (0x51002000#32 ^^^ 0x80000000#32 = 0xd1002000#32) ∧
    (popcnt32 0x51002000#32 = 4) ∧
    (popcnt32 0xd1002000#32 = 5) ∧
    ((0x40000000#32 : W32) + 0x10000000#32 + 0x01000000#32 + 0x00002000#32 = 0x51002000#32) ∧
    ((0#32 - 0x40000000#32) + 0x10000000#32 + 0x01000000#32 + 0x00002000#32 = 0xd1002000#32) := by
  decide

def gf2Sched9 (x : W32) (t : Nat) : W32 :=
  let e8 := x; let e9 := s0 x; let e10 := x; let e11 := s1 (s0 x); let e12 := s1 x
  let e16 := s0 x; let e17 := x
  let e24 := s0 (s0 x); let e26 := s1 e24 ^^^ s0 e11 ^^^ e10
  let e31 := e24 ^^^ s0 e16; let e32 := s0 e17 ^^^ e16; let e33 := e26 ^^^ e17
  match t with
  | 8 => e8 | 9 => e9 | 10 => e10 | 11 => e11 | 12 => e12
  | 16 => e16 | 17 => e17 | 24 => e24 | 26 => e26
  | 31 => e31 | 32 => e32 | 33 => e33
  | _ => 0#32

private theorem gf2Sched9_is_recurrence (x : W32) (hc1 : comm x = 0#32) (hc2 : comm (s0 x) = 0#32) :
    (∀ j : Fin 23, gf2Sched9 x (16 + j.val) =
      s1 (gf2Sched9 x (16 + j.val - 2)) ^^^ gf2Sched9 x (16 + j.val - 7) ^^^
      s0 (gf2Sched9 x (16 + j.val - 15)) ^^^ gf2Sched9 x (16 + j.val - 16)) ∧
    gf2Sched9 x 24 = s0 (s0 x) ∧ gf2Sched9 x 26 = x ∧
    (∀ j : Fin 12, gf2Sched9 x (27 + j.val) = 0#32) := by
  have hs0_0 : s0 0#32 = 0#32 := by decide
  have hs1_0 : s1 0#32 = 0#32 := by decide
  have hcomm2 : s1 (s0 (s0 x)) = s0 (s1 (s0 x)) := by
    have h := congrArg (· ^^^ s0 (s1 (s0 x))) hc2
    simp only [comm, BitVec.zero_xor] at h
    calc s1 (s0 (s0 x))
        = (s0 (s1 (s0 x)) ^^^ s1 (s0 (s0 x))) ^^^ s0 (s1 (s0 x)) := by
            rw [BitVec.xor_comm (s0 (s1 (s0 x))), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      _ = s0 (s1 (s0 x)) := h
  have hcomm1 : s1 (s0 x) = s0 (s1 x) := by
    have h := congrArg (· ^^^ s0 (s1 x)) hc1
    simp only [comm, BitVec.zero_xor] at h
    calc s1 (s0 x)
        = (s0 (s1 x) ^^^ s1 (s0 x)) ^^^ s0 (s1 x) := by
            rw [BitVec.xor_comm (s0 (s1 x)), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      _ = s0 (s1 x) := h
  have he26 : s1 (s0 (s0 x)) ^^^ s0 (s1 (s0 x)) ^^^ x = x := by
    rw [hcomm2, BitVec.xor_self, BitVec.zero_xor]
  refine ⟨?_, rfl, he26, ?_⟩
  · intro j
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
    | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩
    | ⟨16, _⟩ | ⟨17, _⟩ | ⟨18, _⟩ | ⟨20, _⟩ | ⟨21, _⟩ | ⟨22, _⟩ =>
      simp [gf2Sched9, hs0_0, hs1_0, hcomm1, BitVec.xor_self]
    | ⟨8, _⟩ =>
      simp only [gf2Sched9, hs1_0, BitVec.zero_xor]
      rw [BitVec.xor_comm x (s0 (s0 x)), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    | ⟨12, _⟩ =>
      simp only [gf2Sched9, hs0_0, BitVec.xor_zero]
      rw [hcomm2, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_self]
    | ⟨19, _⟩ =>
      simp only [gf2Sched9, hs0_0, BitVec.xor_zero]
      rw [hcomm2, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_self, hs1_0]
    | ⟨_ + 23, h⟩ => omega
  · intro j
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
    | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ =>
      simp [gf2Sched9, he26, BitVec.xor_self]
    | ⟨_ + 12, h⟩ => omega

/-- Theorem 3: Exact `GF(2)` `W[8..38]` schedule values, `e[27..38] = 0`, and bit-weights
    for `b=31` (`0x80000000`), `null[1]` (`0x51002000`), and `0xd1002000`. -/
theorem closure9_gf2_exact_null1_sum_b31 :
    (∀ j : Fin 23, gf2Sched9 0x80000000#32 (16 + j.val) =
      s1 (gf2Sched9 0x80000000#32 (16 + j.val - 2)) ^^^ gf2Sched9 0x80000000#32 (16 + j.val - 7) ^^^
      s0 (gf2Sched9 0x80000000#32 (16 + j.val - 15)) ^^^ gf2Sched9 0x80000000#32 (16 + j.val - 16)) ∧
    (∀ j : Fin 23, gf2Sched9 0x51002000#32 (16 + j.val) =
      s1 (gf2Sched9 0x51002000#32 (16 + j.val - 2)) ^^^ gf2Sched9 0x51002000#32 (16 + j.val - 7) ^^^
      s0 (gf2Sched9 0x51002000#32 (16 + j.val - 15)) ^^^ gf2Sched9 0x51002000#32 (16 + j.val - 16)) ∧
    (∀ j : Fin 23, gf2Sched9 0xd1002000#32 (16 + j.val) =
      s1 (gf2Sched9 0xd1002000#32 (16 + j.val - 2)) ^^^ gf2Sched9 0xd1002000#32 (16 + j.val - 7) ^^^
      s0 (gf2Sched9 0xd1002000#32 (16 + j.val - 15)) ^^^ gf2Sched9 0xd1002000#32 (16 + j.val - 16)) ∧
    (∀ j : Fin 12, gf2Sched9 0x80000000#32 (27 + j.val) = 0#32) ∧
    (∀ j : Fin 12, gf2Sched9 0x51002000#32 (27 + j.val) = 0#32) ∧
    (∀ j : Fin 12, gf2Sched9 0xd1002000#32 (27 + j.val) = 0#32) ∧
    -- b=31: total 9-word HW = 25, CF R22..25 = 14 (2 + 5 + 7)
    (s0 0x80000000#32 = 0x11002000#32 ∧ s0 (s0 0x80000000#32) = 0x0a020000#32 ∧
     s1 (s0 0x80000000#32) = 0x14044aa8#32 ∧ s1 0x80000000#32 = 0x00205000#32 ∧
     popcnt32 (S1 0x80000000#32) = 3 ∧ popcnt32 (s1 0x0a020000#32) = 7 ∧
     (2 * popcnt32 0x80000000#32 + popcnt32 (0x0a020000#32 ||| S1 0x80000000#32) +
      (popcnt32 (S1 0x80000000#32) + popcnt32 0x80000000#32 + popcnt32 0x0a020000#32) = 14)) ∧
    -- null[1] = 0x51002000: total 9-word HW = 54, CF R22..25 = 51 (8 + 17 + 26)
    (s0 0x51002000#32 = 0x02821000#32 ∧ s0 (s0 0x51002000#32) = 0x84554680#32 ∧
     s1 (s0 0x51002000#32) = 0x4a00a195#32 ∧ s1 0x51002000#32 = 0x141462a8#32 ∧
     popcnt32 (S1 0x51002000#32) = 12 ∧ popcnt32 (s1 0x84554680#32) = 16 ∧
     (2 * popcnt32 0x51002000#32 + popcnt32 (0x84554680#32 ||| S1 0x51002000#32) +
      (popcnt32 (S1 0x51002000#32) + popcnt32 0x51002000#32 + popcnt32 0x84554680#32) = 51)) ∧
    -- 0xd1002000: total 9-word HW = 75, CF R22..25 = 61 (10 + 20 + 31)
    (s0 0xd1002000#32 = 0x13823000#32 ∧ s0 (s0 0xd1002000#32) = 0x8e574680#32 ∧
     s1 (s0 0xd1002000#32) = 0x5e04eb3d#32 ∧ s1 0xd1002000#32 = 0x143432a8#32 ∧
     popcnt32 (S1 0xd1002000#32) = 13 ∧ popcnt32 (s1 0x8e574680#32) = 15 ∧
     (2 * popcnt32 0xd1002000#32 + popcnt32 (0x8e574680#32 ||| S1 0xd1002000#32) +
      (popcnt32 (S1 0xd1002000#32) + popcnt32 0xd1002000#32 + popcnt32 0x8e574680#32) = 61)) := by
  have g80 := gf2Sched9_is_recurrence 0x80000000#32 (by decide) (by decide)
  have g51 := gf2Sched9_is_recurrence 0x51002000#32 (by decide) (by decide)
  have gd1 := gf2Sched9_is_recurrence 0xd1002000#32 (by decide) (by decide)
  exact ⟨g80.1, g51.1, gd1.1, g80.2.2.2, g51.2.2.2, gd1.2.2.2, by decide, by decide, by decide⟩

/-- Modular 9-word closure predicate: exact `dW[27..38] == 0 (mod 2^32)` across all 10 active equations. -/
def isModClosure9 (d8 d9 d10 d11 d12 d16 d17 d24 d26 : W32)
    (_w8 w9 w10 w11 w12 w16 w17 w24 w26 : W32) : Prop :=
  (s1 (w16 + d16) - s1 w16) + d11 = 0#32 ∧
  (s1 (w17 + d17) - s1 w17) + d12 = 0#32 ∧
  d17 + (s0 (w9 + d9) - s0 w9) + d8 = d24 ∧
  (s0 (w10 + d10) - s0 w10) + d9 = 0#32 ∧
  (s1 (w24 + d24) - s1 w24) + (s0 (w11 + d11) - s0 w11) + d10 = d26 ∧
  (s0 (w12 + d12) - s0 w12) + d11 = 0#32 ∧
  (s1 (w26 + d26) - s1 w26) + d12 = 0#32 ∧
  d24 + (s0 (w16 + d16) - s0 w16) = 0#32 ∧
  (s0 (w17 + d17) - s0 w17) + d16 = 0#32 ∧
  d26 + d17 = 0#32

/-- Theorem 4: Constructive modular `Z/2^32Z` 9-word closure for `null[1] = 0x51002000`!
    Although `strict x16 = s0(x)` forces `mod_naf(dW[24]) ≥ 9`, allowing carried `x16 = 0x0783f000`
    (`d16 = 0x01821000`, `hw(x16) = 10`, `hw(s0(x16)) = 18`!) collapses `dW[24]` all the way to
    `0x04008800` (`hw = 3, naf = 3`) while keeping `dW[27..38] == 0` identically mod `2^32`.
    Even at `dW[24] = 0x04008800`, the carry-free `R22..25` bit-cost is `42` (vs `12` for `Z_NEW`). -/
theorem null1_carried_closure9_d24_04008800_witness :
    let w16 : W32 := 0x130cff1e#32; let d16 : W32 := 0x01821000#32
    let w17 : W32 := 0x06a4aa08#32; let d17 : W32 := 0x50ffe000#32
    let w24 : W32 := 0xfbff7800#32; let d24 : W32 := 0x04008800#32
    let w26 : W32 := 0x7a346196#32; let d26 : W32 := 0xaf002000#32
    let w12 : W32 := 0x4e060c89#32; let d12 : W32 := 0xebf3e2a8#32
    isModClosure9 0x1afdacdd#32 0x52b07bc6#32 0xf381db62#32 0x79fe1dc3#32 d12 d16 d17 d24 d26
                  0x00000000#32 0x00000000#32 0x00000000#32 0x00000000#32 w12 w16 w17 w24 w26 ∧
    (w17 ^^^ (w17 + d17) = 0x51002000#32) ∧
    (popcnt32 d24 = 3) ∧
    (popcnt32 (s1 d24) = 9) ∧
    (w16 ^^^ (w16 + d16) = 0x0783f000#32) ∧
    (popcnt32 0x0783f000#32 = 10) ∧
    (popcnt32 (s0 0x0783f000#32) = 18) ∧
    (2 * popcnt32 0x51002000#32 + popcnt32 (d24 ||| S1 0x51002000#32) +
     (popcnt32 (S1 0x51002000#32) + popcnt32 0x51002000#32 + popcnt32 d24) = 42) := by
  unfold isModClosure9
  decide

/-- Theorem 5: Constructive modular `Z/2^32Z` 9-word closure for `0xd1002000`
    (`dW[27..38] == 0` mod `2^32`), collapsing `dW[24]` to `0x80ffff01` (`naf = 4`)
    via carried `d16 = 0xef7e3000` (`x16 = 0xf7867000`, `hw = 13`). -/
theorem sum_d1002000_carried_closure9_d24_80ffff01_witness :
    let w16 : W32 := 0x0c1c2651#32; let d16 : W32 := 0xef7e3000#32
    let w17 : W32 := 0x8ab3be8b#32; let d17 : W32 := 0xd0ffe000#32
    let w24 : W32 := 0x7f0000ff#32; let d24 : W32 := 0x80ffff01#32
    let w26 : W32 := 0xdb8d17f8#32; let d26 : W32 := 0x2f002000#32
    let w12 : W32 := 0x38a5d53a#32; let d12 : W32 := 0xec33ee98#32
    isModClosure9 0xaf0abf7a#32 0x1adb7e6e#32 0x43c4c76e#32 0x36057c59#32 d12 d16 d17 d24 d26
                  0x00000000#32 0x00000000#32 0x00000000#32 0x00000000#32 w12 w16 w17 w24 w26 ∧
    (w17 ^^^ (w17 + d17) = 0xd1002000#32) ∧
    (w26 ^^^ (w26 + d26) = 0xd1002000#32) ∧
    (w16 ^^^ (w16 + d16) = 0xf7867000#32) ∧
    (popcnt32 0xf7867000#32 = 13) ∧
    ((0x80000000#32 : W32) + 0x01000000#32 - 0x00000100#32 + 1#32 = 0x80ffff01#32) := by
  unfold isModClosure9
  decide

-- Exact universal minimal modular-NAF soundness & null[1] GF(2) dW[24] bound (>= 9 over all 1024 signs!)
private def nafTrans (w0 w1 w2 : Nat) (b : Bool) : Nat × Nat × Nat :=
  -- Carry-in/out encoded in {0 (-1), 1 (0), 2 (+1)} with pure Nat arithmetic (capped at 99!)
  match b with
  | false =>
      (Nat.min 99 (w0 + 1), Nat.min 99 (Nat.min (w0 + 1) (Nat.min w1 (w2 + 1))), Nat.min 99 (w2 + 1))
  | true =>
      (Nat.min 99 (Nat.min w0 (w1 + 1)), Nat.min 99 (Nat.min (w1 + 1) w2), 99)

private def minModNafFrom (d : Nat) (bits : Nat) (w0 w1 w2 : Nat) : Nat :=
  match bits with
  | 0 => Nat.min w0 (Nat.min w1 w2)
  | n + 1 =>
      let b := d % 2 == 1
      let (nw0, nw1, nw2) := nafTrans w0 w1 w2 b
      minModNafFrom (d / 2) n nw0 nw1 nw2

def minModNaf32 (d : W32) : Nat := minModNafFrom d.toNat 32 99 0 99

-- Clean shift-based popRange proof (zero Nat.ofNat wrapping issue!)
private theorem popRange_succ_lo (x : W32) (lo k : Nat) :
    popRange x lo (k + 1) = (if x.getLsbD lo then 1 else 0) + popRange x (lo + 1) k := by
  rw [show k + 1 = 1 + k by omega, popRange_add]
  simp [popRange]

private def natPopRange (x lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if x.testBit (lo + n) then 1 else 0) + natPopRange x lo n

private theorem popRange_eq_natPopRange (x : W32) (lo n : Nat) :
    popRange x lo n = natPopRange x.toNat lo n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [popRange, natPopRange, ih, BitVec.getLsbD]

private theorem natPopRange_succ_lo (x lo k : Nat) :
    natPopRange x lo (k + 1) = (if x.testBit lo then 1 else 0) + natPopRange x (lo + 1) k := by
  induction k with
  | zero => simp [natPopRange]
  | succ k ih =>
    change (if x.testBit (lo + (k + 1)) then 1 else 0) + natPopRange x lo (k + 1) =
           (if x.testBit lo then 1 else 0) + ((if x.testBit (lo + 1 + k) then 1 else 0) + natPopRange x (lo + 1) k)
    rw [ih, show lo + (k + 1) = lo + 1 + k by omega]
    omega

private theorem min_le_min {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : Nat.min a b ≤ Nat.min c d := by
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left a b) h1, Nat.le_trans (Nat.min_le_right a b) h2⟩

private theorem min_add_le (a b c : Nat) : Nat.min (a + c) (b + c) ≤ Nat.min a b + c := by
  by_cases h : a ≤ b
  · rw [show Nat.min a b = a from Nat.min_eq_left h]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_refl _)
  · rw [show Nat.min a b = b from Nat.min_eq_right (by omega)]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_refl _)

private theorem min_cap_comm (K a b : Nat) :
    Nat.min K (Nat.min a b) = Nat.min (Nat.min K a) (Nat.min K b) := by
  apply Nat.le_antisymm
  · exact Nat.le_min.mpr ⟨min_le_min (Nat.le_refl K) (Nat.min_le_left a b),
                         min_le_min (Nat.le_refl K) (Nat.min_le_right a b)⟩
  · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left K a),
      Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right K a),
                      Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right K b)⟩⟩

private theorem nafTrans_mono (a0 a1 a2 b0 b1 b2 : Nat) (b : Bool)
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    (nafTrans a0 a1 a2 b).1 ≤ (nafTrans b0 b1 b2 b).1 ∧
    (nafTrans a0 a1 a2 b).2.1 ≤ (nafTrans b0 b1 b2 b).2.1 ∧
    (nafTrans a0 a1 a2 b).2.2 ≤ (nafTrans b0 b1 b2 b).2.2 := by
  cases b <;> simp only [nafTrans]
  · exact ⟨min_le_min (Nat.le_refl _) (by omega),
           min_le_min (Nat.le_refl _) (min_le_min (by omega) (min_le_min h1 (by omega))),
           min_le_min (Nat.le_refl _) (by omega)⟩
  · exact ⟨min_le_min (Nat.le_refl _) (min_le_min h0 (by omega)),
           min_le_min (Nat.le_refl _) (min_le_min (by omega) h2),
           Nat.le_refl _⟩

private theorem minModNafFrom_mono (d bits a0 a1 a2 b0 b1 b2 : Nat)
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    minModNafFrom d bits a0 a1 a2 ≤ minModNafFrom d bits b0 b1 b2 := by
  induction bits generalizing d a0 a1 a2 b0 b1 b2 with
  | zero => exact min_le_min h0 (min_le_min h1 h2)
  | succ k ih =>
    simp only [minModNafFrom]
    have ⟨m0, m1, m2⟩ := nafTrans_mono a0 a1 a2 b0 b1 b2 (d % 2 == 1) h0 h1 h2
    exact ih (d / 2) _ _ _ _ _ _ m0 m1 m2

private theorem minModNafFrom_add_const (d bits w0 w1 w2 c : Nat) :
    minModNafFrom d bits (w0 + c) (w1 + c) (w2 + c) ≤ minModNafFrom d bits w0 w1 w2 + c := by
  induction bits generalizing d w0 w1 w2 with
  | zero =>
    exact Nat.le_trans (min_le_min (Nat.le_refl _) (min_add_le w1 w2 c)) (min_add_le w0 (Nat.min w1 w2) c)
  | succ k ih =>
    simp only [minModNafFrom]
    have hcap : ∀ x : Nat, Nat.min 99 (x + c) ≤ Nat.min 99 x + c := fun x =>
      Nat.le_trans (min_le_min (by omega : 99 ≤ 99 + c) (Nat.le_refl _)) (min_add_le 99 x c)
    have hstep : ∀ (b : Bool),
        (nafTrans (w0 + c) (w1 + c) (w2 + c) b).1 ≤ (nafTrans w0 w1 w2 b).1 + c ∧
        (nafTrans (w0 + c) (w1 + c) (w2 + c) b).2.1 ≤ (nafTrans w0 w1 w2 b).2.1 + c ∧
        (nafTrans (w0 + c) (w1 + c) (w2 + c) b).2.2 ≤ (nafTrans w0 w1 w2 b).2.2 + c := by
      intro b; cases b <;> simp only [nafTrans]
      · refine ⟨by rw [show w0 + c + 1 = (w0 + 1) + c by omega]; exact hcap _,
                ?_,
                by rw [show w2 + c + 1 = (w2 + 1) + c by omega]; exact hcap _⟩
        have t1 : Nat.min (w1 + c) (w2 + c + 1) ≤ Nat.min w1 (w2 + 1) + c := by
          rw [show w2 + c + 1 = (w2 + 1) + c by omega]; exact min_add_le _ _ _
        have t2 : Nat.min (w0 + c + 1) (Nat.min (w1 + c) (w2 + c + 1)) ≤ Nat.min (w0 + 1) (Nat.min w1 (w2 + 1)) + c :=
          Nat.le_trans (min_le_min (by omega) t1) (min_add_le _ _ _)
        exact Nat.le_trans (min_le_min (Nat.le_refl _) t2) (hcap _)
      · refine ⟨?_, ?_, by omega⟩
        · have t1 : Nat.min (w0 + c) (w1 + c + 1) ≤ Nat.min w0 (w1 + 1) + c := by
            rw [show w1 + c + 1 = (w1 + 1) + c by omega]; exact min_add_le _ _ _
          exact Nat.le_trans (min_le_min (Nat.le_refl _) t1) (hcap _)
        · have t1 : Nat.min (w1 + c + 1) (w2 + c) ≤ Nat.min (w1 + 1) w2 + c := by
            rw [show w1 + c + 1 = (w1 + 1) + c by omega]; exact min_add_le _ _ _
          exact Nat.le_trans (min_le_min (Nat.le_refl _) t1) (hcap _)
    have ⟨s0, s1, s2⟩ := hstep (d % 2 == 1)
    have hm := minModNafFrom_mono (d / 2) k _ _ _ _ _ _ s0 s1 s2
    exact Nat.le_trans hm (ih (d / 2) _ _ _)

private theorem nafTrans_le_vec (pv nv : Nat) (c_in : Int) (hp : pv = 0 ∨ pv = 1) (hn : nv = 0 ∨ nv = 1)
    (hdisj : pv &&& nv = 0) (hc : c_in = -1 ∨ c_in = 0 ∨ c_in = 1) :
    let t := (pv : Int) - (nv : Int) + c_in
    let db := t % 2
    let b := db == 1
    let c_out := (t - db) / 2
    let r := nafTrans (if c_in = -1 then 0 else 99) (if c_in = 0 then 0 else 99) (if c_in = 1 then 0 else 99) b
    (c_out = -1 ∨ c_out = 0 ∨ c_out = 1) ∧
    r.1 ≤ (if c_out = -1 then 0 else 99) + (pv + nv) ∧
    r.2.1 ≤ (if c_out = 0 then 0 else 99) + (pv + nv) ∧
    r.2.2 ≤ (if c_out = 1 then 0 else 99) + (pv + nv) := by
  rcases hp with rfl | rfl <;> rcases hn with rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    (try cases hdisj) <;> decide

private theorem two_dvd_two_pow_succ (k : Nat) : (2 : Int) ∣ ((2 ^ (k + 1) : Nat) : Int) :=
  ⟨(2 ^ k : Nat), by exact_mod_cast (show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ]; omega)⟩

private theorem minModNafFrom_sound_clean : ∀ (bits p n : Nat) (c_in : Int),
    p &&& n = 0 →
    (c_in = -1 ∨ c_in = 0 ∨ c_in = 1) →
    minModNafFrom (Int.toNat (((p : Int) - (n : Int) + c_in) % (2 ^ bits : Nat))) bits
      (if c_in = -1 then 0 else 99) (if c_in = 0 then 0 else 99) (if c_in = 1 then 0 else 99) ≤
      natPopRange p 0 bits + natPopRange n 0 bits := by
  intro bits
  induction bits with
  | zero =>
    intro p n c_in _ hc
    simp only [minModNafFrom, natPopRange, Nat.add_zero]
    rcases hc with rfl | rfl | rfl <;> simp
  | succ k ih =>
    intro p n c_in hdisj hc
    let pv := p % 2
    let nv := n % 2
    let t := (pv : Int) - (nv : Int) + c_in
    let db : Int := t % 2
    let b : Bool := db == 1
    let c_out : Int := (t - db) / 2
    have hdiv_disj : (p / 2) &&& (n / 2) = 0 := by
      have h := congrArg (· / 2) hdisj
      rw [Nat.and_div_two_pow (n := 1)] at h
      simpa using h
    have hmod_disj : pv &&& nv = 0 := by
      have h := congrArg (· % 2) hdisj
      rw [Nat.and_mod_two_pow (n := 1)] at h
      simpa [pv, nv] using h
    have hbit_eq : ((Int.toNat (((p : Int) - (n : Int) + c_in) % (2 ^ (k + 1) : Nat))) % 2 == 1) = b := by
      have h1 : (((p : Int) - (n : Int) + c_in) % (2 ^ (k + 1) : Nat)) % 2 = db := by
        rw [Int.emod_emod_of_dvd _ (two_dvd_two_pow_succ k)]
        have : (p : Int) - (n : Int) + c_in = 2 * ((p / 2 : Int) - (n / 2 : Int)) + t := by omega
        rw [this]; omega
      have hnn : 0 ≤ ((p : Int) - (n : Int) + c_in) % (2 ^ (k + 1) : Nat) :=
        Int.emod_nonneg _ (by have := Nat.two_pow_pos (k + 1); omega)
      have h2 : (Int.toNat (((p : Int) - (n : Int) + c_in) % (2 ^ (k + 1) : Nat))) % 2 = Int.toNat db := by
        rw [← h1]; omega
      rw [h2]; simp only [b]; have : db = 0 ∨ db = 1 := by omega
      rcases this with hd | hd <;> simp [hd]
    have hq_eq : Int.toNat (((p : Int) - (n : Int) + c_in) % (2 ^ (k + 1) : Nat)) / 2 =
                 Int.toNat (((p / 2 : Int) - (n / 2 : Int) + c_out) % (2 ^ k : Nat)) := by
      have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
        exact_mod_cast (show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ]; omega)
      have hpos : (0 : Int) < ((2 ^ k : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos k
      let q : Int := ((p / 2 : Nat) : Int) - ((n / 2 : Nat) : Int) + c_out
      have hdecomp : (p : Int) - (n : Int) + c_in = 2 * q + db := by
        change (p : Int) - (n : Int) + c_in = 2 * (((p / 2 : Nat) : Int) - ((n / 2 : Nat) : Int) + c_out) + db
        omega
      have hdb : db = 0 ∨ db = 1 := by omega
      have hmod2 : (2 * q + db) % (2 * ((2 ^ k : Nat) : Int)) = 2 * (q % ((2 ^ k : Nat) : Int)) + db := by
        have hr0 : 0 ≤ q % ((2 ^ k : Nat) : Int) := Int.emod_nonneg q (by omega)
        have hr1 : q % ((2 ^ k : Nat) : Int) < ((2 ^ k : Nat) : Int) := Int.emod_lt_of_pos q hpos
        let qd := q / ((2 ^ k : Nat) : Int)
        let qr := q % ((2 ^ k : Nat) : Int)
        have hqeq : q = ((2 ^ k : Nat) : Int) * qd + qr := (Int.mul_ediv_add_emod q _).symm
        have heq_lhs : 2 * q + db = (2 * qr + db) + (2 * ((2 ^ k : Nat) : Int)) * qd := by
          have hmul : 2 * q = 2 * ((2 ^ k : Nat) : Int) * qd + 2 * qr := by
            rw [hqeq, Int.mul_add, ← Int.mul_assoc]
          omega
        rw [heq_lhs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hpow, hdecomp, hmod2]
      have hr0 : 0 ≤ q % ((2 ^ k : Nat) : Int) := Int.emod_nonneg q (by omega)
      have hdiv2 : ∀ a b : Int, 0 ≤ a → (b = 0 ∨ b = 1) → Int.toNat (2 * a + b) / 2 = Int.toNat a := by
        intro a b ha hb; rcases hb with rfl | rfl <;> omega
      have hq_nat : (((p / 2 : Nat) : Int) - ((n / 2 : Nat) : Int) + c_out) =
                    ((p : Int) / 2 - (n : Int) / 2 + c_out) := by
        rw [Int.natCast_ediv, Int.natCast_ediv]; rfl
      rw [← hq_nat]
      exact hdiv2 (q % ((2 ^ k : Nat) : Int)) db hr0 hdb
    have hvec := nafTrans_le_vec pv nv c_in (by omega) (by omega) hmod_disj hc
    have hpop_step : ∀ x : Nat, natPopRange x 0 (k + 1) = x % 2 + natPopRange (x / 2) 0 k := by
      intro x
      rw [natPopRange_succ_lo]
      have h0 : (if x.testBit 0 then 1 else 0) = x % 2 := by
        have htb0 : x.testBit 0 = (x % 2 == 1) := by
          rw [Nat.testBit_zero]
          have : x % 2 = 0 ∨ x % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        rw [htb0]; have : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      have hx : ∀ r a, natPopRange x (a + 1) r = natPopRange (x / 2) a r := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ihr => intro a; simp only [natPopRange, show a + 1 + r = a + r + 1 by omega, Nat.testBit_succ, ihr]
      rw [h0, hx k 0]
    simp only [minModNafFrom, hbit_eq, hq_eq, hpop_step]
    have hcast_div : ((p : Int) / 2 - (n : Int) / 2 + c_out) = ((p / 2 : Nat) : Int) - ((n / 2 : Nat) : Int) + c_out := by
      rw [Int.natCast_ediv, Int.natCast_ediv]; rfl
    rw [hcast_div]
    have hm := minModNafFrom_mono (Int.toNat ((((p / 2 : Nat) : Int) - ((n / 2 : Nat) : Int) + c_out) % (2 ^ k : Nat))) k _ _ _ _ _ _
      hvec.2.1 hvec.2.2.1 hvec.2.2.2
    have hadd := minModNafFrom_add_const (Int.toNat ((((p / 2 : Nat) : Int) - ((n / 2 : Nat) : Int) + c_out) % (2 ^ k : Nat))) k
      (if c_out = -1 then 0 else 99) (if c_out = 0 then 0 else 99) (if c_out = 1 then 0 else 99) (pv + nv)
    have hrec := ih (p / 2) (n / 2) c_out hdiv_disj hvec.1
    have hpm : pv + nv = p % 2 + n % 2 := rfl
    exact Nat.le_trans hm (Nat.le_trans hadd (by rw [hpm]; omega))

/-- Theorem 6: Universal exact soundness of `minModNaf32`: for ALL disjoint `p, n : BitVec 32`,
    `minModNaf32 (p - n) ≤ popcnt32 p + popcnt32 n`. -/
theorem minModNaf32_le_pop_sum_clean (p n : W32) (hdisj : p &&& n = 0#32) :
    minModNaf32 (p - n) ≤ popcnt32 p + popcnt32 n := by
  have hnat : p.toNat &&& n.toNat = 0 := by simpa [BitVec.toNat_and] using congrArg BitVec.toNat hdisj
  have h := minModNafFrom_sound_clean 32 p.toNat n.toNat 0 hnat (Or.inr (Or.inl rfl))
  have heq : Int.toNat (((p.toNat : Int) - (n.toNat : Int) + 0) % (2 ^ 32 : Nat)) = (p - n).toNat := by
    rw [BitVec.toNat_sub]
    have hp := p.isLt; have hn := n.isLt; omega
  rw [heq] at h
  simpa [minModNaf32, popcnt32, popRange_eq_natPopRange] using h

private def nafTrans9 (w0 w1 w2 : Nat) (b : Bool) : Nat × Nat × Nat :=
  match b with
  | false =>
      (Nat.min 9 (w0 + 1), Nat.min 9 (Nat.min (w0 + 1) (Nat.min w1 (w2 + 1))), Nat.min 9 (w2 + 1))
  | true =>
      (Nat.min 9 (Nat.min w0 (w1 + 1)), Nat.min 9 (Nat.min (w1 + 1) w2), 9)

private def minModNafFrom9 (d : Nat) (bits : Nat) (w0 w1 w2 : Nat) : Nat :=
  match bits with
  | 0 => Nat.min w0 (Nat.min w1 w2)
  | n + 1 =>
      let b := d % 2 == 1
      let (nw0, nw1, nw2) := nafTrans9 w0 w1 w2 b
      minModNafFrom9 (d / 2) n nw0 nw1 nw2

private theorem nafTrans9_comm (w0 w1 w2 : Nat) (b : Bool) :
    Nat.min 9 (nafTrans w0 w1 w2 b).1 = (nafTrans9 (Nat.min 9 w0) (Nat.min 9 w1) (Nat.min 9 w2) b).1 ∧
    Nat.min 9 (nafTrans w0 w1 w2 b).2.1 = (nafTrans9 (Nat.min 9 w0) (Nat.min 9 w1) (Nat.min 9 w2) b).2.1 ∧
    Nat.min 9 (nafTrans w0 w1 w2 b).2.2 = (nafTrans9 (Nat.min 9 w0) (Nat.min 9 w1) (Nat.min 9 w2) b).2.2 := by
  have hcap99 : ∀ x : Nat, Nat.min 9 (Nat.min 99 x) = Nat.min 9 x := fun x => by
    apply Nat.le_antisymm
    · exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩
    · exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (by omega), Nat.min_le_right _ _⟩⟩
  have hcp1 : ∀ x : Nat, Nat.min 9 (x + 1) = Nat.min 9 (Nat.min 9 x + 1) := fun x => by
    by_cases h : x ≤ 9
    · rw [show Nat.min 9 x = x from Nat.min_eq_right h]
    · rw [show Nat.min 9 x = 9 from Nat.min_eq_left (by omega),
          show Nat.min 9 (x + 1) = 9 from Nat.min_eq_left (by omega),
          show Nat.min 9 (9 + 1) = 9 from by decide]
  have hc1 : ∀ x : Nat, Nat.min 9 (Nat.min 99 (x + 1)) = Nat.min 9 (Nat.min 9 x + 1) := fun x => by
    rw [hcap99, hcp1]
  have hc2 : ∀ a b : Nat, Nat.min 9 (Nat.min 99 (Nat.min a b)) = Nat.min (Nat.min 9 a) (Nat.min 9 b) := fun a b => by
    rw [hcap99, min_cap_comm]
  have hc2' : ∀ a b : Nat, Nat.min 9 (Nat.min 99 (Nat.min a b)) = Nat.min 9 (Nat.min (Nat.min 9 a) (Nat.min 9 b)) := fun a b => by
    rw [hc2]
    exact (Nat.min_eq_right (Nat.le_trans (Nat.min_le_left (Nat.min 9 a) (Nat.min 9 b)) (Nat.min_le_left 9 a))).symm
  cases b <;> simp only [nafTrans, nafTrans9]
  · refine ⟨hc1 w0, ?_, hc1 w2⟩
    rw [hcap99, min_cap_comm 9 (w0 + 1) (Nat.min w1 (w2 + 1)), min_cap_comm 9 w1 (w2 + 1), hcp1 w0, hcp1 w2]
    have h3 : ∀ a b c : Nat,
        Nat.min (Nat.min 9 a) (Nat.min (Nat.min 9 b) (Nat.min 9 c)) =
        Nat.min 9 (Nat.min a (Nat.min b c)) := fun a b c =>
      Nat.le_antisymm
        (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
          Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _),
            Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)),
              Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))⟩⟩⟩)
        (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩,
          Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))⟩,
            Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))⟩⟩⟩)
    have hmid : Nat.min 9 (Nat.min (Nat.min 9 w0 + 1) (Nat.min (Nat.min 9 w1) (Nat.min 9 w2 + 1))) =
                Nat.min 9 (Nat.min (Nat.min 9 w0 + 1) (Nat.min w1 (Nat.min 9 w2 + 1))) := by
      rw [← h3 (Nat.min 9 w0 + 1) (Nat.min 9 w1) (Nat.min 9 w2 + 1),
          ← h3 (Nat.min 9 w0 + 1) w1 (Nat.min 9 w2 + 1),
          show Nat.min 9 (Nat.min 9 w1) = Nat.min 9 w1 from
            Nat.le_antisymm (Nat.min_le_right _ _) (Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_refl _⟩)]
    exact (h3 (Nat.min 9 w0 + 1) w1 (Nat.min 9 w2 + 1)).trans hmid.symm
  · have h2 : ∀ a b : Nat, Nat.min (Nat.min 9 a) (Nat.min 9 b) = Nat.min 9 (Nat.min (Nat.min 9 a) b) := fun a b =>
      Nat.le_antisymm
        (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
          Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩⟩)
        (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _),
          Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩⟩)
    refine ⟨?_, ?_, rfl⟩
    · rw [hc2 w0 (w1 + 1), hcp1 w1]; exact h2 w0 (Nat.min 9 w1 + 1)
    · rw [hc2 (w1 + 1) w2, hcp1 w1]
      apply Nat.le_antisymm
      · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
          Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _), Nat.min_le_right _ _⟩⟩
      · exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩

private theorem minModNafFrom9_comm (d bits w0 w1 w2 : Nat) :
    Nat.min 9 (minModNafFrom d bits w0 w1 w2) =
    minModNafFrom9 d bits (Nat.min 9 w0) (Nat.min 9 w1) (Nat.min 9 w2) := by
  induction bits generalizing d w0 w1 w2 with
  | zero =>
    simp only [minModNafFrom, minModNafFrom9]
    rw [min_cap_comm 9 w0 (Nat.min w1 w2), min_cap_comm 9 w1 w2]
  | succ k ih =>
    simp only [minModNafFrom, minModNafFrom9]
    have ⟨c0, c1, c2⟩ := nafTrans9_comm w0 w1 w2 (d % 2 == 1)
    rw [ih (d / 2), c0, c1, c2]

private def dedupStates (xs : List (Nat × Nat × Nat × Int)) : List (Nat × Nat × Nat × Int) :=
  xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

private theorem mem_dedupStates {xs : List (Nat × Nat × Nat × Int)} {x : Nat × Nat × Nat × Int}
    (h : x ∈ xs) : x ∈ dedupStates xs := by
  have hfold : ∀ (ys acc : List (Nat × Nat × Nat × Int)),
      (x ∈ acc ∨ x ∈ ys) → x ∈ ys.foldl (fun a e => if a.contains e then a else e :: a) acc := by
    intro ys
    induction ys with
    | nil => intro acc hacc; simpa using hacc
    | cons y ys ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      by_cases hc : acc.contains y = true
      · simp only [hc, ↓reduceIte]
        rcases hacc with h1 | h2
        · exact Or.inl h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact Or.inl (List.contains_iff_mem.mp hc)
          · exact Or.inr h3
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rcases hacc with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr h3
  exact hfold xs [] (Or.inr h)

private def nafDpStep (states : List (Nat × Nat × Nat × Int)) (active : Bool) :
    List (Nat × Nat × Nat × Int) :=
  dedupStates <| states.flatMap fun (w0, w1, w2, c) =>
    (if active then [(-1 : Int), 1] else [0]).map fun sg =>
      let t := c + sg
      let db := t % 2
      let b : Bool := db == 1
      let nc := (t - db) / 2
      let (nw0, nw1, nw2) := nafTrans9 w0 w1 w2 b
      (nw0, nw1, nw2, nc)

private def nafDpRun (mask : Nat) : Nat → List (Nat × Nat × Nat × Int) → List (Nat × Nat × Nat × Int)
  | 0, states => states
  | k + 1, states => nafDpRun (mask / 2) k (nafDpStep states (mask % 2 == 1))

private def signedSumLsb (mask : Nat) (s : Nat → Bool) : Nat → Int
  | 0 => 0
  | k + 1 =>
      let sg : Int := if mask % 2 == 1 then (if s 0 then 1 else -1) else 0
      sg + 2 * signedSumLsb (mask / 2) (fun j => s (j + 1)) k

private theorem nafDpRun_sound (mask : Nat) (s : Nat → Bool) :
    ∀ (bits : Nat) (w0 w1 w2 : Nat) (c : Int) (states : List (Nat × Nat × Nat × Int)),
      (w0, w1, w2, c) ∈ states →
      ∃ (w0' w1' w2' : Nat) (c' : Int),
        (w0', w1', w2', c') ∈ nafDpRun mask bits states ∧
        minModNafFrom9 (Int.toNat ((signedSumLsb mask s bits + c) % (2 ^ bits : Nat))) bits w0 w1 w2 =
          Nat.min w0' (Nat.min w1' w2') := by
  intro bits
  induction bits generalizing mask s with
  | zero =>
    intro w0 w1 w2 c states hmem
    exact ⟨w0, w1, w2, c, hmem, rfl⟩
  | succ k ih =>
    intro w0 w1 w2 c states hmem
    let sg : Int := if mask % 2 == 1 then (if s 0 then 1 else -1) else 0
    let t : Int := c + sg
    let db : Int := t % 2
    let b : Bool := db == 1
    let nc : Int := (t - db) / 2
    let nw := nafTrans9 w0 w1 w2 b
    have hsg_mem : sg ∈ (if (mask % 2 == 1) then [(-1 : Int), 1] else [0]) := by
      by_cases hm : (mask % 2 == 1) = true
      · simp only [sg, hm, ↓reduceIte]; cases s 0 <;> simp
      · simp only [sg, hm, Bool.false_eq_true, ↓reduceIte]; simp
    have hstep_mem : (nw.1, nw.2.1, nw.2.2, nc) ∈ nafDpStep states (mask % 2 == 1) := by
      apply mem_dedupStates
      refine List.mem_flatMap.mpr ⟨(w0, w1, w2, c), hmem, ?_⟩
      exact List.mem_map.mpr ⟨sg, hsg_mem, rfl⟩
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      exact_mod_cast (show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ]; omega)
    have hpos : (0 : Int) < ((2 ^ k : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos k
    let rest : Int := signedSumLsb (mask / 2) (fun j => s (j + 1)) k
    let q : Int := rest + nc
    have hdecomp : signedSumLsb mask s (k + 1) + c = 2 * q + db := by
      change (sg + 2 * rest) + c = 2 * (rest + nc) + db; omega
    have hdb : db = 0 ∨ db = 1 := by omega
    have hmod2 : (2 * q + db) % (2 * ((2 ^ k : Nat) : Int)) = 2 * (q % ((2 ^ k : Nat) : Int)) + db := by
      have hr0 : 0 ≤ q % ((2 ^ k : Nat) : Int) := Int.emod_nonneg q (by omega)
      have hr1 : q % ((2 ^ k : Nat) : Int) < ((2 ^ k : Nat) : Int) := Int.emod_lt_of_pos q hpos
      let qd := q / ((2 ^ k : Nat) : Int)
      let qr := q % ((2 ^ k : Nat) : Int)
      have hqeq : q = ((2 ^ k : Nat) : Int) * qd + qr := (Int.mul_ediv_add_emod q _).symm
      have heq_lhs : 2 * q + db = (2 * qr + db) + (2 * ((2 ^ k : Nat) : Int)) * qd := by
        have hmul : 2 * q = 2 * ((2 ^ k : Nat) : Int) * qd + 2 * qr := by
          rw [hqeq, Int.mul_add, ← Int.mul_assoc]
        omega
      rw [heq_lhs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hr0 : 0 ≤ q % ((2 ^ k : Nat) : Int) := Int.emod_nonneg q (by omega)
    have hbit : (Int.toNat ((signedSumLsb mask s (k + 1) + c) % (2 ^ (k + 1) : Nat)) % 2 == 1) = b := by
      rw [hpow, hdecomp, hmod2]
      simp only [b]; rcases hdb with hd | hd <;> simp [hd] <;> omega
    have hquot : Int.toNat ((signedSumLsb mask s (k + 1) + c) % (2 ^ (k + 1) : Nat)) / 2 =
                 Int.toNat (q % ((2 ^ k : Nat) : Int)) := by
      rw [hpow, hdecomp, hmod2]
      rcases hdb with hd | hd <;> simp [hd] <;> omega
    have ⟨w0', w1', w2', c', hmem', heq'⟩ :=
      ih (mask / 2) (fun j => s (j + 1)) nw.1 nw.2.1 nw.2.2 nc (nafDpStep states (mask % 2 == 1)) hstep_mem
    refine ⟨w0', w1', w2', c', hmem', ?_⟩
    simp only [minModNafFrom9, hbit, hquot]
    exact heq'

private def null1_s0s0_bits : List Nat := [7, 9, 10, 14, 16, 18, 20, 22, 26, 31]

private def signedFromMask (bits : List Nat) (m : Nat) : W32 :=
  bits.zipIdx.foldl (fun acc (b, idx) =>
    if (m >>> idx) &&& 1 == 1 then acc + (1#32 <<< b) else acc - (1#32 <<< b)) 0#32

private def bitIdxOf (bits : List Nat) (k : Nat) : Nat :=
  match bits.zipIdx.find? (fun p => p.1 == k) with
  | some p => p.2
  | none => 0

private theorem signedFromMask_null1_toNat (m : Nat) :
    let s (k : Nat) : Bool := (m >>> bitIdxOf null1_s0s0_bits k) &&& 1 == 1
    (signedFromMask null1_s0s0_bits m).toNat =
      Int.toNat (signedSumLsb 0x84554680 s 32 % (2 ^ 32 : Nat)) := by
  intro s
  have hbit : ∀ (acc : W32) (idx b : Nat),
      (if (m >>> idx) &&& 1 == 1 then acc + (1#32 <<< b) else acc - (1#32 <<< b)) =
      acc + (if (m >>> idx) &&& 1 == 1 then (1#32 <<< b) else -(1#32 <<< b)) := by
    intro acc idx b; cases ((m >>> idx) &&& 1 == 1) <;> simp [BitVec.sub_eq_add_neg]
  have hterm : ∀ (idx b : Nat), b < 32 →
      ((if (m >>> idx) &&& 1 == 1 then (1#32 <<< b) else -(1#32 <<< b)).toNat : Int) % 4294967296 =
      (if (m >>> idx) &&& 1 == 1 then ((2 ^ b : Nat) : Int) else -((2 ^ b : Nat) : Int)) % 4294967296 := by
    intro idx b hb
    have hlt : 2 ^ b < 4294967296 := Nat.pow_lt_pow_right (by omega) hb
    have hsh : (1#32 <<< b).toNat = 2 ^ b := by
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show (1 : Nat) % 2 ^ 32 = 1 by rfl, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 2 ^ b < 2 ^ 32)]
    cases ((m >>> idx) &&& 1 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_neg, hsh]
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hmod : (2 ^ 32 - 2 ^ b) % 2 ^ 32 = 2 ^ 32 - 2 ^ b := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      omega
    · simp only [↓reduceIte, hsh]
  have hadd_mod : ∀ (a b : W32),
      ((a + b).toNat : Int) % 4294967296 = ((a.toNat : Int) + (b.toNat : Int)) % 4294967296 := by
    intro a b; simp only [BitVec.toNat_add]; omega
  have hs_eq : signedSumLsb 0x84554680 s 32 =
      (if s 7  then (128 : Int) else -128) +
      (if s 9  then 512 else -512) +
      (if s 10 then 1024 else -1024) +
      (if s 14 then 16384 else -16384) +
      (if s 16 then 65536 else -65536) +
      (if s 18 then 262144 else -262144) +
      (if s 20 then 1048576 else -1048576) +
      (if s 22 then 4194304 else -4194304) +
      (if s 26 then 67108864 else -67108864) +
      (if s 31 then 2147483648 else -2147483648) := by
    have hstep0 : ∀ (mask : Nat) (f : Nat → Bool) (k : Nat), mask % 2 = 0 →
        signedSumLsb mask f (k + 1) = 2 * signedSumLsb (mask / 2) (fun j => f (j + 1)) k := by
      intro mask f k hm; simp [signedSumLsb, hm]
    have hstep1 : ∀ (mask : Nat) (f : Nat → Bool) (k : Nat), mask % 2 = 1 →
        signedSumLsb mask f (k + 1) = (if f 0 then 1 else -1) + 2 * signedSumLsb (mask / 2) (fun j => f (j + 1)) k := by
      intro mask f k hm; simp [signedSumLsb, hm]
    have hshift : ∀ (mask : Nat) (f : Nat → Bool) (d k : Nat),
        mask % (2 ^ d) = 0 →
        signedSumLsb mask f (k + d) = (2 ^ d : Int) * signedSumLsb (mask / 2 ^ d) (fun j => f (j + d)) k := by
      intro mask f d; induction d generalizing mask f with
      | zero => intro k _; simp
      | succ d ih =>
        intro k hm
        have hm2 : mask % 2 = 0 := by
          have : 2 ∣ 2 ^ (d + 1) := ⟨2 ^ d, by rw [Nat.pow_succ]; omega⟩
          have := Nat.mod_mod_of_dvd mask this; rw [hm] at this; exact this.symm
        rw [show k + (d + 1) = (k + d) + 1 by omega, hstep0 _ _ _ hm2]
        have hdm : (mask / 2) % 2 ^ d = 0 := by
          have hdvd : (2 * 2 ^ d) ∣ mask := Nat.dvd_of_mod_eq_zero (by rwa [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [Nat.pow_succ]; omega])
          rcases hdvd with ⟨q, hq⟩
          rw [hq, show 2 * 2 ^ d * q / 2 = 2 ^ d * q by
            rw [Nat.mul_assoc]; exact Nat.mul_div_cancel_left (2 ^ d * q) (by omega)]
          exact Nat.mul_mod_right (2 ^ d) q
        rw [ih (mask / 2) (fun j => f (j + 1)) k hdm]
        have hpow : (2 ^ (d + 1) : Int) = 2 * (2 ^ d : Int) := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
          exact_mod_cast this
        have hdiv : mask / 2 / 2 ^ d = mask / 2 ^ (d + 1) := by
          rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ d = 2 ^ (d + 1) by rw [Nat.pow_succ]; omega]
        have hfn : (fun j => f (j + d + 1)) = (fun j => f (j + (d + 1))) := by
          funext j; rfl
        rw [hpow, Int.mul_assoc, hdiv, hfn]
    rw [show (32 : Nat) = 25 + 7 by rfl, hshift 0x84554680 s 7 25 (by decide)]
    rw [show (0x84554680 / 2 ^ 7 : Nat) = 0x0108aa8d by decide, show (25 : Nat) = 24 + 1 by rfl, hstep1 _ _ _ (by decide)]
    rw [show (0x0108aa8d / 2 : Nat) = 0x00845546 by decide, show (24 : Nat) = 23 + 1 by rfl, hstep0 _ _ _ (by decide)]
    rw [show (0x00845546 / 2 : Nat) = 0x00422aa3 by decide, show (23 : Nat) = 22 + 1 by rfl, hstep1 _ _ _ (by decide)]
    rw [show (0x00422aa3 / 2 : Nat) = 0x00211551 by decide, show (22 : Nat) = 21 + 1 by rfl, hstep1 _ _ _ (by decide)]
    rw [show (0x00211551 / 2 : Nat) = 0x00108aa8 by decide, show (21 : Nat) = 18 + 3 by rfl, hshift _ _ 3 18 (by decide)]
    rw [show (0x00108aa8 / 2 ^ 3 : Nat) = 0x00021155 by decide, show (18 : Nat) = 17 + 1 by rfl, hstep1 _ _ _ (by decide)]
    rw [show (0x00021155 / 2 : Nat) = 0x000108aa by decide, show (17 : Nat) = 16 + 1 by rfl, hstep0 _ _ _ (by decide)]
    rw [show (0x000108aa / 2 : Nat) = 0x00008455 by decide, show (16 : Nat) = 15 + 1 by rfl, hstep1 _ _ _ (by decide)]
    rw [show (0x00008455 / 2 : Nat) = 0x0000422a by decide, show (15 : Nat) = 14 + 1 by rfl, hstep0 _ _ _ (by decide)]
    rw [show (0x0000422a / 2 : Nat) = 0x00002115 by decide, show (14 : Nat) = 13 + 1 by rfl, hstep1 _ _ _ (by decide)]
    rw [show (0x00002115 / 2 : Nat) = 0x0000108a by decide, show (13 : Nat) = 12 + 1 by rfl, hstep0 _ _ _ (by decide)]
    rw [show (0x0000108a / 2 : Nat) = 0x00000845 by decide, show (12 : Nat) = 11 + 1 by rfl, hstep1 _ _ _ (by decide)]
    rw [show (0x00000845 / 2 : Nat) = 0x00000422 by decide, show (11 : Nat) = 10 + 1 by rfl, hstep0 _ _ _ (by decide)]
    rw [show (0x00000422 / 2 : Nat) = 0x00000211 by decide, show (10 : Nat) = 9 + 1 by rfl, hstep1 _ _ _ (by decide)]
    rw [show (0x00000211 / 2 : Nat) = 0x00000108 by decide, show (9 : Nat) = 6 + 3 by rfl, hshift _ _ 3 6 (by decide)]
    rw [show (0x00000108 / 2 ^ 3 : Nat) = 0x00000021 by decide, show (6 : Nat) = 5 + 1 by rfl, hstep1 _ _ _ (by decide)]
    rw [show (0x00000021 / 2 : Nat) = 0x00000010 by decide, show (5 : Nat) = 1 + 4 by rfl, hshift _ _ 4 1 (by decide)]
    rw [show (0x00000010 / 2 ^ 4 : Nat) = 0x00000001 by decide, show (1 : Nat) = 0 + 1 by rfl, hstep1 _ _ _ (by decide)]
    simp only [Nat.zero_add]
    have hcoeff : ∀ (b : Bool) (c : Int), c * (if b then (1 : Int) else -1) = if b then c else -c :=
      fun b c => by cases b <;> simp
    have hpow_7 : ((2 : Int) ^ 7) = 128 := rfl
    have hpow_3 : ((2 : Int) ^ 3) = 8 := rfl
    have hpow_4 : ((2 : Int) ^ 4) = 16 := rfl
    rw [hpow_7, hpow_3, hpow_4]
    have hmul_c : ∀ (c : Int) (b : Bool), c * (if b then (1 : Int) else -1) = if b then c else -c :=
      fun _ b => by cases b <;> simp
    simp only [signedSumLsb, Nat.reduceAdd, Int.mul_zero, Int.add_zero, Int.mul_add, ← Int.mul_assoc]
    simp only [show (128 : Int) * 2 = 256 by rfl, show (256 : Int) * 2 = 512 by rfl,
               show (512 : Int) * 2 = 1024 by rfl, show (1024 : Int) * 2 = 2048 by rfl,
               show (2048 : Int) * 8 = 16384 by rfl, show (16384 : Int) * 2 = 32768 by rfl,
               show (32768 : Int) * 2 = 65536 by rfl, show (65536 : Int) * 2 = 131072 by rfl,
               show (131072 : Int) * 2 = 262144 by rfl, show (262144 : Int) * 2 = 524288 by rfl,
               show (524288 : Int) * 2 = 1048576 by rfl, show (1048576 : Int) * 2 = 2097152 by rfl,
               show (2097152 : Int) * 2 = 4194304 by rfl, show (4194304 : Int) * 2 = 8388608 by rfl,
               show (8388608 : Int) * 8 = 67108864 by rfl, show (67108864 : Int) * 2 = 134217728 by rfl,
               show (134217728 : Int) * 16 = 2147483648 by rfl]
    simp only [hmul_c, ← Int.add_assoc]
  have hi : bitIdxOf null1_s0s0_bits 7 = 0 ∧ bitIdxOf null1_s0s0_bits 9 = 1 ∧
            bitIdxOf null1_s0s0_bits 10 = 2 ∧ bitIdxOf null1_s0s0_bits 14 = 3 ∧
            bitIdxOf null1_s0s0_bits 16 = 4 ∧ bitIdxOf null1_s0s0_bits 18 = 5 ∧
            bitIdxOf null1_s0s0_bits 20 = 6 ∧ bitIdxOf null1_s0s0_bits 22 = 7 ∧
            bitIdxOf null1_s0s0_bits 26 = 8 ∧ bitIdxOf null1_s0s0_bits 31 = 9 := by decide
  have hmod_eq : ((signedFromMask null1_s0s0_bits m).toNat : Int) % 4294967296 =
                 signedSumLsb 0x84554680 s 32 % 4294967296 := by
    simp only [signedFromMask, null1_s0s0_bits, List.zipIdx, List.foldl_cons, List.foldl_nil]
    simp only [hbit, BitVec.toNat_add, show 2 ^ 32 = 4294967296 by rfl,
               Int.natCast_emod, Int.natCast_add]
    rw [hs_eq]
    simp only [s, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
               hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
               hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2]
    have t0 := hterm 0 7 (by omega); have t1 := hterm 1 9 (by omega)
    have t2 := hterm 2 10 (by omega); have t3 := hterm 3 14 (by omega)
    have t4 := hterm 4 16 (by omega); have t5 := hterm 5 18 (by omega)
    have t6 := hterm 6 20 (by omega); have t7 := hterm 7 22 (by omega)
    have t8 := hterm 8 26 (by omega); have t9 := hterm 9 31 (by omega)
    have hpow7 : ((2 ^ 7 : Nat) : Int) = 128 := rfl
    have hpow9 : ((2 ^ 9 : Nat) : Int) = 512 := rfl
    have hpow10 : ((2 ^ 10 : Nat) : Int) = 1024 := rfl
    have hpow14 : ((2 ^ 14 : Nat) : Int) = 16384 := rfl
    have hpow16 : ((2 ^ 16 : Nat) : Int) = 65536 := rfl
    have hpow18 : ((2 ^ 18 : Nat) : Int) = 262144 := rfl
    have hpow20 : ((2 ^ 20 : Nat) : Int) = 1048576 := rfl
    have hpow22 : ((2 ^ 22 : Nat) : Int) = 4194304 := rfl
    have hpow26 : ((2 ^ 26 : Nat) : Int) = 67108864 := rfl
    have hpow31 : ((2 ^ 31 : Nat) : Int) = 2147483648 := rfl
    rw [hpow7] at t0; rw [hpow9] at t1; rw [hpow10] at t2; rw [hpow14] at t3
    rw [hpow16] at t4; rw [hpow18] at t5; rw [hpow20] at t6; rw [hpow22] at t7
    rw [hpow26] at t8; rw [hpow31] at t9
    have hpeel : ∀ (a b : Int), ((a % 4294967296) + b) % 4294967296 = (a + b) % 4294967296 :=
      fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hcong : ∀ (a a' b b' : Int), a % 4294967296 = a' % 4294967296 → b % 4294967296 = b' % 4294967296 →
        (a + b) % 4294967296 = (a' + b') % 4294967296 :=
      fun a a' b b' ha hb => by rw [Int.add_emod, ha, hb, ← Int.add_emod]
    have h0 : ((BitVec.toNat (0#32 : W32) : Int)) = 0 := rfl
    have hz : ((BitVec.toNat (0#32 : W32) : Int)) % 4294967296 = (0 : Int) % 4294967296 := rfl
    rw [h0, Int.zero_add]
    have p1 := hcong _ _ _ _ t0 t1
    have p2 := hcong _ _ _ _ p1 t2
    have p3 := hcong _ _ _ _ p2 t3
    have p4 := hcong _ _ _ _ p3 t4
    have p5 := hcong _ _ _ _ p4 t5
    have p6 := hcong _ _ _ _ p5 t6
    have p7 := hcong _ _ _ _ p6 t7
    have p8 := hcong _ _ _ _ p7 t8
    have p9 := hcong _ _ _ _ p8 t9
    simpa [Int.add_assoc] using p9
  have hlt := (signedFromMask null1_s0s0_bits m).isLt
  have hnn : 0 ≤ signedSumLsb 0x84554680 s 32 % 4294967296 := Int.emod_nonneg _ (by decide)
  rw [show ((2 ^ 32 : Nat) : Int) = 4294967296 by rfl]
  omega

private def nafDpMinGe (mask bound : Nat) : Bool :=
  (nafDpRun mask 32 [(9, 0, 9, 0)]).all (fun (w0, w1, w2, _) => decide (Nat.min w0 (Nat.min w1 w2) ≥ bound))

private theorem null1_dp_ge9 : nafDpMinGe 0x84554680 9 = true := by decide
private theorem sum_dp_ge8 : nafDpMinGe 0x8e574680 8 = true := by decide

/-- Theorem 7: Over ALL `1,024` signed choices of `null[1]`'s `GF(2)` `dW[24] = s0(s0(0x51002000)) = 0x84554680`,
    EVERY choice has `minModNaf32 d ≥ 9` (hence any disjoint `p - n = d` has `popcnt32 p + popcnt32 n ≥ 9`).
    Proved unconditionally for ALL `m : Nat` via exact 4-state DP soundness! -/
theorem null1_gf2_dW24_all1024_minModNaf_ge9 (m : Nat) (_hm : m < 1024)
    (p n : W32) (hdisj : p &&& n = 0#32)
    (heq : p - n = signedFromMask null1_s0s0_bits m) :
    popcnt32 p + popcnt32 n ≥ 9 := by
  let s (k : Nat) : Bool := (m >>> bitIdxOf null1_s0s0_bits k) &&& 1 == 1
  have ⟨w0', w1', w2', c', hmem', hmin_eq⟩ :=
    nafDpRun_sound 0x84554680 s 32 9 0 9 0 [(9, 0, 9, 0)] (by simp)
  have hge9 : Nat.min w0' (Nat.min w1' w2') ≥ 9 := by
    have hall := List.all_eq_true.mp null1_dp_ge9 (w0', w1', w2', c') hmem'
    simpa using hall
  have hnat_eq : (signedFromMask null1_s0s0_bits m).toNat =
      Int.toNat (signedSumLsb 0x84554680 s 32 % (2 ^ 32 : Nat)) := signedFromMask_null1_toNat m
  have hmin9 : Nat.min 9 (minModNaf32 (signedFromMask null1_s0s0_bits m)) ≥ 9 := by
    unfold minModNaf32
    rw [minModNafFrom9_comm, hnat_eq]
    have hme : minModNafFrom9 (Int.toNat (signedSumLsb 0x84554680 s 32 % (2 ^ 32 : Nat))) 32 9 0 9 =
               Nat.min w0' (Nat.min w1' w2') := by
      simpa [Int.add_zero] using hmin_eq
    rw [show Nat.min 9 99 = 9 by rfl, show Nat.min 9 0 = 0 by rfl, hme]
    exact hge9
  have hle := minModNaf32_le_pop_sum_clean p n hdisj
  rw [heq] at hle
  have h9le : 9 ≤ minModNaf32 (signedFromMask null1_s0s0_bits m) :=
    Nat.le_trans hmin9 (Nat.min_le_right 9 _)
  omega

/-- Bonus Theorem 7b: Over ALL `8,192` signed choices of `0xd1002000`'s `GF(2)` `dW[24] = s0(s0(0xd1002000)) = 0x8e574680`,
    EVERY choice has `minModNaf32 d ≥ 8` (exact 14-state DP soundness!). -/
theorem sum_gf2_dW24_all8192_minModNaf_ge8 (s : Nat → Bool)
    (p n : W32) (hdisj : p &&& n = 0#32)
    (heq : (p - n).toNat = Int.toNat (signedSumLsb 0x8e574680 s 32 % (2 ^ 32 : Nat))) :
    popcnt32 p + popcnt32 n ≥ 8 := by
  have ⟨w0', w1', w2', c', hmem', hmin_eq⟩ :=
    nafDpRun_sound 0x8e574680 s 32 9 0 9 0 [(9, 0, 9, 0)] (by simp)
  have hge8 : Nat.min w0' (Nat.min w1' w2') ≥ 8 := by
    have hall := List.all_eq_true.mp sum_dp_ge8 (w0', w1', w2', c') hmem'
    simpa using hall
  have hmin9 : Nat.min 9 (minModNaf32 (p - n)) ≥ 8 := by
    unfold minModNaf32
    rw [minModNafFrom9_comm, heq]
    have hme : minModNafFrom9 (Int.toNat (signedSumLsb 0x8e574680 s 32 % (2 ^ 32 : Nat))) 32 9 0 9 =
               Nat.min w0' (Nat.min w1' w2') := by
      simpa [Int.add_zero] using hmin_eq
    rw [show Nat.min 9 99 = 9 by rfl, show Nat.min 9 0 = 0 by rfl, hme]
    exact hge8
  have hle := minModNaf32_le_pop_sum_clean p n hdisj
  have h8le : 8 ≤ minModNaf32 (p - n) := Nat.le_trans hmin9 (Nat.min_le_right 9 _)
  omega

-- ============================================================================
-- PART 2: Universal Z_NEW = 0x02020000 Step-18 Obstruction & E202 Unlock Theorems
-- ============================================================================

private theorem ch32_diff_subset_xors (eL eR fL fR gL gR : W32) :
    let u := ch32 eR fR gR &&& ~~~ch32 eL fL gL
    let v := ch32 eL fL gL &&& ~~~ch32 eR fR gR
    let xm := (eL ^^^ eR) ||| (fL ^^^ fR) ||| (gL ^^^ gR)
    ch32 eR fR gR - ch32 eL fL gL = u - v ∧
    u &&& v = 0#32 ∧
    (∀ i, i < 32 → (u ||| v).getLsbD i = true → xm.getLsbD i = true) := by
  refine ⟨bv32_split_sub _ _, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    cases ch32 eR fR gR |>.getLsbD i <;> cases ch32 eL fL gL |>.getLsbD i <;> simp
  · intro i hi hbit
    simp only [ch32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hbit ⊢
    cases he1 : eL.getLsbD i <;> cases he2 : eR.getLsbD i <;> cases hf1 : fL.getLsbD i <;>
    cases hf2 : fR.getLsbD i <;> cases hg1 : gL.getLsbD i <;> cases hg2 : gR.getLsbD i <;>
    simp_all

private theorem S1_xor_01084801_sub (eL eR : W32) (hx : eL ^^^ eR = 0x01084801#32) :
    let m : W32 := 0x800000a9#32
    let p := m &&& ~~~S1 eL
    let q := m &&& S1 eL
    S1 eR - S1 eL = p - q ∧
    p - q =
      (if (S1 eL).getLsbD 31 then 0x80000000#32 else 0x80000000#32) +
      (if (S1 eL).getLsbD 7  then 0xffffff80#32 else 0x00000080#32) +
      (if (S1 eL).getLsbD 5  then 0xffffffe0#32 else 0x00000020#32) +
      (if (S1 eL).getLsbD 3  then 0xfffffff8#32 else 0x00000008#32) +
      (if (S1 eL).getLsbD 0  then 0xffffffff#32 else 0x00000001#32) := by
  have heR : eR = eL ^^^ 0x01084801#32 := by
    rw [← hx, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have hs1 : S1 eR = S1 eL ^^^ 0x800000a9#32 := by
    rw [heR, S1_xor]; have : S1 0x01084801#32 = 0x800000a9#32 := by decide
    rw [this]
  have hsub := bv32_xor_sub_eq_mask (S1 eL) 0x800000a9#32
  rw [← hs1] at hsub
  refine ⟨hsub, ?_⟩
  let s := S1 eL
  have hp : 0x800000a9#32 &&& ~~~s =
      (if s.getLsbD 31 then 0#32 else 0x80000000#32) ^^^
      (if s.getLsbD 7  then 0#32 else 0x00000080#32) ^^^
      (if s.getLsbD 5  then 0#32 else 0x00000020#32) ^^^
      (if s.getLsbD 3  then 0#32 else 0x00000008#32) ^^^
      (if s.getLsbD 0  then 0#32 else 0x00000001#32) := by
    have hf : ∀ (b : Bool) (c : W32) (i : Nat), c.getLsbD i = false → (if b then 0#32 else c).getLsbD i = false := by
      intro b c i hc; cases b <;> simp [hc]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    by_cases h31 : i = 31
    · subst h31; simp only [hf _ _ 31 (by decide : (0x00000080#32 : W32).getLsbD 31 = false),
        hf _ _ 31 (by decide : (0x00000020#32 : W32).getLsbD 31 = false),
        hf _ _ 31 (by decide : (0x00000008#32 : W32).getLsbD 31 = false),
        hf _ _ 31 (by decide : (0x00000001#32 : W32).getLsbD 31 = false)]
      cases s.getLsbD 31 <;> simp
    · by_cases h7 : i = 7
      · subst h7; simp only [hf _ _ 7 (by decide : (0x80000000#32 : W32).getLsbD 7 = false),
          hf _ _ 7 (by decide : (0x00000020#32 : W32).getLsbD 7 = false),
          hf _ _ 7 (by decide : (0x00000008#32 : W32).getLsbD 7 = false),
          hf _ _ 7 (by decide : (0x00000001#32 : W32).getLsbD 7 = false)]
        cases s.getLsbD 7 <;> simp
      · by_cases h5 : i = 5
        · subst h5; simp only [hf _ _ 5 (by decide : (0x80000000#32 : W32).getLsbD 5 = false),
            hf _ _ 5 (by decide : (0x00000080#32 : W32).getLsbD 5 = false),
            hf _ _ 5 (by decide : (0x00000008#32 : W32).getLsbD 5 = false),
            hf _ _ 5 (by decide : (0x00000001#32 : W32).getLsbD 5 = false)]
          cases s.getLsbD 5 <;> simp
        · by_cases h3 : i = 3
          · subst h3; simp only [hf _ _ 3 (by decide : (0x80000000#32 : W32).getLsbD 3 = false),
              hf _ _ 3 (by decide : (0x00000080#32 : W32).getLsbD 3 = false),
              hf _ _ 3 (by decide : (0x00000020#32 : W32).getLsbD 3 = false),
              hf _ _ 3 (by decide : (0x00000001#32 : W32).getLsbD 3 = false)]
            cases s.getLsbD 3 <;> simp
          · by_cases h0 : i = 0
            · subst h0; simp only [hf _ _ 0 (by decide : (0x80000000#32 : W32).getLsbD 0 = false),
                hf _ _ 0 (by decide : (0x00000080#32 : W32).getLsbD 0 = false),
                hf _ _ 0 (by decide : (0x00000020#32 : W32).getLsbD 0 = false),
                hf _ _ 0 (by decide : (0x00000008#32 : W32).getLsbD 0 = false)]
              cases s.getLsbD 0 <;> simp
            · have hz : ∀ j : Fin 32, j.val ≠ 31 → j.val ≠ 7 → j.val ≠ 5 → j.val ≠ 3 → j.val ≠ 0 →
                  (0x800000a9#32 : W32).getLsbD j.val = false ∧
                  (0x80000000#32 : W32).getLsbD j.val = false ∧
                  (0x00000080#32 : W32).getLsbD j.val = false ∧
                  (0x00000020#32 : W32).getLsbD j.val = false ∧
                  (0x00000008#32 : W32).getLsbD j.val = false ∧
                  (0x00000001#32 : W32).getLsbD j.val = false := by decide
              have ⟨f0, f1, f2, f3, f4, f5⟩ := hz ⟨i, hi⟩ h31 h7 h5 h3 h0
              simp only [f0, hf _ _ i f1, hf _ _ i f2, hf _ _ i f3, hf _ _ i f4, hf _ _ i f5]; rfl
  have hq : 0x800000a9#32 &&& s =
      (if s.getLsbD 31 then 0x80000000#32 else 0#32) ^^^
      (if s.getLsbD 7  then 0x00000080#32 else 0#32) ^^^
      (if s.getLsbD 5  then 0x00000020#32 else 0#32) ^^^
      (if s.getLsbD 3  then 0x00000008#32 else 0#32) ^^^
      (if s.getLsbD 0  then 0x00000001#32 else 0#32) := by
    have hf : ∀ (b : Bool) (c : W32) (i : Nat), c.getLsbD i = false → (if b then c else 0#32).getLsbD i = false := by
      intro b c i hc; cases b <;> simp [hc]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    by_cases h31 : i = 31
    · subst h31; simp only [hf _ _ 31 (by decide : (0x00000080#32 : W32).getLsbD 31 = false),
        hf _ _ 31 (by decide : (0x00000020#32 : W32).getLsbD 31 = false),
        hf _ _ 31 (by decide : (0x00000008#32 : W32).getLsbD 31 = false),
        hf _ _ 31 (by decide : (0x00000001#32 : W32).getLsbD 31 = false)]
      cases s.getLsbD 31 <;> simp
    · by_cases h7 : i = 7
      · subst h7; simp only [hf _ _ 7 (by decide : (0x80000000#32 : W32).getLsbD 7 = false),
          hf _ _ 7 (by decide : (0x00000020#32 : W32).getLsbD 7 = false),
          hf _ _ 7 (by decide : (0x00000008#32 : W32).getLsbD 7 = false),
          hf _ _ 7 (by decide : (0x00000001#32 : W32).getLsbD 7 = false)]
        cases s.getLsbD 7 <;> simp
      · by_cases h5 : i = 5
        · subst h5; simp only [hf _ _ 5 (by decide : (0x80000000#32 : W32).getLsbD 5 = false),
            hf _ _ 5 (by decide : (0x00000080#32 : W32).getLsbD 5 = false),
            hf _ _ 5 (by decide : (0x00000008#32 : W32).getLsbD 5 = false),
            hf _ _ 5 (by decide : (0x00000001#32 : W32).getLsbD 5 = false)]
          cases s.getLsbD 5 <;> simp
        · by_cases h3 : i = 3
          · subst h3; simp only [hf _ _ 3 (by decide : (0x80000000#32 : W32).getLsbD 3 = false),
              hf _ _ 3 (by decide : (0x00000080#32 : W32).getLsbD 3 = false),
              hf _ _ 3 (by decide : (0x00000020#32 : W32).getLsbD 3 = false),
              hf _ _ 3 (by decide : (0x00000001#32 : W32).getLsbD 3 = false)]
            cases s.getLsbD 3 <;> simp
          · by_cases h0 : i = 0
            · subst h0; simp only [hf _ _ 0 (by decide : (0x80000000#32 : W32).getLsbD 0 = false),
                hf _ _ 0 (by decide : (0x00000080#32 : W32).getLsbD 0 = false),
                hf _ _ 0 (by decide : (0x00000020#32 : W32).getLsbD 0 = false),
                hf _ _ 0 (by decide : (0x00000008#32 : W32).getLsbD 0 = false)]
              cases s.getLsbD 0 <;> simp
            · have hz : ∀ j : Fin 32, j.val ≠ 31 → j.val ≠ 7 → j.val ≠ 5 → j.val ≠ 3 → j.val ≠ 0 →
                  (0x800000a9#32 : W32).getLsbD j.val = false ∧
                  (0x80000000#32 : W32).getLsbD j.val = false ∧
                  (0x00000080#32 : W32).getLsbD j.val = false ∧
                  (0x00000020#32 : W32).getLsbD j.val = false ∧
                  (0x00000008#32 : W32).getLsbD j.val = false ∧
                  (0x00000001#32 : W32).getLsbD j.val = false := by decide
              have ⟨f0, f1, f2, f3, f4, f5⟩ := hz ⟨i, hi⟩ h31 h7 h5 h3 h0
              simp only [f0, hf _ _ i f1, hf _ _ i f2, hf _ _ i f3, hf _ _ i f4, hf _ _ i f5]; rfl
  rw [show (0x800000a9#32 &&& ~~~s) - (0x800000a9#32 &&& s) = _ from by rw [hp, hq]]
  have hfin : ∀ b31 b7 b5 b3 b0 : Bool,
      ((if b31 then 0#32 else 0x80000000#32) ^^^ (if b7 then 0#32 else 0x00000080#32) ^^^
       (if b5 then 0#32 else 0x00000020#32) ^^^ (if b3 then 0#32 else 0x00000008#32) ^^^
       (if b0 then 0#32 else 0x00000001#32)) -
      ((if b31 then 0x80000000#32 else 0#32) ^^^ (if b7 then 0x00000080#32 else 0#32) ^^^
       (if b5 then 0x00000020#32 else 0#32) ^^^ (if b3 then 0x00000008#32 else 0#32) ^^^
       (if b0 then 0x00000001#32 else 0#32)) =
      (if b31 then 0x80000000#32 else 0x80000000#32) +
      (if b7 then 0xffffff80#32 else 0x00000080#32) +
      (if b5 then 0xffffffe0#32 else 0x00000020#32) +
      (if b3 then 0xfffffff8#32 else 0x00000008#32) +
      (if b0 then 0xffffffff#32 else 0x00000001#32) := by decide
  exact hfin _ _ _ _ _

private def lo8ReachMask : Nat :=
  0x5555511551010115510100010001011551010001000101155101011551155555

private def lo8TargetOk (b7 b5 b3 b0 : Bool) (de c0 : Fin 3) : Bool :=
  let ds1 : Int := (if b7 then -128 else 128) + (if b5 then -32 else 32) +
                   (if b3 then -8 else 8) + (if b0 then -1 else 1)
  let de_i : Int := if de.val == 0 then -1 else if de.val == 1 then 0 else 1
  let c0_i : Int := if c0.val == 0 then -1 else if c0.val == 1 then 0 else 1
  let t : Nat := Int.toNat ((-(de_i + ds1) - c0_i) % 256)
  !((lo8ReachMask >>> t) &&& 1 == 1)

private theorem lo8ReachMask_sound (i j : Nat) (hi : i < 7) (hj : j < 7) (di dj : Int)
    (hdi : di ∈ ([-1, 0, 1] : List Int)) (hdj : dj ∈ ([-1, 0, 1] : List Int)) :
    let v : Nat := Int.toNat ((di * (2 ^ (i + 1) : Nat) + dj * (2 ^ (j + 1) : Nat)) % 256)
    lo8ReachMask.testBit v = true := by
  have hcheck : ∀ (a b : Fin 7) (sa sb : Fin 3),
      let da : Int := if sa.val == 0 then -1 else if sa.val == 1 then 0 else 1
      let db : Int := if sb.val == 0 then -1 else if sb.val == 1 then 0 else 1
      lo8ReachMask.testBit (Int.toNat ((da * (2 ^ (a.val + 1) : Nat) + db * (2 ^ (b.val + 1) : Nat)) % 256)) = true := by
    decide
  let si : Fin 3 := if di = -1 then 0 else if di = 0 then 1 else 2
  let sj : Fin 3 := if dj = -1 then 0 else if dj = 0 then 1 else 2
  have hdi_eq : (if si.val == 0 then (-1 : Int) else if si.val == 1 then 0 else 1) = di := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
    rcases hdi with rfl | rfl | rfl <;> rfl
  have hdj_eq : (if sj.val == 0 then (-1 : Int) else if sj.val == 1 then 0 else 1) = dj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
    rcases hdj with rfl | rfl | rfl <;> rfl
  have h := hcheck ⟨i, hi⟩ ⟨j, hj⟩ si sj
  dsimp only at h
  rw [hdi_eq, hdj_eq] at h
  exact h

private theorem lo8TargetOk_all :
    ∀ b7 b5 b3 b0 : Bool, ∀ de c0 : Fin 3, lo8TargetOk b7 b5 b3 b0 de c0 = true := by
  decide

private theorem popRange1_7_le2_decomp (w : W32) (h0 : w.getLsbD 0 = false) (hp : popRange w 0 8 ≤ 2) :
    ∃ i j : Fin 7, ∀ k : Nat, k < 8 → w.getLsbD k = true → (k = i.val + 1 ∨ k = j.val + 1) := by
  have h1 : popRange w 1 7 ≤ 2 := by
    rw [popRange_succ_lo, h0] at hp; simpa using hp
  have hfind_exact : ∀ n (lo : Nat),
      ∃ l : List Nat, l.length = popRange w lo n ∧
        (∀ k, lo ≤ k → k < lo + n → w.getLsbD k = true → k ∈ l) := by
    intro n
    induction n with
    | zero => intro lo; exact ⟨[], rfl, fun k h1 h2 => by omega⟩
    | succ n ih =>
      intro lo
      have ⟨l, hlen, hmem⟩ := ih lo
      cases hb : w.getLsbD (lo + n)
      · refine ⟨l, ?_, fun k hk1 hk2 hwk => ?_⟩
        · simp [popRange, hb, hlen]
        · by_cases heq : k = lo + n
          · subst heq; rw [hb] at hwk; cases hwk
          · exact hmem k hk1 (by omega) hwk
      · refine ⟨(lo + n) :: l, ?_, fun k hk1 hk2 hwk => ?_⟩
        · simp [popRange, hb, hlen]; omega
        · by_cases heq : k = lo + n
          · subst heq; simp
          · exact List.mem_cons_of_mem _ (hmem k hk1 (by omega) hwk)
  have ⟨l, hlen, hmem⟩ := hfind_exact 7 1
  have hlen2 : l.length ≤ 2 := by omega
  let l' := l.filter (fun k => decide (1 ≤ k ∧ k ≤ 7))
  have hl'_len : l'.length ≤ 2 := Nat.le_trans (List.length_filter_le _ _) hlen2
  have hl'_in : ∀ k, k < 8 → w.getLsbD k = true → k ∈ l' := by
    intro k hk hwk
    have hk_ne0 : k ≠ 0 := by intro hz; subst hz; rw [h0] at hwk; cases hwk
    have hk_mem := hmem k (by omega) (by omega) hwk
    exact List.mem_filter.mpr ⟨hk_mem, by simp; omega⟩
  have hl'_b : ∀ k ∈ l', 1 ≤ k ∧ k ≤ 7 := by
    intro k hk; simpa using (List.mem_filter.mp hk).2
  cases hlist : l' with
  | nil =>
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, fun k hk hwk => by
      have hm := hl'_in k hk hwk; rw [hlist] at hm; cases hm⟩
  | cons a rest =>
    cases hrest : rest with
    | nil =>
      have ha : 1 ≤ a ∧ a ≤ 7 := hl'_b a (by rw [hlist, hrest]; simp)
      refine ⟨⟨a - 1, by omega⟩, ⟨a - 1, by omega⟩, fun k hk hwk => ?_⟩
      have hm := hl'_in k hk hwk; rw [hlist, hrest] at hm
      simp only [List.mem_singleton] at hm; left; change k = (a - 1) + 1; omega
    | cons b rest2 =>
      cases hrest2 : rest2 with
      | nil =>
        have ha : 1 ≤ a ∧ a ≤ 7 := hl'_b a (by rw [hlist, hrest, hrest2]; simp)
        have hb : 1 ≤ b ∧ b ≤ 7 := hl'_b b (by rw [hlist, hrest, hrest2]; simp)
        refine ⟨⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩, fun k hk hwk => ?_⟩
        have hm := hl'_in k hk hwk; rw [hlist, hrest, hrest2] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm
        · left; change k = (a - 1) + 1; omega
        · right; change k = (b - 1) + 1; omega
      | cons c rest3 =>
        rw [hlist, hrest, hrest2] at hl'_len
        simp at hl'_len

private theorem bitvec_lo8_val_of_two_bits (u v : W32) (hdisj : u &&& v = 0#32)
    (i j : Fin 7) (hsupp : ∀ k, k < 8 → (u ||| v).getLsbD k = true → (k = i.val + 1 ∨ k = j.val + 1)) :
    ∃ (di dj : Int), (di = -1 ∨ di = 0 ∨ di = 1) ∧ (dj = -1 ∨ dj = 0 ∨ dj = 1) ∧
      ((u.toNat % 256 : Int) - (v.toNat % 256 : Int)) =
        di * (2 ^ (i.val + 1) : Nat) + dj * (2 ^ (j.val + 1) : Nat) := by
  have hmod : ∀ x : W32, x.toNat % 256 =
      (if x.getLsbD 0 then 1 else 0) + (if x.getLsbD 1 then 2 else 0) +
      (if x.getLsbD 2 then 4 else 0) + (if x.getLsbD 3 then 8 else 0) +
      (if x.getLsbD 4 then 16 else 0) + (if x.getLsbD 5 then 32 else 0) +
      (if x.getLsbD 6 then 64 else 0) + (if x.getLsbD 7 then 128 else 0) := by
    intro x
    have hsplit : ∀ n m : Nat, n % (2 * m) = n % m + (if (n / m) % 2 == 1 then m else 0) := by
      intro n m
      by_cases hm : m = 0
      · subst hm; simp
      · have hd : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
        have hq : n / m = 2 * (n / m / 2) + (n / m) % 2 := (Nat.div_add_mod (n / m) 2).symm
        have hr : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm)
        have hbit : (n / m) % 2 = 0 ∨ (n / m) % 2 = 1 := by omega
        rcases hbit with h0 | h1
        · rw [ite_eq_right (by simp [h0]), Nat.add_zero]
          have hm2 : m * (n / m) = (2 * m) * (n / m / 2) := by
            have hq0 : n / m = 2 * (n / m / 2) := by omega
            calc m * (n / m) = m * (2 * (n / m / 2)) := congrArg (m * ·) hq0
              _ = (m * 2) * (n / m / 2) := (Nat.mul_assoc _ _ _).symm
              _ = (2 * m) * (n / m / 2) := by rw [Nat.mul_comm m 2]
          have he : n = n % m + (2 * m) * (n / m / 2) :=
            calc n = m * (n / m) + n % m := hd
              _ = (2 * m) * (n / m / 2) + n % m := by rw [hm2]
              _ = n % m + (2 * m) * (n / m / 2) := Nat.add_comm _ _
          calc n % (2 * m) = (n % m + (2 * m) * (n / m / 2)) % (2 * m) := congrArg (· % (2 * m)) he
            _ = n % m := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n % m < 2 * m)]
        · rw [ite_eq_left (by simp [h1])]
          have hm2 : m * (n / m) = (2 * m) * (n / m / 2) + m := by
            have hq1 : n / m = 2 * (n / m / 2) + 1 := by omega
            calc m * (n / m) = m * (2 * (n / m / 2) + 1) := congrArg (m * ·) hq1
              _ = m * (2 * (n / m / 2)) + m := by rw [Nat.mul_add, Nat.mul_one]
              _ = (m * 2) * (n / m / 2) + m := by rw [← Nat.mul_assoc]
              _ = (2 * m) * (n / m / 2) + m := by rw [Nat.mul_comm m 2]
          have he : n = (n % m + m) + (2 * m) * (n / m / 2) :=
            calc n = m * (n / m) + n % m := hd
              _ = ((2 * m) * (n / m / 2) + m) + n % m := by rw [hm2]
              _ = (n % m + m) + (2 * m) * (n / m / 2) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          calc n % (2 * m) = ((n % m + m) + (2 * m) * (n / m / 2)) % (2 * m) := congrArg (· % (2 * m)) he
            _ = n % m + m := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n % m + m < 2 * m)]
    have htb : ∀ (n k : Nat), n.testBit k = ((n / 2 ^ k) % 2 == 1) := by
      intro n k; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.getLsbD, htb]
    have h8 := hsplit x.toNat 128; have h7 := hsplit x.toNat 64
    have h6 := hsplit x.toNat 32; have h5 := hsplit x.toNat 16
    have h4 := hsplit x.toNat 8; have h3 := hsplit x.toNat 4
    have h2 := hsplit x.toNat 2; have h1 := hsplit x.toNat 1
    simp only [Nat.reduceMul, Nat.mod_one, Nat.zero_add, Nat.div_one] at h8 h7 h6 h5 h4 h3 h2 h1
    rw [h8, h7, h6, h5, h4, h3, h2, h1]; simp only [Nat.reducePow, Nat.div_one]
  have hnot_bit : ∀ k : Nat, k < 8 → k ≠ i.val + 1 → k ≠ j.val + 1 →
      u.getLsbD k = false ∧ v.getLsbD k = false := by
    intro k hk hi hj
    cases hu : u.getLsbD k <;> cases hv : v.getLsbD k
    · exact ⟨rfl, rfl⟩
    · have := hsupp k hk (by simp [BitVec.getLsbD_or, hu, hv]); omega
    · have := hsupp k hk (by simp [BitVec.getLsbD_or, hu, hv]); omega
    · have := hsupp k hk (by simp [BitVec.getLsbD_or, hu, hv]); omega
  let dig (idx : Nat) : Int :=
    if u.getLsbD idx then 1 else if v.getLsbD idx then -1 else 0
  have hdig_range : ∀ idx, dig idx = -1 ∨ dig idx = 0 ∨ dig idx = 1 := by
    intro idx; simp only [dig]
    cases u.getLsbD idx <;> cases v.getLsbD idx <;> simp
  have hpair : ∀ k, (u.getLsbD k && v.getLsbD k) = false := by
    intro k
    have := congrArg (fun x : W32 => x.getLsbD k) hdisj
    simpa [BitVec.getLsbD_and] using this
  have hbit_int : ∀ k, (if u.getLsbD k then (1 : Int) else 0) - (if v.getLsbD k then 1 else 0) = dig k := by
    intro k; simp only [dig]
    have hp := hpair k
    cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp_all
  refine ⟨dig (i.val + 1), if i.val = j.val then 0 else dig (j.val + 1), hdig_range _,
    (by
      by_cases he : i.val = j.val
      · simp [he]
      · simp [he]; exact hdig_range _), ?_⟩
  have hz : ∀ k, k < 8 → k ≠ i.val + 1 → k ≠ j.val + 1 → dig k = 0 := by
    intro k hk h1 h2; have ⟨hu, hv⟩ := hnot_bit k hk h1 h2; simp [dig, hu, hv]
  have hsum : ((u.toNat % 256 : Int) - (v.toNat % 256 : Int)) =
      dig 0 + 2 * dig 1 + 4 * dig 2 + 8 * dig 3 + 16 * dig 4 + 32 * dig 5 + 64 * dig 6 + 128 * dig 7 := by
    have hu := hmod u; have hv := hmod v
    have d0 := hbit_int 0; have d1 := hbit_int 1; have d2 := hbit_int 2; have d3 := hbit_int 3
    have d4 := hbit_int 4; have d5 := hbit_int 5; have d6 := hbit_int 6; have d7 := hbit_int 7
    have hcast_b : ∀ (b : Bool) (c : Nat), ((if b then c else 0 : Nat) : Int) = (c : Int) * (if b then 1 else 0) :=
      fun b c => by cases b <;> simp
    have hu' : ((u.toNat % 256 : Nat) : Int) =
        (if u.getLsbD 0 then 1 else 0) + 2 * (if u.getLsbD 1 then 1 else 0) +
        4 * (if u.getLsbD 2 then 1 else 0) + 8 * (if u.getLsbD 3 then 1 else 0) +
        16 * (if u.getLsbD 4 then 1 else 0) + 32 * (if u.getLsbD 5 then 1 else 0) +
        64 * (if u.getLsbD 6 then 1 else 0) + 128 * (if u.getLsbD 7 then 1 else 0) := by
      have h := congrArg (fun n : Nat => (n : Int)) hu
      simp only [Int.natCast_add, hcast_b] at h
      simpa [show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul,
             show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl,
             show ((8 : Nat) : Int) = 8 from rfl, show ((16 : Nat) : Int) = 16 from rfl,
             show ((32 : Nat) : Int) = 32 from rfl, show ((64 : Nat) : Int) = 64 from rfl,
             show ((128 : Nat) : Int) = 128 from rfl] using h
    have hv' : ((v.toNat % 256 : Nat) : Int) =
        (if v.getLsbD 0 then 1 else 0) + 2 * (if v.getLsbD 1 then 1 else 0) +
        4 * (if v.getLsbD 2 then 1 else 0) + 8 * (if v.getLsbD 3 then 1 else 0) +
        16 * (if v.getLsbD 4 then 1 else 0) + 32 * (if v.getLsbD 5 then 1 else 0) +
        64 * (if v.getLsbD 6 then 1 else 0) + 128 * (if v.getLsbD 7 then 1 else 0) := by
      have h := congrArg (fun n : Nat => (n : Int)) hv
      simp only [Int.natCast_add, hcast_b] at h
      simpa [show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul,
             show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl,
             show ((8 : Nat) : Int) = 8 from rfl, show ((16 : Nat) : Int) = 16 from rfl,
             show ((32 : Nat) : Int) = 32 from rfl, show ((64 : Nat) : Int) = 64 from rfl,
             show ((128 : Nat) : Int) = 128 from rfl] using h
    omega
  rw [hsum]
  have z0 : dig 0 = 0 := hz 0 (by omega) (by omega) (by omega)
  rw [z0, Int.zero_add]
  have hsum7 : ∀ (a b : Fin 7) (g : Nat → Int),
      (∀ k, 1 ≤ k → k ≤ 7 → k ≠ a.val + 1 → k ≠ b.val + 1 → g k = 0) →
      2 * g 1 + 4 * g 2 + 8 * g 3 + 16 * g 4 + 32 * g 5 + 64 * g 6 + 128 * g 7 =
        g (a.val + 1) * (2 ^ (a.val + 1) : Nat) +
          (if a.val = b.val then 0 else g (b.val + 1)) * (2 ^ (b.val + 1) : Nat) := by
    intro a b g hg
    have z : ∀ k, 1 ≤ k → k ≤ 7 → (k = a.val + 1 ∨ k = b.val + 1 ∨ g k = 0) := by
      intro k h1 h2; by_cases ea : k = a.val + 1
      · exact Or.inl ea
      · by_cases eb : k = b.val + 1
        · exact Or.inr (Or.inl eb)
        · exact Or.inr (Or.inr (hg k h1 h2 ea eb))
    have z1 := z 1 (by omega) (by omega); have z2 := z 2 (by omega) (by omega)
    have z3 := z 3 (by omega) (by omega); have z4 := z 4 (by omega) (by omega)
    have z5 := z 5 (by omega) (by omega); have z6 := z 6 (by omega) (by omega)
    have z7 := z 7 (by omega) (by omega)
    have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 := by omega
    have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 := by omega
    have hpow2 : ∀ (c : Nat), c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 →
        (((2 ^ c : Nat) : Int)) = (match c with | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | _ => 128) := by
      intro c hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rcases ha with ea | ea | ea | ea | ea | ea | ea <;>
    rcases hb with eb | eb | eb | eb | eb | eb | eb <;>
    simp only [ea, eb, ↓reduceIte, Nat.reduceAdd, Nat.reducePow] at z1 z2 z3 z4 z5 z6 z7 ⊢ <;>
    (try rw [show ((2 : Nat) : Int) = 2 from rfl]) <;>
    (try rw [show ((4 : Nat) : Int) = 4 from rfl]) <;>
    (try rw [show ((8 : Nat) : Int) = 8 from rfl]) <;>
    (try rw [show ((16 : Nat) : Int) = 16 from rfl]) <;>
    (try rw [show ((32 : Nat) : Int) = 32 from rfl]) <;>
    (try rw [show ((64 : Nat) : Int) = 64 from rfl]) <;>
    (try rw [show ((128 : Nat) : Int) = 128 from rfl]) <;>
    omega
  exact hsum7 i j dig (fun k hk1 hk2 h1 h2 => hz k (by omega) h1 h2)

private theorem hneg_mod256 (a b c r : Int) (h : (0 + a + b + (c + r)) % 256 = 0) :
    ((-a - b) - c) % 256 = r % 256 := by omega

private theorem hneg_add_int (a b : Int) : -(a + b) = -a - b := by omega

private theorem hsub_rearr_int (a b c d : Int) : (a + b) - (c + d) = (b - d) + (a - c) := by omega

private theorem hadd256_w32 (a b : W32) :
    ((a + b).toNat : Int) % 256 = ((a.toNat : Int) + (b.toNat : Int)) % 256 := by
  have h : (a + b).toNat % 256 = (a.toNat + b.toNat) % 256 := by
    rw [BitVec.toNat_add, show 2 ^ 32 = 16777216 * 256 by rfl, Nat.mod_mul_left_mod]
  have hi := congrArg (fun n : Nat => (n : Int)) h
  simp only [Int.natCast_emod, Int.natCast_add] at hi
  exact hi

private theorem hsub256_w32 (a b : W32) :
    ((a - b).toNat : Int) % 256 = ((a.toNat : Int) - (b.toNat : Int)) % 256 := by
  have hb : b.toNat ≤ 2 ^ 32 := Nat.le_of_lt b.isLt
  have h : (a - b).toNat % 256 = (2 ^ 32 - b.toNat + a.toNat) % 256 := by
    rw [BitVec.toNat_sub, show 2 ^ 32 = 16777216 * 256 by rfl, Nat.mod_mul_left_mod]
  have hi := congrArg (fun n : Nat => (n : Int)) h
  simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_sub hb] at hi
  rw [show ((256 : Nat) : Int) = 256 from rfl] at hi
  rw [hi]; omega

private theorem hadd256_cong_w32 (x y : W32) (a b : Int)
    (hx : (x.toNat : Int) % 256 = a % 256) (hy : (y.toNat : Int) % 256 = b % 256) :
    ((x + y).toNat : Int) % 256 = (a + b) % 256 := by
  rw [hadd256_w32, Int.add_emod, hx, hy, ← Int.add_emod]

/-- Core universal low-8-bit lower bound: whenever `xE17 = 0x01084801`, `dA14 % 256 = 0`,
    and `dE14 ∈ {-1, 0, 1}`, Step 18 forces `popRange ((xE15 ||| xE16)) 0 8 ≥ 3`! -/
private theorem znew_01084801_lo8_ge3
    (e17L e17R e16L e16R e15L e15R dA14 dE14 : W32)
    (hx17 : e17L ^^^ e17R = 0x01084801#32)
    (hdA14_lo8 : dA14.toNat % 256 = 0)
    (hdE14 : dE14 = 0xffffffff#32 ∨ dE14 = 0#32 ∨ dE14 = 1#32)
    (h18 : dA14 + dE14 + (S1 e17R - S1 e17L) + (ch32 e17R e16R e15R - ch32 e17L e16L e15L) = 0#32) :
    popRange (((e15L ^^^ e15R) ||| (e16L ^^^ e16R)) &&& ~~~0x01084801#32) 0 8 ≥ 3 := by
  let u := ch32 e17R e16R e15R &&& ~~~ch32 e17L e16L e15L
  let v := ch32 e17L e16L e15L &&& ~~~ch32 e17R e16R e15R
  let w := (u ||| v) &&& ~~~0x01084801#32
  have ⟨hch_eq, hdisj, hsub⟩ := ch32_diff_subset_xors e17L e17R e16L e16R e15L e15R
  have hw_sub : popRange w 0 8 ≤ popRange (((e15L ^^^ e15R) ||| (e16L ^^^ e16R)) &&& ~~~0x01084801#32) 0 8 := by
    apply popRange_mono; intro i _ hhi hbi
    have hpair : (u ||| v).getLsbD i = true ∧ (~~~0x01084801#32).getLsbD i = true := by
      have := hbi; simp only [w, BitVec.getLsbD_and, Bool.and_eq_true] at this; exact this
    have hxm := hsub i (by omega) hpair.1
    rw [hx17] at hxm
    have h17f : (0x01084801#32 : W32).getLsbD i = false := by
      have hn := hpair.2
      simp only [BitVec.getLsbD_not, show i < 32 by omega, decide_true, Bool.true_and, Bool.not_eq_true'] at hn
      exact hn
    rw [BitVec.getLsbD_and, hpair.2, Bool.and_true]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, h17f, Bool.false_or] at hxm
    rw [BitVec.getLsbD_or, Bool.or_comm]
    exact hxm
  have hnot : popRange w 0 8 ≤ 2 → False := fun hle2 => by
    have hw0 : w.getLsbD 0 = false := by simp [w]
    have ⟨i, j, hij⟩ := popRange1_7_le2_decomp w hw0 hle2
    let wu := u &&& ~~~0x01084801#32
    let wv := v &&& ~~~0x01084801#32
    have hw_or : wu ||| wv = w := by
      apply BitVec.eq_of_getLsbD_eq; intro k _
      simp only [wu, wv, w, BitVec.getLsbD_or, BitVec.getLsbD_and]
      cases u.getLsbD k <;> cases v.getLsbD k <;> cases (~~~0x01084801#32).getLsbD k <;> rfl
    have hwd : wu &&& wv = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hp := congrArg (fun x : W32 => x.getLsbD k) hdisj
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hp
      simp only [wu, wv, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> rw [hu, hv] at hp <;> simp_all
    have ⟨di, dj, hdi, hdj, hwu_wv⟩ := bitvec_lo8_val_of_two_bits wu wv hwd i j (by rwa [hw_or])
    have hmod_split0 : ∀ x : W32, x.toNat % 256 =
        (x &&& ~~~0x01084801#32).toNat % 256 + (if x.getLsbD 0 then 1 else 0) := by
      intro x
      have hbit : ∀ k : Nat, k < 8 → (0x01084801#32 : W32).getLsbD k = decide (k = 0) := by
        intro k hk
        have h : ∀ j : Fin 8, (0x01084801#32 : W32).getLsbD j.val = decide (j.val = 0) := by decide
        exact h ⟨k, hk⟩
      have hmod_eq : ∀ y : W32, y.toNat % 256 =
          (if y.getLsbD 0 then 1 else 0) + 2 * ((y.toNat % 256) / 2) := by
        intro y
        have htb0 : y.getLsbD 0 = decide (y.toNat % 2 = 1) := by
          simp [BitVec.getLsbD, Nat.testBit_zero]
        rw [htb0]
        have : (y.toNat % 256) % 2 = y.toNat % 2 := by
          exact Nat.mod_mod_of_dvd y.toNat ⟨128, by rfl⟩
        by_cases h : y.toNat % 2 = 1 <;> simp [h] <;> omega
      rw [hmod_eq x, hmod_eq (x &&& ~~~0x01084801#32)]
      have h0 : (x &&& ~~~0x01084801#32).getLsbD 0 = false := by simp
      have hdiv : ((x &&& ~~~0x01084801#32).toNat % 256) / 2 = (x.toNat % 256) / 2 := by
        have : ∀ k, k < 7 → ((x &&& ~~~0x01084801#32).toNat % 256 / 2).testBit k = (x.toNat % 256 / 2).testBit k := by
          intro k hk
          have : ∀ z : Nat, (z / 2).testBit k = z.testBit (k + 1) := fun z => (Nat.testBit_succ z k).symm
          rw [this, this]
          have ha := Nat.testBit_mod_two_pow (x &&& ~~~0x01084801#32).toNat 8 (k + 1)
          have hb := Nat.testBit_mod_two_pow x.toNat 8 (k + 1)
          simp only [show 2 ^ 8 = 256 by rfl, show k + 1 < 8 by omega, decide_true, Bool.true_and] at ha hb
          rw [ha, hb]
          have hbx : (x &&& ~~~0x01084801#32).getLsbD (k + 1) = x.getLsbD (k + 1) := by
            rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hbit (k + 1) (by omega)]
            simp [show k + 1 < 32 by omega]
          simpa [BitVec.getLsbD] using hbx
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 7
        · exact this k hk
        · have h128 : ∀ z : Nat, z % 256 / 2 < 2 ^ 7 := fun z => by omega
          have hpow : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h128 _) hpow),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h128 _) hpow)]
      rw [h0, hdiv]; simp; omega
    let c0 : Int := (if u.getLsbD 0 then 1 else 0) - (if v.getLsbD 0 then 1 else 0)
    have hc0 : c0 = -1 ∨ c0 = 0 ∨ c0 = 1 := by
      simp only [c0]; cases u.getLsbD 0 <;> cases v.getLsbD 0 <;> simp
    have ⟨hs1_eq, hs1_val⟩ := S1_xor_01084801_sub e17L e17R hx17
    rw [hch_eq, hs1_eq, hs1_val] at h18
    have hlo_eq :
        let ds1 : Int := (if (S1 e17L).getLsbD 7 then -128 else 128) +
                         (if (S1 e17L).getLsbD 5 then -32 else 32) +
                         (if (S1 e17L).getLsbD 3 then -8 else 8) +
                         (if (S1 e17L).getLsbD 0 then -1 else 1)
        let de_i : Int := if dE14 = 0xffffffff#32 then -1 else if dE14 = 0#32 then 0 else 1
        Int.toNat ((-(de_i + ds1) - c0) % 256) =
          Int.toNat ((di * (2 ^ (i.val + 1) : Nat) + dj * (2 ^ (j.val + 1) : Nat)) % 256) := by
      have hite_m : ∀ (b : Bool) (c : Int) (w1 w2 : W32),
          (if b then w1 else w2).toNat % 256 = Int.toNat ((if b then -c else c) % 256) →
          ((if b then w1 else w2).toNat : Int) % 256 = (if b then -c else c) % 256 := by
        intro b c w1 w2 h
        have := congrArg (fun n : Nat => (n : Int)) h
        have hnn : 0 ≤ (if b then -c else c) % 256 := Int.emod_nonneg _ (by decide)
        rw [Int.toNat_of_nonneg hnn] at this; exact this
      have h7 := hite_m ((S1 e17L).getLsbD 7) 128 0xffffff80#32 0x00000080#32 (by cases (S1 e17L).getLsbD 7 <;> decide)
      have h5 := hite_m ((S1 e17L).getLsbD 5) 32 0xffffffe0#32 0x00000020#32 (by cases (S1 e17L).getLsbD 5 <;> decide)
      have h3 := hite_m ((S1 e17L).getLsbD 3) 8 0xfffffff8#32 0x00000008#32 (by cases (S1 e17L).getLsbD 3 <;> decide)
      have h0 := hite_m ((S1 e17L).getLsbD 0) 1 0xffffffff#32 0x00000001#32 (by cases (S1 e17L).getLsbD 0 <;> decide)
      have hde_m : (dE14.toNat : Int) % 256 = (if dE14 = 0xffffffff#32 then (-1 : Int) else if dE14 = 0#32 then 0 else 1) % 256 := by
        rcases hdE14 with rfl | rfl | rfl <;> decide
      have h31_m : ((if (S1 e17L).getLsbD 31 then (0x80000000#32 : W32) else 0x80000000#32).toNat : Int) % 256 = 0 := by
        cases (S1 e17L).getLsbD 31 <;> decide
      have hdA_m : (dA14.toNat : Int) % 256 = 0 := by
        have hc := congrArg (fun n : Nat => (n : Int)) hdA14_lo8
        rwa [Int.natCast_emod] at hc
      have h18_i := congrArg (fun x : W32 => ((x.toNat : Int) % 256)) h18
      have hu1 := hmod_split0 u; have hv1 := hmod_split0 v
      have hs1_i : ((((if (S1 e17L).getLsbD 31 then (0x80000000#32 : W32) else 0x80000000#32) +
                     (if (S1 e17L).getLsbD 7 then 0xffffff80#32 else 0x00000080#32) +
                     (if (S1 e17L).getLsbD 5 then 0xffffffe0#32 else 0x00000020#32) +
                     (if (S1 e17L).getLsbD 3 then 0xfffffff8#32 else 0x00000008#32) +
                     (if (S1 e17L).getLsbD 0 then 0xffffffff#32 else 0x00000001#32)).toNat : Int) % 256) =
                   ((if (S1 e17L).getLsbD 7 then (-128 : Int) else 128) +
                    (if (S1 e17L).getLsbD 5 then -32 else 32) +
                    (if (S1 e17L).getLsbD 3 then -8 else 8) +
                    (if (S1 e17L).getLsbD 0 then -1 else 1)) % 256 := by
        have p1 := hadd256_cong_w32 _ _ 0 _ (by rw [h31_m]; rfl) h7
        have p2 := hadd256_cong_w32 _ _ _ _ p1 h5
        have p3 := hadd256_cong_w32 _ _ _ _ p2 h3
        have p4 := hadd256_cong_w32 _ _ _ _ p3 h0
        rwa [Int.zero_add] at p4
      have hwu_wv' : ((u - v).toNat : Int) % 256 =
          (c0 + (di * (2 ^ (i.val + 1) : Nat) + dj * (2 ^ (j.val + 1) : Nat))) % 256 := by
        rw [hsub256_w32]
        have hu_i : (u.toNat : Int) % 256 = (wu.toNat : Int) % 256 + (if u.getLsbD 0 then 1 else 0) := by
          have hc := congrArg (fun n : Nat => (n : Int)) hu1
          rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod] at hc
          cases hb : u.getLsbD 0
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.natCast_zero] at hc ⊢; exact hc
          · simp only [hb, ↓reduceIte, Int.natCast_one] at hc ⊢; exact hc
        have hv_i : (v.toNat : Int) % 256 = (wv.toNat : Int) % 256 + (if v.getLsbD 0 then 1 else 0) := by
          have hc := congrArg (fun n : Nat => (n : Int)) hv1
          rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod] at hc
          cases hb : v.getLsbD 0
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.natCast_zero] at hc ⊢; exact hc
          · simp only [hb, ↓reduceIte, Int.natCast_one] at hc ⊢; exact hc
        rw [Int.sub_emod, hu_i, hv_i, hsub_rearr_int, hwu_wv]
      have hde_tot := hadd256_cong_w32 dA14 dE14 0 _ (by rw [hdA_m]; rfl) hde_m
      have hpre := hadd256_cong_w32 (dA14 + dE14) _ _ _ hde_tot hs1_i
      have hfull := hadd256_cong_w32 _ (u - v) _ _ hpre hwu_wv'
      have hzero : ((0#32 : W32).toNat : Int) % 256 = 0 := rfl
      have heq0 := h18_i.symm.trans hfull
      have hfin : ((-(if dE14 = 0xffffffff#32 then (-1 : Int) else if dE14 = 0#32 then 0 else 1) -
                   ((if (S1 e17L).getLsbD 7 then (-128 : Int) else 128) + (if (S1 e17L).getLsbD 5 then -32 else 32) +
                    (if (S1 e17L).getLsbD 3 then -8 else 8) + (if (S1 e17L).getLsbD 0 then -1 else 1))) - c0) % 256 =
                  (di * (2 ^ (i.val + 1) : Nat) + dj * (2 ^ (j.val + 1) : Nat)) % 256 :=
        hneg_mod256
          (if dE14 = 0xffffffff#32 then (-1 : Int) else if dE14 = 0#32 then 0 else 1)
          ((if (S1 e17L).getLsbD 7 then (-128 : Int) else 128) + (if (S1 e17L).getLsbD 5 then -32 else 32) +
           (if (S1 e17L).getLsbD 3 then -8 else 8) + (if (S1 e17L).getLsbD 0 then -1 else 1))
          c0
          (di * (2 ^ (i.val + 1) : Nat) + dj * (2 ^ (j.val + 1) : Nat))
          (heq0.symm.trans hzero)
      dsimp only
      rw [hneg_add_int]
      exact congrArg Int.toNat hfin
    let de_f : Fin 3 := if dE14 = 0xffffffff#32 then 0 else if dE14 = 0#32 then 1 else 2
    let c0_f : Fin 3 := if c0 = -1 then 0 else if c0 = 0 then 1 else 2
    have hok := lo8TargetOk_all ((S1 e17L).getLsbD 7) ((S1 e17L).getLsbD 5) ((S1 e17L).getLsbD 3) ((S1 e17L).getLsbD 0) de_f c0_f
    unfold lo8TargetOk at hok
    have hdi_mem : di ∈ ([-1, 0, 1] : List Int) := by rcases hdi with rfl | rfl | rfl <;> simp
    have hdj_mem : dj ∈ ([-1, 0, 1] : List Int) := by rcases hdj with rfl | rfl | rfl <;> simp
    have hde_match : (if de_f.val == 0 then (-1 : Int) else if de_f.val == 1 then 0 else 1) =
                     (if dE14 = 0xffffffff#32 then -1 else if dE14 = 0#32 then 0 else 1) := by
      rcases hdE14 with rfl | rfl | rfl <;> simp [de_f]
    have hc0_match : (if c0_f.val == 0 then (-1 : Int) else if c0_f.val == 1 then 0 else 1) = c0 := by
      rcases hc0 with h | h | h <;> simp [c0_f, h]
    have hreach := lo8ReachMask_sound i.val j.val i.isLt j.isLt di dj hdi_mem hdj_mem
    dsimp only at hreach
    rw [← hlo_eq] at hreach
    simp only [hde_match, hc0_match, Bool.not_eq_true'] at hok
    have htb : lo8ReachMask.testBit (Int.toNat ((-((if dE14 = 0xffffffff#32 then (-1 : Int) else if dE14 = 0#32 then 0 else 1) +
        ((if (S1 e17L).getLsbD 7 then (-128 : Int) else 128) + (if (S1 e17L).getLsbD 5 then -32 else 32) +
         (if (S1 e17L).getLsbD 3 then -8 else 8) + (if (S1 e17L).getLsbD 0 then -1 else 1))) - c0) % 256)) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      simpa [Nat.shiftRight_eq_div_pow] using hok
    rw [htb] at hreach; cases hreach
  have hge3 : popRange w 0 8 ≥ 3 :=
    Classical.byContradiction fun hlt => hnot (by omega)
  omega

private theorem mod2pow31_range_of_mask (x m : W32) (h : x &&& ~~~m = 0#32) :
    x.toNat ≤ m.toNat := by
  have hsub : x &&& m = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun v : W32 => v.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hb ⊢
    cases hx : x.getLsbD i <;> cases hm : m.getLsbD i <;> simp_all
  have hnat : x.toNat &&& m.toNat = x.toNat := by simpa [BitVec.toNat_and] using congrArg BitVec.toNat hsub
  have hle : x.toNat &&& m.toNat ≤ m.toNat := Nat.and_le_right
  rwa [hnat] at hle

private theorem popRange_eq_zero_imp_and_zero (w : W32) (lo n : Nat) (h : popRange w lo n = 0) :
    ∀ i, lo ≤ i → i < lo + n → w.getLsbD i = false := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    simp only [popRange] at h
    intro i hlo hhi
    by_cases heq : i = lo + n
    · subst heq; cases hw : w.getLsbD (lo + n) <;> simp_all
    · exact ih (by omega) i hlo (by omega)

private theorem add_mod31 (a b : W32) :
    (a + b).toNat % 2147483648 = (a.toNat % 2147483648 + b.toNat % 2147483648) % 2147483648 := by
  rw [BitVec.toNat_add, show 2 ^ 32 = 2 * 2147483648 by rfl, Nat.mod_mul_left_mod, Nat.add_mod]

private theorem sub_mod31 (a b : W32) :
    (a - b).toNat % 2147483648 = (a.toNat % 2147483648 + (2147483648 - b.toNat % 2147483648)) % 2147483648 := by
  rw [BitVec.toNat_sub, show 2 ^ 32 = 2 * 2147483648 by rfl, Nat.mod_mul_left_mod]
  have hb := b.isLt; omega

private theorem add_mod31_cong (a a' b b' : Int) (ha : a % 2147483648 = a' % 2147483648)
    (hb : b % 2147483648 = b' % 2147483648) :
    (a + b) % 2147483648 = (a' + b') % 2147483648 := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem add_w32_mod31 (x y : W32) :
    ((x + y).toNat : Int) % 2147483648 = ((x.toNat : Int) + (y.toNat : Int)) % 2147483648 := by
  have h := congrArg (fun n : Nat => (n : Int)) (add_mod31 x y)
  simp only [Int.natCast_emod, Int.natCast_add] at h
  rw [← Int.add_emod] at h
  exact h

private theorem hcong_w31 (a b : W32) (a' b' : Nat)
    (ha : a.toNat % 2147483648 = a' % 2147483648)
    (hb : b.toNat % 2147483648 = b' % 2147483648) :
    (a + b).toNat % 2147483648 = (a' + b') % 2147483648 := by
  rw [add_mod31, Nat.add_mod, Nat.mod_mod, ha, Nat.mod_mod, hb, ← Nat.add_mod]

private theorem ds1_sum_mod31_bounds (base : W32) (base_m : Nat) (hb_eq : base.toNat % 2147483648 = base_m)
    (hbase_lo : 170 ≤ base_m) (hbase_hi : base_m ≤ 2147483477)
    (b7 b5 b3 b0 : Bool) (de : W32) (hde : de = 0xffffffff#32 ∨ de = 0#32 ∨ de = 1#32) :
    let w : W32 := base + de +
      (0x80000000#32 + (if b7 then 0xffffff80#32 else 0x00000080#32) +
       (if b5 then 0xffffffe0#32 else 0x00000020#32) +
       (if b3 then 0xfffffff8#32 else 0x00000008#32) +
       (if b0 then 0xffffffff#32 else 0x00000001#32))
    base_m - 170 ≤ w.toNat % 2147483648 ∧ w.toNat % 2147483648 ≤ base_m + 170 := by
  have ⟨o7, ho7, h7⟩ : ∃ o : Nat, o ≤ 256 ∧
      (if b7 then (0xffffff80#32 : W32) else 0x00000080#32).toNat % 2147483648 = (2147483520 + o) % 2147483648 := by
    cases b7; exact ⟨256, Nat.le_refl _, by decide⟩; exact ⟨0, Nat.zero_le _, by decide⟩
  have ⟨o5, ho5, h5⟩ : ∃ o : Nat, o ≤ 64 ∧
      (if b5 then (0xffffffe0#32 : W32) else 0x00000020#32).toNat % 2147483648 = (2147483616 + o) % 2147483648 := by
    cases b5; exact ⟨64, Nat.le_refl _, by decide⟩; exact ⟨0, Nat.zero_le _, by decide⟩
  have ⟨o3, ho3, h3⟩ : ∃ o : Nat, o ≤ 16 ∧
      (if b3 then (0xfffffff8#32 : W32) else 0x00000008#32).toNat % 2147483648 = (2147483640 + o) % 2147483648 := by
    cases b3; exact ⟨16, Nat.le_refl _, by decide⟩; exact ⟨0, Nat.zero_le _, by decide⟩
  have ⟨o0, ho0, h0⟩ : ∃ o : Nat, o ≤ 2 ∧
      (if b0 then (0xffffffff#32 : W32) else 0x00000001#32).toNat % 2147483648 = (2147483647 + o) % 2147483648 := by
    cases b0; exact ⟨2, Nat.le_refl _, by decide⟩; exact ⟨0, Nat.zero_le _, by decide⟩
  have ⟨oe, hoe, he⟩ : ∃ o : Nat, o ≤ 2 ∧
      de.toNat % 2147483648 = (2147483647 + o) % 2147483648 := by
    rcases hde with rfl | rfl | rfl
    · exact ⟨0, Nat.zero_le _, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, Nat.le_refl _, by decide⟩
  have h80 : (0x80000000#32 : W32).toNat % 2147483648 = 0 % 2147483648 := by decide
  have hbm : base.toNat % 2147483648 = base_m % 2147483648 := by rw [hb_eq, Nat.mod_eq_of_lt (by omega)]
  have s0 := hcong_w31 base de base_m (2147483647 + oe) hbm he
  have s1 := hcong_w31 0x80000000#32 (if b7 then 0xffffff80#32 else 0x00000080#32) 0 (2147483520 + o7) h80 h7
  have s2 := hcong_w31 _ (if b5 then 0xffffffe0#32 else 0x00000020#32) _ (2147483616 + o5) s1 h5
  have s3 := hcong_w31 _ (if b3 then 0xfffffff8#32 else 0x00000008#32) _ (2147483640 + o3) s2 h3
  have s4 := hcong_w31 _ (if b0 then 0xffffffff#32 else 0x00000001#32) _ (2147483647 + o0) s3 h0
  have htot := hcong_w31 (base + de) _ (base_m + (2147483647 + oe)) _ s0 s4
  have hc : 2147483647 + 2147483520 + 2147483616 + 2147483640 + 2147483647 + 170 = 5 * 2147483648 := by decide
  have hshift : base_m + (2147483647 + oe) + (0 + (2147483520 + o7) + (2147483616 + o5) + (2147483640 + o3) + (2147483647 + o0)) =
                (base_m - 170 + (o7 + o5 + o3 + o0 + oe)) + 5 * 2147483648 := by
    have ha : base_m = (base_m - 170) + 170 := (Nat.sub_add_cancel hbase_lo).symm
    have hrearr : ((base_m - 170) + 170) + (2147483647 + oe) + (0 + (2147483520 + o7) + (2147483616 + o5) + (2147483640 + o3) + (2147483647 + o0)) =
                  (base_m - 170 + (o7 + o5 + o3 + o0 + oe)) + (2147483647 + 2147483520 + 2147483616 + 2147483640 + 2147483647 + 170) := by
      simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [← ha, hc] at hrearr
    exact hrearr
  have hlt : base_m - 170 + (o7 + o5 + o3 + o0 + oe) < 2147483648 := by omega
  have hred : (base_m + (2147483647 + oe) + (0 + (2147483520 + o7) + (2147483616 + o5) + (2147483640 + o3) + (2147483647 + o0))) % 2147483648 =
              base_m - 170 + (o7 + o5 + o3 + o0 + oe) := by
    rw [hshift, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hval := htot.trans hred
  dsimp only
  rw [hval]
  exact ⟨Nat.le_add_right _ _, by omega⟩

/-- Theorem 8 (Universal `∀` over all `2^192` states!):
    On `Z_NEW = 0x02020000` with `xE17 = 0x01084801` (`V1_RK` / `S2b_RK`), `dA14 = 0x82000000`,
    and `dE14 ∈ {-1, 0, 1}`, Step 18 **unconditionally forces** `popcnt32 (xE15 ||| xE16) ≥ 4`. -/
theorem znew_01084801_da14_82_forces_hw_xe15_or_xe16_ge4
    (e17L e17R e16L e16R e15L e15R dE14 : W32)
    (hx17 : e17L ^^^ e17R = 0x01084801#32)
    (hdE14 : dE14 = 0xffffffff#32 ∨ dE14 = 0#32 ∨ dE14 = 1#32)
    (h18 : 0x82000000#32 + dE14 + (S1 e17R - S1 e17L) +
           (ch32 e17R e16R e15R - ch32 e17L e16L e15L) = 0#32) :
    popcnt32 ((e15L ^^^ e15R) ||| (e16L ^^^ e16R)) ≥ 4 := by
  let xm := (e15L ^^^ e15R) ||| (e16L ^^^ e16R)
  have hlo8 : popRange (xm &&& ~~~0x01084801#32) 0 8 ≥ 3 :=
    znew_01084801_lo8_ge3 e17L e17R e16L e16R e15L e15R 0x82000000#32 dE14 hx17 (by decide) hdE14 h18
  have hlo_xm : popRange xm 0 8 ≥ 3 :=
    Nat.le_trans hlo8 (popRange_mono _ _ 0 8 (fun i _ _ hb => (Bool.and_eq_true _ _ |>.mp (by simpa [BitVec.getLsbD_and] using hb)).1))
  -- High bits 8..31: prove popRange (xm &&& ~~~0x01084801#32) 8 24 ≥ 1!
  let u := ch32 e17R e16R e15R &&& ~~~ch32 e17L e16L e15L
  let v := ch32 e17L e16L e15L &&& ~~~ch32 e17R e16R e15R
  have ⟨hch_eq, _, hsub⟩ := ch32_diff_subset_xors e17L e17R e16L e16R e15L e15R
  have hhi_ge1 : popRange xm 8 24 ≥ 1 :=
    Classical.byContradiction fun hlt => by
    have hhi0 : popRange xm 8 24 = 0 := by omega
    have hxm_hi := popRange_eq_zero_imp_and_zero xm 8 24 hhi0
    have hmask_u : u &&& ~~~0x010848ff#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · have h : ∀ j : Fin 8, (0x010848ff#32 : W32).getLsbD j.val = true := by decide
        have hi8 := h ⟨i, h8⟩
        simp [hi8]
      · cases hu : u.getLsbD i
        · simp
        · have hx := hsub i hi (by rw [BitVec.getLsbD_or, hu]; rfl)
          rw [hx17] at hx
          have hxm0 := hxm_hi i (Nat.le_of_not_lt h8) (by omega)
          have h17_hi : (0x01084801#32 : W32).getLsbD i = (0x010848ff#32 : W32).getLsbD i := by
            have : ∀ j : Fin 32, 8 ≤ j.val → (0x01084801#32 : W32).getLsbD j.val = (0x010848ff#32 : W32).getLsbD j.val := by decide
            exact this ⟨i, hi⟩ (Nat.le_of_not_lt h8)
          simp only [xm, BitVec.getLsbD_or, Bool.or_eq_false_iff] at hxm0
          simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hx
          rw [h17_hi] at hx
          have hm1 : (0x010848ff#32 : W32).getLsbD i = true := by
            rcases hx with (h_a | h_b) | h_c
            · exact h_a
            · rw [hxm0.2] at h_b; cases h_b
            · rw [hxm0.1] at h_c; cases h_c
          rw [hm1]; simp
    have hmask_v : v &&& ~~~0x010848ff#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · have h : ∀ j : Fin 8, (0x010848ff#32 : W32).getLsbD j.val = true := by decide
        have hi8 := h ⟨i, h8⟩
        simp [hi8]
      · cases hv : v.getLsbD i
        · simp
        · have hx := hsub i hi (by rw [BitVec.getLsbD_or, hv]; simp)
          rw [hx17] at hx
          have hxm0 := hxm_hi i (Nat.le_of_not_lt h8) (by omega)
          have h17_hi : (0x01084801#32 : W32).getLsbD i = (0x010848ff#32 : W32).getLsbD i := by
            have : ∀ j : Fin 32, 8 ≤ j.val → (0x01084801#32 : W32).getLsbD j.val = (0x010848ff#32 : W32).getLsbD j.val := by decide
            exact this ⟨i, hi⟩ (Nat.le_of_not_lt h8)
          simp only [xm, BitVec.getLsbD_or, Bool.or_eq_false_iff] at hxm0
          simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hx
          rw [h17_hi] at hx
          have hm1 : (0x010848ff#32 : W32).getLsbD i = true := by
            rcases hx with (h_a | h_b) | h_c
            · exact h_a
            · rw [hxm0.2] at h_b; cases h_b
            · rw [hxm0.1] at h_c; cases h_c
          rw [hm1]; simp
    have hu_le : u.toNat ≤ 0x010848ff := mod2pow31_range_of_mask u 0x010848ff#32 hmask_u
    have hv_le : v.toNat ≤ 0x010848ff := mod2pow31_range_of_mask v 0x010848ff#32 hmask_v
    have ⟨hs1_eq, hs1_val⟩ := S1_xor_01084801_sub e17L e17R hx17
    rw [hch_eq, hs1_eq, hs1_val] at h18
    let ds1_w : W32 :=
      (if (S1 e17L).getLsbD 31 then 0x80000000#32 else 0x80000000#32) +
      (if (S1 e17L).getLsbD 7  then 0xffffff80#32 else 0x00000080#32) +
      (if (S1 e17L).getLsbD 5  then 0xffffffe0#32 else 0x00000020#32) +
      (if (S1 e17L).getLsbD 3  then 0xfffffff8#32 else 0x00000008#32) +
      (if (S1 e17L).getLsbD 0  then 0xffffffff#32 else 0x00000001#32)
    have hite31 : (if (S1 e17L).getLsbD 31 = true then (0x80000000#32 : W32) else 0x80000000#32) = 0x80000000#32 := by
      cases (S1 e17L).getLsbD 31 <;> rfl
    have ⟨htlo, hthi⟩ := ds1_sum_mod31_bounds 0x82000000#32 33554432 (by decide) (by omega) (by omega)
      ((S1 e17L).getLsbD 7) ((S1 e17L).getLsbD 5) ((S1 e17L).getLsbD 3) ((S1 e17L).getLsbD 0) dE14 hdE14
    have hmod := congrArg (fun x : W32 => x.toNat % 2147483648) h18
    rw [hite31, add_mod31, sub_mod31, BitVec.toNat_zero] at hmod
    have hu_lt : u.toNat ≤ 17320191 := hu_le
    have hv_lt : v.toNat ≤ 17320191 := hv_le
    have hm_u : u.toNat % 2147483648 = u.toNat := Nat.mod_eq_of_lt (by omega)
    have hm_v : v.toNat % 2147483648 = v.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm_u, hm_v] at hmod
    clear h18 hmask_u hmask_v hch_eq hs1_eq hs1_val hite31 hxm_hi hlo_xm hlo8 hsub hu_le hv_le
    omega
  rw [popcnt32_split8 xm]; omega

/-- Theorem 9 (Corollary proving `G1/G2/G4/G5` `UNSAT` over ALL `2^192` states!):
    On `Z_NEW = 0x02020000` with `xE17 = 0x01084801`, `dA14 = 0x82000000`, `dE14 ∈ {-1, 0, 1}`,
    and `hw(xE15) ≤ 1`, Step 18 **unconditionally forces `hw(xE16) ≥ 3`**. -/
theorem znew_01084801_da14_82_hw_xe15_le1_forces_hw_xe16_ge3
    (e17L e17R e16L e16R e15L e15R dE14 : W32)
    (hx17 : e17L ^^^ e17R = 0x01084801#32)
    (hdE14 : dE14 = 0xffffffff#32 ∨ dE14 = 0#32 ∨ dE14 = 1#32)
    (h15 : popcnt32 (e15L ^^^ e15R) ≤ 1)
    (h18 : 0x82000000#32 + dE14 + (S1 e17R - S1 e17L) +
           (ch32 e17R e16R e15R - ch32 e17L e16L e15L) = 0#32) :
    popcnt32 (e16L ^^^ e16R) ≥ 3 := by
  have hge4 := znew_01084801_da14_82_forces_hw_xe15_or_xe16_ge4 e17L e17R e16L e16R e15L e15R dE14 hx17 hdE14 h18
  have hle := popcnt32_or_le (e15L ^^^ e15R) (e16L ^^^ e16R)
  omega

/-- Helper: single-bit decomposition when `popRange w 8 24 ≤ 1`. -/
private theorem popRange_8_24_le1_bound (w : W32) (hp : popRange w 8 24 ≤ 1) :
    ∃ k : Nat, (8 ≤ k ∧ k < 32) ∧ ∀ i, 8 ≤ i → i < 32 → w.getLsbD i = true → i = k := by
  have hfind : ∀ n lo,
      ∃ l : List Nat, l.length = popRange w lo n ∧
        (∀ i, lo ≤ i → i < lo + n → w.getLsbD i = true → i ∈ l) := by
    intro n
    induction n with
    | zero => intro lo; exact ⟨[], rfl, fun i h1 h2 => by omega⟩
    | succ n ih =>
      intro lo
      have ⟨l, hl, hm⟩ := ih lo
      cases hb : w.getLsbD (lo + n)
      · exact ⟨l, by simp [popRange, hb, hl], fun i hi1 hi2 hw => by
          by_cases he : i = lo + n
          · subst he; rw [hb] at hw; cases hw
          · exact hm i hi1 (by omega) hw⟩
      · exact ⟨(lo + n) :: l, by simp [popRange, hb, hl]; omega, fun i hi1 hi2 hw => by
          by_cases he : i = lo + n
          · subst he; simp
          · exact List.mem_cons_of_mem _ (hm i hi1 (by omega) hw)⟩
  have ⟨l, hl, hm⟩ := hfind 24 8
  let l' := l.filter (fun k => decide (8 ≤ k ∧ k < 32))
  have hl' : l'.length ≤ 1 := Nat.le_trans (List.length_filter_le _ _) (by omega)
  cases hl'eq : l' with
  | nil =>
    exact ⟨8, by omega, fun i hi1 hi2 hw => by
      have hmem : i ∈ l' := List.mem_filter.mpr ⟨hm i hi1 hi2 hw, decide_eq_true ⟨hi1, hi2⟩⟩
      rw [hl'eq] at hmem; cases hmem⟩
  | cons a rest =>
    cases hrest : rest with
    | nil =>
      have ha : 8 ≤ a ∧ a < 32 := by
        have hmem := (List.mem_filter.mp (show a ∈ l' by rw [hl'eq, hrest]; simp)).2
        simpa using hmem
      exact ⟨a, ha, fun i hi1 hi2 hw => by
        have hmem : i ∈ l' := List.mem_filter.mpr ⟨hm i hi1 hi2 hw, decide_eq_true ⟨hi1, hi2⟩⟩
        rw [hl'eq, hrest] at hmem
        simpa using hmem⟩
    | cons _ _ => rw [hl'eq, hrest] at hl'; simp at hl'

private theorem hno_k24_25_clean
    (u24 u19 u14 u11 v24 v19 v14 v11 : Bool) (d17_off : Int)
    (hoff : d17_off = 0 ∨ d17_off = 16777216 ∨ d17_off = -16777216 ∨
            d17_off = 33554432 ∨ d17_off = -33554432) :
    let ru' : Int := (if u24 then 16777216 else 0) + (if u19 then 524288 else 0) +
                     (if u14 then 16384 else 0) + (if u11 then 2048 else 0)
    let rv' : Int := (if v24 then 16777216 else 0) + (if v19 then 524288 else 0) +
                     (if v14 then 16384 else 0) + (if v11 then 2048 else 0)
    let delta : Int := (ru' - rv' + d17_off - 33685504)
    delta < -425 ∨ delta > 425 := by
  let a : Int := (if u24 then 1 else 0) - (if v24 then 1 else 0) + d17_off / 16777216
  let b : Int := (if u19 then 1 else 0) - (if v19 then 1 else 0)
  let c : Int := (if u14 then 16384 else 0) - (if v14 then 16384 else 0) +
                 (if u11 then 2048 else 0) - (if v11 then 2048 else 0)
  have hcb : -18432 ≤ c ∧ c ≤ 18432 := by
    simp only [c]; cases u14 <;> cases v14 <;> cases u11 <;> cases v11 <;> decide
  have hbb : b = -1 ∨ b = 0 ∨ b = 1 := by
    simp only [b]; cases u19 <;> cases v19 <;> decide
  have heq : (if u24 then (16777216 : Int) else 0) + (if u19 then 524288 else 0) +
             (if u14 then 16384 else 0) + (if u11 then 2048 else 0) -
             ((if v24 then 16777216 else 0) + (if v19 then 524288 else 0) +
              (if v14 then 16384 else 0) + (if v11 then 2048 else 0)) + d17_off - 33685504 =
             (a - 2) * 16777216 + b * 524288 + c - 131072 := by
    have hd : d17_off = (d17_off / 16777216) * 16777216 := by
      rcases hoff with rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [a, b, c]
    have h14_val : (if u14 then (16384 : Int) else 0) - (if v14 then 16384 else 0) +
                   (if u11 then 2048 else 0) - (if v11 then 2048 else 0) = c := rfl
    cases u24 <;> cases v24 <;> cases u19 <;> cases v19 <;>
    simp only [↓reduceIte, Bool.false_eq_true] at h14_val ⊢ <;> omega
  dsimp only
  rw [heq]
  by_cases ha : a = 2
  · rw [ha]; rcases hbb with hb | hb | hb <;> rw [hb] <;> omega
  · have : a - 2 ≤ -1 ∨ 1 ≤ a - 2 := by omega
    rcases hbb with hb | hb | hb <;> rw [hb] <;> rcases this with h | h <;> omega

private theorem s3rk_split_x (k : Nat) (hk32 : k < 32) (x : W32)
    (hx : ∀ i, i < 32 → x.getLsbD i = true → ((0x010848ff#32 : W32) ||| (1#32 <<< k)).getLsbD i = true) :
    ∃ (r : Nat) (sb : Nat), r ≤ 0x010848ff ∧ (sb = 0 ∨ sb = 2 ^ k) ∧
      x.toNat = r + sb ∧ (sb = 2 ^ k → x.getLsbD k = true) ∧ r = (x &&& 0x010848ff#32).toNat := by
  let m0 : W32 := 0x010848ff#32
  let bk : W32 := 1#32 <<< k
  let x0 := x &&& m0
  have hx0_le : x0.toNat ≤ 0x010848ff := mod2pow31_range_of_mask x0 m0 (by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [x0, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m0.getLsbD i <;> rfl)
  by_cases hmk : m0.getLsbD k = true
  · refine ⟨x0.toNat, 0, hx0_le, Or.inl rfl, ?_, fun h => by have := Nat.two_pow_pos k; omega, rfl⟩
    have : x = x0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [x0, BitVec.getLsbD_and]
      cases hxi : x.getLsbD i
      · simp
      · have hor := hx i hi hxi
        simp only [BitVec.getLsbD_or, bv_one_shl_getLsbD k i hi] at hor
        by_cases he : i = k
        · subst he; simp [hmk]
        · simp [he] at hor; simp [m0, hor]
    rw [this]; omega
  · cases hxk : x.getLsbD k
    · refine ⟨x0.toNat, 0, hx0_le, Or.inl rfl, ?_, fun h => by have := Nat.two_pow_pos k; omega, rfl⟩
      have : x = x0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [x0, BitVec.getLsbD_and]
        cases hxi : x.getLsbD i
        · simp
        · have hor := hx i hi hxi
          simp only [BitVec.getLsbD_or, bv_one_shl_getLsbD k i hi] at hor
          by_cases he : i = k
          · subst he; simp [hxk] at hxi
          · simp [he] at hor; simp [m0, hor]
      rw [this]; omega
    · refine ⟨x0.toNat, 2 ^ k, hx0_le, Or.inr rfl, ?_, fun _ => rfl, rfl⟩
      have hdisj0 : x0 &&& bk = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [x0, bk, BitVec.getLsbD_and, BitVec.getLsbD_zero, bv_one_shl_getLsbD k i hi]
        by_cases he : i = k
        · subst he; simp [hmk]
        · simp [he]
      have hxor : x = x0 ^^^ bk := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [x0, bk, BitVec.getLsbD_xor, BitVec.getLsbD_and, bv_one_shl_getLsbD k i hi]
        by_cases he : i = k
        · subst he; simp [hmk, hxk]
        · cases hxi : x.getLsbD i
          · simp [he]
          · have hor := hx i hi hxi
            simp only [BitVec.getLsbD_or, bv_one_shl_getLsbD k i hi] at hor
            simp [he] at hor; simp [m0, hor, he]
      have hadd := bv32_xor_eq_add x0 bk hdisj0
      rw [hxor, hadd, BitVec.toNat_add]
      have hbk_val : bk.toNat = 2 ^ k := by
        simp only [bk, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32), Nat.one_mul,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk32)]
      have hbk_le : bk.toNat ≤ 2147483648 := by
        rw [hbk_val]; exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ hk32)
      have hlt32 : x0.toNat + bk.toNat < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hlt32, hbk_val]

private theorem s3rk_bit_split (n k : Nat) :
    n % (2 ^ (k + 1)) = n % (2 ^ k) + (if n.testBit k then 2 ^ k else 0) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have htb : n.testBit k = ((n / 2 ^ k) % 2 == 1) := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [htb, hpow]
  have hd : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
  have hq : n / 2 ^ k = 2 * (n / 2 ^ k / 2) + (n / 2 ^ k) % 2 := (Nat.div_add_mod (n / 2 ^ k) 2).symm
  have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt n hpos
  have hb : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
  rcases hb with h0 | h1
  · rw [ite_eq_right (by simp [h0]), Nat.add_zero]
    have hm2 : 2 ^ k * (n / 2 ^ k) = (2 * 2 ^ k) * (n / 2 ^ k / 2) := by
      have hq0 : n / 2 ^ k = 2 * (n / 2 ^ k / 2) := by omega
      calc 2 ^ k * (n / 2 ^ k) = 2 ^ k * (2 * (n / 2 ^ k / 2)) := congrArg (2 ^ k * ·) hq0
        _ = (2 ^ k * 2) * (n / 2 ^ k / 2) := (Nat.mul_assoc _ _ _).symm
        _ = (2 * 2 ^ k) * (n / 2 ^ k / 2) := by rw [Nat.mul_comm (2 ^ k) 2]
    have he : n = n % 2 ^ k + (2 * 2 ^ k) * (n / 2 ^ k / 2) :=
      calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := hd
        _ = (2 * 2 ^ k) * (n / 2 ^ k / 2) + n % 2 ^ k := by rw [hm2]
        _ = n % 2 ^ k + (2 * 2 ^ k) * (n / 2 ^ k / 2) := Nat.add_comm _ _
    calc n % (2 * 2 ^ k) = (n % 2 ^ k + (2 * 2 ^ k) * (n / 2 ^ k / 2)) % (2 * 2 ^ k) := congrArg (· % (2 * 2 ^ k)) he
      _ = n % 2 ^ k := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n % 2 ^ k < 2 * 2 ^ k)]
  · rw [ite_eq_left (by simp [h1])]
    have hm2 : 2 ^ k * (n / 2 ^ k) = (2 * 2 ^ k) * (n / 2 ^ k / 2) + 2 ^ k := by
      have hq1 : n / 2 ^ k = 2 * (n / 2 ^ k / 2) + 1 := by omega
      calc 2 ^ k * (n / 2 ^ k) = 2 ^ k * (2 * (n / 2 ^ k / 2) + 1) := congrArg (2 ^ k * ·) hq1
        _ = 2 ^ k * (2 * (n / 2 ^ k / 2)) + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
        _ = (2 ^ k * 2) * (n / 2 ^ k / 2) + 2 ^ k := by rw [← Nat.mul_assoc]
        _ = (2 * 2 ^ k) * (n / 2 ^ k / 2) + 2 ^ k := by rw [Nat.mul_comm (2 ^ k) 2]
    have he : n = (n % 2 ^ k + 2 ^ k) + (2 * 2 ^ k) * (n / 2 ^ k / 2) :=
      calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := hd
        _ = ((2 * 2 ^ k) * (n / 2 ^ k / 2) + 2 ^ k) + n % 2 ^ k := by rw [hm2]
        _ = (n % 2 ^ k + 2 ^ k) + (2 * 2 ^ k) * (n / 2 ^ k / 2) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    calc n % (2 * 2 ^ k) = ((n % 2 ^ k + 2 ^ k) + (2 * 2 ^ k) * (n / 2 ^ k / 2)) % (2 * 2 ^ k) := congrArg (· % (2 * 2 ^ k)) he
      _ = n % 2 ^ k + 2 ^ k := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n % 2 ^ k + 2 ^ k < 2 * 2 ^ k)]

private theorem s3rk_split_e17 (y : W32) (hmask_y : y &&& ~~~0x010848ff#32 = 0#32) :
    ∃ b24 b19 b14 b11 : Bool, ∃ lo : Nat, lo ≤ 255 ∧
      y.toNat = (if b24 then 16777216 else 0) + (if b19 then 524288 else 0) +
                (if b14 then 16384 else 0) + (if b11 then 2048 else 0) + lo := by
  refine ⟨y.getLsbD 24, y.getLsbD 19, y.getLsbD 14, y.getLsbD 11, y.toNat % 256, by omega, ?_⟩
  have hstep : ∀ (lo hi : Nat), lo ≤ hi → hi ≤ 32 →
      (∀ j : Fin 32, lo ≤ j.val → j.val < hi → (0x010848ff#32 : W32).getLsbD j.val = false) →
      y.toNat % 2 ^ hi = y.toNat % 2 ^ lo := by
    intro lo hi hle hhi hzero
    induction hi with
    | zero => cases lo with | zero => rfl | succ _ => omega
    | succ hi ih =>
      by_cases hlt : lo ≤ hi
      · rw [s3rk_bit_split y.toNat hi]
        have hf := hzero ⟨hi, Nat.lt_of_succ_le hhi⟩ hlt (Nat.lt_succ_self hi)
        have hzi := congrArg (fun v : W32 => v.getLsbD hi) hmask_y
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
          Nat.lt_of_succ_le hhi, decide_true, Bool.true_and, hf] at hzi
        have htb : y.toNat.testBit hi = false := by simpa [BitVec.getLsbD] using hzi
        simp only [htb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hlt (Nat.le_of_succ_le hhi) (fun j h1 h2 => hzero j h1 (Nat.lt_succ_of_lt h2))
      · have heq : lo = hi + 1 := by omega
        rw [heq]
  have hlt32 : y.toNat = y.toNat % 2 ^ 32 := (Nat.mod_eq_of_lt y.isLt).symm
  calc y.toNat = y.toNat % 2 ^ 32 := hlt32
    _ = y.toNat % 2 ^ 25 := hstep 25 32 (by omega) (by omega) (by decide)
    _ = y.toNat % 2 ^ 24 + (if y.toNat.testBit 24 then 2 ^ 24 else 0) := s3rk_bit_split y.toNat 24
    _ = y.toNat % 2 ^ 20 + (if y.toNat.testBit 24 then 2 ^ 24 else 0) := by rw [hstep 20 24 (by omega) (by omega) (by decide)]
    _ = y.toNat % 2 ^ 19 + (if y.toNat.testBit 19 then 2 ^ 19 else 0) + (if y.toNat.testBit 24 then 2 ^ 24 else 0) := by rw [s3rk_bit_split y.toNat 19]
    _ = y.toNat % 2 ^ 15 + (if y.toNat.testBit 19 then 2 ^ 19 else 0) + (if y.toNat.testBit 24 then 2 ^ 24 else 0) := by rw [hstep 15 19 (by omega) (by omega) (by decide)]
    _ = y.toNat % 2 ^ 14 + (if y.toNat.testBit 14 then 2 ^ 14 else 0) + (if y.toNat.testBit 19 then 2 ^ 19 else 0) + (if y.toNat.testBit 24 then 2 ^ 24 else 0) := by rw [s3rk_bit_split y.toNat 14]
    _ = y.toNat % 2 ^ 12 + (if y.toNat.testBit 14 then 2 ^ 14 else 0) + (if y.toNat.testBit 19 then 2 ^ 19 else 0) + (if y.toNat.testBit 24 then 2 ^ 24 else 0) := by rw [hstep 12 14 (by omega) (by omega) (by decide)]
    _ = y.toNat % 2 ^ 11 + (if y.toNat.testBit 11 then 2 ^ 11 else 0) + (if y.toNat.testBit 14 then 2 ^ 14 else 0) + (if y.toNat.testBit 19 then 2 ^ 19 else 0) + (if y.toNat.testBit 24 then 2 ^ 24 else 0) := by rw [s3rk_bit_split y.toNat 11]
    _ = y.toNat % 2 ^ 8 + (if y.toNat.testBit 11 then 2 ^ 11 else 0) + (if y.toNat.testBit 14 then 2 ^ 14 else 0) + (if y.toNat.testBit 19 then 2 ^ 19 else 0) + (if y.toNat.testBit 24 then 2 ^ 24 else 0) := by rw [hstep 8 11 (by omega) (by omega) (by decide)]
    _ = (if y.getLsbD 24 then 16777216 else 0) + (if y.getLsbD 19 then 524288 else 0) +
        (if y.getLsbD 14 then 16384 else 0) + (if y.getLsbD 11 then 2048 else 0) + y.toNat % 256 := by
      rw [show y.getLsbD 24 = y.toNat.testBit 24 from rfl,
          show y.getLsbD 19 = y.toNat.testBit 19 from rfl,
          show y.getLsbD 14 = y.toNat.testBit 14 from rfl,
          show y.getLsbD 11 = y.toNat.testBit 11 from rfl,
          show (2 ^ 8 : Nat) = 256 from rfl,
          show (2 ^ 11 : Nat) = 2048 from rfl,
          show (2 ^ 14 : Nat) = 16384 from rfl,
          show (2 ^ 19 : Nat) = 524288 from rfl,
          show (2 ^ 24 : Nat) = 16777216 from rfl]
      omega

private theorem s3rk_k24_25_contra
    (v24 v19 v14 v11 u24 u19 u14 u11 : Bool)
    (ru rv su sv lou lov : Nat) (d17_off : Int)
    (hlou : lou ≤ 255) (hlov : lov ≤ 255)
    (hru_le : ru ≤ 0x010848ff) (hrv_le : rv ≤ 0x010848ff)
    (_hsu_le : su ≤ 2147483648) (_hsv_le : sv ≤ 2147483648)
    (hru_eq : ru = (if u24 then 16777216 else 0) + (if u19 then 524288 else 0) +
                   (if u14 then 16384 else 0) + (if u11 then 2048 else 0) + lou)
    (hrv_eq : rv = (if v24 then 16777216 else 0) + (if v19 then 524288 else 0) +
                   (if v14 then 16384 else 0) + (if v11 then 2048 else 0) + lov)
    (hoff : d17_off = 0 ∨ d17_off = 16777216 ∨ d17_off = -16777216 ∨
            d17_off = 33554432 ∨ d17_off = -33554432)
    (hsvu : (sv : Int) - (su : Int) = d17_off)
    (hdist : 33685334 ≤ (rv + sv + 2147483648 * 2 - ru - su) % 2147483648 ∧
             (rv + sv + 2147483648 * 2 - ru - su) % 2147483648 ≤ 33685674) : False := by
  have hbad := hno_k24_25_clean v24 v19 v14 v11 u24 u19 u14 u11 d17_off hoff
  dsimp only at hbad
  have hd_bnd : -33554432 ≤ d17_off ∧ d17_off ≤ 33554432 := by
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  let rv' : Int := (if v24 then 16777216 else 0) + (if v19 then 524288 else 0) +
                   (if v14 then 16384 else 0) + (if v11 then 2048 else 0)
  let ru' : Int := (if u24 then 16777216 else 0) + (if u19 then 524288 else 0) +
                   (if u14 then 16384 else 0) + (if u11 then 2048 else 0)
  have hrv_lin : (rv : Int) = rv' + (lov : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hrv_eq
    dsimp only [rv']
    cases v24 <;> cases v19 <;> cases v14 <;> cases v11 <;> simpa [Int.natCast_add] using this
  have hru_lin : (ru : Int) = ru' + (lou : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hru_eq
    dsimp only [ru']
    cases u24 <;> cases u19 <;> cases u14 <;> cases u11 <;> simpa [Int.natCast_add] using this
  have hmod_elim : ∀ (x : Int),
      -50874623 ≤ x → x ≤ 50874623 →
      33685334 ≤ (x + 4294967296) % 2147483648 →
      (x + 4294967296) % 2147483648 ≤ 33685674 →
      33685334 ≤ x ∧ x ≤ 33685674 := by
    intro x hlo hhi h1 h2
    by_cases hx : 0 ≤ x
    · have hm : (x + 4294967296) % 2147483648 = x := by
        rw [show x + 4294967296 = x + 2147483648 * 2 by omega,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt hx (by omega)]
      rw [hm] at h1 h2; exact ⟨h1, h2⟩
    · have hm : (x + 4294967296) % 2147483648 = x + 2147483648 := by
        rw [show x + 4294967296 = (x + 2147483648) + 2147483648 * 1 by omega,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hm] at h2; omega
  have hdist_i : 33685334 ≤ ((rv : Int) + (sv : Int) - (ru : Int) - (su : Int) + 4294967296) % 2147483648 ∧
                 ((rv : Int) + (sv : Int) - (ru : Int) - (su : Int) + 4294967296) % 2147483648 ≤ 33685674 := by
    have h1 := Int.ofNat_le.mpr hdist.1
    have h2 := Int.ofNat_le.mpr hdist.2
    have hcast : ((rv + sv + 2147483648 * 2 - ru - su : Nat) : Int) =
        (rv : Int) + (sv : Int) - (ru : Int) - (su : Int) + 4294967296 := by omega
    rw [Int.natCast_emod, hcast] at h1 h2
    exact ⟨h1, h2⟩
  have ⟨hx_lo, hx_hi⟩ := hmod_elim ((rv : Int) + (sv : Int) - (ru : Int) - (su : Int))
    (by omega) (by omega) hdist_i.1 hdist_i.2
  have hdelta_eq : (rv' - ru' + d17_off - 33685504) =
      ((rv : Int) + (sv : Int) - (ru : Int) - (su : Int)) - 33685504 - ((lov : Int) - (lou : Int)) := by
    rw [hrv_lin, hru_lin, ← hsvu]; omega
  change rv' - ru' + d17_off - 33685504 < -425 ∨ rv' - ru' + d17_off - 33685504 > 425 at hbad
  rw [hdelta_eq] at hbad
  have hl_lo : (-255 : Int) ≤ (lov : Int) - (lou : Int) := by omega
  have hl_hi : (lov : Int) - (lou : Int) ≤ (255 : Int) := by omega
  rcases hbad with hb | hb <;> omega

/-- Theorem 10 (Universal `∀` over all `2^192` states for `S3_RK`!):
    On `Z_NEW = 0x02020000` with `xE17 = 0x01084801`, `dA14 = 0x82020000` (`S3_RK`),
    and `dE14 ∈ {-1, 0, 1}`, Step 18 **unconditionally forces** `popcnt32 (xE15 ||| xE16) ≥ 5`
    (hence `hw(xE15) ≤ 1 → hw(xE16) ≥ 4`). -/
theorem znew_s3rk_01084801_da14_8202_forces_hw_xe15_or_xe16_ge5
    (e17L e17R e16L e16R e15L e15R dE14 : W32)
    (hx17 : e17L ^^^ e17R = 0x01084801#32)
    (hdE14 : dE14 = 0xffffffff#32 ∨ dE14 = 0#32 ∨ dE14 = 1#32)
    (h18 : 0x82020000#32 + dE14 + (S1 e17R - S1 e17L) +
           (ch32 e17R e16R e15R - ch32 e17L e16L e15L) = 0#32) :
    popcnt32 ((e15L ^^^ e15R) ||| (e16L ^^^ e16R)) ≥ 5 := by
  let xm := (e15L ^^^ e15R) ||| (e16L ^^^ e16R)
  have hlo8 : popRange (xm &&& ~~~0x01084801#32) 0 8 ≥ 3 :=
    znew_01084801_lo8_ge3 e17L e17R e16L e16R e15L e15R 0x82020000#32 dE14 hx17 (by decide) hdE14 h18
  have hlo_xm : popRange xm 0 8 ≥ 3 :=
    Nat.le_trans hlo8 (popRange_mono _ _ 0 8 (fun i _ _ hb => (Bool.and_eq_true _ _ |>.mp (by simpa [BitVec.getLsbD_and] using hb)).1))
  let u := ch32 e17R e16R e15R &&& ~~~ch32 e17L e16L e15L
  let v := ch32 e17L e16L e15L &&& ~~~ch32 e17R e16R e15R
  have ⟨hch_eq, hdisj, hsub⟩ := ch32_diff_subset_xors e17L e17R e16L e16R e15L e15R
  have hhi_ge2 : popRange xm 8 24 ≥ 2 :=
    Classical.byContradiction fun hlt => by
    have hle1 : popRange xm 8 24 ≤ 1 := by omega
    have ⟨k, ⟨hk8, hk32⟩, hkx⟩ := popRange_8_24_le1_bound xm hle1
    let m0 : W32 := 0x010848ff#32
    let bk : W32 := 1#32 <<< k
    have hsup_uv : ∀ x : W32, (∀ i, i < 32 → x.getLsbD i = true → (u ||| v).getLsbD i = true) →
        ∀ i, i < 32 → x.getLsbD i = true → (m0 ||| bk).getLsbD i = true := by
      intro x hx i hi hxi
      by_cases h8 : i < 8
      · have h : ∀ j : Fin 8, m0.getLsbD j.val = true := by decide
        have hi8 := h ⟨i, h8⟩
        simp [BitVec.getLsbD_or, hi8]
      · have hor := hsub i hi (hx i hi hxi)
        rw [hx17] at hor
        simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hor ⊢
        rcases hor with (h1 | h2) | h3
        · left
          have h17_hi : (0x01084801#32 : W32).getLsbD i = m0.getLsbD i := by
            have : ∀ j : Fin 32, 8 ≤ j.val → (0x01084801#32 : W32).getLsbD j.val = m0.getLsbD j.val := by decide
            exact this ⟨i, hi⟩ (Nat.le_of_not_lt h8)
          rw [← h17_hi]; exact h1
        · right
          have heq := hkx i (Nat.le_of_not_lt h8) hi (by rw [BitVec.getLsbD_or, h2]; simp)
          simp only [bk, bv_one_shl_getLsbD k i hi, decide_eq_true_eq]
          exact heq
        · right
          have heq := hkx i (Nat.le_of_not_lt h8) hi (by rw [BitVec.getLsbD_or, h3]; rfl)
          simp only [bk, bv_one_shl_getLsbD k i hi, decide_eq_true_eq]
          exact heq
    have ⟨ru, su, hru, hsu, hu_eq, huk, hru_def⟩ := s3rk_split_x k hk32 u (hsup_uv u (fun i _ hb => by rw [BitVec.getLsbD_or, hb]; rfl))
    have ⟨rv, sv, hrv, hsv, hv_eq, hvk, hrv_def⟩ := s3rk_split_x k hk32 v (hsup_uv v (fun i _ hb => by rw [BitVec.getLsbD_or, hb]; simp))
    have hnot_both : ¬(su = 2 ^ k ∧ sv = 2 ^ k) := by
      rintro ⟨h1, h2⟩
      have bu := huk h1; have bv := hvk h2
      have hp := congrArg (fun x : W32 => x.getLsbD k) hdisj
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, bu, bv] at hp; cases hp
    have ⟨hs1_eq, hs1_val⟩ := S1_xor_01084801_sub e17L e17R hx17
    rw [hch_eq, hs1_eq, hs1_val] at h18
    have h31 : (if (S1 e17L).getLsbD 31 = true then (0x80000000#32 : W32) else 0x80000000#32) = 0x80000000#32 := by
      cases (S1 e17L).getLsbD 31 <;> rfl
    have ⟨h_lhs_lo, h_lhs_hi⟩ := ds1_sum_mod31_bounds 0x82020000#32 33685504 (by decide) (by omega) (by omega)
      ((S1 e17L).getLsbD 7) ((S1 e17L).getLsbD 5) ((S1 e17L).getLsbD 3) ((S1 e17L).getLsbD 0) dE14 hdE14
    have hsu_le : su ≤ 2147483648 := by
      rcases hsu with rfl | rfl
      · omega
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ hk32)
    have hsv_le : sv ≤ 2147483648 := by
      rcases hsv with rfl | rfl
      · omega
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ hk32)
    have hdist_base : (33685334 ≤ (rv + sv + 2147483648 * 2 - ru - su) % 2147483648 ∧
                       (rv + sv + 2147483648 * 2 - ru - su) % 2147483648 ≤ 33685674) := by
      have hsub_nat := congrArg (fun x : W32 => x.toNat % 2147483648) h18
      rw [h31, add_mod31, sub_mod31, BitVec.toNat_zero, hu_eq, hv_eq] at hsub_nat
      clear h18 hch_eq hs1_eq hs1_val hsub hdisj hsup_uv h31 hlo_xm hlo8
      have hru_le : ru ≤ 17320191 := hru
      have hrv_le : rv ≤ 17320191 := hrv
      omega
    have h_diff_cases : k = 24 ∨ k = 25 :=
      Classical.byContradiction fun hnot => by
      clear h18 hch_eq hs1_eq hs1_val hsub hdisj hsup_uv h31 hlo_xm hlo8
      have hcase : k ≤ 23 ∨ (26 ≤ k ∧ k ≤ 30) ∨ k = 31 := by omega
      rcases hcase with hle23 | ⟨hge26, hle30⟩ | rfl
      · have hpk : 2 ^ k ≤ 8388608 := Nat.pow_le_pow_right (by omega) hle23
        rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl <;> omega
      · have hpk_lo : 67108864 ≤ 2 ^ k := by
          change 2 ^ 26 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by omega) hge26
        have hpk_hi : 2 ^ k ≤ 1073741824 := by
          change 2 ^ k ≤ 2 ^ 30; exact Nat.pow_le_pow_right (by omega) hle30
        rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl <;> omega
      · rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl <;> omega
    have hu_mask0 : (u &&& m0) &&& ~~~0x010848ff#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [m0, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases u.getLsbD i <;> cases (0x010848ff#32 : W32).getLsbD i <;> rfl
    have hv_mask0 : (v &&& m0) &&& ~~~0x010848ff#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [m0, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases v.getLsbD i <;> cases (0x010848ff#32 : W32).getLsbD i <;> rfl
    have ⟨u24, u19, u14, u11, lou, hlou, hru_eq⟩ := s3rk_split_e17 (u &&& m0) hu_mask0
    have ⟨v24, v19, v14, v11, lov, hlov, hrv_eq⟩ := s3rk_split_e17 (v &&& m0) hv_mask0
    have hru_eq' := hru_def.trans hru_eq
    have hrv_eq' := hrv_def.trans hrv_eq
    rcases h_diff_cases with rfl | rfl
    · rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl
      · exact s3rk_k24_25_contra v24 v19 v14 v11 u24 u19 u14 u11 ru rv 0 0 lou lov 0 hlou hlov hru hrv hsu_le hsv_le hru_eq' hrv_eq' (Or.inl rfl) rfl hdist_base
      · exact s3rk_k24_25_contra v24 v19 v14 v11 u24 u19 u14 u11 ru rv 0 (2^24) lou lov 16777216 hlou hlov hru hrv hsu_le hsv_le hru_eq' hrv_eq' (Or.inr (Or.inl rfl)) rfl hdist_base
      · exact s3rk_k24_25_contra v24 v19 v14 v11 u24 u19 u14 u11 ru rv (2^24) 0 lou lov (-16777216) hlou hlov hru hrv hsu_le hsv_le hru_eq' hrv_eq' (Or.inr (Or.inr (Or.inl rfl))) rfl hdist_base
      · exact absurd ⟨rfl, rfl⟩ hnot_both
    · rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl
      · exact s3rk_k24_25_contra v24 v19 v14 v11 u24 u19 u14 u11 ru rv 0 0 lou lov 0 hlou hlov hru hrv hsu_le hsv_le hru_eq' hrv_eq' (Or.inl rfl) rfl hdist_base
      · exact s3rk_k24_25_contra v24 v19 v14 v11 u24 u19 u14 u11 ru rv 0 (2^25) lou lov 33554432 hlou hlov hru hrv hsu_le hsv_le hru_eq' hrv_eq' (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl hdist_base
      · exact s3rk_k24_25_contra v24 v19 v14 v11 u24 u19 u14 u11 ru rv (2^25) 0 lou lov (-33554432) hlou hlov hru hrv hsu_le hsv_le hru_eq' hrv_eq' (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) rfl hdist_base
      · exact absurd ⟨rfl, rfl⟩ hnot_both
  rw [popcnt32_split8 xm]; omega

/-- Theorem 11: Constructive pure-kernel witnesses for the `E202`-style `hw(xE16) ≥ 3` unlock
    on `Z_NEW = 0x02020000` (`xE17 = 0x01084801, dA14 = 0x82000000`):
    - `G3`: `dE14 = 0`, `hw(xE15) = 1`, `hw(xE16) = 4`
    - `G6`: `dE14 = 1`, `hw(xE15) = 1`, `hw(xE16) = 6`
    Both discovered by CaDiCaL immediately once `hw(xE16) ≥ 3` is unlocked! -/
theorem znew_01084801_hw16ge3_unlock_g3_g6_witnesses :
    -- G3 (dE14 = 0, hw(xE15) = 1, hw(xE16) = 4)
    ((0xd6f57af4#32 ^^^ 0xd7fd32f5#32 = 0x01084801#32) ∧
     popcnt32 (0xb3a00351#32 ^^^ 0xb1a04301#32) = 4 ∧
     popcnt32 (0x09028008#32 ^^^ 0x09028000#32) = 1 ∧
     (0x82000000#32 + 0#32 + (S1 0xd7fd32f5#32 - S1 0xd6f57af4#32) +
      (ch32 0xd7fd32f5#32 0xb1a04301#32 0x09028000#32 -
       ch32 0xd6f57af4#32 0xb3a00351#32 0x09028008#32) = 0#32)) ∧
    -- G6 (dE14 = 1, hw(xE15) = 1, hw(xE16) = 6)
    ((0xce67fbf2#32 ^^^ 0xcf6fb3f3#32 = 0x01084801#32) ∧
     popcnt32 (0x254e37f3#32 ^^^ 0x234e3787#32) = 6 ∧
     popcnt32 (0x11980001#32 ^^^ 0x11980009#32) = 1 ∧
     (0x82000000#32 + 1#32 + (S1 0xcf6fb3f3#32 - S1 0xce67fbf2#32) +
      (ch32 0xcf6fb3f3#32 0x234e3787#32 0x11980009#32 -
       ch32 0xce67fbf2#32 0x254e37f3#32 0x11980001#32) = 0#32)) := by
  decide

/-- Theorem 12: Constructive escape of the `hw(xE16) ≥ 3` wall via `C1_RK` (`xE17 = 0x010e4801`):
    Witness `G11` achieves `dA14 = 0x82000000`, `dE14 = 1`, `hw(xE15) = 1`, AND `hw(xE16) = 1`! -/
theorem znew_c1rk_010e4801_hw16_1_hw15_1_escape_witness :
    (0x82558f5f#32 ^^^ 0x835bc75e#32 = 0x010e4801#32) ∧
    popcnt32 (0x81414257#32 ^^^ 0x8141425f#32) = 1 ∧
    popcnt32 (0x38804881#32 ^^^ 0x388048a1#32) = 1 ∧
    (0x82000000#32 + 1#32 + (S1 0x835bc75e#32 - S1 0x82558f5f#32) +
     (ch32 0x835bc75e#32 0x8141425f#32 0x388048a1#32 -
      ch32 0x82558f5f#32 0x81414257#32 0x38804881#32) = 0#32) := by
  decide

#print axioms double_comm_ker_iff_four
#print axioms ker_comm_12_basis_and_sum_rel
#print axioms closure9_gf2_exact_null1_sum_b31
#print axioms null1_carried_closure9_d24_04008800_witness
#print axioms sum_d1002000_carried_closure9_d24_80ffff01_witness
#print axioms minModNaf32_le_pop_sum_clean
#print axioms null1_gf2_dW24_all1024_minModNaf_ge9
#print axioms sum_gf2_dW24_all8192_minModNaf_ge8
#print axioms znew_01084801_da14_82_forces_hw_xe15_or_xe16_ge4
#print axioms znew_01084801_da14_82_hw_xe15_le1_forces_hw_xe16_ge3
#print axioms znew_s3rk_01084801_da14_8202_forces_hw_xe15_or_xe16_ge5
#print axioms znew_01084801_hw16ge3_unlock_g3_g6_witnesses
#print axioms znew_c1rk_010e4801_hw16_1_hw15_1_escape_witness

end Null1AndZNewR39ClassificationProofs
