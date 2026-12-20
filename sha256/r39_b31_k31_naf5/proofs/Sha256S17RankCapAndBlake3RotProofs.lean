/-
Sha256S17RankCapAndBlake3RotProofs

Pure-kernel Lean 4 formalization of three crisp results from the SHA-256 R = 39 "LNS + rotation" lab (S3) and the
BLAKE3 "rotation / DeltaRel" lab (S1).  Standalone: no imports (core Lean only), a single namespace, no custom
assumptions.  Every public theorem is followed by a `#print axioms` request and depends only on the three standard
Lean axioms (propext, Classical.choice, Quot.sound).  Closed finite computations are discharged by `decide` and by
`decide +kernel` (kernel evaluation); there is no compiled-code evaluation and no SAT or bit-blasting back end.

  PART A.  SHA-256 9-word XOR schedule closure: the double-commutator kernel and b = 31 uniqueness.
    sigma0 = `s0`, sigma1 = `s1` (message-schedule small sigmas), `comm x = s0 (s1 x) ^ s1 (s0 x)`.
    The 9 active difference words dW8, dW9, dW10, dW11, dW12, dW16, dW17, dW24, dW26 (every other schedule word
    quiet) must close the XOR-level recurrence  d[t] = s1(d[t-2]) ^ d[t-7] ^ s0(d[t-15]) ^ d[t-16]  for t = 16..38.
    * `closure9_iff_param`: the closure system forces dW8 = dW10 = dW26 = dW17 = x, dW9 = dW16 = s0 x,
      dW12 = s1 x, dW11 = s1 (s0 x), dW24 = s0 (s0 x), together with comm x = 0 and comm (s0 x) = 0.
    * `double_commutator_kernel_iff`: {x | comm x = 0 and comm (s0 x) = 0} = {0, 0x51002000, 0x80000000, 0xd1002000}.
      Proved by an explicit left-inverse certificate on the 32 unit vectors plus XOR-linearity (no scan of 2^32).
    * `closure9_solutions_exactly_four`, `closure9_four_solutions_distinct`, `closure9_solution_space_dim_two`:
      the homogeneous 288-variable system (9 words of 32 bits) has exactly 4 = 2^2 solutions, a GF(2)-space of
      dimension 2; by rank-nullity the rank is 288 - 2 = 286 (that last step is recorded as the arithmetic fact
      `closure9_rank_286_of_nullity_2`; rank-nullity itself is not re-formalized).
    * `b31_unique_single_bit_closure`: the single bit 2^b is the dW17 of a closing 9-word schedule iff b = 31.
    * `closure9_weights_b31`: for dW17 = 0x80000000 the closing schedule is unique and the weights of
      (dW9, dW11, dW12, dW16, dW24) are (3, 9, 3, 3, 3).

  PART B.  Structural GF(2) fibre cap for the carry-free |S17*| count (linear-algebra core only).
    For a difference pattern (xE17, xE16, xE15, xA16, xA15), a W17 shift mask v is admissible when it lives on the
    safe bits (b < 31, b not in xE17, xA16[b] = xA15[b], xE16[b] = xE15[b]), satisfies the six schedule parity rows
    (a, b, 31) and the Sigma1(xE17) cancellation rows v[k+6] ^ v[k+11] ^ v[k+25] = 0 (k < 31 a set bit of Sigma1(xE17)).
    * S = 26 family (xE17 = 0x01053803): 16 safe bits, rank 15, admissible set exactly {0, 0x10008000}.
    * S = 16 basin (xE17 = 0x01083801): 18 safe bits, rank 11, dimension 7, exactly 128 admissible masks, with an
      explicit 7-vector basis and its linear independence.
    * S = 10 K31-NAF5 / CH18-V5 pattern (xE17 = 0x01084801): 18 safe bits, rank 8, dimension 10, exactly 1024
      admissible masks, with an explicit 10-vector basis and its linear independence.
    Cardinalities are stated as bijections with `Fin 2`, `Fin 128`, `Fin 1024`; the ranks as certificates
    (independent rows spanning all rows).  Scope: the module proves the linear-algebra statement about the row
    system.  The modelling step "carry-free admissible shift masks satisfy exactly these rows" is the lab's scanner
    derivation and is not re-derived from the SHA-256 round function here.

  PART C.  BLAKE3 r = 3 cyclic column-rotation schedule consistency.
    The message permutation is [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]; the rotation rho_k moves the
    column pair c to c + k (mod 4) in each half of the 16 message slots.  A support S of message words is
    rho_k-compatible when in rounds 0, 1, 2 the slot set of the rotated support equals the rotated slot set.
    * `compat_iff_pointwise`: compatibility is equivalent to a bitwise condition on S.
    * `compat_k1_iff`, `compat_k2_iff`, `compat_k3_iff`: over ALL 2^16 supports, the compatible ones are
      {empty, all 16 words} for k = 1 and k = 3, and {empty, {0,2,3,5,9,10,11,12}, {1,4,6,7,8,13,14,15}, all 16 words}
      for k = 2 (the two 8-word sets are the connected components of the consistency graph).  This is proved by
      spanning-tree certificates and bit-extensionality, with no enumeration of the 65,536 supports.
    * `blake3_no_sparse_col_rot_consistent_support`: the skeleton {2, 3, 11, 13} is not schedule-consistent under
      rho_1, rho_2, rho_3 (rounds 1 and 2 fail), and no support of weight 1..5 is compatible for k = 1, 2, 3.

Credits.  Dariia Porechna (@dariolina; valid Yukon submission ef0e26f8-c821-488c-9326-8eaf0b223028) for the SHA-256
Double-Claw / below-2^80 line of work; Devon Jonte; Li et al. (ePrint 2026/1120); Lamb (@lamb356); Cyberaxe
(@Jbenisek); @omergoldz (Omer Goldzweig) and Devon Jonte for the BLAKE3 skeleton {2, 3, 11, 13}.
-/
namespace Sha256S17RankCapAndBlake3Rot

-- ============================================================================
-- 0. Shared infrastructure: SHA-256 sigma functions, XOR-linearity, basis extension
-- ============================================================================

def s0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-- The commutator `[s0, s1]` of the two SHA-256 message-schedule sigma functions. -/
def comm (x : BitVec 32) : BitVec 32 :=
  s0 (s1 x) ^^^ s1 (s0 x)

/-- Capital Sigma1 of the SHA-256 round function. -/
def bigS1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- Hamming weight of a 32-bit word. -/
def popcnt32 (x : BitVec 32) : Nat :=
  (List.range 32).countP (fun i => x.getLsbD i)

private theorem bv_rot_xor {w : Nat} (x y : BitVec w) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv_shr_xor {w : Nat} (x y : BitVec w) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

theorem s0_zero : s0 0#32 = 0#32 := by decide
theorem s1_zero : s1 0#32 = 0#32 := by decide
theorem comm_zero : comm 0#32 = 0#32 := by decide

theorem s0_xor (x y : BitVec 32) : s0 (x ^^^ y) = s0 x ^^^ s0 y := by
  simp only [s0, bv_rot_xor, bv_shr_xor]; ac_rfl

theorem s1_xor (x y : BitVec 32) : s1 (x ^^^ y) = s1 x ^^^ s1 y := by
  simp only [s1, bv_rot_xor, bv_shr_xor]; ac_rfl

theorem comm_xor (x y : BitVec 32) : comm (x ^^^ y) = comm x ^^^ comm y := by
  simp only [comm, s0_xor, s1_xor]; ac_rfl

private theorem bv_one_shl_getLsbD {w : Nat} (k i : Nat) (hi : i < w) :
    (1#w <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

/-- Reconstruction of a word from its low `n` bits as an XOR of single-bit masks. -/
private def recon (x : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 => recon x n ^^^ (if x.getLsbD n then (1#32 <<< n) else 0#32)

private theorem recon_getLsbD (x : BitVec 32) :
    ∀ n i : Nat, i < 32 → (recon x n).getLsbD i = (if i < n then x.getLsbD i else false) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    simp [recon]
  | succ n ih =>
    intro i hi
    simp only [recon, BitVec.getLsbD_xor, ih i hi]
    by_cases hlt : i < n
    · have hne : i ≠ n := by omega
      have hlt' : i < n + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
      cases hxn : x.getLsbD n
      · simp
      · simp [bv_one_shl_getLsbD n i hi, hne]
    · by_cases heq : i = n
      · subst heq
        have h1 : ¬(i < i) := by omega
        have h2 : i < i + 1 := by omega
        simp only [h1, h2, ↓reduceIte, Bool.false_xor]
        cases hxi : x.getLsbD i
        · simp
        · simp [bv_one_shl_getLsbD i i hi]
      · have h1 : ¬(i < n + 1) := by omega
        simp only [hlt, h1, ↓reduceIte, Bool.false_xor]
        cases hxn : x.getLsbD n
        · simp
        · simp [bv_one_shl_getLsbD n i hi, heq]

private theorem recon_eq (x : BitVec 32) : recon x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [recon_getLsbD x 32 i hi]
  simp [hi]

/-- Basis-extension principle: two XOR-linear maps on `BitVec 32` that agree on the 32 unit vectors agree everywhere. -/
theorem lin_ext (f g : BitVec 32 → BitVec 32)
    (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hbasis : ∀ i : Fin 32, f (1#32 <<< i.val) = g (1#32 <<< i.val)) :
    ∀ x, f x = g x := by
  have hf0 : f 0#32 = 0#32 := by
    have h := hf 0#32 0#32
    simpa using h
  have hg0 : g 0#32 = 0#32 := by
    have h := hg 0#32 0#32
    simpa using h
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
  rw [← recon_eq x]
  exact hrec 32 (Nat.le_refl 32)

-- ----------------------------------------------------------------------------
-- Left-inverse certificates: sum_j f_j(v) q_j = v ^^^ P(v)  for all v
-- ----------------------------------------------------------------------------

/-- XOR of the vectors `q_j` of every functional `f_j` that fires on `v`. -/
def qsum : List ((BitVec 32 → Bool) × BitVec 32) → BitVec 32 → BitVec 32
  | [], _ => 0#32
  | p :: L, v => (if p.1 v then p.2 else 0#32) ^^^ qsum L v

/-- `lift fk v = XOR_l (v[f_l] ? k_l : 0)`: rebuild a kernel vector from its free coordinates. -/
def lift : List (Nat × BitVec 32) → BitVec 32 → BitVec 32
  | [], _ => 0#32
  | (f, k) :: t, v => (if v.getLsbD f then k else 0#32) ^^^ lift t v

private theorem if_xor_xor (b1 b2 : Bool) (q : BitVec 32) :
    (if (b1 ^^ b2) = true then q else 0#32) = (if b1 = true then q else 0#32) ^^^ (if b2 = true then q else 0#32) := by
  cases b1 <;> cases b2 <;> simp

theorem qsum_xor (L : List ((BitVec 32 → Bool) × BitVec 32))
    (hL : ∀ p ∈ L, ∀ a b, p.1 (a ^^^ b) = (p.1 a ^^ p.1 b)) (a b : BitVec 32) :
    qsum L (a ^^^ b) = qsum L a ^^^ qsum L b := by
  induction L with
  | nil => simp [qsum]
  | cons p L ih =>
    simp only [qsum]
    rw [ih (fun p' hp' => hL p' (by simp [hp'])), hL p (by simp) a b, if_xor_xor]
    ac_rfl

theorem qsum_zero_of_all_false (L : List ((BitVec 32 → Bool) × BitVec 32)) (v : BitVec 32)
    (hv : ∀ p ∈ L, p.1 v = false) : qsum L v = 0#32 := by
  induction L with
  | nil => simp [qsum]
  | cons p L ih =>
    simp only [qsum]
    rw [ih (fun p' hp' => hv p' (by simp [hp'])), hv p (by simp)]
    simp

theorem lift_xor (fk : List (Nat × BitVec 32)) (a b : BitVec 32) :
    lift fk (a ^^^ b) = lift fk a ^^^ lift fk b := by
  induction fk with
  | nil => simp [lift]
  | cons p t ih =>
    obtain ⟨f, k⟩ := p
    simp only [lift, ih, BitVec.getLsbD_xor, if_xor_xor]
    ac_rfl

/-- Generic kernel certificate: if the functionals `f_j` are XOR-linear and
`XOR_j f_j(e_i) q_j = e_i ^^^ lift fk e_i` on the 32 unit vectors, then every common zero `v` of all `f_j`
satisfies `v = lift fk v`. -/
theorem kernel_of_cert (L : List ((BitVec 32 → Bool) × BitVec 32)) (fk : List (Nat × BitVec 32))
    (hL : ∀ p ∈ L, ∀ a b, p.1 (a ^^^ b) = (p.1 a ^^ p.1 b))
    (hcheck : ∀ i : Fin 32, qsum L (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fk (1#32 <<< i.val))
    (v : BitVec 32) (hv : ∀ p ∈ L, p.1 v = false) : v = lift fk v := by
  have hall : ∀ x, qsum L x = x ^^^ lift fk x := by
    apply lin_ext (qsum L) (fun x => x ^^^ lift fk x)
    · exact qsum_xor L hL
    · intro a b
      simp only [lift_xor]
      ac_rfl
    · exact hcheck
  have h0 := hall v
  rw [qsum_zero_of_all_false L v hv] at h0
  have h2 : v ^^^ (v ^^^ lift fk v) = lift fk v := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [← h0, BitVec.xor_zero] at h2
  exact h2

-- Generated left-inverse certificate tables for Part A (checked by `decide` on the 32 unit vectors).

/-- Certificate vectors for the 32 bits of `comm x`. -/
def qA1 : Nat → BitVec 32
  | 15 => 0x00000001#32
  | 16 => 0x00000002#32
  | 17 => 0x00000004#32
  | 25 => 0x26cd1c58#32
  | 26 => 0x3f9a78b8#32
  | 27 => 0x2bf9ad20#32
  | 28 => 0x2ae6be28#32
  | 29 => 0x0ad8d830#32
  | 30 => 0x117cec38#32
  | 31 => 0x2dec7c18#32
  | _ => 0#32

/-- Certificate vectors for the 32 bits of `comm (s0 x)`. -/
def qA2 : Nat → BitVec 32
  | 11 => 0x3aa05400#32
  | 12 => 0x2540a800#32
  | 13 => 0x39813000#32
  | 15 => 0x24408808#32
  | 16 => 0x01212410#32
  | 17 => 0x21402820#32
  | 18 => 0x08010040#32
  | 19 => 0x1bdaf8b8#32
  | 20 => 0x32788d20#32
  | 21 => 0x303c4618#32
  | 22 => 0x22004000#32
  | 23 => 0x14008000#32
  | 24 => 0x28010000#32
  | 25 => 0x0bdaf830#32
  | 26 => 0x3078cc30#32
  | 27 => 0x343cc438#32
  | 28 => 0x146c4c18#32
  | 29 => 0x01002000#32
  | 30 => 0x20000000#32
  | 31 => 0x11002000#32
  | _ => 0#32

-- ============================================================================
-- PART A.  9-word XOR schedule closure, double-commutator kernel, b = 31 uniqueness
-- ============================================================================

/-- Functionals: the 32 bits of `comm x` and the 32 bits of `comm (s0 x)`, each with its certificate vector. -/
def certA : List ((BitVec 32 → Bool) × BitVec 32) :=
  (List.range 32).map (fun j => ((fun x => (comm x).getLsbD j), qA1 j)) ++
  (List.range 32).map (fun j => ((fun x => (comm (s0 x)).getLsbD j), qA2 j))

/-- The two free coordinates of the kernel (bits 31 and 30) with the kernel basis vectors. -/
def fkA : List (Nat × BitVec 32) := [(31, 0x80000000#32), (30, 0x51002000#32)]

theorem certA_linear : ∀ p ∈ certA, ∀ a b, p.1 (a ^^^ b) = (p.1 a ^^ p.1 b) := by
  intro p hp
  simp only [certA, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · intro a b
    simp [comm_xor, BitVec.getLsbD_xor]
  · intro a b
    simp [comm_xor, s0_xor, BitVec.getLsbD_xor]

/-- The certificate identity on the 32 unit vectors (a closed computation). -/
theorem certA_check :
    ∀ i : Fin 32, qsum certA (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fkA (1#32 <<< i.val) := by
  decide

/-- The reconstruction `lift fkA y` always lies in the span of the two free kernel vectors. -/
theorem lift_fkA_mem (y : BitVec 32) :
    lift fkA y = 0x00000000#32 ∨ lift fkA y = 0x51002000#32 ∨ lift fkA y = 0x80000000#32 ∨
      lift fkA y = 0xd1002000#32 := by
  simp only [fkA, lift]
  generalize y.getLsbD 31 = b1
  generalize y.getLsbD 30 = b2
  revert b1 b2
  decide

/-- Exact double-commutator kernel: `comm x = 0` and `comm (s0 x) = 0` hold exactly for four words. -/
theorem double_commutator_kernel_iff (x : BitVec 32) :
    (comm x = 0#32 ∧ comm (s0 x) = 0#32) ↔
      (x = 0x00000000#32 ∨ x = 0x51002000#32 ∨ x = 0x80000000#32 ∨ x = 0xd1002000#32) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hv : ∀ p ∈ certA, p.1 x = false := by
      intro p hp
      simp only [certA, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · simp [h1]
      · simp [h2]
    have hx := kernel_of_cert certA fkA certA_linear certA_check x hv
    rcases lift_fkA_mem x with h | h | h | h
    · exact Or.inl (hx.trans h)
    · exact Or.inr (Or.inl (hx.trans h))
    · exact Or.inr (Or.inr (Or.inl (hx.trans h)))
    · exact Or.inr (Or.inr (Or.inr (hx.trans h)))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Single bits in the commutator kernel are exactly bits 28..31. -/
theorem single_bits_in_commutator_kernel (b : Fin 32) :
    comm (1#32 <<< b.val) = 0#32 ↔ 28 ≤ b.val := by
  revert b; decide

/-- Bit 31 is the only single bit in the double-commutator kernel. -/
theorem single_bits_in_double_commutator_kernel (b : Fin 32) :
    (comm (1#32 <<< b.val) = 0#32 ∧ comm (s0 (1#32 <<< b.val)) = 0#32) ↔ b.val = 31 := by
  revert b; decide

/-- The XOR differences of the 9 active schedule words. -/
structure Act where
  d8 : BitVec 32
  d9 : BitVec 32
  d10 : BitVec 32
  d11 : BitVec 32
  d12 : BitVec 32
  d16 : BitVec 32
  d17 : BitVec 32
  d24 : BitVec 32
  d26 : BitVec 32
  deriving DecidableEq

/-- Schedule word `t` of an `Act`: the 9 active words, and 0 for every quiet word. -/
def Act.word (a : Act) : Nat → BitVec 32
  | 8 => a.d8
  | 9 => a.d9
  | 10 => a.d10
  | 11 => a.d11
  | 12 => a.d12
  | 16 => a.d16
  | 17 => a.d17
  | 24 => a.d24
  | 26 => a.d26
  | _ => 0#32

def Act.xor (a b : Act) : Act :=
  ⟨a.d8 ^^^ b.d8, a.d9 ^^^ b.d9, a.d10 ^^^ b.d10, a.d11 ^^^ b.d11, a.d12 ^^^ b.d12,
   a.d16 ^^^ b.d16, a.d17 ^^^ b.d17, a.d24 ^^^ b.d24, a.d26 ^^^ b.d26⟩

/-- The XOR-level schedule closes on the 9-word support: `d[t] = s1 d[t-2] ^ d[t-7] ^ s0 d[t-15] ^ d[t-16]`
for `t = 16..38`, with every non-active word equal to 0. -/
def Closure9 (a : Act) : Prop :=
  ∀ t : Nat, 16 ≤ t → t ≤ 38 →
    a.word t = s1 (a.word (t - 2)) ^^^ a.word (t - 7) ^^^ s0 (a.word (t - 15)) ^^^ a.word (t - 16)

/-- The only candidate solutions: everything is determined by `x = dW17`. -/
def ofX (x : BitVec 32) : Act :=
  ⟨x, s0 x, x, s1 (s0 x), s1 x, s0 x, x, s0 (s0 x), x⟩

theorem ofX_xor (x y : BitVec 32) : ofX (x ^^^ y) = (ofX x).xor (ofX y) := by
  simp only [ofX, Act.xor, s0_xor, s1_xor]

theorem ofX_injective {x y : BitVec 32} (h : ofX x = ofX y) : x = y := by
  have := congrArg Act.d17 h
  exact this

private theorem forall_lt23 (P : Nat → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14)
    (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21)
    (h22 : P 22) : ∀ i, i < 23 → P i := by
  intro i hi
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | 8, _ => exact h8
  | 9, _ => exact h9
  | 10, _ => exact h10
  | 11, _ => exact h11
  | 12, _ => exact h12
  | 13, _ => exact h13
  | 14, _ => exact h14
  | 15, _ => exact h15
  | 16, _ => exact h16
  | 17, _ => exact h17
  | 18, _ => exact h18
  | 19, _ => exact h19
  | 20, _ => exact h20
  | 21, _ => exact h21
  | 22, _ => exact h22
  | n + 23, h => exact absurd h (by omega)

private theorem forall_16_38 (P : Nat → Prop)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22)
    (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29)
    (h30 : P 30) (h31 : P 31) (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36)
    (h37 : P 37) (h38 : P 38) : ∀ t, 16 ≤ t → t ≤ 38 → P t := by
  intro t ht1 ht2
  have h := forall_lt23 (fun i => P (16 + i)) h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
    h31 h32 h33 h34 h35 h36 h37 h38 (t - 16) (by omega)
  have e : 16 + (t - 16) = t := by omega
  rw [e] at h
  exact h

/-- Every `ofX x` with `comm x = comm (s0 x) = 0` closes the 9-word XOR schedule. -/
theorem closure9_ofX (x : BitVec 32) (h1 : comm x = 0#32) (h2 : comm (s0 x) = 0#32) :
    Closure9 (ofX x) := by
  have h1' : s0 (s1 x) ^^^ s1 (s0 x) = 0#32 := h1
  have h2' : s0 (s1 (s0 x)) ^^^ s1 (s0 (s0 x)) = 0#32 := h2
  apply forall_16_38
  all_goals first
    | (show (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 0#32 ^^^ 0#32
       simp [s0_zero, s1_zero]
       done)
    | skip
  · show s0 x = s1 0#32 ^^^ s0 x ^^^ s0 0#32 ^^^ 0#32
    simp [s0_zero, s1_zero]
  · show x = s1 0#32 ^^^ x ^^^ s0 0#32 ^^^ 0#32
    simp [s0_zero, s1_zero]
  · show (0#32 : BitVec 32) = s1 (s0 x) ^^^ s1 (s0 x) ^^^ s0 0#32 ^^^ 0#32
    simp [s0_zero]
  · show (0#32 : BitVec 32) = s1 x ^^^ s1 x ^^^ s0 0#32 ^^^ 0#32
    simp [s0_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ s0 x ^^^ s0 x ^^^ 0#32
    simp [s1_zero]
  · show s0 (s0 x) = s1 0#32 ^^^ x ^^^ s0 (s0 x) ^^^ x
    grind [s1_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 x ^^^ s0 x
    simp [s1_zero]
  · show x = s1 (s0 (s0 x)) ^^^ 0#32 ^^^ s0 (s1 (s0 x)) ^^^ x
    grind
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 (s1 x) ^^^ s1 (s0 x)
    grind [s1_zero]
  · show (0#32 : BitVec 32) = s1 x ^^^ 0#32 ^^^ s0 0#32 ^^^ s1 x
    simp [s0_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ s0 (s0 x) ^^^ s0 (s0 x) ^^^ 0#32
    simp [s1_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 x ^^^ s0 x
    simp [s1_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ x ^^^ s0 0#32 ^^^ x
    simp [s1_zero, s0_zero]

private theorem bv_xor_eq_of_zero {a b : BitVec 32} (h : (0#32 : BitVec 32) = a ^^^ b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrArg (fun v : BitVec 32 => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi'
  revert hi'
  cases a.getLsbD i <;> cases b.getLsbD i <;> decide

private theorem bv_cancel3 {a x y : BitVec 32} (h : a = x ^^^ a ^^^ y) : y = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrArg (fun v : BitVec 32 => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor] at hi'
  revert hi'
  cases a.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> decide

private theorem bv_cancel4 {x p q : BitVec 32} (h : x = p ^^^ q ^^^ x) : q ^^^ p = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrArg (fun v : BitVec 32 => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor] at hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  revert hi'
  cases x.getLsbD i <;> cases p.getLsbD i <;> cases q.getLsbD i <;> decide

/-- The 9-word XOR closure system is equivalent to: all words are determined by `x = dW17`
(`dW8 = dW10 = dW26 = x`, `dW9 = dW16 = s0 x`, `dW12 = s1 x`, `dW11 = s1 (s0 x)`, `dW24 = s0 (s0 x)`) and
`comm x = 0`, `comm (s0 x) = 0`. -/
theorem closure9_iff_param (a : Act) :
    Closure9 a ↔ (a = ofX a.d17 ∧ comm a.d17 = 0#32 ∧ comm (s0 a.d17) = 0#32) := by
  constructor
  · intro h
    have e16 : a.d16 = s1 0#32 ^^^ a.d9 ^^^ s0 0#32 ^^^ 0#32 := h 16 (by omega) (by omega)
    have e17 : a.d17 = s1 0#32 ^^^ a.d10 ^^^ s0 0#32 ^^^ 0#32 := h 17 (by omega) (by omega)
    have e18 : (0#32 : BitVec 32) = s1 a.d16 ^^^ a.d11 ^^^ s0 0#32 ^^^ 0#32 := h 18 (by omega) (by omega)
    have e19 : (0#32 : BitVec 32) = s1 a.d17 ^^^ a.d12 ^^^ s0 0#32 ^^^ 0#32 := h 19 (by omega) (by omega)
    have e24 : a.d24 = s1 0#32 ^^^ a.d17 ^^^ s0 a.d9 ^^^ a.d8 := h 24 (by omega) (by omega)
    have e26 : a.d26 = s1 a.d24 ^^^ 0#32 ^^^ s0 a.d11 ^^^ a.d10 := h 26 (by omega) (by omega)
    have e27 : (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 a.d12 ^^^ a.d11 := h 27 (by omega) (by omega)
    have e31 : (0#32 : BitVec 32) = s1 0#32 ^^^ a.d24 ^^^ s0 a.d16 ^^^ 0#32 := h 31 (by omega) (by omega)
    have e32 : (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 a.d17 ^^^ a.d16 := h 32 (by omega) (by omega)
    have e33 : (0#32 : BitVec 32) = s1 0#32 ^^^ a.d26 ^^^ s0 0#32 ^^^ a.d17 := h 33 (by omega) (by omega)
    simp only [s0_zero, s1_zero, BitVec.xor_zero, BitVec.zero_xor] at e16 e17 e18 e19 e24 e26 e27 e31 e32 e33
    obtain ⟨d8, d9, d10, d11, d12, d16, d17, d24, d26⟩ := a
    simp only at e16 e17 e18 e19 e24 e26 e27 e31 e32 e33 ⊢
    have h10 : d10 = d17 := e17.symm
    have h26 : d26 = d17 := bv_xor_eq_of_zero e33
    have h12 : d12 = s1 d17 := (bv_xor_eq_of_zero e19).symm
    have h16 : d16 = s0 d17 := (bv_xor_eq_of_zero e32).symm
    have h9 : d9 = s0 d17 := e16.symm.trans h16
    have h11 : d11 = s1 (s0 d17) := by
      have h' := (bv_xor_eq_of_zero e18).symm
      rwa [h16] at h'
    have h24 : d24 = s0 (s0 d17) := by
      have h' := bv_xor_eq_of_zero e31
      rwa [h16] at h'
    have h8 : d8 = d17 := by
      rw [h24, h9] at e24
      exact bv_cancel3 e24
    refine ⟨?_, ?_, ?_⟩
    · show Act.mk d8 d9 d10 d11 d12 d16 d17 d24 d26 =
        Act.mk d17 (s0 d17) d17 (s1 (s0 d17)) (s1 d17) (s0 d17) d17 (s0 (s0 d17)) d17
      rw [h8, h9, h10, h11, h12, h16, h24, h26]
    · rw [h12, h11] at e27
      exact e27.symm
    · rw [h26, h24, h11, h10] at e26
      exact bv_cancel4 e26
  · rintro ⟨ha, h1, h2⟩
    rw [ha]
    exact closure9_ofX a.d17 h1 h2

/-- The kernel of the closure map, seen on `dW17`: exactly the four double-commutator-kernel words. -/
theorem closure9_kernel_on_dW17 (x : BitVec 32) :
    (∃ a : Act, Closure9 a ∧ a.d17 = x) ↔
      (x = 0x00000000#32 ∨ x = 0x51002000#32 ∨ x = 0x80000000#32 ∨ x = 0xd1002000#32) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨_, h1, h2⟩ := (closure9_iff_param a).1 ha
    exact (double_commutator_kernel_iff a.d17).1 ⟨h1, h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := (double_commutator_kernel_iff x).2 h
    exact ⟨ofX x, closure9_ofX x h1 h2, rfl⟩

/-- The full homogeneous 288-variable closure system has exactly four solutions. -/
theorem closure9_solutions_exactly_four (a : Act) :
    Closure9 a ↔
      (a = ofX 0x00000000#32 ∨ a = ofX 0x51002000#32 ∨ a = ofX 0x80000000#32 ∨ a = ofX 0xd1002000#32) := by
  constructor
  · intro h
    obtain ⟨ha, h1, h2⟩ := (closure9_iff_param a).1 h
    have hk := (double_commutator_kernel_iff a.d17).1 ⟨h1, h2⟩
    rcases hk with hk | hk | hk | hk
    · exact Or.inl (by rw [ha, hk])
    · exact Or.inr (Or.inl (by rw [ha, hk]))
    · exact Or.inr (Or.inr (Or.inl (by rw [ha, hk])))
    · exact Or.inr (Or.inr (Or.inr (by rw [ha, hk])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact closure9_ofX _ (by decide) (by decide)
    · exact closure9_ofX _ (by decide) (by decide)
    · exact closure9_ofX _ (by decide) (by decide)
    · exact closure9_ofX _ (by decide) (by decide)

/-- The four solutions are pairwise distinct (cardinality exactly 4 = 2^2). -/
theorem closure9_four_solutions_distinct :
    ofX 0x00000000#32 ≠ ofX 0x51002000#32 ∧ ofX 0x00000000#32 ≠ ofX 0x80000000#32 ∧
    ofX 0x00000000#32 ≠ ofX 0xd1002000#32 ∧ ofX 0x51002000#32 ≠ ofX 0x80000000#32 ∧
    ofX 0x51002000#32 ≠ ofX 0xd1002000#32 ∧ ofX 0x80000000#32 ≠ ofX 0xd1002000#32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- GF(2)-dimension exactly 2: the solution space is `{0, e1, e2, e1 + e2}` for two distinct nonzero solutions. -/
theorem closure9_solution_space_dim_two :
    ∃ e1 e2 : Act, Closure9 e1 ∧ Closure9 e2 ∧ e1 ≠ ofX 0#32 ∧ e2 ≠ ofX 0#32 ∧ e1 ≠ e2 ∧
      ∀ a : Act, Closure9 a ↔ (a = ofX 0#32 ∨ a = e1 ∨ a = e2 ∨ a = e1.xor e2) := by
  refine ⟨ofX 0x80000000#32, ofX 0x51002000#32, closure9_ofX _ (by decide) (by decide),
    closure9_ofX _ (by decide) (by decide), by decide, by decide, by decide, ?_⟩
  intro a
  have hx : (ofX 0x80000000#32).xor (ofX 0x51002000#32) = ofX 0xd1002000#32 := by
    rw [← ofX_xor]; decide
  rw [hx, closure9_solutions_exactly_four a]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- Rank-nullity bookkeeping for the 288-variable (9 words of 32 bits) homogeneous system: nullity 2 gives rank 286. -/
theorem closure9_rank_286_of_nullity_2 : 9 * 32 - 2 = 286 := by decide

/-- b = 31 uniqueness: the single bit `2^b` is the `dW17` of a closing 9-word XOR schedule iff `b = 31`. -/
theorem b31_unique_single_bit_closure (b : Fin 32) :
    (∃ a : Act, Closure9 a ∧ a.d17 = 1#32 <<< b.val) ↔ b.val = 31 := by
  rw [closure9_kernel_on_dW17]
  revert b
  decide

/-- For `dW17 = 0x80000000` the closing schedule is unique and has weights `(3, 9, 3, 3, 3)` on
`(dW9, dW11, dW12, dW16, dW24)`. -/
theorem closure9_weights_b31 (a : Act) (ha : Closure9 a) (h17 : a.d17 = 0x80000000#32) :
    a = ofX 0x80000000#32 ∧
    popcnt32 a.d9 = 3 ∧ popcnt32 a.d11 = 9 ∧ popcnt32 a.d12 = 3 ∧ popcnt32 a.d16 = 3 ∧ popcnt32 a.d24 = 3 := by
  obtain ⟨hp, _, _⟩ := (closure9_iff_param a).1 ha
  rw [h17] at hp
  subst hp
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The explicit b = 31 closing schedule. -/
theorem closure9_b31_values :
    Closure9 (ofX 0x80000000#32) ∧
    (ofX 0x80000000#32).d8 = 0x80000000#32 ∧ (ofX 0x80000000#32).d9 = 0x11002000#32 ∧
    (ofX 0x80000000#32).d10 = 0x80000000#32 ∧ (ofX 0x80000000#32).d11 = 0x14044aa8#32 ∧
    (ofX 0x80000000#32).d12 = 0x00205000#32 ∧ (ofX 0x80000000#32).d16 = 0x11002000#32 ∧
    (ofX 0x80000000#32).d17 = 0x80000000#32 ∧ (ofX 0x80000000#32).d24 = 0x0a020000#32 ∧
    (ofX 0x80000000#32).d26 = 0x80000000#32 := by
  refine ⟨closure9_ofX _ (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- Generated certificates for Part B (checked by `decide`).

/-- Left-inverse certificate for pattern S26: (row, q-vector) aligned with `sysRows`. -/
def certS26 : List (List Nat × BitVec 32) :=
  [([0], 0x00000001#32),
   ([1], 0x00000002#32),
   ([6], 0x00000040#32),
   ([9], 0x00000200#32),
   ([11], 0x00000800#32),
   ([12], 0x00001000#32),
   ([13], 0x00002000#32),
   ([16], 0x00010000#32),
   ([17], 0x00020000#32),
   ([18], 0x00040000#32),
   ([19], 0x00080000#32),
   ([24], 0x01000000#32),
   ([25], 0x02000000#32),
   ([27], 0x08000000#32),
   ([29], 0x20000000#32),
   ([31], 0x80000000#32),
   ([20], 0x00000000#32),
   ([10], 0x00000400#32),
   ([3, 14], 0x00200008#32),
   ([22], 0x00400000#32),
   ([], 0x00000000#32),
   ([8], 0x00000000#32),
   ([], 0x00000000#32),
   ([7, 26], 0x00000080#32),
   ([8], 0x00000100#32),
   ([], 0x00000000#32),
   ([], 0x00000000#32),
   ([14], 0x00000000#32),
   ([21, 3], 0x00200000#32),
   ([23, 5], 0x00800000#32),
   ([], 0x00000000#32),
   ([30], 0x40000000#32),
   ([26], 0x04000080#32),
   ([14], 0x00204008#32),
   ([28, 15], 0x10000000#32),
   ([2], 0x00000004#32),
   ([4], 0x00000010#32),
   ([5], 0x00800020#32),
   ([20], 0x00100000#32)]

/-- Free coordinates and explicit kernel basis for pattern S26 (dim 1). -/
def fkS26 : List (Nat × BitVec 32) :=
  [(15, 0x10008000#32)]

/-- Independent rows spanning the row space of pattern S26 (rank 15). -/
def baseS26 : List (BitVec 32) :=
  [0x00100000#32, 0x00000400#32, 0x00004008#32, 0x00400000#32, 0x00000100#32, 0x04000080#32, 0x00004000#32, 0x00200008#32, 0x00800020#32, 0x40000000#32, 0x04000000#32, 0x10008000#32, 0x00000004#32, 0x00000010#32, 0x00000020#32]

/-- Coefficient witnesses: row j equals the XOR of the base rows selected by bits of `witS26[j]`. -/
def witS26 : List Nat := [1, 2, 4, 8, 0, 16, 0, 32, 16, 0, 0, 64, 128, 256, 0, 512, 1024, 64, 2048, 4096, 8192, 16384, 1]

/-- Triangular dual functionals: `fsS26[i]` is 1 on base row `i` and 0 on every later base row. -/
def fsS26 : List (List Nat) :=
  [[20], [10], [3, 21], [22], [8], [7], [14], [21], [23], [30], [26], [28], [2], [4], [5]]

/-- Left-inverse certificate for pattern S16: (row, q-vector) aligned with `sysRows`. -/
def certS16 : List (List Nat × BitVec 32) :=
  [([0], 0x00000001#32),
   ([6], 0x00000040#32),
   ([9], 0x00000200#32),
   ([11], 0x00000800#32),
   ([12], 0x00001000#32),
   ([13], 0x00002000#32),
   ([17], 0x00020000#32),
   ([18], 0x00040000#32),
   ([19], 0x00080000#32),
   ([24], 0x01000000#32),
   ([25], 0x02000000#32),
   ([27], 0x08000000#32),
   ([29], 0x20000000#32),
   ([31], 0x80000000#32),
   ([16, 20], 0x00100000#32),
   ([10], 0x00000400#32),
   ([3, 14], 0x00000008#32),
   ([22], 0x00400000#32),
   ([1], 0x00000000#32),
   ([8], 0x00000000#32),
   ([], 0x00000000#32),
   ([7, 26], 0x00000080#32),
   ([8], 0x00000100#32),
   ([16, 30], 0x00110000#32),
   ([], 0x00000000#32),
   ([14, 1], 0x00000002#32),
   ([30], 0x40110000#32),
   ([26], 0x04000080#32),
   ([14], 0x0000400a#32)]

/-- Free coordinates and explicit kernel basis for pattern S16 (dim 7). -/
def fkS16 : List (Nat × BitVec 32) :=
  [(2, 0x00000004#32),
   (4, 0x00000010#32),
   (5, 0x00000020#32),
   (15, 0x00008000#32),
   (21, 0x00200000#32),
   (23, 0x00800000#32),
   (28, 0x10000000#32)]

/-- Independent rows spanning the row space of pattern S16 (rank 11). -/
def baseS16 : List (BitVec 32) :=
  [0x00110000#32, 0x00000400#32, 0x00004008#32, 0x00400000#32, 0x00000002#32, 0x00000100#32, 0x04000080#32, 0x40010000#32, 0x00004002#32, 0x40000000#32, 0x04000000#32]

/-- Coefficient witnesses: row j equals the XOR of the base rows selected by bits of `witS16[j]`. -/
def witS16 : List Nat := [1, 2, 4, 8, 16, 32, 0, 64, 32, 128, 0, 256, 512, 1024, 272]

/-- Triangular dual functionals: `fsS16[i]` is 1 on base row `i` and 0 on every later base row. -/
def fsS16 : List (List Nat) :=
  [[20], [10], [3], [22], [1, 14], [8], [7], [16], [14], [30], [26]]

/-- Left-inverse certificate for pattern S10: (row, q-vector) aligned with `sysRows`. -/
def certS10 : List (List Nat × BitVec 32) :=
  [([0], 0x00000001#32),
   ([6], 0x00000040#32),
   ([9], 0x00000200#32),
   ([11], 0x00000800#32),
   ([13], 0x00002000#32),
   ([14], 0x00004000#32),
   ([17], 0x00020000#32),
   ([18], 0x00040000#32),
   ([19], 0x00080000#32),
   ([24], 0x01000000#32),
   ([25], 0x02000000#32),
   ([26], 0x04000000#32),
   ([29], 0x20000000#32),
   ([31], 0x80000000#32),
   ([16, 20], 0x00100000#32),
   ([10, 27], 0x08000000#32),
   ([3], 0x00000008#32),
   ([22], 0x00400000#32),
   ([1], 0x00000002#32),
   ([8], 0x00000100#32),
   ([], 0x00000000#32),
   ([28], 0x10000000#32),
   ([16, 30], 0x40000000#32),
   ([], 0x00000000#32)]

/-- Free coordinates and explicit kernel basis for pattern S10 (dim 10). -/
def fkS10 : List (Nat × BitVec 32) :=
  [(2, 0x00000004#32),
   (4, 0x00000010#32),
   (5, 0x00000020#32),
   (7, 0x00000080#32),
   (10, 0x08000400#32),
   (12, 0x00001000#32),
   (15, 0x00008000#32),
   (16, 0x40110000#32),
   (21, 0x00200000#32),
   (23, 0x00800000#32)]

/-- Independent rows spanning the row space of pattern S10 (rank 8). -/
def baseS10 : List (BitVec 32) :=
  [0x00110000#32, 0x08000400#32, 0x00000008#32, 0x00400000#32, 0x00000002#32, 0x00000100#32, 0x10000000#32, 0x40010000#32]

/-- Coefficient witnesses: row j equals the XOR of the base rows selected by bits of `witS10[j]`. -/
def witS10 : List Nat := [1, 2, 4, 8, 16, 32, 0, 64, 128, 0]

/-- Triangular dual functionals: `fsS10[i]` is 1 on base row `i` and 0 on every later base row. -/
def fsS10 : List (List Nat) :=
  [[20], [27], [3], [22], [1], [8], [28], [30]]

-- ============================================================================
-- PART B.  Structural GF(2) fibre cap for the carry-free S17* count (linear-algebra core)
-- ============================================================================

/-- A boundary difference pattern `(xE17, xE16, xE15, xA16, xA15)`. -/
structure Pat where
  xE17 : BitVec 32
  xE16 : BitVec 32
  xE15 : BitVec 32
  xA16 : BitVec 32
  xA15 : BitVec 32

/-- Safe bits of a pattern: `b < 31`, `b` not in `xE17`, `xA16[b] = xA15[b]` and `xE16[b] = xE15[b]`. -/
def safeBit (p : Pat) (b : Nat) : Bool :=
  decide (b < 31) && !p.xE17.getLsbD b && (p.xA16.getLsbD b == p.xA15.getLsbD b) &&
    (p.xE16.getLsbD b == p.xE15.getLsbD b)

def safeBits (p : Pat) : List Nat := (List.range 32).filter (safeBit p)

def unsafeBits (p : Pat) : List Nat := (List.range 32).filter (fun b => !safeBit p b)

/-- The six W17-schedule parity rows `(a, b, 31)`. -/
def schedEq : List (List Nat) :=
  [[16, 20, 31], [10, 27, 31], [3, 14, 31], [22, 29, 31], [1, 24, 31], [6, 8, 31]]

/-- Row `v[k+6] ^ v[k+11] ^ v[k+25] = 0` (indices mod 32) coming from bit `k` of `Sigma1(xE17)`. -/
def sigRow (k : Nat) : List Nat := [(k + 6) % 32, (k + 11) % 32, (k + 25) % 32]

/-- The bits `k < 31` set in `Sigma1(xE17)`. -/
def sigBits (p : Pat) : List Nat := (List.range 31).filter (fun k => (bigS1 p.xE17).getLsbD k)

/-- Schedule and Sigma1 rows, restricted to the safe bits. -/
def rowsOf (p : Pat) : List (List Nat) :=
  (schedEq ++ (sigBits p).map sigRow).map (fun r => r.filter (safeBit p))

/-- Support rows: `v[b] = 0` for every non-safe bit `b`. -/
def supportRows (p : Pat) : List (List Nat) := (unsafeBits p).map (fun b => [b])

def sysRows (p : Pat) : List (List Nat) := supportRows p ++ rowsOf p

/-- Parity of the bits of `v` listed in a row. -/
def rowPar : List Nat → BitVec 32 → Bool
  | [], _ => false
  | b :: t, v => v.getLsbD b ^^ rowPar t v

/-- `v` is an admissible W17 shift mask of the pattern: it satisfies every row of the linear system. -/
def Adm (p : Pat) (v : BitVec 32) : Prop := ∀ r ∈ sysRows p, rowPar r v = false

instance (p : Pat) (v : BitVec 32) : Decidable (Adm p v) :=
  inferInstanceAs (Decidable (∀ r ∈ sysRows p, rowPar r v = false))

theorem rowPar_xor (r : List Nat) (a b : BitVec 32) : rowPar r (a ^^^ b) = (rowPar r a ^^ rowPar r b) := by
  induction r with
  | nil => rfl
  | cons x t ih =>
    simp only [rowPar, BitVec.getLsbD_xor, ih]
    cases a.getLsbD x <;> cases b.getLsbD x <;> cases rowPar t a <;> cases rowPar t b <;> decide

theorem rowPar_zero (r : List Nat) : rowPar r 0#32 = false := by
  induction r with
  | nil => rfl
  | cons x t ih => simp [rowPar, ih]

theorem adm_zero (p : Pat) : Adm p 0#32 := fun r _ => rowPar_zero r

theorem adm_xor {p : Pat} {a b : BitVec 32} (ha : Adm p a) (hb : Adm p b) : Adm p (a ^^^ b) := by
  intro r hr
  simp [rowPar_xor, ha r hr, hb r hr]

/-- The certificate list of a pattern as functionals `rowPar r` paired with their q-vectors. -/
def certL (cert : List (List Nat × BitVec 32)) : List ((BitVec 32 → Bool) × BitVec 32) :=
  cert.map (fun rq => (rowPar rq.1, rq.2))

/-- Certificate principle for patterns: every admissible `v` equals `lift fk v`. -/
theorem adm_eq_lift (p : Pat) (cert : List (List Nat × BitVec 32)) (fk : List (Nat × BitVec 32))
    (hrows : cert.map Prod.fst = sysRows p)
    (hcheck : ∀ i : Fin 32, qsum (certL cert) (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fk (1#32 <<< i.val))
    (v : BitVec 32) (hv : Adm p v) : v = lift fk v := by
  have hL : ∀ q ∈ certL cert, ∀ a b, q.1 (a ^^^ b) = (q.1 a ^^ q.1 b) := by
    intro q hq a b
    simp only [certL, List.mem_map] at hq
    obtain ⟨rq, _, rfl⟩ := hq
    exact rowPar_xor rq.1 a b
  have hv' : ∀ q ∈ certL cert, q.1 v = false := by
    intro q hq
    simp only [certL, List.mem_map] at hq
    obtain ⟨rq, hrq, rfl⟩ := hq
    have hmem : rq.1 ∈ sysRows p := by
      rw [← hrows]
      exact List.mem_map.2 ⟨rq, hrq, rfl⟩
    exact hv rq.1 hmem
  exact kernel_of_cert (certL cert) fk hL hcheck v hv'

/-- Converse: if every kernel basis vector is admissible, so is every `lift fk v`. -/
theorem adm_lift (p : Pat) (fk : List (Nat × BitVec 32)) (hk : ∀ e ∈ fk, Adm p e.2) (v : BitVec 32) :
    Adm p (lift fk v) := by
  induction fk with
  | nil => exact adm_zero p
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [lift]
    apply adm_xor
    · split
      · exact hk (f, k) (by simp)
      · exact adm_zero p
    · exact ih (fun e he => hk e (by simp [he]))

/-- XOR of the basis vectors selected by the set bits of `c` (bit `l` of `c` selects the `l`-th basis vector). -/
def combAux : List (Nat × BitVec 32) → Nat → BitVec 32
  | [], _ => 0#32
  | (_, k) :: t, c => (if c % 2 = 1 then k else 0#32) ^^^ combAux t (c / 2)

/-- Free-coordinate pattern of `v`: bit `l` of the result is `v[f_l]`. -/
def coordsAux : List (Nat × BitVec 32) → BitVec 32 → Nat
  | [], _ => 0
  | (f, _) :: t, v => (if v.getLsbD f then 1 else 0) + 2 * coordsAux t v

private theorem lift_cons_step (b : Bool) (k : BitVec 32) (C : Nat) (X : BitVec 32) (T : Nat → BitVec 32)
    (hX : X = T C) :
    (if b = true then k else 0#32) ^^^ X =
      (if ((if b = true then 1 else 0) + 2 * C) % 2 = 1 then k else 0#32) ^^^
        T (((if b = true then 1 else 0) + 2 * C) / 2) := by
  cases b
  · have h1 : (0 + 2 * C) % 2 = 0 := by omega
    have h2 : (0 + 2 * C) / 2 = C := by omega
    show (0#32 : BitVec 32) ^^^ X = (if (0 + 2 * C) % 2 = 1 then k else 0#32) ^^^ T ((0 + 2 * C) / 2)
    rw [h1, h2, ← hX]
    simp
  · have h1 : (1 + 2 * C) % 2 = 1 := by omega
    have h2 : (1 + 2 * C) / 2 = C := by omega
    show k ^^^ X = (if (1 + 2 * C) % 2 = 1 then k else 0#32) ^^^ T ((1 + 2 * C) / 2)
    rw [h1, h2, ← hX]
    simp

theorem lift_eq_comb (fk : List (Nat × BitVec 32)) (v : BitVec 32) :
    lift fk v = combAux fk (coordsAux fk v) := by
  induction fk with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [lift, coordsAux, combAux]
    exact lift_cons_step (v.getLsbD f) k (coordsAux t v) (lift t v) (combAux t) ih

theorem coordsAux_lt (fk : List (Nat × BitVec 32)) (v : BitVec 32) : coordsAux fk v < 2 ^ fk.length := by
  induction fk with
  | nil => simp [coordsAux]
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [coordsAux, List.length_cons]
    have hp : 2 ^ (t.length + 1) = 2 * 2 ^ t.length := by rw [Nat.pow_succ]; omega
    rw [hp]
    split <;> omega

theorem adm_comb (p : Pat) (fk : List (Nat × BitVec 32)) (hk : ∀ e ∈ fk, Adm p e.2) (c : Nat) :
    Adm p (combAux fk c) := by
  induction fk generalizing c with
  | nil => exact adm_zero p
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [combAux]
    apply adm_xor
    · split
      · exact hk (f, k) (by simp)
      · exact adm_zero p
    · exact ih (fun e he => hk e (by simp [he])) (c / 2)

theorem coordsAux_zero (fk : List (Nat × BitVec 32)) : coordsAux fk 0#32 = 0 := by
  induction fk with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp [coordsAux, ih]

/-- Echelon property of a kernel basis: `k_l[f_l] = 1` and `k_l[f_m] = 0` for `m ≠ l`
(head against all later entries, and every later entry at the head's free coordinate). -/
def echB : List (Nat × BitVec 32) → Bool
  | [] => true
  | (f, k) :: t =>
    k.getLsbD f && t.all (fun e => !k.getLsbD e.1) && t.all (fun e => !e.2.getLsbD f) && echB t

private theorem not_true_false (b : Bool) (h : (!b) = true) : b = false := by
  revert h; cases b <;> decide

theorem getLsbD_combAux_false (t : List (Nat × BitVec 32)) (f : Nat) (h : ∀ e ∈ t, e.2.getLsbD f = false)
    (c : Nat) : (combAux t c).getLsbD f = false := by
  induction t generalizing c with
  | nil => simp [combAux]
  | cons e t ih =>
    obtain ⟨g, k⟩ := e
    simp only [combAux, BitVec.getLsbD_xor]
    rw [ih (fun e he => h e (by simp [he])) (c / 2)]
    have hk : k.getLsbD f = false := h (g, k) (by simp)
    split
    · simp [hk]
    · simp

theorem coordsAux_xor_false (t : List (Nat × BitVec 32)) (k : BitVec 32)
    (h : ∀ e ∈ t, k.getLsbD e.1 = false) (w : BitVec 32) :
    coordsAux t (k ^^^ w) = coordsAux t w := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨g, k'⟩ := e
    simp only [coordsAux, BitVec.getLsbD_xor]
    have hg : k.getLsbD g = false := h (g, k') (by simp)
    rw [ih (fun e he => h e (by simp [he])), hg]
    simp

theorem mod_pow_succ_two (c n : Nat) : c % 2 ^ (n + 1) = c % 2 + 2 * (c / 2 % 2 ^ n) := by
  have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [h]
  exact Nat.mod_mul

theorem combAux_cons_odd (f : Nat) (k : BitVec 32) (t : List (Nat × BitVec 32)) (c : Nat) (h : c % 2 = 1) :
    combAux ((f, k) :: t) c = k ^^^ combAux t (c / 2) := by
  show (if c % 2 = 1 then k else 0#32) ^^^ combAux t (c / 2) = k ^^^ combAux t (c / 2)
  rw [ite_eq_left h]

theorem combAux_cons_even (f : Nat) (k : BitVec 32) (t : List (Nat × BitVec 32)) (c : Nat) (h : ¬ c % 2 = 1) :
    combAux ((f, k) :: t) c = combAux t (c / 2) := by
  show (if c % 2 = 1 then k else 0#32) ^^^ combAux t (c / 2) = combAux t (c / 2)
  rw [ite_eq_right h, BitVec.zero_xor]

theorem coordsAux_cons (f : Nat) (k : BitVec 32) (t : List (Nat × BitVec 32)) (v : BitVec 32) :
    coordsAux ((f, k) :: t) v = (if v.getLsbD f then 1 else 0) + 2 * coordsAux t v := rfl

/-- For an echelon kernel basis, `coordsAux` inverts `combAux` on the low `2^len` combinations. -/
theorem coords_comb (fk : List (Nat × BitVec 32)) (h : echB fk = true) (c : Nat) :
    coordsAux fk (combAux fk c) = c % 2 ^ fk.length := by
  induction fk generalizing c with
  | nil => simp [coordsAux, Nat.mod_one]
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [echB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hkf, hkt⟩, htf⟩, ht⟩ := h
    have hkt' : ∀ e ∈ t, k.getLsbD e.1 = false := fun e he => not_true_false _ (hkt e he)
    have htf' : ∀ e ∈ t, e.2.getLsbD f = false := fun e he => not_true_false _ (htf e he)
    have hw : (combAux t (c / 2)).getLsbD f = false := getLsbD_combAux_false t f htf' (c / 2)
    have ih' := ih ht (c / 2)
    rw [List.length_cons, mod_pow_succ_two c t.length]
    by_cases hodd : c % 2 = 1
    · rw [combAux_cons_odd f k t c hodd, coordsAux_cons]
      have hb : (k ^^^ combAux t (c / 2)).getLsbD f = true := by
        simp [BitVec.getLsbD_xor, hkf, hw]
      rw [hb, coordsAux_xor_false t k hkt', ih', hodd]
      simp
    · have hev : c % 2 = 0 := by omega
      rw [combAux_cons_even f k t c hodd, coordsAux_cons, hw, ih', hev]
      simp

theorem coords_comb_fin (fk : List (Nat × BitVec 32)) (N : Nat) (hN : 2 ^ fk.length = N)
    (h : echB fk = true) : ∀ c : Fin N, coordsAux fk (combAux fk c.val) = c.val := by
  intro c
  rw [coords_comb fk h, hN]
  exact Nat.mod_eq_of_lt c.isLt

/-- Bijection between the admissible vectors and `Fin N` (`N = 2^dim`): exact cardinality of the kernel. -/
theorem kernel_bijection (p : Pat) (fk : List (Nat × BitVec 32)) (N : Nat) (hN : 2 ^ fk.length = N)
    (hcert : ∀ v, Adm p v → v = lift fk v) (hk : ∀ e ∈ fk, Adm p e.2) (hech : echB fk = true) :
    ∃ f : Fin N → BitVec 32,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Adm p (f i)) ∧ (∀ v, Adm p v → ∃ i, f i = v) := by
  have hindep := coords_comb_fin fk N hN hech
  refine ⟨fun i => combAux fk i.val, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : combAux fk i.val = combAux fk j.val := hij
    have h1 := hindep i
    have h2 := hindep j
    rw [hij'] at h1
    apply Fin.ext
    omega
  · intro i
    exact adm_comb p fk hk i.val
  · intro v hv
    refine ⟨⟨coordsAux fk v, by rw [← hN]; exact coordsAux_lt fk v⟩, ?_⟩
    show combAux fk (coordsAux fk v) = v
    rw [← lift_eq_comb]
    exact (hcert v hv).symm

/-- Spanning form of the kernel bijection: the admissible vectors are exactly the XOR-combinations of the basis. -/
theorem adm_iff_comb (p : Pat) (fk : List (Nat × BitVec 32)) (N : Nat) (hN : 2 ^ fk.length = N)
    (hcert : ∀ v, Adm p v → v = lift fk v) (hk : ∀ e ∈ fk, Adm p e.2) (v : BitVec 32) :
    Adm p v ↔ ∃ c : Fin N, v = combAux fk c.val := by
  constructor
  · intro hv
    refine ⟨⟨coordsAux fk v, by rw [← hN]; exact coordsAux_lt fk v⟩, ?_⟩
    show v = combAux fk (coordsAux fk v)
    rw [← lift_eq_comb]
    exact hcert v hv
  · rintro ⟨c, rfl⟩
    exact adm_comb p fk hk c.val

/-- Linear independence of the explicit basis: no nonempty selection of basis vectors XORs to zero. -/
theorem basis_independent (fk : List (Nat × BitVec 32)) (N : Nat) (hN : 2 ^ fk.length = N)
    (h : echB fk = true) : ∀ c : Fin N, combAux fk c.val = 0#32 → c.val = 0 := by
  intro c hc
  have h1 := coords_comb_fin fk N hN h c
  rw [hc, coordsAux_zero] at h1
  exact h1.symm

-- ----------------------------------------------------------------------------
-- Row-space rank certificates (rows as 32-bit vectors)
-- ----------------------------------------------------------------------------

/-- The 32-bit vector with exactly the listed bits set. -/
def maskV (r : List Nat) : BitVec 32 := r.foldr (fun b acc => (1#32 <<< b) ^^^ acc) 0#32

/-- XOR of the vectors selected by the set bits of `c` (bit `l` of `c` selects the `l`-th vector). -/
def comboV : List (BitVec 32) → Nat → BitVec 32
  | [], _ => 0#32
  | b :: t, c => (if c % 2 = 1 then b else 0#32) ^^^ comboV t (c / 2)

def rowVecs (p : Pat) : List (BitVec 32) := (rowsOf p).map maskV

/-- `rows` have GF(2)-rank exactly `ρ`: some `ρ` of the rows are linearly independent (no nonempty
XOR-combination vanishes) and every row is a combination of them. -/
def RankIs (rows : List (BitVec 32)) (ρ : Nat) : Prop :=
  ∃ base : List (BitVec 32), ∃ wit : List Nat, base.length = ρ ∧ (∀ b ∈ base, b ∈ rows) ∧
    (∀ w ∈ wit, w < 2 ^ ρ) ∧ rows = wit.map (comboV base) ∧
    (∀ c : Nat, c < 2 ^ ρ → 0 < c → comboV base c ≠ 0#32)

theorem mem_of_all_contains (base rows : List (BitVec 32))
    (h : base.all (fun b => rows.contains b) = true) : ∀ b ∈ base, b ∈ rows := by
  intro b hb
  exact List.mem_of_elem_eq_true (List.all_eq_true.1 h b hb)

/-- Triangular-dual certificate: for each base vector a parity functional that is 1 on it and 0 on all later ones. -/
def indepCertB : List (BitVec 32) → List (List Nat) → Bool
  | [], [] => true
  | b :: t, r :: G => rowPar r b && t.all (fun x => !rowPar r x) && indepCertB t G
  | _, _ => false

theorem rowPar_comboV (r : List Nat) (t : List (BitVec 32)) (h : ∀ x ∈ t, rowPar r x = false) (c : Nat) :
    rowPar r (comboV t c) = false := by
  induction t generalizing c with
  | nil => exact rowPar_zero r
  | cons b t ih =>
    simp only [comboV]
    rw [rowPar_xor, ih (fun x hx => h x (by simp [hx])) (c / 2)]
    split
    · simp [h b (by simp)]
    · simp [rowPar_zero]

theorem indep_of_certB_aux : ∀ (base : List (BitVec 32)) (fs : List (List Nat)), indepCertB base fs = true →
    ∀ c : Nat, c < 2 ^ base.length → 0 < c → comboV base c ≠ 0#32 := by
  intro base
  induction base with
  | nil =>
    intro fs _ c hc hpos
    simp only [List.length_nil, Nat.pow_zero] at hc
    omega
  | cons b t ih =>
    intro fs h c hc hpos hz
    cases fs with
    | nil => simp [indepCertB] at h
    | cons r G =>
      simp only [indepCertB, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨hb, ht⟩, hG⟩ := h
      have ht' : ∀ x ∈ t, rowPar r x = false := fun x hx => not_true_false _ (ht x hx)
      have hpar := congrArg (rowPar r) hz
      simp only [comboV] at hpar hz
      rw [rowPar_xor, rowPar_comboV r t ht' (c / 2), rowPar_zero] at hpar
      by_cases hodd : c % 2 = 1
      · rw [ite_eq_left hodd, hb] at hpar
        exact absurd hpar (by decide)
      · rw [ite_eq_right hodd, BitVec.zero_xor] at hz
        have hp : 2 ^ (t.length + 1) = 2 * 2 ^ t.length := by rw [Nat.pow_succ]; omega
        simp only [List.length_cons] at hc
        have hc' : c / 2 < 2 ^ t.length := by omega
        exact ih G hG (c / 2) hc' (by omega) hz

theorem indep_of_certB (base : List (BitVec 32)) (fs : List (List Nat)) (ρ : Nat) (hlen : base.length = ρ)
    (h : indepCertB base fs = true) : ∀ c : Nat, c < 2 ^ ρ → 0 < c → comboV base c ≠ 0#32 := by
  subst hlen
  exact indep_of_certB_aux base fs h

-- ----------------------------------------------------------------------------
-- The three patterns
-- ----------------------------------------------------------------------------

/-- S = 26 family (xE17 = 0x01053803; all 140 verified cores share this pattern). -/
def patS26 : Pat := ⟨0x01053803#32, 0x00000200#32, 0x20000000#32, 0x0A020000#32, 0x200C0240#32⟩

/-- S = 16 basin (xE17 = 0x01083801, other fields as in the S = 26 family). -/
def patS16 : Pat := ⟨0x01083801#32, 0x00000200#32, 0x20000000#32, 0x0A020000#32, 0x200C0240#32⟩

/-- S = 10 K31-NAF5 / CH18-V5 pattern (xE17 = 0x01084801). -/
def patS10 : Pat := ⟨0x01084801#32, 0x00002200#32, 0x20000000#32, 0x06020000#32, 0x200C0240#32⟩

-- ---------------------------------------------------------------- S = 26 family

theorem s26_S_value : popcnt32 patS26.xE17 + popcnt32 (bigS1 patS26.xE17) = 26 := by decide

theorem s26_safe_bits :
    safeBits patS26 = [2, 3, 4, 5, 7, 8, 10, 14, 15, 20, 21, 22, 23, 26, 28, 30] := by decide

theorem s26_safe_count : (safeBits patS26).length = 16 := by decide

theorem s26_cert_rows : certS26.map Prod.fst = sysRows patS26 := by decide

theorem s26_cert_check :
    ∀ i : Fin 32, qsum (certL certS26) (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fkS26 (1#32 <<< i.val) := by
  decide

theorem lift_fkS26_mem (y : BitVec 32) : lift fkS26 y = 0#32 ∨ lift fkS26 y = 0x10008000#32 := by
  simp only [fkS26, lift]
  generalize y.getLsbD 15 = b
  revert b
  decide

/-- S = 26 family: the admissible W17 shift masks are exactly `0` and the single vector `0x10008000`
(bits 15 and 28 coupled), so the kernel has GF(2)-dimension at most 1. -/
theorem s26_adm_iff (v : BitVec 32) : Adm patS26 v ↔ (v = 0#32 ∨ v = 0x10008000#32) := by
  constructor
  · intro hv
    have h := adm_eq_lift patS26 certS26 fkS26 s26_cert_rows s26_cert_check v hv
    rcases lift_fkS26_mem v with h1 | h1
    · exact Or.inl (h.trans h1)
    · exact Or.inr (h.trans h1)
  · rintro (rfl | rfl)
    · exact adm_zero patS26
    · decide

/-- No three pairwise distinct admissible masks exist for the S = 26 family. -/
theorem s26_adm_at_most_two (a b c : BitVec 32) (ha : Adm patS26 a) (hb : Adm patS26 b) (hc : Adm patS26 c) :
    a = b ∨ a = c ∨ b = c := by
  rcases (s26_adm_iff a).1 ha with rfl | rfl <;> rcases (s26_adm_iff b).1 hb with rfl | rfl <;>
    rcases (s26_adm_iff c).1 hc with rfl | rfl <;> simp

/-- The admissible set of the S = 26 family is in bijection with `Fin 2` (cardinality exactly `2 = 2^1`). -/
theorem s26_adm_card_two :
    ∃ f : Fin 2 → BitVec 32,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Adm patS26 (f i)) ∧ (∀ v, Adm patS26 v → ∃ i, f i = v) :=
  kernel_bijection patS26 fkS26 2 (by decide) (adm_eq_lift patS26 certS26 fkS26 s26_cert_rows s26_cert_check)
    (by decide) (by decide)

theorem s26_rank_15 : RankIs (rowVecs patS26) 15 :=
  ⟨baseS26, witS26, by decide +kernel,
    mem_of_all_contains baseS26 (rowVecs patS26) (by decide +kernel),
    by decide +kernel, by decide +kernel,
    indep_of_certB baseS26 fsS26 15 (by decide +kernel) (by decide +kernel)⟩

theorem s26_rank_nullity : (safeBits patS26).length = 15 + 1 := by decide

-- ---------------------------------------------------------------- S = 16 basin

theorem s16_S_value : popcnt32 patS16.xE17 + popcnt32 (bigS1 patS16.xE17) = 16 := by decide

theorem s16_safe_bits :
    safeBits patS16 = [1, 2, 3, 4, 5, 7, 8, 10, 14, 15, 16, 20, 21, 22, 23, 26, 28, 30] := by decide

theorem s16_safe_count : (safeBits patS16).length = 18 := by decide

theorem s16_cert_rows : certS16.map Prod.fst = sysRows patS16 := by decide

theorem s16_cert_check :
    ∀ i : Fin 32, qsum (certL certS16) (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fkS16 (1#32 <<< i.val) := by
  decide

/-- The explicit 7-vector kernel basis of the S = 16 basin: unit vectors on the free bits 2, 4, 5, 15, 21, 23, 28. -/
theorem s16_basis_explicit :
    fkS16.map Prod.snd =
      [0x00000004#32, 0x00000010#32, 0x00000020#32, 0x00008000#32, 0x00200000#32, 0x00800000#32, 0x10000000#32] := by
  decide

theorem s16_basis_adm : ∀ e ∈ fkS16, Adm patS16 e.2 := by decide

theorem s16_echelon : echB fkS16 = true := by decide

/-- The 7 basis vectors are linearly independent over GF(2). -/
theorem s16_basis_independent : ∀ c : Fin 128, combAux fkS16 c.val = 0#32 → c.val = 0 :=
  basis_independent fkS16 128 (by decide) s16_echelon

/-- Every admissible mask of the S = 16 basin is an XOR of a subset of the 7 basis vectors, and conversely. -/
theorem s16_adm_iff_span (v : BitVec 32) : Adm patS16 v ↔ ∃ c : Fin 128, v = combAux fkS16 c.val :=
  adm_iff_comb patS16 fkS16 128 (by decide) (adm_eq_lift patS16 certS16 fkS16 s16_cert_rows s16_cert_check)
    s16_basis_adm v

/-- The admissible set of the S = 16 basin is in bijection with `Fin 128` (cardinality exactly `128 = 2^7`). -/
theorem s16_adm_card_128 :
    ∃ f : Fin 128 → BitVec 32,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Adm patS16 (f i)) ∧ (∀ v, Adm patS16 v → ∃ i, f i = v) :=
  kernel_bijection patS16 fkS16 128 (by decide) (adm_eq_lift patS16 certS16 fkS16 s16_cert_rows s16_cert_check)
    s16_basis_adm s16_echelon

theorem s16_rank_11 : RankIs (rowVecs patS16) 11 :=
  ⟨baseS16, witS16, by decide +kernel,
    mem_of_all_contains baseS16 (rowVecs patS16) (by decide +kernel),
    by decide +kernel, by decide +kernel,
    indep_of_certB baseS16 fsS16 11 (by decide +kernel) (by decide +kernel)⟩

theorem s16_rank_nullity : (safeBits patS16).length = 11 + 7 := by decide

-- ---------------------------------------------------------------- S = 10 K31-NAF5 / CH18-V5

theorem s10_S_value : popcnt32 patS10.xE17 + popcnt32 (bigS1 patS10.xE17) = 10 := by decide

theorem s10_safe_bits :
    safeBits patS10 = [1, 2, 3, 4, 5, 7, 8, 10, 12, 15, 16, 20, 21, 22, 23, 27, 28, 30] := by decide

theorem s10_safe_count : (safeBits patS10).length = 18 := by decide

theorem s10_cert_rows : certS10.map Prod.fst = sysRows patS10 := by decide

theorem s10_cert_check :
    ∀ i : Fin 32, qsum (certL certS10) (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fkS10 (1#32 <<< i.val) := by
  decide

/-- The explicit 10-vector kernel basis of the S = 10 K31-NAF5 pattern. -/
theorem s10_basis_explicit :
    fkS10.map Prod.snd =
      [0x00000004#32, 0x00000010#32, 0x00000020#32, 0x00000080#32, 0x08000400#32, 0x00001000#32,
       0x00008000#32, 0x40110000#32, 0x00200000#32, 0x00800000#32] := by
  decide

theorem s10_basis_adm : ∀ e ∈ fkS10, Adm patS10 e.2 := by decide

theorem s10_echelon : echB fkS10 = true := by decide

/-- The 10 basis vectors are linearly independent over GF(2). -/
theorem s10_basis_independent : ∀ c : Fin 1024, combAux fkS10 c.val = 0#32 → c.val = 0 :=
  basis_independent fkS10 1024 (by decide) s10_echelon

/-- Every admissible mask of the S = 10 pattern is an XOR of a subset of the 10 basis vectors, and conversely. -/
theorem s10_adm_iff_span (v : BitVec 32) : Adm patS10 v ↔ ∃ c : Fin 1024, v = combAux fkS10 c.val :=
  adm_iff_comb patS10 fkS10 1024 (by decide) (adm_eq_lift patS10 certS10 fkS10 s10_cert_rows s10_cert_check)
    s10_basis_adm v

/-- The admissible set of the S = 10 pattern is in bijection with `Fin 1024` (cardinality exactly `1024 = 2^10`). -/
theorem s10_adm_card_1024 :
    ∃ f : Fin 1024 → BitVec 32,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Adm patS10 (f i)) ∧ (∀ v, Adm patS10 v → ∃ i, f i = v) :=
  kernel_bijection patS10 fkS10 1024 (by decide) (adm_eq_lift patS10 certS10 fkS10 s10_cert_rows s10_cert_check)
    s10_basis_adm s10_echelon

theorem s10_rank_8 : RankIs (rowVecs patS10) 8 :=
  ⟨baseS10, witS10, by decide +kernel,
    mem_of_all_contains baseS10 (rowVecs patS10) (by decide +kernel),
    by decide +kernel, by decide +kernel,
    indep_of_certB baseS10 fsS10 8 (by decide +kernel) (by decide +kernel)⟩

theorem s10_rank_nullity : (safeBits patS10).length = 8 + 10 := by decide

-- ============================================================================
-- PART C.  BLAKE3 r = 3 cyclic column-rotation schedule consistency
-- ============================================================================

/-- BLAKE3 message permutation: slot `s` of the next round reads slot `msgPerm s` of the current round. -/
def msgPermL : List Nat := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def msgPerm (s : Nat) : Nat := msgPermL.getD s 0

/-- Message word used at slot `s` in round `r` (round 0 is the identity). -/
def sched : Nat → Nat → Nat
  | 0, s => s
  | r + 1, s => sched r (msgPerm s)

/-- Cyclic column rotation `rho_k` acting on message slots: the column pair `c` becomes `c + k (mod 4)` in each half. -/
def tau (k s : Nat) : Nat :=
  if s < 8 then 2 * ((s / 2 + k) % 4) + s % 2 else 8 + 2 * (((s - 8) / 2 + k) % 4) + (s - 8) % 2

/-- The slot at which message word `w` is used in round `r` (the inverse of `sched r`). -/
def slotOf (r w : Nat) : Nat := ((List.range 16).find? (fun s => sched r s == w)).getD 16

/-- Image of a set of message words (a 16-bit mask) under `f`, as a mask. -/
def imgAux (f : Nat → Nat) (S : BitVec 16) : List Nat → BitVec 16
  | [] => 0#16
  | w :: l => (if S.getLsbD w then 1#16 <<< f w else 0#16) ||| imgAux f S l

def imgMask (f : Nat → Nat) (S : BitVec 16) : BitVec 16 := imgAux f S (List.range 16)

/-- The slot set of the support `S` in round `r`. -/
def slotsMask (r : Nat) (S : BitVec 16) : BitVec 16 := imgMask (slotOf r) S

/-- The image of a set of slots or words under the rotation `rho_k`. -/
def tauMask (k : Nat) (S : BitVec 16) : BitVec 16 := imgMask (tau k) S

/-- Round `r` is consistent for `rho_k`: the slots of the rotated support are the rotated slots of the support. -/
def RoundOK (k : Nat) (S : BitVec 16) (r : Nat) : Prop :=
  slotsMask r (tauMask k S) = tauMask k (slotsMask r S)

/-- `S` is `rho_k`-compatible: rounds 0, 1 and 2 are all consistent. -/
def Compat (k : Nat) (S : BitVec 16) : Prop := ∀ r : Nat, r < 3 → RoundOK k S r

instance (k : Nat) (S : BitVec 16) (r : Nat) : Decidable (RoundOK k S r) :=
  inferInstanceAs (Decidable (slotsMask r (tauMask k S) = tauMask k (slotsMask r S)))

instance (k : Nat) (S : BitVec 16) : Decidable (Compat k S) :=
  inferInstanceAs (Decidable (∀ r : Nat, r < 3 → RoundOK k S r))

/-- Hamming weight of a 16-bit support. -/
def popcnt16 (x : BitVec 16) : Nat := (List.range 16).countP (fun i => x.getLsbD i)

/-- The skeleton support {2, 3, 11, 13}. -/
def skelS : BitVec 16 := 0x280c#16

-- ---------------------------------------------------------------- the schedule and the rotations

theorem msgPerm_is_permutation : msgPermL.length = 16 ∧ ∀ w : Nat, w < 16 → w ∈ msgPermL := by
  decide

theorem sched_round1 : (List.range 16).map (sched 1) = msgPermL := by decide

theorem sched_round2 :
    (List.range 16).map (sched 2) = [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1] := by decide

theorem sched_lt : ∀ r : Nat, r < 3 → ∀ s : Nat, s < 16 → sched r s < 16 := by decide

theorem tau_lt : ∀ k : Nat, k ≤ 4 → ∀ s : Nat, s < 16 → tau k s < 16 := by decide

theorem tau_inv : ∀ k : Nat, k < 4 → ∀ s : Nat, s < 16 → tau k (tau (4 - k) s) = s := by decide

theorem tau_inv' : ∀ k : Nat, k < 4 → ∀ s : Nat, s < 16 → tau (4 - k) (tau k s) = s := by decide

theorem slotOf_sched : ∀ r : Nat, r < 3 → ∀ s : Nat, s < 16 → slotOf r (sched r s) = s := by decide

theorem sched_slotOf : ∀ r : Nat, r < 3 → ∀ w : Nat, w < 16 → sched r (slotOf r w) = w := by decide

-- ---------------------------------------------------------------- images of sets, bit by bit

private theorem ite_shl_getLsbD (b : Bool) (j s : Nat) (hs : s < 16) :
    (if b = true then 1#16 <<< j else 0#16).getLsbD s = (b && decide (s = j)) := by
  cases b
  · simp
  · simp [bv_one_shl_getLsbD j s hs]

theorem imgAux_getLsbD (f : Nat → Nat) (S : BitVec 16) (s : Nat) (hs : s < 16) (l : List Nat) :
    (imgAux f S l).getLsbD s = l.any (fun w => S.getLsbD w && decide (s = f w)) := by
  induction l with
  | nil => simp [imgAux]
  | cons w l ih =>
    simp only [imgAux, BitVec.getLsbD_or, ih, List.any_cons]
    rw [ite_shl_getLsbD (S.getLsbD w) (f w) s hs]

/-- Bit `s` of the image of `S` under a bijection `f` of `0..15` with inverse `g` is bit `g s` of `S`. -/
theorem imgMask_getLsbD (f g : Nat → Nat) (hfg : ∀ s : Nat, s < 16 → f (g s) = s)
    (hgf : ∀ w : Nat, w < 16 → g (f w) = w) (hg : ∀ s : Nat, s < 16 → g s < 16)
    (S : BitVec 16) (s : Nat) (hs : s < 16) :
    (imgMask f S).getLsbD s = S.getLsbD (g s) := by
  unfold imgMask
  rw [imgAux_getLsbD f S s hs]
  cases hb : S.getLsbD (g s)
  · rw [List.any_eq_false]
    intro w hw hp
    have hw16 : w < 16 := List.mem_range.1 hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hSw, hsw⟩ := hp
    have hgs : g s = w := by rw [hsw]; exact hgf w hw16
    rw [hgs, hSw] at hb
    exact Bool.noConfusion hb
  · rw [List.any_eq_true]
    exact ⟨g s, List.mem_range.2 (hg s hs), by simp [hb, hfg s hs]⟩

theorem slotsMask_getLsbD (r : Nat) (hr : r < 3) (S : BitVec 16) (s : Nat) (hs : s < 16) :
    (slotsMask r S).getLsbD s = S.getLsbD (sched r s) :=
  imgMask_getLsbD (slotOf r) (sched r) (fun s hs => slotOf_sched r hr s hs)
    (fun w hw => sched_slotOf r hr w hw) (fun s hs => sched_lt r hr s hs) S s hs

theorem tauMask_getLsbD (k : Nat) (hk : k < 4) (S : BitVec 16) (s : Nat) (hs : s < 16) :
    (tauMask k S).getLsbD s = S.getLsbD (tau (4 - k) s) :=
  imgMask_getLsbD (tau k) (tau (4 - k)) (fun s hs => tau_inv k hk s hs)
    (fun w hw => tau_inv' k hk w hw) (fun s hs => tau_lt (4 - k) (by omega) s hs) S s hs

/-- Pointwise form of compatibility: for every round `r < 3` and slot `s`, the words
`tau (4-k) (sched r s)` and `sched r (tau (4-k) s)` are both in the support or both outside it. -/
theorem compat_iff_pointwise (k : Nat) (hk : k < 4) (S : BitVec 16) :
    Compat k S ↔ ∀ r : Nat, r < 3 → ∀ s : Nat, s < 16 →
      S.getLsbD (tau (4 - k) (sched r s)) = S.getLsbD (sched r (tau (4 - k) s)) := by
  constructor
  · intro h r hr s hs
    have h1 := congrArg (fun X : BitVec 16 => X.getLsbD s) (h r hr)
    rw [slotsMask_getLsbD r hr _ s hs, tauMask_getLsbD k hk _ (sched r s) (sched_lt r hr s hs),
      tauMask_getLsbD k hk _ s hs,
      slotsMask_getLsbD r hr _ (tau (4 - k) s) (tau_lt (4 - k) (by omega) s hs)] at h1
    exact h1
  · intro h r hr
    apply BitVec.eq_of_getLsbD_eq
    intro s hs
    rw [slotsMask_getLsbD r hr _ s hs, tauMask_getLsbD k hk _ (sched r s) (sched_lt r hr s hs),
      tauMask_getLsbD k hk _ s hs,
      slotsMask_getLsbD r hr _ (tau (4 - k) s) (tau_lt (4 - k) (by omega) s hs)]
    exact h r hr s hs

-- ---------------------------------------------------------------- the skeleton {2, 3, 11, 13}

theorem skel_mask_is_support : (List.range 16).filter (fun w => skelS.getLsbD w) = [2, 3, 11, 13] := by decide

/-- Rotated images of the skeleton: k = 1: {4, 5, 13, 15}; k = 2: {6, 7, 9, 15}; k = 3: {0, 1, 9, 11}. -/
theorem skel_rotated_images :
    tauMask 0 skelS = skelS ∧ tauMask 1 skelS = 0xa030#16 ∧ tauMask 2 skelS = 0x82c0#16 ∧
      tauMask 3 skelS = 0x0a03#16 := by decide

/-- Slot sets of the skeleton in rounds 0, 1, 2. -/
theorem skel_slot_sets :
    slotsMask 0 skelS = 0x280c#16 ∧ slotsMask 1 skelS = 0x0285#16 ∧ slotsMask 2 skelS = 0x1031#16 := by decide

/-- k = 0 is the trivial rotation: all three rounds are consistent. -/
theorem skel_k0_all_rounds : RoundOK 0 skelS 0 ∧ RoundOK 0 skelS 1 ∧ RoundOK 0 skelS 2 := by decide

theorem skel_k1_rounds : RoundOK 1 skelS 0 ∧ ¬ RoundOK 1 skelS 1 ∧ ¬ RoundOK 1 skelS 2 := by decide

theorem skel_k2_rounds : RoundOK 2 skelS 0 ∧ ¬ RoundOK 2 skelS 1 ∧ ¬ RoundOK 2 skelS 2 := by decide

theorem skel_k3_rounds : RoundOK 3 skelS 0 ∧ ¬ RoundOK 3 skelS 1 ∧ ¬ RoundOK 3 skelS 2 := by decide

/-- None of the rotations `rho_1, rho_2, rho_3` keeps the skeleton schedule-consistent across rounds 0, 1, 2. -/
theorem skel_not_rotation_consistent : ¬ Compat 1 skelS ∧ ¬ Compat 2 skelS ∧ ¬ Compat 3 skelS := by decide

-- Generated spanning-tree certificates for Part C (checked by `decide`).

/-- Parent table of a BFS tree of the component of word 0 for rotation k = 1. -/
def parK1 : List Nat := [0, 10, 12, 11, 0, 12, 8, 2, 4, 13, 4, 0, 0, 0, 11, 12]
/-- Depth table of the same tree. -/
def depK1 : List Nat := [0, 3, 2, 2, 1, 2, 3, 3, 2, 2, 2, 1, 1, 1, 2, 2]

/-- Parent table of a BFS tree of the component of word 0 for rotation k = 3. -/
def parK3 : List Nat := [0, 9, 14, 12, 14, 7, 10, 0, 13, 0, 0, 10, 0, 12, 7, 7]
/-- Depth table of the same tree. -/
def depK3 : List Nat := [0, 2, 3, 2, 3, 2, 2, 1, 3, 1, 1, 2, 1, 2, 2, 2]

/-- Parent table of a BFS tree of the component of word 0 for rotation k = 2. -/
def parK2A : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 2, 5, 0, 0, 0]
/-- Depth table of the same tree. -/
def depK2A : List Nat := [0, 0, 1, 1, 0, 1, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0]

/-- Parent table of a BFS tree of the component of word 1 for rotation k = 2. -/
def parK2B : List Nat := [0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 0, 0, 1, 8, 1]
/-- Depth table of the same tree. -/
def depK2B : List Nat := [0, 0, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 0, 1, 2, 1]

-- ---------------------------------------------------------------- compatibility = constant on components

/-- The 48 slot-consistency edges: in round `r`, slot `s` forces `S[tau (4-k) (sched r s)] = S[sched r (tau (4-k) s)]`. -/
def edgesOf (k : Nat) : List (Nat × Nat) :=
  (List.range 3).flatMap (fun r =>
    (List.range 16).map (fun s => (tau (4 - k) (sched r s), sched r (tau (4 - k) s))))

theorem edges_of_compat (k : Nat) (hk : k < 4) (S : BitVec 16) (h : Compat k S) :
    ∀ e ∈ edgesOf k, S.getLsbD e.1 = S.getLsbD e.2 := by
  intro e he
  simp only [edgesOf, List.mem_flatMap, List.mem_map, List.mem_range] at he
  obtain ⟨r, hr, s, hs, rfl⟩ := he
  exact (compat_iff_pointwise k hk S).1 h r hr s hs

/-- Tree step at vertex `i`: `i` is joined to its parent by an edge, the parent lies in the same component
and has smaller depth. -/
def TreeStep (E : List (Nat × Nat)) (comp : Nat → Bool) (parent dep : Nat → Nat) (i : Nat) : Prop :=
  ((i, parent i) ∈ E ∨ (parent i, i) ∈ E) ∧ parent i < 16 ∧ comp (parent i) = true ∧ dep (parent i) < dep i

instance (E : List (Nat × Nat)) (comp : Nat → Bool) (parent dep : Nat → Nat) (i : Nat) :
    Decidable (TreeStep E comp parent dep i) :=
  inferInstanceAs (Decidable (((i, parent i) ∈ E ∨ (parent i, i) ∈ E) ∧ parent i < 16 ∧
    comp (parent i) = true ∧ dep (parent i) < dep i))

/-- A spanning-tree certificate: if `S` takes equal values at the ends of every edge and every vertex `i != root`
of the component `comp` has a tree step to its parent, then `S` is constant on `comp`. -/
theorem const_of_tree (S : BitVec 16) (E : List (Nat × Nat)) (hE : ∀ e ∈ E, S.getLsbD e.1 = S.getLsbD e.2)
    (root : Nat) (comp : Nat → Bool) (parent dep : Nat → Nat)
    (hpar : ∀ i : Nat, i < 16 → comp i = true → i ≠ root → TreeStep E comp parent dep i) :
    ∀ i : Nat, i < 16 → comp i = true → S.getLsbD i = S.getLsbD root := by
  have key : ∀ n i : Nat, dep i ≤ n → i < 16 → comp i = true → S.getLsbD i = S.getLsbD root := by
    intro n
    induction n with
    | zero =>
      intro i hd hi hc
      by_cases h : i = root
      · rw [h]
      · exfalso
        have h2 := (hpar i hi hc h).2.2.2
        omega
    | succ n ih =>
      intro i hd hi hc
      by_cases h : i = root
      · rw [h]
      · obtain ⟨hedge, hlt, hcp, hdp⟩ := hpar i hi hc h
        have e1 : S.getLsbD i = S.getLsbD (parent i) := by
          rcases hedge with he | he
          · exact hE _ he
          · exact (hE _ he).symm
        rw [e1]
        exact ih (parent i) (by omega) hlt hcp
  exact fun i hi hc => key (dep i) i (Nat.le_refl _) hi hc

theorem eq_zero_of_all_false (S : BitVec 16) (h : ∀ i : Nat, i < 16 → S.getLsbD i = false) : S = 0#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h i hi, BitVec.getLsbD_zero]

theorem full_getLsbD : ∀ i : Nat, i < 16 → (0xffff#16).getLsbD i = true := by decide

theorem eq_full_of_all_true (S : BitVec 16) (h : ∀ i : Nat, i < 16 → S.getLsbD i = true) : S = 0xffff#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h i hi, full_getLsbD i hi]

theorem eq_of_bits16 (S M : BitVec 16) (h : ∀ i : Nat, i < 16 → S.getLsbD i = M.getLsbD i) : S = M :=
  BitVec.eq_of_getLsbD_eq h

-- ---------------------------------------------------------------- k = 1 and k = 3: one component

theorem k1_const (S : BitVec 16) (h : Compat 1 S) : ∀ i : Nat, i < 16 → S.getLsbD i = S.getLsbD 0 :=
  fun i hi => const_of_tree S (edgesOf 1) (edges_of_compat 1 (by decide) S h) 0 (fun _ => true)
    (fun j => parK1.getD j 0) (fun j => depK1.getD j 0) (by decide) i hi rfl

theorem k3_const (S : BitVec 16) (h : Compat 3 S) : ∀ i : Nat, i < 16 → S.getLsbD i = S.getLsbD 0 :=
  fun i hi => const_of_tree S (edgesOf 3) (edges_of_compat 3 (by decide) S h) 0 (fun _ => true)
    (fun j => parK3.getD j 0) (fun j => depK3.getD j 0) (by decide) i hi rfl

theorem all_equal_cases (S : BitVec 16) (hall : ∀ i : Nat, i < 16 → S.getLsbD i = S.getLsbD 0) :
    S = 0#16 ∨ S = 0xffff#16 := by
  cases h0 : S.getLsbD 0
  · exact Or.inl (eq_zero_of_all_false S (fun i hi => by rw [hall i hi, h0]))
  · exact Or.inr (eq_full_of_all_true S (fun i hi => by rw [hall i hi, h0]))

/-- rho_1: the only compatible supports are the empty set and all 16 words. -/
theorem compat_k1_iff (S : BitVec 16) : Compat 1 S ↔ (S = 0#16 ∨ S = 0xffff#16) := by
  constructor
  · intro h
    exact all_equal_cases S (k1_const S h)
  · rintro (rfl | rfl) <;> decide

/-- rho_3: the only compatible supports are the empty set and all 16 words. -/
theorem compat_k3_iff (S : BitVec 16) : Compat 3 S ↔ (S = 0#16 ∨ S = 0xffff#16) := by
  constructor
  · intro h
    exact all_equal_cases S (k3_const S h)
  · rintro (rfl | rfl) <;> decide

-- ---------------------------------------------------------------- k = 2: two components

theorem k2_constA (S : BitVec 16) (h : Compat 2 S) :
    ∀ i : Nat, i < 16 → (0x1e2d#16).getLsbD i = true → S.getLsbD i = S.getLsbD 0 :=
  const_of_tree S (edgesOf 2) (edges_of_compat 2 (by decide) S h) 0 (fun j => (0x1e2d#16).getLsbD j)
    (fun j => parK2A.getD j 0) (fun j => depK2A.getD j 0) (by decide)

theorem k2_constB (S : BitVec 16) (h : Compat 2 S) :
    ∀ i : Nat, i < 16 → (0xe1d2#16).getLsbD i = true → S.getLsbD i = S.getLsbD 1 :=
  const_of_tree S (edgesOf 2) (edges_of_compat 2 (by decide) S h) 1 (fun j => (0xe1d2#16).getLsbD j)
    (fun j => parK2B.getD j 0) (fun j => depK2B.getD j 0) (by decide)

theorem k2_cover : ∀ i : Nat, i < 16 → (0x1e2d#16).getLsbD i = true ∨ (0xe1d2#16).getLsbD i = true := by
  decide

theorem k2_tab_ff : ∀ i : Nat, i < 16 →
    (if (0x1e2d#16).getLsbD i = true then false else false) = (0#16).getLsbD i := by decide

theorem k2_tab_tf : ∀ i : Nat, i < 16 →
    (if (0x1e2d#16).getLsbD i = true then true else false) = (0x1e2d#16).getLsbD i := by decide

theorem k2_tab_ft : ∀ i : Nat, i < 16 →
    (if (0x1e2d#16).getLsbD i = true then false else true) = (0xe1d2#16).getLsbD i := by decide

theorem k2_tab_tt : ∀ i : Nat, i < 16 →
    (if (0x1e2d#16).getLsbD i = true then true else true) = (0xffff#16).getLsbD i := by decide

theorem k2_final (S : BitVec 16) (b0 b1 : Bool)
    (h : ∀ i : Nat, i < 16 → S.getLsbD i = (if (0x1e2d#16).getLsbD i = true then b0 else b1)) :
    S = 0#16 ∨ S = 0x1e2d#16 ∨ S = 0xe1d2#16 ∨ S = 0xffff#16 := by
  cases b0 <;> cases b1
  · exact Or.inl (eq_of_bits16 S _ (fun i hi => (h i hi).trans (k2_tab_ff i hi)))
  · exact Or.inr (Or.inr (Or.inl (eq_of_bits16 S _ (fun i hi => (h i hi).trans (k2_tab_ft i hi)))))
  · exact Or.inr (Or.inl (eq_of_bits16 S _ (fun i hi => (h i hi).trans (k2_tab_tf i hi))))
  · exact Or.inr (Or.inr (Or.inr (eq_of_bits16 S _ (fun i hi => (h i hi).trans (k2_tab_tt i hi)))))

/-- rho_2: the compatible supports are exactly the empty set, the two 8-word components
`{0,2,3,5,9,10,11,12}` and `{1,4,6,7,8,13,14,15}`, and all 16 words. -/
theorem compat_k2_iff (S : BitVec 16) :
    Compat 2 S ↔ (S = 0#16 ∨ S = 0x1e2d#16 ∨ S = 0xe1d2#16 ∨ S = 0xffff#16) := by
  constructor
  · intro h
    have hA := k2_constA S h
    have hB := k2_constB S h
    refine k2_final S (S.getLsbD 0) (S.getLsbD 1) (fun i hi => ?_)
    by_cases hAi : (0x1e2d#16).getLsbD i = true
    · rw [ite_eq_left hAi]
      exact hA i hi hAi
    · rw [ite_eq_right hAi]
      rcases k2_cover i hi with h1 | h1
      · exact absurd h1 hAi
      · exact hB i hi h1
  · rintro (rfl | rfl | rfl | rfl) <;> decide

-- ---------------------------------------------------------------- headline theorems

theorem compat_nonempty_k1 (S : BitVec 16) (h0 : S ≠ 0#16) : Compat 1 S ↔ S = 0xffff#16 := by
  rw [compat_k1_iff]
  constructor
  · rintro (h | h)
    · exact absurd h h0
    · exact h
  · intro h; exact Or.inr h

theorem compat_nonempty_k3 (S : BitVec 16) (h0 : S ≠ 0#16) : Compat 3 S ↔ S = 0xffff#16 := by
  rw [compat_k3_iff]
  constructor
  · rintro (h | h)
    · exact absurd h h0
    · exact h
  · intro h; exact Or.inr h

theorem compat_nonempty_k2 (S : BitVec 16) (h0 : S ≠ 0#16) :
    Compat 2 S ↔ (S = 0x1e2d#16 ∨ S = 0xe1d2#16 ∨ S = 0xffff#16) := by
  rw [compat_k2_iff]
  constructor
  · rintro (h | h | h | h)
    · exact absurd h h0
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- No support of weight 1 to 5 is `rho_k`-compatible for `k = 1, 2, 3`; in particular the skeleton `{2, 3, 11, 13}`
is not schedule-consistent under any non-trivial cyclic column rotation across rounds 0, 1, 2. -/
theorem blake3_no_sparse_col_rot_consistent_support :
    (¬ Compat 1 skelS ∧ ¬ Compat 2 skelS ∧ ¬ Compat 3 skelS) ∧
    ∀ k : Nat, 1 ≤ k → k ≤ 3 → ∀ S : BitVec 16, 1 ≤ popcnt16 S → popcnt16 S ≤ 5 → ¬ Compat k S := by
  refine ⟨skel_not_rotation_consistent, ?_⟩
  intro k hk1 hk3 S hs1 hs5 hc
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · rcases (compat_k1_iff S).1 hc with rfl | rfl <;> revert hs1 hs5 <;> decide
  · rcases (compat_k2_iff S).1 hc with rfl | rfl | rfl | rfl <;> revert hs1 hs5 <;> decide
  · rcases (compat_k3_iff S).1 hc with rfl | rfl <;> revert hs1 hs5 <;> decide

/-- Weights of the compatible supports: 0 or 16 for `k = 1, 3`; 0, 8, 8 or 16 for `k = 2`. -/
theorem compat_support_weights :
    popcnt16 0#16 = 0 ∧ popcnt16 0x1e2d#16 = 8 ∧ popcnt16 0xe1d2#16 = 8 ∧ popcnt16 0xffff#16 = 16 := by
  decide

-- Axiom audit: every public theorem depends only on propext, Classical.choice, Quot.sound.
#print axioms Sha256S17RankCapAndBlake3Rot.s0_zero
#print axioms Sha256S17RankCapAndBlake3Rot.s1_zero
#print axioms Sha256S17RankCapAndBlake3Rot.comm_zero
#print axioms Sha256S17RankCapAndBlake3Rot.s0_xor
#print axioms Sha256S17RankCapAndBlake3Rot.s1_xor
#print axioms Sha256S17RankCapAndBlake3Rot.comm_xor
#print axioms Sha256S17RankCapAndBlake3Rot.lin_ext
#print axioms Sha256S17RankCapAndBlake3Rot.qsum_xor
#print axioms Sha256S17RankCapAndBlake3Rot.qsum_zero_of_all_false
#print axioms Sha256S17RankCapAndBlake3Rot.lift_xor
#print axioms Sha256S17RankCapAndBlake3Rot.kernel_of_cert
#print axioms Sha256S17RankCapAndBlake3Rot.certA_linear
#print axioms Sha256S17RankCapAndBlake3Rot.certA_check
#print axioms Sha256S17RankCapAndBlake3Rot.lift_fkA_mem
#print axioms Sha256S17RankCapAndBlake3Rot.double_commutator_kernel_iff
#print axioms Sha256S17RankCapAndBlake3Rot.single_bits_in_commutator_kernel
#print axioms Sha256S17RankCapAndBlake3Rot.single_bits_in_double_commutator_kernel
#print axioms Sha256S17RankCapAndBlake3Rot.ofX_xor
#print axioms Sha256S17RankCapAndBlake3Rot.ofX_injective
#print axioms Sha256S17RankCapAndBlake3Rot.closure9_ofX
#print axioms Sha256S17RankCapAndBlake3Rot.closure9_iff_param
#print axioms Sha256S17RankCapAndBlake3Rot.closure9_kernel_on_dW17
#print axioms Sha256S17RankCapAndBlake3Rot.closure9_solutions_exactly_four
#print axioms Sha256S17RankCapAndBlake3Rot.closure9_four_solutions_distinct
#print axioms Sha256S17RankCapAndBlake3Rot.closure9_solution_space_dim_two
#print axioms Sha256S17RankCapAndBlake3Rot.closure9_rank_286_of_nullity_2
#print axioms Sha256S17RankCapAndBlake3Rot.b31_unique_single_bit_closure
#print axioms Sha256S17RankCapAndBlake3Rot.closure9_weights_b31
#print axioms Sha256S17RankCapAndBlake3Rot.closure9_b31_values
#print axioms Sha256S17RankCapAndBlake3Rot.rowPar_xor
#print axioms Sha256S17RankCapAndBlake3Rot.rowPar_zero
#print axioms Sha256S17RankCapAndBlake3Rot.adm_zero
#print axioms Sha256S17RankCapAndBlake3Rot.adm_xor
#print axioms Sha256S17RankCapAndBlake3Rot.adm_eq_lift
#print axioms Sha256S17RankCapAndBlake3Rot.adm_lift
#print axioms Sha256S17RankCapAndBlake3Rot.lift_eq_comb
#print axioms Sha256S17RankCapAndBlake3Rot.coordsAux_lt
#print axioms Sha256S17RankCapAndBlake3Rot.adm_comb
#print axioms Sha256S17RankCapAndBlake3Rot.coordsAux_zero
#print axioms Sha256S17RankCapAndBlake3Rot.getLsbD_combAux_false
#print axioms Sha256S17RankCapAndBlake3Rot.coordsAux_xor_false
#print axioms Sha256S17RankCapAndBlake3Rot.mod_pow_succ_two
#print axioms Sha256S17RankCapAndBlake3Rot.combAux_cons_odd
#print axioms Sha256S17RankCapAndBlake3Rot.combAux_cons_even
#print axioms Sha256S17RankCapAndBlake3Rot.coordsAux_cons
#print axioms Sha256S17RankCapAndBlake3Rot.coords_comb
#print axioms Sha256S17RankCapAndBlake3Rot.coords_comb_fin
#print axioms Sha256S17RankCapAndBlake3Rot.kernel_bijection
#print axioms Sha256S17RankCapAndBlake3Rot.adm_iff_comb
#print axioms Sha256S17RankCapAndBlake3Rot.basis_independent
#print axioms Sha256S17RankCapAndBlake3Rot.mem_of_all_contains
#print axioms Sha256S17RankCapAndBlake3Rot.rowPar_comboV
#print axioms Sha256S17RankCapAndBlake3Rot.indep_of_certB_aux
#print axioms Sha256S17RankCapAndBlake3Rot.indep_of_certB
#print axioms Sha256S17RankCapAndBlake3Rot.s26_S_value
#print axioms Sha256S17RankCapAndBlake3Rot.s26_safe_bits
#print axioms Sha256S17RankCapAndBlake3Rot.s26_safe_count
#print axioms Sha256S17RankCapAndBlake3Rot.s26_cert_rows
#print axioms Sha256S17RankCapAndBlake3Rot.s26_cert_check
#print axioms Sha256S17RankCapAndBlake3Rot.lift_fkS26_mem
#print axioms Sha256S17RankCapAndBlake3Rot.s26_adm_iff
#print axioms Sha256S17RankCapAndBlake3Rot.s26_adm_at_most_two
#print axioms Sha256S17RankCapAndBlake3Rot.s26_adm_card_two
#print axioms Sha256S17RankCapAndBlake3Rot.s26_rank_15
#print axioms Sha256S17RankCapAndBlake3Rot.s26_rank_nullity
#print axioms Sha256S17RankCapAndBlake3Rot.s16_S_value
#print axioms Sha256S17RankCapAndBlake3Rot.s16_safe_bits
#print axioms Sha256S17RankCapAndBlake3Rot.s16_safe_count
#print axioms Sha256S17RankCapAndBlake3Rot.s16_cert_rows
#print axioms Sha256S17RankCapAndBlake3Rot.s16_cert_check
#print axioms Sha256S17RankCapAndBlake3Rot.s16_basis_explicit
#print axioms Sha256S17RankCapAndBlake3Rot.s16_basis_adm
#print axioms Sha256S17RankCapAndBlake3Rot.s16_echelon
#print axioms Sha256S17RankCapAndBlake3Rot.s16_basis_independent
#print axioms Sha256S17RankCapAndBlake3Rot.s16_adm_iff_span
#print axioms Sha256S17RankCapAndBlake3Rot.s16_adm_card_128
#print axioms Sha256S17RankCapAndBlake3Rot.s16_rank_11
#print axioms Sha256S17RankCapAndBlake3Rot.s16_rank_nullity
#print axioms Sha256S17RankCapAndBlake3Rot.s10_S_value
#print axioms Sha256S17RankCapAndBlake3Rot.s10_safe_bits
#print axioms Sha256S17RankCapAndBlake3Rot.s10_safe_count
#print axioms Sha256S17RankCapAndBlake3Rot.s10_cert_rows
#print axioms Sha256S17RankCapAndBlake3Rot.s10_cert_check
#print axioms Sha256S17RankCapAndBlake3Rot.s10_basis_explicit
#print axioms Sha256S17RankCapAndBlake3Rot.s10_basis_adm
#print axioms Sha256S17RankCapAndBlake3Rot.s10_echelon
#print axioms Sha256S17RankCapAndBlake3Rot.s10_basis_independent
#print axioms Sha256S17RankCapAndBlake3Rot.s10_adm_iff_span
#print axioms Sha256S17RankCapAndBlake3Rot.s10_adm_card_1024
#print axioms Sha256S17RankCapAndBlake3Rot.s10_rank_8
#print axioms Sha256S17RankCapAndBlake3Rot.s10_rank_nullity
#print axioms Sha256S17RankCapAndBlake3Rot.msgPerm_is_permutation
#print axioms Sha256S17RankCapAndBlake3Rot.sched_round1
#print axioms Sha256S17RankCapAndBlake3Rot.sched_round2
#print axioms Sha256S17RankCapAndBlake3Rot.sched_lt
#print axioms Sha256S17RankCapAndBlake3Rot.tau_lt
#print axioms Sha256S17RankCapAndBlake3Rot.tau_inv
#print axioms Sha256S17RankCapAndBlake3Rot.tau_inv'
#print axioms Sha256S17RankCapAndBlake3Rot.slotOf_sched
#print axioms Sha256S17RankCapAndBlake3Rot.sched_slotOf
#print axioms Sha256S17RankCapAndBlake3Rot.imgAux_getLsbD
#print axioms Sha256S17RankCapAndBlake3Rot.imgMask_getLsbD
#print axioms Sha256S17RankCapAndBlake3Rot.slotsMask_getLsbD
#print axioms Sha256S17RankCapAndBlake3Rot.tauMask_getLsbD
#print axioms Sha256S17RankCapAndBlake3Rot.compat_iff_pointwise
#print axioms Sha256S17RankCapAndBlake3Rot.skel_mask_is_support
#print axioms Sha256S17RankCapAndBlake3Rot.skel_rotated_images
#print axioms Sha256S17RankCapAndBlake3Rot.skel_slot_sets
#print axioms Sha256S17RankCapAndBlake3Rot.skel_k0_all_rounds
#print axioms Sha256S17RankCapAndBlake3Rot.skel_k1_rounds
#print axioms Sha256S17RankCapAndBlake3Rot.skel_k2_rounds
#print axioms Sha256S17RankCapAndBlake3Rot.skel_k3_rounds
#print axioms Sha256S17RankCapAndBlake3Rot.skel_not_rotation_consistent
#print axioms Sha256S17RankCapAndBlake3Rot.edges_of_compat
#print axioms Sha256S17RankCapAndBlake3Rot.const_of_tree
#print axioms Sha256S17RankCapAndBlake3Rot.eq_zero_of_all_false
#print axioms Sha256S17RankCapAndBlake3Rot.full_getLsbD
#print axioms Sha256S17RankCapAndBlake3Rot.eq_full_of_all_true
#print axioms Sha256S17RankCapAndBlake3Rot.eq_of_bits16
#print axioms Sha256S17RankCapAndBlake3Rot.k1_const
#print axioms Sha256S17RankCapAndBlake3Rot.k3_const
#print axioms Sha256S17RankCapAndBlake3Rot.all_equal_cases
#print axioms Sha256S17RankCapAndBlake3Rot.compat_k1_iff
#print axioms Sha256S17RankCapAndBlake3Rot.compat_k3_iff
#print axioms Sha256S17RankCapAndBlake3Rot.k2_constA
#print axioms Sha256S17RankCapAndBlake3Rot.k2_constB
#print axioms Sha256S17RankCapAndBlake3Rot.k2_cover
#print axioms Sha256S17RankCapAndBlake3Rot.k2_tab_ff
#print axioms Sha256S17RankCapAndBlake3Rot.k2_tab_tf
#print axioms Sha256S17RankCapAndBlake3Rot.k2_tab_ft
#print axioms Sha256S17RankCapAndBlake3Rot.k2_tab_tt
#print axioms Sha256S17RankCapAndBlake3Rot.k2_final
#print axioms Sha256S17RankCapAndBlake3Rot.compat_k2_iff
#print axioms Sha256S17RankCapAndBlake3Rot.compat_nonempty_k1
#print axioms Sha256S17RankCapAndBlake3Rot.compat_nonempty_k3
#print axioms Sha256S17RankCapAndBlake3Rot.compat_nonempty_k2
#print axioms Sha256S17RankCapAndBlake3Rot.blake3_no_sparse_col_rot_consistent_support
#print axioms Sha256S17RankCapAndBlake3Rot.compat_support_weights

end Sha256S17RankCapAndBlake3Rot
