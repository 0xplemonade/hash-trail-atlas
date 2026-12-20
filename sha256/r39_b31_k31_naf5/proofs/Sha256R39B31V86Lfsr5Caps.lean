/-!
# Sha256R39B31V86Lfsr5Caps — `LFSR5` period 31 and exact `CAP + 1` abort soundness (Double-Claw `v8.6`)

Pure-kernel Lean 4 (core only: no imports, no `Mathlib`).  Backs the hard-cap counters of the live Yukon
Double-Claw `v8.6` submission (`83.079912798927 g`, submission `adf463d1-c4af-4746-96d3-79db13648ff7`).

Attribution: the `K_31-NAF5` schedules are Dariia Porechna's (`@dariolina`, valid Yukon submission
`ef0e26f8-c821-488c-9326-8eaf0b223028`); credit also to Lamb (`@lamb356`), Devon Jonte, Li et al.
(`ePrint 2026/1120`) and CyberAxe (`@Jbenisek`) for the lines of work this engine builds on.

Source modelled: the `DEC_CAP_LFSR5` macro and the `INIT_LFSR5` constants of the `v8.6` engine
(`v86_e8_009a9_all32k_engine.c`, `LFSR5_L_*` / `LFSR5_HI_*`, caps from `V86_CAP_*` in the engine header).

C semantics being modelled
```c
#define DEC_CAP_LFSR5(NM, ON_ABORT) do {
    u1 _n0 = x1(L4, L2);  _n1 = L0; _n2 = L1; _n3 = L2; _n4 = L3;      // shift
    L0.._L4 = _n0.._n4;
    if (eq5_1(_n0,_n1,_n2,_n3,_n4)) {                                    // new state == 0b00001
        if (dec_hi_NM()) { ON_ABORT; }                                   // HI==0 -> abort, else HI -= 1 (sub16/sub32)
    } } while (0)
```
`step s = ((s<<1)&0x1e) | (((s>>4)^(s>>2))&1)` with `L = L0 + 2 L1 + 4 L2 + 8 L3 + 16 L4`.

Shipped counters: the default `v8.6` build (`V86_USE_B25 = 1`, `eval_4hi_b25`) carries **10** counters
(`PUSH`, `BM`, `D19`, `F9`, `CLAW`, `FIN14`, `FIN15`, `S2Y`, `S3LANE`, `S3MASK`; `shipped_arith_b25`,
`exact_*`, `hw_*`).  `FINB25` exists only in the `V86_USE_B25 = 0` (b24) audit build, where it is compiled in;
its soundness is proved as well so that both builds are covered (`shipped_arith`, `exact_FINB25`, `hw_FINB25`).
No `sorry`, no custom axiom; everything is kernel-checked (`decide +kernel`, `omega`, `bv_omega`).
-/
namespace Sha256R39B31V86Lfsr5Caps

/-- One LFSR5 tick (x^5 + x^3 + 1), state packed as `L0 + 2*L1 + 4*L2 + 8*L3 + 16*L4`. -/
def step (s : Nat) : Nat := ((s <<< 1) &&& 0x1e) ||| (((s >>> 4) ^^^ (s >>> 2)) &&& 1)

def iter : Nat → Nat → Nat
  | 0, s => s
  | n+1, s => step (iter n s)

/-- distance (in ticks, 1..31) from state `l` to the next visit of state `1` (= `eq5_1` pattern). -/
def dist (l : Nat) : Nat := ((List.range 31).find? (fun j => iter (j+1) l == 1)).getD 30 + 1

/-! ## (a) bijection + exact period 31 -/

theorem step_zero : step 0 = 0 := by decide
theorem step_range : ∀ s, s < 32 → 0 < s → 0 < step s ∧ step s < 32 := by decide +kernel
theorem step_inj : ∀ a, a < 32 → 0 < a → ∀ b, b < 32 → 0 < b → step a = step b → a = b := by
  decide +kernel
theorem step_surj : ∀ t, t < 32 → 0 < t → ∃ s, s < 32 ∧ 0 < s ∧ step s = t := by decide +kernel
theorem step_never_zero : ∀ n, ∀ s, s < 32 → 0 < s → 0 < iter n s ∧ iter n s < 32 := by
  intro n; induction n with
  | zero => intro s h1 h2; exact ⟨h2, h1⟩
  | succ n ih =>
    intro s h1 h2
    obtain ⟨a, b⟩ := ih s h1 h2
    exact step_range _ b a
theorem orbit_full : ∀ s, s < 32 → 0 < s → ∃ k, k < 31 ∧ iter k 1 = s := by decide +kernel
theorem period_returns : ∀ s, s < 32 → 0 < s → iter 31 s = s := by decide +kernel
theorem period_exact : ∀ k, k < 31 → 0 < k → iter k 1 ≠ 1 := by decide +kernel
theorem orbit_distinct : ∀ i, i < 31 → ∀ j, j < 31 → iter i 1 = iter j 1 → i = j := by decide +kernel

/-- Packaged claim (a): bijection of `{1..31}`, never reaches 0, exact period 31, single full orbit. -/
theorem lfsr5_period31 :
    (∀ s, s < 32 → 0 < s → 0 < step s ∧ step s < 32) ∧
    (∀ a, a < 32 → 0 < a → ∀ b, b < 32 → 0 < b → step a = step b → a = b) ∧
    (∀ t, t < 32 → 0 < t → ∃ s, s < 32 ∧ 0 < s ∧ step s = t) ∧
    iter 31 1 = 1 ∧ (∀ k, k < 31 → 0 < k → iter k 1 ≠ 1) ∧
    (∀ s, s < 32 → 0 < s → ∃ k, k < 31 ∧ iter k 1 = s) :=
  ⟨step_range, step_inj, step_surj, period_returns 1 (by decide) (by decide), period_exact, orbit_full⟩

/-! ## dist facts -/
theorem dist_spec : ∀ l, l < 32 → 0 < l →
    1 ≤ dist l ∧ dist l ≤ 31 ∧ iter (dist l) l = 1 ∧ ∀ j, j < dist l → 0 < j → iter j l ≠ 1 := by
  decide +kernel
theorem dist_one : dist 1 = 31 := by decide +kernel

/-! ## Cap machine (Nat model of `(L, HI)`) -/
structure St where
  l : Nat
  hi : Nat

def tick (s : St) : Option St :=
  if step s.l = 1 then (if s.hi = 0 then none else some ⟨step s.l, s.hi - 1⟩)
  else some ⟨step s.l, s.hi⟩

def runN : Nat → St → Option St
  | 0, s => some s
  | n+1, s => (tick s).bind (runN n)

theorem runN_add (a b : Nat) (s : St) : runN (a + b) s = (runN a s).bind (runN b) := by
  induction a generalizing s with
  | zero => simp [runN]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [runN]
    cases h : tick s with
    | none => simp
    | some s' => simp [ih]

theorem tick_noev (l hi : Nat) (h : step l ≠ 1) : tick ⟨l, hi⟩ = some ⟨step l, hi⟩ := by
  simp [tick, h]
theorem tick_ev0 (l : Nat) (h : step l = 1) : tick ⟨l, 0⟩ = none := by
  simp [tick, h]
theorem tick_evs (l hi : Nat) (h : step l = 1) : tick ⟨l, hi + 1⟩ = some ⟨1, hi⟩ := by
  simp [tick, h]
theorem runN_one (s : St) : runN 1 s = tick s := by
  cases h : tick s <;> simp [runN, h]

theorem noev (l : Nat) (h1 : 0 < l) (h2 : l < 32) (hi : Nat) :
    ∀ j, j < dist l → runN j ⟨l, hi⟩ = some ⟨iter j l, hi⟩ := by
  intro j
  induction j with
  | zero => intro _; simp [runN, iter]
  | succ j ih =>
    intro hj
    have h0 := ih (by omega)
    have hne : step (iter j l) ≠ 1 := (dist_spec l h2 h1).2.2.2 (j+1) hj (by omega)
    rw [runN_add j 1, h0]
    simp only [Option.bind_some]
    rw [runN_one, tick_noev _ _ hne]
    rfl

theorem ev (l : Nat) (h1 : 0 < l) (h2 : l < 32) (hi : Nat) :
    runN (dist l) ⟨l, hi⟩ = if hi = 0 then none else some ⟨1, hi - 1⟩ := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := dist_spec l h2 h1
  obtain ⟨k, hk⟩ : ∃ k, dist l = k + 1 := ⟨dist l - 1, by omega⟩
  have hn := noev l h1 h2 hi k (by omega)
  have e1 : step (iter k l) = 1 := by
    have : iter (k+1) l = 1 := by rw [← hk]; exact hd3
    exact this
  rw [hk, runN_add k 1, hn]
  simp only [Option.bind_some]
  rw [runN_one]
  cases hi with
  | zero => rw [tick_ev0 _ e1]; simp
  | succ hi => rw [tick_evs _ _ e1]; simp

theorem state1_abort : ∀ h : Nat,
    runN (31 * (h+1)) ⟨1, h⟩ = none ∧ ∀ n, n < 31 * (h+1) → runN n ⟨1, h⟩ ≠ none := by
  intro h
  induction h with
  | zero =>
    have e := ev 1 (by decide) (by decide) 0
    rw [dist_one] at e
    refine ⟨by simpa using e, ?_⟩
    intro n hn
    have := noev 1 (by decide) (by decide) 0 n (by rw [dist_one]; omega)
    rw [this]; simp
  | succ h ih =>
    have e := ev 1 (by decide) (by decide) (h+1)
    rw [dist_one] at e
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at e
    refine ⟨?_, ?_⟩
    · rw [show 31 * (h + 1 + 1) = 31 + 31 * (h+1) by omega, runN_add, e, Option.bind_some]
      exact ih.1
    · intro n hn
      by_cases hn31 : n < 31
      · have := noev 1 (by decide) (by decide) (h+1) n (by rw [dist_one]; omega)
        rw [this]; simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = 31 + m := ⟨n - 31, by omega⟩
        rw [runN_add, e, Option.bind_some]
        exact ih.2 m (by omega)

/-- General cap theorem: from `(l, H)` the machine completes exactly `dist l + 31*H - 1` ticks
    and aborts on tick `dist l + 31*H`. -/
theorem abort_general (l : Nat) (h1 : 0 < l) (h2 : l < 32) (H : Nat) :
    runN (dist l + 31 * H) ⟨l, H⟩ = none ∧
    ∀ n, n < dist l + 31 * H → runN n ⟨l, H⟩ ≠ none := by
  have e := ev l h1 h2 H
  cases H with
  | zero =>
    refine ⟨by simpa using e, ?_⟩
    intro n hn
    have := noev l h1 h2 0 n (by omega)
    rw [this]; simp
  | succ h =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at e
    refine ⟨?_, ?_⟩
    · rw [runN_add, e, Option.bind_some]
      exact (state1_abort h).1
    · intro n hn
      by_cases hnd : n < dist l
      · have := noev l h1 h2 (h+1) n hnd
        rw [this]; simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = dist l + m := ⟨n - dist l, by omega⟩
        rw [runN_add, e, Option.bind_some]
        exact (state1_abort h).2 m (by omega)

/-- "Exactly CAP ticks complete; tick CAP+1 aborts" for a concrete initial `(L, HI)`. -/
def ExactCap (L HI CAP : Nat) : Prop :=
  runN CAP ⟨L, HI⟩ ≠ none ∧ runN (CAP + 1) ⟨L, HI⟩ = none

theorem exact_of (L HI CAP : Nat) (h1 : 0 < L) (h2 : L < 32) (h : dist L + 31 * HI = CAP + 1) :
    ExactCap L HI CAP := by
  have ⟨a, b⟩ := abort_general L h1 h2 HI
  rw [h] at a b
  exact ⟨b CAP (by omega), a⟩

/-! ## The init formula quoted in the C header comment holds for EVERY cap -/

/-- `S[k] = iter k 1` -/
def S (k : Nat) : Nat := iter k 1

theorem init_formula_dist : ∀ t1, t1 < 32 → 0 < t1 → dist (S ((31 - t1) % 31)) = t1 := by
  decide +kernel
theorem S_range : ∀ k, k < 31 → 0 < S k ∧ S k < 32 := by decide +kernel

/-- For ALL caps: `HI = CAP/31`, `t1 = CAP%31+1`, `L_init = S[(31-t1)%31]` ⇒ exactly CAP ticks, abort on CAP+1. -/
theorem init_formula_correct (CAP : Nat) :
    ExactCap (S ((31 - (CAP % 31 + 1)) % 31)) (CAP / 31) CAP := by
  have ht : CAP % 31 + 1 < 32 := by omega
  have hl := S_range ((31 - (CAP % 31 + 1)) % 31) (by omega)
  apply exact_of _ _ _ hl.1 hl.2
  rw [init_formula_dist _ ht (by omega)]
  omega

/-! ## Shipped counters (verbatim constants, engine.c lines 374-395; caps from engine.h) -/

/-- `(name, L_init, HI_init, header CAP, HI width in bits)` -/
def shipped : List (String × Nat × Nat × Nat × Nat) := [
  ("PUSH",   12,   51478,  1595840, 16),
  ("BM",     23, 2449032, 75920000, 32),
  ("D19",    24,   19306,   598500, 16),
  ("F9",      5,   18225,   565000, 16),
  ("CLAW",   17,    9177,   284500, 16),
  ("FINB25", 15,  890322, 27600000, 32),
  ("FIN14",  10,  528387, 16380000, 32),
  ("FIN15",   3,  293548,  9100000, 32),
  ("S2Y",     7,   41451,  1285000, 16),
  ("S3LANE",  7,    3951,   122500, 16),
  ("S3MASK", 14,   35903,  1113000, 32)]

/-- Row predicate (projections only, so the kernel needs no auxiliary `match` constants):
    `r = (name, L_init, HI_init, CAP, HI width)`. -/
def rowOk (r : String × Nat × Nat × Nat × Nat) : Bool :=
  decide (0 < r.2.1) && decide (r.2.1 < 32) && decide (r.2.2.1 < 2 ^ r.2.2.2.2) &&
  decide (dist r.2.1 + 31 * r.2.2.1 = r.2.2.2.1 + 1) && decide (r.2.2.1 = r.2.2.2.1 / 31) &&
  decide (r.2.1 = S ((31 - (r.2.2.2.1 % 31 + 1)) % 31))

/-- every shipped counter: `L_init ∈ [1,31]`, `HI < 2^width` (no truncation at INIT_LFSR5), and
    `dist L + 31*HI = CAP + 1`. -/
theorem shipped_arith : shipped.all rowOk = true := by decide +kernel

theorem exact_PUSH   : ExactCap 12 51478 1595840 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_BM     : ExactCap 23 2449032 75920000 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_D19    : ExactCap 24 19306 598500 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_F9     : ExactCap 5 18225 565000 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_CLAW   : ExactCap 17 9177 284500 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_FINB25 : ExactCap 15 890322 27600000 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_FIN14  : ExactCap 10 528387 16380000 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_FIN15  : ExactCap 3 293548 9100000 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_S2Y    : ExactCap 7 41451 1285000 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_S3LANE : ExactCap 7 3951 122500 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)
theorem exact_S3MASK : ExactCap 14 35903 1113000 :=
  exact_of _ _ _ (by decide) (by decide) (by decide +kernel)

/-! ## u16 / u32 `HI` never wraps (faithful `BitVec` machine with `sub16` / `sub32`) -/

structure StB (w : Nat) where
  l : Nat
  hi : BitVec w

def StB.toSt {w} (s : StB w) : St := ⟨s.l, s.hi.toNat⟩

/-- faithful C semantics: `if (HI == 0) abort; HI = sub16/32(HI, 1)` -/
def tickB {w} (s : StB w) : Option (StB w) :=
  if step s.l = 1 then (if s.hi = 0#w then none else some ⟨step s.l, s.hi - 1#w⟩)
  else some ⟨step s.l, s.hi⟩

def runB {w} : Nat → StB w → Option (StB w)
  | 0, s => some s
  | n+1, s => (tickB s).bind (runB n)

theorem dec16 (hi : BitVec 16) (h : hi ≠ 0#16) : (hi - 1#16).toNat = hi.toNat - 1 := by
  have : hi.toNat ≠ 0 := by
    intro h0; apply h; apply BitVec.eq_of_toNat_eq; simpa using h0
  bv_omega
theorem dec32 (hi : BitVec 32) (h : hi ≠ 0#32) : (hi - 1#32).toNat = hi.toNat - 1 := by
  have : hi.toNat ≠ 0 := by
    intro h0; apply h; apply BitVec.eq_of_toNat_eq; simpa using h0
  bv_omega

theorem tickB_sim16 (s : StB 16) :
    (tickB s).map StB.toSt = tick s.toSt := by
  unfold tickB tick StB.toSt
  by_cases h1 : step s.l = 1
  · by_cases h0 : s.hi = 0#16
    · simp [h1, h0]
    · have : s.hi.toNat ≠ 0 := by
        intro hh; apply h0; apply BitVec.eq_of_toNat_eq; simpa using hh
      simp [h1, h0, this, dec16 s.hi h0]
  · simp [h1]

theorem tickB_sim32 (s : StB 32) :
    (tickB s).map StB.toSt = tick s.toSt := by
  unfold tickB tick StB.toSt
  by_cases h1 : step s.l = 1
  · by_cases h0 : s.hi = 0#32
    · simp [h1, h0]
    · have : s.hi.toNat ≠ 0 := by
        intro hh; apply h0; apply BitVec.eq_of_toNat_eq; simpa using hh
      simp [h1, h0, this, dec32 s.hi h0]
  · simp [h1]

theorem runB_sim16 (n : Nat) : ∀ s : StB 16, (runB n s).map StB.toSt = runN n s.toSt := by
  induction n with
  | zero => intro s; simp [runB, runN]
  | succ n ih =>
    intro s
    simp only [runB, runN]
    have := tickB_sim16 s
    cases h : tickB s with
    | none => rw [h] at this; simp at this; simp [← this]
    | some s' =>
      rw [h] at this; simp at this
      simp [← this, ih s']

theorem runB_sim32 (n : Nat) : ∀ s : StB 32, (runB n s).map StB.toSt = runN n s.toSt := by
  induction n with
  | zero => intro s; simp [runB, runN]
  | succ n ih =>
    intro s
    simp only [runB, runN]
    have := tickB_sim32 s
    cases h : tickB s with
    | none => rw [h] at this; simp at this; simp [← this]
    | some s' =>
      rw [h] at this; simp at this
      simp [← this, ih s']

/-- Faithful-hardware version of `ExactCap`: the u16/u32 machine, started at `HI` (which
    must fit the type — checked in `shipped_arith`), completes CAP ticks and aborts on CAP+1. -/
def ExactCapB16 (L HI CAP : Nat) : Prop :=
  (runB CAP (⟨L, BitVec.ofNat 16 HI⟩ : StB 16)).isSome ∧ (runB (CAP+1) (⟨L, BitVec.ofNat 16 HI⟩ : StB 16)).isNone
def ExactCapB32 (L HI CAP : Nat) : Prop :=
  (runB CAP (⟨L, BitVec.ofNat 32 HI⟩ : StB 32)).isSome ∧ (runB (CAP+1) (⟨L, BitVec.ofNat 32 HI⟩ : StB 32)).isNone

theorem hw16 (L HI CAP : Nat) (hHI : HI < 2^16) (h : ExactCap L HI CAP) : ExactCapB16 L HI CAP := by
  have e : (⟨L, BitVec.ofNat 16 HI⟩ : StB 16).toSt = ⟨L, HI⟩ := by
    simp [StB.toSt, Nat.mod_eq_of_lt hHI]
  obtain ⟨a, b⟩ := h
  constructor
  · have := runB_sim16 CAP ⟨L, BitVec.ofNat 16 HI⟩
    rw [e] at this
    cases hr : runB CAP (⟨L, BitVec.ofNat 16 HI⟩ : StB 16) with
    | none => rw [hr] at this; simp at this; exact absurd this.symm a
    | some _ => simp
  · have := runB_sim16 (CAP+1) ⟨L, BitVec.ofNat 16 HI⟩
    rw [e, b] at this
    cases hr : runB (CAP+1) (⟨L, BitVec.ofNat 16 HI⟩ : StB 16) with
    | none => simp
    | some _ => rw [hr] at this; simp at this

theorem hw32 (L HI CAP : Nat) (hHI : HI < 2^32) (h : ExactCap L HI CAP) : ExactCapB32 L HI CAP := by
  have e : (⟨L, BitVec.ofNat 32 HI⟩ : StB 32).toSt = ⟨L, HI⟩ := by
    simp [StB.toSt, Nat.mod_eq_of_lt hHI]
  obtain ⟨a, b⟩ := h
  constructor
  · have := runB_sim32 CAP ⟨L, BitVec.ofNat 32 HI⟩
    rw [e] at this
    cases hr : runB CAP (⟨L, BitVec.ofNat 32 HI⟩ : StB 32) with
    | none => rw [hr] at this; simp at this; exact absurd this.symm a
    | some _ => simp
  · have := runB_sim32 (CAP+1) ⟨L, BitVec.ofNat 32 HI⟩
    rw [e, b] at this
    cases hr : runB (CAP+1) (⟨L, BitVec.ofNat 32 HI⟩ : StB 32) with
    | none => simp
    | some _ => rw [hr] at this; simp at this

/-- The shipped (`V86_USE_B25 = 1`) build has exactly 10 counters: all of the above except `FINB25`. -/
def shippedB25 : List (String × Nat × Nat × Nat × Nat) := shipped.filter (fun x => x.1 != "FINB25")

theorem shippedB25_ten : shippedB25.length = 10 ∧ shipped.length = 11 := by decide +kernel

theorem shipped_arith_b25 : shippedB25.all rowOk = true := by decide +kernel

-- u16 counters: PUSH D19 F9 CLAW S2Y S3LANE
theorem hw_PUSH   : ExactCapB16 12 51478 1595840 := hw16 _ _ _ (by decide) exact_PUSH
theorem hw_D19    : ExactCapB16 24 19306 598500   := hw16 _ _ _ (by decide) exact_D19
theorem hw_F9     : ExactCapB16 5 18225 565000    := hw16 _ _ _ (by decide) exact_F9
theorem hw_CLAW   : ExactCapB16 17 9177 284500    := hw16 _ _ _ (by decide) exact_CLAW
theorem hw_S2Y    : ExactCapB16 7 41451 1285000   := hw16 _ _ _ (by decide) exact_S2Y
theorem hw_S3LANE : ExactCapB16 7 3951 122500     := hw16 _ _ _ (by decide) exact_S3LANE
-- u32 counters: BM FINB25 FIN14 FIN15 S3MASK
theorem hw_BM     : ExactCapB32 23 2449032 75920000   := hw32 _ _ _ (by decide) exact_BM
theorem hw_FINB25 : ExactCapB32 15 890322 27600000    := hw32 _ _ _ (by decide) exact_FINB25
theorem hw_FIN14  : ExactCapB32 10 528387 16380000    := hw32 _ _ _ (by decide) exact_FIN14
theorem hw_FIN15  : ExactCapB32 3 293548 9100000      := hw32 _ _ _ (by decide) exact_FIN15
theorem hw_S3MASK : ExactCapB32 14 35903 1113000      := hw32 _ _ _ (by decide) exact_S3MASK

/-! ## Width side-conditions: where u16 would (or would not) have been enough -/

/-- exact u16 capacity boundary: `CAP/31 ≤ 65535 ↔ CAP ≤ 2,031,615` (header comment says `< 2,031,615`: safe, not tight) -/
theorem u16_capacity_boundary (CAP : Nat) : CAP / 31 < 2^16 ↔ CAP ≤ 2031615 := by omega

/-- u32-HI counters that genuinely NEED u32 (HI ≥ 2^16): BM, FINB25, FIN14, FIN15 — would wrap in u16.
    S3MASK (HI = 35903) would have fit in u16 (u32 is merely conservative there). -/
theorem u32_needed :
    (2449032 ≥ 2^16 ∧ 890322 ≥ 2^16 ∧ 528387 ≥ 2^16 ∧ 293548 ≥ 2^16) ∧ 35903 < 2^16 := by decide
/-- u16 counters all fit with margin: max u16 HI is PUSH = 51478 ≤ 65535. -/
theorem u16_fit : 51478 < 2^16 ∧ 19306 < 2^16 ∧ 18225 < 2^16 ∧ 9177 < 2^16 ∧ 41451 < 2^16 ∧ 3951 < 2^16 := by decide

/-! ## Hard truncation "bug-class" check: a wrongly-initialised L would break the cap -/
/-- Counter-example sanity check: initial `L = 0` is absorbing and never aborts (so `L ≠ 0` is a REQUIRED precondition). -/
theorem zero_state_never_aborts (n : Nat) : runN n ⟨0, 5⟩ ≠ none := by
  have h : ∀ n, runN n ⟨0, 5⟩ = some ⟨0, 5⟩ := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [runN, tick, step_zero, ih]
  rw [h]; simp

/-! ## Axiom audit (every public theorem) -/
#print axioms step_zero
#print axioms step_range
#print axioms step_inj
#print axioms step_surj
#print axioms step_never_zero
#print axioms orbit_full
#print axioms period_returns
#print axioms period_exact
#print axioms orbit_distinct
#print axioms lfsr5_period31
#print axioms dist_spec
#print axioms dist_one
#print axioms runN_add
#print axioms tick_noev
#print axioms tick_ev0
#print axioms tick_evs
#print axioms runN_one
#print axioms noev
#print axioms ev
#print axioms state1_abort
#print axioms abort_general
#print axioms exact_of
#print axioms init_formula_dist
#print axioms S_range
#print axioms init_formula_correct
#print axioms shipped_arith
#print axioms exact_PUSH
#print axioms exact_BM
#print axioms exact_D19
#print axioms exact_F9
#print axioms exact_CLAW
#print axioms exact_FINB25
#print axioms exact_FIN14
#print axioms exact_FIN15
#print axioms exact_S2Y
#print axioms exact_S3LANE
#print axioms exact_S3MASK
#print axioms dec16
#print axioms dec32
#print axioms tickB_sim16
#print axioms tickB_sim32
#print axioms runB_sim16
#print axioms runB_sim32
#print axioms hw16
#print axioms hw32
#print axioms shippedB25_ten
#print axioms shipped_arith_b25
#print axioms hw_PUSH
#print axioms hw_D19
#print axioms hw_F9
#print axioms hw_CLAW
#print axioms hw_S2Y
#print axioms hw_S3LANE
#print axioms hw_BM
#print axioms hw_FINB25
#print axioms hw_FIN14
#print axioms hw_FIN15
#print axioms hw_S3MASK
#print axioms u16_capacity_boundary
#print axioms u32_needed
#print axioms u16_fit
#print axioms zero_state_never_aborts

end Sha256R39B31V86Lfsr5Caps
