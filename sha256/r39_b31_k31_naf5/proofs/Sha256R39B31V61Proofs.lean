/-
Pure-kernel Lean 4 formalization and verification for `190324_W12_E18Z` (`b = 31`, `v6.1`):

  1. Unmodified FIPS-180-4 39-round SHA-256 specification:
     `rotr32`, `S0`, `S1`, `s0`, `s1`, `ch32`, `maj32`, `shaStep`, `expandW39`, `compress39`.
  2. Concrete `190324_W12_E18Z` Steps 0..18 & Schedule Theorem (`v61_190324_steps_0_18_and_schedule`):
     Certifies `dA16 = 0xf9fe0000`, `xA16 = 0x0a020000`, `dA17 = 0`, `xE17 = 0x01053803`,
     `dE17 = 0x00fac803`, `dA18 = 0x80000000`, `dE18 = 0`, `dW18..23 = 0`, `dW24 = 0x06020000`,
     `dW25 = 0`, `dW27 = 0`, `A17[31] = A16[31]`, and `A17[26] = 0`.
  3. Universal & Concrete Hidden Step-18 Highway Carry Laws (`E[18][17] = 0` and `E[18][25] = 0`):
     - `step18_hidden_highway_bit17_law` & `step18_hidden_highway_bit25_law`:
       Universal `BitVec 32` theorems proving that whenever `E18[k] = 0`, `c18[k] = 0`, and
       `xA16[k+1] = 1` with bit-`(k+1)` `dMaj19 = 0`, we have
       `E18[k+1] = A17[k+1] ^^ c18[k+1]` identically for all `w18 : BitVec 32` (`k ∈ {16, 24}`).
     - `v61_190324_hidden_highway_cliffs_cleared`:
       Concrete instantiation on `190324_W12_E18Z` proving `c18 = 0x9e1acfa6`,
       `c18[16] = false`, `c18[17] ^^ A17[17] = false`, `c18[24] = false`,
       `c18[25] ^^ A17[25] = false`, so 100% of `190324` Step-18/19 survivors clear both cliffs.
  4. Exact Algebraic Soundness of Every `v6.1` Branchless & Gate-Slashing Identity:
     - `dc_step_sound` (diff-carry step)
     - `pick_r_bl_sound` (branchless register pick)
     - `s1_epil_x1v_sound` (Stage-1 epilogue `x1v` branchless collapse)
     - `s1_s9_bl_sound` (branchless S9/S10 2-bit sum)
     - `twin_pow2_shifts_sound` (exact `190324` `F0` twin `lo11`/`lo5` & power-of-2 shifts)
     - `dec_cap_4k_init_sound`, `dec_cap_4k_aligned_init_sound`, `dec_cap_4k_sound`
       (exact `DEC_CAP_4K` unary-shift counter semantics & abort iff remaining == 0)
     - `suffix24_equiv_sound` (universal all-input equivalence `compress39_suffix24 = compress39`)
  5. Pure-Kernel Verified Unmodified FIPS-180-4 39-Round SFS Collision Witness on `190324_W12_E18Z`
     (`v61_190324_fips39_sfs_collision_witness`):
     Reconstructed full 16-word `(cv, mL, mR)` lifted from the Tier-1 witness
     (`w11 = 0x54cc4406`, `w18..w25 = [d7114fec, df02286e, 54a077b8, 9e0688ff, fd18e6e9,
     3c44ea33, 66d9e746, 20a2c5dc]`), proving `mL ≠ mR ∧ compress39 cv mL = compress39 cv mR`
     in the pure Lean 4 kernel.

Standalone Lean 4 (zero external dependencies, 0 `sorry`, 0 `native_decide`, 0 `bv_decide`,
only standard Lean core axioms verified via `#print axioms`).
-/
namespace Sha256R39B31V61Proofs

-- ============================================================================
-- SECTION 1: Unmodified FIPS-180-4 39-Round SHA-256 Specification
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

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

structure State8 where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
deriving DecidableEq, Repr

def State8.add (x y : State8) : State8 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d,
   x.e + y.e, x.f + y.f, x.g + y.g, x.h + y.h⟩

structure Msg16 where
  w0  : BitVec 32
  w1  : BitVec 32
  w2  : BitVec 32
  w3  : BitVec 32
  w4  : BitVec 32
  w5  : BitVec 32
  w6  : BitVec 32
  w7  : BitVec 32
  w8  : BitVec 32
  w9  : BitVec 32
  w10 : BitVec 32
  w11 : BitVec 32
  w12 : BitVec 32
  w13 : BitVec 32
  w14 : BitVec 32
  w15 : BitVec 32
deriving DecidableEq, Repr

structure Sched39 where
  w0  : BitVec 32
  w1  : BitVec 32
  w2  : BitVec 32
  w3  : BitVec 32
  w4  : BitVec 32
  w5  : BitVec 32
  w6  : BitVec 32
  w7  : BitVec 32
  w8  : BitVec 32
  w9  : BitVec 32
  w10 : BitVec 32
  w11 : BitVec 32
  w12 : BitVec 32
  w13 : BitVec 32
  w14 : BitVec 32
  w15 : BitVec 32
  w16 : BitVec 32
  w17 : BitVec 32
  w18 : BitVec 32
  w19 : BitVec 32
  w20 : BitVec 32
  w21 : BitVec 32
  w22 : BitVec 32
  w23 : BitVec 32
  w24 : BitVec 32
  w25 : BitVec 32
  w26 : BitVec 32
  w27 : BitVec 32
  w28 : BitVec 32
  w29 : BitVec 32
  w30 : BitVec 32
  w31 : BitVec 32
  w32 : BitVec 32
  w33 : BitVec 32
  w34 : BitVec 32
  w35 : BitVec 32
  w36 : BitVec 32
  w37 : BitVec 32
  w38 : BitVec 32
deriving DecidableEq

def schedNext (w2 w7 w15 w16 : BitVec 32) : BitVec 32 :=
  s1 w2 + w7 + s0 w15 + w16

def expandW39 (m : Msg16) : Sched39 :=
  let w16 := schedNext m.w14 m.w9  m.w1  m.w0
  let w17 := schedNext m.w15 m.w10 m.w2  m.w1
  let w18 := schedNext w16   m.w11 m.w3  m.w2
  let w19 := schedNext w17   m.w12 m.w4  m.w3
  let w20 := schedNext w18   m.w13 m.w5  m.w4
  let w21 := schedNext w19   m.w14 m.w6  m.w5
  let w22 := schedNext w20   m.w15 m.w7  m.w6
  let w23 := schedNext w21   w16   m.w8  m.w7
  let w24 := schedNext w22   w17   m.w9  m.w8
  let w25 := schedNext w23   w18   m.w10 m.w9
  let w26 := schedNext w24   w19   m.w11 m.w10
  let w27 := schedNext w25   w20   m.w12 m.w11
  let w28 := schedNext w26   w21   m.w13 m.w12
  let w29 := schedNext w27   w22   m.w14 m.w13
  let w30 := schedNext w28   w23   m.w15 m.w14
  let w31 := schedNext w29   w24   w16   m.w15
  let w32 := schedNext w30   w25   w17   w16
  let w33 := schedNext w31   w26   w18   w17
  let w34 := schedNext w32   w27   w19   w18
  let w35 := schedNext w33   w28   w20   w19
  let w36 := schedNext w34   w29   w21   w20
  let w37 := schedNext w35   w30   w22   w21
  let w38 := schedNext w36   w31   w23   w22
  ⟨m.w0, m.w1, m.w2, m.w3, m.w4, m.w5, m.w6, m.w7,
   m.w8, m.w9, m.w10, m.w11, m.w12, m.w13, m.w14, m.w15,
   w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26,
   w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38⟩

def shaStep (st : State8) (k w : BitVec 32) : State8 :=
  let t1 := st.h + S1 st.e + ch32 st.e st.f st.g + k + w
  let t2 := S0 st.a + maj32 st.a st.b st.c
  ⟨t1 + t2, st.a, st.b, st.c, st.d + t1, st.e, st.f, st.g⟩

def runSteps0To14 (cv : State8)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 : BitVec 32) : State8 :=
  let s0  := shaStep cv  0x428a2f98#32 w0
  let s1  := shaStep s0  0x71374491#32 w1
  let s2  := shaStep s1  0xb5c0fbcf#32 w2
  let s3  := shaStep s2  0xe9b5dba5#32 w3
  let s4  := shaStep s3  0x3956c25b#32 w4
  let s5  := shaStep s4  0x59f111f1#32 w5
  let s6  := shaStep s5  0x923f82a4#32 w6
  let s7  := shaStep s6  0xab1c5ed5#32 w7
  let s8  := shaStep s7  0xd807aa98#32 w8
  let s9  := shaStep s8  0x12835b01#32 w9
  let s10 := shaStep s9  0x243185be#32 w10
  let s11 := shaStep s10 0x550c7dc3#32 w11
  let s12 := shaStep s11 0x72be5d74#32 w12
  let s13 := shaStep s12 0x80deb1fe#32 w13
  shaStep s13 0x9bdc06a7#32 w14

def runSteps0To17 (cv : State8) (W : Sched39) : State8 :=
  let s14 := runSteps0To14 cv W.w0 W.w1 W.w2 W.w3 W.w4 W.w5 W.w6 W.w7
                              W.w8 W.w9 W.w10 W.w11 W.w12 W.w13 W.w14
  let s15 := shaStep s14 0xc19bf174#32 W.w15
  let s16 := shaStep s15 0xe49b69c1#32 W.w16
  shaStep s16 0xefbe4786#32 W.w17

def runSteps0To18 (cv : State8) (W : Sched39) : State8 :=
  shaStep (runSteps0To17 cv W) 0x0fc19dc6#32 W.w18

def runSteps15To38 (s14 : State8)
    (w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
     w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 : BitVec 32) : State8 :=
  let s15 := shaStep s14 0xc19bf174#32 w15
  let s16 := shaStep s15 0xe49b69c1#32 w16
  let s17 := shaStep s16 0xefbe4786#32 w17
  let s18 := shaStep s17 0x0fc19dc6#32 w18
  let s19 := shaStep s18 0x240ca1cc#32 w19
  let s20 := shaStep s19 0x2de92c6f#32 w20
  let s21 := shaStep s20 0x4a7484aa#32 w21
  let s22 := shaStep s21 0x5cb0a9dc#32 w22
  let s23 := shaStep s22 0x76f988da#32 w23
  let s24 := shaStep s23 0x983e5152#32 w24
  let s25 := shaStep s24 0xa831c66d#32 w25
  let s26 := shaStep s25 0xb00327c8#32 w26
  let s27 := shaStep s26 0xbf597fc7#32 w27
  let s28 := shaStep s27 0xc6e00bf3#32 w28
  let s29 := shaStep s28 0xd5a79147#32 w29
  let s30 := shaStep s29 0x06ca6351#32 w30
  let s31 := shaStep s30 0x14292967#32 w31
  let s32 := shaStep s31 0x27b70a85#32 w32
  let s33 := shaStep s32 0x2e1b2138#32 w33
  let s34 := shaStep s33 0x4d2c6dfc#32 w34
  let s35 := shaStep s34 0x53380d13#32 w35
  let s36 := shaStep s35 0x650a7354#32 w36
  let s37 := shaStep s36 0x766a0abb#32 w37
  shaStep s37 0x81c2c92e#32 w38

def compress39 (cv : State8) (m : Msg16) : State8 :=
  let W := expandW39 m
  let s14 := runSteps0To14 cv m.w0 m.w1 m.w2 m.w3 m.w4 m.w5 m.w6 m.w7
                              m.w8 m.w9 m.w10 m.w11 m.w12 m.w13 m.w14
  let s38 := runSteps15To38 s14
    W.w15 W.w16 W.w17 W.w18 W.w19 W.w20 W.w21 W.w22 W.w23 W.w24 W.w25 W.w26
    W.w27 W.w28 W.w29 W.w30 W.w31 W.w32 W.w33 W.w34 W.w35 W.w36 W.w37 W.w38
  cv.add s38

-- ============================================================================
-- SECTION 2: Concrete `190324_W12_E18Z` Steps 0..18 & Schedule Theorem
-- ============================================================================

def cv_190324 : State8 :=
  ⟨0xd7676048#32, 0x023a5374#32, 0x1649b6af#32, 0x3ae22b95#32,
   0x3646926a#32, 0xb7613125#32, 0x273ba9c7#32, 0xdf3dcd00#32⟩

def mL_190324 : Msg16 :=
  ⟨0xb4eefe1c#32, 0xfb917431#32, 0x29b10c0e#32, 0x00000000#32,
   0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
   0x4bc9afd3#32, 0x71359d55#32, 0x80000408#32, 0x54cc4406#32,
   0x31a6d998#32, 0xe4051674#32, 0xc9a01073#32, 0xa720efdc#32⟩

def mR_190324 : Msg16 :=
  ⟨0xb4eefe1c#32, 0xfb917431#32, 0x29b10c0e#32, 0x00000000#32,
   0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
   0xcbc9afd3#32, 0x6035bd55#32, 0x00000408#32, 0x40c80eae#32,
   0x31868998#32, 0xe4051674#32, 0xc9a01073#32, 0xa720efdc#32⟩

def st17L_190324 : State8 :=
  ⟨0xc23b42b3#32, 0xcd420365#32, 0x16dfa319#32, 0x305a4209#32,
   0xa43dfa5c#32, 0x64ada895#32, 0x2d879805#32, 0xab3e0ba8#32⟩

def st17R_190324 : State8 :=
  ⟨0xc23b42b3#32, 0xc7400365#32, 0x36d3a159#32, 0xb0524249#32,
   0xa538c25f#32, 0x64adaa95#32, 0x0d879805#32, 0xab3e0ba9#32⟩

theorem v61_190324_st17_eval :
    let WL := expandW39 mL_190324
    let WR := expandW39 mR_190324
    runSteps0To17 cv_190324 WL = st17L_190324 ∧
    runSteps0To17 cv_190324 WR = st17R_190324 ∧
    WL.w16 = 0x51b403db#32 ∧ WR.w16 = 0x40b423db#32 ∧
    WL.w17 = 0x4034517d#32 ∧ WR.w17 = 0xc034517d#32 ∧
    WL.w18 = 0x00000000#32 ∧ WR.w18 = 0x00000000#32 ∧
    WL.w19 = 0xd427dea0#32 ∧ WR.w19 = 0xd427dea0#32 ∧
    WL.w20 = 0xe4051674#32 ∧ WR.w20 = 0xe4051674#32 ∧
    WL.w21 = 0xde5189d3#32 ∧ WR.w21 = 0xde5189d3#32 ∧
    WL.w22 = 0xd0eedfa3#32 ∧ WR.w22 = 0xd0eedfa3#32 ∧
    WL.w23 = 0x0bb278b2#32 ∧ WR.w23 = 0x0bb278b2#32 ∧
    WL.w24 = 0x03a1300a#32 ∧ WR.w24 = 0x09a3300a#32 ∧
    WL.w25 = 0xe485660f#32 ∧ WR.w25 = 0xe485660f#32 ∧
    WL.w26 = 0x295e11cb#32 ∧ WR.w26 = 0x296111cb#32 ∧
    WL.w27 = 0xd90224ee#32 ∧ WR.w27 = 0xd90224ee#32 := by
  have hwL_16 : schedNext 0xc9a01073#32 0x71359d55#32 0xfb917431#32 0xb4eefe1c#32 = 0x51b403db#32 := rfl
  have hwR_16 : schedNext 0xc9a01073#32 0x6035bd55#32 0xfb917431#32 0xb4eefe1c#32 = 0x40b423db#32 := rfl
  have hwL_17 : schedNext 0xa720efdc#32 0x80000408#32 0x29b10c0e#32 0xfb917431#32 = 0x4034517d#32 := rfl
  have hwR_17 : schedNext 0xa720efdc#32 0x00000408#32 0x29b10c0e#32 0xfb917431#32 = 0xc034517d#32 := rfl
  have hwL_18 : schedNext 0x51b403db#32 0x54cc4406#32 0x00000000#32 0x29b10c0e#32 = 0x00000000#32 := rfl
  have hwR_18 : schedNext 0x40b423db#32 0x40c80eae#32 0x00000000#32 0x29b10c0e#32 = 0x00000000#32 := rfl
  have hwL_19 : schedNext 0x4034517d#32 0x31a6d998#32 0x00000000#32 0x00000000#32 = 0xd427dea0#32 := rfl
  have hwR_19 : schedNext 0xc034517d#32 0x31868998#32 0x00000000#32 0x00000000#32 = 0xd427dea0#32 := rfl
  have hwL_20 : schedNext 0x00000000#32 0xe4051674#32 0x00000000#32 0x00000000#32 = 0xe4051674#32 := rfl
  have hwL_21 : schedNext 0xd427dea0#32 0xc9a01073#32 0x00000000#32 0x00000000#32 = 0xde5189d3#32 := rfl
  have hwL_22 : schedNext 0xe4051674#32 0xa720efdc#32 0x00000000#32 0x00000000#32 = 0xd0eedfa3#32 := rfl
  have hwL_23 : schedNext 0xde5189d3#32 0x51b403db#32 0x4bc9afd3#32 0x00000000#32 = 0x0bb278b2#32 := rfl
  have hwR_23 : schedNext 0xde5189d3#32 0x40b423db#32 0xcbc9afd3#32 0x00000000#32 = 0x0bb278b2#32 := rfl
  have hwL_24 : schedNext 0xd0eedfa3#32 0x4034517d#32 0x71359d55#32 0x4bc9afd3#32 = 0x03a1300a#32 := rfl
  have hwR_24 : schedNext 0xd0eedfa3#32 0xc034517d#32 0x6035bd55#32 0xcbc9afd3#32 = 0x09a3300a#32 := rfl
  have hwL_25 : schedNext 0x0bb278b2#32 0x00000000#32 0x80000408#32 0x71359d55#32 = 0xe485660f#32 := rfl
  have hwR_25 : schedNext 0x0bb278b2#32 0x00000000#32 0x00000408#32 0x6035bd55#32 = 0xe485660f#32 := rfl
  have hwL_26 : schedNext 0x03a1300a#32 0xd427dea0#32 0x54cc4406#32 0x80000408#32 = 0x295e11cb#32 := rfl
  have hwR_26 : schedNext 0x09a3300a#32 0xd427dea0#32 0x40c80eae#32 0x00000408#32 = 0x296111cb#32 := rfl
  have hwL_27 : schedNext 0xe485660f#32 0xe4051674#32 0x31a6d998#32 0x54cc4406#32 = 0xd90224ee#32 := rfl
  have hwR_27 : schedNext 0xe485660f#32 0xe4051674#32 0x31868998#32 0x40c80eae#32 = 0xd90224ee#32 := rfl
  have hsL_0  : shaStep ⟨0xd7676048#32, 0x023a5374#32, 0x1649b6af#32, 0x3ae22b95#32, 0x3646926a#32, 0xb7613125#32, 0x273ba9c7#32, 0xdf3dcd00#32⟩ 0x428a2f98#32 0xb4eefe1c#32 = ⟨0x9590ceb9#32, 0xd7676048#32, 0x023a5374#32, 0x1649b6af#32, 0x0fe9476e#32, 0x3646926a#32, 0xb7613125#32, 0x273ba9c7#32⟩ := rfl
  have hsL_1  : shaStep ⟨0x9590ceb9#32, 0xd7676048#32, 0x023a5374#32, 0x1649b6af#32, 0x0fe9476e#32, 0x3646926a#32, 0xb7613125#32, 0x273ba9c7#32⟩ 0x71374491#32 0xfb917431#32 = ⟨0xd667401c#32, 0x9590ceb9#32, 0xd7676048#32, 0x023a5374#32, 0x01ec3ad5#32, 0x0fe9476e#32, 0x3646926a#32, 0xb7613125#32⟩ := rfl
  have hsL_2  : shaStep ⟨0xd667401c#32, 0x9590ceb9#32, 0xd7676048#32, 0x023a5374#32, 0x01ec3ad5#32, 0x0fe9476e#32, 0x3646926a#32, 0xb7613125#32⟩ 0xb5c0fbcf#32 0x29b10c0e#32 = ⟨0x475ef3d8#32, 0xd667401c#32, 0x9590ceb9#32, 0xd7676048#32, 0xc9b2f6d0#32, 0x01ec3ad5#32, 0x0fe9476e#32, 0x3646926a#32⟩ := rfl
  have hsL_3  : shaStep ⟨0x475ef3d8#32, 0xd667401c#32, 0x9590ceb9#32, 0xd7676048#32, 0xc9b2f6d0#32, 0x01ec3ad5#32, 0x0fe9476e#32, 0x3646926a#32⟩ 0xe9b5dba5#32 0x00000000#32 = ⟨0x345be1a2#32, 0x475ef3d8#32, 0xd667401c#32, 0x9590ceb9#32, 0x3f919836#32, 0xc9b2f6d0#32, 0x01ec3ad5#32, 0x0fe9476e#32⟩ := rfl
  have hsL_4  : shaStep ⟨0x345be1a2#32, 0x475ef3d8#32, 0xd667401c#32, 0x9590ceb9#32, 0x3f919836#32, 0xc9b2f6d0#32, 0x01ec3ad5#32, 0x0fe9476e#32⟩ 0x3956c25b#32 0x00000000#32 = ⟨0xb0141fe4#32, 0x345be1a2#32, 0x475ef3d8#32, 0xd667401c#32, 0xffc33a9f#32, 0x3f919836#32, 0xc9b2f6d0#32, 0x01ec3ad5#32⟩ := rfl
  have hsL_5  : shaStep ⟨0xb0141fe4#32, 0x345be1a2#32, 0x475ef3d8#32, 0xd667401c#32, 0xffc33a9f#32, 0x3f919836#32, 0xc9b2f6d0#32, 0x01ec3ad5#32⟩ 0x59f111f1#32 0x00000000#32 = ⟨0x20eaee07#32, 0xb0141fe4#32, 0x345be1a2#32, 0x475ef3d8#32, 0x3f9424aa#32, 0xffc33a9f#32, 0x3f919836#32, 0xc9b2f6d0#32⟩ := rfl
  have hsL_6  : shaStep ⟨0x20eaee07#32, 0xb0141fe4#32, 0x345be1a2#32, 0x475ef3d8#32, 0x3f9424aa#32, 0xffc33a9f#32, 0x3f919836#32, 0xc9b2f6d0#32⟩ 0x923f82a4#32 0x00000000#32 = ⟨0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0x345be1a2#32, 0xda7f1cf3#32, 0x3f9424aa#32, 0xffc33a9f#32, 0x3f919836#32⟩ := rfl
  have hsL_7  : shaStep ⟨0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0x345be1a2#32, 0xda7f1cf3#32, 0x3f9424aa#32, 0xffc33a9f#32, 0x3f919836#32⟩ 0xab1c5ed5#32 0x00000000#32 = ⟨0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0xcd3ac9d8#32, 0xda7f1cf3#32, 0x3f9424aa#32, 0xffc33a9f#32⟩ := rfl
  have hsL_8  : shaStep ⟨0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0xcd3ac9d8#32, 0xda7f1cf3#32, 0x3f9424aa#32, 0xffc33a9f#32⟩ 0xd807aa98#32 0x4bc9afd3#32 = ⟨0x44f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0x93b081f8#32, 0xcd3ac9d8#32, 0xda7f1cf3#32, 0x3f9424aa#32⟩ := rfl
  have hsR_8  : shaStep ⟨0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0xcd3ac9d8#32, 0xda7f1cf3#32, 0x3f9424aa#32, 0xffc33a9f#32⟩ 0xd807aa98#32 0xcbc9afd3#32 = ⟨0xc4f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0x13b081f8#32, 0xcd3ac9d8#32, 0xda7f1cf3#32, 0x3f9424aa#32⟩ := rfl
  have hsL_9  : shaStep ⟨0x44f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0x93b081f8#32, 0xcd3ac9d8#32, 0xda7f1cf3#32, 0x3f9424aa#32⟩ 0x12835b01#32 0x71359d55#32 = ⟨0x73c8d62f#32, 0x44f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0xb2d3f140#32, 0x93b081f8#32, 0xcd3ac9d8#32, 0xda7f1cf3#32⟩ := rfl
  have hsR_9  : shaStep ⟨0xc4f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0x13b081f8#32, 0xcd3ac9d8#32, 0xda7f1cf3#32, 0x3f9424aa#32⟩ 0x12835b01#32 0x6035bd55#32 = ⟨0x84bcf3ef#32, 0xc4f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0xa3c41100#32, 0x13b081f8#32, 0xcd3ac9d8#32, 0xda7f1cf3#32⟩ := rfl
  have hsL_10 : shaStep ⟨0x73c8d62f#32, 0x44f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0xb2d3f140#32, 0x93b081f8#32, 0xcd3ac9d8#32, 0xda7f1cf3#32⟩ 0x243185be#32 0x80000408#32 = ⟨0x6158f41e#32, 0x73c8d62f#32, 0x44f877b9#32, 0xf0b4f3e8#32, 0x78c59f89#32, 0xb2d3f140#32, 0x93b081f8#32, 0xcd3ac9d8#32⟩ := rfl
  have hsR_10 : shaStep ⟨0x84bcf3ef#32, 0xc4f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0xa3c41100#32, 0x13b081f8#32, 0xcd3ac9d8#32, 0xda7f1cf3#32⟩ 0x243185be#32 0x00000408#32 = ⟨0x6158f41f#32, 0x84bcf3ef#32, 0xc4f877b9#32, 0xf0b4f3e8#32, 0xe636123e#32, 0xa3c41100#32, 0x13b081f8#32, 0xcd3ac9d8#32⟩ := rfl
  have hsL_11 : shaStep ⟨0x6158f41e#32, 0x73c8d62f#32, 0x44f877b9#32, 0xf0b4f3e8#32, 0x78c59f89#32, 0xb2d3f140#32, 0x93b081f8#32, 0xcd3ac9d8#32⟩ 0x550c7dc3#32 0x54cc4406#32 = ⟨0x9e572c06#32, 0x6158f41e#32, 0x73c8d62f#32, 0x44f877b9#32, 0xd1bddb6a#32, 0x78c59f89#32, 0xb2d3f140#32, 0x93b081f8#32⟩ := rfl
  have hsR_11 : shaStep ⟨0x6158f41f#32, 0x84bcf3ef#32, 0xc4f877b9#32, 0xf0b4f3e8#32, 0xe636123e#32, 0xa3c41100#32, 0x13b081f8#32, 0xcd3ac9d8#32⟩ 0x550c7dc3#32 0x40c80eae#32 = ⟨0x9e572c06#32, 0x6158f41f#32, 0x84bcf3ef#32, 0xc4f877b9#32, 0xae95ddea#32, 0xe636123e#32, 0xa3c41100#32, 0x13b081f8#32⟩ := rfl
  have hsL_12 : shaStep ⟨0x9e572c06#32, 0x6158f41e#32, 0x73c8d62f#32, 0x44f877b9#32, 0xd1bddb6a#32, 0x78c59f89#32, 0xb2d3f140#32, 0x93b081f8#32⟩ 0x72be5d74#32 0x31a6d998#32 = ⟨0xd2390199#32, 0x9e572c06#32, 0x6158f41e#32, 0x73c8d62f#32, 0x08c76183#32, 0xd1bddb6a#32, 0x78c59f89#32, 0xb2d3f140#32⟩ := rfl
  have hsR_12 : shaStep ⟨0x9e572c06#32, 0x6158f41f#32, 0x84bcf3ef#32, 0xc4f877b9#32, 0xae95ddea#32, 0xe636123e#32, 0xa3c41100#32, 0x13b081f8#32⟩ 0x72be5d74#32 0x31868998#32 = ⟨0xdbb90199#32, 0x9e572c06#32, 0x6158f41f#32, 0x84bcf3ef#32, 0x81436182#32, 0xae95ddea#32, 0xe636123e#32, 0xa3c41100#32⟩ := rfl
  have hsL_13 : shaStep ⟨0xd2390199#32, 0x9e572c06#32, 0x6158f41e#32, 0x73c8d62f#32, 0x08c76183#32, 0xd1bddb6a#32, 0x78c59f89#32, 0xb2d3f140#32⟩ 0x80deb1fe#32 0xe4051674#32 = ⟨0x56d038ae#32, 0xd2390199#32, 0x9e572c06#32, 0x6158f41e#32, 0x5bf933d9#32, 0x08c76183#32, 0xd1bddb6a#32, 0x78c59f89#32⟩ := rfl
  have hsR_13 : shaStep ⟨0xdbb90199#32, 0x9e572c06#32, 0x6158f41f#32, 0x84bcf3ef#32, 0x81436182#32, 0xae95ddea#32, 0xe636123e#32, 0xa3c41100#32⟩ 0x80deb1fe#32 0xe4051674#32 = ⟨0x044330b9#32, 0xdbb90199#32, 0x9e572c06#32, 0x6158f41f#32, 0x0f8005c9#32, 0x81436182#32, 0xae95ddea#32, 0xe636123e#32⟩ := rfl
  have hsL_14 : shaStep ⟨0x56d038ae#32, 0xd2390199#32, 0x9e572c06#32, 0x6158f41e#32, 0x5bf933d9#32, 0x08c76183#32, 0xd1bddb6a#32, 0x78c59f89#32⟩ 0x9bdc06a7#32 0xc9a01073#32 = ⟨0x305a4209#32, 0x56d038ae#32, 0xd2390199#32, 0x9e572c06#32, 0xab3e0ba8#32, 0x5bf933d9#32, 0x08c76183#32, 0xd1bddb6a#32⟩ := rfl
  have hsR_14 : shaStep ⟨0x044330b9#32, 0xdbb90199#32, 0x9e572c06#32, 0x6158f41f#32, 0x0f8005c9#32, 0x81436182#32, 0xae95ddea#32, 0xe636123e#32⟩ 0x9bdc06a7#32 0xc9a01073#32 = ⟨0xb0524249#32, 0x044330b9#32, 0xdbb90199#32, 0x9e572c06#32, 0xab3e0ba9#32, 0x0f8005c9#32, 0x81436182#32, 0xae95ddea#32⟩ := rfl
  have hsL_15 : shaStep ⟨0x305a4209#32, 0x56d038ae#32, 0xd2390199#32, 0x9e572c06#32, 0xab3e0ba8#32, 0x5bf933d9#32, 0x08c76183#32, 0xd1bddb6a#32⟩ 0xc19bf174#32 0xa720efdc#32 = ⟨0x16dfa319#32, 0x305a4209#32, 0x56d038ae#32, 0xd2390199#32, 0x2d879805#32, 0xab3e0ba8#32, 0x5bf933d9#32, 0x08c76183#32⟩ := rfl
  have hsR_15 : shaStep ⟨0xb0524249#32, 0x044330b9#32, 0xdbb90199#32, 0x9e572c06#32, 0xab3e0ba9#32, 0x0f8005c9#32, 0x81436182#32, 0xae95ddea#32⟩ 0xc19bf174#32 0xa720efdc#32 = ⟨0x36d3a159#32, 0xb0524249#32, 0x044330b9#32, 0xdbb90199#32, 0x0d879805#32, 0xab3e0ba9#32, 0x0f8005c9#32, 0x81436182#32⟩ := rfl
  have hsL_16 : shaStep ⟨0x16dfa319#32, 0x305a4209#32, 0x56d038ae#32, 0xd2390199#32, 0x2d879805#32, 0xab3e0ba8#32, 0x5bf933d9#32, 0x08c76183#32⟩ 0xe49b69c1#32 0x51b403db#32 = ⟨0xcd420365#32, 0x16dfa319#32, 0x305a4209#32, 0x56d038ae#32, 0x64ada895#32, 0x2d879805#32, 0xab3e0ba8#32, 0x5bf933d9#32⟩ := rfl
  have hsR_16 : shaStep ⟨0x36d3a159#32, 0xb0524249#32, 0x044330b9#32, 0xdbb90199#32, 0x0d879805#32, 0xab3e0ba9#32, 0x0f8005c9#32, 0x81436182#32⟩ 0xe49b69c1#32 0x40b423db#32 = ⟨0xc7400365#32, 0x36d3a159#32, 0xb0524249#32, 0x044330b9#32, 0x64adaa95#32, 0x0d879805#32, 0xab3e0ba9#32, 0x0f8005c9#32⟩ := rfl
  have hsL_17 : shaStep ⟨0xcd420365#32, 0x16dfa319#32, 0x305a4209#32, 0x56d038ae#32, 0x64ada895#32, 0x2d879805#32, 0xab3e0ba8#32, 0x5bf933d9#32⟩ 0xefbe4786#32 0x4034517d#32 = st17L_190324 := rfl
  have hsR_17 : shaStep ⟨0xc7400365#32, 0x36d3a159#32, 0xb0524249#32, 0x044330b9#32, 0x64adaa95#32, 0x0d879805#32, 0xab3e0ba9#32, 0x0f8005c9#32⟩ 0xefbe4786#32 0xc034517d#32 = st17R_190324 := rfl
  dsimp only [expandW39, runSteps0To17, runSteps0To14, cv_190324, mL_190324, mR_190324]
  rw [hwL_16, hwR_16, hwL_17, hwR_17, hwL_18, hwR_18, hwL_19, hwR_19,
      hwL_20, hwL_21, hwL_22, hwL_23, hwR_23, hwL_24, hwR_24, hwL_25, hwR_25,
      hwL_26, hwR_26, hwL_27, hwR_27,
      hsL_0, hsL_1, hsL_2, hsL_3, hsL_4, hsL_5, hsL_6, hsL_7,
      hsL_8, hsR_8, hsL_9, hsR_9, hsL_10, hsR_10, hsL_11, hsR_11,
      hsL_12, hsR_12, hsL_13, hsR_13, hsL_14, hsR_14, hsL_15, hsR_15,
      hsL_16, hsR_16, hsL_17, hsR_17]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem v61_190324_steps_0_18_and_schedule :
    let WL := expandW39 mL_190324
    let WR := expandW39 mR_190324
    let s17L := runSteps0To17 cv_190324 WL
    let s17R := runSteps0To17 cv_190324 WR
    let s18L := runSteps0To18 cv_190324 WL
    let s18R := runSteps0To18 cv_190324 WR
    (s17R.b - s17L.b = 0xf9fe0000#32) ∧
    (s17L.b ^^^ s17R.b = 0x0a020000#32) ∧
    (s17R.a - s17L.a = 0x00000000#32) ∧
    (s17L.e ^^^ s17R.e = 0x01053803#32) ∧
    (s17R.e - s17L.e = 0x00fac803#32) ∧
    (s18R.a - s18L.a = 0x80000000#32) ∧
    (s18R.e - s18L.e = 0x00000000#32) ∧
    (WR.w18 - WL.w18 = 0x00000000#32) ∧
    (WR.w19 - WL.w19 = 0x00000000#32) ∧
    (WR.w20 - WL.w20 = 0x00000000#32) ∧
    (WR.w21 - WL.w21 = 0x00000000#32) ∧
    (WR.w22 - WL.w22 = 0x00000000#32) ∧
    (WR.w23 - WL.w23 = 0x00000000#32) ∧
    (WR.w24 - WL.w24 = 0x06020000#32) ∧
    (WR.w25 - WL.w25 = 0x00000000#32) ∧
    (WR.w27 - WL.w27 = 0x00000000#32) ∧
    (s17L.a.getLsbD 31 = s17L.b.getLsbD 31) ∧
    (s17L.a.getLsbD 26 = false) := by
  dsimp only [runSteps0To18]
  rcases v61_190324_st17_eval with
    ⟨hs17L, hs17R, _, _, _, _, hw18L, hw18R, hw19L, hw19R, hw20L, hw20R,
     hw21L, hw21R, hw22L, hw22R, hw23L, hw23R, hw24L, hw24R, hw25L, hw25R,
     _, _, hw27L, hw27R⟩
  rw [hs17L, hs17R, hw18L, hw18R, hw19L, hw19R, hw20L, hw20R,
      hw21L, hw21R, hw22L, hw22R, hw23L, hw23R, hw24L, hw24R,
      hw25L, hw25R, hw27L, hw27R]
  have hsL_18 : shaStep st17L_190324 0x0fc19dc6#32 0x00000000#32 =
      ⟨0xdf1dc136#32, 0xc23b42b3#32, 0xcd420365#32, 0x16dfa319#32,
       0x4102f190#32, 0xa43dfa5c#32, 0x64ada895#32, 0x2d879805#32⟩ := rfl
  have hsR_18 : shaStep st17R_190324 0x0fc19dc6#32 0x00000000#32 =
      ⟨0x5f1dc136#32, 0xc23b42b3#32, 0xc7400365#32, 0x36d3a159#32,
       0x4102f190#32, 0xa538c25f#32, 0x64adaa95#32, 0x0d879805#32⟩ := rfl
  rw [hsL_18, hsR_18]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- SECTION 3: Both Hidden Step-18 Highway Carry Laws (`E[18][17]=0`, `E[18][25]=0`)
-- ============================================================================

private theorem nat_testBit_eq_div_mod (n k : Nat) :
    n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have h2 : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
  rcases h2 with h | h <;> simp [h]

private theorem nat_mod_two_pow_succ_lt_of_testBit_false (n k : Nat)
    (h : n.testBit k = false) : n % 2 ^ (k + 1) < 2 ^ k := by
  rw [nat_testBit_eq_div_mod] at h
  have h0 : (n / 2 ^ k) % 2 = 0 := by
    have h2 : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · exact h0
    · simp [h1] at h
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : (n % (2 ^ k * 2)) / 2 ^ k = (n / 2 ^ k) % 2 := by
    rw [Nat.mod_mul_right_div_self]
  have hdiv0 : (n % 2 ^ (k + 1)) / 2 ^ k = 0 := by
    rw [hpow, hdiv, h0]
  have hsplit := Nat.div_add_mod (n % 2 ^ (k + 1)) (2 ^ k)
  rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hsplit
  have hlt := Nat.mod_lt (n % 2 ^ (k + 1)) hpos
  omega

private theorem nat_add_div_two_pow_of_carry_blocked (a b k : Nat)
    (ha : a.testBit k = false) (hb : b.testBit k = false) :
    (a + b) / 2 ^ (k + 1) = a / 2 ^ (k + 1) + b / 2 ^ (k + 1) := by
  have hpa : a % 2 ^ (k + 1) < 2 ^ k := nat_mod_two_pow_succ_lt_of_testBit_false a k ha
  have hpb : b % 2 ^ (k + 1) < 2 ^ k := nat_mod_two_pow_succ_lt_of_testBit_false b k hb
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have hsum_lt : a % 2 ^ (k + 1) + b % 2 ^ (k + 1) < 2 ^ (k + 1) := by omega
  have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  have hdecomp : a + b = (a % 2 ^ (k + 1) + b % 2 ^ (k + 1)) +
      2 ^ (k + 1) * (a / 2 ^ (k + 1) + b / 2 ^ (k + 1)) := by
    have ha_eq := Nat.div_add_mod a (2 ^ (k + 1))
    have hb_eq := Nat.div_add_mod b (2 ^ (k + 1))
    rw [Nat.mul_add]
    omega
  rw [hdecomp, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hsum_lt, Nat.zero_add]

theorem bv32_add_getLsbD_succ_of_both_false (x c : BitVec 32) (k : Nat)
    (hk : k + 1 < 32)
    (hx : x.getLsbD k = false)
    (hc : c.getLsbD k = false) :
    (x + c).getLsbD (k + 1) = (x.getLsbD (k + 1) ^^ c.getLsbD (k + 1)) := by
  have hxt : x.toNat.testBit k = false := by simpa [BitVec.getLsbD] using hx
  have hct : c.toNat.testBit k = false := by simpa [BitVec.getLsbD] using hc
  simp only [BitVec.getLsbD, BitVec.toNat_add]
  rw [nat_testBit_eq_div_mod, nat_testBit_eq_div_mod, nat_testBit_eq_div_mod]
  have hmod32 : ((x.toNat + c.toNat) % 2 ^ 32 / 2 ^ (k + 1)) % 2 =
                ((x.toNat + c.toNat) / 2 ^ (k + 1)) % 2 := by
    have hsplit : 32 = (k + 1) + (31 - k) := by omega
    have hpow32 : 2 ^ 32 = 2 ^ (k + 1) * 2 ^ (31 - k) := by rw [← Nat.pow_add, ← hsplit]
    have hge1 : 1 ≤ 31 - k := by omega
    have heven : 2 ∣ 2 ^ (31 - k) := by
      have h31 : 31 - k = (30 - k) + 1 := by omega
      rw [h31, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 (2 ^ (30 - k))
    have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    rw [hpow32, Nat.mod_mul_right_div_self]
    rcases heven with ⟨q, hq⟩
    rw [hq, Nat.mod_mul_right_mod]
  rw [hmod32, nat_add_div_two_pow_of_carry_blocked x.toNat c.toNat k hxt hct]
  have ha2 : (x.toNat / 2 ^ (k + 1)) % 2 = 0 ∨ (x.toNat / 2 ^ (k + 1)) % 2 = 1 := by omega
  have hb2 : (c.toNat / 2 ^ (k + 1)) % 2 = 0 ∨ (c.toNat / 2 ^ (k + 1)) % 2 = 1 := by omega
  rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

def step18CarryConst (st : State8) : BitVec 32 :=
  (S0 st.a + maj32 st.a st.b st.c) - st.d

theorem shaStep_a_eq_e_add_c18 (st : State8) (k w : BitVec 32) :
    (shaStep st k w).a = (shaStep st k w).e + step18CarryConst st := by
  dsimp only [shaStep, step18CarryConst]
  rw [BitVec.sub_eq_add_neg]
  have hr : st.d + (st.h + S1 st.e + ch32 st.e st.f st.g + k + w) +
              (S0 st.a + maj32 st.a st.b st.c + -st.d) =
            (st.h + S1 st.e + ch32 st.e st.f st.g + k + w + (S0 st.a + maj32 st.a st.b st.c)) +
              (st.d + -st.d) := by ac_rfl
  rw [hr, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

theorem maj32_bit_eq_forces_a18_eq_a17
    (a18 a17 a16 b16 : BitVec 32) (j : Nat) (hj : j < 32)
    (hx : (a16 ^^^ b16).getLsbD j = true)
    (hmaj : (maj32 a18 a17 b16).getLsbD j = (maj32 a18 a17 a16).getLsbD j) :
    a18.getLsbD j = a17.getLsbD j := by
  simp only [maj32, BitVec.getLsbD_xor, BitVec.getLsbD_and] at hx hmaj
  cases ha18 : a18.getLsbD j <;>
  cases ha17 : a17.getLsbD j <;>
  cases ha16 : a16.getLsbD j <;>
  cases hb16 : b16.getLsbD j <;>
  simp_all

theorem ch32_bit_eq_forces_e18_false
    (e18 e17 f17 e16 f16 : BitVec 32) (k : Nat) (hk : k < 32)
    (hx17 : (e17 ^^^ f17).getLsbD k = true)
    (hx16 : (e16 ^^^ f16).getLsbD k = false)
    (hch : (ch32 e18 f17 f16).getLsbD k = (ch32 e18 e17 e16).getLsbD k) :
    e18.getLsbD k = false := by
  simp only [ch32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
             hk, decide_true, Bool.true_and] at hx17 hx16 hch
  cases he18 : e18.getLsbD k <;>
  cases he17 : e17.getLsbD k <;>
  cases hf17 : f17.getLsbD k <;>
  cases he16 : e16.getLsbD k <;>
  cases hf16 : f16.getLsbD k <;>
  simp_all

theorem step18_highway_carry_bit_law
    (st : State8) (k18 w18 : BitVec 32) (k : Nat) (hk : k + 1 < 32)
    (he_zero : (shaStep st k18 w18).e.getLsbD k = false)
    (hc_zero : (step18CarryConst st).getLsbD k = false) :
    let st18 := shaStep st k18 w18
    let c18  := step18CarryConst st
    (st18.e.getLsbD (k + 1) = (st18.a.getLsbD (k + 1) ^^ c18.getLsbD (k + 1))) ∧
    (st18.a.getLsbD (k + 1) = st.a.getLsbD (k + 1) →
      st18.e.getLsbD (k + 1) = (st.a.getLsbD (k + 1) ^^ c18.getLsbD (k + 1))) := by
  dsimp only
  have ha_eq := shaStep_a_eq_e_add_c18 st k18 w18
  have hbit := bv32_add_getLsbD_succ_of_both_false (shaStep st k18 w18).e (step18CarryConst st) k hk he_zero hc_zero
  rw [← ha_eq] at hbit
  have he_xor : (shaStep st k18 w18).e.getLsbD (k + 1) =
      ((shaStep st k18 w18).a.getLsbD (k + 1) ^^ (step18CarryConst st).getLsbD (k + 1)) := by
    rw [hbit]
    cases (shaStep st k18 w18).e.getLsbD (k + 1) <;>
    cases (step18CarryConst st).getLsbD (k + 1) <;> rfl
  exact ⟨he_xor, fun ha17 => by rw [he_xor, ha17]⟩

theorem step18_hidden_highway_bit17_law
    (st : State8) (b16 k18 w18 : BitVec 32)
    (he16_0 : (shaStep st k18 w18).e.getLsbD 16 = false)
    (hc16_0 : (step18CarryConst st).getLsbD 16 = false)
    (hxA16_17 : (st.b ^^^ b16).getLsbD 17 = true)
    (hdMaj19_17 : (maj32 (shaStep st k18 w18).a st.a b16).getLsbD 17 =
                  (maj32 (shaStep st k18 w18).a st.a st.b).getLsbD 17) :
    (shaStep st k18 w18).e.getLsbD 17 = (st.a.getLsbD 17 ^^ (step18CarryConst st).getLsbD 17) := by
  have ha17 := maj32_bit_eq_forces_a18_eq_a17 (shaStep st k18 w18).a st.a st.b b16 17 (by omega) hxA16_17 hdMaj19_17
  exact (step18_highway_carry_bit_law st k18 w18 16 (by omega) he16_0 hc16_0).2 ha17

theorem step18_hidden_highway_bit25_law
    (st : State8) (b16 k18 w18 : BitVec 32)
    (he24_0 : (shaStep st k18 w18).e.getLsbD 24 = false)
    (hc24_0 : (step18CarryConst st).getLsbD 24 = false)
    (hxA16_25 : (st.b ^^^ b16).getLsbD 25 = true)
    (hdMaj19_25 : (maj32 (shaStep st k18 w18).a st.a b16).getLsbD 25 =
                  (maj32 (shaStep st k18 w18).a st.a st.b).getLsbD 25) :
    (shaStep st k18 w18).e.getLsbD 25 = (st.a.getLsbD 25 ^^ (step18CarryConst st).getLsbD 25) := by
  have ha25 := maj32_bit_eq_forces_a18_eq_a17 (shaStep st k18 w18).a st.a st.b b16 25 (by omega) hxA16_25 hdMaj19_25
  exact (step18_highway_carry_bit_law st k18 w18 24 (by omega) he24_0 hc24_0).2 ha25

theorem v61_190324_hidden_highway_cliffs_cleared :
    let st17 := runSteps0To17 cv_190324 (expandW39 mL_190324)
    let c18  := step18CarryConst st17
    (c18 = 0x9e1acfa6#32) ∧
    (c18.getLsbD 16 = false) ∧
    ((c18.getLsbD 17 ^^ st17.a.getLsbD 17) = false) ∧
    (c18.getLsbD 24 = false) ∧
    ((c18.getLsbD 25 ^^ st17.a.getLsbD 25) = false) ∧
    (∀ w18 : BitVec 32,
      let st18 := shaStep st17 0x0fc19dc6#32 w18
      (st18.e.getLsbD 16 = false → st18.a.getLsbD 17 = st17.a.getLsbD 17 → st18.e.getLsbD 17 = false) ∧
      (st18.e.getLsbD 24 = false → st18.a.getLsbD 25 = st17.a.getLsbD 25 → st18.e.getLsbD 25 = false)) := by
  dsimp only
  have hst := v61_190324_st17_eval.1
  rw [hst]
  have hc18 : step18CarryConst st17L_190324 = 0x9e1acfa6#32 := rfl
  have hc16 : (step18CarryConst st17L_190324).getLsbD 16 = false := by rw [hc18]; decide
  have hx17 : ((step18CarryConst st17L_190324).getLsbD 17 ^^ st17L_190324.a.getLsbD 17) = false := by
    rw [hc18]; decide
  have hc24 : (step18CarryConst st17L_190324).getLsbD 24 = false := by rw [hc18]; decide
  have hx25 : ((step18CarryConst st17L_190324).getLsbD 25 ^^ st17L_190324.a.getLsbD 25) = false := by
    rw [hc18]; decide
  refine ⟨hc18, hc16, hx17, hc24, hx25, ?_⟩
  intro w18
  refine ⟨?_, ?_⟩
  · intro he16 ha17
    have h := (step18_highway_carry_bit_law st17L_190324 0x0fc19dc6#32 w18 16 (by omega) he16 hc16).2 ha17
    rw [h, Bool.xor_comm, hx17]
  · intro he24 ha25
    have h := (step18_highway_carry_bit_law st17L_190324 0x0fc19dc6#32 w18 24 (by omega) he24 hc24).2 ha25
    rw [h, Bool.xor_comm, hx25]

-- ============================================================================
-- SECTION 4: Exact Soundness of `v6.1` Branchless & Gate-Slashing Identities
-- ============================================================================

theorem dc_step_sound (a c m mn : Bool) :
    (a ^^ (c ^^ m), (((a ^^ m) && (c ^^ m)) ^^ (m ^^ mn))) =
    (a ^^ c ^^ m, ((a && c) || (a && m) || (c && m)) ^^ mn) := by
  cases a <;> cases c <;> cases m <;> cases mn <;> rfl

theorem pick_r_bl_sound (p dl r0 : Bool) :
    ((p && dl) ^^ (r0 ^^ dl)) = (if dl then (if r0 then p else !p) else r0) := by
  cases p <;> cases dl <;> cases r0 <;> rfl

theorem s1_epil_x1v_sound (ls1 k0 s0a0 : Bool) :
    (ls1 ^^ (k0 || s0a0)) = (if k0 then !ls1 else ls1 ^^ s0a0) := by
  cases ls1 <;> cases k0 <;> cases s0a0 <;> rfl

theorem s1_s9_bl_sound (cin ce s0 s1 : Bool) :
    let g := cin && ce
    let x := cin ^^ ce
    let q := g || (s0 && x)
    let lo := x ^^ s0
    let hi := q ^^ s1
    let cout := q && s1
    lo.toNat + 2 * hi.toNat + 4 * cout.toNat =
      cin.toNat + ce.toNat + s0.toNat + 2 * s1.toNat := by
  cases cin <;> cases ce <;> cases s0 <;> cases s1 <;> rfl

theorem twin_pow2_shifts_sound :
    let t0 : BitVec 32 := 0x361d9209#32
    let t1 : BitVec 32 := 0x361db209#32
    let t2 : BitVec 32 := 0x361e1209#32
    let t3 : BitVec 32 := 0x361e3209#32
    (t0 &&& 0x7ff#32 = 0x209#32) ∧ (t1 &&& 0x7ff#32 = 0x209#32) ∧
    (t2 &&& 0x7ff#32 = 0x209#32) ∧ (t3 &&& 0x7ff#32 = 0x209#32) ∧
    (t0 &&& 0x1f#32 = 9#32) ∧ (t1 &&& 0x1f#32 = 9#32) ∧
    (t2 &&& 0x1f#32 = 9#32) ∧ (t3 &&& 0x1f#32 = 9#32) ∧
    (t1 - t0 = 0x2000#32) ∧ (t2 - t0 = 0x8000#32) ∧ (t3 - t0 = 0xa000#32) ∧
    ((t1 >>> 5) - (t0 >>> 5) = (1#32 <<< 8)) ∧
    ((t2 >>> 5) - (t0 >>> 5) = (1#32 <<< 10)) ∧
    ((t3 >>> 5) - (t0 >>> 5) = (1#32 <<< 10) + (1#32 <<< 8)) := by
  decide

-- Exact `DEC_CAP_4K` unary-shift counter specification and proof

def popcountBits : Nat → BitVec 64 → Nat
  | 0, _     => 0
  | n + 1, x => popcountBits n x + (x.getLsbD n).toNat

def popcount64 (x : BitVec 64) : Nat := popcountBits 64 x

def unary64 : Nat → BitVec 64
  | 0     => 0#64
  | k + 1 => (unary64 k <<< 1) ||| 1#64

private theorem unary64_getLsbD : ∀ (k i : Nat),
    (unary64 k).getLsbD i = decide (i < k ∧ i < 64) := by
  intro k
  induction k with
  | zero =>
    intro i; simp [unary64]
  | succ k ih =>
    intro i
    simp only [unary64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hi64 : i < 64
      · have hlt : (i - 1 < k ∧ i - 1 < 64) ↔ (i < k + 1 ∧ i < 64) := by omega
        rw [ih (i - 1)]
        simp [hi0, hi64, hlt]
      · simp [hi0, hi64]

private theorem popcountBits_unary64 : ∀ (n k : Nat), n ≤ 64 →
    popcountBits n (unary64 k) = min n k := by
  intro n
  induction n with
  | zero =>
    intro k _; simp [popcountBits]
  | succ n ih =>
    intro k hn
    simp only [popcountBits, ih k (by omega), unary64_getLsbD]
    have hn64 : n < 64 := by omega
    by_cases hnk : n < k
    · simp only [hnk, hn64, and_self, decide_true, Bool.toNat_true]; omega
    · simp only [hnk, hn64, false_and, decide_false, Bool.toNat_false]; omega

private theorem popcount64_unary64 (k : Nat) (hk : k ≤ 64) :
    popcount64 (unary64 k) = k := by
  rw [popcount64, popcountBits_unary64 64 k (by omega)]
  omega

private theorem unary64_shr_one (k : Nat) (hk : k + 1 ≤ 64) :
    (unary64 (k + 1)) >>> 1 = unary64 k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ushiftRight, unary64_getLsbD, unary64_getLsbD]
  have hiff : (1 + i < k + 1 ∧ 1 + i < 64) ↔ (i < k ∧ i < 64) := by omega
  rw [decide_eq_decide.mpr hiff]

private theorem unary64_and_one_eq_zero_iff (k : Nat) :
    ((unary64 k &&& 1#64) == 0#64) = true ↔ k = 0 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have h0 := congrArg (fun v => v.getLsbD 0) h
    simp only [BitVec.getLsbD_and, unary64_getLsbD, BitVec.getLsbD_one, BitVec.getLsbD_zero] at h0
    by_cases hk : k = 0
    · exact hk
    · have hpos : 0 < k := by omega
      simp [hpos] at h0
  · intro hk; subst hk; rfl

private theorem unary64_64_eq_not_zero : unary64 64 = ~~~0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [unary64_getLsbD, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  simp [hi]

private theorem unary64_63_eq_not_zero_shr1 : unary64 63 = (~~~0#64) >>> 1 := by
  rw [← unary64_64_eq_not_zero, unary64_shr_one 63 (by omega)]

structure DecCap4k where
  l0 : BitVec 64
  l1 : BitVec 64
  hi : BitVec 32
deriving DecidableEq

def DecCap4k.rem (s : DecCap4k) : Nat :=
  s.hi.toNat * 4096 + popcount64 s.l1 * 64 + popcount64 s.l0

def DecCap4k.Valid (s : DecCap4k) : Prop :=
  (∃ k0, k0 ≤ 64 ∧ s.l0 = unary64 k0) ∧ (∃ k1, k1 ≤ 64 ∧ s.l1 = unary64 k1)

def DecCap4k.init (cap : Nat) : DecCap4k :=
  ⟨unary64 (cap % 64), unary64 ((cap / 64) % 64), BitVec.ofNat 32 (cap / 4096)⟩

def DecCap4k.step (s : DecCap4k) : Option DecCap4k :=
  if (s.l0 &&& 1#64) == 0#64 then
    if (s.l1 &&& 1#64) == 0#64 then
      if s.hi == 0#32 then none
      else some ⟨(~~~0#64) >>> 1, (~~~0#64) >>> 1, s.hi - 1#32⟩
    else some ⟨(~~~0#64) >>> 1, s.l1 >>> 1, s.hi⟩
  else some ⟨s.l0 >>> 1, s.l1, s.hi⟩

theorem dec_cap_4k_init_sound (cap : Nat) (hcap : cap < 2 ^ 44) :
    (DecCap4k.init cap).Valid ∧ (DecCap4k.init cap).rem = cap := by
  refine ⟨⟨⟨cap % 64, by omega, rfl⟩, ⟨(cap / 64) % 64, by omega, rfl⟩⟩, ?_⟩
  simp only [DecCap4k.rem, DecCap4k.init,
             popcount64_unary64 (cap % 64) (by omega),
             popcount64_unary64 ((cap / 64) % 64) (by omega),
             BitVec.toNat_ofNat]
  have hhi : cap / 4096 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hhi]
  omega

theorem dec_cap_4k_aligned_init_sound (hi : BitVec 32) :
    let s : DecCap4k := ⟨0#64, 0#64, hi⟩
    s.Valid ∧ s.rem = hi.toNat * 4096 := by
  refine ⟨⟨⟨0, by omega, rfl⟩, ⟨0, by omega, rfl⟩⟩, ?_⟩
  have h0 : popcount64 0#64 = 0 := popcount64_unary64 0 (by omega)
  simp [DecCap4k.rem, h0]

theorem dec_cap_4k_sound (s : DecCap4k) (hv : s.Valid) :
    (s.step = none ↔ s.rem = 0) ∧
    (∀ s', s.step = some s' → s'.Valid ∧ s'.rem + 1 = s.rem) := by
  rcases hv with ⟨⟨k0, hk0, hl0⟩, ⟨k1, hk1, hl1⟩⟩
  have hrem_s : s.rem = s.hi.toNat * 4096 + k1 * 64 + k0 := by
    simp only [DecCap4k.rem, hl0, hl1, popcount64_unary64 k0 hk0, popcount64_unary64 k1 hk1]
  have hp63 : popcount64 ((~~~0#64) >>> 1) = 63 := by
    rw [← unary64_63_eq_not_zero_shr1, popcount64_unary64 63 (by omega)]
  cases k0 with
  | zero =>
    have hc0 : ((s.l0 &&& 1#64) == 0#64) = true := by rw [hl0]; rfl
    cases k1 with
    | zero =>
      have hc1 : ((s.l1 &&& 1#64) == 0#64) = true := by rw [hl1]; rfl
      by_cases hhi : s.hi = 0#32
      · have hhi_b : (s.hi == 0#32) = true := by simp [hhi]
        have hstep : s.step = none := by simp [DecCap4k.step, hc0, hc1, hhi_b]
        have hrem0 : s.rem = 0 := by rw [hrem_s, hhi]; rfl
        refine ⟨by simp [hstep, hrem0], ?_⟩
        intro s' h; rw [hstep] at h; cases h
      · have hhi_b : (s.hi == 0#32) = false := beq_false_of_ne hhi
        have hhi_pos : 0 < s.hi.toNat :=
          Nat.pos_of_ne_zero (fun hz => hhi (BitVec.eq_of_toNat_eq (by simpa using hz)))
        have hsub : (s.hi - 1#32).toNat = s.hi.toNat - 1 := by
          rw [BitVec.toNat_sub]
          have hlt := s.hi.isLt
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
          rw [h1]
          omega
        have hstep : s.step = some ⟨(~~~0#64) >>> 1, (~~~0#64) >>> 1, s.hi - 1#32⟩ := by
          simp [DecCap4k.step, hc0, hc1, hhi_b]
        refine ⟨?_, ?_⟩
        · constructor
          · intro h; rw [hstep] at h; cases h
          · intro h0; omega
        · intro s' hs'
          rw [hstep] at hs'; cases hs'
          refine ⟨⟨⟨63, by omega, unary64_63_eq_not_zero_shr1.symm⟩,
                   ⟨63, by omega, unary64_63_eq_not_zero_shr1.symm⟩⟩, ?_⟩
          rw [hrem_s]
          simp only [DecCap4k.rem, hp63, hsub]
          omega
    | succ k1' =>
      have hc1 : ((s.l1 &&& 1#64) == 0#64) = false := by
        cases h : ((s.l1 &&& 1#64) == 0#64)
        · rfl
        · rw [hl1] at h
          have hz := (unary64_and_one_eq_zero_iff (k1' + 1)).mp h
          omega
      have hstep : s.step = some ⟨(~~~0#64) >>> 1, s.l1 >>> 1, s.hi⟩ := by
        simp [DecCap4k.step, hc0, hc1]
      refine ⟨?_, ?_⟩
      · constructor
        · intro h; rw [hstep] at h; cases h
        · intro h0; omega
      · intro s' hs'
        rw [hstep] at hs'; cases hs'
        have hl1' : s.l1 >>> 1 = unary64 k1' := by rw [hl1, unary64_shr_one k1' hk1]
        refine ⟨⟨⟨63, by omega, unary64_63_eq_not_zero_shr1.symm⟩,
                 ⟨k1', by omega, hl1'⟩⟩, ?_⟩
        rw [hrem_s]
        simp only [DecCap4k.rem, hp63, hl1', popcount64_unary64 k1' (by omega)]
        omega
  | succ k0' =>
    have hc0 : ((s.l0 &&& 1#64) == 0#64) = false := by
      cases h : ((s.l0 &&& 1#64) == 0#64)
      · rfl
      · rw [hl0] at h
        have hz := (unary64_and_one_eq_zero_iff (k0' + 1)).mp h
        omega
    have hstep : s.step = some ⟨s.l0 >>> 1, s.l1, s.hi⟩ := by
      simp [DecCap4k.step, hc0]
    refine ⟨?_, ?_⟩
    · constructor
      · intro h; rw [hstep] at h; cases h
      · intro h0; omega
    · intro s' hs'
      rw [hstep] at hs'; cases hs'
      have hl0' : s.l0 >>> 1 = unary64 k0' := by rw [hl0, unary64_shr_one k0' hk0]
      refine ⟨⟨⟨k0', by omega, hl0'⟩, ⟨k1, hk1, hl1⟩⟩, ?_⟩
      rw [hrem_s]
      simp only [DecCap4k.rem, hl0', hl1,
                 popcount64_unary64 k0' (by omega),
                 popcount64_unary64 k1 hk1]
      omega

-- Exact `compress39_suffix24` specification and universal equivalence theorem

structure B0Prefix15 where
  cv       : State8
  st14     : State8
  w8       : BitVec 32
  w9       : BitVec 32
  w10      : BitVec 32
  w11      : BitVec 32
  w12      : BitVec 32
  w13      : BitVec 32
  w14      : BitVec 32
  w16      : BitVec 32
  w18      : BitVec 32
  w20      : BitVec 32
  w17_base : BitVec 32
  w19_base : BitVec 32
  w21_base : BitVec 32
  w22_base : BitVec 32
  w23_base : BitVec 32

def initB0Prefix15 (cv : State8)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 : BitVec 32) : B0Prefix15 :=
  let st14 := runSteps0To14 cv w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14
  let w16  := s1 w14 + w9  + s0 w1 + w0
  let w18  := s1 w16 + w11 + s0 w3 + w2
  let w20  := s1 w18 + w13 + s0 w5 + w4
  { cv       := cv
    st14     := st14
    w8       := w8
    w9       := w9
    w10      := w10
    w11      := w11
    w12      := w12
    w13      := w13
    w14      := w14
    w16      := w16
    w18      := w18
    w20      := w20
    w17_base := w10 + s0 w2 + w1
    w19_base := w12 + s0 w4 + w3
    w21_base := w14 + s0 w6 + w5
    w22_base := s1 w20 + s0 w7 + w6
    w23_base := w16 + s0 w8 + w7 }

def compress39_suffix24 (p : B0Prefix15) (w15 : BitVec 32) : State8 :=
  let w16 := p.w16
  let w17 := s1 w15 + p.w17_base
  let w18 := p.w18
  let w19 := s1 w17 + p.w19_base
  let w20 := p.w20
  let w21 := s1 w19 + p.w21_base
  let w22 := p.w22_base + w15
  let w23 := s1 w21 + p.w23_base
  let w24 := schedNext w22 w17 p.w9  p.w8
  let w25 := schedNext w23 w18 p.w10 p.w9
  let w26 := schedNext w24 w19 p.w11 p.w10
  let w27 := schedNext w25 w20 p.w12 p.w11
  let w28 := schedNext w26 w21 p.w13 p.w12
  let w29 := schedNext w27 w22 p.w14 p.w13
  let w30 := schedNext w28 w23 w15   p.w14
  let w31 := schedNext w29 w24 w16   w15
  let w32 := schedNext w30 w25 w17   w16
  let w33 := schedNext w31 w26 w18   w17
  let w34 := schedNext w32 w27 w19   w18
  let w35 := schedNext w33 w28 w20   w19
  let w36 := schedNext w34 w29 w21   w20
  let w37 := schedNext w35 w30 w22   w21
  let w38 := schedNext w36 w31 w23   w22
  p.cv.add (runSteps15To38 p.st14
    w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
    w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38)

theorem suffix24_equiv_sound (cv : State8) (m : Msg16) :
    compress39_suffix24
      (initB0Prefix15 cv m.w0 m.w1 m.w2 m.w3 m.w4 m.w5 m.w6 m.w7
                         m.w8 m.w9 m.w10 m.w11 m.w12 m.w13 m.w14) m.w15 =
    compress39 cv m := by
  dsimp only [compress39_suffix24, initB0Prefix15, compress39, expandW39, schedNext]
  have h17 : s1 m.w15 + (m.w10 + s0 m.w2 + m.w1) = s1 m.w15 + m.w10 + s0 m.w2 + m.w1 := by ac_rfl
  have h19 : ∀ w17 : BitVec 32,
      s1 w17 + (m.w12 + s0 m.w4 + m.w3) = s1 w17 + m.w12 + s0 m.w4 + m.w3 := fun _ => by ac_rfl
  have h21 : ∀ w19 : BitVec 32,
      s1 w19 + (m.w14 + s0 m.w6 + m.w5) = s1 w19 + m.w14 + s0 m.w6 + m.w5 := fun _ => by ac_rfl
  have h22 : ∀ w20 : BitVec 32,
      (s1 w20 + s0 m.w7 + m.w6) + m.w15 = s1 w20 + m.w15 + s0 m.w7 + m.w6 := fun _ => by ac_rfl
  have h23 : ∀ w21 w16 : BitVec 32,
      s1 w21 + (w16 + s0 m.w8 + m.w7) = s1 w21 + w16 + s0 m.w8 + m.w7 := fun _ _ => by ac_rfl
  rw [h17, h19, h21, h22, h23]

-- ============================================================================
-- SECTION 5: Pure-Kernel Verified Unmodified FIPS-180-4 39-Round SFS Collision
--            Witness on `190324_W12_E18Z`
-- ============================================================================

def cv_sfs39_190324 : State8 :=
  ⟨0xf3e3efe0#32, 0x2bcd4753#32, 0xc94adaee#32, 0x1462d019#32,
   0xf3fe8047#32, 0x7f865358#32, 0x8eac3647#32, 0x2a4260dc#32⟩

def mL_sfs39_190324 : Msg16 :=
  ⟨0x17dec997#32, 0xd4ece61f#32, 0xd432158a#32, 0x487d743c#32,
   0xdca541c4#32, 0xf637c275#32, 0x710a4f88#32, 0x74532f35#32,
   0x2fc5cd4b#32, 0x131b9430#32, 0x76bec879#32, 0x54cc4406#32,
   0x31a6d998#32, 0xe4051674#32, 0xc9a01073#32, 0xa720efdc#32⟩

def mR_sfs39_190324 : Msg16 :=
  ⟨0x17dec997#32, 0xd4ece61f#32, 0xd432158a#32, 0x487d743c#32,
   0xdca541c4#32, 0xf637c275#32, 0x710a4f88#32, 0x74532f35#32,
   0xafc5cd4b#32, 0x021bb430#32, 0xf6bec879#32, 0x40c80eae#32,
   0x31868998#32, 0xe4051674#32, 0xc9a01073#32, 0xa720efdc#32⟩

def h39_digest_sfs39_190324 : State8 :=
  ⟨0x4911f87b#32, 0xcbcb2865#32, 0xf1232716#32, 0x20f70bef#32,
   0x9320437f#32, 0x32079591#32, 0x94d85515#32, 0x133dce62#32⟩

theorem v61_190324_fips39_sfs_collision_witness :
    let WL := expandW39 mL_sfs39_190324
    let WR := expandW39 mR_sfs39_190324
    (mL_sfs39_190324 ≠ mR_sfs39_190324) ∧
    (compress39 cv_sfs39_190324 mL_sfs39_190324 = compress39 cv_sfs39_190324 mR_sfs39_190324) ∧
    (compress39 cv_sfs39_190324 mL_sfs39_190324 = h39_digest_sfs39_190324) ∧
    (runSteps0To17 cv_sfs39_190324 WL = st17L_190324) ∧
    (runSteps0To17 cv_sfs39_190324 WR = st17R_190324) ∧
    (WL.w11 = 0x54cc4406#32 ∧ WL.w18 = 0xd7114fec#32 ∧ WL.w19 = 0xdf02286e#32 ∧
     WL.w20 = 0x54a077b8#32 ∧ WL.w21 = 0x9e0688ff#32 ∧ WL.w22 = 0xfd18e6e9#32 ∧
     WL.w23 = 0x3c44ea33#32 ∧ WL.w24 = 0x66d9e746#32 ∧ WL.w25 = 0x20a2c5dc#32) ∧
    (WR.w26 - WL.w26 = 0x80000000#32) := by
  have hwL_16 : schedNext 0xc9a01073#32 0x131b9430#32 0xd4ece61f#32 0x17dec997#32 = 0x51b403db#32 := rfl
  have hwR_16 : schedNext 0xc9a01073#32 0x021bb430#32 0xd4ece61f#32 0x17dec997#32 = 0x40b423db#32 := rfl
  have hwL_17 : schedNext 0xa720efdc#32 0x76bec879#32 0xd432158a#32 0xd4ece61f#32 = 0x4034517d#32 := rfl
  have hwR_17 : schedNext 0xa720efdc#32 0xf6bec879#32 0xd432158a#32 0xd4ece61f#32 = 0xc034517d#32 := rfl
  have hwL_18 : schedNext 0x51b403db#32 0x54cc4406#32 0x487d743c#32 0xd432158a#32 = 0xd7114fec#32 := rfl
  have hwR_18 : schedNext 0x40b423db#32 0x40c80eae#32 0x487d743c#32 0xd432158a#32 = 0xd7114fec#32 := rfl
  have hwL_19 : schedNext 0x4034517d#32 0x31a6d998#32 0xdca541c4#32 0x487d743c#32 = 0xdf02286e#32 := rfl
  have hwR_19 : schedNext 0xc034517d#32 0x31868998#32 0xdca541c4#32 0x487d743c#32 = 0xdf02286e#32 := rfl
  have hwL_20 : schedNext 0xd7114fec#32 0xe4051674#32 0xf637c275#32 0xdca541c4#32 = 0x54a077b8#32 := rfl
  have hwL_21 : schedNext 0xdf02286e#32 0xc9a01073#32 0x710a4f88#32 0xf637c275#32 = 0x9e0688ff#32 := rfl
  have hwL_22 : schedNext 0x54a077b8#32 0xa720efdc#32 0x74532f35#32 0x710a4f88#32 = 0xfd18e6e9#32 := rfl
  have hwL_23 : schedNext 0x9e0688ff#32 0x51b403db#32 0x2fc5cd4b#32 0x74532f35#32 = 0x3c44ea33#32 := rfl
  have hwR_23 : schedNext 0x9e0688ff#32 0x40b423db#32 0xafc5cd4b#32 0x74532f35#32 = 0x3c44ea33#32 := rfl
  have hwL_24 : schedNext 0xfd18e6e9#32 0x4034517d#32 0x131b9430#32 0x2fc5cd4b#32 = 0x66d9e746#32 := rfl
  have hwR_24 : schedNext 0xfd18e6e9#32 0xc034517d#32 0x021bb430#32 0xafc5cd4b#32 = 0x6cdbe746#32 := rfl
  have hwL_25 : schedNext 0x3c44ea33#32 0xd7114fec#32 0x76bec879#32 0x131b9430#32 = 0x20a2c5dc#32 := rfl
  have hwR_25 : schedNext 0x3c44ea33#32 0xd7114fec#32 0xf6bec879#32 0x021bb430#32 = 0x20a2c5dc#32 := rfl
  have hwL_26 : schedNext 0x66d9e746#32 0xdf02286e#32 0x54cc4406#32 0x76bec879#32 = 0x3c44bff0#32 := rfl
  have hwR_26 : schedNext 0x6cdbe746#32 0xdf02286e#32 0x40c80eae#32 0xf6bec879#32 = 0xbc44bff0#32 := rfl
  have hwL_27 : schedNext 0x20a2c5dc#32 0x54a077b8#32 0x31a6d998#32 0x54cc4406#32 = 0x63fc139b#32 := rfl
  have hwR_27 : schedNext 0x20a2c5dc#32 0x54a077b8#32 0x31868998#32 0x40c80eae#32 = 0x63fc139b#32 := rfl
  have hwL_28 : schedNext 0x3c44bff0#32 0x9e0688ff#32 0xe4051674#32 0x31a6d998#32 = 0x488bfcff#32 := rfl
  have hwR_28 : schedNext 0xbc44bff0#32 0x9e0688ff#32 0xe4051674#32 0x31868998#32 = 0x488bfcff#32 := rfl
  have hwL_29 : schedNext 0x63fc139b#32 0xfd18e6e9#32 0xc9a01073#32 0xe4051674#32 = 0x677fd028#32 := rfl
  have hwL_30 : schedNext 0x488bfcff#32 0x3c44ea33#32 0xa720efdc#32 0xc9a01073#32 = 0x1e34e03d#32 := rfl
  have hwL_31 : schedNext 0x677fd028#32 0x66d9e746#32 0x51b403db#32 0xa720efdc#32 = 0xdc66f3d7#32 := rfl
  have hwR_31 : schedNext 0x677fd028#32 0x6cdbe746#32 0x40b423db#32 0xa720efdc#32 = 0xdc66f3d7#32 := rfl
  have hwL_32 : schedNext 0x1e34e03d#32 0x20a2c5dc#32 0x4034517d#32 0x51b403db#32 = 0x454f1e1b#32 := rfl
  have hwR_32 : schedNext 0x1e34e03d#32 0x20a2c5dc#32 0xc034517d#32 0x40b423db#32 = 0x454f1e1b#32 := rfl
  have hwL_33 : schedNext 0xdc66f3d7#32 0x3c44bff0#32 0xd7114fec#32 0x4034517d#32 = 0xb4d65c16#32 := rfl
  have hwR_33 : schedNext 0xdc66f3d7#32 0xbc44bff0#32 0xd7114fec#32 0xc034517d#32 = 0xb4d65c16#32 := rfl
  have hwL_34 : schedNext 0x454f1e1b#32 0x63fc139b#32 0xdf02286e#32 0xd7114fec#32 = 0xf432f3ed#32 := rfl
  have hwL_35 : schedNext 0xb4d65c16#32 0x488bfcff#32 0x54a077b8#32 0xdf02286e#32 = 0x75063a03#32 := rfl
  have hwL_36 : schedNext 0xf432f3ed#32 0x677fd028#32 0x9e0688ff#32 0x54a077b8#32 = 0x3299cb92#32 := rfl
  have hwL_37 : schedNext 0x75063a03#32 0x1e34e03d#32 0xfd18e6e9#32 0x9e0688ff#32 = 0x8c7b513f#32 := rfl
  have hwL_38 : schedNext 0x3299cb92#32 0xdc66f3d7#32 0x3c44ea33#32 0xfd18e6e9#32 = 0x11b4afb0#32 := rfl
  have hsL_0  : shaStep ⟨0xf3e3efe0#32, 0x2bcd4753#32, 0xc94adaee#32, 0x1462d019#32, 0xf3fe8047#32, 0x7f865358#32, 0x8eac3647#32, 0x2a4260dc#32⟩ 0x428a2f98#32 0x17dec997#32 = ⟨0xa4afed7d#32, 0xf3e3efe0#32, 0x2bcd4753#32, 0xc94adaee#32, 0x0106068c#32, 0xf3fe8047#32, 0x7f865358#32, 0x8eac3647#32⟩ := rfl
  have hsL_1  : shaStep ⟨0xa4afed7d#32, 0xf3e3efe0#32, 0x2bcd4753#32, 0xc94adaee#32, 0x0106068c#32, 0xf3fe8047#32, 0x7f865358#32, 0x8eac3647#32⟩ 0x71374491#32 0xd4ece61f#32 = ⟨0x18414948#32, 0xa4afed7d#32, 0xf3e3efe0#32, 0x2bcd4753#32, 0x80290c13#32, 0x0106068c#32, 0xf3fe8047#32, 0x7f865358#32⟩ := rfl
  have hsL_2  : shaStep ⟨0x18414948#32, 0xa4afed7d#32, 0xf3e3efe0#32, 0x2bcd4753#32, 0x80290c13#32, 0x0106068c#32, 0xf3fe8047#32, 0x7f865358#32⟩ 0xb5c0fbcf#32 0xd432158a#32 = ⟨0x50a02f67#32, 0x18414948#32, 0xa4afed7d#32, 0xf3e3efe0#32, 0x8213d919#32, 0x80290c13#32, 0x0106068c#32, 0xf3fe8047#32⟩ := rfl
  have hsL_3  : shaStep ⟨0x50a02f67#32, 0x18414948#32, 0xa4afed7d#32, 0xf3e3efe0#32, 0x8213d919#32, 0x80290c13#32, 0x0106068c#32, 0xf3fe8047#32⟩ 0xe9b5dba5#32 0x487d743c#32 = ⟨0x345be1a2#32, 0x50a02f67#32, 0x18414948#32, 0xa4afed7d#32, 0xe7ef507b#32, 0x8213d919#32, 0x80290c13#32, 0x0106068c#32⟩ := rfl
  have hsL_4  : shaStep ⟨0x345be1a2#32, 0x50a02f67#32, 0x18414948#32, 0xa4afed7d#32, 0xe7ef507b#32, 0x8213d919#32, 0x80290c13#32, 0x0106068c#32⟩ 0x3956c25b#32 0xdca541c4#32 = ⟨0xb0141fe4#32, 0x345be1a2#32, 0x50a02f67#32, 0x18414948#32, 0x5500d199#32, 0xe7ef507b#32, 0x8213d919#32, 0x80290c13#32⟩ := rfl
  have hsL_5  : shaStep ⟨0xb0141fe4#32, 0x345be1a2#32, 0x50a02f67#32, 0x18414948#32, 0x5500d199#32, 0xe7ef507b#32, 0x8213d919#32, 0x80290c13#32⟩ 0x59f111f1#32 0xf637c275#32 = ⟨0x20eaee07#32, 0xb0141fe4#32, 0x345be1a2#32, 0x50a02f67#32, 0x85bcf1d0#32, 0x5500d199#32, 0xe7ef507b#32, 0x8213d919#32⟩ := rfl
  have hsL_6  : shaStep ⟨0x20eaee07#32, 0xb0141fe4#32, 0x345be1a2#32, 0x50a02f67#32, 0x85bcf1d0#32, 0x5500d199#32, 0xe7ef507b#32, 0x8213d919#32⟩ 0x923f82a4#32 0x710a4f88#32 = ⟨0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0x345be1a2#32, 0xe3c05882#32, 0x85bcf1d0#32, 0x5500d199#32, 0xe7ef507b#32⟩ := rfl
  have hsL_7  : shaStep ⟨0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0x345be1a2#32, 0xe3c05882#32, 0x85bcf1d0#32, 0x5500d199#32, 0xe7ef507b#32⟩ 0xab1c5ed5#32 0x74532f35#32 = ⟨0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0xcd3ac9d8#32, 0xe3c05882#32, 0x85bcf1d0#32, 0x5500d199#32⟩ := rfl
  have hsL_8  : shaStep ⟨0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0xcd3ac9d8#32, 0xe3c05882#32, 0x85bcf1d0#32, 0x5500d199#32⟩ 0xd807aa98#32 0x2fc5cd4b#32 = ⟨0x44f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0x93b081f8#32, 0xcd3ac9d8#32, 0xe3c05882#32, 0x85bcf1d0#32⟩ := rfl
  have hsR_8  : shaStep ⟨0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0xb0141fe4#32, 0xcd3ac9d8#32, 0xe3c05882#32, 0x85bcf1d0#32, 0x5500d199#32⟩ 0xd807aa98#32 0xafc5cd4b#32 = ⟨0xc4f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0x13b081f8#32, 0xcd3ac9d8#32, 0xe3c05882#32, 0x85bcf1d0#32⟩ := rfl
  have hsL_9  : shaStep ⟨0x44f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0x93b081f8#32, 0xcd3ac9d8#32, 0xe3c05882#32, 0x85bcf1d0#32⟩ 0x12835b01#32 0x131b9430#32 = ⟨0x73c8d62f#32, 0x44f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0xb2d3f140#32, 0x93b081f8#32, 0xcd3ac9d8#32, 0xe3c05882#32⟩ := rfl
  have hsR_9  : shaStep ⟨0xc4f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0x20eaee07#32, 0x13b081f8#32, 0xcd3ac9d8#32, 0xe3c05882#32, 0x85bcf1d0#32⟩ 0x12835b01#32 0x021bb430#32 = ⟨0x84bcf3ef#32, 0xc4f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0xa3c41100#32, 0x13b081f8#32, 0xcd3ac9d8#32, 0xe3c05882#32⟩ := rfl
  have hsL_10 : shaStep ⟨0x73c8d62f#32, 0x44f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0xb2d3f140#32, 0x93b081f8#32, 0xcd3ac9d8#32, 0xe3c05882#32⟩ 0x243185be#32 0x76bec879#32 = ⟨0x6158f41e#32, 0x73c8d62f#32, 0x44f877b9#32, 0xf0b4f3e8#32, 0x78c59f89#32, 0xb2d3f140#32, 0x93b081f8#32, 0xcd3ac9d8#32⟩ := rfl
  have hsR_10 : shaStep ⟨0x84bcf3ef#32, 0xc4f877b9#32, 0xf0b4f3e8#32, 0xd736b916#32, 0xa3c41100#32, 0x13b081f8#32, 0xcd3ac9d8#32, 0xe3c05882#32⟩ 0x243185be#32 0xf6bec879#32 = ⟨0x6158f41f#32, 0x84bcf3ef#32, 0xc4f877b9#32, 0xf0b4f3e8#32, 0xe636123e#32, 0xa3c41100#32, 0x13b081f8#32, 0xcd3ac9d8#32⟩ := rfl
  have hsL_11 : shaStep ⟨0x6158f41e#32, 0x73c8d62f#32, 0x44f877b9#32, 0xf0b4f3e8#32, 0x78c59f89#32, 0xb2d3f140#32, 0x93b081f8#32, 0xcd3ac9d8#32⟩ 0x550c7dc3#32 0x54cc4406#32 = ⟨0x9e572c06#32, 0x6158f41e#32, 0x73c8d62f#32, 0x44f877b9#32, 0xd1bddb6a#32, 0x78c59f89#32, 0xb2d3f140#32, 0x93b081f8#32⟩ := rfl
  have hsR_11 : shaStep ⟨0x6158f41f#32, 0x84bcf3ef#32, 0xc4f877b9#32, 0xf0b4f3e8#32, 0xe636123e#32, 0xa3c41100#32, 0x13b081f8#32, 0xcd3ac9d8#32⟩ 0x550c7dc3#32 0x40c80eae#32 = ⟨0x9e572c06#32, 0x6158f41f#32, 0x84bcf3ef#32, 0xc4f877b9#32, 0xae95ddea#32, 0xe636123e#32, 0xa3c41100#32, 0x13b081f8#32⟩ := rfl
  have hsL_12 : shaStep ⟨0x9e572c06#32, 0x6158f41e#32, 0x73c8d62f#32, 0x44f877b9#32, 0xd1bddb6a#32, 0x78c59f89#32, 0xb2d3f140#32, 0x93b081f8#32⟩ 0x72be5d74#32 0x31a6d998#32 = ⟨0xd2390199#32, 0x9e572c06#32, 0x6158f41e#32, 0x73c8d62f#32, 0x08c76183#32, 0xd1bddb6a#32, 0x78c59f89#32, 0xb2d3f140#32⟩ := rfl
  have hsR_12 : shaStep ⟨0x9e572c06#32, 0x6158f41f#32, 0x84bcf3ef#32, 0xc4f877b9#32, 0xae95ddea#32, 0xe636123e#32, 0xa3c41100#32, 0x13b081f8#32⟩ 0x72be5d74#32 0x31868998#32 = ⟨0xdbb90199#32, 0x9e572c06#32, 0x6158f41f#32, 0x84bcf3ef#32, 0x81436182#32, 0xae95ddea#32, 0xe636123e#32, 0xa3c41100#32⟩ := rfl
  have hsL_13 : shaStep ⟨0xd2390199#32, 0x9e572c06#32, 0x6158f41e#32, 0x73c8d62f#32, 0x08c76183#32, 0xd1bddb6a#32, 0x78c59f89#32, 0xb2d3f140#32⟩ 0x80deb1fe#32 0xe4051674#32 = ⟨0x56d038ae#32, 0xd2390199#32, 0x9e572c06#32, 0x6158f41e#32, 0x5bf933d9#32, 0x08c76183#32, 0xd1bddb6a#32, 0x78c59f89#32⟩ := rfl
  have hsR_13 : shaStep ⟨0xdbb90199#32, 0x9e572c06#32, 0x6158f41f#32, 0x84bcf3ef#32, 0x81436182#32, 0xae95ddea#32, 0xe636123e#32, 0xa3c41100#32⟩ 0x80deb1fe#32 0xe4051674#32 = ⟨0x044330b9#32, 0xdbb90199#32, 0x9e572c06#32, 0x6158f41f#32, 0x0f8005c9#32, 0x81436182#32, 0xae95ddea#32, 0xe636123e#32⟩ := rfl
  have hsL_14 : shaStep ⟨0x56d038ae#32, 0xd2390199#32, 0x9e572c06#32, 0x6158f41e#32, 0x5bf933d9#32, 0x08c76183#32, 0xd1bddb6a#32, 0x78c59f89#32⟩ 0x9bdc06a7#32 0xc9a01073#32 = ⟨0x305a4209#32, 0x56d038ae#32, 0xd2390199#32, 0x9e572c06#32, 0xab3e0ba8#32, 0x5bf933d9#32, 0x08c76183#32, 0xd1bddb6a#32⟩ := rfl
  have hsR_14 : shaStep ⟨0x044330b9#32, 0xdbb90199#32, 0x9e572c06#32, 0x6158f41f#32, 0x0f8005c9#32, 0x81436182#32, 0xae95ddea#32, 0xe636123e#32⟩ 0x9bdc06a7#32 0xc9a01073#32 = ⟨0xb0524249#32, 0x044330b9#32, 0xdbb90199#32, 0x9e572c06#32, 0xab3e0ba9#32, 0x0f8005c9#32, 0x81436182#32, 0xae95ddea#32⟩ := rfl
  have hsL_15 : shaStep ⟨0x305a4209#32, 0x56d038ae#32, 0xd2390199#32, 0x9e572c06#32, 0xab3e0ba8#32, 0x5bf933d9#32, 0x08c76183#32, 0xd1bddb6a#32⟩ 0xc19bf174#32 0xa720efdc#32 = ⟨0x16dfa319#32, 0x305a4209#32, 0x56d038ae#32, 0xd2390199#32, 0x2d879805#32, 0xab3e0ba8#32, 0x5bf933d9#32, 0x08c76183#32⟩ := rfl
  have hsR_15 : shaStep ⟨0xb0524249#32, 0x044330b9#32, 0xdbb90199#32, 0x9e572c06#32, 0xab3e0ba9#32, 0x0f8005c9#32, 0x81436182#32, 0xae95ddea#32⟩ 0xc19bf174#32 0xa720efdc#32 = ⟨0x36d3a159#32, 0xb0524249#32, 0x044330b9#32, 0xdbb90199#32, 0x0d879805#32, 0xab3e0ba9#32, 0x0f8005c9#32, 0x81436182#32⟩ := rfl
  have hsL_16 : shaStep ⟨0x16dfa319#32, 0x305a4209#32, 0x56d038ae#32, 0xd2390199#32, 0x2d879805#32, 0xab3e0ba8#32, 0x5bf933d9#32, 0x08c76183#32⟩ 0xe49b69c1#32 0x51b403db#32 = ⟨0xcd420365#32, 0x16dfa319#32, 0x305a4209#32, 0x56d038ae#32, 0x64ada895#32, 0x2d879805#32, 0xab3e0ba8#32, 0x5bf933d9#32⟩ := rfl
  have hsR_16 : shaStep ⟨0x36d3a159#32, 0xb0524249#32, 0x044330b9#32, 0xdbb90199#32, 0x0d879805#32, 0xab3e0ba9#32, 0x0f8005c9#32, 0x81436182#32⟩ 0xe49b69c1#32 0x40b423db#32 = ⟨0xc7400365#32, 0x36d3a159#32, 0xb0524249#32, 0x044330b9#32, 0x64adaa95#32, 0x0d879805#32, 0xab3e0ba9#32, 0x0f8005c9#32⟩ := rfl
  have hsL_17 : shaStep ⟨0xcd420365#32, 0x16dfa319#32, 0x305a4209#32, 0x56d038ae#32, 0x64ada895#32, 0x2d879805#32, 0xab3e0ba8#32, 0x5bf933d9#32⟩ 0xefbe4786#32 0x4034517d#32 = ⟨0xc23b42b3#32, 0xcd420365#32, 0x16dfa319#32, 0x305a4209#32, 0xa43dfa5c#32, 0x64ada895#32, 0x2d879805#32, 0xab3e0ba8#32⟩ := rfl
  have hsR_17 : shaStep ⟨0xc7400365#32, 0x36d3a159#32, 0xb0524249#32, 0x044330b9#32, 0x64adaa95#32, 0x0d879805#32, 0xab3e0ba9#32, 0x0f8005c9#32⟩ 0xefbe4786#32 0xc034517d#32 = ⟨0xc23b42b3#32, 0xc7400365#32, 0x36d3a159#32, 0xb0524249#32, 0xa538c25f#32, 0x64adaa95#32, 0x0d879805#32, 0xab3e0ba9#32⟩ := rfl
  have hsL_18 : shaStep ⟨0xc23b42b3#32, 0xcd420365#32, 0x16dfa319#32, 0x305a4209#32, 0xa43dfa5c#32, 0x64ada895#32, 0x2d879805#32, 0xab3e0ba8#32⟩ 0x0fc19dc6#32 0xd7114fec#32 = ⟨0xb62f1122#32, 0xc23b42b3#32, 0xcd420365#32, 0x16dfa319#32, 0x1814417c#32, 0xa43dfa5c#32, 0x64ada895#32, 0x2d879805#32⟩ := rfl
  have hsR_18 : shaStep ⟨0xc23b42b3#32, 0xc7400365#32, 0x36d3a159#32, 0xb0524249#32, 0xa538c25f#32, 0x64adaa95#32, 0x0d879805#32, 0xab3e0ba9#32⟩ 0x0fc19dc6#32 0xd7114fec#32 = ⟨0x362f1122#32, 0xc23b42b3#32, 0xc7400365#32, 0x36d3a159#32, 0x1814417c#32, 0xa538c25f#32, 0x64adaa95#32, 0x0d879805#32⟩ := rfl
  have hsL_19 : shaStep ⟨0xb62f1122#32, 0xc23b42b3#32, 0xcd420365#32, 0x16dfa319#32, 0x1814417c#32, 0xa43dfa5c#32, 0x64ada895#32, 0x2d879805#32⟩ 0x240ca1cc#32 0xdf02286e#32 = ⟨0xca1e3ba8#32, 0xb62f1122#32, 0xc23b42b3#32, 0xcd420365#32, 0x81f7dbb6#32, 0x1814417c#32, 0xa43dfa5c#32, 0x64ada895#32⟩ := rfl
  have hsR_19 : shaStep ⟨0x362f1122#32, 0xc23b42b3#32, 0xc7400365#32, 0x36d3a159#32, 0x1814417c#32, 0xa538c25f#32, 0x64adaa95#32, 0x0d879805#32⟩ 0x240ca1cc#32 0xdf02286e#32 = ⟨0xca1e3ba8#32, 0x362f1122#32, 0xc23b42b3#32, 0xc7400365#32, 0x81e7dbf6#32, 0x1814417c#32, 0xa538c25f#32, 0x64adaa95#32⟩ := rfl
  have hsL_20 : shaStep ⟨0xca1e3ba8#32, 0xb62f1122#32, 0xc23b42b3#32, 0xcd420365#32, 0x81f7dbb6#32, 0x1814417c#32, 0xa43dfa5c#32, 0x64ada895#32⟩ 0x2de92c6f#32 0x54a077b8#32 = ⟨0xbbfc79e2#32, 0xca1e3ba8#32, 0xb62f1122#32, 0xc23b42b3#32, 0x2fcfec72#32, 0x81f7dbb6#32, 0x1814417c#32, 0xa43dfa5c#32⟩ := rfl
  have hsR_20 : shaStep ⟨0xca1e3ba8#32, 0x362f1122#32, 0xc23b42b3#32, 0xc7400365#32, 0x81e7dbf6#32, 0x1814417c#32, 0xa538c25f#32, 0x64adaa95#32⟩ 0x2de92c6f#32 0x54a077b8#32 = ⟨0xbbfc79e2#32, 0xca1e3ba8#32, 0x362f1122#32, 0xc23b42b3#32, 0x29cdec72#32, 0x81e7dbf6#32, 0x1814417c#32, 0xa538c25f#32⟩ := rfl
  have hsL_21 : shaStep ⟨0xbbfc79e2#32, 0xca1e3ba8#32, 0xb62f1122#32, 0xc23b42b3#32, 0x2fcfec72#32, 0x81f7dbb6#32, 0x1814417c#32, 0xa43dfa5c#32⟩ 0x4a7484aa#32 0x9e0688ff#32 = ⟨0x89e955b4#32, 0xbbfc79e2#32, 0xca1e3ba8#32, 0xb62f1122#32, 0x01d91351#32, 0x2fcfec72#32, 0x81f7dbb6#32, 0x1814417c#32⟩ := rfl
  have hsR_21 : shaStep ⟨0xbbfc79e2#32, 0xca1e3ba8#32, 0x362f1122#32, 0xc23b42b3#32, 0x29cdec72#32, 0x81e7dbf6#32, 0x1814417c#32, 0xa538c25f#32⟩ 0x4a7484aa#32 0x9e0688ff#32 = ⟨0x89e955b4#32, 0xbbfc79e2#32, 0xca1e3ba8#32, 0x362f1122#32, 0x01d91351#32, 0x29cdec72#32, 0x81e7dbf6#32, 0x1814417c#32⟩ := rfl
  have hsL_22 : shaStep ⟨0x89e955b4#32, 0xbbfc79e2#32, 0xca1e3ba8#32, 0xb62f1122#32, 0x01d91351#32, 0x2fcfec72#32, 0x81f7dbb6#32, 0x1814417c#32⟩ 0x5cb0a9dc#32 0xfd18e6e9#32 = ⟨0x6d01d4c6#32, 0x89e955b4#32, 0xbbfc79e2#32, 0xca1e3ba8#32, 0x6caba448#32, 0x01d91351#32, 0x2fcfec72#32, 0x81f7dbb6#32⟩ := rfl
  have hsR_22 : shaStep ⟨0x89e955b4#32, 0xbbfc79e2#32, 0xca1e3ba8#32, 0x362f1122#32, 0x01d91351#32, 0x29cdec72#32, 0x81e7dbf6#32, 0x1814417c#32⟩ 0x5cb0a9dc#32 0xfd18e6e9#32 = ⟨0x6d01d4c6#32, 0x89e955b4#32, 0xbbfc79e2#32, 0xca1e3ba8#32, 0xecaba448#32, 0x01d91351#32, 0x29cdec72#32, 0x81e7dbf6#32⟩ := rfl
  have hsL_23 : shaStep ⟨0x6d01d4c6#32, 0x89e955b4#32, 0xbbfc79e2#32, 0xca1e3ba8#32, 0x6caba448#32, 0x01d91351#32, 0x2fcfec72#32, 0x81f7dbb6#32⟩ 0x76f988da#32 0x3c44ea33#32 = ⟨0x1a7a1179#32, 0x6d01d4c6#32, 0x89e955b4#32, 0xbbfc79e2#32, 0x008ef2b0#32, 0x6caba448#32, 0x01d91351#32, 0x2fcfec72#32⟩ := rfl
  have hsR_23 : shaStep ⟨0x6d01d4c6#32, 0x89e955b4#32, 0xbbfc79e2#32, 0xca1e3ba8#32, 0xecaba448#32, 0x01d91351#32, 0x29cdec72#32, 0x81e7dbf6#32⟩ 0x76f988da#32 0x3c44ea33#32 = ⟨0x1a7a1179#32, 0x6d01d4c6#32, 0x89e955b4#32, 0xbbfc79e2#32, 0x008ef2b0#32, 0xecaba448#32, 0x01d91351#32, 0x29cdec72#32⟩ := rfl
  have hsL_24 : shaStep ⟨0x1a7a1179#32, 0x6d01d4c6#32, 0x89e955b4#32, 0xbbfc79e2#32, 0x008ef2b0#32, 0x6caba448#32, 0x01d91351#32, 0x2fcfec72#32⟩ 0x983e5152#32 0x66d9e746#32 = ⟨0x30bc423a#32, 0x1a7a1179#32, 0x6d01d4c6#32, 0x89e955b4#32, 0xbe3bb241#32, 0x008ef2b0#32, 0x6caba448#32, 0x01d91351#32⟩ := rfl
  have hsR_24 : shaStep ⟨0x1a7a1179#32, 0x6d01d4c6#32, 0x89e955b4#32, 0xbbfc79e2#32, 0x008ef2b0#32, 0xecaba448#32, 0x01d91351#32, 0x29cdec72#32⟩ 0x983e5152#32 0x6cdbe746#32 = ⟨0x30bc423a#32, 0x1a7a1179#32, 0x6d01d4c6#32, 0x89e955b4#32, 0xbe3bb241#32, 0x008ef2b0#32, 0xecaba448#32, 0x01d91351#32⟩ := rfl
  have hsL_25 : shaStep ⟨0x30bc423a#32, 0x1a7a1179#32, 0x6d01d4c6#32, 0x89e955b4#32, 0xbe3bb241#32, 0x008ef2b0#32, 0x6caba448#32, 0x01d91351#32⟩ 0xa831c66d#32 0x20a2c5dc#32 = ⟨0x037d2d2a#32, 0x30bc423a#32, 0x1a7a1179#32, 0x6d01d4c6#32, 0xe837b4b6#32, 0xbe3bb241#32, 0x008ef2b0#32, 0x6caba448#32⟩ := rfl
  have hsR_25 : shaStep ⟨0x30bc423a#32, 0x1a7a1179#32, 0x6d01d4c6#32, 0x89e955b4#32, 0xbe3bb241#32, 0x008ef2b0#32, 0xecaba448#32, 0x01d91351#32⟩ 0xa831c66d#32 0x20a2c5dc#32 = ⟨0x037d2d2a#32, 0x30bc423a#32, 0x1a7a1179#32, 0x6d01d4c6#32, 0xe837b4b6#32, 0xbe3bb241#32, 0x008ef2b0#32, 0xecaba448#32⟩ := rfl
  have hsL_26 : shaStep ⟨0x037d2d2a#32, 0x30bc423a#32, 0x1a7a1179#32, 0x6d01d4c6#32, 0xe837b4b6#32, 0xbe3bb241#32, 0x008ef2b0#32, 0x6caba448#32⟩ 0xb00327c8#32 0x3c44bff0#32 = ⟨0x880efb38#32, 0x037d2d2a#32, 0x30bc423a#32, 0x1a7a1179#32, 0xc558d616#32, 0xe837b4b6#32, 0xbe3bb241#32, 0x008ef2b0#32⟩ := rfl
  have hsR_26 : shaStep ⟨0x037d2d2a#32, 0x30bc423a#32, 0x1a7a1179#32, 0x6d01d4c6#32, 0xe837b4b6#32, 0xbe3bb241#32, 0x008ef2b0#32, 0xecaba448#32⟩ 0xb00327c8#32 0xbc44bff0#32 = ⟨0x880efb38#32, 0x037d2d2a#32, 0x30bc423a#32, 0x1a7a1179#32, 0xc558d616#32, 0xe837b4b6#32, 0xbe3bb241#32, 0x008ef2b0#32⟩ := rfl
  have hsL_27 : shaStep ⟨0x880efb38#32, 0x037d2d2a#32, 0x30bc423a#32, 0x1a7a1179#32, 0xc558d616#32, 0xe837b4b6#32, 0xbe3bb241#32, 0x008ef2b0#32⟩ 0xbf597fc7#32 0x63fc139b#32 = ⟨0x1426855c#32, 0x880efb38#32, 0x037d2d2a#32, 0x30bc423a#32, 0x6e390f02#32, 0xc558d616#32, 0xe837b4b6#32, 0xbe3bb241#32⟩ := rfl
  have hsL_28 : shaStep ⟨0x1426855c#32, 0x880efb38#32, 0x037d2d2a#32, 0x30bc423a#32, 0x6e390f02#32, 0xc558d616#32, 0xe837b4b6#32, 0xbe3bb241#32⟩ 0xc6e00bf3#32 0x488bfcff#32 = ⟨0x3d64317e#32, 0x1426855c#32, 0x880efb38#32, 0x037d2d2a#32, 0xb7f5564d#32, 0x6e390f02#32, 0xc558d616#32, 0xe837b4b6#32⟩ := rfl
  have hsL_29 : shaStep ⟨0x3d64317e#32, 0x1426855c#32, 0x880efb38#32, 0x037d2d2a#32, 0xb7f5564d#32, 0x6e390f02#32, 0xc558d616#32, 0xe837b4b6#32⟩ 0xd5a79147#32 0x677fd028#32 = ⟨0x41ee7a66#32, 0x3d64317e#32, 0x1426855c#32, 0x880efb38#32, 0x94d7d689#32, 0xb7f5564d#32, 0x6e390f02#32, 0xc558d616#32⟩ := rfl
  have hsL_30 : shaStep ⟨0x41ee7a66#32, 0x3d64317e#32, 0x1426855c#32, 0x880efb38#32, 0x94d7d689#32, 0xb7f5564d#32, 0x6e390f02#32, 0xc558d616#32⟩ 0x06ca6351#32 0x1e34e03d#32 = ⟨0x95e63484#32, 0x41ee7a66#32, 0x3d64317e#32, 0x1426855c#32, 0x0deef551#32, 0x94d7d689#32, 0xb7f5564d#32, 0x6e390f02#32⟩ := rfl
  have hsL_31 : shaStep ⟨0x95e63484#32, 0x41ee7a66#32, 0x3d64317e#32, 0x1426855c#32, 0x0deef551#32, 0x94d7d689#32, 0xb7f5564d#32, 0x6e390f02#32⟩ 0x14292967#32 0xdc66f3d7#32 = ⟨0x5e831187#32, 0x95e63484#32, 0x41ee7a66#32, 0x3d64317e#32, 0x43343636#32, 0x0deef551#32, 0x94d7d689#32, 0xb7f5564d#32⟩ := rfl
  have hsL_32 : shaStep ⟨0x5e831187#32, 0x95e63484#32, 0x41ee7a66#32, 0x3d64317e#32, 0x43343636#32, 0x0deef551#32, 0x94d7d689#32, 0xb7f5564d#32⟩ 0x27b70a85#32 0x454f1e1b#32 = ⟨0xee857e8e#32, 0x5e831187#32, 0x95e63484#32, 0x41ee7a66#32, 0x7e275283#32, 0x43343636#32, 0x0deef551#32, 0x94d7d689#32⟩ := rfl
  have hsL_33 : shaStep ⟨0xee857e8e#32, 0x5e831187#32, 0x95e63484#32, 0x41ee7a66#32, 0x7e275283#32, 0x43343636#32, 0x0deef551#32, 0x94d7d689#32⟩ 0x2e1b2138#32 0xb4d65c16#32 = ⟨0x42a76800#32, 0xee857e8e#32, 0x5e831187#32, 0x95e63484#32, 0x4be29dae#32, 0x7e275283#32, 0x43343636#32, 0x0deef551#32⟩ := rfl
  have hsL_34 : shaStep ⟨0x42a76800#32, 0xee857e8e#32, 0x5e831187#32, 0x95e63484#32, 0x4be29dae#32, 0x7e275283#32, 0x43343636#32, 0x0deef551#32⟩ 0x4d2c6dfc#32 0xf432f3ed#32 = ⟨0xb2bff183#32, 0x42a76800#32, 0xee857e8e#32, 0x5e831187#32, 0x2d12df50#32, 0x4be29dae#32, 0x7e275283#32, 0x43343636#32⟩ := rfl
  have hsL_35 : shaStep ⟨0xb2bff183#32, 0x42a76800#32, 0xee857e8e#32, 0x5e831187#32, 0x2d12df50#32, 0x4be29dae#32, 0x7e275283#32, 0x43343636#32⟩ 0x53380d13#32 0x75063a03#32 = ⟨0x0c943bd6#32, 0xb2bff183#32, 0x42a76800#32, 0xee857e8e#32, 0xe8fb6d86#32, 0x2d12df50#32, 0x4be29dae#32, 0x7e275283#32⟩ := rfl
  have hsL_36 : shaStep ⟨0x0c943bd6#32, 0xb2bff183#32, 0x42a76800#32, 0xee857e8e#32, 0xe8fb6d86#32, 0x2d12df50#32, 0x4be29dae#32, 0x7e275283#32⟩ 0x650a7354#32 0x3299cb92#32 = ⟨0x27d84c28#32, 0x0c943bd6#32, 0xb2bff183#32, 0x42a76800#32, 0x062c1ece#32, 0xe8fb6d86#32, 0x2d12df50#32, 0x4be29dae#32⟩ := rfl
  have hsL_37 : shaStep ⟨0x27d84c28#32, 0x0c943bd6#32, 0xb2bff183#32, 0x42a76800#32, 0x062c1ece#32, 0xe8fb6d86#32, 0x2d12df50#32, 0x4be29dae#32⟩ 0x766a0abb#32 0x8c7b513f#32 = ⟨0x9ffde112#32, 0x27d84c28#32, 0x0c943bd6#32, 0xb2bff183#32, 0xb2814239#32, 0x062c1ece#32, 0xe8fb6d86#32, 0x2d12df50#32⟩ := rfl
  have hsL_38 : shaStep ⟨0x9ffde112#32, 0x27d84c28#32, 0x0c943bd6#32, 0xb2bff183#32, 0xb2814239#32, 0x062c1ece#32, 0xe8fb6d86#32, 0x2d12df50#32⟩ 0x81c2c92e#32 0x11b4afb0#32 = ⟨0x552e089b#32, 0x9ffde112#32, 0x27d84c28#32, 0x0c943bd6#32, 0x9f21c338#32, 0xb2814239#32, 0x062c1ece#32, 0xe8fb6d86#32⟩ := rfl
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [compress39, expandW39, runSteps0To14, runSteps15To38, cv_sfs39_190324, mL_sfs39_190324, mR_sfs39_190324]
    rw [hwL_16, hwR_16, hwL_17, hwR_17, hwL_18, hwR_18, hwL_19, hwR_19,
        hwL_20, hwL_21, hwL_22, hwL_23, hwR_23, hwL_24, hwR_24, hwL_25, hwR_25,
        hwL_26, hwR_26, hwL_27, hwR_27, hwL_28, hwR_28, hwL_29, hwL_30,
        hwL_31, hwR_31, hwL_32, hwR_32, hwL_33, hwR_33,
        hwL_34, hwL_35, hwL_36, hwL_37, hwL_38,
        hsL_0, hsL_1, hsL_2, hsL_3, hsL_4, hsL_5, hsL_6, hsL_7,
        hsL_8, hsR_8, hsL_9, hsR_9, hsL_10, hsR_10, hsL_11, hsR_11,
        hsL_12, hsR_12, hsL_13, hsR_13, hsL_14, hsR_14, hsL_15, hsR_15,
        hsL_16, hsR_16, hsL_17, hsR_17, hsL_18, hsR_18, hsL_19, hsR_19,
        hsL_20, hsR_20, hsL_21, hsR_21, hsL_22, hsR_22, hsL_23, hsR_23,
        hsL_24, hsR_24, hsL_25, hsR_25, hsL_26, hsR_26]
  · dsimp only [compress39, expandW39, runSteps0To14, runSteps15To38, cv_sfs39_190324, mL_sfs39_190324]
    rw [hwL_16, hwL_17, hwL_18, hwL_19, hwL_20, hwL_21, hwL_22, hwL_23, hwL_24, hwL_25,
        hwL_26, hwL_27, hwL_28, hwL_29, hwL_30, hwL_31, hwL_32, hwL_33,
        hwL_34, hwL_35, hwL_36, hwL_37, hwL_38,
        hsL_0, hsL_1, hsL_2, hsL_3, hsL_4, hsL_5, hsL_6, hsL_7,
        hsL_8, hsL_9, hsL_10, hsL_11, hsL_12, hsL_13, hsL_14, hsL_15,
        hsL_16, hsL_17, hsL_18, hsL_19, hsL_20, hsL_21, hsL_22, hsL_23,
        hsL_24, hsL_25, hsL_26, hsL_27, hsL_28, hsL_29, hsL_30, hsL_31,
        hsL_32, hsL_33, hsL_34, hsL_35, hsL_36, hsL_37, hsL_38]
    rfl
  · dsimp only [runSteps0To17, runSteps0To14, expandW39, cv_sfs39_190324, mL_sfs39_190324]
    rw [hwL_16, hwL_17, hsL_0, hsL_1, hsL_2, hsL_3, hsL_4, hsL_5, hsL_6, hsL_7,
        hsL_8, hsL_9, hsL_10, hsL_11, hsL_12, hsL_13, hsL_14, hsL_15, hsL_16, hsL_17]
    rfl
  · dsimp only [runSteps0To17, runSteps0To14, expandW39, cv_sfs39_190324, mR_sfs39_190324]
    rw [hwR_16, hwR_17, hsL_0, hsL_1, hsL_2, hsL_3, hsL_4, hsL_5, hsL_6, hsL_7,
        hsR_8, hsR_9, hsR_10, hsR_11, hsR_12, hsR_13, hsR_14, hsR_15, hsR_16, hsR_17]
    rfl
  · dsimp only [expandW39, mL_sfs39_190324]
    rw [hwL_16, hwL_17, hwL_18, hwL_19, hwL_20, hwL_21, hwL_22, hwL_23, hwL_24, hwL_25]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [expandW39, mL_sfs39_190324, mR_sfs39_190324]
    rw [hwL_16, hwR_16, hwL_17, hwR_17, hwL_18, hwR_18, hwL_19, hwR_19,
        hwL_20, hwL_22, hwL_24, hwR_24, hwL_26, hwR_26]
    rfl

-- ============================================================================
-- 32-bit DEC_CAP_2K (u8 unary-8 L0 + u8 binary L1 + u16 binary HI) &
-- Stage-3 Dual-8-Lane popcount(surv8) <= 3 Global Soundness
-- ============================================================================

def popcount8 (x : BitVec 8) : Nat :=
  (List.range 8).foldl (fun acc i => acc + if x.getLsbD i then 1 else 0) 0

def unary8 (k : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (2 ^ k - 1)

structure DecCap2k where
  l0 : BitVec 8
  l1 : BitVec 8
  hi : BitVec 16
deriving DecidableEq, Repr

def DecCap2k.rem (s : DecCap2k) : Nat :=
  s.hi.toNat * 2048 + s.l1.toNat * 8 + popcount8 s.l0

def DecCap2k.Valid (s : DecCap2k) : Prop :=
  ∃ k0, k0 ≤ 8 ∧ s.l0 = unary8 k0

def DecCap2k.step (s : DecCap2k) : Option DecCap2k :=
  if (s.l0 &&& 1#8) == 0#8 then
    if s.l1 == 0#8 then
      if s.hi == 0#16 then none
      else some ⟨0x7f#8, 0xff#8, s.hi - 1#16⟩
    else some ⟨0x7f#8, s.l1 - 1#8, s.hi⟩
  else some ⟨s.l0 >>> 1, s.l1, s.hi⟩

theorem dec_cap_2k_sound (s : DecCap2k) (hv : s.Valid) :
    (s.step = none ↔ s.rem = 0) ∧
    (∀ s', s.step = some s' → s'.Valid ∧ s'.rem + 1 = s.rem) := by
  rcases hv with ⟨k0, hk0, hl0⟩
  have hcheck : ∀ k, k ≤ 8 →
      popcount8 (unary8 k) = k ∧
      (((unary8 k &&& 1#8) == 0#8) = decide (k = 0)) ∧
      (0 < k → (unary8 k) >>> 1 = unary8 (k - 1)) := by
    intro k hk
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | 8 => decide
    | n + 9 => omega
  have ⟨hpc, hzero, hshr⟩ := hcheck k0 hk0
  have hrem_s : s.rem = s.hi.toNat * 2048 + s.l1.toNat * 8 + k0 := by
    simp only [DecCap2k.rem, hl0, hpc]
  cases k0 with
  | zero =>
    have hc0 : ((s.l0 &&& 1#8) == 0#8) = true := by rw [hl0]; exact hzero
    by_cases hl1 : s.l1 = 0#8
    · have hl1_b : (s.l1 == 0#8) = true := by simp [hl1]
      by_cases hhi : s.hi = 0#16
      · have hhi_b : (s.hi == 0#16) = true := by simp [hhi]
        have hstep : s.step = none := by simp [DecCap2k.step, hc0, hl1_b, hhi_b]
        have hrem0 : s.rem = 0 := by rw [hrem_s, hl1, hhi]; rfl
        refine ⟨by simp [hstep, hrem0], ?_⟩
        intro s' h; rw [hstep] at h; cases h
      · have hhi_b : (s.hi == 0#16) = false := beq_false_of_ne hhi
        have hhi_pos : 0 < s.hi.toNat :=
          Nat.pos_of_ne_zero (fun hz => hhi (BitVec.eq_of_toNat_eq (by simpa using hz)))
        have hsub : (s.hi - 1#16).toNat = s.hi.toNat - 1 := by
          rw [BitVec.toNat_sub]; have hlt := s.hi.isLt
          have h1 : (1#16 : BitVec 16).toNat = 1 := rfl
          rw [h1]; omega
        have hstep : s.step = some ⟨0x7f#8, 0xff#8, s.hi - 1#16⟩ := by
          simp [DecCap2k.step, hc0, hl1_b, hhi_b]
        refine ⟨?_, ?_⟩
        · constructor
          · intro h; rw [hstep] at h; cases h
          · intro h0; omega
        · intro s' hs'; rw [hstep] at hs'; cases hs'
          refine ⟨⟨7, by omega, rfl⟩, ?_⟩
          have hp7 : popcount8 0x7f#8 = 7 := by decide
          have h255 : (0xff#8 : BitVec 8).toNat = 255 := rfl
          have hl1z : s.l1.toNat = 0 := by rw [hl1]; rfl
          rw [hrem_s]
          simp only [DecCap2k.rem, hp7, h255, hsub]
          omega
    · have hl1_b : (s.l1 == 0#8) = false := beq_false_of_ne hl1
      have hl1_pos : 0 < s.l1.toNat :=
        Nat.pos_of_ne_zero (fun hz => hl1 (BitVec.eq_of_toNat_eq (by simpa using hz)))
      have hsub : (s.l1 - 1#8).toNat = s.l1.toNat - 1 := by
        rw [BitVec.toNat_sub]; have hlt := s.l1.isLt
        have h1 : (1#8 : BitVec 8).toNat = 1 := rfl
        rw [h1]; omega
      have hstep : s.step = some ⟨0x7f#8, s.l1 - 1#8, s.hi⟩ := by
        simp [DecCap2k.step, hc0, hl1_b]
      refine ⟨?_, ?_⟩
      · constructor
        · intro h; rw [hstep] at h; cases h
        · intro h0; omega
      · intro s' hs'; rw [hstep] at hs'; cases hs'
        refine ⟨⟨7, by omega, rfl⟩, ?_⟩
        have hp7 : popcount8 0x7f#8 = 7 := by decide
        rw [hrem_s]
        simp only [DecCap2k.rem, hp7, hsub]
        omega
  | succ k0' =>
    have hc0 : ((s.l0 &&& 1#8) == 0#8) = false := by rw [hl0]; exact hzero
    have hstep : s.step = some ⟨s.l0 >>> 1, s.l1, s.hi⟩ := by simp [DecCap2k.step, hc0]
    refine ⟨?_, ?_⟩
    · constructor
      · intro h; rw [hstep] at h; cases h
      · intro h0; omega
    · intro s' hs'; rw [hstep] at hs'; cases hs'
      have hl0' : s.l0 >>> 1 = unary8 k0' := by rw [hl0]; exact hshr (by omega)
      have hpc' : popcount8 (unary8 k0') = k0' := (hcheck k0' (by omega)).1
      refine ⟨⟨k0', by omega, hl0'⟩, ?_⟩
      rw [hrem_s]
      simp only [DecCap2k.rem, hl0', hpc']
      omega

-- Exhaustive pure-kernel proof that for 190324_W12_E18Z, at most 3 of the 8 w11[0..2]
-- lanes can match any (kp, fib) modulo 2^8 (hence popcount(surv19) <= 3 universally!)
def s3Lo8Key (a2_8 : Nat) (b4 : Nat) (w02 : Nat) : Option (Nat × Nat) :=
  let a4 := 0xe2
  let a5 := 0x05
  let e8 := 0xf8
  let e9 := 0x40
  let e7b := 0x36
  let ce6 := 0x6c
  let ca3 := 0xa8
  let ckp := 0xd3
  let wd4 := (b4 ^^^ 1) &&& 1
  let w11 := (wd4 <<< 4) ||| w02
  let a3 := (ca3 + 256 - w11) % 256
  let e7 := (a3 + e7b) % 256
  let m54 := (a5 &&& a4) ^^^ (a5 &&& a3) ^^^ (a4 &&& a3)
  let c6 := (ce6 + 256 - m54) % 256
  let ch98 := (e9 &&& e8) ^^^ ((255 - e9) &&& e7)
  let kp := (ckp + 512 - c6 - ch98) % 256
  if ((kp >>> 3) &&& 1) != 0 || ((kp >>> 4) &&& 1) != b4 then none
  else
    let e6 := (c6 + a2_8) % 256
    let m43 := (a4 &&& a3) ^^^ (a4 &&& a2_8) ^^^ (a3 &&& a2_8)
    let ch87 := (e8 &&& e7) ^^^ ((255 - e8) &&& e6)
    let fb := (m43 + 256 - ch87) % 256
    some (kp, fb)

def s3MaxSurv8For (a2_8 b4 : Nat) : Nat :=
  let ks := (List.range 8).filterMap (s3Lo8Key a2_8 b4)
  ks.foldl (fun mx k => Nat.max mx (ks.count k)) 0

def s3CheckRange (base : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let a2_8 := base + n
    (s3MaxSurv8For a2_8 0 ≤ 3) && (s3MaxSurv8For a2_8 1 ≤ 3) && s3CheckRange base n

def s3AllSurv8Le3 : Bool :=
  s3CheckRange   0 32 && s3CheckRange  32 32 && s3CheckRange  64 32 && s3CheckRange  96 32 &&
  s3CheckRange 128 32 && s3CheckRange 160 32 && s3CheckRange 192 32 && s3CheckRange 224 32

theorem s3_surv8_popcount_le_3 : s3AllSurv8Le3 = true := by
  have h0 : s3CheckRange   0 32 = true := by decide
  have h1 : s3CheckRange  32 32 = true := by decide
  have h2 : s3CheckRange  64 32 = true := by decide
  have h3 : s3CheckRange  96 32 = true := by decide
  have h4 : s3CheckRange 128 32 = true := by decide
  have h5 : s3CheckRange 160 32 = true := by decide
  have h6 : s3CheckRange 192 32 = true := by decide
  have h7 : s3CheckRange 224 32 = true := by decide
  simp [s3AllSurv8Le3, h0, h1, h2, h3, h4, h5, h6, h7]

-- ============================================================================
-- Pure-kernel axiom audit (only standard Lean core axioms; 0 sorry / 0 custom)
-- ============================================================================

#print axioms v61_190324_st17_eval
#print axioms v61_190324_steps_0_18_and_schedule
#print axioms bv32_add_getLsbD_succ_of_both_false
#print axioms shaStep_a_eq_e_add_c18
#print axioms maj32_bit_eq_forces_a18_eq_a17
#print axioms ch32_bit_eq_forces_e18_false
#print axioms step18_highway_carry_bit_law
#print axioms step18_hidden_highway_bit17_law
#print axioms step18_hidden_highway_bit25_law
#print axioms v61_190324_hidden_highway_cliffs_cleared
#print axioms dc_step_sound
#print axioms pick_r_bl_sound
#print axioms s1_epil_x1v_sound
#print axioms s1_s9_bl_sound
#print axioms twin_pow2_shifts_sound
#print axioms dec_cap_4k_init_sound
#print axioms dec_cap_4k_aligned_init_sound
#print axioms dec_cap_4k_sound
#print axioms dec_cap_2k_sound
#print axioms s3_surv8_popcount_le_3
#print axioms suffix24_equiv_sound
#print axioms v61_190324_fips39_sfs_collision_witness

end Sha256R39B31V61Proofs
