import MiniRustLean.Library.BundlesInt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `u64::pow` and `i64::pow`

Exponentiation by squaring, for every exponent whose power is in the type's range (else it panics). The body has two loops, for
an exponent known at compile time and for any other; `minimize` translates the second as the one taken. Its loop is proved
by induction on the exponent (`powFrame`, `powLocals`: the machine at the loop's head), in one theorem per type, with the
arithmetic (no product overflows) first.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

/-! ## The arithmetic of the loop

`acc * base ^ e = R` at the head of the loop, and `R` in the type's range: the products the loop computes stay in the range. -/

/-- The exponent halved: the even and the odd case of the invariant. -/
theorem pow_split (acc base : Int) (q : Nat) :
    acc * base ^ (2 * q) = acc * (base * base) ^ q ∧ acc * base ^ (2 * q + 1) = acc * base * (base * base) ^ q := by
  constructor
  · rw [pow_mul, pow_two]
  · rw [pow_succ, pow_mul, pow_two]; ring

/-- A factor of a product with a positive cofactor lies between the bounds of the product. -/
theorem factor_bounds {x t lo hi : Int} (ht : 1 ≤ t) (hlo : lo ≤ 0) (h0 : lo ≤ x * t) (h1 : x * t < hi) (hhi : 0 < hi) :
    lo ≤ x ∧ x < hi := by
  constructor
  · by_cases hx : 0 ≤ x
    · omega
    · nlinarith
  · by_cases hx : 0 ≤ x
    · nlinarith
    · omega

/-- The accumulator's product, `i64`: `base` is negative only before the first squaring, when `acc = 1`. -/
theorem i64_pow_acc {acc base : Int} {q : Nat} (hb : -9223372036854775808 ≤ base ∧ base < 9223372036854775808)
    (hs : acc = 1 ∨ 0 ≤ base) (h0 : -9223372036854775808 ≤ acc * base ^ (2 * q + 1))
    (h1 : acc * base ^ (2 * q + 1) < 9223372036854775808) :
    -9223372036854775808 ≤ acc * base ∧ acc * base < 9223372036854775808 := by
  rw [(pow_split acc base q).2] at h0 h1
  by_cases hz : base = 0
  · subst hz; simp
  · refine factor_bounds ?_ (by omega) h0 h1 (by omega)
    have : 0 < base * base := mul_self_pos.mpr hz
    have := pow_pos this q
    omega

/-- The square of the base, `i64`, when the exponent is at least 2. -/
theorem i64_pow_sq {acc base : Int} {q ρ : Nat} (hq : 1 ≤ q) (ha : acc ≠ 0 ∨ base = 0)
    (h0 : -9223372036854775808 ≤ acc * base ^ (2 * q + ρ)) (h1 : acc * base ^ (2 * q + ρ) < 9223372036854775808) :
    base * base < 9223372036854775808 := by
  by_cases hz : base = 0
  · subst hz; simp
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have ha' : acc ≠ 0 := by tauto
  have e : acc * base ^ (2 * (p + 1) + ρ) = (base * base) * (acc * base ^ (2 * p + ρ)) := by ring
  rw [e] at h0 h1
  have hu : acc * base ^ (2 * p + ρ) ≠ 0 := mul_ne_zero ha' (pow_ne_zero _ hz)
  have hy : 0 < base * base := mul_self_pos.mpr hz
  generalize acc * base ^ (2 * p + ρ) = u at *
  rcases lt_or_gt_of_ne hu with h | h
  · have h2 : base * base * u ≤ base * base * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h3 : base * base ≤ 9223372036854775808 := by omega
    by_contra hc
    have h4 : base * base = 9223372036854775808 := by omega
    rcases le_or_gt 0 base with hb | hb
    · rcases le_or_gt base 3037000499 with h5 | h5 <;> nlinarith
    · rcases le_or_gt (-3037000499) base with h5 | h5 <;> nlinarith
  · have h2 : base * base * 1 ≤ base * base * u := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- The two products, `u64`. -/
theorem u64_pow_acc {acc base : Int} {q : Nat} (ha : 0 ≤ acc) (hb : 0 ≤ base)
    (h1 : acc * base ^ (2 * q + 1) < 18446744073709551616) : 0 ≤ acc * base ∧ acc * base < 18446744073709551616 := by
  have hn := Int.mul_nonneg ha hb
  refine ⟨hn, ?_⟩
  rw [(pow_split acc base q).2] at h1
  by_cases hz : base = 0
  · subst hz; simp
  · have h2 : 0 < base * base := mul_self_pos.mpr hz
    have := pow_pos h2 q
    exact (factor_bounds (lo := 0) (by omega) (by omega) (Int.mul_nonneg hn (by omega)) h1 (by omega)).2

theorem u64_pow_sq {acc base : Int} {q ρ : Nat} (hq : 1 ≤ q) (hb : 0 ≤ base) (ha : 1 ≤ acc ∨ base = 0)
    (h1 : acc * base ^ (2 * q + ρ) < 18446744073709551616) : 0 ≤ base * base ∧ base * base < 18446744073709551616 := by
  refine ⟨Int.mul_nonneg hb hb, ?_⟩
  by_cases hz : base = 0
  · subst hz; simp
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have ha' : 1 ≤ acc := by tauto
  have e : acc * base ^ (2 * (p + 1) + ρ) = (base * base) * (acc * base ^ (2 * p + ρ)) := by ring
  rw [e] at h1
  have hu : 0 < acc * base ^ (2 * p + ρ) := mul_pos (by omega) (pow_pos (by omega) _)
  exact (factor_bounds (lo := 0) (by omega) (by omega) (Int.mul_nonneg (Int.mul_nonneg hb hb) (by omega)) h1 (by omega)).2

/-! ## The loop -/

/-- `minirust_return_eq` at the exit of a loop: the exit's dead allocations taken apart (`minirust_junk_parts`), with those of
the earlier iterations by assumption. -/
local macro "minirust_return_junk" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    apply CallExit.of_bytes
    on_goal 1 =>
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts
    all_goals minirust_bytes_eq))

/-- The frame of `pow` at the head of its loop (block 16): the arguments at `x1`, `x2` (the exponent, halved by every
iteration), `base` at `a7`, `acc` at `a8`; the locals whose storage lives through the whole call at `a6` to `a46`. -/
def powFrame (f : Function) (k r : Nat) (raddr x0 x1 x2 a6 a12 a21 a22 a25 a26 a28 a31 a39 a42 a43 a46 a7 a8 a9 a32 : Int)
    (nb : BbName) (ub : Option BbName) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨6⟩, ⟨a6, some (⟨k + 3⟩, ())⟩), (⟨12⟩, ⟨a12, some (⟨k + 4⟩, ())⟩), (⟨21⟩, ⟨a21, some (⟨k + 5⟩, ())⟩),
      (⟨22⟩, ⟨a22, some (⟨k + 6⟩, ())⟩), (⟨25⟩, ⟨a25, some (⟨k + 7⟩, ())⟩), (⟨26⟩, ⟨a26, some (⟨k + 8⟩, ())⟩),
      (⟨28⟩, ⟨a28, some (⟨k + 9⟩, ())⟩), (⟨31⟩, ⟨a31, some (⟨k + 10⟩, ())⟩), (⟨39⟩, ⟨a39, some (⟨k + 11⟩, ())⟩),
      (⟨42⟩, ⟨a42, some (⟨k + 12⟩, ())⟩), (⟨43⟩, ⟨a43, some (⟨k + 13⟩, ())⟩), (⟨46⟩, ⟨a46, some (⟨k + 14⟩, ())⟩),
      (⟨7⟩, ⟨a7, some (⟨k + 18⟩, ())⟩), (⟨8⟩, ⟨a8, some (⟨k + 19⟩, ())⟩), (⟨9⟩, ⟨a9, some (⟨k + 20⟩, ())⟩),
      (⟨32⟩, ⟨a32, some (⟨k + 22⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨16⟩
    next_stmt := 0
    extra := () }

/-- The allocations of the call at the loop's head: `d1` the first argument, `d2` the exponent, `d7` `base`, `d8` `acc`; `d39`,
`d43` and `d46` the results of the last iteration's checked operations; `j3`, `j4`, `j5`, `j10` dead locals. -/
def powLocals (x0 x1 x2 a6 a12 a21 a22 a25 a26 a28 a31 a39 a42 a43 a46 a7 a8 a9 a32 : Int)
    (d1 d2 d7 d8 d39 d43 d46 : Array (AbstractByte BasicProvenance)) (j3 j4 j5 j10 : Allocation) : List Allocation :=
  [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨d1, x1, 8, .Stack, true, ()⟩, ⟨d2, x2, 4, .Stack, true, ()⟩,
   ⟨#[], a6, 1, .Stack, true, ()⟩, ⟨#[], a12, 1, .Stack, true, ()⟩, ⟨Array.replicate 16 .Uninit, a21, 8, .Stack, true, ()⟩,
   ⟨Array.replicate 1 .Uninit, a22, 1, .Stack, true, ()⟩, ⟨Array.replicate 16 .Uninit, a25, 8, .Stack, true, ()⟩,
   ⟨#[], a26, 1, .Stack, true, ()⟩, ⟨#[], a28, 1, .Stack, true, ()⟩, ⟨Array.replicate 16 .Uninit, a31, 8, .Stack, true, ()⟩,
   ⟨d39, a39, 8, .Stack, true, ()⟩, ⟨#[], a42, 1, .Stack, true, ()⟩, ⟨d43, a43, 1, .Stack, true, ()⟩,
   ⟨d46, a46, 8, .Stack, true, ()⟩, j3, j4, j5, ⟨d7, a7, 8, .Stack, true, ()⟩, ⟨d8, a8, 8, .Stack, true, ()⟩,
   ⟨#[.Init 0 none], a9, 1, .Stack, true, ()⟩, j10, ⟨#[], a32, 1, .Stack, true, ()⟩]

/-- An array of 16 bytes, its bytes variables. -/
theorem bytes_size16 {d : Array (AbstractByte BasicProvenance)} (h : d.size = 16) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
      d = #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ => exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-- **The loop of `u64::pow`**, by induction on the exponent left: at its head `acc * base ^ e = R`, and the call returns `R`. -/
theorem u64Pow_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U64Pow.Names) (hb : U64Pow.Body prog ns) (hp : U64Pow.Ptrs fp ns) (R : Int) (hR0 : 0 ≤ R) (hR1 : R < 18446744073709551616)
    (r : Nat) (raddr x0 x1 x2 a6 a12 a21 a22 a25 a26 a28 a31 a39 a42 a43 a46 a7 a8 a9 a32 : Int)
    (hr : LocalAddr raddr 8 8) (h0 : LocalAddr x0 8 8) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 4 4) (h6 : LocalAddr a6 1 0)
    (h12 : LocalAddr a12 1 0) (h21 : LocalAddr a21 8 16) (h22 : LocalAddr a22 1 1) (h25 : LocalAddr a25 8 16)
    (h26 : LocalAddr a26 1 0) (h28 : LocalAddr a28 1 0) (h31 : LocalAddr a31 8 16) (h39 : LocalAddr a39 8 16)
    (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h46 : LocalAddr a46 8 16) (h7 : LocalAddr a7 8 8)
    (h8 : LocalAddr a8 8 8) (h9 : LocalAddr a9 1 1) (h32 : LocalAddr a32 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (out : String) (pre : List Allocation) (hslot : RetSlot pre r raddr 8 8) (d1 : Array (AbstractByte BasicProvenance)) (hd1 : d1.size = 8)
    (j3 j4 j5 j10 : Allocation) (hj3 : j3.live = false ∧ j3.kind = .Stack) (hj4 : j4.live = false ∧ j4.kind = .Stack)
    (hj5 : j5.live = false ∧ j5.kind = .Stack) (hj10 : j10.live = false ∧ j10.kind = .Stack) :
    ∀ (e : Nat) (base acc : Int) (d2 d7 d8 d39 d43 d46 : Array (AbstractByte BasicProvenance)) (junk : List Allocation)
      (accs : List Access) (c : Nat),
      1 ≤ e → e < 4294967296 → 0 ≤ base → base < 18446744073709551616 → 0 ≤ acc → acc < 18446744073709551616 → 1 ≤ acc ∨ base = 0 → acc * base ^ e = R →
      d2 = i32Bytes e → d7 = u64Bytes base → d8 = u64Bytes acc → d39.size = 16 → d43.size = 1 → d46.size = 16 →
      (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp pre r raddr 8 (u64Bytes R) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ (powLocals x0 x1 x2 a6 a12 a21 a22 a25 a26 a28 a31 a39 a42 a43 a46 a7 a8 a9 a32 d1 d2 d7 d8 d39 d43 d46 j3 j4 j5 j10 ++ junk)) accs
          (powFrame (U64Pow.num_pow ns) pre.length r raddr x0 x1 x2 a6 a12 a21 a22 a25 a26 a28 a31 a39 a42 a43 a46 a7 a8 a9 a32 nb ub :: cf :: callers) out c) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro base acc d2 d7 d8 d39 d43 d46 junk accs c he0 he1 hb0 hb1 ha0 ha1 hi hR hd2 hd7 hd8 hd39 hd43 hd46 hj
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hS, hS'⟩ := hslot.elim8
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, rfl⟩ := bytes_size16 hd39
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rfl⟩ := bytes_size16 hd46
  obtain ⟨l43⟩ := d43
  obtain ⟨z0, rfl⟩ := List.length_eq_one_iff.mp hd43
  subst hd2 hd7 hd8
  obtain ⟨q, he | he⟩ : ∃ q, e = 2 * q ∨ e = 2 * q + 1 := ⟨e / 2, by omega⟩
  · subst he
    have hq : 1 ≤ q := by omega
    obtain ⟨s0, s1⟩ := u64_pow_sq (ρ := 0) hq hb0 hi (by rw [← hR] at hR1; exact hR1)
    minirust_facts
    simp only [powFrame, powLocals, callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_steps_to_block 16 0
    try simp only [List.append_assoc, List.cons_append] at ⊢
    refine ih q (by omega) (base * base) acc _ _ _ _ _ _ (junk ++ _) _ _ hq (by omega) (by omega) (by omega) (by omega) (by omega) ?hi ?hR ?h2 ?h7 ?h8 rfl rfl rfl ?hj
    case hi => exact hi.imp id fun h => by rw [h]; rfl
    case hR => rw [← hR]; exact ((pow_split acc base q).1).symm
    case h2 => minirust_bytes_eq
    case h7 => minirust_bytes_eq
    case h8 => minirust_bytes_eq
    case hj => minirust_junk_parts
  · subst he
    by_cases hq0 : q = 0
    · subst hq0
      obtain rfl : R = acc * base := by rw [← hR]; ring
      obtain ⟨hl3, hk3⟩ := hj3
      obtain ⟨hl4, hk4⟩ := hj4
      obtain ⟨hl5, hk5⟩ := hj5
      obtain ⟨hl10, hk10⟩ := hj10
      minirust_facts
      simp only [powFrame, powLocals, callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_run 24
      all_goals first | exact not_not.mpr hd1.symm | minirust_return_junk
    · have hq : 1 ≤ q := by omega
      obtain ⟨m0, m1⟩ := u64_pow_acc (q := q) ha0 hb0 (by rw [hR]; exact hR1)
      obtain ⟨s0, s1⟩ := u64_pow_sq (ρ := 1) hq hb0 hi (by rw [← hR] at hR1; exact hR1)
      minirust_facts
      simp only [powFrame, powLocals, callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_steps_to_block 16 0
      try simp only [List.append_assoc, List.cons_append] at ⊢
      refine ih q (by omega) (base * base) (acc * base) _ _ _ _ _ _ (junk ++ _) _ _ hq (by omega) (by omega) (by omega) (by omega) (by omega) ?hi ?hR ?h2 ?h7 ?h8 rfl rfl rfl ?hj
      case hi =>
        rcases hi with h | h
        · by_cases hz : base = 0
          · exact .inr (by rw [hz]; rfl)
          · exact .inl (Int.mul_pos (by omega) (by omega))
        · exact .inr (by rw [h]; rfl)
      case hR => rw [← hR]; exact ((pow_split acc base q).2).symm
      case h2 => minirust_bytes_eq
      case h7 => minirust_bytes_eq
      case h8 => minirust_bytes_eq
      case hj => minirust_junk_parts

/-- **`u64::pow(a, n)`** without overflow is `a ^ n`. -/
theorem u64Pow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U64Pow.Names) (hb : U64Pow.Body prog ns) (hp : U64Pow.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a : Int) (n : Nat),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 4 4 →
      0 ≤ a →
      a < 18446744073709551616 →
      n < 4294967296 →
      0 ≤ a ^ n →
      a ^ n < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (a ^ n)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes a), x1, 8, .Stack, true, ()⟩,
                   ⟨i32Bytes n, x2, 4, .Stack, true, ()⟩])
          acc (callFrame2 (U64Pow.num_pow ns) 26 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out a n hk hslot hr h0 h1 h2 g0 g1 g2 g3 g4
  subst hk
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  by_cases hn : n = 0
  · subst hn
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24
    all_goals minirust_return_eq
  · minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
    minirust_steps_to_block 16 0
    refine u64Pow_loop o prog gp fp vp ns hb0 hp0 (a ^ n) (by omega) (by omega) r raddr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hr h0 h1 h2 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      cf callers nb ub out pre hslot _ rfl _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ n a 1 _ _ _ _ _ _ []
      _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (Int.one_mul _) ?_ ?_ ?_ (by rfl) (by rfl) (by rfl) (by simp)
    all_goals minirust_bytes_eq

/-- **The loop of `i64::pow`**, by induction on the exponent left: at its head `acc * base ^ e = R`, and the call returns `R`. -/
theorem i64Pow_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Pow.Names) (hb : I64Pow.Body prog ns) (hp : I64Pow.Ptrs fp ns) (R : Int) (hR0 : -9223372036854775808 ≤ R) (hR1 : R < 9223372036854775808)
    (r : Nat) (raddr x0 x1 x2 a6 a12 a21 a22 a25 a26 a28 a31 a39 a42 a43 a46 a7 a8 a9 a32 : Int)
    (hr : LocalAddr raddr 8 8) (h0 : LocalAddr x0 8 8) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 4 4) (h6 : LocalAddr a6 1 0)
    (h12 : LocalAddr a12 1 0) (h21 : LocalAddr a21 8 16) (h22 : LocalAddr a22 1 1) (h25 : LocalAddr a25 8 16)
    (h26 : LocalAddr a26 1 0) (h28 : LocalAddr a28 1 0) (h31 : LocalAddr a31 8 16) (h39 : LocalAddr a39 8 16)
    (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h46 : LocalAddr a46 8 16) (h7 : LocalAddr a7 8 8)
    (h8 : LocalAddr a8 8 8) (h9 : LocalAddr a9 1 1) (h32 : LocalAddr a32 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (out : String) (pre : List Allocation) (hslot : RetSlot pre r raddr 8 8) (d1 : Array (AbstractByte BasicProvenance)) (hd1 : d1.size = 8)
    (j3 j4 j5 j10 : Allocation) (hj3 : j3.live = false ∧ j3.kind = .Stack) (hj4 : j4.live = false ∧ j4.kind = .Stack)
    (hj5 : j5.live = false ∧ j5.kind = .Stack) (hj10 : j10.live = false ∧ j10.kind = .Stack) :
    ∀ (e : Nat) (base acc : Int) (d2 d7 d8 d39 d43 d46 : Array (AbstractByte BasicProvenance)) (junk : List Allocation)
      (accs : List Access) (c : Nat),
      1 ≤ e → e < 4294967296 → -9223372036854775808 ≤ base → base < 9223372036854775808 → -9223372036854775808 ≤ acc → acc < 9223372036854775808 → (acc = 1 ∨ 0 ≤ base) ∧ (acc ≠ 0 ∨ base = 0) → acc * base ^ e = R →
      d2 = i32Bytes e → d7 = (i64Bytes base).toArray → d8 = (i64Bytes acc).toArray → d39.size = 16 → d43.size = 1 → d46.size = 16 →
      (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp pre r raddr 8 ((i64Bytes R).toArray) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ (powLocals x0 x1 x2 a6 a12 a21 a22 a25 a26 a28 a31 a39 a42 a43 a46 a7 a8 a9 a32 d1 d2 d7 d8 d39 d43 d46 j3 j4 j5 j10 ++ junk)) accs
          (powFrame (I64Pow.num_pow ns) pre.length r raddr x0 x1 x2 a6 a12 a21 a22 a25 a26 a28 a31 a39 a42 a43 a46 a7 a8 a9 a32 nb ub :: cf :: callers) out c) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro base acc d2 d7 d8 d39 d43 d46 junk accs c he0 he1 hb0 hb1 ha0 ha1 hi hR hd2 hd7 hd8 hd39 hd43 hd46 hj
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hS, hS'⟩ := hslot.elim8
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, rfl⟩ := bytes_size16 hd39
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rfl⟩ := bytes_size16 hd46
  obtain ⟨l43⟩ := d43
  obtain ⟨z0, rfl⟩ := List.length_eq_one_iff.mp hd43
  subst hd2 hd7 hd8
  obtain ⟨q, he | he⟩ : ∃ q, e = 2 * q ∨ e = 2 * q + 1 := ⟨e / 2, by omega⟩
  · subst he
    have hq : 1 ≤ q := by omega
    have s1 := i64_pow_sq (ρ := 0) hq hi.2 (by rw [← hR] at hR0; exact hR0) (by rw [← hR] at hR1; exact hR1)
    have s0 : 0 ≤ base * base := mul_self_nonneg base
    minirust_facts
    simp only [powFrame, powLocals, callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_steps_to_block 16 0
    try simp only [List.append_assoc, List.cons_append] at ⊢
    refine ih q (by omega) (base * base) acc _ _ _ _ _ _ (junk ++ _) _ _ hq (by omega) (by omega) (by omega) (by omega) (by omega) ?hi ?hR ?h2 ?h7 ?h8 rfl rfl rfl ?hj
    case hi => exact ⟨.inr s0, hi.2.imp id fun h => by rw [h]; rfl⟩
    case hR => rw [← hR]; exact ((pow_split acc base q).1).symm
    case h2 => minirust_bytes_eq
    case h7 => minirust_bytes_eq
    case h8 => minirust_bytes_eq
    case hj => minirust_junk_parts
  · subst he
    by_cases hq0 : q = 0
    · subst hq0
      obtain rfl : R = acc * base := by rw [← hR]; ring
      obtain ⟨hl3, hk3⟩ := hj3
      obtain ⟨hl4, hk4⟩ := hj4
      obtain ⟨hl5, hk5⟩ := hj5
      obtain ⟨hl10, hk10⟩ := hj10
      minirust_facts
      simp only [powFrame, powLocals, callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_run 24
      all_goals first | exact not_not.mpr hd1.symm | minirust_return_junk
    · have hq : 1 ≤ q := by omega
      obtain ⟨m0, m1⟩ := i64_pow_acc (q := q) ⟨hb0, hb1⟩ hi.1 (by rw [hR]; exact hR0) (by rw [hR]; exact hR1)
      have s1 := i64_pow_sq (ρ := 1) hq hi.2 (by rw [← hR] at hR0; exact hR0) (by rw [← hR] at hR1; exact hR1)
      have s0 : 0 ≤ base * base := mul_self_nonneg base
      minirust_facts
      simp only [powFrame, powLocals, callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_steps_to_block 16 0
      try simp only [List.append_assoc, List.cons_append] at ⊢
      refine ih q (by omega) (base * base) (acc * base) _ _ _ _ _ _ (junk ++ _) _ _ hq (by omega) (by omega) (by omega) (by omega) (by omega) ?hi ?hR ?h2 ?h7 ?h8 rfl rfl rfl ?hj
      case hi => exact ⟨.inr s0, by_cases (fun hz : base = 0 => .inr (by rw [hz]; rfl)) fun hz => .inl (mul_ne_zero (hi.2.resolve_right hz) hz)⟩
      case hR => rw [← hR]; exact ((pow_split acc base q).2).symm
      case h2 => minirust_bytes_eq
      case h7 => minirust_bytes_eq
      case h8 => minirust_bytes_eq
      case hj => minirust_junk_parts

/-- **`i64::pow(a, n)`** without overflow is `a ^ n`. -/
theorem i64Pow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Pow.Names) (hb : I64Pow.Body prog ns) (hp : I64Pow.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a : Int) (n : Nat),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 4 4 →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      n < 4294967296 →
      -9223372036854775808 ≤ a ^ n →
      a ^ n < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes (a ^ n)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨i32Bytes n, x2, 4, .Stack, true, ()⟩])
          acc (callFrame2 (I64Pow.num_pow ns) 26 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out a n hk hslot hr h0 h1 h2 g0 g1 g2 g3 g4
  subst hk
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  by_cases hn : n = 0
  · subst hn
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24
    all_goals minirust_return_eq
  · minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
    minirust_steps_to_block 16 0
    refine i64Pow_loop o prog gp fp vp ns hb0 hp0 (a ^ n) (by omega) (by omega) r raddr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hr h0 h1 h2 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      cf callers nb ub out pre hslot _ rfl _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ n a 1 _ _ _ _ _ _ []
      _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨.inl rfl, .inl (by omega)⟩ (Int.one_mul _) ?_ ?_ ?_ (by rfl) (by rfl) (by rfl) (by simp)
    all_goals minirust_bytes_eq

end MiniRust.Library
