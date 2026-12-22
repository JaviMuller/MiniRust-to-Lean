import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Heap
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.IntRange
import MiniRustLean.Frontend.Function

/-!
# Summaries of more integer methods (plan C4)

`u64::checked_div`, `u64::checked_rem`, `u64::saturating_sub`, `Option::<u64>::unwrap_or`,
`i64::signum` and `i64::unsigned_abs`, with their bundles, from `rust/int2.rs` (`rust/int2.json`,
`rust/int2.names`, as `IntOps.lean`). They hold for every argument in the Rust type's range, in every
program with the bodies, for any caller.

An `Option<u64>` is `optU64Bytes`: the tag at 0, the value at 8 (uninitialised for `None`). The
results are `u64Bytes`/`i64Bytes` of the mathematical value.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `core::num::<impl u64>::checked_div` (`rust/int2.json`, function 2).
minirust_library U64CheckedDiv from "rust/int2.json" fn 2
-- `core::num::<impl u64>::checked_rem` (function 4).
minirust_library U64CheckedRem from "rust/int2.json" fn 4
-- `core::num::<impl u64>::saturating_sub` (function 5).
minirust_library U64SaturatingSub from "rust/int2.json" fn 5
-- `Option::<u64>::unwrap_or` (function 3).
minirust_library OptU64UnwrapOr from "rust/int2.json" fn 3
-- `core::num::<impl i64>::signum` (function 7).
minirust_library I64Signum from "rust/int2.json" fn 7
-- `core::num::<impl i64>::unsigned_abs` (function 8).
minirust_library I64UnsignedAbs from "rust/int2.json" fn 8

/-- An `u64` with a strict upper bound (as `I64.bounds`). -/
theorem u64_bounds {i : Int} (h : U64 i) : 0 ≤ i ∧ i < 18446744073709551616 := by
  simp only [U64_iff] at h; omega

/-- The 16 bytes of an `Option<u64>`: the tag (0 for `None`, 1 for `Some`), then the value. -/
def optU64Bytes : Option Int → Array (AbstractByte BasicProvenance)
  | none => u64Bytes 0 ++ Array.replicate 8 .Uninit
  | some v => u64Bytes 1 ++ u64Bytes v

/-- The frame of a function `f` of two arguments right after the `Call`, start block `b`
(`callFrame1` for two arguments). -/
def intFrame2 (f : Function) (b : Nat) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- `a.checked_div(b)`: `None` for `b = 0`, else `Some(a / b)`. -/
theorem u64CheckedDiv_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U64CheckedDiv.Names) (hb : U64CheckedDiv.Body prog ns) (hp : U64CheckedDiv.Ptrs fp ns)
    (a b : Int) (ha : U64 a) (hb0 : U64 b) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optU64Bytes (if b = 0 then none else some (a / b))) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes a, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes b, x2, 8, .Stack, true, ()⟩])
          acc (intFrame2 (U64CheckedDiv.num_checked_div ns) 5 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  minirust_facts
  obtain ⟨ha0, ha1⟩ := u64_bounds ha
  obtain ⟨hb0, hb1⟩ := u64_bounds hb0
  by_cases h : b = 0
  · subst h
    rw [if_pos rfl]
    simp only [soloMachine, intFrame2, callFrame1, optU64Bytes, u64Bytes, i64Bytes, i64LE, Array.replicate,
      List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil] at ⊢
    minirust_run 24
    all_goals minirust_return_eq
  · rw [if_neg h]
    have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha0 hb0
    have hq1 : a / b ≤ a := Int.ediv_le_self b ha0
    have hqt : a.tdiv b = a / b := Int.tdiv_eq_ediv_of_nonneg ha0
    simp only [soloMachine, intFrame2, callFrame1, optU64Bytes, u64Bytes, i64Bytes, i64LE, Array.replicate,
      List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil] at ⊢
    minirust_run 24
    all_goals (try rw [hqt]); minirust_return_eq

/-- `a.checked_rem(b)`: `None` for `b = 0`, else `Some(a % b)`. -/
theorem u64CheckedRem_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U64CheckedRem.Names) (hb : U64CheckedRem.Body prog ns) (hp : U64CheckedRem.Ptrs fp ns)
    (a b : Int) (ha : U64 a) (hb0 : U64 b) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optU64Bytes (if b = 0 then none else some (a % b))) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes a, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes b, x2, 8, .Stack, true, ()⟩])
          acc (intFrame2 (U64CheckedRem.num_checked_rem ns) 5 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  minirust_facts
  obtain ⟨ha0, ha1⟩ := u64_bounds ha
  obtain ⟨hb0, hb1⟩ := u64_bounds hb0
  by_cases h : b = 0
  · subst h
    rw [if_pos rfl]
    simp only [soloMachine, intFrame2, callFrame1, optU64Bytes, u64Bytes, i64Bytes, i64LE, Array.replicate,
      List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil] at ⊢
    minirust_run 24
    all_goals minirust_return_eq
  · rw [if_neg h]
    have hq0 : 0 ≤ a % b := Int.emod_nonneg a h
    have hq1 : a % b < b := Int.emod_lt_of_pos a (by omega)
    have hqt : a.tmod b = a % b := Int.tmod_eq_emod_of_nonneg ha0
    -- the quotient, which `rem` checks for overflow
    have hd0 : 0 ≤ a.tdiv b := Int.tdiv_nonneg ha0 hb0
    have hd1 : a.tdiv b ≤ a := by rw [Int.tdiv_eq_ediv_of_nonneg ha0]; exact Int.ediv_le_self b ha0
    simp only [soloMachine, intFrame2, callFrame1, optU64Bytes, u64Bytes, i64Bytes, i64LE, Array.replicate,
      List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil] at ⊢
    minirust_run 24
    all_goals (try rw [hqt]); minirust_return_eq

/-- `a.saturating_sub(b)` is `max (a - b) 0`. -/
theorem u64SaturatingSub_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U64SaturatingSub.Names) (hb : U64SaturatingSub.Body prog ns) (hp : U64SaturatingSub.Ptrs fp ns)
    (a b : Int) (ha : U64 a) (hb0 : U64 b) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (max (a - b) 0)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes a, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes b, x2, 8, .Stack, true, ()⟩])
          acc (intFrame2 (U64SaturatingSub.num_saturating_sub ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  obtain ⟨ha0, ha1⟩ := u64_bounds ha
  obtain ⟨hb0, hb1⟩ := u64_bounds hb0
  simp only [soloMachine, intFrame2, callFrame1, optU64Bytes, u64Bytes, i64Bytes, i64LE, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil] at ⊢
  by_cases h : a < b
  · rw [Int.max_eq_right (by omega)]
    minirust_run 24
    all_goals minirust_return_eq
  · rw [Int.max_eq_left (by omega)]
    minirust_run 24
    all_goals minirust_return_eq

/-- `x.unwrap_or(d)` of an `Option<u64>`: its value, or `d` for `None`. -/
theorem optU64UnwrapOr_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptU64UnwrapOr.Names) (hb : OptU64UnwrapOr.Body prog ns) (hp : OptU64UnwrapOr.Ptrs fp ns)
    (x : Option Int) (d : Int) (hx : ∀ v, x = some v → U64 v) (hd : U64 d) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 16 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (x.getD d)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨optU64Bytes x, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes d, x2, 8, .Stack, true, ()⟩])
          acc (intFrame2 (OptU64UnwrapOr.Option_unwrap_or ns) 8 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  obtain ⟨hd0, hd1⟩ := u64_bounds hd
  rcases x with _ | v
  · simp only [Option.getD_none]
    simp only [soloMachine, intFrame2, callFrame1, optU64Bytes, u64Bytes, i64Bytes, i64LE, Array.replicate,
      List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil] at ⊢
    minirust_run 24
    all_goals minirust_return_eq
  · obtain ⟨hv0, hv1⟩ := u64_bounds (hx v rfl)
    clear hx
    simp only [Option.getD_some]
    simp only [soloMachine, intFrame2, callFrame1, optU64Bytes, u64Bytes, i64Bytes, i64LE, Array.replicate,
      List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil] at ⊢
    minirust_run 24
    all_goals minirust_return_eq

/-! `Rel Cmp` (`Ord::cmp` on integers) matches on `compare a b`: decided from the hypotheses, as the other
comparisons are. -/
theorem int_compare_lt {a b : Int} (h : a < b) : compare a b = .lt := Int.compare_eq_lt.mpr h
theorem int_compare_eq {a b : Int} (h : a = b) : compare a b = .eq := Int.compare_eq_eq.mpr h
theorem int_compare_gt {a b : Int} (h : b < a) : compare a b = .gt := Int.compare_eq_gt.mpr h
attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt

/-- `a.signum()`. -/
theorem i64Signum_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Signum.Names) (hb : I64Signum.Body prog ns) (hp : I64Signum.Ptrs fp ns)
    (a : Int) (ha : I64 a) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes a.sign).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (I64Signum.num_signum ns) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  obtain ⟨ha0, ha1⟩ := I64.bounds ha
  simp only [soloMachine, intFrame2, callFrame1, optU64Bytes, u64Bytes, i64Bytes, i64LE, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil] at ⊢
  rcases Int.lt_trichotomy a 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    minirust_run 24
    all_goals minirust_return_eq
  · subst h
    minirust_run 24
    all_goals minirust_return_eq
  · rw [Int.sign_eq_one_of_pos h]
    minirust_run 24
    all_goals minirust_return_eq

/-- `a.unsigned_abs()` is `|a|`, for every `a`, `i64::MIN` included. -/
theorem i64UnsignedAbs_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64UnsignedAbs.Names) (hb : I64UnsignedAbs.Body prog ns) (hp : I64UnsignedAbs.Ptrs fp ns)
    (a : Int) (ha : I64 a) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes |a|) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (I64UnsignedAbs.num_unsigned_abs ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  obtain ⟨ha0, ha1⟩ := I64.bounds ha
  simp only [soloMachine, intFrame2, callFrame1, optU64Bytes, u64Bytes, i64Bytes, i64LE, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil] at ⊢
  by_cases h : a < 0
  · rw [abs_of_neg h]
    by_cases hm : a = -9223372036854775808
    · subst hm
      minirust_run 24
      all_goals minirust_return_eq
    · minirust_run 24
      all_goals minirust_return_eq
  · rw [abs_of_nonneg (by omega)]
    minirust_run 24
    all_goals minirust_return_eq

end MiniRust.Library
