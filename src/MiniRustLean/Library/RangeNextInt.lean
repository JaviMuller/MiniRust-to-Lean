import MiniRustLean.Library.BundlesSlice
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.SliceRef

/-!
# `<Range<T> as Iterator>::next`, for `i64`, `u64` and `i32`

`Library/RangeNext.lean` is the one of `Range<usize>`. One theorem per outcome: `_some` (the element, the start one higher)
and `_none` (the range is empty, nothing changes).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`Range<i64>::next`** of `s..e`, `s < e`: `Some(s)`, the range `s + 1..e`. -/
theorem rangeNextI64_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNextI64.Names) (hb : RangeNextI64.Body prog ns) (hp : RangeNextI64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(i64Bytes s).toArray ++ (i64Bytes e).toArray, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 16 →
      kx ≠ r →
      -9223372036854775808 ≤ s →
      s < 9223372036854775808 →
      -9223372036854775808 ≤ e →
      e < 9223372036854775808 →
      s < e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(i64Bytes (s + 1)).toArray ++ (i64Bytes e).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ (i64Bytes s).toArray) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeNextI64.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`Range<i64>::next`** of an empty range: `None`, nothing changes. -/
theorem rangeNextI64_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNextI64.Names) (hb : RangeNextI64.Body prog ns) (hp : RangeNextI64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(i64Bytes s).toArray ++ (i64Bytes e).toArray, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 16 →
      kx ≠ r →
      -9223372036854775808 ≤ s →
      s < 9223372036854775808 →
      -9223372036854775808 ≤ e →
      e < 9223372036854775808 →
      e ≤ s →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeNextI64.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`Range<u64>::next`** of `s..e`, `s < e`: `Some(s)`, the range `s + 1..e`. -/
theorem rangeNextU64_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNextU64.Names) (hb : RangeNextU64.Body prog ns) (hp : RangeNextU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 16 →
      kx ≠ r →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      s < e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨u64Bytes (s + 1) ++ u64Bytes e, ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeNextU64.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`Range<u64>::next`** of an empty range: `None`, nothing changes. -/
theorem rangeNextU64_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNextU64.Names) (hb : RangeNextU64.Body prog ns) (hp : RangeNextU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 16 →
      kx ≠ r →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      e ≤ s →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeNextU64.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`Range<i32>::next`** of `s..e`, `s < e`: `Some(s)`, the range `s + 1..e`. -/
theorem rangeNextI32_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNextI32.Names) (hb : RangeNextI32.Body prog ns) (hp : RangeNextI32.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 8 4 →
      LocalAddr raddr 4 8 →
      LocalAddr x0 4 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨i32Bytes s ++ i32Bytes e, ax, 4, kd, true, ()⟩ →
      LocalAddr ax 4 8 →
      kx ≠ r →
      -2147483648 ≤ s →
      s < 2147483648 →
      -2147483648 ≤ e →
      e < 2147483648 →
      s < e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨i32Bytes (s + 1) ++ i32Bytes e, ax, 4, kd, true, ()⟩) r raddr 4 (i32Bytes 1 ++ i32Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 4, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeNextI32.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`Range<i32>::next`** of an empty range: `None`, nothing changes. -/
theorem rangeNextI32_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNextI32.Names) (hb : RangeNextI32.Body prog ns) (hp : RangeNextI32.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 8 4 →
      LocalAddr raddr 4 8 →
      LocalAddr x0 4 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨i32Bytes s ++ i32Bytes e, ax, 4, kd, true, ()⟩ →
      LocalAddr ax 4 8 →
      kx ≠ r →
      -2147483648 ≤ s →
      s < 2147483648 →
      -2147483648 ≤ e →
      e < 2147483648 →
      e ≤ s →
      Reaches o (CallExit prog gp fp vp pre r raddr 4 (i32Bytes 0 ++ Array.replicate 4 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 4, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeNextI32.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

end MiniRust.Library
