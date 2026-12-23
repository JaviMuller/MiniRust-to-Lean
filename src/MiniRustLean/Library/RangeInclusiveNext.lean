import MiniRustLean.Library.BundlesSlice
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.SliceRef

/-!
# `<RangeInclusive<T> as Iterator>::next`, for `usize` and `u64`

One theorem per outcome: `_some` (`s < e`: the element, the start one higher), `_last` (`s = e`: the last element, after
which the range is exhausted) and `_none` (exhausted or empty, nothing changes).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`RangeInclusive<usize>::next`** of `s..=e`, `s < e`: `Some(s)`, the range `s + 1..=e`. -/
theorem rangeInclusiveNext_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNext.Names) (hb : RangeInclusiveNext.Body prog ns) (hp : RangeInclusiveNext.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e ++ (#[.Init (if false then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 24 →
      kx ≠ r →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      s < e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨u64Bytes (s + 1) ++ u64Bytes e ++ (#[.Init (if false then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeInclusiveNext.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`RangeInclusive<usize>::next`** of an empty range: `None`, nothing changes. -/
theorem rangeInclusiveNext_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNext.Names) (hb : RangeInclusiveNext.Body prog ns) (hp : RangeInclusiveNext.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int) (x : Bool),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e ++ (#[.Init (if x then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 24 →
      kx ≠ r →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      x = true ∨ e < s →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeInclusiveNext.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e x hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  rcases x with _ | _
  · have g5 : e < s := by simpa using g4
    clear g4
    simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit
  · clear g4
    simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit

/-- **`RangeInclusive<usize>::next`** of `s..=s`: `Some(s)`, the range exhausted. -/
theorem rangeInclusiveNext_last (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNext.Names) (hb : RangeInclusiveNext.Body prog ns) (hp : RangeInclusiveNext.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e ++ (#[.Init (if false then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 24 →
      kx ≠ r →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      s = e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨u64Bytes s ++ u64Bytes e ++ (#[.Init (if true then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeInclusiveNext.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  subst g4
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`RangeInclusive<u64>::next`** of `s..=e`, `s < e`: `Some(s)`, the range `s + 1..=e`. -/
theorem rangeInclusiveNextU64_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNextU64.Names) (hb : RangeInclusiveNextU64.Body prog ns) (hp : RangeInclusiveNextU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e ++ (#[.Init (if false then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 24 →
      kx ≠ r →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      s < e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨u64Bytes (s + 1) ++ u64Bytes e ++ (#[.Init (if false then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeInclusiveNextU64.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`RangeInclusive<u64>::next`** of an empty range: `None`, nothing changes. -/
theorem rangeInclusiveNextU64_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNextU64.Names) (hb : RangeInclusiveNextU64.Body prog ns) (hp : RangeInclusiveNextU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int) (x : Bool),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e ++ (#[.Init (if x then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 24 →
      kx ≠ r →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      x = true ∨ e < s →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeInclusiveNextU64.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e x hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  rcases x with _ | _
  · have g5 : e < s := by simpa using g4
    clear g4
    simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit
  · clear g4
    simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit

/-- **`RangeInclusive<u64>::next`** of `s..=s`: `Some(s)`, the range exhausted. -/
theorem rangeInclusiveNextU64_last (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNextU64.Names) (hb : RangeInclusiveNextU64.Body prog ns) (hp : RangeInclusiveNextU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e ++ (#[.Init (if false then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 24 →
      kx ≠ r →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      s = e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨u64Bytes s ++ u64Bytes e ++ (#[.Init (if true then 1 else 0) none] ++ Array.replicate 7 .Uninit), ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeInclusiveNextU64.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  subst g4
  simp only [List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

end MiniRust.Library
