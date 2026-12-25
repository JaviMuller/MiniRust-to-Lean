import MiniRustStd.Bundles.Loops
import MiniRustStd.Iter.MapAdaptor
import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
/-!
# `next` of `(s..e).rev()`

For `Range<u64>`, `Range<i64>` and `Range<usize>`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`<Rev<Range<u64>> as Iterator>::next`** of `(s..e).rev()`, `s < e`: `Some(e - 1)`, the range `s..e - 1`. -/
theorem revNextU64_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevNextU64.Names) (hb : RevNextU64.Body prog ns) (hp : RevNextU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 16 → kx ≠ r →
      0 ≤ s → s < U64_MOD → 0 ≤ e → e < U64_MOD → s < e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨u64Bytes s ++ u64Bytes (e - 1), ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes (e - 1)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RevNextU64.Rev_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
    subst hk
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`<Rev<Range<u64>> as Iterator>::next`** of an empty range: `None`, nothing changes. -/
theorem revNextU64_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevNextU64.Names) (hb : RevNextU64.Body prog ns) (hp : RevNextU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 16 → kx ≠ r →
      0 ≤ s → s < U64_MOD → 0 ≤ e → e < U64_MOD → e ≤ s →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RevNextU64.Rev_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
    subst hk
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`<Rev<Range<i64>> as Iterator>::next`** of `(s..e).rev()`, `s < e`: `Some(e - 1)`, the range `s..e - 1`. -/
theorem revNextI64_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevNextI64.Names) (hb : RevNextI64.Body prog ns) (hp : RevNextI64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(i64Bytes s).toArray ++ (i64Bytes e).toArray, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 16 → kx ≠ r →
      I64_MIN ≤ s → s < TWO_POW_63 → I64_MIN ≤ e → e < TWO_POW_63 → s < e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(i64Bytes s).toArray ++ (i64Bytes (e - 1)).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ (i64Bytes (e - 1)).toArray) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RevNextI64.Rev_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
    subst hk
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`<Rev<Range<i64>> as Iterator>::next`** of an empty range: `None`, nothing changes. -/
theorem revNextI64_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevNextI64.Names) (hb : RevNextI64.Body prog ns) (hp : RevNextI64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(i64Bytes s).toArray ++ (i64Bytes e).toArray, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 16 → kx ≠ r →
      I64_MIN ≤ s → s < TWO_POW_63 → I64_MIN ≤ e → e < TWO_POW_63 → e ≤ s →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RevNextI64.Rev_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
    subst hk
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`<Rev<Range<usize>> as Iterator>::next`** of `(s..e).rev()`, `s < e`: `Some(e - 1)`, the range `s..e - 1`. -/
theorem revNextUsize_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevNextUsize.Names) (hb : RevNextUsize.Body prog ns) (hp : RevNextUsize.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 16 → kx ≠ r →
      0 ≤ s → s < U64_MOD → 0 ≤ e → e < U64_MOD → s < e →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨u64Bytes s ++ u64Bytes (e - 1), ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes (e - 1)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RevNextUsize.Rev_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
    subst hk
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`<Rev<Range<usize>> as Iterator>::next`** of an empty range: `None`, nothing changes. -/
theorem revNextUsize_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevNextUsize.Names) (hb : RevNextUsize.Body prog ns) (hp : RevNextUsize.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 16 → kx ≠ r →
      0 ≤ s → s < U64_MOD → 0 ≤ e → e < U64_MOD → e ≤ s →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RevNextUsize.Rev_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hrk g0 g1 g2 g3 g4
    subst hk
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

end MiniRust.Library
