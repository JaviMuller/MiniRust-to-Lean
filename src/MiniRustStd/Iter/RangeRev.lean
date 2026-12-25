import MiniRustStd.Memory.UncheckedLayout
import MiniRustStd.Bundles.Loops
import MiniRustStd.Iter.MapAdaptor
import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
/-!
# `(s..e).rev()`

For `Range<u64>`, `Range<usize>` and `Range<i64>`; `Rev::next` is in `Iter/RangeRevNext.lean`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **`<Range<u64> as Iterator>::rev`** (`usize` is the same type): the range itself. -/
theorem rangeRevU64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeRev.Names) (hb : RangeRev.Body prog ns .Unsigned) (hp : RangeRev.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (s e : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 16 →
      0 ≤ s → s < U64_MOD → 0 ≤ e → e < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes s ++ u64Bytes e) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨u64Bytes s ++ u64Bytes e, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeRev.Range_rev ns .Unsigned) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out s e hk hslot hr h0 h1 g0 g1 g2 g3
    subst hk
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
    minirust_run 24 then minirust_exit

/-- **`<Range<i64> as Iterator>::rev`**: the range itself. -/
theorem rangeRevI64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeRev.Names) (hb : RangeRev.Body prog ns .Signed) (hp : RangeRev.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (s e : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 16 →
      I64 s → I64 e →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((i64Bytes s ++ i64Bytes e).toArray) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(i64Bytes s ++ i64Bytes e).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeRev.Range_rev ns .Signed) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out s e hk hslot hr h0 h1 gs ge
    subst hk
    obtain ⟨g0, g1⟩ := I64.bounds gs
    obtain ⟨g2, g3⟩ := I64.bounds ge
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

end MiniRust.Library
