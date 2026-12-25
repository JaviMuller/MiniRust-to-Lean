import MiniRustStd.Bundles.Loops
import MiniRustStd.Iter.MapAdaptor
import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
/-!
# `next` of `(s..e).step_by(k)`

For `Range<u64>` and `Range<usize>`, whose iterator holds the number of elements left.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The bytes of `StepBy<Range<u64>>`: the next element, how many are left, the step less one, and whether none was taken yet (not used). -/
def stepU64Bytes (s n d : Nat) (first : Bool) : Array (AbstractByte BasicProvenance) :=
  u64Bytes s ++ u64Bytes n ++ u64Bytes d ++ (.Init (if first then 1 else 0) none :: List.replicate 7 .Uninit).toArray

/-- **`<StepBy<Range<u64>> as Iterator>::next`** with elements left: `Some(s)`, then `s + (d + 1)` (modulo `2 ^ 64`: after the last element it can wrap around). -/
theorem stepNextU64_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepNextU64.Names) (hb : StepNextU64.Body prog ns) (hp : StepNextU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s m d : Nat) (b : Bool),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨stepU64Bytes s (m + 1) d b, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 32 → kx ≠ r →
      s < U64_MOD → m + 1 < U64_MOD → d + 1 < U64_MOD →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨stepU64Bytes ((s + (d + 1)) % U64_MOD) m d b, ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (StepNextU64.StepBy_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s m d b hk hslot hr h0 h1 hX hax hrk g0 g1 g2
    subst hk
    cases b
    all_goals
      minirust_open hb hp
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
      simp only [stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
      minirust_facts
      simp only [callFrame1, soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_run 24
      have hrec : ((s : Int) + ((d : Int) + 1)) % U64_MOD / 256 * 256 + ((s : Int) + ((d : Int) + 1)) % 256 = ((s : Int) + ((d : Int) + 1)) % U64_MOD := by omega
      simp only [hrec] at ⊢
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`<StepBy<Range<u64>> as Iterator>::next`** without elements left: `None`, nothing changes. -/
theorem stepNextU64_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepNextU64.Names) (hb : StepNextU64.Body prog ns) (hp : StepNextU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s d : Nat) (b : Bool),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨stepU64Bytes s 0 d b, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 32 → kx ≠ r →
      s < U64_MOD → d + 1 < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (StepNextU64.StepBy_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s d b hk hslot hr h0 h1 hX hax hrk g0 g1
    subst hk
    cases b
    all_goals
      minirust_open hb hp
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
      simp only [stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
      minirust_facts
      simp only [callFrame1, soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_run 24 then
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        minirust_junk_parts

/-- **`<StepBy<Range<usize>> as Iterator>::next`** with elements left: `Some(s)`, then `s + (d + 1)` (modulo `2 ^ 64`: after the last element it can wrap around). -/
theorem stepNextUsize_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepNextUsize.Names) (hb : StepNextUsize.Body prog ns) (hp : StepNextUsize.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s m d : Nat) (b : Bool),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨stepU64Bytes s (m + 1) d b, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 32 → kx ≠ r →
      s < U64_MOD → m + 1 < U64_MOD → d + 1 < U64_MOD →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨stepU64Bytes ((s + (d + 1)) % U64_MOD) m d b, ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (StepNextUsize.StepBy_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s m d b hk hslot hr h0 h1 hX hax hrk g0 g1 g2
    subst hk
    cases b
    all_goals
      minirust_open hb hp
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
      simp only [stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
      minirust_facts
      simp only [callFrame1, soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_run 24
      have hrec : ((s : Int) + ((d : Int) + 1)) % U64_MOD / 256 * 256 + ((s : Int) + ((d : Int) + 1)) % 256 = ((s : Int) + ((d : Int) + 1)) % U64_MOD := by omega
      simp only [hrec] at ⊢
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`<StepBy<Range<usize>> as Iterator>::next`** without elements left: `None`, nothing changes. -/
theorem stepNextUsize_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepNextUsize.Names) (hb : StepNextUsize.Body prog ns) (hp : StepNextUsize.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (s d : Nat) (b : Bool),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨stepU64Bytes s 0 d b, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 32 → kx ≠ r →
      s < U64_MOD → d + 1 < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (StepNextUsize.StepBy_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s d b hk hslot hr h0 h1 hX hax hrk g0 g1
    subst hk
    cases b
    all_goals
      minirust_open hb hp
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
      simp only [stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
      minirust_facts
      simp only [callFrame1, soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_run 24 then
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        minirust_junk_parts

end MiniRust.Library
