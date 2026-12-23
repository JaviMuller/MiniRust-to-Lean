import MiniRustLean.Library.BundlesSlice
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.SliceRef

/-!
# `into_iter` of iterators, `RangeInclusive::new`

`<I as IntoIterator>::into_iter` of a `Range`, a `RangeInclusive` and a `slice::Iter` is the identity (generic bundle
`IterIntoIter`); one theorem per type, over the values of its fields. `u64` is `usize`: the same MiniRust type.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`<Range<usize> as IntoIterator>::into_iter`**: the identity. -/
theorem rangeIntoIter_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IterIntoIter.Names) (hb : IterIntoIter.Body prog ns [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 })] 16 8) (hp : IterIntoIter.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes s ++ u64Bytes e) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes s ++ u64Bytes e), x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IterIntoIter.Range_into_iter ns [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 })] 16 8) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out s e hk hslot hr h0 h1 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
  minirust_run 24 then minirust_exit

/-- **`<RangeInclusive<usize> as IntoIterator>::into_iter`**: the identity. -/
theorem rangeInclusiveIntoIter_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IterIntoIter.Names) (hb : IterIntoIter.Body prog ns [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 }), (16, Ty.Bool)] 24 8) (hp : IterIntoIter.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (s e : Int) (x : Bool),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 24 →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes s ++ u64Bytes e ++ (#[.Init (if x then 1 else 0) none] ++ Array.replicate 7 .Uninit)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes s ++ u64Bytes e ++ (#[.Init (if x then 1 else 0) none] ++ Array.replicate 7 .Uninit)), x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IterIntoIter.Range_into_iter ns [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 }), (16, Ty.Bool)] 24 8) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out s e x hk hslot hr h0 h1 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  rcases x with _ | _ <;> [skip; skip]
  all_goals
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
    minirust_run 24 then minirust_exit

/-- **`RangeInclusive::<usize>::new(s, e)`** (`s..=e`). -/
theorem rangeInclusiveNew_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNew.Names) (hb : RangeInclusiveNew.Body prog ns .Unsigned) (hp : RangeInclusiveNew.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      0 ≤ s →
      s < 18446744073709551616 →
      0 ≤ e →
      e < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes s ++ u64Bytes e ++ (#[.Init (if false then 1 else 0) none] ++ Array.replicate 7 .Uninit)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes s, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes e, x2, 8, .Stack, true, ()⟩])
          acc ({ func := RangeInclusiveNew.RangeInclusive_new ns .Unsigned
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨1⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out s e hk hslot hr h0 h1 h2 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
  minirust_run 24 then minirust_exit

/-- **`<Range<i64> as IntoIterator>::into_iter`**: the identity. -/
theorem rangeIntoIterI64_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IterIntoIter.Names) (hb : IterIntoIter.Body prog ns [(0, Ty.Int { signed := .Signed, size := 8 }), (8, Ty.Int { signed := .Signed, size := 8 })] 16 8) (hp : IterIntoIter.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      -9223372036854775808 ≤ s →
      s < 9223372036854775808 →
      -9223372036854775808 ≤ e →
      e < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((i64Bytes s).toArray ++ (i64Bytes e).toArray) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨((i64Bytes s).toArray ++ (i64Bytes e).toArray), x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IterIntoIter.Range_into_iter ns [(0, Ty.Int { signed := .Signed, size := 8 }), (8, Ty.Int { signed := .Signed, size := 8 })] 16 8) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out s e hk hslot hr h0 h1 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
  minirust_run 24 then minirust_exit

/-- **`<Range<i32> as IntoIterator>::into_iter`**: the identity. -/
theorem rangeIntoIterI32_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IterIntoIter.Names) (hb : IterIntoIter.Body prog ns [(0, Ty.Int { signed := .Signed, size := 4 }), (4, Ty.Int { signed := .Signed, size := 4 })] 8 4) (hp : IterIntoIter.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (s e : Int),
      pre.length = k →
      RetSlot pre r raddr 8 4 →
      LocalAddr raddr 4 8 →
      LocalAddr x0 4 8 →
      LocalAddr x1 4 8 →
      -2147483648 ≤ s →
      s < 2147483648 →
      -2147483648 ≤ e →
      e < 2147483648 →
      Reaches o (CallExit prog gp fp vp pre r raddr 4 (i32Bytes s ++ i32Bytes e) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 4, .Stack, true, ()⟩,
                   ⟨(i32Bytes s ++ i32Bytes e), x1, 4, .Stack, true, ()⟩])
          acc (callFrame1 (IterIntoIter.Range_into_iter ns [(0, Ty.Int { signed := .Signed, size := 4 }), (4, Ty.Int { signed := .Signed, size := 4 })] 8 4) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out s e hk hslot hr h0 h1 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
  minirust_run 24 then minirust_exit

/-- **`<slice::Iter<T> as IntoIterator>::into_iter`**: the identity. -/
theorem sliceIterIntoIter_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IterIntoIter.Names) (hb : IterIntoIter.Body prog ns [(0, Ty.Tuple [(0, Ty.Ptr (PtrType.Raw PointerMetaKind.None))] ⟨8, 8, none⟩ none), (8, Ty.Ptr (PtrType.Raw PointerMetaKind.None)), (16, Ty.Tuple [] ⟨0, 1, none⟩ none)] 16 8) (hp : IterIntoIter.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (al : Nat) (q : Option (Nat × Int)) (off : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      ElemAlign al →
      0 < vecAddr al q →
      vecAddr al q < 18446744073709551616 →
      0 < vecAddr al q + off →
      vecAddr al q + off < 18446744073709551616 →
      (q = none → off = 0) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al q ++ vecPtrAt al q off).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ vecPtrAt al q off).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IterIntoIter.Range_into_iter ns [(0, Ty.Tuple [(0, Ty.Ptr (PtrType.Raw PointerMetaKind.None))] ⟨8, 8, none⟩ none), (8, Ty.Ptr (PtrType.Raw PointerMetaKind.None)), (16, Ty.Tuple [] ⟨0, 1, none⟩ none)] 16 8) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out al q off hk hslot hr h0 h1 g0 g1 g2 g3 g4 g5
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast g0.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast g0.le
  have ez : (al : Int) % al = 0 := Int.emod_self
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl := g5 rfl
    simp only [vecPtr, vecPtrAt, vecAddr] at g1 g2 g3 g4 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
    minirust_run 24 then minirust_exit

  all_goals
    simp only [vecPtr, vecPtrAt, vecAddr] at g1 g2 g3 g4 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
    minirust_run 24 then minirust_exit

end MiniRust.Library
