import MiniRustLean.Library.GrowAmortized
import MiniRustLean.Library.LayoutArray
import MiniRustLean.Library.GlobalAlloc

/-!
# The growth of an empty `Vec<i64>`, in every program

The capacity-0 cases of the growth path (`Library/GrowAmortized.lean` has capacity > 0):

* `finishGrow0_summary`: `finish_grow` (fn 160 of `rust/lib.json`) with a new capacity
  `0 < n < 2^59`. `current_memory` is `None` (`rawVecCurrentMemory_none`; the `Some` case is
  `rawVecCurrentMemory_summary` in `Library/VecDrop.lean`), so the new buffer comes from
  `Global::allocate`: a new live heap allocation of `8 * n` uninitialised bytes.
* `growAmortized0_summary`, `growOne0_summary`: `grow_amortized(0, 1)` and `grow_one`. The new
  capacity is `max 4 (max 0 1) = 4`, so the buffer is 32 uninitialised bytes. The old pointer
  bytes (dangling for a `Vec` that was never allocated) are not read.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

/-- **`RawVecInner::current_memory(Layout::new::<i64>())`** with capacity 0: `None` (the
alignment niche 0 at offset 8, the rest uninitialised). The buffer pointer is not read. -/
theorem rawVecCurrentMemory_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecCurrentMemory.Names) (hb : RawVecCurrentMemory.Body prog ns)
    (hp : RawVecCurrentMemory.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind)
      (dl pb dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 24 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 24 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 24 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 16 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes 0).toList ++ pb ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      pb.length = 8 →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProvenance) ++
            (u64Bytes 0).toList ++ List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (curMemFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl pb dr hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' hX hpb hdl hax hrk
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  simp only [curMemFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  minirust_return

/-- **`self.finish_grow(n, Layout::new::<i64>())`** of an empty `RawVecInner` (capacity 0, at
`ax + dl.length` in allocation `kx`, any pointer bytes `pb`), `0 < n < 2^59`:
`Ok(NonNull<[u8]>)` of a new heap allocation `kn` of `8 * n` uninitialised bytes
(`Global::allocate`). -/
theorem finishGrow0_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FinishGrow.Names) (hb : FinishGrow.Body prog ns) (hp : FinishGrow.Ptrs fp ns)
    (n : Int) (hn0 : 0 < n) (hn : n < 576460752303423488) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind)
      (dl pb dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 24 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 24 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 24 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 16 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes 0).toList ++ pb ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      pb.length = 8 →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧ (an % 8 = 0 ∧ 0 < an ∧ an + 8 * n < 18446744073709551616) ∧
          CallExitH prog gp fp vp pre r raddr 8
            ((u64Bytes 0).toList ++ ptrBytes kn an ++ (u64Bytes (8 * n)).toList).toArray [kn]
            (fun allocs => allocs[kn]? = some
              ⟨Array.replicate (8 * n).toNat .Uninit, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, x3, 8, .Stack, true, ()⟩])
          acc (finishGrowFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl pb dr hk hslot
    hr hr' hr'' h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3'' hX hpb hdl hax hrk
  subst hk
  have hLA := hb.LayoutArray; have pLA := hp.LayoutArray
  have hM := hb.RawVecCurrentMemory; have pM := hp.RawVecCurrentMemory
  have hG := hb.GlobalAllocate; have pG := hp.GlobalAllocate
  have := hLA.raw_vec_layout_array; have := pLA.raw_vec_layout_array
  have := hM.RawVecInner_current_memory; have := pM.RawVecInner_current_memory
  have := hG.Global_allocate; have := pG.Global_allocate
  revert hLA pLA hM pM hG pG
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hLA pLA hM pM hG pG
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX0 := hX
  simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [finishGrowFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_steps_to [LayoutArray.raw_vec_layout_array]
  minirust_call (layoutArray_summary o prog gp fp vp ns.LayoutArray hLA pLA n (by omega)
    (by omega)) entering 3 as junkL hjunkL
  simp only [soloMachine, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [RawVecCurrentMemory.RawVecInner_current_memory]
  minirust_call (rawVecCurrentMemory_none o prog gp fp vp ns.RawVecCurrentMemory hM pM)
    entering 3 as junkM hjunkM
  simp only [soloMachine, u64Bytes, List.toList_toArray] at ⊢
  minirust_steps_to [GlobalAllocate.Global_allocate]
  minirust_call_h (globalAllocate_summary o prog gp fp vp ns.GlobalAllocate hG pG (8 * n) (by omega)
    (by omega)) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    minirust_call_junk hcj
  case post =>
    minirust_lookup_close hpost

/-- **`self.grow_amortized(0, 1, Layout::new::<i64>())`** of an empty `RawVecInner` (capacity 0,
at `ax + dl.length` in allocation `kx`, any pointer bytes `pb`): `Ok(())`; the capacity becomes 4
and the buffer a new heap allocation `kn` of 32 uninitialised bytes. -/
theorem growAmortized0_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GrowAmortized.Names) (hb : GrowAmortized.Body prog ns) (hp : GrowAmortized.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl pb dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 8 < 18446744073709551616 →
      x4 % 8 = 0 → 0 < x4 → x4 + 16 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes 0).toList ++ pb ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      pb.length = 8 → dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + 32 < 18446744073709551616) ∧
          CallExitH prog gp fp vp
            (pre.set kx ⟨(dl ++ (u64Bytes 4).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true,
              ()⟩) r raddr 8
            ((u64Bytes 18446744073709551615).toList ++
              List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨Array.replicate 32 .Uninit, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 0, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 1, x3, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, x4, 8, .Stack, true, ()⟩])
          acc (growAmortizedFrame ns k x0 x1 x2 x3 x4 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kx ax kd dl pb dr hk hslot
    hr hr' hr'' h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3'' h4 h4' h4'' hX hpb hdl hax hrk
  subst hk
  have hCA := hb.CheckedAdd; have pCA := hp.CheckedAdd
  have hMx := hb.CmpMax; have pMx := hp.CmpMax
  have hMn := hb.MinNonZeroCap; have pMn := hp.MinNonZeroCap
  have hF := hb.FinishGrow; have pF := hp.FinishGrow
  have hS := hb.SetPtrAndCap; have pS := hp.SetPtrAndCap
  have := hCA.num_checked_add; have := pCA.num_checked_add
  have := hMx.cmp_max; have := pMx.cmp_max
  have := hMn.raw_vec_min_non_zero_cap; have := pMn.raw_vec_min_non_zero_cap
  have := hF.RawVecInner_finish_grow; have := pF.RawVecInner_finish_grow
  have := hS.RawVecInner_set_ptr_and_cap; have := pS.RawVecInner_set_ptr_and_cap
  revert hCA pCA hMx pMx hMn pMn hF pF hS pS
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hCA pCA hMx pMx hMn pMn hF pF hS pS
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX0 := hX
  simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [growAmortizedFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_steps_to [CheckedAdd.num_checked_add]
  minirust_call (checkedAdd_summary o prog gp fp vp ns.CheckedAdd hCA pCA 0 1 (by omega)
    (by omega) (by omega)) entering 3 as junkC hjunkC
  simp only [soloMachine, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [CmpMax.cmp_max]
  minirust_call (cmpMax_summary o prog gp fp vp ns.CmpMax hMx pMx 0 1 (by omega)
    (by omega) (by omega) (by omega)) entering 3 as junkM1 hjunkM1
  rw [show max (0 : Int) 1 = 1 by omega]
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [MinNonZeroCap.raw_vec_min_non_zero_cap]
  minirust_call (minNonZeroCap8_summary o prog gp fp vp ns.MinNonZeroCap hMn pMn) entering 2
    as junkZ hjunkZ
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [CmpMax.cmp_max]
  minirust_call (cmpMax_summary o prog gp fp vp ns.CmpMax hMx pMx 4 1 (by omega)
    (by omega) (by omega) (by omega)) entering 3 as junkM2 hjunkM2
  rw [show max (4 : Int) 1 = 4 by omega]
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [FinishGrow.RawVecInner_finish_grow]
  have hF2 := finishGrow0_summary o prog gp fp vp ns.FinishGrow hF pF 4 (by omega) (by omega)
  minirust_call_h hF2 entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junkF, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [SetPtrAndCap.RawVecInner_set_ptr_and_cap]
  minirust_call (setPtrAndCap_summary o prog gp fp vp ns.SetPtrAndCap hS pS 4 (8 * 4)
    (by omega) (by omega) (u64Bytes 0).toList pb (by simp [u64Bytes]) hpb) entering 4
    as junkS hjunkS
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  -- `kx`'s new bytes as the machine wrote them: one right-nested list after `dl`
  simp only [List.append_assoc, List.cons_append,
    List.nil_append]
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`self.grow_one()`** of an empty `RawVec<i64>` (capacity 0): as `growOne_summary`, the new
buffer 32 uninitialised bytes, the capacity 4. -/
theorem growOne0_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GrowOne.Names) (hb : GrowOne.Body prog ns) (hp : GrowOne.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl pb dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes 0).toList ++ pb ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      pb.length = 8 → dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + 32 < 18446744073709551616) ∧
          CallExitH prog gp fp vp
            (pre.set kx ⟨(dl ++ (u64Bytes 4).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true,
              ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some ⟨Array.replicate 32 .Uninit, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (growOneFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl pb dr hk hslot
    hr' hr'' h0' h0'' h1 h1' h1'' hX hpb hdl hax hrk
  subst hk
  have hG := hb.GrowAmortized; have pG := hp.GrowAmortized
  have := hG.RawVecInner_grow_amortized; have := pG.RawVecInner_grow_amortized
  revert hG pG
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hG pG
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX0 := hX
  simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [growOneFrame, soloMachine, ptrBytes, u64Bytes, List.toList_toArray] at ⊢
  minirust_steps_to [GrowAmortized.RawVecInner_grow_amortized]
  have hGA := growAmortized0_summary o prog gp fp vp ns.GrowAmortized hG pG
  minirust_call_h hGA entering 5
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junkG, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  -- the `()` result writes nothing: `r` keeps its allocation
  rw [List.set_eq_self_of_getElem? (l := (_ : List Allocation)) (i := r)
    (a := (⟨#[], raddr, 1, .Stack, true, ()⟩ : Allocation)) ?hr]
  case hr => rw [List.getElem?_set_ne hrk]; exact hR
  simp only [List.append_assoc, List.cons_append,
    List.nil_append]
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    minirust_call_junk hcj
  case post => minirust_lookup_close hpost

end MiniRust.Library
