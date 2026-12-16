import MiniRustLean.Library.GlobalDealloc
import MiniRustLean.Library.RawVecMemory

/-!
# Dropping a `Vec<i64>`, in every program

The drop glue `drop_in_place::<Vec<i64>>` (fn 28 of `rust/lib.json`) calls `<Vec<i64> as
Drop>::drop` (fn 47: drops the elements in place, nothing for `i64`), then
`drop_in_place::<RawVec<i64>>` (fn 48), which calls `<RawVec<i64> as Drop>::drop` (fn 78) and so
`RawVecInner::deallocate` (fn 110): `RawVecInner::current_memory` (fn 135,
`Library/RawVecMemory.lean`) gives the buffer and its layout, and `Global::deallocate` frees it. Each has its summary here, for a `Vec` at any
offset `dl.length` of any allocation `kx` (`vecHdr`: capacity, buffer pointer, length) with a
capacity `0 < cap < 2^59` and its buffer `kb` a live heap allocation of `8 * cap` bytes:
afterwards the buffer is dead and nothing else changes. The drop glue returns into a dangling
zero-sized place, so the two `drop_in_place` summaries end in `CallExitZ`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

/-- Two `u64`s side by side, as one array literal (what symbolic execution produces). -/
theorem u64Bytes_append (a b : Int) :
    (u64Bytes a ++ u64Bytes b : Array (AbstractByte BasicProvenance)) =
      ((u64Bytes a).toList ++ (u64Bytes b).toList).toArray := by
  apply Array.ext'; simp

-- `RawVecInner::deallocate(&mut self, elem_layout)`.
minirust_library RawVecInnerDeallocate from "rust/lib.json" fn 110 uses RawVecCurrentMemory, GlobalDeallocate

/-- `deallocate`'s frame right after the `Call` (block 6 is its start block). -/
def rawVecDeallocFrame (ns : RawVecInnerDeallocate.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RawVecInnerDeallocate.RawVecInner_deallocate ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`RawVecInner::deallocate(Layout::new::<i64>())`** of a `RawVecInner` with capacity
`0 < cap < 2^59` (at `ax + dl.length` in allocation `kx`): frees the buffer `kb`. -/
theorem rawVecInnerDeallocate_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecInnerDeallocate.Names) (hb : RawVecInnerDeallocate.Body prog ns)
    (hp : RawVecInnerDeallocate.Ptrs fp ns)
    (cap : Int) (hc : 0 < cap) (hc' : cap < 576460752303423488) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 16 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r → kx ≠ kb →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → (db.length : Int) = 8 * cap →
      BoxAddr ab db.length →
      Reaches o (CallExit prog gp fp vp (pre.set kb ⟨db.toArray, ab, 8, .Heap, false, ()⟩) r raddr 1
          #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (rawVecDeallocFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab db hk hslot hr' hr''
    h0' h0'' h1 h1' h1'' h2 h2' h2'' hX hdl hax hrk hxb hB hdb hab
  subst hk
  have hM := hb.RawVecCurrentMemory; have pM := hp.RawVecCurrentMemory
  have hD := hb.GlobalDeallocate; have pD := hp.GlobalDeallocate
  have := hM.RawVecInner_current_memory; have := pM.RawVecInner_current_memory
  have := hD.Global_deallocate; have := pD.Global_deallocate
  revert hM pM hD pD
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hM pM hD pD
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  have hrb : r ≠ kb := by rintro rfl; rw [hR] at hB; simp at hB
  have hB' : ∀ hh : kb < pre.length, pre[kb] = ⟨db.toArray, ab, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hB)
  have hX0 := hX
  simp only [u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  obtain ⟨hb0, hb1, hb2⟩ := id hab
  simp only [rawVecDeallocFrame, soloMachine, ptrBytes, u64Bytes, List.toList_toArray,
    List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [RawVecCurrentMemory.RawVecInner_current_memory]
  minirust_call_h (rawVecCurrentMemory_summary o prog gp fp vp ns.RawVecCurrentMemory hM pM cap hc
    (by omega)) entering 3
  unfold CallExit at hexit
  obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
  subst hm
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append,
    List.nil_append, Int.reduceToNat, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat] at ⊢
  minirust_steps_to [GlobalDeallocate.Global_deallocate]
  have hD2 := globalDeallocate_summary o prog gp fp vp ns.GlobalDeallocate hD pD kb ab db
    (8 * cap).toNat (by omega) (by omega) (by omega)
  rw [u64Bytes_append, Int.toNat_of_nonneg (by omega)] at hD2
  minirust_call_h hD2 entering 4
  unfold CallExit at hexit
  obtain ⟨junk', _, _, hjunk', hm⟩ := hexit
  subst hm
  simp only [soloMachine] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_set_of_getElem? _ _ _ _ _ hrb hR]
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_cons, List.forall_mem_append, and_self, true_and]
    exact ⟨hjunk, hjunk'⟩)

-- `<RawVec<i64> as Drop>::drop(&mut self)`: `self.inner.deallocate(Layout::new::<i64>())`.
minirust_library RawVecDrop from "rust/lib.json" fn 78 uses RawVecInnerDeallocate

/-- `RawVec::drop`'s frame right after the `Call` (block 2 is its start block). -/
def rawVecDropFrame (ns : RawVecDrop.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RawVecDrop.RawVec_drop ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`<RawVec<i64> as Drop>::drop`** of a `RawVec` (at `ax + dl.length` in allocation `kx`:
`cap`, then the buffer pointer) with capacity `0 < cap < 2^59`: frees the buffer `kb`. -/
theorem rawVecDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecDrop.Names) (hb : RawVecDrop.Body prog ns) (hp : RawVecDrop.Ptrs fp ns)
    (cap : Int) (hc : 0 < cap) (hc' : cap < 576460752303423488) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r → kx ≠ kb →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → (db.length : Int) = 8 * cap →
      BoxAddr ab db.length →
      Reaches o (CallExit prog gp fp vp (pre.set kb ⟨db.toArray, ab, 8, .Heap, false, ()⟩) r raddr 1
          #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rawVecDropFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr kb ab db hk hslot hr' hr''
    h0' h0'' h1 h1' h1'' hX hdl hax hrk hxb hB hdb hab
  subst hk
  have hD := hb.RawVecInnerDeallocate; have pD := hp.RawVecInnerDeallocate
  have := hD.RawVecInner_deallocate; have := pD.RawVecInner_deallocate
  revert hD pD
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hD pD
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  have hX0 := hX
  simp only [u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [rawVecDropFrame, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [RawVecInnerDeallocate.RawVecInner_deallocate]
  minirust_call_h (rawVecInnerDeallocate_summary o prog gp fp vp ns.RawVecInnerDeallocate hD pD
    cap hc hc') entering 3
  unfold CallExit at hexit
  obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
  subst hm
  simp only [soloMachine] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_set_of_getElem? _ _ _ _ _ (by rintro rfl; rw [hR] at hB; simp at hB) hR]
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_cons, and_self, true_and]
    exact hjunk)

-- `<Vec<i64> as Drop>::drop(&mut self)`: drops the elements in place (`drop_in_place::<[i64]>`
-- of the slice `ptr[..len]`, nothing to do for `i64`); the buffer is freed by `RawVec`'s drop.
minirust_library VecDropElems from "rust/lib.json" fn 47

/-- `Vec::drop`'s frame right after the `Call` (block 4 is its start block). -/
def vecDropElemsFrame (ns : VecDropElems.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := VecDropElems.Vec_drop ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- **`<Vec<i64> as Drop>::drop`** of a `Vec` of length `n ≤ cap` (at `ax + dl.length` in
allocation `kx`, its buffer `kb`): no effect on memory. -/
theorem vecDropElems_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecDropElems.Names) (hb : VecDropElems.Body prog ns) (hp : VecDropElems.Ptrs fp ns)
    (n : Int) (hn : 0 ≤ n) (hn' : n ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (cap : Int) (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → kx ≠ r →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → 8 * n ≤ db.length →
      BoxAddr ab db.length →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (vecDropElemsFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr cap kb ab db
    hk hslot hr' hr'' h0' h0'' h1 h1' h1'' hX hdl hax hrk hB hbn hab
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  have hB' : ∀ hh : kb < pre.length, pre[kb] = ⟨db.toArray, ab, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hB)
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨hb0, hb1, hb2⟩ := hab
  simp only [vecDropElemsFrame, soloMachine, ptrBytes] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [show pre.set r ⟨#[], raddr, 1, .Stack, true, ()⟩ = pre by
      rw [← hR' hrl]; exact List.set_getElem_self hrl]
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_self])

-- `drop_in_place::<RawVec<i64>>` (drop glue): `<RawVec<i64> as Drop>::drop(&mut *p)`.
minirust_library RawVecDropInPlace from "rust/lib.json" fn 48 uses RawVecDrop

/-- `drop_in_place::<RawVec<i64>>`'s frame right after the `Call` (block 2 is its start block); it
returns into the dangling zero-sized place `⟨1, none⟩`. -/
def rawVecDropInPlaceFrame (ns : RawVecDropInPlace.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := RawVecDropInPlace.ptr_drop_in_place ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`drop_in_place::<RawVec<i64>>(p)`** of a `RawVec` with capacity `0 < cap < 2^59` (at
`ax + dl.length` in allocation `kx`): frees the buffer `kb`. -/
theorem rawVecDropInPlace_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecDropInPlace.Names) (hb : RawVecDropInPlace.Body prog ns)
    (hp : RawVecDropInPlace.Ptrs fp ns)
    (cap : Int) (hc : 0 < cap) (hc' : cap < 576460752303423488) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ kb →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → (db.length : Int) = 8 * cap →
      BoxAddr ab db.length →
      Reaches o (CallExitZ prog gp fp vp (pre.set kb ⟨db.toArray, ab, 8, .Heap, false, ()⟩)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rawVecDropInPlaceFrame ns k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out kx ax kd dl dr kb ab db hk
    h0' h0'' h1 h1' h1'' hX hdl hax hxb hB hdb hab
  subst hk
  have hD := hb.RawVecDrop; have pD := hp.RawVecDrop
  have := hD.RawVec_drop; have := pD.RawVec_drop
  revert hD pD
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hD pD
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  have hX0 := hX
  simp only [u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [rawVecDropInPlaceFrame, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [RawVecDrop.RawVec_drop]
  minirust_call_h (rawVecDrop_summary o prog gp fp vp ns.RawVecDrop hD pD cap hc hc') entering 2
  unfold CallExit at hexit
  obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
  subst hm
  simp only [soloMachine] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_cons, and_self, true_and]
    assumption)

-- `drop_in_place::<Vec<i64>>` (drop glue): `<Vec<i64> as Drop>::drop`, then the `RawVec`'s.
minirust_library VecDropInPlace from "rust/lib.json" fn 28 uses VecDropElems, RawVecDropInPlace

/-- `drop_in_place::<Vec<i64>>`'s frame right after the `Call` (block 5 is its start block); it
returns into the dangling zero-sized place `⟨1, none⟩`. -/
def vecDropInPlaceFrame (ns : VecDropInPlace.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := VecDropInPlace.ptr_drop_in_place ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`drop_in_place::<Vec<i64>>(p)`** of a `Vec` of length `n ≤ cap` and capacity
`0 < cap < 2^59` (at `ax + dl.length` in allocation `kx`, its buffer `kb`): frees the buffer. -/
theorem vecDropInPlace_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecDropInPlace.Names) (hb : VecDropInPlace.Body prog ns)
    (hp : VecDropInPlace.Ptrs fp ns)
    (n cap : Int) (hn : 0 ≤ n) (hnc : n ≤ cap) (hc : 0 < cap) (hc' : cap < 576460752303423488) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → kx ≠ kb →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → (db.length : Int) = 8 * cap →
      BoxAddr ab db.length →
      Reaches o (CallExitZ prog gp fp vp (pre.set kb ⟨db.toArray, ab, 8, .Heap, false, ()⟩)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (vecDropInPlaceFrame ns k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out kx ax kd dl dr kb ab db hk
    h0' h0'' h1 h1' h1'' hX hdl hax hxb hB hdb hab
  subst hk
  have hE := hb.VecDropElems; have pE := hp.VecDropElems
  have hR := hb.RawVecDropInPlace; have pR := hp.RawVecDropInPlace
  have := hE.Vec_drop; have := pE.Vec_drop
  have := hR.ptr_drop_in_place; have := pR.ptr_drop_in_place
  revert hE pE hR pR
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hE pE hR pR
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  -- the `RawVec` inside the `Vec` (offset 0), as `rawVecDropInPlace_summary` states it
  have hXr : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++
      ((u64Bytes n).toList ++ dr)).toArray, ax, 8, kd, true, ()⟩ := by
    rw [hX]; simp only [vecHdr, List.append_assoc]
  have haxr : BoxAddr ax (dl.length + 16 + ((u64Bytes n).toList ++ dr).length) := by
    obtain ⟨h0, h1, h2⟩ := hax
    refine ⟨h0, h1, ?_⟩; simp only [List.length_append, u64Bytes_toList_length]; omega
  have hbn : 8 * n ≤ db.length := by omega
  have hX0 := hX
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [vecDropInPlaceFrame, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [VecDropElems.Vec_drop]
  minirust_call' (vecDropElems_summary o prog gp fp vp ns.VecDropElems hE pE n hn (by omega))
    entering 2
  simp only [soloMachine] at ⊢
  minirust_steps_to [RawVecDropInPlace.ptr_drop_in_place]
  minirust_call' (rawVecDropInPlace_summary o prog gp fp vp ns.RawVecDropInPlace hR pR cap hc hc')
    entering 2
  simp only [soloMachine] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_cons, List.forall_mem_append, and_self, true_and]
    exact ⟨‹_›, ‹_›⟩)

end MiniRust.Library
