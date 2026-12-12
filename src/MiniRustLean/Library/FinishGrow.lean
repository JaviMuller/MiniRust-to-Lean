import MiniRustLean.Library.GrowImpl
import MiniRustLean.Library.GrowHelpers
import MiniRustLean.Library.VecDrop
import MiniRustLean.Library.GlobalAlloc
import MiniRustLean.Proof.Lookup

/-!
# `RawVecInner::finish_grow`, in every program

`finish_grow(&self, cap, elem_layout)` (fn 160 of `rust/lib.json`) computes the new buffer's
layout (`layout_array`), and for a `RawVec` that has a buffer (`current_memory` is `Some`)
grows it with `Global::grow` (`Library/GrowImpl.lean`). The summary is for `Vec<i64>` with a
capacity `0 < cap < n < 2^59`: the result is `Ok(NonNull<[u8]>)` of a new heap allocation of
`8 * n` bytes holding the old buffer's bytes, the old buffer dead.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `RawVecInner::finish_grow(&self, cap, elem_layout)`.
minirust_library FinishGrow from "rust/lib.json" fn 160 uses LayoutArray, RawVecCurrentMemory,
  LayoutAlign, GlobalGrow, GlobalAllocate

/-- `finish_grow`'s frame right after the `Call` (locals 0–3: return slot, `&self`, `cap`,
`elem_layout`; block 28 is its start block). -/
def finishGrowFrame (ns : FinishGrow.Names) (k : Nat) (x0 x1 x2 x3 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := FinishGrow.RawVecInner_finish_grow ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨28⟩
    next_stmt := 0
    extra := () }

/-- **`self.finish_grow(n, Layout::new::<i64>())`** of a `RawVecInner` with capacity
`0 < cap < n < 2^59` (at `ax + dl.length` in allocation `kx`) and its buffer `kb` (`8 * cap`
bytes `db`): `Ok(NonNull<[u8]>)` of a new heap allocation `kn` of `8 * n` bytes that holds `db`
followed by uninitialised bytes; `kb` dead (`Global::grow`). -/
theorem finishGrow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FinishGrow.Names) (hb : FinishGrow.Body prog ns) (hp : FinishGrow.Ptrs fp ns)
    (cap n : Int) (hc : 0 < cap) (hcn : cap < n) (hn : n < 576460752303423488) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 24 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 24 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 24 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 16 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r → kx ≠ kb →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → (db.length : Int) = 8 * cap →
      BoxAddr ab db.length →
      Reaches o (fun m => ∃ kn an, k ≤ kn ∧ (an % 8 = 0 ∧ 0 < an ∧ an + 8 * n < 18446744073709551616) ∧
          CallExitH prog gp fp vp (pre.set kb ⟨db.toArray, ab, 8, .Heap, false, ()⟩) r raddr 8
            ((u64Bytes 0).toList ++ ptrBytes kn an ++ (u64Bytes (8 * n)).toList).toArray [kn]
            (fun allocs => allocs[kn]? = some
              ⟨(db ++ List.replicate ((8 * n).toNat - db.length)
                (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, x3, 8, .Stack, true, ()⟩])
          acc (finishGrowFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kb ab db hk hslot
    hr hr' hr'' h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3'' hX hdl hax hrk hxb hB hdb hab
  subst hk
  have hLA := hb.LayoutArray; have pLA := hp.LayoutArray
  have hM := hb.RawVecCurrentMemory; have pM := hp.RawVecCurrentMemory
  have hA := hb.LayoutAlign; have pA := hp.LayoutAlign
  have hG := hb.GlobalGrow; have pG := hp.GlobalGrow
  have := hLA.raw_vec_layout_array; have := pLA.raw_vec_layout_array
  have := hM.RawVecInner_current_memory; have := pM.RawVecInner_current_memory
  have := hA.Layout_align; have := pA.Layout_align
  have := hG.Global_grow; have := pG.Global_grow
  revert hLA pLA hM pM hA pA hG pG
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hLA pLA hM pM hA pA hG pG
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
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
  simp only [finishGrowFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_steps_to [LayoutArray.raw_vec_layout_array]
  minirust_call (layoutArray_summary o prog gp fp vp ns.LayoutArray hLA pLA n (by omega)
    (by omega)) entering 3 as junkL hjunkL
  simp only [soloMachine, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [RawVecCurrentMemory.RawVecInner_current_memory]
  minirust_call (rawVecCurrentMemory_summary o prog gp fp vp ns.RawVecCurrentMemory hM pM cap hc
    (by omega)) entering 3 as junk1 hjunk1
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_steps_to [LayoutAlign.Layout_align]
  minirust_call (layoutAlign8_summary o prog gp fp vp ns.LayoutAlign hA pA (8 * cap)) entering 2
    as junkA1 hjunkA1
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [LayoutAlign.Layout_align]
  minirust_call (layoutAlign8_summary o prog gp fp vp ns.LayoutAlign hA pA (8 * n)) entering 2
    as junkA2 hjunkA2
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [GlobalGrow.Global_grow]
  have hGG := globalGrow_summary o prog gp fp vp ns.GlobalGrow hG pG kb ab db (8 * n) (by omega)
    (by omega) (by omega)
  rw [hdb] at hGG
  minirust_call_h hGG entering 5
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj
    simp only [CallJunk.append_iff, CallJunk.cons_iff, CallJunk.nil, List.length_set]
    simp only [true_and, and_true, reduceCtorEq, false_and, or_false]
    and_intros <;> first
      | exact CallJunk.of_dead ‹_›
      | exact CallJunk.of_eq hcj (by omega)
  case post => minirust_lookup_close hpost

end MiniRust.Library
