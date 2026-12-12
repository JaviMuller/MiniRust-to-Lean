import MiniRustLean.Library.GlobalAlloc

/-!
# `box_new_uninit`, in every program

The summary of `std::boxed::box_new_uninit(layout) -> *mut u8` (bundle `BoxNewUninit`, fn 29 of
`rust/lib.json`), the allocation of every `Box::<T>::new`, with alignment 8 and any size `sz` in
`(0, 2^62)`. It calls `<Global as Allocator>::allocate(&Global, layout)`
(`globalAllocate_summary`, `Library/GlobalAlloc.lean`), then, on `Ok(ptr)`,
`NonNull::<[u8]>::as_mut_ptr(ptr)` (executed). The `Err` branch (`handle_alloc_error`) is not
reached: the allocation succeeds.

`&Global` is the global `ns.g0`, the pointer `(kg, ag)`; `Global` is zero-sized, so the place
it points to is never accessed.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `box_new_uninit`'s frame right after the `Call` (block 6 is its start block): the return
place `x0` and the argument `layout` at `x1`, allocations `k` and `k + 1`. -/
def boxNewUninitFrame (ns : BoxNewUninit.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := BoxNewUninit.boxed_box_new_uninit ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`box_new_uninit(layout)` with alignment 8 and size `sz`**: the call returns a pointer to a
new live heap allocation `kh` of `sz` uninitialized bytes at an address `ah` aligned to 8; every
allocation of the caller is unchanged and every other allocation the call made is dead. -/
theorem boxNewUninit_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxNewUninit.Names) (hb : BoxNewUninit.Body prog ns) (hp : BoxNewUninit.Ptrs fp ns)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < 18446744073709551616)
    (sz : Int) (hsz : 0 < sz) (hsz' : sz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 16 < 18446744073709551616 →
      Reaches o (fun m => ∃ kh ah, k ≤ kh ∧ (ah % 8 = 0 ∧ 0 < ah ∧ ah + sz < 18446744073709551616) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? =
              some ⟨Array.replicate sz.toNat .Uninit, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x1, 8, .Stack, true, ()⟩])
          acc (boxNewUninitFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1''
  subst hk
  have hA := hb.GlobalAllocate; have pA := hp.GlobalAllocate
  have := hA.Global_allocate; have := pA.Global_allocate
  revert hA pA
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA pA
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [soloMachine, boxNewUninitFrame, u64Bytes, List.append_toArray, List.cons_append,
    List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [GlobalAllocate.Global_allocate]
  minirust_call_h (globalAllocate_summary o prog gp fp vp ns.GlobalAllocate hA pA sz hsz hsz')
    entering 3
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kh, ah, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hcj
    simp only [CallJunk.append_iff, CallJunk.cons_iff, CallJunk.nil]
    simp only [true_and, and_true, reduceCtorEq, false_and, or_false]
    convert hcj using 2
  case post =>
    obtain ⟨j, rfl⟩ : ∃ j, kh = pre.length + 8 + j := ⟨kh - (pre.length + 8), by omega⟩
    rw [getElem?_append_of_eq (j := j)
      (by simp only [List.length_append, List.length_set, List.length_cons, List.length_nil])] at hpost
    have hj := (List.getElem?_eq_some_iff.1 hpost).1
    show (_ ++ _)[_]? = _
    rw [getElem?_append_of_eq (j := j + 8) (by simp only [List.length_set]; omega)]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_left hj, hpost]
    rfl

end MiniRust.Library
