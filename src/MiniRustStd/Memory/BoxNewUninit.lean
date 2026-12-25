import MiniRustStd.Bundles.Memory
import MiniRustStd.Memory.Alloc

/-!
# `box_new_uninit` and `Box::<[T; N]>::new_uninit()`

`std::boxed::box_new_uninit(layout) -> *mut u8`, the allocation of every `Box::<T>::new`, for any alignment and size; `boxNewUninit_summary` is the case of
alignment 8. Its caller in `vec![a, ..]` makes the box the array of the elements is written to (`box_assume_init_into_vec_unsafe`,
`MiniRustStd/Vec/FromBox.lean`, then makes the `Vec` of it).

`&Global` is the global `ns.g0`, the pointer `(kg, ag)`; `Global` is zero-sized, so the place it points to is never accessed.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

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

/-- **`box_new_uninit(layout)`**, for any alignment `al` and size `s`: a pointer to a new live heap allocation `kh` of
`s` uninitialized bytes, fresh for the caller's allocations. -/
theorem boxNewUninitAl_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxNewUninit.Names) (hb : BoxNewUninit.Body prog ns) (hp : BoxNewUninit.Ptrs fp ns)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < U64_MOD) (al : Nat) (hal : ElemAlign al)
    (s : Int) (hs : 0 < s) (hs2 : s ≤ VEC_BYTES_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % al = 0 ∧ 0 < ah ∧ ah + s < U64_MOD ∧ Fresh pre ah s) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? = some ⟨Array.replicate s.toNat .Uninit, ah, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al s).toArray, x1, 8, .Stack, true, ()⟩])
          acc (boxNewUninitFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  have hA := hb.GlobalAllocate; have pA := hp.GlobalAllocate
  have := hA.Global_allocate; have := pA.Global_allocate
  revert hA pA
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA pA
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [soloMachine, boxNewUninitFrame, layoutBytes, alignBytes, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append,
    List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [GlobalAllocate.Global_allocate]
  minirust_call_h (globalAllocateAl_summary o prog gp fp vp ns.GlobalAllocate hA pA al hal s hs hs2)
    entering 3
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kh, ah, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`box_new_uninit(layout)` with alignment 8 and size `sz`**: the call returns a pointer to a
new live heap allocation `kh` of `sz` uninitialized bytes at an address `ah` aligned to 8; every
allocation of the caller is unchanged and every other allocation the call made is dead. -/
theorem boxNewUninit_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxNewUninit.Names) (hb : BoxNewUninit.Body prog ns) (hp : BoxNewUninit.Ptrs fp ns)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < U64_MOD)
    (sz : Int) (hsz : 0 < sz) (hsz' : sz < OBJECT_BYTES_SUP) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ (ah % 8 = 0 ∧ 0 < ah ∧ ah + sz < U64_MOD ∧
            Fresh pre ah sz) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? =
              some ⟨Array.replicate sz.toNat .Uninit, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x1, 8, .Stack, true, ()⟩])
          acc (boxNewUninitFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  rw [layoutBytes_eight]
  exact boxNewUninitAl_summary o prog gp fp vp ns hb hp ag kg hg hag hag' 8 (.inr (.inr (.inr rfl))) sz hsz (by omega) pre k r raddr x0 x1 acc cf callers nb ub c
    out hk hslot hr h0 h1

/-- **`Box::<[T; N]>::new_uninit()`** of an array of `s` bytes aligned to `al`: a box of a new live heap allocation `kh`
of `s` uninitialized bytes, fresh for the caller's allocations. -/
theorem boxNewUninitT_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxNewUninitT.Names) (s al : Nat) (hb : BoxNewUninitT.Body prog ns s al s al) (hp : BoxNewUninitT.Ptrs fp ns)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < U64_MOD) (hal : ElemAlign al)
    (hs : 0 < s) (hs2 : s ≤ VEC_BYTES_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % al = 0 ∧ 0 < ah ∧ ah + (s : Int) < U64_MOD ∧ Fresh pre ah s) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? = some ⟨Array.replicate s .Uninit, ah, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩])
          acc ({ func := BoxNewUninitT.Box_new_uninit ns s al s al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 acc cf callers nb ub c out hk hslot hr h0
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [BoxNewUninit.boxed_box_new_uninit]
  minirust_call_h (boxNewUninitAl_summary o prog gp fp vp ns.BoxNewUninit h_BoxNewUninit p_BoxNewUninit ag kg hg hag hag' al hal s (by omega) (by omega))
    entering 2
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  obtain ⟨j, rfl⟩ : ∃ j, kh = pre.length + (j + 2) := ⟨kh - (pre.length + 2), by omega⟩
  minirust_lookup at hpost
  replace hpost : junk[j]? = some _ := getElem?_of_index_eq hpost (by omega)
  simp only [Int.toNat_natCast] at hpost
  have hjl : j < junk.length := (List.getElem?_eq_some_iff.mp hpost).1
  have hJ' := fun hh : j < junk.length =>
    Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hpost)
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + (j + 2), ah, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · simp only [CallJunk.cons_iff, CallJunk.append_iff, CallJunk.nil, true_and, and_true,
      reduceCtorEq, false_and, or_false]
    convert hcj using 1
    simp only [List.length_append, List.length_cons, List.length_nil]
  · minirust_lookup
    rw [show pre.length + (j + 2) - pre.length - 1 - 1 = j by omega]
    exact hpost

end MiniRust.Library
