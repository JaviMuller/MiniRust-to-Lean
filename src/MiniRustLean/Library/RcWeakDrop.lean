import MiniRustLean.Library.RcParts
import MiniRustLean.Library.GlobalDealloc

/-!
# The drop of the last `Weak` of an `Rc<RefCell<T>>` node, in every program

`drop_in_place::<Weak<RefCell<T>, &Global>>` with `Weak::drop` inline: the weak count `1 → 0`,
then `Global::deallocate` of the node (`Library/GlobalDealloc.lean`), through the summaries of
`Library/RcParts.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- **`drop_in_place::<Weak<RefCell<T>, &Global>>(p)`, the last weak reference**: `p` points to
a `Weak` (allocation `kw`: the node pointer, then the `&Global`) to the node `kn` with strong
count `0` and weak count `1`: the weak count is `0` and the node is deallocated. -/
theorem weakDropLast_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakDrop.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : WeakDrop.Body prog ns pt sT sR sI) (hp : WeakDrop.Ptrs fp ns)
    (kn : Nat) (an : Int) (dn : List (AbstractByte BasicProvenance))
    (kw : Nat) (aw : Int) (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kw]? = some ⟨(ptrBytes kn an ++ ptrBytes kg ag).toArray, aw, 8, .Stack, true, ()⟩ →
      aw % 8 = 0 → 0 < aw → aw + 16 < 18446744073709551616 → kw ≠ kn →
      0 < ag → ag < 18446744073709551616 →
      pre[kn]? = some ⟨((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩ →
      dn.length + 16 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 → BoxAddr an sI →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, false, ()⟩)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kw aw).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (WeakDrop.ptr_drop_in_place ns pt sT sR sI) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk h0 h0' h1 h1' h1'' hW haw0 haw1 haw2 hwn hag hag'
    hN hdn hszR hsz hsz8 hsz2 han
  subst hk
  have hI := hb.WeakInner; have pI := hp.WeakInner
  have hD := hb.WeakDecWeak; have pD := hp.WeakDecWeak
  have hS := hb.WeakWeak; have pS := hp.WeakWeak
  have hL := hb.LayoutForValueRc; have pL := hp.LayoutForValueRc
  have hG := hb.GlobalDeallocate; have pG := hp.GlobalDeallocate
  have := hI.Weak_inner; have := pI.Weak_inner
  have := hD.WeakInner_dec_weak; have := pD.WeakInner_dec_weak
  have := hS.WeakInner_weak; have := pS.WeakInner_weak
  have := hL.Layout_for_value_raw; have := pL.Layout_for_value_raw
  have := hG.Global_deallocate; have := pG.Global_deallocate
  revert hI pI hD pD hS pS hL pL hG pG
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hI pI hD pD hS pS hL pL hG pG
  have hkw : kw < pre.length := (List.getElem?_eq_some_iff.mp hW).1
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hW' : ∀ hh : kw < pre.length,
      pre[kw] = ⟨(ptrBytes kn an ++ ptrBytes kg ag).toArray, aw, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hW)
  have hN' : ∀ hh : kn < pre.length,
      pre[kn] = ⟨((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  have hl1 : ((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have hl0 : ((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have ⟨hn0, hn1, hn2⟩ := han
  simp only [ptrBytes] at hW'
  simp only [u64Bytes] at hN'
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [WeakInner.Weak_inner]
  minirust_call (weakInner_summary o prog gp fp vp ns.WeakInner pt sT sR sI hI pI kn an
      ((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ dn) .Heap kw aw (ptrBytes kg ag)) entering 2
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [WeakDecWeak.WeakInner_dec_weak]
  minirust_call (weakDecWeak_summary o prog gp fp vp ns.WeakDecWeak hD pD kn an 0 0 dn .Heap _ _)
    entering 2
  have hN2 : (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩)[kn]? =
      some ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩ := by
    simp [hkn]
  have hN2' : ∀ hh : kn < (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩).length,
      (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩)[kn] =
        ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN2)
  have hW2 : (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩)[kw]? =
      some ⟨(ptrBytes kn an ++ ptrBytes kg ag).toArray, aw, 8, .Stack, true, ()⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hwn)]; exact hW
  have hW2' : ∀ hh : kw < (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩).length,
      (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩)[kw] =
        ⟨(ptrBytes kn an ++ ptrBytes kg ag).toArray, aw, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hW2)
  simp only [u64Bytes] at hN2'
  simp only [ptrBytes] at hW2'
  simp only [soloMachine] at ⊢
  minirust_steps_to [WeakWeak.WeakInner_weak]
  minirust_call (weakWeak_summary o prog gp fp vp ns.WeakWeak hS pS kn an 0 0 dn .Heap _ _)
    entering 2
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [LayoutForValueRc.Layout_for_value_raw]
  minirust_call (layoutForValueRc_summary o prog gp fp vp ns.LayoutForValueRc pt sT sR sI hL pL kn an)
    entering 2
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [GlobalDeallocate.Global_deallocate]
  minirust_call (globalDeallocate_summary o prog gp fp vp ns.GlobalDeallocate hG pG kn an
      ((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn) sI hl0 (by omega) (by omega)) entering 4
  simp only [soloMachine] at ⊢
  minirust_run 200
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExitZ
  try simp only [List.append_assoc]
  refine ⟨?wdJunk, ?wdAcc, ?wdCh, ?wdHj, ?heq⟩
  case heq => congr 1 <;> rfl
  case wdHj =>
    simp only [List.forall_mem_cons, List.forall_mem_append,
      true_and, and_self]
    repeat' constructor
    all_goals assumption

end MiniRust.Library
