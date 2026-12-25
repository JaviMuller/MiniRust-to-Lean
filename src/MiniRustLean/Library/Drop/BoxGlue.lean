import MiniRustLean.Library.Bundles.Box
import MiniRustLean.Library.Memory.GlobalDealloc
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.Compose

/-!
# `<Box<T> as Drop>::drop`, for every `T`

The drop of a box after its payload's drop: the layout of the payload, then `Global::deallocate` (bundle
`BoxDrop`, `Library/Bundles/Box.lean`). The payload is any type of `sz` bytes aligned to 8.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- **`<Box<T> as Drop>::drop(&mut self)`**, for every payload type `pt` of `sz` bytes aligned to 8, with
`self` pointing to a box (offset `dl.length` of allocation `kx`) whose target is the live heap
allocation `kn`: returns `()` with `kn` dead and everything else unchanged. -/
theorem boxDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxDrop.Names) (sz : Nat) (pt : Ty) (hb : BoxDrop.Body prog ns sz pt) (hp : BoxDrop.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (h0 : 0 < sz) (h62 : sz < OBJECT_BYTES_SUP)
    (kn : Nat) (an : Int) (dn : List (AbstractByte BasicProvenance)) (hdn : dn.length = sz) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r → kx ≠ kn →
      pre[kn]? = some ⟨dn.toArray, an, 8, .Heap, true, ()⟩ → BoxAddr an sz →
      Reaches o (CallExit prog gp fp vp (pre.set kn ⟨dn.toArray, an, 8, .Heap, false, ()⟩) r raddr 1
          #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (BoxDrop.Box_drop ns sz pt) 10 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr
    hx0 hx1 hX hdl hax hrk hxn hN han
  subst hk; subst hdn
  minirust_open hb hp
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hnr : kn ≠ r := by rintro rfl; rw [hR] at hN; simp at hN
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [GlobalDeallocate.Global_deallocate]
  minirust_call_h (globalDeallocate_summary o prog gp fp vp ns.GlobalDeallocate h_GlobalDeallocate
    p_GlobalDeallocate kn an dn dn.length rfl (by omega) (by omega)) entering 4
  unfold CallExit at hexit
  obtain ⟨junk, accs, chs, hjunk, rfl⟩ := hexit
  simp only [soloMachine] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_set_of_getElem? _ _ _ _ _ hnr.symm hR]
  refine ⟨_, _, _, ?_, rfl⟩
  simpa using hjunk

end MiniRust.Library
