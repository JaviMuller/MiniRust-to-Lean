import MiniRustLean.Library.GlobalDealloc
import MiniRustLean.Library.BoxNew

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# `<Box<Node> as Drop>::drop`, in every program

The second half of dropping a `Box<Node>` (`drop_in_place::<Box<Node>>` first drops the node's
fields): the layout of `Node` (`Layout::for_value_raw`; the precondition checks are skipped,
`check_language_ub` is `false`), then `Global::deallocate` by its summary. `self` points to the
box at offset `dl.length` of any allocation `kx`.
-/

attribute [local minirust_simps] List.getElem_append_left List.getElem?_append_left
  List.set_append_left List.drop_left List.take_left' List.drop_append_of_le_length
  List.take_append_of_le_length List.drop_length List.take_length

-- `<Box<Node> as Drop>::drop(&mut self)`: the layout, then `Global::deallocate` (fns 33, 57).
minirust_library BoxDropNode from "rust/lib.json" fn 33 uses GlobalDeallocate

/-- `<Box<Node> as Drop>::drop`'s frame right after the `Call` (block 10 is its start block). -/
def boxDropNodeFrame (ns : BoxDropNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := BoxDropNode.Box_drop ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨10⟩
    next_stmt := 0
    extra := () }

/-- **`<Box<Node> as Drop>::drop(&mut self)`** with `self` pointing to a box (offset `dl.length` of
allocation `kx`) whose target is the live heap allocation `kn` of 16 bytes: returns `()` with `kn`
dead and everything else unchanged. -/
theorem boxDropNode_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxDropNode.Names) (hb : BoxDropNode.Body prog ns) (hp : BoxDropNode.Ptrs fp ns)
    (kn : Nat) (an : Int) (dn : List (AbstractByte BasicProvenance)) (hdn : dn.length = 16) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r → kx ≠ kn →
      pre[kn]? = some ⟨dn.toArray, an, 8, .Heap, true, ()⟩ → BoxAddr an 16 →
      Reaches o (CallExit prog gp fp vp (pre.set kn ⟨dn.toArray, an, 8, .Heap, false, ()⟩) r raddr 1
          #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (boxDropNodeFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr' hr'' h0' h0''
    h1 h1' h1'' hX hdl hax hrk hxn hN han
  subst hk
  have hD := hb.GlobalDeallocate; have pD := hp.GlobalDeallocate
  have := hD.Global_deallocate; have := pD.Global_deallocate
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
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨dn.toArray, an, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  have hnr : kn ≠ r := by rintro rfl; rw [hR] at hN; simp at hN
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨hn0, hn1, hn2⟩ := han
  simp only [soloMachine, boxDropNodeFrame, ptrBytes] at hX hX' ⊢
  minirust_steps_to [GlobalDeallocate.Global_deallocate]
  minirust_call_h (globalDeallocate_summary o prog gp fp vp ns.GlobalDeallocate hD pD kn an dn 16 hdn
    (by omega) (by omega)) entering 4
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
