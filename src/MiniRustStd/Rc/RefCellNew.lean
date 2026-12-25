import MiniRustTools.Calls.Basic
import MiniRustStd.Bundles.Rc
import MiniRustTools.Types.TypedBytes

/-!
# `RefCell::<T>::new`, for every payload layout

The call returns the `RefCell` with its borrow flag `0` and the payload's bytes `pl`
(`refCellNew_summary`, bundle `RefCellNew`). The body moves the payload as a value of type `T`, so
the summary asks that `pl` are the bytes of some valid value of `T` (`TypedBytes`,
`MiniRustTools/Types/TypedBytes.lean`; the instances for the node types of `rust/rc.rs` are in
`MiniRustStd/Rc/PayloadLayouts.lean`).
-/

namespace MiniRust.Library
open MiniRust
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload

/-- `RefCell::new`'s frame right after the `Call` (block 5 is its start block): the return place
`x0` and the payload at `x1`. -/
def refCellNewFrame (ns : RefCellNew.Names) (pt : List (Offset × Ty)) (sT sR : Nat) (k : Nat)
    (x0 x1 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := RefCellNew.RefCell_new ns pt sT sR
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`RefCell::<T>::new(value)`**: the borrow flag `0`, then the payload's bytes. -/
theorem refCellNew_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefCellNew.Names) (pt : List (Offset × Ty)) (sT sR : Nat)
    (hb : RefCellNew.Body prog ns pt sT sR) (hp : RefCellNew.Ptrs fp ns)
    (hR : sR = sT + 8) (hT8 : sT % 8 = 0) (hT0 : 0 < sT) (hR' : sR < OBJECT_BYTES_SUP)
    (v : Val BasicMemory) (pl : List (AbstractByte BasicProvenance)) (hl : pl.length = sT)
    (hT : TypedBytes (.Tuple pt ⟨sT, 8, none⟩ none) v pl) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr sR 8 →
      LocalAddr raddr 8 sR →
      LocalAddr x0 8 sR →
      LocalAddr x1 8 sT →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes 0 ++ pl).toArray
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate sR .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x1, 8, .Stack, true, ()⟩])
          acc (refCellNewFrame ns pt sT sR k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  obtain ⟨hr, hr', hr''⟩ := hr
  obtain ⟨h0, h0', h0''⟩ := h0
  obtain ⟨h1, h1', h1''⟩ := h1
  subst hk hR; subst hl
  have hne : pl ≠ [] := List.ne_nil_of_length_pos hT0
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨data, hsz, hrl, hRs⟩ := hslot.elim
  have hRs' : ∀ hh : r < pre.length, pre[r] = ⟨data, raddr, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hRs)
  simp only [refCellNewFrame, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at ⊢
  minirust_run 400 then minirust_return

end MiniRust.Library
