import AV0060.SegCut
import MiniRustStd.Drop.BoxGlue
namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library

/-- `Box::drop` on a box in the local `i` of the caller, whose locals `R` come after the memory `Q` that holds the node. -/
theorem boxDrop_mid (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BoxDrop.Names) (sz : Nat) (pt : Ty) (hb : BoxDrop.Body prog ns sz pt) (hp : BoxDrop.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (h0 : 0 < sz) (h62 : sz < OBJECT_BYTES_SUP)
    (kn : Nat) (an : Int) (dn : List (AbstractByte BasicProvenance)) (hdn : dn.length = sz) (i r' : Nat) (Q : List Allocation)
    (hN : Q[kn]? = some ⟨dn.toArray, an, 8, .Heap, true, ()⟩) (han : BoxAddr an sz) (hir : i ≠ r') :
    ∀ (R : List Allocation) (k r : Nat) (raddr x0 x1 ax : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      (Q ++ R).length = k → r = Q.length + r' → RetSlot (Q ++ R) r raddr 0 1 → LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 → LocalAddr x1 8 8 → R[i]? = some ⟨(ptrBytes kn an).toArray, ax, 8, .Stack, true, ()⟩ → LocalAddr ax 8 8 →
      Reaches o (fun m => ∃ (junk : List Allocation) (acc : List Access) (c : Nat), (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) ∧
          m = soloMachine prog gp fp vp (Q.set kn ⟨dn.toArray, an, 8, .Heap, false, ()⟩ ++ (R.set r' ⟨#[], raddr, 1, .Stack, true, ()⟩ ++ junk)) acc
            ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          ((Q ++ R) ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes (Q.length + i) ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (BoxDrop.Box_drop ns sz pt) 10 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro R k r raddr x0 x1 ax acc cf callers nb ub c out hk hr hslot hra hx0 hx1 hX hax
  have hkn : kn < Q.length := (List.getElem?_eq_some_iff.mp hN).1
  have H := boxDrop_summary o prog gp fp vp ns sz pt hb hp hpt h0 h62 kn an dn hdn (Q ++ R) k r raddr x0 x1 acc cf callers nb ub c out
    (Q.length + i) ax 8 .Stack [] [] hk hslot hra hx0 hx1
    (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.nil_append, List.append_nil]; exact hX) rfl
    ⟨hax.1, hax.2.1, by have := hax.2.2; simp only [List.length_nil]; exact this⟩ (by omega) (by omega)
    (by rw [List.getElem?_append_left hkn]; exact hN) han
  simp only [List.length_nil, Int.ofNat_zero, Int.natCast_zero, Int.add_zero, Nat.cast_zero] at H
  refine H.mono ?_ (fun _ _ h => h)
  rintro m ⟨junk, accs, chs, hj, rfl⟩
  refine ⟨junk, accs, chs, hj, ?_⟩
  rw [List.set_append_left _ _ hkn, hr, List.set_append_right _ _ (by simp), List.length_set, Nat.add_sub_cancel_left, List.append_assoc]
end MiniRust.VGTest.AV0060
