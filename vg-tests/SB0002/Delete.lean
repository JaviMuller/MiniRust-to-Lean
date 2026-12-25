import SB0002.Delete1

/-! SB-0002: `Rope::delete`. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at (X := ?X) ?h ?_; (case h => assumption); heap_in; done))

/-- The return of `delete`. -/
theorem del_2 : del_1.1 := by
  stage_intro del_1
  at_exit
  have hd : (t.split i).1.cat ((t.split i).2.split n).2 = t.del i n := by unfold T.del; rfl
  rw [hd] at o
  have hP := Own.seg o (by simp) hPl.down
  have hP' := Seg.slot hP hR0 rfl
  have hPl' := hP.1
  refine ⟨[g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37, g38, g39, g40, g41, g42, g43, g44, g45, g46, g47], [(ropeR (t.del i n), [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37, g38, g39, g40, g41, g42, g43, g44, g45, g46, g47])], _, _, _, rfl, ?_, rfl⟩
  refine Own.exit' (Own.ret o hR0 rfl ?_ ?_ ?_ (by rfl) ?_) ?_ ?_
  · simp
  · intro j hj hne
    rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_append_left (by omega), List.getElem?_set_ne (Ne.symm hne)]
  · rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_set_self (by omega)]
  · refine SameHeap.ret hP' rfl (by rfl) ?_
    same_heap
  · simp only [List.length_set]; omega
  · no_stack

/-- **`Rope::delete`** from the statements of `clone`, `split` and `concat`, and the drop glue. -/
theorem del_summary {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Del.Names} (hb : Del.Body prog ns) (hp : Del.Ptrs fp ns)
    {nC : Clo.Names} (bC : Clo.Body prog nC) (pC : Clo.Ptrs fp nC) (eC : nC.Rope_clone = ns.Rope_clone) (hC : ∀ t, Ok t → Clones o prog gp fp vp nC t)
    {nS : Spl.Names} (bS : Spl.Body prog nS) (pS : Spl.Ptrs fp nS) (eS : nS.Rope_split = ns.Rope_split) (hS : ∀ t, Ok t → t.str.length < TWO_POW_31 → Splits o prog gp fp vp (Spl.Rope_split nS) t)
    {nK : Cat.Names} (bK : Cat.Body prog nK) (pK : Cat.Ptrs fp nK) (eK : nK.Rope_concat = ns.Rope_concat)
    (hK : ∀ a b, Ok a → Ok b → Concats o prog gp fp vp nK a b)
    {nO nB nV} (hG : RopeGlue o prog gp fp vp ns.ptr_drop_in_place nO nB nV) : DelSummary o prog gp fp vp ns 13 := by
  have h : del_G := del_1.2 @del_2
  unfold del_G at h
  exact h hb hp bC pC eC hC bS pS eS hS bK pK eK hK hG

end MiniRust.VGTest.SB0002
