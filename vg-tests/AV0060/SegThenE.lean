import AV0060.SegThenD
import AV0060.SegDead
import AV0060.SegFin
import AV0060.SegClean
import AV0060.SegNode
import MiniRustStd.Int.Cmp
import MiniRustStd.Drop.BoxGlue
namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload
attribute [-minirust_unfold] Ty.decode_tuple_cons

noncomputable def then5 : { R : Prop // R → then4.1 } := by
  refine ⟨?R, fun hRest => ?_⟩
  swap
  seg_enter then4
  have F1 := h_BoxDrop.Box_drop
  obtain ⟨w1, F2⟩ := p_BoxDrop.Box_drop
  simp only [FnIn, FnAt, Map.get?] at F1 F2
  obtain ⟨F2, F3⟩ := F2
  replace hQ1l := hQ1l.symm
  simp only [hQ1l] at ⊢
  minirust_steps_to [BoxDrop.Box_drop]
  minirust_call_h (boxDrop_mid o prog gp fp vp ns.BoxDrop _ _ h_BoxDrop p_BoxDrop rfl (by decide) (by decide) kl al dl (by omega : dl.length = 40) 45 19 Q1 hQ1k ⟨hal0, hal1, hal2⟩ (by decide)) entering 2
  obtain ⟨jd2, acd2, cd2, hjd2, rfl⟩ := hexit
  obtain ⟨Q2, hQ2⟩ : ∃ Q2, Q1.set kl ⟨dl.toArray, al, 8, .Heap, false, ()⟩ = Q2 := ⟨_, rfl⟩
  have hQ2l : Q1.length = Q2.length := by rw [← hQ2, List.length_set]
  have hQ2R := (show Q2[r]? = Q1[r]? by rw [← hQ2, List.getElem?_set_ne (by omega)]).trans hQ1R
  have hQ2r : r < Q2.length := by omega
  have hQ2R' := fun hh : r < Q2.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hQ2R)
  rw [hQ2]
  simp only [hQ1l, hQ2l, soloMachine, List.set_cons_succ, List.set_cons_zero, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 300
  seg_forget
  seg_clean2
  seg_cut hRest
end MiniRust.VGTest.AV0060
