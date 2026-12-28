import AV0060.SegElseB
import AV0060.SegDead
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

set_option hygiene false in
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| exact TS ..)

noncomputable def else3 : { R : Prop // R → else2.1 } := by
  refine ⟨?R, fun hRest => ?_⟩
  swap
  seg_enter else2
  have F1 := h_NodeF.translation_node
  obtain ⟨w1, F2⟩ := p_NodeF.translation_node
  simp only [FnIn, FnAt, Map.get?] at F1 F2
  obtain ⟨F2, F3⟩ := F2
  minirust_steps_to [NodeF.translation_node]
  minirust_call_h (node_summary o prog gp fp vp ns.NodeF h_NodeF p_NodeF ag kg hg hag hag') entering 6
  obtain ⟨kl2, al2, kr2, ar2, hg1, hg2, ⟨hbl0, hbl1, hbl2⟩, ⟨hbr0, hbr1, hbr2⟩, hexit⟩ := hexit
  unfold CallExitH at hexit
  obtain ⟨junk2, acc2, c2, hcj2, ⟨hp1, hp2⟩, rfl⟩ := hexit
  seg_forget
  seg_clean2
  seg_cut hRest
end MiniRust.VGTest.AV0060
