import AV0060.SegSpec
import AV0060.SegLeaf
namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload
attribute [-minirust_unfold] Ty.decode_tuple_cons

theorem mod_leaf (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ModF.Names) (hb : ModF.Body prog ns) (hp : ModF.Ptrs fp ns)
    (i x v lo hi : Int) (gx : I64 x) (gi : I64 i) (ht : (ST.leaf v lo hi).Fits) : ModSpec o prog gp fp vp ns i x (.leaf v lo hi) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ids bs hk hslot hr h0 h1 h2 h3 hrep hnd hrid
  subst hk
  obtain ⟨rfl, rfl⟩ := hrep
  obtain ⟨⟨f1, f1'⟩, ⟨f2, f2'⟩, ⟨f3, f3'⟩⟩ := ht
  obtain ⟨gx, gx'⟩ := gx
  obtain ⟨gi, gi'⟩ := gi
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, hrl, hR, hR'⟩ := elim40 hslot
  minirust_facts
  simp only [callFrame3, soloMachine, nB, optPtrBytes, ptrBytes, i64Bytes, i64LE, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [Leaf.translation_leaf]
  minirust_call' (leaf_summary o prog gp fp vp ns.Leaf h_Leaf p_Leaf) entering 4
  simp only [soloMachine, nB, optPtrBytes, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at ⊢
  minirust_run 300
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre, _, nB x lo hi none none, [], _, _, rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, List.nodup_nil, by simp, ?_, rfl⟩
  simp only [CallJunk.cons_iff, CallJunk.append_iff, CallJunk.nil, true_and, and_true, reduceCtorEq, false_and, or_false]
  exact CallJunk.of_dead ‹_›
end MiniRust.VGTest.AV0060
