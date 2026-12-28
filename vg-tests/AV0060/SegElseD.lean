import AV0060.SegElseC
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

noncomputable def else4 : { R : Prop // R → else3.1 } := by
  refine ⟨?R, fun hRest => ?_⟩
  swap
  seg_enter else3
  have F1 := h_BoxDrop.Box_drop
  obtain ⟨w1, F2⟩ := p_BoxDrop.Box_drop
  simp only [FnIn, FnAt, Map.get?] at F1 F2
  obtain ⟨F2, F3⟩ := F2
  try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set, Nat.zero_add] at hg1
  obtain ⟨j, rfl⟩ : ∃ j, kl2 = Q.length + (J.length + (jm.length + (j + 5) + 5) + 56) := ⟨kl2 - (Q.length + (J.length + (jm.length + 5 + 5) + 56)), by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', kr2 = Q.length + (J.length + (jm.length + (j' + 5) + 5) + 56) := ⟨kr2 - (Q.length + (J.length + (jm.length + 5 + 5) + 56)), by omega⟩
  minirust_lookup at hp1
  minirust_lookup at hp2
  replace hp1 : junk2[j]? = some _ := getElem?_of_index_eq hp1 (by omega)
  replace hp2 : junk2[j']? = some _ := getElem?_of_index_eq hp2 (by omega)
  have hjl1 : j < junk2.length := (List.getElem?_eq_some_iff.mp hp1).1
  have hjl2 : j' < junk2.length := (List.getElem?_eq_some_iff.mp hp2).1
  have hjJ1 := fun hh : j < junk2.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hp1)
  have hjJ2 := fun hh : j' < junk2.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hp2)
  simp only [soloMachine, nB, optPtrBytes, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [BoxDrop.Box_drop]
  minirust_call_h (boxDrop_mid o prog gp fp vp ns.BoxDrop _ _ h_BoxDrop p_BoxDrop rfl (by decide) (by decide) kr ar dr (by omega : dr.length = 40) 46 14 Q hQr ⟨har0, har1, har2⟩ (by decide)) entering 2
  obtain ⟨jd1, acd1, cd1, hjd1, rfl⟩ := hexit
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q.set kr ⟨dr.toArray, ar, 8, .Heap, false, ()⟩ = Q1 := ⟨_, rfl⟩
  have hQ1l : Q1.length = Q.length := by rw [← hQ1, List.length_set]
  have hQ1R := (show Q1[r]? = Q[r]? by rw [← hQ1, List.getElem?_set_ne (by omega)]).trans hQR
  have hQ1k := (show Q1[kl]? = Q[kl]? by rw [← hQ1, List.getElem?_set_ne (by omega)]).trans hQl
  rw [hQ1]
  simp only [soloMachine, List.set_cons_succ, List.set_cons_zero, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  seg_forget
  seg_clean2
  seg_cut hRest
end MiniRust.VGTest.AV0060
