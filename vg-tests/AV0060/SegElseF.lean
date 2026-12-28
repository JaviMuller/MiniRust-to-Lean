import AV0060.SegElseE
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

theorem else6 : else5.1 := by
  seg_enter else5
  subst hQ1
  subst hQ2
  simp only [List.length_set] at ⊢
  refine Reaches.here (M := BasicMemory) ?_
  have hmod : ST.mod i x (.node v lo hi l r') = .node (max vu vs) lo hi l (ST.mod i x r') := by
    simp only [ST.mod, hlt0, ↓reduceIte, not_false_eq_true, hvs, hvu]
  rw [hmod]
  obtain ⟨-, -, hb1, hbU, hdis⟩ := rep_facts (n := 56) hrp hU hin1 n3 n5 n1 (fun h => n7 kr h kr (.inl rfl) rfl) hlq hrq2 (fun a ha hb => n7 a hb a (.inr ha) rfl) ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩
    (List.replicate 56 ⟨#[], 0, 1, .Stack, false, ()⟩) [] (List.length_replicate ..)
  obtain ⟨hnd2, hin2⟩ := ids_facts (idA := il) (idB := ids1) (ids := (kl :: il) ++ (kr :: ir)) (b := Q.length + (J.length + 56)) (p := pre.length)
    (kl2 := Q.length + (J.length + (jm.length + (j + 5) + 5) + 56)) (kr2 := Q.length + (J.length + (jm.length + (j' + 5) + 5) + 56))
    n4 hnd1 (fun j hj => by have := hbU j hj; omega) (fun j hj => (hb1 j hj).1) (by omega) (by omega)
    (fun j hj hj' => hdis j hj' hj) (by omega) (fun j hj => .inl (by simp [hj])) (fun j hj => by rcases hin1 j hj with ⟨h, -⟩ | h; exacts [.inl (by simp [h]), .inr (by omega)])
  refine ⟨(Q.set kr ?X).set kl ?Y, ?T, nB (max vu vs) lo hi (some ((Q.length + (J.length + (jm.length + (j + 5) + 5) + 56)), al2)) (some ((Q.length + (J.length + (jm.length + (j' + 5) + 5) + 56)), ar2)),
    ((Q.length + (J.length + (jm.length + (j + 5) + 5) + 56)) :: il) ++ ((Q.length + (J.length + (jm.length + (j' + 5) + 5) + 56)) :: ids1), ?acc, ?cc, by simp only [List.length_set, hQ], ?agree, ⟨(Q.length + (J.length + (jm.length + (j + 5) + 5) + 56)), al2, dl, il, (Q.length + (J.length + (jm.length + (j' + 5) + 5) + 56)), ar2, bs1, ids1, rfl, rfl, ?l1, ⟨hbl0, hbl1, hbl2⟩, ?rA, ?l2, ⟨hbr0, hbr1, hbr2⟩, ?rB⟩, hnd2, hin2, ?junk, ?eq⟩
  case eq =>
    simp only [soloMachine, nB, optPtrBytes, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl
  case agree =>
    intro j hj
    simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at hj
    rw [List.getElem?_set_ne (Ne.symm hj.1), List.getElem?_set_ne (Ne.symm hj.2.2.1), hQ' j hj.2.2.2]
  case rA => exact (rep_facts (n := 56) hrp hU hin1 n3 n5 n1 (fun h => n7 kr h kr (.inl rfl) rfl) hlq hrq2 (fun a ha hb => n7 a hb a (.inr ha) rfl) _ _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ rfl).2.1
  case rB => exact (rep_facts (n := 56) hrp hU hin1 n3 n5 n1 (fun h => n7 kr h kr (.inl rfl) rfl) hlq hrq2 (fun a ha hb => n7 a hb a (.inr ha) rfl) _ _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ rfl).1
  case l1 =>
    minirust_lookup
    exact getElem?_of_index_eq hp1 (by omega)
  case l2 =>
    minirust_lookup
    exact getElem?_of_index_eq hp2 (by omega)
  case junk =>
    simp only [CallJunk.cons_iff, CallJunk.append_iff, CallJunk.nil, true_and, and_true, reduceCtorEq, false_and, or_false]
    refine ⟨junk_mono hjk1 (by omega) (by intro k hk; simp [hk]), CallJunk.of_dead hjm,
      junk_mono hcj2 (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_set]; omega) (by simp), CallJunk.of_dead hjd1, CallJunk.of_dead hjd2⟩
end MiniRust.VGTest.AV0060
