import AV0060.SegThenE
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

theorem then6 : then5.1 := by
  seg_enter then5
  subst hQ1
  subst hQ2
  simp only [List.length_set] at ⊢
  refine Reaches.here (M := BasicMemory) ?_
  have hmod : ST.mod i x (.node v lo hi l r') = .node (max vs vu) lo hi (ST.mod i x l) r' := by
    simp only [ST.mod, hlt0, ↓reduceIte, not_false_eq_true, hvs, hvu]
  rw [hmod]
  obtain ⟨-, -, hb1, hbU, hdis⟩ := rep_facts (n := 55) hrp hU hin1 n1 (fun h => n7 kr h kr (.inl rfl) rfl) n3 n5 hlq hrq2 (fun a ha hb => n7 a ha a (.inr hb) rfl) ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩
    (List.replicate 55 ⟨#[], 0, 1, .Stack, false, ()⟩) [] (List.length_replicate ..)
  obtain ⟨hnd2, hin2⟩ := ids_facts (idA := ids1) (idB := ir) (ids := (kl :: il) ++ (kr :: ir)) (b := Q.length + (J.length + 55)) (p := pre.length)
    (kl2 := Q.length + (J.length + (jm.length + (j + 5) + 6) + 55)) (kr2 := Q.length + (J.length + (jm.length + (j' + 5) + 6) + 55))
    hnd1 n6 (fun j hj => (hb1 j hj).1) (fun j hj => by have := hbU j hj; omega) (by omega) (by omega)
    hdis (by omega) (fun j hj => by rcases hin1 j hj with ⟨h, -⟩ | h; exacts [.inl (by simp [h]), .inr (by omega)]) (fun j hj => .inl (by simp [hj]))
  refine ⟨(Q.set kr ?X).set kl ?Y, ?T, nB (max vs vu) lo hi (some ((Q.length + (J.length + (jm.length + (j + 5) + 6) + 55)), al2)) (some ((Q.length + (J.length + (jm.length + (j' + 5) + 6) + 55)), ar2)),
    ((Q.length + (J.length + (jm.length + (j + 5) + 6) + 55)) :: ids1) ++ ((Q.length + (J.length + (jm.length + (j' + 5) + 6) + 55)) :: ir), ?acc, ?cc, by simp only [List.length_set, hQ], ?agree, ⟨(Q.length + (J.length + (jm.length + (j + 5) + 6) + 55)), al2, bs1, ids1, (Q.length + (J.length + (jm.length + (j' + 5) + 6) + 55)), ar2, dr, ir, rfl, rfl, ?l1, ⟨hbl0, hbl1, hbl2⟩, ?rA, ?l2, ⟨hbr0, hbr1, hbr2⟩, ?rB⟩, hnd2, hin2, ?junk, ?eq⟩
  case eq =>
    simp only [soloMachine, nB, optPtrBytes, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl
  case agree =>
    intro j hj
    simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at hj
    rw [List.getElem?_set_ne (Ne.symm hj.1), List.getElem?_set_ne (Ne.symm hj.2.2.1), hQ' j hj.2.1]
  case rA => exact (rep_facts (n := 55) hrp hU hin1 n1 (fun h => n7 kr h kr (.inl rfl) rfl) n3 n5 hlq hrq2 (fun a ha hb => n7 a ha a (.inr hb) rfl) _ _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ rfl).1
  case rB => exact (rep_facts (n := 55) hrp hU hin1 n1 (fun h => n7 kr h kr (.inl rfl) rfl) n3 n5 hlq hrq2 (fun a ha hb => n7 a ha a (.inr hb) rfl) _ _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ rfl).2.1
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
