import MiniRustLean.Library.Iter.PushNewDefs

/-!
# The closure of `distinct` up to the branch behind `contains`

The item is read through the reference, and `contains` runs on the accumulator.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

theorem pushNew_scan (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : PushNew.Names) (hb : PushNew.Body prog ns) (hp : PushNew.Ptrs fp ns)
    (hcon : ContainsI64 o prog gp fp vp ns.slice_contains)
    (E : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (l : List Int) (x : Int) (q : Option (Nat × Int)) (cap : Nat) (D : Bytes)
    (hl : ∀ y ∈ l, I64 y) (hx : I64 x) (hB : VecBuf 8 8 E cap q D) (hn : l.length ≤ cap) (hD : D.take (8 * l.length) = l.flatMap i64Bytes)
    (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl sr : Bytes) (hS : E[ks]? = some ⟨(sl ++ (i64Bytes x ++ sr)).toArray, sa, als, kks, true, ()⟩)
    (hsa : LocalAddr sa 1 (sl.length + (8 + sr.length))) (hsm : (sa + sl.length) % 8 = 0) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind)
    (hE : E[ke]? = some ⟨#[], ae, ab, kd, true, ()⟩) (hae : LocalAddr ae 1 0)
    (hk : E.length = k) (hslot : RetSlot E r raddr 24 8) (hr : LocalAddr raddr 8 24) (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 24)
    (h3 : LocalAddr x3 8 8) (hker : ke ≠ r) (hksr : ks ≠ r)
    (Q : Machine BasicMemory → Prop)
    (hK : ∀ (a4 a5 : Int) (J : List Allocation) (acc : List Access) (c : Nat), LocalAddr a4 8 8 → LocalAddr a5 1 1 → (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) →
      ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (E ++ pushNewLocals (ptrBytes ke ae) (vecHdr cap (vecPtr 8 q) l.length) (ptrBytes ks (sa + sl.length)) x (l.contains x) x0 x1 x2 x3 a4 a5 J) acc
          (pushNewFrame (PushNew.distinct__closure_0_ ns) k x0 x1 x2 x3 a4 a5 nb ub r raddr (if l.contains x then 3 else 4) 4 :: cf :: callers) out c)) :
    Reaches o Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (E ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes ke ae).toArray, x1, 8, .Stack, true, ()⟩,
          ⟨(vecHdr cap (vecPtr 8 q) l.length).toArray, x2, 8, .Stack, true, ()⟩, ⟨(ptrBytes ks (sa + sl.length)).toArray, x3, 8, .Stack, true, ()⟩])
        acc (callFrame3 (PushNew.distinct__closure_0_ ns) 9 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  subst hk
  have hal8 : ElemAlign 8 := Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨hsa0, hsa1, hsa2⟩ := hsa
  have hksl : ks < E.length := (List.getElem?_eq_some_iff.mp hS).1
  have hkel : ke < E.length := (List.getElem?_eq_some_iff.mp hE).1
  have hx' := I64.bounds hx
  have hle := hB.le
  have hBr := hB.ne_slot hslot
  have hBl := hB.lt_length
  obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hcon
  (try simp only [FnIn, FnAt, Map.get?] at *)
  have hD0 : Unit → _ := fun _ => hD
  have hB0 : Unit → _ := fun _ => hB
  have hl0 : Unit → _ := fun _ => hl
  clear hD hl
  replace hC := fun (L : List Allocation) k r raddr x0 x1 x2 acc cf callers nb ub c out kX aX (g1 : (E ++ L).length = k) g2 g3 g4 g5 g6 g7 g8 g9 =>
    hC (E ++ L) l x q cap D kX aX (hl0 ()) hx ((hB0 ()).append L) hn (hD0 ()) g8 g9 k r raddr x0 x1 x2 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7
  have hV := fun (L : List Allocation) k r raddr x0 x1 acc cf callers nb ub c out kx ax (g1 : (E ++ L).length = k) g2 g3 g4 g5
      (g6 : (E ++ L)[kx]? = some ⟨(vecHdr cap (vecPtr 8 q) l.length).toArray, ax, 8, .Stack, true, ()⟩) (g7 : LocalAddr ax 8 24) (g8 : kx ≠ r) =>
    vecDeref_summary o prog gp fp vp ns.VecDeref (.Int ⟨.Signed, 8⟩) 8 8 h_VecDeref p_VecDeref rfl (by omega) rfl hal8 (E ++ L) k r raddr x0 x1 acc cf callers nb ub c out
      kx ax .Stack [] [] q cap l.length D g1 g2 g3 g4 g5 (by rw [List.nil_append, List.append_nil]; exact g6) rfl g7 g8 ((hB0 ()).append L) (by omega) (by omega)
  clear hB
  replace hK : Unit → _ := fun _ => hK
  rcases q with _ | ⟨kb, ab'⟩
  · obtain ⟨rfl, rfl⟩ := hB0 ()
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.length_nil, List.contains_nil, Int.natCast_zero, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes_align hal8, u64Bytes_zero, alignBytes, boolBytes, Bool.false_eq_true, ite_false] at hC hV ⊢
    dsimp only [sharedRefTy, sliceRefTy, List.length_nil] at *
    simp only [vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil] at hC hV
    simp only [Int.natCast_zero, Int.add_zero] at hV
    simp only [vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_facts
    simp only [callFrame3, soloMachine, Array.replicate, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [VecDeref.Vec_deref]
    minirust_call2 hV entering 2
    clear hV
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [MiniRust.fn2]
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to_block 4 4
    replace hK := hK ()
    simp only [pushNewLocals, pushNewFrame, soloMachine, Array.replicate, vecPtrAt, vecAddr, List.length_nil, List.contains_nil, Bool.false_eq_true, ite_false, ite_true, Int.natCast_zero, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hK
    refine hK _ _ (_ :: _ :: _ :: (_ ++ (_ :: _ :: _))) _ _ ?_ ?_ ?_
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩
    · minirust_junk_parts
  · obtain ⟨hcp, -, hBk, ⟨hab0, hab1, hab2⟩, hDl⟩ := hB0 ()
    have hkb := (List.getElem?_eq_some_iff.mp hBk).1
    have hkbr : r ≠ kb := hBr _ _ rfl
    clear hBr hBl
    rcases Nat.eq_zero_or_pos l.length with hz | hpos
    · obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hz
      simp only [List.length_nil, List.contains_nil, Int.natCast_zero, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes_align hal8, u64Bytes_zero, alignBytes, boolBytes, Bool.false_eq_true, ite_false] at hC hV ⊢
      dsimp only [sharedRefTy, sliceRefTy, List.length_nil] at *
      simp only [vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil] at hC hV
      simp only [Int.natCast_zero, Int.add_zero] at hV
      simp only [vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
      minirust_facts
      simp only [callFrame3, soloMachine, Array.replicate, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
      minirust_steps_to [VecDeref.Vec_deref]
      minirust_call2 hV entering 2
      clear hV
      simp only [soloMachine, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
      minirust_steps_to [MiniRust.fn2]
      minirust_call2 hC entering 3
      clear hC
      simp only [soloMachine, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
      minirust_steps_to_block 4 4
      replace hK := hK ()
      simp only [pushNewLocals, pushNewFrame, soloMachine, Array.replicate, vecPtrAt, vecAddr, List.length_nil, List.contains_nil, Bool.false_eq_true, ite_false, ite_true, Int.natCast_zero, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hK
      refine hK _ _ (_ :: _ :: _ :: (_ ++ (_ :: _ :: _))) _ _ ?_ ?_ ?_
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · minirust_junk_parts
    · skip
      generalize hln : l.length = n at *
      generalize hbv : l.contains x = bv at *
      dsimp only [sharedRefTy, sliceRefTy, List.length_nil] at *
      simp only [vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil] at hC hV
      simp only [Int.natCast_zero, Int.add_zero] at hV
      simp only [vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
      minirust_facts
      simp only [callFrame3, soloMachine, Array.replicate, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
      minirust_steps_to [VecDeref.Vec_deref]
      minirust_call2 hV entering 2
      clear hV
      simp only [soloMachine, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
      minirust_steps_to [MiniRust.fn2]
      minirust_call2 hC entering 3
      clear hC
      simp only [soloMachine, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
      rcases bv with _ | _
      · (try simp only [Bool.false_eq_true, ite_false] at ⊢)
        minirust_steps_to_block 4 4
        replace hK := hK ()
        simp only [pushNewLocals, pushNewFrame, soloMachine, Array.replicate, vecPtrAt, vecAddr, List.length_nil, List.contains_nil, Bool.false_eq_true, ite_false, ite_true, Int.natCast_zero, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hK
        refine hK _ _ (_ :: _ :: _ :: (_ ++ (_ :: _ :: _))) _ _ ?_ ?_ ?_
        · exact ⟨by omega, by omega, by omega⟩
        · exact ⟨by omega, by omega, by omega⟩
        · minirust_junk_parts
      · (try simp only [ite_true] at ⊢)
        minirust_steps_to_block 3 4
        replace hK := hK ()
        simp only [pushNewLocals, pushNewFrame, soloMachine, Array.replicate, vecPtrAt, vecAddr, List.length_nil, List.contains_nil, Bool.false_eq_true, ite_false, ite_true, Int.natCast_zero, vecHdr, vecPtr, ptrBytes, boolBytes, u64Bytes, i64Bytes, i64LE, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hK
        refine hK _ _ (_ :: _ :: _ :: (_ ++ (_ :: _ :: _))) _ _ ?_ ?_ ?_
        · exact ⟨by omega, by omega, by omega⟩
        · exact ⟨by omega, by omega, by omega⟩
        · minirust_junk_parts

end MiniRust.Library
