import MiniRustStd.Concat.Loop
import MiniRustStd.Concat.Tail

/-!
# `concat`: from the head of the loop to the return

`sliceConcat_loop` and `sliceConcat_tail` together.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`concat` from the head of its loop**: the `Vec` with its empty buffer (capacity `N`, the number of all elements) is filled and returned. -/
theorem sliceConcat_rest (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceConcat.Names) (pt ptT : Ty) (es sz al : Nat)
    (hb : SliceConcat.Body prog ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) (hp : SliceConcat.Ptrs fp ns)
    (hpt : pt.layout T = .Sized es 8) (hes : 0 < es) (hesa : es % 8 = 0) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (pre L : List Allocation) (r : Nat) (raddr : Int) (hslot : RetSlot pre r raddr 24 8) (hr : LocalAddr raddr 8 24)
    (k0 k1 k13 k18 k19 k2 k7 k9 k10 k12 : Nat) (x0 x1 x13 x18 x19 x2 x7 x9 x10 x12 : Int) (d1 d18 d2 d10 : Array (AbstractByte BasicProvenance)) (p : Option (Nat × Int)) (N n : Nat)
    (ks0 : Nat) (a0 : Int) (hq : SliceRef es 8 pre n (some (ks0, a0))) (m : Nat → Nat) (s : Nat → Bytes) (q : Nat → Option (Nat × Int)) (d : Bytes)
    (ho : pre.length ≤ k0 ∧ k0 < k1 ∧ k1 < k13 ∧ k13 < k18 ∧ k18 < k19 ∧ k19 < k2 ∧ k2 < k7 ∧ k7 < k9 ∧ k9 < k10 ∧ k10 < k12)
    (e0 : (pre ++ L)[k0]? = some ⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩) (h0' : LocalAddr x0 8 24)
    (e1 : (pre ++ L)[k1]? = some ⟨d1, x1, 8, .Stack, true, ()⟩) (h1 : LocalAddr x1 8 16) (hd1 : d1.size = 16)
    (e13 : (pre ++ L)[k13]? = some ⟨#[], x13, 1, .Stack, true, ()⟩) (h13 : LocalAddr x13 1 0)
    (e18 : (pre ++ L)[k18]? = some ⟨d18, x18, 8, .Stack, true, ()⟩) (h18 : LocalAddr x18 8 8) (hd18 : d18.size = 8)
    (e19 : (pre ++ L)[k19]? = some ⟨#[], x19, 1, .Stack, true, ()⟩) (h19 : LocalAddr x19 1 0)
    (e2 : (pre ++ L)[k2]? = some ⟨d2, x2, 8, .Stack, true, ()⟩) (h2 : LocalAddr x2 8 8) (hd2 : d2.size = 8)
    (e7 : (pre ++ L)[k7]? = some ⟨(vecHdr N (vecPtr al p) (0 : Nat)).toArray, x7, 8, .Stack, true, ()⟩) (h7 : LocalAddr x7 8 24)
    (e9 : (pre ++ L)[k9]? = some ⟨#[], x9, 1, .Stack, true, ()⟩) (h9 : LocalAddr x9 1 0)
    (e10 : (pre ++ L)[k10]? = some ⟨d10, x10, 8, .Stack, true, ()⟩) (h10 : LocalAddr x10 8 16) (hd10 : d10.size = 16)
    (e12 : (pre ++ L)[k12]? = some ⟨(ptrBytes ks0 (a0 + es * (0 : Nat)) ++ ptrBytes ks0 (a0 + es * n)).toArray, x12, 8, .Stack, true, ()⟩) (h12 : LocalAddr x12 8 16)
    (hcl : ∀ (j : Nat) (a : Allocation), L[j]? = some a → (a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ ∃ ab, p = some (pre.length + j, ab)) ∨ pre.length + j = k0 ∨ pre.length + j = k1 ∨ pre.length + j = k13 ∨ pre.length + j = k18 ∨ pre.length + j = k19 ∨ pre.length + j = k2 ∨ pre.length + j = k7 ∨ pre.length + j = k9 ∨ pre.length + j = k10 ∨ pre.length + j = k12)
    (hbf : ∀ kb ab, p = some (kb, ab) → pre.length ≤ kb ∧ (pre ++ L)[kb]? = some ⟨d.toArray, ab, al, .Heap, true, ()⟩ ∧ 0 < ab ∧ ab < 18446744073709551616 ∧ kb ≠ k0 ∧ kb ≠ k1 ∧ kb ≠ k13 ∧ kb ≠ k18 ∧ kb ≠ k19 ∧ kb ≠ k2 ∧ kb ≠ k7 ∧ kb ≠ k9 ∧ kb ≠ k10 ∧ kb ≠ k12)
    (hdl : d.length = sz * N) (hN : N = concatLen m n) (hN1 : (N : Int) < 18446744073709551616)
    (hs : ∀ i, i < n → SliceBytes sz al pre (m i) (s i) (q i))
    (hbor : ∀ i, i < n → Fn1To o prog gp fp vp ns.__i64__borrow ⟨sharedRefTy es 8, 8, 8⟩ (sliceRefV sz al) (ptrBytes ks0 (a0 + es * i)) pre (vecPtr al (q i) ++ (u64Bytes (m i)).toList) pre)
    (hext : ∀ (L0 : List Allocation) (len j : Nat) (d s : Bytes) (q : Option (Nat × Int)), k7 < (pre ++ L0).length → (∀ kb ab, p = some (kb, ab) → kb < (pre ++ L0).length) →
      d.length = sz * N → len + j ≤ N → SliceBytes sz al pre j s q →
      Fn2To o prog gp fp vp ns.Vec_extend_from_slice ⟨mutRefTy 24 8, 8, 8⟩ (sliceRefV sz al) unitV (ptrBytes k7 x7) (vecPtr al q ++ (u64Bytes j).toList)
        (vecMem al N k7 x7 p (pre ++ L0) len d) [] (vecMem al N k7 x7 p (pre ++ L0) (len + j) (d.take (sz * len) ++ (s ++ d.drop (sz * len + sz * j)))))
    (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) :
    Reaches o (CallExitH prog gp fp vp pre r raddr 8 (vecHdr N (vecPtr al p) N).toArray (p.toList.map Prod.fst)
        (fun allocs => ∀ kb ab, p = some (kb, ab) → allocs[kb]? = some ⟨(concatBytes s n).toArray, ab, al, .Heap, true, ()⟩) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (pre ++ L) acc (concatFrame (SliceConcat.___i64___concat ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) ⟨x0, some (⟨k0⟩, ())⟩ ⟨x1, some (⟨k1⟩, ())⟩ ⟨x13, some (⟨k13⟩, ())⟩ ⟨x19, some (⟨k19⟩, ())⟩ ⟨x2, some (⟨k2⟩, ())⟩ ⟨x9, some (⟨k9⟩, ())⟩ ⟨x10, some (⟨k10⟩, ())⟩ k7 k12 k18 x7 x12 x18 (.BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩) 6 0 :: cf :: callers) out c) := by
  have ho' := ho
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := ho'
  have lt : ∀ (k : Nat) (x : Allocation), (pre ++ L)[k]? = some x → k < pre.length + L.length := fun k x h => by
    have := (List.getElem?_eq_some_iff.mp h).1; rwa [List.length_append] at this
  have l12 := lt _ _ e12
  have gb : ∀ kb ab, p = some (kb, ab) → kb < (pre ++ L).length ∧ kb ≠ k7 ∧ kb ≠ k12 ∧ kb ≠ k18 := fun kb ab h => by
    obtain ⟨-, g1, -, -, -, -, -, g18, -, -, g7, -, -, g12⟩ := hbf kb ab h
    exact ⟨(List.getElem?_eq_some_iff.mp g1).1, g7, g12, g18⟩
  have hsl : ∀ i, i < n → (s i).length = sz * m i := fun i hi => (hs i hi).length
  have hfl : ∀ i, i ≤ n → (concatFill sz m s d i).length = sz * N := fun i hi => by
    rw [concatFill_length hsl hi (by rw [hdl, hN]), hdl]
  have h0 := concatMem_self (es := es) (ks0 := ks0) (a0 := a0) (n := n) (al := al) (N := N) (p := p) (i := 0) (len := 0) (d := d) (d18 := d18) e7 e12 e18 (fun kb ab h => (hbf kb ab h).2.1)
  refine Reaches.of_depth (d := (cf :: callers).length + 1) (by simp [Entry.depth, soloMachine]) ?_
  have key := sliceConcat_loop o prog gp fp vp ns pt ptT es sz al hb hp hpt hes hesa hsz hsz2 hal pre L k7 k12 k18 x7 x12 x18 h7 h12 h18
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) p
    (fun kb ab h => ⟨(hbf kb ab h).1, by have := (gb kb ab h).1; rwa [List.length_append] at this, (gb kb ab h).2⟩) N n ks0 a0 hq m s q d (fun i hi => (hs i hi).ref) hbor
    (fun i hi A ⟨L1, hA⟩ hk hb => by
      subst hA
      exact hext L1 (concatLen m i) (m i) (concatFill sz m s d i) (s i) (q i) hk hb (hfl i (Nat.le_of_lt hi)) (by rw [hN]; exact concatLen_mono m (show i + 1 ≤ n from hi)) (hs i hi))
    ⟨x0, some (⟨k0⟩, ())⟩ ⟨x1, some (⟨k1⟩, ())⟩ ⟨x13, some (⟨k13⟩, ())⟩ ⟨x19, some (⟨k19⟩, ())⟩ ⟨x2, some (⟨k2⟩, ())⟩ ⟨x9, some (⟨k9⟩, ())⟩ ⟨x10, some (⟨k10⟩, ())⟩ (.BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩) (cf :: callers) out
    (R := fun mm => ReachesF o ((cf :: callers).length + 1) (CallExitH prog gp fp vp pre r raddr 8 (vecHdr N (vecPtr al p) N).toArray (p.toList.map Prod.fst)
        (fun allocs => ∀ kb ab, p = some (kb, ab) → allocs[kb]? = some ⟨(concatBytes s n).toArray, ab, al, .Heap, true, ()⟩) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) mm)
    ?_ n 0 [] d18 acc c (Nat.zero_add n) hd18 (fun _ h => absurd h List.not_mem_nil)
  · have h := ReachesF.bind key (fun _ h => h)
    simp only [concatLen, concatFill, List.append_nil] at h
    rw [h0] at h
    exact h
  · intro J d18' acc' c' hJ hd18'
    obtain ⟨M, hM⟩ : ∃ M, M = concatMem es ks0 a0 n al N k7 k12 k18 x7 x12 x18 p (pre ++ L) n (concatLen m n) (concatFill sz m s d n) d18' := ⟨_, rfl⟩
    have hMl : M.length = pre.length + L.length := by rw [hM, concatMem_length, List.length_append]
    obtain ⟨L1, hL1⟩ : ∃ L1, M = pre ++ L1 := by
      rw [hM]; exact concatMem_prefix (by omega) (by omega) (by omega) (fun kb ab h => (hbf kb ab h).1)
    -- a local that the loop does not change
    have same : ∀ (k : Nat) (x : Allocation), (pre ++ L)[k]? = some x → k ≠ k7 → k ≠ k12 → k ≠ k18 → (∀ kb ab, p = some (kb, ab) → k ≠ kb) → (pre ++ (L1 ++ J))[k]? = some x := by
      intro k x h g7 g12 g18 gb'
      have hl := lt _ _ h
      rw [← List.append_assoc, ← hL1, List.getElem?_append_left (by omega), hM, concatMem_ne g7 g12 g18 gb', h]
    have inM : ∀ (k : Nat) (x : Allocation), M[k]? = some x → (pre ++ (L1 ++ J))[k]? = some x := by
      intro k x h
      rw [← List.append_assoc, ← hL1]
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h
    have nb0 : ∀ kb ab, p = some (kb, ab) → kb ≠ k0 ∧ kb ≠ k1 ∧ kb ≠ k13 ∧ kb ≠ k18 ∧ kb ≠ k19 ∧ kb ≠ k2 ∧ kb ≠ k7 ∧ kb ≠ k9 ∧ kb ≠ k10 ∧ kb ≠ k12 := fun kb ab h => (hbf kb ab h).2.2.2.2
    rw [← hM, hL1, List.append_assoc]
    have t := sliceConcat_tail o prog gp fp vp ns pt ptT es sz al hb hp hpt hes hesa hsz hsz2 hal pre (L1 ++ J) r raddr hslot hr k0 k1 k13 k18 k19 k2 k7 k9 k10 k12 x0 x1 x13 x18 x19 x2 x7 x9 x10 x12 d1 d18' d2 d10
      (ptrBytes ks0 (a0 + es * n) ++ ptrBytes ks0 (a0 + es * n)).toArray p N (concatLen m n) ho
      (same _ _ e0 (by omega) (by omega) (by omega) (fun kb ab h => by have := nb0 kb ab h; omega)) h0' (same _ _ e1 (by omega) (by omega) (by omega) (fun kb ab h => by have := nb0 kb ab h; omega)) h1 hd1
      (same _ _ e13 (by omega) (by omega) (by omega) (fun kb ab h => by have := nb0 kb ab h; omega)) h13
      (inM _ _ (by rw [hM]; exact concatMem_get18 (by rw [List.length_append]; omega) (by omega) gb)) h18 hd18'
      (same _ _ e19 (by omega) (by omega) (by omega) (fun kb ab h => by have := nb0 kb ab h; omega)) h19
      (same _ _ e2 (by omega) (by omega) (by omega) (fun kb ab h => by have := nb0 kb ab h; omega)) h2 hd2
      (inM _ _ (by rw [hM]; exact concatMem_get7 (by rw [List.length_append]; omega))) h7
      (same _ _ e9 (by omega) (by omega) (by omega) (fun kb ab h => by have := nb0 kb ab h; omega)) h9
      (same _ _ e10 (by omega) (by omega) (by omega) (fun kb ab h => by have := nb0 kb ab h; omega)) h10 hd10
      (inM _ _ (by rw [hM]; exact concatMem_get12 (by rw [List.length_append]; omega) (by omega) (by omega) gb)) h12 (by simp [ptrBytes_length])
      (fun kb ab h => ⟨(hbf kb ab h).2.2.1, (hbf kb ab h).2.2.2.1⟩)
      (by
        intro j a h
        rcases Nat.lt_or_ge j L1.length with hj | hj
        · rw [List.getElem?_append_left hj] at h
          have hM1 : M[pre.length + j]? = some a := by rw [hL1, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h
          by_cases c7 : pre.length + j = k7
          · omega
          by_cases c12 : pre.length + j = k12
          · omega
          by_cases c18 : pre.length + j = k18
          · omega
          by_cases cb : ∃ kb ab, p = some (kb, ab) ∧ pre.length + j = kb
          · obtain ⟨kb, ab, hpb, rfl⟩ := cb
            rw [hM, concatMem_getb hpb gb] at hM1
            exact .inr (.inl ⟨by rw [← Option.some.inj hM1], ab, hpb⟩)
          · rw [hM, concatMem_ne c7 c12 c18 (fun kb ab h e => cb ⟨kb, ab, h, e⟩), List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hM1
            exact hcl j a hM1
        · rw [List.getElem?_append_right hj] at h
          exact .inl (hJ a (List.mem_of_getElem? h)))
      hN1 (by rw [← hN]; exact hN1) acc' cf callers nb ub c' out
      (Q := CallExitH prog gp fp vp pre r raddr 8 (vecHdr N (vecPtr al p) N).toArray (p.toList.map Prod.fst)
        (fun allocs => ∀ kb ab, p = some (kb, ab) → allocs[kb]? = some ⟨(concatBytes s n).toArray, ab, al, .Heap, true, ()⟩) cf callers nb out)
      (by
        rintro M' acc2 c2 ⟨L', rfl, hj, hk⟩
        refine ⟨L', acc2, c2, ?_, ?_, by rw [hN]⟩
        · intro j a h
          rcases hj j a h with h | ⟨h, ab, hpb⟩
          · exact .inl h
          · exact .inr ⟨h, by rw [hpb]; simp⟩
        · intro kb ab hpb
          have hge := (hbf kb ab hpb).1
          have hne := nb0 kb ab hpb
          have e := hk kb (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega) hge
          rw [List.getElem?_append_right (by rw [List.length_set]; exact hge), List.length_set, e]
          have e2 := inM kb _ (by rw [hM]; exact concatMem_getb hpb gb)
          rw [List.getElem?_append_right hge] at e2
          rw [e2, concatFill_full hsl (by rw [hdl, hN])])
    have hd : Entry.depth (soloMachine prog gp fp vp (pre ++ (L1 ++ J)) acc'
        (concatFrame (SliceConcat.___i64___concat ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) ⟨x0, some (⟨k0⟩, ())⟩ ⟨x1, some (⟨k1⟩, ())⟩ ⟨x13, some (⟨k13⟩, ())⟩ ⟨x19, some (⟨k19⟩, ())⟩ ⟨x2, some (⟨k2⟩, ())⟩ ⟨x9, some (⟨k9⟩, ())⟩ ⟨x10, some (⟨k10⟩, ())⟩ k7 k12 k18 x7 x12 x18 (.BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩) 10 4 :: cf :: callers) out c') =
        (cf :: callers).length + 1 := by simp [Entry.depth, soloMachine]
    unfold Reaches at t
    rw [hd] at t
    exact t

end MiniRust.Library
