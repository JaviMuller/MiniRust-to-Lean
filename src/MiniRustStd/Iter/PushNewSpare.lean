import MiniRustStd.Vec.Push
import MiniRustStd.Iter.PushNewFinish
import MiniRustStd.Vec.Own

/-!
# The closure of `distinct`: `push` with spare capacity

The element is written into the buffer that the accumulator has.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The closure's `acc.push(*x)` with spare capacity, and its return. -/
theorem pushNew_spare (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : PushNew.Names) (hb : PushNew.Body prog ns) (hp : PushNew.Ptrs fp ns)
    (A J : List Allocation) (eb ib : Bytes) (x : Int) (heb : eb.length = 8) (hib : ib.length = 8) (hx : I64 x) (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack)
    (n cap kb : Nat) (ab : Int) (D : Bytes) (hB : VecBuf 8 8 A cap (some (kb, ab)) D) (hn : n < cap)
    (k r : Nat) (raddr x0 x1 x2 x3 a4 a5 : Int) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (hk : A.length = k) (hslot : RetSlot A r raddr 24 8)
    (hr : LocalAddr raddr 8 24) (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 24) (h3 : LocalAddr x3 8 8) (h4 : LocalAddr a4 8 8) (h5 : LocalAddr a5 1 1)
    (Q : Machine BasicMemory → Prop)
    (hQ : ∀ (R : List Allocation) (acc : List Access) (c : Nat), (∀ a ∈ R, a.live = false ∧ a.kind = .Stack) →
      Q (soloMachine prog gp fp vp ((A.set kb ⟨(D.take (8 * n) ++ (i64Bytes x ++ D.drop (8 * n + 8))).toArray, ab, 8, .Heap, true, ()⟩).set r
          ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1)).toArray, raddr, 8, .Stack, true, ()⟩ ++ R) acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c)) :
    ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (A ++ pushNewLocals eb (vecHdr cap (vecPtr 8 (some (kb, ab))) n) ib x false x0 x1 x2 x3 a4 a5 J) acc
        (pushNewFrame (PushNew.distinct__closure_0_ ns) k x0 x1 x2 x3 a4 a5 nb ub r raddr 4 4 :: cf :: callers) out c) := by
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  subst hk
  have hal8 : ElemAlign 8 := Or.inr (Or.inr (Or.inr rfl))
  have hbox : BoxAddr x2 (([] : Bytes).length + 24 + ([] : Bytes).length) := by simpa [BoxAddr, LocalAddr] using h2
  have hx' := I64.bounds hx
  have hkb : kb < A.length := hB.lt_length _ _ rfl
  have hbr : r ≠ kb := hB.ne_slot hslot _ _ rfl
  obtain ⟨-, hc8, -, ⟨hab0, hab1, hab2⟩, hDl⟩ := id hB
  have hcn : cap < U64_MOD ∧ n + 1 < U64_MOD := by omega
  obtain ⟨A2, hA2⟩ : ∃ m, m = A.set kb ⟨(D.take (8 * n) ++ (i64Bytes x ++ D.drop (8 * n + 8))).toArray, ab, 8, .Heap, true, ()⟩ := ⟨_, rfl⟩
  have hA2l : A2.length = A.length := by rw [hA2, List.length_set]
  have hslot2 : RetSlot A2 r raddr 24 8 := by
    have h := hslot
    unfold RetSlot at h ⊢
    rw [hA2, List.getElem?_set_ne hbr.symm]; exact h
  obtain ⟨H1, hH1⟩ : ∃ m : Bytes, m = vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) := ⟨_, rfl⟩
  have hH1l : H1.length = 24 := by rw [hH1, vecHdr_length, vecPtr_length]
  obtain ⟨v1, hH1v⟩ : ∃ v, ∀ L, TypedAt L Entry.vecTy v H1 := by
    rw [hH1]
    exact ⟨_, fun L => (vecHdr_typed (Entry.encode_ptr_bytes (k := kb) (a := ab) (by omega) (by omega)) rfl (by omega) (by omega) (by omega) (by omega)).at L⟩
  rw [← hA2, ← hH1] at hQ
  obtain ⟨H0, hH0⟩ : ∃ m : Bytes, m = vecHdr cap (vecPtr 8 (some (kb, ab))) n := ⟨_, rfl⟩
  have hH0l : H0.length = 24 := by rw [hH0, vecHdr_length, vecPtr_length]
  rw [← hH0]
  have HP := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 xv : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) g1 g2 g3 g4 g5 g6 (g7 : (A ++ L)[A.length + 2]? = some ⟨H0.toArray, x2, 8, .Stack, true, ()⟩) g8 =>
    vecPush_summary o prog gp fp vp ns.VecPush (.Int ⟨.Signed, 8⟩) 8 8 h_VecPush p_VecPush rfl (by omega) (by omega) hal8 (.Int x) (i64Bytes x) rfl rfl
      (A ++ L) k r raddr x0 x1 xv acc cf callers nb ub c out (A.length + 2) x2 .Stack [] [] kb ab cap n D g1 g2 g3 g4 g5 g6 (TypedAt.int _ (encodeInt_i64 hx) (by decide))
      (by rw [List.nil_append, List.append_nil, ← hH0]; exact g7) rfl hbox g8 (by omega) (hB.append L) hn
  have hset : ∀ (L : List Allocation) y, (A2 ++ L).set (A.length + 2) y = A2 ++ L.set 2 y := fun L y => by
    rw [List.set_append_right _ _ (by omega), hA2l, Nat.add_sub_cancel_left]
  simp only [List.set_append_left _ _ hkb, ← hA2, hset, List.nil_append, List.append_nil, List.length_nil, Int.natCast_zero, Int.add_zero, ← hH1] at HP
  have HF := fun (J : List Allocation) (acc : List Access) (c : Nat) => pushNew_finish o prog gp fp vp ns hb0 hp0 5 3 (.inr ⟨rfl, rfl⟩) A2 J (H1) eb ib x false hH1l heb hib _ hH1v
    A2.length r raddr x0 x1 x2 x3 a4 a5 acc cf callers nb ub c out rfl hslot2 hr h0 h1 h2 h3 h4 h5 Q
  clear hH0 hH1 hA2 hset hB
  replace hQ : Unit → _ := fun _ => hQ
  try dsimp only [Entry.vecTy] at *
  (try dsimp only [PushNew.c0, PushNew.c1, PushNew.c2, PushNew.c3, PushNew.c4] at *)
  (try simp only [FnIn, FnAt, Map.get?] at *)
  simp only [pushNewLocals, pushNewFrame, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, boolBytes, Array.replicate, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.set_cons_succ, List.set_cons_zero, Bool.false_eq_true, ite_false] at HF
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil, boolBytes, Array.replicate, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_nil, List.set_cons_succ, List.set_cons_zero, Bool.false_eq_true, ite_false] at HP
  minirust_facts
  simp only [pushNewLocals, pushNewFrame, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, boolBytes, Array.replicate, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.set_cons_succ, List.set_cons_zero, Bool.false_eq_true, ite_false] at ⊢
  minirust_steps_to [VecPush.Vec_push]
  minirust_call2 HP entering 3
  clear HP
  simp only [soloMachine, ← hA2l, boolBytes, Array.replicate, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.set_cons_succ, List.set_cons_zero, Bool.false_eq_true, ite_false] at ⊢
  minirust_steps_to_block 5 3
  refine HF _ _ _ ?_
  intro R acc c hR6 hRd
  refine hQ () _ _ _ ?_
  minirust_junk_parts

end MiniRust.Library
