import MiniRustStd.Vec.Push
import MiniRustStd.Iter.PushNewFinish
import MiniRustStd.Vec.Own

/-!
# The closure of `distinct`: `push` on a full buffer

The elements move into a new buffer; one that was never allocated is covered.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The closure's `acc.push(*x)` on a full buffer, one that was never allocated included, and its return. -/
theorem pushNew_grow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : PushNew.Names) (hb : PushNew.Body prog ns) (hp : PushNew.Ptrs fp ns)
    (A J : List Allocation) (eb ib : Bytes) (x : Int) (heb : eb.length = 8) (hib : ib.length = 8) (hx : I64 x) (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack)
    (cap : Nat) (q : Option (Nat × Int)) (D : Bytes) (hB : VecBuf 8 8 A cap q D) (gc : Nat) (hgc : growCap 8 cap (cap + 1) = gc) (hg : 8 * gc ≤ VEC_BYTES_MAX)
    (k r : Nat) (raddr x0 x1 x2 x3 a4 a5 : Int) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (hk : A.length = k) (hslot : RetSlot A r raddr 24 8)
    (hr : LocalAddr raddr 8 24) (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 24) (h3 : LocalAddr x3 8 8) (h4 : LocalAddr a4 8 8) (h5 : LocalAddr a5 1 1)
    (Q : Machine BasicMemory → Prop)
    (hQ : ∀ (R : List Allocation) (kn : Nat) (an : Int) (acc : List Access) (c : Nat), A.length ≤ kn → LocalAddr an 8 (8 * gc) → CallJunk A.length [kn] R →
      R[kn - A.length]? = some ⟨(D ++ (i64Bytes x ++ List.replicate (8 * gc - D.length - 8) (AbstractByte.Uninit : AbstractByte BasicProvenance))).toArray, an, 8, .Heap, true, ()⟩ →
      Q (soloMachine prog gp fp vp ((vecFree A 8 q D).set r
          ⟨(vecHdr gc (vecPtr 8 (some (kn, an))) (cap + 1)).toArray, raddr, 8, .Stack, true, ()⟩ ++ R) acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c)) :
    ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (A ++ pushNewLocals eb (vecHdr cap (vecPtr 8 q) cap) ib x false x0 x1 x2 x3 a4 a5 J) acc
        (pushNewFrame (PushNew.distinct__closure_0_ ns) k x0 x1 x2 x3 a4 a5 nb ub r raddr 4 4 :: cf :: callers) out c) := by
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  subst hk
  have hal8 : ElemAlign 8 := Or.inr (Or.inr (Or.inr rfl))
  have hbox : BoxAddr x2 (([] : Bytes).length + 24 + ([] : Bytes).length) := by simpa [BoxAddr, LocalAddr] using h2
  have hx' := I64.bounds hx
  have hBl := hB.lt_length
  have hBr := hB.ne_slot hslot
  have hle := hB.le
  have hDl := hB.length
  have hgn : cap + 1 ≤ gc := by have := le_growCap 8 cap (cap + 1); omega
  obtain ⟨A2, hA2⟩ : ∃ m, m = vecFree A 8 q D := ⟨_, rfl⟩
  have hA2l : A2.length = A.length := by rw [hA2, vecFree_length]
  have hslot2 : RetSlot A2 r raddr 24 8 := by
    have h := hslot
    unfold RetSlot at h ⊢
    rw [hA2, vecFree_get fun k a hq => hBr k a hq]; exact h
  obtain ⟨HN, hHN⟩ : ∃ m : Nat → Int → Bytes, ∀ kn an, vecHdr gc (ptrBytes kn an) (cap + 1) = m kn an := ⟨_, fun _ _ => rfl⟩
  have hHNl : ∀ kn an, (HN kn an).length = 24 := fun kn an => by rw [← hHN, vecHdr_length]; rfl
  have hHNv : ∀ (kn : Nat) (an : Int), 0 < an → an < U64_MOD → ∃ v, ∀ L, TypedAt L Entry.vecTy v (HN kn an) := fun kn an g0 g1 => by
    rw [← hHN]
    exact ⟨_, fun L => (vecHdr_typed (Entry.encode_ptr_bytes (k := kn) (a := an) (by omega) (by omega)) rfl (by omega) (by omega) (by omega) (by omega)).at L⟩
  obtain ⟨BN, hBN⟩ : ∃ m : Bytes, D ++ (i64Bytes x ++ List.replicate (8 * gc - D.length - 8) (AbstractByte.Uninit : AbstractByte BasicProvenance)) = m := ⟨_, rfl⟩
  simp only [vecPtr, vecPtrAt, vecAddr, ← hA2, hHN, hBN] at hQ
  obtain ⟨H0, hH0⟩ : ∃ m : Bytes, m = vecHdr cap (vecPtr 8 q) cap := ⟨_, rfl⟩
  have hH0l : H0.length = 24 := by rw [hH0, vecHdr_length, vecPtr_length]
  rw [← hH0]
  have hgI : (8 : Int) * (gc : Int) ≤ VEC_BYTES_MAX := by omega
  have HP := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 xv : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) g1 g2 g3 g4 g5 g6 (g7 : (A ++ L)[A.length + 2]? = some ⟨H0.toArray, x2, 8, .Stack, true, ()⟩) g8 =>
    vecPush_grow_summary o prog gp fp vp ns.VecPush (.Int ⟨.Signed, 8⟩) 8 8 h_VecPush p_VecPush rfl (by omega) (by omega) hal8 (.Int x) (i64Bytes x) rfl rfl
      (A ++ L) k r raddr x0 x1 xv acc cf callers nb ub c out (A.length + 2) x2 .Stack [] [] q cap D g1 g2 g3 g4 g5 g6 (TypedBeside.of_all fun M => TypedAt.int M (encodeInt_i64 hx) (by decide))
      (by rw [List.nil_append, List.append_nil, ← hH0]; exact g7) rfl hbox g8 (fun kb ab hq => by have := hBl kb ab hq; omega) (hB.append L) (by rw [hgc]; exact_mod_cast hgI)
  have hset : ∀ (L : List Allocation) y, (A2 ++ L).set (A.length + 2) y = A2 ++ L.set 2 y := fun L y => by
    rw [List.set_append_right _ _ (by omega), hA2l, Nat.add_sub_cancel_left]
  have hgt : ((8 : Nat) * (gc : Int)).toNat = 8 * gc := by omega
  simp only [vecFree_append hBl, ← hA2, hset, hgc, hgt, hHN, hBN, List.nil_append, List.append_nil, List.length_nil, Int.natCast_zero, Int.add_zero] at HP
  have HF := fun (kn : Nat) (an : Int) (v : Val BasicMemory) (hv : ∀ L, TypedAt L Entry.vecTy v (HN kn an)) (J : List Allocation) (acc : List Access) (c : Nat) =>
    pushNew_finish o prog gp fp vp ns hb0 hp0 5 3 (.inr ⟨rfl, rfl⟩) A2 J (HN kn an) eb ib x false (hHNl kn an) heb hib v hv
      A2.length r raddr x0 x1 x2 x3 a4 a5 acc cf callers nb ub c out rfl hslot2 hr h0 h1 h2 h3 h4 h5 Q
  clear hH0 hHN hA2 hset hB hBN hBl hBr hgc
  replace hQ : Unit → _ := fun _ => hQ
  try dsimp only [Entry.vecTy] at *
  (try dsimp only [PushNew.c0, PushNew.c1, PushNew.c2, PushNew.c3, PushNew.c4] at *)
  (try simp only [FnIn, FnAt, Map.get?] at *)
  simp only [pushNewLocals, pushNewFrame, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, boolBytes, Array.replicate, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.set_cons_succ, List.set_cons_zero, Bool.false_eq_true, ite_false] at HF
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil, boolBytes, Array.replicate, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_nil, List.set_cons_succ, List.set_cons_zero, Bool.false_eq_true, ite_false] at HP
  minirust_facts
  simp only [pushNewLocals, pushNewFrame, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, boolBytes, Array.replicate, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.set_cons_succ, List.set_cons_zero, Bool.false_eq_true, ite_false] at ⊢
  minirust_steps_to [VecPush.Vec_push]
  minirust_call_h HP entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  rw [← hA2l] at hkn
  minirust_split_new hcj hpost hkn
  subst hkn
  clear HP
  have hHl := hHNl
  simp only [soloMachine, ← hA2l, boolBytes, Array.replicate, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.set_cons_succ, List.set_cons_zero, Bool.false_eq_true, ite_false] at ⊢
  minirust_steps_to_block 5 3
  obtain ⟨v, hv⟩ := hHNv _ an (by omega) (by omega)
  refine HF _ an v hv _ _ _ ?_
  intro R acc c hR6 hRd
  rw [← hA2l] at hQ
  refine hQ () _ _ an _ _ (by omega) ⟨by omega, by omega, by omega⟩ ?_ ?_
  · minirust_junk_split
  · match R, hR6 with
    | [d0, d1, d2, d3, d4, d5], _ => minirust_lookup

end MiniRust.Library
