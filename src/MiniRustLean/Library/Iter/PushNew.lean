import MiniRustLean.Library.Iter.PushNewScan
import MiniRustLean.Library.Iter.PushNewSpare
import MiniRustLean.Library.Iter.PushNewGrow

/-!
# The closure of `distinct` as the closure of a fold

For `slice::Iter::fold` with a `Vec` as accumulator (`FoldClosureH`).
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The closure `|mut acc, x| { if !acc.contains(x) { acc.push(*x) } acc }`** on the item `&x`, `x` in the slice `sl ++ x ++ sr` of `pre`: from the elements `l` it makes
`l` if `x` is in `l`, else `l ++ [x]`. -/
theorem pushNew_closure (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : PushNew.Names) (hb : PushNew.Body prog ns) (hp : PushNew.Ptrs fp ns)
    (n : FnName) (hn : (∃ p, FnAt fp n p) ∧ FnIn prog n (PushNew.distinct__closure_0_ ns))
    (hcon : ContainsI64 o prog gp fp vp ns.slice_contains)
    (pre : List Allocation) (l : List Int) (x : Int) (hl : ∀ y ∈ l, I64 y) (hx : I64 x) (hsz : 16 * (l.length + 1) + 32 ≤ VEC_BYTES_MAX)
    (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl sr : Bytes) (hS : pre[ks]? = some ⟨(sl ++ (i64Bytes x ++ sr)).toArray, sa, als, kks, true, ()⟩)
    (hsa : LocalAddr sa 1 (sl.length + (8 + sr.length))) (hsm : (sa + sl.length) % 8 = 0) :
    FoldClosureH o prog gp fp vp n 0 1 ⟨Entry.vecTy, 24, 8⟩ ⟨sharedRefTy 8 8, 8, 8⟩ [] (ptrBytes ks (sa + sl.length)) pre (vecOwnB l)
      (vecOwnB (if l.contains x then l else l ++ [x])) := by
  refine ⟨hn.1, _, _, _, _, rfl, hn.2, ?_⟩
  intro E a ids k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ke ae ab kd hk htk hO hids hrp hrn hslot hr h0 h1 h2 h3 hke hker hken hE haem hae
  obtain ⟨q, cap, D, rfl, hB, hln, hD, hcap, rfl⟩ := hO
  subst hk
  have hkp : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have hSE : E[ks]? = some ⟨(sl ++ (i64Bytes x ++ sr)).toArray, sa, als, kks, true, ()⟩ := by
    rw [← hS, ← htk, List.getElem?_take_of_lt hkp]
  have hrl : r < E.length := (hslot.elim).choose_spec.2.1
  have hidl : ∀ i ∈ (q.map Prod.fst).toList, i < E.length := fun i hi => (hids i hi).2
  refine pushNew_scan o prog gp fp vp ns hb hp hcon E E.length r raddr x0 x1 x2 x3 acc cf callers nb ub c out l x q cap D hl hx hB hln hD ks sa als kks sl sr hSE hsa hsm
    ke ae ab kd hE hae rfl hslot hr h0 h1 h2 h3 hker (by omega) _ ?_
  intro a4 a5 J acc c h4 h5 hJ
  have hret : ∀ (A R : List Allocation) (H : Bytes), A.length = E.length → (A.set r ⟨H.toArray, raddr, 8, .Stack, true, ()⟩ ++ R)[r]? = some ⟨H.toArray, raddr, 8, .Stack, true, ()⟩ :=
    fun A R H hA => by rw [List.getElem?_append_left (by rw [List.length_set]; omega), List.getElem?_set_self (by omega)]
  by_cases hf : l.contains x = true
  · rw [ite_eq_left hf, ite_eq_left hf]
    obtain ⟨v, hv⟩ := vecOwn.typed (sz := 8) (al := 8) (by omega) (by simp [ElemAlign]) (vecOwnB.own (l := l) ⟨q, cap, D, rfl, hB, hln, hD, hcap, rfl⟩)
    refine pushNew_finish o prog gp fp vp ns hb hp 3 4 (.inl ⟨rfl, rfl⟩) E J _ (ptrBytes ke ae) (ptrBytes ks (sa + sl.length)) x _ (by rw [vecHdr_length, vecPtr_length]) rfl rfl v hv
      E.length r raddr x0 x1 x2 x3 a4 a5 acc cf callers nb ub c out rfl hslot hr h0 h1 h2 h3 h4 h5 _ ?_
    intro R acc c hR6 hR
    have hRJ : ∀ a ∈ R ++ J, a.live = false ∧ a.kind = .Stack := fun a ha => (List.mem_append.mp ha).elim (hR a) (hJ a)
    refine ⟨_, _, _, acc, c, HeapStep.of_dead (ids := (q.map Prod.fst).toList) (by simp) (fun i h1 _ => List.getElem?_set_ne (Ne.symm h1)) hidl hRJ,
      ⟨q, cap, D, rfl, ?_, hln, hD, hcap, rfl⟩, by rw [vecHdr_length, vecPtr_length], hrn, hret E _ _ rfl, rfl⟩
    refine hB.frame fun kb ab hq => ?_
    have hkb : kb ∈ (q.map Prod.fst).toList := by subst hq; simp
    rw [List.getElem?_append_left (by rw [List.length_set]; exact hidl _ hkb), List.getElem?_set_ne (fun h => hrn (by rw [h]; exact hkb))]
  · rw [ite_eq_right hf, ite_eq_right hf]
    have hf' : l.contains x = false := by simpa using hf
    rw [hf']
    have hxl : (i64Bytes x).length = 8 := i64Bytes_length x
    have hDl := hB.length
    have hfm : (l ++ [x]).flatMap i64Bytes = l.flatMap i64Bytes ++ i64Bytes x := by simp
    have hll : (l ++ [x]).length = l.length + 1 := by simp
    by_cases hcl : l.length < cap
    · rcases q with _ | ⟨kb, ab⟩
      · have := hB.1; omega
      have hkb : kb < E.length := hidl kb (by simp)
      have hkr : kb ≠ r := fun h => hrn (by simp [h])
      refine pushNew_spare o prog gp fp vp ns hb hp E J (ptrBytes ke ae) (ptrBytes ks (sa + sl.length)) x rfl rfl hx hJ l.length cap kb ab D hB hcl
        E.length r raddr x0 x1 x2 x3 a4 a5 acc cf callers nb ub c out rfl hslot hr h0 h1 h2 h3 h4 h5 _ ?_
      intro R acc c hR
      have hD2 : (D.take (8 * l.length) ++ (i64Bytes x ++ D.drop (8 * l.length + 8))).length = D.length := by
        simp only [List.length_append, List.length_take, List.length_drop, hxl]; omega
      refine ⟨_, _, _, acc, c, HeapStep.of_dead (ids := [kb]) (by simp) (fun i h1 h2 => ?_) hidl hR,
        ⟨some (kb, ab), cap, D.take (8 * l.length) ++ (i64Bytes x ++ D.drop (8 * l.length + 8)), by rw [hll]; push_cast; rfl, ⟨hB.1, hB.2.1, ?_, ?_, ?_⟩, by omega, ?_, by omega, rfl⟩, by rw [vecHdr_length, vecPtr_length], by simpa using Ne.symm hkr,
        hret (E.set kb _) _ _ (by simp), rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (fun h => h2 (by simp [h]))]
      · rw [List.getElem?_append_left (by simpa using hkb), List.getElem?_set_ne (Ne.symm hkr), List.getElem?_set_self hkb]
      · rw [hD2]; exact hB.2.2.2.1
      · rw [hD2]; exact hDl
      · rw [hll, hfm, hD, ← List.append_assoc]
        refine List.take_left' ?_
        rw [List.length_append, ← hD, List.length_take, hxl]; omega
    · obtain rfl : cap = l.length := by omega
      obtain ⟨gc, hgc⟩ : ∃ gc : Nat, growCap 8 l.length (l.length + 1) = gc := ⟨(growCap 8 l.length (l.length + 1)).toNat, by unfold growCap minCap; simp⟩
      have hg1 : l.length + 1 ≤ gc ∧ gc ≤ 2 * (l.length + 1) + 4 := by unfold growCap minCap at hgc; simp at hgc; omega
      have hDa : D = l.flatMap i64Bytes := by rw [← hD, List.take_of_length_le (by omega)]
      refine pushNew_grow o prog gp fp vp ns hb hp E J (ptrBytes ke ae) (ptrBytes ks (sa + sl.length)) x rfl rfl hx hJ l.length q D hB gc hgc (by omega)
        E.length r raddr x0 x1 x2 x3 a4 a5 acc cf callers nb ub c out rfl hslot hr h0 h1 h2 h3 h4 h5 _ ?_
      intro R kn an acc c hkn han hRj hRn
      have hDn : (D ++ (i64Bytes x ++ List.replicate (8 * gc - D.length - 8) (AbstractByte.Uninit : AbstractByte BasicProvenance))).length = 8 * gc := by
        simp only [List.length_append, List.length_replicate, hxl]; omega
      have hvl : (vecFree E 8 q D).length = E.length := vecFree_length ..
      refine ⟨_, _, _, acc, c, HeapStep.of_new (ids := (q.map Prod.fst).toList) (kn := kn) (by simp) (fun i h1 h2 => ?_) (fun i hi a ha => ?_) hidl hkn hRj,
        ⟨some (kn, an), gc, D ++ (i64Bytes x ++ List.replicate (8 * gc - D.length - 8) (AbstractByte.Uninit : AbstractByte BasicProvenance)), by rw [hll]; push_cast; rfl, ⟨by omega, by omega, ?_, ?_, hDn⟩, by omega, ?_, by omega, rfl⟩, by rw [vecHdr_length, vecPtr_length],
        by simp only [Option.map_some, Option.toList_some, List.mem_singleton]; omega, hret (vecFree E 8 q D) _ _ hvl, rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm h1), vecFree_get fun k a hq h => h2 (by subst hq; simp [h])]
      · rcases q with _ | ⟨kb, ab⟩
        · simp at hi
        · obtain rfl : i = kb := by simpa using hi
          rw [List.getElem?_set_ne (fun h => hrn (by simp [h])), vecFree, List.getElem?_set_self (hidl i (by simp))] at ha
          cases ha; rfl
      · rw [List.getElem?_append_right (by rw [List.length_set, hvl]; exact hkn), List.length_set, hvl]; exact hRn
      · rw [hDn]; exact_mod_cast han
      · rw [hll, hfm, hDa, ← List.append_assoc]
        refine List.take_left' ?_
        rw [List.length_append, hxl, ← hDa]; omega

end MiniRust.Library
