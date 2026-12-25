import MiniRustLean.Library.Iter.MapSliceNext
import MiniRustLean.Library.Iter.MaxByValCall
import MiniRustLean.Library.Iter.SliceFoldVal
import MiniRustLean.Library.Iter.MapFoldVal
import MiniRustLean.Library.Iter.SliceMaxRow
import MiniRustLean.Library.Iter.SumCall
import MiniRustLean.Library.Iter.CollectSlice
import MiniRustLean.Proof.RefClone
/-!
# `s.iter().map(f).max()` for a slice of `i64`s with elements

`reduce` takes the first element with `next` and calls `fold` on the others.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `max` of a `Map` over a slice with elements: `reduce` takes the first with `next` and calls `fold` on the rest. -/
theorem mapSliceMax_run (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapMax.Names) (nsN : MapSliceNext.Names) (hb : MapMax.Body prog ns [] 0 1 16) (hp : MapMax.Ptrs fp ns)
    (hbN : MapSliceNext.Body prog nsN [] 0 1 16 8 (.Int ⟨.Signed, 8⟩) 8) (hpN : MapSliceNext.Ptrs fp nsN) (hn : nsN.Map_next = ns.Map_next)
    (pre : List Allocation) (ks : Nat) (a : Int) (m : Nat) (hs : SliceRef 8 8 pre (m + 1) (some (ks, a))) (v q : Int) (hv : I64 v) (hq : I64 q)
    (hc : ClosureTo o prog gp fp vp nsN.map_max__closure_0_ 0 1 ⟨sharedRefTy 8 8, 8, 8⟩ ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ [] (ptrBytes ks a) pre (i64Bytes v) [] pre)
    (h : Fn3To o prog gp fp vp ns.fold__closure_0__ (mapV [(0, (iterV sliceIterF).ty), (16, .Tuple [] ⟨0, 1, none⟩ none)] 16) ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ ⟨.Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none, 0, 1⟩ ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩
      (ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 + 8 * m)) (i64Bytes v) [] pre (i64Bytes q) pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 16 → ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (someI64 q).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ ptrBytes ks (a + 8 * (m + 1))).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (MapMax.Map_max ns [] 0 1 16) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hsr
  subst hk
  have HN := mapSliceNext_some_summary o prog gp fp vp nsN hbN hpN pre ks a m hs v hv hc
  minirust_open hbN hpN
  rw [hn] at *
  minirust_open hb hp
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := h
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  obtain ⟨sa, als, kd, sl, S, sr, hS, hSl, ha, hal, ⟨ha0, ha1, ha2⟩, hsz⟩ := hs
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  obtain ⟨hv1, hv2⟩ := I64.bounds hv
  obtain ⟨hq1, hq2⟩ := I64.bounds hq
  have hap : 0 < a ∧ a + 8 + 8 * (m : Int) < U64_MOD := by
    subst ha; push_cast [hSl] at ha2; omega
  obtain ⟨hap1, hap2⟩ := hap
  have hend : a + 8 * ((m : Int) + 1) = a + 8 + 8 * m := by omega
  simp only [hend] at HN ⊢
  clear hend hS hc
  subst ha
  dsimp only [Run3, iterV, mapV, someI64] at *
  simp only [ptrBytes, List.cons_append, List.nil_append] at HN
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame1, callFrame2, callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
  minirust_walk_to [MapSliceNext.Map_next]
  minirust_call2 HN entering 2
  simp only [callFrame1, callFrame2, callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
  minirust_walk_to [MiniRust.fn3]
  minirust_call2 H entering 4
  simp only [callFrame1, callFrame2, callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
  minirust_walk_to []
  all_goals
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
    on_goal 2 =>
      (try simp only [callFrame1, callFrame2, callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
      first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
    on_goal 1 => minirust_junk_parts

/-- The greatest of `g 0`, …, `g j`. -/
def maxVal (g : Nat → Int) : Nat → Int
  | 0 => g 0
  | j + 1 => if g (j + 1) < maxVal g j then maxVal g j else g (j + 1)

theorem maxVal_eq (g : Nat → Int) : ∀ j, maxVal g j = g (maxIdx g j)
  | 0 => rfl
  | j + 1 => by simp only [maxVal, maxIdx, maxVal_eq g j]; split <;> rfl

theorem maxVal_mem (g : Nat → Int) (j : Nat) : ∃ i, i ≤ j ∧ maxVal g j = g i := ⟨_, maxIdx_le g j, maxVal_eq g j⟩

theorem le_maxVal (g : Nat → Int) (j i : Nat) (h : i ≤ j) : g i ≤ maxVal g j := by rw [maxVal_eq]; exact le_maxIdx g j i h

theorem maxVal_i64 {g : Nat → Int} {m : Nat} (hg : ∀ i, i ≤ m → I64 (g i)) {j : Nat} (h : j ≤ m) : I64 (maxVal g j) := by
  obtain ⟨i, hi, e⟩ := maxVal_mem g j; rw [e]; exact hg i (by omega)

/-- **`s.iter().map(f).max()`** for a slice of `m + 1` elements of type `i64` and a closure without an environment that returns `g i` on the element `i`: the greatest. -/
theorem mapSliceMax_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapMax.Names) (nsN : MapSliceNext.Names) (nsM : MapFold.Names) (nsF : SliceFold.Names) (nsC : MapFoldCall.Names) (nsA : MaxByValCall.Names)
    (hb : MapMax.Body prog ns [] 0 1 16) (hp : MapMax.Ptrs fp ns)
    (hbN : MapSliceNext.Body prog nsN [] 0 1 16 8 (.Int ⟨.Signed, 8⟩) 8) (hpN : MapSliceNext.Ptrs fp nsN)
    (hbM : MapFold.Body prog nsM .Signed [(0, (iterV sliceIterF).ty), (16, .Tuple [] ⟨0, 1, none⟩ none)] 16 [(0, .Tuple [] ⟨0, 1, none⟩ none)] sliceIterF [(0, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] 0 1 []) (hpM : MapFold.Ptrs fp nsM)
    (hbF : SliceFold.Body prog nsF 0 1 (.Int ⟨.Signed, 8⟩) 8 8 (.Int ⟨.Signed, 8⟩) [(0, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] 8) (hpF : SliceFold.Ptrs fp nsF)
    (hbC : MapFoldCall.Body prog nsC [(0, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] 0 1 (sharedRefTy 8 8) .Signed) (hpC : MapFoldCall.Ptrs fp nsC)
    (hbA : MaxByValCall.Body prog nsA) (hpA : MaxByValCall.Ptrs fp nsA)
    (hn0 : nsN.Map_next = ns.Map_next) (hn1 : ns.fold__closure_0__ = nsM.Map_fold) (hn2 : nsM.Iter_fold = nsF.Iter_fold) (hn3 : nsF.fold_none__closure_0_ = nsC._closure_0____closure_0_)
    (hn4 : nsC.cmp___closure_0_ = nsA.cmp___closure_0_) (hn5 : nsN.map_max__closure_0_ = nsC.map_max__closure_0_)
    (pre : List Allocation) (ks : Nat) (a : Int) (m : Nat) (g : Nat → Int) (hg : ∀ i, i ≤ m → I64 (g i)) (hs : SliceRef 8 8 pre (m + 1) (some (ks, a)))
    (hf : ∀ i, i ≤ m → ClosureTo o prog gp fp vp nsC.map_max__closure_0_ 0 1 ⟨sharedRefTy 8 8, 8, 8⟩ ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ [] (ptrBytes ks (a + 8 * (i : Nat))) pre (i64Bytes (g i)) [] pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 16 → ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (someI64 (maxVal g m)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ ptrBytes ks (a + 8 * (m + 1))).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (MapMax.Map_max ns [] 0 1 16) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hz1 : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have hz : TypedAt pre (.Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none) (.Tuple [.Tuple []]) [] := TypedAt.tuple1 (sz := 0) (al := 1) hz1 rfl (by omega) rfl rfl
  have hE := mapEnv_typed (fl := []) (gl := [(0, .Tuple [] ⟨0, 1, none⟩ none)]) (og := 0) (fs := 0) (fa := 1) (fb := []) (by omega) rfl rfl (Nat.le_refl 0) hz hz1
  have ht : SliceRef 8 8 pre m (some (ks, a + 8)) := by
    have h := hs.drop (by omega) (j := 1) (by omega)
    simpa using h
  have hc0 := hf 0 (Nat.zero_le m)
  rw [show a + 8 * ((0 : Nat) : Int) = a by omega, ← hn5] at hc0
  have hty : ∀ x : Int, I64 x → ∃ v, TypedAt pre (.Int ⟨.Signed, 8⟩) v (i64Bytes x) := fun x h => ⟨_, IntIn.typed pre (sg := .Signed) h⟩
  obtain ⟨v0, hv0⟩ := hty _ (hg 0 (Nat.zero_le m))
  obtain ⟨vq, hq⟩ := hty _ (maxVal_i64 hg (Nat.le_refl m))
  have hrow := mapRowVal o prog gp fp vp nsC 0 [(0, .Tuple [] ⟨0, 1, none⟩ none)] [] 0 1 (sharedRefTy 8 8) .Signed hbC hpC rfl (Nat.le_refl 0) (by simp [ElemAlign]) rfl (by omega)
    (fun A => SliceRef 8 8 A m (some (ks, a + 8))) pre ht 0 m (fun i => ptrBytes ks (a + 8 + (8 : Nat) * (i : Nat))) (fun i => i64Bytes (g (i + 1))) (fun _ => []) (fun i => i64Bytes (maxVal g i))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun i _ h => ht.item (by omega) (by omega) h) (fun _ _ _ => rfl) (fun i _ h => hty _ (hg _ (by omega)))
    (fun _ _ _ => rfl) (fun i _ h => hty _ (maxVal_i64 hg h))
    (fun i _ h => by
      have := hf (i + 1) (by omega)
      rwa [show a + 8 * ((i + 1 : Nat) : Int) = a + 8 + (8 : Nat) * (i : Nat) by omega] at this)
    (fun i _ h => by
      have := maxValCallI64 o prog gp fp vp nsA hbA hpA pre (maxVal g i) (g (i + 1)) (maxVal_i64 hg (by omega)) (hg _ (by omega))
      rw [hn4]; exact this)
    m 0 (Nat.le_refl 0) (by omega)
  have hF : Fn3To o prog gp fp vp nsF.Iter_fold (iterV sliceIterF) ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ ⟨.Tuple [(0, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none, 0, 1⟩ ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩
      (ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 + 8 * m)) (i64Bytes (g 0)) [] pre (i64Bytes (maxVal g m)) pre := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show a + 8 + 8 * ((0 : Nat) : Int) = a + 8 by omega]
      obtain ⟨a1, a2⟩ := ht.addr (by simp [ElemAlign])
      exact sliceFoldVal_nil o prog gp fp vp nsF 0 1 _ 8 8 _ _ hbF hpF rfl (by omega) rfl (by simp [ElemAlign]) rfl (by simp [ElemAlign]) rfl (by omega) (some (ks, a + 8))
        ⟨a1, by simpa using a2⟩ (i64Bytes (g 0)) [] pre rfl rfl v0 _ hv0 hE
    · exact sliceFoldVal_cons o prog gp fp vp nsF 0 1 _ 8 8 _ _ hbF hpF rfl (by omega) rfl (by simp [ElemAlign]) rfl (by simp [ElemAlign]) rfl (by omega) m hm ks (a + 8) (i64Bytes (g 0)) []
        _ [] pre pre rfl rfl v0 _ hv0 hE (hn3 ▸ hrow)
  obtain ⟨vi, hI⟩ := ht.iter (by simp [ElemAlign])
  have hm : MapLayout sliceIterF [] 0 1 [(0, (iterV sliceIterF).ty), (16, .Tuple [] ⟨0, 1, none⟩ none)] 16 (ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 + 8 * m)) [] (ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 + 8 * m)) :=
    ⟨rfl, by omega, .inr ⟨0, rfl, rfl, by simp⟩⟩
  have hfold := mapFoldVal o prog gp fp vp nsM .Signed [(0, (iterV sliceIterF).ty), (16, .Tuple [] ⟨0, 1, none⟩ none)] 16 0 sliceIterF [(0, .Tuple [] ⟨0, 1, none⟩ none)] [] 0 1 hbM hpM (Nat.le_refl 0) (by simp [ElemAlign]) rfl (by omega)
    _ [] _ (i64Bytes (g 0)) (i64Bytes (maxVal g m)) hm rfl rfl rfl rfl pre pre vi _ _ v0 vq (by simpa [vecPtr, vecPtrAt] using hI) hz1 hz hv0 hq (hn2 ▸ hF)
  exact mapSliceMax_run o prog gp fp vp ns nsN hb hp hbN hpN hn0 pre ks a m hs _ _ (hg 0 (Nat.zero_le m)) (maxVal_i64 hg (Nat.le_refl m)) hc0 (hn1 ▸ hfold)

end MiniRust.Library
