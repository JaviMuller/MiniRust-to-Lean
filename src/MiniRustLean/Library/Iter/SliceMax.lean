import MiniRustLean.Proof.Tidy
import MiniRustLean.Library.Slice.IterNext
import MiniRustLean.Library.Iter.SliceMaxRow
import MiniRustLean.Library.Iter.SliceFoldVal
import MiniRustLean.Library.Iter.MapAdaptor
/-!
# `s.iter().max()` and `s.iter().min()` of `i64`s with elements

`reduce` takes the first element with `next` and calls `fold` on the others.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `slice::Iter<i64>::max` of a slice with elements: `reduce` takes the first with `next` and calls `fold` on the rest. -/
theorem sliceMax_run (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceMax.Names) (hb : SliceMax.Body prog ns 8 (.Int ⟨.Signed, 8⟩) 8) (hp : SliceMax.Ptrs fp ns) (pre : List Allocation) (ks : Nat) (a : Int) (m : Nat)
    (hs : SliceRef 8 8 pre (m + 1) (some (ks, a))) (q : Int) (vq : Val BasicMemory) (hq : TypedAt pre (sharedRefTy 8 8) vq (ptrBytes ks q)) (hqb : 0 < q ∧ q < U64_MOD ∧ q % 8 = 0 ∧ a ≤ q ∧ q + 8 ≤ a + 8 * (m + 1))
    (h : Fn3To o prog gp fp vp ns.fold__closure_0__ (iterV sliceIterF) ⟨sharedRefTy 8 8, 8, 8⟩ ⟨.Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none, 0, 1⟩ ⟨sharedRefTy 8 8, 8, 8⟩
      (ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 + 8 * m)) (ptrBytes ks a) [] pre (ptrBytes ks q) pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks q).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ ptrBytes ks (a + 8 * (m + 1))).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceMax.Iter_max ns 8 (.Int ⟨.Signed, 8⟩) 8) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  obtain ⟨qn, rfl⟩ : ∃ qn : Nat, q = (qn : Int) := ⟨q.toNat, by omega⟩
  obtain ⟨hqb0, hqb1, hqb2, hqb3, hqb4⟩ := hqb
  minirust_open hb hp
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := h
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  have hs0 := hs
  obtain ⟨sa, als, kd, sl, S, sr, hS, hSl, ha, hal, ⟨ha0, ha1, ha2⟩, hsz⟩ := hs
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have hqb5 : sa + sl.length ≤ (qn : Int) ∧ (qn : Int) + 8 ≤ sa + sl.length + S.length := by omega
  obtain ⟨hqb5, hqb6⟩ := hqb5
  clear hqb3 hqb4
  obtain ⟨hdec', henc', hchk', habi', hret'⟩ := hq
  have hend : a + 8 * ((m : Int) + 1) = a + 8 + 8 * m := by omega
  rw [hend]
  clear hend
  have hn1 : a + ((8 : Nat) : Int) * ((m : Int) + 1) = a + 8 + 8 * m := by omega
  have hn2 : a + ((8 : Nat) : Int) = a + 8 := rfl
  have HN := fun (pre' : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) =>
    sliceIterNext_some_summary o prog gp fp vp ns.SliceIterNext (.Int ⟨.Signed, 8⟩) 8 8 h_SliceIterNext p_SliceIterNext rfl (by omega) (by omega) (by simp [ElemAlign]) pre' k r raddr x0 x1 acc cf callers
      nb ub c out kx ax .Stack [] [] ks a m
  simp only [hn1, hn2, List.nil_append, List.append_nil, List.length_nil, Int.natCast_zero, Int.add_zero, ptrBytes, List.cons_append] at HN
  clear hn1 hn2
  subst ha
  dsimp only [Run3, iterV] at *
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame1, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray] at ⊢
  minirust_walk_to [SliceIterNext.Iter_next]
  minirust_call2 HN entering 2
  simp only [callFrame3, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
  minirust_walk_to [MiniRust.fn3]
  minirust_call2 H entering 4
  simp only [callFrame3, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
  minirust_walk_to []
  all_goals
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
    on_goal 2 =>
      (try simp only [soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
      first | (minirust_simp; done) | (minirust_simp; with_reducible rfl) | with_reducible rfl
    on_goal 1 => minirust_junk_parts

/-- `slice::Iter<i64>::min` of a slice with elements: `reduce` takes the first with `next` and calls `fold` on the rest. -/
theorem sliceMin_run (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceMin.Names) (hb : SliceMin.Body prog ns 8 (.Int ⟨.Signed, 8⟩) 8) (hp : SliceMin.Ptrs fp ns) (pre : List Allocation) (ks : Nat) (a : Int) (m : Nat)
    (hs : SliceRef 8 8 pre (m + 1) (some (ks, a))) (q : Int) (vq : Val BasicMemory) (hq : TypedAt pre (sharedRefTy 8 8) vq (ptrBytes ks q)) (hqb : 0 < q ∧ q < U64_MOD ∧ q % 8 = 0 ∧ a ≤ q ∧ q + 8 ≤ a + 8 * (m + 1))
    (h : Fn3To o prog gp fp vp ns.fold__closure_0__ (iterV sliceIterF) ⟨sharedRefTy 8 8, 8, 8⟩ ⟨.Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none, 0, 1⟩ ⟨sharedRefTy 8 8, 8, 8⟩
      (ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 + 8 * m)) (ptrBytes ks a) [] pre (ptrBytes ks q) pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks q).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ ptrBytes ks (a + 8 * (m + 1))).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceMin.Iter_min ns 8 (.Int ⟨.Signed, 8⟩) 8) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  obtain ⟨qn, rfl⟩ : ∃ qn : Nat, q = (qn : Int) := ⟨q.toNat, by omega⟩
  obtain ⟨hqb0, hqb1, hqb2, hqb3, hqb4⟩ := hqb
  minirust_open hb hp
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := h
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  have hs0 := hs
  obtain ⟨sa, als, kd, sl, S, sr, hS, hSl, ha, hal, ⟨ha0, ha1, ha2⟩, hsz⟩ := hs
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have hqb5 : sa + sl.length ≤ (qn : Int) ∧ (qn : Int) + 8 ≤ sa + sl.length + S.length := by omega
  obtain ⟨hqb5, hqb6⟩ := hqb5
  clear hqb3 hqb4
  obtain ⟨hdec', henc', hchk', habi', hret'⟩ := hq
  have hend : a + 8 * ((m : Int) + 1) = a + 8 + 8 * m := by omega
  rw [hend]
  clear hend
  have hn1 : a + ((8 : Nat) : Int) * ((m : Int) + 1) = a + 8 + 8 * m := by omega
  have hn2 : a + ((8 : Nat) : Int) = a + 8 := rfl
  have HN := fun (pre' : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) =>
    sliceIterNext_some_summary o prog gp fp vp ns.SliceIterNext (.Int ⟨.Signed, 8⟩) 8 8 h_SliceIterNext p_SliceIterNext rfl (by omega) (by omega) (by simp [ElemAlign]) pre' k r raddr x0 x1 acc cf callers
      nb ub c out kx ax .Stack [] [] ks a m
  simp only [hn1, hn2, List.nil_append, List.append_nil, List.length_nil, Int.natCast_zero, Int.add_zero, ptrBytes, List.cons_append] at HN
  clear hn1 hn2
  subst ha
  dsimp only [Run3, iterV] at *
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame1, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray] at ⊢
  minirust_walk_to [SliceIterNext.Iter_next]
  minirust_call2 HN entering 2
  simp only [callFrame3, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
  minirust_walk_to [MiniRust.fn3]
  minirust_call2 H entering 4
  simp only [callFrame3, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
  minirust_walk_to []
  all_goals
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
    on_goal 2 =>
      (try simp only [soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
      first | (minirust_simp; done) | (minirust_simp; with_reducible rfl) | with_reducible rfl
    on_goal 1 => minirust_junk_parts

/-- **`s.iter().max()`** for a slice of `m + 1` elements of type `i64`: the pointer to the element `maxIdx g m`, `Some` of it. -/
theorem sliceMax_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceMax.Names) (nsF : SliceFold.Names) (nsC : MaxByCall.Names) (hb : SliceMax.Body prog ns 8 (.Int ⟨.Signed, 8⟩) 8) (hp : SliceMax.Ptrs fp ns)
    (hbF : SliceFold.Body prog nsF 0 1 (.Int ⟨.Signed, 8⟩) 8 8 (sharedRefTy 8 8) [(0, .Tuple [] ⟨0, 1, none⟩ none)] 8) (hpF : SliceFold.Ptrs fp nsF)
    (hbC : MaxByCall.Body prog nsC 8 .Signed) (hpC : MaxByCall.Ptrs fp nsC)
    (hn1 : ns.fold__closure_0__ = nsF.Iter_fold) (hn2 : nsF.fold_none__closure_0_ = nsC.cmp___closure_0_)
    (pre : List Allocation) (ks : Nat) (a : Int) (m : Nat) (g : Nat → Int) (hg : ∀ i, i ≤ m → I64 (g i))
    (hs : SliceRef 8 8 pre (m + 1) (some (ks, a))) (hE : ∀ i, i ≤ m → I64At pre ks (a + 8 * (i : Nat)) (g i)) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks (a + 8 * (maxIdx g m : Nat))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ ptrBytes ks (a + 8 * (m + 1))).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceMax.Iter_max ns 8 (.Int ⟨.Signed, 8⟩) 8) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hs0 := hs
  obtain ⟨sa, als, kd, sl, S, sr, hS, hSl, ha, hal, ⟨ha0, ha1, ha2⟩, hsz⟩ := hs
  have hSl' : S.length = 8 * m + 8 := by omega
  have ha3 : a + 8 * m + 8 < U64_MOD := by rw [ha]; push_cast [hSl'] at ha2; omega
  have ha4 : 0 < a := by omega
  -- the elements behind the first
  have ht : SliceRef 8 8 pre m (some (ks, a + 8)) := by
    refine ⟨sa, als, kd, sl ++ S.take 8, S.drop 8, sr, ?_, by rw [List.length_drop]; omega, by rw [List.length_append, List.length_take]; push_cast; omega, by omega, ?_, by omega⟩
    · rw [hS, List.append_assoc sl (S.take 8) (S.drop 8), List.take_append_drop]
    · refine ⟨ha0, ha1, ?_⟩
      have e : (sl ++ S.take 8).length + (S.drop 8).length + sr.length = sl.length + S.length + sr.length := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      rw [e]; exact ha2
  have hix := maxIdx_le g m
  obtain ⟨vq, hq⟩ := (hE _ hix).typed
  obtain ⟨v0, hv0⟩ := (hE 0 (Nat.zero_le m)).typed
  rw [show a + 8 * ((0 : Nat) : Int) = a by omega] at hv0
  have hz : TypedAt pre (.Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none) (.Tuple [.Tuple []]) [] := by
    have hu : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
      TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
    exact TypedAt.tuple1 (sz := 0) (al := 1) hu rfl (by omega) rfl rfl
  have hrow := maxRow o prog gp fp vp nsC hbC hpC pre ks a m g hg ht hE m 0 (by omega)
  rw [show a + 8 * ((maxIdx g 0 : Nat) : Int) = a by simp [maxIdx]] at hrow
  have hf : Fn3To o prog gp fp vp nsF.Iter_fold (iterV sliceIterF) ⟨sharedRefTy 8 8, 8, 8⟩ ⟨.Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none, 0, 1⟩ ⟨sharedRefTy 8 8, 8, 8⟩
      (ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 + 8 * m)) (ptrBytes ks a) [] pre (ptrBytes ks (a + 8 * (maxIdx g m : Nat))) pre := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show a + 8 + 8 * ((0 : Nat) : Int) = a + 8 by omega, show a + 8 * ((maxIdx g 0 : Nat) : Int) = a by simp [maxIdx]]
      exact sliceFoldVal_nil o prog gp fp vp nsF 0 1 _ 8 8 _ _ hbF hpF rfl (by omega) rfl (by simp [ElemAlign]) rfl (by simp [ElemAlign]) rfl (by omega) (some (ks, a + 8))
        ⟨by simp only [vecAddr]; omega, by simp only [vecAddr]; omega⟩ (ptrBytes ks a) [] pre rfl rfl v0 _ hv0 hz
    · exact sliceFoldVal_cons o prog gp fp vp nsF 0 1 _ 8 8 _ _ hbF hpF rfl (by omega) rfl (by simp [ElemAlign]) rfl (by simp [ElemAlign]) rfl (by omega) m hm ks (a + 8) (ptrBytes ks a) []
        _ [] pre pre rfl rfl v0 _ hv0 hz (hn2 ▸ hrow)
  exact sliceMax_run o prog gp fp vp ns hb hp pre ks a m hs0 _ vq hq ⟨by omega, by omega, by omega, by omega, by omega⟩ (hn1 ▸ hf)

/-- **`s.iter().min()`** for a slice of `m + 1` elements of type `i64`: the pointer to the element `minIdx g m`, `Some` of it. -/
theorem sliceMin_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceMin.Names) (nsF : SliceFold.Names) (nsC : MinByCall.Names) (hb : SliceMin.Body prog ns 8 (.Int ⟨.Signed, 8⟩) 8) (hp : SliceMin.Ptrs fp ns)
    (hbF : SliceFold.Body prog nsF 0 1 (.Int ⟨.Signed, 8⟩) 8 8 (sharedRefTy 8 8) [(0, .Tuple [] ⟨0, 1, none⟩ none)] 8) (hpF : SliceFold.Ptrs fp nsF)
    (hbC : MinByCall.Body prog nsC 8 .Signed) (hpC : MinByCall.Ptrs fp nsC)
    (hn1 : ns.fold__closure_0__ = nsF.Iter_fold) (hn2 : nsF.fold_none__closure_0_ = nsC.cmp___closure_0_)
    (pre : List Allocation) (ks : Nat) (a : Int) (m : Nat) (g : Nat → Int) (hg : ∀ i, i ≤ m → I64 (g i))
    (hs : SliceRef 8 8 pre (m + 1) (some (ks, a))) (hE : ∀ i, i ≤ m → I64At pre ks (a + 8 * (i : Nat)) (g i)) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks (a + 8 * (minIdx g m : Nat))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ ptrBytes ks (a + 8 * (m + 1))).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceMin.Iter_min ns 8 (.Int ⟨.Signed, 8⟩) 8) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hs0 := hs
  obtain ⟨sa, als, kd, sl, S, sr, hS, hSl, ha, hal, ⟨ha0, ha1, ha2⟩, hsz⟩ := hs
  have hSl' : S.length = 8 * m + 8 := by omega
  have ha3 : a + 8 * m + 8 < U64_MOD := by rw [ha]; push_cast [hSl'] at ha2; omega
  have ha4 : 0 < a := by omega
  -- the elements behind the first
  have ht : SliceRef 8 8 pre m (some (ks, a + 8)) := by
    refine ⟨sa, als, kd, sl ++ S.take 8, S.drop 8, sr, ?_, by rw [List.length_drop]; omega, by rw [List.length_append, List.length_take]; push_cast; omega, by omega, ?_, by omega⟩
    · rw [hS, List.append_assoc sl (S.take 8) (S.drop 8), List.take_append_drop]
    · refine ⟨ha0, ha1, ?_⟩
      have e : (sl ++ S.take 8).length + (S.drop 8).length + sr.length = sl.length + S.length + sr.length := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      rw [e]; exact ha2
  have hix := minIdx_le g m
  obtain ⟨vq, hq⟩ := (hE _ hix).typed
  obtain ⟨v0, hv0⟩ := (hE 0 (Nat.zero_le m)).typed
  rw [show a + 8 * ((0 : Nat) : Int) = a by omega] at hv0
  have hz : TypedAt pre (.Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none) (.Tuple [.Tuple []]) [] := by
    have hu : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
      TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
    exact TypedAt.tuple1 (sz := 0) (al := 1) hu rfl (by omega) rfl rfl
  have hrow := minRow o prog gp fp vp nsC hbC hpC pre ks a m g hg ht hE m 0 (by omega)
  rw [show a + 8 * ((minIdx g 0 : Nat) : Int) = a by simp [minIdx]] at hrow
  have hf : Fn3To o prog gp fp vp nsF.Iter_fold (iterV sliceIterF) ⟨sharedRefTy 8 8, 8, 8⟩ ⟨.Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none, 0, 1⟩ ⟨sharedRefTy 8 8, 8, 8⟩
      (ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 + 8 * m)) (ptrBytes ks a) [] pre (ptrBytes ks (a + 8 * (minIdx g m : Nat))) pre := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show a + 8 + 8 * ((0 : Nat) : Int) = a + 8 by omega, show a + 8 * ((minIdx g 0 : Nat) : Int) = a by simp [minIdx]]
      exact sliceFoldVal_nil o prog gp fp vp nsF 0 1 _ 8 8 _ _ hbF hpF rfl (by omega) rfl (by simp [ElemAlign]) rfl (by simp [ElemAlign]) rfl (by omega) (some (ks, a + 8))
        ⟨by simp only [vecAddr]; omega, by simp only [vecAddr]; omega⟩ (ptrBytes ks a) [] pre rfl rfl v0 _ hv0 hz
    · exact sliceFoldVal_cons o prog gp fp vp nsF 0 1 _ 8 8 _ _ hbF hpF rfl (by omega) rfl (by simp [ElemAlign]) rfl (by simp [ElemAlign]) rfl (by omega) m hm ks (a + 8) (ptrBytes ks a) []
        _ [] pre pre rfl rfl v0 _ hv0 hz (hn2 ▸ hrow)
  exact sliceMin_run o prog gp fp vp ns hb hp pre ks a m hs0 _ vq hq ⟨by omega, by omega, by omega, by omega, by omega⟩ (hn1 ▸ hf)

end MiniRust.Library
