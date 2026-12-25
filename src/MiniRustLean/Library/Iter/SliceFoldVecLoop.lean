import MiniRustLean.Library.Iter.SliceFoldVecFront
import MiniRustLean.Library.Iter.SliceFoldVecTail

/-!
# The loop of `slice::Iter::fold` with a `Vec` as accumulator

By induction on the elements left, for any closure of the program (`FoldRowH`).
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The last round of `slice::Iter::fold`'s loop with a `Vec` as accumulator: the closure on the last element, and the return. -/
theorem sliceFoldVec_last (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldDrop.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (sg : Signedness) (ne : Nat) (neI : Int)
    (hb : SliceFoldDrop.Body prog ns es ea pt sz al fl sz sg ne neI) (hp : SliceFoldDrop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX)
    (n : Nat) (ks : Nat) (a : Int) (a0 eb : Bytes) (ha0 : a0.length = 24) (heb : eb.length = es) (pre P0 : List Allocation) (ids0 : List Nat) (Own : Nat → Owns)
    (hOk : ∀ i, OwnsOk vecV (Own i)) (hTy : ∀ i M a ids, Own i M a ids → ∃ v, ∀ L, TypedAt L vecV.ty v a)
    (htk : P0.take pre.length = pre) (hpl : pre.length ≤ P0.length) (hids0 : ∀ i ∈ ids0, pre.length ≤ i) (hS : SliceRef sz al pre n (some (ks, a)))
    (J0 J1 : List Allocation) (hJ0 : ∀ a ∈ J0, a.live = false ∧ a.kind = .Stack) (hJ1 : ∀ a ∈ J1, a.live = false ∧ a.kind = .Stack)
    (k r : Nat) (raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int)
    (hr : LocalAddr raddr 8 24) (hx0 : LocalAddr x0 8 24) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 24) (hx3 : LocalAddr x3 ea es)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 8 24) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot P0 r raddr 24 8) (hr0 : r ∉ ids0) (hprl : pre.length ≤ r)
    (i : Nat) (P junk : List Allocation) (ids : List Nat) (ab : Bytes) (acc : List Access) (c : Nat) (hij : i + 1 = n) (hk : P0.length = k)
    (hm : FoldMem P0 ids0 (J0.length + J1.length + 14) P junk ids) (hO : OwnAt (Own i) P junk (J0.length + J1.length + 14) ab ids) (hab : ab.length = 24)
    (hrow : (∃ vx, TypedAt pre (sharedRefTy sz al) vx (ptrBytes ks (a + sz * (i : Nat)))) ∧
      FoldClosureH o prog gp fp vp ns.one__closure_0_ es ea vecV ⟨sharedRefTy sz al, 8, 8⟩ eb (ptrBytes ks (a + sz * (i : Nat))) pre (Own i) (Own (i + 1))) :
    ReachesF o (callers.length + 2) (CallExitOwn prog gp fp vp P0 r raddr vecV ids0 (Own n) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P ++ (sliceFoldVecLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 ab eb ea i n J0 J1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 ++ junk)) acc
        (sliceFoldFrame (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI) k J0.length J1.length x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 nb ub r raddr :: cf :: callers) out c) := by
  refine sliceFoldVec_front o prog gp fp vp ns es ea pt sz al fl sg ne neI hb hp hpt hsz hsa hal hea hesa hes n ks a a0 eb ha0 heb pre P0 ids0 Own hOk hTy htk hpl hids0 hS J0 J1 hJ0 hJ1 k r raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 hr hx0 hx1 hx2 hx3 h14 h26 h42 h43 h44 h45 h15 h16 h17 h25 cf callers nb ub out hslot hr0 hprl i P junk ids ab acc c (by omega) hk hm hO hab hrow _ ?_
  intro P' J' J2 D18 a' d28 d29 d30 d31 ids' a27 a28 a29 a30 a31 acc c l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 hP'l hkeep ha'l hva' g28 g29 g30 g31 h27 h28 h29 h30 h31 hDl hDd hnext e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  obtain ⟨sa, als, kks, sl, S, sr, -, hSl0, -, -, -, hszn⟩ := id hS
  have hnn : n < TWO_POW_63 := by
    have := Nat.le_mul_of_pos_left n hsz
    omega
  have hslot' : RetSlot P' r raddr 24 8 := by
    unfold RetSlot at hslot ⊢
    rw [hkeep r hr0]; exact hslot
  refine sliceFoldVec_tail_last o prog gp fp vp ns es ea pt sz al fl sg ne neI hb hp hea hes hesa P' J0 J1 J' (D18 ++ J2) (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 eb ab a' d28 d29 d30 d31 rfl ha0 heb hab ha'l g28 g29 g30 g31 hva' i n (by omega) (by omega) (by omega) x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 a27 a28 a29 a30 a31 hx0 hx1 hx2 hx3 h14 h26 h42 h43 h44 h45 h15 h16 h17 h25 h27 h28 h29 h30 h31 raddr r hslot' hr l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 cf callers nb ub out acc c _ ?_
  intro L1 L2 L3 T5 T3 acc c l1 l2 l3 l5 d1 d2 d3 d5 d6
  obtain ⟨hm', hO'⟩ := hnext (T5 ++ D18) T3 (by rw [List.length_append]; omega) (List.forall_mem_append.mpr ⟨d5, hDd⟩) d6
  have hrl : r < P0.length := by obtain ⟨-, -, h, -⟩ := hslot.elim; exact h
  have h := FoldMem.finish_split (prog := prog) (gp := gp) (fp := fp) (vp := vp) (raddr := raddr) (cf := cf) (callers := callers) (nb := nb) (out := out) (acc := acc) (c := c)
    (A := vecV) hm' hO' ha'l L1 J0 L2 J1 L3 (by omega) d1 hJ0 d2 hJ1 d3 hrl hr0
  rw [← hij]
  simpa only [List.append_assoc] using h

/-- A round of `slice::Iter::fold`'s loop with a `Vec` as accumulator that is not the last one. -/
theorem sliceFoldVec_round (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldDrop.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (sg : Signedness) (ne : Nat) (neI : Int)
    (hb : SliceFoldDrop.Body prog ns es ea pt sz al fl sz sg ne neI) (hp : SliceFoldDrop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX)
    (n : Nat) (ks : Nat) (a : Int) (a0 eb : Bytes) (ha0 : a0.length = 24) (heb : eb.length = es) (pre P0 : List Allocation) (ids0 : List Nat) (Own : Nat → Owns)
    (hOk : ∀ i, OwnsOk vecV (Own i)) (hTy : ∀ i M a ids, Own i M a ids → ∃ v, ∀ L, TypedAt L vecV.ty v a)
    (htk : P0.take pre.length = pre) (hpl : pre.length ≤ P0.length) (hids0 : ∀ i ∈ ids0, pre.length ≤ i) (hS : SliceRef sz al pre n (some (ks, a)))
    (J0 J1 : List Allocation) (hJ0 : ∀ a ∈ J0, a.live = false ∧ a.kind = .Stack) (hJ1 : ∀ a ∈ J1, a.live = false ∧ a.kind = .Stack)
    (k r : Nat) (raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int)
    (hr : LocalAddr raddr 8 24) (hx0 : LocalAddr x0 8 24) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 24) (hx3 : LocalAddr x3 ea es)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 8 24) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot P0 r raddr 24 8) (hr0 : r ∉ ids0) (hprl : pre.length ≤ r)
    (i : Nat) (P junk : List Allocation) (ids : List Nat) (ab : Bytes) (acc : List Access) (c : Nat) (hij : i + 1 < n) (hk : P0.length = k)
    (hm : FoldMem P0 ids0 (J0.length + J1.length + 14) P junk ids) (hO : OwnAt (Own i) P junk (J0.length + J1.length + 14) ab ids) (hab : ab.length = 24)
    (hrow : (∃ vx, TypedAt pre (sharedRefTy sz al) vx (ptrBytes ks (a + sz * (i : Nat)))) ∧
      FoldClosureH o prog gp fp vp ns.one__closure_0_ es ea vecV ⟨sharedRefTy sz al, 8, 8⟩ eb (ptrBytes ks (a + sz * (i : Nat))) pre (Own i) (Own (i + 1))) (Q : Machine BasicMemory → Prop)
    (ih : ∀ (P' junk' : List Allocation) (ids' : List Nat) (ab' : Bytes) (acc : List Access) (c : Nat),
      FoldMem P0 ids0 (J0.length + J1.length + 14) P' junk' ids' → OwnAt (Own (i + 1)) P' junk' (J0.length + J1.length + 14) ab' ids' → ab'.length = 24 →
      ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P' ++ (sliceFoldVecLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 ab' eb ea (i + 1 : Nat) n J0 J1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 ++ junk')) acc
          (sliceFoldFrame (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI) k J0.length J1.length x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 nb ub r raddr :: cf :: callers) out c)) :
    ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P ++ (sliceFoldVecLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 ab eb ea i n J0 J1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 ++ junk)) acc
        (sliceFoldFrame (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI) k J0.length J1.length x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 nb ub r raddr :: cf :: callers) out c) := by
  refine sliceFoldVec_front o prog gp fp vp ns es ea pt sz al fl sg ne neI hb hp hpt hsz hsa hal hea hesa hes n ks a a0 eb ha0 heb pre P0 ids0 Own hOk hTy htk hpl hids0 hS J0 J1 hJ0 hJ1 k r raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 hr hx0 hx1 hx2 hx3 h14 h26 h42 h43 h44 h45 h15 h16 h17 h25 cf callers nb ub out hslot hr0 hprl i P junk ids ab acc c (by omega) hk hm hO hab hrow _ ?_
  intro P' J' J2 D18 a' d28 d29 d30 d31 ids' a27 a28 a29 a30 a31 acc c l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 hP'l hkeep ha'l hva' g28 g29 g30 g31 h27 h28 h29 h30 h31 hDl hDd hnext e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  obtain ⟨sa, als, kks, sl, S, sr, -, hSl0, -, -, -, hszn⟩ := id hS
  have hnn : n < TWO_POW_63 := by
    have := Nat.le_mul_of_pos_left n hsz
    omega
  refine sliceFoldVec_tail_round o prog gp fp vp ns es ea pt sz al fl sg ne neI hb hp hea hes hesa P' J0 J1 J' (D18 ++ J2) (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 eb ab a' d28 d29 d30 d31 rfl ha0 heb hab ha'l g28 g29 g30 g31 hva' i n (by omega) (by omega) (by omega) x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 a27 a28 a29 a30 a31 hx0 hx1 hx2 hx3 h14 h26 h42 h43 h44 h45 h15 h16 h17 h25 h27 h28 h29 h30 h31 raddr r l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 cf callers nb ub out acc c _ ?_
  intro T5 T3 acc c l5 d5 d6
  obtain ⟨hm', hO'⟩ := hnext (T5 ++ D18) T3 (by rw [List.length_append]; omega) (List.forall_mem_append.mpr ⟨d5, hDd⟩) d6
  have h := ih P' _ ids' a' acc c hm' hO' ha'l
  rw [hP'l, hk]
  simpa only [List.append_assoc] using h

/-- **The loop of `slice::Iter::fold`** with a `Vec` as accumulator, by induction on the elements left. -/
theorem sliceFoldVec_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldDrop.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (sg : Signedness) (ne : Nat) (neI : Int)
    (hb : SliceFoldDrop.Body prog ns es ea pt sz al fl sz sg ne neI) (hp : SliceFoldDrop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX)
    (n : Nat) (ks : Nat) (a : Int) (a0 eb : Bytes) (ha0 : a0.length = 24) (heb : eb.length = es) (pre P0 : List Allocation) (ids0 : List Nat) (Own : Nat → Owns)
    (hOk : ∀ i, OwnsOk vecV (Own i)) (hTy : ∀ i M a ids, Own i M a ids → ∃ v, ∀ L, TypedAt L vecV.ty v a)
    (htk : P0.take pre.length = pre) (hpl : pre.length ≤ P0.length) (hids0 : ∀ i ∈ ids0, pre.length ≤ i) (hS : SliceRef sz al pre n (some (ks, a)))
    (J0 J1 : List Allocation) (hJ0 : ∀ a ∈ J0, a.live = false ∧ a.kind = .Stack) (hJ1 : ∀ a ∈ J1, a.live = false ∧ a.kind = .Stack)
    (k r : Nat) (raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int)
    (hr : LocalAddr raddr 8 24) (hx0 : LocalAddr x0 8 24) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 24) (hx3 : LocalAddr x3 ea es)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 8 24) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot P0 r raddr 24 8) (hr0 : r ∉ ids0) (hprl : pre.length ≤ r) :
    ∀ (j i : Nat) (P junk : List Allocation) (ids : List Nat) (ab : Bytes) (acc : List Access) (c : Nat), i + j + 1 = n → P0.length = k →
      FoldMem P0 ids0 (J0.length + J1.length + 14) P junk ids → OwnAt (Own i) P junk (J0.length + J1.length + 14) ab ids → ab.length = 24 → FoldRowH o prog gp fp vp ns.one__closure_0_ es ea vecV ⟨sharedRefTy sz al, 8, 8⟩ (fun i => ptrBytes ks (a + sz * (i : Nat))) eb pre Own i (j + 1) →
      ReachesF o (callers.length + 2) (CallExitOwn prog gp fp vp P0 r raddr vecV ids0 (Own n) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ (sliceFoldVecLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 ab eb ea i n J0 J1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 ++ junk)) acc
          (sliceFoldFrame (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI) k J0.length J1.length x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 nb ub r raddr :: cf :: callers) out c) := by
  intro j
  induction j with
  | zero =>
    intro i P junk ids ab acc c hij hk hm hO hab hrow
    exact sliceFoldVec_last o prog gp fp vp ns es ea pt sz al fl sg ne neI hb hp hpt hsz hsa hal hea hesa hes n ks a a0 eb ha0 heb pre P0 ids0 Own hOk hTy htk hpl hids0 hS J0 J1 hJ0 hJ1 k r raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 hr hx0 hx1 hx2 hx3 h14 h26 h42 h43 h44 h45 h15 h16 h17 h25 cf callers nb ub out hslot hr0 hprl i P junk ids ab acc c (by omega) hk hm hO hab (hrow i (Nat.le_refl _) (by omega))
  | succ j ih =>
    intro i P junk ids ab acc c hij hk hm hO hab hrow
    exact sliceFoldVec_round o prog gp fp vp ns es ea pt sz al fl sg ne neI hb hp hpt hsz hsa hal hea hesa hes n ks a a0 eb ha0 heb pre P0 ids0 Own hOk hTy htk hpl hids0 hS J0 J1 hJ0 hJ1 k r raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 hr hx0 hx1 hx2 hx3 h14 h26 h42 h43 h44 h45 h15 h16 h17 h25 cf callers nb ub out hslot hr0 hprl i P junk ids ab acc c (by omega) hk hm hO hab (hrow i (Nat.le_refl _) (by omega)) _
      fun P' junk' ids' ab' acc c hm' hO' hab' => ih (i + 1) P' junk' ids' ab' acc c (by omega) hk hm' hO' hab' fun q h1 h2 => hrow q (by omega) (by omega)

/-- The loop from its first round, in the memory that the symbolic execution of the function's first blocks ends with. -/
theorem sliceFoldVec_start (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldDrop.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (sg : Signedness) (ne : Nat) (neI : Int)
    (hb : SliceFoldDrop.Body prog ns es ea pt sz al fl sz sg ne neI) (hp : SliceFoldDrop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX)
    (n : Nat) (ks : Nat) (a : Int) (a0 eb : Bytes) (ha0 : a0.length = 24) (heb : eb.length = es) (pre P0 : List Allocation) (ids0 : List Nat) (Own : Nat → Owns)
    (hOk : ∀ i, OwnsOk vecV (Own i)) (hTy : ∀ i M a ids, Own i M a ids → ∃ v, ∀ L, TypedAt L vecV.ty v a)
    (htk : P0.take pre.length = pre) (hpl : pre.length ≤ P0.length) (hids0 : ∀ i ∈ ids0, pre.length ≤ i) (hS : SliceRef sz al pre n (some (ks, a)))
    (n0 n1 : Nat)
    (k r : Nat) (raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int)
    (hr : LocalAddr raddr 8 24) (hx0 : LocalAddr x0 8 24) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 24) (hx3 : LocalAddr x3 ea es)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 8 24) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot P0 r raddr 24 8) (hr0 : r ∉ ids0) (hprl : pre.length ≤ r) :
    ∀ (M : List Allocation) (acc : List Access) (c : Nat), 0 < n → P0.length = k → (∀ i ∈ ids0, i < P0.length) → Own 0 P0 a0 ids0 →
      M = sliceFoldVecLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 a0 eb ea (0 : Nat) n ((M.drop 10).take n0) ((M.drop (n0 + 13)).take n1) x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 →
      ((M.drop 10).take n0).length = n0 → ((M.drop (n0 + 13)).take n1).length = n1 → (∀ a ∈ ((M.drop 10).take n0), a.live = false ∧ a.kind = .Stack) → (∀ a ∈ ((M.drop (n0 + 13)).take n1), a.live = false ∧ a.kind = .Stack) →
      FoldRowH o prog gp fp vp ns.one__closure_0_ es ea vecV ⟨sharedRefTy sz al, 8, 8⟩ (fun i => ptrBytes ks (a + sz * (i : Nat))) eb pre Own 0 n →
      ReachesF o (callers.length + 2) (CallExitOwn prog gp fp vp P0 r raddr vecV ids0 (Own n) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp (P0 ++ M) acc
          (sliceFoldFrame (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI) k n0 n1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 nb ub r raddr :: cf :: callers) out c) := by
  intro M acc c hn hk hlt hO hM l0 l1 d0 d1 hrow
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have := sliceFoldVec_loop o prog gp fp vp ns es ea pt sz al fl sg ne neI hb hp hpt hsz hsa hal hea hesa hes (j + 1) ks a a0 eb ha0 heb pre P0 ids0 Own hOk hTy htk hpl hids0 hS ((M.drop 10).take n0) ((M.drop (n0 + 13)).take n1) d0 d1 k r raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 hr hx0 hx1 hx2 hx3 h14 h26 h42 h43 h44 h45 h15 h16 h17 h25 cf callers nb ub out hslot hr0 hprl j 0 P0 [] ids0 a0 acc c (by omega) hk (.start hlt) (.start (hOk 0) hO hlt) ha0 hrow
  rw [List.append_nil, ← hM, l0, l1] at this
  exact this

end MiniRust.Library
