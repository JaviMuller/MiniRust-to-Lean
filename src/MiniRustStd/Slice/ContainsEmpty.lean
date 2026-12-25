import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
import MiniRustStd.Slice.Contains
import MiniRustTools.Types.Literals
/-!
# `<[i64]>::contains` of an empty slice

The pointer may belong to no allocation (`Vec::new()`).
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

set_option linter.unusedSimpArgs false

/-- `split_at_unchecked(0)` of an empty slice without an allocation. -/
theorem splitAtUnchecked_empty (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SplitAtUnchecked.Names) (hb : SplitAtUnchecked.Body prog ns) (hp : SplitAtUnchecked.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 32 8 → LocalAddr raddr 8 32 → LocalAddr x0 8 32 → LocalAddr x1 8 16 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes 8).toList ++ (u64Bytes 0).toList ++ (u64Bytes 8).toList ++ (u64Bytes 0).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 0, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SplitAtUnchecked.slice_split_at_unchecked ns) 10 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
    subst hk
    minirust_open hb hp
    minirust_open h_SliceFromRawParts p_SliceFromRawParts
    delta SplitAtUnchecked.c0 SplitAtUnchecked.c1 SplitAtUnchecked.c2 at *
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hrl, hR, hR'⟩ := hslot.elim32
    have HL := sliceLen_summary o prog gp fp vp ns.SliceLen (.Int ⟨.Signed, 8⟩) 8 8 h_SliceLen p_SliceLen rfl (by omega) (by simp [ElemAlign])
    replace HL := fun pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => HL pre k r raddr x0 x1 acc cf callers nb ub c out none 0 0 h1 h2 h3 h4 h5 rfl rfl (fun _ _ h => by cases h)
    simp only [vecPtr] at HL
    minirust_facts
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SliceLen.slice_len]
    minirust_call2 HL entering 2
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to []
    all_goals
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
      on_goal 2 =>
        (try simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
        first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
      on_goal 1 => minirust_junk_parts

/-- `ChunksExact::new` of an empty slice without an allocation. -/
theorem chunksExactNew_empty (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ChunksExactNew.Names) (hb : ChunksExactNew.Body prog ns) (hp : ChunksExactNew.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 → LocalAddr x0 8 40 → LocalAddr x1 8 16 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes 8).toList ++ (u64Bytes 0).toList ++ (u64Bytes 8).toList ++ (u64Bytes 0).toList ++ (u64Bytes 8).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (ChunksExactNew.slice_chunks_exact ns) 5 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
    subst hk
    minirust_open hb hp
    delta ChunksExactNew.c0 ChunksExactNew.c1 ChunksExactNew.c2 at *
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, hrl, hR, hR'⟩ := hslot.elim40
    have HL := sliceLen_summary o prog gp fp vp ns.SliceLen (.Int ⟨.Signed, 8⟩) 8 8 h_SliceLen p_SliceLen rfl (by omega) (by simp [ElemAlign])
    replace HL := fun pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => HL pre k r raddr x0 x1 acc cf callers nb ub c out none 0 0 h1 h2 h3 h4 h5 rfl rfl (fun _ _ h => by cases h)
    simp only [vecPtr] at HL
    have HS := splitAtUnchecked_empty o prog gp fp vp ns.SplitAtUnchecked h_SplitAtUnchecked p_SplitAtUnchecked
    minirust_facts
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SliceLen.slice_len]
    minirust_call2 HL entering 2
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SliceLen.slice_len]
    minirust_call2 HL entering 2
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SplitAtUnchecked.slice_split_at_unchecked]
    minirust_call2 HS entering 3
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to []
    all_goals
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
      on_goal 2 =>
        (try simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
        first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
      on_goal 1 => minirust_junk_parts

/-- `ChunksExact::next` with no chunk left, the slice without an allocation. -/
theorem chunksExactNext_empty (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ChunksExactNext.Names) (hb : ChunksExactNext.Body prog ns) (hp : ChunksExactNext.Ptrs fp ns) (kp kx : Nat) (ap ax : Int) (hap : LocalAddr ap 8 8) (hax : LocalAddr ax 8 40) (hxp : kx ≠ kp) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → pre[kp]? = some ⟨(ptrBytes kx ax).toArray, ap, 8, .Stack, true, ()⟩ →
      pre[kx]? = some ⟨((u64Bytes 8).toList ++ (u64Bytes 0).toList ++ (u64Bytes 8).toList ++ (u64Bytes 0).toList ++ (u64Bytes 8).toList).toArray, ax, 8, .Stack, true, ()⟩ → kp ≠ r → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes 0).toList ++ List.replicate 8 .Uninit : Bytes).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kp ap).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (ChunksExactNext.ChunksExact_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hP hX hpr hxr
    subst hk
    minirust_open hb hp
    delta ChunksExactNext.c0 ChunksExactNext.c1 ChunksExactNext.c2 at *
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    have hkpl : kp < pre.length := (List.getElem?_eq_some_iff.mp hP).1
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    have HL := sliceLen_summary o prog gp fp vp ns.SliceLen (.Int ⟨.Signed, 8⟩) 8 8 h_SliceLen p_SliceLen rfl (by omega) (by simp [ElemAlign])
    replace HL := fun pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => HL pre k r raddr x0 x1 acc cf callers nb ub c out none 0 0 h1 h2 h3 h4 h5 rfl rfl (fun _ _ h => by cases h)
    simp only [vecPtr] at HL
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hP hX
    minirust_facts
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SliceLen.slice_len]
    minirust_call2 HL entering 2
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to []
    all_goals
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
      on_goal 2 =>
        (try simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
        first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
      on_goal 1 => minirust_junk_parts

/-- `any` over an iterator without elements, the slice without an allocation. -/
theorem containsAny_empty (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ContainsAny.Names) (hb : ContainsAny.Body prog ns) (hp : ContainsAny.Ptrs fp ns) (kX : Nat) (aX x : Int) (kx : Nat) (ax : Int) (hax : LocalAddr ax 8 16) (hXkx : kX ≠ kx) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → kx ≠ r → kX ≠ r → pre[kx]? = some ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, ax, 8, .Stack, true, ()⟩ → I64At pre kX aX x →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 (boolBytes false).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kX aX).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (ContainsAny.Iter_any ns) 11 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hrx hrX hX hXX
    subst hk
    minirust_open hb hp
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    have hkl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    obtain ⟨sX, alX, kdX, dlX, drX, ⟨f1, f2, f3⟩, f4⟩ := hXX
    have hl2 : kX < pre.length := (List.getElem?_eq_some_iff.mp f1).1
    have hln : ∀ z : Int, (i64Bytes z).length = 8 := fun _ => rfl
    simp only [hln] at f3
    subst f4
    clear hln
    have hbox : BoxAddr ax (([] : Bytes).length + 16 + ([] : Bytes).length) := by simpa [BoxAddr, LocalAddr] using hax
    have hXs : Unit → _ := fun _ => hX
    have HN := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
        (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 (h7 : kx ≠ r) =>
      sliceIterNext_none_summary o prog gp fp vp ns.SliceIterNext (.Int ⟨.Signed, 8⟩) 8 8 h_SliceIterNext p_SliceIterNext rfl (by omega) (by omega) (by simp [ElemAlign]) (pre ++ L) k r raddr x0 x1 acc cf callers
        nb ub c out kx ax .Stack [] [] none h1 h2 h3 h4 h5 (by rw [List.getElem?_append_left hkl]; simpa [vecPtr] using hXs ()) rfl hbox h7 (by simp [vecAddr]) (by simp [vecAddr])
    simp only [List.length_nil, Int.natCast_zero, Int.add_zero, optPtrBytes_none] at HN
    clear hXs
    simp only [ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.toList_toArray] at hX f1
    minirust_facts
    simp only [boolBytes, if_false, Bool.false_eq_true, callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SliceIterNext.Iter_next]
    minirust_call2 HN entering 2
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to []
    all_goals
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
      on_goal 2 =>
        (try simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
        first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
      on_goal 1 => minirust_junk_parts

/-- **`<[i64]>::contains`** on the empty slice without an allocation (that of `Vec::new()`): `false`. -/
theorem contains_empty (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceContains.Names) (hb : SliceContains.Body prog ns) (hp : SliceContains.Ptrs fp ns) (kX : Nat) (aX x : Int) (hx : I64 x) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 16 → LocalAddr x2 8 8 → kX ≠ r → I64At pre kX aX x →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 (boolBytes false).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr 8 none ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kX aX).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SliceContains.slice_contains ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hrX hXX
    have hXs : Unit → _ := fun _ => hXX
    subst hk
    minirust_open hb hp
    delta SliceContains.c0 SliceContains.c1 SliceContains.c2 SliceContains.c3 SliceContains.c4 SliceContains.c5 SliceContains.c6 SliceContains.c7 SliceContains.c8 SliceContains.c9 SliceContains.c10 SliceContains.c11 at *
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    have HA := fun (L : List Allocation) (kx : Nat) (ax : Int) (hax : LocalAddr ax 8 16) (hXkx : kX ≠ kx) =>
      fun (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
          (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      containsAny_empty o prog gp fp vp ns.ContainsAny h_ContainsAny p_ContainsAny kX aX x kx ax hax hXkx
        (pre ++ L) k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7 h8 h9 ((hXs ()).append L)
    obtain ⟨sX, alX, kdX, dlX, drX, ⟨f1, f2, f3⟩, f4⟩ := hXX
    have hl2 : kX < pre.length := (List.getElem?_eq_some_iff.mp f1).1
    have hln : ∀ z : Int, (i64Bytes z).length = 8 := fun _ => rfl
    simp only [hln] at f3
    subst f4
    clear hln
    have HNW := chunksExactNew_empty o prog gp fp vp ns.ChunksExactNew h_ChunksExactNew p_ChunksExactNew
    have HI := sliceIter_summary o prog gp fp vp ns.SliceIter (.Int ⟨.Signed, 8⟩) 8 8 h_SliceIter p_SliceIter rfl (by omega) (by simp [ElemAlign])
    replace HI := fun pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => HI pre k r raddr x0 x1 acc cf callers nb ub c out none 0 0 h1 h2 h3 h4 h5 rfl rfl (fun _ _ h => by cases h)
    simp only [vecPtr, vecPtrAt] at HI
    clear hXs
    simp only [ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at f1
    minirust_facts
    simp only [boolBytes, Bool.false_eq_true, if_false, callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [ChunksExactNew.slice_chunks_exact]
    minirust_call2 HNW entering 3
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [ChunksExactNext.ChunksExact_next]
    have HN := fun (L : List Allocation) (kp : Nat) (ap : Int) (hap : LocalAddr ap 8 8) (hxp : pre.length + 13 ≠ kp) =>
      chunksExactNext_empty o prog gp fp vp ns.ChunksExactNext h_ChunksExactNext p_ChunksExactNext kp (pre.length + 13) ap a_c_27 hap (by minirust_call_side) hxp (pre ++ L)
    minirust_call2 HN entering 2
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SliceIter.slice_iter]
    minirust_call2 HI entering 2
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [ContainsAny.Iter_any]
    minirust_call2 HA entering 3
    simp only [boolBytes, Bool.false_eq_true, if_false, callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to []
    all_goals
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
      on_goal 2 =>
        (try simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
        first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
      on_goal 1 => minirust_junk_parts

end MiniRust.Library
