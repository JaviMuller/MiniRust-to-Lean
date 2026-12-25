import MiniRustTools.Calls.Walk
import MiniRustStd.Concat.Tail

/-!
# `concat` of no sequence

The outer slice is empty, so its pointer may dangle.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`concat`** of an empty dangling slice. -/
theorem sliceConcat_nil (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceConcat.Names) (pt ptT : Ty) (es sz al : Nat)
    (hb : SliceConcat.Body prog ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) (hp : SliceConcat.Ptrs fp ns)
    (hpt : pt.layout T = .Sized es 8) (hes : 0 < es) (hesa : es % 8 = 0) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (pre : List Allocation)     (vi : Val BasicMemory) (hI : TypedAt pre (iterV sliceIterF).ty vi (vecPtr 8 none ++ vecPtr 8 none))
    (hsum : Fn1To o prog gp fp vp ns.Map_sum (mapV concatMapF 16) ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ (vecPtr 8 none ++ vecPtr 8 none) pre (u64Bytes (0 : Nat)).toList pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 16 →
      Reaches o (CallExitH prog gp fp vp pre r raddr 8 (vecHdr (0 : Nat) (vecPtr al none) (0 : Nat)).toArray [] (fun _ => True) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 8 none ++ (u64Bytes (0 : Nat)).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceConcat.___i64___concat ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) 15 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  have hz : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have hMp := iterMap o prog gp fp vp ns.IterMap concatMapF 16 sliceIterF [] 0 1 hb.IterMap hp.IterMap (.inl rfl) (by decide)
    (vecPtr 8 none ++ vecPtr 8 none) [] (vecPtr 8 none ++ vecPtr 8 none) ⟨by decide, by decide, .inr ⟨0, by decide, rfl, by simp⟩⟩ (by decide) rfl
    pre vi (.Tuple []) hI hz
  have hb0 := hb
  have hp0 := hp
  have hpt0 := hpt
  have hU0 : Unit → _ := fun _ => And.intro hb0 (And.intro hp0 hpt0)
  clear hb0 hp0 hpt0
  minirust_open hb hp
  have hesA : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hIt := sliceIter_summary o prog gp fp vp ns.SliceIter pt es 8 h_SliceIter p_SliceIter hpt hes hesA
  have hIi := sliceIntoIter_summary o prog gp fp vp ns.SliceIntoIter pt es 8 h_SliceIntoIter p_SliceIntoIter hpt hes hesA
  have hNn := fun pre k r raddr x0 x1 acc cf callers nb ub c out k12 a12 => sliceIterNext_none_summary o prog gp fp vp ns.SliceIterNext pt es 8 h_SliceIterNext p_SliceIterNext hpt hes hesa hesA
    pre k r raddr x0 x1 acc cf callers nb ub c out k12 a12 .Stack [] [] none
  simp only [List.length_nil, List.nil_append, List.append_nil, vecPtr, vecAddr, Nat.cast_zero, Int.add_zero] at hNn
  have hWc := vecWithCapacity_zero_summary o prog gp fp vp ns.VecWithCapacity sz al hsz hsz2 hal h_VecWithCapacity p_VecWithCapacity
  obtain ⟨-, ⟨pm, hpm⟩, _, lsm, blm, stm, rfl, hnm, hMp⟩ := hMp
  obtain ⟨-, ⟨ps, hps⟩, _, lss, bls, sts, rfl, hns, hSu⟩ := hsum
  replace hIt := fun pre k r raddr x0 x1 acc cf callers nb ub c out => hIt pre k r raddr x0 x1 acc cf callers nb ub c out none 0 0
  replace hIi := fun pre k r raddr x0 x1 acc cf callers nb ub c out => hIi pre k r raddr x0 x1 acc cf callers nb ub c out none 0 0
  simp only [vecPtr, vecPtrAt] at hIt hIi
  dsimp only [mapV, iterV, Run1, Run2, Behind] at *
  simp only [FnIn, FnAt, Map.get?] at hpm hnm hps hns
  have hfe := Option.some.inj (hnm.symm.trans (show List.lookup ns.IterMap.Range_map prog.functions = some (IterMap.Range_map ns.IterMap concatMapF 16 sliceIterF [] 0 1) by assumption))
  have hst : stm = 3 := by
    have h := congrArg (fun f : Function => f.start) hfe
    simpa [fn2, IterMap.Range_map] using h
  rw [hfe, hst] at hMp
  clear hnm hfe hst
  have hU : Unit → _ := fun _ => And.intro hpt (And.intro hes (And.intro hesa (And.intro hsz (And.intro hsz2 (And.intro hal hI)))))
  clear hpt hes hesa hsz hsz2 hI hz hesA
  have e00 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e01 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hz0 : (u64Bytes 0) = #[.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
  simp only [Nat.cast_zero, vecHdr, vecPtr, u64Bytes_align hal, hz0] at hSu hWc
  simp only [alignBytes] at hWc
  have hz8 : (u64Bytes ((8 : Nat) : Int)) = #[.Init 8 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
  simp only [vecPtr, Nat.cast_zero, hz0, hz8] at hIt hIi hMp hSu hNn
  simp only [ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at hIt hIi hMp hSu hWc hNn
  minirust_facts
  simp only [callFrame1, vecPtr, Nat.cast_zero, hz0, hz8] at ⊢
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to [SliceIter.slice_iter]
  minirust_call' hIt entering 2
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_tidy
  minirust_walk_to [IterMap.Range_map]
  minirust_call2 hMp entering 3
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_tidy
  minirust_walk_to [MiniRust.refFn]
  minirust_call2 hSu entering 2
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_tidy
  rename List Allocation => jk
  minirust_walk_to [VecWithCapacity.Vec_with_capacity]
  minirust_call' hWc entering 2
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to [SliceIntoIter.iter_into_iter]
  minirust_call' hIi entering 2
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to [SliceIterNext.Iter_next]
  minirust_call' hNn entering 2
  simp only [optPtrBytes_none] at ⊢
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_tidy
  minirust_walk_to_block 10 4
  obtain ⟨hb0, hp0, hpt0⟩ := hU0 ()
  obtain ⟨-, hes, hesa, hsz, hsz2, hal, hI⟩ := hU ()
  have R := fun L k0 k1 k13 k18 k19 k2 k7 k9 k10 k12 x0 x1 x13 x18 x19 x2 x7 x9 x10 x12 d1 d18 d2 d10 d12 acc c ho e0 h0 e1 h1 hd1 e13 h13 e18 h18 hd18 e19 h19 e2 h2 hd2 e7 h7 e9 h9 e10 h10 hd10 e12 h12 hd12
      (hcl : EachAt pre.length (fun a k => (a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ ∃ ab, (none : Option (Nat × Int)) = some (k, ab)) ∨ k = k0 ∨ k = k1 ∨ k = k13 ∨ k = k18 ∨ k = k19 ∨ k = k2 ∨ k = k7 ∨ k = k9 ∨ k = k10 ∨ k = k12) L) =>
    sliceConcat_tail o prog gp fp vp ns pt ptT es sz al hb0 hp0 hpt0 hes hesa hsz hsz2 hal pre L r raddr hslot hr k0 k1 k13 k18 k19 k2 k7 k9 k10 k12 x0 x1 x13 x18 x19 x2 x7 x9 x10 x12 d1 d18 d2 d10 d12
      none 0 0 ho e0 h0 e1 h1 hd1 e13 h13 e18 h18 hd18 e19 h19 e2 h2 hd2 e7 h7 e9 h9 e10 h10 hd10 e12 h12 hd12 (fun _ _ h => nomatch h) hcl (by decide) (by decide) acc cf callers nb ub c out
      (Q := CallExitH prog gp fp vp pre r raddr 8 (vecHdr (0 : Nat) (vecPtr al none) (0 : Nat)).toArray [] (fun _ => True) cf callers nb out) (by
        rintro M' acc2 c2 ⟨L', rfl, hj, hk⟩
        refine ⟨L', acc2, c2, ?_, trivial, rfl⟩
        intro j a h
        rcases hj j a h with h | ⟨h, ab, hpb⟩
        · exact .inl h
        · cases hpb)
  simp only [concatFrame, soloMachine] at R
  refine ReachesF.mono (ReachesF.floor (R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?d1 ?d18 ?d2 ?d10 ?d12 _ _ ?ho ?e0 ?h0 ?e1 ?h1 ?hd1 ?e13 ?h13 ?e18 ?h18 ?hd18 ?e19 ?h19 ?e2 ?h2 ?hd2 ?e7 ?h7 ?e9 ?h9 ?e10 ?h10 ?hd10 ?e12 ?h12 ?hd12 ?hcl) ?hd) (fun _ h => h) (fun _ _ h => h)
  case hd => simp [Entry.depth]
  case e1 => minirust_lookup; rfl
  case e18 => minirust_lookup; rfl
  case e2 => minirust_lookup; rfl
  case e10 => minirust_lookup; rfl
  case ho => omega
  case hcl =>
    simp only [EachAt.append_iff, EachAt.cons_iff, EachAt.nil, and_true]
    repeat' apply And.intro
    all_goals first
      | exact EachAt.of_dead (by assumption) (fun _ _ h => .inl h)
      | (simp; done)
      | (refine .inr (.inr ?_); omega)
  case e7 =>
    simp only [Nat.cast_zero, vecHdr, vecPtr, u64Bytes_align hal, hz0]
    simp only [alignBytes, ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append, Nat.cast_zero]; minirust_lookup; try rfl
  case e12 => minirust_lookup; rfl
  all_goals first
    | rfl
    | assumption
    | (unfold LocalAddr; omega)
    | (minirust_lookup; done)
    | (minirust_lookup; rfl)

end MiniRust.Library
