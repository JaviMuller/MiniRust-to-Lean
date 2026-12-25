import MiniRustStd.Str.WindowsDefs
import MiniRustTools.Calls.Walk

/-!
# `<&str as Pattern>::is_contained_in` for a needle that is not shorter than the haystack

The two are compared.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Library.Rules.SliceHas

attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt
attribute [local minirust_simps] List.drop_eq_nil_of_le Int.natCast_nonneg natCast_lt_zero

/-- **`<&str as Pattern>::is_contained_in`** in a haystack that is not longer than the needle: a comparison. -/
theorem strInStr_long (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StrInStr.Names) (hb : StrInStr.Body prog ns) (hp : StrInStr.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kn : Nat) (pn : Int) (nd : List UInt8) (kh : Nat) (ph : Int) (hs : List UInt8),
      pre.length = k →
      RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 16 → LocalAddr x2 8 16 →
      SliceHas 1 1 pre (nd).length (nd) (some (kn, pn)) → kn ≠ r →
      SliceHas 1 1 pre hs.length hs (some (kh, ph)) → kh ≠ r →
      0 < nd.length → hs.length ≤ nd.length →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if hasSub (nd) hs then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn pn ++ (u64Bytes ((nd).length : Nat)).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ph ++ (u64Bytes hs.length).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (StrInStr._str_is_contained_in ns) 30 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn nd kh ph hs hk hslot hr h0 h1 h2 hN hnr hH hhr hnd hle
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  rw [hasSub_long (List.length_pos_iff.mp hnd) hle]
  simp only [decide_eq_true_eq]
  have hE := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => sliceEq_summary o prog gp fp vp ns.SliceEq .Unsigned 1 h_SliceEq p_SliceEq (.inl rfl)
    pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (kn, pn)) nd.length nd (some (kh, ph)) hs.length hs nd.length hs.length
  simp only [vecPtr, ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append] at hE
  have hn1 := hN.ref.count (by decide)
  have hh1 := hH.ref.count (by decide)
  have hNr := hN.ref
  have hHr := hH.ref
  obtain ⟨na, nal, nkd, nl, NS, nr, hNs, hNl, hNp, -, hNa, -⟩ := hNr
  obtain ⟨ha, hal, hkd, hl, HS, hr2, hHs, hHl, hHp, -, hHa, -⟩ := hHr
  have hnd' : (0 : Int) < nd.length := by omega
  subst hNp hHp
  rcases Nat.lt_or_eq_of_le hle with hlo | hlo
  · have hq : ¬ nd = hs := fun e => by subst e; omega
    rw [if_neg hq]
    have hlo' : (hs.length : Int) < nd.length := by omega
    minirust_facts
    simp only [winFrame, winLocals, winBytes, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
    minirust_walk_at [SliceEq.cmp_eq] hE entering 3
    try rw [if_neg hq]
    minirust_walk_to []
    all_goals minirust_exit
  · generalize hgl : hs.length = l at *
    subst hlo
    minirust_facts
    simp only [winFrame, winLocals, winBytes, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
    minirust_walk_at [SliceEq.cmp_eq] hE entering 3
    by_cases hq : nd = hs
    · rw [if_pos hq]
      minirust_walk_to []
      all_goals minirust_exit
    · rw [if_neg hq]
      minirust_walk_to []
      all_goals minirust_exit

end MiniRust.Library
