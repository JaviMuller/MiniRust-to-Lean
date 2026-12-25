import MiniRustStd.Iter.ExtendGrowInv

/-!
# `Vec::<i64>::extend_desugared(iter)` with growth: the way to the loop
-/

namespace MiniRust.Library.ExtendGrow
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

open scoped MiniRust.Rules.NewBuffer MiniRust.Rules.TypedBytesAt MiniRust.Library.Rules.Starts

theorem extendGrow_enter (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : ExtendNext.Body prog ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) (hp : ExtendNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0) (pb : List Allocation)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 : Nat)
    (hP : Starts pb pre) (hbv : pb.length ≤ kv) (hbb : pb.length ≤ kb0) (hvk : kv < k) (hvb : kv ≠ kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (x0 x1 x2 : Int) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 isz) (acc : List Access) (c : Nat)
    (ib : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pre (mapV mf isz).ty vI ib)
    (cap len : Nat) (ab : Int) (d : Bytes)
    (hv : pre[kv]? = some ⟨(vecHdr cap (ptrBytes kb0 ab) len).toArray, av, 8, kd, true, ()⟩)
    (hB : pre[kb0]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩) (hdl : d.length = 8 * cap) (hab : LocalAddr ab 8 (8 * cap)) :
    Reaches o (fun m => ∃ a3 a6 a32 a34 a35, ExtAddrs isz x0 x1 x2 a3 a6 a32 a34 a35 ∧ ExtHead prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out x0 x1 x2 a3 a6 a32 a34 a35 ib cap len (d.take (8 * len)) m) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kv av).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨ib.toArray, x2, 8, .Stack, true, ()⟩])
        acc ({ func := ExtendNext.Vec_extend_desugared ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨22⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  subst hk
  minirust_open hb hp
  obtain ⟨hav0, hav1, hav2⟩ := id hav
  obtain ⟨hab0, hab1, hab2⟩ := id hab
  have hpv : kv < pre.length := by omega
  have hvs : Unit → _ := fun _ => hv
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hv
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  subst hib
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  try dsimp only [mapV] at *
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_block 1 0
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨_, _, _, _, _, ?_, _, _, _, kb0, ab, d, [], rfl, ?_, .inl rfl, rfl, ?_, ?_, ?_, ?_⟩
  · constructor <;> first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> omega)
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · constructor
    case hpre => intro i hi _ _; minirust_lookup
    case hv => minirust_lookup; exact hvs ()
    case hB => minirust_lookup; exact hB
    case hdl => exact hdl
    case hab => exact hab
    case hkb => exact .inl rfl
    case hkbl => simp only [List.length_append, List.length_cons, List.length_nil]; omega
    case hidk => intro i hi; cases hi
    case hids => intro i hi; cases hi
  · constructor <;> first
      | (unfold RetSlot; minirust_lookup; (try rfl); done)
      | (minirust_lookup; (try rfl); done)
  · minirust_lookup; try rfl
  · refine NewBut.append_in (fun i a h1 h2 h3 => ?_) ?_
    · have := (List.getElem?_eq_some_iff.mp h3).1; omega
    · simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
      repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (simp only [extSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, true_or, or_true]; done)
        | (simp only [extSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, true_or, or_true]; omega)

end MiniRust.Library.ExtendGrow
