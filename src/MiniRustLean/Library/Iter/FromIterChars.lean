import MiniRustLean.Library.Iter.FromIterCharsStart
import MiniRustLean.Library.Iter.FromIterCharsRest

/-!
# `Vec::<char>::from_iter(chars)`

An ASCII string of any length, the empty one included.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

attribute [local minirust_unfold] FromIterChars.c0 FromIterChars.c1 FromIterChars.c2 FromIterChars.c3 FromIterChars.c4

/- The constants of the bundle (sizes, the element type), unfolded by symbolic execution. -/
attribute [local minirust_unfold] ExtendChars.c0 ExtendChars.c1 ExtendChars.c2 ExtendChars.c3 ExtendChars.c4 ExtendChars.c5

/-- `minirust_call2` for a callee that reads a local `Vec`: a side condition that looks the local up may need its
header unfolded to the bytes the executor wrote. -/
local macro "minirust_call_vec " h:term " entering " k:num : tactic => `(tactic| (
    minirust_split_allocs $k
    apply Reaches.call
    case hd => minirust_depth_le
    case summary =>
      apply $h <;> try minirust_call_side
      all_goals first
        | minirust_call_side
        | (simp only [vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
            List.append_nil]; minirust_call_side)
    intro _ hexit
    first | unfold CallExit at hexit | unfold CallExitZ at hexit
    obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
    subst hm
    have hnoheap := CallExit.junk_noHeap hjunk))

set_option hygiene false in
/-- The new buffer among the allocations of the call that made it. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine ⟨by omega, by omega, ?_, (by first | assumption | exact ⟨by omega, by omega, by omega⟩), by omega⟩
      show (_ : Option Allocation) = _
      minirust_lookup
      first | done | assumption))



set_option hygiene false in
/-- The typed character through the function's own writes. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | exact TypedBytes.at (by assumption) _
      | (simp only [List.length_cons, List.length_drop, List.length_append, List.length_nil]; omega))

/-- The leak condition over the function's own writes, down to `h`. -/
local macro "from_new " h:term : tactic => `(tactic| (
      repeat first
        | with_reducible refine NewBut.append_in ?_ ?_
        | (with_reducible refine NewBut.set_live (.inl ?_) ?_; (on_goal 1 => (simp [fromSlots] <;> fail)))
        | (with_reducible refine NewBut.set_live (.inr (.inr ⟨?_, ?_⟩)) ?_; (on_goal 1 => (first | rfl | assumption)); (on_goal 1 => (simp <;> fail)))
        | (with_reducible refine NewBut.set_dead ⟨?_, ?_⟩ ?_; (on_goal 1 => rfl); (on_goal 1 => rfl))
        | (with_reducible refine NewBut.set_live (.inr (.inl ?_)) ?_; (on_goal 1 => omega))
        | (with_reducible refine NewBut.mono ?_ ?_ $h; (on_goal 1 => (simp [fromSlots] <;> fail)); (on_goal 1 => (intro i hi; first | exact hi | (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi ⊢; revert hi; clear * -; tauto))))
      all_goals
        try simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
        repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (apply NewIn.of_dead; assumption)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)
        | (refine NewIn.of_callJunk (by assumption) ?_ ?_
           · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
           · intro i hi; simp [hi])))

theorem fromIterChars_nil (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterChars.Names) (hb : FromIterChars.Body prog ns) (hp : FromIterChars.Ptrs fp ns)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (ks : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot pre r raddr 24 8) (hr : LocalAddr raddr 8 24)
    (sp : Int) (hs0 : 0 < sp) (hs1 : sp < U64_MOD)
    (x0 x1 : Int) (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 16) (acc : List Access) (c : Nat) :
    Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 4 none) 0).toArray cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes ks sp ++ ptrBytes ks sp).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 (FromIterChars.Vec_from_iter ns) 22 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hal4 : ElemAlign 4 := .inr (.inr (.inl rfl))
  minirust_facts
  simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [CharsNext.Chars_next]
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
    charsNext_none_summary o prog gp fp vp ns.CharsNext h_CharsNext p_CharsNext p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ (pre.length + 1) x1 .Stack (some (ks, sp))
  simp only [vecPtr, vecAddr, ptrBytes, List.cons_append, List.nil_append] at hC
  minirust_call2 hC entering 2
  clear hC
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecNew.Vec_new]
  minirust_call2 (vecNew_summary o prog gp fp vp ns.VecNew 4 h_VecNew p_VecNew hal4) entering 1
  simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 48 then minirust_exit


/-- **`Vec::<char>::from_iter(chars)`** (`SpecFromIterNested`), the iterator over an ASCII string. -/
theorem fromIterChars_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterChars.Names) (hb : FromIterChars.Body prog ns) (hp : FromIterChars.Ptrs fp ns)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (ks : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot pre r raddr 24 8) (hr : LocalAddr raddr 8 24) (hkr : ks ≠ r)
    (sa : Int) (als : Nat) (kks : AllocationKind) (sl sr : Bytes) (cs : List Int) (hcs : ∀ v ∈ cs, 0 ≤ v ∧ v < 128)
    (hS : pre[ks]? = some ⟨(sl ++ (asciiBytes cs ++ sr)).toArray, sa, als, kks, true, ()⟩)
    (has : LocalAddr sa 1 (sl.length + cs.length + sr.length)) (hle : sl.length + cs.length + sr.length < TWO_POW_63)
    (hN : 8 * cs.length + 16 ≤ VEC_BYTES_MAX)
    (x0 x1 : Int) (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 16) (acc : List Access) (c : Nat) :
    Reaches o (CharsPost prog gp fp vp pre r raddr cs cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes ks (sa + sl.length) ++ ptrBytes ks (sa + sl.length + cs.length)).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 (FromIterChars.Vec_from_iter ns) 22 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨-, has1, has2⟩ := id has
  cases cs with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, Int.add_zero] at has2 ⊢
    refine (fromIterChars_nil o prog gp fp vp ns hb hp pre k hk ks cf callers nb ub r raddr out hslot hr (sa + sl.length) (by omega) (by omega)
      x0 x1 h0 h1 acc c).mono (fun m h => ?_) (fun _ _ h => h)
    obtain ⟨junk, accs, chs, hj, rfl⟩ := h
    exact ⟨0, none, [], [], by simp, by simp, by simp [charsBytes], by simp, by simp, junk, accs, chs,
      fun j a h => .inl (hj a (List.mem_of_getElem? h)), ⟨⟨rfl, rfl⟩, by simp⟩, rfl⟩
  | cons v cs =>
    obtain ⟨hv0, hv1⟩ := hcs v (by simp)
    simp only [List.length_cons] at has hle hN
    have hl : (asciiBytes cs ++ sr).length = cs.length + sr.length := by simp [asciiBytes]
    have hS1 : pre[ks]? = some ⟨(sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: (asciiBytes cs ++ sr)).toArray, sa, als, kks, true, ()⟩ := hS
    have hS2 : pre[ks]? = some ⟨((sl ++ [(.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance)]) ++ (asciiBytes cs ++ sr)).toArray, sa, als, kks, true, ()⟩ := by rw [hS1]; simp
    have hsl : (sl ++ [(.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance)]).length = sl.length + 1 := by simp
    have e : sa + sl.length + ((v :: cs).length : Nat) = sa + sl.length + (cs.length + 1) := by simp only [List.length_cons]; push_cast; omega
    rw [e]
    refine Reaches.of_depth (d := callers.length + 2) (by simp only [soloMachine, callFrame1, minirust_depth]) ?_
    refine ReachesF.bind (ReachesF.floor (fromIterChars_start o prog gp fp vp ns hb hp pre k hk ks cf callers nb ub r raddr out sa als kks sl
      (asciiBytes cs ++ sr) v cs.length _ hS1 (by rw [hl, show sl.length + 1 + (cs.length + sr.length) = sl.length + (cs.length + 1) + sr.length by omega]; exact has)
      (by omega) (by omega) rfl hv0 hv1 (cs.length + 1) (by omega) (by omega) hslot hr hkr x0 x1 h0 h1 acc c)
      (by simp only [soloMachine, callFrame1, minirust_depth]; omega)) ?_
    rintro m1 ⟨cap, hc4, hcM, hm1⟩
    refine ReachesF.floor (fromIterChars_rest o prog gp fp vp ns hb hp pre k hk ks cf callers nb ub r raddr out hslot hr hkr sa als kks sl sr v cs
      (fun v h => hcs v (List.mem_cons_of_mem _ h)) hv0 hv1 hS2
      (by rw [hsl, show sl.length + 1 + cs.length + sr.length = sl.length + (cs.length + 1) + sr.length by omega]; exact has)
      (by rw [hsl]; omega) (by omega) _ _ (by rw [hsl]; push_cast; omega) (by omega) cap hc4 hcM m1 hm1) ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := hm1
    simp only [soloMachine, minirust_depth]; omega

end MiniRust.Library
