import MiniRustLean.Library.Iter.FromIterChars
import MiniRustLean.Library.Str.Chars

/-!
# `s.chars().collect::<Vec<char>>()`

`Iterator::collect` over `str::chars`, for an ASCII string.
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

/-- The exit's bytes, written differently. -/
private theorem CallExitH.of_bytes' {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {al : Nat}
    {b b' : Array (AbstractByte BasicProvenance)} {ids : List Nat} {post : List Allocation → Prop}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (h : CallExitH prog gp fp vp pre r raddr al b ids post cf callers nb out m) (e : b = b') :
    CallExitH prog gp fp vp pre r raddr al b' ids post cf callers nb out m := e ▸ h

/-- **`s.chars().collect::<Vec<char>>()`** of an ASCII string: the `Vec` of its characters. -/
theorem collectChars_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CollectChars.Names) (hb : CollectChars.Body prog ns) (hp : CollectChars.Ptrs fp ns)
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
        acc (callFrame1 (CollectChars.Chars_collect ns) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  obtain ⟨-, has1, has2⟩ := id has
  minirust_facts
  simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [FromIterChars.Vec_from_iter]
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ a0 a1 a2 a3 a4 a5 a6 =>
    fromIterChars_summary o prog gp fp vp ns.FromIterChars h_FromIterChars p_FromIterChars p₁ k₁ a0 ks cf₁ cs₁ nb₁ ub₁ r₁ s₁ o₁ a1 a2 a3 sa als kks sl sr cs hcs a4
      has hle hN y0 y1 a5 a6 acc₁ c₁
  minirust_call_h hC entering 2
  clear hC
  obtain ⟨cap, p, d, ids, hc1, hc2, hd, hge, hp2, junk, accs, chs, hcj, ⟨hBf, hdead⟩, rfl⟩ := hexit
  simp only [List.length_append, List.length_cons, List.length_nil] at hge
  have hp3 : ∀ kb ab, p = some (kb, ab) → pre.length + 17 ≤ kb := fun kb ab h => by have := hge kb (hp2 kb ab h).1; omega
  rcases p with _ | ⟨kb, ab⟩ <;>
  · (try obtain ⟨-, hab0, hab1, hab2⟩ := hp2 _ _ rfl)
    (try have hkb := hp3 _ _ rfl)
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    (try minirust_store)
    minirust_run 48
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨cap, _, d, ids, hc1, hc2, hd, fun i hi => by have := hge i hi; omega, hp2, ?_⟩
    refine CallExitH.of_bytes' ⟨_, _, _, ?_, ⟨hBf.frame ?_, ?_⟩, rfl⟩ ?_
    · (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢)
      minirust_call_junk hcj
    · intro k a h
      have h1 := hp3 k a h
      minirust_lookup
      first | done | rfl | (congr 1; omega)
    · intro i hi hne
      have h1 := hge i hi
      obtain ⟨b, hb1, hb2⟩ := hdead i hi hne
      refine ⟨b, ?_, hb2⟩
      rw [← hb1]
      minirust_lookup
      first | done | rfl | (congr 1; omega)
    · (try simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append])
      minirust_bytes_eq

end MiniRust.Library
