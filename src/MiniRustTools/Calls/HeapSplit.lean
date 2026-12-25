import MiniRustTools.Calls.Basic
import MiniRustTools.Calls.Lookup

/-!
# A callee's new heap allocation, as an allocation of the caller

`CallExitH` describes the allocations that a call made as one list `junk` with the new heap allocation `kh` somewhere
in it. A caller that goes on to read or write the new memory takes the list apart (`CallJunk.split`): the dead
allocations before it, the allocation itself, the dead ones after it; the executor then treats it like one of the
caller's own (`minirust_store` for its writes), and `minirust_junk_split` proves the caller's leak condition at
the end.
-/

namespace MiniRust

/-- The allocations `junk` that a call made with its new heap allocation `kh` (`CallJunk n [kh] junk`, `MiniRustTools/Calls/Heap.lean`),
split at `kh`: dead stack allocations `j₁`, the allocation `x` itself, dead stack allocations `j₂`. -/
theorem CallJunk.split {n : Nat} {A junk : List Allocation} {kh : Nat} {x : Allocation}
    (h : CallJunk n [kh] junk) (hA : A.length = n) (hp : (A ++ junk)[kh]? = some x) (hk : n ≤ kh) :
    ∃ j₁ j₂ : List Allocation, junk = j₁ ++ x :: j₂ ∧ kh = n + j₁.length ∧
      (∀ a ∈ j₁, a.live = false ∧ a.kind = .Stack) ∧ ∀ a ∈ j₂, a.live = false ∧ a.kind = .Stack := by
  subst hA
  rw [List.getElem?_append_right hk] at hp
  obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp hp
  have hj : junk = junk.take (kh - A.length) ++ x :: junk.drop (kh - A.length + 1) := by
    rw [← hx, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hl : (junk.take (kh - A.length)).length = kh - A.length := by simp; omega
  refine ⟨_, _, hj, by omega, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    rcases h i a (by rw [List.getElem?_take_of_lt (by omega)] at hi; exact hi) with h | ⟨-, h⟩
    · exact h
    · simp at h; omega
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    rw [List.getElem?_drop] at hi
    rcases h _ a hi with h | ⟨-, h⟩
    · exact h
    · simp at h; omega

/-- After `obtain ⟨kn, an, hkn, _, junk, accs, chs, hcj, hpost, rfl⟩ := hexit`: the new heap allocation as one of the
caller's allocations, between dead ones; `hkn` becomes the equation `kn = …` that gives its index (`subst hkn` once
the memory is named). -/
macro "minirust_split_new " hcj:ident hpost:ident hkn:ident : tactic => `(tactic| (
    have hsplit := CallJunk.split $hcj (by simp) $hpost (by simpa using $hkn)
    clear $hcj $hpost $hkn
    obtain ⟨j₁, j₂, rfl, $hkn, hd₁, hd₂⟩ := hsplit
    simp at $hkn:ident
    have hnoheap₁ := CallExit.junk_noHeap hd₁
    have hnoheap₂ := CallExit.junk_noHeap hd₂))

/-- A write behind the head of a list. -/
theorem List.set_cons_of_pos {α : Type _} {a x : α} {l : List α} {i : Nat} (h : 0 < i) :
    (a :: l).set i x = a :: l.set (i - 1) x := by
  cases i with
  | zero => omega
  | succ i => simp

/-- A write at the head of a list, at an index that is `0` by a hypothesis. -/
theorem List.set_cons_of_eq_zero {α : Type _} {a x : α} {l : List α} {i : Nat} (h : i = 0) :
    (a :: l).set i x = x :: l := by subst h; rfl

/-- `minirust_lookup` for a store: the write to `l[i]` is moved to the part of `l` that holds `i`. -/
macro "minirust_store" : tactic => `(tactic|
  simp (disch := minirust_lookup_disch) only [List.set_append_left, List.set_append_right, List.set_cons_of_pos,
    List.set_cons_of_eq_zero, List.length_append, List.length_cons, List.length_set, List.length_nil])

/-- `minirust_call`'s discharger for a callee's lookup of such an allocation: behind other calls' dead allocations, at
an index that is a sum. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      show (_ : Option Allocation) = _
      minirust_lookup
      (try rfl)
      done))

/-- The leak condition of a caller whose allocations contain a callee's new heap allocation (`minirust_split_new`). -/
macro "minirust_junk_split" : tactic => `(tactic| (
    simp only [CallJunk.append_iff, CallJunk.cons_iff, CallJunk.nil, and_true, true_and, reduceCtorEq, false_and, or_false,
      and_false, false_or, List.mem_singleton]
    repeat' apply And.intro
    all_goals first
      | assumption
      | (apply CallJunk.of_dead; assumption)
      | ((try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set]); omega)))

end MiniRust
