import MiniRustLean.Proof.CallHeap

/-!
# The memory after a call, as a relation

A function of a `Vec` that may grow (`extend_with`, `insert`) runs the same code after `reserve` whether the buffer is
the caller's or a new one. `CallMem` states that code's result once, over an abstract memory `E`: what the allocations
of the header, the buffer and the return place hold, that the frame's locals and all new allocations are dead, and that
the rest is as in `E`. `CallPost.callExit` turns it into the exit of a summary (`CallExit`) when the buffer lies in the
caller's memory, `CallPost.callExitH` into one with a new heap allocation (`CallExitH`) when it does not.
-/

set_option autoImplicit false

namespace MiniRust

/-- The memory `A` after a call that ran on the memory `E` with its `w` arguments and locals at `k`: the allocations
`kx`, `kb` and the return place `r` hold `H`, `B`, `R`; the locals and everything from `N` on are dead stack
allocations; the rest is as in `E`. -/
def CallMem (E A : List Allocation) (N k w kx kb r : Nat) (H B R : Allocation) : Prop :=
  N ≤ A.length ∧ (∀ i, i < N → i ≠ kx → i ≠ kb → i ≠ r → (i < k ∨ k + w ≤ i) → A[i]? = E[i]?) ∧
  A[kx]? = some H ∧ A[kb]? = some B ∧ A[r]? = some R ∧
  ∀ i a, (k ≤ i ∧ i < k + w ∨ N ≤ i) → A[i]? = some a → a.live = false ∧ a.kind = .Stack

/-- The machine after the call returned into its caller `cf`, its memory given by `CallMem`. -/
def CallPost (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (E : List Allocation) (N k w kx kb r : Nat) (H B R : Allocation) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (m : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (acc : List Access) (c : Nat), CallMem E A N k w kx kb r H B R ∧
    m = soloMachine prog gp fp vp A acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c

/-- The allocations `l`, the first one at index `n`, are dead stack allocations, except those at the indices `ids`. -/
def DeadExcept (n : Nat) (ids : List Nat) (l : List Allocation) : Prop :=
  ∀ (j : Nat) (a : Allocation), l[j]? = some a → (a.live = false ∧ a.kind = .Stack) ∨ n + j ∈ ids

theorem DeadExcept.nil {n : Nat} {ids : List Nat} : DeadExcept n ids [] := by
  intro j a h; simp at h

theorem DeadExcept.cons {n : Nat} {ids : List Nat} {a : Allocation} {l : List Allocation}
    (h : (a.live = false ∧ a.kind = .Stack) ∨ n ∈ ids) (hl : DeadExcept (n + 1) ids l) :
    DeadExcept n ids (a :: l) := by
  rintro (_ | j) b hb
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb; exact h
  · simp only [List.getElem?_cons_succ] at hb
    rw [show n + (j + 1) = n + 1 + j by omega]
    exact hl j b hb

theorem DeadExcept.append {n : Nat} {ids : List Nat} {d l : List Allocation}
    (h : ∀ a ∈ d, a.live = false ∧ a.kind = .Stack) (hl : DeadExcept (n + d.length) ids l) :
    DeadExcept n ids (d ++ l) := by
  intro j b hb
  by_cases hj : j < d.length
  · rw [List.getElem?_append_left hj] at hb
    exact .inl (h b (List.mem_of_getElem? hb))
  · rw [List.getElem?_append_right (by omega)] at hb
    have := hl _ b hb
    rwa [show n + d.length + (j - d.length) = n + j by omega] at this

/-- `minirust_dead_except`: a `DeadExcept` goal over literal allocations and the callees' junk lists. -/
macro "minirust_dead_except" : tactic => `(tactic|
  repeat first
    | exact DeadExcept.nil
    | refine DeadExcept.cons (.inl ⟨rfl, rfl⟩) ?_
    | refine DeadExcept.cons (.inr (by
        first
          | (simp only [List.mem_cons, true_or]; done)
          | (simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))) ?_
    | refine DeadExcept.append (by assumption) ?_)

section
variable {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
  {pre L : List Allocation} {w kx kb r : Nat} {raddr : Int} {ra : Nat} {res : Array (AbstractByte BasicProvenance)}
  {H B : Allocation} {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName}
  {out : String} {m : Machine BasicMemory}

/-- The buffer lies in the caller's memory `pre`. `L`: the callee's locals (the first `w`) and dead allocations. -/
theorem CallPost.callExit
    (h : CallPost prog gp fp vp (pre ++ L) (pre ++ L).length pre.length w kx kb r H B ⟨res, raddr, ra, .Stack, true, ()⟩
      cf callers nb out m) (hL : w ≤ L.length)
    (hLd : ∀ i a, w ≤ i → L[i]? = some a → a.live = false ∧ a.kind = .Stack)
    (hx : kx < pre.length) (hb : kb < pre.length) (hr : r < pre.length) (hxb : kx ≠ kb) (hrx : r ≠ kx) (hrb : r ≠ kb) :
    CallExit prog gp fp vp ((pre.set kb B).set kx H) r raddr ra res cf callers nb out m := by
  obtain ⟨A, acc, c, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := h
  simp only [List.length_append] at h1 h2 h6
  refine ⟨A.drop pre.length, acc, c, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    rw [List.getElem?_drop] at hj
    by_cases hj8 : j < w ∨ L.length ≤ j
    · exact h6 _ a (by omega) hj
    · rw [h2 _ (by omega) (by omega) (by omega) (by omega) (by omega), List.getElem?_append_right (by omega)] at hj
      exact hLd _ a (by omega) hj
  · have : A = ((pre.set kb B).set kx H).set r ⟨res, raddr, ra, .Stack, true, ()⟩ ++ A.drop pre.length := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < pre.length
      · rw [List.getElem?_append_left (by simpa using hi)]
        by_cases e1 : i = r
        · subst e1; rw [List.getElem?_set_self (by simpa using hi), h5]
        · rw [List.getElem?_set_ne (Ne.symm e1)]
          by_cases e2 : i = kx
          · subst e2; rw [List.getElem?_set_self (by simpa using hi), h3]
          · rw [List.getElem?_set_ne (Ne.symm e2)]
            by_cases e3 : i = kb
            · subst e3; rw [List.getElem?_set_self hi, h4]
            · rw [List.getElem?_set_ne (Ne.symm e3), h2 _ (by omega) e2 e3 e1 (by omega), List.getElem?_append_left hi]
      · rw [List.getElem?_append_right (by simpa using hi), List.getElem?_drop]
        congr 1; simp; omega
    exact congrArg (fun X => soloMachine prog gp fp vp X acc _ out c) this

/-- The buffer is a new heap allocation, in `L`. -/
theorem CallPost.callExitH
    (h : CallPost prog gp fp vp (pre ++ L) (pre ++ L).length pre.length w kx kb r H B ⟨res, raddr, ra, .Stack, true, ()⟩
      cf callers nb out m) (hL : w ≤ L.length)
    (hLd : ∀ i a, w ≤ i → pre.length + i ≠ kb → L[i]? = some a → a.live = false ∧ a.kind = .Stack)
    (hx : kx < pre.length) (hb : pre.length + w ≤ kb) (hbL : kb < pre.length + L.length) (hB : B.kind = .Heap)
    (hr : r < pre.length) (hrx : r ≠ kx) :
    CallExitH prog gp fp vp (pre.set kx H) r raddr ra res [kb] (fun allocs => allocs[kb]? = some B)
      cf callers nb out m := by
  obtain ⟨A, acc, c, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := h
  simp only [List.length_append] at h1 h2 h6
  have : A = (pre.set kx H).set r ⟨res, raddr, ra, .Stack, true, ()⟩ ++ A.drop pre.length := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < pre.length
    · rw [List.getElem?_append_left (by simpa using hi)]
      by_cases e1 : i = r
      · subst e1; rw [List.getElem?_set_self (by simpa using hi), h5]
      · rw [List.getElem?_set_ne (Ne.symm e1)]
        by_cases e2 : i = kx
        · subst e2; rw [List.getElem?_set_self hi, h3]
        · rw [List.getElem?_set_ne (Ne.symm e2), h2 _ (by omega) e2 (by omega) e1 (by omega), List.getElem?_append_left hi]
    · rw [List.getElem?_append_right (by simpa using hi), List.getElem?_drop]
      congr 1; simp; omega
  refine ⟨A.drop pre.length, acc, c, ?_, ?_, congrArg (fun X => soloMachine prog gp fp vp X acc _ out c) this⟩
  · intro j a hj
    rw [List.getElem?_drop] at hj
    by_cases e : pre.length + j = kb
    · rw [e, h4] at hj
      cases hj
      exact .inr ⟨hB, by simp [e]⟩
    · by_cases hj8 : j < w ∨ L.length ≤ j
      · exact .inl (h6 _ a (by omega) hj)
      · rw [h2 _ (by omega) (by omega) e (by omega) (by omega), List.getElem?_append_right (by omega)] at hj
        exact .inl (hLd j a (by omega) e (by simpa using hj))
  · show (_ : List Allocation)[kb]? = some B
    rw [← this, h4]

end

end MiniRust
