import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Closures.Closure

/-!
# Functions of two arguments that change the memory, as a relation

`HeapRun` says of a function `f(&mut _, _)` without a result: called in the memory `pre`, it leaves the memory `E i` and the new heap
allocations `N i`, for some `i` with `G i` (the index is the new allocations' ids and addresses, which the callee chooses). A function that only
prepares the arguments of another one is proved once from `HeapRun` of the callee, whatever the callee does to the memory
(`MiniRustStd/Vec/Extend.lean`: with spare capacity, with a new buffer, with no elements).
-/

namespace MiniRust

/-- The allocations `N`, each with its id, lie in `A`. -/
def News (N : List (Nat × Allocation)) (A : List Allocation) : Prop := ∀ x ∈ N, A[x.1]? = some x.2

theorem News.nil {A : List Allocation} : News [] A := fun _ h => absurd h List.not_mem_nil

/-- New allocations are found again after changes to the allocations before them and with others behind. -/
theorem News.frame {N : List (Nat × Allocation)} {A A' J : List Allocation} (J' : List Allocation) (h : News N (A ++ J)) (hl : A'.length = A.length)
    (hN : ∀ x ∈ N, A.length ≤ x.1) : News N (A' ++ (J ++ J')) := by
  intro x hx
  have h1 := h x hx
  rw [List.getElem?_append_right (hN x hx)] at h1
  rw [List.getElem?_append_right (hl ▸ hN x hx), hl]
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
  exact h1

/-- `News.frame` for a list `B` of any form that has `J` at the same place. -/
theorem News.shift {N : List (Nat × Allocation)} {A J B : List Allocation} (h : News N (A ++ J)) (hN : ∀ x ∈ N, A.length ≤ x.1)
    (hB : ∀ j, j < J.length → B[A.length + j]? = J[j]?) : News N B := by
  intro x hx
  have h1 := h x hx
  have h2 := hN x hx
  rw [List.getElem?_append_right h2] at h1
  have := hB _ (List.getElem?_eq_some_iff.mp h1).1
  rw [Nat.add_sub_cancel' h2] at this
  rw [this, h1]

/-- The leak condition of a caller whose last call left new heap allocations (`h : CallJunk …`): the other allocations are dead. -/
macro "minirust_heap_junk " h:ident : tactic => `(tactic| (
    simp only [CallJunk.append_iff, CallJunk.cons_iff, CallJunk.nil, and_true, true_and, reduceCtorEq, false_and, or_false,
      and_false, false_or]
    repeat' apply And.intro
    all_goals first
      | (apply CallJunk.of_dead; assumption)
      | (refine CallJunk.of_eq $h ?_
         simp only [List.length_append, List.length_cons, List.length_nil, List.length_set]
         try omega)))

theorem getElem?_cons_pos {α : Type} {a : α} {l : List α} {i : Nat} (h : 0 < i) : (a :: l)[i]? = l[i - 1]? := by
  cases i with
  | zero => omega
  | succ i => rfl

/-- `News.shift`'s lookup: `j` places into the last part of the list. -/
macro "minirust_heap_shift" : tactic => `(tactic| (
    intro j hj
    simp (disch := minirust_lookup_disch) only
      [List.getElem?_append_left, List.getElem?_append_right, getElem?_cons_pos, List.length_append, List.length_cons, List.length_nil, List.length_set]
    try (congr 1; omega)))

/-- `CallExitH` without new heap allocations is `CallExit`. -/
theorem CallExitH.callExit {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {ra : Nat}
    {res : Array (AbstractByte BasicProvenance)} {post : List Allocation → Prop} {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)}
    {nb : BbName} {out : String} {m : Machine BasicMemory} (h : CallExitH prog gp fp vp pre r raddr ra res [] post cf callers nb out m) :
    CallExit prog gp fp vp pre r raddr ra res cf callers nb out m := by
  obtain ⟨junk, acc, c, hj, -, rfl⟩ := h
  refine ⟨junk, acc, c, ?_, rfl⟩
  intro a ha
  obtain ⟨j, hj'⟩ := List.getElem?_of_mem ha
  rcases hj j a hj' with h | ⟨-, h⟩
  · exact h
  · exact absurd h List.not_mem_nil

theorem CallExit.exitH {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {ra : Nat}
    {res : Array (AbstractByte BasicProvenance)} {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)}
    {nb : BbName} {out : String} {m : Machine BasicMemory} (h : CallExit prog gp fp vp pre r raddr ra res cf callers nb out m) :
    CallExitH prog gp fp vp pre r raddr ra res [] (News []) cf callers nb out m := by
  obtain ⟨junk, acc, c, hj, rfl⟩ := h
  exact ⟨junk, acc, c, CallJunk.of_dead hj, News.nil, rfl⟩

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **`f(b1, b2)` without a result, called in the memory `pre`, leaves `E i` and the new heap allocations `N i`** for some `i` with `G i`, from any
frame, with any allocations `L` behind `pre` and a return place that is none of `ts`. The first argument has 8 bytes, the second `s2`. -/
def HeapRun {I : Type} (f : Function) (st s2 : Nat) (b1 b2 : Bytes) (ts : List Nat) (pre : List Allocation) (G : I → Prop) (E : I → List Allocation)
    (N : I → List (Nat × Allocation)) : Prop :=
  ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    (pre ++ L).length = k → r ∉ ts → RetSlot (pre ++ L) r raddr 0 1 → LocalAddr raddr 1 0 →
    LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 s2 →
    Reaches o (fun m => ∃ i, G i ∧ (∀ x ∈ N i, k ≤ x.1) ∧
        CallExitH prog gp fp vp (E i ++ L) r raddr 1 #[] ((N i).map (·.1)) (News (N i)) cf callers nb out m)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨b1.toArray, x1, 8, .Stack, true, ()⟩, ⟨b2.toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 f st k x0 x1 x2 nb ub r raddr :: cf :: callers) out c)

/-- The memories `E i` have the allocations of `pre`, changed at most at the ids `ts`. -/
def Touches {I : Type} (ts : List Nat) (pre : List Allocation) (G : I → Prop) (E : I → List Allocation) : Prop :=
  (∀ t ∈ ts, t < pre.length) ∧ ∀ i, G i → (E i).length = pre.length ∧ ∀ j, j ∉ ts → (E i)[j]? = pre[j]?
end

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

theorem HeapRun.append {I : Type} {f : Function} {st s2 : Nat} {b1 b2 : Bytes} {ts : List Nat} {pre : List Allocation} {G : I → Prop}
    {E : I → List Allocation} {N : I → List (Nat × Allocation)} (h : HeapRun o prog gp fp vp f st s2 b1 b2 ts pre G E N) (L : List Allocation) :
    HeapRun o prog gp fp vp f st s2 b1 b2 ts (pre ++ L) G (fun i => E i ++ L) N := by
  intro L' k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7
  have := h (L ++ L') k r raddr x0 x1 x2 acc cf callers nb ub c out (by simpa using h1) h2 (by simpa using h3) h4 h5 h6 h7
  simpa only [List.append_assoc] using this

/-- A run may be said to touch more than it does. -/
theorem HeapRun.mono {I : Type} {f : Function} {st s2 : Nat} {b1 b2 : Bytes} {ts ts2 : List Nat} {pre : List Allocation} {G : I → Prop}
    {E : I → List Allocation} {N : I → List (Nat × Allocation)} (h : HeapRun o prog gp fp vp f st s2 b1 b2 ts pre G E N)
    (hs : ∀ t ∈ ts, t ∈ ts2) : HeapRun o prog gp fp vp f st s2 b1 b2 ts2 pre G E N :=
  fun L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 => h L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 fun hr => h2 (hs r hr)

/-- `HeapRun` as a summary for `minirust_call_h`: the callee's return place lies behind the memory it changes. -/
theorem HeapRun.call {I : Type} {f : Function} {st s2 : Nat} {b1 b2 : Bytes} {ts : List Nat} {pre : List Allocation} {G : I → Prop}
    {E : I → List Allocation} {N : I → List (Nat × Allocation)} (h : HeapRun o prog gp fp vp f st s2 b1 b2 ts pre G E N)
    (hts : ∀ t ∈ ts, t < pre.length) :
    ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr 0 1 → LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 s2 →
      Reaches o (fun m => ∃ i, G i ∧ (∀ x ∈ N i, k ≤ x.1) ∧
          CallExitH prog gp fp vp (E i ++ L) r raddr 1 #[] ((N i).map (·.1)) (News (N i)) cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨b1.toArray, x1, 8, .Stack, true, ()⟩, ⟨b2.toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 f st k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2
  exact h L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 fun hr => by have := hts r hr; omega

theorem Touches.append {I : Type} {ts : List Nat} {pre : List Allocation} {G : I → Prop} {E : I → List Allocation}
    (h : Touches ts pre G E) (L : List Allocation) : Touches ts (pre ++ L) G (fun i => E i ++ L) := by
  refine ⟨fun t ht => by have := h.1 t ht; simp only [List.length_append]; omega, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 i hi
  refine ⟨by simp only [List.length_append, h1], fun j hj => ?_⟩
  rw [List.getElem?_append, List.getElem?_append, h1, h2 j hj]

end MiniRust
