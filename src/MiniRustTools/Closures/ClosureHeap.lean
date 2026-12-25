import MiniRustTools.Closures.Closure
import MiniRustTools.Calls.Memory

/-!
# A fold whose accumulator owns heap memory

`FoldClosureTo` (`MiniRustTools/Closures/Closure.lean`) states what a fold closure does as a relation between two memories known to the
caller. An accumulator that owns memory (`acc.push(x)` on a `Vec`) does not fit: its buffer is allocated during the fold, at an
index and an address nobody knows beforehand, and freed when it grows. Here the accumulator is described by a predicate:

* `Own A a ids`: in the memory `A` the bytes `a` are the accumulator, and it owns the allocations `ids`;
* `HeapStep`: how a memory changes in a call that takes an accumulator owning `ids` and returns one owning `ids'`: what is
  neither owned nor the return place stays, an allocation of `ids` that is not in `ids'` is dead, a new one is dead or in `ids'`;
* `FoldClosureH`: the closure takes an accumulator with `Own` to one with `Own'`, in every memory that starts with the caller's
  `pre`; the environment does not change;
* `FoldRowH`: a row of such calls, one per item, with a predicate `Own i` before the call on item `i`.
-/

namespace MiniRust

/-- What an accumulator is: its bytes and the allocations it owns, in a memory. -/
abbrev Owns := List Allocation → Bytes → List Nat → Prop

/-- **The memory `E` becomes `A` in a call that takes over the allocations `ids` and leaves `ids'`** (return place `r`): every
allocation of `E` that is neither `r` nor in `ids` stays; one of `ids` that is not in `ids'` is freed; a new one is a dead local
or in `ids'`, or was allocated and freed on the heap in between. -/
structure HeapStep (E A : List Allocation) (r : Nat) (ids ids' : List Nat) : Prop where
  le : E.length ≤ A.length
  keep : ∀ i, i < E.length → i ≠ r → i ∉ ids → A[i]? = E[i]?
  sub : ∀ i ∈ ids', i ∈ ids ∨ E.length ≤ i
  dead : ∀ i a, (i ∈ ids ∨ E.length ≤ i) → i ∉ ids' → A[i]? = some a → a.live = false

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- A return from a call that takes `ids` over and leaves the accumulator `Own'` in the return place `r`. -/
def CallExitOwn (E : List Allocation) (r : Nat) (raddr : Int) (A : VTy) (ids : List Nat) (Own' : Owns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String)
    (m : Machine BasicMemory) : Prop :=
  ∃ (M : List Allocation) (a' : Bytes) (ids' : List Nat) (acc : List Access) (c : Nat),
    HeapStep E M r ids ids' ∧ Own' M a' ids' ∧ a'.length = A.sz ∧ r ∉ ids' ∧
    M[r]? = some ⟨a'.toArray, raddr, A.al, .Stack, true, ()⟩ ∧
    m = soloMachine prog gp fp vp M acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c

/-- **The closure `n` of a fold whose accumulator owns memory**: on an accumulator that is `Own` and the item `x`, in every
memory that starts with `pre`, with the environment `eb` (at `ke`, behind `pre`), it returns one that is `Own'`. -/
def FoldClosureH (n : FnName) (es ea : Nat) (A X : VTy) (eb x : Bytes) (pre : List Allocation) (Own Own' : Owns) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn3 A.ty (mutRefTy es ea) A.ty X.ty ls bl st ∧ FnIn prog n f ∧
  ∀ (E : List Allocation) (a : Bytes) (ids : List Nat) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind),
    E.length = k → E.take pre.length = pre → Own E a ids → (∀ i ∈ ids, pre.length ≤ i ∧ i < k) →
    pre.length ≤ r → r ∉ ids → RetSlot E r raddr A.sz A.al → LocalAddr raddr A.al A.sz →
    LocalAddr x0 A.al A.sz → LocalAddr x1 8 8 → LocalAddr x2 A.al A.sz → LocalAddr x3 X.al X.sz →
    pre.length ≤ ke → ke ≠ r → ke ∉ ids → E[ke]? = some ⟨eb.toArray, ae, ab, kd, true, ()⟩ → ae % ea = 0 →
    LocalAddr ae 1 eb.length →
    Reaches o (CallExitOwn prog gp fp vp E r raddr A ids Own' cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (E ++ [⟨Array.replicate A.sz .Uninit, x0, A.al, .Stack, true, ()⟩,
            ⟨(ptrBytes ke ae).toArray, x1, 8, .Stack, true, ()⟩,
            ⟨a.toArray, x2, A.al, .Stack, true, ()⟩,
            ⟨x.toArray, x3, X.al, .Stack, true, ()⟩])
        acc (callFrame3 f st k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c)

/-- **The calls of a fold over `j` items**, `g i`, `g (i + 1)`, …: before the call on item `i` the accumulator is `Own i`. -/
def FoldRowH (n : FnName) (es ea : Nat) (A X : VTy) (g : Nat → Bytes) (eb : Bytes) (pre : List Allocation) (Own : Nat → Owns)
    (i j : Nat) : Prop :=
  ∀ q, i ≤ q → q < i + j → (∃ vx, TypedAt pre X.ty vx (g q)) ∧
    FoldClosureH o prog gp fp vp n es ea A X eb (g q) pre (Own q) (Own (q + 1))

/-- The accumulator is always a value of its type, and what it is depends on the allocations it owns alone. -/
structure OwnsOk (A : VTy) (Own : Owns) : Prop where
  typed : ∀ M a ids, Own M a ids → ∃ v, TypedAt M A.ty v a
  size : ∀ M a ids, Own M a ids → a.length = A.sz
  live : ∀ M a ids, Own M a ids → ∀ i ∈ ids, ∃ al, M[i]? = some al ∧ al.live = true ∧ al.kind = .Heap
  frame : ∀ M N a ids, Own M a ids → (∀ i ∈ ids, N[i]? = M[i]?) → Own N a ids
end

theorem HeapStep.refl {E : List Allocation} {r : Nat} {ids : List Nat} : HeapStep E E r ids ids where
  le := Nat.le_refl _
  keep := fun _ _ _ _ => rfl
  sub := fun _ hi => .inl hi
  dead := fun i a hi hn ha => by
    rcases hi with hi | hi
    · exact absurd hi hn
    · rw [List.getElem?_eq_none hi] at ha; cases ha

/-- Two calls after each other; the return place of the first is a local of the caller, kept or overwritten by the second. -/
theorem HeapStep.trans {E M A : List Allocation} {r r' : Nat} {i1 i2 i3 : List Nat} (h : HeapStep E M r i1 i2) (h' : HeapStep M A r' i2 i3) :
    A.length ≥ E.length ∧ (∀ i, i < E.length → i ≠ r → i ≠ r' → i ∉ i1 → A[i]? = E[i]?) ∧
    (∀ i ∈ i3, i ∈ i1 ∨ E.length ≤ i) := by
  refine ⟨Nat.le_trans h.le h'.le, fun i hi h1 h2 h3 => ?_, fun i hi => ?_⟩
  · rw [h'.keep i (Nat.lt_of_lt_of_le hi h.le) h2 (fun hc => ?_), h.keep i hi h1 h3]
    rcases h.sub i hc with hc | hc
    · exact h3 hc
    · omega
  · rcases h'.sub i hi with hc | hc
    · exact h.sub i hc
    · exact .inr (Nat.le_trans h.le hc)

end MiniRust
