import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.VecGrowth

/-!
# `TypedAt` and `vecFree` in a larger memory

The memory of a caller is that of its callees without their frames: what `TypedAt` says in the memory `pre` holds in
every memory that extends it, and freeing a buffer in `pre` commutes with the extension. `TypedBeside` is `TypedAt` for
the argument of a function that changes a `Vec`: in every memory that differs from `pre` in the `Vec` only.
-/

namespace MiniRust

theorem TypedAt.append {pre : List Allocation} {ty : Ty} {v : Val BasicMemory}
    {bs : List (AbstractByte BasicProvenance)} (h : TypedAt pre ty v bs) (L : List Allocation) :
    TypedAt (pre ++ L) ty v bs :=
  { h with
    check := fun L' prog acc ipc ths a sy lk gp fp vp so se c => by
      rw [List.append_assoc]; exact h.check (L ++ L') prog acc ipc ths a sy lk gp fp vp so se c }

/-- `bs` is the value `v` of type `ty` in every memory that differs from `pre` at most in the allocation `kx` (of the
`Vec`'s header) and in the buffer `p`. A value without pointers is (`TypedBeside.of_all`), and one whose pointers
lead elsewhere. -/
def TypedBeside (pre : List Allocation) (kx : Nat) (p : Option (Nat × Int)) (ty : Ty) (v : Val BasicMemory)
    (bs : Bytes) : Prop :=
  ∀ A : List Allocation, A.length = pre.length →
    (∀ i, i ≠ kx → (∀ k a, p = some (k, a) → i ≠ k) → A[i]? = pre[i]?) → TypedAt A ty v bs

theorem TypedBeside.of_all {pre : List Allocation} {kx : Nat} {p : Option (Nat × Int)} {ty : Ty}
    {v : Val BasicMemory} {bs : Bytes} (h : ∀ A, TypedAt A ty v bs) : TypedBeside pre kx p ty v bs := fun A _ _ => h A

theorem TypedBeside.self {pre : List Allocation} {kx : Nat} {p : Option (Nat × Int)} {ty : Ty}
    {v : Val BasicMemory} {bs : Bytes} (h : TypedBeside pre kx p ty v bs) : TypedAt pre ty v bs := h pre rfl fun _ _ _ => rfl

theorem TypedBeside.append {pre : List Allocation} {kx : Nat} {p : Option (Nat × Int)} {ty : Ty}
    {v : Val BasicMemory} {bs : Bytes} (h : TypedBeside pre kx p ty v bs) (L : List Allocation) :
    TypedBeside (pre ++ L) kx p ty v bs := by
  intro A hl hA
  rw [← List.take_append_drop pre.length A]
  refine TypedAt.append (h _ (by simp at hl ⊢; omega) fun i h1 h2 => ?_) _
  rcases Nat.lt_or_ge i pre.length with hi | hi
  · rw [List.getElem?_take_of_lt hi, hA i h1 h2, List.getElem?_append_left hi]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none hi]

theorem vecFree_append {A : List Allocation} {al : Nat} {p : Option (Nat × Int)} {d : Bytes}
    (h : ∀ k a, p = some (k, a) → k < A.length) (L : List Allocation) :
    vecFree (A ++ L) al p d = vecFree A al p d ++ L := by
  rcases p with _ | ⟨k, a⟩
  · rfl
  · exact List.set_append_left _ _ (h k a rfl)

theorem VecBuf.lt_length {sz al : Nat} {A : List Allocation} {cap : Nat} {p : Option (Nat × Int)} {d : Bytes}
    (h : VecBuf sz al A cap p d) : ∀ k a, p = some (k, a) → k < A.length := by
  rintro k a rfl
  exact (List.getElem?_eq_some_iff.mp h.2.2.1).1

/-- `minirust_call`'s discharger for a callee's `TypedAt` hypothesis: the caller's, in `pre ++ …`. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      repeat (first | assumption | refine TypedAt.append ?_ _ | refine TypedBeside.append ?_ _)
      done))

end MiniRust
