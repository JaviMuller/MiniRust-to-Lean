import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.Compose

/-!
# The side condition `BoxTarget` at a call

The summaries of `Option<Box<T>>` functions ask that the box points to a live allocation (`BoxTarget sz pre c`).
With this module `minirust_call_side` proves it for the caller's memory: `c` is null, or its target is found from a
`BoxTarget` in the context (and `∀ p, c = some p → k ≠ p.1` for a write to the allocation `k`), or from the allocation's lookup and its `BoxAddr`.
-/

namespace MiniRust

/-- `BoxTarget` of a box whose allocation is known. -/
theorem BoxTarget.of_lookup {A : List Allocation} {sz k : Nat} {a : Int} {d : List (AbstractByte BasicProvenance)} {kd : AllocationKind}
    (h : A[k]? = some ⟨d.toArray, a, 8, kd, true, ()⟩) (ha : BoxAddr a sz) (hd : d.length = sz) : BoxTarget sz A (some (k, a)) :=
  ⟨ha, d, kd, hd, h⟩

/-- A write to another allocation keeps the target. -/
theorem BoxTarget.set {A : List Allocation} {sz k : Nat} {X : Allocation} :
    ∀ {c : Option (Nat × Int)}, BoxTarget sz A c → (∀ p, c = some p → k ≠ p.1) → BoxTarget sz (A.set k X) c
  | none, _, _ => trivial
  | some _, ⟨h, d, kd, hd, hk⟩, hne => ⟨h, d, kd, hd, by rw [List.getElem?_set_ne (hne _ rfl)]; exact hk⟩

macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | exact trivial
      | (repeat (first | apply BoxTarget.append | refine BoxTarget.set ?_ (by assumption))
         assumption)
      | (apply BoxTarget.of_lookup
         · minirust_call_side
         · assumption
         · first | rfl | assumption))

/-- `minirust_call`'s discharger for the lookup of an allocation that an earlier call changed, in the caller's memory with those
changes: `(pre.set i X).set j Y ++ L` at `i`, `j` or another allocation of `pre`. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      rw [List.getElem?_append_left (by (try simp only [List.length_set]); assumption)]
      repeat rw [List.getElem?_set_ne (by first | assumption | exact Ne.symm (by assumption))]
      first
        | assumption
        | (rw [List.getElem?_set_self (by (try simp only [List.length_set]); assumption)]; done)
        | (rw [List.getElem?_set_self (by (try simp only [List.length_set]); assumption)]; rfl)))

end MiniRust
