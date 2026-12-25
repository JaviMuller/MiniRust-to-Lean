import MiniRustStd.Slice.Eq

/-!
# `SliceHas` through a caller's memory

A slice's contents in a memory with new and changed allocations.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

theorem SliceHas.append {sz al : Nat} {A : List Allocation} {n : Nat} {xs : List UInt8} (L : List Allocation) :
    ∀ {q : Option (Nat × Int)}, SliceHas sz al A n xs q → SliceHas sz al (A ++ L) n xs q
  | none, h => h
  | some (k, a), ⟨sa, als, kd, sl, sr, h, h'⟩ =>
    ⟨sa, als, kd, sl, sr, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h, h'⟩

theorem SliceHas.set {sz al : Nat} {A : List Allocation} {n : Nat} {xs : List UInt8} {k : Nat} {a : Int} (h : SliceHas sz al A n xs (some (k, a)))
    {kx : Nat} (hne : kx ≠ k) (e : Allocation) : SliceHas sz al (A.set kx e) n xs (some (k, a)) := by
  obtain ⟨sa, als, kd, sl, sr, h, h'⟩ := h
  exact ⟨sa, als, kd, sl, sr, by rw [List.getElem?_set_ne hne]; exact h, h'⟩

namespace Rules.SliceHas

/-- For `open scoped MiniRust.Library.Rules.SliceHas`: a callee takes a slice of its caller's memory. -/
scoped macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      repeat (first
        | assumption
        | refine SliceHas.append _ ?_
        | refine SliceHas.set ?_ (by assumption) _)
      done))

end Rules.SliceHas

end MiniRust.Library
