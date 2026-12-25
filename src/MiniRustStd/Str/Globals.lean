import MiniRustStd.Bundles.StrWide
import MiniRustStd.Common

/-!
# Constants of the `str` functions in memory

A global of the program, as a function that names it reads it.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- A global in memory, as the constant `n` reads it. -/
def GlobalIn (gp : Map GlobalName (ThinPointer BasicProvenance)) (A : List Allocation) (r : Nat) (n : GlobalName) (bs : Bytes) : Prop :=
  ∃ (k : Nat) (a : Int) (al : Align), List.lookup n gp = some ⟨a, some (⟨k⟩, ())⟩ ∧ A[k]? = some ⟨bs.toArray, a, al, .Global, true, ()⟩ ∧ LocalAddr a 1 bs.length ∧ k ≠ r

/-- The message of `windows`'s `expect`. -/
def windowsMsg : Bytes := strBytes [119, 105, 110, 100, 111, 119, 32, 115, 105, 122, 101, 32, 109, 117, 115, 116, 32, 98, 101, 32, 110, 111, 110, 45, 122, 101, 114, 111]

theorem GlobalIn.append {gp : Map GlobalName (ThinPointer BasicProvenance)} {A : List Allocation} {r r' : Nat} {n : GlobalName} {bs : Bytes}
    (h : GlobalIn gp A r n bs) (hr : r' = r ∨ A.length ≤ r') (L : List Allocation) : GlobalIn gp (A ++ L) r' n bs := by
  obtain ⟨k, a, al, h1, h2, h3, h4⟩ := h
  have hk : k < A.length := (List.getElem?_eq_some_iff.mp h2).1
  exact ⟨k, a, al, h1, by rw [List.getElem?_append_left hk]; exact h2, h3, by omega⟩

theorem GlobalIn.set {gp : Map GlobalName (ThinPointer BasicProvenance)} {A : List Allocation} {r kb : Nat} {n : GlobalName} {bs : Bytes}
    (h : GlobalIn gp A r n bs) (hb : ∀ e, A[kb]? = some e → e.kind = .Stack) (e : Allocation) : GlobalIn gp (A.set kb e) r n bs := by
  obtain ⟨k, a, al, h1, h2, h3, h4⟩ := h
  refine ⟨k, a, al, h1, ?_, h3, h4⟩
  rw [List.getElem?_set_ne]
  · exact h2
  · intro e; subst e; have := hb _ h2; simp at this

namespace Rules.GlobalIn

/-- For `open scoped MiniRust.Library.Rules.GlobalIn`: a callee reads a global of its caller's memory. -/
scoped macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine GlobalIn.append (by assumption) (.inr ?_) _
      first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | omega))

end Rules.GlobalIn

end MiniRust.Library
