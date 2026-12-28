import MiniRustStd
import MiniRustTools

/-! The bundle of `solve_knapsack_unbounded` and the memory of `u64` arrays. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Knap from "program.json" fn 3 uses SliceLen, FromElem, RangeInclusiveNew, RangeInclusiveNext, VecIndex, RangeNext, U64Max, VecIndexMut, DropVec

/-- The bytes of an array of `u64`. -/
def u64Data (xs : List Int) : Bytes := xs.flatMap fun x => (u64Bytes x).toList

theorem u64Data_length (xs : List Int) : (u64Data xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [u64Data, List.flatMap_cons, List.length_append, u64Bytes_toList_length, List.length_cons] at ih ⊢; omega

theorem u64Data_append (xs ys : List Int) : u64Data (xs ++ ys) = u64Data xs ++ u64Data ys := by
  simp [u64Data]

theorem u64Data_split (xs : List Int) (i : Nat) (h : i < xs.length) :
    u64Data xs = u64Data (xs.take i) ++ (u64Bytes xs[i]).toList ++ u64Data (xs.drop (i + 1)) := by
  have e : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by simp
  have e' := congrArg u64Data e
  rw [u64Data_append] at e'
  rw [e', List.append_assoc]; rfl

theorem u64Data_set (xs : List Int) (i : Nat) (h : i < xs.length) (v : Int) :
    u64Data (xs.set i v) = u64Data (xs.take i) ++ (u64Bytes v).toList ++ u64Data (xs.drop (i + 1)) := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left h, u64Data_append, List.append_assoc]; rfl

theorem u64Data_zeros (n : Nat) : u64Data (List.replicate n 0) = List.replicate (8 * n) (.Init 0 none) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, show 8 * (n + 1) = 8 + 8 * n by omega, ← List.replicate_append_replicate, ← ih]
    simp only [u64Data, List.flatMap_cons]
    rfl

end AV0029
