import MiniRustStd.Bundles.Step
import MiniRustStd.Iter.CollectRevStep
import MiniRustStd.Iter.CollectStep
import MiniRustTools.Calls.Return
import MiniRustTools.Calls.Walk

/-! W3-0979: `range` and `even`, for any program that holds them, and the lists they return. -/

namespace MiniRust.VGTest.W30979
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

minirust_generic_library Range from "program.json" fn 5 uses RangeStepBy, Collect, RangeInclusiveNew, RangeInclusiveRev, RevStepBy, CollectNext
minirust_generic_library Even from "program.json" fn 3 uses Range

theorem i64Data_map (f : Nat → Int) (l : List Nat) : i64Data (l.map f) = l.flatMap fun i => i64Bytes (f i) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, i64Data_cons, ih, List.flatMap_cons]

/-- The elements of `(a..e).step_by(2)`. -/
def upList (a e : Int) : List Int := (List.range (stepCount a e 1)).map (stepElem a 1)

/-- The number of elements of `(lo..=hi).rev().step_by(2)`. -/
def downCount (lo hi : Int) : Nat := if lo ≤ hi then 1 + (hi - lo).toNat / 2 else 0

/-- The elements of `(e + 1..=a).rev().step_by(2)`. -/
def downList (a e : Int) : List Int := (List.range (downCount (e + 1) a)).map (revElem a 1)

/-- The return of a function that makes a new `Vec<i64>` with the elements `xs`: without a buffer, or with one new allocation behind the caller's. -/
def NewVec (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation) (r : Nat) (raddr : Int) (xs : List Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (m : Machine BasicMemory) : Prop :=
  (xs = [] ∧ CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 8 none) 0).toArray cf callers nb out m) ∨
  ∃ (kn : Nat) (an : Int) (cap n : Nat) (d : Bytes), pre.length ≤ kn ∧ (0 < cap ∧ xs.length = n ∧ n ≤ cap ∧ 8 * cap ≤ 9223372036854775800 ∧
      d.length = 8 * cap ∧ d.take (8 * n) = i64Data xs) ∧
    (an % 8 = 0 ∧ 0 < an ∧ an + 8 * cap < 18446744073709551616 ∧ Fresh pre an (8 * cap)) ∧
    CallExitH prog gp fp vp pre r raddr 8 (vecHdr cap (vecPtr 8 (some (kn, an))) n).toArray [kn]
      (fun allocs => allocs[kn]? = some ⟨d.toArray, an, 8, .Heap, true, ()⟩) cf callers nb out m

theorem upList_data (a e : Int) : ((List.range (stepCount a e 1)).flatMap fun i => i64Bytes (stepElem a 1 i)) = i64Data (upList a e) := (i64Data_map _ _).symm

theorem upList_length (a e : Int) : (upList a e).length = stepCount a e 1 := by simp [upList]

theorem downList_data {a e : Int} {m : Nat} (h : downCount (e + 1) a = 1 + m) : elemsI64 (revElem a 1) 0 (1 + m) = i64Data (downList a e) := by
  rw [elemsI64_eq, downList, h, i64Data_map]; simp only [Nat.zero_add]

theorem downList_length (a e : Int) : (downList a e).length = downCount (e + 1) a := by simp [downList]

/-- The first value of the range. -/
def debOf (s : Int) : Int := if s % 2 = 0 then s else s + 1

/-- What `even` returns. -/
def evenList (s e : Int) : List Int := if s < e then upList (debOf s) e else downList (debOf s) e

end MiniRust.VGTest.W30979
