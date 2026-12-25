import MiniRustStd.Bundles.Step
import MiniRustStd.Iter.NextRow
import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
/-!
# `next` of `(lo..=hi).rev().step_by(k)`: the value

The fields and the bytes of `StepBy<Rev<RangeInclusive<i64>>>`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `StepBy<Rev<RangeInclusive<i64>>>`'s fields. -/
abbrev revF : List (Nat × Ty) :=
  [(8, .Tuple [(0, .Tuple [(0, .Int ⟨.Signed, 8⟩), (8, .Int ⟨.Signed, 8⟩), (16, .Bool)] ⟨24, 8, none⟩ none)] ⟨24, 8, none⟩ none), (0, .Int ⟨.Unsigned, 8⟩), (32, .Bool)]

/-- The bytes of `(lo..=hi).rev().step_by(d + 1)`: the step less one, the range with whether it is exhausted, whether no element was taken yet. -/
def revBytes (lo hi : Int) (x : Bool) (d : Nat) (first : Bool) : Bytes :=
  (u64Bytes d).toList ++ (i64Bytes lo ++ (i64Bytes hi ++ ((.Init (if x then 1 else 0) none :: List.replicate 7 .Uninit) ++
    (.Init (if first then 1 else 0) none :: List.replicate 7 .Uninit))))

/-- The offset of a field of a field. -/
theorem toNat_field_field (a b c : Int) : (a + b + c - a).toNat = (b + c).toNat := by congr 1; omega

end MiniRust.Library
