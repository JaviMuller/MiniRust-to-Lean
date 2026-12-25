import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Programs
import MiniRustCore.Values.IntRange

/-!
# `option_spec`: `match` on an enum (step-4 benchmark: enums)

`rust/option.rs`: `fn unwrap_or(o: Option<i32>, d: i32) -> i32` by `match`; `main` prints
`unwrap_or(Some(v), d₁)` and `unwrap_or(None, d₂)`. Exercises enum values (discriminant
encoding through `StateT`, `Variant`), `SetDiscriminant`/`GetDiscriminant` and the ABI check of
an enum argument.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **`unwrap_or` picks the value or the default**: for all `i32` values `v`, `d₁`, `d₂`, the
program prints `v` (from `Some(v)`), then `d₂` (from `None`), and stops normally, for all fuel
and all oracles. -/
theorem option_spec (fuel : Nat) (o : Oracle) (v d₁ d₂ : Int)
    (hv : I32 v) (hd : I32 d₁)
    (he : I32 d₂) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{v}\n{d₂}\n")
      (interp BasicMemory () fuel (optionProg v d₁ d₂) o) := by
  obtain ⟨hv0, hv⟩ := I32.bounds hv
  obtain ⟨hd0, hd⟩ := I32.bounds hd
  obtain ⟨he0, he⟩ := I32.bounds he
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat' minirust_step
  simp only [String.append_assoc]

end MiniRust.Examples
