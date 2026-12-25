import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import MiniRustCore.Logic.Angelic
import Examples.Programs
import MiniRustCore.Values.IntRange

/-!
# `int2ptr_spec`: an integer-to-pointer cast, with the spec's angelic `predict`

`rust/int2ptr.rs`: `main` exposes the address of a local `x` (`expose_provenance`), casts it back
to a pointer (`with_exposed_provenance`, the `int2ptr` of `spec/mem/intptrcast.md`) and prints
`*p`. `int2ptrProg v` is that program with the value of `x` abstracted. (`minirun` cannot run it:
libspecr's `predict` is not implemented.)

`int2ptr` guesses the provenance of the new pointer among `none` and the exposed provenances;
the guess is angelic (`MiniRustCore.Logic.Angelic`). The proof has the two parts of
`AngelicPartialCorrect.of_witness`:
* `int2ptr_all`: for every oracle, so every prediction, the run is UB or prints `v`. Symbolic
  execution splits on the prediction (`minirust_step`): `none` reads without provenance (UB),
  the exposed provenance of `x` reads `v`, an index out of range has no behavior.
* `int2ptr_good`: predicting the last candidate (the provenance of `x`) gives no UB.

Predictions are stated as hypotheses on an arbitrary oracle (`hlast`), not with
`Oracle.withPredict` in the goal, so that symbolic execution sees the same oracle terms as
everywhere else.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Every prediction: the run is UB, or it prints `v` and stops. -/
theorem int2ptr_all (fuel : Nat) (o : Oracle) (v : Int) (hv : I32 v) :
    PartialCorrect (fun r m => r.isUb = true ∨ (r = .term .MachineStop ∧ m.stdout = s!"{v}\n"))
      (interp BasicMemory () fuel (int2ptrProg v) o) := by
  obtain ⟨hv0, hv⟩ := I32.bounds hv
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat' minirust_step

/-- Predicting the last candidate, the provenance of `x`: no UB. -/
theorem int2ptr_good (fuel : Nat) (o : Oracle) (v : Int) (hv : I32 v) (hlast : ∀ n count, o.predict n count = count - 1) :
    PartialCorrect (fun r _ => r.isUb = false) (interp BasicMemory () fuel (int2ptrProg v) o) := by
  obtain ⟨hv0, hv⟩ := I32.bounds hv
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat' minirust_step

/-- **The round trip through an integer is correct**: for every `i32` value `v`, with the spec's
angelic `predict`, the program prints `v` and stops, for all fuel and all oracles. -/
theorem int2ptr_spec (fuel : Nat) (o : Oracle) (v : Int) (hv : I32 v) :
    AngelicPartialCorrect BasicMemory (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{v}\n") ()
      fuel (int2ptrProg v) o :=
  .of_witness (fun p _ => int2ptr_all fuel (o.withPredict p) v hv)
    ⟨fun _ count => count - 1, fun _ _ h => Nat.sub_lt h Nat.one_pos,
      Outcome.isUb_false_of_partialCorrect
        (int2ptr_good fuel (o.withPredict fun _ count => count - 1) v hv fun _ _ => rfl)⟩

end MiniRust.Examples
