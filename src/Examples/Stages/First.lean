import Examples.Triples.MaxTwice
import MiniRustTools.Speed.Stage

/-!
# One execution over two files: the first part

The program and the summary of `max` are those of `Triples/MaxTwice.lean`. This file executes `main` up to the return of the first call. The goal that
is left there is the statement `maxTwice_first.1`, which `Stages/Second.lean` proves. Use this for an execution that takes many minutes or more memory
than one check has: each file is checked on its own, a change in the second leaves the first as it is, and each branch can have its own file.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The theorem to prove, as a definition: `Stage` takes a closed statement. -/
def MaxTwiceSpec : Prop := ∀ (fuel : Nat) (o : Oracle) (a b c : Int), I32 a → I32 b → I32 c →
  PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{max (max a b) c}\n") (interp BasicMemory () fuel (maxTwiceProg a b c) o)

/-- Up to the return of the first call. Everything in the context goes into the statement for the next part, under its name. -/
noncomputable def maxTwice_first : Stage MaxTwiceSpec := by
  stage =>
    intro fuel o a b c ha hb hc
    obtain ⟨ha0, ha1⟩ := I32.bounds ha
    obtain ⟨hb0, hb1⟩ := I32.bounds hb
    obtain ⟨hc0, hc1⟩ := I32.bounds hc
    refine partialCorrect_of_init ?_ fuel
    minirust_init
    iterate 6 minirust_step
    minirust_call (max_summary o a b c _ _ _ a b ha hb) entering 3
    simp only [soloMachine, maxFnPtrs, i32Bytes]
    -- the second part does not need the bytes of the callee's locals
    minirust_forget_dead

end MiniRust.Examples
