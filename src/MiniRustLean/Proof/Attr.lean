import Lean
import MiniRustLean.Proof.Constants

/-!
The simp set `minirust_unfold`: the defining equations of the interpreter's functions, so that
`simp [minirust_unfold]` (or `simp only [minirust_unfold, …]`) executes `MachineM` code
symbolically. Populated in `MiniRustLean.Proof.Unfold`.
-/

register_simp_attr minirust_unfold

/-- The curated simp set of symbolic execution: the general lemmas (logic, `Bool`,
`List`, `Option`, arithmetic, monad laws) that the steps of the example proofs actually use,
collected with `minirust.collectSimp`. `minirust_simp` uses it with `simp only` instead of the
default simp set, whose search cost ~75% of every step. Populated in
`MiniRustLean.Proof.SimpSet`. -/
register_simp_attr minirust_simps

/-- The number of frames of a machine's start thread (`Entry.depth`), computed from its literal
thread list: the floor side goals of `ReachesF` (`Proof/Total.lean`). -/
register_simp_attr minirust_depth

/-- The lengths of the lists summaries are stated with: byte encodings (`ptrBytes`, `u64Bytes`, …),
`List.set`/`append`, and every list-valued definition a library module introduces (that module
tags its length lemma). The side-condition rules of `minirust_call` (`Proof/Drop.lean`) simplify
with it, to read an allocation past a prefix of known length. -/
register_simp_attr minirust_length

/-- Print every `omega` call of the symbolic executor's simprocs (time, number of facts, result,
the proposition) to stderr: what the `omega` share of a step's profile is spent on. -/
register_option minirust.traceOmega : Bool := {
  defValue := false
  descr := "print every omega call of the minirust simprocs (time, facts, result, proposition)"
}
