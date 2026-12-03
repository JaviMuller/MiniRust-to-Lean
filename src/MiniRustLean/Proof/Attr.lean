import Lean

/-!
The simp set `minirust_unfold`: the defining equations of the interpreter's functions, so that
`simp [minirust_unfold]` (or `simp only [minirust_unfold, …]`) executes `MachineM` code
symbolically. Populated in `MiniRustLean.Proof.Unfold`.
-/

register_simp_attr minirust_unfold

/-- The curated simp set of symbolic execution (plan step 4.1): the general lemmas (logic, `Bool`,
`List`, `Option`, arithmetic, monad laws) that the steps of the example proofs actually use,
collected with `minirust.collectSimp`. `minirust_simp` uses it with `simp only` instead of the
default simp set, whose search cost ~75% of every step. Populated in
`MiniRustLean.Proof.SimpSet`. -/
register_simp_attr minirust_simps

/-- Print every `omega` call of the symbolic executor's simprocs (time, number of facts, result,
the proposition) to stderr: what the `omega` share of a step's profile is spent on. -/
register_option minirust.traceOmega : Bool := {
  defValue := false
  descr := "print every omega call of the minirust simprocs (time, facts, result, proposition)"
}
