import Lean

/-!
The simp set `minirust_unfold`: the defining equations of the interpreter's functions, so that
`simp [minirust_unfold]` (or `simp only [minirust_unfold, …]`) executes `MachineM` code
symbolically. Populated in `MiniRustLean.Proof.Unfold`.
-/

register_simp_attr minirust_unfold
