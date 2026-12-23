import MiniRustLean.Proof.Tactic

/-!
# An integer the machine holds, as a variable

Symbolic execution normalises the integers in the machine: of `((sz * len + j : Nat) : Int)` it pushes the casts, of
`u64Bytes n` with `n : Nat` it computes the bytes over `Nat`. Neither unifies any more with the statement of a callee's
summary, or with the state a loop invariant names. `minirust_int_var x h : e` replaces `e` in the goal by a new
variable `x`; its equation `h : Unit → x = e` is a function, so that the executor does not rewrite with it. What
`omega` has to know about `x` is to be stated before the execution, from `h ()`.
-/

namespace MiniRust

/-- `minirust_int_var x h : e`: the integer `e` of the goal becomes the variable `x`, with `h : Unit → x = e`. -/
macro "minirust_int_var " x:ident ppSpace h:ident " : " e:term : tactic => `(tactic| (
  obtain ⟨$x, $h⟩ : ∃ x : Int, Unit → x = $e := ⟨_, fun _ => rfl⟩
  try simp only [← ($h ())] at ⊢))

end MiniRust
