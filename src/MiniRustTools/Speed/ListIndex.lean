import MiniRustCore.Equations.Literals

/-!
# List cells at an index that is not a literal (optimisation)

The procedures of `Equations/Literals.lean` read an index that is a literal before `simp` visits it. Two other forms occur when a memory holds a list
that is a variable (`cells ++ junk ++ more cells`, what a call leaves): `junk.length + 108 - junk.length`, from `List.set_append_right`, and
`junk.length + 108`, a cell behind that list. `simp` then goes through the cells one by one, and at each cell tries `List.set_of_getElem?_eq`, whose
side condition walks through the rest: quadratic in the number of allocations. Here the index is simplified first, and all cells in front of the
wanted one are passed in one step.
-/
open Lean Meta Simp MiniRust.Simprocs
namespace MiniRust.Simprocs.ListIndex

/-- The number `n` in a literal or in `x + n`, and the same index with `k` less. -/
def offset? (i : Expr) : Option (Nat × (Nat → Expr)) :=
  match i.nat? with
  | some n => some (n, fun k => mkNatLit (n - k))
  | none =>
    if i.isAppOfArity ``HAdd.hAdd 6 && (i.getArg! 0).isConstOf ``Nat then
      match i.appArg!.nat? with
      | some n => some (n, fun k => if k == n then i.appFn!.appArg! else mkApp i.appFn! (mkNatLit (n - k)))
      | none => none
    else none

/-- For the list `l` and the index `i`: `l` without the cells in front of the wanted one, their number, the index that is left, and the simplified
index. Nothing if `i` is a literal already, or if there is no cell to pass. -/
def pass (l i : Expr) : SimpM (Option (Expr × Nat × Expr × Simp.Result)) := do
  if i.nat?.isSome then return none
  unless l.isAppOfArity ``List.cons 3 do return none
  let r ← Simp.simp i
  let some (n, less) := offset? r.expr | return none
  let (t, k) := peel l n
  if k == 0 && r.expr.nat?.isNone then return none
  return some (t, k, less k, r)

/-- `(a₀ :: … :: l).set i v = a₀ :: … :: l.set (i - k) v`, and the cell itself is replaced if it is written out. -/
simproc ↓ [minirust_unfold] setAtIndex (List.set _ _ _) := fun e => do
  unless e.isAppOfArity ``List.set 4 do return .continue
  let l := e.getArg! 1
  let some (t, k, i, r) ← pass l (e.getArg! 2) | return .continue
  let rest :=
    if i.nat? == some 0 && t.isAppOfArity ``List.cons 3 then mkApp3 t.getAppFn (t.getArg! 0) (e.getArg! 3) t.appArg!
    else mkApp4 e.getAppFn (e.getArg! 0) t i (e.getArg! 3)
  let new := consFirst l k rest
  let h ← mkCongrFun (← mkCongrArg e.appFn!.appFn! (← r.getProof)) (e.getArg! 3)
  return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }

/-- `(a₀ :: … :: l)[i]? = l[i - k]?`, and `some aᵢ` if the cell is written out. -/
simproc ↓ [minirust_unfold] getAtIndex (@GetElem?.getElem? (List _) Nat _ _ _ _ _) := fun e => do
  unless e.getAppNumArgs == 7 do return .continue
  let some (t, _, i, r) ← pass (e.getArg! 5) (e.getArg! 6) | return .continue
  let new :=
    if i.nat? == some 0 && t.isAppOfArity ``List.cons 3 then mkSomeOf t.getAppFn (t.getArg! 0) (t.getArg! 1)
    else mkAppN e.getAppFn ((e.getAppArgs.set! 5 t).set! 6 i)
  let h ← mkCongrArg e.appFn! (← r.getProof)
  return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }

end MiniRust.Simprocs.ListIndex
