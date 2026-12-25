import MiniRustTools.Calls.Side

/-!
# The facts execution needs from a summary's hypotheses

`minirust_facts` derives them all at once: each allocation's lookup in the form the executor reads, and the three facts of every `BoxAddr` and
`LocalAddr`.
-/

namespace MiniRust

/-- An allocation known by lookup (`l[k]? = some a`) is in range. -/
theorem List.lt_length_of_getElem?_some {α} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    k < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- An allocation known by lookup, in the form the executor reads (`l[k]` with any bound proof). -/
theorem List.getElem_of_getElem?_some {α} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    ∀ hh : k < l.length, l[k] = a :=
  fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans h)

open Lean Elab Tactic Meta in
/-- `minirust_alloc_facts`: for every hypothesis `h : l[k]? = some a` about a list, add `k <
l.length` and `∀ hh, l[k] = a` with the bytes unfolded (`u64Bytes`, `i64Bytes`, `ptrBytes`: the
executor reads a stored value byte by byte, and a summary's side conditions want the folded
`h`, which stays); for every `h : BoxAddr a n`, its three facts (alignment, non-null, in
range), which `omega` needs and cannot see through the definition. -/
elab "minirust_alloc_facts" : tactic => withMainContext do
  let mut lookups : Array Expr := #[]
  let mut boxes : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``BoxAddr 2 then
      boxes := boxes.push d.toExpr
      continue
    let some (_, lhs, rhs) := ty.eq? | continue
    if lhs.isAppOfArity ``GetElem?.getElem? 7 && rhs.isAppOfArity ``Option.some 2 &&
        (lhs.getArg! 0).isAppOfArity ``List 1 then
      lookups := lookups.push d.toExpr
  for h in lookups do
    let hs ← Term.exprToSyntax h
    evalTactic (← `(tactic| have := List.lt_length_of_getElem?_some $hs))
    evalTactic (← `(tactic| have := List.getElem_of_getElem?_some $hs))
    evalTactic (← `(tactic| try simp only [u64Bytes, i64Bytes, i64LE, ptrBytes, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append] at this))
  for h in boxes do
    let hs ← Term.exprToSyntax h
    evalTactic (← `(tactic| have := ($hs).1))
    evalTactic (← `(tactic| have := ($hs).2.1))
    evalTactic (← `(tactic| have := ($hs).2.2))

open Lean Elab Tactic Meta in
/-- `minirust_facts`: `minirust_alloc_facts` (each allocation's lookup in the form the executor
reads, each `BoxAddr`'s three facts), and the three facts of each `LocalAddr` hypothesis. -/
elab "minirust_facts" : tactic => withMainContext do
  evalTactic (← `(tactic| minirust_alloc_facts))
  withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``LocalAddr 3 then
        let hs ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| have := ($hs).1))
        evalTactic (← `(tactic| have := ($hs).2.1))
        evalTactic (← `(tactic| have := ($hs).2.2))

end MiniRust
