import MiniRustCore.Equations.Attr

/-!
# Operations on list literals

Part of the simp set `minirust_unfold`: each operation on a list literal in one step.
-/

namespace MiniRust.Simprocs
open Lean Meta

/-! ### List literals in one step

The machine state holds long list literals (the allocations `#[…]`, a frame's locals, the bytes
of a value). Without these, `simp` walks them one cons cell per rewrite (`List.length_cons` plus
`Nat.reduceAdd`, `List.getElem_cons_succ`, `List.set_cons_succ`, `List.cons_append`,
`List.getLast?_cons_cons`): ~4000 rewrites in one `Call` step with 40 allocations, so a memory
operation cost time linear in the number of allocations. Each `dsimproc` below computes the
result on a literal at once; the result is definitionally equal (the kernel checks it by
evaluation), so no lemma is needed. They run before `simp` visits the arguments (`↓`), otherwise
the cons-cell lemmas fire first; a result that contains the arguments is returned for `simp` to
visit (`.visit`), since they have not been simplified yet. -/

/-- `[a₁, …, aₙ].length = n`. -/
dsimproc ↓ [minirust_unfold] reduceListLengthLit (List.length _) := fun e => do
  unless e.isAppOfArity ``List.length 2 do return .continue
  let some (_, xs) := e.appArg!.listLit? | return .continue
  return .done (mkNatLit xs.length)

/-- `#[a₁, …, aₙ].size = n`. -/
dsimproc ↓ [minirust_unfold] reduceArraySizeLit (Array.size _) := fun e => do
  unless e.isAppOfArity ``Array.size 2 do return .continue
  let a := e.appArg!
  unless a.isAppOfArity ``List.toArray 2 do return .continue
  let some (_, xs) := a.appArg!.listLit? | return .continue
  return .done (mkNatLit xs.length)

/-- `[a₀, …, aₙ][i] = aᵢ` for a literal index `i`. -/
dsimproc ↓ reduceListGetElemLit (@GetElem.getElem (List _) Nat _ _ _ _ _ _) :=
    fun e => do
  unless e.getAppNumArgs == 8 do return .continue
  let some (_, xs) := (e.getArg! 5).listLit? | return .continue
  let some i := (e.getArg! 6).nat? | return .continue
  let some x := xs[i]? | return .continue
  return .visit x

/-- `[a₀, …, aₙ][i]? = some aᵢ` (or `none` past the end) for a literal index `i`. -/
dsimproc ↓ reduceListGetElem?Lit (@GetElem?.getElem? (List _) Nat _ _ _ _ _) :=
    fun e => do
  unless e.getAppNumArgs == 7 do return .continue
  let some (α, xs) := (e.getArg! 5).listLit? | return .continue
  let some i := (e.getArg! 6).nat? | return .continue
  match xs[i]? with
  | some x => return .visit (← mkAppOptM ``Option.some #[α, x])
  | none => return .done (← mkAppOptM ``Option.none #[α])

/-- `[a₀, …, aₙ].set i v` for a literal index `i`. -/
dsimproc ↓ [minirust_unfold] reduceListSetLit (List.set _ _ _) := fun e => do
  unless e.isAppOfArity ``List.set 4 do return .continue
  let some (α, xs) := (e.getArg! 1).listLit? | return .continue
  let some i := (e.getArg! 2).nat? | return .continue
  return .visit (← mkListLit α (xs.set i (e.getArg! 3)))

/-- `[a₁, …] ++ [b₁, …]` of two literals. -/
dsimproc ↓ [minirust_unfold] reduceListAppendLit (@HAppend.hAppend (List _) (List _) (List _) _ _ _) :=
    fun e => do
  unless e.getAppNumArgs == 6 do return .continue
  let some (α, xs) := (e.getArg! 4).listLit? | return .continue
  let some (_, ys) := (e.getArg! 5).listLit? | return .continue
  return .visit (← mkListLit α (xs ++ ys))

/-- `[a₁, …, aₙ].getLast? = some aₙ` (`none` for `[]`). -/
dsimproc ↓ [minirust_unfold] reduceListGetLast?Lit (List.getLast? _) := fun e => do
  unless e.isAppOfArity ``List.getLast? 2 do return .continue
  let some (α, xs) := e.appArg!.listLit? | return .continue
  match xs.getLast? with
  | some x => return .visit (← mkAppOptM ``Option.some #[α, x])
  | none => return .done (← mkAppOptM ``Option.none #[α])

/-- `[a₁, …, aₙ].reverse` of a literal. -/
dsimproc ↓ [minirust_unfold] reduceListReverseLit (List.reverse _) := fun e => do
  unless e.isAppOfArity ``List.reverse 2 do return .continue
  let some (α, xs) := e.appArg!.listLit? | return .continue
  return .visit (← mkListLit α xs.reverse)

end MiniRust.Simprocs
