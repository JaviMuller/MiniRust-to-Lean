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

/-- `e` without its first `n` elements, or fewer if fewer are written out, and the number of elements that were taken off. -/
def peel (e : Expr) (n : Nat) (k : Nat := 0) : Expr × Nat :=
  match n with
  | 0 => (e, k)
  | n + 1 => if e.isAppOfArity ``List.cons 3 then peel e.appArg! n (k + 1) else (e, k)

/-- `e` without the elements that are written out, and their number. -/
def peelAll (k : Nat := 0) : Expr → Expr × Nat
  | e@(.app (.app (.app (.const c _) _) _) t) => if c == ``List.cons then peelAll (k + 1) t else (e, k)
  | e => (e, k)

/-- `some x` for an element `x` of a list with the element type `α`; `f` is a constant about that list, which has its universe. Built without a check:
the type in the list and the one of `x` may be written differently (`Prov BasicMemory`, `BasicProvenance`), and `mkAppM` refuses that. -/
def mkSomeOf (f α x : Expr) : Expr := mkApp2 (.const ``Option.some f.constLevels!) α x

/-- `none` in the same way. -/
def mkNoneOf (f α : Expr) : Expr := .app (.const ``Option.none f.constLevels!) α

/-- `[a₁, …, aₙ].length = n`, and `(a₁ :: … :: aₙ :: l).length = l.length + n`: a memory often ends in a list that is a variable. -/
dsimproc ↓ [minirust_unfold] reduceListLengthLit (List.length _) := fun e => do
  unless e.isAppOfArity ``List.length 2 do return .continue
  let (t, n) := peelAll 0 e.appArg!
  if t.isAppOfArity ``List.nil 1 then return .done (mkNatLit n)
  if n == 0 then return .continue
  return .visit (mkNatAdd (mkApp e.appFn! t) (mkNatLit n))

/-- `#[a₁, …, aₙ].size = n`. -/
dsimproc ↓ [minirust_unfold] reduceArraySizeLit (Array.size _) := fun e => do
  unless e.isAppOfArity ``Array.size 2 do return .continue
  let a := e.appArg!
  unless a.isAppOfArity ``List.toArray 2 do return .continue
  let some (_, xs) := a.appArg!.listLit? | return .continue
  return .done (mkNatLit xs.length)

/-- `(a₀ :: … :: l)[i] = aᵢ` for a literal index `i`. -/
dsimproc ↓ [minirust_unfold] reduceListGetElemLit (@GetElem.getElem (List _) Nat _ _ _ _ _ _) :=
    fun e => do
  unless e.getAppNumArgs == 8 do return .continue
  let some i := (e.getArg! 6).nat? | return .continue
  let (t, _) := peel (e.getArg! 5) i
  unless t.isAppOfArity ``List.cons 3 do return .continue
  return .visit (t.getArg! 1)

/-- `(a₀ :: … :: l)[i]?` is `some aᵢ` for a literal index `i`, `none` past the end, and `l[i - n]?` if only `n ≤ i` elements are written out. -/
dsimproc ↓ [minirust_unfold] reduceListGetElem?Lit (@GetElem?.getElem? (List _) Nat _ _ _ _ _) :=
    fun e => do
  unless e.getAppNumArgs == 7 do return .continue
  let some i := (e.getArg! 6).nat? | return .continue
  let (t, n) := peel (e.getArg! 5) i
  if t.isAppOfArity ``List.cons 3 then return .visit (mkSomeOf t.getAppFn (t.getArg! 0) (t.getArg! 1))
  if t.isAppOfArity ``List.nil 1 then return .done (mkNoneOf t.getAppFn t.appArg!)
  if n == 0 then return .continue
  return .visit (mkAppN e.getAppFn ((e.getAppArgs.set! 5 t).set! 6 (mkNatLit (i - n))))

/-- The first `n` elements of `e`, which are written out, put before `t`. -/
def consFirst (e : Expr) (n : Nat) (t : Expr) : Expr :=
  match n with
  | 0 => t
  | n + 1 => mkApp e.appFn! (consFirst e.appArg! n t)

/-- `(a₀ :: … :: l).set i v` for a literal index `i` within the elements that are written out. -/
dsimproc ↓ [minirust_unfold] reduceListSetLit (List.set _ _ _) := fun e => do
  unless e.isAppOfArity ``List.set 4 do return .continue
  let some i := (e.getArg! 2).nat? | return .continue
  let l := e.getArg! 1
  let (t, _) := peel l i
  unless t.isAppOfArity ``List.cons 3 do return .continue
  return .visit (consFirst l i (mkApp3 t.getAppFn (t.getArg! 0) (e.getArg! 3) t.appArg!))

/-- `(a₁ :: … :: l) ++ m = a₁ :: … :: (l ++ m)`. -/
dsimproc ↓ [minirust_unfold] reduceListAppendLit (@HAppend.hAppend (List _) (List _) (List _) _ _ _) :=
    fun e => do
  unless e.getAppNumArgs == 6 do return .continue
  let l := e.getArg! 4
  let (t, n) := peelAll 0 l
  if t.isAppOfArity ``List.nil 1 then return .visit (consFirst l n e.appArg!)
  if n == 0 then return .continue
  return .visit (consFirst l n (mkAppN e.getAppFn (e.getAppArgs.set! 4 t)))

/-- `[a₁, …, aₙ].getLast? = some aₙ` (`none` for `[]`). -/
dsimproc ↓ [minirust_unfold] reduceListGetLast?Lit (List.getLast? _) := fun e => do
  unless e.isAppOfArity ``List.getLast? 2 do return .continue
  let some (α, xs) := e.appArg!.listLit? | return .continue
  match xs.getLast? with
  | some x => return .visit (mkSomeOf e.getAppFn α x)
  | none => return .done (mkNoneOf e.getAppFn α)

/-- `[a₁, …, aₙ].reverse` of a literal. -/
dsimproc ↓ [minirust_unfold] reduceListReverseLit (List.reverse _) := fun e => do
  unless e.isAppOfArity ``List.reverse 2 do return .continue
  let some (α, xs) := e.appArg!.listLit? | return .continue
  return .visit (← mkListLit α xs.reverse)

end MiniRust.Simprocs
