import Lean
import MiniRustCore

/-!
Spec-lemma audit (`docs/BRIEF.md`, Definition of done: "every spec construct has a spec lemma";
`CLAUDE.md` rule 8), run by `scripts/check_constructs.sh`.

For every syntactic construct of MiniRust (each constructor of `Statement`, `Terminator`,
`ValueExpr`, `PlaceExpr`, `ArgumentExpr`, `Constant`, the operators, `IntrinsicOp`, and `Ty` for
`Ty.decode` and `Ty.layout`) and every method of both `Memory` instances, the check builds the construct's evaluation with all other
arguments left as variables, e.g. `eval_statement (.Assign d s)`, and runs `simp only` with the
symbolic-execution set `minirust_unfold`. The construct passes if `simp` rewrites it and the
result no longer dispatches on it: no call of the evaluation function on the constructor and no
`match` with the constructor as discriminant is left. That is the property symbolic execution
needs, checked on the very lemma set the tactics use (an equation that exists but is not in
`minirust_unfold` would fail).

A context is a `fun … (x : I) => body`: the last binder is the construct's type `I`, every
constructor of `I` is substituted for `x` with variables as its fields.
-/

open Lean Meta Elab Command Term
open MiniRust MiniRust.Machine

/-- Constructors whose evaluation dispatches on a field too (nested patterns in the equation
compiler's split): they are checked in their own context below, with that field a constructor.
`ValueExpr.Union` is checked for every constructor of its type (concrete in proofs: program
data), `IntrinsicOp.Lock` for every `IntrinsicLockOp`, the layout of a tuple for both cases of its
unsized field, its decoding (and ABI comparison) for both constructors of its field list: with the
list a variable they stay folded on purpose (`Ty.decode_tuple_cons`). -/
def nested : List (String × Name) :=
  [("ValueExpr", ``ValueExpr.Union), ("IntrinsicOp", ``IntrinsicOp.Lock), ("Ty.layout", ``Ty.Tuple),
   ("Ty.decode", ``Ty.Tuple)]

/-- The constructs: a label and the context the constructor is placed in. -/
def contexts : List (String × MacroM Term) := [
  ("Statement", `(fun {M : Type} [Memory M] (x : Statement) => eval_statement (M := M) x)),
  ("Terminator", `(fun {M : Type} [Memory M] (x : Terminator) => eval_terminator (M := M) x)),
  ("ValueExpr", `(fun {M : Type} [Memory M] (x : ValueExpr) => eval_value (M := M) x)),
  -- `ValueExpr.Union` for every constructor of its type (a non-union type is a spec panic)
  ("ValueExpr.Union", `(fun {M : Type} [Memory M] (f : Int) (e : ValueExpr) (x : Ty) =>
      eval_value (M := M) (.Union f e x))),
  ("PlaceExpr", `(fun {M : Type} [Memory M] (x : PlaceExpr) => eval_place (M := M) x)),
  ("ArgumentExpr", `(fun {M : Type} [Memory M] (x : ArgumentExpr) => eval_argument (M := M) x)),
  ("Constant", `(fun {M : Type} [Memory M] (x : Constant) => eval_constant (M := M) x)),
  ("UnOp", `(fun {M : Type} [Memory M] (m : Machine M) (v : Val M) (t : Ty) (x : UnOp) =>
      m.eval_un_op x v t)),
  ("IntUnOp", `(fun (i : Int) (t : IntType) (x : IntUnOp) => eval_int_un_op x i t)),
  ("CastOp", `(fun {M : Type} [Memory M] (m : Machine M) (v : Val M) (t : Ty) (x : CastOp) =>
      m.eval_cast_op x v t)),
  ("BinOp", `(fun {M : Type} [Memory M] (m : Machine M) (l r : Val M) (lt rt : Ty) (x : BinOp) =>
      m.eval_bin_op x l lt r rt)),
  ("IntBinOp", `(fun (l r : Int) (t : IntType) (x : IntBinOp) => eval_int_bin_op x l r t)),
  ("IntBinOpWithOverflow", `(fun {M : Type} [Memory M] (m : Machine M) (l r : Int) (it : IntType)
      (rt : Ty) (x : IntBinOpWithOverflow) =>
      m.eval_bin_op (.IntWithOverflow x) (.Int l) (.Int it) (.Int r) rt)),
  ("RelOp", `(fun {M : Type} [Memory M] (o : Ordering) (x : RelOp) => eval_rel_op (M := M) x o)),
  ("IntrinsicOp", `(fun {M : Type} [Memory M] (args : List ((Val M) × Ty)) (t : Ty)
      (x : IntrinsicOp) => eval_intrinsic (M := M) x args t)),
  -- the representation of values and the layout of types, per type constructor (`Ty.encode`
  -- dispatches on the pair of a type and a value, each pair is covered by its equation)
  ("Ty.decode", `(fun (P : Type) [DecidableEq P] (bytes : List (AbstractByte P)) (x : Ty) =>
      Ty.decode (P := P) x bytes)),
  ("Ty.decode of Ty.Tuple", `(fun (P : Type) [DecidableEq P] (bytes : List (AbstractByte P))
      (h : TupleHeadLayout) (u : Option Ty) (x : List (Offset × Ty)) =>
      Ty.decode (P := P) (.Tuple x h u) bytes)),
  ("check_abi_compatibility of Ty.Tuple", `(fun (fs : List (Offset × Ty)) (h h' : TupleHeadLayout)
      (u u' : Option Ty) (x : List (Offset × Ty)) =>
      check_abi_compatibility (.Tuple x h u) (.Tuple fs h' u'))),
  ("Ty.layout", `(fun (x : Ty) => Ty.layout T x)),
  ("Ty.layout of Ty.Tuple", `(fun (fs : List (Offset × Ty)) (h : TupleHeadLayout) (x : Option Ty) =>
      Ty.layout T (.Tuple fs h x))),
  ("IntrinsicLockOp", `(fun {M : Type} [Memory M] (args : List ((Val M) × Ty)) (t : Ty)
      (x : IntrinsicLockOp) => eval_intrinsic (M := M) (.Lock x) args t))]

/-- The methods of the `Memory` class that have code (not the types and instances). -/
def memoryMethods : List Name :=
  [``Memory.new, ``Memory.allocate, ``Memory.deallocate, ``Memory.store, ``Memory.load,
   ``Memory.dereferenceable, ``Memory.retag_ptr, ``Memory.new_call, ``Memory.end_call,
   ``Memory.leak_check]

def memoryInstances : List Name := [``basicMemory, ``treeBorrowsMemory]

/-- The `minirust_unfold` simp context and simprocs. -/
def unfoldCtx : MetaM (Simp.Context × Simp.SimprocsArray) := do
  let some ext ← getSimpExtension? `minirust_unfold | throwError "no simp set minirust_unfold"
  let thms ← ext.getTheorems
  let ctx ← Simp.mkContext (config := { maxSteps := 200000 }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let procs ← match ← Simp.getSimprocExtension? `minirust_unfold with
    | some pext => pure #[← pext.getSimprocs]
    | none => pure #[]
  return (ctx, procs)

/-- `e` still dispatches on `c`: a call of `f` with `c` as an argument, or a `match` with `c`
as a discriminant. Instance arguments are not searched: `simp` does not rewrite them (e.g. the
`Decidable` instance of an `if` keeps the original condition), and they do not change a term's
meaning. Subterms under binders have loose bound variables and are visited as they are (they
never equal the closed constructor application `c`). -/
partial def stillDispatches (f : Name) (c : Expr) (e : Expr) : MetaM Bool := do
  let visited ← IO.mkRef (∅ : Std.HashSet Expr)
  let rec go (s : Expr) : MetaM Bool := do
    if (← visited.get).contains s then return false
    visited.modify (·.insert s)
    match s with
    | .lam _ t b _ | .forallE _ t b _ => return (← go t) || (← go b)
    | .letE _ t v b _ => return (← go t) || (← go v) || (← go b)
    | .mdata _ b | .proj _ _ b => go b
    | .app .. =>
      let hd := s.getAppFn
      let args := s.getAppArgs
      if let some n := hd.constName? then
        if n == f && args.any (· == c) then return true
        if let some info ← getMatcherInfo? n then
          let discrs := args.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs)
          if discrs.any (· == c) then return true
      -- the binder infos of `hd` (only when it has no loose bound variables)
      let instArg : Array Bool ← if hd.hasLooseBVars then pure (args.map fun _ => false) else
        try
          let finfo ← getFunInfoNArgs hd args.size
          pure <| (List.range args.size).toArray.map fun i =>
            (finfo.paramInfo[i]?.map (·.isInstImplicit)).getD false
        catch _ => pure (args.map fun _ => false)
      if ← go hd then return true
      for i in [0:args.size] do
        if !instArg[i]! then
          if ← go args[i]! then return true
      return false
    | _ => return false
  go e

/-- Check one constructor in one context. Returns an error message or `none`. -/
def checkCtor (verbose : Bool) (ctx : Simp.Context) (procs : Simp.SimprocsArray) (body : Expr) (x : Expr)
    (ctor : Name) : MetaM (Option MessageData) := do
  -- the constructor at the parameters of `x`'s type, its fields as variables
  let ind ← whnf (← inferType x)
  let ctorFn := mkAppN (mkConst ctor ind.getAppFn.constLevels!) ind.getAppArgs
  forallTelescopeReducing (← inferType ctorFn) fun fields _ => do
    let c := mkAppN ctorFn fields
    let e := body.replaceFVar x c
    let f := e.getAppFn.constName?.getD .anonymous
    let (r, _) ← try Meta.simp e ctx (simprocs := procs)
      catch ex => return some m!"simp failed: {ex.toMessageData}"
    if r.expr == e then return some m!"no equation fires"
    if ← stillDispatches f c r.expr then
      return some (if verbose then m!"still dispatches on it after simp:{indentExpr r.expr}"
        else m!"still dispatches on it after simp")
    return none

elab "#check_constructs" : command => liftTermElabM do
  let (ctx, procs) ← unfoldCtx
  -- `CHECK_CONSTRUCTS_VERBOSE=1`: print the simplified term of every construct that fails
  let verbose := (← IO.getEnv "CHECK_CONSTRUCTS_VERBOSE").isSome
  let nOk ← IO.mkRef 0
  let bad ← IO.mkRef (#[] : Array String)
  for (label, stx) in contexts do
    let t ← elabTerm (← liftMacroM stx) none
    synthesizeSyntheticMVarsNoPostponing
    let t ← instantiateMVars t
    lambdaTelescope t fun xs body => do
      let x := xs.back!
      let .const ind _ := (← whnf (← inferType x)).getAppFn
        | throwError "{label}: the last binder's type is not an inductive"
      let iinfo ← getConstInfoInduct ind
      let mut fails := 0
      for ctor in iinfo.ctors.filter (fun c => !nested.contains (label, c)) do
        match ← checkCtor verbose ctx procs body x ctor with
        | none => nOk.modify (· + 1)
        | some msg =>
          fails := fails + 1
          bad.modify (·.push s!"{ctor}")
          logError m!"{label}: {ctor}: {msg}"
      let n := (iinfo.ctors.filter (fun c => !nested.contains (label, c))).length
      logInfo m!"{label}: {n - fails}/{n} constructors"
  -- the `Memory` methods of each instance
  for inst in memoryInstances do
    let fails ← IO.mkRef 0
    for meth in memoryMethods do
      let .app _ mty ← whnfR (← inferType (mkConst inst)) | throwError "{inst}: not a Memory instance"
      let e ← mkAppOptM meth #[mty, mkConst inst]
      let ty ← inferType e
      forallTelescopeReducing ty fun args _ => do
        let e := mkAppN e args
        let (r, _) ← Meta.simp e ctx (simprocs := procs)
        if r.expr == e || (r.expr.find? fun s => s.getAppFn.constName? == some meth).isSome then
          fails.modify (· + 1)
          bad.modify (·.push s!"{inst}.{meth}")
          logError m!"{inst}: {meth}: no equation in minirust_unfold"
        else nOk.modify (· + 1)
    logInfo m!"{inst}: {memoryMethods.length - (← fails.get)}/{memoryMethods.length} methods"
  let bad ← bad.get
  if bad.isEmpty then logInfo m!"construct check ok ({← nOk.get} constructs and methods)"
  else logError m!"construct check FAILED: {bad.toList}"

#check_constructs
