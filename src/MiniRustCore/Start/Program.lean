import MiniRustCore.Equations.Attr
import MiniRustLean.Frontend.Program
import MiniRustLean.Lang.WellFormed

/-!
# A program and the equations of its parts

```lean
minirust_program s from "rust/max.json"
```
defines `s : MiniRust.Program` like `minirust_program_term` (`MiniRustLean/Frontend/Program.lean`), and proves what symbolic execution needs to
look at it: one equation per field of every function and block, and `s.check_wf_eq : s.check_wf = .ok ()`, all in the simp set `minirust_unfold`.
-/

namespace MiniRust
open Lean Elab Command Meta

/-- Add the theorem `name : lhs = rhs` (true by `rfl`) to the `minirust_unfold` simp set. With
parameters (`lhs`/`rhs` mention the loose bound variables `#(n-1) … #0`), the theorem is
`∀ x₁ … xₙ : Int, lhs = rhs`. -/
def addFieldLemma (name : Name) (ty lhs rhs : Expr) (params : List Name := []) :
    CommandElabM Unit := do
  let eq := mkApp3 (mkConst ``Eq [1]) ty lhs rhs
  let refl := mkApp2 (mkConst ``Eq.refl [1]) ty lhs
  let (type, value) := if eq.hasLooseBVars then
      (bindParams params eq false, bindParams params refl true)
    else (eq, refl)
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
  elabCommand (← `(attribute [minirust_unfold] $(mkIdent name)))

/-- Add `name : prog.check_wf = .ok ()` (closed program `progE`; checked by the kernel by
evaluation) to `minirust_unfold`, so that `Machine.init`'s well-formedness check is one rewrite
in proofs. -/
def addWfLemma (name : Name) (progE : Expr) : CommandElabM Unit := do
  let lhs := mkApp (mkConst ``Program.check_wf) progE
  let ty ← liftTermElabM do
    let ty ← Meta.whnfR (← Meta.inferType lhs)
    let .app (.app (.const ``Except us) ε) α := ty | throwError "unexpected type {ty}"
    return mkApp3 (mkConst ``Except.ok us) ε α (mkConst ``Unit.unit)
  let type ← liftTermElabM (Meta.mkEq lhs ty)
  let value ← liftTermElabM (Meta.mkEqRefl lhs)
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
  elabCommand (← `(attribute [minirust_unfold] $(mkIdent name)))

/-- For a program abstracted over `x₁ … xₙ` (`progFn : Int → … → Int → Program`, constant `i` at
type `.Int ityᵢ`): add `name : ∀ x₁ … xₙ, ity₁.can_represent x₁ = true → … →
(progFn x₁ … xₙ).check_wf = .ok ()`. The check is evaluated once with the `xᵢ` free
(`Meta.reduce`); the only places it depends on them are the constants' representability tests,
which the hypotheses decide. The proof rewrites the tests one at a time,
`congrArg (fun b => R[true, …, b, testᵢ₊₁, …]) hᵢ`, and ends with `rfl`, where `R[c₁, …, cₙ]` is
the evaluated check with the tests abstracted (both as evaluated and as written, since the `if`
passes `Decidable` proofs about them); the kernel re-checks the conversions. -/
def addWfLemmaAbstracted (name : Name) (progFn : Expr) (params : List (Name × Expr)) :
    CommandElabM Unit := do
  let (type, value) ← liftTermElabM do
    let xDecls := params.toArray.map fun (x, _) => (x, fun (_ : Array Expr) => pure (mkConst ``Int))
    Meta.withLocalDeclsD xDecls fun xvs => do
      let lhs := mkAppN progFn xvs |> mkApp (mkConst ``Program.check_wf)
      let lhsTy ← Meta.whnfR (← Meta.inferType lhs)
      let .app (.app (.const ``Except us) ε) α := lhsTy | throwError "unexpected type {lhsTy}"
      let okE := mkApp3 (mkConst ``Except.ok us) ε α (mkConst ``Unit.unit)
      let tests := (params.toArray.zip xvs).map fun ((_, ity), xv) =>
        mkApp2 (mkConst ``IntType.can_represent) ity xv
      let R ← Meta.reduce lhs
      let Cs ← tests.mapM fun t => (Meta.reduce t : MetaM Expr)
      let bDecls := tests.map fun _ => (`b, fun (_ : Array Expr) => pure (mkConst ``Bool))
      Meta.withLocalDeclsD bDecls fun bvs => do
        let mut R' := R
        for i in [0:tests.size] do
          R' := R'.replace fun e => if e == Cs[i]! || e == tests[i]! then some bvs[i]! else none
          unless R'.containsFVar bvs[i]!.fvarId! do
            throwError "minirust_program: the well-formedness check of the abstracted program \
              does not reduce to a test of constant {i}'s representability"
        let motive ← Meta.mkLambdaFVars bvs R'
        let trues := tests.map fun _ => mkConst ``Bool.true
        unless ← Meta.isDefEq (motive.beta trues) okE do
          throwError "minirust_program: the abstracted program is not well-formed"
        let hTys ← tests.mapM fun t => Meta.mkEq t (mkConst ``Bool.true)
        let hDecls := hTys.map fun t => (`h, fun (_ : Array Expr) => pure t)
        Meta.withLocalDeclsD hDecls fun hvs => do
          -- `pf : lhs = motive true … true testᵢ₊₁ …`, one test at a time
          let mut pf := mkApp2 (mkConst ``Eq.refl [1]) lhsTy lhs
          let mut cur := lhs
          for i in [0:tests.size] do
            let fArgs (b : Expr) : Array Expr :=
              (trues.extract 0 i).push b ++ tests.extract (i + 1) tests.size
            let f ← Meta.withLocalDeclD `b (mkConst ``Bool) fun b =>
              Meta.mkLambdaFVars #[b] (motive.beta (fArgs b))
            let congr := mkAppN (mkConst ``congrArg [1, 1])
              #[mkConst ``Bool, lhsTy, tests[i]!, mkConst ``Bool.true, f, hvs[i]!]
            let next := mkApp f (mkConst ``Bool.true)
            pf := mkAppN (mkConst ``Eq.trans [1]) #[lhsTy, lhs, cur, next, pf, congr]
            cur := next
          pf := mkAppN (mkConst ``Eq.trans [1])
            #[lhsTy, lhs, cur, okE, pf, ← Meta.mkEqRefl okE]
          let eq ← Meta.mkEq lhs okE
          return (← Meta.mkForallFVars (xvs ++ hvs) eq, ← Meta.mkLambdaFVars (xvs ++ hvs) pf)
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
  elabCommand (← `(attribute [minirust_unfold] $(mkIdent name)))

/-- The command behind `minirust_program`: `importProgram` with the equations of the fields and the well-formedness lemma. -/
def elabProgram (id : Ident) (path : String) (abstr : List (Int × Name)) : CommandElabM Unit := do
  let prog ← importProgram id path abstr fun name ty lhs rhs params => addFieldLemma name ty lhs rhs params
  let base := (← getCurrNamespace) ++ id.getId
  let n := abstr.length
  let targets : List Expr := abstr.map fun (k, _) => toExpr (Constant.Int k)
  -- `Machine.init` checks well-formedness first: `name.check_wf_eq` makes that one rewrite.
  match prog.check_wf with
  | .error e =>
    logWarning m!"minirust_program: {path} is not well-formed ({repr e}); no `check_wf_eq` lemma"
  | .ok () =>
    if abstr.isEmpty then addWfLemma (base ++ `check_wf_eq) (mkConst base) else
    -- the types of the abstracted constants: `ValueExpr.Constant (Constant.Int k) (Ty.Int ity)`
    let mut ps : List (Name × Expr) := []
    for t in targets, (k, x) in abstr do
      let mut ityE : Option Expr := none
      for (_, f) in prog.functions do
        for (_, b) in f.blocks do
          if let some e := (toExpr b).find? fun e =>
              e.isAppOfArity ``ValueExpr.Constant 2 && e.appFn!.appArg! == t then
            if e.appArg!.isAppOfArity ``Ty.Int 1 then ityE := some e.appArg!.appArg!
      match ityE with
      | some ity => ps := ps ++ [(x, ity)]
      | none => logWarning m!"minirust_program: the abstracted constant {k} is not an integer \
          constant of integer type; no `check_wf_eq` lemma"
    if ps.length == n then addWfLemmaAbstracted (base ++ `check_wf_eq) (mkConst base) ps

/-- `minirust_program name from "file.json"`: define `name : MiniRust.Program` from a
`minimize` JSON dump.

To keep proof states small, every function is its own constant `name.fn_<id>` and every basic
block `name.fn_<id>.bb_<id>`; the fields of these constants are available as `rfl` lemmas
(`name.functions_eq`, `name.fn_0.blocks_eq`, `name.fn_0.bb_2.terminator_eq`, …) in the
`minirust_unfold` simp set. -/
elab "minirust_program " id:ident " from " path:str : command =>
  elabProgram id path.getString []

/-- `minirust_program name from "file.json" abstracting k₁ as x₁, …, kₙ as xₙ`: as above, but
`name : Int → … → Int → MiniRust.Program`, with each integer constant `kᵢ` (it must occur exactly
once in the program, e.g. an argument `main` passes to the function under study) replaced by the
parameter `xᵢ`. Only the blocks and functions that contain one take the parameters (all of them).
`name k₁ … kₙ` is the program in the file. -/
elab "minirust_program " id:ident " from " path:str " abstracting "
    ks:sepBy1(group(num " as " ident), ", ") : command => do
  let abstr := ks.getElems.toList.map fun stx => (Int.ofNat stx.raw[0].toNat, stx.raw[2].getId)
  elabProgram id path.getString abstr

end MiniRust
