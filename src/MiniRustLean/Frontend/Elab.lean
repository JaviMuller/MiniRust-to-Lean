import Lean
import MiniRustLean.Frontend.Json
import MiniRustLean.Lang.WellFormed
import MiniRustLean.Proof.Attr

/-!
# Embedding MiniRust programs as Lean terms

```lean
minirust_program s from "rust/max.json"
```
reads a `minimize --minimize-dump=json` file at elaboration time (the path is relative to the
current Lean file), decodes it with the JSON importer, and defines `s : MiniRust.Program` as a
closed term built from constructors. Theorems are then stated about `interp fuel s oracle`.
-/

namespace MiniRust
open Lean

deriving instance ToExpr for Signedness
deriving instance ToExpr for IntType
deriving instance ToExpr for TraitName
deriving instance ToExpr for TupleHeadLayout
deriving instance ToExpr for LayoutStrategy
deriving instance ToExpr for UnsafeCellStrategy
deriving instance ToExpr for PointeeInfo
deriving instance ToExpr for PointerMetaKind
deriving instance ToExpr for Mutability
deriving instance ToExpr for PtrType
deriving instance ToExpr for Discriminator
deriving instance ToExpr for Ty
deriving instance ToExpr for FnName
deriving instance ToExpr for GlobalName
deriving instance ToExpr for VTableName
deriving instance ToExpr for TraitMethodName
deriving instance ToExpr for LocalName
deriving instance ToExpr for BbName
deriving instance ToExpr for Relocation
deriving instance ToExpr for Constant
deriving instance ToExpr for IntUnOp
deriving instance ToExpr for CastOp
deriving instance ToExpr for UnOp
deriving instance ToExpr for IntBinOp
deriving instance ToExpr for IntBinOpWithOverflow
deriving instance ToExpr for RelOp
deriving instance ToExpr for BinOp
deriving instance ToExpr for ValueExpr, PlaceExpr
deriving instance ToExpr for Statement
deriving instance ToExpr for ArgumentExpr
deriving instance ToExpr for CallingConvention
deriving instance ToExpr for IntrinsicLockOp
deriving instance ToExpr for IntrinsicOp
deriving instance ToExpr for Terminator
deriving instance ToExpr for BbKind
deriving instance ToExpr for BasicBlock
deriving instance ToExpr for Function
deriving instance ToExpr for Global
deriving instance ToExpr for VTable
deriving instance ToExpr for Program

open Elab Command Meta

/-- `[(k₁, v₁), …] : List (K × V)` from expressions. -/
def mkPairList (tyK tyV : Expr) (kvs : List (Expr × Expr)) : Expr :=
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) tyK tyV
  kvs.foldr (fun (k, v) acc =>
    mkApp3 (mkConst ``List.cons [0]) pairTy (mkApp4 (mkConst ``Prod.mk [0, 0]) tyK tyV k v) acc)
    (mkApp (mkConst ``List.nil [0]) pairTy)

/-- Add `def name : type := value` (not reducible, so it stays folded in proofs). -/
def addDef (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe }

/-- `∀ x₁ … xₙ : Int, e` (or `fun`), binding the loose bound variables `#(n-1) … #0` of `e`. -/
def bindParams (params : List Name) (e : Expr) (lam : Bool) : Expr :=
  params.foldr (fun x acc => if lam then .lam x (mkConst ``Int) acc .default
    else .forallE x (mkConst ``Int) acc .default) e

/-- `f #(n-1) … #0`: `f` applied to the parameters, as loose bound variables. -/
def applyParams (f : Expr) (n : Nat) : Expr :=
  (List.range n).foldl (fun acc i => mkApp acc (mkBVar (n - 1 - i))) f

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

/-- Define `name : type := value`, or `name : Int → … → Int → type := fun x₁ … xₙ => value` when
`value` mentions the parameters (the loose bound variables `#(n-1) … #0`; then it takes all of
them). Returns how to refer to it: `name` or `name #(n-1) … #0`. -/
def addParamDef (name : Name) (type value : Expr) (params : List Name) : CommandElabM Expr := do
  if value.hasLooseBVars then
    addDef name (bindParams params type false) (bindParams params value true)
    return applyParams (mkConst name) params.length
  addDef name type value
  return mkConst name

/-- The number of occurrences of `t` in `e` (as a tree). -/
partial def countOcc (t e : Expr) : Nat :=
  if e == t then 1 else match e with
    | .app f a => countOcc t f + countOcc t a
    | .lam _ ty b _ | .forallE _ ty b _ => countOcc t ty + countOcc t b
    | .mdata _ b | .proj _ _ b => countOcc t b
    | _ => 0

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

/-- The command behind `minirust_program`. With `abstr := [(k₁, x₁), …, (kₙ, xₙ)]`, the program
is a function of `x₁ … xₙ : Int`: each integer constant `Constant.Int kᵢ` (which must occur
exactly once) is replaced by `Constant.Int xᵢ`, so that theorems can quantify over the values a
program is run with. -/
def elabProgram (id : Ident) (path : String) (abstr : List (Int × Name)) : CommandElabM Unit := do
  let file := (← getFileName)
  let dir := (System.FilePath.mk file).parent.getD "."
  let p := dir / path
  let contents ← IO.FS.readFile p
  let prog ← match MiniRust.Json.parseProgram contents with
    | .error e => throwError "cannot import {p}: {e}"
    | .ok prog => pure prog
  let param := abstr.map (·.2)
  let n := abstr.length
  -- `Constant.Int kᵢ` becomes `Constant.Int #(n-1-i)`; `toExpr` produces closed terms without
  -- binders, so the bound variables refer to the parameters' binders that
  -- `addParamDef`/`addFieldLemma` add.
  let targets : List Expr := abstr.map fun (k, _) => toExpr (Constant.Int k)
  let abst (e : Expr) : Expr := e.replace fun s =>
    match targets.idxOf? s with
    | some i => some (mkApp (mkConst ``Constant.Int) (mkBVar (n - 1 - i)))
    | none => none
  let base := (← getCurrNamespace) ++ id.getId
  let mut fnEntries : List (Expr × Expr) := []
  for (fnName, f) in prog.functions do
    let fnBase := base ++ Name.mkSimple s!"fn_{fnName.id}"
    let mut bbEntries : List (Expr × Expr) := []
    for (bbName, b) in f.blocks do
      let bbConstName := fnBase ++ Name.mkSimple s!"bb_{bbName.id}"
      let bv := abst (toExpr b)
      let c ← addParamDef bbConstName (mkConst ``BasicBlock) bv param
      addFieldLemma (bbConstName ++ `statements_eq) (mkApp (mkConst ``List [0]) (mkConst ``Statement))
        (mkApp (mkConst ``BasicBlock.statements) c) (abst (toExpr b.statements)) param
      addFieldLemma (bbConstName ++ `terminator_eq) (mkConst ``Terminator)
        (mkApp (mkConst ``BasicBlock.terminator) c) (abst (toExpr b.terminator)) param
      addFieldLemma (bbConstName ++ `kind_eq) (mkConst ``BbKind)
        (mkApp (mkConst ``BasicBlock.kind) c) (toExpr b.kind) param
      bbEntries := bbEntries ++ [(toExpr bbName, c)]
    let blocks := mkPairList (mkConst ``BbName) (mkConst ``BasicBlock) bbEntries
    let fnVal := mkAppN (mkConst ``Function.mk)
      #[toExpr f.locals, toExpr f.args, toExpr f.ret, toExpr f.calling_convention, blocks,
        toExpr f.start, toExpr f.implicit_writes]
    let c ← addParamDef fnBase (mkConst ``Function) fnVal param
    let fld (n : Name) (ty rhs : Expr) :=
      addFieldLemma (fnBase ++ (n.appendAfter "_eq")) ty (mkApp (mkConst (``Function ++ n)) c) rhs param
    fld `locals (toTypeExpr (Map LocalName Ty)) (toExpr f.locals)
    fld `args (toTypeExpr (List LocalName)) (toExpr f.args)
    fld `ret (mkConst ``LocalName) (toExpr f.ret)
    fld `calling_convention (mkConst ``CallingConvention) (toExpr f.calling_convention)
    fld `blocks (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``BbName)
      (mkConst ``BasicBlock))) blocks
    fld `start (mkConst ``BbName) (toExpr f.start)
    fld `implicit_writes (mkConst ``Bool) (toExpr f.implicit_writes)
    fnEntries := fnEntries ++ [(toExpr fnName, c)]
  for t in targets, (k, _) in abstr do
    let c : Nat := prog.functions.foldl (fun acc (_, f) =>
      f.blocks.foldl (fun acc (_, b) => acc + countOcc t (toExpr b)) acc) 0
    unless c == 1 do
      throwError "minirust_program: the constant {k} to abstract must occur exactly once in the \
        program (found {c} times)"
  let functions := mkPairList (mkConst ``FnName) (mkConst ``Function) fnEntries
  let progVal := mkAppN (mkConst ``Program.mk)
    #[functions, toExpr prog.start, toExpr prog.globals, toExpr prog.traits, toExpr prog.vtables]
  let c ← addParamDef base (mkConst ``Program) progVal param
  let fld (n : Name) (ty rhs : Expr) :=
    addFieldLemma (base ++ (n.appendAfter "_eq")) ty (mkApp (mkConst (``Program ++ n)) c) rhs param
  fld `functions (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``FnName)
      (mkConst ``Function))) functions
  fld `start (mkConst ``FnName) (toExpr prog.start)
  fld `globals (toTypeExpr (Map GlobalName Global)) (toExpr prog.globals)
  fld `traits (toTypeExpr (Map TraitName (List TraitMethodName))) (toExpr prog.traits)
  fld `vtables (toTypeExpr (Map VTableName VTable)) (toExpr prog.vtables)
  -- `Machine.init` checks well-formedness first: `name.check_wf_eq` makes that one rewrite.
  match prog.check_wf with
  | .error e =>
    logWarning m!"minirust_program: {p} is not well-formed ({repr e}); no `check_wf_eq` lemma"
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
