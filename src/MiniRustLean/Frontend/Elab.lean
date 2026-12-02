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

/-- Add the theorem `name : lhs = rhs` (true by `rfl`) to the `minirust_unfold` simp set. With a
parameter (`lhs`/`rhs` mention the loose bound variable `#0`), the theorem is
`∀ x : Int, lhs = rhs`. -/
def addFieldLemma (name : Name) (ty lhs rhs : Expr) (param : Option Name := none) :
    CommandElabM Unit := do
  let eq := mkApp3 (mkConst ``Eq [1]) ty lhs rhs
  let refl := mkApp2 (mkConst ``Eq.refl [1]) ty lhs
  let (type, value) := match param with
    | some x => if eq.hasLooseBVars then
        (Expr.forallE x (mkConst ``Int) eq .default, Expr.lam x (mkConst ``Int) refl .default)
      else (eq, refl)
    | none => (eq, refl)
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
  elabCommand (← `(attribute [minirust_unfold] $(mkIdent name)))

/-- Define `name : type := value`, or `name : Int → type := fun x => value` when `value` mentions
the parameter (the loose bound variable `#0`). Returns how to refer to it: `name` or `name #0`. -/
def addParamDef (name : Name) (type value : Expr) (param : Option Name) : CommandElabM Expr := do
  match param with
  | some x =>
    if value.hasLooseBVars then
      addDef name (.forallE x (mkConst ``Int) type .default) (.lam x (mkConst ``Int) value .default)
      return mkApp (mkConst name) (mkBVar 0)
    addDef name type value
    return mkConst name
  | none => addDef name type value; return mkConst name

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

/-- For a program abstracted over `x` (`progFn : Int → Program`, the constant at type `.Int ity`):
add `name : ∀ x, ity.can_represent x = true → (progFn x).check_wf = .ok ()`. The check is
evaluated once with `x` free (`Meta.reduce`); the only place it depends on `x` is the constant's
representability test, which the hypothesis decides. The proof is
`(congrArg (fun b => R[b]) h).trans rfl`, where `R[c]` is the evaluated check with the test
abstracted (both as evaluated and as written, since the `if` passes `Decidable` proofs about it); the kernel re-checks both conversions. -/
def addWfLemmaAbstracted (name : Name) (progFn ity : Expr) (x : Name) : CommandElabM Unit := do
  let (type, value) ← liftTermElabM do
    Meta.withLocalDeclD x (mkConst ``Int) fun xv => do
      let lhs := mkApp (mkConst ``Program.check_wf) (mkApp progFn xv)
      let lhsTy ← Meta.whnfR (← Meta.inferType lhs)
      let .app (.app (.const ``Except us) ε) α := lhsTy | throwError "unexpected type {lhsTy}"
      let okE := mkApp3 (mkConst ``Except.ok us) ε α (mkConst ``Unit.unit)
      let test := mkApp2 (mkConst ``IntType.can_represent) ity xv
      let R ← Meta.reduce lhs
      let C ← Meta.reduce test
      Meta.withLocalDeclD `b (mkConst ``Bool) fun bv => do
        -- both forms: the evaluated test (the `if`'s scrutinee) and the test itself (in the
        -- types of the `Decidable` proofs the `if` passes along)
        let R' := R.replace fun e => if e == C || e == test then some bv else none
        unless R'.containsFVar bv.fvarId! do
          throwError "minirust_program: the well-formedness check of the abstracted program \
            does not reduce to a test of the constant's representability"
        let motive ← Meta.mkLambdaFVars #[bv] R'
        unless ← Meta.isDefEq (motive.beta #[mkConst ``Bool.true]) okE do
          throwError "minirust_program: the abstracted program is not well-formed"
        let hTy ← Meta.mkEq test (mkConst ``Bool.true)
        Meta.withLocalDeclD `h hTy fun hv => do
          -- `congrArg motive h : motive test = motive true`, read as `lhs = motive true`
          let congr := mkAppN (mkConst ``congrArg [1, 1])
            #[mkConst ``Bool, lhsTy, test, mkConst ``Bool.true, motive, hv]
          let refl ← Meta.mkEqRefl okE
          let pf := mkAppN (mkConst ``Eq.trans [1])
            #[lhsTy, lhs, motive.beta #[mkConst ``Bool.true], okE, congr, refl]
          let eq ← Meta.mkEq lhs okE
          return (← Meta.mkForallFVars #[xv, hv] eq, ← Meta.mkLambdaFVars #[xv, hv] pf)
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
  elabCommand (← `(attribute [minirust_unfold] $(mkIdent name)))

/-- The command behind `minirust_program`. With `abstr := some (k, x)`, the program is a function
of `x : Int`: the integer constant `Constant.Int k` (which must occur exactly once) is replaced by
`Constant.Int x`, so that theorems can quantify over the value a program is run with. -/
def elabProgram (id : Ident) (path : String) (abstr : Option (Int × Name)) : CommandElabM Unit := do
  let file := (← getFileName)
  let dir := (System.FilePath.mk file).parent.getD "."
  let p := dir / path
  let contents ← IO.FS.readFile p
  let prog ← match MiniRust.Json.parseProgram contents with
    | .error e => throwError "cannot import {p}: {e}"
    | .ok prog => pure prog
  let param := abstr.map (·.2)
  -- `Constant.Int k` becomes `Constant.Int #0`; `toExpr` produces closed terms without binders,
  -- so `#0` refers to the parameter's binder that `addParamDef`/`addFieldLemma` add.
  let target : Option Expr := abstr.map fun (k, _) => toExpr (Constant.Int k)
  let mut occurrences := 0
  let abst (e : Expr) : Expr := match target with
    | some t => e.replace fun s => if s == t then some (mkApp (mkConst ``Constant.Int) (mkBVar 0)) else none
    | none => e
  let base := (← getCurrNamespace) ++ id.getId
  let mut fnEntries : List (Expr × Expr) := []
  for (fnName, f) in prog.functions do
    let fnBase := base ++ Name.mkSimple s!"fn_{fnName.id}"
    let mut bbEntries : List (Expr × Expr) := []
    for (bbName, b) in f.blocks do
      let bbConstName := fnBase ++ Name.mkSimple s!"bb_{bbName.id}"
      let bv := abst (toExpr b)
      if bv.hasLooseBVars then occurrences := occurrences + 1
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
  if let some t := target then
    let n : Nat := prog.functions.foldl (fun acc (_, f) =>
      f.blocks.foldl (fun acc (_, b) => acc + countOcc t (toExpr b)) acc) 0
    unless n == 1 && occurrences == 1 do
      throwError "minirust_program: the constant to abstract must occur exactly once in the \
        program (found {n} times)"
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
    match abstr, target with
    | some (_, x), some t =>
      -- the type of the abstracted constant: `ValueExpr.Constant (Constant.Int k) (Ty.Int ity)`
      let mut ityE : Option Expr := none
      for (_, f) in prog.functions do
        for (_, b) in f.blocks do
          if let some e := (toExpr b).find? fun e =>
              e.isAppOfArity ``ValueExpr.Constant 2 && e.appFn!.appArg! == t then
            if e.appArg!.isAppOfArity ``Ty.Int 1 then ityE := some e.appArg!.appArg!
      match ityE with
      | some ity => addWfLemmaAbstracted (base ++ `check_wf_eq) (mkConst base) ity x
      | none => logWarning m!"minirust_program: the abstracted constant is not an integer \
          constant of integer type; no `check_wf_eq` lemma"
    | _, _ => addWfLemma (base ++ `check_wf_eq) (mkConst base)

/-- `minirust_program name from "file.json"`: define `name : MiniRust.Program` from a
`minimize` JSON dump.

To keep proof states small, every function is its own constant `name.fn_<id>` and every basic
block `name.fn_<id>.bb_<id>`; the fields of these constants are available as `rfl` lemmas
(`name.functions_eq`, `name.fn_0.blocks_eq`, `name.fn_0.bb_2.terminator_eq`, …) in the
`minirust_unfold` simp set. -/
elab "minirust_program " id:ident " from " path:str : command =>
  elabProgram id path.getString none

/-- `minirust_program name from "file.json" abstracting k as x`: as above, but `name : Int →
MiniRust.Program`, with the integer constant `k` (it must occur exactly once in the program,
e.g. the argument `main` passes to the function under study) replaced by the parameter. Only the
blocks and functions that contain it take the parameter. `name k` is the program in the file. -/
elab "minirust_program " id:ident " from " path:str " abstracting " k:num " as " x:ident :
    command =>
  elabProgram id path.getString (some (k.getNat, x.getId))

end MiniRust
