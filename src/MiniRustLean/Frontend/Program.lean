import Lean
import MiniRustLean.Frontend.Json
import MiniRustLean.Lang.Syntax

/-!
# Embedding MiniRust programs as Lean terms

```lean
minirust_program_term s from "rust/max.json"
```
reads a `minimize --minimize-dump=json` file at elaboration time (the path is relative to the current Lean file), decodes it with the JSON
importer, and defines `s : MiniRust.Program` as a closed term built from constructors. Theorems are then stated about `interp fuel s oracle`.

`minirust_program` (`MiniRustCore/Start/Program.lean`) defines the same term and adds the equations that proofs use.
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

/-- Import the program at `path` and define it, one constant per function and per block. `addEq name type lhs rhs params` is called for every field
of these constants, with `lhs = rhs` true by `rfl` (`addParamDef` explains `params`): the proof layer adds the equations to its simp set. With `abstr := [(k₁, x₁), …, (kₙ, xₙ)]`, the program
is a function of `x₁ … xₙ : Int`: each integer constant `Constant.Int kᵢ` (which must occur
exactly once) is replaced by `Constant.Int xᵢ`, so that theorems can quantify over the values a
program is run with. -/
def importProgram (id : Ident) (path : String) (abstr : List (Int × Name) := [])
    (addEq : Name → Expr → Expr → Expr → List Name → CommandElabM Unit := fun _ _ _ _ _ => pure ()) :
    CommandElabM Program := do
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
  -- `addParamDef`/`addEq` add.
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
      addEq (bbConstName ++ `statements_eq) (mkApp (mkConst ``List [0]) (mkConst ``Statement))
        (mkApp (mkConst ``BasicBlock.statements) c) (abst (toExpr b.statements)) param
      addEq (bbConstName ++ `terminator_eq) (mkConst ``Terminator)
        (mkApp (mkConst ``BasicBlock.terminator) c) (abst (toExpr b.terminator)) param
      addEq (bbConstName ++ `kind_eq) (mkConst ``BbKind)
        (mkApp (mkConst ``BasicBlock.kind) c) (toExpr b.kind) param
      bbEntries := bbEntries ++ [(toExpr bbName, c)]
    let blocks := mkPairList (mkConst ``BbName) (mkConst ``BasicBlock) bbEntries
    let fnVal := mkAppN (mkConst ``Function.mk)
      #[toExpr f.locals, toExpr f.args, toExpr f.ret, toExpr f.calling_convention, blocks,
        toExpr f.start, toExpr f.implicit_writes]
    let c ← addParamDef fnBase (mkConst ``Function) fnVal param
    let fld (n : Name) (ty rhs : Expr) :=
      addEq (fnBase ++ (n.appendAfter "_eq")) ty (mkApp (mkConst (``Function ++ n)) c) rhs param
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
    addEq (base ++ (n.appendAfter "_eq")) ty (mkApp (mkConst (``Program ++ n)) c) rhs param
  fld `functions (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``FnName)
      (mkConst ``Function))) functions
  fld `start (mkConst ``FnName) (toExpr prog.start)
  fld `globals (toTypeExpr (Map GlobalName Global)) (toExpr prog.globals)
  fld `traits (toTypeExpr (Map TraitName (List TraitMethodName))) (toExpr prog.traits)
  fld `vtables (toTypeExpr (Map VTableName VTable)) (toExpr prog.vtables)
  return prog

/-- `minirust_program_term name from "file.json"`: define `name : MiniRust.Program` from a `minimize` JSON dump. Every function is its own
constant `name.fn_<id>` and every basic block `name.fn_<id>.bb_<id>`. -/
elab "minirust_program_term " id:ident " from " path:str : command => discard <| importProgram id path.getString

end MiniRust
