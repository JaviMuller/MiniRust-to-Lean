import Lean
import MiniRustLean.Frontend.Json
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

/-- Add the theorem `name : lhs = rhs` (true by `rfl`) to the `minirust_unfold` simp set. -/
def addFieldLemma (name : Name) (ty lhs rhs : Expr) : CommandElabM Unit := do
  let type := mkApp3 (mkConst ``Eq [1]) ty lhs rhs
  liftCoreM <| addDecl <| .thmDecl {
    name, levelParams := [], type, value := mkApp2 (mkConst ``Eq.refl [1]) ty lhs }
  elabCommand (← `(attribute [minirust_unfold] $(mkIdent name)))

/-- `minirust_program name from "file.json"`: define `name : MiniRust.Program` from a
`minimize` JSON dump.

To keep proof states small, every function is its own constant `name.fn_<id>` and every basic
block `name.fn_<id>.bb_<id>`; the fields of these constants are available as `rfl` lemmas
(`name.functions_eq`, `name.fn_0.blocks_eq`, `name.fn_0.bb_2.terminator_eq`, …) in the
`minirust_unfold` simp set. -/
elab "minirust_program " id:ident " from " path:str : command => do
  let file := (← getFileName)
  let dir := (System.FilePath.mk file).parent.getD "."
  let p := dir / path.getString
  let contents ← IO.FS.readFile p
  let prog ← match MiniRust.Json.parseProgram contents with
    | .error e => throwError "cannot import {p}: {e}"
    | .ok prog => pure prog
  let base := (← getCurrNamespace) ++ id.getId
  let mut fnEntries : List (Expr × Expr) := []
  for (fnName, f) in prog.functions do
    let fnBase := base ++ Name.mkSimple s!"fn_{fnName.id}"
    let mut bbEntries : List (Expr × Expr) := []
    for (bbName, b) in f.blocks do
      let bbConstName := fnBase ++ Name.mkSimple s!"bb_{bbName.id}"
      addDef bbConstName (mkConst ``BasicBlock) (toExpr b)
      let c := mkConst bbConstName
      addFieldLemma (bbConstName ++ `statements_eq) (mkApp (mkConst ``List [0]) (mkConst ``Statement))
        (mkApp (mkConst ``BasicBlock.statements) c) (toExpr b.statements)
      addFieldLemma (bbConstName ++ `terminator_eq) (mkConst ``Terminator)
        (mkApp (mkConst ``BasicBlock.terminator) c) (toExpr b.terminator)
      addFieldLemma (bbConstName ++ `kind_eq) (mkConst ``BbKind)
        (mkApp (mkConst ``BasicBlock.kind) c) (toExpr b.kind)
      bbEntries := bbEntries ++ [(toExpr bbName, c)]
    let blocks := mkPairList (mkConst ``BbName) (mkConst ``BasicBlock) bbEntries
    let fnVal := mkAppN (mkConst ``Function.mk)
      #[toExpr f.locals, toExpr f.args, toExpr f.ret, toExpr f.calling_convention, blocks,
        toExpr f.start, toExpr f.implicit_writes]
    addDef fnBase (mkConst ``Function) fnVal
    let c := mkConst fnBase
    let fld (n : Name) (ty rhs : Expr) :=
      addFieldLemma (fnBase ++ (n.appendAfter "_eq")) ty (mkApp (mkConst (``Function ++ n)) c) rhs
    fld `locals (toTypeExpr (Map LocalName Ty)) (toExpr f.locals)
    fld `args (toTypeExpr (List LocalName)) (toExpr f.args)
    fld `ret (mkConst ``LocalName) (toExpr f.ret)
    fld `calling_convention (mkConst ``CallingConvention) (toExpr f.calling_convention)
    fld `blocks (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``BbName)
      (mkConst ``BasicBlock))) blocks
    fld `start (mkConst ``BbName) (toExpr f.start)
    fld `implicit_writes (mkConst ``Bool) (toExpr f.implicit_writes)
    fnEntries := fnEntries ++ [(toExpr fnName, c)]
  let functions := mkPairList (mkConst ``FnName) (mkConst ``Function) fnEntries
  let progVal := mkAppN (mkConst ``Program.mk)
    #[functions, toExpr prog.start, toExpr prog.globals, toExpr prog.traits, toExpr prog.vtables]
  addDef base (mkConst ``Program) progVal
  let c := mkConst base
  let fld (n : Name) (ty rhs : Expr) :=
    addFieldLemma (base ++ (n.appendAfter "_eq")) ty (mkApp (mkConst (``Program ++ n)) c) rhs
  fld `functions (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``FnName)
      (mkConst ``Function))) functions
  fld `start (mkConst ``FnName) (toExpr prog.start)
  fld `globals (toTypeExpr (Map GlobalName Global)) (toExpr prog.globals)
  fld `traits (toTypeExpr (Map TraitName (List TraitMethodName))) (toExpr prog.traits)
  fld `vtables (toTypeExpr (Map VTableName VTable)) (toExpr prog.vtables)

end MiniRust
