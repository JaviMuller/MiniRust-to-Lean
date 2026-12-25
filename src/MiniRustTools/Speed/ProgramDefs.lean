import MiniRustCore.Start.Init
import MiniRustCore.Start.Program

/-!
# Large programs as Lean terms

```lean
minirust_program_defs s from "program.json"
```
defines `s : MiniRust.Program` as `minirust_program` does (one constant per function and per block, the same names), for a
program that is only *matched* against bundles (`minirust_generic_library_in`): without the equations of the fields for
`minirust_unfold`, without compiled code, and with the well-formedness check `s.check_wf_eq` proved one function at a time,
so that the kernel frees each evaluation before the next.
-/
namespace MiniRust
open Init

/-- `forM` over a cons succeeds when both parts do. -/
theorem wf_forM_cons_ok {α : Type} {f : α → Except Outcome Unit} {a : α} {l : List α} (h : f a = .ok ()) (hl : l.forM f = .ok ()) :
    (a :: l).forM f = .ok () := by
  show (f a >>= fun _ => l.forM f) = .ok ()
  rw [h]; exact hl

/-- A successful computation, continued. -/
theorem wf_bind_ok {α β : Type} {x : Except Outcome α} {f : α → Except Outcome β} {a : α} {b : β} (h : x = .ok a) (hf : f a = .ok b) :
    (x >>= f) = .ok b := by subst h; exact hf

/-- `Program.check_wf` without the functions' bodies. -/
def Program.check_wf_outside (self : Program) : Result Unit := do
  self.vtables.forM fun (_name, vtable) => do
    ensureWf (vtable.size % vtable.align == 0)
      "Program: size stored in vtable not a multiple of alignment"
    UnsafeCellStrategy.check_cells vtable.cells vtable.size
    let some trait_methods := self.traits.get? vtable.trait_name
      | throwIllFormed "Program: vtable for unknown trait"
    let methods := vtable.methods.keys
    ensureWf (methods.all trait_methods.contains && trait_methods.all methods.contains)
      "Program: vtable has not the right set of methods"
  let some start := self.functions.get? self.start
    | throwIllFormed "Program: start function does not exist"
  ensureWf (start.calling_convention == .C) "Program: start function has invalid calling convention"
  let ret_ty ← unwrapOr "start function return local does not exist" (start.locals.get? start.ret)
  ensureWf (ret_ty.layout T == .Sized 0 1) "Program: start function return local has invalid layout"
  ensureWf start.args.isEmpty "Program: start function has arguments"
  self.globals.forM fun (_name, global) => do
    let size : Size := global.bytes.length
    global.relocations.forM fun (offset, relocation) => do
      ensureWf (offset + T.PTR_SIZE ≤ size) "Program: invalid global pointer value"
      relocation.check_wf self.globals

/-- A program is well-formed when its functions are and the rest of it is. -/
theorem Program.check_wf_of_parts {p : Program} (h : p.check_wf_outside = .ok ())
    (hf : p.functions.forM (fun x => x.2.check_wf p) = .ok ()) : p.check_wf = .ok () := by
  unfold Program.check_wf_outside at h
  unfold Program.check_wf
  obtain ⟨u, h1, h2⟩ := wf_bind h
  exact wf_bind_ok h1 (wf_bind_ok hf h2)

open Lean Elab Command Meta

/-- The command behind `minirust_program_defs`. -/
def elabProgramDefs (id : Ident) (path : String) : CommandElabM Unit := do
  let p := (System.FilePath.mk (← getFileName)).parent.getD "." / path
  let prog ← match MiniRust.Json.parseProgram (← IO.FS.readFile p) with
    | .error e => throwError "cannot import {p}: {e}"
    | .ok prog => pure prog
  let base := (← getCurrNamespace) ++ id.getId
  let defn (name : Name) (type value : Expr) : CommandElabM Expr := do
    liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .regular 0, safety := .safe }
    return mkConst name
  let thm (name : Name) (type value : Expr) : CommandElabM Expr := do
    liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
    return mkConst name
  let mut fnEntries : Array (Expr × Expr) := #[]
  for (fnName, f) in prog.functions do
    let fnBase := base ++ Name.mkSimple s!"fn_{fnName.id}"
    let mut bbEntries : Array (Expr × Expr) := #[]
    for (bbName, b) in f.blocks do
      let c ← defn (fnBase ++ Name.mkSimple s!"bb_{bbName.id}") (mkConst ``BasicBlock) (toExpr b)
      bbEntries := bbEntries.push (toExpr bbName, c)
    let c ← defn fnBase (mkConst ``Function) <| mkAppN (mkConst ``Function.mk)
      #[toExpr f.locals, toExpr f.args, toExpr f.ret, toExpr f.calling_convention,
        mkPairList (mkConst ``BbName) (mkConst ``BasicBlock) bbEntries.toList, toExpr f.start, toExpr f.implicit_writes]
    fnEntries := fnEntries.push (toExpr fnName, c)
  let progE ← defn base (mkConst ``Program) <| mkAppN (mkConst ``Program.mk)
    #[mkPairList (mkConst ``FnName) (mkConst ``Function) fnEntries.toList, toExpr prog.start, toExpr prog.globals, toExpr prog.traits,
      toExpr prog.vtables]
  if let .error e := prog.check_wf then throwError "minirust_program_defs: {p} is not well-formed ({repr e})"
  -- well-formedness: every function, then the rest
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``FnName) (mkConst ``Function)
  let (fE, okE) ← liftTermElabM do
    let fE ← withLocalDeclD `x pairTy fun x => do
      mkLambdaFVars #[x] (mkApp2 (mkConst ``Function.check_wf) (← mkAppM ``Prod.snd #[x]) progE)
    let ty ← inferType (fE.beta #[mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``FnName) (mkConst ``Function) fnEntries[0]!.1 fnEntries[0]!.2])
    let .app (.app (.const ``Except us) ε) α := (← whnfR ty) | throwError "unexpected type {ty}"
    return (fE, mkApp3 (mkConst ``Except.ok us) ε α (mkConst ``Unit.unit))
  let mut pfs : Array Expr := #[]
  for (_, c) in fnEntries do
    let lhs := mkApp2 (mkConst ``Function.check_wf) c progE
    let type ← liftTermElabM (mkEq lhs okE)
    let pf ← liftTermElabM (mkEqRefl okE)
    pfs := pfs.push (← thm (c.constName! ++ `check_wf_eq) type pf)
  let mut l := mkApp (mkConst ``List.nil [0]) pairTy
  let nilTy ← liftTermElabM do mkEq (← mkAppM ``List.forM #[l, fE]) okE
  let mut acc ← liftTermElabM (do mkExpectedTypeHint (← mkEqRefl okE) nilTy)
  for i in [0:pfs.size] do
    let j := pfs.size - 1 - i
    let a := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``FnName) (mkConst ``Function) fnEntries[j]!.1 fnEntries[j]!.2
    acc := mkAppN (mkConst ``wf_forM_cons_ok) #[pairTy, fE, a, l, pfs[j]!, acc]
    l := mkApp3 (mkConst ``List.cons [0]) pairTy a l
  let fns := mkApp (mkConst ``Program.functions) progE
  let hf ← thm (base ++ `functions_check_wf) (← liftTermElabM do mkEq (← mkAppM ``List.forM #[fns, fE]) okE) acc
  let ho ← thm (base ++ `outside_check_wf) (← liftTermElabM do mkEq (mkApp (mkConst ``Program.check_wf_outside) progE) okE)
    (← liftTermElabM (mkEqRefl okE))
  discard <| thm (base ++ `check_wf_eq) (← liftTermElabM do mkEq (mkApp (mkConst ``Program.check_wf) progE) okE)
    (mkApp3 (mkConst ``Program.check_wf_of_parts) progE ho hf)

/-- `minirust_program_defs name from "file.json"`: `name : MiniRust.Program` from a `minimize` JSON dump, for a large program that
is only matched against bundles; `name.check_wf_eq : name.check_wf = .ok ()`. -/
elab "minirust_program_defs " id:ident " from " path:str : command => elabProgramDefs id path.getString

end MiniRust
