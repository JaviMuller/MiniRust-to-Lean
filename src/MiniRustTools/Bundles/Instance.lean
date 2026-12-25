import MiniRustTools.Bundles.Command

/-!
# Naming an instance of a bundle

```lean
minirust_generic_library_in prog from "x.json" fn 7 is IterFilter
minirust_generic_library_in prog from "x.json" fn 9 is IterFilter as IterFilter2
```
A program can contain the same generic function for several types or closures, each with its own
bodies, and each is a match of the same bundle. `minirust_generic_library_in` calls the match
`prog.IterFilter_names` and `prog.IterFilter_body`; `as C` calls it `prog.C_names` and
`prog.C_body` instead, so that the second match has a name of its own.
-/

namespace MiniRust

open Lean Elab Command Meta

/-- The command behind `minirust_generic_library_in … as …`: the kernel-checked match of function
`k` of `prog` with bundle `B`, under the names `prog.C_names` and `prog.C_body`. -/
def elabGenericLibraryAs (progId : Ident) (path : String) (k : Nat) (bId cId : Ident) :
    CommandElabM Unit := do
  let progName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo progId
  let B := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo
    (mkIdent (bId.getId ++ `Names))).getPrefix
  let prog ← readProgram path
  let some (nsE, vals, some pf) ← genericInst B prog k (some progName)
    | throwError "minirust_generic_library_in: function {k} of {path} does not match {B}"
  let short := cId.getId.toString
  let nsName := progName ++ Name.mkSimple s!"{short}_names"
  addDef nsName (mkConst (B ++ `Names)) nsE
  let ns := mkConst nsName
  let type := mkAppN (mkConst (B ++ `Body)) (#[mkConst progName, ns] ++ vals)
  let pf := pf.replace fun e => if e == nsE then some ns else none
  try
    liftCoreM <| addDecl <| .thmDecl
      { name := progName ++ Name.mkSimple s!"{short}_body", levelParams := [], type, value := pf }
  catch e =>
    throwError "minirust_generic_library_in: {progName} does not have {B}'s bodies: \
      {e.toMessageData}"
  let shown ← liftTermElabM <| vals.mapM fun v => do pure (m!"{← ppExpr v}")
  logInfo m!"{progName}.{short}_body: parameters {MessageData.joinSep shown.toList ", "}"

/-- `minirust_generic_library_in prog from "x.json" fn k is B as C`: like
`minirust_generic_library_in`, with the match called `prog.C_names` and `prog.C_body`. -/
syntax (name := genericLibraryAs)
  "minirust_generic_library_in " ident " from " str " fn " num " is " ident " as " ident : command

elab_rules : command
  | `(minirust_generic_library_in $p from $path fn $k is $b as $c) =>
    elabGenericLibraryAs p path.getString k.getNat b c

end MiniRust
