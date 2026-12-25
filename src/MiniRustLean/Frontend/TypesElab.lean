import MiniRustLean.Frontend.Program
import MiniRustLean.Frontend.Types

/-!
# `minirust_types`: a type dump as a Lean term

```lean
minirust_types cl0159Types from "types.json"
```
reads the type dump (`Frontend/Types.lean`, `minimize` patch 20) at elaboration time, relative to
the current file, and defines `cl0159Types : TypeTable` as its value written out, so that a proof
about the table (`cl0159Types.get? "i64" = some …`) reduces by `rfl` without running the JSON
decoder. The counterpart of `minirust_program` for the table that comes with the program; the
VerificationGym Rust adapter's `Prog` is the two together.
-/

namespace MiniRust
open Lean Elab Command

deriving instance ToExpr for TypeInfo
deriving instance ToExpr for TypeTable

/-- `minirust_types name from "file.json"`: `name : TypeTable`, the type dump in the file. -/
elab "minirust_types " id:ident " from " path:str : command => do
  let file := (← getFileName)
  let dir := (System.FilePath.mk file).parent.getD "."
  let p := dir / path.getString
  match MiniRust.Json.parseTypeTable (← IO.FS.readFile p) with
  | .error e => throwError "cannot import {p}: {e}"
  | .ok t =>
    let name := (← getCurrNamespace) ++ id.getId
    liftCoreM <| addAndCompile <| .defnDecl
      { name, levelParams := [], type := mkConst ``TypeTable, value := toExpr t,
        hints := .abbrev, safety := .safe }
    -- so that `simp [t]` can generate the definition's equation lemma
    liftCoreM <| enableRealizationsForConst name

end MiniRust
