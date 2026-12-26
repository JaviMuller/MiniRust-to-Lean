import MiniRustCore.Logic.Call
import MiniRustCore.Start.Program

/-!
# Library bundles: summaries that hold for every program containing the bodies

```lean
minirust_library BoxNewUninit from "box.json" fn 8
```
reads function 8 of a `minimize` JSON dump and every function it calls, directly or not (its
*closure*), and defines the **bundle** `BoxNewUninit`:
* `BoxNewUninit.Names`: a structure with one field per function of the closure, named after its
  Rust name (`Global_alloc_impl`, from `box.names`, written by `minimize` with
  `MINIMIZE_FN_NAMES`), and one per global or vtable the bodies refer to (`g2`, `v0`);
* one **template** per function, `BoxNewUninit.Global_alloc_impl : BoxNewUninit.Names → Function`:
  its body, with every function, global and vtable name it refers to replaced by the field of
  `ns : Names`. As for `minirust_program`, every block is its own constant and the fields are
  `rfl` lemmas in `minirust_unfold`, for every `ns`;
* `BoxNewUninit.Body prog ns`: program `prog` has every template's body under its name in `ns`
  (`FnIn`, one field per function);
* `BoxNewUninit.Ptrs fp ns`: every function of the closure has a pointer in the function table
  `fp` (`FnAt`).

A summary of a bundle's function quantifies over `prog`, `ns`, `Body prog ns` and `Ptrs fp ns`,
so it holds for every program that contains the bodies, whatever their names. The bodies are
the same in every program because `minimize` is deterministic (patch 19); only the names differ
(`Global::alloc_impl` is fn 16 in one program, fn 40 in another). A body's names are matched in
the order of their first occurrence in it, which does not depend on the program.

```lean
minirust_library_in getNext0 fn 8 is BoxNewUninit
```
defines `getNext0.BoxNewUninit_names : BoxNewUninit.Names` (the names of the closure in
`getNext0`, found by following the calls from function 8) and proves
`getNext0.BoxNewUninit_body : BoxNewUninit.Body getNext0 getNext0.BoxNewUninit_names`, checked
by the kernel: it fails if any body differs.
-/

namespace MiniRust
open Lean Elab Command Meta

/-- The names a function body refers to, in the order of their first occurrence in `e`
(pre-order): applications of `FnName.mk`, `GlobalName.mk`, `VTableName.mk` to a literal. -/
partial def collectNames (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let isName := e.isAppOfArity ``FnName.mk 1 || e.isAppOfArity ``GlobalName.mk 1 ||
    e.isAppOfArity ``VTableName.mk 1
  if isName then (if acc.contains e then acc else acc.push e) else
  match e with
  | .app f a => collectNames a (collectNames f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectNames b (collectNames t acc)
  | .mdata _ b | .proj _ _ b => collectNames b acc
  | _ => acc

/-- `∀ (x₁ : T₁) … (xₙ : Tₙ), e` or `fun …`, binding the loose bound variables `#(n-1) … #0`. -/
def bindTyped (params : List (Name × Expr)) (e : Expr) (lam : Bool) : Expr :=
  params.foldr (fun (x, t) acc => if lam then .lam x t acc .default else .forallE x t acc .default) e

/-- Add `name : type := value`, a function of the parameters when `value` mentions them; returns
how to refer to it applied to the parameters (as loose bound variables). -/
def addTypedDef (name : Name) (type value : Expr) (params : List (Name × Expr)) :
    CommandElabM Expr := do
  if value.hasLooseBVars then
    addDef name (bindTyped params type false) (bindTyped params value true)
    return applyParams (mkConst name) params.length
  addDef name type value
  return mkConst name

/-- Add `name : ∀ params, lhs = rhs` (by `rfl`) to `minirust_unfold`. -/
def addTypedFieldLemma (name : Name) (ty lhs rhs : Expr) (params : List (Name × Expr)) :
    CommandElabM Unit := do
  let eq := mkApp3 (mkConst ``Eq [1]) ty lhs rhs
  let refl := mkApp2 (mkConst ``Eq.refl [1]) ty lhs
  let (type, value) := if eq.hasLooseBVars then
      (bindTyped params eq false, bindTyped params refl true)
    else (eq, refl)
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
  elabCommand (← `(attribute [minirust_unfold] $(mkIdent name)))

/-- Read the program in `path` (relative to the current file). -/
def readProgram (path : String) : CommandElabM Program := do
  let file := (← getFileName)
  let dir := (System.FilePath.mk file).parent.getD "."
  let p := dir / path
  match MiniRust.Json.parseProgram (← IO.FS.readFile p) with
  | .error e => throwError "cannot import {p}: {e}"
  | .ok prog => pure prog

/-- `s` without its bracketed generic arguments (`<…>`, nested). -/
def stripGenerics (s : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  for c in s.toList do
    if c == '<' then depth := depth + 1
    else if c == '>' then depth := depth - 1
    else if depth == 0 then out := out.push c
  return out

/-- A Lean identifier from a Rust path: `shim(…)` suffix and generic arguments dropped, the self
type of `<T as Trait>::m` kept as `T`, then the last two segments (`Global_alloc_impl`,
`NonNull_as_mut_ptr`). -/
def rustIdent (s : String) : String := Id.run do
  let s := (s.splitOn " - shim").head!
  let mut path := stripGenerics s
  if s.startsWith "<" then
    -- the qualified self `<T as Trait>`: up to the matching `>`
    let mut depth := 0
    let mut j := 0
    for c in s.toList do
      j := j + 1
      if c == '<' then depth := depth + 1
      else if c == '>' then
        depth := depth - 1
        if depth == 0 then break
    let inner := (s.toList.drop 1 |>.take (j - 2)) |> String.ofList
    let selfTy := (inner.splitOn " as ").head!
    let rest := String.ofList (s.toList.drop j)
    path := stripGenerics selfTy ++ stripGenerics rest
  let segs := (path.splitOn "::").filter (· ≠ "")
  let segs := if segs.length ≥ 2 then segs.drop (segs.length - 2) else segs
  let raw := "_".intercalate segs
  let clean := String.ofList (raw.toList.map fun c => if c.isAlphanum then c else '_')
  return if clean.isEmpty || clean.front.isDigit then "fn_" ++ clean else clean

/-- The id of a name expression `FnName.mk n` (also for `GlobalName`, `VTableName`). -/
def nameId (e : Expr) : Nat := (e.appArg!.nat? <|> e.appArg!.rawNatLit?).getD 0

/-- The kind of a name expression: `f` (function), `g` (global), `v` (vtable). -/
def nameKind (e : Expr) : String :=
  let t := e.getAppFn.constName!.getPrefix
  if t == ``FnName then "f" else if t == ``GlobalName then "g" else "v"

/-- Run a command given as source text. -/
def runCommandSrc (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok stx => elabCommand stx
  | .error e => throwError "minirust_library: generated command does not parse: {e}\n{src}"

/-- The value of a definition that is a string or natural number literal. -/
def litOf (n : Name) : CommandElabM Literal := do
  let some v := (← getEnv).find? n >>= (·.value?) | throwError "missing {n}"
  match v with
  | .lit l => pure l
  | e => match e.nat? <|> e.rawNatLit? with
    | some k => pure (.natVal k)
    | none => throwError "{n} is not a literal"

/-- The directory of the source file that declares `n`: the current file's for a declaration of this
module; for an imported module, its file in the source search path (`LEAN_SRC_PATH`) or, when the
build does not set that, in the package its `.olean` lies in (`<package>/.lake/build/lib/lean/…`):
under the package's root or one of its top directories (a library's `srcDir`). -/
def declSourceDir (n : Name) : CommandElabM System.FilePath := do
  let some idx := (← getEnv).getModuleIdxFor? n
    | return (System.FilePath.mk (← getFileName)).parent.getD "."
  let mod := (← getEnv).header.moduleNames[idx.toNat]!
  if let some f ← (← getSrcSearchPath).findWithExt "lean" mod then return f.parent.getD "."
  let olean ← findOLean mod
  let mut dir := olean.parent
  while dir.isSome && (dir.bind (·.fileName)) != some ".lake" do dir := dir.bind (·.parent)
  let some pkg := dir.bind (·.parent) | throwError "no source file of module {mod}"
  let subdirs ← (← pkg.readDir).filterMapM fun e => do
    pure (if ← e.path.isDir then some e.path else none)
  for d in #[pkg] ++ subdirs do
    let f := modToFilePath d mod "lean"
    if ← f.pathExists then return f.parent.getD "."
  throwError "no source file of module {mod} in {pkg}"

/-- The file of the dump bundle `X` was taken from (`X.sourcePath`, relative to the file that
declares `X`). -/
def bundleDump (X : Name) : CommandElabM System.FilePath := do
  let .strVal src ← litOf (X ++ `sourcePath) | throwError "{X}.sourcePath"
  IO.FS.realPath ((← declSourceDir (X ++ `sourcePath)) / src)

/-- The value of a definition that is a list literal of strings. -/
def stringsOf (n : Name) : CommandElabM (List String) := do
  let some v := (← getEnv).find? n >>= (·.value?) | throwError "missing {n}"
  let mut e := v
  let mut out : Array String := #[]
  while e.isAppOfArity ``List.cons 3 do
    let .lit (.strVal s) := e.appFn!.appArg! | throwError "{n} is not a string list"
    out := out.push s
    e := e.appArg!
  unless e.isAppOfArity ``List.nil 1 do throwError "{n} is not a list literal"
  pure out.toList

/-- A body with its names numbered in the order of their first occurrence (`FnName.mk i`, …),
and the ids of the functions it calls in that order: two bodies are the same up to names when
their numbered forms are equal. -/
def numberedBody (f : Function) : Expr × Array Nat :=
  let ns := collectNames (toExpr f)
  let e := (toExpr f).replace fun s => (ns.idxOf? s).map fun i =>
    if nameKind s == "f" then toExpr (FnName.mk i)
    else if nameKind s == "g" then toExpr (GlobalName.mk i) else toExpr (VTableName.mk i)
  (e, (ns.filter (nameKind · == "f")).map nameId)

/-- The root, in program `prog` (Rust names `rustNames`), of bundle `X` taken from another dump
`src` (a full path; root `r₀` there): the function with the same Rust name. Its closure is checked against
the one in `src`, body by body up to names, so that a mismatch fails here rather than when a
program is matched (`minirust_library_in`, where the kernel checks every body). -/
def foreignRoot (X : Name) (src : System.FilePath) (r₀ : Nat) (prog : Program)
    (rustNames : List (Nat × String)) : CommandElabM Nat := do
  let srcProg ← readProgram src.toString
  let srcNamesPath := src.withExtension "names"
  let txt ← IO.FS.readFile srcNamesPath
  let srcNames := (txt.splitOn "\n").filterMap fun l => match l.splitOn "\t" with
    | [n, s] => n.toNat?.map (·, s)
    | _ => none
  let some rn := srcNames.lookup r₀ | throwError "minirust_library: no Rust name of {X}'s root"
  let r ← match rustNames.filter (·.2 == rn) with
    | [(r, _)] => pure r
    | [] => throwError "minirust_library: {X}'s root `{rn}` is not in this program"
    | _ => throwError "minirust_library: {X}'s root `{rn}` is ambiguous in this program"
  -- both closures, in parallel
  let mut todo : Array (Nat × Nat) := #[(r₀, r)]
  let mut seen : Std.HashSet Nat := {}
  while todo.size > 0 do
    let (a, b) := todo[todo.size - 1]!
    todo := todo.pop
    if seen.contains a then continue
    seen := seen.insert a
    let some fa := srcProg.functions.get? ⟨a⟩ | throwError "minirust_library: no fn {a} in {src}"
    let some fb := prog.functions.get? ⟨b⟩ | throwError "minirust_library: no fn {b}"
    let (ea, ca) := numberedBody fa
    let (eb, cb) := numberedBody fb
    unless ea == eb && ca.size == cb.size do
      throwError "minirust_library: {X}: fn {a} of {src} (`{(srcNames.lookup a).getD "?"}`) and \
        fn {b} here differ"
    todo := todo ++ ca.zip cb
  pure r

/-- The theorem `B.ptrs_of_fns`: `B.Ptrs` from `B.Body`, in a program whose functions all have a
pointer (`EntrySummary`'s hypothesis): the used bundles' by theirs, `B`'s functions by
`FnIn.ptr`. `binders`/`args` are the parameters of a generic bundle. -/
def ptrsOfFnsSrc (Bs : String) (subs : List (Name × String)) (fields : List String)
    (binders args : String) : String :=
  s!"/-- Every function of `{Bs}` has a pointer when every function of the program does. -/\n\
    theorem {Bs}.ptrs_of_fns \{prog : MiniRust.Program} \{fp : MiniRust.Map MiniRust.FnName \
      (MiniRust.ThinPointer MiniRust.BasicProvenance)} \{ns : {Bs}.Names}{binders}\n    \
      (hB : {Bs}.Body prog ns{args}) (hfn : ∀ x ∈ prog.functions, ∃ q, MiniRust.FnAt fp x.1 q) :\n    \
      {Bs}.Ptrs fp ns where\n" ++
    "\n".intercalate (subs.map (fun (X, short) => s!"  {short} := {X}.ptrs_of_fns hB.{short} hfn") ++
      fields.map fun f => s!"  {f} := MiniRust.FnIn.ptr hB.{f} hfn")

/-- The command behind `minirust_library`: the bundle `B` of function `root` of the program in
`path` and of every function it calls (directly or not), except the closures of the bundles it
`uses` (entered through their roots). -/
def elabLibrary (id : Ident) (path : String) (root : Nat) (uses : Array Ident) :
    CommandElabM Unit := do
  let prog ← readProgram path
  let file := (← getFileName)
  let dir := (System.FilePath.mk file).parent.getD "."
  let dump ← IO.FS.realPath (dir / path)
  let namesPath := dir / ((System.FilePath.mk path).withExtension "names")
  let rustNames : List (Nat × String) ← do
    if ← namesPath.pathExists then
      let txt ← IO.FS.readFile namesPath
      pure <| (txt.splitOn "\n").filterMap fun l => match l.splitOn "\t" with
        | [n, s] => n.toNat?.map (·, s)
        | _ => none
    else pure []
  -- the bundles used: their full names, short names and roots (in this program)
  let mut subs : Array (Name × String × Nat) := #[]
  for u in uses do
    let X := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo
      (mkIdent (u.getId ++ `Names))).getPrefix
    let src ← bundleDump X
    let .natVal r₀ ← litOf (X ++ `rootId) | throwError "{X}.rootId"
    let r ← if src == dump then pure r₀ else foreignRoot X src r₀ prog rustNames
    subs := subs.push (X, X.getString!, r)
  let subOf (k : Nat) : Option (Name × String × Nat) := subs.find? (·.2.2 == k)
  -- the closure, in breadth-first order from the root; each function's names in order
  let mut order : Array Nat := #[root]
  let mut refsOf : Std.HashMap Nat (Array Expr) := {}
  let mut i := 0
  let mut others : Array Expr := #[]
  while i < order.size do
    let k := order[i]!
    i := i + 1
    let some f := prog.functions.get? ⟨k⟩
      | throwError "minirust_library: no function {k} in {path}"
    let ns := collectNames (toExpr f)
    refsOf := refsOf.insert k ns
    for e in ns do
      if nameKind e == "f" then
        unless order.contains (nameId e) || (subOf (nameId e)).isSome do
          order := order.push (nameId e)
      else unless others.contains e do others := others.push e
  -- field names
  let mut used : Std.HashSet String := Std.HashSet.ofList (subs.toList.map (·.2.1))
  let mut fieldOf : Std.HashMap Nat String := {}
  for k in order do
    let base := rustIdent ((rustNames.lookup k).getD s!"fn_{k}")
    let nm := if used.contains base then s!"{base}_{k}" else base
    used := used.insert nm
    fieldOf := fieldOf.insert k nm
  let fieldOfName (e : Expr) : String :=
    if nameKind e == "f" then
      match subOf (nameId e) with
      | some (_, short, _) => "@" ++ short
      | none => fieldOf[nameId e]!
    else s!"{nameKind e}{nameId e}"
  let B := (← getCurrNamespace) ++ id.getId
  let Bs := id.getId.toString
  -- `B.Names`
  let subFields := subs.toList.map fun (X, short, r) =>
    s!"  /-- the names of `{X}` (`{(rustNames.lookup r).getD s!"fn {r}"}` and what it calls) -/" ++
      s!"\n  {short} : {X}.Names"
  let fnFields := order.toList.map fun k =>
    s!"  /-- `{(rustNames.lookup k).getD s!"fn {k}"}` -/\n  {fieldOf[k]!} : MiniRust.FnName"
  let otherFields := others.toList.map fun e =>
    let t := if nameKind e == "g" then "MiniRust.GlobalName" else "MiniRust.VTableName"
    s!"  {fieldOfName e} : {t}"
  runCommandSrc (s!"/-- The names, in one program, of `{Bs}`'s functions (and of the globals \
    and vtables they refer to). -/\nstructure {Bs}.Names where\n" ++
    "\n".intercalate (subFields ++ fnFields ++ otherFields))
  let namesTy := mkConst (B ++ `Names)
  let params : List (Name × Expr) := [(`ns, namesTy)]
  -- the expression of a name in a template: `ns.field`, or `ns.A.root` for a used bundle `A`
  let mut subRootField : Std.HashMap Nat String := {}
  for (X, _, r) in subs do
    let .strVal rf ← litOf (X ++ `rootField) | throwError "{X}.rootField"
    subRootField := subRootField.insert r rf
  let nameExpr (e : Expr) : Expr :=
    match (if nameKind e == "f" then subOf (nameId e) else none) with
    | some (X, short, r) =>
      mkApp (mkConst (X ++ `Names ++ Name.mkSimple subRootField[r]!))
        (mkApp (mkConst (B ++ `Names ++ Name.mkSimple short)) (mkBVar 0))
    | none => mkApp (mkConst (B ++ `Names ++ Name.mkSimple (fieldOfName e))) (mkBVar 0)
  -- one template per function, its names replaced by `ns.field`
  for k in order do
    let some f := prog.functions.get? ⟨k⟩ | unreachable!
    let ns := refsOf[k]!
    let abst (e : Expr) : Expr := e.replace fun s =>
      if ns.contains s then some (nameExpr s) else none
    let fb := B ++ Name.mkSimple fieldOf[k]!
    let mut bbEntries : List (Expr × Expr) := []
    for (bbName, b) in f.blocks do
      let bbConstName := fb ++ Name.mkSimple s!"bb_{bbName.id}"
      let c ← addTypedDef bbConstName (mkConst ``BasicBlock) (abst (toExpr b)) params
      addTypedFieldLemma (bbConstName ++ `statements_eq)
        (mkApp (mkConst ``List [0]) (mkConst ``Statement))
        (mkApp (mkConst ``BasicBlock.statements) c) (abst (toExpr b.statements)) params
      addTypedFieldLemma (bbConstName ++ `terminator_eq) (mkConst ``Terminator)
        (mkApp (mkConst ``BasicBlock.terminator) c) (abst (toExpr b.terminator)) params
      addTypedFieldLemma (bbConstName ++ `kind_eq) (mkConst ``BbKind)
        (mkApp (mkConst ``BasicBlock.kind) c) (toExpr b.kind) params
      bbEntries := bbEntries ++ [(toExpr bbName, c)]
    let blocks := mkPairList (mkConst ``BbName) (mkConst ``BasicBlock) bbEntries
    let fnVal := mkAppN (mkConst ``Function.mk)
      #[toExpr f.locals, toExpr f.args, toExpr f.ret, toExpr f.calling_convention, blocks,
        toExpr f.start, toExpr f.implicit_writes]
    -- always a function of `ns`, so that every template has the same shape
    addDef fb (bindTyped params (mkConst ``Function) false) (bindTyped params fnVal true)
    let c := mkApp (mkConst fb) (mkBVar 0)
    let fld (fieldName : Name) (ty rhs : Expr) :=
      addTypedFieldLemma (fb ++ (fieldName.appendAfter "_eq")) ty
        (mkApp (mkConst (``Function ++ fieldName)) c) rhs params
    fld `locals (toTypeExpr (Map LocalName Ty)) (toExpr f.locals)
    fld `args (toTypeExpr (List LocalName)) (toExpr f.args)
    fld `ret (mkConst ``LocalName) (toExpr f.ret)
    fld `calling_convention (mkConst ``CallingConvention) (toExpr f.calling_convention)
    fld `blocks (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``BbName)
      (mkConst ``BasicBlock))) blocks
    fld `start (mkConst ``BbName) (toExpr f.start)
    fld `implicit_writes (mkConst ``Bool) (toExpr f.implicit_writes)
    -- the fields this body refers to, in order (for `minirust_library_in`)
    addDef (fb ++ `refs) (toTypeExpr (List String)) (toExpr (ns.toList.map fieldOfName))
  addDef (B ++ `rootField) (mkConst ``String) (toExpr fieldOf[root]!)
  addDef (B ++ `rootId) (mkConst ``Nat) (toExpr root)
  addDef (B ++ `sourcePath) (mkConst ``String) (toExpr path)
  -- `B.Body prog ns`, `B.Ptrs fp ns`
  let subBody := subs.toList.map fun (X, short, _) => s!"  {short} : {X}.Body prog ns.{short}"
  let bodyFields := order.toList.map fun k =>
    s!"  {fieldOf[k]!} : MiniRust.FnIn prog ns.{fieldOf[k]!} ({Bs}.{fieldOf[k]!} ns)"
  runCommandSrc (s!"/-- Program `prog` has `{Bs}`'s bodies under the names `ns`. -/\n\
    structure {Bs}.Body (prog : MiniRust.Program) (ns : {Bs}.Names) : Prop where\n" ++
    "\n".intercalate (subBody ++ bodyFields))
  let subPtrs := subs.toList.map fun (X, short, _) => s!"  {short} : {X}.Ptrs fp ns.{short}"
  let ptrFields := order.toList.map fun k =>
    s!"  {fieldOf[k]!} : ∃ p, MiniRust.FnAt fp ns.{fieldOf[k]!} p"
  runCommandSrc (s!"/-- Every function of `{Bs}` has a pointer in the function table `fp`. -/\n\
    structure {Bs}.Ptrs (fp : MiniRust.Map MiniRust.FnName \
      (MiniRust.ThinPointer MiniRust.BasicProvenance)) (ns : {Bs}.Names) : Prop where\n" ++
    "\n".intercalate (subPtrs ++ ptrFields))
  runCommandSrc (ptrsOfFnsSrc Bs (subs.toList.map fun (X, short, _) => (X, short))
    (order.toList.map (fieldOf[·]!)) "" "")
  logInfo m!"minirust_library {Bs}: function {root} of {path} and the {order.size - 1} \
    functions it calls{if subs.isEmpty then "" else s!" besides {subs.toList.map (·.2.1)}"}; \
    fields: {", ".intercalate (order.toList.map (fieldOf[·]!))}"

/-- `minirust_library B from "file.json" fn N [uses A₁, …]`: the bundle `B` of function `N` and
the functions it calls (from the dump, with the Rust names from `file.names`, written by
`minimize` with `MINIMIZE_FN_NAMES`): `B.Names`, one template `B.<name> : B.Names → Function`
per function, `B.Body prog ns` (every body is in `prog` under its name) `B.Ptrs fp ns`
(every function has a pointer) and `B.ptrs_of_fns` (it holds in a program whose functions all
have one). Dump paths are relative to the file they are written in. A bundle `Aᵢ` it uses is
entered through its root only (in this dump, or, for a bundle of another dump, the function with
the same Rust name, its closure checked body by body against that dump's): its closure is not copied, `B.Names`, `B.Body`, `B.Ptrs` have a field
`Aᵢ` holding `Aᵢ`'s, so that `B`'s summaries apply `Aᵢ`'s. -/
syntax "minirust_library " ident " from " str " fn " num (" uses " ident,+)? : command

elab_rules : command
  | `(minirust_library $id from $path fn $k) => elabLibrary id path.getString k.getNat #[]
  | `(minirust_library $id from $path fn $k uses $us,*) =>
    elabLibrary id path.getString k.getNat us.getElems

/-- The names and the `Body` proof of bundle `B` in program `prog`, with `B`'s root at
function `k` of `prog`: follow the calls from `k`, matching each body's names (in the order of
first occurrence) with the template's fields. -/
partial def instBundle (progName B : Name) (k : Nat) : CommandElabM (Expr × Expr) := do
  let targetNames (id : Nat) : CommandElabM (Array Expr) := do
    let fnConst := progName ++ Name.mkSimple s!"fn_{id}"
    let some v := (← getEnv).find? fnConst >>= (·.value?)
      | throwError "minirust_library_in: {progName} has no function {id}"
    let body ← liftTermElabM <| Meta.transform v (pre := fun e => do
      if let .const c _ := e then
        if fnConst.isPrefixOf c then
          if let some w := (← getEnv).find? c >>= (·.value?) then return .visit w
      return .continue)
    pure (collectNames body)
  let .strVal rootField ← litOf (B ++ `rootField) | throwError "{B}.rootField"
  let some info := getStructureInfo? (← getEnv) (B ++ `Names)
    | throwError "{B}.Names is not a structure"
  let mut assign : Std.HashMap String Expr := {}
  let mut subVals : Std.HashMap String (Expr × Expr) := {}
  assign := assign.insert rootField (toExpr (⟨k⟩ : FnName))
  let mut todo : Array (String × Nat) := #[(rootField, k)]
  let mut done : Std.HashSet String := {}
  while todo.size > 0 do
    let (fld, tid) := todo.back!
    todo := todo.pop
    if done.contains fld then continue
    done := done.insert fld
    let refs ← stringsOf (B ++ Name.mkSimple fld ++ `refs)
    let tns ← targetNames tid
    unless refs.length == tns.size do
      throwError "minirust_library_in: function {tid} of {progName} refers to {tns.size} names, \
        {B}.{fld} to {refs.length}: not the same body"
    for r in refs, e in tns.toList do
      match assign[r]? with
      | some e' => unless e' == e do
          throwError "minirust_library_in: {B}.{fld}'s name {r} is both {e'} and {e} in {progName}"
      | none =>
        assign := assign.insert r e
        if r.startsWith "@" then
          -- the root of a used bundle: its names and proof, recursively
          let short := r.drop 1 |>.toString
          let fty ← liftTermElabM <| Meta.inferType (mkConst (B ++ `Names ++ Name.mkSimple short))
          let X := (fty.bindingBody!.getAppFn.constName!).getPrefix
          subVals := subVals.insert short (← instBundle progName X (nameId e))
        else if nameKind e == "f" then todo := todo.push (r, nameId e)
  let mut args : Array Expr := #[]
  for f in info.fieldNames do
    match subVals[f.toString]?, assign[f.toString]? with
    | some (v, _), _ => args := args.push v
    | none, some e => args := args.push e
    | none, none => throwError "minirust_library_in: no name for {B}.Names.{f} in {progName}"
  let nsE := mkAppN (mkConst (B ++ `Names ++ `mk)) args
  let some binfo := getStructureInfo? (← getEnv) (B ++ `Body)
    | throwError "{B}.Body is not a structure"
  let mut pfs : Array Expr := #[mkConst progName, nsE]
  for f in binfo.fieldNames do
    match subVals[f.toString]? with
    | some (_, pf) => pfs := pfs.push pf
    | none =>
      let someInst ← liftTermElabM <| Meta.mkAppM ``Option.some #[mkApp (mkConst (B ++ f)) nsE]
      pfs := pfs.push (← liftTermElabM <| Meta.mkEqRefl someInst)
  return (nsE, mkAppN (mkConst (B ++ `Body ++ `mk)) pfs)

/-- What both `…_in` commands end with: define `prog.C_names := nsE` and prove `prog.C_body : B.Body prog prog.C_names v₀ …` by `pf`. The kernel
checks it: every lookup `prog.functions.get? n` reduces to the template. -/
def addMatch (cmd : String) (progName B : Name) (short : String) (nsE : Expr) (vals : Array Expr) (pf : Expr) : CommandElabM Unit := do
  let nsName := progName ++ Name.mkSimple s!"{short}_names"
  addDef nsName (mkConst (B ++ `Names)) nsE
  let ns := mkConst nsName
  let type := mkAppN (mkConst (B ++ `Body)) (#[mkConst progName, ns] ++ vals)
  let value := pf.replace fun e => if e == nsE then some ns else none
  try
    liftCoreM <| addDecl <| .thmDecl { name := progName ++ Name.mkSimple s!"{short}_body", levelParams := [], type, value }
  catch e =>
    throwError "{cmd}: {progName} does not have {B}'s bodies under the names found: {e.toMessageData}"

/-- The name of a match: `C` of `… is B as C`, else the bundle's own. -/
def matchName (B : Name) (as? : Option Ident) : String := (as?.map (·.getId.toString)).getD B.getString!

/-- The command behind `minirust_library_in`. -/
def elabLibraryIn (progId : Ident) (k : Nat) (bId : Ident) (as? : Option Ident) : CommandElabM Unit := do
  let progName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo progId
  let B := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo
    (mkIdent (bId.getId ++ `Names))).getPrefix
  let (nsE, pf) ← instBundle progName B k
  addMatch "minirust_library_in" progName B (matchName B as?) nsE #[] pf

/-- `minirust_library_in prog fn k is B`: `prog`'s function `k` is `B`'s root; define
`prog.B_names : B.Names` (the names of `B`'s functions in `prog`, found by following the calls
from `k`, into the bundles `B` uses) and prove `prog.B_body : B.Body prog prog.B_names`
(checked by the kernel). `… is B as C` calls them `prog.C_names` and `prog.C_body`: a program can contain the same code twice. -/
syntax "minirust_library_in " ident " fn " num " is " ident (" as " ident)? : command

elab_rules : command
  | `(minirust_library_in $p fn $k is $b $[as $c]?) => elabLibraryIn p k.getNat b c

/-! ## Type-generic library bundles

```lean
minirust_generic_library RcStrongG from "rust/rc.json" fn 171 also 187
```
defines a bundle like `minirust_library` (above) whose templates are generic
in what differs between several *instances* of the same code: function 171 and function 187 are
`<RcInner<RefCell<T>> as RcInnerPtr>::strong` for two payload types `T` (`Node`, `DNode` of
`rust/rc.rs`); `also 58 in "other.json"` takes an instance from another dump. The closures of
the roots are walked in parallel (they must call the same
functions in the same order) and every body is *anti-unified*: where the instances have the same
head constant the template has it too, and every subterm where they differ becomes a
**parameter** of the bundle. The field list of a struct type (`Ty.Tuple`) whose fields have
different offsets or number is not entered: it becomes one parameter as a whole (the payload's
fields, not a list of their pieces), while the struct's head layout (its size and alignment)
stays in the template, so that `Ty.layout` of the payload type computes. The other parameters are the layout numbers
that depend on `T` (the size of `RcInner<RefCell<T>>`, of `T`, …). Two places with the same
values in every instance share a parameter.

Every template, `B.Body prog ns p₀ … pₘ` and the field lemmas take the parameters after `ns`;
`B.Ptrs` does not depend on them. A summary quantifies over them like over `ns`, with whatever
hypotheses about them its proof needs.

Without `also`, the bundle has one instance and no parameters of its own: an ordinary bundle,
which can use generic ones (a drop chain of one layout through the generic summaries of its
parts).

`uses A₁, …` works as for `minirust_library`: `Aᵢ`'s closure is entered through its root only,
and `B.Names`, `B.Body`, `B.Ptrs` have a field `Aᵢ`. A used generic bundle is found by matching
its root's template against the callees; its parameters are expressed by `B`'s (the parameter of
`B` with the same values in every instance, or a new one; for a bundle of one instance, a
constant `B.cᵢ`). A used bundle's parameter stays a parameter even when `B`'s instances agree on
it (two payload types of the same size), so that `B` is as generic as what it uses. A used plain
bundle (`minirust_library`) is found by its root's id in the same dump, or by its Rust name in
another one (its closure checked against that dump's, as `minirust_library` does).

`leaving L₁, …` (functions of instance 0's dump): `Lᵢ` gets a field of `B.Names` but no template, and
its closure is not entered: code the summary never runs whose shape depends on the payload (the
drop glue of `T` in the unwind blocks of a constructor). `B.Body` and `B.Ptrs` say nothing of it.

```lean
minirust_generic_library_in prog from "prog.json" fn k is RcStrongG
```
matches function `k` of the program (and its closure, into the used bundles) against the
templates, finds the names and the parameters' values, and proves
`prog.RcStrongG_body : RcStrongG.Body prog ns v₀ … vₘ`, checked by the kernel (`prog` is the
program of `prog.json`, from `minirust_program`). `… is RcStrongG as C` calls the match `prog.C_names` and `prog.C_body`: a program can contain
the same generic function for several types or closures, and each is a match of the same bundle. Without `fn k`, it reports every function of
the program that matches the root (to find an instance in a program without names).

The instances only guide the abstraction: a program with a new payload type is accepted when its
bodies match the templates, whatever its layout, and the kernel checks every body.
-/

/-- The elements of a list literal (`List.cons`/`List.nil` applications). -/
partial def listElems? (e : Expr) : Option (Array Expr) :=
  if e.isAppOfArity ``List.nil 1 then some #[]
  else if e.isAppOfArity ``List.cons 3 then
    (listElems? e.appArg!).map (#[e.appFn!.appArg!] ++ ·)
  else none

/-- The field offsets of a `Ty.Tuple` literal. -/
def tupleShape? (e : Expr) : Option (Array Expr) := do
  guard (e.isAppOfArity ``Ty.Tuple 3)
  let fs ← listElems? (e.getArg! 0)
  fs.mapM fun p => if p.isAppOfArity ``Prod.mk 4 then some (p.getArg! 2) else none

/-- The parameters found so far: each one's value in every instance, and its type. -/
structure GenParams where
  vals : Array (Array Expr) := #[]
  types : Array Expr := #[]

/-- The placeholder of parameter `i` in a template before it is closed. -/
def genFVar (i : Nat) : Expr := .fvar ⟨Name.mkNum `_minirustGenericParam i⟩

/-- The placeholder of `ns` in a template before it is closed. -/
def genNsFVar : Expr := .fvar ⟨`_minirustGenericNs⟩

/-- A numeric literal (`Nat`, raw or `OfNat`, or `Int`). -/
def isNumLit (e : Expr) : Bool := e.nat?.isSome || e.rawNatLit?.isSome || e.int?.isSome

/-- The same head constant (levels ignored) and number of arguments. -/
def sameApp (a b : Expr) : Bool :=
  a.getAppFn.isConst && b.getAppFn.isConst &&
    a.getAppFn.constName! == b.getAppFn.constName! && a.getAppNumArgs == b.getAppNumArgs

/-- The parameter with values `es` (one per instance), added if new. -/
def genParam (es : Array Expr) : StateT GenParams MetaM Nat := do
  let st ← get
  match st.vals.findIdx? (· == es) with
  | some i => return i
  | none =>
    let ty ← inferType es[0]!
    set { st with vals := st.vals.push es, types := st.types.push ty }
    return st.vals.size

/-- Anti-unify the instances `es` (closed terms of the same type): the common term, with a
placeholder `genFVar i` for each place where they differ. -/
partial def antiUnify (es : Array Expr) : StateT GenParams MetaM Expr := do
  let e0 := es[0]!
  if es.all (· == e0) then return e0
  let n := e0.getAppNumArgs
  let sameHead := !isNumLit e0 && es.all (sameApp e0 ·)
  let shapeOk := !(e0.getAppFn.isConstOf ``Ty.Tuple) ||
    match tupleShape? e0 with
    | some s0 => es.all fun e => tupleShape? e == some s0
    | none => false
  if sameHead && shapeOk then
    let mut args := #[]
    for i in [0:n] do
      args := args.push (← antiUnify (es.map (·.getArg! i)))
    return mkAppN e0.getAppFn args
  if sameHead then
    -- structs of different shapes: only the field list is a parameter, the head layout (size,
    -- alignment) stays visible, so that `Ty.layout` computes on the template
    let fields := genFVar (← genParam (es.map (·.getArg! 0)))
    return mkAppN e0.getAppFn #[fields, ← antiUnify (es.map (·.getArg! 1)),
      ← antiUnify (es.map (·.getArg! 2))]
  return genFVar (← genParam es)

/-- `e` with the names `from` (in order) replaced by `to`. -/
def renameNames (fromNs toNs : Array Expr) (e : Expr) : Expr :=
  e.replace fun s => (fromNs.idxOf? s).map fun i => toNs[i]!

/-- One function of a generic bundle: its id in instance 0, and its templates (with
placeholders, names as in instance 0). -/
structure GenFn where
  id : Nat
  names : Array Expr
  blocks : List (BbName × Expr × Expr × Expr × BbKind)  -- block, statements, terminator, kind
  locals : Expr
  args : Expr
  ret : Expr
  cc : Expr
  start : Expr
  iw : Expr
  deriving Inhabited

/-- The closure of `roots[0]` in `progs[0]` (breadth-first, not entering the functions
`stops`), the corresponding ids in the other instances (`roots[j]` in `progs[j]`, walked in
parallel), and every function's templates. -/
def genericClosure (progs : Array Program) (roots : Array Nat) (stops : Array Nat) :
    MetaM (Array GenFn × Array Expr × GenParams × Array (Std.HashMap Nat Nat)) := do
  let root := roots[0]!
  let getFnIn (j k : Nat) : MetaM Function := do
    let some f := progs[j]!.functions.get? ⟨k⟩
      | throwError "minirust_generic_library: no function {k} in instance {j}'s dump"
    pure f
  let getFn := getFnIn 0
  let mut order : Array Nat := #[root]
  let mut others : Array Expr := #[]
  let mut i := 0
  while i < order.size do
    let k := order[i]!
    i := i + 1
    for e in collectNames (toExpr (← getFn k)) do
      if nameKind e == "f" then
        unless order.contains (nameId e) || stops.contains (nameId e) do
          order := order.push (nameId e)
      else unless others.contains e do others := others.push e
  let mut maps : Array (Std.HashMap Nat Nat) := #[]
  for j in [1:roots.size] do
    let rj := roots[j]!
    let mut m : Std.HashMap Nat Nat := {}
    let mut todo : Array (Nat × Nat) := #[(root, rj)]
    while todo.size > 0 do
      let (a, b) := todo.back!
      todo := todo.pop
      if m.contains a then
        unless m[a]! == b do
          throwError "minirust_generic_library: fn {a} corresponds to both {m[a]!} and {b}"
        continue
      m := m.insert a b
      if stops.contains a then continue
      let na := collectNames (toExpr (← getFn a))
      let nb := collectNames (toExpr (← getFnIn j b))
      unless na.size == nb.size && (na.zip nb).all (fun (x, y) => nameKind x == nameKind y) do
        throwError "minirust_generic_library: fn {a} and fn {b} refer to different names"
      for (x, y) in na.zip nb do
        if nameKind x == "f" then todo := todo.push (nameId x, nameId y)
    maps := maps.push m
  let mut out : Array GenFn := #[]
  let mut st : GenParams := {}
  for k in order do
    let f0 ← getFn k
    let ns0 := collectNames (toExpr f0)
    let mut fs : Array Function := #[f0]
    for h : j in [0:maps.size] do fs := fs.push (← getFnIn (j + 1) maps[j][k]!)
    let ren (f : Function) (e : Expr) : Expr := renameNames (collectNames (toExpr f)) ns0 e
    let au (g : Function → Expr) : StateT GenParams MetaM Expr :=
      antiUnify (fs.map fun f => ren f (g f))
    unless fs.all (·.blocks.length == f0.blocks.length) do
      throwError "minirust_generic_library: the instances of fn {k} have different blocks"
    let mut blocks := []
    for j in [0:f0.blocks.length] do
      let (bn, b) := f0.blocks[j]!
      unless fs.all (fun f => f.blocks[j]!.1 == bn) do
        throwError "minirust_generic_library: the instances of fn {k} have different blocks"
      let (tb, st') ← (au fun f => toExpr f.blocks[j]!.2).run st
      let (ts, st') ← (au fun f => toExpr f.blocks[j]!.2.statements).run st'
      let (tt, st') ← (au fun f => toExpr f.blocks[j]!.2.terminator).run st'
      st := st'
      blocks := blocks ++ [(bn, tb, ts, tt, b.kind)]
    let (locals, st') ← (au fun f => toExpr f.locals).run st
    let (args, st') ← (au fun f => toExpr f.args).run st'
    let (ret, st') ← (au fun f => toExpr f.ret).run st'
    let (cc, st') ← (au fun f => toExpr f.calling_convention).run st'
    let (start, st') ← (au fun f => toExpr f.start).run st'
    let (iw, st') ← (au fun f => toExpr f.implicit_writes).run st'
    st := st'
    out := out.push { id := k, names := ns0, blocks, locals, args, ret, cc, start, iw }
  pure (out, others, st, maps)

/-! ## Matching a program against a bundle's templates -/

/-- The value of a definition that is a list literal of natural numbers. -/
def natsOf (n : Name) : CommandElabM (List Nat) := do
  let some v := (← getEnv).find? n >>= (·.value?) | throwError "missing {n}"
  let some l := listElems? v | throwError "{n} is not a list literal"
  pure (l.toList.filterMap fun e => e.nat? <|> e.rawNatLit?)

/-- Whether `X` is a bundle of `minirust_generic_library`. -/
def isGenericBundle (X : Name) : CommandElabM Bool :=
  return (← getEnv).contains (X ++ `numParams)

/-- What a match found: parameter values and names (`field ↦ FnName.mk n`, `@short ↦` the root
name of the used bundle `short`). -/
structure MatchSt where
  params : Std.HashMap Nat Expr := {}
  names : Std.HashMap String Expr := {}

/-- Assign `k ↦ v`, failing on a conflict. -/
def MatchSt.assignName (k : String) (v : Expr) : StateT MatchSt Option Unit := do
  match (← get).names[k]? with
  | some v' => unless v' == v do failure
  | none => modify fun st => { st with names := st.names.insert k v }

/-- Match a template of bundle `B` (placeholders for `ns` and the parameters) against a term. -/
partial def matchT (B : Name) (t e : Expr) : StateT MatchSt Option Unit := do
  if let .fvar ⟨.num `_minirustGenericParam i⟩ := t then
    match (← get).params[i]? with
    | some v => unless v == e do failure
    | none => modify fun st => { st with params := st.params.insert i e }
    return
  if let .app (.const c _) a := t then
    if a == genNsFVar && (B ++ `Names).isPrefixOf c then
      MatchSt.assignName c.getString! e
      return
    if let .app (.const c' _) a' := a then
      if a' == genNsFVar && (B ++ `Names).isPrefixOf c' && c.getPrefix.isStr &&
          c.getPrefix.getString! == "Names" then
        MatchSt.assignName ("@" ++ c'.getString!) e
        return
  if t == e then return
  unless sameApp t e do failure
  for i in [0:t.getAppNumArgs] do
    matchT B (t.getArg! i) (e.getArg! i)

/-- The template of function field `fld` of generic bundle `B` (`m` parameters): its
components and blocks, with the placeholders, block constants unfolded. -/
def envTemplate (B : Name) (fld : String) (m : Nat) :
    CommandElabM (Array Expr × Array (Expr × Expr)) := do
  let fb := B ++ Name.mkSimple fld
  let env ← getEnv
  let some v := env.find? fb >>= (·.value?) | throwError "missing {fb}"
  let t := v.beta (#[genNsFVar] ++ (Array.range m).map genFVar)
  unless t.isAppOfArity ``Function.mk 7 do throwError "{fb} is not a function literal"
  let a := t.getAppArgs
  let some bs := listElems? a[4]! | throwError "{fb}'s blocks are not a list literal"
  let blocks ← bs.mapM fun p => do
    let bb := p.getArg! 3
    let .const c _ := bb.getAppFn | throwError "{fb}: a block is not a constant"
    let some w := env.find? c >>= (·.value?) | throwError "missing {c}"
    pure (p.getArg! 2, w.beta bb.getAppArgs)
  pure (#[a[0]!, a[1]!, a[2]!, a[3]!, a[5]!, a[6]!], blocks)

/-- An instance of bundle `B` at function `k` of `prog`: its names `B.Names.mk …`, the
parameters' values and, given the name of the program's constant, the proof of `B.Body`.
Generic bundles are matched against their templates; a plain bundle (`minirust_library`) is
instantiated by `instBundle` (only with a program constant: without one its names are not
needed). -/
partial def genericInst (B : Name) (prog : Program) (k : Nat) (progName? : Option Name) :
    CommandElabM (Option (Expr × Array Expr × Option Expr)) := do
  unless ← isGenericBundle B do
    let some progName := progName? | return some (mkConst ``Unit.unit, #[], none)
    let (nsE, pf) ← instBundle progName B k
    return some (nsE, #[], some pf)
  let .natVal m ← litOf (B ++ `numParams) | throwError "{B}.numParams"
  let .strVal rootField ← litOf (B ++ `rootField) | throwError "{B}.rootField"
  let subs ← stringsOf (B ++ `subs)
  let leaves ← stringsOf (B ++ `leaves)
  let mut st : MatchSt := { names := ({} : Std.HashMap String Expr).insert rootField (toExpr (⟨k⟩ : FnName)) }
  let mut todo : Array String := #[rootField]
  let mut done : Std.HashSet String := {}
  while todo.size > 0 do
    let fld := todo.back!
    todo := todo.pop
    if done.contains fld then continue
    done := done.insert fld
    let some f := prog.functions.get? ⟨nameId st.names[fld]!⟩ | return none
    let (comps, blocks) ← envTemplate B fld m
    unless blocks.size == f.blocks.length do return none
    let tgt := #[toExpr f.locals, toExpr f.args, toExpr f.ret, toExpr f.calling_convention,
      toExpr f.start, toExpr f.implicit_writes]
    let mut pairs := comps.zip tgt
    for ((bn, tb), (bn', b)) in blocks.zip f.blocks.toArray do
      unless bn == toExpr bn' do return none
      pairs := pairs.push (tb, toExpr b)
    for (t, e) in pairs do
      match (matchT B t e).run st with
      | some ((), st') => st := st'
      | none => return none
    for (key, e) in st.names.toList do
      if !key.startsWith "@" && nameKind e == "f" && !done.contains key && !leaves.contains key then
        todo := todo.push key
  -- the used bundles, and the parameters their arguments determine
  let mut subVals : Std.HashMap String (Expr × Option Expr) := {}
  for short in subs do
    let some re := st.names["@" ++ short]? | return none
    let .strVal Xs ← litOf (B ++ Name.mkSimple s!"sub_{short}_bundle") | throwError "{B} sub"
    let X := Xs.toName
    let some (nsX, valsX, pfX) ← genericInst X prog (nameId re) progName? | return none
    subVals := subVals.insert short (nsX, pfX)
    let args ← stringsOf (B ++ Name.mkSimple s!"sub_{short}_args")
    for (a, v) in args.zip valsX.toList do
      if a.startsWith "p" then
        let i := (a.drop 1).toString.toNat!
        match st.params[i]? with
        | some v' => unless v' == v do return none
        | none => st := { st with params := st.params.insert i v }
      else
        let some c := (← getEnv).find? (B ++ Name.mkSimple a) >>= (·.value?) | throwError "{B}.{a}"
        unless c == v do return none
  let mut vals := #[]
  for i in [0:m] do
    let some v := st.params[i]? | return none
    vals := vals.push v
  -- `B.Names.mk …`
  let some info := getStructureInfo? (← getEnv) (B ++ `Names) | throwError "{B}.Names"
  let mut args : Array Expr := #[]
  for f in info.fieldNames do
    match subVals[f.toString]?, st.names[f.toString]? with
    | some (nsX, _), _ => args := args.push nsX
    | none, some e => args := args.push e
    | none, none => return none
  let nsE := mkAppN (mkConst (B ++ `Names ++ `mk)) args
  let some progName := progName? | return some (nsE, vals, none)
  let some binfo := getStructureInfo? (← getEnv) (B ++ `Body) | throwError "{B}.Body"
  let mut pfs : Array Expr := #[mkConst progName, nsE] ++ vals
  for f in binfo.fieldNames do
    match subVals[f.toString]? with
    | some (_, some pf) => pfs := pfs.push pf
    | some (_, none) => throwError "{B}: no proof for {f}"
    | none =>
      let s ← liftTermElabM <| Meta.mkAppM ``Option.some #[mkAppN (mkConst (B ++ f)) (#[nsE] ++ vals)]
      pfs := pfs.push (← liftTermElabM <| Meta.mkEqRefl s)
  return some (nsE, vals, some (mkAppN (mkConst (B ++ `Body ++ `mk)) pfs))

/-! ## The bundle -/

/-- The command behind `minirust_generic_library`. -/
def elabGenericLibrary (id : Ident) (path : String) (instances : Array (Nat × Option String))
    (usesIds : Array Ident) (leaves : Array Nat) : CommandElabM Unit := do
  let prog ← readProgram path
  let roots := instances.map (·.1)
  let progs ← instances.mapM fun (_, p?) => match p? with
    | some p => readProgram p
    | none => pure prog
  let file := (← getFileName)
  let dir := (System.FilePath.mk file).parent.getD "."
  let dump ← IO.FS.realPath (dir / path)
  let namesPath := dir / ((System.FilePath.mk path).withExtension "names")
  let rustNames : List (Nat × String) ← do
    if ← namesPath.pathExists then
      let txt ← IO.FS.readFile namesPath
      pure <| (txt.splitOn "\n").filterMap fun l => match l.splitOn "\t" with
        | [n, s] => n.toNat?.map (·, s)
        | _ => none
    else pure []
  let root := roots[0]!
  -- the used bundles and their roots in instance 0: a plain one by its id (same dump), a
  -- generic one by matching the callees of instance 0's closure
  let mut subs : Array (Name × String × Bool) := #[]
  for u in usesIds do
    let X := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo
      (mkIdent (u.getId ++ `Names))).getPrefix
    subs := subs.push (X, X.getString!, ← isGenericBundle X)
  let mut stopOf : Std.HashMap Nat Nat := {}  -- instance-0 function id ↦ index in `subs`
  for h : si in [0:subs.size] do
    let (X, _, gen) := subs[si]
    unless gen do
      let src ← bundleDump X
      let .natVal r₀ ← litOf (X ++ `rootId) | throwError "{X}.rootId"
      let r ← if src == dump then pure r₀ else foreignRoot X src r₀ prog rustNames
      stopOf := stopOf.insert r si
  if subs.any (·.2.2) then
    let mut order : Array Nat := #[root]
    let mut i := 0
    while i < order.size do
      let k := order[i]!
      i := i + 1
      let some f := prog.functions.get? ⟨k⟩ | throwError "no function {k}"
      for e in collectNames (toExpr f) do
        if nameKind e != "f" || order.contains (nameId e) || stopOf.contains (nameId e)
          || leaves.contains (nameId e) then continue
        let mut hit := false
        for h : si in [0:subs.size] do
          let (X, _, gen) := subs[si]
          if gen && (← genericInst X prog (nameId e) none).isSome then
            stopOf := stopOf.insert (nameId e) si
            hit := true
            break
        unless hit do order := order.push (nameId e)
  let stops := stopOf.toArray.map (·.1) ++ leaves
  let (fns, others, gp0, maps) ← liftTermElabM <| genericClosure progs roots stops
  let mut gp := gp0
  -- the arguments of the used generic bundles, in `B`'s parameters
  let B := (← getCurrNamespace) ++ id.getId
  let Bs := id.getId.toString
  let mut subArgs : Std.HashMap String (List String) := {}
  let mut consts : Array (Expr × Expr) := #[]  -- value, type
  for (s0, si) in stopOf.toList do
    let (X, short, gen) := subs[si]!
    unless gen do continue
    let mut perInst : Array (Array Expr) := #[]
    for (r, pj) in (#[s0] ++ maps.map (·[s0]!)).zip progs do
      let some (_, v, _) ← genericInst X pj r none
        | throwError "minirust_generic_library: {X} does not match fn {r}"
      perInst := perInst.push v
    let mut args : List String := []
    for j in [0:perInst[0]!.size] do
      let es := perInst.map (·[j]!)
      -- with several instances, a parameter of the used bundle stays a parameter (even when the
      -- instances happen to agree on it); constants only for a bundle of one instance
      if roots.size == 1 then
        let ty ← liftTermElabM <| inferType es[0]!
        args := args ++ [s!"c{consts.size}"]
        consts := consts.push (es[0]!, ty)
      else
        let (i, gp') ← liftTermElabM <| (genParam es).run gp
        gp := gp'
        args := args ++ [s!"p{i}"]
    subArgs := subArgs.insert short args
  for h : si in [0:subs.size] do
    unless (stopOf.toList.any (·.2 == si)) do
      throwError "minirust_generic_library: {subs[si].1} is not called by {Bs}"
  -- field names
  let mut used : Std.HashSet String := Std.HashSet.ofList (subs.toList.map (·.2.1))
  let mut fieldOf : Std.HashMap Nat String := {}
  for k in fns.map (·.id) ++ leaves do
    let base := rustIdent ((rustNames.lookup k).getD s!"fn_{k}")
    let nm := if used.contains base then s!"{base}_{k}" else base
    used := used.insert nm
    fieldOf := fieldOf.insert k nm
  let subFields := subs.toList.map fun (X, short, _) => s!"  {short} : {X}.Names"
  let fnFields := (fns.map (·.id) ++ leaves).toList.map fun k =>
    s!"  /-- `{(rustNames.lookup k).getD s!"fn {k}"}` -/\n  {fieldOf[k]!} : MiniRust.FnName"
  let otherFields := others.toList.map fun e =>
    let t := if nameKind e == "g" then "MiniRust.GlobalName" else "MiniRust.VTableName"
    s!"  {nameKind e}{nameId e} : {t}"
  runCommandSrc (s!"/-- The names, in one program, of `{Bs}`'s functions (and of the globals \
    and vtables they refer to). -/\nstructure {Bs}.Names where\n" ++
    "\n".intercalate (subFields ++ fnFields ++ otherFields))
  let mut rootFieldOf : Std.HashMap Nat Expr := {}  -- stop id ↦ `X.Names.root (B.Names.short ns)`
  for (s0, si) in stopOf.toList do
    let (X, short, _) := subs[si]!
    let .strVal rf ← litOf (X ++ `rootField) | throwError "{X}.rootField"
    rootFieldOf := rootFieldOf.insert s0 <| mkApp (mkConst (X ++ `Names ++ Name.mkSimple rf))
      (mkApp (mkConst (B ++ `Names ++ Name.mkSimple short)) genNsFVar)
  let nameExpr (e : Expr) : Expr :=
    if nameKind e == "f" then
      match rootFieldOf[nameId e]? with
      | some r => r
      | none => mkApp (mkConst (B ++ `Names ++ Name.mkSimple fieldOf[nameId e]!)) genNsFVar
    else mkApp (mkConst (B ++ `Names ++ Name.mkSimple s!"{nameKind e}{nameId e}")) genNsFVar
  let namesTy := mkConst (B ++ `Names)
  let m := gp.types.size
  let pNames := (List.range m).map fun i => Name.mkSimple s!"p{i}"
  let params : List (Name × Expr) := (`ns, namesTy) :: (pNames.zip gp.types.toList)
  let fvars : Array Expr := #[genNsFVar] ++ (Array.range m).map genFVar
  let close (names : Array Expr) (e : Expr) : Expr :=
    (e.replace fun s => if names.contains s then some (nameExpr s) else none).abstract fvars
  for g in fns do
    let fb := B ++ Name.mkSimple fieldOf[g.id]!
    let mut bbEntries : List (Expr × Expr) := []
    for (bbName, tb, ts, tt, kind) in g.blocks do
      let bbConstName := fb ++ Name.mkSimple s!"bb_{bbName.id}"
      let c ← addTypedDef bbConstName (mkConst ``BasicBlock) (close g.names tb) params
      addTypedFieldLemma (bbConstName ++ `statements_eq)
        (mkApp (mkConst ``List [0]) (mkConst ``Statement))
        (mkApp (mkConst ``BasicBlock.statements) c) (close g.names ts) params
      addTypedFieldLemma (bbConstName ++ `terminator_eq) (mkConst ``Terminator)
        (mkApp (mkConst ``BasicBlock.terminator) c) (close g.names tt) params
      addTypedFieldLemma (bbConstName ++ `kind_eq) (mkConst ``BbKind)
        (mkApp (mkConst ``BasicBlock.kind) c) (toExpr kind) params
      bbEntries := bbEntries ++ [(toExpr bbName, c)]
    let blocks := mkPairList (mkConst ``BbName) (mkConst ``BasicBlock) bbEntries
    let fnVal := mkAppN (mkConst ``Function.mk)
      #[close g.names g.locals, close g.names g.args, close g.names g.ret, close g.names g.cc,
        blocks, close g.names g.start, close g.names g.iw]
    addDef fb (bindTyped params (mkConst ``Function) false) (bindTyped params fnVal true)
    let c := applyParams (mkConst fb) params.length
    let fld (fieldName : Name) (ty rhs : Expr) :=
      addTypedFieldLemma (fb ++ (fieldName.appendAfter "_eq")) ty
        (mkApp (mkConst (``Function ++ fieldName)) c) rhs params
    fld `locals (toTypeExpr (Map LocalName Ty)) (close g.names g.locals)
    fld `args (toTypeExpr (List LocalName)) (close g.names g.args)
    fld `ret (mkConst ``LocalName) (close g.names g.ret)
    fld `calling_convention (mkConst ``CallingConvention) (close g.names g.cc)
    fld `blocks (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``BbName)
      (mkConst ``BasicBlock))) blocks
    fld `start (mkConst ``BbName) (close g.names g.start)
    fld `implicit_writes (mkConst ``Bool) (close g.names g.iw)
  addDef (B ++ `rootField) (mkConst ``String) (toExpr fieldOf[root]!)
  addDef (B ++ `rootId) (mkConst ``Nat) (toExpr root)
  addDef (B ++ `sourcePath) (mkConst ``String) (toExpr path)
  addDef (B ++ `roots) (toTypeExpr (List Nat)) (toExpr roots.toList)
  addDef (B ++ `numParams) (mkConst ``Nat) (toExpr m)
  addDef (B ++ `subs) (toTypeExpr (List String)) (toExpr (subs.toList.map (·.2.1)))
  addDef (B ++ `leaves) (toTypeExpr (List String)) (toExpr (leaves.toList.map (fieldOf[·]!)))
  for (X, short, _) in subs do
    addDef (B ++ Name.mkSimple s!"sub_{short}_bundle") (mkConst ``String) (toExpr X.toString)
    addDef (B ++ Name.mkSimple s!"sub_{short}_args") (toTypeExpr (List String))
      (toExpr ((subArgs[short]?).getD []))
  for h : i in [0:consts.size] do
    addDef (B ++ Name.mkSimple s!"c{i}") consts[i].2 consts[i].1
  -- `B.Body prog ns p₀ … pₘ`, `B.Ptrs fp ns`
  let tyStrs ← liftTermElabM <| gp.types.mapM fun t => do
    pure (toString (← withOptions (pp.fullNames.set · true) (ppExpr t)))
  let binders := String.join ((pNames.zip tyStrs.toList).map fun (p, t) => s!" ({p} : {t})")
  let args := String.join (pNames.map fun p => s!" {p}")
  let subBody := subs.toList.map fun (X, short, _) =>
    let a := String.join (((subArgs[short]?).getD []).map fun s =>
      if s.startsWith "c" then s!" {Bs}.{s}" else s!" {s}")
    s!"  {short} : {X}.Body prog ns.{short}{a}"
  let bodyFields := fns.toList.map fun g =>
    s!"  {fieldOf[g.id]!} : MiniRust.FnIn prog ns.{fieldOf[g.id]!} ({Bs}.{fieldOf[g.id]!} ns{args})"
  runCommandSrc (s!"/-- Program `prog` has `{Bs}`'s bodies under the names `ns`, with the \
    parameters `p₀ … pₘ`. -/\n\
    structure {Bs}.Body (prog : MiniRust.Program) (ns : {Bs}.Names){binders} : Prop where\n" ++
    "\n".intercalate (subBody ++ bodyFields))
  let subPtrs := subs.toList.map fun (X, short, _) => s!"  {short} : {X}.Ptrs fp ns.{short}"
  let ptrFields := fns.toList.map fun g =>
    s!"  {fieldOf[g.id]!} : ∃ p, MiniRust.FnAt fp ns.{fieldOf[g.id]!} p"
  runCommandSrc (s!"/-- Every function of `{Bs}` has a pointer in the function table `fp`. -/\n\
    structure {Bs}.Ptrs (fp : MiniRust.Map MiniRust.FnName \
      (MiniRust.ThinPointer MiniRust.BasicProvenance)) (ns : {Bs}.Names) : Prop where\n" ++
    "\n".intercalate (subPtrs ++ ptrFields))
  let implicits := String.join ((pNames.zip tyStrs.toList).map fun (p, t) => s!" \{{p} : {t}}")
  runCommandSrc (ptrsOfFnsSrc Bs (subs.toList.map fun (X, short, _) => (X, short))
    (fns.toList.map (fieldOf[·.id]!)) implicits args)
  let shown ← liftTermElabM <| (Array.range m).mapM fun i => do
    let vs ← gp.vals[i]!.mapM fun v => do pure (m!"{← ppExpr v}")
    pure m!"\n  p{i} : {← ppExpr gp.types[i]!} := {MessageData.joinSep vs.toList " | "}"
  logInfo m!"minirust_generic_library {Bs}: function {root} of {path} and the {fns.size - 1} \
    functions it calls{if subs.isEmpty then "" else s!" besides {subs.toList.map (·.2.1)}"}, \
    instances {roots.toList}; fields: {", ".intercalate (fns.toList.map (fieldOf[·.id]!))}; \
    used bundles' arguments: {subArgs.toList}; parameters (value in each instance):\
    {MessageData.joinSep shown.toList ""}"

/-- An instance: a function of the bundle's dump, or (`k in "other.json"`) of another one. -/
syntax genericInstance := num (" in " str)?

/-- `minirust_generic_library B from "file.json" fn N [also M₁, …] [uses A₁, …] [leaving L₁, …]`:
see the module documentation. -/
syntax "minirust_generic_library " ident " from " str " fn " num (" also " genericInstance,+)?
  (" uses " ident,+)? (" leaving " num,+)? : command

elab_rules : command
  | `(minirust_generic_library $id from $path fn $k $[also $ks,*]? $[uses $us,*]?
      $[leaving $ls,*]?) => do
    let insts ← ((ks.map (·.getElems)).getD #[]).mapM fun i => match i with
      | `(genericInstance| $n:num in $p:str) => pure (n.getNat, some p.getString)
      | `(genericInstance| $n:num) => pure (n.getNat, none)
      | _ => throwUnsupportedSyntax
    elabGenericLibrary id path.getString (#[(k.getNat, none)] ++ insts)
      ((us.map (·.getElems)).getD #[]) ((ls.map (·.getElems.map (·.getNat))).getD #[])

/-- The command behind `minirust_generic_library_in`. -/
def elabGenericLibraryIn (progId : Ident) (path : String) (k? : Option Nat) (bId : Ident) (as? : Option Ident) :
    CommandElabM Unit := do
  let progName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo progId
  let B := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo
    (mkIdent (bId.getId ++ `Names))).getPrefix
  let prog ← readProgram path
  let some k := k? | do
    let mut hits := #[]
    for (n, _) in prog.functions do
      if (← genericInst B prog n.id none).isSome then hits := hits.push n.id
    logInfo m!"{B}'s root matches the functions {hits.toList} of {path}"
  let some (nsE, vals, some pf) ← genericInst B prog k (some progName)
    | throwError "minirust_generic_library_in: function {k} of {path} does not match {B}"
  let short := matchName B as?
  addMatch "minirust_generic_library_in" progName B short nsE vals pf
  let shown ← liftTermElabM <| vals.mapM fun v => do pure (m!"{← ppExpr v}")
  logInfo m!"{progName}.{short}_body: parameters {MessageData.joinSep shown.toList ", "}"

syntax "minirust_generic_library_in " ident " from " str (" fn " num)? " is " ident (" as " ident)? : command

elab_rules : command
  | `(minirust_generic_library_in $p from $path $[fn $k]? is $b $[as $c]?) =>
    elabGenericLibraryIn p path.getString (k.map (·.getNat)) b c

end MiniRust
