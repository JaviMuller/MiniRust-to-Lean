import MiniRustLean.Frontend.Elab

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

/-- Program `prog` has the function `f` under the name `n`: the lookup a call makes
(`Machine::fn_from_ptr`, after the pointer's name is found with `FnAt`). A summary that
executes a call of `n` takes this as a hypothesis instead of naming the program. -/
def FnIn (prog : Program) (n : FnName) (f : Function) : Prop :=
  prog.functions.get? n = some f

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
`src` (root `r₀` there): the function with the same Rust name. Its closure is checked against
the one in `src`, body by body up to names, so that a mismatch fails here rather than when a
program is matched (`minirust_library_in`, where the kernel checks every body). -/
def foreignRoot (X : Name) (src : String) (r₀ : Nat) (prog : Program)
    (rustNames : List (Nat × String)) (dir : System.FilePath) : CommandElabM Nat := do
  let srcProg ← readProgram src
  let srcNamesPath := dir / ((System.FilePath.mk src).withExtension "names")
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

/-- The command behind `minirust_library`: the bundle `B` of function `root` of the program in
`path` and of every function it calls (directly or not), except the closures of the bundles it
`uses` (entered through their roots). -/
def elabLibrary (id : Ident) (path : String) (root : Nat) (uses : Array Ident) :
    CommandElabM Unit := do
  let prog ← readProgram path
  let file := (← getFileName)
  let dir := (System.FilePath.mk file).parent.getD "."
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
    let .strVal src ← litOf (X ++ `sourcePath) | throwError "{X}.sourcePath"
    let .natVal r₀ ← litOf (X ++ `rootId) | throwError "{X}.rootId"
    let r ← if src == path then pure r₀ else foreignRoot X src r₀ prog rustNames dir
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
  logInfo m!"minirust_library {Bs}: function {root} of {path} and the {order.size - 1} \
    functions it calls{if subs.isEmpty then "" else s!" besides {subs.toList.map (·.2.1)}"}; \
    fields: {", ".intercalate (order.toList.map (fieldOf[·]!))}"

/-- `minirust_library B from "file.json" fn N [uses A₁, …]`: the bundle `B` of function `N` and
the functions it calls (from the dump, with the Rust names from `file.names`, written by
`minimize` with `MINIMIZE_FN_NAMES`): `B.Names`, one template `B.<name> : B.Names → Function`
per function, `B.Body prog ns` (every body is in `prog` under its name) and `B.Ptrs fp ns`
(every function has a pointer). A bundle `Aᵢ` it uses is entered through its root only (in
this dump, or, for a bundle of another dump, the function with the same Rust name, its closure
checked body by body against that dump's): its closure is not copied, `B.Names`, `B.Body`, `B.Ptrs` have a field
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

/-- The command behind `minirust_library_in`. -/
def elabLibraryIn (progId : Ident) (k : Nat) (bId : Ident) : CommandElabM Unit := do
  let progName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo progId
  let B := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo
    (mkIdent (bId.getId ++ `Names))).getPrefix
  let (nsE, pf) ← instBundle progName B k
  let short := B.getString!
  let nsName := progName ++ Name.mkSimple s!"{short}_names"
  addDef nsName (mkConst (B ++ `Names)) nsE
  let type := mkApp2 (mkConst (B ++ `Body)) (mkConst progName) (mkConst nsName)
  try
    -- checked by the kernel: every lookup `prog.functions.get? n` reduces to the template
    liftCoreM <| addDecl <| .thmDecl
      { name := progName ++ Name.mkSimple s!"{short}_body", levelParams := [], type, value := pf }
  catch e =>
    throwError "minirust_library_in: {progName} does not have {B}'s bodies under the names \
      found: {e.toMessageData}"

/-- `minirust_library_in prog fn k is B`: `prog`'s function `k` is `B`'s root; define
`prog.B_names : B.Names` (the names of `B`'s functions in `prog`, found by following the calls
from `k`, into the bundles `B` uses) and prove `prog.B_body : B.Body prog prog.B_names`
(checked by the kernel). -/
elab "minirust_library_in " p:ident " fn " k:num " is " b:ident : command =>
  elabLibraryIn p k.getNat b

end MiniRust
