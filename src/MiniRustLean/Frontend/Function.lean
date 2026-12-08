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

/-- The command behind `minirust_library`: the bundle `B` of function `root` of the program in
`path` and of every function it calls (directly or not). -/
def elabLibrary (id : Ident) (path : String) (root : Nat) : CommandElabM Unit := do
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
        unless order.contains (nameId e) do order := order.push (nameId e)
      else unless others.contains e do others := others.push e
  -- field names
  let mut used : Std.HashSet String := {}
  let mut fieldOf : Std.HashMap Nat String := {}
  for k in order do
    let base := rustIdent ((rustNames.lookup k).getD s!"fn_{k}")
    let nm := if used.contains base then s!"{base}_{k}" else base
    used := used.insert nm
    fieldOf := fieldOf.insert k nm
  let fieldOfName (e : Expr) : String :=
    if nameKind e == "f" then fieldOf[nameId e]! else s!"{nameKind e}{nameId e}"
  let B := (← getCurrNamespace) ++ id.getId
  let Bs := id.getId.toString
  -- `B.Names`
  let fnFields := order.toList.map fun k =>
    s!"  /-- `{(rustNames.lookup k).getD s!"fn {k}"}` -/\n  {fieldOf[k]!} : MiniRust.FnName"
  let otherFields := others.toList.map fun e =>
    let t := if nameKind e == "g" then "MiniRust.GlobalName" else "MiniRust.VTableName"
    s!"  {fieldOfName e} : {t}"
  let namesSrc := s!"/-- The names, in one program, of `{Bs}`'s functions (and of the globals \
    and vtables they refer to). -/\nstructure {Bs}.Names where\n" ++
    "\n".intercalate (fnFields ++ otherFields)
  let runCmd (src : String) : CommandElabM Unit := do
    match Parser.runParserCategory (← getEnv) `command src with
    | .ok stx => elabCommand stx
    | .error e => throwError "minirust_library: generated command does not parse: {e}\n{src}"
  runCmd namesSrc
  let namesTy := mkConst (B ++ `Names)
  let params : List (Name × Expr) := [(`ns, namesTy)]
  -- one template per function, its names replaced by `ns.field`
  for k in order do
    let some f := prog.functions.get? ⟨k⟩ | unreachable!
    let ns := refsOf[k]!
    let abst (e : Expr) : Expr := e.replace fun s =>
      if ns.contains s then some (mkApp (mkConst (B ++ `Names ++ Name.mkSimple (fieldOfName s)))
        (mkBVar 0)) else none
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
    let refs := ns.toList.map fieldOfName
    addDef (fb ++ `refs) (toTypeExpr (List String)) (toExpr refs)
  addDef (B ++ `rootField) (mkConst ``String) (toExpr fieldOf[root]!)
  -- `B.Body prog ns`, `B.Ptrs fp ns`
  let bodyFields := order.toList.map fun k =>
    s!"  {fieldOf[k]!} : MiniRust.FnIn prog ns.{fieldOf[k]!} ({Bs}.{fieldOf[k]!} ns)"
  runCmd (s!"/-- Program `prog` has `{Bs}`'s bodies under the names `ns`. -/\n\
    structure {Bs}.Body (prog : MiniRust.Program) (ns : {Bs}.Names) : Prop where\n" ++
    "\n".intercalate bodyFields)
  let ptrFields := order.toList.map fun k =>
    s!"  {fieldOf[k]!} : ∃ p, MiniRust.FnAt fp ns.{fieldOf[k]!} p"
  runCmd (s!"/-- Every function of `{Bs}` has a pointer in the function table `fp`. -/\n\
    structure {Bs}.Ptrs (fp : MiniRust.Map MiniRust.FnName \
      (MiniRust.ThinPointer MiniRust.BasicProvenance)) (ns : {Bs}.Names) : Prop where\n" ++
    "\n".intercalate ptrFields)
  logInfo m!"minirust_library {Bs}: function {root} of {path} and the {order.size - 1} \
    functions it calls; fields: {", ".intercalate (order.toList.map (fieldOf[·]!))}"

/-- `minirust_library B from "file.json" fn N`: the bundle `B` of function `N` and the functions it
calls (from the dump, with the Rust names from `file.names`, written by `minimize` with
`MINIMIZE_FN_NAMES`): `B.Names`, one template `B.<name> : B.Names → Function` per function,
`B.Body prog ns` (every body is in `prog` under its name) and `B.Ptrs fp ns` (every function has a
pointer). Summaries of `B`'s functions take `ns`, `B.Body prog ns` and `B.Ptrs fp ns`. -/
elab "minirust_library " id:ident " from " path:str " fn " k:num : command =>
  elabLibrary id path.getString k.getNat

/-- The command behind `minirust_library_in`. -/
def elabLibraryIn (progId : Ident) (k : Nat) (bId : Ident) : CommandElabM Unit := do
  let progName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo progId
  let env ← getEnv
  let B := (← getCurrNamespace) ++ bId.getId
  let B ← if env.contains (B ++ `Names) then pure B else
    pure ((← liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdent (bId.getId ++ `Names))).getPrefix)
  let evalStr (n : Name) : CommandElabM String := liftTermElabM do
    let some v := (← getEnv).find? n >>= (·.value?) | throwError "missing {n}"
    let .lit (.strVal s) := v | throwError "{n} is not a string literal"
    pure s
  let evalStrs (n : Name) : CommandElabM (List String) := liftTermElabM do
    let some v := (← getEnv).find? n >>= (·.value?) | throwError "missing {n}"
    let mut e := v
    let mut out : Array String := #[]
    while e.isAppOfArity ``List.cons 3 do
      let .lit (.strVal s) := e.appFn!.appArg! | throwError "{n} is not a string list"
      out := out.push s
      e := e.appArg!
    unless e.isAppOfArity ``List.nil 1 do throwError "{n} is not a list literal"
    pure out.toList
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
  let rootField ← evalStr (B ++ `rootField)
  let mut assign : Std.HashMap String Expr := {}
  assign := assign.insert rootField (toExpr (⟨k⟩ : FnName))
  let mut todo : Array (String × Nat) := #[(rootField, k)]
  let mut done : Std.HashSet String := {}
  while h : todo.size > 0 do
    let (fld, tid) := todo.back
    todo := todo.pop
    if done.contains fld then continue
    done := done.insert fld
    let refs ← evalStrs (B ++ Name.mkSimple fld ++ `refs)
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
        if nameKind e == "f" then todo := todo.push (r, nameId e)
  let some info := getStructureInfo? (← getEnv) (B ++ `Names)
    | throwError "{B}.Names is not a structure"
  let fields := info.fieldNames
  let mut args : Array Expr := #[]
  for f in fields do
    match assign[f.toString]? with
    | some e => args := args.push e
    | none => throwError "minirust_library_in: no name found for {B}.Names.{f} in {progName}"
  let nsName := progName ++ Name.mkSimple s!"{bId.getId.toString}_names"
  addDef nsName (mkConst (B ++ `Names)) (mkAppN (mkConst (B ++ `Names ++ `mk)) args)
  -- `B.Body prog ns` by `Eq.refl` per field: the kernel checks each lookup
  let some binfo := getStructureInfo? (← getEnv) (B ++ `Body)
    | throwError "{B}.Body is not a structure"
  let nsE := mkConst nsName
  let mut pfs : Array Expr := #[mkConst progName, nsE]
  for f in binfo.fieldNames do
    let inst := mkApp (mkConst (B ++ f)) nsE
    let someInst ← liftTermElabM <| Meta.mkAppM ``Option.some #[inst]
    pfs := pfs.push (← liftTermElabM <| Meta.mkEqRefl someInst)
  let bodyName := progName ++ Name.mkSimple s!"{bId.getId.toString}_body"
  let type := mkApp2 (mkConst (B ++ `Body)) (mkConst progName) nsE
  try
    liftCoreM <| addDecl <| .thmDecl
      { name := bodyName, levelParams := [], type, value := mkAppN (mkConst (B ++ `Body ++ `mk)) pfs }
  catch e =>
    throwError "minirust_library_in: {progName} does not have {B}'s bodies under the names \
      found: {e.toMessageData}"

/-- `minirust_library_in prog fn k is B`: `prog`'s function `k` is `B`'s root; define
`prog.B_names : B.Names` (the names of `B`'s functions in `prog`, found by following the calls
from `k`) and prove `prog.B_body : B.Body prog prog.B_names` (checked by the kernel). -/
elab "minirust_library_in " p:ident " fn " k:num " is " b:ident : command =>
  elabLibraryIn p k.getNat b

end MiniRust
