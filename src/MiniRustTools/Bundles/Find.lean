import MiniRustTools.Bundles.Command

/-!
# Which functions of a program have a bundle?

```lean
import MiniRustStd
#minirust_find_bundles "program.json"
```
compares every function of the program with the root of every bundle that is imported and lists
the functions that a bundle describes, with their Rust names if `program.names` is next to the
dump. Each line has the form the proof needs next:
`minirust_generic_library_in prog from "program.json" fn 7 is IterFilter` (or `minirust_library_in`).

The comparison is the one of these commands (the same bodies up to names and parameters, for the
root and everything it calls), without the kernel's check of it.
-/

namespace MiniRust

open Lean Elab Command Meta

/-- A bundle with the template of its root. -/
structure BundleRoot where
  /-- the bundle's name -/
  name : Name
  /-- the field of its root in `B.Names` -/
  root : String
  /-- the number of parameters (`0` for `minirust_library`) -/
  params : Nat
  /-- the root's components and blocks (`envTemplate`) -/
  template : Array Expr × Array (Expr × Expr)

/-- The bundles of the environment. -/
def allBundles : CommandElabM (Array BundleRoot) := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if n.isStr && n.getString! == "rootField" && env.contains (n.getPrefix ++ `Names) then
      acc.push n.getPrefix else acc
  let mut out := #[]
  for B in names.qsort Name.lt do
    let .strVal root ← litOf (B ++ `rootField) | continue
    let mut params := 0
    if ← isGenericBundle B then
      if let .natVal m ← litOf (B ++ `numParams) then params := m
    out := out.push { name := B, root, params, template := ← envTemplate B root params }
  return out

/-- A function's components and blocks as expressions, in the order of `envTemplate`. -/
def functionExprs (f : Function) : Array Expr × Array (Expr × Expr) :=
  (#[toExpr f.locals, toExpr f.args, toExpr f.ret, toExpr f.calling_convention, toExpr f.start,
      toExpr f.implicit_writes],
    f.blocks.toArray.map fun (n, b) => (toExpr n, toExpr b))

/-- One function against one template: the state extended by the names and parameters found. -/
def matchFunction (B : Name) (t e : Array Expr × Array (Expr × Expr)) (st : MatchSt) : Option MatchSt := do
  guard (t.2.size == e.2.size && (t.2.zip e.2).all fun ((n, _), (n', _)) => n == n')
  let mut st := st
  for (x, y) in t.1.zip e.1 do st := (← (matchT B x y).run st).2
  for ((_, x), (_, y)) in t.2.zip e.2 do st := (← (matchT B x y).run st).2
  return st

/-- The parameters of bundle `B` at function `k` of `prog`, if `prog` has all its bodies there. -/
partial def matchBundle (B : BundleRoot) (roots : Std.HashMap Name BundleRoot)
    (fns : Std.HashMap Nat (Array Expr × Array (Expr × Expr))) (k : Nat) :
    CommandElabM (Option (Array Expr)) := do
  let some f := fns[k]? | return none
  let init : MatchSt := { names := ({} : Std.HashMap String Expr).insert B.root (toExpr (⟨k⟩ : FnName)) }
  let some st1 := matchFunction B.name B.template f init | return none
  let mut st := st1
  let generic ← isGenericBundle B.name
  let leaves ← if generic then stringsOf (B.name ++ `leaves) else pure []
  let mut done : Std.HashSet String := ({} : Std.HashSet String).insert B.root
  let todoOf (st : MatchSt) (done : Std.HashSet String) := st.names.toList.filter fun (key, e) =>
    !key.startsWith "@" && nameKind e == "f" && !done.contains key && !leaves.contains key
  let mut todo := todoOf st done
  while !todo.isEmpty do
    for (key, e) in todo do
      done := done.insert key
      let some f := fns[nameId e]? | return none
      let some st' := matchFunction B.name (← envTemplate B.name key B.params) f st | return none
      st := st'
    todo := todoOf st done
  -- the used bundles, and the parameters their arguments determine
  for (key, e) in st.names.toList do
    unless key.startsWith "@" do continue
    let short := (key.drop 1).toString
    let fty ← liftTermElabM <| Meta.inferType (mkConst (B.name ++ `Names ++ Name.mkSimple short))
    let some X := roots[(fty.bindingBody!.getAppFn.constName!).getPrefix]? | return none
    let some vals ← matchBundle X roots fns (nameId e) | return none
    unless generic do continue
    for (a, v) in (← stringsOf (B.name ++ Name.mkSimple s!"sub_{short}_args")).zip vals.toList do
      if a.startsWith "p" then
        let i := (a.drop 1).toString.toNat!
        match st.params[i]? with
        | some v' => unless v' == v do return none
        | none => st := { st with params := st.params.insert i v }
      else
        let some c := (← getEnv).find? (B.name ++ Name.mkSimple a) >>= (·.value?) | return none
        unless c == v do return none
  let mut vals := #[]
  for i in [0:B.params] do
    let some v := st.params[i]? | return none
    vals := vals.push v
  return some vals

/-- The Rust names of the functions of `path`, from the `.names` file next to it (`id`, tab, name). -/
def readRustNames (path : String) : CommandElabM (Std.HashMap Nat String) := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let p := (dir / path).withExtension "names"
  unless ← p.pathExists do return {}
  let mut out := {}
  for l in (← IO.FS.readFile p).splitOn "\n" do
    let k :: rest := l.splitOn "\t" | continue
    if let some n := k.toNat? then out := out.insert n ("\t".intercalate rest)
  return out

/-- `#minirust_find_bundles "program.json"` lists the functions of the program that an imported
bundle describes, with the bundles. -/
elab "#minirust_find_bundles " path:str : command => do
  let prog ← readProgram path.getString
  let rust ← readRustNames path.getString
  let bundles ← allBundles
  let roots := bundles.foldl (init := ({} : Std.HashMap Name BundleRoot)) fun m B => m.insert B.name B
  let fns := prog.functions.foldl (init := {}) fun m (n, f) => m.insert n.id (functionExprs f)
  let mut lines := #[]
  for (n, _) in prog.functions do
    let mut hits := #[]
    for B in bundles do
      if (← matchBundle B roots fns n.id).isSome then hits := hits.push B.name
    unless hits.isEmpty do
      let shown := ", ".intercalate (hits.toList.map (·.getString!))
      lines := lines.push s!"fn {n.id}\t{rust.getD n.id ""}\t{shown}"
  logInfo m!"{lines.size} of {prog.functions.length} functions of {path.getString} have a bundle\n{"\n".intercalate lines.toList}"

end MiniRust
