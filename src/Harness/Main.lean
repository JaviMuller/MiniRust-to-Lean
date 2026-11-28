import MiniRustLean.Interp
import MiniRustLean.Frontend.Json

/-!
# Test runner (`lake exe minirust-lean`)

```
lake exe minirust-lean run <program.json> [machine flags]       # run one program, minirun-style
lake exe minirust-lean test <manifest.json> [--filter S] [--fuel N] [--out results.json]
```

`test` runs the one `interp` on every translated test of a manifest (with the deterministic
test oracle `Oracle.test` and a fuel bound) and compares outcome, UB message and stdout with
the reference result: the manifest's `reference` (minirun) if present, otherwise `expected`
when `minirun_verified` is true. Each test lands in one category: `not-translated`, `skipped`,
`import-error`, `unsupported`, `agree`, `disagree`, `out-of-fuel`.
-/

open MiniRust Lean

namespace Harness

/-- Machine flags we support: none yet. Tree Borrows is plan step 6. -/
def unsupportedFlag? (flags : List String) : Option String :=
  flags.find? (fun f => f != "")

/-- minirun's rendering of an outcome (`tooling/miniutil/src/cli.rs`). -/
def renderOutcome : Outcome → String
  | .term .MachineStop => ""
  | .term .Abort => "fatal error: program aborted"
  | .term (.Ub msg) => s!"fatal error: UB: {msg}"
  | .term .Deadlock => "fatal error: program dead-locked"
  | .term .MemoryLeak => "fatal error: program leaked memory"
  | .term (.IllFormed msg) =>
    s!"fatal error: program not well-formed (this is a bug in minimize):\n    {msg}"
  | .outOfFuel => "interp: out of fuel"
  | .noBehavior msg => s!"interp: no behavior: {msg}"
  | .unsupported f => s!"interp: unsupported: {f}"
  | .specPanic msg => s!"interp: spec panic: {msg}"

/-- The manifest's outcome name for a spec outcome. -/
def outcomeName : Outcome → String
  | .term .MachineStop => "stop"
  | .term .Abort => "abort"
  | .term (.Ub _) => "ub"
  | .term .Deadlock => "deadlock"
  | .term .MemoryLeak => "memory_leak"
  | .term (.IllFormed _) => "ill_formed"
  | .outOfFuel => "out_of_fuel"
  | .noBehavior _ => "no_behavior"
  | .unsupported _ => "unsupported"
  | .specPanic _ => "spec_panic"

def ubMessageOf : Outcome → Option String
  | .term (.Ub msg) => some msg
  | _ => none

def defaultFuel : Nat := 20000000

/-- Load a program from a JSON file. -/
def loadProgram (path : System.FilePath) : IO (Except String Program) := do
  let s ← IO.FS.readFile path
  pure (MiniRust.Json.parseProgram s)

def cmdRun (path : String) (flags : List String) (fuel : Nat) : IO UInt32 := do
  if let some f := unsupportedFlag? flags then
    IO.eprintln s!"interp: unsupported machine flag {f}"
    return 2
  match ← loadProgram path with
  | .error e => IO.eprintln s!"import error: {e}"; return 2
  | .ok prog =>
    let (o, m) := interp fuel prog (Oracle.test)
    IO.print m.stdout
    IO.eprint m.stderr
    match o with
    | .term .MachineStop => return 0
    | o => IO.eprintln (renderOutcome o); return 101

structure TestResult where
  id : String
  category : String
  detail : String := ""
  outcome : String := ""
  ubMessage : Option String := none
  refOutcome : String := ""
  timeMs : Nat := 0
  minirunMatchesSuite : Option Bool := none
  interpMatchesSuite : Option Bool := none

def TestResult.json (r : TestResult) : Json :=
  Json.mkObj [("id", r.id), ("category", r.category), ("detail", r.detail),
    ("outcome", r.outcome), ("ub_message", Lean.toJson r.ubMessage), ("reference_outcome", r.refOutcome),
    ("time_ms", r.timeMs), ("minirun_matches_suite", Lean.toJson r.minirunMatchesSuite),
    ("interp_matches_suite", Lean.toJson r.interpMatchesSuite)]

def getStr (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def getBool (j : Json) (k : String) : Option Bool := (j.getObjValAs? Bool k).toOption

/-- Does a result match an expected-result object (`{outcome, ub_message, stdout}`)? -/
def resultMatches (exp : Json) (o : Outcome) (stdout : String) : Bool :=
  getStr exp "outcome" == some (outcomeName o) &&
    (getStr exp "ub_message" == ubMessageOf o) &&
    (getStr exp "stdout").getD "" == stdout

def runTest (manifestDir : System.FilePath) (t : Json) (fuel : Nat) : IO TestResult := do
  let id := (getStr t "id").getD "?"
  if getBool t "skipped" == some true then
    return { id, category := "skipped", detail := (getStr t "reason").getD "" }
  if getStr t "translation" != some "ok" then
    return { id, category := "not-translated", detail := (getStr t "translation_error").getD "" }
  -- The reference result: minirun's.
  let exp := (t.getObjVal? "expected").toOption.getD Json.null
  let reference ← match (t.getObjVal? "reference").toOption with
    | some r => pure r
    | none =>
      if getBool t "minirun_verified" == some true then pure exp
      else pure Json.null
  let minirunSuite := if exp.isNull || reference.isNull then none
    else some (getStr exp "outcome" == getStr reference "outcome" &&
      getStr exp "ub_message" == getStr reference "ub_message" &&
      getStr exp "stdout" == getStr reference "stdout")
  let flags := ((t.getObjValAs? (List String) "machine_flags").toOption).getD []
  if let some f := unsupportedFlag? flags then
    return { id, category := "unsupported", detail := s!"machine flag {f}",
             refOutcome := (getStr reference "outcome").getD "", minirunMatchesSuite := minirunSuite }
  let some jsonPath := getStr t "json" | return { id, category := "import-error", detail := "no json" }
  let t0 ← IO.monoMsNow
  match ← loadProgram (manifestDir / jsonPath) with
  | .error e => return { id, category := "import-error", detail := e }
  | .ok prog =>
    let (o, m) := interp fuel prog (Oracle.test)
    -- Force evaluation before taking the time.
    let name := outcomeName o
    let stdout := m.stdout
    let t1 ← IO.monoMsNow
    let refOutcome := (getStr reference "outcome").getD ""
    let base : TestResult :=
      { id := id, category := "", outcome := name, ubMessage := ubMessageOf o,
        refOutcome := refOutcome, timeMs := t1 - t0 }
    let suiteMatch := if exp.isNull then none else some (resultMatches exp o stdout)
    let base := { base with interpMatchesSuite := suiteMatch, minirunMatchesSuite := minirunSuite }
    match o with
    | .unsupported f => return { base with category := "unsupported", detail := f }
    | .outOfFuel => return { base with category := "out-of-fuel" }
    | _ =>
      if reference.isNull then
        return { base with category := "disagree", detail := "no reference result" }
      if resultMatches reference o stdout then
        return { base with category := "agree" }
      let detail := match o with
        | .specPanic msg => s!"spec panic: {msg}"
        | .noBehavior msg => s!"no behavior: {msg}"
        | _ => s!"got {renderOutcome o} / stdout {repr stdout}, reference {reference.compress.take 300}"
      return { base with category := "disagree", detail }

def cmdTest (manifest : String) (filter : Option String) (fuel : Nat) (out : Option String) :
    IO UInt32 := do
  let j ← match Json.parse (← IO.FS.readFile manifest) with
    | .ok j => pure j
    | .error e => throw (IO.userError e)
  let tests := ((j.getObjValAs? (Array Json) "tests").toOption).getD #[]
  let dir := (System.FilePath.mk manifest).parent.getD "."
  let mut results : Array TestResult := #[]
  for t in tests do
    let id := (getStr t "id").getD "?"
    if let some f := filter then
      if !(id.startsWith f) then continue
    let r ← runTest dir t fuel
    results := results.push r
    IO.println s!"{r.category}\t{r.id}\t{r.timeMs}ms\t{r.detail.take 160}"
  let cats := ["agree", "disagree", "unsupported", "out-of-fuel", "import-error", "skipped",
    "not-translated"]
  IO.println "---"
  for c in cats do
    IO.println s!"{c}: {(results.filter (·.category == c)).size}"
  IO.println s!"total: {results.size}"
  if let some o := out then
    IO.FS.writeFile o (Json.arr (results.map TestResult.json)).pretty
  pure 0

partial def parseFlags (args : List String) (filter : Option String) (fuel : Nat)
    (out : Option String) (rest : List String) : Option String × Nat × Option String × List String :=
  match args with
  | "--filter" :: f :: more => parseFlags more (some f) fuel out rest
  | "--fuel" :: n :: more => parseFlags more filter (n.toNat?.getD fuel) out rest
  | "--out" :: o :: more => parseFlags more filter fuel (some o) rest
  | a :: more => parseFlags more filter fuel out (rest ++ [a])
  | [] => (filter, fuel, out, rest)

end Harness

open Harness in
def main (args : List String) : IO UInt32 := do
  match args with
  | "run" :: rest =>
    let (_, fuel, _, rest) := parseFlags rest none defaultFuel none []
    match rest with
    | path :: flags => cmdRun path flags fuel
    | [] => IO.eprintln "usage: minirust-lean run <program.json> [flags]"; return 2
  | "test" :: rest =>
    let (filter, fuel, out, rest) := parseFlags rest none defaultFuel none []
    match rest with
    | [manifest] => cmdTest manifest filter fuel out
    | _ => IO.eprintln "usage: minirust-lean test <manifest.json> [--filter S] [--fuel N] [--out F]"; return 2
  | _ =>
    IO.eprintln "usage: minirust-lean (run <program.json> [flags] | test <manifest.json> [options])"
    return 2
