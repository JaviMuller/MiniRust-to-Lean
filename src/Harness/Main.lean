import MiniRustLean.Interp
import MiniRustLean.Mem.TreeBorrows.Memory
import MiniRustLean.Frontend.Json

/-!
# Test runner (`lake exe minirust-lean`)

```
lake exe minirust-lean run <program.json> [machine flags] [--fuel N]   # run one program, minirun-style
```

Machine flags are `minirun`'s: `--minirust-tree-borrows` runs the Tree Borrows memory model
(`interp TreeBorrowsMemory`), `--minirust-tree-borrows-implicit-writes` (after it) enables its
implicit writes; without them the basic model runs (`interp BasicMemory ()`).

```
lake exe minirust-lean test <manifest.json> [--filter S] [--fuel N] [--timeout S] [--jobs N] [--out F]
```

`test` runs the one `interp` on every translated test of a manifest (with the deterministic
test oracle `Oracle.test`, the angelic predictions of `int2ptr` found by search (`angelicRun`),
and a fuel bound) and compares outcome, UB message and stdout with
the reference result: the manifest's `reference` (minirun's result, recorded by the exporter)
if present, otherwise `expected` when `minirun_verified` is true; a result that equals one of
`reference_alternatives` (minirun's other results on the same program, from repeated runs) also
counts as `agree`. Each test lands in one
category: `not-translated`, `skipped`, `import-error` (also a machine flag the runner cannot parse), `agree`, `disagree`,
`nondeterministic` (a difference on a test marked `repeated`/`nondeterministic`),
`no-reference` (minirun crashed, e.g. on `int2ptr`, or timed out: compared with the suite only),
`out-of-fuel`, `timeout`.

Each test runs in its own child process (`minirust-lean run-one`, which prints its result as one
JSON object), so that a wall-clock timeout can stop it (pure Lean code cannot be interrupted
in-process) and so that up to `--jobs` tests run in parallel. The child's wall time (process
start to exit, like the `minirun` wall time the exporter records) is the test's `wall_ms`;
`time_ms` is the time of import + `interp` measured inside the child.
-/

open MiniRust Lean

namespace Harness

/-- `MinirustMachineConfig::consume_arg` (`tooling/miniutil/src/cli.rs`) over a test's machine
flags: `none` for the basic memory model, the Tree Borrows parameters otherwise. -/
def parseMachineFlags (flags : List String) : Except String (Option TreeBorrowsParams) :=
  flags.foldlM (init := none) fun cfg f =>
    match f with
    | "" => pure cfg
    | "--minirust-tree-borrows" => pure (some {})
    | "--minirust-tree-borrows-implicit-writes" =>
      match cfg with
      | some params => pure (some { params with implicit_writes := true })
      | none =>
        throw "--minirust-tree-borrows must be set before --minirust-tree-borrows-implicit-writes"
    | f => throw s!"unknown machine flag {f}"

/-- The machine flags we cannot run, if any. -/
def unsupportedFlag? (flags : List String) : Option String :=
  match parseMachineFlags flags with
  | .error e => some e
  | .ok _ => none

/-- The test oracle with the predictions `known` (choice index ↦ candidate index). Any other
prediction is answered out of range, which stops the run there with `noBehavior`, so that
`angelicRun` sees which prediction the run needs next. -/
def predictOracle (known : List (Nat × Nat)) : Oracle :=
  Oracle.test.withPredict fun n count => (known.lookup n).getD count

/-- The prediction a run stopped at because `predictOracle` did not know it: its choice index
and number of candidates (`int2ptr`, the only `predict`, has `none` and the exposed
provenances), if the run stopped there. -/
def unresolvedPrediction? {M : Type} [Memory M] (known : List (Nat × Nat)) :
    Outcome × Machine M → Option (Nat × Nat)
  | (.noBehavior msg, m) =>
    let n := m.choices - 1
    let count := m.intptrcast.exposed.length + 1
    if m.choices > 0 && (known.lookup n).isNone &&
        msg == s!"oracle prediction {count} is not one of the {count} candidates" then
      some (n, count)
    else none
  | _ => none

/-- The spec's angelic `predict` for one execution of the test oracle (`docs/DECISIONS.md`
2026-12-04): depth-first over the predictions, in candidate order, the first run without UB;
if every prediction leads to UB, the run with the first ones. At most `budget` runs; the
harness is not trusted code, so this may be `partial`. -/
partial def angelicRun {M : Type} [Memory M] (run : Oracle → Outcome × Machine M)
    (known : List (Nat × Nat)) (budget : Nat) : (Outcome × Machine M) × Nat :=
  let r := run (predictOracle known)
  match unresolvedPrediction? known r with
  | none => (r, budget)
  | some (n, count) => Id.run do
    let mut budget := budget
    let mut firstUb : Option (Outcome × Machine M) := none
    for i in [0:count] do
      if budget == 0 then
        return ((.noBehavior "angelic search: run budget exhausted", r.2), 0)
      let (r', b) := angelicRun run (known ++ [(n, i)]) (budget - 1)
      budget := b
      match r'.1 with
      | .term (.Ub _) => if firstUb.isNone then firstUb := some r'
      | _ => return (r', budget)
    return (firstUb.getD r, budget)

/-- Runs of the angelic search per test, at most. -/
def angelicBudget : Nat := 1000

/-- Run `prog` with the memory model of the machine flags: the outcome, stdout and stderr. -/
def runInterp (cfg : Option TreeBorrowsParams) (fuel : Nat) (prog : Program) :
    Outcome × String × String :=
  match cfg with
  | none =>
    let ((o, m), _) := angelicRun (interp BasicMemory () fuel prog) [] angelicBudget
    (o, m.stdout, m.stderr)
  | some params =>
    let ((o, m), _) := angelicRun (interp TreeBorrowsMemory params fuel prog) [] angelicBudget
    (o, m.stdout, m.stderr)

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
  let cfg ← match parseMachineFlags flags with
    | .ok cfg => pure cfg
    | .error e => IO.eprintln s!"interp: {e}"; return 2
  match ← loadProgram path with
  | .error e => IO.eprintln s!"import error: {e}"; return 2
  | .ok prog =>
    let (o, stdout, stderr) := runInterp cfg fuel prog
    IO.print stdout
    IO.eprint stderr
    match o with
    | .term .MachineStop => return 0
    | o => IO.eprintln (renderOutcome o); return 101

/-- `run-one`: run one program and print the result as a JSON object (for `test`). With
`--import-only`, only import it (for tests whose machine flags are not supported yet, so that
the importer is still checked on them). -/
def cmdRunOne (path : String) (flags : List String) (fuel : Nat) (importOnly : Bool) :
    IO UInt32 := do
  let t0 ← IO.monoMsNow
  let cfg := (parseMachineFlags flags).toOption.join
  let r ← match ← loadProgram path with
    | .error e => pure (Json.mkObj [("import_error", e)])
    | .ok prog =>
      if importOnly then pure (Json.mkObj [("imported", true)]) else
      let (o, stdout, stderr) := runInterp cfg fuel prog
      let msg : Option String := match o with
        | .noBehavior f | .specPanic f | .term (.IllFormed f) => some f
        | _ => none
      pure (Json.mkObj [("outcome", outcomeName o), ("ub_message", Lean.toJson (ubMessageOf o)),
        ("message", Lean.toJson msg), ("stdout", stdout), ("stderr", stderr)])
  -- `interp` is pure: the JSON above is only built once its result has been computed.
  let r := r.setObjVal! "time_ms" (Lean.toJson ((← IO.monoMsNow) - t0))
  IO.println r.compress
  pure 0

structure TestResult where
  id : String
  category : String
  detail : String := ""
  outcome : String := ""
  ubMessage : Option String := none
  refOutcome : String := ""
  timeMs : Nat := 0
  wallMs : Nat := 0
  refTimeMs : Option Nat := none
  minirunMatchesSuite : Option Bool := none
  interpMatchesSuite : Option Bool := none
  /-- The result depends on nondeterministic choices (see `isNondeterministic`). -/
  nondeterministic : Bool := false

def TestResult.json (r : TestResult) : Json :=
  Json.mkObj [("id", r.id), ("category", r.category), ("detail", r.detail),
    ("outcome", r.outcome), ("ub_message", Lean.toJson r.ubMessage), ("reference_outcome", r.refOutcome),
    ("time_ms", r.timeMs), ("wall_ms", r.wallMs), ("reference_time_ms", Lean.toJson r.refTimeMs),
    ("minirun_matches_suite", Lean.toJson r.minirunMatchesSuite),
    ("interp_matches_suite", Lean.toJson r.interpMatchesSuite)]

def getStr (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def getBool (j : Json) (k : String) : Option Bool := (j.getObjValAs? Bool k).toOption
def getNat (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption

/-- Does a result (`{outcome, ub_message, stdout}`, as `run-one` prints it) match an
expected-result object of the manifest? -/
def resultMatches (exp got : Json) : Bool :=
  getStr exp "outcome" == getStr got "outcome" &&
    -- an expectation without the key `ub_message` does not check it (Miri's expectations: Miri
    -- words UB differently from MiniRust); `"ub_message": null` still requires no message
    ((exp.getObjVal? "ub_message").toOption.isNone && getStr exp "outcome" == some "ub" ||
      getStr exp "ub_message" == getStr got "ub_message") &&
    -- the message of an ill-formed program (`TerminationInfo::IllFormed`)
    (getStr exp "outcome" != some "ill_formed" || getStr exp "message" == getStr got "message") &&
    -- an expectation without `stdout` does not check it (minitest's `assert_*`)
    (match getStr exp "stdout" with
      | some s => s == (getStr got "stdout").getD ""
      | none => true)

/-- What a test needs before its child process runs: either its final result (skipped,
not translated, unsupported flag, no JSON) or the program to run and what to compare with. -/
inductive Prepared where
  | done (r : TestResult)
  /-- Run the program in a child process. `unsupportedFlag`: only import it, then report
  the test as an `import-error` for that machine flag. -/
  | run (base : TestResult) (json : System.FilePath) (expected reference : Json)
      (flags : List String) (unsupportedFlag : Option String)

/-- A test whose result depends on nondeterministic choices (minitest's repeated-run assertions
and thread scheduling): `minirun` picks at random and `interp` with the fixed test oracle, so a
difference is reported as `nondeterministic`, not `disagree`. -/
def isNondeterministic (t : Json) : Bool :=
  (t.getObjVal? "repeated").toOption.isSome || (t.getObjVal? "nondeterministic").toOption.isSome

def prepare (manifestDir : System.FilePath) (t : Json) : Prepared :=
  let id := (getStr t "id").getD "?"
  if getBool t "skipped" == some true then
    .done { id, category := "skipped", detail := (getStr t "reason").getD "" }
  else if getStr t "translation" != some "ok" then
    .done { id, category := "not-translated", detail := (getStr t "translation_error").getD "" }
  else
    let exp := (t.getObjVal? "expected").toOption.getD Json.null
    -- The reference result: minirun's.
    let reference := match (t.getObjVal? "reference").toOption with
      | some r => r
      | none => if getBool t "minirun_verified" == some true then exp else Json.null
    -- minirun's other results on the same program (it picks addresses and schedules at random;
    -- the exporter runs it several times): carried inside `reference` as `alternatives`.
    let alts := ((t.getObjValAs? (Array Json) "reference_alternatives").toOption).getD #[]
    let reference := if alts.isEmpty || reference.isNull then reference
      else reference.setObjVal! "alternatives" (Json.arr alts)
    let minirunSuite := if exp.isNull || reference.isNull then none
      else some (resultMatches exp reference || alts.any (resultMatches exp ·))
    let base : TestResult :=
      { id, category := "", refOutcome := (getStr reference "outcome").getD "",
        refTimeMs := getNat reference "time_ms", minirunMatchesSuite := minirunSuite,
        nondeterministic := isNondeterministic t }
    let flags := ((t.getObjValAs? (List String) "machine_flags").toOption).getD []
    match getStr t "json" with
    | none => .done { base with category := "import-error", detail := "no json" }
    | some j => .run base (manifestDir / j) exp reference flags (unsupportedFlag? flags)

/-- Classify the result `got` that `run-one` printed. -/
def classify (base : TestResult) (exp reference got : Json) (unsupportedFlag : Option String) :
    TestResult :=
  let base := { base with
    outcome := (getStr got "outcome").getD "", ubMessage := getStr got "ub_message",
    timeMs := (getNat got "time_ms").getD 0,
    interpMatchesSuite := if exp.isNull then none else some (resultMatches exp got) }
  let msg := (getStr got "message").getD ""
  if let some e := getStr got "import_error" then
    { base with category := "import-error", detail := e }
  else if let some f := unsupportedFlag then
    -- Imported but not run (the runner cannot parse a machine flag: a bug of the runner, as
    -- every flag of the suites is supported); not timed, so not part of the time comparison.
    { base with category := "import-error", detail := s!"machine flag: {f}", wallMs := 0, timeMs := 0 }
  else match base.outcome with
    | "out_of_fuel" => { base with category := "out-of-fuel" }
    | o =>
      if reference.isNull then { base with category := "disagree", detail := "no reference result" }
      else if [some "minirun_crash", some "timeout"].contains (getStr reference "outcome") then
        -- minirun has no result (e.g. libspecr's `predict` is not implemented, or it did not
        -- finish in the exporter's time limit): only the suite's expectation
        -- (`interp_matches_suite`) can be compared.
        let why := if getStr reference "outcome" == some "timeout" then "timed out" else "crashed"
        { base with category := "no-reference",
                    detail := s!"minirun {why}; interp: {o} {repr base.ubMessage}" }
      else if resultMatches reference got then { base with category := "agree" }
      else if (((reference.getObjValAs? (Array Json) "alternatives").toOption).getD #[]).any
          (resultMatches · got) then
        { base with category := "agree", detail := "matches another of minirun's runs" }
      else if base.nondeterministic then
        { base with category := "nondeterministic",
                    detail := s!"got {o} {repr base.ubMessage}, minirun's run {reference.compress.take 200}" }
      else
        let detail := match o with
          | "spec_panic" => s!"spec panic: {msg}"
          | "no_behavior" => s!"no behavior: {msg}"
          | _ => s!"got {o} {repr base.ubMessage} / stdout {repr ((getStr got "stdout").getD "")}, \
              reference {reference.compress.take 300}"
        { base with category := "disagree", detail }

/-- A test whose child process is running. -/
structure Running where
  idx : Nat
  base : TestResult
  exp : Json
  reference : Json
  unsupportedFlag : Option String
  child : IO.Process.Child { stdout := .piped, stderr := .null, stdin := .null }
  /-- The child's stdout, read to the end, then its exit code. -/
  out : Task (Except IO.Error (String × UInt32))
  start : Nat

def spawnTest (exe : System.FilePath) (fuel : Nat) (idx : Nat) (base : TestResult)
    (json : System.FilePath) (exp reference : Json) (flags : List String)
    (unsupportedFlag : Option String) : IO Running := do
  let importOnly := if unsupportedFlag.isSome then #["--import-only"] else #[]
  let machineFlags := (flags.filter (· != "")).toArray
  let child ← IO.Process.spawn
    { cmd := exe.toString,
      args := #["run-one", json.toString, "--fuel", toString fuel] ++ importOnly ++ machineFlags,
      stdout := .piped, stderr := .null, stdin := .null }
  let start ← IO.monoMsNow
  let out ← IO.asTask (prio := .dedicated) do
    let s ← child.stdout.readToEnd
    let code ← child.wait
    pure (s, code)
  pure { idx, base, exp, reference, unsupportedFlag, child, out, start }

def finish (r : Running) (now : Nat) : TestResult :=
  let base := { r.base with wallMs := now - r.start }
  match r.out.get with
  | .error e => { base with category := "disagree", detail := s!"runner: {e}" }
  | .ok (s, code) =>
    match Json.parse s with
    | .ok got => classify base r.exp r.reference got r.unsupportedFlag
    | .error _ =>
      { base with category := "disagree",
                  detail := s!"run-one exited with {code} without a result (crash?): {s.take 200}" }

def cmdTest (manifest : String) (filter : Option String) (fuel : Nat) (out : Option String)
    (timeoutS : Nat) (jobs : Nat) : IO UInt32 := do
  let j ← match Json.parse (← IO.FS.readFile manifest) with
    | .ok j => pure j
    | .error e => throw (IO.userError e)
  let tests := ((j.getObjValAs? (Array Json) "tests").toOption).getD #[]
  let tests := tests.filter fun t => match filter with
    | some f => ((getStr t "id").getD "?").startsWith f
    | none => true
  let dir := (System.FilePath.mk manifest).parent.getD "."
  let exe ← IO.appPath
  let report (r : TestResult) : IO Unit :=
    IO.println s!"{r.category}\t{r.id}\t{r.wallMs}ms\t{r.detail.take 160}"
  let mut results : Array (Option TestResult) := Array.replicate tests.size none
  let mut pending :
      List (Nat × TestResult × System.FilePath × Json × Json × List String × Option String) := []
  for h : i in [0:tests.size] do
    match prepare dir tests[i] with
    | .done r => results := results.set! i (some r); report r
    | .run base json exp reference flags f =>
      pending := pending ++ [(i, base, json, exp, reference, flags, f)]
  let mut running : Array Running := #[]
  while !pending.isEmpty || !running.isEmpty do
    while running.size < max jobs 1 do
      match pending with
      | [] => break
      | (i, base, json, exp, reference, flags, f) :: rest =>
        pending := rest
        running := running.push (← spawnTest exe fuel i base json exp reference flags f)
    IO.sleep 2
    let now ← IO.monoMsNow
    let mut still : Array Running := #[]
    for r in running do
      if ← IO.hasFinished r.out then
        let res := finish r now
        results := results.set! r.idx (some res); report res
      else if now - r.start > timeoutS * 1000 then
        r.child.kill
        let res := { r.base with category := "timeout", wallMs := now - r.start,
                                 detail := s!"no result after {timeoutS} s" }
        results := results.set! r.idx (some res); report res
      else
        still := still.push r
    running := still
  let all := results.filterMap id
  let cats := ["agree", "disagree", "nondeterministic", "no-reference", "out-of-fuel", "timeout",
    "import-error", "skipped", "not-translated"]
  IO.println "---"
  for c in cats do
    IO.println s!"{c}: {(all.filter (·.category == c)).size}"
  IO.println s!"total: {all.size}"
  if let some o := out then
    IO.FS.writeFile o (Json.arr (all.map TestResult.json)).pretty
  pure 0

structure Opts where
  filter : Option String := none
  fuel : Nat := defaultFuel
  out : Option String := none
  timeout : Nat := 120
  jobs : Nat := 1
  importOnly : Bool := false
  rest : List String := []

partial def parseFlags (args : List String) (o : Opts) : Opts :=
  match args with
  | "--filter" :: f :: more => parseFlags more { o with filter := some f }
  | "--fuel" :: n :: more => parseFlags more { o with fuel := n.toNat?.getD o.fuel }
  | "--out" :: f :: more => parseFlags more { o with out := some f }
  | "--timeout" :: n :: more => parseFlags more { o with timeout := n.toNat?.getD o.timeout }
  | "--jobs" :: n :: more => parseFlags more { o with jobs := n.toNat?.getD o.jobs }
  | "--import-only" :: more => parseFlags more { o with importOnly := true }
  | a :: more => parseFlags more { o with rest := o.rest ++ [a] }
  | [] => o

end Harness

open Harness in
def main (args : List String) : IO UInt32 := do
  match args with
  | "run" :: rest =>
    let o := parseFlags rest {}
    match o.rest with
    | path :: flags => cmdRun path flags o.fuel
    | [] => IO.eprintln "usage: minirust-lean run <program.json> [flags]"; return 2
  | "run-one" :: rest =>
    let o := parseFlags rest {}
    match o.rest with
    | path :: flags => cmdRunOne path flags o.fuel o.importOnly
    | _ =>
      IO.eprintln "usage: minirust-lean run-one <program.json> [machine flags] [--fuel N] [--import-only]"
      return 2
  | "test" :: rest =>
    let o := parseFlags rest {}
    match o.rest with
    | [manifest] => cmdTest manifest o.filter o.fuel o.out o.timeout o.jobs
    | _ =>
      IO.eprintln "usage: minirust-lean test <manifest.json> [--filter S] [--fuel N] [--timeout S] [--jobs N] [--out F]"
      return 2
  | _ =>
    IO.eprintln "usage: minirust-lean (run <program.json> [flags] | test <manifest.json> [options])"
    return 2
