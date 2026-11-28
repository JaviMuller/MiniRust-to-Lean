# Design decisions

One entry per decision that departs from, or refines, a "Recommended" item in `docs/BRIEF.md`,
or answers a question the brief leaves open. Newest last.

Template:

```
## YYYY-MM-DD: <short title>
- Context: …
- Decision: …
- Why: …
- Keeps open / consequences: …
```

## 2026-11-28: Lean sources live in `src/`
- Context: `CLAUDE.md` recommends the Lean modules (`MiniRustLean/`, `Examples/`, `Harness/`) at
  the repo root. José asked for the new implementation to go in a `src` folder at the top level.
- Decision: `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` stay at the repo root; every
  Lean target sets `srcDir = "src"`, so the sources are `src/MiniRustLean/…`, `src/Examples/…`,
  `src/Harness/…`. Module names are unchanged (`MiniRustLean.Lang.Syntax`, …).
- Why: explicit instruction. Keeping the Lake files at the root keeps `lake build` and the
  commands in `CLAUDE.md` working from the root, next to the pinned `lean-toolchain`.
- Keeps open / consequences: moving the whole Lake project into `src/` later is a file move plus
  a path change in the scripts. `CLAUDE.md` and `README.md` layout sections get the `src/` prefix
  when the skeleton lands.

## 2026-11-28: Monad, outcomes, oracle and fuel
- Context: brief, "Design requirements" (monad stack, outcomes, nondeterminism, fuel).
- Decision: `MachineM := ReaderT Oracle (ExceptT Outcome (StateM Machine))`. The state is under
  the exceptions, so the final machine (stdout, memory) is available whatever the outcome.
  `Outcome` = `term TerminationInfo` (exactly the spec's) + `outOfFuel` + `noBehavior` (invalid
  oracle answer) + `unsupported` (temporary) + `specPanic` (spec `panic!`/`unwrap`).
  `interp fuel prog oracle : Outcome × Machine` runs `Machine::new` then at most `fuel` steps.
  The oracle answers the n-th `pick` given the distribution, a hint and the spec's predicate;
  the answer is checked, so quantifying over oracles covers exactly the spec's executions.
- Why: `Std.Do` has `WP` instances for exactly this stack (plan step 2). Checking the oracle's
  answers instead of repairing them keeps every choice visible to theorems.
- Keeps open: `noBehavior` and `unsupported` are interpreter-only outcomes, excluded in
  theorems (`PartialCorrect`). Questions 2–3 in `docs/PROGRESS.md`.

## 2026-11-28: Port the whole single-thread spec in step 1, not only the thin slice
- Context: the brief's step 1 is a thin slice (integers, booleans, locals, goto/switch, calls).
- Decision: port every construct of the single-thread, basic-memory semantics at once
  (types, all expressions/places/statements/terminators, representation incl. enums, unions and
  wide pointers, unwinding, heap intrinsics); leave out `check_wf`, threads/locks/atomics,
  `int2ptr` and Tree Borrows.
- Why: every program `minimize` emits already needs tuples, pointers, `Deref`, calls and
  unwinding (the start wrapper). The remaining constructs are short. The JSON importer covers
  the whole format anyway.
- Consequences: step lemmas exist so far for the monad and through the `minirust_unfold` simp
  set (all definitions), not yet one named lemma per construct (plan step 2).

## 2026-11-28: The importer and the harness may use `partial def`
- Context: CLAUDE.md rule 3 forbids `partial def` in anything `interp` or a theorem depends on.
- Decision: `Frontend/Json.lean` and `Harness/Main.lean` use `partial def` (recursive JSON
  decoding, argument parsing). Theorems are about the `Program` term that `minirust_program`
  builds from constructors, not about the importer. `scripts/check_trusted.sh` checks that
  `interp` and every theorem reach no `opaque` constant of `MiniRust` (which is how `partial`
  compiles) and no axiom beyond `propext`, `Quot.sound`, `Classical.choice`.
- Why: the importer's correctness is tested (141/141 imports, agreement with `minirun`), not
  proved; fuel would only add noise.

## 2026-11-28: Proof states keep the program folded
- Context: symbolic execution with `simp` copies the machine state (which contains the program
  and the current function) at every step.
- Decision: `minirust_program s from "f.json"` defines one constant per function (`s.fn_<id>`) and
  per block (`s.fn_<id>.bb_<id>`), and adds their field equations (`rfl`) to the simp set
  `minirust_unfold`. Frames then hold `s.fn_1` instead of the whole function body.
- Why: it reduced `simp` time on the first example from ~110 s to ~4 s for the same goal.

## 2026-11-28: Test oracle is deterministic; hints for addresses and threads
- Context: `minirun` picks addresses and threads at random (libspecr `pick`, `thread_rng`).
- Decision: the harness uses `Oracle.test`: it tries the interpreter's hint first (allocation:
  bump allocator, 16 bytes gap, aligned; thread: the current thread), then searches the support.
- Why: deterministic results; `minirun`'s own tests are designed to pass for every choice.
- Consequence: a test whose outcome depends on the choice is a known source of disagreement;
  none so far.
