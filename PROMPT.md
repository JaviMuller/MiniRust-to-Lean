# Kickoff prompt

Paste everything below the line into a fresh Claude Code session started at the root of this repo.
To resume later, use the short prompt at the end.

---

You are going to build a Lean 4 interpreter for MiniRust in this repository. It is a long,
multi-session project, so work carefully and leave the repo in a state that a fresh session can
pick up.

**Before you write any code:**

1. Read `CLAUDE.md` (operational rules, layout, commands) and `docs/BRIEF.md` (the full
   implementation brief) completely. The brief's "Decisions" section is authoritative.
2. Skim `PINS.toml`, `tests/README.md` (one directory per test suite) and
   `tests/minirust/manifest.json`, then
   `upstream/minirust/README.md` and the spec under `upstream/minirust/spec/`. Start with
   `prelude/`, `lang/syntax.md`, `lang/machine.md` and `mem/interface.md`.
3. Look at the real input format: a few files in `tests/minirust/json/pass/` and
   `upstream/minirust/tooling/miniutil/src/json.rs` (plus the serde derives in the generated
   `upstream/minirust/tooling/minirust-rs` if it exists; run `scripts/export_minirust_tests.py
   --skip-build` to regenerate it).
4. Check that the environment works: `elan`/`lake` (the `lean-toolchain` is
   `leanprover/lean4:v4.36.0`), `python3 -I scripts/setup_toolchain.py` (the pinned Rust nightly)
   and `python3 -I scripts/export_minirust_tests.py --verify`
   (rebuilds `minimize`/`minirun` into `build/`).
5. Write `docs/PROGRESS.md` with your plan for **plan step 1 (thin slice, end to end)** of the
   brief: the Lake project skeleton (Mathlib pinned to `v4.36.0`), the module layout mirroring
   `spec/`, the core types (outcome, monad stack with an explicit nondeterminism oracle, fuel),
   the subset of the AST and JSON importer you'll cover first, and the 2–3 triples you will
   prove. Note any question you need Javier to answer. Then show me the plan and wait for my go
   before you implement it.

**Then work through the brief's implementation plan in order** (steps 1 → 6). The first
milestone is the end of step 3 (see "Definition of done"). At every step:

- Port by hand from the spec. One Lean module per spec file, docstrings citing the spec file and
  item. Record every deviation in `docs/DEVIATIONS.md` and every design choice that departs from
  a "Recommended" item in `docs/DECISIONS.md`.
- No `sorry`, `partial def`, `native_decide` or extra axioms anywhere `interp` or a theorem
  depends on. One `interp`, used by both tests and proofs.
- A construct is finished when its tests pass and it has its step lemma.
- Make every suite in `tests/` runnable by your `lake exe` runner, as described in CLAUDE.md
  ("Making the test suites runnable in Lean"). You decide how to normalise the suites; log the
  choice in `docs/DECISIONS.md`. The goal is to agree with `minirun` on everything `minimize`
  translates, not to pass whole suites, since MiniRust itself is missing features. Report,
  side by side, how `minirun` and your interpreter do against each suite's expectations.
- Once the harness exists, report pass rates (translation coverage and agreement) after each
  significant change, and keep `docs/COVERAGE.md` up to date.
- Never edit `upstream/minirust/` or any `tests/*/upstream/`. Test adaptations go through
  exporter scripts into `tests/<suite>/`.
- Commit locally in small, coherent steps. Do not push or pull: I do that myself.
- Update `docs/PROGRESS.md` before you stop, whether you finished or got blocked.

If something in the brief turns out to be wrong for this codebase, such as a flag, a path, a
count or a version, check against the vendored sources, fix the docs, and tell me.

---

**Resume prompt (for later sessions):**

> Read `CLAUDE.md`, then `docs/PROGRESS.md`, and re-read the parts of `docs/BRIEF.md` relevant to
> the current plan step. Summarise where we are and what you'll do next in a few lines, then
> continue. Keep the rules in `CLAUDE.md`; update `docs/PROGRESS.md` before stopping.
