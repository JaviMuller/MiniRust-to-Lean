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
