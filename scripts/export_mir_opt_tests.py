#!/usr/bin/env python3
"""Export rustc's MIR tests (tests/rustc-mir-opt/upstream = rust-lang/rust tests/mir-opt @
f53b654a8) that have a `fn main`, as programs, to MiniRust programs for the Lean interpreter
(plan step 6).

These tests check rustc's MIR optimisations; the MIR dumps (`*.mir`, `*.diff`), `// EMIT_MIR`
lines and `//@ test-mir-pass` are ignored. Here they are only programs, run like the rustc UI
tests (scripts/export_rustc_ui_tests.py, whose machinery this reuses): the expected result is the
native binary's (outcome and stdout), the same skip rules apply (target gates, FFI, inline asm,
…), and `minirun`'s result is the reference. The tests using `#![feature(custom_mir)]` write MIR
by hand (`custom_mir` in the manifest); they exercise MIR constructs directly.

Flags: only the `compile-flags` that change what the program does are kept, for both the native
build and `minimize`: `-O`/`-C opt-level` (which also turns off overflow checks and debug
assertions), `-C overflow-checks`, `-C debug-assertions`, `-C panic`, `--cfg`, `--edition`.
Every other flag selects MIR passes, dumps, debug info or coverage instrumentation; it is dropped
and recorded in `dropped_flags` (`minimize` keeps its own MIR settings, Miri's, which preserve UB).

Usage:
  python3 -I scripts/export_mir_opt_tests.py [--jobs 6] [--filter custom/] [--resume]
  python3 -I scripts/export_mir_opt_tests.py --reference-only
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exportlib as xl  # noqa: E402
import export_rustc_ui_tests as ui  # noqa: E402

REPO = xl.REPO
UPSTREAM = REPO / "tests" / "rustc-mir-opt" / "upstream"
SEMANTIC_C = re.compile(r"^(?:opt-level|overflow-checks|debug-assertions|panic)(?:=|$)")


def split_flags(flags: list[str]) -> tuple[list[str], list[str]]:
    """(kept flags, dropped flags); `-Z x`/`-C x` pairs are joined first."""
    joined: list[str] = []
    it = iter(flags)
    for f in it:
        if f in ("-Z", "-C"):
            joined.append(f + next(it, ""))
        else:
            joined.append(f)
    kept, dropped = [], []
    it = iter(joined)
    for f in it:
        if f == "-O" or (f.startswith("-C") and SEMANTIC_C.match(f[2:])) or f.startswith("--edition"):
            kept.append(f)
        elif f == "--cfg":
            kept += [f, next(it, "")]
        elif f.startswith("--cfg="):
            kept.append(f)
        else:
            dropped.append(f)
    return kept, dropped


def collect(filter_: str | None) -> list[dict]:
    cases = []
    for src in sorted(UPSTREAM.rglob("*.rs")):
        if "auxiliary" in src.parts:
            continue
        text = src.read_text(errors="replace")
        if not re.search(r"\bfn\s+main\s*\(", text):
            continue
        rel = src.relative_to(UPSTREAM)
        d = ui.parse_directives(src)
        for rev in d.revisions or [None]:
            tid = str(rel.with_suffix("")) + (f".{rev}" if rev else "")
            if filter_ and filter_ not in tid:
                continue
            flags, dropped = split_flags(ui.compile_flags(d.get(rev, "compile-flags")))
            if rev:
                flags += ui.revision_cfg(rev)
            aux = ui.aux_paths(src, d, rev)
            c = {
                "id": tid, "suite": "run", "source": str(src.relative_to(REPO)), "revision": rev,
                "edition": ui.edition_of(d, rev), "rustc_flags": flags, "machine_flags": [],
                "dropped_flags": dropped,
                "aux": [{"name": n, "source": str(p.relative_to(REPO))} for n, p in aux],
                "oracle": "native",
            }
            if "custom_mir" in text:
                c["custom_mir"] = True
            why = ui.skip_reason(src, d, rev, flags, aux)
            if not why and re.search(r"#!\[crate_type\s*=\s*\"(?:lib|rlib)\"\]", text):
                why = "a library crate (#![crate_type = \"lib\"])"
            if why:
                c["skipped"] = True
                c["reason"] = why
            cases.append(c)
    return cases


SUITE = xl.Suite(
    name="rustc-mir-opt", tag="rustc-mir-opt", oracle="the native binary",
    resume_keys=("source", "revision", "rustc_flags", "edition", "aux"),
    compare=ui.compare, mismatch_class=ui.mismatch_class,
    manifest={
        "target": ui.TARGET_TRIPLE,
        "notes": ("Programs with a fn main, run as binaries. Expected results are the native "
                  "binary's (pinned nightly): outcome (panic = abort) and stdout. MIR-pass, dump, "
                  "debuginfo and coverage flags are dropped (dropped_flags)."),
    })


def main() -> None:
    args = xl.suite_parser(__doc__, SUITE).parse_args()
    minimize, minirun = xl.built_tools(args.build)
    env = xl.env_base()
    if args.reference_only:
        return xl.rerun_references(SUITE, args, minirun, env)
    xl.export(SUITE, args, lambda: collect(args.filter), lambda c: ui.export_one_safe(
        c, minimize, env, args.minimize_timeout, args.minimize_memory, args.out.resolve(), SUITE.tag), minirun, env)


if __name__ == "__main__":
    main()
