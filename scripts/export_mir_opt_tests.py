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

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "scripts"))
import exportlib as xl  # noqa: E402
from exportlib import mr  # noqa: E402
import export_rustc_ui_tests as ui  # noqa: E402

UPSTREAM = REPO / "tests" / "rustc-mir-opt" / "upstream"
OUT = REPO / "tests" / "rustc-mir-opt"
BUILD = REPO / "build"
TAG = "rustc-mir-opt"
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


def write_manifest(entries: list[dict], args, reference_jobs: int) -> None:
    rev = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True)
    pins = tomllib.loads((REPO / "PINS.toml").read_text())
    manifest = {
        "corpus": "rustc-mir-opt",
        "generated_at": mr.now(),
        "reference_generated_at": mr.now(),
        "reference_jobs": reference_jobs,
        "repo_commit": rev.stdout.strip() or None,
        "minirust_commit": pins["minirust"]["commit"],
        "minimize_patches": mr.minimize_patches(),
        "rust_toolchain": mr.toolchain(),
        "target": ui.TARGET_TRIPLE,
        "notes": ("Programs with a fn main, run as binaries. Expected results are the native "
                  "binary's (pinned nightly): outcome (panic = abort) and stdout. MIR-pass, dump, "
                  "debuginfo and coverage flags are dropped (dropped_flags)."),
        "filter": args.filter,
        "tests": entries,
    }
    name = "manifest.json" if not args.filter else "manifest.filtered.json"
    (OUT / name).write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"wrote {OUT / name}", file=sys.stderr)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--filter", help="only tests whose id contains this substring")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) // 2))
    ap.add_argument("--minimize-timeout", type=float, default=120)
    ap.add_argument("--minimize-memory", type=float, default=8)
    ap.add_argument("--timeout", type=float, default=300, help="seconds per minirun run")
    ap.add_argument("--reference-runs", type=int, default=10)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--retry-timeouts", type=float, metavar="SECONDS",
                    help="with --reference-only: re-run only minirun's timeouts, with this limit")
    ap.add_argument("--reference-only", action="store_true")
    args = ap.parse_args()
    env = mr.env_base()
    minimize = mr.TARGET / "release" / "minimize"
    minirun = mr.TARGET / "release" / "minirun"
    if not minimize.exists() or not minirun.exists():
        sys.exit("minimize/minirun not built: run scripts/export_minirust_tests.py")

    if args.reference_only:
        path = OUT / "manifest.json"
        manifest = json.loads(path.read_text())
        entries = [e for e in manifest["tests"] if not args.filter or args.filter in e["id"]]
        timeout = args.timeout
        if args.retry_timeouts:
            # Only the tests whose minirun run timed out, with a longer limit.
            entries = [e for e in entries if (e.get("reference") or {}).get("outcome") == "timeout"]
            timeout = args.retry_timeouts
        xl.add_references(entries, OUT, minirun, env, args.jobs, timeout,
                          args.reference_runs, ui.compare, ui.mismatch_class)
        manifest["reference_generated_at"] = mr.now()
        manifest["reference_jobs"] = args.jobs
        path.write_text(json.dumps(manifest, indent=2) + "\n")
        xl.summary(manifest["tests"], "the native binary")
        return

    xl.check_memory(args.jobs, args.minimize_memory)
    if not args.resume and not args.filter and (OUT / "json").exists():
        shutil.rmtree(OUT / "json")
    ckpt = xl.Checkpoint(BUILD / f"{TAG}-export-checkpoint.jsonl", OUT, args.resume,
                         ("source", "revision", "rustc_flags", "edition", "aux"),
                         keep=bool(args.filter) and not args.resume)
    cases = collect(args.filter)
    print(f"exporting {len(cases)} cases ({sum(1 for c in cases if c.get('skipped'))} skipped)",
          file=sys.stderr, flush=True)
    entries = xl.run_parallel(cases, args.jobs, lambda c: ui.export_one_safe(
        c, minimize, env, args.minimize_timeout, args.minimize_memory, OUT, TAG), ckpt)
    xl.add_references(entries, OUT, minirun, env, args.jobs, args.timeout, args.reference_runs,
                      ui.compare, ui.mismatch_class)
    write_manifest(entries, args, args.jobs)
    xl.summary(entries, "the native binary")


if __name__ == "__main__":
    main()
