#!/usr/bin/env python3
"""What a change makes stale: the modules that import the changed ones, directly or not, and their measured build time.

  python3 -I scripts/rebuild_impact.py [--base REV]          # the .lean files of src/ that differ from REV (default: main), uncommitted ones included
  python3 -I scripts/rebuild_impact.py --modules M1 [M2 ...]  # as if these modules changed, e.g. MiniRustCore.Equations.Unfold

Also says whether the test suites have to run: they run the interpreter only (src/Harness/Main.lean and what it imports) on the files of
tests/, so a change that reaches neither cannot change a result (nor can the README of a suite). Times come from docs/perf/build-costs.json
(serial; a module without a measurement is listed as unmeasured). Builds nothing."""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_imports import importers, roots_and_files, with_importers  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RUNNER = "Harness.Main"


def git(*args: str) -> list[str]:
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, check=True).stdout.splitlines()


def name(path: str) -> str:
    return path.removeprefix("src/").removesuffix(".lean").replace("/", ".")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", default="main")
    ap.add_argument("--modules", nargs="+")
    a = ap.parse_args()
    files = roots_and_files(ROOT)[1]
    users = importers(files)
    mods = set(files)
    if a.modules:
        changed = set(a.modules)
        if changed - mods:
            sys.exit(f"no such module: {sorted(changed - mods)}")
        new: set[str] = set()
    else:
        base = git("merge-base", "HEAD", a.base)[0]
        old = {name(f) for f in git("ls-tree", "-r", "--name-only", base, "--", "src") if f.endswith(".lean")}
        diff = git("diff", "--name-only", base, "--", "src") + git("ls-files", "-o", "--exclude-standard", "--", "src")
        changed = {name(f) for f in diff if f.endswith(".lean")} & mods
        new = mods - old
    costs = json.loads((ROOT / "docs/perf/build-costs.json").read_text())
    costs = costs.get("modules", costs)
    stale = with_importers(changed, users)
    secs = {m: costs[m]["secs"] for m in stale if m in costs}
    print(f"changed: {len(changed - new)} existing modules, {len(new & changed)} new ones")
    print(f"stale: {len(stale - new)} of {len(mods - new)} existing modules, {sum(secs.get(m, 0) for m in stale - new) / 3600:.1f} h of serial build time")
    for m in sorted(changed - new):
        seen = with_importers({m}, users)
        print(f"  {m}: {len(seen - new)} modules, {sum(secs.get(x, 0) for x in seen - new) / 3600:.1f} h")
    other = [] if a.modules else [f for f in git("diff", "--name-only", base, "--", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "tests") if not f.endswith("/README.md")]
    if RUNNER in stale or other:
        print("test suites: RUN them,", "the interpreter or its runner changed" if RUNNER in stale else f"changed: {other[:5]}")
    else:
        print("test suites: not needed, nothing the interpreter or its runner consists of changed")
    rest = sorted(m for m in stale - new if m not in costs)
    if rest:
        print("unmeasured:", " ".join(rest))
    return 0


if __name__ == "__main__":
    sys.exit(main())
