#!/usr/bin/env python3
"""What a change makes stale: the modules that import the changed ones, directly or not, and their measured build time.

  python3 -I scripts/rebuild_impact.py [--base REV]          # the .lean files of src/ that differ from REV (default: main), uncommitted ones included
  python3 -I scripts/rebuild_impact.py --modules M1 [M2 ...]  # as if these modules changed, e.g. MiniRustLean.Proof.Unfold

Also says whether the test suites have to run: they run the interpreter only (src/Harness/Main.lean and what it imports), so a change that does
not reach it cannot change a result. Times come from docs/perf/build-costs.json (serial; a module without a measurement is listed as unmeasured). Builds nothing."""
import argparse, json, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
RUNNER = "Harness.Main"
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)


def git(*args: str) -> list[str]:
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, check=True).stdout.splitlines()


def name(path: str) -> str:
    return path.removeprefix("src/").removesuffix(".lean").replace("/", ".")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", default="main")
    ap.add_argument("--modules", nargs="+")
    a = ap.parse_args()
    users: dict[str, set[str]] = {}
    mods = {name(str(p.relative_to(ROOT))) for p in SRC.rglob("*.lean")}
    for m in mods:
        for i in IMPORT.findall((SRC / (m.replace(".", "/") + ".lean")).read_text()):
            users.setdefault(i, set()).add(m)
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
    stale, todo = set(), list(changed)
    while todo:
        m = todo.pop()
        if m not in stale:
            stale.add(m)
            todo += users.get(m, ())
    secs = {m: costs[m]["secs"] for m in stale if m in costs}
    print(f"changed: {len(changed - new)} existing modules, {len(new & changed)} new ones")
    print(f"stale: {len(stale - new)} of {len(mods - new)} existing modules, {sum(secs.get(m, 0) for m in stale - new) / 3600:.1f} h of serial build time")
    for m in sorted(changed - new):
        seen, todo = set(), [m]
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo += users.get(x, ())
        print(f"  {m}: {len(seen - new)} modules, {sum(secs.get(x, 0) for x in seen - new) / 3600:.1f} h")
    other = [] if a.modules else [f for f in git("diff", "--name-only", base, "--", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "tests")]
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
