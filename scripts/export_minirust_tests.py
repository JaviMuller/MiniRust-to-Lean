#!/usr/bin/env python3
"""Export MiniRust's Rust-level test suite to a JSON corpus for the Lean interpreter.

Builds `minimize` and `minirun` from the vendored MiniRust snapshot (upstream/minirust) with this
repository's fixes for upstream `minimize` bugs applied (patches/minimize/*.patch, in file-name
order, to a copy in build/minimize-src; see patches/minimize/README.md), dumps every test under tests/minirust/upstream/{pass,ub,panic} (a symlink to
upstream/minirust/tooling/minimize/tests) to tests/minirust/json/ as MiniRust JSON with `--minimize-dump=json`, and writes
`tests/minirust/manifest.json`, which records each test's expected outcome, stdout, stderr, UB
message and machine flags.

Every exported program is then run with `minirun` (the reference interpreter), and its result
(outcome, UB message, stdout, stderr, exit code, wall time) is stored as the test's `reference`:
this is what the Lean interpreter is compared against. `minirun_verified` records whether the
reference equals the suite's expectation (`expected`). With `--verify`, any mismatch makes the
script fail. `--reference-only` re-runs only `minirun` on the JSON already in the manifest (no
build, no re-export).

MiniRust exits with code 101 for UB and for abort alike, so compare outcomes,
not exit codes.

This mirrors how MiniRust's own harness (tooling/minimize/tests/ui.rs, using
ui_test) runs the tests:
  * pass/  must exit 0;  ub/ and panic/ must exit 101,
  * `.stdout` / `.stderr` files are the expected output (missing file = empty),
  * `//@ compile-flags:` and `//@revisions:` / `//@[rev]compile-flags:` are honoured,
    and each revision gets `--cfg=<rev>` and its own `<name>.<rev>.std{out,err}`,
  * every test can use the `intrinsics` crate from tests/deps (built with minimize).

Usage:
  python3 -I scripts/export_minirust_tests.py                 # build + export to tests/minirust
  python3 -I scripts/export_minirust_tests.py --verify        # ... and check with minirun
  python3 -I scripts/export_minirust_tests.py --skip-build --verify --filter ub/ --out build/trial
  python3 -I scripts/export_minirust_tests.py --reference-only --jobs 1   # refresh `reference` only
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
import os
import shlex
import shutil
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exportlib as xl  # noqa: E402

REPO = xl.REPO
TESTS = xl.MINIRUST_TESTS
TESTS_LINK = REPO / "tests" / "minirust" / "upstream"  # symlink to TESTS; used in manifest paths
SUITES = {"pass": ("stop", 0), "ub": (None, 101), "panic": (None, 101)}
KNOWN_KEYS = {"compile-flags", "revisions"}


@dataclass
class Case:
    id: str
    source: Path
    suite: str
    revision: str | None
    rustc_flags: list[str]
    machine_flags: list[str]
    expected_exit: int
    expected_stdout: str
    expected_stderr: str
    expected: dict = field(default_factory=dict)


def parse_header(src: Path) -> tuple[list[str], dict[str | None, list[str]]]:
    revisions: list[str] = []
    flags: dict[str | None, list[str]] = {}
    for rev, key, val, line in xl.directives(src):
        if key not in KNOWN_KEYS:
            print(f"warning: {src}: unhandled directive {line!r}", file=sys.stderr)
        elif key == "revisions":
            revisions += val.split()
        else:
            flags.setdefault(rev, []).extend(shlex.split(val))
    return revisions, flags


def read_or_empty(p: Path) -> str:
    return p.read_text() if p.exists() else ""


def collect(filter_: str | None) -> list[Case]:
    cases = []
    for suite, (_, exit_code) in SUITES.items():
        for src in sorted((TESTS / suite).rglob("*.rs")):
            rel = src.relative_to(TESTS)
            revisions, flags = parse_header(src)
            for rev in revisions or [None]:
                all_flags = flags.get(None, []) + (flags.get(rev, []) if rev else [])
                machine = [f for f in all_flags if f.startswith("--minirust-")]
                rustc = [f for f in all_flags if not f.startswith("--minirust-")]
                if rev:
                    rustc.append(f"--cfg={rev}")
                stem = src.with_suffix("")
                base = f"{stem}.{rev}" if rev else str(stem)
                tid = str(rel.with_suffix("")) + (f".{rev}" if rev else "")
                if filter_ and filter_ not in tid:
                    continue
                c = Case(tid, rel, suite, rev, rustc, machine, exit_code,
                         read_or_empty(Path(base + ".stdout")),
                         read_or_empty(Path(base + ".stderr")))
                c.expected = xl.parse_outcome(c.expected_stderr, suite)
                cases.append(c)
    return cases


def export_one(c: Case, minimize: Path, deps_flags: list[str], out_dir: Path,
               env: dict[str, str]) -> dict:
    json_path = out_dir / "json" / (c.id + ".json")
    json_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = xl.BUILD / "minimize-out" / c.id
    tmp.mkdir(parents=True, exist_ok=True)
    cmd = [str(minimize), "--minimize-dump=json", "--edition=2021", "--crate-type=bin",
           "--out-dir", str(tmp), *deps_flags, *c.rustc_flags, str(TESTS / c.source)]
    p = subprocess.run(cmd, cwd=TESTS, env=env, capture_output=True, text=True)
    entry = {
        "id": c.id,
        "suite": c.suite,
        "source": str((TESTS_LINK / c.source).relative_to(REPO)),
        "revision": c.revision,
        "rustc_flags": c.rustc_flags,
        "machine_flags": c.machine_flags,
        "expected": {
            **c.expected,
            "stdout": c.expected_stdout,
            "stderr": c.expected_stderr,
            "exit_code": c.expected_exit,
        },
    }
    if p.returncode == 0 and p.stdout.strip():
        json_path.write_text(p.stdout)
        entry["json"] = str(json_path.relative_to(out_dir))
        entry["translation"] = "ok"
    else:
        entry["json"] = None
        entry["translation"] = "failed"
        entry["translation_error"] = p.stderr[-4000:]
    return entry


def compare_reference(entry: dict) -> str | None:
    """Why minirun's result differs from the suite's expectation (None if it does not)."""
    ref, exp = entry.get("reference"), entry["expected"]
    if ref is None:
        return "not translated"
    problems = []
    if ref.get("outcome") != exp.get("outcome"):
        problems.append(f"outcome {ref.get('outcome')} != expected {exp.get('outcome')}")
    if ref.get("ub_message") != exp.get("ub_message"):
        problems.append(f"UB message {ref.get('ub_message')!r} != {exp.get('ub_message')!r}")
    if ref.get("stdout") != exp["stdout"]:
        problems.append("stdout differs")
    if ref.get("stderr") != exp["stderr"]:
        problems.append("stderr differs")
    if ref.get("exit_code") != exp["exit_code"]:
        problems.append(f"exit code {ref.get('exit_code')} != {exp['exit_code']}")
    return "; ".join(problems) or None


def add_references(entries: list[dict], minirun: Path, out_dir: Path, env: dict[str, str],
                   jobs: int, timeout: float) -> int:
    """Store minirun's result in every entry; return the number of mismatches with `expected`."""
    with cf.ThreadPoolExecutor(jobs) as ex:
        refs = list(ex.map(lambda e: xl.reference_one(e, out_dir, minirun, env, timeout), entries))
    mismatches = 0
    for e, ref in zip(entries, refs):
        e["reference"] = ref
        e.pop("minirun_mismatch", None)
        r = compare_reference(e)
        e["minirun_verified"] = r is None
        if r is not None:
            mismatches += 1
            e["minirun_mismatch"] = r
            print(f"  MISMATCH {e['id']}: {r}", file=sys.stderr)
    print(f"minirun agrees on {len(entries) - mismatches}/{len(entries)}", file=sys.stderr)
    return mismatches


def reference_only(args) -> None:
    out_dir: Path = args.out.resolve()
    path = out_dir / "manifest.json"
    manifest = json.loads(path.read_text())
    entries = [e for e in manifest["tests"] if not args.filter or args.filter in e["id"]]
    mismatches = add_references(entries, xl.built_tools()[1], out_dir, xl.env_base(),
                                args.jobs, args.timeout)
    manifest["reference_generated_at"] = xl.now()
    manifest["reference_jobs"] = args.jobs
    path.write_text(xl.without_local_paths(json.dumps(manifest, indent=2)) + "\n")
    print(f"wrote {path}", file=sys.stderr)
    sys.exit(1 if (args.verify and mismatches) else 0)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=Path, default=REPO / "tests" / "minirust",
                    help="write json/ and the manifest here instead of tests/minirust (for a trial run)")
    ap.add_argument("--verify", action="store_true", help="fail if minirun differs from the suite's expectation on any test")
    ap.add_argument("--skip-build", action="store_true", help="reuse binaries from a previous run")
    ap.add_argument("--filter", help="only tests whose id contains this substring")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4,
                    help="parallel minimize/minirun processes (minirun's wall times depend on it)")
    ap.add_argument("--timeout", type=float, default=600, help="seconds per minirun run")
    ap.add_argument("--reference-only", action="store_true",
                    help="only (re)run minirun on the exported JSON and update `reference`")
    args = ap.parse_args()
    if args.reference_only:
        return reference_only(args)

    env = xl.env_base()
    if args.skip_build:
        minimize, minirun = xl.built_tools()
        deps_flags = xl.build_deps(minimize, env)
    else:
        minimize, minirun, deps_flags = xl.build()

    out_dir: Path = args.out.resolve()
    if not args.filter and (out_dir / "json").exists():
        shutil.rmtree(out_dir / "json")
    out_dir.mkdir(parents=True, exist_ok=True)

    cases = collect(args.filter)
    print(f"exporting {len(cases)} test cases to {out_dir}", file=sys.stderr)
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        entries = list(ex.map(lambda c: export_one(c, minimize, deps_flags, out_dir, env), cases))

    ok = sum(e["translation"] == "ok" for e in entries)
    print(f"translated {ok}/{len(entries)}", file=sys.stderr)
    for e in entries:
        if e["translation"] != "ok":
            print(f"  TRANSLATION FAILED {e['id']}", file=sys.stderr)

    mismatches = add_references(entries, minirun, out_dir, env, args.jobs, args.timeout)

    xl.write_manifest(out_dir, {
        **xl.manifest_head("minirust", args.jobs),
        "base_rustc_flags": ["--edition=2021", "--crate-type=bin"],
        "notes": "MiniRust exits 101 for both UB and abort: compare `expected.outcome`, not exit codes.",
        "filter": args.filter,
        "tests": entries,
    })
    sys.exit(1 if (ok != len(entries) or (args.verify and mismatches)) else 0)


if __name__ == "__main__":
    main()
