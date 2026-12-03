#!/usr/bin/env python3
"""Export MiniRust's spec-level test suite (minitest) to a JSON corpus for the Lean interpreter.

minitest builds MiniRust programs in Rust with miniutil's builder API and checks them with
assertions (`assert_stop`, `assert_ub`, `assert_ill_formed`, `get_stdout`, …, see
tests/minitest/README.md). This script:

  1. copies upstream/minirust to build/minitest-src and applies patches/minitest-export.patch,
     which makes every assertion also write its program as JSON (the format of
     `minimize --minimize-dump=json`) and what it expects, when MINITEST_EXPORT_DIR is set;
  2. runs `cargo test` there (with the pinned nightly) and records which tests passed;
  3. writes tests/minitest/json/<module>/<test>.<n>.json and tests/minitest/manifest.json, one
     entry per assertion (`<n>` counts the assertions within one test);
  4. runs `minirun` on every exported program and stores its result as the entry's `reference`
     (what the Lean interpreter is compared against), as export_minirust_tests.py does.

The suite's own expectation (`expected`) is the assertion's: the outcome for `assert_*`, the
stdout lines for `get_stdout` (checked by the test itself; the line list minitest's run produced,
when the test passed). Assertions that run the program several times (`assert_ub_eventually`,
`assert_stop_always`, `has_data_race`) are marked `repeated`, and a program that one test runs
several times with different results (thread scheduling) is exported once and marked
`nondeterministic`: one run of `minirun` or of the Lean interpreter need not show the expected
result, and the Lean harness reports a difference there as `nondeterministic`, not `disagree`.

Usage:
  scripts/export_minitest_tests.py [--verify] [--filter ill_formed/] [--jobs N]
  scripts/export_minitest_tests.py --reference-only   # re-run minirun only
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import export_minirust_tests as mr  # noqa: E402  (shared build environment and minirun runner)
import exportlib as xl  # noqa: E402  (repeated minirun runs)

REPO = mr.REPO
SRC = mr.BUILD / "minitest-src"          # patched copy of upstream/minirust
EXPORT = mr.BUILD / "minitest-export"     # raw output of the patched minitest
TARGET = mr.BUILD / "minitest-target"
PATCH = REPO / "patches" / "minitest-export.patch"
TESTS_LINK = REPO / "tests" / "minitest" / "upstream"  # symlink to tooling/minitest

ILL_FORMED_PREFIX = "program not well-formed (this is a bug in minimize):\n    "


def build_and_run(jobs: int, filter_: str | None) -> dict[str, str]:
    """Patch, build and run minitest; return each test's result (`ok` / `FAILED`)."""
    if SRC.exists():
        shutil.rmtree(SRC)
    shutil.copytree(mr.MINIRUST, SRC, ignore=shutil.ignore_patterns("minirust-rs", "target"))
    mr.run(["patch", "-p1", "--quiet", "-d", SRC, "-i", PATCH])
    env = mr.env_base()
    env["CARGO_TARGET_DIR"] = str(TARGET)
    specr = mr.SPECR_ROOT / "bin" / "specr-transpile"
    if not specr.exists():
        mr.run(["cargo", "install", "--locked", f"specr-transpile@{mr.SPECR_VERSION}",
                "--root", mr.SPECR_ROOT], env=dict(os.environ, RUSTUP_TOOLCHAIN=mr.toolchain()))
    mr.run([specr, "specr.toml", "--check"], cwd=SRC, env=env)
    if EXPORT.exists():
        shutil.rmtree(EXPORT)
    EXPORT.mkdir(parents=True)
    cmd = ["cargo", "test", "--release", "--manifest-path", SRC / "tooling" / "minitest" / "Cargo.toml",
           "--", f"--test-threads={jobs}"]
    if filter_:
        cmd.append(filter_.replace("/", "::"))
    print("+", " ".join(map(str, cmd)), file=sys.stderr)
    p = subprocess.run([str(c) for c in cmd], cwd=SRC, env=dict(env, MINITEST_EXPORT_DIR=str(EXPORT)),
                       capture_output=True, text=True)
    results = {}
    for m in re.finditer(r"^test tests::(\S+?)( - should panic)? \.\.\. (ok|FAILED|ignored)$", p.stdout, re.M):
        results[m[1].replace("::", "/")] = m[3] + (" (should panic)" if m[2] else "")
    if not results:
        sys.exit(f"cargo test produced no results:\n{p.stdout[-3000:]}\n{p.stderr[-3000:]}")
    return results


def lines_to_stdout(lines: list[str]) -> str:
    """minirun's stdout for the lines `get_stdout` returns (every print ends with a newline)."""
    return "".join(l + "\n" for l in lines)


def expected_of(meta: dict) -> dict | None:
    """The suite's expectation for one assertion (None: unknown, see `has_data_race`)."""
    exp = meta["expected"]
    if meta["kind"] == "get_stdout":
        # The test checks the stdout itself; when it passed, minitest's own run is the expectation.
        res = dict(meta.get("minitest_result") or {})
        if not res:
            return None
        if "stdout_lines" in res:
            res["stdout"] = lines_to_stdout(res["stdout_lines"])
        return res
    if meta["kind"] == "has_data_race":
        return None
    return exp


# Fields that are libspecr `Map`s (lists of [key, value] in hash order) or `Set`s in the JSON.
MAP_FIELDS = {"functions", "locals", "blocks", "globals", "traits", "vtables", "methods", "variants",
              "tagger", "cases", "children"}


def canonical(obj, key: str | None = None):
    """The program with its maps and sets in a fixed order: two exports of the same program are
    equal only up to the hash order of their maps."""
    if isinstance(obj, dict):
        return {k: canonical(v, k) for k, v in sorted(obj.items())}
    if isinstance(obj, list):
        items = [canonical(v) for v in obj]
        if key in MAP_FIELDS:
            items.sort(key=lambda v: json.dumps(v, sort_keys=True))
        if key == "traits":   # Map<TraitName, Set<TraitMethodName>>
            items = [[k, sorted(v)] for k, v in items]
        return items
    return obj


def entries_from_export(out_dir: Path, test_results: dict[str, str]) -> list[dict]:
    entries = []
    seen: dict[tuple[str, str], dict] = {}
    json_dir = out_dir / "json"
    for meta_path in sorted(EXPORT.rglob("*.meta.json")):
        meta = json.loads(meta_path.read_text())
        rel = meta_path.relative_to(EXPORT)
        tid = str(rel)[: -len(".meta.json")]
        prog = meta_path.with_name(meta_path.name[: -len(".meta.json")] + ".json")
        dst = json_dir / (tid + ".json")
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(prog, dst)
        module = meta["test"].split("/")[0]
        file, line = meta["location"].rsplit(":", 1)
        entry = {
            "id": tid,
            "suite": module,
            "source": str((TESTS_LINK / "src" / "tests" / f"{module}.rs").relative_to(REPO)),
            "line": int(line),
            "test": meta["test"],
            "assertion": meta["kind"],
            "machine_flags": meta["machine_flags"],
            "translation": "ok",   # built directly as a MiniRust program, no minimize
            "json": str(dst.relative_to(out_dir)),
            "oracle": "minitest assertion",
            "minitest_test_result": test_results.get(meta["test"], "unknown"),
            "minitest_result": meta.get("minitest_result"),
            "expected": expected_of(meta),
        }
        if "repeated" in meta:
            entry["repeated"] = meta["repeated"]
        # The same program (up to the order of its maps) exported again by the same test (a test
        # that runs it in a loop, or repeats an assertion): one entry, and if minitest's runs gave different results, the program's result depends
        # on the nondeterministic choices (thread scheduling): expect only the outcome.
        key = (meta["test"], json.dumps(canonical(json.loads(prog.read_bytes())), sort_keys=True))
        if key in seen:
            first = seen[key]
            dst.unlink()
            results = first.setdefault("minitest_results", [first["minitest_result"]])
            if meta.get("minitest_result") not in results:
                results.append(meta.get("minitest_result"))
            first["duplicates"] = first.get("duplicates", 0) + 1
            continue
        seen[key] = entry
        entries.append(entry)
    for e in entries:
        results = e.get("minitest_results", [])
        if len(results) > 1:
            e["nondeterministic"] = "minitest's runs of this program gave different results"
            if e["expected"] is not None:
                e["expected"] = {k: v for k, v in e["expected"].items()
                                 if k not in ("stdout", "stdout_lines")}
        else:
            e.pop("minitest_results", None)
    return entries


def parse_minirun(entry: dict, ref: dict | None) -> dict | None:
    """minirun's result in the manifest's terms (ill-formed: the bare message)."""
    if ref is None:
        return None
    if ref.get("outcome") == "ill_formed" and ref.get("message", "").startswith(
            "program not well-formed"):
        ref["message"] = ref["message"].split("\n    ", 1)[-1]
    if ref.get("outcome") == "stop" and ref.get("exit_code") not in (0, None):
        # No `fatal error:` line but a failing exit: minirun itself crashed (a Rust panic).
        m = re.search(r"panicked at [^\n]*\n([^\n]*)", ref.get("stderr", ""))
        ref["outcome"] = "minirun_crash"
        ref["message"] = m[1] if m else ref.get("stderr", "")[-300:]
    ref["stdout_lines"] = ref.get("stdout", "").splitlines()
    return ref


def compare(entry: dict) -> str | None:
    """Why minirun's result differs from the assertion's expectation (None if it does not)."""
    ref, exp = entry.get("reference"), entry["expected"]
    if ref is None:
        return "no reference"
    if exp is None:
        return None
    problems = []
    if ref.get("outcome") != exp.get("outcome"):
        problems.append(f"outcome {ref.get('outcome')} != expected {exp.get('outcome')}")
    for k in ("ub_message", "message"):
        if k in exp and ref.get(k) != exp.get(k):
            problems.append(f"{k} {ref.get(k)!r} != {exp.get(k)!r}")
    if "stdout_lines" in exp and ref.get("stdout_lines") != exp["stdout_lines"]:
        problems.append("stdout differs")
    if problems and (entry.get("repeated") or entry.get("nondeterministic")):
        return "nondeterministic; one run: " + "; ".join(problems)
    return "; ".join(problems) or None


def reference_runs(e: dict, out_dir: Path, minirun: Path, env: dict[str, str],
                   timeout: float) -> tuple[dict | None, list[dict]]:
    """minirun's result, and for an assertion over several runs (`repeated`, or a program whose
    minitest runs differed) its other results over as many runs as minitest makes
    (`reference_alternatives`): one run is one sample of the random addresses and schedules."""
    if not (e.get("repeated") or e.get("nondeterministic")):
        # suite "pass": no `fatal error` on stderr means the machine stopped
        return mr.reference_one({**e, "suite": "pass"}, minirun, out_dir, env, timeout), []
    runs = e.get("repeated") or REPEATED_RUNS
    first, alts = xl.reference_runs({**e, "translation": "ok"}, out_dir, minirun, env, timeout,
                                    runs, repeat_below_ms=5000)
    return first, alts


# minitest's own number of runs for `assert_ub_eventually`, `assert_stop_always`, `has_data_race`.
REPEATED_RUNS = 32


def add_references(entries: list[dict], out_dir: Path, jobs: int, timeout: float) -> int:
    env = mr.env_base()
    minirun = mr.TARGET / "release" / "minirun"
    with cf.ThreadPoolExecutor(jobs) as ex:
        refs = list(ex.map(lambda e: reference_runs(e, out_dir, minirun, env, timeout), entries))
    mismatches = 0
    for e, (ref, alts) in zip(entries, refs):
        e["reference"] = parse_minirun(e, ref)
        e.pop("minirun_mismatch", None)
        e.pop("reference_alternatives", None)
        if alts:
            e["reference_alternatives"] = alts
        if e["reference"] and e["reference"]["outcome"] == "minirun_crash":
            # Nothing to compare the Lean interpreter with.
            e["skipped"] = True
            e["reason"] = ("minirun crashes: " + e["reference"]["message"] +
                           (" (the test expects a panic: #[should_panic])"
                            if "should panic" in e.get("minitest_test_result", "") else ""))
        r = compare(e)
        e["minirun_verified"] = r is None
        if r is not None:
            e["minirun_mismatch"] = r
            if not (e.get("repeated") or e.get("nondeterministic")):
                mismatches += 1
                print(f"  MISMATCH {e['id']}: {r}", file=sys.stderr)
    print(f"minirun agrees on {len(entries) - mismatches}/{len(entries)} "
          f"(nondeterministic assertions not counted)", file=sys.stderr)
    return mismatches


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=Path, default=REPO / "tests" / "minitest")
    ap.add_argument("--verify", action="store_true", help="fail if minirun differs from an assertion")
    ap.add_argument("--filter", help="only tests whose name contains this (e.g. ill_formed/)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--timeout", type=float, default=600, help="seconds per minirun run")
    ap.add_argument("--reference-only", action="store_true",
                    help="only re-run minirun on the JSON already in the manifest")
    args = ap.parse_args()
    out_dir: Path = args.out.resolve()
    path = out_dir / ("manifest.json" if not args.filter else "manifest.filtered.json")

    if args.reference_only:
        manifest = json.loads((out_dir / "manifest.json").read_text())
        entries = [e for e in manifest["tests"] if not args.filter or args.filter in e["id"]]
        mismatches = add_references(entries, out_dir, args.jobs, args.timeout)
        manifest["reference_generated_at"] = mr.now()
        manifest["reference_jobs"] = args.jobs
        (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        sys.exit(1 if (args.verify and mismatches) else 0)

    results = build_and_run(args.jobs, args.filter)
    failed = sorted(t for t, r in results.items() if r == "FAILED")
    print(f"minitest: {len(results)} tests, {len(failed)} failed {failed}", file=sys.stderr)
    if not args.filter and (out_dir / "json").exists():
        shutil.rmtree(out_dir / "json")
    entries = entries_from_export(out_dir, results)
    print(f"exported {len(entries)} assertions", file=sys.stderr)
    mismatches = add_references(entries, out_dir, args.jobs, args.timeout)

    rev = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True)
    pins = tomllib.loads((REPO / "PINS.toml").read_text())
    manifest = {
        "corpus": "minitest",
        "generated_at": mr.now(),
        "reference_generated_at": mr.now(),
        "reference_jobs": args.jobs,
        "repo_commit": rev.stdout.strip() or None,
        "minirust_commit": pins["minirust"]["commit"],
        "rust_toolchain": mr.toolchain(),
        "patch": str(PATCH.relative_to(REPO)),
        "notes": "One entry per assertion. `repeated` entries expect an outcome over several runs, "
                 "not in a single run. `expected` is null when only the test's own code knows it "
                 "(has_data_race).",
        "filter": args.filter,
        "minitest_failed": failed,
        "tests": entries,
    }
    path.write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"wrote {path}", file=sys.stderr)
    sys.exit(1 if (args.verify and mismatches) else 0)


if __name__ == "__main__":
    main()
