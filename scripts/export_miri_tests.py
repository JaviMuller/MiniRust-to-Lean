#!/usr/bin/env python3
"""Export Miri's test suite (tests/miri/upstream = rust-lang/rust src/tools/miri/tests @ f53b654a8)
to MiniRust programs for the Lean interpreter (plan step 6).

For every test case (one per `//@revisions` entry) of `pass/`, `fail/` and `panic/`:
  * evaluate the ui_test conditions (`only-target`, `ignore-target`, `*-host`, `ignore-bitwidth`)
    for x86_64-unknown-linux-gnu, the target of the pinned nightly; excluded cases are `skipped`
    with the directive as reason;
  * split `//@compile-flags`: `-Zmiri-tree-borrows*` become MiniRust's `--minirust-tree-borrows`
    machine flag; `-Zmiri-disable-stacked-borrows` is MiniRust's default (no aliasing model);
    every other `-Zmiri-*` flag only changes what Miri checks or how it schedules, has no
    MiniRust counterpart, and is dropped (recorded in `dropped_flags`); other flags go to
    `minimize`;
  * translate the test with `minimize --minimize-dump=json` (same base flags as Miri: edition
    2021, crate type bin), with a timeout: some tests make `minimize` run for minutes;
  * record the suite's own expected result: Miri's `.stdout` and `.stderr`. The outcome comes
    from the directory (`pass/` stops normally; `panic/` panics, which is `abort` in MiniRust,
    as in tests/minirust/upstream/panic) or, for `fail/`, from Miri's error in `.stderr`
    (Undefined Behavior, memory leak, deadlock, abnormal termination = abort, unsupported
    operation). Miri's wording of UB differs from MiniRust's, so the expectation has no
    `ub_message`: the suite's result is compared on outcome and stdout only;
  * run `minirun` on the translated program: its result is the `reference` that `interp` is
    compared with. `minirun_verified` says whether it matches the suite's expectation (outcome
    and stdout). `fail/` tests check Stacked Borrows, `minirun` the basic model or Tree Borrows:
    a mismatch there is a model difference, not a bug (tests/miri/README.md).

`pass-dep/` and `fail-dep/` need crates.io dependencies built for the target (Miri's
`tests/deps`); they are listed as `skipped` for now. `genmc/`, `native-lib/` and `many-seeds/`
are out of scope (GenMC model checking, FFI, runs under many seeds).

Usage:
  python3 -I scripts/export_miri_tests.py [--filter pass/] [--jobs 8] [--minimize-timeout 120]
  python3 -I scripts/export_miri_tests.py --reference-only      # re-run minirun only
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import importlib.util
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import threading
import time
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("export_minirust_tests",
                                               REPO / "scripts" / "export_minirust_tests.py")
mr = importlib.util.module_from_spec(_spec)
sys.modules["export_minirust_tests"] = mr  # its dataclasses look the module up
_spec.loader.exec_module(mr)

UPSTREAM = REPO / "tests" / "miri" / "upstream"
OUT = REPO / "tests" / "miri"
BUILD = REPO / "build"
TARGET_TRIPLE = "x86_64-unknown-linux-gnu"
HOST_TRIPLE = TARGET_TRIPLE
BITWIDTH = "64"
SUITES = ["pass", "fail", "panic"]
DEP_SUITES = ["pass-dep", "fail-dep"]
BASE_FLAGS = ["--edition=2021", "--crate-type=bin"]

HEADER = re.compile(r"^//@\s*(?:\[(?P<rev>[^\]]+)\])?\s*(?P<key>[\w-]+)\s*(?::\s*(?P<val>.*))?$")
# Directives that only concern Miri's stderr matching or annotations: no effect here.
IGNORED_KEYS = {"normalize-stderr-test", "normalize-stdout-test", "error-in-other-file",
                "require-annotations-for-level", "check-pass", "run-rustfix", "stderr-per-bitwidth"}
COND_KEYS = {"only-target", "ignore-target", "only-host", "ignore-host", "only-on-host",
             "ignore-bitwidth", "only-bitwidth"}
# `-Zmiri-*` flags that select MiniRust's Tree Borrows model.
TREE_BORROWS = re.compile(r"^-Zmiri-tree-borrows")
# Equivalent to MiniRust's default (basic) model: dropped without changing the expectation.
DEFAULT_MODEL = {"-Zmiri-disable-stacked-borrows"}


@dataclass
class Directives:
    revisions: list[str] = field(default_factory=list)
    flags: dict[str | None, list[str]] = field(default_factory=dict)
    conds: dict[str | None, list[tuple[str, str]]] = field(default_factory=dict)
    env: dict[str | None, list[str]] = field(default_factory=dict)
    unknown: list[str] = field(default_factory=list)


def parse_directives(src: Path) -> Directives:
    d = Directives()
    for line in src.read_text(errors="replace").splitlines():
        m = HEADER.match(line.strip())
        if not m:
            continue
        key, rev, val = m["key"], m["rev"], (m["val"] or "").split(" #")[0].strip()
        if key == "revisions":
            d.revisions += val.split()
        elif key == "compile-flags":
            d.flags.setdefault(rev, []).extend(shlex.split(val))
        elif key in COND_KEYS:
            d.conds.setdefault(rev, []).append((key, val))
        elif key == "rustc-env":
            d.env.setdefault(rev, []).append(val)
        elif key not in IGNORED_KEYS:
            d.unknown.append(line.strip())
    return d


def excluded(conds: list[tuple[str, str]]) -> str | None:
    """The ui_test condition that excludes this case on x86_64 Linux, or None."""
    for key, val in conds:
        words = val.split()
        if key == "only-target" and not any(w in TARGET_TRIPLE for w in words):
            return f"//@only-target: {val}"
        if key == "ignore-target" and any(w in TARGET_TRIPLE for w in words):
            return f"//@ignore-target: {val}"
        if key == "only-host" and not any(w in HOST_TRIPLE for w in words):
            return f"//@only-host: {val}"
        if key == "ignore-host" and any(w in HOST_TRIPLE for w in words):
            return f"//@ignore-host: {val}"
        if key == "ignore-bitwidth" and BITWIDTH in words:
            return f"//@ignore-bitwidth: {val}"
        if key == "only-bitwidth" and BITWIDTH not in words:
            return f"//@only-bitwidth: {val}"
    return None


def split_flags(flags: list[str]) -> tuple[list[str], list[str], list[str]]:
    """(rustc flags for minimize, MiniRust machine flags, dropped Miri flags)."""
    rustc, machine, dropped = [], [], []
    for f in flags:
        if TREE_BORROWS.match(f):
            if "--minirust-tree-borrows" not in machine:
                machine.append("--minirust-tree-borrows")
            if f != "-Zmiri-tree-borrows":
                dropped.append(f)
        elif f.startswith("-Zmiri-"):
            dropped.append(f)
        else:
            rustc.append(f)
    return rustc, machine, dropped


def miri_outcome(stderr: str, suite: str) -> dict:
    """The expected outcome, in MiniRust's terms, from Miri's directory and `.stderr`."""
    if suite.startswith("pass"):
        return {"outcome": "stop"}
    if suite == "panic":
        # A panic that is not caught ends the program; in MiniRust that is `abort`.
        return {"outcome": "abort", "miri_outcome": "panic"}
    first = re.search(r"^error(?:\[\w+\])?: (.*)$", stderr, re.M)
    msg = first[1] if first else ""
    if msg.startswith("Undefined Behavior"):
        return {"outcome": "ub", "miri_message": msg}
    if msg.startswith("memory leaked"):
        return {"outcome": "memory_leak", "miri_message": msg}
    if msg.startswith("the evaluated program deadlocked") or msg.startswith("deadlock"):
        return {"outcome": "deadlock", "miri_message": msg}
    if msg.startswith("abnormal termination"):
        return {"outcome": "abort", "miri_message": msg}
    if msg.startswith("unsupported operation"):
        return {"outcome": "miri_unsupported", "miri_message": msg}
    if re.search(r"^thread '.*' \(\$TID\) panicked", stderr, re.M):
        return {"outcome": "abort", "miri_outcome": "panic"}
    if first:
        return {"outcome": "compile_error", "miri_message": msg}
    return {"outcome": "unknown"}


def read_or_empty(p: Path) -> str:
    return p.read_text(errors="replace") if p.exists() else ""


THREADS = re.compile(r"\bthread::(spawn|scope)|std::thread\b|\bspawn\(")


def collect(filter_: str | None) -> list[dict]:
    cases = []
    for suite in SUITES + DEP_SUITES:
        for src in sorted((UPSTREAM / suite).rglob("*.rs")):
            if "auxiliary" in src.parts:
                continue
            rel = src.relative_to(UPSTREAM)
            d = parse_directives(src)
            for rev in d.revisions or [None]:
                tid = str(rel.with_suffix("")) + (f".{rev}" if rev else "")
                if filter_ and filter_ not in tid:
                    continue
                base = src.with_suffix("")
                stem = Path(f"{base}.{rev}") if rev else base
                flags = d.flags.get(None, []) + (d.flags.get(rev, []) if rev else [])
                rustc, machine, dropped = split_flags(flags)
                if rev:
                    rustc.append(f"--cfg={rev}")
                stdout = read_or_empty(Path(str(stem) + ".stdout"))
                stderr = read_or_empty(Path(str(stem) + ".stderr"))
                c = {
                    "id": tid, "suite": suite,
                    "source": str(src.relative_to(REPO)), "revision": rev,
                    "rustc_flags": rustc, "machine_flags": machine, "dropped_flags": dropped,
                    "oracle": "miri",
                    "expected": {**miri_outcome(stderr, suite), "stdout": stdout, "stderr": stderr},
                }
                env = d.env.get(None, []) + (d.env.get(rev, []) if rev else [])
                if env:
                    c["rustc_env"] = env
                if THREADS.search(src.read_text(errors="replace")):
                    c["nondeterministic"] = "threads: minirun schedules at random, interp with the fixed test oracle"
                why = excluded(d.conds.get(None, []) + (d.conds.get(rev, []) if rev else []))
                if suite in DEP_SUITES:
                    why = why or "needs Miri's crates.io dependencies (tests/miri/upstream/deps), not built with minimize"
                if why:
                    c["skipped"] = True
                    c["reason"] = why
                if d.unknown:
                    c["unhandled_directives"] = d.unknown
                cases.append(c)
    return cases


def export_one(c: dict, minimize: Path, env: dict[str, str], timeout: float) -> dict:
    if c.get("skipped"):
        c["translation"] = "skipped"
        c["json"] = None
        return c
    json_path = OUT / "json" / (c["id"] + ".json")
    json_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = BUILD / "minimize-out" / "miri" / c["id"]
    tmp.mkdir(parents=True, exist_ok=True)
    cenv = dict(env)
    for kv in c.get("rustc_env", []):
        k, _, v = kv.partition("=")
        cenv[k] = v
    cmd = [str(minimize), "--minimize-dump=json", *BASE_FLAGS, "--out-dir", str(tmp),
           *c["rustc_flags"], str(REPO / c["source"])]
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=UPSTREAM, env=cenv, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        c["json"] = None
        c["translation"] = "failed"
        c["translation_error"] = f"minimize timed out after {timeout:.0f} s"
        return c
    c["translation_ms"] = round((time.monotonic() - t0) * 1000)
    if p.returncode == 0 and p.stdout.strip():
        json_path.write_text(p.stdout)
        c["json"] = str(json_path.relative_to(OUT))
        c["translation"] = "ok"
    else:
        c["json"] = None
        c["translation"] = "failed"
        c["translation_error"] = p.stderr[-4000:]
    return c


def reference_one(e: dict, minirun: Path, env: dict[str, str], timeout: float) -> dict | None:
    if e.get("translation") != "ok":
        return None
    cmd = [str(minirun), *e["machine_flags"], str(OUT / e["json"])]
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"outcome": "timeout", "time_ms": round((time.monotonic() - t0) * 1000)}
    ms = round((time.monotonic() - t0) * 1000)
    # Any run of minirun without `fatal error:` stopped normally.
    return {**mr.parse_outcome(p.stderr, "pass"), "stdout": p.stdout, "stderr": p.stderr,
            "exit_code": p.returncode, "time_ms": ms}


def compare(e: dict) -> str | None:
    """Why minirun differs from the suite's expectation (outcome and stdout), or None."""
    ref, exp = e.get("reference"), e["expected"]
    if ref is None:
        return "not translated"
    problems = []
    if ref.get("outcome") != exp.get("outcome"):
        problems.append(f"outcome {ref.get('outcome')} != expected {exp.get('outcome')}")
    if ref.get("stdout") != exp["stdout"]:
        problems.append("stdout differs")
    return "; ".join(problems) or None


def add_references(entries: list[dict], minirun: Path, env: dict[str, str], jobs: int,
                   timeout: float) -> None:
    with cf.ThreadPoolExecutor(jobs) as ex:
        refs = list(ex.map(lambda e: reference_one(e, minirun, env, timeout), entries))
    for e, ref in zip(entries, refs):
        e.pop("minirun_mismatch", None)
        if e.get("translation") != "ok":
            e.pop("reference", None)
            e.pop("minirun_verified", None)
            continue
        e["reference"] = ref
        why = compare(e)
        e["minirun_verified"] = why is None
        if why:
            e["minirun_mismatch"] = why


def summary(entries: list[dict]) -> None:
    from collections import Counter
    c = Counter("skipped" if e.get("skipped") else e.get("translation") for e in entries)
    print(f"cases {len(entries)}: {dict(c)}", file=sys.stderr)
    ok = [e for e in entries if e.get("translation") == "ok"]
    v = sum(1 for e in ok if e.get("minirun_verified"))
    print(f"minirun matches Miri's expectation on {v}/{len(ok)} translated", file=sys.stderr)


def write_manifest(entries: list[dict], args, reference_jobs: int) -> None:
    rev = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True)
    pins = tomllib.loads((REPO / "PINS.toml").read_text())
    manifest = {
        "corpus": "miri",
        "generated_at": mr.now(),
        "reference_generated_at": mr.now(),
        "reference_jobs": reference_jobs,
        "repo_commit": rev.stdout.strip() or None,
        "minirust_commit": pins["minirust"]["commit"],
        "rust_toolchain": mr.toolchain(),
        "base_rustc_flags": BASE_FLAGS,
        "target": TARGET_TRIPLE,
        "notes": ("Expected results are Miri's (.stdout/.stderr): compared on outcome and stdout "
                  "only (Miri words UB differently). fail/ tests check Stacked Borrows; minirun "
                  "uses the basic model or Tree Borrows: a mismatch there is a model difference."),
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
    ap.add_argument("--timeout", type=float, default=300, help="seconds per minirun run")
    ap.add_argument("--build", action="store_true",
                    help="(re)build minimize and minirun first (export_minirust_tests.py's build)")
    ap.add_argument("--resume", action="store_true",
                    help="reuse the translations checkpointed by an interrupted export")
    ap.add_argument("--reference-only", action="store_true",
                    help="only re-run minirun on the JSON in the manifest")
    args = ap.parse_args()
    env = mr.env_base()
    minimize = mr.TARGET / "release" / "minimize"
    minirun = mr.TARGET / "release" / "minirun"
    if args.build:
        minimize, minirun, _ = mr.build()
    if not minimize.exists() or not minirun.exists():
        sys.exit("minimize/minirun not built: run with --build (or scripts/export_minirust_tests.py)")

    if args.reference_only:
        path = OUT / "manifest.json"
        manifest = json.loads(path.read_text())
        entries = [e for e in manifest["tests"] if not args.filter or args.filter in e["id"]]
        add_references(entries, minirun, env, args.jobs, args.timeout)
        manifest["reference_generated_at"] = mr.now()
        manifest["reference_jobs"] = args.jobs
        path.write_text(json.dumps(manifest, indent=2) + "\n")
        summary(manifest["tests"])
        return

    # Translation results are checkpointed one line per case (the full export takes about an
    # hour); `--resume` reuses them for cases whose inputs (source, flags) are unchanged.
    ckpt = BUILD / "miri-export-checkpoint.jsonl"
    done_before: dict[str, dict] = {}
    if args.resume and ckpt.exists():
        for line in ckpt.read_text().splitlines():
            e = json.loads(line)
            if e.get("translation") != "ok" or (OUT / e["json"]).exists():
                done_before[e["id"]] = e
    elif not args.filter and (OUT / "json").exists():
        shutil.rmtree(OUT / "json")
    if not args.resume:
        ckpt.unlink(missing_ok=True)
    BUILD.mkdir(exist_ok=True)
    cases = collect(args.filter)
    print(f"exporting {len(cases)} cases ({sum(1 for c in cases if c.get('skipped'))} skipped)",
          file=sys.stderr)
    done = [0]

    keys = ("source", "revision", "rustc_flags", "rustc_env", "skipped")
    lock = threading.Lock()

    def one(c: dict) -> dict:
        prev = done_before.get(c["id"])
        if prev is not None and all(prev.get(k) == c.get(k) for k in keys):
            r = prev
        else:
            r = export_one(c, minimize, env, args.minimize_timeout)
            with lock, open(ckpt, "a") as f:
                f.write(json.dumps(r) + "\n")
        done[0] += 1
        if done[0] % 50 == 0:
            print(f"  {done[0]}/{len(cases)}", file=sys.stderr)
        return r

    with cf.ThreadPoolExecutor(args.jobs) as ex:
        entries = list(ex.map(one, cases))
    add_references(entries, minirun, env, args.jobs, args.timeout)
    write_manifest(entries, args, args.jobs)
    summary(entries)


if __name__ == "__main__":
    main()
