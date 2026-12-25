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
    2021, crate type bin), with a timeout and a memory limit (some tests make `minimize` run for
    minutes or exhaust memory); a failure gets a normalised `translation_cause`;
  * record the suite's own expected result: Miri's `.stdout` and `.stderr`. The outcome comes
    from the directory (`pass/` stops normally; `panic/` panics, which is `abort` in MiniRust,
    as in tests/minirust/upstream/panic) or, for `fail/`, from Miri's error in `.stderr`
    (Undefined Behavior, memory leak, deadlock, abnormal termination = abort, unsupported
    operation). Miri's wording of UB differs from MiniRust's, so the expectation has no
    `ub_message`: the suite's result is compared on outcome and stdout only;
  * run `minirun` on the translated program (10 times: it picks addresses at random): the first
    result is the `reference` that `interp` is compared with, other distinct results are
    `reference_alternatives`. `minirun_verified` says whether one matches the suite's
    expectation (outcome and stdout); otherwise `mismatch_class` says why (aliasing model, a
    dropped Miri flag, a `minimize` bug, a `minirun` crash, or MiniRust's semantics; see
    tests/miri/README.md).

`pass-dep/` and `fail-dep/` need crates.io dependencies built for the target (Miri's
`tests/deps`); they are listed as `skipped` for now. `genmc/`, `native-lib/` and `many-seeds/`
are out of scope (GenMC model checking, FFI, runs under many seeds).

Usage:
  python3 -I scripts/export_miri_tests.py [--filter pass/] [--jobs 6] [--minimize-timeout 120]
  python3 -I scripts/export_miri_tests.py --resume --jobs 6     # reuse checkpointed translations
  python3 -I scripts/export_miri_tests.py --reference-only      # re-run minirun only
"""

from __future__ import annotations

import re
import shlex
import sys
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exportlib as xl  # noqa: E402

REPO = xl.REPO
UPSTREAM = REPO / "tests" / "miri" / "upstream"
TARGET_TRIPLE = "x86_64-unknown-linux-gnu"
HOST_TRIPLE = TARGET_TRIPLE
BITWIDTH = "64"
SUITES = ["pass", "fail", "panic"]
DEP_SUITES = ["pass-dep", "fail-dep"]
BASE_FLAGS = ["--edition=2021", "--crate-type=bin"]

# Directives that only concern Miri's stderr matching or annotations: no effect here.
IGNORED_KEYS = {"normalize-stderr-test", "normalize-stdout-test", "error-in-other-file",
                "require-annotations-for-level", "check-pass", "run-rustfix", "stderr-per-bitwidth"}
COND_KEYS = {"only-target", "ignore-target", "only-host", "ignore-host", "only-on-host",
             "ignore-bitwidth", "only-bitwidth"}
# `-Zmiri-*` flags that select MiniRust's Tree Borrows model.
TREE_BORROWS = re.compile(r"^-Zmiri-tree-borrows")
# Equivalent to MiniRust's default (basic) model: dropped without changing the expectation.
DEFAULT_MODEL = {"-Zmiri-disable-stacked-borrows"}
# Dropped flags that change which UB Miri reports (they switch a check off or on, or change the
# provenance model). MiniRust always checks the same things, so with one of these Miri's
# expectation is for a differently configured checker: a `minirun` mismatch is a model difference.
CHECK_FLAGS = {"-Zmiri-disable-validation", "-Zmiri-disable-alignment-check",
               "-Zmiri-symbolic-alignment-check", "-Zmiri-recursive-validation",
               "-Zmiri-ignore-leaks", "-Zmiri-disable-data-race-detector",
               "-Zmiri-permissive-provenance", "-Zmiri-strict-provenance"}
# Miri errors that come from its aliasing model (Stacked or Tree Borrows tags and retags).
ALIASING_MSG = re.compile(r"<TAG>|<wildcard>|\bretag|borrow stack|granting access to tag|"
                          r"Stacked Borrows|Tree Borrows|protector")
ALIASING_DIRS = ("stacked_borrows", "tree_borrows", "both_borrows")


@dataclass
class Directives:
    revisions: list[str] = field(default_factory=list)
    flags: dict[str | None, list[str]] = field(default_factory=dict)
    conds: dict[str | None, list[tuple[str, str]]] = field(default_factory=dict)
    env: dict[str | None, list[str]] = field(default_factory=dict)
    unknown: list[str] = field(default_factory=list)


# Tests whose result depends on the addresses the allocator picks, which minirun chooses at random
# from the whole address space: repeated runs almost never show the other result.
ADDRESS_DEPENDENT = {
    "fail/provenance/mix-ptrs2": "asserts that the highest byte of an address is 0",
    "pass/intptrcast": "doubles an address, which overflows for half of the addresses",
}


def parse_directives(src: Path) -> Directives:
    d = Directives()
    for rev, key, val, line in xl.directives(src):
        val = val.split(" #")[0].strip()
        if key == "revisions":
            d.revisions += val.split()
        elif key == "compile-flags":
            d.flags.setdefault(rev, []).extend(shlex.split(val))
        elif key in COND_KEYS:
            d.conds.setdefault(rev, []).append((key, val))
        elif key == "rustc-env":
            d.env.setdefault(rev, []).append(val)
        elif key not in IGNORED_KEYS:
            d.unknown.append(line)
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
                if tid in ADDRESS_DEPENDENT:
                    c["nondeterministic"] = f"addresses: {ADDRESS_DEPENDENT[tid]}"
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


def export_one(c: dict, minimize: Path, env: dict[str, str], timeout: float,
               memory_gib: float, out: Path) -> dict:
    if c.get("skipped"):
        c["translation"] = "skipped"
        c["json"] = None
        return c
    tmp = xl.BUILD / "minimize-out" / "miri" / c["id"]
    tmp.mkdir(parents=True, exist_ok=True)
    cmd = [str(minimize), "--minimize-dump=json", *BASE_FLAGS, "--out-dir", str(tmp),
           *c["rustc_flags"], str(REPO / c["source"])]
    return xl.translate(c, cmd, UPSTREAM, xl.with_rustc_env(env, c), out / "json" / (c["id"] + ".json"),
                        out, timeout, memory_gib)


def mismatch_class(e: dict) -> str:
    """Why `minirun` and Miri may legitimately differ on this test (tests/miri/README.md)."""
    ref, exp = e["reference"], e["expected"]
    if why := xl.tool_mismatch(ref):
        return why
    parts = Path(e["id"]).parts
    if (any(d in parts for d in ALIASING_DIRS)
            or ALIASING_MSG.search(exp.get("miri_message", "") + exp.get("stderr", ""))):
        return "aliasing model (Stacked/Tree Borrows)"
    flags = sorted({f.split("=")[0] for f in e.get("dropped_flags", [])} & CHECK_FLAGS)
    if flags:
        return f"Miri flag: {', '.join(flags)}"
    if exp.get("outcome") == "miri_unsupported":
        return "Miri unsupported operation"
    return "MiniRust semantics differ from Miri"


SUITE = xl.Suite(
    name="miri", tag="miri", oracle="Miri",
    resume_keys=("source", "revision", "rustc_flags", "rustc_env", "skipped"),
    compare=xl.compare, mismatch_class=mismatch_class,
    manifest={
        "base_rustc_flags": BASE_FLAGS,
        "target": TARGET_TRIPLE,
        "notes": ("Expected results are Miri's (.stdout/.stderr): compared on outcome and stdout "
                  "only (Miri words UB differently). fail/ tests check Stacked Borrows; minirun "
                  "uses the basic model or Tree Borrows: a mismatch there is a model difference."),
    })


def main() -> None:
    args = xl.suite_parser(__doc__, SUITE).parse_args()
    minimize, minirun = xl.built_tools(args.build)
    env = xl.env_base()
    if args.reference_only:
        return xl.rerun_references(SUITE, args, minirun, env)
    xl.export(SUITE, args, lambda: collect(args.filter), lambda c: export_one(
        c, minimize, env, args.minimize_timeout, args.minimize_memory, args.out.resolve()), minirun, env)


if __name__ == "__main__":
    main()
